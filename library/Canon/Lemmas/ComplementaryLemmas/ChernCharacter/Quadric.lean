import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.Line
import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.ProjectionSheaf
import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.SphereLine
import Canon.Lemmas.FurtherTheory.AnalyticPoints

/-!
# A line bundle with a Chern character other than one

The complex two by two matrices `(a, b; c, 1 - a)` with `a (1 - a) = b c` are the projections of the
plane to its lines. They are the points of an affine quadric, and their images are the fibres of a
line bundle on it. The orthogonal projections form a sphere in the quadric, over which the bundle is
the tautological line bundle. So the first Chern class is not zero.

## Main definitions and results

* `ComplementaryLemmas.ChernCharacter.quadric`: the scheme of the projections of the plane to its lines.
* `ComplementaryLemmas.ChernCharacter.exists_ch_one_ne_zero`: a line bundle on it with `ch₁ ≠ 0`.
-/

open Bundle hiding sphereLine
open CategoryTheory AlgebraicGeometry Scheme ClassicalLanglands.CurveBridge OnePoint
  FurtherTheory.AnalyticPoints Topology ComparisonTheorems.FramingNumber

noncomputable section

namespace ComplementaryLemmas.ChernCharacter

attribute [local instance] sphereLineAction

/-- The ideal of the equation `a (1 - a) = b c`. -/
def quadricIdeal : Ideal (MvPolynomial (Fin 3) ℂ) :=
  Ideal.span {.X 0 * (1 - .X 0) - .X 1 * .X 2}

/-- The quadric `a (1 - a) = b c`: the scheme of the projections of the plane to its lines. -/
abbrev quadric : Over (Spec (.of ℂ)) := zeros quadricIdeal

/-- The orthogonal projections to the lines, as zeros of the equation of the quadric. -/
def sphereZero : C(OnePoint ℂ, {a : Fin 3 → ℂ | ∀ q ∈ quadricIdeal, MvPolynomial.eval a q = 0})
    where
  toFun x := ⟨![(sphereProjection x).1, (sphereProjection x).2.1, (sphereProjection x).2.2],
    fun q hq => by
      refine RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker (MvPolynomial.eval _))).2 ?_ hq)
      rintro _ rfl
      refine RingHom.mem_ker.2 ?_
      simp [sphereProjection_mul_eq x]⟩
  continuous_toFun :=
    Continuous.subtype_mk (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop) _

/-- The orthogonal projections to the lines, as points of the quadric. -/
def spherePoint : C(OnePoint ℂ, quadric.left.ValuedPoints quadric.hom ℂ) :=
  .comp ⟨_, (zerosHomeomorph quadricIdeal).symm.continuous⟩ sphereZero

/-- The values of the functions at the points of the sphere. -/
theorem eval_spherePoint (x : OnePoint ℂ) (h : ⊤ ≤ (spherePoint x).1 ⁻¹ᵁ ⊤)
    (q : MvPolynomial (Fin 3) ℂ) : ValuedPoints.eval (restrict quadricIdeal q) (spherePoint x) h =
      MvPolynomial.eval (sphereZero x).1 q := by
  have h1 : spherePoint x = ofZero quadricIdeal (sphereZero x) :=
    zerosHomeomorph_symm_apply quadricIdeal (sphereZero x)
  rw! [h1]
  exact evalHom_ofZero quadricIdeal (sphereZero x) (fun _ _ => trivial) q

section

variable {k : Type} [Field k] [Algebra k ℂ] {X : Scheme.{0}} {s : X ⟶ Spec (.of k)}
  {E : X.Modules}

/-- The coordinates of a vector in an image determine it. -/
theorem zero_smul_eq_of_linearForm {φ ψ : E ⟶ SheafOfModules.unit X.ringCatSheaf}
    {u v : SheafOfModules.unit X.ringCatSheaf ⟶ E} (h : φ ≫ u + ψ ≫ v = 𝟙 E)
    (hE : E.IsLocallyFreeOfRank 1) {w : ComplexBundle s E} (hφ : ComplexBundle.linearForm s φ w = 0)
    (hψ : ComplexBundle.linearForm s ψ w = 0) : (0 : ℂ) • w = w := by
  have := hE.isVectorBundle.isQuasicoherent
  obtain ⟨U, hU, e, he⟩ := exists_frame_fin hE (w.point.1 (IsLocalRing.closedPoint ℂ))
  obtain ⟨⟨x, a⟩, rfl⟩ := ComplexBundle.exists_combination_eq he fun y _ => by
    rwa [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
  let f : Γ(X, U) := Modules.Hom.app φ U (e 0)
  let g : Γ(X, U) := Modules.Hom.app ψ U (e 0)
  have h1 : a 0 * ValuedPoints.eval f x.1 x.2 = 0 :=
    (Fin.sum_univ_one _).symm.trans <|
      (ComplexBundle.functional_combination φ e (x, a)).symm.trans hφ
  have h2 : a 0 * ValuedPoints.eval g x.1 x.2 = 0 :=
    (Fin.sum_univ_one _).symm.trans <|
      (ComplexBundle.functional_combination ψ e (x, a)).symm.trans hψ
  have hs :
      f • Modules.Hom.app u U (1 : Γ(X, U)) + g • Modules.Hom.app v U (1 : Γ(X, U)) = e 0 := by
    refine .trans (congrArg₂ (· + ·) ?_ ?_)
      (ConcreteCategory.congr_hom (congrArg (Modules.Hom.app · U) h) (e 0))
    · exact (Modules.Hom.app_smul u f _).symm.trans (congrArg (Modules.Hom.app u U) (mul_one f))
    · exact (Modules.Hom.app_smul v g _).symm.trans (congrArg (Modules.Hom.app v U) (mul_one g))
  have h0 : ∑ i, a i • ComplexFibre.value (s := s) x.2 (e i) = 0 := by
    have hv : ComplexFibre.value (s := s) x.2 (e 0) =
        ComplexFibre.value x.2 (f • Modules.Hom.app u U (1 : Γ(X, U))) +
          ComplexFibre.value x.2 (g • Modules.Hom.app v U (1 : Γ(X, U))) :=
      (congrArg _ hs.symm).trans (map_add (Modules.pullbackSectionHom x.1.1 E x.2) _ _)
    rw [Fin.sum_univ_one, hv, ComplexFibre.value_smul, ComplexFibre.value_smul, smul_add, smul_smul,
      smul_smul, h1, h2, zero_smul, zero_smul, add_zero]
  have h3 : (0 : ℂ) • ∑ i, a i • ComplexFibre.value (s := s) x.2 (e i) =
      ∑ i, a i • ComplexFibre.value (s := s) x.2 (e i) := by rw [h0, smul_zero]
  exact congrArg (ComplexBundle.mk x.1) h3

end

/-- **A line bundle on the quadric with a Chern character other than one.** -/
theorem exists_ch_one_ne_zero : ∃ E : quadric.left.Modules,
    Nonempty (RationalChernCharacter quadric.hom E) ∧
      ∀ c : RationalChernCharacter quadric.hom E, c.ch 1 ≠ 0 := by
  have h : restrict quadricIdeal (.X 0) * (1 - restrict quadricIdeal (.X 0)) =
      restrict quadricIdeal (.X 1) * restrict quadricIdeal (.X 2) := by
    rw [← sub_eq_zero, ← map_one (restrict quadricIdeal), ← map_sub, ← map_mul, ← map_mul,
      ← map_sub, ← RingHom.mem_ker, ker_restrict]
    exact Ideal.subset_span rfl
  obtain ⟨E, φ, ψ, u, v, h, ha, hc, hb, hd⟩ := exists_projectionSheaf h
  have hE := isLocallyFreeOfRank_projectionSheaf h ha hc hb hd
  let e : Fin 2 → Γ(E, ⊤) := ![Modules.Hom.app u ⊤ (1 : Γ(quadric.left, ⊤)),
    Modules.Hom.app v ⊤ (1 : Γ(quadric.left, ⊤))]
  let F : C(TotalSpace ℂ sphereLine.Fiber, ComplexBundle quadric.hom E) :=
    ⟨fun t => ComplexBundle.combination e (⟨spherePoint t.proj, fun _ _ => trivial⟩,
      ![(sphereVector t).1, (sphereVector t).2]), (ComplexBundle.continuous_combination _).comp <|
        ((spherePoint.continuous.comp
          (FiberBundle.continuous_proj ℂ sphereLine.Fiber)).subtype_mk _).prodMk <|
            continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop⟩
  have hval {χ : E ⟶ SheafOfModules.unit quadric.left.ringCatSheaf} {f g : MvPolynomial (Fin 3) ℂ}
      (hf : u ≫ χ = Modules.unitMul (restrict quadricIdeal f))
      (hg : v ≫ χ = Modules.unitMul (restrict quadricIdeal g)) (t) :
      ComplexBundle.linearForm quadric.hom χ (F t) =
        (sphereVector t).1 * MvPolynomial.eval (sphereZero t.proj).1 f +
          (sphereVector t).2 * MvPolynomial.eval (sphereZero t.proj).1 g := by
    refine (ComplexBundle.functional_combination χ e _).trans ((Fin.sum_univ_two _).trans ?_)
    rw [← eval_spherePoint t.proj (fun _ _ => trivial), ← eval_spherePoint t.proj,
      ← app_app_one hf, ← app_app_one hg]
    rfl
  have hφ (t) : ComplexBundle.linearForm quadric.hom φ (F t) = (sphereVector t).1 := by
    refine (hval ha hb t).trans (.trans ?_ (sphereProjection_vectorAt t.proj t.2).1)
    simp [sphereZero, sphereVector, mul_comm]
  have hψ (t) : ComplexBundle.linearForm quadric.hom ψ (F t) = (sphereVector t).2 := by
    refine (hval (g := 1 - .X 0) hc (hd.trans (by rw [map_sub, map_one])) t).trans
      (.trans ?_ (sphereProjection_vectorAt t.proj t.2).2)
    simp [sphereZero, sphereVector, mul_comm]
  have hF (a : ℂ) (t) : F (a • t) = a • F t := by
    refine .trans ?_ (ComplexBundle.smul_combination e a _).symm
    have h1 : sphereVector (a • t) = a • sphereVector t := vectorAt_mul t.proj a t.2
    refine congrArg (fun c => ComplexBundle.combination e (⟨spherePoint t.proj, _⟩, c)) ?_
    rw [h1]
    exact funext fun i => by fin_cases i <;> rfl
  have h0 (t) (ht : (0 : ℂ) • F t = F t) : (0 : ℂ) • t = t := by
    have h1 (χ) : ComplexBundle.linearForm quadric.hom χ (F t) = 0 :=
      (congrArg (ComplexBundle.linearForm quadric.hom χ) ht).symm.trans
        ((_root_.map_smul (ComplexFibre.functional _ χ) 0 _).trans (zero_smul ℂ _))
    have h2 : t.2 = 0 := eq_zero_of_vectorAt_eq_zero (x := t.proj)
      (Prod.ext ((hφ t).symm.trans (h1 φ)) ((hψ t).symm.trans (h1 ψ)))
    exact congrArg (TotalSpace.mk t.proj) ((zero_smul ℂ t.2).trans h2.symm)
  obtain ⟨c, hc⟩ := exists_isChernClasses_of_line (s := quadric.hom) (φ := ![φ, ψ]) hE fun w hw =>
    zero_smul_eq_of_linearForm h hE (hw 0) (hw 1)
  refine ⟨E, ⟨(exists_rationalChernCharacter_of_line hE hc).choose⟩, fun c => ?_⟩
  have hr : c.rank = 1 := by
    rw [← ComplexFibre.finrank_eq (s := quadric.hom) (spherePoint ∞) c.isLocallyFreeOfRank,
      ComplexFibre.finrank_eq _ hE]
  have h1 := chern_one_ne_zero hF h0 (f := spherePoint) (fun _ => rfl) (hr ▸ c.isChernClasses)
  have h2 : {a ∈ Finset.HasAntidiagonal.antidiagonal 1 | a.1 < 1} = {((0, 1) : ℕ × ℕ)} := by decide
  have h3 := c.newton 1
  rw [h2, Finset.sum_singleton] at h3
  exact fun h4 => h1 (by simpa [h4] using h3)

end ComplementaryLemmas.ChernCharacter
