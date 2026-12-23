import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Square
import Canon.Lemmas.ComplementaryLemmas.MicroSupport.SingularSupport
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.AllSheaves
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints
import Mathlib.Topology.Germ

/-!
# Germs of regular functions as germs of functions on the complex points

Let `aᵢ` be generators of the algebra of functions on an affine scheme `X` over `ℂ`. Near a complex
point every regular function is a smooth function of the `aᵢ`; if it vanishes to second order, so
does the smooth function.

## Main results

* `ComplementaryLemmas.RationalPoint.analyticGerm`: a germ of regular functions as a germ of functions on
  the complex points.
* `ComplementaryLemmas.RationalPoint.exists_eventually_eq`: regular functions as smooth functions of the
  generators.
-/

open AlgebraicGeometry CategoryTheory Filter IsLocalRing Limits Opposite TopologicalSpace
open StatementNotions.SchemePoints
open scoped Topology

noncomputable section

namespace ComplementaryLemmas

attribute [local instance] stalkAlgebra sectionAlgebra

variable {X : Over (Spec (.of ℂ))}

namespace RationalPoint

variable (y : RationalPoint X)

/-- The complex points near `y` lie in every open subscheme that contains `y`. -/
theorem eventually_le {U : X.left.Opens} (hy : y.image ∈ U) :
    ∀ᶠ x in 𝓝 y.toComplexPoint, ⊤ ≤ x.1 ⁻¹ᵁ U :=
  (isOpen_pointsIn (X := X) (K := ℂ) U).mem_nhds fun t _ => by
    rwa [Subsingleton.elim t (closedPoint ℂ)]

/-- The value of a function at a complex point of the open subscheme on which it is defined. -/
theorem _root_.ComplementaryLemmas.evalOrZero_eq {U : X.left.Opens} (f : Γ(X.left, U))
    {x : Scheme.ComplexPoints (R := ℂ) X.left X.hom} (hx : ⊤ ≤ x.1 ⁻¹ᵁ U) :
    Scheme.ValuedPoints.evalOrZero (s := X.hom) f x = evalHom (X := X) (K := ℂ) x hx f :=
  dif_pos hx

/-- The germ at a complex point of the function given by a function on an open subscheme. -/
def sectionGerm {U : X.left.Opens} (hy : y.image ∈ U) :
    Γ(X.left, U) →+* (𝓝 y.toComplexPoint).Germ ℂ where
  toFun f := ((fun x => Scheme.ValuedPoints.evalOrZero (s := X.hom) f x :
    Scheme.ComplexPoints (R := ℂ) X.left X.hom → ℂ) : (𝓝 y.toComplexPoint).Germ ℂ)
  map_one' := Germ.coe_eq.2 ((y.eventually_le hy).mono fun x hx =>
    (evalOrZero_eq _ hx).trans (map_one _))
  map_mul' f g := Germ.coe_eq.2 ((y.eventually_le hy).mono fun x hx => by
    simp only [evalOrZero_eq _ hx, map_mul])
  map_zero' := Germ.coe_eq.2 ((y.eventually_le hy).mono fun x hx =>
    (evalOrZero_eq _ hx).trans (map_zero _))
  map_add' f g := Germ.coe_eq.2 ((y.eventually_le hy).mono fun x hx => by
    simp only [evalOrZero_eq _ hx, map_add])

/-- The germs of the functions on all open subschemes that contain `y`. -/
def germCocone : Cocone ((OpenNhds.inclusion y.image).op ⋙ X.left.presheaf) where
  pt := .of ((𝓝 y.toComplexPoint).Germ ℂ)
  ι :=
    { app := fun U => CommRingCat.ofHom (y.sectionGerm U.unop.2)
      naturality := fun U V i => by
        ext f
        refine Germ.coe_eq.2 ((y.eventually_le V.unop.2).mono fun x hx => ?_)
        exact (evalOrZero_eq _ hx).trans ((evalHom_res (X := X) (K := ℂ) (leOfHom i.unop) x hx
          f).trans (evalOrZero_eq (X := X) f _).symm) }

/-- A germ of regular functions at a rational point, as a germ of functions on the complex
points. -/
def analyticGerm : X.left.presheaf.stalk y.image →+* (𝓝 y.toComplexPoint).Germ ℂ :=
  (colimit.desc _ y.germCocone).hom

/-- The germ given by a function on an open subscheme. -/
theorem analyticGerm_germ {U : X.left.Opens} (hy : y.image ∈ U) (f : Γ(X.left, U)) :
    y.analyticGerm (X.left.presheaf.germ U _ hy f) = y.sectionGerm hy f :=
  congrArg (fun g => CommRingCat.Hom.hom g f) (colimit.ι_desc y.germCocone (op ⟨U, hy⟩))

/-- The germ of a constant function. -/
theorem analyticGerm_algebraMap (c : ℂ) : y.analyticGerm (algebraMap ℂ _ c) =
    ((fun _ => c : Scheme.ComplexPoints (R := ℂ) X.left X.hom → ℂ) :
      (𝓝 y.toComplexPoint).Germ ℂ) := by
  let := (X.left.presheaf.germ ⊤ y.image trivial).hom.toAlgebra
  have := CotangentVector.isScalarTower_stalk (Y := X) (V := ⊤) (y := y.image) trivial
  rw [IsScalarTower.algebraMap_apply ℂ Γ(X.left, ⊤) (X.left.presheaf.stalk y.image)]
  refine (y.analyticGerm_germ (U := ⊤) trivial _).trans (Germ.coe_eq.2 (.of_forall fun x => ?_))
  exact (evalOrZero_eq (X := X) (U := ⊤) _ (fun _ _ => trivial)).trans
    (DFunLike.congr_fun (evalHom_comp_constHom (X := X) (K := ℂ) x (U := ⊤) fun _ _ => trivial) c)

/-- The function given by a germ in the maximal ideal vanishes at `y`. -/
theorem value_analyticGerm_eq_zero {g : X.left.presheaf.stalk y.image} (hg : g ∈ maximalIdeal _) :
    (y.analyticGerm g).value = 0 := by
  let κ : X.left.presheaf.stalk y.image →+* ℂ := Germ.valueRingHom.comp y.analyticGerm
  have := RingHom.ker_isMaximal_of_surjective κ fun c =>
    ⟨algebraMap ℂ _ c, congrArg Germ.value (y.analyticGerm_algebraMap c)⟩
  exact RingHom.mem_ker.1 (show g ∈ RingHom.ker κ by rwa [IsLocalRing.eq_maximalIdeal this])

/-- The germ of a linear combination. -/
theorem analyticGerm_sum_smul {m : ℕ} {s : Fin m → X.left.presheaf.stalk y.image}
    {θ : Fin m → Scheme.ComplexPoints (R := ℂ) X.left X.hom → ℂ}
    (h : ∀ j, y.analyticGerm (s j) = (θ j : (𝓝 y.toComplexPoint).Germ ℂ)) (d : Fin m → ℂ) :
    y.analyticGerm (∑ j, d j • s j) = ((fun x => ∑ j, d j * θ j x :
      Scheme.ComplexPoints (R := ℂ) X.left X.hom → ℂ) : (𝓝 y.toComplexPoint).Germ ℂ) := by
  have h₁ : (fun x => ∑ j, d j * θ j x) = ∑ j, (fun _ => d j) * θ j := by
    ext x
    simp
  rw [map_sum, h₁]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (map_sum (Germ.coeRingHom _) _ _).symm
  rw [Algebra.smul_def, map_mul, y.analyticGerm_algebraMap, h]
  rfl


section Affine

variable {n : ℕ} (a : Fin n → Γ(X.left, ⊤))

/-- The values of global functions at a complex point. -/
def _root_.ComplementaryLemmas.globalTuple (x : Scheme.ComplexPoints (R := ℂ) X.left X.hom) : Fin n → ℂ :=
  evalTuple a x fun _ _ => trivial

theorem _root_.ComplementaryLemmas.continuous_globalTuple : Continuous (globalTuple a) :=
  continuous_def.2 fun _ hO => by
    convert isOpen_evalTuple_mem a hO using 1
    ext x
    exact ⟨fun h => ⟨fun _ _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩

/-- The values of functions at a rational point. -/
theorem _root_.ComplementaryLemmas.globalTuple_toComplexPoint :
    globalTuple a y.toComplexPoint = fun i => y.value (a i) :=
  funext fun i => congrArg (fun f => (Scheme.ΓSpecIso (.of ℂ)).hom (f (a i)))
    (Scheme.Hom.appLE_eq_app (f := y.left) (U := ⊤))

/-- The germ given by a polynomial in global functions. -/
theorem analyticGerm_aeval (P : MvPolynomial (Fin n) ℂ) :
    y.analyticGerm (X.left.presheaf.germ ⊤ _ trivial (MvPolynomial.aeval a P)) =
      ((fun x => MvPolynomial.eval (globalTuple a x) P :
        Scheme.ComplexPoints (R := ℂ) X.left X.hom → ℂ) : (𝓝 y.toComplexPoint).Germ ℂ) := by
  refine (y.analyticGerm_germ (U := ⊤) trivial _).trans (Germ.coe_eq.2 (.of_forall fun x => ?_))
  refine (evalOrZero_eq (X := X) (U := ⊤) _ (fun _ _ => trivial)).trans ?_
  refine (evalHom_presentation (X := X) (K := ℂ) (π := (MvPolynomial.aeval a).toRingHom)
    (RingHom.ext fun c => (MvPolynomial.aeval a).commutes c) ⟨x, fun _ _ => trivial⟩ P).trans ?_
  refine congrArg (MvPolynomial.eval · P) (funext fun i => ?_)
  exact congrArg (evalHom (X := X) (K := ℂ) x (U := ⊤) fun _ _ => trivial)
    (MvPolynomial.aeval_X a i)

variable {a} [IsAffine X.left] (ha : Algebra.adjoin ℂ (Set.range a) = ⊤)
include ha

/-- Near a complex point of an affine scheme every regular function is a smooth function of
generators of the algebra of functions. -/
theorem exists_contDiffAt (g : X.left.presheaf.stalk y.image) :
    ∃ ρ : (Fin n → ℂ) → ℂ, ContDiffAt ℝ 1 ρ (globalTuple a y.toComplexPoint) ∧
      y.analyticGerm g = ((fun x => ρ (globalTuple a x) :
        Scheme.ComplexPoints (R := ℂ) X.left X.hom → ℂ) : (𝓝 y.toComplexPoint).Germ ℂ) := by
  have hX := isAffineOpen_top X.left
  let := (X.left.presheaf.germ ⊤ y.image trivial).hom.toAlgebra
  have : IsLocalization.AtPrime (X.left.presheaf.stalk y.image)
    (hX.primeIdealOf ⟨y.image, trivial⟩).asIdeal := hX.isLocalization_stalk ⟨y.image, trivial⟩
  obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj
    (hX.primeIdealOf ⟨y.image, trivial⟩).asIdeal.primeCompl g
  have hs : Function.Surjective (MvPolynomial.aeval (R := ℂ) a) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, ha]
  obtain ⟨P, rfl⟩ := hs p
  obtain ⟨Q, hQ⟩ := hs q.1
  have hu := IsLocalization.map_units (X.left.presheaf.stalk y.image) q
  rw [← hQ] at hu h
  have hQy : MvPolynomial.eval (globalTuple a y.toComplexPoint) Q ≠ 0 := by
    have := ((hu.map y.analyticGerm).map Germ.valueRingHom).ne_zero
    erw [y.analyticGerm_aeval a Q] at this
    exact this
  refine ⟨fun v => MvPolynomial.eval v P * (MvPolynomial.eval v Q)⁻¹,
    (AffineScheme.contDiff_eval P).contDiffAt.mul
      ((AffineScheme.contDiff_eval Q).contDiffAt.inv hQy), ?_⟩
  have h₁ := congrArg y.analyticGerm h
  rw [map_mul] at h₁
  erw [y.analyticGerm_aeval a Q, y.analyticGerm_aeval a P] at h₁
  revert h₁
  refine Germ.inductionOn (y.analyticGerm g) fun θ h₁ => ?_
  have hc : ContinuousAt (fun x => MvPolynomial.eval (globalTuple a x) Q) y.toComplexPoint :=
    ((MvPolynomial.continuous_eval Q).comp (continuous_globalTuple a)).continuousAt
  refine Germ.coe_eq.2 ?_
  filter_upwards [Germ.coe_eq.1 h₁, hc.eventually_ne hQy] with x hx hx₀
  exact (eq_mul_inv_iff_mul_eq₀ hx₀).2 hx

/-- Near a complex point of an affine scheme a regular function that vanishes to second order is a
smooth function of generators of the algebra of functions, with derivative zero. -/
theorem exists_hasFDerivAt {g : X.left.presheaf.stalk y.image} (hg : g ∈ maximalIdeal _ ^ 2) :
    ∃ ρ : (Fin n → ℂ) → ℂ, ContDiffAt ℝ 1 ρ (globalTuple a y.toComplexPoint) ∧
      HasFDerivAt ρ (0 : (Fin n → ℂ) →L[ℝ] ℂ) (globalTuple a y.toComplexPoint) ∧
      y.analyticGerm g = ((fun x => ρ (globalTuple a x) :
        Scheme.ComplexPoints (R := ℂ) X.left X.hom → ℂ) : (𝓝 y.toComplexPoint).Germ ℂ) := by
  have h₀ {u : X.left.presheaf.stalk y.image} (hu : u ∈ maximalIdeal _) {ρ : (Fin n → ℂ) → ℂ}
      (h : y.analyticGerm u = ((fun x => ρ (globalTuple a x) :
        Scheme.ComplexPoints (R := ℂ) X.left X.hom → ℂ) : (𝓝 y.toComplexPoint).Germ ℂ)) :
      ρ (globalTuple a y.toComplexPoint) = 0 :=
    (congrArg Germ.value h).symm.trans (y.value_analyticGerm_eq_zero hu)
  rw [pow_two] at hg
  refine Submodule.mul_induction_on hg (fun u hu v hv => ?_) fun u v hu hv => ?_
  · obtain ⟨ρ, hρ, h⟩ := y.exists_contDiffAt ha u
    obtain ⟨ρ', hρ', h'⟩ := y.exists_contDiffAt ha v
    refine ⟨fun z => ρ z * ρ' z, hρ.mul hρ', ?_, by rw [map_mul, h, h']; rfl⟩
    refine ((hρ.differentiableAt one_ne_zero).hasFDerivAt.mul
      (hρ'.differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv ?_
    rw [h₀ hu h, h₀ hv h']
    ext z
    simp
  · obtain ⟨ρ, hρ, hd, h⟩ := hu
    obtain ⟨ρ', hρ', hd', h'⟩ := hv
    exact ⟨fun z => ρ z + ρ' z, hρ.add hρ', (hd.fun_add hd').congr_fderiv (add_zero 0),
      by rw [map_add, h, h']; rfl⟩

/-- Near a complex point of an affine scheme every tuple of regular functions is a smooth function
of generators `aᵢ` of the algebra of functions. If `∑ dⱼ dfⱼ = ∑ cᵢ daᵢ` at that point, then
`∑ dⱼ fⱼ - ∑ cᵢ aᵢ` is a smooth function of the generators with derivative zero. -/
theorem exists_eventually_eq {U : X.left.Opens} (hU : y.image ∈ U) {m : ℕ}
    (f : Fin m → Γ(X.left, U)) {c : Fin n → ℂ} {d : Fin m → ℂ}
    (h : ∑ i, c i • differentialAt (a i) y trivial = ∑ j, d j • differentialAt (f j) y hU) :
    ∃ (Ψ : (Fin n → ℂ) → Fin m → ℂ) (ρ : (Fin n → ℂ) → ℂ),
      ContDiffAt ℝ 1 Ψ (globalTuple a y.toComplexPoint) ∧
      ContDiffAt ℝ 1 ρ (globalTuple a y.toComplexPoint) ∧
      HasFDerivAt ρ (0 : (Fin n → ℂ) →L[ℝ] ℂ) (globalTuple a y.toComplexPoint) ∧
      ∀ᶠ x in 𝓝 y.toComplexPoint, (∀ hx, evalTuple f x hx = Ψ (globalTuple a x)) ∧
        ρ (globalTuple a x) =
          ∑ j, d j * Ψ (globalTuple a x) j - ∑ i, c i * globalTuple a x i := by
  choose Ψ hΨ hΨf using fun j => y.exists_contDiffAt ha (X.left.presheaf.germ U _ hU (f j))
  let g : X.left.presheaf.stalk y.image := ∑ j, d j • X.left.presheaf.germ U _ hU (f j) -
    ∑ i, c i • X.left.presheaf.germ ⊤ _ trivial (a i)
  have hg : (Submodule.Quotient.mk (KaehlerDifferential.D ℂ _ g) : CotangentSpace y) = 0 := by
    let L : X.left.presheaf.stalk y.image →ₗ[ℂ]
        DifferentialFiber ℂ (X.left.presheaf.stalk y.image) :=
      (Submodule.mkQ _).restrictScalars ℂ ∘ₗ (KaehlerDifferential.D ℂ _).toLinearMap
    change L g = 0
    simp only [g, map_sub, map_sum, map_smul]
    exact sub_eq_zero.2 h.symm
  obtain ⟨ρ, hρ, hρd, hρg⟩ := y.exists_hasFDerivAt ha (y.sub_value_mem_sq hg)
  refine ⟨fun v j => Ψ j v, fun v => ρ v + y.germValue g, contDiffAt_pi.2 hΨ,
    hρ.add contDiffAt_const, hρd.add_const _, ?_⟩
  have h₁ : ((fun x => ∑ j, d j * Ψ j (globalTuple a x) - ∑ i, c i * globalTuple a x i :
      Scheme.ComplexPoints (R := ℂ) X.left X.hom → ℂ) : (𝓝 y.toComplexPoint).Germ ℂ) =
        y.analyticGerm g := by
    have h₂ (i : Fin n) : y.analyticGerm (X.left.presheaf.germ ⊤ _ trivial (a i)) =
        ((fun x => globalTuple a x i : Scheme.ComplexPoints (R := ℂ) X.left X.hom → ℂ) :
          (𝓝 y.toComplexPoint).Germ ℂ) :=
      (y.analyticGerm_germ (U := ⊤) trivial (a i)).trans (Germ.coe_eq.2 (.of_forall fun x =>
        evalOrZero_eq (X := X) (U := ⊤) _ fun _ _ => trivial))
    rw [map_sub, y.analyticGerm_sum_smul hΨf, y.analyticGerm_sum_smul h₂]
    rfl
  rw [map_sub, y.analyticGerm_algebraMap, ← h₁] at hρg
  filter_upwards [Germ.coe_eq.1 hρg, eventually_all.2 fun j =>
    Germ.coe_eq.1 ((y.analyticGerm_germ hU (f j)).symm.trans (hΨf j))] with x h₂ h₃
  exact ⟨fun hx => funext fun j => (evalOrZero_eq (f j) hx).symm.trans (h₃ j),
    eq_add_of_sub_eq h₂ |>.symm⟩

end Affine

end RationalPoint

end ComplementaryLemmas
