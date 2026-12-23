import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.CurveCohomology
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BoxKernel
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.LanglandsTheory.DetRatio.ChartValue

/-!
# Automorphisms of bundles on the determinant of cohomology over a point

Over a point the sections of the determinant of cohomology of a vector bundle on a curve are the
multiples of one of them. An automorphism of the bundle acts on them by its determinant on `H⁰`
divided by that on `H¹`.

## Main results

* `AlgebraicGeometry.DetCohomology.value_detCohomologyMap`: the action in terms of a cover of the
  curve by two affine opens.
* `AlgebraicGeometry.DetCohomology.exists_generator_det_smul`.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits Opposite ClassicalLanglands
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K] {X : Scheme.{u}} {g : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {M M' : (Total g S).Modules}

/-- An isomorphism is bijective on the cohomology of the Čech complexes. -/
theorem isQuis_cechMap (e : M ≅ M') (V : S.left.Opens) : (cechMap V e.hom).IsQuis := by
  have h₀ : ∀ c, (cechMap V e.inv).φ₀ ((cechMap V e.hom).φ₀ c) = c := fun c =>
    mapCochain₀_hom_inv e.symm c
  have h₀' : ∀ c, (cechMap V e.hom).φ₀ ((cechMap V e.inv).φ₀ c) = c := fun c =>
    mapCochain₀_hom_inv e c
  have h₁ : ∀ c, (cechMap V e.inv).φ₁ ((cechMap V e.hom).φ₁ c) = c := fun c =>
    Subtype.ext (mapCochain₁_hom_inv e.symm c.1)
  have h₁' : ∀ c, (cechMap V e.hom).φ₁ ((cechMap V e.inv).φ₁ c) = c := fun c =>
    Subtype.ext (mapCochain₁_hom_inv e c.1)
  refine ⟨fun m _ h => ?_, fun n hn => ⟨_, ?_, h₀' n⟩, fun y n h => ⟨(cechMap V e.inv).φ₀ n, ?_⟩,
    fun n => ⟨_, 0, by rw [h₁', map_zero, add_zero]⟩⟩
  · rw [← h₀ m, h, map_zero]
  · rw [(cechMap V e.inv).comm, hn, map_zero]
  · rw [(cechMap V e.inv).comm, ← h, h₁]

/-- The image of a resolution under an isomorphism is the push of it. -/
theorem res_map (e : M ≅ M') {V : S.left.affineOpens} (a : Resolution M V) :
    (a.map e).res = a.res.push (isQuis_cechMap e V.1) := by
  refine Subtype.ext ?_
  show Approx.mk _ _ _ _ = Approx.mk _ _ _ _
  congr 1
  · exact ext_single fun i => (ofColumns_single _ i).trans
      (congrArg (cechMap V.1 e.hom).φ₀ (ofColumns_single a.gen₀ i)).symm
  · exact ext_single fun i => (ofColumns_single _ i).trans
      (congrArg (cechMap V.1 e.hom).φ₁ (ofColumns_single (fun j => (⟨a.gen₁ j,
        a.isQuasiIso_self.cocycle j⟩ : cocycles M V.1)) i)).symm

variable {U₀ U₁ : X.affineOpens} {V : S.left.affineOpens}

/-- **Automorphisms on the determinant of cohomology.** An automorphism of a module multiplies the
sections of `D(M)` by its transition on the complex of two charts. -/
theorem value_detCohomologyMap [IsSeparated g] [M.IsQuasicoherent] (hcov : U₀.1 ⊔ U₁.1 = ⊤)
    (e : M ≅ M) (a : Res (pairDiff M V.1 U₀.1 U₁.1)) (ω : Γ(detCohomology g S M, V.1))
    (b : Resolution M V) :
    value ((detCohomologyMap e).app V.1 ω) V le_rfl b =
      transition (a.push (isQuis_pairSquare e V.1 U₀.1 U₁.1)) a * value ω V le_rfl b := by
  refine (sections_apply (show sections M V.1 from ω) le_rfl b (b.map e.symm)).trans
    (congrArg (· * value ω V le_rfl b) ?_)
  rw [res_map]
  let q := isQuis_toPair (E := M) V.2 U₀ U₁ hcov
  let ξ := isQuis_pairSquare e V.1 U₀.1 U₁.1
  let r := b.res.push q
  have h : ((b.res.push (isQuis_cechMap e.symm V.1)).push q).push ξ = r := by
    refine Subtype.ext ?_
    show Approx.mk _ _ _ _ = Approx.mk _ _ _ _
    congr 1
    · refine LinearMap.ext fun x => Prod.ext ?_ ?_
      · exact congrFun (mapCochain₀_hom_inv e (b.res.1.ψ₀ x)) U₀
      · exact congrFun (mapCochain₀_hom_inv e (b.res.1.ψ₀ x)) U₁
    · exact LinearMap.ext fun x =>
        congrFun (congrFun (mapCochain₁_hom_inv e (b.res.1.ψ₁ x).1) U₀) U₁
  rw [← transition_push q, ← transition_push ξ, h, ← transition_mul _ (a.push ξ) r,
    ← transition_mul (a.push ξ) a r, transition_push ξ, mul_left_comm, transition_mul,
    transition_self, mul_one]

/-- The value of a multiple of a section. -/
theorem value_smul (r : Γ(S.left, V.1)) (ω : Γ(detCohomology g S M, V.1)) (b : Resolution M V) :
    value (r • ω) V le_rfl b = r * value ω V le_rfl b :=
  congrArg (· * value ω V le_rfl b)
    (ConcreteCategory.congr_hom (S.left.presheaf.map_id (op V.1)) r)

/-- Sections with the same value at a resolution are equal. -/
theorem eq_of_value_eq (b : Resolution M V) {ω ω' : Γ(detCohomology g S M, V.1)}
    (h : value ω V le_rfl b = value ω' V le_rfl b) : ω = ω' := by
  obtain ⟨r, rfl⟩ := (bijective_smul_generator b le_rfl).2 (show sections M V.1 from ω)
  obtain ⟨r', rfl⟩ := (bijective_smul_generator b le_rfl).2 (show sections M V.1 from ω')
  have key : ∀ t, value (show Γ(detCohomology g S M, V.1) from t • generator b le_rfl) V le_rfl b =
      t := fun t => by
    show resFun le_rfl t * (generator b le_rfl).1 ⟨V, le_rfl⟩ b = t
    have e := generator_apply_self b (le_refl V.1) (le_refl V.1)
    rw [Resolution.restrict_self] at e
    rw [e, mul_one]
    exact ConcreteCategory.congr_hom (S.left.presheaf.map_id (op V.1)) t
  rw [show r = r' from (key r).symm.trans (h.trans (key r'))]

variable {f : Total g S ⟶ Spec (.of K)} [IsSmoothProjectiveCurve f]
  [HasDerivedCategory.{w} (Total g S).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of K))]

/-- The cohomology of a vector bundle on a curve is finite-dimensional. -/
theorem finite_cohomology_of_isVectorBundle (hM : M.IsVectorBundle) :
    Module.Finite K (cohomologyModule f M 0) ∧ Module.Finite K (cohomologyModule f M 1) := by
  have := CurveBridge.isIntegral f
  have : IsLocallyNoetherian (Total g S) := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace (Total g S) := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian (Total g S) := ⟨⟩
  exact CurveBridge.finite_cohomologyModule f (CurveBridge.hasFrames_of_isVectorBundle hM)

/-- Over a point the sections of the determinant `D(M)` of a vector bundle on the curve are the
multiples of one of them, and an automorphism of `M` acts on them by its determinant on `H⁰`
divided by that on `H¹`. -/
theorem exists_generator_det_smul [IsAlgClosed k] [IsSmoothProjectiveCurve g]
    (hM : M.IsVectorBundle) {θ : K →+* Γ(S.left, ⊤)} (hθ : Function.Bijective θ)
    (hθf : ∀ (U : X.Opens) (c : K) (m : Γ(M, box g S U ⊤)),
      (show Γ(Total g S, box g S U ⊤) from baseToSections f _ c) • m = θ c • m)
    (hS : IsAffineOpen (⊤ : S.left.Opens)) :
    (∃ ω : Γ(detCohomology g S M, ⊤), Function.Bijective fun r : Γ(S.left, ⊤) => r • ω) ∧
      ∀ (e : M ≅ M) (ω : Γ(detCohomology g S M, ⊤)),
        θ (LinearMap.det ((cohomologyFunctor f 1).map e.hom).hom) • (detCohomologyMap e).app ⊤ ω =
          θ (LinearMap.det ((cohomologyFunctor f 0).map e.hom).hom) • ω := by
  obtain ⟨C⟩ := nonempty_twoChartCover g
  let U₀ : X.affineOpens := ⟨C.U₀, C.isAffineOpen₀⟩
  let U₁ : X.affineOpens := ⟨C.U₁, C.isAffineOpen₁⟩
  have hcov : U₀.1 ⊔ U₁.1 = ⊤ := C.sup_eq_top
  have := hM.isQuasicoherent
  have : IsSeparated (terminal.from X) := by
    rw [Subsingleton.elim (terminal.from X) (g ≫ terminal.from _)]
    infer_instance
  have hne : Nonempty (box g S (U₀.1 ⊓ U₁.1) ⊤) := by
    obtain ⟨x, hx⟩ := C.nonempty_inf
    have : Nonempty (Total g S) := (CurveBridge.isIntegral f).nonempty
    have : Surjective S.hom := ⟨fun y => ⟨pullback.snd g S.hom (Classical.arbitrary _),
      Subsingleton.elim _ _⟩⟩
    obtain ⟨y, rfl⟩ := (inferInstance : Surjective (pullback.fst g S.hom)).surj x
    exact ⟨y, hx, trivial⟩
  obtain ⟨h, hh⟩ := exists_cohomologyOver (f := f) hM hθf (isAffineOpen_box U₀.2 hS)
    (isAffineOpen_box U₁.2 hS) hcov hne
  obtain ⟨h₀, h₁⟩ := finite_cohomology_of_isVectorBundle (f := f) hM
  obtain ⟨a, ha⟩ := h.exists_transition hθ (Module.finBasis K _) (Module.finBasis K _)
  have := projective_box_sections hM (U₀.2.inf U₁.2) hS
  obtain ⟨b⟩ := exists_resolution hcov ⟨⊤, hS⟩ a
  refine ⟨⟨generator b le_rfl, bijective_smul_generator b le_rfl⟩, fun e ω => ?_⟩
  refine eq_of_value_eq (V := ⟨⊤, hS⟩) b ?_
  have key := ha _ (isQuis_pairSquare e ⊤ U₀.1 U₁.1) _ (fun w => ((hh e.hom).1 w).symm) _
    (hh e.hom).2
  refine (value_smul _ _ b).trans (Eq.trans ?_ (value_smul _ _ b).symm)
  exact (congrArg (_ * ·) (value_detCohomologyMap (V := ⟨⊤, hS⟩) hcov e a ω b)).trans
    ((mul_assoc _ _ _).symm.trans (congrArg (· * _) ((mul_comm _ _).trans key)))

end AlgebraicGeometry.DetCohomology

end
