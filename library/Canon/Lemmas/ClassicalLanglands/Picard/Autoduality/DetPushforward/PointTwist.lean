import Canon.ClassicalLanglands.WeilPairing
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.PointCurve
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.Twist

/-!
# The determinant of cohomology twisted at a point of the curve

For a rational point `y` of a smooth projective curve `X` the ideal of `y` pulls back to the ideal
of the constant section `s ↦ (y, s)` of `X × S`. So for a line bundle `M` on `X × S` the
determinant of cohomology of `M` is that of `M(-y)` times the restriction of `M` to `{y} × S`.

## Main statements

* `AlgebraicGeometry.DetCohomology.isInvertible_idealModule_point`.
* `AlgebraicGeometry.DetCohomology.nonempty_fromCurve_idealModule_iso`.
* `AlgebraicGeometry.DetCohomology.nonempty_detCohomology_twist_point`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard
open scoped TensorProduct

namespace AlgebraicGeometry.DetCohomology

open Scheme.Modules (idealModule)

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {y : Spec (.of k) ⟶ X} (hy : y ≫ f = 𝟙 _) {S : Over (Spec (.of k))}

variable (S) in
include hy in
/-- The constant section at a rational point. -/
def pointSection : S.left ⟶ Total f S :=
  pullback.lift (S.hom ≫ y) (𝟙 _) (by rw [Category.assoc, hy, Category.comp_id, Category.id_comp])

variable (S) in
/-- The constant section at a point is a section of the projection. -/
theorem pointSection_snd : pointSection hy S ≫ pullback.snd f S.hom = 𝟙 _ :=
  pullback.lift_snd ..

variable (S) in
/-- The constant section at a point lies over that point. -/
theorem pointSection_fst : pointSection hy S ≫ pullback.fst f S.hom = S.hom ≫ y :=
  pullback.lift_fst ..

include hy in
/-- A rational point of a separated scheme over a field is a closed immersion. -/
theorem isClosedImmersion_point [IsSeparated f] : IsClosedImmersion y := by
  have : IsClosedImmersion (y ≫ f) := by rw [hy]; infer_instance
  exact .of_comp y f

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f]

include hy in
/-- The ideal of a rational point of a smooth projective curve is a line bundle. -/
theorem isInvertible_idealModule_point : (idealModule y).IsInvertible := by
  have := isClosedImmersion_point hy
  have := Scheme.Modules.isQuasicoherent_idealModule y
  have key : ∀ (C : TwoChartCurve k) {U : X.Opens} (hU : ⊤ ≤ y ⁻¹ᵁ U)
      (_ : letI := (constants f U).toAlgebra; C.A₁ ≃ₐ[k] Γ(X, U)),
      Module.Invertible Γ(X, U) Γ(idealModule y, U) := by
    intro C U hU ψ
    let := (constants f U).toAlgebra
    let e₀ : Γ(X, U) →ₐ[k] k := pointHom (R := k) (hy.trans (Spec.map_id _).symm) hU
    let e : C.A₁ →ₐ[k] k := e₀.comp ψ.toAlgHom
    let ε : k ⊗[k] C.A₁ ≃+* Γ(X, U) :=
      ((Algebra.TensorProduct.lid k C.A₁).trans ψ).toRingEquiv
    have := C.invertible_sectionIdeal₁ e
    have hev : ∀ x, C.evalSection₁ e x = e₀ (ε x) := fun x => by
      refine RingHom.congr_fun (ringHom_tensor_ext (k := k) (φ := (C.evalSection₁ e).toRingHom)
        (ψ := e₀.toRingHom.comp ε.toRingHom) fun r a => ?_) x
      change C.evalSection₁ e (r ⊗ₜ a) = e₀ (ε (r ⊗ₜ a))
      rw [TwoChartCurve.evalSection₁_tmul]
      change r * e₀ (ψ a) = e₀ (ψ (Algebra.TensorProduct.lid k C.A₁ (r ⊗ₜ a)))
      rw [Algebra.TensorProduct.lid_tmul, map_smul, map_smul, smul_eq_mul]
    have hI : ∀ x, x ∈ C.sectionIdeal₁ e ↔ y.app U (ε x) = 0 := fun x => by
      rw [TwoChartCurve.sectionIdeal₁, RingHom.mem_ker, hev]
      change (Scheme.ΓSpecIso (.of k)).hom (y.appLE U ⊤ hU (ε x)) = 0 ↔ _
      rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1]
      exact map_eq_zero_iff _ (Scheme.map_bijective_of_le _ hU le_top).1
    obtain ⟨φ, -⟩ := Scheme.Modules.exists_idealModule_equiv y ε (C.sectionIdeal₁ e) hI
    let := Module.compHom Γ(idealModule y, U) ε.toRingHom
    have : Module.Invertible (k ⊗[k] C.A₁) Γ(idealModule y, U) := .congr φ.symm
    refine .of_ringEquiv ε.symm fun b m => ?_
    change b • m = ε (ε.symm b) • m
    rw [ε.apply_symm_apply]
  refine Scheme.Modules.isInvertible_of_invertible_sections fun x => ?_
  by_cases hx : x ∈ Set.range y
  · obtain ⟨p, rfl⟩ := hx
    have htop : ∀ U : X.Opens, y p ∈ U → ⊤ ≤ y ⁻¹ᵁ U := fun U hU q _ => by
      rw [Subsingleton.elim q p]
      exact hU
    obtain ⟨C⟩ := nonempty_twoChartCover f
    rcases Opens.mem_sup.1 (C.sup_eq_top.ge (trivial : y p ∈ (⊤ : X.Opens))) with h | h
    · exact ⟨_, C.isAffineOpen₀, h, key C.toTwoChartCurve.swap (htop _ h)
        (letI := (constants f C.U₀).toAlgebra; AlgEquiv.refl)⟩
    · exact ⟨_, C.isAffineOpen₁, h, key C.toTwoChartCurve (htop _ h)
        (letI := (constants f C.U₁).toAlgebra; AlgEquiv.refl)⟩
  · let O : X.Opens := ⟨(Set.range y)ᶜ, y.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨V, hV, hxV, hVO⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
      (show x ∈ O from hx)
    obtain ⟨a, ha⟩ := Scheme.Modules.isGenerator_idealModule_of_preimage_eq_bot (i := y) (V := V)
      (eq_bot_iff.2 fun t ht => (hVO ht ⟨t, rfl⟩).elim)
    refine ⟨V, hV, hxV, ?_⟩
    exact Module.Invertible.congr (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton Γ(X, V) Γ(idealModule y, V) a)
      (by
        have := ha V le_rfl
        simp only [Scheme.Modules.res_self] at this
        exact this))

include hy in
omit [IsAlgClosed k] [IsSmoothProjectiveCurve f] in
/-- Near the point, functions vanishing on the constant section are generated by functions
vanishing at the point. -/
theorem mem_map_ker_of_app_pointSection_eq_zero {U : X.Opens} {W : S.left.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hyU : ⊤ ≤ y ⁻¹ᵁ U)
    (r : Γ(Total f S, box f S U W)) (hr : (pointSection hy S).app (box f S U W) r = 0) :
    r ∈ Ideal.map ((pullback.fst f S.hom).appLE U (box f S U W) (box_le_preimage_fst U W)).hom
      (RingHom.ker (y.app U).hom) := by
  let := (constants f U).toAlgebra
  let := (constants S.hom W).toAlgebra
  let e₀ : Γ(X, U) →ₐ[k] k := pointHom (R := k) (hy.trans (Spec.map_id _).symm) hyU
  obtain ⟨ε, hε⟩ := exists_boxEquiv (f := f) (S := S) hU hW
  let fstU := ((pullback.fst f S.hom).appLE U (box f S U W) (box_le_preimage_fst U W)).hom
  let sndW := ((pullback.snd f S.hom).appLE W (box f S U W) (box_le_preimage U W)).hom
  let J := Ideal.map fstU (RingHom.ker (y.app U).hom)
  have hker : ∀ a : Γ(X, U), e₀ a = 0 → y.app U a = 0 := fun a ha => by
    change (Scheme.ΓSpecIso (.of k)).hom (y.appLE U ⊤ hyU a) = 0 at ha
    rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1] at ha
    exact (map_eq_zero_iff _ (Scheme.map_bijective_of_le _ hyU le_top).1).1 ha
  have hsplit : ∀ x, ∃ s : Γ(S.left, W), ε x - sndW s ∈ J := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x x' hx hx' =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨s', hs'⟩ := hx'
      refine ⟨s + s', ?_⟩
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hs hs'
    | tmul s a =>
      refine ⟨s * constants S.hom W (e₀ a), ?_⟩
      have hw : sndW (constants S.hom W (e₀ a)) = fstU (constants f U (e₀ a)) :=
        (ConcreteCategory.congr_hom (isPushout_box_constants (f := f) hU hW).w (e₀ a)).symm
      rw [hε, map_mul, hw]
      change sndW s * fstU a - sndW s * fstU (constants f U (e₀ a)) ∈ J
      rw [← mul_sub, ← map_sub]
      refine J.mul_mem_left _ (Ideal.mem_map_of_mem _ (hker _ ?_))
      rw [map_sub, show e₀ (constants f U (e₀ a)) = e₀ a from e₀.commutes (e₀ a), sub_self]
  have hJ : J ≤ RingHom.ker ((pointSection hy S).app (box f S U W)).hom :=
    Ideal.map_le_iff_le_comap.2 fun a ha =>
      Scheme.Modules.app_appLE_eq_zero (pointSection_fst hy S) (box_le_preimage_fst U W) ha
  obtain ⟨x, rfl⟩ := ε.surjective r
  obtain ⟨s, hs⟩ := hsplit x
  have hs0 : (pointSection hy S).app (box f S U W) (sndW s) = 0 := by
    have h : (pointSection hy S).app (box f S U W) (ε x - sndW s) = 0 := hJ hs
    rw [map_sub, hr, zero_sub, neg_eq_zero] at h
    exact h
  rw [appLE_snd_comp (pointSection_snd hy S) U s] at hs0
  have hW' : W ≤ pointSection hy S ⁻¹ᵁ box f S U W :=
    le_preimage_box (pointSection_snd hy S) fun z _ => by
      change (pointSection hy S ≫ pullback.fst f S.hom) z ∈ U
      rw [pointSection_fst]
      exact hyU trivial
  rw [map_eq_zero_iff _ (Scheme.map_bijective_of_le _
    (preimage_box_le (pointSection_snd hy S) U W) hW').1] at hs0
  subst hs0
  simpa using hs

variable (S) in
include hy in
/-- The pullback to `X × S` of the ideal of a point is the ideal of the constant section. -/
theorem nonempty_fromCurve_idealModule_iso :
    Nonempty (fromCurve f S (idealModule y) ≅ idealModule (pointSection hy S)) := by
  refine Scheme.Modules.nonempty_pullback_idealModule_iso (isInvertible_idealModule_point hy)
    (isInvertible_idealModule_section (pointSection_snd hy S)) (pointSection_fst hy S) fun z => ?_
  have := isClosedImmersion_point hy
  by_cases hz : pullback.fst f S.hom z ∈ Set.range y
  · obtain ⟨p, hp⟩ := hz
    obtain ⟨U, hU, hpU, -⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
      (show y p ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨W, hW, hzW, -⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
      (show pullback.snd f S.hom z ∈ (⊤ : S.left.Opens) from trivial)
    exact ⟨U, box f S U W, box_le_preimage_fst U W, isAffineOpen_box hU hW, ⟨show pullback.fst f S.hom z ∈ U by rw [← hp]; exact hpU, hzW⟩,
      mem_map_ker_of_app_pointSection_eq_zero hy hU hW fun q _ => by
        rw [Subsingleton.elim q p]
        exact hpU⟩
  · let O : X.Opens := ⟨(Set.range y)ᶜ, y.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨V, hV, hzV, hVO⟩ := Opens.isBasis_iff_nbhd.1 (Total f S).isBasis_affineOpens
      (show z ∈ pullback.fst f S.hom ⁻¹ᵁ O from hz)
    refine ⟨O, V, hVO, hV, hzV, fun r _ => ?_⟩
    have h1 : (1 : Γ(Total f S, V)) ∈ Ideal.map ((pullback.fst f S.hom).appLE O V hVO).hom
        (RingHom.ker (y.app O).hom) := ?_
    · simpa using Ideal.mul_mem_left _ r h1
    rw [← map_one ((pullback.fst f S.hom).appLE O V hVO).hom]
    refine Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ?_)
    exact (Spec (.of k)).sheaf.eq_of_locally_eq' (fun j : PEmpty.{u + 1} => j.elim) (y ⁻¹ᵁ O)
      (fun j => j.elim) (fun t ht => (ht ⟨t, rfl⟩).elim) _ _ fun j => j.elim

/-- The determinant of cohomology of a line bundle is that of its twist down at a point times
its restriction to that point. -/
theorem nonempty_detCohomology_twist_point {M : (Total f S).Modules} (hM : M.IsInvertible) :
    Nonempty (detCohomology f S M ≅ Scheme.Modules.tensorObj
      (detCohomology f S (Scheme.Modules.tensorObj M (fromCurve f S (idealModule y))))
      ((Scheme.Modules.pullback (pointSection hy S)).obj M)) := by
  obtain ⟨e⟩ := nonempty_detCohomology_twist_iso (pointSection_snd hy S) hM
  obtain ⟨φ⟩ := nonempty_fromCurve_idealModule_iso hy S
  let ψ : Scheme.Modules.tensorObj M (fromCurve f S (idealModule y)) ≅
      Scheme.Modules.tensorObj M (idealModule (pointSection hy S)) :=
    Scheme.Modules.tensorMapIso (Iso.refl M) φ
  exact ⟨e.symm ≪≫ Scheme.Modules.tensorMapIso (detCohomologyIso ψ).symm (Iso.refl _)⟩

end AlgebraicGeometry.DetCohomology
