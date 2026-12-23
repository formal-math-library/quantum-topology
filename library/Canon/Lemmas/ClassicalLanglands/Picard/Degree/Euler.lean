import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.ToBundle
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.BundleSection
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Chart
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Integral

/-!
# The degree of a line bundle and the Euler characteristic of its bundle

On a curve over a field, given by two charts, the divisor of every non-zero rational section of a
line bundle has as degree the Euler characteristic of the bundle on the charts less that of the
structure bundle.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Model.sectionDegree_eq_euler_sub`.
* `ClassicalLanglands.Picard.TwoChartCurve.Model.hasDegree_iff_euler_eq`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard

variable {K : Type u} [Field K] {Y : Scheme.{u}} {q : Y ⟶ Spec (.of K)}

/-- The dimension of the sections on an affine chart modulo a non-zero one, the functions on the
chart being given by another ring. -/
theorem finrank_span_eq_finsum_orderAt [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    {U : Y.Opens} (hU : IsAffineOpen U) {B : Type u} [CommRing B] [Algebra K B]
    (e : B ≃+* Γ(Y, U)) (he : ∀ r, e (algebraMap K B r) = baseFunctions q U r)
    (hfin : ∀ b : B, b ≠ 0 → Module.Finite K (B ⧸ Ideal.span {b}))
    {L : Y.Modules} (hL : L.IsInvertible) [Module B Γ(L, U)] [Module K Γ(L, U)]
    [IsScalarTower K B Γ(L, U)] (hsmul : ∀ (b : B) (x : Γ(L, U)), b • x = e b • x)
    {p : Γ(L, U)} (hp : p ≠ 0) :
    (Module.finrank K (Γ(L, U) ⧸ (Submodule.span B {p}).restrictScalars K) : ℤ) =
        ∑ᶠ x ∈ (U : Set Y), L.orderAt p x * q.residueDegree x ∧
      ((U : Set Y) ∩ Function.support fun x ↦ L.orderAt p x * q.residueDegree x).Finite := by
  let := (baseFunctions q U).toAlgebra
  have : IsScalarTower K Γ(Y, U) Γ(L, U) := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    rw [RingHom.algebraMap_toAlgebra, ← he, ← hsmul, algebraMap_smul]
  let ea : B ≃ₐ[K] Γ(Y, U) := AlgEquiv.ofRingEquiv (f := e) he
  have hfin' : ∀ a : Γ(Y, U), a ≠ 0 → Module.Finite K (Γ(Y, U) ⧸ Ideal.span {a}) := fun a ha ↦ by
    obtain ⟨b, rfl⟩ := e.surjective a
    have := hfin b fun hb ↦ ha (by rw [hb, map_zero])
    exact Module.Finite.equiv (Ideal.quotientEquivAlg _ _ ea (by
      rw [Ideal.map_span, Set.image_singleton]; rfl)).toLinearEquiv
  obtain ⟨h₁, h₂⟩ := hL.finrank_quotient_span_singleton_and_finite hU rfl hfin' hp
  refine ⟨Eq.trans ?_ h₁, h₂⟩
  rw [Nat.cast_inj]
  refine ((Submodule.quotEquivOfEq _ ((Submodule.span Γ(Y, U) {p}).restrictScalars K)
    (Submodule.ext fun x ↦ ?_)).trans (Submodule.Quotient.restrictScalarsEquiv K _)).finrank_eq
  simp only [Submodule.restrictScalars_mem, Submodule.mem_span_singleton, hsmul]
  exact (e.surjective.exists (p := fun a ↦ a • p = x)).symm

/-- If `G + G = F + G'` pointwise, twice the sum of `G` on a set less that of `G'` is that of
`F`. -/
theorem two_mul_sub_eq_finsum_mem {ι : Type*} {S : Set ι} {F G G' : ι → ℤ} {a b : ℤ}
    (ha : a = ∑ᶠ x ∈ S, G x ∧ (S ∩ Function.support G).Finite)
    (hb : b = ∑ᶠ x ∈ S, G' x ∧ (S ∩ Function.support G').Finite)
    (h : ∀ x, G x + G x = F x + G' x) :
    2 * a - b = ∑ᶠ x ∈ S, F x ∧ (S ∩ Function.support F).Finite := by
  have hfin : (S ∩ Function.support F).Finite := (ha.2.union hb.2).subset fun x hx ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_inter_iff, hx.1, true_and, Function.mem_support, not_or,
      not_not] at hnot
    exact hx.2 (by simpa [hnot.1, hnot.2] using (h x).symm)
  refine ⟨?_, hfin⟩
  have hsum := finsum_mem_congr (s := S) rfl fun x _ ↦ h x
  rw [finsum_mem_add_distrib' ha.2 ha.2, finsum_mem_add_distrib' hfin hb.2, ← ha.1, ← hb.1] at hsum
  linarith

namespace TwoChartCurve.Model

variable {k : Type u} [Field k] [IsAlgClosed k] [Algebra k K] {C : TwoChartCurve k}
  (M : C.Model K Y)
  (h₀ : ∀ r : K, M.e₀ (r ⊗ₜ 1) = baseFunctions q M.U₀ r)
  (h₁ : ∀ r : K, M.e₁ (r ⊗ₜ 1) = baseFunctions q M.U₁ r)
  {L : Y.Modules} (hL : L.IsInvertible)
  [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]

include h₀ h₁ in
/-- The divisor of a non-zero section on the overlap: its degree and the finiteness of its
support. -/
theorem finsum_orderAt_eq_euler_sub {m : Γ(L, M.U₀ ⊓ M.U₁)} (hm : m ≠ 0) :
    ∑ᶠ x : Y, L.orderAt m x * q.residueDegree x =
        (M.toBundle L hL).euler - (Bundle.trivial C K).euler ∧
      (Function.support fun x ↦ L.orderAt m x * q.residueDegree x).Finite := by
  have := M.nonempty_inf
  have := C.isDomain (K := K)
  let F : Γ(L, M.U₀ ⊓ M.U₁) → Y → ℤ := fun s x ↦ L.orderAt s x * q.residueDegree x
  let B := M.toBundle L hL
  obtain ⟨n, m₀, hm₀⟩ := B.exists_pow₀ m
  obtain ⟨n', m₁, hm₁⟩ := B.exists_pow₁ m
  have hcn : ∀ j : ℕ, M.e ((C.coord K : K ⊗[k] C.A) ^ j) ≠ 0 := fun j ↦
    ((C.coord K).isUnit.pow j |>.map M.e).ne_zero
  have hcn' : ∀ j : ℕ, M.e ((↑(C.coord K)⁻¹ : K ⊗[k] C.A) ^ j) ≠ 0 := fun j ↦
    ((C.coord K)⁻¹.isUnit.pow j |>.map M.e).ne_zero
  -- the overlap
  have he : ∀ r, M.e (algebraMap K (K ⊗[k] C.A) r) = baseFunctions q (M.U₀ ⊓ M.U₁) r := fun r ↦ by
    rw [← map_baseFunctions inf_le_left r, ← h₀, M.map_e₀]
    simp
  obtain ⟨hS, hSf⟩ : (Module.finrank K
      (B.M ⧸ (Submodule.span (K ⊗[k] C.A) {(show B.M from m)}).restrictScalars K) : ℤ) =
        ∑ᶠ x ∈ ((M.U₀ ⊓ M.U₁ : Y.Opens) : Set Y), F m x ∧
      (((M.U₀ ⊓ M.U₁ : Y.Opens) : Set Y) ∩ Function.support (F m)).Finite :=
    letI : Module (K ⊗[k] C.A) Γ(L, M.U₀ ⊓ M.U₁) := B.moduleChart
    letI : Module K Γ(L, M.U₀ ⊓ M.U₁) := B.module
    haveI : IsScalarTower K (K ⊗[k] C.A) Γ(L, M.U₀ ⊓ M.U₁) := B.tower
    finrank_span_eq_finsum_orderAt M.isAffineOpen M.e he (fun b hb ↦ C.finite_quotient hb) hL
      (fun _ _ ↦ rfl) hm
  -- the order of a section on a chart restricting to the multiple `a • m`
  have chart : ∀ {U : Y.Opens} (hUW : M.U₀ ⊓ M.U₁ ≤ U) {p : Γ(L, U)} {a : Γ(Y, M.U₀ ⊓ M.U₁)},
      a ≠ 0 → L.presheaf.map (homOfLE hUW).op p = a • m →
      p ≠ 0 ∧ ∀ x, L.orderAt p x =
        Scheme.ord (Y.germToFunctionField (M.U₀ ⊓ M.U₁) a) x + L.orderAt m x := by
    intro U hUW p a ha hpa
    have hp : p ≠ 0 := fun h ↦ hL.smul_ne_zero ha hm (by rw [← hpa, h, map_zero])
    exact ⟨hp, fun x ↦ by rw [← hL.orderAt_smul ha hm, ← hpa, hL.orderAt_map hUW hp]⟩
  have hsq : ∀ {U : Y.Opens} {p p' : Γ(L, U)} {a : Γ(Y, M.U₀ ⊓ M.U₁)}, a ≠ 0 →
      (∀ x, L.orderAt p x =
        Scheme.ord (Y.germToFunctionField (M.U₀ ⊓ M.U₁) a) x + L.orderAt m x) →
      (∀ x, L.orderAt p' x =
        Scheme.ord (Y.germToFunctionField (M.U₀ ⊓ M.U₁) (a * a)) x + L.orderAt m x) →
      ∀ x, L.orderAt p x * (q.residueDegree x : ℤ) + L.orderAt p x * q.residueDegree x =
        F m x + L.orderAt p' x * q.residueDegree x := by
    intro U p p' a ha hord hord' x
    have hne : Y.germToFunctionField (M.U₀ ⊓ M.U₁) a ≠ 0 :=
      (map_ne_zero_iff _ (Scheme.germToFunctionField_injective Y _)).2 ha
    simp only [F, hord, hord', map_mul, Scheme.ord_mul hne hne]
    ring
  have hd : ∀ (x : Y), x ∈ M.U₀ ∨ x ∈ M.U₁ := fun x ↦ M.sup_eq_top.ge (Set.mem_univ x)
  have he₀ : ∀ r, M.e₀ (algebraMap K (K ⊗[k] C.A₀) r) = baseFunctions q M.U₀ r := h₀
  have he₁ : ∀ r, M.e₁ (algebraMap K (K ⊗[k] C.A₁) r) = baseFunctions q M.U₁ r := h₁
  obtain ⟨hp₀, ho₀⟩ := chart inf_le_left (hcn n) (p := m₀) hm₀
  obtain ⟨hp₀', ho₀'⟩ := chart inf_le_left (mul_ne_zero (hcn n) (hcn n))
    (p := (show Γ(L, M.U₀) from ((1 : K) ⊗ₜ[k] C.t) ^ n • m₀)) <| by
      refine (B.map_smul₀ _ m₀).trans ?_
      rw [map_pow, C.res₀_tmul_t, hm₀]
      exact (smul_smul _ _ (show B.M from m)).trans
        (congrArg (fun a : Γ(Y, M.U₀ ⊓ M.U₁) ↦ a • m) (map_mul M.e _ _))
  obtain ⟨hp₁, ho₁⟩ := chart inf_le_right (hcn' n') (p := m₁) hm₁
  obtain ⟨hp₁', ho₁'⟩ := chart inf_le_right (mul_ne_zero (hcn' n') (hcn' n'))
    (p := (show Γ(L, M.U₁) from ((1 : K) ⊗ₜ[k] C.s) ^ n' • m₁)) <| by
      refine (B.map_smul₁ _ m₁).trans ?_
      rw [map_pow, C.res₁_tmul_s, hm₁]
      exact (smul_smul _ _ (show B.M from m)).trans
        (congrArg (fun a : Γ(Y, M.U₀ ⊓ M.U₁) ↦ a • m) (map_mul M.e _ _))
  let : Module (K ⊗[k] C.A₀) Γ(L, M.U₀) := B.moduleChart₀
  let : Module (K ⊗[k] C.A₁) Γ(L, M.U₁) := B.moduleChart₁
  let : Module K Γ(L, M.U₀) := B.module₀
  let : Module K Γ(L, M.U₁) := B.module₁
  have : IsScalarTower K (K ⊗[k] C.A₀) Γ(L, M.U₀) := B.tower₀
  have : IsScalarTower K (K ⊗[k] C.A₁) Γ(L, M.U₁) := B.tower₁
  obtain ⟨hS₀, hSf₀⟩ := two_mul_sub_eq_finsum_mem
    (finrank_span_eq_finsum_orderAt M.isAffineOpen₀ M.e₀ he₀
      (fun b hb ↦ C.finite_quotient₀ hb) hL (fun _ _ ↦ rfl) hp₀)
    (finrank_span_eq_finsum_orderAt M.isAffineOpen₀ M.e₀ he₀
      (fun b hb ↦ C.finite_quotient₀ hb) hL (fun _ _ ↦ rfl) hp₀')
    (hsq (hcn n) ho₀ ho₀')
  obtain ⟨hS₁, hSf₁⟩ := two_mul_sub_eq_finsum_mem
    (finrank_span_eq_finsum_orderAt M.isAffineOpen₁ M.e₁ he₁
      (fun b hb ↦ C.finite_quotient₁ hb) hL (fun _ _ ↦ rfl) hp₁)
    (finrank_span_eq_finsum_orderAt M.isAffineOpen₁ M.e₁ he₁
      (fun b hb ↦ C.finite_quotient₁ hb) hL (fun _ _ ↦ rfl) hp₁')
    (hsq (hcn' n') ho₁ ho₁')
  have hunion : (M.U₀ : Set Y) ∪ M.U₁ = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (hd x).imp id id
  have hfin : (Function.support (F m)).Finite :=
    (hSf₀.union hSf₁).subset fun x hx ↦ (hd x).imp (⟨·, hx⟩) (⟨·, hx⟩)
  refine ⟨?_, hfin⟩
  have hu := finsum_mem_union_inter' hSf₀ hSf₁
  rw [hunion, finsum_mem_univ, ← TopologicalSpace.Opens.coe_inf] at hu
  have hE := B.euler_sub_euler_trivial (m := m) hm hm₀ hm₁
  have hS₀' : 2 * (Module.finrank K
      (B.M₀ ⧸ (Submodule.span (K ⊗[k] C.A₀) {m₀}).restrictScalars K) : ℤ) -
      Module.finrank K (B.M₀ ⧸ (Submodule.span (K ⊗[k] C.A₀)
        {((1 : K) ⊗ₜ[k] C.t) ^ n • m₀}).restrictScalars K) =
        ∑ᶠ x ∈ (M.U₀ : Set Y), F m x := hS₀
  have hS₁' : 2 * (Module.finrank K
      (B.M₁ ⧸ (Submodule.span (K ⊗[k] C.A₁) {m₁}).restrictScalars K) : ℤ) -
      Module.finrank K (B.M₁ ⧸ (Submodule.span (K ⊗[k] C.A₁)
        {((1 : K) ⊗ₜ[k] C.s) ^ n' • m₁}).restrictScalars K) =
        ∑ᶠ x ∈ (M.U₁ : Set Y), F m x := hS₁
  change ∑ᶠ x, F m x = B.euler - _
  linarith

include h₀ h₁ in
/-- The degree of the divisor of a non-zero rational section is the Euler characteristic less
that of the structure bundle. -/
theorem sectionDegree_eq_euler_sub {U : Y.Opens} {s : Γ(L, U)} (hs : s ≠ 0) :
    L.sectionDegree q s = (M.toBundle L hL).euler - (Bundle.trivial C K).euler := by
  have hne := M.nonempty_inf
  have := Scheme.Modules.nonempty_of_ne_zero hs
  obtain ⟨x, hxU, hxW⟩ := nonempty_preirreducible_inter U.2 (M.U₀ ⊓ M.U₁).2
    (by simpa [Set.nonempty_coe_sort] using ‹Nonempty U›)
    (by simpa [Set.nonempty_coe_sort] using hne)
  obtain ⟨g, hgU, hxg⟩ := M.isAffineOpen.exists_basicOpen_le (V := U) ⟨x, hxU⟩ hxW
  have : Nonempty (Y.basicOpen g) := ⟨⟨x, hxg⟩⟩
  have := hL.isQuasicoherent
  obtain ⟨j, m', hm'⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := L)
    M.isAffineOpen).exists_lift g (L.res hgU s)
  have hg : g ≠ 0 := fun h ↦ by
    have h1 : x ∈ Y.basicOpen g := hxg
    simp [h] at h1
  have hu : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g) :=
    RingedSpace.isUnit_res_basicOpen Y.toRingedSpace g
  have hres : Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g ^ j ≠ 0 := (hu.pow j).ne_zero
  have hm'0 : m' ≠ 0 := fun h ↦ hL.smul_ne_zero hres (hL.map_ne_zero hgU hs)
    (by rw [← hm', h]; exact map_zero _)
  obtain ⟨m, hm⟩ : ∃ m : Γ(L, M.U₀ ⊓ M.U₁), m ≠ 0 := (M.toBundle L hL).exists_ne_zero
  have hgm : g ^ j • m ≠ 0 := hL.smul_ne_zero (pow_ne_zero j hg) hm
  obtain ⟨e', f'⟩ := M.finsum_orderAt_eq_euler_sub h₀ h₁ hL hm'0
  obtain ⟨e, f⟩ := M.finsum_orderAt_eq_euler_sub h₀ h₁ hL hm
  obtain ⟨eg, fg⟩ := M.finsum_orderAt_eq_euler_sub h₀ h₁ hL hgm
  have hpt : ∀ y, L.orderAt s y * (q.residueDegree y : ℤ) =
      L.orderAt m' y * q.residueDegree y -
        (L.orderAt (g ^ j • m) y * q.residueDegree y - L.orderAt m y * q.residueDegree y) :=
    fun y ↦ by
      rw [← hL.orderAt_map (W := Y.basicOpen g) (Y.basicOpen_le g) hm'0,
        show L.presheaf.map (homOfLE (Y.basicOpen_le g)).op m' =
          Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g ^ j • L.presheaf.map (homOfLE hgU).op s
          from hm',
        hL.orderAt_smul hres (hL.map_ne_zero hgU hs), hL.orderAt_map hgU hs,
        hL.orderAt_smul (pow_ne_zero j hg) hm, ← map_pow,
        Scheme.Modules.germToFunctionField_map]
      ring
  rw [Scheme.Modules.sectionDegree, finsum_congr hpt,
    finsum_sub_distrib f' ((fg.union f).subset (Function.support_sub _ _)),
    finsum_sub_distrib fg f, e', eg, e]
  ring

omit [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y] in
include h₀ h₁ in
/-- A line bundle on a curve over a field has degree `d` exactly when the Euler characteristic of
its bundle on two charts is that of the structure bundle plus `d`. -/
theorem hasDegree_iff_euler_eq {d : ℤ} :
    L.HasLineDegree q d ↔ (M.toBundle L hL).euler = (Bundle.trivial C K).euler + d := by
  have := M.isIntegral
  have := M.isLocallyNoetherian
  refine ⟨fun ⟨_, _, _, hd⟩ ↦ ?_, fun h ↦ ⟨inferInstance, inferInstance, hL, fun U s hs ↦ ?_⟩⟩
  · obtain ⟨m, hm⟩ : ∃ m : Γ(L, M.U₀ ⊓ M.U₁), m ≠ 0 := (M.toBundle L hL).exists_ne_zero
    have := hd _ m hm
    rw [M.sectionDegree_eq_euler_sub h₀ h₁ hL hm] at this
    linarith
  · rw [M.sectionDegree_eq_euler_sub h₀ h₁ hL hs]
    linarith

end TwoChartCurve.Model

end ClassicalLanglands.Picard
