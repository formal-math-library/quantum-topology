import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Locality
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Change of coefficients in the linear complex

For an algebra `T` over `H₀` of a semifree algebra and a base change `N → N'` to `T`, chains
with coefficients in `N'` are the base change of chains with coefficients in `N`.  When `T` is
flat the cycles are spanned by old cycles, and membership in a submodule is detected on a finite
family of algebras with faithfully flat product.

## Main results

* `DerivedGeometry.Amplitude.linearDWith_equiv`: the differentials correspond.
* `DerivedGeometry.Amplitude.exists_mem_baseChange_equiv`: supports correspond.
* `DerivedGeometry.Amplitude.exists_cycles_equiv`: cycles correspond.
* `Submodule.mem_of_forall_one_tmul_mem_baseChange`: detection.
-/

universe u v

open CategoryTheory TensorProduct

/-- An element whose images lie in the base changes of a submodule along a finite family with
faithfully flat product lies in it. -/
theorem Submodule.mem_of_forall_one_tmul_mem_baseChange {R : Type u} [CommRing R] {ι : Type v}
    [Fintype ι] [DecidableEq ι] {T : ι → Type u} [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    [Module.FaithfullyFlat R (∀ i, T i)] {M : Type u} [AddCommGroup M] [Module R M]
    (S : Submodule R M) {z : M} (h : ∀ i, (1 : T i) ⊗ₜ[R] z ∈ S.baseChange (T i)) : z ∈ S := by
  have hzero : ∀ i, (1 : T i) ⊗ₜ[R] (S.mkQ z) = 0 := fun i => by
    obtain ⟨c, hc⟩ := h i
    rw [← LinearMap.lTensor_tmul, ← hc]
    show S.mkQ.lTensor (T i) (S.subtype.lTensor (T i) c) = 0
    rw [← LinearMap.lTensor_comp_apply, show S.mkQ.comp S.subtype = 0 from
      LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero S).2 a.2, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  refine (Submodule.Quotient.mk_eq_zero S).1
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := ∀ i, T i) (M ⧸ S) ?_)
  refine (TensorProduct.piLeft R (M ⧸ S) T).injective (funext fun i => ?_)
  rw [map_zero, map_zero]
  simpa using hzero i

/-- An element of a base change of a submodule lies in that of a finitely generated part. -/
theorem Submodule.exists_fg_le_mem_baseChange {R : Type u} [CommRing R] {T : Type u} [CommRing T]
    [Algebra R T] {M : Type u} [AddCommGroup M] [Module R M] {S : Submodule R M} {x : T ⊗[R] M}
    (hx : x ∈ S.baseChange T) : ∃ P : Submodule R M, P.FG ∧ P ≤ S ∧ x ∈ P.baseChange T := by
  obtain ⟨c, rfl⟩ := hx
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨⊥, Submodule.fg_bot, bot_le, by simp⟩
  | tmul t v =>
    exact ⟨R ∙ v.1, Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 v.2,
      Submodule.tmul_mem_baseChange_of_mem t (Submodule.mem_span_singleton_self _)⟩
  | add a b ha hb =>
    obtain ⟨P, hP, hPS, ha⟩ := ha
    obtain ⟨Q, hQ, hQS, hb⟩ := hb
    refine ⟨P ⊔ Q, hP.sup hQ, sup_le hPS hQS, ?_⟩
    rw [map_add]
    exact add_mem (Submodule.baseChange_mono _ le_sup_left ha)
      (Submodule.baseChange_mono _ le_sup_right hb)

namespace DerivedGeometry.Amplitude

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)
  {T : Type u} [CommRing T] [Algebra A.zeroHomology T]
  {N N' : Type u} [AddCommGroup N] [Module A.zeroHomology N] [AddCommGroup N']
  [Module A.zeroHomology N'] [Module T N'] [IsScalarTower A.zeroHomology T N']
  {ε : N →ₗ[A.zeroHomology] N'} (hε : IsBaseChange T ε)

/-- The differential with coefficients in a base change is the base change of the differential. -/
theorem linearDWith_equiv (c : T ⊗[A.zeroHomology] (G.Index →₀ N)) :
    G.linearDWith N' ((hε.finsuppPow G.Index).equiv c) =
      (hε.finsuppPow G.Index).equiv ((G.linearDWith N).baseChange T c) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul t v =>
    have ht : ∀ x : G.Index →₀ N', Finsupp.mapRange.linearMap
        (DistribSMul.toLinearMap A.zeroHomology N' t) x = t • x :=
      fun x => Finsupp.ext fun _ => rfl
    rw [LinearMap.baseChange_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, ← ht,
      linearDWith_mapRange, linearDWith_mapRange, ht]

/-- Chains with coefficients in a base change supported in a set come from such chains. -/
theorem exists_mem_baseChange_equiv (P : Set G.Index) {x : G.Index →₀ N'}
    (hx : ∀ i, i ∉ P → x i = 0) :
    ∃ c ∈ (Finsupp.supported N A.zeroHomology P).baseChange T,
      (hε.finsuppPow G.Index).equiv c = x := by
  let Φ := (hε.finsuppPow G.Index).equiv
  refine Submodule.mem_map.1 (show x ∈ ((Finsupp.supported N A.zeroHomology P).baseChange T).map
    Φ.toLinearMap from ?_)
  rw [← x.sum_single]
  refine sum_mem fun i hi => ?_
  have hiP : i ∈ P := by_contra fun h => Finsupp.mem_support_iff.1 hi (hx i h)
  show Finsupp.single i (x i) ∈ _
  induction x i using hε.inductionOn with
  | zero => rw [Finsupp.single_zero]; exact zero_mem _
  | add p q hp hq => rw [Finsupp.single_add]; exact add_mem hp hq
  | smul t n hn => rw [← Finsupp.smul_single]; exact Submodule.smul_mem _ t hn
  | tmul n =>
    refine ⟨(1 : T) ⊗ₜ Finsupp.single i n,
      Submodule.tmul_mem_baseChange_of_mem 1 (Finsupp.single_mem_supported _ _ hiP), ?_⟩
    show Φ ((1 : T) ⊗ₜ Finsupp.single i n) = _
    rw [IsBaseChange.equiv_tmul, one_smul, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single]

/-- The image of chains of a degree under the differential. -/
theorem linearDWith_mem_map_baseChange {P : Submodule A.zeroHomology (G.Index →₀ N)}
    {c : T ⊗[A.zeroHomology] (G.Index →₀ N)} (hc : c ∈ P.baseChange T) :
    (G.linearDWith N).baseChange T c ∈ (P.map (G.linearDWith N)).baseChange T := by
  obtain ⟨c, rfl⟩ := hc
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using add_mem ha hb
  | tmul t v => exact Submodule.tmul_mem_baseChange_of_mem t (Submodule.mem_map_of_mem v.2)

/-- A boundary with coefficients in a base change is one of boundaries. -/
theorem exists_boundary_equiv {d : ℕ} {η : G.Index →₀ N'}
    (hη : ∀ i, G.degree i ≠ d → η i = 0) :
    ∃ c ∈ ((Finsupp.supported N A.zeroHomology {i | G.degree i = d}).map
        (G.linearDWith N)).baseChange T,
      (hε.finsuppPow G.Index).equiv c = G.linearDWith N' η := by
  obtain ⟨c, hc, rfl⟩ := exists_mem_baseChange_equiv G hε {i | G.degree i = d} hη
  exact ⟨_, linearDWith_mem_map_baseChange G hc, (linearDWith_equiv G hε c).symm⟩

/-- **Cycles with flat coefficients are spanned by cycles.** -/
theorem exists_cycles_equiv [Module.Flat A.zeroHomology T] {d : ℕ} {z : G.Index →₀ N'}
    (hz : ∀ i, G.degree i ≠ d → z i = 0) (hdz : G.linearDWith N' z = 0) :
    ∃ c ∈ (Finsupp.supported N A.zeroHomology {i | G.degree i = d} ⊓
        LinearMap.ker (G.linearDWith N)).baseChange T,
      (hε.finsuppPow G.Index).equiv c = z := by
  obtain ⟨c, hc, rfl⟩ := exists_mem_baseChange_equiv G hε {i | G.degree i = d} hz
  obtain ⟨c₀, rfl⟩ := hc
  refine ⟨_, ?_, rfl⟩
  let P := Finsupp.supported N A.zeroHomology {i | G.degree i = d}
  let L := (G.linearDWith N).comp P.subtype
  have hL : L.lTensor T c₀ = 0 := by
    rw [linearDWith_equiv G hε, LinearEquiv.map_eq_zero_iff] at hdz
    exact (LinearMap.lTensor_comp_apply _ _ _ _).trans hdz
  have hex : Function.Exact (LinearMap.ker L).subtype L := fun v =>
    ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.2⟩
  obtain ⟨c₁, rfl⟩ := (Module.Flat.lTensor_exact T (N := LinearMap.ker L) (N' := P) (f := (LinearMap.ker L).subtype) hex c₀).1 hL
  clear hL hz hdz
  induction c₁ using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using add_mem ha hb
  | tmul t v => exact Submodule.tmul_mem_baseChange_of_mem t ⟨v.1.2, v.2⟩

end DerivedGeometry.Amplitude
