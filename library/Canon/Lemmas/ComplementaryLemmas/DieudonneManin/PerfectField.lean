/-
The slope decomposition of isocrystals over a perfect field.
-/
import Canon.Lemmas.ComplementaryLemmas.DieudonneManin.Descent
import Canon.Lemmas.ComplementaryLemmas.DieudonneManin.Isocrystal
import Mathlib.FieldTheory.Galois.Infinite

/-!
# The slope decomposition over a perfect field

Let `k` be a perfect field of characteristic `p` with algebraic closure `k'`, and let `V` be the
scalar extension of an isocrystal `D` over `k` to `k'`. The vectors of `D` that lie in the part of
slope `α` of `V` span that part, and `D` is the direct sum of these spaces.

## Main results

* `ComplementaryLemmas.span_image_slope_eq`: the part of slope `α` descends to `D`.
* `ComplementaryLemmas.isInternal_slope_of_perfect`: the slope decomposition of `D`.
-/

set_option backward.isDefEq.respectTransparency.types false

open Module WittVector
open scoped Isocrystal

noncomputable section

namespace ComplementaryLemmas

variable (p : ℕ) [hp : Fact p.Prime] {k k' : Type*} [Field k] [Field k'] [CharP k' p] [Algebra k k']

/-- The action of an automorphism of the residue field on the fraction field of the Witt vectors. -/
def galoisMap (g : Gal(k'/k)) : K(p, k') →+* K(p, k') :=
  IsFractionRing.map (WittVector.map_injective (p := p) (g : k' →+* k') g.injective)

/-- The action of an automorphism on Witt vectors. -/
theorem galoisMap_algebraMap (g : Gal(k'/k)) (w : WittVector p k') :
    galoisMap p g (algebraMap _ K(p, k') w) =
      algebraMap _ K(p, k') (WittVector.map (g : k' →+* k') w) :=
  IsLocalization.map_eq (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (WittVector.map_injective (p := p) (g : k' →+* k') g.injective)) w

/-- The action of an automorphism commutes with the Frobenius. -/
theorem galoisMap_frobenius [PerfectRing k' p] (g : Gal(k'/k)) (x : K(p, k')) :
    galoisMap p g (φ(p, k') x) = φ(p, k') (galoisMap p g x) := by
  have hφ : ∀ w, φ(p, k') (algebraMap (WittVector p k') _ w) = algebraMap _ _
    (WittVector.frobenius w) := (wittFractionLift p k').σ_algebraMap
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (WittVector p k'))
    (j := (galoisMap p g).comp φ(p, k')) (k := φ(p, k').comp (galoisMap p g))
    (RingHom.ext fun w => ?_)) x
  simp only [RingHom.comp_apply, hφ, galoisMap_algebraMap]
  congr 1
  ext n
  simp [coeff_frobenius_charP]

variable {p} {j : K(p, k) →+* K(p, k')}
  (hj : ∀ w, j (algebraMap (WittVector p k) _ w) =
    algebraMap (WittVector p k') _ (WittVector.map (algebraMap k k') w))

include hj in
/-- Elements that come from the Witt vectors over `k` are invariant. -/
theorem galoisMap_apply (g : Gal(k'/k)) (x : K(p, k)) : galoisMap p g (j x) = j x := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (WittVector p k))
    (j := (galoisMap p g).comp j) (k := j) (RingHom.ext fun w => ?_)) x
  simp only [RingHom.comp_apply, hj, galoisMap_algebraMap]
  congr 1
  ext n
  simp

variable [CharP k p] [PerfectRing k p] [IsAlgClosed k'] {D V n : Type*} [AddCommGroup D]
  [WittVector.Isocrystal p k D] [AddCommGroup V] [WittVector.Isocrystal p k' V] [Finite n]
  {e : D →ₛₗ[j] V} (he : ∀ d, e (Isocrystal.frobenius p k d) = Isocrystal.frobenius p k' (e d))
  {b : Basis n K(p, k) D} {b' : Basis n K(p, k') V} (hb : ∀ i, e (b i) = b' i)

include hj hb

/-- The vectors of `D` are invariant. -/
theorem coordMap_galoisMap_apply (g : Gal(k'/k)) (d : D) :
    coordMap b' (galoisMap p g) (e d) = e d :=
  b'.ext_elem fun i => by rw [repr_coordMap, repr_apply_of_basis hb, galoisMap_apply hj]

include he in
/-- The action of the automorphisms on `V` commutes with the Frobenius. -/
theorem coordMap_frobenius (g : Gal(k'/k)) (x : V) :
    coordMap b' (galoisMap p g) (Isocrystal.frobenius p k' x) =
      Isocrystal.frobenius p k' (coordMap b' (galoisMap p g) x) := by
  have := Fintype.ofFinite n
  rw [← b'.sum_repr x]
  simp only [map_sum, map_smulₛₗ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordMap_basis, ← hb, ← he, coordMap_galoisMap_apply hj hb, galoisMap_frobenius]

variable [Algebra.IsAlgebraic k k']

omit hb in
/-- For perfect `k` the invariant elements come from the Witt vectors over `k`. -/
theorem exists_apply_eq {x : K(p, k')} (hx : ∀ g : Gal(k'/k), galoisMap p g x = x) :
    ∃ y, j y = x := by
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [map_zero, hx0]⟩
  have : PerfectField k := PerfectRing.toPerfectField k p
  have : Normal k k' := by
    have : IsAlgClosure k k' := ⟨inferInstance, inferInstance⟩
    infer_instance
  have : IsGalois k k' := ⟨⟩
  obtain ⟨m, u, -, rfl⟩ := (wittFractionLift p k').exists_eq x hx0
  have hP : algebraMap (WittVector p k') K(p, k') (wittFrobeniusLift p k').π = p := map_natCast _ p
  have hp0 : (p : K(p, k')) ≠ 0 := by
    rw [← hP]
    exact (map_ne_zero_iff _ (wittFractionLift p k').injective).2 (wittFractionLift p k').π_ne_zero
  rw [hP] at hx ⊢
  have hu : ∀ g : Gal(k'/k), WittVector.map (g : k' →+* k') u = u := fun g => by
    have h := hx g
    rw [map_mul, map_zpow₀, map_natCast, galoisMap_algebraMap] at h
    exact (wittFractionLift p k').injective (mul_right_cancel₀ (zpow_ne_zero m hp0) h)
  choose y hy using fun n => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k)
    (u.coeff n)).2 fun g => by simpa using congrArg (fun w => WittVector.coeff w n) (hu g)
  refine ⟨algebraMap _ _ (WittVector.mk p y) * (p : K(p, k)) ^ m, ?_⟩
  rw [map_mul, map_zpow₀, map_natCast, hj]
  congr 2
  ext n
  simp [hy]

/-- The invariant vectors of `V` come from `D`. -/
theorem exists_apply_eq_of_forall {x : V}
    (hx : ∀ (g : Gal(k'/k)) i, galoisMap p g (b'.repr x i) = b'.repr x i) : ∃ d, e d = x := by
  have := Fintype.ofFinite n
  choose y hy using fun i => exists_apply_eq hj fun g => hx g i
  refine ⟨∑ i, y i • b i, b'.ext_elem fun i => ?_⟩
  rw [repr_apply_of_basis hb, b.repr_sum_self, hy]

include he

/-- Let `V` be the scalar extension of an isocrystal `D` from a perfect field to its algebraic
closure. The vectors of `D` in the part of slope `α` of `V` span that part. -/
theorem span_image_slope_eq (α : ℚ) {S : Submodule K(p, k) D} (hS : ∀ d, d ∈ S ↔
      e d ∈ Submodule.span K(p, k') {x : V |
        (⇑(Isocrystal.frobenius p k' (V := V)))^[α.den] x = (p : K(p, k')) ^ α.num • x}) :
    Submodule.span K(p, k') (e '' S) = Submodule.span K(p, k') {x : V |
      (⇑(Isocrystal.frobenius p k' (V := V)))^[α.den] x = (p : K(p, k')) ^ α.num • x} := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨d, hd, rfl⟩
    exact (hS d).1 hd
  set U := Submodule.span K(p, k') {x : V |
    (⇑(Isocrystal.frobenius p k' (V := V)))^[α.den] x = (p : K(p, k')) ^ α.num • x} with hU
  have hstable : ∀ g : Gal(k'/k), ∀ x ∈ U, coordMap b' (galoisMap p g) x ∈ U := fun g =>
    show U ≤ U.comap (coordMap b' (galoisMap p g)) from Submodule.span_le.2 fun x hx => by
      have h : Function.Commute (coordMap b' (galoisMap p g))
        (Isocrystal.frobenius p k' (V := V)) := coordMap_frobenius hj he hb g
      refine Submodule.subset_span ?_
      rw [Set.mem_ofPred_eq] at hx ⊢
      rw [← (h.iterate_right α.den).eq, hx, map_smulₛₗ, map_zpow₀, map_natCast]
  refine (span_invariant_eq b' _ hstable).symm.le.trans (Submodule.span_le.2 ?_)
  rintro x ⟨hx, hfix⟩
  obtain ⟨d, rfl⟩ := exists_apply_eq_of_forall hj hb hfix
  exact Submodule.subset_span ⟨d, (hS d).2 hx, rfl⟩

/-- Let `V` be the scalar extension of an isocrystal `D` from a perfect field to its algebraic
closure. Then `D` is the direct sum, over the rational numbers `α`, of its intersections with the
parts of slope `α` of `V`. -/
theorem isInternal_slope_of_perfect {S : ℚ → Submodule K(p, k) D} (hS : ∀ α d, d ∈ S α ↔
      e d ∈ Submodule.span K(p, k') {x : V |
        (⇑(Isocrystal.frobenius p k' (V := V)))^[α.den] x = (p : K(p, k')) ^ α.num • x}) :
    DirectSum.IsInternal S := by
  have hfin : FiniteDimensional K(p, k') V := b'.finiteDimensional_of_finite
  obtain ⟨hind, htop⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (isInternal_span_slope p k' V)
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_def.2 fun α => Submodule.disjoint_def.2 fun d hd hd' => ?_, ?_⟩
  · have h1 : ⨆ β, ⨆ _ : β ≠ α, S β ≤ (⨆ β, ⨆ _ : β ≠ α, Submodule.span K(p, k') {x : V |
        (⇑(Isocrystal.frobenius p k' (V := V)))^[β.den] x =
          (p : K(p, k')) ^ β.num • x}).comap e :=
      iSup₂_le fun β hβ d hd => Submodule.mem_iSup_of_mem β
        (Submodule.mem_iSup_of_mem hβ ((hS β d).1 hd))
    have h2 : e d = 0 := Submodule.disjoint_def.1 (iSupIndep_def.1 hind α) _ ((hS α d).1 hd)
      (h1 hd')
    refine b.ext_elem fun i => j.injective ?_
    rw [← repr_apply_of_basis hb, h2, map_zero, map_zero, Finsupp.zero_apply, Finsupp.zero_apply,
      map_zero]
  · by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let f' : V →ₗ[K(p, k')] K(p, k') := b'.constr ℕ fun i => j (f (b i))
    have hf' : ∀ d, f' (e d) = j (f d) := fun d => by
      have := Fintype.ofFinite n
      conv_rhs => rw [← b.sum_repr d]
      simp only [f', Basis.constr_apply_fintype, Basis.equivFun_apply, repr_apply_of_basis hb,
        map_sum, map_smul, smul_eq_mul, map_mul]
    have hker : ⊤ ≤ LinearMap.ker f' := by
      rw [← htop]
      refine iSup_le fun α => (span_image_slope_eq hj he hb α (hS α)).symm.le.trans
        (Submodule.span_le.2 ?_)
      rintro _ ⟨d, hd, rfl⟩
      have h0 : f d = 0 := hf (Submodule.mem_iSup_of_mem α hd)
      rw [SetLike.mem_coe, LinearMap.mem_ker, hf', h0, map_zero]
    refine hf0 (b.ext fun i => j.injective ?_)
    rw [← hf', LinearMap.zero_apply, map_zero]
    exact hker trivial

end ComplementaryLemmas
