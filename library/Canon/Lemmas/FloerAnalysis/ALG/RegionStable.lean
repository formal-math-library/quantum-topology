/-
The complexes of the surgery formula for large and for very negative labels.
-/
import Canon.KnotFloer.MappingCone

/-!
# The regions of the surgery formula outside a window of labels

* `regionBasis_aRegion_eq_of_le`: for `s` at least every Alexander grading `A⁺ₛ` is `B⁺`, and `vₛ`
  is the identification of bases (`verticalMap_eq`).
* `regionBasis_aRegion_eq_of_ge`: for `s` at most every Alexander grading `A⁺ₛ` is `C{j ≥ s}`,
  and the map `U ^ s` to `C{j ≥ 0}` in `hₛ` is an identification of bases (`shift_projection_eq`).
-/

namespace FloerAnalysis.RegionStable

open KnotFloer Finsupp

variable {G : Type*} {A : G → ℤ} {s : ℤ}

/-- For `s` at least every Alexander grading `A⁺ₛ` and `B⁺` have the same basis elements. -/
theorem regionBasis_aRegion_eq_of_le (h : ∀ x, A x ≤ s) :
    regionBasis A (aRegion s) = regionBasis A bRegion := by
  ext ⟨x, i⟩
  have hx := h x
  simp only [regionBasis, aRegion, bRegion, Set.mem_ofPred_eq, le_max_iff]
  omega

/-- For `s` at most every Alexander grading the basis elements of `A⁺ₛ` are those with
`j ≥ s`. -/
theorem regionBasis_aRegion_eq_of_ge (h : ∀ x, s ≤ A x) :
    regionBasis A (aRegion s) = regionBasis A {p | s ≤ p.2} := by
  ext ⟨x, i⟩
  have hx := h x
  simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff]
  omega

/-- A relabelling that restricts to a bijection of two sets of basis elements induces that
identification. -/
theorem projection_mapDomain_eq {P Q : Set (G × ℤ)} (σ : G × ℤ → G × ℤ)
    (e : P ≃ Q) (he : ∀ p, (e p : G × ℤ) = σ p) :
    projection (lmapDomain (ZMod 2) (ZMod 2) σ) P Q =
      (Finsupp.domLCongr e : (P →₀ ZMod 2) ≃ₗ[ZMod 2] (Q →₀ ZMod 2)).toLinearMap := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  refine Finsupp.ext fun q => ?_
  simp [projection, lsubtypeDomain, subtypeDomain_apply, ← he,
    Finsupp.single_apply_left Subtype.val_injective]

/-- For `s` at least every Alexander grading `vₛ` identifies the bases. -/
theorem verticalMap_eq {C : KnotComplex G} (h : ∀ x, C.alexander x ≤ s) :
    (verticalMap C s).1 = (Finsupp.domLCongr (Equiv.setCongr (regionBasis_aRegion_eq_of_le h)) :
      (aComplex C s).Chain ≃ₗ[ZMod 2] (bComplex C).Chain).toLinearMap := by
  rw [← projection_mapDomain_eq id (Equiv.setCongr (regionBasis_aRegion_eq_of_le h)) fun _ => rfl,
    Finsupp.lmapDomain_id]
  rfl

/-- For `s` at most every Alexander grading, multiplication by `U ^ s` identifies the basis of
`A⁺ₛ` with that of `C{j ≥ 0}`. -/
def shiftEquiv (h : ∀ x, s ≤ A x) :
    regionBasis A (aRegion s) ≃ regionBasis A bRegion' where
  toFun p := ⟨(p.1.1, p.1.2 - s), by
    have hp : p.1 ∈ regionBasis A {q | s ≤ q.2} := regionBasis_aRegion_eq_of_ge h ▸ p.2
    simp only [regionBasis, bRegion', Set.mem_ofPred_eq] at hp ⊢
    omega⟩
  invFun q := ⟨(q.1.1, q.1.2 + s), by
    have hq : q.1 ∈ regionBasis A bRegion' := q.2
    rw [regionBasis_aRegion_eq_of_ge h]
    simp only [regionBasis, bRegion', Set.mem_ofPred_eq] at hq ⊢
    omega⟩
  left_inv p := by simp
  right_inv q := by simp

/-- For `s` at most every Alexander grading the map `U ^ s` from `A⁺ₛ` to `C{j ≥ 0}` is the
identification of bases. -/
theorem shift_projection_eq (h : ∀ x, s ≤ A x) :
    projection (infinityShift G s) (regionBasis A (aRegion s)) (regionBasis A bRegion') =
      (Finsupp.domLCongr (shiftEquiv h) : _ ≃ₗ[ZMod 2] _).toLinearMap :=
  projection_mapDomain_eq _ (shiftEquiv h) fun _ => rfl

end FloerAnalysis.RegionStable
