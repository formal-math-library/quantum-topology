import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.Postnikov.Truncation

/-!
# The quotients of the squares and the stage zero

The quotient of the stage `n + 1` by the augmentation is the stage `0`, and the retraction of the
base of the square to it agrees on the cover with the truncation through the stage `n`.

## Main results

* `DerivedGeometry.exists_quotientToZero`: the isomorphism.
* `DerivedGeometry.toQuot_postnikovForget_truncation`: the two ways from the cover.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥)

/-- The quotient of the stage `n + 1` by the augmentation is the stage `0`. -/
theorem exists_quotientToZero {n : ℕ} (π : postnikov hA (n + 1) ⟶ postnikov hA 0)
    (hπ : postnikovMap hA (n + 1) ≫ π = postnikovMap hA 0) :
    ∃ ψ : commQuotient (postnikovSquareZero hA n).isDGIdeal_ann ⟶ postnikov hA 0,
      commQuotientMap (postnikovSquareZero hA n).isDGIdeal_ann ≫ ψ = π ∧
        Function.Bijective ψ.hom.toAlgHom := by
  classical
  have hπa : ∀ a, π.hom.toAlgHom ((postnikovMap hA (n + 1)).hom.toAlgHom a) =
      (postnikovMap hA 0).hom.toAlgHom a := fun a => congrArg (fun t => t.hom.toAlgHom a) hπ
  have h₁ : ∀ {i : ℤ} {x : (postnikov hA 0).obj.carrier}, i ≠ 0 →
      x ∈ (postnikov hA 0).obj.deg i → x = 0 := fun {i x} hi hx => by
    rcases lt_or_gt_of_ne hi with h | h
    · exact eq_zero_of_connective (postnikov_connective hA 0) h hx
    · exact eq_zero_of_lt_deg hA (by simpa using h) hx
  have hann : ∀ x ∈ (postnikovSquareZero hA n).ann, π.hom.toAlgHom x = 0 := fun x hx => by
    rw [← sum_support_decompose (postnikov hA (n + 1)).obj.deg x, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := component_mem_of_mem_homogeneousIdeal (augmentationDeg_le hA (n + 1))
      (show x ∈ homogeneousIdeal (augmentationDeg hA (n + 1))
        (mul_mem_augmentationDeg hA (n + 1)) (mul_mem_augmentationDeg' hA (n + 1)) from hx) i
    by_cases hi : i = 0
    · rw [augmentationDeg, if_pos hi] at h
      obtain ⟨w, hw, hw'⟩ := h
      rw [← hw', π.hom.map_d, h₁ one_ne_zero (π.hom.map_mem hw), map_zero]
    · exact h₁ hi (π.hom.map_mem (decompose (postnikov hA (n + 1)).obj.deg x i).2)
  refine ⟨desc _ π hann, commQuotientMap_desc _ _,
    (injective_iff_map_eq_zero (desc _ π hann).hom.toAlgHom).2 fun q hq => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := commQuotientMap_surjective q
    refine commQuotientMap_eq_zero_iff.2 ?_
    have hx : π.hom.toAlgHom x = 0 := hq
    rw [← sum_support_decompose (postnikov hA (n + 1)).obj.deg x]
    refine sum_mem fun i _ => ?_
    by_cases hi : i = 0
    · subst hi
      obtain ⟨a, ha, hax⟩ :=
        exists_eq_postnikovMap hA (decompose (postnikov hA (n + 1)).obj.deg x 0).2
      have h0 : (postnikovMap hA 0).hom.toAlgHom a = 0 := by
        rw [← hπa, hax, CommDGAlgCat.map_decompose, hx, decompose_zero]
        rfl
      have h := (postnikovMap_eq_zero_iff hA ha).1 h0
      rw [show postnikovDeg A 0 0 = _ from postnikovDeg_self 0] at h
      obtain ⟨c, hc, rfl⟩ := h
      rw [← hax]
      show (postnikovMap hA (n + 1)).hom.toAlgHom (A.obj.d c) ∈ homogeneousIdeal
        (augmentationDeg hA (n + 1)) (mul_mem_augmentationDeg hA (n + 1))
          (mul_mem_augmentationDeg' hA (n + 1))
      refine mem_homogeneousIdeal_of_mem (i := 0) ?_
      rw [augmentationDeg, if_pos rfl]
      exact ⟨_, (postnikovMap hA (n + 1)).hom.map_mem (by simpa using hc),
        ((postnikovMap hA (n + 1)).hom.map_d c).symm⟩
    · exact mem_ann_of_ne_zero hA hi (decompose (postnikov hA (n + 1)).obj.deg x i).2
  · obtain ⟨a, rfl⟩ := commQuotientMap_surjective (h := isDGIdeal_postnikovIdeal hA 0) y
    exact ⟨(commQuotientMap _).hom.toAlgHom ((postnikovMap hA (n + 1)).hom.toAlgHom a), hπa a⟩

/-- The truncations of the stage `n + 1` through the stage `n` and directly agree on the cover. -/
theorem toQuot_postnikovForget_truncation {n : ℕ} (ρ : postnikov hA n ⟶ postnikov hA 0)
    (π : postnikov hA (n + 1) ⟶ postnikov hA 0) (hρπ : postnikovStep hA n ≫ ρ = π)
    (ψ : commQuotient (postnikovSquareZero hA n).isDGIdeal_ann ⟶ postnikov hA 0)
    (hψ : commQuotientMap (postnikovSquareZero hA n).isDGIdeal_ann ≫ ψ = π) :
    (postnikovSquareZero hA n).toQuot ≫ postnikovForget hA n ≫ ρ =
      (postnikovSquareZero hA n).toBase ≫ (postnikovSquareZero hA n).baseRetraction ≫ ψ := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun c => ?_))
  exact (congrArg (fun t => t.hom.toAlgHom ((postnikovSquareZero hA n).coverVal c).fst) hρπ).trans
    (congrArg (fun t => t.hom.toAlgHom ((postnikovSquareZero hA n).coverVal c).fst) hψ).symm

end DerivedGeometry

end
