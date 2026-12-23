/-
Lemmas only: the homology of the parts of two signed copies of a complex.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.FilteredMatching
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.FingerDoubling

/-!
# Two signed copies of a complex

Let the basis of an endomorphism consist of two copies of another basis with no entries between
them, and let its entries on each copy be those of an endomorphism of the second basis, up to signs
of the vectors.  Then the homology of every part is a product.

## Main results

* `ComparisonTheorems.HatHomology.nonempty_partHomology_prod_equiv`: the product.
-/

open Set Finsupp Function
open FarFloer.Sutured (restrictMap restrictMap_single)

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {X Y : Type*} {d : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)} {d' : (Y →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ)}
  {ι : Bool → X → Y} {T : Set Y} {M : Y → ℤ}

/-- **Two signed copies.**  The homology of a part is the product of those of the parts of the
copies. -/
theorem nonempty_partHomology_prod_equiv (hι : ∀ i, Injective (ι i))
    (hdisj : ∀ x y, ι true x ≠ ι false y) (hcover : ∀ y, ∃ i x, ι i x = y) (σ : Bool → X → ℤˣ)
    (hin : ∀ i x y, ι i x ∈ T → ι i y ∈ T →
      d' (single (ι i x) 1) (ι i y) = (σ i x * σ i y : ℤˣ) * d (single x 1) y)
    (hout : ∀ i x y, d' (single (ι i x) 1) (ι (!i) y) = 0)
    (hM : ∀ x ∈ T, ∀ y ∈ T, d' (single x 1) y ≠ 0 → M y = M x - 1) (n : ℤ) :
    Nonempty (partHomology d' T M n ≃+
      partHomology d (ι true ⁻¹' T) (M ∘ ι true) n ×
        partHomology d (ι false ⁻¹' T) (M ∘ ι false) n) := by
  set δ := restrictMap T T d'
  let B : Bool → ℤ → Set ↥T := fun i e => {y | y.1 ∈ range (ι i) ∧ M y = e}
  have hne : ∀ i x y, ι i x ≠ ι (!i) y := fun i x y => by
    cases i
    exacts [(hdisj y x).symm, hdisj x y]
  have hB : ∀ i e, ∀ v ∈ supported ℤ ℤ (B i e), δ v ∈ supported ℤ ℤ (B i (e - 1)) := by
    intro i e v hv
    have hle : supported ℤ ℤ (B i e) ≤ (supported ℤ ℤ (B i (e - 1))).comap δ := by
      nth_rw 1 [supported_eq_span_single]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨_, hx⟩, ⟨⟨x, rfl⟩, he⟩, rfl⟩
      refine (mem_supported' ℤ _).2 fun ⟨y, hy⟩ hyB => ?_
      rw [restrictMap_single]
      by_contra h0
      refine hyB ⟨?_, ?_⟩
      · obtain ⟨k, z, rfl⟩ := hcover y
        rcases Bool.eq_or_eq_not k i with rfl | rfl
        · exact mem_range_self z
        · exact absurd (hout i x z) h0
      · exact (hM _ hx _ hy h0).trans (congrArg (· - 1) he)
    exact hle hv
  obtain ⟨e⟩ := nonempty_supportedHomology_equiv_prod (B := B true) (N := B false) (D := δ)
    (fun e => Set.disjoint_left.2 fun y ⟨⟨x, hx⟩, _⟩ ⟨⟨x', hx'⟩, _⟩ =>
      hdisj x x' (hx.trans hx'.symm)) (hB true) (hB false) n
  have hunion : ∀ e, B true e ∪ B false e = {y : ↥T | M y = e} := fun e => by
    ext y
    obtain ⟨i, x, hx⟩ := hcover y
    refine ⟨fun h => h.elim And.right And.right, fun h => ?_⟩
    cases i
    exacts [Or.inr ⟨⟨x, hx⟩, h⟩, Or.inl ⟨⟨x, hx⟩, h⟩]
  rw [hunion, hunion] at e
  have hcopy : ∀ i, Nonempty (partHomology d (ι i ⁻¹' T) (M ∘ ι i) n ≃+
      supportedHomology δ (B i n) (B i (n + 1))) := fun i => by
    let j : ↥(ι i ⁻¹' T) → ↥T := fun x => ⟨ι i x, x.2⟩
    have hj : ∀ e, j '' {x | (M ∘ ι i) x = e} = B i e := fun e => by
      ext ⟨y, hy⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, h⟩
        obtain rfl : ι i x = y := congrArg Subtype.val h
        exact ⟨mem_range_self _, hx⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨⟨x, hy⟩, hx, rfl⟩
    have f := FarFloer.Signs.nonempty_supportedHomology_addEquiv_signedCopy
      (restrictMap (ι i ⁻¹' T) (ι i ⁻¹' T) d) δ (ι := j)
      (fun x y h => Subtype.ext (hι i (congrArg Subtype.val h))) (fun x => σ i x)
      (fun x y => by
        rw [restrictMap_single, restrictMap_single]
        exact hin i x y x.2 y.2) (fun x y hy => by
        rw [restrictMap_single]
        obtain ⟨k, z, hz⟩ := hcover y
        rw [← hz]
        rcases Bool.eq_or_eq_not k i with rfl | rfl
        · exact absurd ⟨⟨z, show ι k z ∈ T from hz ▸ y.2⟩, Subtype.ext hz⟩ hy
        · exact hout i x z) {x | (M ∘ ι i) x = n} {x | (M ∘ ι i) x = n + 1}
    rwa [hj, hj] at f
  exact ⟨e.symm.toAddEquiv.trans (AddEquiv.prodCongr (hcopy true).some.symm
    (hcopy false).some.symm)⟩

end ComparisonTheorems.HatHomology

end
