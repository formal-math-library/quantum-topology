/-
The lips over the plane and the covers that carry sheet data.
-/
import Canon.Geometry.Manifold.GenericMap.Chambering
import Canon.Models.LipsGraphic
import Canon.Models.AnnulusNotContractible

/-!
# The unbounded chamber of the lips

The unbounded chamber of the lips in the plane lies in no member of a cover with sheet data.
-/

namespace LipsRow

open Set GenericMap LipsGraphic

/-- A point with `y₀² + y₁² > 2` is off the lips. -/
theorem not_mem_lipsLocus {z : Fin 2 → ℝ} (hz : 2 < z 0 ^ 2 + z 1 ^ 2) : z ∉ lipsLocus := by
  intro hzL
  obtain ⟨h1, h0⟩ := LipsAnnulus.lipsRegion_bound (le_of_eq hzL)
  linarith

/-- The empty chambering graph of the lips is subordinate to no cover with sheet data. -/
theorem not_isSubordinate_lips {ι : Type} {U : ι → Set (Fin 2 → ℝ)} (S : SheetData2D lips U)
    {Γ : ChamberingGraph lips} (hPΓ : Γ.skeleton 1 = ∅) : ¬ Γ.IsSubordinate U := by
  intro hsub
  have hK : ∀ z : Fin 2 → ℝ, 2 < z 0 ^ 2 + z 1 ^ 2 →
      z ∈ (univ : Set (Fin 2 → ℝ)) \
        (Γ.skeleton 1 ∪ (⋃ c, lips.curve c) ∪ ↑lips.morse ∪ ↑lips.cusp) := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    rintro (((h | h) | h) | h)
    · rw [hPΓ] at h
      exact h
    · exact not_mem_lipsLocus hz (by rw [← lips_locus]; exact Or.inl (Or.inl h))
    · exact not_mem_lipsLocus hz (by rw [← lips_locus]; exact Or.inl (Or.inr h))
    · exact not_mem_lipsLocus hz (by rw [← lips_locus]; exact Or.inr h)
  have hb : (2 : ℝ) < (![2, 0] : Fin 2 → ℝ) 0 ^ 2 + (![2, 0] : Fin 2 → ℝ) 1 ^ 2 := by
    norm_num
  obtain ⟨i, hi⟩ := hsub _ ⟨![2, 0], hK _ hb, rfl⟩
  have hout : ∀ y : Fin 2 → ℝ, 2 < y 0 ^ 2 + y 1 ^ 2 → y ∈ U i := fun y hy =>
    hi (LipsAnnulus.isPreconnected_outside.subset_connectedComponentIn hb hK hy)
  have hUo : IsOpen (U i) := by
    obtain ⟨V, hV, hUV⟩ := S.isOpen i
    rw [hUV, inter_univ]
    exact hV
  have hA : (![0, -1] : Fin 2 → ℝ) ∈ U i :=
    LipsAnnulus.mem_of_contractible hUo (S.contractible i) hout _ (by norm_num)
  have hB : (![0, 1] : Fin 2 → ℝ) ∈ U i :=
    LipsAnnulus.mem_of_contractible hUo (S.contractible i) hout _ (by norm_num)
  have hkind : lips.kindIn (U i) = .cusp 0 := by
    classical
    unfold Graphic2D.kindIn
    rw [if_pos]
    refine ⟨![0, -1], hA, ?_⟩
    show (![0, -1] : Fin 2 → ℝ) ∈ (lipsCusps : Set (Fin 2 → ℝ))
    exact (mem_lipsCusps _).2 (Or.inl rfl)
  obtain ⟨Fs, hFs, hM⟩ := S.model i
  rw [hkind] at hFs
  obtain ⟨ε, rfl⟩ := hFs
  refine not_isModelNbhd_cusp (V := prism (U i) univ) ⟨?_, mem_univ _⟩ ⟨?_, mem_univ _⟩ ε hM
  · convert hA using 1
    funext j
    fin_cases j <;> rfl
  · convert hB using 1
    funext j
    fin_cases j <;> rfl

end LipsRow
