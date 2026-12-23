import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.FurtherNotions.CanonicalBundle.ProjectiveLine

/-!
# A square root of the canonical bundle of the projective line

The canonical bundle of the projective line is `𝒪(-2)`, so `𝒪(-1)` is a square root of it.  This
holds over every field and needs no count of theta characteristics.

## Main results

* `ClassicalLanglands.nonempty_dual_twist_tensor_iso`: `𝒪(-m) ⊗ 𝒪(-n)` is `𝒪(-(m + n))`.
* `ClassicalLanglands.exists_root_canonicalBundle_line`: the square root.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace
open AlgebraicGeometry.Scheme (canonicalBundle)
open LanglandsStatement SatakeTheory

namespace ClassicalLanglands

variable {k : Type u} [Field k] {Y : Scheme.{u}} {f : Y ⟶ Spec (.of k)} (D : ProjectiveChartData f)

/-- The dual frames of the twisting sheaf `𝒪(m)` over the charts change by the inverses of the
`m`-th powers of the coordinates. -/
theorem exists_dual_twist_frames : ∃ v : ∀ i j : D.index, Γ(Y, D.chart i ⊓ D.chart j)ˣ, ∀ m : ℕ,
    ∃ t : ∀ i, Γ(dual (D.twist m), D.chart i),
      (∀ i, (dual (D.twist m)).IsTrivializingSection (t i)) ∧ ∀ i j,
        sectionRes _ inf_le_right (t j) = ((v i j ^ m :
          Γ(Y, D.chart i ⊓ D.chart j)ˣ) : Γ(Y, D.chart i ⊓ D.chart j)) •
            sectionRes _ inf_le_left (t i) := by
  have hr (i j : D.index) : resRing (inf_le_left : D.chart i ⊓ D.chart j ≤ _) (D.ratio i j) *
      resRing (inf_le_right : D.chart i ⊓ D.chart j ≤ _) (D.ratio j i) = 1 :=
    (D.ratio_mul i j i).trans (by rw [D.ratio_self, map_one])
  refine ⟨fun i j ↦ (Units.mkOfMulEqOne _ _ (hr i j))⁻¹, fun m ↦ ?_⟩
  obtain ⟨t, ht, hu⟩ := exists_dual_frames (M := D.twist m) (U := D.chart) (e := D.twistGenerator m)
    (u := fun i j ↦ (Units.mkOfMulEqOne _ _ (hr i j)) ^ m)
    (fun i _ h ↦ D.bijective_smul_twistGenerator m h) fun i j ↦ by
      refine (D.res_twistGenerator m inf_le_left inf_le_right).trans ?_
      rw [map_pow]
      rfl
  exact ⟨t, ht, fun i j ↦ (hu i j).trans (by rw [inv_pow])⟩

/-- `𝒪(-m) ⊗ 𝒪(-n)` is `𝒪(-(m + n))`. -/
theorem nonempty_dual_twist_tensor_iso (m n : ℕ) :
    Nonempty (tensorObj (dual (D.twist m)) (dual (D.twist n)) ≅ dual (D.twist (m + n))) := by
  obtain ⟨v, hv⟩ := exists_dual_twist_frames D
  obtain ⟨s, hs, hs'⟩ := hv m
  obtain ⟨t, ht, ht'⟩ := hv n
  obtain ⟨r, hr, hr'⟩ := hv (m + n)
  obtain ⟨φ, -⟩ := exists_iso_of_trivializingSections
    (fun x ↦ Opens.mem_iSup.1 (D.iSup_chart.ge (show x ∈ (⊤ : Y.Opens) from trivial)))
    (fun i ↦ isTrivializingSection_tmul (hs i) (ht i)) hr fun i j ↦ ⟨_, by
      rw [res_tmul, res_tmul, hs' i j, ht' i j, smul_tmul_left, tmul_smul_right, ← mul_smul,
        ← Units.val_mul, ← pow_add], hr' i j⟩
  exact ⟨φ⟩

/-- **The canonical bundle of the projective line has a square root**, the line bundle `𝒪(-1)`. -/
theorem exists_root_canonicalBundle_line (k : Type u) [Field k] :
    ∃ θ : (projectiveLine k).left.Modules, θ.IsInvertible ∧
      Nonempty (tensorObj θ θ ≅ canonicalBundle (projectiveLine k).hom) := by
  let D := projectiveSpaceChartData 1 k
  obtain ⟨a⟩ := nonempty_dual_twist_tensor_iso D 1 1
  obtain ⟨b⟩ := FurtherNotions.nonempty_canonicalBundle_projectiveLine_iso k
  obtain ⟨_, hv⟩ := exists_dual_twist_frames D
  obtain ⟨t, ht, -⟩ := hv 1
  refine ⟨dual (D.twist 1), isInvertible_of_isGenerator fun x ↦ ?_, ⟨a ≪≫ b.symm⟩⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (show x ∈ (⊤ : Opens _) from trivial))
  exact ⟨D.chart i, hi, t i, ht i⟩

end ClassicalLanglands

end
