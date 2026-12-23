/-
Two pictures of a wall model give one map.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LoopModel
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.GluingSplit
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureSplit

/-!
# Pictures of a wall model give one map

The bordism is cut into a collar of the incoming end with the pushed slabs of all sheets, and the
rest.  Two pictures have the same straight lines in the rest, and in each slab fillings of one
double, whose vector does not depend on the network.

## Main results

* `FieldTheoryResults.RTDefect.map_eq_of_fillingVector_eq`: the cutting argument.
* `FieldTheoryResults.RTDefect.IsPicture.map_eq`: two pictures give one map.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

section

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}
  {M : WallModel k P P' V}

/-- **The cutting argument.**  Two pictures with straight ends give one map as soon as, in the
doubles of the first, the fillings carried by the networks of each give one vector. -/
theorem map_eq_of_fillingVector_eq (Z : RTTheory k θ d)
    {G G' : CobordismGraph (S := P.marked true) (S' := P'.marked false) V}
    {D D' : ∀ a, Double (M.sheet a)} {N N' : ∀ a, Network (M.sheet a)}
    (hP : IsPictureBy M G.figure D N) (hP' : IsPictureBy M G'.figure D' N') {c₀ : ℝ}
    (hG : IsStraightAtEnds M G.figure c₀) (hG' : IsStraightAtEnds M G'.figure c₀)
    (hvec : ∀ a, ∀ B B' : DecoratedCobordism DecoratedSurface.empty (D a).surface,
      FRS.IsCarried (D a) (N a) B → FRS.IsCarried (D a) (N' a) B' →
        fillingVector Z.map Z.unit B = fillingVector Z.map Z.unit B') (n : ℤ) :
    Z.map (⟨V, G, n⟩ : DecoratedCobordism (P.marked true) (P'.marked false)) =
      Z.map (⟨V, G', n⟩ : DecoratedCobordism (P.marked true) (P'.marked false)) := by
  obtain ⟨L, E, Cc, J, j₂, T, T', T₂, -, -, hgl, h, h', -, hZ⟩ :=
    exists_pictureSplit hP hP' hG hG'
  obtain ⟨n₂, hglue⟩ := exists_isGluing_of_split (S := P.marked true) (L := L)
    (S' := P'.marked false) hgl n
  exact ((Z.isGraphTQFT.1.map_comp _ _ _
    (hglue T T₂ G h.fst_left h.fst_right h.snd_eq h.seam)).trans
      (congrArg (CategoryStruct.comp · _) (hZ Z hvec))).trans
        (Z.isGraphTQFT.1.map_comp _ _ _
          (hglue T' T₂ G' h'.fst_left h'.fst_right h'.snd_eq h'.seam)).symm

end

section

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  {S S' : BordismB.ExtendedSurface} {P : CircleModel θ S} {P' : CircleModel θ S'}
  {V : BordismB S.surface S'.surface}

/-- **Two pictures of one wall model give one map.** -/
theorem IsPicture.map_eq (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ d) {M : WallModel k P P' V}
    {G G' : CobordismGraph (S := P.marked true) (S' := P'.marked false) V}
    (hG : M.IsPicture G) (hG' : M.IsPicture G') (n : ℤ) :
    Z.map (⟨V, G, n⟩ : DecoratedCobordism (P.marked true) (P'.marked false)) =
      Z.map (⟨V, G', n⟩ : DecoratedCobordism (P.marked true) (P'.marked false)) := by
  obtain ⟨D, N, hN, hfig⟩ := hG
  obtain ⟨D', N', hN', hfig'⟩ := hG'
  obtain ⟨c₁, hc₁, h₁⟩ := exists_isStraightAtEnds M G
  obtain ⟨c₂, hc₂, h₂⟩ := exists_isStraightAtEnds M G'
  have : ∀ a, IsEmpty (M.sheet a).Bulk := fun a => (M.isWallSheet a).isEmpty_bulk
  refine map_eq_of_fillingVector_eq Z (D := D) (D' := D') (N := N) (N' := N')
    ⟨fun a => isNearlyFRS_of_isFRS (hN a).1 (M.isWallSheet a).positive, hfig⟩
    ⟨fun a => isNearlyFRS_of_isFRS (hN' a).1 (M.isWallSheet a).positive, hfig'⟩
    (h₁ (min c₁ c₂) ⟨lt_min hc₁ hc₂, min_le_left _ _⟩)
    (h₂ (min c₁ c₂) ⟨lt_min hc₁ hc₂, min_le_right _ _⟩) (fun a B B' hB hB' => ?_) n
  obtain ⟨Q, hQ⟩ := exists_normalModel_of_wideLoops Z hθ hd (D a)
    fun _ _ _ _ b => isEmptyElim b
  exact hQ.fillingVector_eq Z hθ hd (M.algebra a).symmetric (M.algebra a).separable
    (isFRSCobordism_iff.2 ⟨_, (hN a).1, hB⟩)
    (isFRSCobordism_iff.2 ⟨_, isFRS_of_isEmpty_bulk (hN' a).1 (D a), hB'⟩)

end

end FieldTheoryResults.RTDefect

end
