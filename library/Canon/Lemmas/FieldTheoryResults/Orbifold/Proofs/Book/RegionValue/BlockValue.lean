/-
A diagram on the reference moved to a region, with the conjugate value.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlockPath
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LabelsMoved

/-!
# The value of a block

A diagram between the strands of the reference of a region at the seam goes along the path to the
region to a diagram between the strands of the region in the fan coordinate.  Its value is the
value at the reference conjugated by one reordering, which depends on the number of slots alone.

## Main definitions

* `FieldTheoryResults.Orbifold.regionFactor`: colours and directions of the strands of a region.

## Main results

* `FieldTheoryResults.Orbifold.pageFactor_regionEmb`: they do not depend on the place of the region.
* `FieldTheoryResults.Orbifold.exists_seamOrder`: the order of the reference at the seam.
* `FieldTheoryResults.Orbifold.exists_blockMoved`: the moved diagram and its value.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand rowTable rowClockwise)
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ} {C : Type u}

/-- The colours and directions of the strands of a region whose slots have the colours `sl`. -/
def regionFactor (X : C) (sl : Fin g → C) : RegionStrand g → C × Bool :=
  pageFactor X sl ∘ regionEmb (zero_add g).le

/-- **They are those of the strands of the row** at every place of the region. -/
theorem pageFactor_regionEmb (h : a + g ≤ n) (X : C) (sl : Fin n → C) (y : RegionStrand g) :
    pageFactor X sl (regionEmb h y) = regionFactor X (fun k : Fin g => sl ⟨a + k, by omega⟩) y := by
  rcases y with (⟨k, b⟩ | ⟨k, b⟩) | k <;>
    simp [regionFactor, pageFactor, regionEmb, regionTri, rowTable, rowClockwise]

/-- The regions have injective maps of strands. -/
theorem regionEmb_injective (h : a + g ≤ n) : Function.Injective (regionEmb h) :=
  Sum.map_injective.2 ⟨regionTri_injective h, fun i j e => Fin.ext (by simpa [Fin.ext_iff] using e)⟩

/-- **The order of the reference at the seam**, joined to the order of the sweep. -/
theorem exists_seamOrder (h₀ : 1 + g ≤ g + 2) : ∃ l : List (RegionStrand g),
    l.Pairwise (fun y y' => (seamPlace (g + 2) (regionEmb h₀ y)).2 <
      (seamPlace (g + 2) (regionEmb h₀ y')).2) ∧ (∀ y, y ∈ l) ∧
    LayerPath (fun y => (sweepBlock (regionEmb h₀ y)).val) l (regionOrder g) := by
  classical
  let f := fun y : RegionStrand g => (seamPlace (g + 2) (regionEmb h₀ y)).2
  have hf : ∀ y y', f y = f y' → y = y' := fun y y' e => regionEmb_injective h₀
    (seamPlace_injective _ (Prod.ext (by simp [seamPlace]) e))
  let l := (Finset.univ : Finset (RegionStrand g)).toList.mergeSort fun y y' => decide (f y ≤ f y')
  have hl : l.Pairwise fun y y' => f y < f y' := by
    have hle : l.Pairwise fun y y' => decide (f y ≤ f y') = true :=
      List.pairwise_mergeSort (fun a b c h h' => by
        simp only [decide_eq_true_eq] at h h' ⊢; exact h.trans h')
        (fun a b => by simpa using le_total (f a) (f b)) _
    have hnd : l.Pairwise fun y y' => y ≠ y' :=
      ((List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _))
    exact (hle.and hnd).imp fun {y y'} e =>
      lt_of_le_of_ne (of_decide_eq_true e.1) fun he => e.2 (hf _ _ he)
  have hmem : ∀ y, y ∈ l := fun y => List.mem_mergeSort.2 (Finset.mem_toList.2 (Finset.mem_univ y))
  refine ⟨l, hl, hmem, LayerPath.of_filter_eq fun i => ?_⟩
  have hord : ((regionOrder g).filter fun y => (sweepBlock (regionEmb h₀ y)).val == i).Pairwise
      fun y y' => f y < f y' := by
    have hseg := (List.pairwise_map.1 (pairwise_regionOrder h₀)).filter
      (fun y => (sweepBlock (regionEmb h₀ y)).val == i)
    refine hseg.imp_of_mem fun {y y'} hy hy' e => seamPlace_lt_of_segPlace_lt ?_ e
    have e₁ : (sweepBlock (regionEmb h₀ y)).val = i := by simpa using (List.mem_filter.1 hy).2
    have e₂ : (sweepBlock (regionEmb h₀ y')).val = i := by simpa using (List.mem_filter.1 hy').2
    have := segDepth_le_two (regionEmb h₀ y)
    have := segDepth_le_two (regionEmb h₀ y')
    simp only [sweepBlock] at e₁ e₂
    omega
  have : Std.Irrefl fun y y' : RegionStrand g => f y < f y' := ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm fun y y' : RegionStrand g => f y < f y' :=
    ⟨fun _ _ h₁ h₂ => absurd h₂ h₁.not_gt⟩
  refine (hl.filter _).eq_of_mem_iff hord fun y => ?_
  simp [List.mem_filter, hmem, mem_regionOrder]

variable [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A diagram of the reference moved to a region** has the value of the reference conjugated by
the reordering of the reference at the seam to the order of the sweep. -/
theorem exists_blockMoved (hθ : TensorCat.IsRibbon θ) {h₀ : 1 + g ≤ g + 2} (h : a + g ≤ n)
    {U : Set (ℝ × ℝ)} {P : ℝ → ℝ × ℝ → ℝ × ℝ} (hP : IsPlanePath U P)
    (hend : ∀ y, seamPlace (g + 2) (regionEmb h₀ y) ∈ U ∧
      (∀ t, 0 < (fderiv ℝ (P t) (seamPlace (g + 2) (regionEmb h₀ y)) (1, 0)).1) ∧
      P 1 (seamPlace (g + 2) (regionEmb h₀ y)) = (1 / 2, fanPlace n (regionEmb h y)) ∧
      (fderiv ℝ (P 1) (seamPlace (g + 2) (regionEmb h₀ y)) (1, 0)).2 = 0)
    (hlay : ∀ t y y', y ≠ y' →
      (P t (seamPlace (g + 2) (regionEmb h₀ y))).2 =
        (P t (seamPlace (g + 2) (regionEmb h₀ y'))).2 →
      segDepth n (regionEmb h y) ≠ segDepth n (regionEmb h y') ∧
        (segDepth n (regionEmb h y) < segDepth n (regionEmb h y') →
          (P t (seamPlace (g + 2) (regionEmb h₀ y))).1 <
            (P t (seamPlace (g + 2) (regionEmb h₀ y'))).1))
    (X : C) (slN : Fin n → C) {sl : Fin g → C} (hsl : ∀ k : Fin g, slN ⟨a + k, by omega⟩ = sl k)
    {A : Boundary C} (hA : A.IsCentred)
    (hAp : A.pts = range fun y =>
      (seamPlace (g + 2) (regionEmb h₀ y), ((1 : ℝ), (0 : ℝ)), regionFactor X sl y))
    (D : Diagram A A) (hD : ∀ p ∈ D.support, ((p.1, p.2.1) : ℝ × ℝ) ∈ U) {l : List (RegionStrand g)}
    (hl : l.Pairwise fun y y' => (seamPlace (g + 2) (regionEmb h₀ y)).2 <
      (seamPlace (g + 2) (regionEmb h₀ y')).2) (hlm : ∀ y, y ∈ l)
    (hp : LayerPath (fun y => (sweepBlock (regionEmb h₀ y)).val) l (regionOrder g))
    (eA : A.colWord.map signedObj = l.map (labelLetter (regionFactor X sl))) :
    ∃ D' : Diagram (fanBoundary (pageFactor X slN) (regionEmb h))
        (fanBoundary (pageFactor X slN) (regionEmb h)),
      D'.figure = D.figure.map (planeLift (P 1)) ∧
      ∀ e₁ : (fanBoundary (pageFactor X slN) (regionEmb h)).colWord.map signedObj =
          (regionOrder g).map (labelLetter (regionFactor X sl)),
        ((Boundary.evalObjIso A ≪≫ signedIso (labelLetter (regionFactor X sl)) eA).inv ≫
            D.presentedVal hθ hA hA ≫
              (Boundary.evalObjIso A ≪≫ signedIso (labelLetter (regionFactor X sl)) eA).hom) ≫
            layerMap (labelLetter (regionFactor X sl)) hp =
          layerMap (labelLetter (regionFactor X sl)) hp ≫
            ((Boundary.evalObjIso (fanBoundary (pageFactor X slN) (regionEmb h)) ≪≫
                signedIso (labelLetter (regionFactor X sl)) e₁).inv ≫
              D'.presentedVal hθ (isCentred_fanBoundary _ _) (isCentred_fanBoundary _ _) ≫
              (Boundary.evalObjIso (fanBoundary (pageFactor X slN) (regionEmb h)) ≪≫
                signedIso (labelLetter (regionFactor X sl)) e₁).hom) := by
  classical
  obtain rfl : (fun k : Fin g => slN ⟨a + k, by omega⟩) = sl := funext hsl
  have hp0 : ∀ y, seamPlace (g + 2) (regionEmb h₀ y) =
      ((1 / 2 : ℝ), (seamPlace (g + 2) (regionEmb h₀ y)).2) := fun y => by simp [seamPlace]
  refine hP.exists_labelsMoved hθ (regionFactor X fun k : Fin g => slN ⟨a + k, by omega⟩)
    (fun y => (sweepBlock (regionEmb h₀ y)).val)
    (place := fun y => (seamPlace (g + 2) (regionEmb h₀ y)).2)
    (place₁ := fun y => fanPlace n (regionEmb h y)) hA (isCentred_fanBoundary _ _) ?_ ?_ ?_ ?_
    hl hlm ((List.pairwise_map.1 (pairwise_regionOrder h)).imp fanPlace_lt) mem_regionOrder hp D hD
    |>.imp fun D' hD' => ⟨hD'.1, hD'.2 eA⟩
  · simpa only [← hp0] using hAp
  · simp only [fanBoundary, pageFactor_regionEmb h]
  · intro y
    simpa only [← hp0] using hend y
  · intro t y y' hne e
    simp only [← hp0] at e ⊢
    obtain ⟨h₁, h₂⟩ := hlay t y y' hne e
    obtain ⟨-, h₂'⟩ := hlay t y' y hne.symm e.symm
    have := segDepth_le_two (regionEmb h₀ y)
    have := segDepth_le_two (regionEmb h₀ y')
    have := segDepth_regionEmb h₀ h y
    have := segDepth_regionEmb h₀ h y'
    simp only [sweepBlock]
    exact ⟨by omega, fun hlt => h₂' (by omega)⟩

end FieldTheoryResults.Orbifold

end
