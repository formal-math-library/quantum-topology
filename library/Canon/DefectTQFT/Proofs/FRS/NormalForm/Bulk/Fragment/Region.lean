/-
The region in which the fragments are replaced.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Lift
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Prepared
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agree

/-!
# The region of the fragments

The fragments of a prepared network are replaced by models inside one rectangle of each frame;
the old pairs stay outside and become vertices with two legs.

## Main definitions

* `DefectTQFT.FRS.coreRect`: the rectangle of one frame.
* `DefectTQFT.FRS.fragmentRegion`, `DefectTQFT.FRS.fragmentBand`: the rectangles and a band
  around their frontiers.
* `DefectTQFT.FRS.Network.unpaired`: the network with vertices for pairs.

## Main results

* `DefectTQFT.FRS.Network.isVertical_unpaired`: vertical ribbons stay vertical.
-/

open CategoryTheory Set
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The open rectangle of a frame inside which the fragment is replaced. -/
abbrev coreRect : Set (ℝ × ℝ) :=
  Ioo (-6) 10 ×ˢ Ioo (-9) 7

theorem coreRect_subset : coreRect ⊆ frameRect :=
  prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)))
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)))

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- In each frame the open rectangle inside which the fragment is replaced. -/
def fragmentRegion (F : ∀ b, BulkFrame X b) : Set X.carrier :=
  ⋃ b, F b '' coreRect

/-- A band around the frontiers of these rectangles. -/
def fragmentBand (F : ∀ b, BulkFrame X b) : Set X.carrier :=
  ⋃ b, F b '' ((Ioo (-7) 11 ×ˢ Ioo (-(19 / 2)) (15 / 2)) \
    (Icc (-(11 / 2)) 9 ×ˢ Icc (-(17 / 2)) (13 / 2)))

omit [RightRigidCategory C] in
theorem isOpen_fragmentRegion (F : ∀ b, BulkFrame X b) : IsOpen (fragmentRegion F) :=
  isOpen_iUnion fun b => (F b).chart.isOpen_image (isOpen_Ioo.prod isOpen_Ioo)
    (coreRect_subset.trans (F b).rect_subset)

omit [RightRigidCategory C] in
/-- Curves which agree on the interval have one velocity there. -/
theorem curveVelocity_congr {f g : ℝ → X.carrier × ℝ} (he : EqOn f g (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (curveVelocity f s : EuclideanSpace ℝ (Fin 2) × ℝ) = curveVelocity g s :=
  congrArg (fun L => L (1 : ℝ)) (mfderivWithin_congr (I := 𝓘(ℝ, ℝ))
    (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (f₁ := f) (f := g) (s := Icc (0 : ℝ) 1) he (he hs))

omit [RightRigidCategory C] in
theorem isOpen_fragmentBand (F : ∀ b, BulkFrame X b) : IsOpen (fragmentBand F) :=
  isOpen_iUnion fun b => (F b).chart.isOpen_image
    ((isOpen_Ioo.prod isOpen_Ioo).sdiff (isClosed_Icc.prod isClosed_Icc))
    ((sdiff_subset.trans (prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num)
      (by norm_num))) (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))))
      ).trans (F b).rect_subset)

namespace Network

variable (N : Network X)

open Classical in
/-- The pairs turned to vertices with two legs. -/
def unpaired : Network X :=
  { N with kind := fun c => if ∃ b, N.kind c = .pair b then .vertex else N.kind c }

theorem unpaired_kind_of_pair {c : Fin N.graph.coupons} {b : X.Bulk} (h : N.kind c = .pair b) :
    N.unpaired.kind c = .vertex :=
  if_pos ⟨b, h⟩

theorem unpaired_kind {c : Fin N.graph.coupons} (h : ∀ b, N.kind c ≠ .pair b) :
    N.unpaired.kind c = N.kind c :=
  if_neg fun ⟨b, hb⟩ => h b hb

/-- The vertical ribbons stay. -/
theorem isVertical_unpaired {p : X.Bulk} {above : Bool} {r : Fin N.graph.ribbons} :
    N.unpaired.IsVertical p above r ↔ N.IsVertical p above r := by
  constructor
  · rintro ⟨c, hk, hl⟩
    refine ⟨c, ?_, hl⟩
    by_cases h : ∃ b, N.kind c = .pair b
    · rw [N.unpaired_kind_of_pair h.choose_spec] at hk
      exact absurd hk (by simp)
    · rwa [N.unpaired_kind (not_exists.1 h)] at hk
  · rintro ⟨c, hk, hl⟩
    exact ⟨c, (N.unpaired_kind fun b => by simp [hk]).trans hk, hl⟩

end Network

end DefectTQFT.FRS
