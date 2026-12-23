import Canon.Lemmas.Braid.Homological.Conf.SlotChart
import Canon.Lemmas.Braid.Homological.Config.LiftLogs

/-!
# Slots of configurations in the punctured disc from planar data

Pairwise disjoint open sets of the plane, with a coordinate on each, a branch on each of the
logarithm of `∏_p (z - p)` and a branch on each pair of the logarithm of `(z - w) ^ 2`, give
slots on the configurations of the punctured disc: the branches of the logarithms of the two
functions are the sums over the points and over the pairs.  The lift of a homeomorphism carries
the sheet of such data to a translate of the sheet of other data when, point by point and pair by
pair, the changes of the logarithms along an isotopy carry the branches of the first data to
those of the second up to fixed multiples of `2 π i`.

## Main definitions and results

* `Braid.Config.PlanarSlots P n`, `Braid.Config.PlanarSlots.toSlotData`.
* `Braid.Config.PlanarSlots.lift_sheet`: the image of the sheet under a lift.
-/

open Set Metric Function UnorderedConfigurationSpace

open scoped Real

namespace Braid.Config

/-- Planar data for slots of configurations of `n` points of the disc away from `P`. -/
structure PlanarSlots (P : Finset (ball (0 : ℂ) 1)) (n : ℕ) where
  /-- Planar data from their parts. -/
  ofData ::
  /-- The regions of the plane. -/
  region : Fin n → Set ℂ
  /-- The regions are open. -/
  isOpen_region : ∀ i, IsOpen (region i)
  /-- The regions are pairwise disjoint. -/
  disjoint_region : Pairwise (Function.onFun Disjoint region)
  /-- The coordinate on each region. -/
  height : Fin n → ℂ → ℝ
  /-- The coordinates are continuous. -/
  continuousOn_height : ∀ i, ContinuousOn (height i) (region i)
  /-- The zero set of each coordinate is closed among the unmarked points of the disc. -/
  isClosed_zero : ∀ i,
    IsClosed {z : UnmarkedPoint P | (z.1 : ℂ) ∈ region i ∧ height i z.1 = 0}
  /-- The branch of the logarithm of the product of the differences with the marked points. -/
  prodLog : Fin n → ℂ → ℂ
  /-- That branch is continuous. -/
  continuousOn_prodLog : ∀ i, ContinuousOn (prodLog i) (region i \ punctures P)
  /-- It is a logarithm. -/
  exp_prodLog : ∀ i, ∀ z ∈ region i, z ∉ punctures P →
    Complex.exp (prodLog i z) = ∏ p ∈ P, (z - p)
  /-- The branches of the logarithms of the squared differences. -/
  sepLog : Fin n → Fin n → ℂ → ℂ → ℂ
  /-- They are continuous. -/
  continuousOn_sepLog : ∀ i j, i < j →
    ContinuousOn (fun q : ℂ × ℂ => sepLog i j q.1 q.2) (region i ×ˢ region j)
  /-- They are logarithms. -/
  exp_sepLog : ∀ i j, i < j → ∀ z ∈ region i, ∀ w ∈ region j,
    Complex.exp (sepLog i j z w) = (z - w) ^ 2

namespace PlanarSlots

variable {P : Finset (ball (0 : ℂ) 1)} {n : ℕ} (D : PlanarSlots P n)

/-- The unmarked points of a region. -/
def slot (i : Fin n) : Set (UnmarkedPoint P) :=
  {z | (z.1 : ℂ) ∈ D.region i}

/-- The slots are open. -/
theorem isOpen_slot (i : Fin n) : IsOpen (D.slot i) :=
  (D.isOpen_region i).preimage (continuous_subtype_val.comp continuous_subtype_val)

/-- The slots are pairwise disjoint. -/
theorem disjoint_slot : Pairwise (Function.onFun Disjoint D.slot) := fun _ _ hij =>
  (D.disjoint_region hij).preimage fun z : UnmarkedPoint P => (z.1 : ℂ)

/-- The complex number of the point in a slot of a configuration. -/
noncomputable def entry (i : Fin n) (c : slots D.slot) : ℂ :=
  (((slotEntry D.disjoint_slot D.isOpen_slot i c).1 : UnmarkedPoint P).1 : ℂ)

/-- The entries depend continuously on the configuration. -/
theorem continuous_entry (i : Fin n) : Continuous (D.entry i) :=
  continuous_subtype_val.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp (slotEntry D.disjoint_slot D.isOpen_slot i).continuous))

/-- An entry lies in its region. -/
theorem entry_mem (i : Fin n) (c : slots D.slot) : D.entry i c ∈ D.region i :=
  (slotEntry D.disjoint_slot D.isOpen_slot i c).2

/-- An entry is not a marked point. -/
theorem entry_notMem (i : Fin n) (c : slots D.slot) : D.entry i c ∉ punctures P :=
  (slotEntry D.disjoint_slot D.isOpen_slot i c).1.2

/-- The entries of the configuration of a tuple in the slots are its points. -/
theorem entry_mk (w : Tuples P n) (hw : ∀ j, w.1 j ∈ D.slot j) (i : Fin n) :
    D.entry i ⟨mk w, mem_image_of_mem _ hw⟩ = point w i :=
  congrArg (fun z : UnmarkedPoint P => (z.1 : ℂ))
    (slotEntry_mk D.disjoint_slot D.isOpen_slot i w hw)

/-- The sum of the branches over the points. -/
noncomputable def prodBranch : C(slots D.slot, ℂ) :=
  ⟨fun c => ∑ i, D.prodLog i (D.entry i c), continuous_finsetSum _ fun i _ =>
    (D.continuousOn_prodLog i).comp_continuous (D.continuous_entry i)
      fun c => ⟨D.entry_mem i c, D.entry_notMem i c⟩⟩

/-- The sum of the branches over the pairs of points. -/
noncomputable def sepBranch : C(slots D.slot, ℂ) :=
  ⟨fun c => ∑ i, ∑ j ∈ Finset.Ioi i, D.sepLog i j (D.entry i c) (D.entry j c),
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj =>
      (D.continuousOn_sepLog i j (Finset.mem_Ioi.1 hj)).comp_continuous
        ((D.continuous_entry i).prodMk (D.continuous_entry j))
        fun c => ⟨D.entry_mem i c, D.entry_mem j c⟩⟩

/-- The slots with their coordinates and branches. -/
noncomputable def toSlotData : SlotData (funs (P := P) (n := n)) where
  slot := D.slot
  isOpen_slot := D.isOpen_slot
  disjoint_slot := D.disjoint_slot
  coord i := ⟨fun z => D.height i z.1.1,
    (D.continuousOn_height i).comp_continuous
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
      fun z => z.2⟩
  isClosed_zero i := by
    convert D.isClosed_zero i using 1
    ext z
    exact ⟨fun ⟨⟨z', hz'⟩, h0, e⟩ => e ▸ ⟨hz', h0⟩, fun ⟨hz, h0⟩ => ⟨⟨z, hz⟩, h0, rfl⟩⟩
  branch := ![D.prodBranch, D.sepBranch]
  exp_branch a := by
    rintro ⟨_, w, hw, rfl⟩
    fin_cases a
    · show Complex.exp (∑ i, D.prodLog i (D.entry i ⟨mk w, _⟩)) = _
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [D.entry_mk w hw, D.exp_prodLog i (point w i) (hw i) (w.1 i).2]
      rfl
    · show Complex.exp (∑ i, ∑ j ∈ Finset.Ioi i,
        D.sepLog i j (D.entry i ⟨mk w, _⟩) (D.entry j ⟨mk w, _⟩)) = _
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [D.entry_mk w hw, D.entry_mk w hw]
      exact D.exp_sepLog i j (Finset.mem_Ioi.1 hj) _ (hw i) _ (hw j)

/-- The first branch at a tuple in the slots. -/
theorem branch_zero_mk (w : Tuples P n) (hw : ∀ j, w.1 j ∈ D.slot j) :
    D.toSlotData.branch 0 ⟨mk w, mem_image_of_mem _ hw⟩ = ∑ i, D.prodLog i (point w i) :=
  show (∑ i, D.prodLog i (D.entry i ⟨mk w, _⟩)) = _ from
    Finset.sum_congr rfl fun i _ => by rw [D.entry_mk w hw]

/-- The second branch at a tuple in the slots. -/
theorem branch_one_mk (w : Tuples P n) (hw : ∀ j, w.1 j ∈ D.slot j) :
    D.toSlotData.branch 1 ⟨mk w, mem_image_of_mem _ hw⟩ =
      ∑ i, ∑ j ∈ Finset.Ioi i, D.sepLog i j (point w i) (point w j) :=
  show (∑ i, ∑ j ∈ Finset.Ioi i, D.sepLog i j (D.entry i ⟨mk w, _⟩) (D.entry j ⟨mk w, _⟩)) = _ from
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [D.entry_mk w hw, D.entry_mk w hw]

/-- **The image of a sheet under a lift.**  Let the family `J` join the inclusion to `h`, which
carries each region of `D` into the region of `D'` with the same index.  If the change of the
logarithms carries each branch of `D` to that of `D'` plus a fixed multiple of `2 π i`, then the
lift of `h` fixing `x₀` carries the sheet of `D` to a translate of the sheet of `D'`. -/
theorem lift_sheet (D' : PlanarSlots P n) {J : unitInterval → closedBall (0 : ℂ) 1 → ℂ}
    (hJc : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => J q.1 q.2)
    (hinj : ∀ s, Injective (J s)) (h0 : ∀ z, J 0 z = z) {h : discHomeoGroup P}
    (h1 : ∀ z, J 1 z = h.1 z)
    {F : LogCover.Total (funs (P := P) (n := n)) → LogCover.Total (funs (P := P) (n := n))}
    (hF : Continuous F) (hFp : ∀ x, LogCover.proj (F x) = mapFun h (LogCover.proj x))
    (hFd : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x))
    {x₀ : LogCover.Total (funs (P := P) (n := n))} (hx₀ : F x₀ = x₀)
    (hmaps : ∀ i, MapsTo (pointMap h) (D.slot i) (D'.slot i))
    (a : Fin n → ℤ) (b : Fin n → Fin n → ℤ) (A B : ℤ)
    (ha : ∀ i, ∀ z : UnmarkedPoint P, (z.1 : ℂ) ∈ D.region i →
      D.prodLog i z.1 + ∑ p ∈ P, Complex.logChange (fun s => J s z.1 - markedImage (J s) p) =
        D'.prodLog i (pointMap h z).1 + a i * (2 * π * Complex.I))
    (hb : ∀ i j, i < j → ∀ z w : UnmarkedPoint P, (z.1 : ℂ) ∈ D.region i →
      (w.1 : ℂ) ∈ D.region j →
      D.sepLog i j z.1 w.1 + 2 * Complex.logChange (fun s => J s z.1 - J s w.1) =
        D'.sepLog i j (pointMap h z).1 (pointMap h w).1 + b i j * (2 * π * Complex.I))
    (hA : Complex.logChange (fun s => movedProd (J s) (LogCover.proj x₀)) =
      A * (2 * π * Complex.I))
    (hB : Complex.logChange (fun s => movedSep (J s) (LogCover.proj x₀)) =
      B * (2 * π * Complex.I))
    (w : Tuples P n) (hw : ∀ j, w.1 j ∈ D.slot j) :
    F (D.toSlotData.sheet ⟨mk w, mem_image_of_mem _ hw⟩) =
      LogCover.deck ![(∑ i, a i) - A, (∑ i, ∑ j ∈ Finset.Ioi i, b i j) - B]
        (D'.toSlotData.sheet
          ⟨mk ⟨pointMap h ∘ w.1, (pointMap_injective h).comp w.2⟩,
            mem_image_of_mem _ fun j => hmaps j (hw j)⟩) := by
  let w' : Tuples P n := ⟨pointMap h ∘ w.1, (pointMap_injective h).comp w.2⟩
  have hw' : ∀ j, w'.1 j ∈ D'.slot j := fun j => hmaps j (hw j)
  have hpt : ∀ j, point w' j = ((pointMap h (w.1 j)).1 : ℂ) := fun _ => rfl
  obtain ⟨e0, e1⟩ := log_lift_of_family hJc hinj h0 h1 hF hFp hFd hx₀
    (D.toSlotData.sheet ⟨mk w, mem_image_of_mem _ hw⟩)
  refine LogCover.ext (hFp _) fun k => ?_
  fin_cases k
  · refine e0.trans ?_
    show D.toSlotData.branch 0 _ + _ =
      D'.toSlotData.branch 0 ⟨mk w', mem_image_of_mem _ hw'⟩ + _
    rw [hA, show LogCover.proj (D.toSlotData.sheet ⟨mk w, mem_image_of_mem _ hw⟩) = mk w from rfl,
      logChange_movedProd hJc hinj w, D.branch_zero_mk w hw, D'.branch_zero_mk w' hw']
    simp only [hpt]
    have := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => ha i (w.1 i) (hw i)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum] at this
    simp only [Matrix.cons_val_zero, Int.cast_sub, Fin.zero_eta]
    simp only [point] at this ⊢
    linear_combination this
  · refine e1.trans ?_
    show D.toSlotData.branch 1 _ + _ =
      D'.toSlotData.branch 1 ⟨mk w', mem_image_of_mem _ hw'⟩ + _
    rw [hB, show LogCover.proj (D.toSlotData.sheet ⟨mk w, mem_image_of_mem _ hw⟩) = mk w from rfl,
      logChange_movedSep hJc hinj w, D.branch_one_mk w hw, D'.branch_one_mk w' hw']
    simp only [hpt]
    have := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      Finset.sum_congr (s₁ := Finset.Ioi i) rfl fun j hj =>
        hb i j (Finset.mem_Ioi.1 hj) (w.1 i) (w.1 j) (hw i) (hw j)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum, ← Finset.mul_sum] at this
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_sub, Fin.mk_one]
    simp only [point] at this ⊢
    linear_combination this

end PlanarSlots

end Braid.Config
