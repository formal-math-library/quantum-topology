/-
Nested grids of boxes over a chain of shapes.
-/
import Canon.FactorizationHomology.Grid
import Canon.Lemmas.HigherCat.CutIndex
import Canon.Lemmas.FurtherNotions.GluedExcision.NestedGaps

/-!
# Nested grids of boxes

The grids over a chain in the opposite of `Δⁿ_{/K}` are families of nested intervals with given
containments.  They are points of a convex set of a finite-dimensional real space, and all intervals
can be made a little smaller, so they form a preorder with weakly contractible nerve.

## Main results

* `FactorizationHomology.Grid.isContractible_nerve_chainLift`
-/

universe w

open CategoryTheory Opposite SSet Simplicial Topology
open InfinityCat FurtherNotions.GluedExcision

noncomputable section

namespace FactorizationHomology.Grid

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}

variable (a b) in
/-- The functor that forgets the intervals of a grid, with the morphisms in a large universe. -/
def liftedOver : ULiftHom.{w} (Grid.{w} K a b) ⥤ ULiftHom.{w} (Over (DeltaN.of.{w} K))ᵒᵖ :=
  ULiftHom.down ⋙ toOver ⋙ ULiftHom.up

/-- A morphism of grids is determined by its morphism of shapes. -/
instance : (liftedOver.{w} a b).Faithful :=
  ⟨fun h => ULift.ext _ _ (Subtype.ext (Quiver.Hom.op_inj (congrArg ULift.down h)))⟩

variable {N : ℕ} (τ : ComposableArrows (ULiftHom.{w} (Over (DeltaN.of.{w} K))ᵒᵖ) N)

/-- The shape at a time. -/
def shapeAt (i : Fin (N + 1)) : Over (DeltaN.of.{w} K) :=
  (ULiftHom.objDown (τ.obj i)).unop

/-- The number of intervals in a direction at a time. -/
def count (i : Fin (N + 1)) (d : Fin n) : ℕ :=
  ((shapeAt τ i).left.shape d).len

/-- The places of the ends of the intervals in a direction at a time. -/
def height (i : Fin (N + 1)) (d : Fin n) : Fin (count τ i d + 1) →o Fin ((K d).len + 1) :=
  ((shapeAt τ i).hom d).toOrderHom

/-- The place of an end of a later interval among the ends of the earlier ones. -/
def around {i j : Fin (N + 1)} (h : i ⟶ j) (d : Fin n) :
    Fin (count τ j d + 1) →o Fin (count τ i d + 1) :=
  ((τ.map h).down.unop.left d).toOrderHom

/-- The place of an end has the height of that end. -/
theorem height_around {i j : Fin (N + 1)} (h : i ⟶ j) (d : Fin n) (l : Fin (count τ j d + 1)) :
    height τ i d (around τ h d l) = height τ j d l :=
  congrArg (fun f : (shapeAt τ j).left ⟶ DeltaN.of K => (f d).toOrderHom l)
    (Over.w (τ.map h).down.unop)

variable (a b) in
/-- Nested grids of boxes. -/
structure NestedGrids where
  lo : ∀ i d, Fin (count τ i d) → ℝ
  hi : ∀ i d, Fin (count τ i d) → ℝ
  lo_gt : ∀ i d l, a d (height τ i d l.castSucc) < lo i d l
  lo_lt : ∀ i d l, lo i d l < b d (height τ i d l.castSucc)
  hi_gt : ∀ i d l, a d (height τ i d l.succ) < hi i d l
  hi_lt : ∀ i d l, hi i d l < b d (height τ i d l.succ)
  lo_lt_hi : ∀ i d l, lo i d l < hi i d l
  gap : ∀ i d ⦃l l'⦄, l < l' → hi i d l < lo i d l'
  nested : ∀ ⦃i j⦄ (h : i ⟶ j) d ⦃l l'⦄,
    HigherCat.cutIndex (around τ h d) l.succ = l'.succ → lo j d l' ≤ lo i d l ∧ hi i d l ≤ hi j d l'

namespace NestedGrids

variable {τ} (z : NestedGrids a b τ)

/-- The grid at a time. -/
def grid (i : Fin (N + 1)) : Grid.{w} K a b :=
  ⟨⟨shapeAt τ i, z.lo i, z.hi i⟩,
    fun d l => ⟨z.lo_gt i d l, z.lo_lt i d l, z.hi_gt i d l, z.hi_lt i d l, z.lo_lt_hi i d l⟩,
    fun d _ _ h => z.gap i d h⟩

/-- The chain of grids. -/
def chain : ComposableArrows (ULiftHom.{w} (Grid.{w} K a b)) N where
  obj i := ULiftHom.objUp (z.grid i)
  map h := ULift.up ⟨(τ.map h).down.unop, fun d _ _ hl => z.nested h d hl⟩
  map_id i := ULift.ext _ _ (Subtype.ext (congrArg (fun f => f.down.unop) (τ.map_id i)))
  map_comp f g := ULift.ext _ _ (Subtype.ext (congrArg (fun f => f.down.unop) (τ.map_comp f g)))

/-- The lift of a chain. -/
def lift : ChainLift (liftedOver a b) τ :=
  ⟨z.chain, rfl⟩

/-- Every lift of a chain is a nested family of grids. -/
theorem lift_surjective : Function.Surjective (lift (a := a) (b := b) (τ := τ)) := by
  rintro ⟨c, rfl⟩
  exact ⟨{ lo := fun i => (ULiftHom.objDown (c.obj i)).lo
           hi := fun i => (ULiftHom.objDown (c.obj i)).hi
           lo_gt := fun i d l => ((ULiftHom.objDown (c.obj i)).2.1 d l).1
           lo_lt := fun i d l => ((ULiftHom.objDown (c.obj i)).2.1 d l).2.1
           hi_gt := fun i d l => ((ULiftHom.objDown (c.obj i)).2.1 d l).2.2.1
           hi_lt := fun i d l => ((ULiftHom.objDown (c.obj i)).2.1 d l).2.2.2.1
           lo_lt_hi := fun i d l => ((ULiftHom.objDown (c.obj i)).2.1 d l).2.2.2.2
           gap := fun i => (ULiftHom.objDown (c.obj i)).2.2
           nested := fun i j h d l l' hl => (c.map h).down.2 d l l' hl }, rfl⟩

/-- The lifts are ordered by inclusion of their intervals. -/
theorem lift_le_lift_iff {z z' : NestedGrids a b τ} : z.lift ≤ z'.lift ↔
    ∀ i d l, z'.lo i d l ≤ z.lo i d l ∧ z.hi i d l ≤ z'.hi i d l := by
  constructor
  · intro h i d l
    obtain ⟨f, e, he⟩ := h i
    refine f.down.2 d l l ?_
    have hf : f.down.1 = 𝟙 (shapeAt τ i) := congrArg (fun g => g.down.unop) he
    rw [hf]
    exact HigherCat.cutIndex_id _
  · intro h i
    refine ⟨ULift.up ⟨𝟙 (shapeAt τ i), fun d l l' hl => ?_⟩, rfl, rfl⟩
    obtain rfl : l = l' := Fin.succ_injective _ ((HigherCat.cutIndex_id _).symm.trans hl)
    exact h i d l

/-- The negatives of the left ends, and the right ends. -/
def coordinates :
    (Σ i, Σ d, Fin (count τ i d)) ⊕ (Σ i, Σ d, Fin (count τ i d)) → ℝ :=
  Sum.elim (fun x => -z.lo x.1 x.2.1 x.2.2) fun x => z.hi x.1 x.2.1 x.2.2

/-- The coordinates are monotone and detect inclusions. -/
theorem coordinates_le_iff {z z' : NestedGrids a b τ} :
    z.coordinates ≤ z'.coordinates ↔ z.lift ≤ z'.lift := by
  rw [lift_le_lift_iff]
  refine ⟨fun h i d l => ⟨neg_le_neg_iff.1 (h (.inl ⟨i, d, l⟩)), h (.inr ⟨i, d, l⟩)⟩, ?_⟩
  rintro h (x | x)
  exacts [neg_le_neg (h _ _ _).1, (h _ _ _).2]

/-- Nested families of grids form a convex set. -/
theorem convex_range_coordinates :
    Convex ℝ (Set.range (coordinates (a := a) (b := b) (τ := τ))) := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ r s hr hs hrs
  have hle : ∀ {x y x' y' : ℝ}, x ≤ y → x' ≤ y' → r * x + s * x' ≤ r * y + s * y' := fun h h' =>
    add_le_add (mul_le_mul_of_nonneg_left h hr) (mul_le_mul_of_nonneg_left h' hs)
  have hlt : ∀ {x y x' y' : ℝ}, x < y → x' < y' → r * x + s * x' < r * y + s * y' := fun h h' => by
    rcases hr.eq_or_lt with rfl | hr
    · obtain rfl : s = 1 := by linarith
      linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hr)
        (mul_le_mul_of_nonneg_left h'.le hs)
  have hc : ∀ x : ℝ, r * x + s * x = x := fun x => by rw [← add_mul, hrs, one_mul]
  refine ⟨{ lo := fun i d l => r * z.lo i d l + s * z'.lo i d l
            hi := fun i d l => r * z.hi i d l + s * z'.hi i d l
            lo_gt := fun i d l => (hc _).symm.trans_lt (hlt (z.lo_gt i d l) (z'.lo_gt i d l))
            lo_lt := fun i d l => (hlt (z.lo_lt i d l) (z'.lo_lt i d l)).trans_eq (hc _)
            hi_gt := fun i d l => (hc _).symm.trans_lt (hlt (z.hi_gt i d l) (z'.hi_gt i d l))
            hi_lt := fun i d l => (hlt (z.hi_lt i d l) (z'.hi_lt i d l)).trans_eq (hc _)
            lo_lt_hi := fun i d l => hlt (z.lo_lt_hi i d l) (z'.lo_lt_hi i d l)
            gap := fun i d l l' h => hlt (z.gap i d h) (z'.gap i d h)
            nested := fun i j h d l l' hl => ⟨hle (z.nested h d hl).1 (z'.nested h d hl).1,
              hle (z.nested h d hl).2 (z'.nested h d hl).2⟩ }, ?_⟩
  ext (x | x)
  · simp only [coordinates, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rfl

/-- All intervals can be made a little smaller. -/
theorem exists_smaller : ∃ ε > 0, z.coordinates - Function.const _ ε ∈
    Set.range (coordinates (a := a) (b := b) (τ := τ)) := by
  have small : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := fun δ hδ => by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε h using h.2
  obtain ⟨ε, h, hε⟩ := ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun d =>
    Filter.eventually_all.2 fun l =>
      ((small _ (sub_pos.2 (z.lo_lt i d l))).and (small _ (sub_pos.2 (z.hi_gt i d l)))).and
        (small _ (half_pos (sub_pos.2 (z.lo_lt_hi i d l))))).and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  refine ⟨ε, hε, { lo := fun i d l => z.lo i d l + ε
                   hi := fun i d l => z.hi i d l - ε
                   lo_gt := fun i d l => by linarith [z.lo_gt i d l]
                   lo_lt := fun i d l => by linarith [(h i d l).1.1]
                   hi_gt := fun i d l => by linarith [(h i d l).1.2]
                   hi_lt := fun i d l => by linarith [z.hi_lt i d l]
                   lo_lt_hi := fun i d l => by linarith [(h i d l).2]
                   gap := fun i d l l' hl => by linarith [z.gap i d hl]
                   nested := fun i j h d l l' hl => ⟨add_le_add_left (z.nested h d hl).1 ε,
                     sub_le_sub_right (z.nested h d hl).2 ε⟩ }, ?_⟩
  ext (x | x)
  · simp only [coordinates, Sum.elim_inl, Pi.sub_apply, Function.const_apply]
    ring
  · rfl

/-- The shape in one direction. -/
def direction (d : Fin n) :
    ULiftHom.{w} (Over (DeltaN.of.{w} K))ᵒᵖ ⥤ ULiftHom.{w} (DeltaN.{w} 1)ᵒᵖ where
  obj X := ULiftHom.objUp (op (DeltaN.of fun _ => (ULiftHom.objDown X).unop.left.shape d))
  map {X Y} f := ULift.up (Quiver.Hom.op
    (X := DeltaN.of fun _ => (ULiftHom.objDown Y).unop.left.shape d)
    (Y := DeltaN.of fun _ => (ULiftHom.objDown X).unop.left.shape d) fun _ => f.down.unop.left d)

variable (τ) in
/-- There is a nested family of grids if the intervals to which the grids are subordinate are not
empty and move to the right. -/
theorem nonempty (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) : Nonempty (NestedGrids a b τ) := by
  have hz : ∀ d, ∃ z : NestedGaps (τ ⋙ direction d), ∀ i k, z.start i k < z.stop i k := fun d => by
    obtain ⟨z⟩ := NestedGaps.nonempty (τ ⋙ direction d)
    obtain ⟨ε, hε, z', hz'⟩ := z.exists_enlarged
    refine ⟨z', fun i k => ?_⟩
    have h₁ := congrFun hz' (.inl ⟨i, k⟩)
    have h₂ := congrFun hz' (.inr ⟨i, k⟩)
    simp only [NestedGaps.coordinates, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      Function.const_apply] at h₁ h₂
    linarith [z.start_le_stop i k]
  choose z hz using hz
  -- the position with parameter `t` in the interval of a place
  let pos (d : Fin n) (k : Fin ((K d).len + 1)) (t : ℝ) : ℝ :=
    (1 - t) / 2 * a d k + (1 + t) / 2 * b d k
  have hpos : ∀ d {k k'} {t t' : ℝ}, k ≤ k' → t ≤ t' → -1 < t → t' < 1 → pos d k t ≤ pos d k' t' :=
    fun d {k k' t t'} hk ht h₀ h₁ => by
      have := ha d hk
      have := hb d hk
      have := hab d k
      simp only [pos]
      nlinarith
  have hpos' : ∀ d {k k'} {t t' : ℝ}, k ≤ k' → t < t' → -1 < t → t' < 1 → pos d k t < pos d k' t' :=
    fun d {k k' t t'} hk ht h₀ h₁ => by
      have := ha d hk
      have := hb d hk
      have := hab d k
      simp only [pos]
      nlinarith
  have hmem : ∀ d k {t : ℝ}, -1 < t → t < 1 → a d k < pos d k t ∧ pos d k t < b d k :=
    fun d k t h₀ h₁ => by
      have := hab d k
      simp only [pos]
      constructor <;> nlinarith
  have h₀ : ∀ {d i} k, -1 < (z d).start i k := fun {d i} k => (z d).neg_one_lt i k
  have h₁ : ∀ {d i} k, (z d).stop i k < 1 := fun {d i} k => (z d).stop_lt_one i k
  have h₂ : ∀ {d i} k, -1 < (z d).stop i k := fun {d i} k => (h₀ k).trans (hz d i k)
  have h₃ : ∀ {d i} k, (z d).start i k < 1 := fun {d i} k => (hz d i k).trans (h₁ k)
  have hstart : ∀ {d i k l}, k ≤ l → (z d).start i k ≤ (z d).start i l := fun {d i k l} h => by
    rcases h.eq_or_lt with rfl | h
    exacts [le_rfl, ((hz d i k).trans ((z d).separated i h)).le]
  have hstop : ∀ {d i k l}, k ≤ l → (z d).stop i k ≤ (z d).stop i l := fun {d i k l} h => by
    rcases h.eq_or_lt with rfl | h
    exacts [le_rfl, (((z d).separated i h).trans (hz d i l)).le]
  refine ⟨{ lo := fun i d l => pos d (height τ i d l.castSucc) ((z d).stop i l.castSucc)
            hi := fun i d l => pos d (height τ i d l.succ) ((z d).start i l.succ)
            lo_gt := fun i d l => (hmem d _ (h₂ _) (h₁ _)).1
            lo_lt := fun i d l => (hmem d _ (h₂ _) (h₁ _)).2
            hi_gt := fun i d l => (hmem d _ (h₀ _) (h₃ _)).1
            hi_lt := fun i d l => (hmem d _ (h₀ _) (h₃ _)).2
            lo_lt_hi := fun i d l => hpos' d ((height τ i d).monotone (Fin.castSucc_le_succ l))
              ((z d).separated i (Fin.castSucc_lt_succ (i := l))) (h₂ _) (h₃ _)
            gap := fun i d l l' hl =>
              hpos' d ((height τ i d).monotone (show l.succ ≤ l'.castSucc from hl))
              ((hstart (show l.succ ≤ l'.castSucc from hl)).trans_lt (hz d i _)) (h₀ _) (h₁ _)
            nested := fun i j h d l l' hl => ?_ }⟩
  obtain ⟨e₁, e₂⟩ := (HigherCat.cutIndex_eq_succ_iff _ _ _).1 hl
  replace e₁ : around τ h d l'.castSucc ≤ l.castSucc := Fin.le_castSucc_iff.2 e₁
  constructor
  · rw [← height_around τ h d l'.castSucc]
    exact hpos d ((height τ i d).monotone e₁) (((z d).le_stop h _).trans (hstop e₁)) (h₂ _) (h₁ _)
  · rw [← height_around τ h d l'.succ]
    exact hpos d ((height τ i d).monotone e₂) ((hstart e₂).trans ((z d).start_le h _)) (h₀ _) (h₃ _)

end NestedGrids

/-- **The grids over a chain of shapes form a preorder with weakly contractible nerve**, if the
intervals to which the grids are subordinate are not empty and move to the right. -/
theorem isContractible_nerve_chainLift (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) : Nonempty (ChainLift (liftedOver a b) τ) ∧
      IsContractible (nerve (ChainLift (liftedOver a b) τ)) := by
  have hne : Nonempty (ChainLift (liftedOver a b) τ) :=
    (NestedGrids.nonempty τ hab ha hb).map NestedGrids.lift
  refine ⟨hne, ?_⟩
  choose z hz using NestedGrids.lift_surjective (a := a) (b := b) (τ := τ)
  have hrange : Set.range (fun x => (z x).coordinates) =
      Set.range (NestedGrids.coordinates (a := a) (b := b) (τ := τ)) := by
    refine subset_antisymm (fun _ ⟨x, hx⟩ => ⟨z x, hx⟩) fun _ ⟨x, hx⟩ => ⟨x.lift, ?_⟩
    rw [← hx]
    exact le_antisymm (NestedGrids.coordinates_le_iff.2 (hz _).le)
      (NestedGrids.coordinates_le_iff.2 (hz _).ge)
  refine isContractible_nerve_of_convex (fun x => (z x).coordinates)
    (fun x y => ?_) (hrange ▸ NestedGrids.convex_range_coordinates)
    fun x => hrange ▸ (z x).exists_smaller
  rw [NestedGrids.coordinates_le_iff, hz, hz]

end FactorizationHomology.Grid

end
