/-
Nested flag grids over a chain of shapes with globular morphisms.
-/
import Canon.Lemmas.Checks.PointedMorita.FlagGrids
import Canon.Lemmas.FactorizationHomology.GridChains

/-!
# Nested flag grids

The flag grids over a chain of shapes with globular morphisms to `K` are families of nested
intervals with given containments.  They are points of a convex set of a finite-dimensional real
space, and all intervals can be made a little smaller, so they form a preorder with weakly
contractible nerve.

## Main results

* `FactorizationHomology.FlagGrid.isContractible_nerve_chainLift`
-/

universe u

open CategoryTheory Opposite SSet Simplicial Topology
open InfinityCat FurtherNotions.GluedExcision

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}

/-- Whether intervals fit a morphism to `K` depends on its globular morphism alone. -/
theorem FitsFlag.of_rel {J : DeltaN.{u} n} {lo hi : ∀ d, Fin (J.shape d).len → ℝ}
    {f g : J ⟶ DeltaN.of.{u} K} (h : FitsFlag a b lo hi f) (hfg : (globularSetoid K J).r f g) :
    FitsFlag a b lo hi g := by
  obtain rfl | ⟨d, hd, v, hv⟩ := hfg
  · exact h
  intro e he l
  have hed : e ≤ d := not_lt.1 fun hde => he d hde ⟨v, (hd d le_rfl).symm.trans hv⟩
  have := h e (fun i hi hc => he i hi (hc.imp fun _ => (hd i (hi.le.trans hed)).symm.trans)) l
  rwa [hd e hed] at this

namespace FlagGrid

variable (a b) in
/-- The functor that forgets the intervals of a flag grid, with the morphisms in a large
universe. -/
def liftedBase : ULiftHom.{u} (FlagGrid.{u} K a b) ⥤ ULiftHom.{u} (Globular.{u} K) :=
  ULiftHom.down ⋙ toBase ⋙ ULiftHom.up

/-- A morphism of flag grids is determined by its morphism of shapes. -/
instance : (liftedBase.{u} a b).Faithful :=
  ⟨fun h => ULift.ext _ _ (Subtype.ext (congrArg ULift.down h))⟩

variable {N : ℕ} (τ : ComposableArrows (ULiftHom.{u} (Globular.{u} K)) N)

/-- The shape at a time, with its globular morphism. -/
def baseAt (i : Fin (N + 1)) : Globular.{u} K :=
  ULiftHom.objDown (τ.obj i)

/-- The morphism from the shape at a time to the shape at an earlier time. -/
def around {i j : Fin (N + 1)} (h : i ⟶ j) : (baseAt τ j).1.unop ⟶ (baseAt τ i).1.unop :=
  (τ.map h).down.1.unop

/-- A morphism to `K` with the globular morphism at a time, compatible with those at the other
times. -/
def toShape (i : Fin (N + 1)) : (baseAt τ i).1.unop ⟶ DeltaN.of.{u} K :=
  around τ (homOfLE (Fin.zero_le i)) ≫ (baseAt τ 0).2.out

theorem mk_toShape (i : Fin (N + 1)) : Quotient.mk _ (toShape τ i) = (baseAt τ i).2 :=
  (congrArg ((globularMaps K).map (τ.map (homOfLE (Fin.zero_le i))).down.1)
    (Quotient.out_eq (baseAt τ 0).2)).trans (τ.map (homOfLE (Fin.zero_le i))).down.2

theorem around_comp_toShape {i j : Fin (N + 1)} (h : i ⟶ j) :
    around τ h ≫ toShape τ i = toShape τ j := by
  rw [toShape, toShape, ← Category.assoc]
  exact congrArg (fun f => f.down.1.unop ≫ (baseAt τ 0).2.out)
    (τ.map_comp (homOfLE (Fin.zero_le i)) h).symm

/-- The chain of morphisms to `K`. -/
def overChain : ComposableArrows (ULiftHom.{u} (Over (DeltaN.of.{u} K))ᵒᵖ) N where
  obj i := ULiftHom.objUp (op (Over.mk (toShape τ i)))
  map h := ULift.up (Over.homMk (around τ h) (around_comp_toShape τ h)).op
  map_id i := ULift.ext _ _ (Quiver.Hom.unop_inj (Over.OverMorphism.ext
    (congrArg (fun f => f.down.1.unop) (τ.map_id i))))
  map_comp f g := ULift.ext _ _ (Quiver.Hom.unop_inj (Over.OverMorphism.ext
    (congrArg (fun f => f.down.1.unop) (τ.map_comp f g))))

variable (a b) in
/-- Nested flag grids of boxes. -/
structure NestedGrids where
  lo : ∀ i d, Fin ((baseAt τ i).1.unop.shape d).len → ℝ
  hi : ∀ i d, Fin ((baseAt τ i).1.unop.shape d).len → ℝ
  lo_lt_hi : ∀ i d l, lo i d l < hi i d l
  gap : ∀ i d l l', l < l' → hi i d l < lo i d l'
  fits : ∀ i, FitsFlag a b (lo i) (hi i) (toShape τ i)
  nested : ∀ ⦃i j⦄ (h : i ⟶ j) d ⦃l l'⦄,
    HigherCat.cutIndex (around τ h d).toOrderHom l.succ = l'.succ →
      lo j d l' ≤ lo i d l ∧ hi i d l ≤ hi j d l'

namespace NestedGrids

variable {τ} (z : NestedGrids a b τ)

/-- The flag grid at a time. -/
def grid (i : Fin (N + 1)) : FlagGrid.{u} K a b :=
  ⟨baseAt τ i, z.lo i, z.hi i, z.lo_lt_hi i, z.gap i, toShape τ i, mk_toShape τ i, z.fits i⟩

/-- The chain of flag grids. -/
def chain : ComposableArrows (ULiftHom.{u} (FlagGrid.{u} K a b)) N where
  obj i := ULiftHom.objUp (z.grid i)
  map h := ULift.up ⟨(τ.map h).down, fun d _ _ hl => z.nested h d hl⟩
  map_id i := ULift.ext _ _ (Subtype.ext (congrArg ULift.down (τ.map_id i)))
  map_comp f g := ULift.ext _ _ (Subtype.ext (congrArg ULift.down (τ.map_comp f g)))

/-- The lift of a chain. -/
def lift : ChainLift (liftedBase a b) τ :=
  ⟨z.chain, rfl⟩

/-- Every lift of a chain is a nested family of flag grids. -/
theorem lift_surjective : Function.Surjective (lift (a := a) (b := b) (τ := τ)) := by
  rintro ⟨c, rfl⟩
  exact ⟨{ lo := fun i => (ULiftHom.objDown (c.obj i)).lo
           hi := fun i => (ULiftHom.objDown (c.obj i)).hi
           lo_lt_hi := fun i => (ULiftHom.objDown (c.obj i)).lo_lt_hi
           gap := fun i => (ULiftHom.objDown (c.obj i)).hi_lt_lo
           fits := fun i => by
             obtain ⟨f, hf, h⟩ := (ULiftHom.objDown (c.obj i)).fits
             exact h.of_rel (Quotient.exact (hf.trans (mk_toShape (c ⋙ liftedBase a b) i).symm))
           nested := fun i j h d l l' hl => (c.map h).down.2 d l l' hl }, rfl⟩

/-- The lifts are ordered by inclusion of their intervals. -/
theorem lift_le_lift_iff {z z' : NestedGrids a b τ} : z.lift ≤ z'.lift ↔
    ∀ i d l, z'.lo i d l ≤ z.lo i d l ∧ z.hi i d l ≤ z'.hi i d l := by
  constructor
  · intro h i d l
    obtain ⟨f, e, he⟩ := h i
    refine f.down.2 d l l ?_
    have hf : f.down.1 = 𝟙 (baseAt τ i) := congrArg (fun g => g.down) he
    rw [hf]
    exact HigherCat.cutIndex_id _
  · intro h i
    refine ⟨ULift.up ⟨𝟙 (baseAt τ i), fun d l l' hl => ?_⟩, rfl, rfl⟩
    obtain rfl : l = l' := Fin.succ_injective _ ((HigherCat.cutIndex_id _).symm.trans hl)
    exact h i d l

/-- The negatives of the left ends, and the right ends. -/
def coordinates : (Σ i, Σ d, Fin ((baseAt τ i).1.unop.shape d).len) ⊕
    (Σ i, Σ d, Fin ((baseAt τ i).1.unop.shape d).len) → ℝ :=
  Sum.elim (fun x => -z.lo x.1 x.2.1 x.2.2) fun x => z.hi x.1 x.2.1 x.2.2

/-- The coordinates are monotone and detect inclusions. -/
theorem coordinates_le_iff {z z' : NestedGrids a b τ} :
    z.coordinates ≤ z'.coordinates ↔ z.lift ≤ z'.lift := by
  rw [lift_le_lift_iff]
  refine ⟨fun h i d l => ⟨neg_le_neg_iff.1 (h (.inl ⟨i, d, l⟩)), h (.inr ⟨i, d, l⟩)⟩, ?_⟩
  rintro h (x | x)
  exacts [neg_le_neg (h _ _ _).1, (h _ _ _).2]

/-- Nested families of flag grids form a convex set. -/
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
            lo_lt_hi := fun i d l => hlt (z.lo_lt_hi i d l) (z'.lo_lt_hi i d l)
            gap := fun i d l l' h => hlt (z.gap i d l l' h) (z'.gap i d l l' h)
            fits := fun i d hd l => by
              obtain ⟨h₁, h₂, h₃, h₄⟩ := z.fits i d hd l
              obtain ⟨h₁', h₂', h₃', h₄'⟩ := z'.fits i d hd l
              exact ⟨(hc _).symm.trans_lt (hlt h₁ h₁'), (hlt h₂ h₂').trans_eq (hc _),
                (hc _).symm.trans_lt (hlt h₃ h₃'), (hlt h₄ h₄').trans_eq (hc _)⟩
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
      (Filter.eventually_all.2 fun hd : ∀ e < d, ¬ IsConstantAt (toShape τ i) e =>
        (small _ (sub_pos.2 (z.fits i d hd l).2.1)).and
          (small _ (sub_pos.2 (z.fits i d hd l).2.2.1))).and
        (small _ (half_pos (sub_pos.2 (z.lo_lt_hi i d l))))).and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  refine ⟨ε, hε, { lo := fun i d l => z.lo i d l + ε
                   hi := fun i d l => z.hi i d l - ε
                   lo_lt_hi := fun i d l => by linarith [(h i d l).2]
                   gap := fun i d l l' hl => by linarith [z.gap i d l l' hl]
                   fits := fun i d hd l => by
                     obtain ⟨h₁, h₂, h₃, h₄⟩ := z.fits i d hd l
                     have h₅ := (h i d l).1 hd
                     refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h₅.1, h₅.2]
                   nested := fun i j h d l l' hl => ⟨add_le_add_left (z.nested h d hl).1 ε,
                     sub_le_sub_right (z.nested h d hl).2 ε⟩ }, ?_⟩
  ext (x | x)
  · simp only [coordinates, Sum.elim_inl, Pi.sub_apply, Function.const_apply]
    ring
  · rfl

variable (τ) in
/-- There is a nested family of flag grids if the intervals to which the grids are subordinate are
not empty and move to the right. -/
theorem nonempty (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) : Nonempty (NestedGrids a b τ) := by
  obtain ⟨z⟩ := Grid.NestedGrids.nonempty (overChain τ) hab ha hb
  exact ⟨{ lo := z.lo
           hi := z.hi
           lo_lt_hi := z.lo_lt_hi
           gap := fun i d l l' h => z.gap i d h
           fits := fun i d _ l => ⟨z.lo_gt i d l, z.lo_lt i d l, z.hi_gt i d l, z.hi_lt i d l⟩
           nested := fun i j h d l l' hl => z.nested h d hl }⟩

end NestedGrids

/-- **The flag grids over a chain of shapes form a preorder with weakly contractible nerve**, if the
intervals to which the grids are subordinate are not empty and move to the right. -/
theorem isContractible_nerve_chainLift (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) {N : ℕ} (τ : ComposableArrows (ULiftHom.{u} (Globular.{u} K)) N) :
    Nonempty (ChainLift (liftedBase a b) τ) ∧
      IsContractible (nerve (ChainLift (liftedBase a b) τ)) := by
  have hne : Nonempty (ChainLift (liftedBase a b) τ) :=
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

end FlagGrid

end FactorizationHomology
