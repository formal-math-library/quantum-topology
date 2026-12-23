import Canon.ClassicalLanglands.BeilinsonDrinfeld.Factorisation
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenGluing

/-!
# Modifications near separate blocks

For a point of `X^J` whose blocks are separated, the complements of the graphs of the other blocks
cover `X × T` and meet pairwise in the complement of all graphs. So a point of the
Beilinson–Drinfeld Grassmannian over it has exactly one part near each block, and the parts
determine it and may be prescribed.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace BeilinsonDrinfeldGrassmannian

open AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

section Coordinates

variable {I J : Type u} [Finite J] (φ : J → I) {T T' : Over (Spec k)}

/-- A coordinate of a block is a coordinate. -/
theorem coord_blockCoords (x : T ⟶ power X J) (i : I) (j : {j // φ j = i}) :
    coord (blockCoords φ x i) j = coord x j :=
  coord_comp_powerMap _ _ _

/-- The blocks of a point put together from blocks. -/
theorem blockCoords_joinBlocks (x : ∀ i, T ⟶ power X {j // φ j = i}) (i : I) :
    blockCoords φ (joinBlocks φ x) i = x i := by
  refine power_hom_ext fun ⟨j, hj⟩ => ?_
  subst hj
  rw [coord_blockCoords, joinBlocks, coord_tuple]

/-- A point is put together from its blocks. -/
theorem joinBlocks_blockCoords (x : T ⟶ power X J) :
    joinBlocks φ (fun i => blockCoords φ x i) = x :=
  power_hom_ext fun j => by rw [joinBlocks, coord_tuple, coord_blockCoords]

/-- The blocks of a point over a changed test scheme. -/
theorem blockCoords_comp (f : T' ⟶ T) (x : T ⟶ power X J) (i : I) :
    blockCoords φ (f ≫ x) i = f ≫ blockCoords φ x i :=
  Category.assoc _ _ _

end Coordinates

variable [IsSeparated X.hom] {I J : Type u} [Finite J] {φ : J → I} {T T' : Over (Spec k)}

/-- A point avoids all graphs if and only if it avoids those of a block and those of the other
blocks. -/
theorem offGraphs_eq_inf (x : T ⟶ power X J) (i : I) :
    offGraphs x = offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)) ⊓
      offGraphs (blockCoords φ x i) := by
  refine le_antisymm (le_inf (offGraphs_le_powerMap _ x) (offGraphs_le_powerMap _ x))
    fun z hz => mem_offGraphs.2 fun j => ?_
  by_cases hj : φ j = i
  · simpa only [coord_blockCoords] using mem_offGraphs.1 hz.2 ⟨j, hj⟩
  · simpa only [coord_comp_powerMap] using mem_offGraphs.1 hz.1 ⟨j, hj⟩

/-- On the complement of the other blocks, avoiding all graphs is avoiding those of the block. -/
theorem preimage_offGraphs_eq (x : T ⟶ power X J) (i : I) :
    (offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))).ι ⁻¹ᵁ offGraphs x =
      (offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))).ι ⁻¹ᵁ
        offGraphs (blockCoords φ x i) := by
  refine le_antisymm (Scheme.Hom.preimage_mono _ (offGraphs_le_powerMap _ x)) fun z hz => ?_
  show (offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))).ι z ∈ offGraphs x
  rw [offGraphs_eq_inf x i]
  exact ⟨z.2, hz⟩

/-- For separated blocks, every point avoids a block or the others. -/
theorem sup_offGraphs_eq_top {x : T ⟶ power X J} (h : IsBlockSeparated φ x) (i : I) :
    offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)) ⊔
      offGraphs (blockCoords φ x i) = ⊤ := by
  refine top_unique fun z _ => ?_
  by_contra hz
  obtain ⟨h₁, h₂⟩ := not_or.1 hz
  rw [SetLike.mem_coe, mem_offGraphs, not_forall_not] at h₁ h₂
  obtain ⟨j, hj⟩ := h₁
  obtain ⟨j', hj'⟩ := h₂
  rw [coord_comp_powerMap] at hj
  rw [coord_blockCoords] at hj'
  exact Set.disjoint_left.1 (h j j' fun e => j.2 (e.trans j'.2)) hj hj'

/-- For separated blocks, every point avoids all blocks but one. -/
theorem exists_mem_offGraphs [Nonempty I] {x : T ⟶ power X J} (h : IsBlockSeparated φ x)
    (z : (X ⊗ T).left) :
    ∃ i, z ∈ offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)) := by
  by_cases hz : ∃ j, z ∈ Set.range (graph (coord x j)).left
  · obtain ⟨j, hj⟩ := hz
    refine ⟨φ j, mem_offGraphs.2 fun l hl => ?_⟩
    rw [coord_comp_powerMap] at hl
    exact Set.disjoint_left.1 (h l j l.2) hl hj
  · obtain ⟨i⟩ := (inferInstance : Nonempty I)
    refine ⟨i, mem_offGraphs.2 fun l hl => hz ⟨l, ?_⟩⟩
    rwa [coord_comp_powerMap] at hl

/-- Avoiding all blocks but one, for two blocks, is avoiding all graphs. -/
theorem inf_offGraphs_le (x : T ⟶ power X J) {i l : I} (hil : i ≠ l) :
    offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)) ⊓
      offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ l} → J)) ≤ offGraphs x := by
  refine fun z hz => mem_offGraphs.2 fun j => ?_
  by_cases hj : φ j = i
  · simpa only [coord_comp_powerMap] using mem_offGraphs.1 hz.2 ⟨j, fun e => hil (hj.symm.trans e)⟩
  · simpa only [coord_comp_powerMap] using mem_offGraphs.1 hz.1 ⟨j, hj⟩

/-- The complement of the other blocks of a block avoids each other block. -/
theorem offGraphs_le_blockCoords (x : T ⟶ power X J) {i l : I} (hil : i ≠ l) :
    offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ l} → J)) ≤
      offGraphs (blockCoords φ x i) := fun z hz => mem_offGraphs.2 fun j => by
  rw [coord_blockCoords]
  simpa only [coord_comp_powerMap] using mem_offGraphs.1 hz ⟨j, fun e => hil (j.2.symm.trans e)⟩

/-- Inverse images along the two ways around a square agree. -/
theorem pullbackOpen_square {G : Over (Spec k)} [GrpObj G] {Y Y₁ Y' Z : Over (Spec k)}
    {U : Y.left.Opens} {U₁ : Y₁.left.Opens} {U' : Y'.left.Opens} {W : Z.left.Opens}
    (c : TrivialisedTorsor.Class G (openInclusion U)) {f : Y' ⟶ Y} {q : Z ⟶ Y'} {p : Y₁ ⟶ Y}
    {g : Z ⟶ Y₁} (w : q ≫ f = g ≫ p) (hf : U' ≤ f.left ⁻¹ᵁ U) (hq : W ≤ q.left ⁻¹ᵁ U')
    (hp : U₁ ≤ p.left ⁻¹ᵁ U) (hg : W ≤ g.left ⁻¹ᵁ U₁) :
    (c.pullbackOpen f hf).pullbackOpen q hq = (c.pullbackOpen p hp).pullbackOpen g hg :=
  ((TrivialisedTorsor.Class.pullbackOpen_pullbackOpen c _ _ _ _).trans
    (TrivialisedTorsor.Class.pullbackOpen_congr c w _)).trans
    (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen c _ _ _ _).symm

variable {G : Over (Spec k)} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- For opens `U ⊔ O = ⊤`, restriction to `U` is bijective on classes trivialised on `O`, the
intersection being named freely. -/
theorem pullbackOpen_bijective_of_eq {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {Y : Over B} {U O : Y.left.Opens}
    {U' : (U : Scheme.{u}).Opens} (h : U ⊔ O = ⊤) (hU' : U' = U.ι ⁻¹ᵁ O) :
    Function.Bijective fun c : TrivialisedTorsor.Class G (openInclusion O) =>
      c.pullbackOpen (openInclusion U) (le_of_eq hU') := by
  subst hU'
  exact pullbackOpen_bijective h

/-- **A point with separated blocks has exactly one part near each block.** -/
theorem existsUnique_isBlockPart (a : Point X G J T) (h : IsBlockSeparated φ a.x) (i : I) :
    ∃! b, IsBlockPart φ i a b := by
  have hb := pullbackOpen_bijective_of_eq (G := G) (sup_offGraphs_eq_top h i)
    (preimage_offGraphs_eq a.x i)
  obtain ⟨c, hc⟩ := hb.2 (a.cls.pullbackOpen
    (openInclusion (offGraphs (a.x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)))) le_rfl)
  refine ⟨⟨blockCoords φ a.x i, c⟩, ⟨rfl, hc.symm⟩, ?_⟩
  rintro ⟨x', c'⟩ ⟨hx, hc'⟩
  obtain rfl : x' = blockCoords φ a.x i := hx
  exact congrArg (Point.mk _) (hb.1 (hc'.symm.trans hc.symm))

/-- **Classes on the complements of the other blocks glue.** -/
theorem existsUnique_glue_blocks [Finite I] [Nonempty I] {x : T ⟶ power X J}
    (h : IsBlockSeparated φ x)
    (c : ∀ i, TrivialisedTorsor.Class G (openInclusion
      (Y := Over.mk ((offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))).ι ≫
        (X ⊗ T).hom))
      ((offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))).ι ⁻¹ᵁ offGraphs x))) :
    ∃! d : TrivialisedTorsor.Class G (openInclusion (offGraphs x)), ∀ i,
      d.pullbackOpen (openInclusion (offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))))
        le_rfl = c i := by
  classical
  have hex : ∀ s : Finset I, ∃ d : TrivialisedTorsor.Class G (openInclusion (offGraphs x)),
      ∀ i ∈ s, d.pullbackOpen
        (openInclusion (offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)))) le_rfl =
          c i := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨TrivialisedTorsor.Class.unit G _, by simp⟩
    | @insert l s _ ih =>
      obtain ⟨d₀, hd₀⟩ := ih
      obtain ⟨d, hd, hd'⟩ := exists_pullbackOpen_pair (sup_offGraphs_eq_top h l)
        (offGraphs_le_powerMap _ x) (offGraphs_le_powerMap _ x) (offGraphs_eq_inf x l).ge (c l)
        (d₀.pullbackOpen (openInclusion (offGraphs (blockCoords φ x l))) le_rfl)
      refine ⟨d, fun i hi => ?_⟩
      obtain rfl | hil := eq_or_ne i l
      · exact hd
      have hle := offGraphs_le_blockCoords (φ := φ) x (Ne.symm hil)
      have key : ∀ e : TrivialisedTorsor.Class G (openInclusion (offGraphs x)),
          (e.pullbackOpen (openInclusion (offGraphs (blockCoords φ x l))) le_rfl).pullbackOpen
              (openLE hle) (U' := (offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} →
                J))).ι ⁻¹ᵁ offGraphs x) (fun z hz => by
                show (offGraphs (blockCoords φ x l)).ι ((openLE hle).left z) ∈ offGraphs x
                exact (congrArg (fun t => t.left z)
                  (openLE_comp_inclusion hle)).symm ▸ hz) =
            e.pullbackOpen (openInclusion (offGraphs (x ≫ powerMap X (Subtype.val :
              {j // φ j ≠ i} → J)))) le_rfl := fun e =>
        (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen e _ _ _ _).trans
          (TrivialisedTorsor.Class.pullbackOpen_congr e (openLE_comp_inclusion hle) _)
      exact ((key d).symm.trans ((congrArg (fun t => TrivialisedTorsor.Class.pullbackOpen t
        (openLE hle) _) hd').trans (key d₀))).trans
          (hd₀ i (Finset.mem_of_mem_insert_of_ne hi hil))
  cases nonempty_fintype I
  obtain ⟨d, hd⟩ := hex Finset.univ
  refine ⟨d, fun i => hd i (Finset.mem_univ i), fun d' hd' => ?_⟩
  exact eq_of_pullbackOpen_family (exists_mem_offGraphs h)
    (fun i => offGraphs_le_powerMap _ x) (fun _ _ => inf_offGraphs_le x)
    fun i => (hd' i).trans (hd i (Finset.mem_univ i)).symm

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The parts have the blocks as coordinates. -/
theorem joinBlocks_eq_of_isBlockPart {a : Point X G J T} {b : ∀ i, Point X G {j // φ j = i} T}
    (h : ∀ i, IsBlockPart φ i a (b i)) : joinBlocks φ (fun i => (b i).x) = a.x :=
  (congrArg (joinBlocks φ) (funext fun i => (h i).1)).trans (joinBlocks_blockCoords φ a.x)

/-- **A point with separated blocks is determined by its parts.** -/
theorem eq_of_isBlockPart [Finite I] [Nonempty I] {a a' : Point X G J T}
    (hs : IsBlockSeparated φ a.x) {b : ∀ i, Point X G {j // φ j = i} T}
    (h : ∀ i, IsBlockPart φ i a (b i)) (h' : ∀ i, IsBlockPart φ i a' (b i)) : a = a' := by
  have hx := (joinBlocks_eq_of_isBlockPart h).symm.trans (joinBlocks_eq_of_isBlockPart h')
  obtain ⟨x, c⟩ := a
  obtain ⟨x', c'⟩ := a'
  obtain rfl : x = x' := hx
  refine congrArg (Point.mk x) ((existsUnique_glue_blocks hs fun i => c.pullbackOpen
    (openInclusion (offGraphs (x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)))) le_rfl).unique
      (fun _ => rfl) fun i => ?_)
  exact (h' i).2.trans (h i).2.symm

/-- **Parts near separated blocks may be prescribed.** -/
theorem exists_forall_isBlockPart [Finite I] [Nonempty I]
    (b : ∀ i, Point X G {j // φ j = i} T)
    (hs : IsBlockSeparated φ (joinBlocks φ fun i => (b i).x)) :
    ∃ a : Point X G J T, IsBlockSeparated φ a.x ∧ ∀ i, IsBlockPart φ i a (b i) := by
  have hx : ∀ i, (b i).x = blockCoords φ (joinBlocks φ fun i => (b i).x) i := fun i =>
    (blockCoords_joinBlocks φ (fun i => (b i).x) i).symm
  obtain ⟨d, hd, -⟩ := existsUnique_glue_blocks hs fun i => (b i).cls.pullbackOpen
    (openInclusion (offGraphs ((joinBlocks φ fun i => (b i).x) ≫
      powerMap X (Subtype.val : {j // φ j ≠ i} → J))))
    (Scheme.Hom.preimage_mono _ (hx i ▸ offGraphs_le_powerMap Subtype.val
      (joinBlocks φ fun i => (b i).x) : offGraphs (joinBlocks φ fun i => (b i).x) ≤
        offGraphs (b i).x))
  exact ⟨⟨_, d⟩, hs, fun i => ⟨hx i, hd i⟩⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Parts pull back to parts. -/
theorem isBlockPart_map {a : Point X G J T} {i : I} {b : Point X G {j // φ j = i} T}
    (h : IsBlockPart φ i a b) (f : T' ⟶ T) : IsBlockPart φ i (a.map f) (b.map f) := by
  obtain ⟨hx, hc⟩ := h
  refine ⟨(congrArg (f ≫ ·) hx).trans (blockCoords_comp φ f a.x i).symm, ?_⟩
  have hV : offGraphs ((f ≫ a.x) ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)) ≤
      (X ◁ f).left ⁻¹ᵁ offGraphs (a.x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)) := by
    rw [Category.assoc]
    exact offGraphs_comp_le f _
  have w := (openRestriction_comp_inclusion (X ◁ f) hV).symm
  have hg : (offGraphs ((f ≫ a.x) ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))).ι ⁻¹ᵁ
      offGraphs (f ≫ a.x) ≤ (openRestriction (X ◁ f) hV).left ⁻¹ᵁ
      ((offGraphs (a.x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))).ι ⁻¹ᵁ
        offGraphs a.x) := fun z hz => by
    show (offGraphs (a.x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))).ι
      ((openRestriction (X ◁ f) hV).left z) ∈ offGraphs a.x
    exact (congrArg (fun t => t.left z) (openRestriction_comp_inclusion (X ◁ f) hV)).symm ▸
      offGraphs_comp_le f a.x hz
  exact (pullbackOpen_square a.cls w _ _ _ hg).trans
    ((congrArg (fun t => TrivialisedTorsor.Class.pullbackOpen t _ hg) hc).trans
      (pullbackOpen_square b.cls w _ _ _ hg).symm)

/-- The parts of the trivial point are trivial. -/
theorem isBlockPart_trivial (x : T ⟶ power X J) (i : I) :
    IsBlockPart φ i (⟨x, TrivialisedTorsor.Class.unit G _⟩ : Point X G J T)
      ⟨blockCoords φ x i, TrivialisedTorsor.Class.unit G _⟩ :=
  ⟨rfl, (TrivialisedTorsor.Class.pullbackOpen_trivial _ _).trans
    (TrivialisedTorsor.Class.pullbackOpen_trivial _ _).symm⟩

omit [IsSeparated X.hom] in
/-- The coordinates repeated along a surjection have separated blocks. -/
theorem isBlockSeparated_powerMap {K : Type u} [Finite K] (ψ : K → J) {x : T ⟶ power X J}
    (h : IsBlockSeparated φ x) : IsBlockSeparated (φ ∘ ψ) (x ≫ powerMap X ψ) := fun l l' hne => by
  rw [coord_comp_powerMap, coord_comp_powerMap]
  exact h _ _ hne

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- **Repeating coordinates repeats them in the parts.** -/
theorem isBlockPart_repeatCoordinates {K : Type u} [Finite K] {ψ : K → J}
    (hψ : Function.Surjective ψ) {a : Point X G J T} {i : I} {b : Point X G {j // φ j = i} T}
    (h : IsBlockPart φ i a b)
    (hψi : Function.Surjective (Subtype.map ψ (fun _ hl => hl) :
      {l // (φ ∘ ψ) l = i} → {j // φ j = i})) :
    IsBlockPart (φ ∘ ψ) i (a.repeatCoordinates hψ) (b.repeatCoordinates hψi) := by
  obtain ⟨hx, hc⟩ := h
  have hx' : b.x ≫ powerMap X (Subtype.map ψ (fun _ hl => hl) :
      {l // (φ ∘ ψ) l = i} → {j // φ j = i}) = blockCoords (φ ∘ ψ) (a.x ≫ powerMap X ψ) i := by
    refine power_hom_ext fun l => ?_
    rw [coord_comp_powerMap, hx, coord_blockCoords, coord_blockCoords, coord_comp_powerMap]
    rfl
  refine ⟨hx', ?_⟩
  have hV : offGraphs ((a.x ≫ powerMap X ψ) ≫
      powerMap X (Subtype.val : {l // (φ ∘ ψ) l ≠ i} → K)) ≤
      offGraphs (a.x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J)) :=
    fun z hz => mem_offGraphs.2 fun j => by
      obtain ⟨l, hl⟩ := hψ j
      have := mem_offGraphs.1 hz ⟨l, fun e => j.2 ((congrArg φ hl).symm.trans e)⟩
      rw [coord_comp_powerMap, coord_comp_powerMap] at this
      rw [coord_comp_powerMap]
      rwa [hl] at this
  have w : openInclusion (offGraphs ((a.x ≫ powerMap X ψ) ≫
      powerMap X (Subtype.val : {l // (φ ∘ ψ) l ≠ i} → K))) ≫ 𝟙 (X ⊗ T) =
      openLE hV ≫ openInclusion _ :=
    (Category.comp_id _).trans (openLE_comp_inclusion hV).symm
  have hg : (offGraphs ((a.x ≫ powerMap X ψ) ≫
      powerMap X (Subtype.val : {l // (φ ∘ ψ) l ≠ i} → K))).ι ⁻¹ᵁ offGraphs (a.x ≫ powerMap X ψ) ≤
      (openLE hV).left ⁻¹ᵁ ((offGraphs (a.x ≫ powerMap X (Subtype.val :
        {j // φ j ≠ i} → J))).ι ⁻¹ᵁ offGraphs a.x) := fun z hz => by
    show (offGraphs (a.x ≫ powerMap X (Subtype.val : {j // φ j ≠ i} → J))).ι
      ((openLE hV).left z) ∈ offGraphs a.x
    exact (congrArg (fun t => t.left z) (openLE_comp_inclusion hV)).symm ▸
      offGraphs_powerMap_le hψ a.x hz
  exact (pullbackOpen_square a.cls w _ _ _ hg).trans
    ((congrArg (fun t => TrivialisedTorsor.Class.pullbackOpen t _ hg) hc).trans
      (pullbackOpen_square b.cls w _ _ _ hg).symm)

end BeilinsonDrinfeldGrassmannian
