import Canon.Lemmas.DecompositionSpace.BingWhitehead.Decomposition
import Canon.Lemmas.DecompositionSpace.BingWhitehead.Patterns
import Canon.Lemmas.DiscEmbedding.Endgame.BingPlane
import Canon.Lemmas.DiscEmbedding.Endgame.LevelTori
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Level tori from blocks of towers

The handle side of the endgame starts from blocks: pieces of Bing–Whitehead towers, long enough to
use up the chambers of the torus they are put in, followed by one stage of charted Bing
components. A supplier gives such a block for every torus, branch and number of chambers. Placing
the blocks by shrinking isotopies, word by word, gives `LevelTori` in the solid torus, and each
new torus is the old one composed with an isotopy fixed on the boundary and the pattern of the
block.
-/

open Set Function Metric Topology BingWhitehead DecompositionSpace
open scoped unitInterval

namespace DiscEmbedding

attribute [local instance] Tower.finite

noncomputable section

/-- The components of one last Bing stage, with their charts, sides and discs. -/
structure ChartedPattern where
  /-- The components. -/
  Index : Type
  /-- There are finitely many. -/
  finite : Finite Index
  /-- The embeddings of the components. -/
  map : Index → C(SolidTorus ℂ, SolidTorus ℂ)
  /-- The charts about them. -/
  chart : Index → ℂ × ℝ → SolidTorus ℂ
  /-- The half thickness of a component in its chart. -/
  thick : Index → ℝ
  /-- The half width of a component in its chart. -/
  width : Index → ℝ
  /-- The side of the disc of a component. -/
  side : Index → Bool
  thick_pos : ∀ i, 0 < thick i
  thick_lt_one : ∀ i, thick i < 1
  width_pos : ∀ i, 0 < width i
  map_injective : ∀ i, Injective (map i)
  isOpenEmbedding : ∀ i, IsOpenEmbedding (chart i)
  chart_mem_interior : ∀ i q, chart i q ∈ torusInterior ℂ
  range_map : ∀ i, range (map i) = chart i '' shell (thick i) (width i)
  image_map : ∀ i, map i '' torusInterior ℂ = chart i '' openShell (thick i) (width i)
  disjoint_map : Pairwise fun i j => Disjoint (range (map i)) (range (map j))
  disjoint_disc : ∀ i j, i ≠ j → side i = side j →
    Disjoint (chart i '' flatDisc (1 - thick i)) (chart j '' flatDisc (1 - thick j))

attribute [local instance] ChartedPattern.finite

/-- A block for a torus with `k` pairs of chambers, leading to states of type `Node`: stages using
up the chambers, then one stage of charted components. -/
structure Block (Node : Type*) (k : ℕ) where
  /-- The stages. -/
  tower : Tower ℂ
  /-- The block starts in one torus. -/
  root : Unique (tower.Index 0)
  /-- The number of stages. -/
  length : ℕ
  count_eq_zero : tower.count k length = 0
  /-- The last stage in each torus reached. -/
  pattern : tower.Index length → ChartedPattern
  /-- The state with which a new torus continues. -/
  next : ∀ j, (pattern j).Index → Node

/-- A supplier of blocks: for the root and for every state and branch, and any number of
chambers. -/
structure BlockSupplier where
  /-- The states. -/
  Node : Type
  /-- The first block. -/
  start : ∀ k, Block Node k
  /-- The block of a state and a branch. -/
  branch : Node → Bool → ∀ k, Block Node k

variable {S : BlockSupplier}

/-- A torus placed in the solid torus with its chart and the state with which to continue. -/
structure PlacedTorus (S : BlockSupplier) where
  /-- The state. -/
  node : S.Node
  /-- The embedding of the torus. -/
  emb : C(SolidTorus ℂ, SolidTorus ℂ)
  /-- The chart about it. -/
  chart : ℂ × ℝ → SolidTorus ℂ
  /-- The half thickness in the chart. -/
  thick : ℝ
  /-- The half width in the chart. -/
  width : ℝ
  /-- The side of the disc. -/
  side : Bool
  thick_pos : 0 < thick
  thick_lt_one : thick < 1
  width_pos : 0 < width
  emb_injective : Injective emb
  isOpenEmbedding : IsOpenEmbedding chart
  range_emb : range emb = chart '' shell thick width
  image_emb : emb '' torusInterior ℂ = chart '' openShell thick width

/-- Finitely many placed tori with disjoint images and disjoint discs on each side. -/
structure PlacedFamily (S : BlockSupplier) where
  /-- The tori. -/
  Index : Type
  /-- There are finitely many. -/
  finite : Finite Index
  /-- The placed tori. -/
  torus : Index → PlacedTorus S
  disjoint_emb : Pairwise fun i j => Disjoint (range (torus i).emb) (range (torus j).emb)
  disjoint_disc : ∀ i j, i ≠ j → (torus i).side = (torus j).side →
    Disjoint ((torus i).chart '' flatDisc (1 - (torus i).thick))
      ((torus j).chart '' flatDisc (1 - (torus j).thick))

/-- An embedding of the solid torus with open image of its interior. -/
structure IsSolidTorusEmbedding (e : C(SolidTorus ℂ, SolidTorus ℂ)) : Prop where
  injective : Injective e
  isOpen_image : IsOpen (e '' torusInterior ℂ)

/-- Embedded families stay embedded from stage to stage. -/
theorem isEmbeddedFamily_torus {X : Type*} [TopologicalSpace X] [T2Space X] :
    ∀ (n : ℕ) {T : Tower ℂ} {e : T.Index 0 → C(SolidTorus ℂ, X)},
      Tower.IsEmbeddedFamily e → Tower.IsEmbeddedFamily (T.torus e n)
  | 0, T, e, he => he
  | n + 1, T, e, he => by
    have heq : T.torus e (n + 1) = T.shift.torus (T.childTori e) n :=
      funext fun j => ContinuousMap.ext (T.torus_succ e n j)
    rw [heq]
    exact isEmbeddedFamily_torus n he.childTori

variable {e : C(SolidTorus ℂ, SolidTorus ℂ)} {ε : ℝ}

/-- The least number of chambers with which a block can be placed in the torus `e`. -/
def chamberCount (e : C(SolidTorus ℂ, SolidTorus ℂ)) (hε : 0 < ε) : ℕ :=
  open scoped Classical in Nat.find (p := fun k => HasChambers e k ε)
    ⟨_, (exists_hasChambers (fun _ : Unit => e) hε).choose_spec.2 ()⟩

theorem hasChambers_chamberCount (hε : 0 < ε) : HasChambers e (chamberCount e hε) ε :=
  open scoped Classical in Nat.find_spec (p := fun k => HasChambers e k ε) _

/-- A small torus needs no chambers. -/
theorem chamberCount_eq_zero (hε : 0 < ε) (h : diam (range e) < ε) : chamberCount e hε = 0 := by
  classical
  exact (Nat.find_eq_zero _).2 ⟨fun _ => h, fun h0 => absurd h0 (lt_irrefl 0)⟩

theorem exists_blockIsotopy {Node : Type*} (hε : 0 < ε)
    (B : Block Node (chamberCount e hε)) :
    ∃ G : SupportedIsotopy (SolidTorus ℂ) (torusInterior ℂ),
      ∀ j, diam (range fun p => e (G.slice 1 (B.tower.rel B.length j p))) < ε := by
  obtain ⟨H, hH⟩ := exists_small_stage B.length B.tower (fun _ => e) (chamberCount e hε)
    (fun _ => hasChambers_chamberCount hε) B.count_eq_zero
  refine ⟨H B.root.default, fun j => ?_⟩
  have h := hH j
  rw [show B.tower.anc B.length j = B.root.default from B.root.uniq _] at h
  exact h

/-- The isotopy with which a block is placed. -/
def blockIsotopy {Node : Type*} (hε : 0 < ε) (B : Block Node (chamberCount e hε)) :
    SupportedIsotopy (SolidTorus ℂ) (torusInterior ℂ) :=
  (exists_blockIsotopy hε B).choose

/-- A stage of a placed block. -/
def blockTorus (hε : 0 < ε) (B : Block S.Node (chamberCount e hε)) (j : B.tower.Index B.length) :
    C(SolidTorus ℂ, SolidTorus ℂ) :=
  (e.comp ((blockIsotopy hε B).slice 1 : C(SolidTorus ℂ, SolidTorus ℂ))).comp
    (B.tower.rel B.length j)

theorem blockTorus_family (he : IsSolidTorusEmbedding e) (hε : 0 < ε)
    (B : Block S.Node (chamberCount e hε)) : Tower.IsEmbeddedFamily (blockTorus hε B) := by
  set g := (blockIsotopy hε B).slice 1
  have hg : g '' torusInterior ℂ = torusInterior ℂ := by
    have h1 : g '' (torusInterior ℂ)ᶜ = (torusInterior ℂ)ᶜ :=
      (EqOn.image_eq fun p hp => (blockIsotopy hε B).slice_of_notMem 1 hp).trans (image_id' _)
    rw [image_compl_eq g.bijective, compl_inj_iff] at h1
    exact h1
  have hroot : Tower.IsEmbeddedFamily (fun _ : B.tower.Index 0 =>
      e.comp (g : C(SolidTorus ℂ, SolidTorus ℂ))) := by
    refine ⟨fun _ => he.injective.comp g.injective, fun _ => ?_,
      fun i j h => absurd ((B.root.uniq i).trans (B.root.uniq j).symm) h⟩
    rw [ContinuousMap.coe_comp, image_comp, ContinuousMap.coe_coe, hg]
    exact he.isOpen_image
  exact isEmbeddedFamily_torus B.length hroot

theorem diam_blockTorus (hε : 0 < ε) (B : Block S.Node (chamberCount e hε))
    (j : B.tower.Index B.length) : diam (range (blockTorus hε B j)) < ε :=
  (exists_blockIsotopy hε B).choose_spec j

theorem blockTorus_interior_subset (hε : 0 < ε) (B : Block S.Node (chamberCount e hε))
    (j : B.tower.Index B.length) :
    blockTorus hε B j '' torusInterior ℂ ⊆ e '' torusInterior ℂ := by
  have hrel : ∀ (m : ℕ) (j : B.tower.Index m) (p : SolidTorus ℂ), p ∈ torusInterior ℂ →
      B.tower.rel m j p ∈ torusInterior ℂ := by
    intro m
    induction m with
    | zero => exact fun _ _ hp => hp
    | succ m ih => exact fun j p _ => ih _ _ (B.tower.map_mem_interior m j p)
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(blockIsotopy hε B).slice 1 (B.tower.rel B.length j p), ?_, rfl⟩
  by_contra hn
  have h1 := (blockIsotopy hε B).slice_of_notMem 1 hn
  rw [((blockIsotopy hε B).slice 1).injective h1] at hn
  exact hn (hrel _ _ _ hp)

/-- The torus of the component `i` in the stage `j` of a placed block. -/
def placeTorus (he : IsSolidTorusEmbedding e) (hε : 0 < ε)
    (B : Block S.Node (chamberCount e hε)) (c : Σ j, (B.pattern j).Index) : PlacedTorus S where
  node := B.next c.1 c.2
  emb := (blockTorus hε B c.1).comp ((B.pattern c.1).map c.2)
  chart := blockTorus hε B c.1 ∘ (B.pattern c.1).chart c.2
  thick := (B.pattern c.1).thick c.2
  width := (B.pattern c.1).width c.2
  side := (B.pattern c.1).side c.2
  thick_pos := (B.pattern c.1).thick_pos c.2
  thick_lt_one := (B.pattern c.1).thick_lt_one c.2
  width_pos := (B.pattern c.1).width_pos c.2
  emb_injective := ((blockTorus_family he hε B).injective c.1).comp
    ((B.pattern c.1).map_injective c.2)
  isOpenEmbedding := by
    have hf := blockTorus_family he hε B
    have hp := (B.pattern c.1).isOpenEmbedding c.2
    have hemb := (blockTorus hε B c.1).continuous.isClosedEmbedding (hf.injective c.1)
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((blockTorus hε B c.1).continuous.comp hp.continuous) ((hf.injective c.1).comp hp.injective)
      fun U hU => ?_
    obtain ⟨O, hO, hOU⟩ := hemb.isInducing.isOpen_iff.1 (hp.isOpenMap U hU)
    have hsub : (B.pattern c.1).chart c.2 '' U ⊆ torusInterior ℂ := by
      rintro _ ⟨q, -, rfl⟩
      exact (B.pattern c.1).chart_mem_interior _ _
    rw [image_comp, ← inter_eq_left.2 hsub, image_inter (hf.injective c.1), ← hOU,
      image_preimage_eq_inter_range, inter_assoc, inter_eq_right.2 (image_subset_range _ _)]
    exact hO.inter (hf.isOpen_image c.1)
  range_emb := by
    rw [ContinuousMap.coe_comp, range_comp, (B.pattern c.1).range_map, image_comp]
  image_emb := by
    rw [ContinuousMap.coe_comp, image_comp, (B.pattern c.1).image_map, image_comp]

theorem placeTorus_chart_subset (he : IsSolidTorusEmbedding e) (hε : 0 < ε)
    (B : Block S.Node (chamberCount e hε)) (c : Σ j, (B.pattern j).Index) :
    range (placeTorus he hε B c).chart ⊆ blockTorus hε B c.1 '' torusInterior ℂ := by
  rintro _ ⟨q, rfl⟩
  exact ⟨_, (B.pattern c.1).chart_mem_interior _ q, rfl⟩

theorem placeTorus_emb_subset (he : IsSolidTorusEmbedding e) (hε : 0 < ε)
    (B : Block S.Node (chamberCount e hε)) (c : Σ j, (B.pattern j).Index) :
    range (placeTorus he hε B c).emb ⊆ blockTorus hε B c.1 '' torusInterior ℂ := by
  rw [(placeTorus he hε B c).range_emb]
  exact (image_subset_range _ _).trans (placeTorus_chart_subset he hε B c)

theorem disjoint_placeTorus (he : IsSolidTorusEmbedding e) (hε : 0 < ε)
    (B : Block S.Node (chamberCount e hε)) {c d : Σ j, (B.pattern j).Index} (h : c ≠ d) :
    Disjoint (range (placeTorus he hε B c).emb) (range (placeTorus he hε B d).emb) := by
  obtain ⟨j, i⟩ := c
  obtain ⟨j', i'⟩ := d
  have hf := blockTorus_family he hε B
  by_cases hj : j = j'
  · subst hj
    show Disjoint (range ((blockTorus hε B j).comp _)) (range ((blockTorus hε B j).comp _))
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp]
    exact disjoint_image_of_injective (hf.injective j)
      ((B.pattern j).disjoint_map fun hi => h (by subst hi; rfl))
  · exact (hf.disjoint hj).mono
      ((placeTorus_emb_subset he hε B ⟨j, i⟩).trans (image_subset_range _ _))
      ((placeTorus_emb_subset he hε B ⟨j', i'⟩).trans (image_subset_range _ _))

theorem disjoint_placeDisc (he : IsSolidTorusEmbedding e) (hε : 0 < ε)
    (B : Block S.Node (chamberCount e hε)) {c d : Σ j, (B.pattern j).Index} (h : c ≠ d)
    (hs : (placeTorus he hε B c).side = (placeTorus he hε B d).side) :
    Disjoint ((placeTorus he hε B c).chart '' flatDisc (1 - (placeTorus he hε B c).thick))
      ((placeTorus he hε B d).chart '' flatDisc (1 - (placeTorus he hε B d).thick)) := by
  obtain ⟨j, i⟩ := c
  obtain ⟨j', i'⟩ := d
  have hf := blockTorus_family he hε B
  by_cases hj : j = j'
  · subst hj
    simp only [placeTorus, image_comp] at hs ⊢
    exact disjoint_image_of_injective (hf.injective j)
      ((B.pattern j).disjoint_disc i i' (fun hi => h (by subst hi; rfl)) hs)
  · exact (hf.disjoint hj).mono
      (((image_subset_range _ _).trans (placeTorus_chart_subset he hε B ⟨j, i⟩)).trans
        (image_subset_range _ _))
      (((image_subset_range _ _).trans (placeTorus_chart_subset he hε B ⟨j', i'⟩)).trans
        (image_subset_range _ _))

/-- The tori of the first block. -/
def firstFamily (S : BlockSupplier) : PlacedFamily S :=
  have he : IsSolidTorusEmbedding (ContinuousMap.id (SolidTorus ℂ)) :=
    ⟨injective_id, by rw [ContinuousMap.coe_id, image_id]; exact isOpen_torusInterior⟩
  let B := S.start (chamberCount (ContinuousMap.id (SolidTorus ℂ)) three_pos)
  { Index := Σ j, (B.pattern j).Index
    finite := inferInstance
    torus := placeTorus he three_pos B
    disjoint_emb := fun _ _ h => disjoint_placeTorus he three_pos B h
    disjoint_disc := fun _ _ h => disjoint_placeDisc he three_pos B h }

theorem PlacedTorus.isSolidTorusEmbedding (P : PlacedTorus S) :
    IsSolidTorusEmbedding P.emb :=
  ⟨P.emb_injective, P.image_emb ▸ P.isOpenEmbedding.isOpenMap _ (isOpen_openShell _ _)⟩

/-- The block put into a placed torus for one branch. -/
def PlacedTorus.block (P : PlacedTorus S) (x : Bool) (hε : 0 < ε) :
    Block S.Node (chamberCount P.emb hε) :=
  S.branch P.node x (chamberCount P.emb hε)

attribute [local instance] PlacedFamily.finite

/-- The tori of the next word. -/
def nextFamily (F : PlacedFamily S) (x : Bool) (hε : 0 < ε) : PlacedFamily S where
  Index := Σ i, Σ j, (((F.torus i).block x hε).pattern j).Index
  finite := inferInstance
  torus c := placeTorus (F.torus c.1).isSolidTorusEmbedding hε ((F.torus c.1).block x hε) c.2
  disjoint_emb := by
    rintro ⟨i, c⟩ ⟨i', c'⟩ h
    by_cases hi : i = i'
    · subst hi
      exact disjoint_placeTorus _ hε _ fun hc => h (by subst hc; rfl)
    · refine (F.disjoint_emb hi).mono ?_ ?_ <;>
        exact (placeTorus_emb_subset _ hε _ _).trans
          ((blockTorus_interior_subset hε _ _).trans (image_subset_range _ _))
  disjoint_disc := by
    rintro ⟨i, c⟩ ⟨i', c'⟩ h hs
    by_cases hi : i = i'
    · subst hi
      exact disjoint_placeDisc _ hε _ (fun hc => h (by subst hc; rfl)) hs
    · refine (F.disjoint_emb hi).mono ?_ ?_ <;>
        exact ((image_subset_range _ _).trans (placeTorus_chart_subset _ hε _ _)).trans
          ((blockTorus_interior_subset hε _ _).trans (image_subset_range _ _))

/-- The tori of all words; at the word `x :: w` the images are smaller than one over the length
plus one. -/
def placedFamily (S : BlockSupplier) : List Bool → PlacedFamily S
  | [] => firstFamily S
  | x :: w => nextFamily (placedFamily S w) x
      (show (0 : ℝ) < 1 / (w.length + 1) by positivity)

/-- **Level tori from blocks.** -/
def towerLevelTori (S : BlockSupplier) : LevelTori ℂ (SolidTorus ℂ) where
  Index w := (placedFamily S w).Index
  finite w := (placedFamily S w).finite
  chart w i := ((placedFamily S w).torus i).chart
  isOpenEmbedding w i := ((placedFamily S w).torus i).isOpenEmbedding
  thick w i := ((placedFamily S w).torus i).thick
  width w i := ((placedFamily S w).torus i).width
  thick_pos w i := ((placedFamily S w).torus i).thick_pos
  thick_lt_one w i := ((placedFamily S w).torus i).thick_lt_one
  width_pos w i := ((placedFamily S w).torus i).width_pos
  side w i := ((placedFamily S w).torus i).side
  disjoint_torus w i j h := by
    rw [← PlacedTorus.range_emb, ← PlacedTorus.range_emb]
    exact (placedFamily S w).disjoint_emb h
  disjoint_disc w := (placedFamily S w).disjoint_disc
  nested w x c := by
    refine ⟨c.1, ?_⟩
    rw [← PlacedTorus.image_emb]
    exact (placeTorus_chart_subset ((placedFamily S w).torus c.1).isSolidTorusEmbedding _ _ _).trans
      (blockTorus_interior_subset _ _ _)
  small ε hε := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n + 1, fun w hw i p q => ?_⟩
    cases w with
    | nil => simp at hw
    | cons x w =>
      have hsub : ∀ r, ((placedFamily S (x :: w)).torus i).chart r ∈
          range (blockTorus _ (((placedFamily S w).torus i.1).block x
            (show (0 : ℝ) < 1 / (w.length + 1) by positivity)) i.2.1) := fun r =>
        ⟨_, rfl⟩
      refine (dist_le_diam_of_mem ?_ (hsub p) (hsub q)).trans
        ((diam_blockTorus _ _ _).le.trans (le_trans ?_ hn.le))
      · exact (isCompact_range (ContinuousMap.continuous _)).isBounded
      · refine one_div_le_one_div_of_le (by positivity) ?_
        simp only [List.length_cons] at hw
        exact_mod_cast (by omega : n + 1 ≤ w.length + 1)

end

end DiscEmbedding
