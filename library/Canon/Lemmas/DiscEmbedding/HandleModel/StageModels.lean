/-
Trees of embedded stage models.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.BlockHandles
import Canon.Lemmas.DiscEmbedding.Endgame.HandleShrink
import Canon.Lemmas.DiscEmbedding.HandleModel.GlueHandles

/-!
# Trees of stage models

On finitely many attaching maps into a space, models of stages are maps of the models of levelled
child handles, agreeing with the attaching maps on the edge, with new parts disjoint in a given
room. The children get new attaching maps, and the room less the models is left for them; of
a set to be covered they get what the low models, the part over the open disc with fibre
coordinate at most half, have missed. Models
on models glue to models of the composed handles. A tree of models with stages of given kinds
so gives a tower of these kinds with composed handles and one embedding of their model; a last
Bing stage makes it a block, with models of its handles.

## Main definitions

* `DiscEmbedding.StageModels`, `DiscEmbedding.StageModels.comp`: models and their gluing.
* `DiscEmbedding.HasStageModels`, `DiscEmbedding.HasLastModels`: trees of models.
* `DiscEmbedding.LeafCondition`, `DiscEmbedding.IsSigmaClosed`: leaf conditions which join over
  separated circles.

## Main results

* `DiscEmbedding.isSigmaClosed_hasStageModels`, `DiscEmbedding.isSigmaClosed_hasLastModels`: trees
  on separated circles make one.
* `DiscEmbedding.exists_towerModels_of_hasStageModels`: the tower of a tree.
* `DiscEmbedding.exists_blockModels_of_hasStageModels`: the block of a tree.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus StageKind torusInterior)

noncomputable section

attribute [local instance] BingWhitehead.Tower.finite ChartedPattern.finite

variable {X : Type*} [TopologicalSpace X]

/-- A condition on the attaching maps at the leaves of a tree, their room and what is left to be
covered. -/
abbrev LeafCondition (X : Type*) : Type _ :=
  ∀ ι : Type, (ι → ℂ × ℂ → X) → Set X → Set X → Prop

/-- Models of a stage on the attaching maps `α`, with children `κ` and new parts in `U`. -/
structure StageModels {ι : Type} (κ : Type) (α : ι → ℂ × ℂ → X) (U : Set X) where
  /-- The circle of a child. -/
  parent : κ → ι
  /-- The child handle. -/
  child : κ → ℂ × ℂ → ℂ × ℂ
  /-- Its back. -/
  back : κ → C(SolidTorus ℂ, SolidTorus ℂ)
  /-- The map of the model on a circle. -/
  map : ι → ℂ × ℂ → X
  isLevelled : ∀ c, IsLevelled (child c) (back c)
  disjoint : ∀ c d, parent c = parent d → c ≠ d →
    Disjoint (child c '' closedBall 0 1) (child d '' closedBall 0 1)
  continuousOn : ∀ i, ContinuousOn (map i)
    (handleModel fun c : {c // parent c = i} => child c.1)
  injOn : ∀ i, InjOn (map i) (handleModel fun c : {c // parent c = i} => child c.1)
  eqOn_edge : ∀ i, EqOn (map i) (α i) handleEdge
  mapsTo : ∀ i, MapsTo (map i)
    (handleModel (fun c : {c // parent c = i} => child c.1) ∩ {z | ‖z.1‖ < 1}) U
  disjoint_map : Pairwise (Disjoint on fun i =>
    map i '' (handleModel (fun c : {c // parent c = i} => child c.1) ∩ {z | ‖z.1‖ < 1}))

namespace StageModels

variable {ι κ μ : Type} {α : ι → ℂ × ℂ → X} {U : Set X} (S : StageModels κ α U)

/-- The children on a circle. -/
abbrev family (i : ι) : {c // S.parent c = i} → ℂ × ℂ → ℂ × ℂ := fun c => S.child c.1

/-- The attaching map of a child. -/
def attach (c : κ) : ℂ × ℂ → X := S.map (S.parent c) ∘ S.child c

/-- The room less the models. -/
def rest : Set X := U \ ⋃ i, S.map i '' handleModel (S.family i)

/-- The images of the low models: over the open disc, with fibre coordinate at most half. -/
def lowImage : Set X :=
  ⋃ i, S.map i '' (handleModel (S.family i) ∩ {z | ‖z.1‖ < 1 ∧ ‖z.2‖ ≤ 1 / 2})

theorem isHandleFamily (i : ι) : IsHandleFamily (S.family i) where
  isHandleMap c := ⟨_, (S.isLevelled c.1).isHandleMap⟩
  disjoint c d h := S.disjoint c.1 d.1 (c.2.trans d.2.symm) fun e => h (Subtype.ext e)

theorem mapsTo_child (c : κ) : MapsTo (S.child c) handleEdge
    (handleModel (S.family (S.parent c))) :=
  (S.isHandleFamily _).mapsTo_edge ⟨c, rfl⟩

theorem continuousOn_attach (c : κ) : ContinuousOn (S.attach c) handleEdge :=
  (S.continuousOn _).comp ((S.isLevelled c).isHandleMap.continuousOn.mono fun _ hz => hz.1)
    (S.mapsTo_child c)

theorem injOn_attach (c : κ) : InjOn (S.attach c) handleEdge :=
  (S.injOn _).comp ((S.isLevelled c).isHandleMap.injOn.mono fun _ hz => hz.1) (S.mapsTo_child c)

theorem disjoint_attach (c : κ) : Disjoint (S.attach c '' handleEdge) S.rest :=
  disjoint_left.2 fun y hy hy' => hy'.2 (mem_iUnion.2 ⟨S.parent c, by
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨_, S.mapsTo_child c hz, rfl⟩⟩)

variable {S} (S' : StageModels μ S.attach S.rest)

theorem handleModel_family_comp (i : ι) :
    handleModel (fun d : {d // S.parent (S'.parent d) = i} =>
        S.child (S'.parent d.1) ∘ S'.child d.1) =
      handleModel (S.family i) ∪
        ⋃ c : {c // S.parent c = i}, S.child c.1 '' handleModel (S'.family c.1) := by
  rw [← (S.isHandleFamily i).handleModel_comp fun c => S'.isHandleFamily c.1]
  refine (handleModel_congr (e := fun p : Σ c : {c // S.parent c = i}, {d // S'.parent d = c.1} =>
    (⟨p.2.1, by rw [p.2.2]; exact p.1.2⟩ : {d // S.parent (S'.parent d) = i}))
    (fun d => ⟨⟨⟨_, d.2⟩, ⟨d.1, rfl⟩⟩, rfl⟩) fun p => ?_).symm
  obtain ⟨⟨c, hc⟩, d, hd⟩ := p
  change S'.parent d = c at hd
  subst hd
  rfl

theorem exists_compMap [Finite κ] (i : ι) :
    ∃ H : ℂ × ℂ → X,
      ContinuousOn H (handleModel fun d : {d // S.parent (S'.parent d) = i} =>
        S.child (S'.parent d.1) ∘ S'.child d.1) ∧
      InjOn H (handleModel fun d : {d // S.parent (S'.parent d) = i} =>
        S.child (S'.parent d.1) ∘ S'.child d.1) ∧
      EqOn H (S.map i) (handleModel (S.family i)) ∧
      ∀ c : {c // S.parent c = i}, EqOn (H ∘ S.child c.1) (S'.map c.1)
        (handleModel (S'.family c.1)) := by
  obtain ⟨H, hc, hi, hold, hin⟩ := (S.isHandleFamily i).exists_glue
    (fun c => S'.isHandleFamily c.1) (S.continuousOn i) (S.injOn i)
    (fun c => S'.continuousOn c.1) (fun c => S'.injOn c.1)
    (fun c z hz => by
      obtain ⟨c, rfl⟩ := c
      exact S'.eqOn_edge c hz)
    (fun c => disjoint_left.2 fun y ⟨z, hz, hy⟩ hy' =>
      (hy ▸ S'.mapsTo c.1 hz : y ∈ S.rest).2 (mem_iUnion.2 ⟨i, hy'⟩))
    fun c d h => S'.disjoint_map fun e => h (Subtype.ext e)
  rw [(S.isHandleFamily i).handleModel_comp fun c => S'.isHandleFamily c.1,
    ← handleModel_family_comp S' i] at hc hi
  exact ⟨H, hc, hi, hold, hin⟩

variable [Finite κ]

/-- The glued map on a circle. -/
def compMap (i : ι) : ℂ × ℂ → X := (exists_compMap S' i).choose

theorem compMap_new {i : ι} {z : ℂ × ℂ}
    (hz : z ∈ handleModel (fun d : {d // S.parent (S'.parent d) = i} =>
      S.child (S'.parent d.1) ∘ S'.child d.1) ∩ {z | ‖z.1‖ < 1}) :
    compMap S' i z ∈ S.map i '' (handleModel (S.family i) ∩ {z | ‖z.1‖ < 1}) ∨
      ∃ c : {c // S.parent c = i},
        compMap S' i z ∈ S'.map c.1 '' (handleModel (S'.family c.1) ∩ {z | ‖z.1‖ < 1}) := by
  obtain ⟨-, -, hold, hin⟩ := (exists_compMap S' i).choose_spec
  rcases (handleModel_family_comp S' i).subset hz.1 with h | h
  · exact Or.inl ⟨z, ⟨h, hz.2⟩, (hold h).symm⟩
  obtain ⟨c, u, hu, rfl⟩ := mem_iUnion.1 h
  rcases handleModel_cases hu with he | hn
  · exact Or.inl ⟨_, ⟨(S.isHandleFamily i).mapsTo_edge c he, hz.2⟩,
      (hold ((S.isHandleFamily i).mapsTo_edge c he)).symm⟩
  · exact Or.inr ⟨c, u, hn, (hin c hu).symm⟩

/-- **Models on models are models.** -/
def comp : StageModels μ α U where
  parent d := S.parent (S'.parent d)
  child d := S.child (S'.parent d) ∘ S'.child d
  back d := (S.back (S'.parent d)).comp (S'.back d)
  map := compMap S'
  isLevelled d := (S.isLevelled _).comp (S'.isLevelled d)
  disjoint d e h hne := by
    rw [image_comp, image_comp]
    by_cases hp : S'.parent d = S'.parent e
    · rw [hp]
      exact disjoint_image_of_injOn (S.isLevelled _).isHandleMap.injOn
        (S'.isLevelled d).isHandleMap.mapsTo.image_subset
        (S'.isLevelled e).isHandleMap.mapsTo.image_subset (S'.disjoint d e hp hne)
    · exact (S.disjoint _ _ h hp).mono
        (image_mono (S'.isLevelled d).isHandleMap.mapsTo.image_subset)
        (image_mono (S'.isLevelled e).isHandleMap.mapsTo.image_subset)
  continuousOn i := (exists_compMap S' i).choose_spec.1
  injOn i := (exists_compMap S' i).choose_spec.2.1
  eqOn_edge i z hz := by
    have hm : z ∈ handleModel (S.family i) := by
      refine ⟨hz.1, fun h => ?_⟩
      obtain ⟨c, u, hu, rfl⟩ := mem_iUnion.1 h
      exact (((S.isLevelled c.1).isHandleMap.norm_fst_lt u hu.1 hu.2).ne hz.2)
    exact ((exists_compMap S' i).choose_spec.2.2.1 hm).trans (S.eqOn_edge i hz)
  mapsTo i z hz := by
    rcases compMap_new S' hz with ⟨u, hu, he⟩ | ⟨c, u, hu, he⟩
    · exact he ▸ S.mapsTo i hu
    · exact he ▸ (S'.mapsTo c.1 hu).1
  disjoint_map i j hij := disjoint_left.2 fun y hy hy' => by
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨w, hw, hwe⟩ := hy'
    have hold : ∀ {k : ι} {x : X}, x ∈ S.map k '' (handleModel (S.family k) ∩ {z | ‖z.1‖ < 1}) →
        x ∉ S.rest := fun {k x} hx hr =>
      hr.2 (mem_iUnion.2 ⟨k, image_mono inter_subset_left hx⟩)
    have hnew : ∀ {c : κ} {x : X},
        x ∈ S'.map c '' (handleModel (S'.family c) ∩ {z | ‖z.1‖ < 1}) → x ∈ S.rest := by
      rintro c _ ⟨u, hu, rfl⟩
      exact S'.mapsTo c hu
    rcases compMap_new S' hz with h | ⟨c, h⟩ <;> rcases compMap_new S' hw with h' | ⟨d, h'⟩ <;>
      rw [hwe] at h'
    · exact disjoint_left.1 (S.disjoint_map hij) h h'
    · exact hold h (hnew h')
    · exact hold h' (hnew h)
    · exact disjoint_left.1
        (S'.disjoint_map fun e => hij (c.2.symm.trans ((congrArg S.parent e).trans d.2))) h h'

theorem comp_attach (d : μ) : EqOn ((comp S').attach d) (S'.attach d) handleEdge := fun _ hz =>
  (exists_compMap S' _).choose_spec.2.2.2 ⟨S'.parent d, rfl⟩ (S'.mapsTo_child d hz)

theorem lowImage_subset_comp : S.lowImage ∪ S'.lowImage ⊆ (comp S').lowImage := by
  rintro y (hy | hy)
  · obtain ⟨i, z, ⟨hz, hz'⟩, rfl⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨i, z, ⟨(handleModel_family_comp S' i).symm.subset (Or.inl hz), hz'⟩, ?_⟩
    exact (exists_compMap S' i).choose_spec.2.2.1 hz
  · obtain ⟨c, u, ⟨hu, hu1, hu2⟩, rfl⟩ := mem_iUnion.1 hy
    have hL := S.isLevelled c
    refine mem_iUnion.2 ⟨S.parent c, S.child c u, ⟨?_, ?_⟩, ?_⟩
    · exact (handleModel_family_comp S' _).symm.subset
        (Or.inr (mem_iUnion.2 ⟨⟨c, rfl⟩, u, hu, rfl⟩))
    · exact ⟨hL.isHandleMap.norm_fst_lt u hu.1 hu1, hL.norm_le_half u hu.1 hu2⟩
    · exact (exists_compMap S' _).choose_spec.2.2.2 ⟨c, rfl⟩ hu

theorem comp_rest : (comp S').rest = S'.rest := by
  have hD : ∀ i, EqOn (compMap S' i) (S.map i) (handleModel (S.family i)) ∧
      ∀ c : {c // S.parent c = i}, EqOn (compMap S' i ∘ S.child c.1) (S'.map c.1)
        (handleModel (S'.family c.1)) := fun i => (exists_compMap S' i).choose_spec.2.2
  have he : ∀ i, compMap S' i '' handleModel ((comp S').family i) =
      S.map i '' handleModel (S.family i) ∪
        ⋃ c : {c // S.parent c = i}, S'.map c.1 '' handleModel (S'.family c.1) := fun i => by
    rw [show handleModel ((comp S').family i) = _ from handleModel_family_comp S' i, image_union,
      image_iUnion, (hD i).1.image_eq]
    refine congrArg (_ ∪ ·) (iUnion_congr fun c => ?_)
    rw [← image_comp]
    exact ((hD i).2 c).image_eq
  show U \ ⋃ i, compMap S' i '' handleModel ((comp S').family i) =
    (U \ ⋃ i, S.map i '' handleModel (S.family i)) \ ⋃ c, S'.map c '' handleModel (S'.family c)
  simp only [he, iUnion_union_distrib, sdiff_sdiff]
  congr 2
  ext y
  simp only [mem_iUnion, Subtype.exists, exists_prop]
  exact ⟨fun ⟨_, c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨_, c, rfl, h⟩⟩

end StageModels

theorem handleModel_subset_edge {C : Type*} {F : C → ℂ × ℂ → ℂ × ℂ} (c : C) (h : F c = id) :
    handleModel F ⊆ handleEdge := fun z hz =>
  (handleModel_cases hz).elim (fun he => he) fun hn =>
    absurd (show z ∈ ⋃ d, F d '' (closedBall 0 1 ∩ {z | ‖z.1‖ < 1}) from
      mem_iUnion.2 ⟨c, z, ⟨hn.1.1, hn.2⟩, congrFun h z⟩) hn.1.2

/-- The identity models of attaching maps. -/
def StageModels.refl {ι : Type} {α : ι → ℂ × ℂ → X} {U : Set X}
    (hc : ∀ i, ContinuousOn (α i) handleEdge) (hi : ∀ i, InjOn (α i) handleEdge) :
    StageModels ι α U where
  parent i := i
  child _ := id
  back _ := ContinuousMap.id _
  map := α
  isLevelled _ := isLevelled_id
  disjoint _ _ h hne := (hne h).elim
  continuousOn i := (hc i).mono (handleModel_subset_edge ⟨i, rfl⟩ rfl)
  injOn i := (hi i).mono (handleModel_subset_edge ⟨i, rfl⟩ rfl)
  eqOn_edge _ _ _ := rfl
  mapsTo i _ hz := absurd (handleModel_subset_edge ⟨i, rfl⟩ rfl hz.1).2 (ne_of_lt (α := ℝ) hz.2)
  disjoint_map i _ _ := disjoint_left.2 fun _ ⟨_, hz, _⟩ _ =>
    (ne_of_lt (α := ℝ) hz.2) (handleModel_subset_edge ⟨i, rfl⟩ rfl hz.1).2

theorem StageModels.refl_rest {ι : Type} {α : ι → ℂ × ℂ → X} {U : Set X}
    (hc : ∀ i, ContinuousOn (α i) handleEdge) (hi : ∀ i, InjOn (α i) handleEdge)
    (hU : ∀ i, Disjoint (α i '' handleEdge) U) :
    (StageModels.refl (U := U) hc hi).rest = U :=
  sdiff_eq_left.2 (disjoint_iUnion_right.2 fun i =>
    ((hU i).mono_left (image_mono (handleModel_subset_edge ⟨i, rfl⟩ rfl))).symm)

/-- Trees of models with stages of given kinds, and `End` for the circles and room at their
leaves. -/
def HasStageModels (End : LeafCondition X) :
    List StageKind → LeafCondition X
  | [], ι, α, U, Q => End ι α U Q
  | K :: L, _, α, U, Q => ∃ (κ : Type) (_ : Finite κ) (S : StageModels κ α U),
      (∀ c, K.Allows (S.back c) ∧ ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖(S.child c z).1‖ < 1) ∧
        HasStageModels End L κ S.attach S.rest (Q \ S.lowImage)

/-- Trees whose leaves carry last Bing stages: halved children of stage models, with `End` for
their circles and room. -/
def HasLastModels (End : LeafCondition X) (ι : Type)
    (α : ι → ℂ × ℂ → X) (U Q : Set X) : Prop :=
  ∃ (n : ι → ℕ) (S : StageModels (Σ i, Fin (n i) × Bool) α U),
    (∀ c, S.parent c = c.1) ∧ (∀ c, S.child c = StageHandle.child (n c.1) c.2 ∘ halfHandle) ∧
      End _ S.attach S.rest (Q \ S.lowImage)

/-- Models in a larger room. -/
def StageModels.widen {ι κ : Type} {α : ι → ℂ × ℂ → X} {U U' : Set X} (S : StageModels κ α U)
    (h : U ⊆ U') : StageModels κ α U' :=
  { S with mapsTo := fun i => (S.mapsTo i).mono_right h }

/-- Models on attaching maps equal on the edge. -/
def StageModels.congrEdge {ι κ : Type} {α β : ι → ℂ × ℂ → X} {U : Set X}
    (S : StageModels κ α U) (h : ∀ i, EqOn (α i) (β i) handleEdge) : StageModels κ β U :=
  { S with eqOn_edge := fun i => (S.eqOn_edge i).trans (h i) }

/-! ### Trees on separated circles -/

/-- Leaf conditions which hold for finitely many families on separated circles and rooms together
as soon as they hold for each, and depend only on the edge, also with less to be covered. -/
def IsSigmaClosed (End : LeafCondition X) : Prop :=
  ∀ (P : Type) (ι : P → Type) (κ : Type) (e : (Σ p, ι p) ≃ κ) (α : ∀ p, ι p → ℂ × ℂ → X)
    (β : κ → ℂ × ℂ → X) (U Q : Set X) (V R : P → Set X), Finite P → (∀ p, Finite (ι p)) →
    (∀ p i, EqOn (α p i) (β (e ⟨p, i⟩)) handleEdge) → Pairwise (Disjoint on V) →
    (∀ p, V p ⊆ U) → (∀ p q i, Disjoint (α p i '' handleEdge) (V q)) →
    Q ⊆ ⋃ p, R p → (∀ p, End (ι p) (α p) (V p) (R p)) → End κ β U Q

/-- Models of separated families are models of all of them, with children indexed by any type in
bijection with theirs. -/
theorem exists_sigmaModels {P κ μ : Type} {ι C : P → Type} {α : ∀ p, ι p → ℂ × ℂ → X}
    {β : κ → ℂ × ℂ → X} {U : Set X} {V : P → Set X} (e : (Σ p, ι p) ≃ κ)
    (f : (Σ p, C p) ≃ μ) (he : ∀ p i, EqOn (α p i) (β (e ⟨p, i⟩)) handleEdge)
    (hd : Pairwise (Disjoint on V)) (hV : ∀ p, V p ⊆ U)
    (hout : ∀ p q i, Disjoint (α p i '' handleEdge) (V q))
    (S : ∀ p, StageModels (C p) (α p) (V p)) :
    ∃ S' : StageModels μ β U,
      (∀ p c, S'.parent (f ⟨p, c⟩) = e ⟨p, (S p).parent c⟩ ∧
        S'.child (f ⟨p, c⟩) = (S p).child c ∧ S'.back (f ⟨p, c⟩) = (S p).back c ∧
        S'.attach (f ⟨p, c⟩) = (S p).attach c) ∧
      (∀ p, (S p).rest ⊆ S'.rest) ∧ (∀ p, (S p).lowImage ⊆ S'.lowImage) ∧
      (∀ p q c, Disjoint ((S p).attach c '' handleEdge) ((S q).rest)) ∧
      ∀ p i, S'.map (e ⟨p, i⟩) = (S p).map i ∧
        handleModel (S'.family (e ⟨p, i⟩)) = handleModel ((S p).family i) := by
  let par : μ → κ := fun c => e ⟨(f.symm c).1, (S _).parent (f.symm c).2⟩
  let ch : μ → ℂ × ℂ → ℂ × ℂ := fun c => (S _).child (f.symm c).2
  let mp : κ → ℂ × ℂ → X := fun j => (S _).map (e.symm j).2
  have hpar : ∀ p c, par (f ⟨p, c⟩) = e ⟨p, (S p).parent c⟩ := fun p c => by
    simp only [par]
    rw [f.symm_apply_apply]
  have hch : ∀ p c, ch (f ⟨p, c⟩) = (S p).child c := fun p c => by
    simp only [ch]
    rw [f.symm_apply_apply]
  have hmp : ∀ p i, mp (e ⟨p, i⟩) = (S p).map i := fun p i => by
    simp only [mp]
    rw [e.symm_apply_apply]
  have hmodel : ∀ p i, handleModel (fun c : {c // par c = e ⟨p, i⟩} => ch c.1) =
      handleModel ((S p).family i) := fun p i => by
    refine (handleModel_congr (e := fun c : {c // (S p).parent c = i} =>
      (⟨f ⟨p, c.1⟩, by rw [hpar, c.2]⟩ : {c // par c = e ⟨p, i⟩})) ?_
      fun c => (hch p c.1).symm).symm
    rintro ⟨c, hc⟩
    obtain ⟨⟨q, d⟩, rfl⟩ := f.surjective c
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (e.injective ((hpar q d).symm.trans hc))
    exact ⟨⟨d, eq_of_heq h2⟩, rfl⟩
  have hedge : ∀ p i, (S p).map i '' handleModel ((S p).family i) ⊆
      α p i '' handleEdge ∪ V p := fun p i => by
    rintro _ ⟨z, hz, rfl⟩
    exact (handleModel_cases hz).elim (fun h => Or.inl ⟨z, h, ((S p).eqOn_edge i h).symm⟩)
      fun h => Or.inr ((S p).mapsTo i h)
  let S' : StageModels μ β U :=
    { parent := par
      child := ch
      back := fun c => (S _).back (f.symm c).2
      map := mp
      isLevelled := fun c => (S _).isLevelled _
      disjoint := fun c d h hne => by
        obtain ⟨⟨p, c⟩, rfl⟩ := f.surjective c
        obtain ⟨⟨q, d⟩, rfl⟩ := f.surjective d
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1
          (e.injective ((hpar p c).symm.trans (h.trans (hpar q d))))
        rw [hch, hch]
        exact (S p).disjoint c d (eq_of_heq h2) fun he => hne (by rw [he])
      continuousOn := fun j => by
        obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective j
        rw [hmp, hmodel]
        exact (S p).continuousOn i
      injOn := fun j => by
        obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective j
        rw [hmp, hmodel]
        exact (S p).injOn i
      eqOn_edge := fun j => by
        obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective j
        rw [hmp]
        exact ((S p).eqOn_edge i).trans (he p i)
      mapsTo := fun j => by
        obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective j
        rw [hmp, hmodel]
        exact ((S p).mapsTo i).mono_right (hV p)
      disjoint_map := fun j j' hne => by
        obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective j
        obtain ⟨⟨q, i'⟩, rfl⟩ := e.surjective j'
        simp only [Function.onFun]
        rw [hmp, hmodel, hmp, hmodel]
        by_cases hpq : p = q
        · subst hpq
          exact (S p).disjoint_map fun h => hne (by rw [h])
        · exact (hd hpq).mono ((S p).mapsTo i).image_subset ((S q).mapsTo i').image_subset }
  have hatt : ∀ p c, S'.attach (f ⟨p, c⟩) = (S p).attach c := fun p c => by
    show mp (par (f ⟨p, c⟩)) ∘ ch (f ⟨p, c⟩) = _
    rw [hpar, hch, hmp]
    rfl
  refine ⟨S', fun p c => ⟨hpar p c, hch p c, ?_, hatt p c⟩, fun p y hy => ⟨hV p hy.1, fun h => ?_⟩,
    fun p => iUnion_subset fun i => ?_, fun p q c => ?_, fun p i => ⟨hmp p i, hmodel p i⟩⟩
  · show (S _).back (f.symm (f ⟨p, c⟩)).2 = _
    rw [f.symm_apply_apply]
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain ⟨⟨q, i⟩, rfl⟩ := e.surjective j
    rw [show S'.map (e ⟨q, i⟩) = (S q).map i from hmp q i,
      show handleModel (S'.family (e ⟨q, i⟩)) = _ from hmodel q i] at hj
    rcases hedge q i hj with h' | h'
    · exact disjoint_left.1 (hout q p i) h' hy.1
    · obtain rfl : q = p := by_contra fun hqp => disjoint_left.1 (hd hqp) h' hy.1
      exact hy.2 (mem_iUnion.2 ⟨i, hj⟩)
  · refine subset_iUnion_of_subset (e ⟨p, i⟩) ?_
    rw [show S'.map (e ⟨p, i⟩) = (S p).map i from hmp p i,
      show handleModel (S'.family (e ⟨p, i⟩)) = _ from hmodel p i]
  · by_cases hpq : p = q
    · subst hpq
      exact (S p).disjoint_attach c
    · refine disjoint_left.2 fun y ⟨z, hz, hy⟩ hy' => ?_
      rcases hedge p ((S p).parent c) ⟨_, (S p).mapsTo_child c hz, hy⟩ with h | h
      · exact disjoint_left.1 (hout p q _) h hy'.1
      · exact disjoint_left.1 (hd hpq) h hy'.1

theorem sdiff_subset_iUnion {Y P : Type*} {Q L : Set Y} {R A : P → Set Y} (hQ : Q ⊆ ⋃ p, R p)
    (hA : ∀ p, A p ⊆ L) : Q \ L ⊆ ⋃ p, R p \ A p := fun _ hy =>
  let ⟨p, hp⟩ := mem_iUnion.1 (hQ hy.1)
  mem_iUnion.2 ⟨p, hp, fun h => hy.2 (hA p h)⟩

/-- **Trees on separated circles** make one tree. -/
theorem isSigmaClosed_hasStageModels {End : LeafCondition X}
    (hEnd : IsSigmaClosed End) : ∀ L : List StageKind, IsSigmaClosed (HasStageModels End L)
  | [] => hEnd
  | K :: L => by
    intro P ι κ e α β U Q V R hP hι he hd hV hout hQ h
    choose C hC S hK hS using h
    obtain ⟨S', hS', hrest, hlow, hout', -⟩ :=
      exists_sigmaModels e (Equiv.refl (Σ p, C p)) he hd hV hout S
    refine ⟨Σ p, C p, inferInstance, S', fun ⟨p, c⟩ => ?_, ?_⟩
    · obtain ⟨-, h2, h3, -⟩ := hS' p c
      simp only [Equiv.refl_apply] at h2 h3
      rw [h2, h3]
      exact hK p c
    · refine isSigmaClosed_hasStageModels hEnd L P C _ (Equiv.refl _) (fun p => (S p).attach) _ _ _
        (fun p => (S p).rest) _ hP hC (fun p c => ?_) (fun p q hpq => (hd hpq).mono sdiff_subset
          sdiff_subset) hrest hout' (sdiff_subset_iUnion hQ hlow) hS
      exact fun z _ => (congrFun (hS' p c).2.2.2 z).symm

theorem child_cast {m n : ℕ} (h : m = n) (i : Fin m) (b : Bool) :
    StageHandle.child n (Fin.cast h i, b) = StageHandle.child m (i, b) := by
  subst h
  rfl

/-- Trees with last Bing stages on separated circles make one such tree. -/
theorem isSigmaClosed_hasLastModels {End : LeafCondition X}
    (hEnd : IsSigmaClosed End) : IsSigmaClosed (HasLastModels End) := by
  intro P ι κ e α β U Q V R hP hι he hd hV hout hQ h
  choose n S hpar hchild hS using h
  let N : κ → ℕ := fun j => n (e.symm j).1 (e.symm j).2
  have hN : ∀ p i, n p i = N (e ⟨p, i⟩) := fun p i => by
    simp only [N]
    rw [e.symm_apply_apply]
  let f : (Σ p, Σ i, Fin (n p i) × Bool) ≃ Σ j, Fin (N j) × Bool :=
    (Equiv.sigmaAssoc fun p i => Fin (n p i) × Bool).symm.trans
      ((Equiv.sigmaCongrRight fun x : Σ p, ι p =>
        (finCongr (hN x.1 x.2)).prodCongr (Equiv.refl Bool)).trans
          (Equiv.sigmaCongrLeft (β := fun j => Fin (N j) × Bool) e))
  obtain ⟨S', hS', hrest, hlow, hout', -⟩ := exists_sigmaModels e f he hd hV hout S
  refine ⟨N, S', fun c => ?_, fun c => ?_, hEnd P _ _ f (fun p => (S p).attach) _ _ _
    (fun p => (S p).rest) _ hP (fun p => inferInstance)
    (fun p c z _ => (congrFun (hS' p c).2.2.2 z).symm)
    (fun p q hpq => (hd hpq).mono sdiff_subset sdiff_subset) hrest hout'
    (sdiff_subset_iUnion hQ hlow) hS⟩
  · obtain ⟨⟨p, i, k, b⟩, rfl⟩ := f.surjective c
    rw [(hS' p ⟨i, k, b⟩).1, hpar]
    rfl
  · obtain ⟨⟨p, i, k, b⟩, rfl⟩ := f.surjective c
    rw [(hS' p ⟨i, k, b⟩).2.1, hchild]
    exact congrArg (· ∘ halfHandle) (child_cast (hN p i) k b).symm

/-! ### The tower of a tree -/

/-- The tower without components. -/
def emptyTower : BingWhitehead.Tower ℂ where
  Index _ := Empty
  finite _ := inferInstance
  parent _ := id
  kind _ := .bing
  map _ j := j.elim
  map_injective _ j := j.elim
  map_mem_interior _ j := j.elim
  isOpen_image _ j := j.elim
  disjoint_map _ i := i.elim
  allows _ j := j.elim

/-- The components of a tower with a first stage in front. -/
def consIndex (T : BingWhitehead.Tower ℂ) (ι : Type) : ℕ → Type
  | 0 => ι
  | n + 1 => T.Index n

variable (T : BingWhitehead.Tower ℂ) (ι : Type) [Finite ι] (K : StageKind)
  (p : T.Index 0 → ι) (g : T.Index 0 → C(SolidTorus ℂ, SolidTorus ℂ))
  (hg : ∀ c, Injective (g c) ∧ (∀ x, g c x ∈ torusInterior ℂ) ∧
    IsOpen (g c '' torusInterior ℂ) ∧ K.Allows (g c))
  (hd : ∀ c d, p c = p d → c ≠ d → Disjoint (range (g c)) (range (g d)))

/-- A tower with a first stage in front. -/
def consTower : BingWhitehead.Tower ℂ where
  Index := consIndex T ι
  finite
    | 0 => ‹Finite ι›
    | n + 1 => T.finite n
  parent
    | 0 => p
    | n + 1 => T.parent n
  kind
    | 0 => K
    | n + 1 => T.kind n
  map
    | 0 => g
    | n + 1 => T.map n
  map_injective
    | 0 => fun c => (hg c).1
    | n + 1 => T.map_injective n
  map_mem_interior
    | 0 => fun c => (hg c).2.1
    | n + 1 => T.map_mem_interior n
  isOpen_image
    | 0 => fun c => (hg c).2.2.1
    | n + 1 => T.isOpen_image n
  disjoint_map
    | 0 => hd
    | n + 1 => T.disjoint_map n
  allows
    | 0 => fun c => (hg c).2.2.2
    | n + 1 => T.allows n

theorem anc_consTower : ∀ (n : ℕ) (j : T.Index n),
    (consTower T ι K p g hg hd).anc (n + 1) j = p (T.anc n j)
  | 0, _ => rfl
  | n + 1, j => anc_consTower n (T.parent n j)

theorem rel_consTower : ∀ (n : ℕ) (j : T.Index n),
    (consTower T ι K p g hg hd).rel (n + 1) j = (g (T.anc n j)).comp (T.rel n j)
  | 0, _ => rfl
  | n + 1, j => by
    show ((consTower T ι K p g hg hd).rel (n + 1) (T.parent n j)).comp (T.map n j) = _
    rw [rel_consTower n (T.parent n j)]
    rfl

theorem count_consTower (k : ℕ) : ∀ n : ℕ,
    (consTower T ι K p g hg hd).count k (n + 1) = T.count (K.next k) n
  | 0 => rfl
  | n + 1 => congrArg (T.kind n).next (count_consTower k n)

variable {T ι K}

theorem IsHandleMap.mem_interior {F : ℂ × ℂ → ℂ × ℂ} {g : C(SolidTorus ℂ, SolidTorus ℂ)}
    (hF : IsHandleMap F g) (h : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖(F z).1‖ < 1)
    (p : SolidTorus ℂ) : g p ∈ torusInterior ℂ := by
  have hm := h _ (mem_handle (z := atRadius 1 p) (mem_closedBall_zero_iff.1 p.1.2)
    (norm_atRadius_snd zero_le_one p).le)
  rwa [hF.back] at hm

theorem IsHandleMap.disjoint_range {F F' : ℂ × ℂ → ℂ × ℂ}
    {g g' : C(SolidTorus ℂ, SolidTorus ℂ)} (hF : IsHandleMap F g) (hF' : IsHandleMap F' g')
    (h : Disjoint (F '' closedBall 0 1) (F' '' closedBall 0 1)) :
    Disjoint (range g) (range g') := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have hm : ∀ p : SolidTorus ℂ, atRadius 1 p ∈ closedBall (0 : ℂ × ℂ) 1 := fun p =>
    mem_handle (mem_closedBall_zero_iff.1 p.1.2) (norm_atRadius_snd zero_le_one p).le
  exact disjoint_left.1 h ⟨_, hm p, rfl⟩ ⟨_, hm q, by rw [hF.back, hF'.back, hq]⟩

omit [Finite ι] in
/-- **The tower of a tree**: the stages of the given kinds, and models of the composed handles. -/
theorem exists_towerModels_of_hasStageModels
    {End : LeafCondition X} :
    ∀ {L : List StageKind} {ι : Type} [Finite ι] {α : ι → ℂ × ℂ → X} {U Q : Set X},
      (∀ i, ContinuousOn (α i) handleEdge) → (∀ i, InjOn (α i) handleEdge) →
      (∀ i, Disjoint (α i '' handleEdge) U) → HasStageModels End L ι α U Q →
      ∃ (T : BingWhitehead.Tower ℂ) (e : T.Index 0 ≃ ι) (m : ℕ)
        (S : StageModels (T.Index m) α U) (β : T.Index m → ℂ × ℂ → X),
        m = L.length ∧ (∀ k, T.count k m = L.foldl (fun a K => K.next a) k) ∧
        (∀ j, S.parent j = e (T.anc m j)) ∧ (∀ j, S.back j = T.rel m j) ∧
        (∀ j, EqOn (S.attach j) (β j) handleEdge) ∧
        ∃ Q', Q \ S.lowImage ⊆ Q' ∧ End _ β S.rest Q'
  | [], ι, _, α, U, Q, hc, hi, hU, h => by
    refine ⟨consTower emptyTower ι .bing Empty.elim (fun j => j.elim) (fun j => j.elim)
      (fun j => j.elim), Equiv.refl _, 0, StageModels.refl hc hi, α, rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => eqOn_refl _ _, Q, sdiff_subset, ?_⟩
    exact (StageModels.refl_rest hc hi hU).symm ▸ h
  | K :: L, ι, _, α, U, Q, hc, hi, hU, ⟨κ, _, S, hK, h⟩ => by
    obtain ⟨T, e, m, S', β, rfl, hcount, hpar, hback, hβ, Q', hQ', hEnd⟩ :=
      exists_towerModels_of_hasStageModels S.continuousOn_attach S.injOn_attach
        S.disjoint_attach h
    have hg : ∀ c, Injective (S.back (e c)) ∧ (∀ x, S.back (e c) x ∈ torusInterior ℂ) ∧
        IsOpen (S.back (e c) '' torusInterior ℂ) ∧ K.Allows (S.back (e c)) := fun c =>
      ⟨(S.isLevelled _).isHandleMap.injective, (S.isLevelled _).isHandleMap.mem_interior (hK _).2,
        (S.isLevelled _).isHandleMap.isOpen_image, (hK _).1⟩
    refine ⟨consTower T ι K (S.parent ∘ e) (S.back ∘ e) hg fun c d hp hne =>
      (S.isLevelled _).isHandleMap.disjoint_range (S.isLevelled _).isHandleMap
        (S.disjoint _ _ hp fun he => hne (e.injective he)),
      Equiv.refl _, L.length + 1, StageModels.comp S', β, rfl, fun k => ?_, fun j => ?_,
      fun j => ?_,
      fun j => (StageModels.comp_attach S' j).trans (hβ j), Q', fun y hy => hQ' ?_,
      (StageModels.comp_rest S').symm ▸ hEnd⟩
    · exact (count_consTower ..).trans (hcount _)
    · exact (congrArg S.parent (hpar j)).trans
        (anc_consTower T ι K (S.parent ∘ e) (S.back ∘ e) hg _ L.length j).symm
    · refine Eq.trans ?_ (rel_consTower T ι K (S.parent ∘ e) (S.back ∘ e) hg _ L.length j).symm
      exact congrArg₂ ContinuousMap.comp (congrArg S.back (hpar j)) (hback j)
    · exact ⟨⟨hy.1, fun h => hy.2 (StageModels.lowImage_subset_comp S' (Or.inl h))⟩,
        fun h => hy.2 (StageModels.lowImage_subset_comp S' (Or.inr h))⟩

/-- The model of long children shrinks onto the model of the children. -/
theorem image_handleShrink_blockDom {R T : ℝ} (hR : 0 < R) (hT : R ≤ T) {C : Type*}
    {F : C → ℂ × ℂ → ℂ × ℂ} {g : C → C(SolidTorus ℂ, SolidTorus ℂ)}
    (hF : ∀ c, IsLevelled (F c) (g c)) :
    handleShrink R T '' blockDom R T F = handleModel F := by
  refine (mapsTo_handleShrink_blockDom hR hT hF).image_subset.antisymm fun u hu => ?_
  obtain ⟨z, hz1, hz2, rfl⟩ := exists_handleShrink_eq hR hT hu.1
  have hfst : ‖z.1‖ ≤ 1 := (handle_bound hu.1).1
  refine ⟨z, ⟨⟨hfst, hz2⟩, fun h => hu.2 ?_⟩, rfl⟩
  obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 h
  have hw1 : ‖w.1‖ ≤ 1 := le_of_lt (α := ℝ) hw
  have hL := (hF c).isHandleMap.isLong hR
  have hwT : ‖w.2‖ ≤ T := (lt_or_ge ‖w.2‖ R).elim (fun hlt => hlt.le.trans hT)
    fun hge => (hL.norm_eq hw1 hge).symm.trans_le hz2
  refine mem_iUnion.2 ⟨c, handleShrink R T w, ⟨mapsTo_handleShrink hR hT hw1 hwT, hw⟩, ?_⟩
  exact (handleShrink_longMap hR hT (hF c) hw1 hwT).symm

/-- **The block of a tree**: handles, and models with these children on the attaching map, with
the rest of the room for the children and of the set to be covered at most what the low models
miss. -/
theorem exists_blockModels_of_hasStageModels {End : LeafCondition X}
    {L : List StageKind} {k : ℕ} {α : ℂ × ℂ → X} {U Q : Set X}
    (hc : ContinuousOn α handleEdge) (hi : InjOn α handleEdge)
    (hU : Disjoint (α '' handleEdge) U) (hk : L.foldl (fun a K => K.next a) k = 0)
    (h : HasStageModels (HasLastModels End) L Unit (fun _ => α) U Q) :
    ∃ (B : Block Unit k) (H : B.Handles) (W : StageModels B.Child (fun _ : Unit => α) U)
      (β : B.Child → ℂ × ℂ → X), W.child = H.map ∧
      (∀ c, EqOn (W.attach c) (β c) handleEdge) ∧
      ∃ Q', Q \ W.lowImage ⊆ Q' ∧ End _ β W.rest Q' := by
  obtain ⟨Tw, e, m, S, β₀, rfl, hcount, hpar, hback, hβ, Q', hQ', n, S₁, hpar₁, hchild₁, hEnd⟩ :=
    exists_towerModels_of_hasStageModels (fun _ => hc) (fun _ => hi) (fun _ => hU) h
  let S' := S₁.congrEdge fun j => (hβ j).symm
  let W := StageModels.comp S'
  let B : Block Unit k :=
    { tower := Tw
      root := e.unique
      length := L.length
      count_eq_zero := (hcount k).trans hk
      pattern := fun j => StageHandle.chartedPattern (n j)
      next := fun _ _ => () }
  let F : B.Child → ℂ × ℂ → ℂ × ℂ := fun c =>
    S.child c.1 ∘ StageHandle.child (n c.1) c.2 ∘ halfHandle
  have hF : ∀ c : B.Child, IsLevelled (F c)
      ((Tw.rel L.length c.1).comp ((B.pattern c.1).map c.2)) := fun c =>
    (hback c.1 ▸ S.isLevelled c.1).comp
      ((StageHandle.isLevelled_child c.2).comp isLevelled_halfHandle)
  have hlt : ∀ c : B.Child, ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖(F c z).1‖ < 1 := fun c z hz =>
    have hm := isHandleMap_halfHandle.mapsTo hz
    (S.isLevelled c.1).isHandleMap.norm_fst_lt _
      ((StageHandle.isHandleMap_child c.2).mapsTo hm)
      (StageHandle.norm_child_fst_lt c.2 (handle_bound hm).1 (handle_bound hm).2)
  have hWF : ∀ c : B.Child, W.child c = F c := fun c => by
    exact congrArg₂ (fun a b => S.child a ∘ b) (hpar₁ c) (hchild₁ c)
  let H : B.Handles :=
    { map := F
      isHandleMap := fun c => (hF c).isHandleMap
      norm_fst_lt := hlt
      disjoint := fun c d hcd => by
        show Disjoint (F c '' _) (F d '' _)
        rw [← hWF, ← hWF]
        exact W.disjoint c d rfl hcd }
  refine ⟨B, H, W, S₁.attach, funext hWF, StageModels.comp_attach S', Q' \ S₁.lowImage,
    fun y hy => ?_, (StageModels.comp_rest S').symm ▸ hEnd⟩
  exact ⟨hQ' ⟨hy.1, fun h => hy.2 (StageModels.lowImage_subset_comp S' (Or.inl h))⟩,
    fun h => hy.2 (StageModels.lowImage_subset_comp S' (Or.inr h))⟩

end

end DiscEmbedding
