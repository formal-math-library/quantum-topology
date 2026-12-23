import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.FramedCircle

/-!
# The invariant *has a compact open part*

A piece has a *compact open part* if a nonempty open set of its points is compact; for a manifold
this says that a compact connected component exists.  Unions of cubes of positive dimension have
none, the framed circle is one.  The property is inherited along embeddings and, in a disjoint
union, it holds exactly when it holds for one of the parts, so its map to truth values is a
symmetric monoidal functor that is not the colimit of its values on cubes.

## Main results

* `Emb1.corestrict`: an embedding in a framed manifold as one in an open part containing its image.
* `FrOp.isSymMonFunctor_ofInvariant_compactOpen`, `isSymMonFunctor_cubeFamilies_compactOpen`.
* `not_hasCompactOpen_inl`, `hasCompactOpen_circle`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat Topology

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- An embedding of a piece in a framed manifold as an embedding in an open part that contains
its image. -/
def Emb1.corestrict {P : Piece n} {H : FramedManifold n} (e : Emb1 P (Sum.inr H))
    {U : Set (Inf n)} (hU : IsOpen U) (he : ∀ p, ((e.map p : H.support) : Inf n) ∈ U) :
    Emb1 P (Sum.inr (H.restrict U hU)) :=
  ⟨((⟨fun p => ⟨(e.map p : H.support),
        (H.mem_support_restrict_iff hU _).2 ⟨(e.map p : H.support).2, he p⟩⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp e.map.continuous) _⟩ :
      C(P.pts, (H.restrict U hU).support)), e.path),
    by
      refine ⟨?_, e.2.2.1, fun r W f g hW hf hg => ?_⟩
      · have hs : (H.restrict U hU).support ⊆ H.support := fun y hy =>
          ((H.mem_support_restrict_iff hU y).1 hy).1
        refine IsOpenEmbedding.of_comp _ (IsOpenEmbedding.inclusion hs ?_) e.2.1
        have h : (Subtype.val ⁻¹' (H.restrict U hU).support : Set H.support) =
            Subtype.val ⁻¹' U := by
          ext y
          exact ⟨fun h => ((H.mem_support_restrict_iff hU _).1 h).2,
            fun h => (H.mem_support_restrict_iff hU _).2 ⟨y.2, h⟩⟩
        rw [h]
        exact hU.preimage continuous_subtype_val
      · obtain ⟨s, f', hf', h'⟩ := e.2.2.2 r W f g hW hf hg
        exact ⟨s, f', hf', fun y => ⟨(h' y).1, fun v w hw =>
          ⟨(h' y).2 v w hw, he (g y)⟩⟩⟩⟩

/-- A piece *has a compact open part*: a nonempty open set of its points is compact. -/
def HasCompactOpen (Q : Piece n) : Prop :=
  ∃ C : Set Q.pts, C.Nonempty ∧ IsOpen C ∧ IsCompact C

/-- A compact open part is carried to one by every embedding. -/
theorem HasCompactOpen.of_emb1 {Q R : Piece n} (e : Emb1 Q R) (h : HasCompactOpen Q) :
    HasCompactOpen R := by
  obtain ⟨C, hne, ho, hc⟩ := h
  exact ⟨e.map '' C, hne.image _, e.2.1.isOpenMap _ ho, hc.image e.map.continuous⟩

/-- A union of cubes of positive dimension has no compact open part: a compact open set would
contain a whole cube, and an open cube is not compact. -/
theorem not_hasCompactOpen_inl (l : ℕ) : ¬ HasCompactOpen (Sum.inl l : Piece (n + 1)) := by
  rintro ⟨C, ⟨⟨c, y⟩, hcy⟩, ho, hc⟩
  have : PreconnectedSpace (Cube (n + 1)) := by
    refine Subtype.preconnectedSpace ?_
    have h : Cube (n + 1) = Set.univ.pi fun _ : Fin (n + 1) => Set.Ioo (-1 : ℝ) 1 := by
      ext x
      simp [Cube, abs_lt]
    rw [h]
    exact (convex_pi fun _ _ => convex_Ioo _ _).isPreconnected
  have hιc : Continuous fun z : Cube (n + 1) => ((c, z) : Fin l × Cube (n + 1)) :=
    continuous_const.prodMk continuous_id
  have huniv : (fun z : Cube (n + 1) => ((c, z) : Fin l × Cube (n + 1))) ⁻¹' C = Set.univ :=
    IsClopen.eq_univ ⟨hc.isClosed.preimage hιc, ho.preimage hιc⟩ ⟨y, hcy⟩
  obtain ⟨⟨d, x⟩, -, hmax⟩ := hc.exists_isMaxOn ⟨_, hcy⟩
    (f := fun p : Fin l × Cube (n + 1) => (p.2 : Fin (n + 1) → ℝ) 0)
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).continuousOn
  have hx : |(x : Fin (n + 1) → ℝ) 0| < 1 := x.2 0
  let z : Cube (n + 1) := ⟨Function.update (x : Fin (n + 1) → ℝ) 0 (((x : Fin (n + 1) → ℝ) 0 + 1) / 2),
    fun i => by
      by_cases hi : i = 0
      · subst hi
        rw [Function.update_self, abs_lt]
        constructor <;> linarith [(abs_lt.1 hx).1, (abs_lt.1 hx).2]
      · rw [Function.update_of_ne hi]
        exact x.2 i⟩
  have hz : ((c, z) : Fin l × Cube (n + 1)) ∈ C := Set.eq_univ_iff_forall.1 huniv z
  have h := hmax hz
  simp only [z, Function.update_self, Set.mem_ofPred_eq] at h
  linarith [(abs_lt.1 hx).2]

/-- The framed circle has a compact open part: itself. -/
theorem hasCompactOpen_circle : HasCompactOpen (Sum.inr FramedManifold.circle : Piece 1) := by
  have : CompactSpace FramedManifold.circle.support :=
    isCompact_iff_compactSpace.1 isCompact_support_circle
  obtain ⟨p⟩ : Nonempty FramedManifold.circle.support :=
    ⟨⟨_, _, _, mem_graph_circle (a := 1) (b := 0) (by norm_num) 0⟩⟩
  exact ⟨Set.univ, ⟨p, trivial⟩, isOpen_univ, isCompact_univ⟩

namespace FrOp

/-- A member of the target of a coCartesian edge of `FrOp n` that has a compact open part gets
one from a member of the source: the target is covered by the disjoint open images. -/
theorem exists_index_of_isCoCartesianEdge_of_compactOpen {X Y : FrFam.{w} (n + 1)} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge (proj.{w} (n + 1))
      ((ofNerve (n + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (j : Fin Y.card) (hj : HasCompactOpen (Y.piece j)) :
    ∃ i, FrFam.Hom.index f i = some j ∧ HasCompactOpen (X.piece i) := by
  classical
  let I := {i // FrFam.Hom.index f i = some j}
  have hex : ∀ i : I, ∃ e : Emb1 (X.piece i.1) (Y.piece j), f.1 i.1 = Sum.inr ⟨j, e⟩ := fun i => by
    have h := i.2
    change (f.1 i.1).index = some j at h
    rcases hf' : f.1 i.1 with u | ⟨j', e⟩
    · rw [hf'] at h
      exact (Option.some_ne_none j h.symm).elim
    · rw [hf'] at h
      obtain rfl : j' = j := Option.some_injective _ h
      exact ⟨e, rfl⟩
  choose ε hε using hex
  rcases hY : Y.piece j with l | H
  · exact (not_hasCompactOpen_inl l (hY ▸ hj)).elim
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ∀ i : I, Emb1 (X.piece i.1) (Sum.inr H),
      ∀ i i', i ≠ i' → Disjoint (Set.range (ε₁ i).map) (Set.range (ε₁ i').map) := by
    have key : ∀ (Q : Piece (n + 1)), Y.piece j = Q → ∃ ε₁ : ∀ i : I, Emb1 (X.piece i.1) Q,
        ∀ i i', i ≠ i' → Disjoint (Set.range (ε₁ i).map) (Set.range (ε₁ i').map) := by
      rintro _ rfl
      exact ⟨ε, fun i i' h => f.2 i.1 i'.1 j (ε i) (ε i') (fun e => h (Subtype.ext e)) (hε i)
        (hε i')⟩
    exact key _ hY
  have hopen : IsOpen (⋃ i : I, Set.range (ε₁ i).map : Set H.support) :=
    isOpen_iUnion fun i => (ε₁ i).2.1.isOpen_range
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hopen
  have hmem : ∀ (i : I) p, (((ε₁ i).map p : H.support) : Inf (n + 1)) ∈ U := fun i p => by
    have h : (ε₁ i).map p ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]
      exact Set.mem_iUnion.2 ⟨i, p, rfl⟩
    exact h
  let ε' := fun i : I => (ε₁ i).corestrict hU (hmem i)
  have hdisj' : ∀ i i', i ≠ i' → Disjoint (Set.range (ε' i).map) (Set.range (ε' i').map) := by
    intro i i' hne
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    exact Set.disjoint_left.1 (hε₁ i i' hne) ⟨p, rfl⟩
      ⟨p', Subtype.ext (congrArg (fun z : (H.restrict U hU).support => (z : Inf (n + 1))) hp')⟩
  let Z : FrFam.{w} (n + 1) := FrFam.single (Sum.inr (H.restrict U hU))
  have hg : FrFam.Slot.IsDisjoint (X := X) (Y := Z) fun i =>
      if hi : FrFam.Hom.index f i = some j then Sum.inr ⟨(0 : Fin 1), ε' ⟨i, hi⟩⟩
      else Sum.inl PUnit.unit := by
    intro i i' m e e' hii' h h'
    obtain rfl : m = 0 := Subsingleton.elim _ _
    beta_reduce at h h'
    by_cases hi : FrFam.Hom.index f i = some j
    · by_cases hi' : FrFam.Hom.index f i' = some j
      · rw [dif_pos hi] at h
        rw [dif_pos hi'] at h'
        have he : ε' ⟨i, hi⟩ = e := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
        have he' : ε' ⟨i', hi'⟩ = e' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2
        rw [← he, ← he']
        exact hdisj' _ _ fun h => hii' (congrArg Subtype.val h)
      · rw [dif_neg hi'] at h'
        exact (Sum.inl_ne_inr h').elim
    · rw [dif_neg hi] at h
      exact (Sum.inl_ne_inr h).elim
  let g : X ⟶ Z := (⟨_, hg⟩ : FrFam.Hom X Z)
  let β : (FrFam.indexFunctor (n + 1)).obj Y ⟶ (FrFam.indexFunctor (n + 1)).obj Z :=
    fun j' : Fin Y.card => if j' = j then some (0 : Fin 1) else none
  have hβ : (FrFam.indexFunctor (n + 1)).map f ≫ β = (FrFam.indexFunctor (n + 1)).map g := by
    funext i
    change (FrFam.Hom.index f i).bind β = (g.1 i).index
    by_cases hi : FrFam.Hom.index f i = some j
    · have h1 : g.1 i = Sum.inr ⟨(0 : Fin 1), ε' ⟨i, hi⟩⟩ := dif_pos hi
      rw [h1, hi]
      exact if_pos rfl
    · have h1 : g.1 i = Sum.inl PUnit.unit := dif_neg hi
      rw [h1]
      rcases hfi : FrFam.Hom.index f i with _ | j'
      · rfl
      · exact if_neg fun hj' => hi (hfi.trans (congrArg some hj'))
  obtain ⟨h, hh⟩ := exists_hom_of_isCoCartesianEdge f hf g β hβ
  obtain ⟨η⟩ := FrFam.nonempty_emb1_of_index h
    ((congrFun hh j).trans (if_pos rfl) : FrFam.Hom.index h j = some (0 : Fin 1))
  obtain ⟨C, ⟨x, hx⟩, ho, hc⟩ : HasCompactOpen (Sum.inr (H.restrict U hU) : Piece (n + 1)) :=
    hj.of_emb1 η
  have hcov : ∀ y : (H.restrict U hU).support, ∃ i : I, y ∈ Set.range (ε' i).map := fun y => by
    obtain ⟨hy, hyU⟩ := (H.mem_support_restrict_iff hU _).1 y.2
    have hy' : (⟨y, hy⟩ : H.support) ∈ Subtype.val ⁻¹' U := hyU
    rw [hUeq] at hy'
    obtain ⟨i, p, hp⟩ := Set.mem_iUnion.1 hy'
    exact ⟨i, p, Subtype.ext (congrArg Subtype.val hp :)⟩
  obtain ⟨i, p, hp⟩ := hcov x
  have hclosed : IsClosed (Set.range (ε' i).map) := by
    refine ⟨?_⟩
    have h : (Set.range (ε' i).map)ᶜ = ⋃ i' ∈ {i' | i' ≠ i}, Set.range (ε' i').map := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      constructor
      · intro hy
        obtain ⟨i', hi'⟩ := hcov y
        exact ⟨i', fun h => hy (h ▸ hi'), hi'⟩
      · rintro ⟨i', hne, hy⟩ hy'
        exact Set.disjoint_left.1 (hdisj' i' i hne) hy hy'
    rw [h]
    exact isOpen_biUnion fun i' _ => (ε' i').2.1.isOpen_range
  refine ⟨i.1, i.2, (ε' i).map ⁻¹' C, ⟨p, by rwa [Set.mem_preimage, hp]⟩, ho.preimage (ε' i).map.continuous, ?_⟩
  refine (ε' i).2.1.isEmbedding.isCompact_iff.2 ?_
  change IsCompact ((ε' i).map '' ((ε' i).map ⁻¹' C))
  rw [Set.image_preimage_eq_inter_range]
  exact hc.inter_right hclosed

/-- The map of the invariant *has a compact open part* is symmetric monoidal. -/
theorem isSymMonFunctor_ofInvariant_compactOpen :
    IsSymMonFunctor (proj.{w} (n + 1)) PropFam.proj
      (ofInvariant (fun Q : Piece (n + 1) => HasCompactOpen Q) fun _ _ e h => h.of_emb1 e) :=
  isSymMonFunctor_ofInvariant _ _ fun _ _ f hf j hj =>
    exists_index_of_isCoCartesianEdge_of_compactOpen f hf j hj

end FrOp

/-- On the families of unions of cubes the invariant *has a compact open part* is the unit
algebra, which is symmetric monoidal. -/
theorem isSymMonFunctor_cubeFamilies_compactOpen :
    IsSymMonFunctor (cubeFamilies.proj (n + 1)) PropFam.proj.{w} ((cubeFamilies (n + 1)).ι ≫
      FrOp.ofInvariant (fun Q : Piece (n + 1) => HasCompactOpen Q) fun _ _ e h => h.of_emb1 e) := by
  refine ⟨by rw [Category.assoc, FrOp.ofInvariant_comp_proj], ?_⟩
  rintro ⟨e, hm⟩ -
  obtain ⟨X, Y, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ e
  obtain ⟨-, hY, -⟩ := pieces_of_edge_mem_cubeFamilies f hm
  change IsCoCartesianEdge _ ((FrOp.ofInvariant _ _).app _
    ((FrOp.ofNerve (n + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
  rw [FrOp.ofInvariant_app_edge]
  refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
  obtain ⟨l, hl⟩ := hY j
  have hj' : HasCompactOpen (Y.piece j) := hj
  rw [hl] at hj'
  exact (not_hasCompactOpen_inl l hj').elim

end FactorizationHomology
