/-
The sum over Feynman graphs as a sum over pairings of field insertions.
-/
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryWord
import Canon.Lemmas.FieldTheory.BVBFV.GraphPlaces

/-!
# The sum over Feynman graphs as a sum over pairings

A Feynman graph whose leaves are decorated with residual fields is a pairing of the field
insertions with each other and with the residual variables.  So the sum over graphs is the sum over
these pairings, in terms of which the Gaussian average of the action is computed.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.isGraph_next`: a decorated graph gives a pairing.
* `FieldTheoryResults.BVBFV.ResidualSpace.exists_next_eq`: every pairing is given by a decorated graph.
* `FieldTheoryResults.BVBFV.ResidualSpace.isGraph_iff_exists_decoration`: both together.
* `FieldTheoryResults.BVBFV.ResidualSpace.graphIntegrand_next`: the two forms of a graph agree.
* `FieldTheoryResults.BVBFV.ResidualSpace.graphSum_eq_feynmanState`: the two sums agree.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {V : BFLikeTheory n M (1 : ι → ℤ)} {k : ℕ}
  {l : List (compositeSpace n N ι ρ aPart deg).Point}
  {Γ : FeynmanGraph V k (boundaryWord l)} {δ : Γ.Decoration}

/-- What a half-edge leads to: the other half of its edge, or the residual field of a leaf. -/
def Decoration.next (δ : Γ.Decoration) (h : HalfEdge V Γ.monomial (boundaryWord l)) :
    HalfEdge V Γ.monomial (boundaryWord l) ⊕ Fin l.length :=
  match e : Γ.partner h with
  | some h' => Sum.inl h'
  | none => Sum.inr (δ.1 ⟨h, e⟩)

/-- A half-edge leads to the other half of its edge. -/
theorem Decoration.next_eq_inl {h h' : HalfEdge V Γ.monomial (boundaryWord l)} :
    δ.next h = Sum.inl h' ↔ Γ.partner h = some h' := by
  unfold Decoration.next
  split <;> rename_i e <;> simp [e]

/-- A leaf leads to its residual field. -/
theorem Decoration.next_eq_inr {h : HalfEdge V Γ.monomial (boundaryWord l)} {a : Fin l.length} :
    δ.next h = Sum.inr a ↔ ∃ e : Γ.partner h = none, (δ.1 ⟨h, e⟩).1 = a := by
  unfold Decoration.next
  split <;> rename_i e <;> simp [e]

/-- A graph with a decoration is determined by its monomials and by where its half-edges lead
to. -/
theorem eq_of_next_eq {x y : Σ Γ : FeynmanGraph V k (boundaryWord l), Γ.Decoration}
    (h : (⟨x.1.monomial, x.2.next⟩ : Σ τ : Fin k → V.Monomial, HalfEdge V τ (boundaryWord l) →
      HalfEdge V τ (boundaryWord l) ⊕ Fin l.length) = ⟨y.1.monomial, y.2.next⟩) : x = y := by
  obtain ⟨⟨⟨τ, h0, p, h1, h2⟩, h3⟩, δ⟩ := x
  obtain ⟨⟨⟨τ', h0', p', h1', h2'⟩, h3'⟩, δ'⟩ := y
  obtain rfl : τ = τ' := congrArg Sigma.fst h
  have hn : δ.next = δ'.next := eq_of_heq (Sigma.mk.inj h).2
  obtain rfl : p = p' := funext fun h => Option.ext fun h' =>
    (Decoration.next_eq_inl (δ := δ)).symm.trans
      ((Eq.congr_left (congrFun hn h)).trans (Decoration.next_eq_inl (δ := δ')))
  refine congrArg (Sigma.mk _) (Subtype.ext (Equiv.ext fun x => Subtype.ext ?_))
  obtain ⟨e, he⟩ := Decoration.next_eq_inr.1
    ((congrFun hn x.1).symm.trans (Decoration.next_eq_inr.2 ⟨x.2, rfl⟩))
  exact he.symm

end BVBFV.FeynmanGraph

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (W : ResidualSpace P)
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}

/-- The two readings of the field of a half-edge. -/
theorem halfEdge_field {τ : Fin k → V.Monomial}
    (h : _root_.BVBFV.HalfEdge V.toInteraction W.gaugeData τ l) :
    _root_.BVBFV.HalfEdge.field h =
      FeynmanGraph.HalfEdge.field (V := V) (τ := τ) (J := boundaryWord l) h := by
  rcases h with h | h <;> rfl

/-- **A decorated graph gives a pairing** of the field insertions. -/
theorem isGraph_next {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration) :
    IsGraph V.toInteraction W.gaugeData Γ.monomial l δ.next := by
  refine ⟨fun (h h' : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l)) e => ?_,
    fun (h : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l)) a e => ?_, fun a ha => ?_⟩
  · have e' := Decoration.next_eq_inl.1 e
    have hf := (W.halfEdge_field h').trans (Γ.field_partner e')
    refine ⟨Decoration.next_eq_inl.2 (Γ.partner_partner e'), ?_, ?_⟩
    · rcases hh : h.field with i | i <;> rw [hh] at hf
      · exact Or.inl ⟨i, (W.halfEdge_field h).trans hh, hf⟩
      · exact Or.inr ⟨i, (W.halfEdge_field h).trans hh, hf⟩
    · rintro g g' rfl rfl hg
      exact Γ.vertex_partner e' (congrArg Sum.inl hg.symm)
  · obtain ⟨e', rfl⟩ := Decoration.next_eq_inr.1 e
    obtain ⟨i, r, h' | h'⟩ := δ.2 ⟨h, e'⟩
    · exact ⟨i, r, Or.inl ⟨(W.halfEdge_field h).trans h'.1, h'.2⟩⟩
    · exact ⟨i, r, Or.inr ⟨(W.halfEdge_field h).trans h'.1, h'.2⟩⟩
  · obtain ⟨x, hx⟩ := δ.1.surjective ⟨a, ha⟩
    refine ⟨x.1, Decoration.next_eq_inr.2 ⟨x.2, congrArg Subtype.val hx⟩, fun h e => ?_⟩
    obtain ⟨e', he⟩ := Decoration.next_eq_inr.1 e
    exact congrArg Subtype.val
      (δ.1.injective ((Subtype.ext he : δ.1 ⟨h, e'⟩ = ⟨a, ha⟩).trans hx.symm))

/-- The fields at one boundary vertex are all `A` or all `B`. -/
theorem isLeft_field_inr {τ : Fin k → V.Monomial} {b : Fin (boundaryVertices l).length}
    (i j : Fin (boundaryWord l b).2.length) :
    (FeynmanGraph.HalfEdge.field (V := V) (τ := τ) (J := boundaryWord l) (Sum.inr ⟨b, i⟩)).isLeft =
      (FeynmanGraph.HalfEdge.field (V := V) (τ := τ) (J := boundaryWord l)
        (Sum.inr ⟨b, j⟩)).isLeft := by
  simp only [FeynmanGraph.HalfEdge.field]
  split <;> rfl

/-- **Every pairing is given by a decorated graph.** -/
theorem exists_next_eq {τ : Fin k → V.Monomial}
    {p : FeynmanGraph.HalfEdge V τ (boundaryWord l) →
      FeynmanGraph.HalfEdge V τ (boundaryWord l) ⊕ Fin l.length}
    (hp : IsGraph V.toInteraction W.gaugeData τ l p) :
    ∃ (Γ : FeynmanGraph V k (boundaryWord l)) (δ : Γ.Decoration),
      (⟨Γ.monomial, δ.next⟩ : Σ τ : Fin k → V.Monomial,
        FeynmanGraph.HalfEdge V τ (boundaryWord l) →
          FeynmanGraph.HalfEdge V τ (boundaryWord l) ⊕ Fin l.length) = ⟨τ, p⟩ := by
  have hjoin {h h'} (e : p h = Sum.inl h') : FeynmanGraph.HalfEdge.field h' =
      (FeynmanGraph.HalfEdge.field h).swap := by
    obtain ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ := (hp.1 h h' e).2.1 <;>
      rw [(W.halfEdge_field h).symm.trans h1, (W.halfEdge_field h').symm.trans h2] <;> rfl
  let Γ : FeynmanGraph V k (boundaryWord l) :=
    { monomial := τ
      word_ne_nil := Supplements.boundaryWord_ne_nil l
      partner := fun h => (p h).getLeft?
      partner_partner := fun {h h'} e =>
        Sum.getLeft?_eq_some_iff.2 (hp.1 h h' (Sum.getLeft?_eq_some_iff.1 e)).1
      field_partner := fun {h h'} e => hjoin (Sum.getLeft?_eq_some_iff.1 e)
      vertex_partner := fun {h h'} e hv => by
        replace e := Sum.getLeft?_eq_some_iff.1 e
        have hf := hjoin e
        rcases h with h | ⟨b, i⟩ <;> rcases h' with h' | ⟨b', j⟩
        · exact (hp.1 _ _ e).2.2 h h' rfl rfl (Sum.inl_injective hv).symm
        · exact Sum.inr_ne_inl hv
        · exact Sum.inl_ne_inr hv
        · obtain rfl : b' = b := Sum.inr_injective hv
          have := W.isLeft_field_inr (V := V) (τ := τ) j i
          rw [hf] at this
          rcases hh : FeynmanGraph.HalfEdge.field (V := V) (τ := τ) (J := boundaryWord l)
            (Sum.inr ⟨b', i⟩) with c | c <;> rw [hh] at this <;> simp at this }
  have hleaf (h : {h // Γ.partner h = none}) : ∃ a : Fin l.length, p h.1 = Sum.inr a := by
    rcases e : p h.1 with h' | a
    · exact absurd (h.2.symm.trans (congrArg Sum.getLeft? e)) (by simp)
    · exact ⟨a, rfl⟩
  choose a ha using hleaf
  have hfield (h : {h // Γ.partner h = none}) : ∃ i r,
      h.1.field = Sum.inl i ∧ (l.get (a h)).1 = Sum.inl (true, i, r) ∨
        h.1.field = Sum.inr i ∧ (l.get (a h)).1 = Sum.inl (false, i, r) := by
    obtain ⟨i, r, h' | h'⟩ := hp.2.1 h.1 (a h) (ha h)
    · exact ⟨i, r, Or.inl ⟨(W.halfEdge_field h.1).symm.trans h'.1, h'.2⟩⟩
    · exact ⟨i, r, Or.inr ⟨(W.halfEdge_field h.1).symm.trans h'.1, h'.2⟩⟩
  have hblock (h : {h // Γ.partner h = none}) :
      CompositeIndex.block? (l.get (a h)).1 = none := by
    obtain ⟨i, r, h' | h'⟩ := hfield h <;> rw [h'.2] <;> rfl
  let δ : Γ.Decoration := ⟨Equiv.ofBijective (fun h => ⟨a h, hblock h⟩)
    ⟨fun h h' e => Subtype.ext ((hp.2.2 (a h) (hblock h)).unique (ha h)
        ((ha h').trans (congrArg (fun x => Sum.inr x.1) e.symm))),
      fun b => by
        obtain ⟨h, hb, -⟩ := hp.2.2 b.1 b.2
        have h0 : Γ.partner h = none := congrArg Sum.getLeft? hb
        exact ⟨⟨h, h0⟩, Subtype.ext (Sum.inr_injective ((ha ⟨h, h0⟩).symm.trans hb))⟩⟩, hfield⟩
  refine ⟨Γ, δ, congrArg (Sigma.mk τ) (funext fun h => ?_)⟩
  rcases e : p h with h' | b
  · exact Decoration.next_eq_inl.2 (congrArg Sum.getLeft? e)
  · have h0 : Γ.partner h = none := congrArg Sum.getLeft? e
    exact Decoration.next_eq_inr.2 ⟨h0, Sum.inr_injective ((ha ⟨h, h0⟩).symm.trans e)⟩

/-- **The pairings are the decorated Feynman graphs**, the leaves carrying the residual fields. -/
theorem isGraph_iff_exists_decoration {τ : Fin k → V.Monomial}
    {p : FeynmanGraph.HalfEdge V τ (boundaryWord l) →
      FeynmanGraph.HalfEdge V τ (boundaryWord l) ⊕ Fin l.length} :
    IsGraph V.toInteraction W.gaugeData τ l p ↔
      ∃ (Γ : FeynmanGraph V k (boundaryWord l)) (δ : Γ.Decoration),
        (⟨Γ.monomial, δ.next⟩ : Σ τ : Fin k → V.Monomial,
          FeynmanGraph.HalfEdge V τ (boundaryWord l) →
            FeynmanGraph.HalfEdge V τ (boundaryWord l) ⊕ Fin l.length) = ⟨τ, p⟩ := by
  refine ⟨W.exists_next_eq, ?_⟩
  rintro ⟨Γ, δ, h⟩
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  exact eq_of_heq h ▸ W.isGraph_next δ

/-- A half-edge leads to the other half of its edge, if it has one. -/
theorem getLeft?_next {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration)
    (h : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l)) :
    (δ.next h).getLeft? = Γ.partner h := by
  unfold Decoration.next
  split <;> rename_i e <;> simp [e]

section Form

variable {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration)

/-- The half-edges that stand for a factor are the outgoing ones and the leaves. -/
theorem hasFactor_next (h : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l)) :
    HalfEdge.hasFactor (V := V.toInteraction) (G := W.gaugeData) δ.next h =
      (h.field.isLeft || (Γ.partner h).isNone) := by
  refine (congrArg (fun a => !(_ && Sum.isRight a)) (W.halfEdge_field h)).trans ?_
  rw [← W.getLeft?_next δ h]
  rcases h.field with i | i <;> cases δ.next h <;> rfl

/-- The factors of the two forms are the same up to their order. -/
theorem places_perm : Γ.places.Perm
    (graphSlots V.toInteraction W.gaugeData Γ.monomial l δ.next) := by
  refine List.Perm.append_left _ (List.Perm.map _ (Γ.edges_append_leaves_perm.trans
    (List.Perm.of_eq ?_)))
  have h : Γ.halfEdges = insertionList V.toInteraction W.gaugeData Γ.monomial l := by
    simp only [halfEdges, List.flatMap_append, List.flatMap_map]
    rfl
  exact (congrArg _ h).trans (List.filter_congr fun h _ => (W.hasFactor_next δ h).symm)

/-- The factors of the action in a factor of the form. -/
theorem parts_eq_slotBlock :
    Γ.parts = slotBlock (V := V.toInteraction) (G := W.gaugeData) δ.next := by
  funext a
  rcases a with a | h
  · rfl
  · exact congrArg (fun s => Sum.inr h :: (Option.map Sum.inr s).toList) (W.getLeft?_next δ h).symm

/-- The factors of the action in the order of the form are different. -/
theorem nodup_flatMap_parts (δ : Γ.Decoration) : (Γ.places.flatMap Γ.parts).Nodup := by
  rw [W.parts_eq_slotBlock δ]
  exact (((W.places_perm δ).flatMap_right _).nodup_iff).2
    ((pairwise_slotKey_rank (W.isGraph_next δ)).imp fun h he => h.ne (congrArg _ he))

/-- The two counts of the edges of a graph. -/
theorem edgeCount_next :
    _root_.BVBFV.edgeCount V.toInteraction W.gaugeData Γ.monomial l δ.next = Γ.edges.length := by
  classical
  have hn : (Γ.edges.flatMap fun e => [e.1, e.2]).Nodup := by
    have h := W.nodup_flatMap_parts δ
    rw [flatMap_parts] at h
    refine List.Nodup.of_map (Sum.inr : _ → Γ.ActionFactor) ?_
    rw [List.map_flatMap]
    exact (List.nodup_append.1 (List.nodup_append.1 h).1).2.1
  have hc : (Finset.univ.filter fun h => (δ.next h).isLeft) =
      (Γ.edges.flatMap fun e => [e.1, e.2]).toFinset := by
    ext h
    rw [Finset.mem_filter_univ, List.mem_toFinset, ← isSome_partner_iff, ← W.getLeft?_next δ]
    cases δ.next h <;> simp
  refine (congrArg (fun s => Finset.card s / 2) hc).trans ?_
  rw [List.toFinset_card_of_nodup hn]
  simp

/-- The two readings of a boundary field. -/
theorem boundaryForm_gaugeData (a : Fin l.length) (y : P.N) :
    _root_.BVBFV.boundaryForm (G := W.gaugeData) a y = W.boundaryForm y (l.get a) := by
  unfold _root_.BVBFV.boundaryForm boundaryForm
  rcases l.get a with ⟨_ | _, _⟩ <;> rfl

/-- The two readings of a residual field. -/
theorem residualForm_gaugeData (a : Fin l.length) (x : P.M) :
    _root_.BVBFV.residualForm (G := W.gaugeData) a x = W.residualForm x (l.get a) := by
  unfold _root_.BVBFV.residualForm residualForm
  rcases l.get a with ⟨⟨_ | _, _⟩ | _, _⟩ <;> rfl

/-- The factors of the form by their places. -/
theorem map_slotFactor_places (x : Fin k → P.M) (y : Fin (boundaryVertices l).length → P.N) :
    Γ.places.map (slotFactor (V := V.toInteraction) (G := W.gaugeData) δ.next x y) =
      W.graphFactors δ x y := by
  refine (Γ.map_places _).trans (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ rfl ?_) ?_) ?_)
  · refine List.map_congr_left fun b _ => Prod.ext ?_ rfl
    refine (mk_castDegree_comp _ (boundaryForm_degree (G := W.gaugeData)
      (isSome_block_boundaryPositions (G := W.gaugeData) b) (y b))
        (boundaryProjection n b)).trans ?_
    exact congrArg (fun a : HomForm (EuclideanSpace ℝ (Fin n)) =>
      (⟨a.1, a.2.compContinuousLinearMap (boundaryProjection n b)⟩ : HomForm _))
        (W.boundaryForm_gaugeData _ _)
  · refine List.map_congr_left fun e he => ?_
    refine (slotFactor_of_eq_inl (V := V.toInteraction) (G := W.gaugeData) x y
      (Decoration.next_eq_inl.2 (Γ.mem_edges.1 he).2)).trans ?_
    rcases e with ⟨h | h, h' | h'⟩ <;> rfl
  · refine (List.attachWith_map_val (p := fun h => Γ.partner h = none) fun h hh =>
      Option.isNone_iff_eq_none.1 (List.mem_filter.1 hh).2).symm.trans ?_
    rw [Decoration.leaves, List.map_map]
    refine List.map_congr_left fun h _ => ?_
    refine (slotFactor_of_eq_inr (V := V.toInteraction) (G := W.gaugeData) x y
      (Decoration.next_eq_inr.2 ⟨h.2, rfl⟩) (δ.1 h).2).trans ?_
    rw [W.residualForm_gaugeData]
    rcases h with ⟨h | h, _⟩ <;> rfl

/-- The sign of a graph is that of sorting the factors of the action by any key that increases along
the order of the form. -/
theorem exists_sign_eq (δ : Γ.Decoration) : ∃ f : Γ.ActionFactor → ℕ,
    ((Γ.places.flatMap Γ.parts).Pairwise fun a b => f a < f b) ∧ Γ.sign = sortingSign
      (keyed slotItemDegree f (actionSlots V.toInteraction W.gaugeData Γ.monomial l)) := by
  obtain ⟨f, hf, hs⟩ := exists_reorderingSign_eq Γ.factorDegree
    (((List.finRange k).map Sum.inl ++ (List.finRange (boundaryVertices l).length).map
      Sum.inr).flatMap fun a => Sum.inl a :: (halfEdgesAt V Γ.monomial (boundaryWord l) a).map
        Sum.inr) (W.nodup_flatMap_parts δ)
  refine ⟨f, hf, ?_⟩
  rw [flatMap_parts] at hs
  refine hs.trans (congrArg sortingSign ?_)
  rw [List.flatMap_append, List.flatMap_map, List.flatMap_map]
  refine List.map_congr_left fun a _ => congrArg (·, f a) ?_
  rcases a with (v | b) | h
  · rfl
  · rfl
  · exact congrArg (fieldDegree n) (W.halfEdge_field h).symm

/-- The value of the form of a graph on as many vectors as its configurations have dimensions. -/
theorem formValue_graphForm (δ : Γ.Decoration) (x : Fin k → P.M)
    (y : Fin (boundaryVertices l).length → P.N)
    (w : Fin (k * (n + 1) + (boundaryVertices l).length * n) →
      ConfigurationVector n k (boundaryVertices l).length) :
    (Supplements.formValue (W.graphForm Γ δ x y) w : ℂ) =
      (((Γ.sign * parameterSign (W.graphFactors δ x y)
        (k * (n + 1) + (boundaryVertices l).length * n) : ℤˣ) : ℤ) : ℂ) *
          (wedgeValue ((W.graphFactors δ x y).map Prod.fst) w : ℂ) := by
  unfold Supplements.formValue wedgeValue graphForm
  dsimp only
  split_ifs with h
  · rw [Units.smul_def, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← zsmul_eq_mul]
    rfl
  · rw [Complex.ofReal_zero, mul_zero]

/-- **The two forms of a graph agree.** -/
theorem graphIntegrand_next :
    graphIntegrand V.toInteraction W.gaugeData Γ.monomial l δ.next =
      fun x y w => (Supplements.formValue (W.graphForm Γ δ x y) w : ℂ) := by
  obtain ⟨f, hf, hs⟩ := W.exists_sign_eq δ
  have hsign (s t : ℤˣ) (a : ℝ) : (((s * t : ℤˣ) : ℤ) : ℂ) * (a : ℂ) =
      ((signValue s * (signValue t * a) : ℝ) : ℂ) := by
    simp only [signValue]
    push_cast
    ring
  rw [W.parts_eq_slotBlock δ] at hf
  funext x y w
  refine ((hsign _ _ _).trans (Eq.trans (congrArg _ ?_) (hsign _ _ _).symm)).trans
    (W.formValue_graphForm δ x y w).symm
  refine (graphIntegrand_eq_signedProduct (V := V.toInteraction) (G := W.gaugeData)
    (W.isGraph_next δ) W.deg_le f (W.places_perm δ) hf x y w
      (k * (n + 1) + (boundaryVertices l).length * n)).trans ?_
  exact congrArg₂ (fun s L => signValue s * signedProduct L _ w) hs.symm
    (W.map_slotFactor_places δ x y)

end Form

/-- **The weights of a graph agree.** -/
theorem graphWeight_next {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration) :
    _root_.BVBFV.graphWeight V.toInteraction W.gaugeData P.orientation P.boundaryOrientation
      Γ.monomial l δ.next = W.graphWeight Γ δ := by
  unfold _root_.BVBFV.graphWeight graphWeight
  rw [← W.edgeCount_next]
  exact congrArg₂ hbarMonomial (congrArg (_ * ·) (congrArg
    (configurationIntegral P.orientation P.boundaryOrientation) (W.graphIntegrand_next δ))) rfl

/-- **The sum over Feynman graphs is the sum over pairings.** -/
theorem graphSum_eq_feynmanState (V : BFLikeTheory n P.M (1 : ι → ℤ)) :
    W.graphSum V =
      feynmanState V.toInteraction W.gaugeData P.orientation P.boundaryOrientation := by
  classical
  funext l
  refine PowerSeries.ext fun k => ?_
  rw [graphSum, feynmanState, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine congrArg _ ?_
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.1.monomial, x.2.next⟩) (fun x _ => ?_)
    (fun x _ y _ h => eq_of_next_eq h) (fun x hx => ?_) fun x _ => (W.graphWeight_next x.2).symm
  · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, W.isGraph_next x.2⟩⟩
  · obtain ⟨Γ, δ, h⟩ := W.exists_next_eq (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
    exact ⟨⟨Γ, δ⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩

end FieldTheoryResults.BVBFV.ResidualSpace

end
