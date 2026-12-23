import Canon.Lemmas.ComplementaryLemmas.Kontsevich.FullExpand
import Canon.Lemmas.ComplementaryLemmas.Kontsevich.LabelExpansion

/-!
# The hair map exists and is unique

The rule that replaces a label `f (t)` by `f (e ^ h)` respects the relations between Jacobi diagrams
with labels: a label `t` that is pushed across a vertex becomes an exponential common to the three
edges at the vertex, and this does not change the series.

## Main definition

* `ComplementaryLemmas.HairMap.Draws`: a graph with marks draws a labelled Jacobi diagram.

## Main results

* `ComplementaryLemmas.HairMap.exists_linearMap`: the hair map exists.
* `ComplementaryLemmas.HairMap.linearMap_ext`: it is unique.
-/

noncomputable section

namespace ComplementaryLemmas.HairMap

open Jacobi Jacobi.Diagram SkeinStructure.LoopExpansion FurtherTheorems.LoopExpansion

variable {S : Subring (RatFunc ℚ)} {V : Type}

/-- The half-edge of a labelled Jacobi diagram that a half-edge of a graph stands for, when the
vertex `v` of the graph stands for the vertex `ι v`. -/
def place (ι : V → ℕ) : HalfEdge V Empty → JacobiDiagram.HalfEdge (.twist 0) Empty
  | Sum.inl (v, i) => .inner (ι v) i
  | Sum.inr l => l.elim

/-- The graph `G` is the Jacobi diagram `D`: the vertex `v` of `G` stands for the vertex `ι v`. -/
structure IsGraphOf (D : JacobiDiagram (.twist 0) Empty) (G : Diagram V Empty) (ι : V → ℕ) :
    Prop where
  /-- Distinct vertices stand for distinct vertices. -/
  injective : Function.Injective ι
  /-- The half-edges in use are those of the graph. -/
  mem_iff (e : JacobiDiagram.HalfEdge (.twist 0) Empty) : e ∈ D.ends ↔ ∃ h, place ι h = e
  /-- The edges are those of the graph. -/
  pair (h : HalfEdge V Empty) : D.pair (place ι h) = place ι (G.pair h)

/-- The graph `G` with the marks `f` on its half-edges draws the labelled Jacobi diagram `D`: the
marks of the two halves of an edge, gathered on one of them, give the expansion of the label read
from this half. -/
structure Draws (D : RatLabeledJacobiDiagram ℚ S) (G : Diagram V Empty) (ι : V → ℕ)
    (f : HalfEdge V Empty → PowerSeries ℚ) : Prop extends IsGraphOf D.1 G ι where
  /-- The marks are the expansions of the labels. -/
  label (h : HalfEdge V Empty) :
    IsLabelSeries (D.label (place ι h)) (f h * PowerSeries.rescale (-1) (f (G.pair h)))

/-- Distinct half-edges stand for distinct half-edges. -/
theorem place_injective {ι : V → ℕ} (hι : Function.Injective ι) : Function.Injective (place ι) := by
  rintro (⟨v, i⟩ | l) (⟨w, j⟩ | l') h
  · obtain ⟨h₁, rfl⟩ := JacobiDiagram.HalfEdge.inner.inj h
    rw [hι h₁]
  · exact l'.elim
  · exact l.elim
  · exact l.elim

/-- All half-edges are at trivalent vertices. -/
theorem exists_eq_inner (e : JacobiDiagram.HalfEdge (.twist 0) Empty) : ∃ v i, e = .inner v i := by
  rcases e with ⟨v, i⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · exact ⟨v, i, rfl⟩
  · exact y.elim
  · exact j.elim (fun i => i.elim0) fun i => i.elim0

/-- The graph that draws a labelled diagram still does so when the half-edges are renamed. -/
theorem Draws.relabel {D D' : RatLabeledJacobiDiagram ℚ S} {G : Diagram V Empty} {ι : V → ℕ}
    {f : HalfEdge V Empty → PowerSeries ℚ} (hD : Draws D G ι f)
    {σ : Equiv.Perm (JacobiDiagram.HalfEdge (.twist 0) Empty)}
    (hσ : RatLabeledJacobiDiagram.IsRelabel σ D D') {ι' : V → ℕ} (hι' : Function.Injective ι')
    (π : Equiv.Perm (HalfEdge V Empty)) (hπ : ∀ h, σ (place ι h) = place ι' (π h)) :
    Draws D' (G.conj π) ι' fun h => f (π.symm h) := by
  have hmem (e) : σ e ∈ D'.1.ends ↔ e ∈ D.1.ends := by
    rw [← not_iff_not, ← D'.1.pair_eq_self, ← D.1.pair_eq_self, hσ.1, σ.apply_eq_iff_eq]
  refine ⟨⟨hι', fun e => ?_, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨e, rfl⟩ := σ.surjective e
    rw [hmem, hD.mem_iff]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨π h, (hπ h).symm⟩
    · rintro ⟨h, hh⟩
      refine ⟨π.symm h, σ.injective ?_⟩
      rw [hπ, Equiv.apply_symm_apply, hh]
  · obtain ⟨h, rfl⟩ := π.surjective h
    rw [← hπ, hσ.1, hD.pair, hπ, map_pair_apply]
  · obtain ⟨h, rfl⟩ := π.surjective h
    rw [← hπ, hσ.2 _ ((hD.mem_iff _).2 ⟨h, rfl⟩), map_pair_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact hD.label h

variable [Fintype V] [DecidableEq V]

/-- **The series of a labelled diagram** is the series of a marked graph that draws it. -/
theorem Draws.coeff_fullExpand {D : RatLabeledJacobiDiagram ℚ S} {G : Diagram V Empty} {ι : V → ℕ}
    {f : HalfEdge V Empty → PowerSeries ℚ} (hD : Draws D G ι f) {M : MarkedOpenDiagram ℚ}
    (hM : IsExpansion D M) (d : ℕ) :
    PowerSeries.coeff d (fullExpand M).1 = degreeTerm (Fintype.card V) (beadValue ℚ G f) d := by
  classical
  obtain ⟨φ, hφ⟩ := hM
  -- the vertices of `M` are those of the graph
  have hmem (u : ℕ) : JacobiDiagram.HalfEdge.inner u 0 ∈ D.1.ends ↔ u ∈ Set.range ι := by
    rw [hD.mem_iff]
    constructor
    · rintro ⟨⟨v, i⟩ | l, h⟩
      · exact ⟨v, (JacobiDiagram.HalfEdge.inner.inj h).1⟩
      · exact l.elim
    · rintro ⟨v, rfl⟩
      exact ⟨Sum.inl (v, 0), rfl⟩
  let ψ : M.V ≃ V := (φ.trans (Equiv.subtypeEquivRight hmem)).trans
    (Equiv.ofInjective ι hD.injective).symm
  have hψ (v : M.V) : ι (ψ v) = φ v := Equiv.apply_ofInjective_symm hD.injective _
  let q : M.V × Fin 3 → HalfEdge V Empty := fun x => Sum.inl (ψ x.1, x.2)
  have hq : Function.Injective q := fun x y h => by
    have h' := Sum.inl_injective h
    exact Prod.ext (ψ.injective (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2
  have hplace (x : M.V × Fin 3) : place ι (q x) = .inner (φ x.1) x.2 := by
    rw [← hψ]
    rfl
  -- the ends of the edges of `M`
  have hslot (e : M.E) (a : Fin 2) : ∃ x, M.glue (Sum.inr (e, a)) = Sum.inl x := by
    obtain ⟨v, i, w, j, h₁, h₂, -⟩ := hφ e
    fin_cases a
    exacts [⟨_, h₁⟩, ⟨_, h₂⟩]
  choose slot hslot using hslot
  have hinj {e e' : M.E} {a a' : Fin 2} (h : slot e a = slot e' a') : e = e' ∧ a = a' := by
    have h' := (hslot e a).trans ((congrArg Sum.inl h).trans (hslot e' a').symm)
    have h'' := congrArg M.glue h'
    rw [M.glue_glue, M.glue_glue] at h''
    exact Prod.ext_iff.1 (Sum.inr_injective h'')
  have hsurj (x : M.V × Fin 3) : ∃ e a, slot e a = x := by
    rcases h : M.glue (Sum.inl x) with y | ⟨e, a⟩
    · exact absurd h (M.glue_slot _ _)
    · refine ⟨e, a, Sum.inl_injective ((hslot e a).symm.trans ?_)⟩
      rw [← h, M.glue_glue]
  have hpair (e : M.E) : G.pair (q (slot e 0)) = q (slot e 1) := by
    obtain ⟨v, i, w, j, h₁, h₂, h₃, -⟩ := hφ e
    have h₄ : slot e 0 = (v, i) := Sum.inl_injective ((hslot e 0).symm.trans h₁)
    have h₅ : slot e 1 = (w, j) := Sum.inl_injective ((hslot e 1).symm.trans h₂)
    refine place_injective hD.injective ?_
    rw [← hD.pair, hplace, hplace, h₄, h₅]
    exact h₃
  have hpair' (e : M.E) : G.pair (q (slot e 1)) = q (slot e 0) := by
    rw [← hpair, pair_pair]
  -- the half of an edge at which it begins
  let c : HalfEdge V Empty → Prop := fun h => ∃ e, q (slot e 0) = h
  have hc₁ (e : M.E) : ¬ c (q (slot e 1)) := fun ⟨e', h⟩ =>
    absurd (hinj (hq h)).2 (by decide)
  have hc : OneHalf G c := fun h => by
    obtain ⟨⟨v, i⟩, rfl⟩ : ∃ x, q x = h := by
      rcases h with ⟨v, i⟩ | l
      · exact ⟨(ψ.symm v, i), by simp [q]⟩
      · exact l.elim
    obtain ⟨e, a, h⟩ := hsurj (v, i)
    rw [← h]
    fin_cases a
    · exact iff_of_false (by simpa [hpair] using hc₁ e) fun h => h ⟨e, rfl⟩
    · exact iff_of_true ⟨e, (hpair' e).symm⟩ (hc₁ e)
  let g : M.E ≃ {h // c h} := Equiv.ofBijective (fun e => ⟨q (slot e 0), e, rfl⟩)
    ⟨fun e e' h => (hinj (hq (Subtype.ext_iff.1 h))).1, fun ⟨_, e, h⟩ => ⟨e, Subtype.ext h⟩⟩
  let f' : HalfEdge V Empty → PowerSeries ℚ := fun h =>
    if c h then f h * PowerSeries.rescale (-1) (f (G.pair h)) else 1
  have key := fullExpand_rename (M := M) (M' := chosenOpenDiagram hc f') (f := ψ) (g := g) ?_ ?_
  · rw [← key, fullExpand_chosenOpenDiagram hc fun h hh => if_neg hh]
    exact congrArg (fun x => degreeTerm (Fintype.card V) x d)
      (funext fun j => beadValue_gather G hc f j)
  · have h₁ (e : M.E) (a : Fin 2) : (chosenOpenDiagram hc f').glue
        (renamePlace (M' := chosenOpenDiagram hc f') ψ g (Sum.inr (e, a))) =
          renamePlace (M' := chosenOpenDiagram hc f') ψ g (M.glue (Sum.inr (e, a))) := by
      rw [hslot]
      change Sum.inl (slotOf (if a = 0 then q (slot e 0) else G.pair (q (slot e 0)))) =
        Sum.inl (slotOf (q (slot e a)))
      fin_cases a
      · rfl
      · exact congrArg (fun x => Sum.inl (slotOf x)) (hpair e)
    rintro (x | ⟨e, a⟩)
    · obtain ⟨e, a, rfl⟩ := hsurj x
      rw [← hslot, ← h₁, MarkedOpenDiagram.glue_glue, M.glue_glue]
    · exact h₁ e a
  · intro e
    obtain ⟨v, i, w, j, h₁, -, -, h₃⟩ := hφ e
    have h₄ : slot e 0 = (v, i) := Sum.inl_injective ((hslot e 0).symm.trans h₁)
    refine IsLabelSeries.eq (f := D.label (.inner (φ v) i)) ?_ h₃
    have h₅ : place ι (q (slot e 0)) = .inner (φ v) i := by rw [hplace, h₄]
    change IsLabelSeries _ (if c (q (slot e 0)) then _ else _)
    rw [if_pos ⟨e, rfl⟩, ← h₅]
    exact hD.label (q (slot e 0))

section Existence

variable {D : RatLabeledJacobiDiagram ℚ S} {G : Diagram V Empty} {ι : V → ℕ}

omit [Fintype V] [DecidableEq V] in
/-- The expansions of the labels, on one half of every edge, are marks that draw the diagram. -/
theorem IsGraphOf.draws (hG : IsGraphOf D.1 G ι) {s : HalfEdge V Empty → PowerSeries ℚ}
    (hs : ∀ h, IsLabelSeries (D.label (place ι h)) (s h)) {c : HalfEdge V Empty → Prop}
    [DecidablePred c] (hc : OneHalf G c) : Draws D G ι fun h => if c h then s h else 1 := by
  refine ⟨hG, fun h => ?_⟩
  by_cases hh : c h
  · rw [if_pos hh, if_neg fun h' => (hc h).1 h' hh, map_one, mul_one]
    exact hs h
  · have h₁ := D.label_pair (place ι (G.pair h)) ((hG.mem_iff _).2 ⟨_, rfl⟩)
    rw [hG.pair, pair_pair] at h₁
    rw [if_neg hh, if_pos ((hc h).2 hh), one_mul, h₁]
    exact (hs _).invert

omit [Fintype V] [DecidableEq V] in
/-- A half-edge is at its slot. -/
theorem place_eq_inner (ι : V → ℕ) (h : HalfEdge V Empty) :
    place ι h = .inner (ι (slotOf h).1) (slotOf h).2 := by
  rcases h with ⟨v, i⟩ | l
  · rfl
  · exact l.elim

/-- A labelled diagram that is drawn by a graph has an expansion. -/
theorem Draws.exists_isExpansion {f : HalfEdge V Empty → PowerSeries ℚ} (hD : Draws D G ι f) :
    ∃ M, IsExpansion D M := by
  classical
  obtain ⟨c, hc, -⟩ := exists_oneHalf G (P := fun _ => True) fun _ => Or.inl trivial
  refine ⟨chosenOpenDiagram hc fun h => f h * PowerSeries.rescale (-1) (f (G.pair h)),
    Equiv.ofBijective (fun v => ⟨ι v, (hD.mem_iff _).2 ⟨Sum.inl (v, 0), rfl⟩⟩)
      ⟨fun v w h => hD.injective (Subtype.ext_iff.1 h), fun ⟨u, hu⟩ => ?_⟩, fun ⟨h, hh⟩ =>
    ⟨(slotOf h).1, (slotOf h).2, (slotOf (G.pair h)).1, (slotOf (G.pair h)).2, rfl, rfl, ?_, ?_⟩⟩
  · obtain ⟨⟨v, i⟩ | l, h⟩ := (hD.mem_iff _).1 hu
    · exact ⟨v, Subtype.ext (JacobiDiagram.HalfEdge.inner.inj h).1⟩
    · exact l.elim
  · have h₁ := hD.pair h
    rwa [place_eq_inner, place_eq_inner] at h₁
  · have h₁ := hD.label h
    rwa [place_eq_inner] at h₁

/-- Every Jacobi diagram without legs is a graph. -/
theorem exists_isGraphOf (D : JacobiDiagram (.twist 0) Empty) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Diagram V Empty) (ι : V → ℕ),
      IsGraphOf D G ι := by
  classical
  let V := {v : ℕ // JacobiDiagram.HalfEdge.inner v 0 ∈ D.ends}
  have hV : Finite V := Finite.of_injective
    (fun v : V => (⟨.inner v 0, v.2⟩ : {e // e ∈ D.ends})) fun v w h =>
      Subtype.ext (JacobiDiagram.HalfEdge.inner.inj (Subtype.ext_iff.1 h)).1
  let ι : V → ℕ := Subtype.val
  have hmem (e) : e ∈ D.ends ↔ ∃ h, place ι h = e := by
    constructor
    · obtain ⟨v, i, rfl⟩ := exists_eq_inner e
      exact fun h => ⟨Sum.inl (⟨v, D.inner_mem v i 0 h⟩, i), rfl⟩
    · rintro ⟨⟨v, i⟩ | l, rfl⟩
      · exact D.inner_mem v 0 i v.2
      · exact l.elim
  let E : HalfEdge V Empty ≃ {e // e ∈ D.ends} :=
    Equiv.ofBijective (fun h => ⟨place ι h, (hmem _).2 ⟨h, rfl⟩⟩)
      ⟨fun h h' e => place_injective Subtype.val_injective (Subtype.ext_iff.1 e),
        fun ⟨e, he⟩ => ((hmem e).1 he).imp fun _ h => Subtype.ext h⟩
  have hpair (e) (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
    by_contra h
    have h₁ := (D.pair_eq_self _).2 h
    rw [D.pair_pair] at h₁
    exact (D.pair_eq_self e).1 h₁.symm he
  let P : Equiv.Perm {e // e ∈ D.ends} := Function.Involutive.toPerm
    (fun e => ⟨D.pair e, hpair _ e.2⟩) fun e => Subtype.ext (D.pair_pair _)
  have hP (e) : P (P e) = e := Subtype.ext (D.pair_pair _)
  let G : Diagram V Empty :=
    { pair := (E.trans P).trans E.symm
      pair_pair := fun x => by simp [hP]
      pair_ne := fun x h => by
        have h₁ := congrArg E h
        rw [Equiv.trans_apply, Equiv.apply_symm_apply] at h₁
        exact (D.pair_eq_self _).1 (Subtype.ext_iff.1 h₁) (E x).2 }
  refine ⟨V, Fintype.ofFinite V, inferInstance, G, ι, Subtype.val_injective, hmem, fun h => ?_⟩
  exact (Subtype.ext_iff.1 (E.apply_symm_apply (P (E h)))).symm

omit [Fintype V] [DecidableEq V] in
/-- The labels of a diagram have expansions. -/
theorem IsGraphOf.exists_series (hG : IsGraphOf D.1 G ι) (hS : ∀ f ∈ S, ∃ s, IsLabelSeries f s) :
    ∃ s : HalfEdge V Empty → PowerSeries ℚ, ∀ h, IsLabelSeries (D.label (place ι h)) (s h) :=
  ⟨fun h => (hS _ (D.label_mem _ ((hG.mem_iff _).2 ⟨h, rfl⟩))).choose,
    fun h => (hS _ (D.label_mem _ ((hG.mem_iff _).2 ⟨h, rfl⟩))).choose_spec⟩

variable (hS : ∀ f ∈ S, ∃ s, IsLabelSeries f s)
include hS

/-- Every labelled diagram is drawn by a marked graph. -/
theorem exists_draws (D : RatLabeledJacobiDiagram ℚ S) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Diagram V Empty) (ι : V → ℕ)
      (f : HalfEdge V Empty → PowerSeries ℚ), Draws D G ι f := by
  classical
  obtain ⟨V, h₁, h₂, G, ι, hG⟩ := exists_isGraphOf D.1
  obtain ⟨c, hc, -⟩ := exists_oneHalf G (P := fun _ => True) fun _ => Or.inl trivial
  obtain ⟨s, hs⟩ := hG.exists_series hS
  exact ⟨V, h₁, h₂, G, ι, _, hG.draws hs hc⟩

/-- Every labelled diagram has an expansion. -/
theorem exists_isExpansion (D : RatLabeledJacobiDiagram ℚ S) : ∃ M, IsExpansion D M := by
  obtain ⟨V, _, _, G, ι, f, h⟩ := exists_draws hS D
  exact h.exists_isExpansion

/-- The series of open diagrams of a labelled diagram. -/
def hairSeries (D : RatLabeledJacobiDiagram ℚ S) : FullOpenSpace.Completed ℚ :=
  fullExpand (exists_isExpansion hS D).choose

omit [Fintype V] [DecidableEq V] in
/-- The series is that of every expansion. -/
theorem hairSeries_eq_fullExpand {M : MarkedOpenDiagram ℚ} (hM : IsExpansion D M) :
    hairSeries hS D = fullExpand M := by
  obtain ⟨V, _, _, G, ι, f, h⟩ := exists_draws hS D
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  rw [h.coeff_fullExpand hM]
  exact h.coeff_fullExpand (exists_isExpansion hS D).choose_spec d

/-- The terms of the series are the values of a marked graph that draws the diagram. -/
theorem coeff_hairSeries {f : HalfEdge V Empty → PowerSeries ℚ} (hD : Draws D G ι f) (d : ℕ) :
    PowerSeries.coeff d (hairSeries hS D).1 =
      degreeTerm (Fintype.card V) (beadValue ℚ G f) d :=
  hD.coeff_fullExpand (exists_isExpansion hS D).choose_spec d

end Existence

section Relations

variable (hS : ∀ f ∈ S, ∃ s, IsLabelSeries f s) {D D' : RatLabeledJacobiDiagram ℚ S}

/-- Renaming the vertices, with the cyclic orders kept, does not change the series. -/
theorem hairSeries_iso {σ : Equiv.Perm (JacobiDiagram.HalfEdge (.twist 0) Empty)}
    (h : RatLabeledJacobiDiagram.IsRelabel σ D D')
    (hσ : ∀ v, ∃ w r, ∀ k, σ (.inner v k) = .inner w (k + r)) :
    hairSeries hS D = hairSeries hS D' := by
  obtain ⟨V, _, _, G, ι, f, hD⟩ := exists_draws hS D
  choose w r hw using hσ
  have hD' := hD.relabel h (ι' := fun v => w (ι v)) (fun u v huv => hD.injective ?_)
    (slotsPerm Empty fun v => Equiv.addRight (r (ι v))) (by
      rintro (⟨v, i⟩ | l)
      · exact hw _ _
      · exact l.elim)
  · refine Subtype.ext (PowerSeries.ext fun d => ?_)
    rw [coeff_hairSeries hS hD, coeff_hairSeries hS hD']
    refine congrArg (fun x => degreeTerm (Fintype.card V) x d) (funext fun j => ?_)
    rw [beadValue_conj_slotsPerm, Finset.prod_eq_one fun v _ =>
      (by decide : ∀ k : Fin 3, Equiv.Perm.sign (Equiv.addRight k) = 1) _, Units.val_one, one_smul]
  · have h₁ := hw (ι u) (r (ι v))
    have h₂ := hw (ι v) (r (ι u))
    rw [add_comm, show w (ι u) = w (ι v) from huv, ← h₂] at h₁
    exact (JacobiDiagram.HalfEdge.inner.inj (σ.injective h₁)).1

omit hS in
/-- The vertex of the graph that stands for a vertex of the diagram. -/
theorem IsGraphOf.exists_vertex {V : Type} {D : JacobiDiagram (.twist 0) Empty}
    {G : Diagram V Empty} {ι : V → ℕ} (hG : IsGraphOf D G ι) {v : ℕ} {i : Fin 3}
    (hv : .inner v i ∈ D.ends) : ∃ u, ι u = v := by
  obtain ⟨⟨u, j⟩ | l, h⟩ := (hG.mem_iff _).1 hv
  · exact ⟨u, (JacobiDiagram.HalfEdge.inner.inj h).1⟩
  · exact l.elim

open Classical in
/-- **Antisymmetry.** -/
theorem hairSeries_as {v : ℕ} (hv : .inner v 0 ∈ D.1.ends)
    (h : RatLabeledJacobiDiagram.IsRelabel (Equiv.swap (.inner v 1) (.inner v 2)) D D') :
    hairSeries hS D + hairSeries hS D' = 0 := by
  obtain ⟨V, _, _, G, ι, f, hD⟩ := exists_draws hS D
  obtain ⟨u, rfl⟩ := hD.exists_vertex hv
  have hD' := hD.relabel h hD.injective
    (slotsPerm Empty fun w => if w = u then Equiv.swap 1 2 else 1) fun x => by
      have hx := (place_injective hD.injective).swap_apply (Sum.inl (u, 1)) (Sum.inl (u, 2)) x
      rw [← slotPerm_swap] at hx
      exact hx
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  refine Eq.trans (b := PowerSeries.coeff d (hairSeries hS D).1 +
    PowerSeries.coeff d (hairSeries hS D').1) (map_add _ _ _) ?_
  rw [coeff_hairSeries hS hD, coeff_hairSeries hS hD', degreeTerm, degreeTerm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hs : ∏ w, Equiv.Perm.sign (if w = u then Equiv.swap (1 : Fin 3) 2 else 1) = -1 := by
    rw [Finset.prod_eq_single u (fun w _ hw => by rw [if_neg hw, Equiv.Perm.sign_one])
      (fun h => absurd (Finset.mem_univ u) h), if_pos rfl, Equiv.Perm.sign_swap (by decide)]
  rw [beadValue_conj_slotsPerm, hs]
  split_ifs <;> simp

open Classical in
/-- **The relation IHX** at an edge with the label `1`. -/
theorem hairSeries_ihx {D₁ D₂ D₃ : RatLabeledJacobiDiagram ℚ S} {u w : ℕ} (huw : u ≠ w)
    (hp : D₁.1.pair (.inner u 0) = .inner w 0) (hl : D₁.label (.inner u 0) = 1)
    (h₁ : RatLabeledJacobiDiagram.IsRelabel (Equiv.swap (.inner u 1) (.inner u 2) *
      Equiv.swap (.inner u 2) (.inner w 1)) D₁ D₂)
    (h₂ : RatLabeledJacobiDiagram.IsRelabel (Equiv.swap (.inner u 1) (.inner u 2) *
      Equiv.swap (.inner u 2) (.inner w 1)) D₂ D₃) :
    hairSeries hS D₁ + hairSeries hS D₂ + hairSeries hS D₃ = 0 := by
  obtain ⟨V, _, _, G, ι, hG⟩ := exists_isGraphOf D₁.1
  obtain ⟨s, hs⟩ := hG.exists_series hS
  obtain ⟨c, hc, -⟩ := exists_oneHalf G (P := fun _ => True) fun _ => Or.inl trivial
  have hD := hG.draws hs hc
  have hu : .inner u 0 ∈ D₁.1.ends := by
    by_contra h
    rw [(D₁.1.pair_eq_self _).2 h] at hp
    exact huw (JacobiDiagram.HalfEdge.inner.inj hp).1
  have hw : .inner w 0 ∈ D₁.1.ends := by
    by_contra h
    have h' := (D₁.1.pair_eq_self _).2 h
    rw [← hp, D₁.1.pair_pair, hp] at h'
    exact huw (JacobiDiagram.HalfEdge.inner.inj h').1
  obtain ⟨u, rfl⟩ := hG.exists_vertex hu
  obtain ⟨w, rfl⟩ := hG.exists_vertex hw
  have hπ (x : HalfEdge V Empty) : (Equiv.swap (.inner (ι u) 1) (.inner (ι u) 2) *
      Equiv.swap (.inner (ι u) 2) (.inner (ι w) 1) :
        Equiv.Perm (JacobiDiagram.HalfEdge (.twist 0) Empty)) (place ι x) =
      place ι (cyclePerm u w x) := by
    have hx := (place_injective hG.injective).swap_apply (Sum.inl (u, 2)) (Sum.inl (w, 1)) x
    exact (congrArg _ hx).trans
      ((place_injective hG.injective).swap_apply (Sum.inl (u, 1)) (Sum.inl (u, 2)) _)
  have hD₂ := hD.relabel h₁ hG.injective (cyclePerm u w) hπ
  have hD₃ := hD₂.relabel h₂ hG.injective (cyclePerm u w) hπ
  rw [← Diagram.conj_mul] at hD₃
  have hpair : G.pair (Sum.inl (u, 0)) = Sum.inl (w, 0) :=
    place_injective hG.injective ((hG.pair _).symm.trans hp)
  have hsu : s (Sum.inl (u, 0)) = 1 := (hs _).eq (hl ▸ isLabelSeries_one)
  have hsw : s (Sum.inl (w, 0)) = 1 := by
    refine (hs _).eq ?_
    have h := D₁.label_pair _ hu
    rw [hp, hl] at h
    have h' := isLabelSeries_one.invert
    rwa [← h, map_one] at h'
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  refine Eq.trans (b := PowerSeries.coeff d (hairSeries hS D₁).1 +
    PowerSeries.coeff d (hairSeries hS D₂).1 + PowerSeries.coeff d (hairSeries hS D₃).1)
      ((map_add _ _ _).trans (congrArg (· + _) (map_add _ _ _))) ?_
  rw [coeff_hairSeries hS hD, coeff_hairSeries hS hD₂, coeff_hairSeries hS hD₃, degreeTerm,
    degreeTerm, degreeTerm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have key := beadValue_ihx G (fun h => huw (congrArg ι h)) hpair
    (f := fun h => if c h then s h else 1) (by simp [hsu]) (by simp [hsw]) j
  split_ifs
  · exact key
  · simp

section Labels

omit hS
variable {V : Type} [Fintype V] [DecidableEq V] {G : Diagram V Empty} {ι : V → ℕ}

/-- Diagrams that agree off an edge are drawn by marks that agree off a half of this edge. -/
theorem IsGraphOf.exists_marks {D : RatLabeledJacobiDiagram ℚ S} (hG : IsGraphOf D.1 G ι)
    (hS : ∀ f ∈ S, ∃ s, IsLabelSeries f s) (x : HalfEdge V Empty) :
    ∃ f : HalfEdge V Empty → PowerSeries ℚ, ∀ (D' : RatLabeledJacobiDiagram ℚ S)
      (r : PowerSeries ℚ), RatLabeledJacobiDiagram.AgreeOff (place ι x) D' D →
        IsLabelSeries (D'.label (place ι x)) r → Draws D' G ι (Function.update f x r) := by
  classical
  obtain ⟨s, hs⟩ := hG.exists_series hS
  obtain ⟨c, hc, hcx⟩ := exists_oneHalf G (P := fun h => h ≠ G.pair x) fun h =>
    or_iff_not_imp_left.2 fun h' => by
      rw [not_not.1 h', pair_pair]
      exact (G.pair_ne x).symm
  have hp : ¬ c (G.pair x) := fun h => hcx _ h rfl
  have hx : c x := by_contra fun h => hp ((hc x).2 h)
  refine ⟨fun h => if c h then s h else 1, fun D' r h hr => ?_⟩
  have hG' : IsGraphOf D'.1 G ι := h.1 ▸ hG
  let s' : HalfEdge V Empty → PowerSeries ℚ := fun y =>
    if y = x then r else if y = G.pair x then PowerSeries.rescale (-1) r else s y
  convert hG'.draws (s := s') (fun y => ?_) hc using 1
  · funext y
    by_cases h₁ : y = x
    · subst h₁
      simp [s', hx]
    · rw [Function.update_of_ne h₁]
      by_cases h₂ : y = G.pair x
      · rw [h₂, if_neg hp, if_neg hp]
      · simp [s', h₁, h₂]
  · simp only [s']
    split_ifs with h₁ h₂
    · rwa [h₁]
    · have h₃ := D'.label_pair (place ι x) ((hG'.mem_iff _).2 ⟨x, rfl⟩)
      rw [h₂, ← hG'.pair, h₃]
      exact hr.invert
    · rw [← h.2.2 _ ((hG'.mem_iff _).2 ⟨y, rfl⟩) ((place_injective hG.injective).ne h₁)
        (by rw [hG'.pair]; exact (place_injective hG.injective).ne h₂)]
      exact hs y

end Labels

/-- The series is additive in each label. -/
theorem hairSeries_add {D'' : RatLabeledJacobiDiagram ℚ S}
    {h : JacobiDiagram.HalfEdge (.twist 0) Empty}
    (h₁ : RatLabeledJacobiDiagram.AgreeOff h D D'') (h₂ : RatLabeledJacobiDiagram.AgreeOff h D' D'')
    (h₃ : D''.label h = D.label h + D'.label h) :
    hairSeries hS D'' = hairSeries hS D + hairSeries hS D' := by
  obtain ⟨V, _, _, G, ι, hG⟩ := exists_isGraphOf D''.1
  obtain ⟨x, rfl⟩ := (hG.mem_iff h).1 (h₁.1 ▸ h₁.2.1)
  obtain ⟨f, hf⟩ := hG.exists_marks hS x
  obtain ⟨r, hr⟩ := hS _ (D.label_mem _ h₁.2.1)
  obtain ⟨r', hr'⟩ := hS _ (D'.label_mem _ h₂.2.1)
  have hD := hf D r h₁ hr
  have hD' := hf D' r' h₂ hr'
  have hD'' := hf D'' (r + r') ⟨rfl, h₁.1 ▸ h₁.2.1, fun _ _ _ _ => rfl⟩ (h₃ ▸ hr.add hr')
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  refine Eq.trans ?_ (map_add (PowerSeries.coeff d) (hairSeries hS D).1 (hairSeries hS D').1).symm
  rw [coeff_hairSeries hS hD, coeff_hairSeries hS hD', coeff_hairSeries hS hD'', degreeTerm,
    degreeTerm, degreeTerm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [beadValue_update_add]
  split_ifs
  · rfl
  · rw [add_zero]

/-- A scalar in one label multiplies the series. -/
theorem hairSeries_smul {h : JacobiDiagram.HalfEdge (.twist 0) Empty} {r : ℚ}
    (h₁ : RatLabeledJacobiDiagram.AgreeOff h D D')
    (h₂ : D'.label h = (r : RatFunc ℚ) * D.label h) :
    hairSeries hS D' = r • hairSeries hS D := by
  obtain ⟨V, _, _, G, ι, hG⟩ := exists_isGraphOf D'.1
  obtain ⟨x, rfl⟩ := (hG.mem_iff h).1 (h₁.1 ▸ h₁.2.1)
  obtain ⟨f, hf⟩ := hG.exists_marks hS x
  obtain ⟨s, hs⟩ := hS _ (D.label_mem _ h₁.2.1)
  have hD := hf D s h₁ hs
  have hD' := hf D' (r • s) ⟨rfl, h₁.1 ▸ h₁.2.1, fun _ _ _ _ => rfl⟩ (by
    rw [h₂, PowerSeries.smul_eq_C_mul]
    exact (isLabelSeries_ratCast r).mul hs)
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  change _ = r • PowerSeries.coeff d (hairSeries hS D).1
  rw [coeff_hairSeries hS hD, coeff_hairSeries hS hD', degreeTerm, degreeTerm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [beadValue_update_smul]
  split_ifs
  · rfl
  · rw [smul_zero]

open Classical in
/-- **A label that is pushed across a vertex** does not change the series. -/
theorem hairSeries_push {v : ℕ} (hv : .inner v 0 ∈ D.1.ends) (h₁ : D.1 = D'.1)
    (h₂ : ∀ e ∈ D.1.ends, D'.label e = RatFunc.X ^ ((if ∃ k, e = .inner v k then 1 else 0) -
      (if ∃ k, D.1.pair e = .inner v k then 1 else 0) : ℤ) * D.label e) :
    hairSeries hS D = hairSeries hS D' := by
  obtain ⟨V, _, _, G, ι, f, hD⟩ := exists_draws hS D
  obtain ⟨u, rfl⟩ := hD.exists_vertex hv
  let g : HalfEdge V Empty → PowerSeries ℚ := fun h =>
    if h ∈ Finset.univ.image fun j => Sum.inl (u, j) then PowerSeries.exp ℚ * f h else f h
  have hat (h : HalfEdge V Empty) : (∃ k, place ι h = .inner (ι u) k) ↔
      h ∈ Finset.univ.image fun j => Sum.inl (u, j) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, place_injective hD.injective hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk ▸ rfl⟩⟩
  have hD' : Draws D' G ι g := by
    refine ⟨h₁ ▸ hD.toIsGraphOf, fun h => ?_⟩
    rw [h₂ _ ((hD.mem_iff _).2 ⟨h, rfl⟩), hD.pair]
    have hl := hD.label h
    simp only [hat, g]
    split_ifs
    · have he : PowerSeries.exp ℚ * PowerSeries.rescale (-1) (PowerSeries.exp ℚ) = 1 :=
        PowerSeries.exp_mul_exp_neg_eq_one
      rw [sub_self, zpow_zero, one_mul, map_mul, mul_mul_mul_comm, he, one_mul]
      exact hl
    · rw [sub_zero, zpow_one, mul_assoc]
      exact isLabelSeries_X.mul hl
    · rw [zero_sub, zpow_neg_one, map_mul, mul_left_comm]
      exact isLabelSeries_X_inv.mul hl
    · rw [sub_zero, zpow_zero, one_mul]
      exact hl
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  rw [coeff_hairSeries hS hD, coeff_hairSeries hS hD']
  exact congrArg (fun x => degreeTerm (Fintype.card V) x d)
    (funext fun j => (beadValue_mul_exp G u f j).symm)

end Relations

/-- The linear map that sends a labelled diagram to its series respects the relations. -/
theorem linearCombination_hairSeries_eq_zero (hS : ∀ f ∈ S, ∃ s, IsLabelSeries f s)
    {r : RatLabeledJacobiDiagram ℚ S →₀ ℚ} (hr : RatLabeledJacobiDiagram.Relator r) :
    Finsupp.linearCombination ℚ (hairSeries hS) r = 0 := by
  cases hr with
  | iso h hσ => simp [hairSeries_iso hS h hσ]
  | as hv h => simpa using hairSeries_as hS hv h
  | ihx huw hp hl h₁ h₂ => simpa using hairSeries_ihx hS huw hp hl h₁ h₂
  | add h₁ h₂ h₃ => simp [hairSeries_add hS h₁ h₂ h₃]
  | smul r h₁ h₂ => simp [hairSeries_smul hS h₁ (h₂.trans (congrArg (· * _) (eq_ratCast _ r)))]
  | push hv h₁ h₂ => simp [hairSeries_push hS hv h₁ h₂]

variable {A : RatFunc ℚ}

/-- **The hair map exists**, for every `A` without a zero at `t = 1`. -/
theorem exists_linearMap (hA : A.num.eval 1 ≠ 0) :
    ∃ F : LabeledJacobiSpace ℚ (RatFunc.laurentAdjoinInv A) →ₗ[ℚ] FullOpenSpace.Completed ℚ,
      ∀ {D : RatLabeledJacobiDiagram ℚ (RatFunc.laurentAdjoinInv A)} {M : MarkedOpenDiagram ℚ},
        IsExpansion D M → F (Submodule.Quotient.mk (.single D 1)) = fullExpand M := by
  have hS : ∀ f ∈ RatFunc.laurentAdjoinInv A, ∃ s, IsLabelSeries f s :=
    fun f hf => exists_isLabelSeries hA hf
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination ℚ (hairSeries hS))
    (Submodule.span_le.2 fun r hr => linearCombination_hairSeries_eq_zero hS hr),
    fun {D M} hM => ?_⟩
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul,
    hairSeries_eq_fullExpand hS hM]

/-- **The hair map is unique**: every labelled diagram has an expansion. -/
theorem linearMap_ext (hA : A.num.eval 1 ≠ 0)
    {F F' : LabeledJacobiSpace ℚ (RatFunc.laurentAdjoinInv A) →ₗ[ℚ] FullOpenSpace.Completed ℚ}
    (h : ∀ {D : RatLabeledJacobiDiagram ℚ (RatFunc.laurentAdjoinInv A)} {M : MarkedOpenDiagram ℚ},
      IsExpansion D M → F (Submodule.Quotient.mk (.single D 1)) =
        F' (Submodule.Quotient.mk (.single D 1))) : F = F' := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun D r => ?_)
  obtain ⟨M, hM⟩ := exists_isExpansion (fun f hf => exists_isLabelSeries hA hf) D
  have key (F : LabeledJacobiSpace ℚ (RatFunc.laurentAdjoinInv A) →ₗ[ℚ]
      FullOpenSpace.Completed ℚ) : F (Submodule.Quotient.mk (.single D r)) =
      r • F (Submodule.Quotient.mk (.single D 1)) := by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact (key F).trans ((congrArg (r • ·) (h hM)).trans (key F').symm)

end ComplementaryLemmas.HairMap
