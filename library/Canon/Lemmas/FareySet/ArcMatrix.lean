/-
Matrices of labelled arcs on a Farey set.
-/
import Canon.Lemmas.FareySet.ArcSystem
import Canon.Lemmas.FareySet.SignedAdjacency

/-!
# The matrix of labelled arcs

Labelled arcs forming a triangulation are the inner edges of a triangulation on the Farey set, at
some indices, and their matrix is the signed count of the sides under it, read at these indices.
It depends on the labelled arcs only, does not see the exchange of a loop with the arc it
encloses, and a flip mutates it.  So tagged flips mutate the matrices of associated arcs.

* `FareySet.IdealTriangulation.ArcsAt`, `FareySet.IsArcMatrix`.
* `FareySet.IdealTriangulation.exists_isArcMatrix`, `isArcMatrix_unique`, `isArcMatrix_pair`,
  `isArcMatrix_flip`, `isArcMatrix_taggedFlip`.
-/

open Set

namespace FareySet

variable {C G : Type*} [CircularOrder C] [Group G] [MulAction G C]
  {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {κ : Type*}

namespace IdealTriangulation

/-- The labelled arcs `X` are the inner edges of `U`, the arc `X i` at the index `e i`. -/
def ArcsAt (U : IdealTriangulation G p cusp ι) (X : κ → ArcOrbit C G) (e : κ ↪ ι) : Prop :=
  (∀ i s, Quotient.mk _ s = (X i).1 → U.label s = some (e i)) ∧
    ∀ j, U.IsInnerEdge j → ∃ i, e i = j

end IdealTriangulation

variable [DecidableEq ι]

variable (p cusp ι) in
/-- The matrix `B` is the signed count under a triangulation with the labelled arcs `X`. -/
def IsArcMatrix (X : κ → ArcOrbit C G) (B : Matrix κ κ ℤ) : Prop :=
  ∃ (U : IdealTriangulation G p cusp ι) (n : ℕ) (side : Fin n → Fin 3 → ι) (e : κ ↪ ι),
    IdealTriangulation.LiesOver G U.label side ∧ U.ArcsAt X e ∧
      B = (Surface.signedCount side).submatrix e e

namespace IdealTriangulation

variable [IsFareyAction G C] (T : IdealTriangulation G p cusp ι) (hι : T.HasEnoughEdges)

omit [DecidableEq ι] in
include T in
/-- Labelled arcs that form a triangulation are the inner edges of one, at some indices. -/
theorem exists_arcsAt {X : κ → ArcOrbit C G} (hinj : Function.Injective X)
    (hX : (T.arcSystem hι).IsTriangulation (range X)) :
    ∃ (U : IdealTriangulation G p cusp ι) (e : κ ↪ ι), U.ArcsAt X e := by
  obtain ⟨U, -, hU⟩ := T.exists_arcs_eq hι hX
  have hmem : ∀ i, ∃ s, Quotient.mk _ s = (X i).1 ∧ U.IsEdge s := fun i => by
    have : X i ∈ U.arcs := hU ▸ mem_range_self i
    exact this
  choose s hs he using hmem
  choose e hk using fun i => U.isEdge_iff_exists.1 (he i)
  refine ⟨U, ⟨e, fun i j h => hinj (Subtype.ext ?_)⟩, fun i t ht => ?_, fun j hj => ?_⟩
  · rw [← hs i, ← hs j]
    exact Quotient.sound (U.exists_smul_eq _ _ _ (hk i) (h ▸ hk j))
  · obtain ⟨g, rfl⟩ := Quotient.exact ((hs i).trans ht.symm)
    rw [U.label_smul, hk]
    rfl
  · obtain ⟨t, ht⟩ := U.exists_label_eq j
    obtain ⟨i, hi⟩ : ArcOrbit.mk t ((U.isInnerPair_iff ht).2 hj)
        (U.isSimplePair_of_isEdge (U.isEdge_of_label_eq_some ht)) ∈ range X :=
      hU ▸ U.mk_mem_arcs_iff.2 (U.isEdge_of_label_eq_some ht)
    obtain ⟨g, hg⟩ := Quotient.exact ((hs i).trans (congrArg Subtype.val hi))
    refine ⟨i, Option.some_injective _ ?_⟩
    rw [← ht, ← hg, U.label_smul, hk]
    rfl

include T in
/-- Labelled arcs that form a triangulation have a matrix. -/
theorem exists_isArcMatrix {X : κ → ArcOrbit C G} (hinj : Function.Injective X)
    (hX : (T.arcSystem hι).IsTriangulation (range X)) : ∃ B, IsArcMatrix ι p cusp X B := by
  obtain ⟨U, e, he⟩ := T.exists_arcsAt hι hinj hX
  obtain ⟨n, T₀, hT₀⟩ := U.exists_liesOver
  exact ⟨_, U, n, T₀.side, e, hT₀, he, rfl⟩

omit T hι

omit [DecidableEq ι] [IsFareyAction G C] in
/-- Triangulations with the same labelled arcs have the same edges. -/
theorem ArcsAt.isEdge_of {U U' : IdealTriangulation G p cusp ι} {X : κ → ArcOrbit C G}
    {e e' : κ ↪ ι} (h : U.ArcsAt X e) (h' : U'.ArcsAt X e') {s : Sym2 C} (hs : U.IsEdge s) :
    U'.IsEdge s := by
  obtain ⟨j, hj⟩ := U.isEdge_iff_exists.1 hs
  by_cases hi : IsInnerPair s
  · obtain ⟨i, rfl⟩ := h.2 j ((U.isInnerPair_iff hj).1 hi)
    obtain ⟨t, hti, hts, hX⟩ := (X i).exists_mk
    have ht := h.1 i t (by rw [← hX]; rfl)
    obtain ⟨g, rfl⟩ := U.exists_smul_eq _ _ _ ht hj
    exact (U'.isEdge_map_smul_iff g).2 (U'.isEdge_of_label_eq_some (h'.1 i t (by rw [← hX]; rfl)))
  · by_contra hn
    obtain ⟨t, -, hc⟩ := U'.exists_crosses s (U.isSimplePair_of_isEdge hs).1
      (U'.label_eq_none_of_not_isEdge hn)
    exact not_crosses_of_not_isInnerPair hi t hc

omit [IsFareyAction G C] in
/-- The matrix of labelled arcs is unique. -/
theorem isArcMatrix_unique {X : κ → ArcOrbit C G} {B B' : Matrix κ κ ℤ}
    (h : IsArcMatrix ι p cusp X B) (h' : IsArcMatrix ι p cusp X B') : B = B' := by
  obtain ⟨U, n, side, e, hl, ha, rfl⟩ := h
  obtain ⟨U', n', side', e', hl', ha', rfl⟩ := h'
  obtain ⟨α, hα⟩ := exists_reindex_of_isEdge_iff (T := U) (T' := U')
    fun s => ⟨ha.isEdge_of ha', ha'.isEdge_of ha⟩
  have hlab : ∀ s l, U.label s = some l ↔ U'.label s = some (α l) := fun s l => by
    rw [hα, label_reindex_eq_some_iff]
  have hside : LiesOver G U.label fun f k => α.symm (side' f k) := by
    obtain ⟨π, h1, h2, h3, h4⟩ := hl'
    have hcor : ∀ v x y, IsCorner U.label v x y ↔ IsCorner U'.label v x y := fun v x y => by
      have : ∀ s, (U.label s).isSome ↔ (U'.label s).isSome := fun s =>
        ⟨ha.isEdge_of ha', ha'.isEdge_of ha⟩
      simp only [IsCorner, this]
    refine ⟨π, fun v x y hc => ?_, fun v x y hc => h2 v x y ((hcor v x y).1 hc), fun c => ?_,
      fun v x y v' x' y' hc hc' => h4 v x y v' x' y' ((hcor _ _ _).1 hc) ((hcor _ _ _).1 hc')⟩
    · rw [hlab, Equiv.apply_symm_apply]
      exact h1 v x y ((hcor v x y).1 hc)
    · obtain ⟨v, x, y, hc, hπ⟩ := h3 c
      exact ⟨v, x, y, (hcor v x y).2 hc, hπ⟩
  have hcount := hl.signedCount_eq hside
  have he : ∀ i, e' i = α (e i) := fun i => by
    obtain ⟨t, hti, hts, hX⟩ := (X i).exists_mk
    have h1 := (hlab t (e i)).1 (ha.1 i t (by rw [← hX]; rfl))
    rw [ha'.1 i t (by rw [← hX]; rfl)] at h1
    exact Option.some_injective _ h1
  ext i j
  simp only [Matrix.submatrix_apply, he]
  rw [← hcount, ← Surface.signedCount_comp (side := side') α.symm]
  simp

omit [IsFareyAction G C] in
/-- Relabelling the arcs relabels the matrix. -/
theorem isArcMatrix_relabel {X : κ → ArcOrbit C G} {B : Matrix κ κ ℤ}
    (h : IsArcMatrix ι p cusp X B) (e : Equiv.Perm κ) :
    IsArcMatrix ι p cusp (X ∘ e) (B.submatrix e e) := by
  obtain ⟨U, n, side, f, hl, ha, rfl⟩ := h
  refine ⟨U, n, side, e.toEmbedding.trans f, hl, ⟨fun i s hs => ha.1 _ s hs, fun j hj => ?_⟩, rfl⟩
  obtain ⟨i, rfl⟩ := ha.2 j hj
  exact ⟨e.symm i, by simp⟩

omit [IsFareyAction G C] in
/-- A loop and the arc it encloses have equal rows and columns. -/
theorem isArcMatrix_pair {X : κ → ArcOrbit C G} {B : Matrix κ κ ℤ}
    (h : IsArcMatrix ι p cusp X B) {i j : κ} {q : CuspOrbit C G}
    (hij : IsLoopAround (X i) (X j) q) (x : κ) : B i x = B j x ∧ B x i = B x j := by
  obtain ⟨U, n, side, e, hl, ha, rfl⟩ := h
  obtain ⟨b, u, g, -, hg, horb, hj, hi⟩ := hij
  have hbu := ha.1 j _ hj.symm
  have hug := ha.1 i _ hi.symm
  have hgb : U.label s(g • u, b) = some (e j) := by
    rw [Sym2.eq_swap]
    conv_lhs => rw [← hg.smul_eq, U.label_smul_mk]
    exact hbu
  have hc : IsCorner U.label b u (g • u) :=
    ⟨hg.sbtw, U.isEdge_of_label_eq_some hbu, U.isEdge_of_label_eq_some hug,
      U.isEdge_of_label_eq_some hgb⟩
  obtain ⟨m, T₀, hT₀⟩ := U.exists_liesOver
  obtain ⟨ε, -, hε⟩ := hl.exists_sideEquiv hT₀
  have h0 : ∀ a b c : Fin n × Fin 3, side a.1 a.2 = side b.1 b.2 → side b.1 b.2 = side c.1 c.2 →
      a = b ∨ b = c ∨ a = c := fun a b c h1 h2 => by
    have := T₀.side_le_two (ε a) (ε b) (ε c) (by rw [hε, hε, h1]) (by rw [hε, hε, h2])
    simpa [ε.injective.eq_iff] using this
  obtain ⟨π, h1, h2, -, -⟩ := hl
  set c := π (b, u, g • u) with hcdef
  have a0 : side c.1 c.2 = e j := Option.some_injective _ ((h1 _ _ _ hc).symm.trans hbu)
  have r1 := h2 _ _ _ hc
  have r2 := h2 _ _ _ (IsCorner.rotate hc)
  have a1 : side c.1 (c.2 + 1) = e i := by
    have := h1 _ _ _ (IsCorner.rotate hc)
    rw [r1, hug] at this
    exact (Option.some_injective _ this).symm
  have a2 : side c.1 (c.2 + 2) = e j := by
    have := h1 _ _ _ (IsCorner.rotate (IsCorner.rotate hc))
    rw [r2, r1, hgb] at this
    have e3 : (2 : Fin 3) = 1 + 1 := by decide
    rw [e3, ← add_assoc]
    exact (Option.some_injective _ this).symm
  have hne : e i ≠ e j := fun he => by
    obtain ⟨k, hk⟩ := U.exists_smul_eq _ _ _ hbu (he ▸ hug)
    rw [Sym2.map_mk] at hk
    rcases Sym2.eq_iff.1 hk with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact horb k e1
    · exact horb (g⁻¹ * k) (by rw [mul_smul, e1, inv_smul_smul])
  have hk2 : ∀ k : Fin 3,
      k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 ∧ k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k := by
    decide
  have hE : ∀ i', i' = i ∨ i' = j → Surface.enclosingEdges side (e i') = {e i} := by
    rintro i' (rfl | rfl)
    · rw [← a1]
      refine Surface.enclosingEdges_of_label_ne h0 ?_ ?_
      · rw [(hk2 c.2).2.2.1, a2, a1]
        exact hne.symm
      · rw [(hk2 c.2).2.2.2, a0, a1]
        exact hne.symm
    · rw [← a2, ← a1]
      have := Surface.enclosingEdges_of_label_eq h0 (f := c.1) (k := c.2 + 2)
        (by rw [(hk2 c.2).1, a0, a2])
      rwa [(hk2 c.2).2.1] at this
  simp [Surface.signedCount, hE i (Or.inl rfl), hE j (Or.inr rfl)]

variable (T : IdealTriangulation G p cusp ι) (hι : T.HasEnoughEdges)

/-- A flip mutates the matrix. -/
theorem isArcMatrix_flip [DecidableEq κ] {X : κ → ArcOrbit C G} (hinj : Function.Injective X)
    (hX : (T.arcSystem hι).IsTriangulation (range X)) {k : κ}
    (hin : ∀ i q, ¬ IsLoopAround (X i) (X k) q) {x' : ArcOrbit C G} (hne : x' ≠ X k)
    (hX' : (T.arcSystem hι).IsTriangulation (range (Function.update X k x')))
    {B B' : Matrix κ κ ℤ} (hB : IsArcMatrix ι p cusp X B)
    (hB' : IsArcMatrix ι p cusp (Function.update X k x') B') :
    B' = Cluster.matrixMutation id B k := by
  obtain ⟨U, n, side, e, hl, ha, rfl⟩ := hB
  have hmem : ∀ i, X i ∈ U.arcs := fun i => by
    obtain ⟨t, hti, hts, hXi⟩ := (X i).exists_mk
    exact ⟨t, by rw [← hXi]; rfl, U.isEdge_of_label_eq_some (ha.1 i t (by rw [← hXi]; rfl))⟩
  have harcs : U.arcs = range X := Subset.antisymm
    (fun a ha' => hX.2 a fun c ⟨i, hi⟩ => by
      by_cases hac : a = c
      · exact hac ▸ ArcOrbit.compatible_self a
      · exact U.maximal_arcs.1 ha' (hi ▸ hmem i) hac)
    (range_subset_iff.2 hmem)
  obtain ⟨s, hsi, hss, hXk⟩ := (X k).exists_mk
  have hsk : U.label s = some (e k) := ha.1 k s (by rw [← hXk]; rfl)
  obtain ⟨U', hf⟩ := T.exists_isFlip_of_not_enclosed U hι (hi := hsi) (hs := hss) hsk
    fun l hl' q => by
      rw [harcs] at hl'
      obtain ⟨i, rfl⟩ := hl'
      rw [hXk]
      exact hin i q
  obtain ⟨s', hs'⟩ := U'.exists_label_eq (e k)
  have hi' : IsInnerPair s' := (U'.isInnerPair_iff hs').2 (isInnerEdge_of_isFlip hf.symm)
  have hss' := U'.isSimplePair_of_isEdge (U'.isEdge_of_label_eq_some hs')
  obtain ⟨hU', hnot⟩ := hf.arcs_eq hsk hs' (hi := hsi) (hss := hss) (hi' := hi') (hss' := hss')
  rw [hXk] at hU'
  have hx' : x' = ArcOrbit.mk s' hi' hss' := by
    refine (T.existsUnique_flip_arcs hι U (hmem k) fun l hl' q => ?_).unique ⟨hne, ?_⟩
      ⟨fun e => hnot (e ▸ hmem k), hU' ▸ T.isTriangulation_arcs hι U'⟩
    · rw [harcs] at hl'
      obtain ⟨i, rfl⟩ := hl'
      exact hin i q
    · rwa [harcs, ← MarkedSurface.ArcSystem.range_update_eq hinj]
  subst hx'
  have ha' : U'.ArcsAt (Function.update X k (ArcOrbit.mk s' hi' hss')) e := by
    refine ⟨fun i t ht => ?_, fun j hj => ha.2 j ((isInnerEdge_iff_of_isFlip hf j).1 hj)⟩
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self] at ht
      obtain ⟨g, rfl⟩ := Quotient.exact ht.symm
      rw [U'.label_smul, hs']
    · rw [Function.update_of_ne hik] at ht
      exact (hf.2 t (e i) (fun h => hik (e.injective h))).1 (ha.1 i t ht)
  obtain ⟨m, T₀, hT₀⟩ := U'.exists_liesOver
  rw [isArcMatrix_unique hB' ⟨U', m, T₀.side, e, hT₀, ha', rfl⟩, hl.signedCount_isFlip hf hT₀]
  ext a b
  simp [Cluster.matrixMutation, e.injective.eq_iff]

/-- **Tagged flips mutate the matrix of the associated arcs.** -/
theorem isArcMatrix_taggedFlip [DecidableEq κ] [Finite κ]
    {X : κ → (T.arcSystem hι).Tagged} (hinj : Function.Injective X)
    (hX : (T.arcSystem hι).IsTaggedTriangulation (range X)) {k : κ}
    {γ : (T.arcSystem hι).Tagged} (hγ : γ ≠ X k)
    (hγT : (T.arcSystem hι).IsTaggedTriangulation (range (Function.update X k γ)))
    {X₀ X₀' : κ → ArcOrbit C G} (hass : (T.arcSystem hι).IsAssociated X X₀)
    (hass' : (T.arcSystem hι).IsAssociated (Function.update X k γ) X₀') {B B' : Matrix κ κ ℤ}
    (hB : IsArcMatrix ι p cusp X₀ B) (hB' : IsArcMatrix ι p cusp X₀' B') :
    B' = Cluster.matrixMutation id B k :=
  (T.hasFlips_arcSystem hι).matrix_taggedFlip (μ := Cluster.matrixMutation id)
    (fun _ hi h => T.exists_isArcMatrix hι hi h)
    (fun _ _ _ _ _ h h' => isArcMatrix_unique h h')
    (fun _ _ e h => isArcMatrix_relabel h e)
    (fun _ _ _ _ _ h hl => isArcMatrix_pair h hl)
    (fun _ _ _ _ _ hi h hin hne _ h' hB hB' => T.isArcMatrix_flip hι hi h hin hne h' hB hB')
    hinj hX hγ hγT hass hass' hB hB'

end IdealTriangulation

end FareySet
