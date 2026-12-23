import Canon.Lemmas.Checks.PrincipalGraph.WalkBoxes
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphVertices

/-!
# The algebras of a subfactor planar algebra as walks on its principal graph

Jones (Theorem 3.1.3, p.69) recovers the algebras from the principal graph: closed walks of length
`2 n` at its distinguished vertex are a basis of `P (+, n)`, and a product of two of them compares
one half of each. This is proved here for the principal graph of the library and every subfactor
planar algebra, of finite or infinite depth. A closed walk is written as the pair of its halves,
both starting at the distinguished vertex (`WalkPair.loop_bijective`).

* `exists_walkBasis`: the basis, its products and its adjoints;
* `finrank_eq_natCard_loop`: the dimension of `P (+, n)` is the number of these closed walks;
* `finsum_adj_mul_vertexDim`: the weights of the vertices are an eigenvector.
-/

noncomputable section

namespace Checks.PrincipalGraph

open ShadedPlanar BipartiteMultigraph PlanarEmbedding PlanarEmbedding.SubfactorCalculus DartWalk
  Module

universe u

/-- Non-zero elements which multiply like matrix units are linearly independent. -/
theorem linearIndependent_of_matrixUnits {A X : Type*} [Ring A] [Algebra ℂ A] {D : Set (X × X)}
    {E : D → A} (hmul : ∀ w w' w'' : D, w.1.2 = w'.1.1 → w''.1 = (w.1.1, w'.1.2) →
      E w * E w' = E w'') (hzero : ∀ w w' : D, w.1.2 ≠ w'.1.1 → E w * E w' = 0)
    (hdiag : ∀ w : D, (w.1.1, w.1.1) ∈ D ∧ (w.1.2, w.1.2) ∈ D) (hne : ∀ w, E w ≠ 0) :
    LinearIndependent ℂ E := by
  refine linearIndependent_iff'.2 fun s g hs w hw => ?_
  let a : D := ⟨_, (hdiag w).1⟩
  let b : D := ⟨_, (hdiag w).2⟩
  have key : E a * (∑ i ∈ s, g i • E i) * E b = g w • E w := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single w]
    · rw [mul_smul_comm, smul_mul_assoc, hmul a w w rfl rfl, hmul w b w rfl rfl]
    · intro i _ hiw
      rw [mul_smul_comm, smul_mul_assoc]
      by_cases h1 : w.1.1 = i.1.1
      · have h2 : i.1.2 ≠ w.1.2 := fun h2 => hiw (Subtype.ext (Prod.ext h1.symm h2))
        rw [hmul a i i h1 (Prod.ext h1.symm rfl), hzero i b h2, smul_zero]
      · rw [hzero a i h1, zero_mul, smul_zero]
    · exact fun h => absurd hw h
  rw [hs, mul_zero, zero_mul] at key
  exact (smul_eq_zero.1 key.symm).resolve_right (hne w)

section Walks

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {K : SubfactorCalculus W} {Vtx : ℕ → Type*} {S : VertexSystem K Vtx}

variable (S) in
/-- The pairs of walks of length `n` from `v` with a common end. -/
def walkPairs (v : Σ n, Vtx n) (n : ℕ) : Set (List S.Dart × List S.Dart) :=
  {w | w.1 ∈ walks S v n ∧ w.2 ∈ walks S v n ∧ endV S.tgt v w.1 = endV S.tgt v w.2}

/-- The pairs of walks from the root give a basis of matrix units. -/
theorem exists_basis_endBox (a : Vtx 0) (n : ℕ) :
    ∃ E : Basis (walkPairs S ⟨0, a⟩ n) ℂ (K.EndBox n),
      (∀ w w' w'' : walkPairs S ⟨0, a⟩ n, w.1.2 = w'.1.1 → w''.1 = (w.1.1, w'.1.2) →
        E w * E w' = E w'') ∧
      (∀ w w' : walkPairs S ⟨0, a⟩ n, w.1.2 ≠ w'.1.1 → E w * E w' = 0) ∧
      ∀ w w' : walkPairs S ⟨0, a⟩ n, w'.1 = w.1.swap → star (E w) = E w' := by
  classical
  set v : Σ n, Vtx n := ⟨0, a⟩ with hv
  have hvn : v.1 + n = n := Nat.zero_add n
  have hmem : ∀ w : walkPairs S v n, walkUnit S v w.1.1 w.1.2 ∈ K.gr false (n + n) := by
    rintro ⟨⟨l, l'⟩, hl, hl', he⟩
    obtain ⟨h1, h2⟩ := mem_walks.1 hl
    obtain ⟨h3, h4⟩ := mem_walks.1 hl'
    have := walkUnit_mem h2 h4 he
    rwa [show l.length = n from h1, show l'.length = n from h3, hvn] at this
  let E : walkPairs S v n → K.EndBox n := fun w => EndBox.of (walkUnit S v w.1.1 w.1.2) (hmem w)
  have hEmul : ∀ w w' : walkPairs S v n, EndBox.val (E w * E w') =
      if w.1.2 = w'.1.1 then walkUnit S v w.1.1 w'.1.2 else 0 := by
    rintro ⟨⟨l, l'⟩, hl, hl', he⟩ ⟨⟨k, k'⟩, hk, hk', he'⟩
    obtain ⟨h1, h2⟩ := mem_walks.1 hl
    obtain ⟨h3, h4⟩ := mem_walks.1 hl'
    obtain ⟨h5, h6⟩ := mem_walks.1 hk
    obtain ⟨h7, h8⟩ := mem_walks.1 hk'
    have := walkUnit_act h2 h4 h6 h8 he he' h1 h3 h5 h7
    rwa [hvn] at this
  have hmul : ∀ w w' w'' : walkPairs S v n, w.1.2 = w'.1.1 → w''.1 = (w.1.1, w'.1.2) →
      E w * E w' = E w'' := fun w w' w'' h h'' => EndBox.ext (by
    rw [hEmul, if_pos h]
    show _ = walkUnit S v w''.1.1 w''.1.2
    rw [h''])
  have hzero : ∀ w w' : walkPairs S v n, w.1.2 ≠ w'.1.1 → E w * E w' = 0 := fun w w' h =>
    EndBox.ext (by rw [hEmul, if_neg h, map_zero])
  have hdiag : ∀ w : walkPairs S v n, (w.1.1, w.1.1) ∈ walkPairs S v n ∧
      (w.1.2, w.1.2) ∈ walkPairs S v n := fun w =>
    ⟨⟨w.2.1, w.2.1, rfl⟩, ⟨w.2.2.1, w.2.2.1, rfl⟩⟩
  have hstar : ∀ w w' : walkPairs S v n, w'.1 = w.1.swap → star (E w) = E w' := by
    rintro w w' h
    refine EndBox.ext ?_
    obtain ⟨h1, h2⟩ := mem_walks.1 w.2.1
    obtain ⟨h3, h4⟩ := mem_walks.1 w.2.2.1
    show K.adj (walkUnit S v w.1.1 w.1.2) = walkUnit S v w'.1.1 w'.1.2
    rw [adj_walkUnit h2 h4 w.2.2.2, h]
    rfl
  have hne : ∀ w, E w ≠ 0 := by
    intro w h0
    let d : walkPairs S v n := ⟨_, (hdiag w).1⟩
    let w' : walkPairs S v n := ⟨w.1.swap, w.2.2.1, w.2.1, w.2.2.2.symm⟩
    have hd : walkUnit S v w.1.1 w.1.1 = 0 := by
      have h1 : E d = 0 := by rw [← hmul w w' d rfl rfl, h0, zero_mul]
      exact (congrArg EndBox.val h1).trans (map_zero _)
    obtain ⟨h1, h2⟩ := mem_walks.1 w.2.1
    have h3 := adj_walkBox_walkBox h2 h2 rfl
    rw [if_pos rfl] at h3
    have h4 : walkBox S v w.1.1 = 0 := by
      have h5 := K.act_assoc (walkBox_mem h2) (adj_walkBox_mem h2) (walkBox_mem h2)
      rw [h3, walkBox_proj h2] at h5
      rw [← h5, show K.act (v.1 + w.1.1.length) (endV S.tgt v w.1.1).1 (walkBox S v w.1.1)
        (K.adj (walkBox S v w.1.1)) = walkUnit S v w.1.1 w.1.1 from rfl, hd, map_zero,
        LinearMap.zero_apply]
    rw [h4, map_zero] at h3
    exact (S.minimal _ _).ne_zero (EndBox.ext (h3.symm.trans (map_zero _).symm))
  refine ⟨Basis.mk (linearIndependent_of_matrixUnits hmul hzero hdiag hne) fun x _ => ?_, ?_⟩
  · have hproj : S.proj v = K.idn false 0 :=
      congrArg EndBox.val (EndBox.eq_one_of_isMinimalProj (S.minimal 0 a))
    have hid : ∀ y ∈ K.gr false (n + n), K.act v.1 v.1 (S.proj v) y = y := fun y hy => by
      rw [hproj]
      exact K.idn_act (n := 0) (r := n + n) (K.mem_of_eq hy (by omega))
    have hx := mem_span_walkUnit (v := v) (n := n) (y := EndBox.val x)
      (by rw [hvn]; exact EndBox.val_mem x) (hid _ (EndBox.val_mem x))
      (hid _ (K.adj_mem (EndBox.val_mem x)))
    have hmap : EndBox.val x ∈ (Submodule.span ℂ (Set.range E)).map EndBox.val := by
      rw [Submodule.map_span, ← Set.range_comp]
      refine Submodule.span_mono ?_ hx
      rintro _ ⟨l, hl, l', hl', he, rfl⟩
      exact ⟨⟨(l, l'), hl, hl', he⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hmap
    rwa [← EndBox.ext hyx]
  · simp only [Basis.mk_apply]
    exact ⟨hmul, hzero, hstar⟩

end Walks

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ)

/-- The pairs of walks of length `n` on the principal graph which start at the distinguished vertex
and have a common end. -/
def WalkPair (n : ℕ) : Set (List (O.principalGraph h).1.Dart × List (O.principalGraph h).1.Dart) :=
  {w | w.1.length = n ∧ w.2.length = n ∧
    ∃ v, IsPath (O.principalGraph h).2 w.1 v ∧ IsPath (O.principalGraph h).2 w.2 v}

/-- Walks of the system of vertices are paths on the principal graph. -/
theorem isPath_map_iff {l : List (graphVertexSystem h).Dart} {v w : O.GraphVertex} :
    IsPath (G := O.depthGraph) v (l.map (toGraphDart h)) w ↔
      IsWalk (graphVertexSystem h).src (graphVertexSystem h).tgt v l ∧
        endV (graphVertexSystem h).tgt v l = w := by
  induction l generalizing v with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons d l ih =>
    cases d <;> exact ⟨fun h1 => ⟨⟨h1.1, (ih.1 h1.2).1⟩, (ih.1 h1.2).2⟩,
      fun h1 => ⟨h1.1.1, ih.2 ⟨h1.1.2, h1.2⟩⟩⟩

/-- **Jones' Theorem 3.1.3.** The algebra `P (+, n)` has a basis of pairs of walks of length `n`
from the distinguished vertex of the principal graph to a common end, that is, of closed walks of
length `2 n`, which multiply like matrix units and whose adjoints are the walks backwards. -/
theorem exists_walkBasis (n : ℕ) :
    ∃ E : Basis (WalkPair h n) ℂ (P (false, n)),
      (∀ w w' w'' : WalkPair h n, w.1.2 = w'.1.1 → w''.1 = (w.1.1, w'.1.2) →
        O.mul (E w) (E w') = E w'') ∧
      (∀ w w' : WalkPair h n, w.1.2 ≠ w'.1.1 → O.mul (E w) (E w') = 0) ∧
      ∀ w w' : WalkPair h n, w'.1 = w.1.swap → O.star (E w) = E w' := by
  obtain ⟨E, hmul, hzero, hstar⟩ :=
    exists_basis_endBox (S := graphVertexSystem h) (O.principalGraph h).2.2 n
  let f := (graphDartEquiv h).listEquivOfEquiv
  let e : walkPairs (graphVertexSystem h) ⟨0, (O.principalGraph h).2.2⟩ n ≃ WalkPair h n :=
    Equiv.subtypeEquiv (f.prodCongr f) fun w => by
      show w.1 ∈ walks _ _ n ∧ w.2 ∈ walks _ _ n ∧ _ ↔ (w.1.map (toGraphDart h)).length = n ∧
        (w.2.map (toGraphDart h)).length = n ∧ ∃ v,
          IsPath (G := O.depthGraph) (O.principalGraph h).2 (w.1.map (toGraphDart h)) v ∧
            IsPath (G := O.depthGraph) (O.principalGraph h).2 (w.2.map (toGraphDart h)) v
      simp only [mem_walks, List.length_map, isPath_map_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
        exact ⟨h1, h3, _, ⟨h2, h5⟩, ⟨h4, rfl⟩⟩
      · rintro ⟨h1, h3, v, ⟨h2, h5⟩, ⟨h4, h6⟩⟩
        exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5.trans h6.symm⟩
  have he : ∀ w, (e w).1 = (f w.1.1, f w.1.2) := fun w => rfl
  refine ⟨(E.map (boxEquiv h n).symm).reindex e, ?_, ?_, ?_⟩
  · refine e.surjective.forall.2 fun w => e.surjective.forall.2 fun w' => e.surjective.forall.2
      fun w'' h1 h2 => (boxEquiv h n).injective ?_
    rw [he, he] at h1
    rw [he, he, he] at h2
    simp only [Basis.reindex_apply, Basis.map_apply, Equiv.symm_apply_apply, boxEquiv_mul,
      LinearEquiv.apply_symm_apply]
    exact hmul w w' w'' (f.injective h1) (Prod.ext (f.injective (Prod.ext_iff.1 h2).1)
      (f.injective (Prod.ext_iff.1 h2).2))
  · refine e.surjective.forall.2 fun w => e.surjective.forall.2 fun w' h1 =>
      (boxEquiv h n).injective ?_
    rw [he, he] at h1
    simp only [Basis.reindex_apply, Basis.map_apply, Equiv.symm_apply_apply, boxEquiv_mul,
      LinearEquiv.apply_symm_apply, map_zero]
    exact hzero w w' fun h2 => h1 (congrArg f h2)
  · refine e.surjective.forall.2 fun w => e.surjective.forall.2 fun w' h1 =>
      (boxEquiv h n).injective ?_
    rw [he, he] at h1
    simp only [Basis.reindex_apply, Basis.map_apply, Equiv.symm_apply_apply, boxEquiv_star,
      LinearEquiv.apply_symm_apply]
    exact hstar w w' (Prod.ext (f.injective (Prod.ext_iff.1 h1).1)
      (f.injective (Prod.ext_iff.1 h1).2))

/-- A path is cut into two at any of its vertices. -/
theorem exists_isPath_of_append {V : Type*} {G : BipartiteMultigraph V} {v w : V}
    {l l' : List G.Dart} (hl : IsPath v (l ++ l') w) : ∃ u, IsPath v l u ∧ IsPath u l' w := by
  induction l generalizing v with
  | nil => exact ⟨v, rfl, hl⟩
  | cons d l ih =>
    obtain ⟨u, h1, h2⟩ := ih hl.2
    exact ⟨u, ⟨hl.1, h1⟩, h2⟩

/-- A pair of walks of length `n` with a common end, as a closed walk of length `2 n`: the first
walk, and then the second one backwards. -/
def WalkPair.loop {n : ℕ} (w : WalkPair h n) :
    {l : (O.principalGraph h).1.Loop (false, n) // l.1.1 = (O.principalGraph h).2} :=
  ⟨⟨⟨(O.principalGraph h).2, w.1.1 ++ w.1.2.reverse.map Dart.rev⟩,
    congrArg Nat.bodd (show (O.principalGraph h).2.1 = 0 from rfl),
    by
      show (w.1.1 ++ w.1.2.reverse.map Dart.rev).length = 2 * n
      simp [w.2.1, w.2.2.1, two_mul],
    by
      obtain ⟨v, h1, h2⟩ := w.2.2.2
      exact h1.append h2.reverse⟩, rfl⟩

/-- The pairs of walks of length `n` with a common end are the closed walks of length `2 n` at the
distinguished vertex. -/
theorem WalkPair.loop_bijective (n : ℕ) :
    Function.Bijective (WalkPair.loop (h := h) (n := n)) := by
  have hrev : Function.Injective (Dart.rev (G := (O.principalGraph h).1)) :=
    Function.LeftInverse.injective Dart.rev_rev
  constructor
  · rintro ⟨⟨l, l'⟩, h1, h2, _⟩ ⟨⟨k, k'⟩, h3, h4, _⟩ e
    have e' : l ++ l'.reverse.map Dart.rev = k ++ k'.reverse.map Dart.rev :=
      congrArg (fun x : {l : (O.principalGraph h).1.Loop (false, n) //
        l.1.1 = (O.principalGraph h).2} => x.1.1.2) e
    obtain ⟨rfl, e2⟩ := List.append_inj e' (h1.trans h3.symm)
    have e3 := List.reverse_injective (hrev.list_map e2)
    exact Subtype.ext (Prod.ext rfl e3)
  · rintro ⟨⟨⟨v, l⟩, hside, hlen, hp⟩, hv⟩
    obtain rfl : v = (O.principalGraph h).2 := hv
    have hlen : l.length = 2 * n := hlen
    have hp : IsPath (O.principalGraph h).2 l (O.principalGraph h).2 := hp
    rw [← List.take_append_drop n l] at hp
    obtain ⟨u, h1, h2⟩ := exists_isPath_of_append hp
    refine ⟨⟨(l.take n, (l.drop n).reverse.map Dart.rev), ?_, ?_, u, h1, h2.reverse⟩, ?_⟩
    · simp [hlen, two_mul]
    · simp [hlen, two_mul]
    · refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
      show l.take n ++ ((l.drop n).reverse.map Dart.rev).reverse.map Dart.rev = l
      rw [← List.map_reverse, List.reverse_reverse, List.map_map,
        show Dart.rev ∘ Dart.rev = _root_.id from funext Dart.rev_rev, List.map_id,
        List.take_append_drop]

/-- The dimension of `P (+, n)` is the number of closed walks of length `2 n` at the distinguished
vertex of the principal graph. -/
theorem finrank_eq_natCard_loop (n : ℕ) : finrank ℂ (P (false, n)) =
    Nat.card {l : (O.principalGraph h).1.Loop (false, n) // l.1.1 = (O.principalGraph h).2} := by
  obtain ⟨E, -⟩ := exists_walkBasis h n
  rw [finrank_eq_nat_card_basis E]
  exact Nat.card_congr (Equiv.ofBijective _ (WalkPair.loop_bijective h n))

/-- **Jones' Theorem 3.1.3, last clause.** The weights of the vertices are an eigenvector of the
adjacency matrix with the loop value as eigenvalue, also when there are infinitely many vertices. -/
theorem finsum_adj_mul_vertexDim (v : O.GraphVertex) :
    ∑ᶠ w, ((O.principalGraph h).1.adj v w : ℝ) * O.vertexDim w = δ * O.vertexDim v := by
  classical
  let S := graphVertexSystem h
  let e := graphDartEquiv h
  have hlam : ∀ w, O.vertexDim w = S.lam w := vertexDim_eq_lam S (graphVertexSystem_rep h)
  have hsrc : ∀ d : S.Dart, (e d).src = S.src d := fun d => by cases d <;> rfl
  have hdst : ∀ d : S.Dart, (e d).dst = S.tgt d := fun d => by cases d <;> rfl
  let D : Finset O.depthGraph.Dart := (darts S v).map e.toEmbedding
  have hD : ∀ d, d ∈ D ↔ d.src = v := e.surjective.forall.2 fun d => by
    rw [Finset.mem_map_equiv, e.symm_apply_apply, hsrc]
    exact mem_darts S
  have hcard : ∀ w, (D.filter fun d => d.dst = w).card = O.depthGraph.adj v w := by
    intro w
    rw [← Fintype.card_fin (O.depthGraph.adj v w), ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun i _ => ⟨v, w, i⟩) (fun i _ => ?_) (fun i _ j _ hij => ?_) ?_
    · exact Finset.mem_filter.2 ⟨(hD _).2 rfl, rfl⟩
    · cases hij
      rfl
    · rintro ⟨v', w', i⟩ hd
      obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hd
      obtain rfl := (hD _).1 h1
      exact ⟨i, Finset.mem_univ i, rfl⟩
  have hsum : ∑ d ∈ D, O.vertexDim d.dst = δ * O.vertexDim v := by
    rw [Finset.sum_map, hlam]
    refine (Finset.sum_congr rfl fun d _ => ?_).trans (sum_darts_lam S v)
    rw [hlam]
    exact congrArg S.lam (hdst d)
  rw [← hsum, finsum_eq_sum_of_support_subset (s := D.image Dart.dst)]
  · rw [Finset.sum_comp O.vertexDim Dart.dst]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hcard, nsmul_eq_mul]
    rfl
  · intro w hw
    have h0 : O.depthGraph.adj v w ≠ 0 := fun h0 => hw (by
      show ((O.depthGraph.adj v w : ℕ) : ℝ) * _ = 0
      rw [h0, Nat.cast_zero, zero_mul])
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨⟨v, w, ⟨0, Nat.pos_of_ne_zero h0⟩⟩, (hD _).2 rfl, rfl⟩)

end Checks.PrincipalGraph

end
