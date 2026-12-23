/-
The edge equations of an octahedral splitting.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.OctahedralData

/-!
# The edges of an octahedral splitting

An edge of the triangulation is either a diagonal, in four tetrahedra with the right angle, or
carries the pairs of strands of four edges of octahedra, two layers at each end of an edge of the
graph, each of them a right angle cut in one or two.  So round every edge the parameters multiply
to one and the angles add up to a full turn.

## Main results

* `SpineCalculus.OctahedralData.prod_edgeParameters`: the products.
* `SpineCalculus.OctahedralData.sum_arg`: the sums of angles.
-/

noncomputable section

open Finset TuraevViro FundamentalShadowLink

namespace SpineCalculus

open GluedTetrahedra

/-- The parameters in a split regular octahedron, starting at the diagonal. -/
def octahedralValue : Fin 3 → ℂ :=
  ![Complex.I, (1 + Complex.I) / 2, 1 + Complex.I]

/-- A parameter with its angle. -/
def edgeWeight (w : ℂ) : ℂ × Multiplicative ℝ :=
  (w, Multiplicative.ofAdd w.arg)

/-- The index of a moved edge, from that of the moved edge `{0, 1}`. -/
theorem parameterIndex_permEdge : ∀ (π : Equiv.Perm (Fin 4)) (q : TetEdge),
    (permEdge π q).parameterIndex = (leadingEdge π).parameterIndex +
      if Equiv.Perm.sign π = 1 then q.parameterIndex else -q.parameterIndex := by
  decide +kernel

/-- The parameters of a tetrahedron of a splitting, counted from the right angle. -/
theorem edgeParameters_rightAngleShape (j c : Fin 3) :
    UpperHalfSpace.edgeParameters (rightAngleShape j) (j + c) = octahedralValue c := by
  fin_cases j <;> fin_cases c <;>
    simp [UpperHalfSpace.edgeParameters, rightAngleShape, octahedralValue, Complex.ext_iff,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num

/-- The parameters in a split octahedron lie in the upper half plane. -/
theorem octahedralValue_mem (c : Fin 3) :
    0 < (octahedralValue c).im ∧ 0 ≤ (octahedralValue c).re := by
  fin_cases c <;> simp [octahedralValue]

/-- Two half right angles make a right angle. -/
theorem edgeWeight_mul_edgeWeight :
    edgeWeight (octahedralValue 1) * edgeWeight (octahedralValue 2) = edgeWeight Complex.I := by
  have h : octahedralValue 1 * octahedralValue 2 = Complex.I := by
    simp [octahedralValue, Complex.ext_iff]
    norm_num
  refine Prod.ext h ?_
  simp only [edgeWeight, Prod.snd_mul, ← ofAdd_add]
  rw [← h, Complex.arg_mul (by intro e; simpa [e] using (octahedralValue_mem 1).1)
    (by intro e; simpa [e] using (octahedralValue_mem 2).1)]
  have hb : ∀ c, 0 ≤ (octahedralValue c).arg ∧ (octahedralValue c).arg ≤ Real.pi / 2 := fun c =>
    ⟨Complex.arg_nonneg_iff.2 (octahedralValue_mem c).1.le,
      (le_abs_self _).trans (Complex.abs_arg_le_pi_div_two_iff.2 (octahedralValue_mem c).2)⟩
  have h1 := hb 1
  have h2 := hb 2
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

variable {g : ℕ} {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M]
  {T : GluedTetrahedra M}

/-- The four edges of octahedra glued into one edge: the pair `S` at the end `e` in both layers
and the pair glued to it in both layers. -/
def edgeClass (D : FundamentalShadowLink g) (e : Fin g × Fin 4) (l : Bool)
    (S : Finset (Fin 6)) : Finset ((Fin g × Bool) × Finset (Fin 6)) :=
  {((e.1, l), S), ((e.1, !l), S),
    (((D.partner e).1, D.layerAcross e l), transferPair D e S),
    (((D.partner e).1, !D.layerAcross e l), transferPair D e S)}

/-- The layers beyond a triangle and back. -/
theorem layerAcross_partner (D : FundamentalShadowLink g) (e : Fin g × Fin 4) (l : Bool) :
    D.layerAcross (D.partner e) (D.layerAcross e l) = l := by
  simp only [layerAcross, D.gluing_partner, Equiv.Perm.sign_inv]
  split_ifs <;> simp

/-- The other layer goes to the other layer. -/
theorem layerAcross_not (D : FundamentalShadowLink g) (e : Fin g × Fin 4) (l : Bool) :
    D.layerAcross e (!l) = !D.layerAcross e l := by
  simp only [layerAcross]
  split_ifs <;> rfl

/-- The four edges are different. -/
theorem card_edgeClass (D : FundamentalShadowLink g) (e : Fin g × Fin 4) (l : Bool)
    {S : Finset (Fin 6)} (hS : IsCornerPair e.2 S) : (edgeClass D e l S).card = 4 := by
  have hne : ∀ a b : Bool, ((e.1, a), S) ≠ (((D.partner e).1, b), transferPair D e S) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨hv, -⟩, h'⟩ := h
    refine D.partner_ne e (Prod.ext hv.symm ?_)
    exact corner_unique _ _ S hS (h' ▸ (isCornerPair_transferPair D e hS).2)
  rw [edgeClass, card_insert_of_notMem, card_insert_of_notMem, card_pair]
  · simp
  · simp [hne]
  · simp [hne]

namespace OctahedralData

variable {z : T.Tet → ℂ} (O : OctahedralData D T z)

/-- The parameter of a vertex pair given by places. -/
theorem edgeParameters_place (t : T.Tet) (q : TetEdge) :
    UpperHalfSpace.edgeParameters (z t) (permEdge (O.place t) q).parameterIndex =
      octahedralValue (if Equiv.Perm.sign (O.place (O.octa.symm ((O.octa t).1, 0))) = 1
        then q.parameterIndex else -q.parameterIndex) := by
  rw [O.shape, parameterIndex_permEdge, O.sign_place t, edgeParameters_rightAngleShape]

open Classical in
/-- The weights of one edge of an octahedron make the weight of a right angle, four times that at
the diagonal. -/
theorem prod_key (o : Fin g × Bool) (S : Finset (Fin 6)) :
    let W := ∏ x ∈ univ.filter (fun x : T.Tet × TetEdge => O.key x = (o, S)),
      edgeWeight (UpperHalfSpace.edgeParameters (z x.1) x.2.parameterIndex)
    (S = diagonal (O.diag o) → W = edgeWeight Complex.I ^ 4) ∧
      (∀ i, IsCornerPair i S → W = edgeWeight Complex.I) := by
  intro W
  let φ : Fin 3 → ℂ × Multiplicative ℝ := fun c => edgeWeight
    (octahedralValue (if Equiv.Perm.sign (O.place (O.octa.symm (o, 0))) = 1 then c else -c))
  have hW : W = (((univ.filter fun x : Fin 4 × TetEdge =>
      x.2.1.image (row (O.diag o) x.1) = S).val.map fun x => x.2.parameterIndex).map φ).prod := by
    rw [Multiset.map_map]
    refine Eq.trans ?_ (prod_eq_multiset_prod _ _).symm.symm
    refine prod_bij' (fun x _ => ((O.octa x.1).2, permEdge (O.place x.1)⁻¹ x.2))
      (fun y _ => (O.octa.symm (o, y.1), permEdge (O.place (O.octa.symm (o, y.1))) y.2))
      (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_) fun x hx => ?_
    · obtain ⟨-, hx⟩ := mem_filter.1 hx
      have e := O.key_permEdge x.1 (permEdge (O.place x.1)⁻¹ x.2)
      rw [← permEdge_mul, mul_inv_cancel, permEdge_one, Prod.mk.eta, hx, Prod.mk.injEq] at e
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [e.1]
      exact e.2.symm
    · obtain ⟨-, hy⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [key_permEdge, Equiv.apply_symm_apply, hy]
    · obtain ⟨-, hx⟩ := mem_filter.1 hx
      have e : (O.octa x.1).1 = o := congrArg Prod.fst hx
      refine Prod.ext ?_ ?_
      · rw [← e, Prod.mk.eta, Equiv.symm_apply_apply]
      · simp only
        rw [show O.octa.symm (o, (O.octa x.1).2) = x.1 by
          rw [← e, Prod.mk.eta, Equiv.symm_apply_apply], ← permEdge_mul, mul_inv_cancel,
          permEdge_one]
    · simp [permEdge_inv_permEdge]
    · obtain ⟨-, hx⟩ := mem_filter.1 hx
      have e : (O.octa x.1).1 = o := congrArg Prod.fst hx
      have := O.edgeParameters_place x.1 (permEdge (O.place x.1)⁻¹ x.2)
      rw [← permEdge_mul, mul_inv_cancel, permEdge_one, e] at this
      simp only [Function.comp_apply, φ, this]
  obtain ⟨hd, hc⟩ := map_parameterIndex_fibre (O.diag o) S
  rw [hW]
  have h0 : φ 0 = edgeWeight Complex.I := by simp [φ, octahedralValue]
  refine ⟨fun h => ?_, fun i hi => ?_⟩
  · rw [hd h]
    simp [h0, pow_succ, mul_assoc]
  · rcases hc hi.1 (fun x hx h3 => add_three_notMem i x (hi.2 hx) (hi.2 h3)) with e | e
    · rw [e]
      simp [h0]
    · rw [e]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton, φ]
      split_ifs
      · exact edgeWeight_mul_edgeWeight
      · rw [mul_comm]
        exact edgeWeight_mul_edgeWeight

/-- Turning to the next tetrahedron keeps an edge on the common side. -/
theorem edge_succ (t : T.Tet) {q q' : TetEdge} (hq : 2 ∉ q.1)
    (hq' : q'.1 = q.1.map (Equiv.swap 2 3).toEmbedding) :
    T.edge (O.succ t) (permEdge (O.place (O.succ t)) q') =
      T.edge t (permEdge (O.place t) q) := by
  have hmem : O.place t 2 ∉ (permEdge (O.place t) q).1 := fun h => hq ((mem_permEdge _ _ _).1 h)
  obtain ⟨e1, e2⟩ := O.neighbourSide_place_two t
  rw [← edge_crossing t hmem, ← e1, e1, e2, ← permEdge_mul,
    show q' = permEdge (Equiv.swap 2 3) q from Subtype.ext hq', ← permEdge_mul, mul_assoc,
    Equiv.swap_mul_self, mul_one]

/-- Edges of octahedra with the same strands in one octahedron are one edge. -/
theorem edge_eq_of_key_eq {x y : T.Tet × TetEdge} (h : O.key x = O.key y) :
    T.edge x.1 x.2 = T.edge y.1 y.2 := by
  obtain ⟨t, s⟩ := x
  obtain ⟨t', s'⟩ := y
  obtain ⟨q, rfl⟩ : ∃ q, permEdge (O.place t) q = s :=
    ⟨permEdge (O.place t)⁻¹ s, by rw [← permEdge_mul, mul_inv_cancel, permEdge_one]⟩
  obtain ⟨q', rfl⟩ : ∃ q, permEdge (O.place t') q = s' :=
    ⟨permEdge (O.place t')⁻¹ s', by rw [← permEdge_mul, mul_inv_cancel, permEdge_one]⟩
  rw [O.key_permEdge, O.key_permEdge] at h
  obtain ⟨⟨o, k⟩, rfl⟩ := O.octa.symm.surjective t
  obtain ⟨⟨o', k'⟩, rfl⟩ := O.octa.symm.surjective t'
  simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hsucc : ∀ k, O.succ (O.octa.symm (o, k)) = O.octa.symm (o, k + 1) := fun k => by
    rw [succ, Equiv.apply_symm_apply]
  rcases same_strands _ _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, h2, hq⟩ | ⟨rfl, h2, hq⟩ | ⟨hq, hq'⟩
  · rfl
  · have := O.edge_succ (O.octa.symm (o, k)) h2 hq
    rw [hsucc] at this
    exact this.symm
  · have := O.edge_succ (O.octa.symm (o, k')) h2 hq
    rw [hsucc] at this
    exact this
  · obtain rfl : q = ⟨{0, 1}, rfl⟩ := Subtype.ext hq
    obtain rfl : q' = ⟨{0, 1}, rfl⟩ := Subtype.ext hq'
    have step : ∀ k, T.edge (O.octa.symm (o, k + 1))
        (permEdge (O.place (O.octa.symm (o, k + 1))) ⟨{0, 1}, rfl⟩) =
        T.edge (O.octa.symm (o, k)) (permEdge (O.place (O.octa.symm (o, k))) ⟨{0, 1}, rfl⟩) :=
      fun k => by
        have := O.edge_succ (O.octa.symm (o, k)) (q := ⟨{0, 1}, rfl⟩) (q' := ⟨{0, 1}, rfl⟩)
          (by decide) (by decide)
        rwa [hsucc] at this
    have all : ∀ k, T.edge (O.octa.symm (o, k))
        (permEdge (O.place (O.octa.symm (o, k))) ⟨{0, 1}, rfl⟩) =
        T.edge (O.octa.symm (o, 0))
          (permEdge (O.place (O.octa.symm (o, 0))) ⟨{0, 1}, rfl⟩) := fun k => by
      fin_cases k
      exacts [rfl, step 0, (step 1).trans (step 0), ((step 2).trans (step 1)).trans (step 0)]
    exact (all k).trans (all k').symm

/-- A pair of strands at a corner is an edge on that truncation triangle and on a hexagon. -/
theorem exists_linked (o : Fin g × Bool) {i : Fin 4} {S : Finset (Fin 6)}
    (hS : IsCornerPair i S) :
    (∃ x y, O.key x = (o, S) ∧ T.edge x.1 x.2 = T.edge y.1 y.2 ∧
      O.key y = (((D.partner (o.1, i)).1, D.layerAcross (o.1, i) o.2),
        transferPair D (o.1, i) S)) ∧
    ∃ x y, O.key x = (o, S) ∧ T.edge x.1 x.2 = T.edge y.1 y.2 ∧
      O.key y = ((o.1, !o.2), S) := by
  obtain ⟨⟨k, m, q, hm, hmq, hq, hs⟩, ⟨k', m', q', hm', hmq', hq', hs'⟩⟩ :=
    exists_sides (O.diag o) i S hS
  have main : ∀ (k m : Fin 4) (q : TetEdge), m ∉ q.1 → q.1.image (row (O.diag o) k) = S →
      let t := O.octa.symm (o, k)
      ∀ κ, O.key ((T.neighbourSide t (O.place t m)).1,
          permEdge (T.gluingPerm t (O.place t m)) (permEdge (O.place t) q)) = κ →
        ∃ x y, O.key x = (o, S) ∧ T.edge x.1 x.2 = T.edge y.1 y.2 ∧ O.key y = κ := by
    intro k m q hmq hq t κ hκ
    refine ⟨(t, permEdge (O.place t) q), _, ?_,
      (edge_crossing t fun h => hmq ((mem_permEdge (O.place t) q m).1 h)).symm, hκ⟩
    rw [key_permEdge, Equiv.apply_symm_apply, hq]
  refine ⟨main k m q hmq hq _ ?_, main k' m' q' hmq' hq' _ ?_⟩
  · rw [O.key_corner _ hm (i := i) (by rw [Equiv.apply_symm_apply]; exact hs)
      fun h => hmq ((mem_permEdge _ q m).1 h), key_permEdge, Equiv.apply_symm_apply, hq]
  · rw [O.key_hexagon _ hm' (by rw [Equiv.apply_symm_apply]; exact hs')
      fun h => hmq' ((mem_permEdge _ q' m').1 h), key_permEdge, Equiv.apply_symm_apply, hq']

/-- A set of edges of octahedra that the crossings keep contains all of an edge or none. -/
theorem key_mem_iff {K : Finset ((Fin g × Bool) × Finset (Fin 6))}
    (hK : ∀ (t : T.Tet) (a : Fin 4) (s : TetEdge), a ∉ s.1 → O.key (t, s) ∈ K →
      O.key ((T.neighbourSide t a).1, permEdge (T.gluingPerm t a) s) ∈ K)
    {x y : T.Tet × TetEdge} (h : T.edge x.1 x.2 = T.edge y.1 y.2) :
    O.key x ∈ K ↔ O.key y ∈ K := by
  have h' : Relation.EqvGen T.EdgeStep x y := Quot.eqvGen_exact h
  clear h
  induction h' with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel x y hxy =>
    obtain ⟨t, s⟩ := x
    obtain ⟨t', s'⟩ := y
    obtain ⟨f, ht, ha, ht', hs'⟩ := hxy
    obtain rfl : t = (T.side (f, false)).1 := ht
    obtain rfl : t' = (T.side (f, true)).1 := ht'
    obtain rfl : s' = permEdge (T.perm f) s := Subtype.ext
        (hs'.trans (by simp [permEdge, map_eq_image]))
    have e1 := congrArg Prod.fst (T.neighbourSide_side_false f)
    have e2 := congrArg Prod.fst (T.neighbourSide_side_true f)
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · have := hK _ _ s ha hk
      rwa [e1, T.gluingPerm_side_false] at this
    · have ha' : (T.side (f, true)).2 ∉ (permEdge (T.perm f) s).1 := by
        rw [← T.perm_apex f]
        exact fun h => ha ((mem_permEdge _ _ _).1 h)
      have := hK _ _ _ ha' hk
      rw [e2, T.gluingPerm_side_true] at this
      change O.key ((T.side (f, false)).1, permEdge (T.perm f)⁻¹ (permEdge (T.perm f) s)) ∈
          K at this
      rwa [permEdge_inv_permEdge] at this

include O in
open Classical in
/-- The weights round an edge make one full turn and multiply to one. -/
theorem prod_edgeWeight (e : T.Edge) :
    ∏ x ∈ univ.filter (fun x : T.Tet × TetEdge => T.edge x.1 x.2 = e),
      edgeWeight (UpperHalfSpace.edgeParameters (z x.1) x.2.parameterIndex) =
      edgeWeight Complex.I ^ 4 := by
  obtain ⟨⟨t₀, s₀⟩, rfl⟩ := Quot.mk_surjective e
  suffices H : ∃ K, O.key (t₀, s₀) ∈ K ∧
      (∀ (t : T.Tet) (a : Fin 4) (s : TetEdge), a ∉ s.1 → O.key (t, s) ∈ K →
        O.key ((T.neighbourSide t a).1, permEdge (T.gluingPerm t a) s) ∈ K) ∧
      (∀ x, O.key x ∈ K → T.edge x.1 x.2 = T.edge t₀ s₀) ∧
      ∏ κ ∈ K, ∏ x ∈ univ.filter (fun x : T.Tet × TetEdge => O.key x = κ),
        edgeWeight (UpperHalfSpace.edgeParameters (z x.1) x.2.parameterIndex) =
        edgeWeight Complex.I ^ 4 by
    obtain ⟨K, h0, hK, hlink, hprod⟩ := H
    rw [← hprod, show univ.filter (fun x : T.Tet × TetEdge => T.edge x.1 x.2 = Quot.mk _ (t₀, s₀)) =
      univ.filter fun x => O.key x ∈ K from filter_congr fun x _ =>
        ⟨fun h => (O.key_mem_iff hK h).2 h0, hlink x⟩]
    rw [← prod_fiberwise_of_maps_to (t := K) (g := O.key) fun x hx => (mem_filter.1 hx).2]
    refine prod_congr rfl fun κ hκ => prod_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hκ
  obtain ⟨q, hq⟩ : ∃ q, permEdge (O.place t₀) q = s₀ :=
    ⟨permEdge (O.place t₀)⁻¹ s₀, by rw [← permEdge_mul, mul_inv_cancel, permEdge_one]⟩
  have hcard : (O.key (t₀, s₀)).2.card = 2 :=
    (card_image_of_injective _ (O.strand_injective t₀)).trans s₀.2
  have hkey := O.key_permEdge t₀ q
  rw [hq] at hkey
  rcases eq_diagonal_or (O.diag (O.octa t₀).1) (O.octa t₀).2 q with hd | hd
  · -- a diagonal
    have hd' : O.key (t₀, s₀) = ((O.octa t₀).1, diagonal (O.diag (O.octa t₀).1)) :=
      hkey.trans (by rw [hd])
    refine ⟨{O.key (t₀, s₀)}, mem_singleton_self _, fun t a s ha hk => ?_,
      fun x hx => O.edge_eq_of_key_eq (mem_singleton.1 hx), ?_⟩
    · rw [mem_singleton] at hk ⊢
      have hdd : ∀ d i, ¬IsCornerPair i (diagonal d) := by decide +kernel
      rcases O.key_crossing t ha with ⟨i, hi, -⟩ | ⟨i, hi, -⟩ | h
      · rw [hk, hd'] at hi
        exact absurd hi (hdd _ _)
      · rw [hk, hd'] at hi
        exact absurd hi (hdd _ _)
      · exact h.trans hk
    · rw [prod_singleton, hd']
      exact (O.prod_key _ _).1 rfl
  · -- a pair at a corner
    obtain ⟨i, hS⟩ := exists_corner (O.key (t₀, s₀)).2 hcard (by rw [hkey]; exact hd)
    set o := (O.key (t₀, s₀)).1 with ho
    set S := (O.key (t₀, s₀)).2 with hSdef
    set e : Fin g × Fin 4 := (o.1, i) with he
    have hS' : IsCornerPair (D.partner e).2 (transferPair D e S) :=
      isCornerPair_transferPair D e hS
    refine ⟨edgeClass D e o.2 S, by simp [edgeClass, he, ho, hSdef], fun t a s ha hk => ?_,
      fun x hx => ?_, ?_⟩
    · simp only [edgeClass, mem_insert, mem_singleton] at hk ⊢
      rcases O.key_crossing t ha with ⟨j, hj, h⟩ | ⟨j, -, h⟩ | h
      · rw [h]
        rcases hk with hk | hk | hk | hk
        all_goals
          have ho' := congrArg Prod.fst hk
          change (O.octa t).1 = _ at ho'
          have hs' := congrArg Prod.snd hk
          simp only at ho' hs'
          rw [hs'] at hj ⊢
          rw [ho']
        · obtain rfl := corner_unique _ _ _ hS hj.2
          exact Or.inr (Or.inr (Or.inl rfl))
        · obtain rfl := corner_unique _ _ _ hS hj.2
          simp only [layerAcross_not]
          exact Or.inr (Or.inr (Or.inr rfl))
        · obtain rfl := corner_unique _ _ _ hS' hj.2
          rw [show ((D.partner e).1, (D.partner e).2) = D.partner e from rfl,
            D.partner_partner, layerAcross_partner, transferPair_transferPair D e hS]
          exact Or.inl rfl
        · obtain rfl := corner_unique _ _ _ hS' hj.2
          rw [show ((D.partner e).1, (D.partner e).2) = D.partner e from rfl,
            D.partner_partner, layerAcross_not, layerAcross_partner,
            transferPair_transferPair D e hS]
          exact Or.inr (Or.inl rfl)
      · rw [h]
        rcases hk with hk | hk | hk | hk
        all_goals
          have ho' := congrArg Prod.fst hk
          change (O.octa t).1 = _ at ho'
          rw [ho', congrArg Prod.snd hk]
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl (by simp)))
      · rwa [h]
    · obtain ⟨⟨x1, y1, hx1, e1, hy1⟩, x2, y2, hx2, e2, hy2⟩ := O.exists_linked o hS
      obtain ⟨-, x3, y3, hx3, e3, hy3⟩ :=
        O.exists_linked ((D.partner e).1, D.layerAcross e o.2) hS'
      have b1 : T.edge y1.1 y1.2 = T.edge t₀ s₀ :=
        e1.symm.trans (O.edge_eq_of_key_eq (y := (t₀, s₀)) hx1)
      simp only [edgeClass, mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx | hx
      · exact O.edge_eq_of_key_eq (y := (t₀, s₀)) hx
      · exact (O.edge_eq_of_key_eq (hx.trans hy2.symm)).trans
          (e2.symm.trans (O.edge_eq_of_key_eq (y := (t₀, s₀)) hx2))
      · exact (O.edge_eq_of_key_eq (hx.trans hy1.symm)).trans b1
      · exact ((O.edge_eq_of_key_eq (hx.trans hy3.symm)).trans e3.symm).trans
          ((O.edge_eq_of_key_eq (hx3.trans hy1.symm)).trans b1)
    · rw [prod_congr rfl (g := fun _ => edgeWeight Complex.I), prod_const,
        card_edgeClass D e o.2 hS]
      intro κ hκ
      simp only [edgeClass, mem_insert, mem_singleton] at hκ
      rcases hκ with rfl | rfl | rfl | rfl
      exacts [(O.prod_key _ _).2 _ hS, (O.prod_key _ _).2 _ hS, (O.prod_key _ _).2 _ hS',
        (O.prod_key _ _).2 _ hS']

include O in
/-- The parameters round every edge multiply to one. -/
theorem prod_edgeParameters (e : T.Edge) :
    ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ T.edgeCount e t j = 1 := by
  rw [← prod_edgeCount]
  have := congrArg Prod.fst (O.prod_edgeWeight e)
  rw [Prod.fst_prod] at this
  exact this.trans (by simp [edgeWeight, Complex.I_pow_four])

include O in
/-- The angles round every edge add up to a full turn. -/
theorem sum_arg (e : T.Edge) :
    ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * (UpperHalfSpace.edgeParameters (z t) j).arg =
      2 * Real.pi := by
  classical
  have := congrArg (fun w => Multiplicative.toAdd w.2) (O.prod_edgeWeight e)
  rw [prod_edgeCount (fun t j => edgeWeight (UpperHalfSpace.edgeParameters (z t) j))] at this
  simp only [Prod.snd_prod, Prod.pow_snd, toAdd_prod, toAdd_pow, edgeWeight, toAdd_ofAdd,
    Complex.arg_I, nsmul_eq_mul] at this
  rw [this]
  push_cast
  ring

end OctahedralData

end SpineCalculus

end
