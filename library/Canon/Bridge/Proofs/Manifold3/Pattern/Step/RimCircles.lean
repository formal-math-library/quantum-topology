/-
The circles of the lifted rim of a cut.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionOfSurface
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCrossing
import Canon.Lemmas.Combinatorics.FinePattern.SingleCycle

/-!
# Circles of the lifted rim

Suppose that a circle of the lifted rim is the whole rim of its lifted surface, as it is when the
surfaces are simply connected.  An element keeping the surface then permutes the finitely many
positions of the circle, so it is trivial, and as lifted surfaces are hyperbolic the circle passes
three vertices in the patterned part.  Hence no lifted new side is compact, two labels follow each
other once at most on one lifted surface, and three faces pairwise following each other do so
only when two of them are at vertices.

## Main results

* `Manifold3.Pattern.LiftedRim.three_le_encard_of_periodic`: three vertices on a circle.
* `Manifold3.Pattern.LiftedRim.not_isCompact_line`: lines are not compact.
* `Manifold3.Pattern.LiftedRim.eq_of_change`: one change of label between two faces on a surface.
* `Manifold3.Pattern.Cut.Triangulation.sameCycle_of_piece_eq`: the assumption for a triangulation.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open scoped Pointwise

namespace Manifold3.Pattern.LiftedRim

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D} {Pos : Type} (Q : LiftedRim c st Pos)
  (hp : Canon.IsUniversalCover p) [T2Space X] (hX : IsTopologicalManifold 3 X)
  (hb : IsClosed (boundary 3 X)) [LocallyPathConnectedSpace W] (w₀ : W)
  (hsingle : ∀ y z : Pos, y ∈ Function.periodicPts Q.next →
    Q.piece hp w₀ y = Q.piece hp w₀ z → Q.next.SameCycle y z)

omit [T2Space X] in
include hp hsingle in
/-- **A circle of the lifted rim passes three vertices of the patterned part.** -/
theorem three_le_encard_of_periodic {y : Pos} (hy : y ∈ Function.periodicPts Q.next) :
    3 ≤ {z | Q.next.SameCycle y z ∧ p (Q.pt z) ∈ m.vertices ∩ m.patterned}.encard := by
  have := hp.simplyConnectedSpace
  have hS : connectedComponentIn (p ⁻¹' c.C.surface) (Q.pt y) =
      hp.pieceSet w₀ (Q.piece hp w₀ y) :=
    c.C.connectedComponentIn_preimage_surface hp w₀ (Q.pt_rim y).1
  have hmem : ∀ {z}, Q.pt z ∈ connectedComponentIn (p ⁻¹' c.C.surface) (Q.pt y) →
      Q.next.SameCycle y z := fun {z} hz => by
    rw [hS] at hz
    obtain ⟨_, h⟩ := hz
    exact hsingle y z hy h.symm
  rcases c.hyperbolic W p hp (Q.pt y) (Q.pt_rim y).1 with ⟨a, b, ha, -, hab⟩ | h3
  · exfalso
    refine hab 1 1 one_ne_zero one_ne_zero ?_
    suffices a = 1 by simp [this]
    set g := st.deck.symm a
    have hpow : ∀ k : ℕ, Q.next.SameCycle y (Q.act (g ^ k) y) := fun k => hmem <| by
      rw [Q.pt_act, map_pow, MulEquiv.apply_symm_apply]
      have hk : a ^ k • connectedComponentIn (p ⁻¹' c.C.surface) (Q.pt y) =
          connectedComponentIn (p ⁻¹' c.C.surface) (Q.pt y) := by
        induction k with
        | zero => rw [pow_zero, one_smul]
        | succ k ih => rw [pow_succ, mul_smul, ha, ih]
      rw [← hk]
      exact smul_mem_smul_set
        (mem_connectedComponentIn (F := p ⁻¹' c.C.surface) (Q.pt_rim y).1)
    have horb : {z | Q.next.SameCycle y z}.Finite := by
      refine ((Set.finite_Iio (Function.minimalPeriod Q.next y)).image
        fun i => (⇑Q.next)^[i] y).subset ?_
      rintro z ⟨k, rfl⟩
      have hn : (Q.next ^ (Function.minimalPeriod Q.next y : ℤ)) y = y := by
        rw [zpow_natCast, Equiv.Perm.coe_pow]
        exact Function.iterate_minimalPeriod
      have hpos : (0 : ℤ) < Function.minimalPeriod Q.next y :=
        Int.natCast_pos.2 (Function.minimalPeriod_pos_of_mem_periodicPts hy)
      refine ⟨(k % (Function.minimalPeriod Q.next y : ℤ)).toNat, ?_, ?_⟩
      · have h1 := Int.emod_nonneg k hpos.ne'
        have h2 := Int.emod_lt_of_pos k hpos
        simp only [Set.mem_Iio]
        omega
      · show (⇑Q.next)^[_] y = (Q.next ^ k) y
        rw [← Equiv.Perm.coe_pow, ← zpow_natCast,
          Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')]
        conv_rhs => rw [← Int.emod_add_mul_ediv k (Function.minimalPeriod Q.next y : ℤ),
          zpow_add, Equiv.Perm.mul_apply, zpow_mul, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hn]
    obtain ⟨i, -, j, -, hne, hij⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun k : ℕ => Q.act (g ^ k) y) (fun k _ => hpow k) horb
    have hg : g ^ i = g ^ j := by
      have h := congrArg Q.pt hij
      simp only [Q.pt_act] at h
      refine inv_mul_eq_one.1 (st.deck.map_eq_one_iff.1 (TorusTheorem.eq_one_of_smul_eq hp
        (t := Q.pt y) ?_))
      rw [map_mul, map_inv, mul_smul, ← h, inv_smul_smul]
    have h1 : g = 1 := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · refine st.torsionFree g (j - i) (by omega) ?_
        rw [← mul_right_inj (g ^ i), ← pow_add, Nat.add_sub_cancel' hlt.le, ← hg, mul_one]
      · refine st.torsionFree g (i - j) (by omega) ?_
        rw [← mul_right_inj (g ^ j), ← pow_add, Nat.add_sub_cancel' hlt.le, hg, mul_one]
    rw [show a = st.deck g from (st.deck.apply_symm_apply a).symm, h1, map_one]
  · refine h3.trans ?_
    rw [← Q.injective.encard_image]
    refine Set.encard_le_encard fun z ⟨hzS, hzv⟩ => ?_
    obtain ⟨u, hu⟩ := mem_iUnion.1 (st.vertices_cover hzv)
    obtain ⟨x, rfl⟩ := Q.place_mem u ⟨hu, connectedComponentIn_subset _ _ hzS⟩
    exact ⟨x, ⟨hmem hzS, hzv⟩, rfl⟩

include hp hX hsingle in
/-- **A lifted new side is not compact.** -/
theorem not_isCompact_line (l : NewSideLine c p) : ¬ IsCompact l.1 := by
  intro hl
  obtain ⟨w, hw, hwl⟩ := l.2
  have hlR : l.1 ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) := hwl ▸
    (connectedComponentIn_subset _ _).trans (preimage_mono fun x hx =>
      ⟨hx.1.1, c.cusp_subset hx.1.2⟩)
  have hfin : {y | (Q.arc y ∩ l.1).Nonempty}.Finite :=
    Q.locallyFinite.finite_nonempty_inter_compact hl
  obtain ⟨y, hy⟩ := mem_iUnion.1 (Q.cover (hlR (hwl.subset (mem_connectedComponentIn (F := p ⁻¹' c.newSides) hw))))
  have hyl : Q.pt y ∈ l.1 := hwl ▸
    subset_line (c := c) hp hX (Q.isPreconnected_arc y) (Q.arc_subset y) hy hw (Q.pt_mem y)
  have step : ∀ i : ℕ, Q.pt ((⇑Q.next)^[i] y) ∈ l.1 := by
    intro i
    induction i with
    | zero => exact hyl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← hwl]
      rw [← hwl] at ih
      rw [connectedComponentIn_eq ih]
      exact subset_line (c := c) hp hX (Q.isPreconnected_arc _) (Q.arc_subset _) (Q.pt_mem _)
        (connectedComponentIn_subset (p ⁻¹' c.newSides) w ih) (Q.pt_next_mem _)
  obtain ⟨i, -, j, -, hne, hij⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun i : ℕ => (⇑Q.next)^[i] y) (fun i _ => (⟨_, Q.pt_mem _, step i⟩ :
      (Q.arc ((⇑Q.next)^[i] y) ∩ l.1).Nonempty)) hfin
  have hper : y ∈ Function.periodicPts Q.next := by
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hij.symm (by omega)
    refine ⟨j - i, by omega, (Q.next.injective.iterate i) ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
    exact hij.symm
  have h3 := Q.three_le_encard_of_periodic hp w₀ hsingle hper
  rw [show {z | Q.next.SameCycle y z ∧ p (Q.pt z) ∈ m.vertices ∩ m.patterned} = ∅ from
    eq_empty_of_forall_notMem fun z ⟨⟨k, hk⟩, hz⟩ => ?_, Set.encard_empty] at h3
  · exact absurd h3 (by norm_num)
  · suffices ∀ k : ℤ, p (Q.pt ((Q.next ^ k) y)) ∈ c.newSides from
      c.notMem_newSides hp hz.2 (hk ▸ this k)
    intro k
    induction k using Int.induction_on with
    | zero => exact connectedComponentIn_subset (p ⁻¹' c.newSides) w (hwl.symm.subset hyl)
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact (Q.line_next hp hX _).1.2 ih
    | pred n ih =>
      refine (Q.line_next hp hX _).1.1 ?_
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-(n : ℤ) - 1) = -n by ring]
      exact ih

include hp hX hb hsingle in
/-- **Finitely many marks closed under passing to the next mark** have three vertices of the
patterned part among them. -/
theorem three_le_encard_of_runs {M : Set Pos} (hMfin : M.Finite) (hne : M.Nonempty)
    (hclosed : ∀ r ∈ M, ∃ a, Q.root hp hX hb a = r ∧ Q.Marked (Q.next a) ∧ Q.next a ∈ M) :
    3 ≤ {z ∈ M | p (Q.pt z) ∈ m.vertices ∩ m.patterned}.encard := by
  set hk := Q.exists_back_marked hp hX hb
  -- what has its last mark in the set is kept by the successor
  set U := {a | Q.root hp hX hb a ∈ M}
  have hU : ∀ a ∈ U, Q.next a ∈ U := fun a ha => by
    by_cases hm : Q.Marked (Q.next a)
    · obtain ⟨a', h, hm', hM⟩ := hclosed _ ha
      obtain rfl : a' = a := eq_of_lastMarked_eq Q.next Q.Marked hk hm' hm h
      show Q.root hp hX hb _ ∈ M
      rwa [show Q.root hp hX hb (Q.next a') = Q.next a' from
        lastMarked_of_marked Q.next Q.Marked hk hm]
    · show Q.root hp hX hb _ ∈ M
      rwa [show Q.root hp hX hb (Q.next a) = Q.root hp hX hb a from
        lastMarked_apply Q.next Q.Marked hk hm]
  -- the set is reached again from one of its marks
  have back : ∀ r ∈ M, ∃ n : ℕ, 0 < n ∧ (⇑Q.next)^[n] r ∈ M := fun r hr => by
    obtain ⟨a, ha, -, hM⟩ := hclosed r hr
    have walk : ∀ {b}, Relation.ReflTransGen (fun a b => Q.root hp hX hb b = Q.root hp hX hb a ∧
        b = Q.next a) r b → ∃ n : ℕ, (⇑Q.next)^[n] r = b := by
      intro b hb'
      induction hb' with
      | refl => exact ⟨0, rfl⟩
      | tail _ h ih =>
        obtain ⟨n, rfl⟩ := ih
        exact ⟨n + 1, by rw [Function.iterate_succ_apply', h.2]⟩
    have h0 := reflTransGen_lastMarked Q.next Q.Marked hk a
    rw [show lastMarked Q.next Q.Marked hk a = r from ha] at h0
    obtain ⟨n, hn⟩ := walk h0
    exact ⟨n + 1, n.succ_pos, by rwa [Function.iterate_succ_apply', hn]⟩
  choose! n hn0 hn using back
  obtain ⟨r₀, hr₀⟩ := hne
  let f : Pos → Pos := fun r => (⇑Q.next)^[n r] r
  have hf : ∀ i, f^[i] r₀ ∈ M := fun i => by
    induction i with
    | zero => exact hr₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact hn _ ih
  obtain ⟨i, -, j, -, hij, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun i : ℕ => f^[i] r₀) (fun i _ => hf i) hMfin
  obtain ⟨r, hr, hper⟩ : ∃ r ∈ M, r ∈ Function.periodicPts Q.next := by
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm he.symm (by omega)
    refine ⟨f^[i] r₀, hf i, ?_⟩
    have adv : ∀ k, 0 < k → ∃ l, 0 < l ∧ f^[i + k] r₀ = (⇑Q.next)^[l] (f^[i] r₀) := by
      intro k hk0
      induction k with
      | zero => omega
      | succ k ih =>
        rcases k.eq_zero_or_pos with rfl | hk0
        · exact ⟨_, hn0 _ (hf i), Function.iterate_succ_apply' f i r₀⟩
        · obtain ⟨l, hl, e⟩ := ih hk0
          refine ⟨n (f^[i + k] r₀) + l, by omega, ?_⟩
          rw [← add_assoc, Function.iterate_succ_apply', Function.iterate_add_apply (⇑Q.next), ← e]
    obtain ⟨l, hl, e⟩ := adv (j - i) (by omega)
    refine ⟨l, hl, ?_⟩
    show (⇑Q.next)^[l] _ = _
    rw [← e, Nat.add_sub_cancel' hlt.le]
    exact he.symm
  refine (Q.three_le_encard_of_periodic hp w₀ hsingle hper).trans
    (Set.encard_le_encard fun z ⟨hz, hzv⟩ => ⟨?_, hzv⟩)
  have hzU : z ∈ U := by
    obtain ⟨k, rfl⟩ := hz
    have hfw : ∀ t : ℕ, (⇑Q.next)^[t] r ∈ U := fun t => by
      induction t with
      | zero =>
        show Q.root hp hX hb r ∈ M
        obtain ⟨a, ha, -⟩ := hclosed r hr
        rwa [show Q.root hp hX hb r = r from lastMarked_of_marked Q.next Q.Marked hk
          (ha ▸ marked_lastMarked Q.next Q.Marked hk a)]
      | succ t ih => rw [Function.iterate_succ_apply']; exact hU _ ih
    obtain ⟨N, hN, hNr⟩ := hper
    have hfix : (Q.next ^ (N : ℤ)) r = r := by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hNr
    have hk' : (Q.next ^ k) r = (⇑Q.next)^[(k % (N : ℤ)).toNat] r := by
      rw [← Equiv.Perm.coe_pow, ← zpow_natCast,
        Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))]
      conv_lhs => rw [← Int.emod_add_mul_ediv k (N : ℤ), zpow_add, Equiv.Perm.mul_apply, zpow_mul,
        Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix]
    rw [hk']
    exact hfw _
  have hzm : Q.Marked z := .inl (mem_iUnion.1 (st.vertices_cover hzv))
  rwa [← show Q.root hp hX hb z = z from lastMarked_of_marked Q.next Q.Marked hk hzm]

omit [LocallyPathConnectedSpace W] in
/-- Where the label changes from one face to another the next position is their mark. -/
theorem change_spec {y : Pos} {u v : F} (hne : u ≠ v) (hy : Q.label hp hX hb y = .inl u)
    (hy' : Q.label hp hX hb (Q.next y) = .inl v) :
    Q.Marked (Q.next y) ∧ Q.root hp hX hb (Q.next y) = Q.next y ∧
      Q.pt (Q.root hp hX hb y) ∈ st.place u ∧ Q.pt (Q.next y) ∈ st.place v := by
  rw [label_eq_inl_iff] at hy hy'
  have hm : Q.Marked (Q.next y) := by
    by_contra h
    rw [show Q.root hp hX hb (Q.next y) = Q.root hp hX hb y from
      lastMarked_apply Q.next Q.Marked _ h] at hy'
    exact (st.disjoint_place _ _ hne).notMem_of_mem_left hy hy'
  have hr : Q.root hp hX hb (Q.next y) = Q.next y := lastMarked_of_marked Q.next Q.Marked _ hm
  exact ⟨hm, hr, hy, hr ▸ hy'⟩

include hp hX hb hsingle in
/-- **On one lifted surface two faces follow each other once at most.** -/
theorem eq_of_change {y z : Pos} {u v : F} (hne : u ≠ v)
    (hy : (Q.label hp hX hb y = .inl u ∧ Q.label hp hX hb (Q.next y) = .inl v) ∨
      (Q.label hp hX hb y = .inl v ∧ Q.label hp hX hb (Q.next y) = .inl u))
    (hz : (Q.label hp hX hb z = .inl u ∧ Q.label hp hX hb (Q.next z) = .inl v) ∨
      (Q.label hp hX hb z = .inl v ∧ Q.label hp hX hb (Q.next z) = .inl u))
    (hP : Q.piece hp w₀ y = Q.piece hp w₀ z) : y = z := by
  wlog hy₁ : Q.label hp hX hb y = .inl u ∧ Q.label hp hX hb (Q.next y) = .inl v generalizing u v
  · exact this hne.symm hy.symm hz.symm (hy.resolve_left hy₁)
  clear hy
  obtain ⟨hyu, hyv⟩ := hy₁
  obtain ⟨hm, hr, hyu', hyv'⟩ := Q.change_spec hp hX hb hne hyu hyv
  rcases hz with ⟨hzu, hzv⟩ | ⟨hzv, hzu⟩
  · exact eq_of_lastMarked_eq Q.next Q.Marked (Q.exists_back_marked hp hX hb) hm
      (Q.change_spec hp hX hb hne hzu hzv).1 (Q.root_eq hp hX hb w₀ hyu hzu hP)
  exfalso
  obtain ⟨hm', hr', -, hzu'⟩ := Q.change_spec hp hX hb hne.symm hzv hzu
  have h₁ : Q.next z = Q.root hp hX hb y := by
    rw [← hr']
    exact Q.root_eq hp hX hb w₀ hzu hyu ((Q.piece_next hp w₀ z).trans hP.symm)
  have h₂ : Q.next y = Q.root hp hX hb z := by
    rw [← hr]
    exact Q.root_eq hp hX hb w₀ hyv hzv ((Q.piece_next hp w₀ y).trans hP)
  have h3 := Q.three_le_encard_of_runs hp hX hb w₀ hsingle
    (M := {Q.root hp hX hb y, Q.root hp hX hb z}) (Set.toFinite _) (Set.insert_nonempty _ _)
    (by
      rintro r (rfl | rfl)
      · exact ⟨y, rfl, hm, .inr h₂⟩
      · exact ⟨z, rfl, hm', .inl h₁⟩)
  have := h3.trans ((Set.encard_le_encard (sep_subset _ _)).trans (Set.encard_insert_le _ _))
  rw [Set.encard_singleton] at this
  exact absurd this (by norm_num)

end Manifold3.Pattern.LiftedRim

namespace Manifold3.Pattern.Cut.Triangulation

open AbstractSimplicialComplex (closedFace)

attribute [local instance] Region.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}
  (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
  [Fintype Pos] {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
  (hb : IsBoundary (smallFaces τ.K) b next)
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hp : Canon.IsUniversalCover p) (hbd : IsClosed (boundary 3 X)) [T2Space X] [T2Space W]
  [LocallyPathConnectedSpace W] [LocallyCompactSpace W] (w₀ : W)

/-- **A circle of the lifted rim is the whole rim of its lifted surface.** -/
theorem sameCycle_of_piece_eq (hX : IsTopologicalManifold 3 X) (y z : G × Pos)
    (hy : y ∈ Function.periodicPts (τ.liftedRim S hb hrim hrv hp hbd).next)
    (h : (τ.liftedRim S hb hrim hrv hp hbd).piece hp w₀ y =
      (τ.liftedRim S hb hrim hrv hp hbd).piece hp w₀ z) :
    (τ.liftedRim S hb hrim hrv hp hbd).next.SameCycle y z :=
  (τ.isSurfaceComplex_liftedRegion S hb hrim hX).sameCycle_of_periodic
    (τ.liftedRegion S hb).isBoundary S.simplyConnected hy
    (S.reflTransGen _ _ ((hp.pieceAt_eq_iff w₀ _ _).1 h))

end Manifold3.Pattern.Cut.Triangulation

end
