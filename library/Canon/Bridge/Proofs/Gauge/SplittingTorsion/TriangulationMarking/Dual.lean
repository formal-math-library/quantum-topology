/-
Loops of the lower body of a triangulation.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Cells
import Canon.Lemmas.FundamentalGroup.TreePaths
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Curves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Oriented
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Regions
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The loops of the lower body of a triangulation

With classes of paths to the centres of the tetrahedra which continue one another along a tree of
the triangles, the loops through the triangles outside the tree generate the group of the lower
body, and the loop of the wire of an edge is the inverse of the word of the wire.

* `Gauge.SplittingTorsion.exists_centre_classes`: the classes of paths.
* `Gauge.SplittingTorsion.surjective_lift_dualLoop`: generation.
* `Gauge.SplittingTorsion.between_wireLoop`: the loop of a wire.
-/

noncomputable section

open Set Function Topology
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram Canon.OrderedSimplicialComplex
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open FramedCover

namespace Gauge.SplittingTorsion

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} {M : Type*} [TopologicalSpace M]
  (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)

/-- The middle level as the common part of the two bodies in the manifold. -/
def surfaceEquiv : Surface T ≃ₜ ↥(lowerPiece f ∩ upperPiece f) :=
  (isEmbedding_comp_collar_zero f).toHomeomorph.trans
    (Homeomorph.setCongr (range_comp_collar_zero f))

theorem coe_surfaceEquiv (x : Surface T) :
    (surfaceEquiv f x : M) = f (collar T (x, 0)) := rfl

theorem weightMap_surfaceEquiv (x : Surface T) : weightMap f (surfaceEquiv f x) = x.1 := by
  rw [coe_surfaceEquiv, weightMap_apply, collar_zero]

/-- A point of the middle level as a point of the lower body. -/
def toLower (x : Surface T) : ↥(lowerPiece f) :=
  Set.inclusion inter_subset_left (surfaceEquiv f x)

theorem continuous_toLower : Continuous (toLower f) :=
  (continuous_inclusion inter_subset_left).comp (surfaceEquiv f).continuous

theorem weightMap_toLower (x : Surface T) : weightMap f (toLower f x) = x.1 :=
  weightMap_surfaceEquiv f x

theorem centrePoint_mem_lowerBody (τ : T.Simplex 3) : centrePoint T τ ∈ lowerBody T := by
  show pairMax (centrePoint T τ).1 ≤ 3 / 4
  rw [coe_centrePoint]
  exact (centroid_mem_thick (T := T) (t := τ.vertices) (by rw [τ.card_vertices]; omega) τ.2.2).2.1

/-- The centre of a tetrahedron in the lower body. -/
def lowerCentre (τ : T.Simplex 3) : ↥(lowerPiece f) :=
  ⟨f (centrePoint T τ), centrePoint T τ, centrePoint_mem_lowerBody τ, rfl⟩

/-- The piece of the lower body near a face. -/
def lowerNbhd (t : Finset (Fin n)) : Set ↥(lowerPiece f) :=
  (fun y : ↥(lowerPiece f) => weightMap f y) ⁻¹' thick T t

theorem isOpen_lowerNbhd (t : Finset (Fin n)) : IsOpen (lowerNbhd f t) := by
  have : lowerNbhd f t = ⋂ v ∈ t, {y : ↥(lowerPiece f) | 0 < weightMap f y v} := by
    ext y
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => h.2.2,
      fun h => ⟨(f.symm y.1).2, (mem_lowerPiece_iff f).1 y.2, h⟩⟩
  rw [this]
  exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const
    ((continuous_apply v).comp ((continuous_weightMap f).comp continuous_subtype_val))

theorem isSimplyConnected_lowerNbhd {t : Finset (Fin n)} (h3 : 3 ≤ t.card) (ht : t ∈ T.faces) :
    IsSimplyConnected (lowerNbhd f t) :=
  isSimplyConnected_preimage_weightMap f (starConvex_thick h3) (centroid_mem_thick h3 ht)
    (fun _ hx => hx.1) fun _ hx => (mem_lowerPiece_iff f).2 hx.2.1

theorem lowerNbhd_anti {t t' : Finset (Fin n)} (h : t ⊆ t') :
    lowerNbhd f t' ⊆ lowerNbhd f t :=
  preimage_mono (thick_anti h)

theorem isSimplyConnected_lowerNbhd_triangle (s : T.Simplex 2) :
    IsSimplyConnected (lowerNbhd f s.vertices) :=
  isSimplyConnected_lowerNbhd f s.card_vertices.ge s.2.2

theorem isSimplyConnected_lowerNbhd_tetrahedron (τ : T.Simplex 3) :
    IsSimplyConnected (lowerNbhd f τ.vertices) :=
  isSimplyConnected_lowerNbhd f (by rw [τ.card_vertices]; omega) τ.2.2

theorem lowerCentre_mem (τ : T.Simplex 3) : lowerCentre f τ ∈ lowerNbhd f τ.vertices := by
  show weightMap f (f (centrePoint T τ)) ∈ thick T τ.vertices
  rw [weightMap_apply, coe_centrePoint]
  exact centroid_mem_thick (by rw [τ.card_vertices]; omega) τ.2.2

theorem lowerCentre_sideTet_mem (s : T.Simplex 2) (b : Bool) :
    lowerCentre f (sideTet s b) ∈ lowerNbhd f s.vertices :=
  lowerNbhd_anti f (vertices_subset_sideTet s b) (lowerCentre_mem f _)

/-- A path through a triangle between the centres of its two tetrahedra. -/
def dualPath (s : T.Simplex 2) :
    Path (lowerCentre f (sideTet s false)) (lowerCentre f (sideTet s true)) :=
  ((isSimplyConnected_lowerNbhd_triangle f s).isPathConnected.joinedIn _
    (lowerCentre_sideTet_mem f s false) _ (lowerCentre_sideTet_mem f s true)).somePath

theorem range_dualPath_subset (s : T.Simplex 2) : range (dualPath f s) ⊆ lowerNbhd f s.vertices :=
  range_subset_iff.2 (JoinedIn.somePath_mem _)

variable {f} {x₀ : ↥(lowerPiece f)} (Q : ∀ τ, Quotient x₀ (lowerCentre f τ))

/-- The loop through a triangle. -/
def dualLoop (s : T.Simplex 2) : FundamentalGroup ↥(lowerPiece f) x₀ :=
  between ((Q (sideTet s false)).trans (mk (dualPath f s))) (Q (sideTet s true))

theorem lowerPiece_joinedIn [Nontrivial (Fin n)] (y : ↥(lowerPiece f)) :
    ∃ τ, Joined (lowerCentre f τ) y := by
  obtain ⟨s, hs⟩ := exists_mem_thick (T := T) (f.symm y.1).2 ((mem_lowerPiece_iff f).1 y.2)
  exact ⟨sideTet s false, ((isSimplyConnected_lowerNbhd_triangle f s).isPathConnected.joinedIn _
    (lowerCentre_sideTet_mem f s false) y hs).joined⟩

/-- There are classes of paths to the centres which continue one another along the tree. -/
theorem exists_centre_classes [Nontrivial (Fin n)] (x₀ : ↥(lowerPiece f)) {g : ℕ}
    {τ : Fin g → T.Simplex 2}
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => ∃ s, s ∉ range τ ∧
      s((triangleEnds T s).1, (triangleEnds T s).2) = s(a, b)) x y)
    (hbr : ∀ s, s ∉ range τ → ¬Relation.ReflTransGen (fun a b => ∃ s', s' ∉ range τ ∧
      s' ≠ s ∧ s((triangleEnds T s').1, (triangleEnds T s').2) = s(a, b))
        (triangleEnds T s).1 (triangleEnds T s).2) :
    ∃ Q : ∀ τ, Quotient x₀ (lowerCentre f τ), ∀ s, s ∉ range τ → dualLoop Q s = 1 := by
  classical
  obtain ⟨τ₀, h₀⟩ := lowerPiece_joinedIn x₀
  have hj : ∀ τ', Joined x₀ (lowerCentre f τ') := fun τ' => by
    refine h₀.symm.trans ?_
    induction hc τ₀ τ' with
    | refl => exact .refl _
    | @tail u v _ huv ih =>
      refine ih.trans ?_
      obtain ⟨s, -, hs⟩ := huv
      have hd : Joined (lowerCentre f (triangleEnds T s).2) (lowerCentre f (triangleEnds T s).1) :=
        ⟨dualPath f s⟩
      rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hd.symm, hd]
  obtain ⟨Q, hQ⟩ := exists_forest_classes (Finset.univ.filter fun s => s ∉ range τ)
    (fun s : T.Simplex 2 => sideTet s false) (fun s => sideTet s true)
    (fun τ' => mk (hj τ').somePath) (fun s => mk (dualPath f s)) fun s hs hr => by
      refine hbr s (Finset.mem_filter.1 hs).2 ?_
      have hmono := Relation.ReflTransGen.mono (p := fun a b => ∃ s', s' ∉ range τ ∧ s' ≠ s ∧
        s((triangleEnds T s').1, (triangleEnds T s').2) = s(a, b))
        (fun u v ⟨s', hs', hne, h⟩ => ⟨s', (Finset.mem_filter.1 hs').2, hne,
          Sym2.eq_swap.trans h⟩) _ _ hr
      clear hr
      have hsym : ∀ {u v}, Relation.ReflTransGen (fun a b => ∃ s', s' ∉ range τ ∧ s' ≠ s ∧
          s((triangleEnds T s').1, (triangleEnds T s').2) = s(a, b)) u v →
          Relation.ReflTransGen (fun a b => ∃ s', s' ∉ range τ ∧ s' ≠ s ∧
          s((triangleEnds T s').1, (triangleEnds T s').2) = s(a, b)) v u := by
        intro u v huv
        induction huv with
        | refl => exact .refl
        | tail _ hst ih =>
          obtain ⟨s', hs', hne, h⟩ := hst
          exact .head ⟨s', hs', hne, h.trans Sym2.eq_swap⟩ ih
      exact hsym hmono
  refine ⟨Q, fun s hs => ?_⟩
  rw [dualLoop, hQ s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩), between_self]

variable {g : ℕ} {τ : Fin g → T.Simplex 2}

theorem lift_extend (hτ : Injective τ) (hQ : ∀ s, s ∉ range τ → dualLoop Q s = 1)
    (s : T.Simplex 2) :
    FreeGroup.lift (fun j => dualLoop Q (τ j)) (Function.extend τ FreeGroup.of 1 s) =
      dualLoop Q s := by
  by_cases h : s ∈ range τ
  · obtain ⟨j, rfl⟩ := h
    rw [hτ.extend_apply, FreeGroup.lift_apply_of]
  · rw [Function.extend_apply' _ _ _ h, hQ s h, Pi.one_apply, map_one]

/-- The loops through the triangles outside the tree generate the group of the lower body. -/
theorem surjective_lift_dualLoop [Nontrivial (Fin n)] (hτ : Injective τ)
    (hQ : ∀ s, s ∉ range τ → dualLoop Q s = 1) :
    Surjective (FreeGroup.lift fun j => dualLoop Q (τ j)) := by
  rw [← MonoidHom.range_eq_top]
  set H := (FreeGroup.lift fun j => dualLoop Q (τ j)).range
  have hX : ∀ s, dualLoop Q s ∈ H := fun s => ⟨_, lift_extend Q hτ hQ s⟩
  obtain ⟨L, hL, hLc⟩ := exists_isFrame (W := fun s : T.Simplex 2 => lowerNbhd f s.vertices)
    (fun s => isSimplyConnected_lowerNbhd_triangle f s) (fun s => lowerCentre f (sideTet s false))
    (fun s => lowerCentre_sideTet_mem f s false) (fun s => Q (sideTet s false))
  refine hL.eq_top (fun s => isOpen_lowerNbhd f _)
    (fun y => exists_mem_thick (T := T) (f.symm y.1).2 ((mem_lowerPiece_iff f).1 y.2)) H ?_
  intro s s' x hs hs'
  rcases eq_or_ne s s' with rfl | hne
  · rw [between_self]; exact H.one_mem
  obtain ⟨b, b', hbb, hx⟩ := exists_sideTet_of_mem_thick hne hs hs'
  have hside : ∀ s b (hm : lowerCentre f (sideTet s b) ∈ lowerNbhd f s.vertices),
      between (L s _ hm) (Q (sideTet s b)) ∈ H := fun s b hm => by
    cases b
    · rw [hLc s, between_self]; exact H.one_mem
    · rw [← hL s _ _ (lowerCentre_sideTet_mem f s false) hm (dualPath f s)
        (range_dualPath_subset f s), hLc s]
      exact hX s
  obtain ⟨q, hq⟩ : ∃ q : Path (lowerCentre f (sideTet s b)) x,
      range q ⊆ lowerNbhd f (sideTet s b).vertices :=
    ⟨_, range_subset_iff.2 ((isSimplyConnected_lowerNbhd_tetrahedron f (sideTet s b)
      ).isPathConnected.joinedIn _ (lowerCentre_mem f _) x hx).somePath_mem⟩
  have hsub' : (sideTet s b).vertices = (sideTet s' b').vertices := congrArg _ hbb
  have hm' : lowerCentre f (sideTet s b) ∈ lowerNbhd f s'.vertices :=
    hbb ▸ lowerCentre_sideTet_mem f s' b'
  rw [← hL s _ x (lowerCentre_sideTet_mem f s b) hs q
      (hq.trans (lowerNbhd_anti f (vertices_subset_sideTet s b))),
    ← hL s' _ x hm' hs' q (hq.trans (lowerNbhd_anti f (hsub' ▸ vertices_subset_sideTet s' b'))),
    between_trans, ← between_mul _ (Q (sideTet s b)) _, ← inv_between (L s' _ hm')]
  refine H.mul_mem (H.inv_mem ?_) (hside s b _)
  have : ∀ τ' (h : τ' = sideTet s' b') (hm : lowerCentre f τ' ∈ lowerNbhd f s'.vertices),
      between (L s' _ hm) (Q τ') ∈ H := by
    rintro _ rfl hm
    exact hside s' b' hm
  exact this _ hbb hm'

/-- A path through one triangle from the centre of one of its tetrahedra to that of another. -/
theorem between_route (s : T.Simplex 2) (b b' : Bool)
    (r : Path (lowerCentre f (sideTet s b)) (lowerCentre f (sideTet s b')))
    (hr : range r ⊆ lowerNbhd f s.vertices) :
    between ((Q (sideTet s b)).trans (mk r)) (Q (sideTet s b')) =
      dualLoop Q s ^ ((cond b' 1 0 : ℤ) - cond b 1 0) := by
  have key : ∀ {x y} {p q : Path x y}, range p ⊆ lowerNbhd f s.vertices →
      range q ⊆ lowerNbhd f s.vertices → mk p = mk q := fun hp hq =>
    mk_eq_of_range_subset (isSimplyConnected_lowerNbhd_triangle f s) hp hq
  have hd := range_dualPath_subset f s
  cases b <;> cases b' <;> simp only [cond_true, cond_false, sub_self, zero_sub, sub_zero,
    zpow_zero, zpow_one, zpow_neg]
  · rw [key hr (q := Path.refl _) (by simpa using lowerCentre_sideTet_mem f s false),
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl, between_self]
  · rw [key hr hd]
    rfl
  · rw [key hr (q := (dualPath f s).symm) (by simpa using hd), between_trans_left,
      ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, ← inv_between]
    rfl
  · rw [key hr (q := Path.refl _) (by simpa using lowerCentre_sideTet_mem f s true),
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl, between_self]

theorem surfacePoint_mem_thick (F : Flag T) (q : box) :
    (surfacePoint F q).1 ∈ thick T (F.1.face (F.2 3)).vertices := by
  refine ⟨(surfacePoint F q).2.1, (surfacePoint F q).2.2.le, fun v hv => ?_⟩
  rw [Simplex.vertices_face, Finset.mem_erase] at hv
  obtain ⟨k, rfl⟩ := exists_vertexAt_eq hv.2
  show 0 < place F (weights (3 / 4) q.1) (vertexAt F k)
  rw [place_vertexAt]
  have hk : k ≠ 3 := fun e => hv.1 (by rw [e]; rfl)
  exact (weights_two_pos q).trans_le (antitone_weights three_quarters_mem q.2
    (show k ≤ 2 by omega))

theorem surfacePoint_mem_thick_tetrahedron (F : Flag T) {q : box} (hq : 0 < q.1.2) :
    (surfacePoint F q).1 ∈ thick T F.1.vertices :=
  ⟨(surfacePoint F q).2.1, (surfacePoint F q).2.2.le,
    (surfacePoint_mem_lowerRegion_iff F q F.1).2 ⟨hq, rfl⟩⟩

variable (f) in
/-- The curve of a wire in the lower body, from the middle before the first passing. -/
def wireLoop (e : T.Simplex 1) :
    Path (toLower f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹)))
      (toLower f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹))) where
  toFun t := toLower f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹ + t))
  continuous_toFun := (continuous_toLower f).comp
    ((upperLoop e).contMDiff_path.continuous.comp (by fun_prop))
  source' := by simp
  target' := by
    show toLower f ((upperLoop e).path (_ + ((1 : unitInterval) : ℝ))) = _
    rw [Set.Icc.coe_one, (upperLoop e).periodic_path]

/-- **The loop of a wire.**  Based through the tail of its first passing, it is the inverse of
the word of the wire. -/
theorem between_wireLoop (hτ : Injective τ) (hQ : ∀ s, s ∉ range τ → dualLoop Q s = 1)
    (e : T.Simplex 1)
    (q : Path (lowerCentre f (wireTail T (wireCrossing T e 0)).1)
      (toLower f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹))))
    (hq : range q ⊆ lowerNbhd f (wireTail T (wireCrossing T e 0)).1.vertices) :
    between (((Q _).trans (mk q)).trans (mk (wireLoop f e))) ((Q _).trans (mk q)) =
      (FreeGroup.lift (fun j => dualLoop Q (τ j)) (wireWord T τ e))⁻¹ := by
  let L := wireLength T e
  have hL0 : 0 < L := wireLength_pos T e
  have hLR : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  set γ := wireLoop f e with hγ
  let u₀ : ℝ := -(2 * (L : ℝ))⁻¹
  have hu₀ : u₀ = -(2 * (L : ℝ))⁻¹ := rfl
  let P : ℕ → T.Simplex 2 × Fin 3 := fun k => wireCrossing T e k
  let tail : ℕ → T.Simplex 3 := fun k => (wireTail T (P k)).1
  let t : ℕ → unitInterval := fun k => ⟨((min k L : ℕ) : ℝ) / L, by positivity, by
    rw [div_le_one hLR]; exact_mod_cast min_le_right k L⟩
  -- a point of the curve on the `k`-th passing
  have hpt : ∀ (k : ℕ) (w : ℝ), |w| ≤ 1 → ∀ r : unitInterval,
      (L : ℝ) * (u₀ + r) = k + w / 2 →
      γ r ∈ lowerNbhd f (P k).1.vertices ∧
        (w = -1 → γ r ∈ lowerNbhd f (tail k).vertices) := by
    intro k w hw r hr
    obtain ⟨h1, h2⟩ := abs_le.1 hw
    have hpath : (upperLoop e).path (u₀ + r) = (upperLoop e).segment k w :=
      (upperLoop e).path_eq hw (by rw [show ((upperLoop e).length : ℝ) = L from rfl]; exact_mod_cast hr)
    have hmem : ∀ t', γ r ∈ lowerNbhd f t' ↔ ((upperLoop e).segment (k : ℤ) w).1 ∈ thick T t' :=
      fun t' => by
        show weightMap f (toLower f ((upperLoop e).path (u₀ + r))) ∈ thick T t' ↔ _
        rw [weightMap_toLower, hpath]
    rw [hmem, hmem]
    refine ⟨?_, fun hwm => ?_⟩
    · rcases le_total w 0 with h | h
      · rw [Loop.segment_eq_back _ h]
        simpa [upperLoop, face_crossingFlag, P] using
          surfacePoint_mem_thick (crossingFlag (P k) (tailSign (P k).2)) (axisPoint .upperSide (-w))
      · rw [Loop.segment_eq_fore _ h]
        simpa [upperLoop, face_crossingFlag, P] using
          surfacePoint_mem_thick (crossingFlag (P k) (-tailSign (P k).2)) (axisPoint .upperSide w)
    · subst hwm
      rw [Loop.segment_eq_back _ (by norm_num), neg_neg]
      exact surfacePoint_mem_thick_tetrahedron (crossingFlag (P k) (tailSign (P k).2))
        (by rw [axisPoint_upperSide (by norm_num)]; norm_num)
  have htk : ∀ k ≤ L, (L : ℝ) * (u₀ + t k) = k + (-1 : ℝ) / 2 := fun k hk => by
    simp only [t, min_eq_left hk, hu₀]
    field_simp
    ring
  have hcut : ∀ k, γ (t k) ∈ lowerNbhd f (tail (min k L)).vertices := fun k => by
    refine (hpt (min k L) (-1) (by norm_num) (t k) ?_).2 rfl
    have := htk (min k L) (min_le_right _ _)
    simpa [t] using this
  let qk : ∀ k, Path (lowerCentre f (tail (min k L))) (γ (t k)) := fun k =>
    ((isSimplyConnected_lowerNbhd_tetrahedron f (tail (min k L))).isPathConnected.joinedIn _
      (lowerCentre_mem f _) _ (hcut k)).somePath
  have hqk : ∀ k, range (qk k) ⊆ lowerNbhd f (tail (min k L)).vertices := fun k =>
    range_subset_iff.2 (JoinedIn.somePath_mem _)
  have hprod := between_subpath_eq_prod γ t (fun k => (Q _).trans (mk (qk k))) L
  -- the two ends are the given one
  have hend : ∀ (a b : ↥(lowerPiece f)) (τa τb : T.Simplex 3) (p : Path a b)
      (qa : Path (lowerCentre f τa) a) (qb : Path (lowerCentre f τb) b),
      τa = tail 0 → τb = tail 0 → a = γ 0 → b = γ 0 → (∀ r, p r = γ r) →
      range qa ⊆ lowerNbhd f τa.vertices → range qb ⊆ lowerNbhd f τb.vertices →
      between (((Q τa).trans (mk qa)).trans (mk p)) ((Q τb).trans (mk qb)) =
        between (((Q _).trans (mk q)).trans (mk γ)) ((Q _).trans (mk q)) := by
    intro a b τa τb p qa qb ea eb ha hb hp hqa hqb
    rw [γ.source] at ha hb
    subst ea eb ha hb
    obtain rfl : p = γ := Path.ext (funext hp)
    have h := isSimplyConnected_lowerNbhd_tetrahedron f (tail 0)
    rw [mk_eq_of_range_subset h hqa hq, mk_eq_of_range_subset h hqb hq]
    rfl
  have h0 : t 0 = 0 := Subtype.ext (by simp [t])
  have h1 : t L = 1 := Subtype.ext (by simp [t, hLR.ne'])
  have hPL : P L = P 0 := by
    simpa [P] using periodic_wireCrossing T e 0
  rw [← hend _ _ _ _ (γ.subpath (t 0) (t L)) (qk 0) (qk L)
    (by simp only [Nat.zero_min]) (by simp only [min_self, tail, hPL]) (by rw [h0])
    (by rw [h1, γ.target, γ.source]) ?_ (hqk 0) (hqk L), hprod, wireWord, map_list_prod,
    List.prod_inv_reverse, wireList, List.map_map, List.map_map, List.map_map]
  · refine congrArg (fun l : List _ => l.reverse.prod) (List.map_congr_left fun k hk => ?_)
    have hk' : k < L := List.mem_range.1 hk
    simp only [comp_apply, map_zpow, lift_extend Q hτ hQ]
    -- the step across one triangle
    have hhead : tail (k + 1) = (wireHead T (P k)).1 := by
      show (wireTail T (wireCrossing T e ((k + 1 : ℕ) : ℤ))).1 = _
      rw [Nat.cast_succ, wireCrossing_succ, wireTail_wireStep]
    have hmid : range (γ.subpath (t k) (t (k + 1))) ⊆ lowerNbhd f (P k).1.vertices := by
      have hle : t k ≤ t (k + 1) := by
        show ((min k L : ℕ) : ℝ) / L ≤ ((min (k + 1) L : ℕ) : ℝ) / L
        gcongr
        exact k.le_succ
      rw [Path.range_subpath_of_le _ _ _ hle]
      rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
      have a1 : (t k : ℝ) ≤ r := hr1
      have a2 : (r : ℝ) ≤ t (k + 1) := hr2
      have e1 := htk k hk'.le
      have e2 := htk (k + 1) hk'
      push_cast at e2
      refine (hpt k (2 * ((L : ℝ) * (u₀ + r) - k)) (abs_le.2 ⟨?_, ?_⟩) r (by ring)).1
      · nlinarith [mul_le_mul_of_nonneg_left a1 hLR.le]
      · nlinarith [mul_le_mul_of_nonneg_left a2 hLR.le]
    obtain ⟨bt, hbt, hbh, hexp⟩ : ∃ bt : Bool, tail k = sideTet (P k).1 bt ∧
        tail (k + 1) = sideTet (P k).1 (!bt) ∧
        ((cond (!bt) 1 0 : ℤ) - cond bt 1 0) = -((tailSign (P k).2 : ℤˣ) : ℤ) := by
      rw [hhead]
      rcases Int.units_eq_one_or (tailSign (P k).2) with hs | hs
      · exact ⟨true, by simp [tail, wireTail, sideTet, hs], by simp [wireHead, sideTet, hs],
          by simp [hs]⟩
      · exact ⟨false, by simp [tail, wireTail, sideTet, hs], by simp [wireHead, sideTet, hs],
          by simp [hs]⟩
    have step : ∀ (τa τb : T.Simplex 3) (qa : Path (lowerCentre f τa) (γ (t k)))
        (qb : Path (lowerCentre f τb) (γ (t (k + 1)))),
        τa = sideTet (P k).1 bt → τb = sideTet (P k).1 (!bt) →
        range qa ⊆ lowerNbhd f τa.vertices → range qb ⊆ lowerNbhd f τb.vertices →
        between (((Q τa).trans (mk qa)).trans (mk (γ.subpath (t k) (t (k + 1)))))
          ((Q τb).trans (mk qb)) = dualLoop Q (P k).1 ^ (-((tailSign (P k).2 : ℤˣ) : ℤ)) := by
      intro τa τb qa qb ea eb hqa hqb
      subst ea eb
      rw [← between_trans _ ((Q _).trans (mk qb)) (mk qb).symm,
        Path.Homotopic.Quotient.trans_assoc _ (mk qb), Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
        between_route Q (P k).1 bt (!bt) _ ?_, hexp]
      simp only [Path.trans_range, Path.symm_range]
      exact union_subset (hqa.trans (lowerNbhd_anti f (vertices_subset_sideTet _ _)))
        (union_subset hmid (hqb.trans (lowerNbhd_anti f (vertices_subset_sideTet _ _))))
    refine (step _ _ (qk k) (qk (k + 1)) (by rw [min_eq_left hk'.le, hbt])
      (by rw [min_eq_left (Nat.succ_le_of_lt hk'), hbh]) (hqk k) (hqk (k + 1))).trans ?_
    exact zpow_neg _ _
  · intro r
    show γ (Set.Icc.convexComb (t 0) (t L) r) = γ r
    rw [h0, h1]
    simp

end Gauge.SplittingTorsion
