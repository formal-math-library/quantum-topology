/-
Loops of the middle surface that cross the circles of the edges once.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Dual
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Upper

/-!
# Loops that cross the circles once

Near a point of the middle surface off the circles of the edges outside the tree the classes of
paths to the vertices give one class of paths: where two vertices weigh more than a quarter either
their edge is in the tree or one outweighs the other.  So a loop of the middle surface that meets
these circles at one time only is, in the upper body, trivial or the loop of that edge or its
reverse.

* `Gauge.SplittingTorsion.strictNbhd`: the pieces off the circles.
* `Gauge.SplittingTorsion.exists_vertex_classes_singleCrossing`: the loops that cross once.
-/

noncomputable section

open Set Function Topology
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram Canon.OrderedSimplicialComplex
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open FramedCover

namespace Gauge.SplittingTorsion

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} [Nontrivial (Fin n)] {M : Type*}
  [TopologicalSpace M] (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M) {g : ℕ}
  (σ : Fin g → T.Simplex 1)

/-- The points near a vertex where it outweighs its neighbours along the edges `σ`. -/
def strictNbhd (v : Fin n) : Set ↥(upperPiece f) :=
  upperNbhd f {v} ∩ {y | ∀ i, v ∈ (σ i).vertices → ∀ w ∈ (σ i).vertices, w ≠ v →
    weightMap f y w < weightMap f y v}

omit [Nontrivial (Fin n)] in
theorem isOpen_strictNbhd (v : Fin n) : IsOpen (strictNbhd f σ v) := by
  refine (isOpen_upperNbhd f {v}).inter ?_
  simp only [Set.ofPred_forall]
  have hw : ∀ w, Continuous fun y : ↥(upperPiece f) => weightMap f y w := fun w =>
    (continuous_apply w).comp ((continuous_weightMap f).comp continuous_subtype_val)
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (hw w) (hw v)

omit [Nontrivial (Fin n)] in
/-- Two such pieces meet only along other edges than the `σ i`. -/
theorem notMem_range_of_mem_strictNbhd {u w : Fin n} (hne : u ≠ w) {e : T.Simplex 1}
    (he : e.vertices = {u, w}) {y : ↥(upperPiece f)} (hu : y ∈ strictNbhd f σ u)
    (hw : y ∈ strictNbhd f σ w) : e ∉ range σ := by
  rintro ⟨i, rfl⟩
  have hu' : u ∈ (σ i).vertices := he ▸ Finset.mem_insert_self u {w}
  have hw' : w ∈ (σ i).vertices := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  exact lt_asymm (hu.2 i hu' w hw' hne.symm) (hw.2 i hw' u hu' hne)

/-- A point of the middle surface is in one of the pieces unless it is on one of the circles. -/
theorem exists_mem_strictNbhd_or_upperCircle (z : ↥(lowerPiece f ∩ upperPiece f)) :
    (∃ v, Set.inclusion inter_subset_right z ∈ strictNbhd f σ v) ∨
      ∃ i, (surfaceEquiv f).symm z ∈ upperCircle (σ i) := by
  set y := (surfaceEquiv f).symm z with hy
  have hwt : ∀ w, weightMap f (Set.inclusion inter_subset_right z : ↥(upperPiece f)) w = y.1 w :=
    fun w => by
      rw [← weightMap_surfaceEquiv f y, hy, Homeomorph.apply_symm_apply]
  have : Nonempty (Fin n) := Nontrivial.to_nonempty
  obtain ⟨v, hv⟩ := Finite.exists_max fun w => y.1 w
  obtain ⟨p, q, hpq, hle⟩ := exists_pair_le (x := y.1) (by rw [y.2.2]; norm_num)
  rw [y.2.2] at hle
  have h38 : 3 / 8 ≤ y.1 v := by linarith [hv p, hv q]
  by_cases h : ∀ i, v ∈ (σ i).vertices → ∀ w ∈ (σ i).vertices, w ≠ v → y.1 w < y.1 v
  · refine .inl ⟨v, ⟨?_, ?_⟩⟩
    · exact ⟨(f.symm _).2, (mem_upperPiece_iff f).1 z.2.2, fun w hw => by
        dsimp only
        rw [Finset.mem_singleton.1 hw, hwt]
        linarith⟩
    · intro i hi w hw hwv
      rw [hwt, hwt]
      exact h i hi w hw hwv
  · push Not at h
    obtain ⟨i, hi, w, hw, hwv, hvw⟩ := h
    have hsum := add_le_pairMax y.1 hwv
    rw [y.2.2] at hsum
    have hyw : y.1 w = 3 / 8 := by linarith [hv w]
    have hyv : y.1 v = 3 / 8 := by linarith [hv w]
    refine .inr ⟨i, ?_⟩
    rw [vertices_edge, Finset.mem_insert, Finset.mem_singleton] at hi hw
    rcases hi with hi | hi <;> rcases hw with hw | hw <;> subst hi hw
    · exact absurd rfl hwv
    · exact ⟨hyv, hyw⟩
    · exact ⟨hyw, hyv⟩
    · exact absurd rfl hwv

variable {f σ} {x₁ : ↥(upperPiece f)} {P : ∀ v, Quotient x₁ (upperVertex f v)}
  {L : ∀ (v : Fin n) x, x ∈ upperNbhd f {v} → Quotient x₁ x}

/-- The frames of the pieces agree where they meet. -/
theorem between_frame_strictNbhd (hL : IsFrame (fun v => upperNbhd f {v}) L)
    (hLc : ∀ v, L v (upperVertex f v) (upperVertex_mem f v) = P v)
    (hP : ∀ e, e ∉ range σ → upperEdgeLoop P e = 1) {u w : Fin n} {x : ↥(upperPiece f)}
    (hu : x ∈ strictNbhd f σ u) (hw : x ∈ strictNbhd f σ w) :
    between (L u x hu.1) (L w x hw.1) = 1 := by
  rcases eq_or_ne u w with rfl | hne
  · rw [between_self]
  obtain ⟨e, he, hx⟩ := exists_edge_of_mem_heavy hne hu.1 hw.1
  have hu' : u ∈ e.vertices := he ▸ Finset.mem_insert_self u {w}
  have hw' : w ∈ e.vertices := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  have h1 := hP e (notMem_range_of_mem_strictNbhd f σ hne he hu hw)
  rw [vertices_edge, Finset.mem_insert, Finset.mem_singleton] at hu' hw'
  rcases hu' with rfl | rfl <;> rcases hw' with rfl | rfl
  · exact absurd rfl hne
  · rw [between_frame_edge P hL hLc e hx, h1]
  · rw [← inv_between, between_frame_edge P hL hLc e hx, h1, inv_one]
  · exact absurd rfl hne

/-- A path off the circles has a trivial class between the frames at its ends. -/
theorem between_path_strictNbhd (hL : IsFrame (fun v => upperNbhd f {v}) L)
    (hLc : ∀ v, L v (upperVertex f v) (upperVertex_mem f v) = P v)
    (hP : ∀ e, e ∉ range σ → upperEdgeLoop P e = 1) {a b : ↥(upperPiece f)} (γ : Path a b)
    (hγ : ∀ t, ∃ v, γ t ∈ strictNbhd f σ v) {u w : Fin n} (ha : a ∈ strictNbhd f σ u)
    (hb : b ∈ strictNbhd f σ w) : between ((L u a ha.1).trans (mk γ)) (L w b hb.1) = 1 :=
  Subgroup.mem_bot.1 (IsFrame.between_mem (W := strictNbhd f σ) (L := fun v x hx => L v x hx.1)
    (fun i a b ha hb p hp => hL i a b ha.1 hb.1 p fun _ hy => (hp hy).1) (isOpen_strictNbhd f σ) ⊥
    (fun _ _ _ hi hj => Subgroup.mem_bot.2 (between_frame_strictNbhd hL hLc hP hi hj)) γ hγ ha hb)

/-- A path near an edge from one of the pieces to another has between their frames the trivial
class, the loop of the edge or its reverse. -/
theorem between_path_upperNbhd (hL : IsFrame (fun v => upperNbhd f {v}) L)
    (hLc : ∀ v, L v (upperVertex f v) (upperVertex_mem f v) = P v) (e : T.Simplex 1)
    {a b : ↥(upperPiece f)} (γ : Path a b) (hγ : range γ ⊆ upperNbhd f e.vertices) {u w : Fin n}
    (ha : a ∈ upperNbhd f {u}) (hb : b ∈ upperNbhd f {w}) :
    between ((L u a ha).trans (mk γ)) (L w b hb) ∈
      ({1, upperEdgeLoop P e, (upperEdgeLoop P e)⁻¹} : Set (FundamentalGroup _ x₁)) := by
  have hae : a ∈ upperNbhd f e.vertices := hγ ⟨0, γ.source⟩
  have hbe : b ∈ upperNbhd f e.vertices := hγ ⟨1, γ.target⟩
  have hmem : ∀ {y : ↥(upperPiece f)} {v}, y ∈ upperNbhd f e.vertices → y ∈ upperNbhd f {v} →
      v = e.1 0 ∨ v = e.1 1 := fun {y v} hy hv => by
    obtain ⟨p, q, hpq, hle⟩ := exists_pair_le (lt_of_lt_of_le (by norm_num) hy.2.1)
    have hsub : e.vertices ⊆ {p, q} := fun x hx =>
      mem_pair_of_quarter_lt hy.1 hpq (hy.2.1.trans hle) (hy.2.2 x hx)
    have heq : e.vertices = {p, q} := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hpq, e.card_vertices])
    have := mem_pair_of_quarter_lt hy.1 hpq (hy.2.1.trans hle)
      (hv.2.2 v (Finset.mem_singleton_self v))
    rwa [← heq, vertices_edge, Finset.mem_insert, Finset.mem_singleton] at this
  have hb' : ∀ {v}, v = e.1 0 ∨ v = e.1 1 → b ∈ upperNbhd f {v} := fun {v} hv =>
    upperNbhd_anti f (by
      rw [Finset.singleton_subset_iff, vertices_edge, Finset.mem_insert, Finset.mem_singleton]
      exact hv) hbe
  have hu := hmem hae ha
  have hw := hmem hbe hb
  rw [hL u a b ha (hb' hu) γ (hγ.trans (upperNbhd_anti f (by
    rw [Finset.singleton_subset_iff, vertices_edge, Finset.mem_insert, Finset.mem_singleton]
    exact hu)))]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · exact .inl (between_self _)
  · exact .inr (.inl (between_frame_edge P hL hLc e hbe _ _))
  · exact .inr (.inr (by rw [← inv_between, between_frame_edge P hL hLc e hbe]))
  · exact .inl (between_self _)

omit [Nontrivial (Fin n)] in
/-- A loop cut at two times. -/
theorem fromPath_eq_prod_three {x : ↥(upperPiece f)} (γ : Path x x) (A : Quotient x₁ x)
    (a b : unitInterval) (B : Quotient x₁ (γ a)) (C : Quotient x₁ (γ b)) :
    between (A.trans (mk γ)) A =
      between (C.trans (mk ((γ.subpath b 1).cast rfl γ.target.symm))) A *
      between (B.trans (mk (γ.subpath a b))) C *
      between (A.trans (mk ((γ.subpath 0 a).cast γ.source.symm rfl))) B := by
  have e : mk γ = mk (((γ.subpath 0 a).cast γ.source.symm rfl).trans
      ((γ.subpath a b).trans ((γ.subpath b 1).cast rfl γ.target.symm))) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
    have h1 : ∀ {y z : ↥(upperPiece f)} (hy : y = γ 0) (hz : z = γ 1),
        mk (γ.cast (hy.trans γ.source) (hz.trans γ.target)) =
          (mk ((γ.subpath 0 a).cast hy rfl)).trans
            ((mk (γ.subpath a b)).trans (mk ((γ.subpath b 1).cast rfl hz))) := by
      rintro _ _ rfl rfl
      simp only [Path.cast_rfl_rfl, ← Path.Homotopic.Quotient.mk_trans]
      refine (Path.Homotopic.Quotient.eq.2 ?_).symm
      rw [show γ.cast _ _ = γ.subpath 0 1 from (Path.subpath_zero_one γ).symm]
      exact (Path.Homotopic.hcomp ⟨Path.Homotopy.refl _⟩
        ⟨Path.Homotopy.subpathTransSubpath γ a b 1⟩).trans
          ⟨Path.Homotopy.subpathTransSubpath γ 0 a 1⟩
    exact (h1 γ.source.symm γ.target.symm)
  rw [e, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    ← between_mul _ (B.trans ((mk (γ.subpath a b)).trans
      (mk ((γ.subpath b 1).cast rfl γ.target.symm)))) A]
  congr 1
  · rw [← Path.Homotopic.Quotient.trans_assoc, ← between_mul _
      (C.trans (mk ((γ.subpath b 1).cast rfl γ.target.symm))) A, between_trans]
  · rw [← Path.Homotopic.Quotient.trans_assoc, between_trans]

/-- **Loops that cross once.**  There are classes of paths to the vertices, continuing one
another along the tree, such that a loop of the middle surface at the base point that meets the
circles of the edges outside the tree at most at one time, and then on the circle of `σ i`, is
trivial, the loop of `σ i` or its reverse in the upper body. -/
theorem exists_vertex_classes_singleCrossing
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => ∃ e, e ∉ range σ ∧
      s((edgeEnds T e).1, (edgeEnds T e).2) = s(a, b)) x y)
    (hbr : ∀ e, e ∉ range σ → ¬Relation.ReflTransGen (fun a b => ∃ e', e' ∉ range σ ∧
      e' ≠ e ∧ s((edgeEnds T e').1, (edgeEnds T e').2) = s(a, b))
        (edgeEnds T e).1 (edgeEnds T e).2)
    (x₀ : ↥(lowerPiece f ∩ upperPiece f)) :
    ∃ P : ∀ v, Quotient (Set.inclusion inter_subset_right x₀ : ↥(upperPiece f)) (upperVertex f v),
      (∀ e, e ∉ range σ → upperEdgeLoop P e = 1) ∧
      ∀ (i : Fin g) (l : Path x₀ x₀) (t₀ : unitInterval),
        (∀ t j (y : Surface T), y ∈ upperCircle (σ j) → (l t : M) = f (collar T (y, 0)) →
          j = i ∧ t = t₀) →
        FundamentalGroup.map
            ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x₀
            (FundamentalGroup.fromPath (mk l)) ∈
          ({1, upperEdgeLoop P (σ i), (upperEdgeLoop P (σ i))⁻¹} : Set (FundamentalGroup _ _)) := by
  set incl : ↥(lowerPiece f ∩ upperPiece f) → ↥(upperPiece f) :=
    Set.inclusion inter_subset_right
  obtain ⟨P₀, hP₀⟩ := exists_vertex_classes (incl x₀) hc hbr
  -- a vertex near the base point, a piece of it if there is one
  obtain ⟨v₀, hv₀, hstrict⟩ : ∃ v, incl x₀ ∈ upperNbhd f {v} ∧
      ((∃ w, incl x₀ ∈ strictNbhd f σ w) → incl x₀ ∈ strictNbhd f σ v) := by
    by_cases h : ∃ w, incl x₀ ∈ strictNbhd f σ w
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, hw.1, fun _ => hw⟩
    · obtain ⟨v, hv⟩ := exists_mem_heavy (T := T) (f.symm (incl x₀).1).2
        ((mem_upperPiece_iff f).1 (incl x₀).2)
      exact ⟨v, hv, fun h' => absurd h' h⟩
  -- move the classes so that the frame of that vertex is trivial at the base point
  obtain ⟨q, hq⟩ : ∃ q : Path (upperVertex f v₀) (incl x₀), range q ⊆ upperNbhd f {v₀} :=
    ⟨_, range_subset_iff.2 ((isSimplyConnected_upperNbhd_singleton f v₀).isPathConnected.joinedIn
      _ (upperVertex_mem f v₀) _ hv₀).somePath_mem⟩
  set c : FundamentalGroup ↥(upperPiece f) (incl x₀) :=
    FundamentalGroup.fromPath ((P₀ v₀).trans (mk q)).symm
  let P : ∀ v, Quotient (incl x₀) (upperVertex f v) := fun v =>
    (FundamentalGroup.toPath c).trans (P₀ v)
  have hPe : ∀ e, e ∉ range σ → upperEdgeLoop P e = 1 := fun e he => by
    have h := hP₀ e he
    rw [upperEdgeLoop] at h ⊢
    rw [show P (e.1 0) = (FundamentalGroup.toPath c).trans (P₀ (e.1 0)) from rfl,
      Path.Homotopic.Quotient.trans_assoc, between_toPath_trans,
      show P (e.1 1) = (FundamentalGroup.toPath c).trans (P₀ (e.1 1)) from rfl,
      between_toPath_trans_right, h, mul_one, inv_mul_cancel]
  obtain ⟨L, hL, hLc⟩ := exists_isFrame (W := fun v : Fin n => upperNbhd f {v})
    (isSimplyConnected_upperNbhd_singleton f) (upperVertex f) (upperVertex_mem f) P
  have hbase : L v₀ (incl x₀) hv₀ = Path.Homotopic.Quotient.refl _ := by
    rw [← hL v₀ _ _ (upperVertex_mem f v₀) hv₀ q hq, hLc]
    show (((P₀ v₀).trans (mk q)).symm.trans (P₀ v₀)).trans (mk q) = _
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans]
  refine ⟨P, hPe, fun i l t₀ hl => ?_⟩
  set γ : Path (incl x₀) (incl x₀) := l.map (continuous_inclusion inter_subset_right) with hγ
  have hgood : ∀ t, t ≠ t₀ → ∃ v, γ t ∈ strictNbhd f σ v := fun t ht => by
    refine (exists_mem_strictNbhd_or_upperCircle f σ (l t)).resolve_right ?_
    rintro ⟨j, hj⟩
    refine ht (hl t j _ hj ?_).2
    rw [← coe_surfaceEquiv, Homeomorph.apply_symm_apply]
  have hv₀' : incl x₀ ∈ strictNbhd f σ v₀ := hstrict (by
    rcases eq_or_ne (0 : unitInterval) t₀ with h | h
    · obtain ⟨v, hv⟩ := hgood 1 (h ▸ fun e => zero_ne_one e.symm)
      exact ⟨v, by rwa [γ.target] at hv⟩
    · obtain ⟨v, hv⟩ := hgood 0 h
      exact ⟨v, by rwa [γ.source] at hv⟩)
  rw [show FundamentalGroup.map _ x₀ (FundamentalGroup.fromPath (mk l)) =
      between ((L v₀ (incl x₀) hv₀).trans (mk γ)) (L v₀ (incl x₀) hv₀) by
    rw [hbase, Path.Homotopic.Quotient.refl_trans]
    exact (Path.Homotopic.Quotient.trans_refl (mk γ)).symm.trans (congrArg _ (by
      rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]))]
  by_cases hmeet : ∀ t, ∃ v, γ t ∈ strictNbhd f σ v
  · exact .inl (between_path_strictNbhd hL hLc hPe γ hmeet hv₀' hv₀')
  push Not at hmeet
  obtain ⟨t₁, ht₁⟩ := hmeet
  obtain rfl : t₁ = t₀ := by_contra fun h => by
    obtain ⟨v, hv⟩ := hgood t₁ h
    exact ht₁ v hv
  have hmid : γ t₁ ∈ upperNbhd f (σ i).vertices := by
    obtain ⟨j, hj⟩ := (exists_mem_strictNbhd_or_upperCircle f σ (l t₁)).resolve_left
      fun ⟨v, hv⟩ => ht₁ v hv
    obtain ⟨rfl, -⟩ := hl t₁ j _ hj (by rw [← coe_surfaceEquiv, Homeomorph.apply_symm_apply])
    have := mem_heavy_of_mem_upperCircle hj
    rwa [← weightMap_surfaceEquiv f, Homeomorph.apply_symm_apply] at this
  have h0 : (0 : unitInterval) < t₁ := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    subst h
    exact ht₁ v₀ (by rw [γ.source]; exact hv₀')
  have h1 : t₁ < 1 := by
    refine lt_of_le_of_ne le_top fun h => ?_
    subst h
    exact ht₁ v₀ (by rw [γ.target]; exact hv₀')
  -- two times on either side, close enough
  have hopen : γ ⁻¹' upperNbhd f (σ i).vertices ∈ 𝓝 t₁ :=
    ((isOpen_upperNbhd f _).preimage γ.continuous).mem_nhds hmid
  obtain ⟨a, ha, hsuba⟩ := exists_Ioc_subset_of_mem_nhds hopen ⟨0, h0⟩
  obtain ⟨b, hb, hsubb⟩ := exists_Ico_subset_of_mem_nhds hopen ⟨1, h1⟩
  obtain ⟨a', ha1, ha2⟩ := exists_between ha
  obtain ⟨b', hb1, hb2⟩ := exists_between hb
  obtain ⟨u, hu⟩ := hgood a' ha2.ne
  obtain ⟨w, hw⟩ := hgood b' hb1.ne'
  rw [fromPath_eq_prod_three γ _ a' b' (L u _ hu.1) (L w _ hw.1)]
  have hrange : ∀ (s t : unitInterval), s ≤ t →
      range (γ.subpath s t) = γ '' Icc s t := fun s t h => Path.range_subpath_of_le γ _ _ h
  rw [between_path_strictNbhd hL hLc hPe _ ?_ hw hv₀',
    between_path_strictNbhd hL hLc hPe _ ?_ hv₀' hu, one_mul, mul_one]
  · refine between_path_upperNbhd hL hLc (σ i) _ ?_ hu.1 hw.1
    rw [hrange a' b' (ha2.trans hb1).le]
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t t₁ with h | h
    · exact hsuba ⟨ha1.trans_le ht.1, h⟩
    · exact hsubb ⟨h, ht.2.trans_lt hb2⟩
  · intro t
    have ht : γ.subpath 0 a' t ∈ γ '' Icc 0 a' := hrange 0 a' bot_le ▸ ⟨t, rfl⟩
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨v, hv⟩ := hgood s (hs.2.trans_lt ha2).ne
    exact ⟨v, by simpa [← hst] using hv⟩
  · intro t
    have ht : γ.subpath b' 1 t ∈ γ '' Icc b' 1 := hrange b' 1 le_top ▸ ⟨t, rfl⟩
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨v, hv⟩ := hgood s (hb1.trans_le hs.1).ne'
    exact ⟨v, by simpa [← hst] using hv⟩

end Gauge.SplittingTorsion
