/-
A numbered diagram of a link with one pair on every component is placed for the link.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedOfKnotDiagram
import Canon.Lemmas.FloerAnalysis.LINK.DiagramOf
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LinkArcPartners
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramSide

/-!
# Diagrams of links are placed

The interior of the lower handlebody of a diagram of a link is a side, and the half discs of the
arcs give the shadows.  For the discs of the circles the link is straightened at the surface,
component by component; the circles then bound discs off the straight link, pushed in normal
charts of the arcs, and the homeomorphism of the straightening, which fixes the surface and keeps
both handlebodies, carries them back.

## Main results

* `FloerAnalysis.Link.exists_straightEnds`: a link is straightened at finitely many crossings.
* `FloerAnalysis.Link.LinkPointed.exists_isPlacedFor_of_isDiagramOfLink`.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {L : Knot.Link (𝓡 3) M.carrier r}
  {H₁ H₂ O : Set M.carrier}

/-- The lower half of the rim of a half disc of an arc lies on one component. -/
theorem exists_component_of_halfDisc {D : closedBall (0 : ℂ) 1 → M.carrier} (hD : IsEmbedding D)
    (hDL : ∀ x, D x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) :
    ∃ c, ∀ x, D x ∈ range (L c) ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0 := by
  set T := D '' {v | ‖(v : ℂ)‖ = 1 ∧ 0 ≤ -1 * (v : ℂ).im}
  have hT : IsPreconnected T :=
    (Diag.isPreconnected_halfCircle (Or.inr rfl)).image _ hD.continuous.continuousOn
  have hTL : T ⊆ L.carrier := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hDL v).2 ⟨hv.1, by linarith [hv.2]⟩
  have hmem : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0 → D x ∈ T :=
    fun x hx => ⟨x, ⟨hx.1, by linarith [hx.2]⟩, rfl⟩
  let x₀ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hx₀ : D x₀ ∈ T := hmem x₀ (by simp [x₀])
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hTL hx₀)
  exact ⟨c, fun x => ⟨fun hx => (hDL x).1 (mem_iUnion.2 ⟨c, hx⟩),
    fun hx => subset_range_of_isPreconnected hT hTL ⟨_, hx₀, hc⟩ (hmem x hx)⟩⟩

/-- The arc of a link through a crossing, in one of the handlebodies, has a shadow off the other
components. -/
theorem exists_hasShadow_of_arcs {S : Type*} [TopologicalSpace S] {ι : S → M.carrier}
    (hι : IsEmbedding ι) {A B X : Set M.carrier} (hAB : A ∩ B ⊆ range ι) {avoid : Set S}
    (hav : ι '' avoid ⊆ X) {D : Fin k → closedBall (0 : ℂ) 1 → M.carrier}
    (hD : ∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ A \ X)
    (hDB : ∀ i x, D i x ∈ B ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hDL : ∀ i x, D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0)
    (hcov : L.carrier ∩ A ⊆ ⋃ i, range (D i)) {p : M.carrier} {c : Fin r}
    (hp : p ∈ range (L.toCircle c)) (hpA : p ∈ A) (hpB : p ∈ B) :
    ∃ θ θ' : ℝ, θ < θ' ∧
      (p = L.toCircle c (Circle.exp θ) ∨ p = L.toCircle c (Circle.exp θ')) ∧
      (L.toCircle c (Circle.exp θ) ∈ B ∧ L.toCircle c (Circle.exp θ') ∈ B) ∧
      (∀ s ∈ Icc θ θ', L.toCircle c (Circle.exp s) ∈ A) ∧
      (∀ s ∈ Ioo θ θ', L.toCircle c (Circle.exp s) ∉ B) ∧
      BP.HasShadow (L.toCircle c) (A ∩ offOthers L c) ι avoid θ θ' := by
  have hpL : p ∈ L.carrier := range_toCircle_subset_carrier c hp
  obtain ⟨m, x, rfl⟩ := mem_iUnion.1 (hcov ⟨hpL, hpA⟩)
  obtain ⟨c', hc'⟩ := exists_component_of_halfDisc (hD m).1 (hDL m)
  rw [Knot.Link.range_toCircle] at hp
  obtain rfl : c' = c := by
    by_contra hne
    exact disjoint_left.1 (L.pairwise_disjoint_range hne) ((hc' x).2 ((hDL m x).1 hpL)) hp
  have hDA : range (D m) ⊆ A ∩ offOthers L c' := by
    rintro - ⟨y, rfl⟩
    refine ⟨((hD m).2 (mem_range_self y)).1, mem_offOthers_iff.2 fun hy => ?_⟩
    rw [Knot.Link.range_toCircle]
    exact (hc' y).2 ((hDL m y).1 hy)
  obtain ⟨θ, θ', hlt, hends, hendsB, hA, hB, hsh⟩ := BP.exists_hasShadow_of_halfDisc
    (L.isSmoothEmbedding_toCircle c').isEmbedding hι
    (A := A ∩ offOthers L c') (B := B) (avoid := avoid)
    ((inter_subset_inter_left _ inter_subset_left).trans hAB) (hD m).1 hDA
    (disjoint_left.2 fun q hq hq' => ((hD m).2 hq).2 (hav hq'))
    (hDB m) (fun y => by rw [Knot.Link.range_toCircle]; exact hc' y)
  exact ⟨θ, θ', hlt, hends x (by rwa [Knot.Link.range_toCircle]) hpB, hendsB,
    fun s hs => (hA s hs).1, hB, hsh⟩

/-- A link is straightened at finitely many crossings of a collared surface by a move which
agrees on the whole link with a homeomorphism that fixes the surface and keeps both sides. -/
theorem exists_straightEnds {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {u : S × ℝ → M.carrier} (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (hui : Injective u) (h₁ : ∀ q t, u (q, t) ∈ H₁ ↔ t ≤ 0) (h₂ : ∀ q t, u (q, t) ∈ H₂ ↔ 0 ≤ t)
    (L : Knot.Link (𝓡 3) M.carrier r) {P : Set S} (hP : P.Finite)
    (hpass : ∀ q ∈ P, ∃ c θ σ, L c θ = u (q, 0) ∧ PassesAt H₁ H₂ (L c) θ σ)
    (hO : IsOpen O) (hPO : ∀ q ∈ P, u (q, 0) ∈ O) :
    ∃ Φ T, (∀ c, IsEndMove H₁ H₂ O (L c) Φ T) ∧
      ∀ c, ∀ q ∈ P, u (q, 0) ∈ range (L c) → IsStraightAt u (range (Φ ∘ L c)) q := by
  suffices ∀ s : Finset (Fin r), ∃ Φ T, (∀ c, IsEndMove H₁ H₂ O (L c) Φ T) ∧
      ∀ c ∈ s, ∀ q ∈ P, u (q, 0) ∈ range (L c) → IsStraightAt u (range (Φ ∘ L c)) q by
    obtain ⟨Φ, T, hm, hs⟩ := this Finset.univ
    exact ⟨Φ, T, hm, fun c => hs c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_, _, fun c => IsEndMove.refl H₁ H₂ O (L c), by simp⟩
  | @insert c s hcs ih =>
    obtain ⟨Φ, T, hm, hs⟩ := ih
    set L' := L.mapDiffeo Φ
    set others : Set M.carrier := ⋃ j ∈ {j | j ≠ c}, range (L' j)
    have hothers : IsClosed others :=
      (toFinite _).isClosed_biUnion fun j _ => (L'.isCompact_range j).isClosed
    have hfix : ∀ j θ q, L j θ = u (q, 0) → L' j θ = u (q, 0) := fun j θ q hθ =>
      ((hm j).apply_of_mem (s := θ)
        (by rw [hθ]; exact ⟨(h₁ q 0).2 le_rfl, (h₂ q 0).2 le_rfl⟩)).trans hθ
    set Pc := {q ∈ P | u (q, 0) ∈ range (L c)}
    have hPcO : ∀ q ∈ Pc, u (q, 0) ∈ O ∩ othersᶜ := by
      rintro q ⟨hq, θ, hθ⟩
      refine ⟨hPO q hq, fun hmem => ?_⟩
      obtain ⟨j, hj, hjq⟩ := mem_iUnion₂.1 hmem
      exact disjoint_left.1 (L'.pairwise_disjoint_range hj) hjq ⟨θ, hfix c θ q hθ⟩
    obtain ⟨Φ', T', hm', hs'⟩ := MOV.exists_straightEnds (H₁ := H₁) (H₂ := H₂) hu hui h₁ h₂
      (L'.component c) (hP.subset fun q hq => hq.1 : Pc.Finite)
      (fun q ⟨hq, θ, hθ⟩ => by
        obtain ⟨j, θ', σ, hθ', hpa⟩ := hpass q hq
        obtain rfl : j = c := (L.injective (hθ'.trans hθ.symm)).1
        exact ⟨θ', σ, hfix _ θ' q hθ', (hm j).passesAt hpa⟩)
      (hO.inter hothers.isOpen_compl) hPcO
    have hoff : ∀ j, j ≠ c → ∀ t, Φ' (Φ (L j t)) = Φ (L j t) ∧ T' (Φ (L j t)) = Φ (L j t) :=
      fun j hj t => hm'.eq_self _ fun h => h.2 (mem_iUnion₂.2 ⟨j, hj, t, rfl⟩)
    have hm'' : ∀ j, IsEndMove H₁ H₂ O (Φ ∘ L j) Φ' T' := fun j =>
      { hm'.mono inter_subset_left with
        eq_on := fun t => by
          by_cases hj : j = c
          · exact hj ▸ hm'.eq_on t
          · exact (hoff j hj t).2.trans (hoff j hj t).1.symm }
    refine ⟨Φ.trans Φ', T.trans T', fun j => (hm j).comp (hm'' j), fun j hj q hq hqj => ?_⟩
    by_cases hjc : j = c
    · subst hjc
      exact hs' q ⟨hq, hqj⟩
    · rw [show (Φ.trans Φ') ∘ L j = Φ ∘ L j from funext fun t => (hoff j hjc t).1]
      exact hs j (Finset.mem_of_mem_insert_of_ne hj hjc) q hq hqj

/-- In a diagram of a link the circles bound discs of the handlebodies off the link. -/
theorem exists_discs_of_isLinkDiagram {g : ℕ} {α β : Fin (g + k - 1) → Circle → M.carrier}
    {w z : Fin k → M.carrier} (N : SplittingNode M) (h₁ : closure N.middle.lowSide = H₁)
    (h₂ : N.middle.lowSideᶜ = H₂) (hL : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L) :
    (∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ H₁ \ L.carrier ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = α i u) ∧
    ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ H₂ \ L.carrier ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = β i u := by
  set u := N.middle.collar with hu
  have hm₁ : ∀ q t, u (q, t) ∈ H₁ ↔ t ≤ 0 := fun q t => by
    rw [← h₁]; exact Bridge.collar_mem_closure_lowSide_iff _ q t
  have hm₂ : ∀ q t, u (q, t) ∈ H₂ ↔ 0 ≤ t := fun q t => by
    rw [← h₂, mem_compl_iff, Bridge.collar_mem_lowSide_iff, not_lt]
  obtain ⟨hf₁, hf₂⟩ := frontier_sides N.middle h₁ h₂
  have hinj : Injective fun q => u (q, (0 : ℝ)) := fun a b hab =>
    (Prod.ext_iff.1 (N.middle.injective hab)).1
  set P := (fun q => u (q, (0 : ℝ))) ⁻¹' (range w ∪ range z)
  have hpass : ∀ q ∈ P, ∃ c θ σ, L c θ = u (q, 0) ∧ PassesAt H₁ H₂ (L c) θ σ := by
    rintro q (⟨i, hi⟩ | ⟨i, hi⟩) <;> obtain ⟨c, d, s, t, ε, hε, hs, ht, hv⟩ := hL.crosses i
    · refine ⟨c, s, 1, hs.trans hi, Or.inl rfl, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε] with v hv'
      rw [one_mul]
      exact ⟨(hv v hv').2.1, (hv v hv').1⟩
    · refine ⟨d, t, -1, ht.trans hi, Or.inr rfl, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε] with v hv'
      rw [show t + -1 * v = t - v by ring, show t - -1 * v = t + v by ring]
      exact ⟨(hv v hv').2.2.1, (hv v hv').2.2.2⟩
  obtain ⟨Φ, T, hmove, hst⟩ := exists_straightEnds N.middle.isLocalDiffeomorph N.middle.injective
    hm₁ hm₂ L (((finite_range w).union (finite_range z)).preimage hinj.injOn) hpass isOpen_univ
    fun _ _ => mem_univ _
  set L' := L.mapDiffeo Φ
  have hT : ∀ c, range (L' c) = T '' range (L c) := fun c => by
    rw [← range_comp]
    exact congrArg range (funext fun t => ((hmove c).eq_on t).symm)
  have hstr : ∀ c p, u (p, 0) ∈ range (L' c) → IsStraightAt u (range (L' c)) p := by
    intro c p hp
    obtain ⟨x, hx, hxp⟩ := (hT c).le hp
    have hs : x ∈ H₁ ∩ H₂ := ⟨((hmove c).mem_fst x).1 (hxp ▸ (hm₁ p 0).2 le_rfl),
      ((hmove c).mem_snd x).1 (hxp ▸ (hm₂ p 0).2 le_rfl)⟩
    obtain rfl : x = u (p, 0) := ((hmove c).fix x hs).symm.trans hxp
    refine hst c p ?_ hx
    exact hL.carrier_inter.le ⟨mem_iUnion.2 ⟨c, hx⟩, hs⟩
  have key : ∀ {A A' X : Set M.carrier} {v : N.middle.surface.carrier × ℝ → M.carrier},
      (A = H₁ ∧ A' = H₂ ∨ A = H₂ ∧ A' = H₁) → frontier A = H₁ ∩ H₂ →
      Bridge.IsSideBicollar A v →
      (∀ c p, v (p, 0) ∈ range (L' c) → IsStraightAt v (range (L' c)) p) →
      IsClosed X → X ⊆ H₁ ∩ H₂ → ∀ {D : Fin k → closedBall (0 : ℂ) 1 → M.carrier},
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ A \ X) →
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) →
      (∀ i x, D i x ∈ A' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) →
      (∀ i x, D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) →
      L.carrier ∩ A ⊆ ⋃ i, range (D i) →
      ∀ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A →
        (∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → F ζ ∈ X) →
        ∃ F' : C(closedBall (0 : ℂ) 1, M.carrier), range F' ⊆ A \ L.carrier ∧
          ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → F' ζ = F ζ := by
    intro A A' X v hAA hfA hv hvst hX hXs D hD hdis hDA' hDL hcov F hF hrim
    rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨c₀⟩⟩
    · refine ⟨F, fun y hy => ⟨hF hy, fun hy' => ?_⟩, fun _ _ => rfl⟩
      obtain ⟨c, -⟩ := mem_iUnion.1 hy'
      exact hr.false c
    have hTA : ∀ x, T x ∈ A ↔ x ∈ A := by
      rcases hAA with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [(hmove c₀).mem_fst, (hmove c₀).mem_snd]
    have hTs : ∀ x, T x ∈ H₁ ∩ H₂ ↔ x ∈ H₁ ∩ H₂ := fun x =>
      and_congr ((hmove c₀).mem_fst x) ((hmove c₀).mem_snd x)
    have hTinj : Injective T := T.injective
    choose cc hcc using fun i => exists_component_of_halfDisc (hD i).1 (hDL i)
    have hcar : L'.carrier = T '' L.carrier := by
      simp only [Knot.Link.carrier, image_iUnion, hT]
    obtain ⟨F', hF', heq⟩ := exists_disc_off_straight (A := A) (R := L'.carrier) (u := v)
      (D := fun i => T ∘ D i)
      (fun i U hU hDU => by
        obtain ⟨σ, η, ψ, -, -, h, hr, -⟩ := exists_arcNormalChart hv (L'.component (cc i))
          (T.isEmbedding.comp (hD i).1)
          (by rintro - ⟨x, rfl⟩; exact (hTA _).2 ((hD i).2 (mem_range_self x)).1)
          (fun x => by
            rw [hfA, comp_apply, hTs, ← hDA' i x]
            rcases hAA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact and_iff_right ((hD i).2 (mem_range_self x)).1
            · exact and_iff_left ((hD i).2 (mem_range_self x)).1)
          (fun x => by
            show T (D i x) ∈ range (L' (cc i)) ↔ _
            rw [hT, hTinj.mem_set_image, hcc])
          (hvst (cc i)) hU hDU
        exact ⟨σ, η, ψ, h, hr⟩)
      (fun i => T.isEmbedding.comp (hD i).1)
      (fun i j hij => by
        simpa only [range_comp] using disjoint_image_of_injective hTinj (hdis hij))
      (fun i x => by rw [hcar, comp_apply, hTinj.mem_set_image, hDL])
      (by
        rw [hcar]
        rintro - ⟨⟨x, hx, rfl⟩, hxA⟩
        obtain ⟨i, y, rfl⟩ := mem_iUnion.1 (hcov ⟨hx, (hTA x).1 hxA⟩)
        exact mem_iUnion.2 ⟨i, y, rfl⟩)
      hX (fun i => disjoint_left.2 fun q hq hqX => by
        obtain ⟨x, rfl⟩ := hq
        have hxs := (hTs _).1 (hXs hqX)
        rw [comp_apply, (hmove c₀).fix _ hxs] at hqX
        exact ((hD i).2 (mem_range_self x)).2 hqX)
      F hF hrim
    refine ⟨(⟨T.symm, T.symm.continuous⟩ : C(M.carrier, M.carrier)).comp F', ?_, fun ζ hζ => ?_⟩
    · rintro - ⟨ζ, rfl⟩
      obtain ⟨hA', hK⟩ := hF' (mem_range_self ζ)
      refine ⟨(hTA _).1 ?_, fun hm => hK (hcar ▸ ⟨_, hm, T.apply_symm_apply _⟩)⟩
      show T (T.symm (F' ζ)) ∈ A
      rwa [T.apply_symm_apply]
    · rw [ContinuousMap.comp_apply, heq ζ hζ]
      exact T.symm_apply_eq.2 ((hmove c₀).fix _ (hXs (hrim ζ hζ))).symm
  have hp := hL.isPointed.1
  constructor <;> intro i
  · obtain ⟨D, hD, hdis, hDs, hDK, hcov⟩ := hL.lower_arcs
    obtain ⟨F, hF, hFA, -, hFrim⟩ := hp.lower_bounds i
    obtain ⟨F', hF', heq⟩ := key (v := u) (Or.inl ⟨rfl, rfl⟩) hf₁
      (h₁ ▸ Bridge.isSideBicollar_closure_lowSide N.middle) hstr
      (isCompact_iUnion fun j => isCompact_range (hp.lower_isEmbedding j).continuous).isClosed
      (iUnion_subset hp.lower_subset) hD hdis hDs hDK hcov
      ⟨F, hF.continuous⟩ hFA fun ζ hζ => mem_iUnion.2 ⟨i, ⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩,
        (hFrim ζ ⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩ rfl).symm⟩
    exact ⟨F', hF', fun ζ v hv => (heq ζ (by rw [hv, Circle.norm_coe])).trans (hFrim ζ v hv)⟩
  · obtain ⟨D, hD, hdis, hDs, hDK, hcov⟩ := hL.upper_arcs
    obtain ⟨F, hF, hFA, -, hFrim⟩ := hp.upper_bounds i
    obtain ⟨F', hF', heq⟩ := key (v := fun q => u (q.1, -q.2)) (Or.inr ⟨rfl, rfl⟩) hf₂
      (h₂ ▸ Bridge.isSideBicollar_compl_lowSide N.middle)
      (fun c p hp' => (hstr c p (by simpa using hp')).reverse)
      (isCompact_iUnion fun j => isCompact_range (hp.upper_isEmbedding j).continuous).isClosed
      (iUnion_subset hp.upper_subset) hD hdis hDs hDK hcov
      ⟨F, hF.continuous⟩ hFA fun ζ hζ => mem_iUnion.2 ⟨i, ⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩,
        (hFrim ζ ⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩ rfl).symm⟩
    exact ⟨F', hF', fun ζ v hv => (heq ζ (by rw [hv, Circle.norm_coe])).trans (hFrim ζ v hv)⟩

namespace LinkPointed

variable {P : LinkPointed k} {comp : Fin k → Fin r}

/-- **A diagram of a link with one pair on each named component is placed for it** at the
interior of its lower handlebody. -/
theorem exists_isPlacedFor_of_isDiagramOfLink [ConnectedSpace M.carrier] (hcomp : Injective comp)
    (h : P.IsDiagramOfLink (Manifold.Orientation.ofOther M.orientation) L comp) :
    ∃ U e, P.IsPlacedFor L comp U e := by
  obtain ⟨H₁, H₂, ι, hD, hL, hwz⟩ := h
  have hc := hD.complexStructure
  have hs := hc.isHeegaardSplitting
  obtain ⟨hcl, hfr⟩ := closure_interior_fst hs
  have hU : interior H₁ = H₂ᶜ := interior_fst_eq hs
  have hUc : (interior H₁)ᶜ = H₂ := by rw [hU, compl_compl]
  obtain ⟨N, -, hN₁, hN₂⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting
    (Grid.isSmoothHeegaardSplitting_of_isEmbedding hs hc.contMDiff hc.isEmbedding
      hc.injective_mfderiv hc.range_eq)
  obtain ⟨hlower, hupper⟩ := exists_discs_of_isLinkDiagram N hN₁ hN₂ hL
  have hwK : ∀ i, ι (P.w i) ∈ range (L.toCircle (comp i)) := fun i => by
    rw [Knot.Link.range_toCircle]; exact (hwz i).1
  have hzK : ∀ i, ι (P.z i) ∈ range (L.toCircle (comp i)) := fun i => by
    rw [Knot.Link.range_toCircle]; exact (hwz i).2
  have hwH : ∀ i, ι (P.w i) ∈ H₁ ∧ ι (P.w i) ∈ H₂ := fun i =>
    (hL.carrier_inter.ge (Or.inl (mem_range_self i))).2
  have hother : ∀ {l i : Fin k} {q : M.carrier}, q ∈ range (L.toCircle (comp l)) →
      q ∈ range (L.toCircle (comp i)) → l = i := fun {l i q} hl hi => hcomp (by
    by_contra hne
    exact disjoint_left.1 (L.pairwise_disjoint_range_toCircle hne) hl hi)
  have hmark : ∀ {i : Fin k} {v : Circle}, L.toCircle (comp i) v ∈ H₁ →
      L.toCircle (comp i) v ∈ H₂ →
      L.toCircle (comp i) v = ι (P.w i) ∨ L.toCircle (comp i) v = ι (P.z i) := fun {i v} h1 h2 => by
    rcases hL.carrier_inter.le
        ⟨range_toCircle_subset_carrier _ (mem_range_self v), h1, h2⟩ with ⟨l, hl⟩ | ⟨l, hl⟩
    · obtain rfl := hother (hwK l) ⟨v, hl.symm⟩
      exact Or.inl hl.symm
    · obtain rfl := hother (hzK l) ⟨v, hl.symm⟩
      exact Or.inr hl.symm
  have hcross : ∀ i, ∃ s t ε : ℝ, 0 < ε ∧ L.toCircle (comp i) (Circle.exp s) = ι (P.w i) ∧
      L.toCircle (comp i) (Circle.exp t) = ι (P.z i) ∧ ∀ u ∈ Ioo 0 ε,
        L.toCircle (comp i) (Circle.exp (s - u)) ∉ H₂ ∧
        L.toCircle (comp i) (Circle.exp (s + u)) ∉ H₁ ∧
        L.toCircle (comp i) (Circle.exp (t - u)) ∉ H₁ ∧
        L.toCircle (comp i) (Circle.exp (t + u)) ∉ H₂ := fun i => by
    obtain ⟨c, d, s, t, ε, hε, hws, hzt, hu⟩ := hL.crosses i
    obtain rfl : c = comp i := by
      by_contra hne
      exact disjoint_left.1 (L.pairwise_disjoint_range hne) ⟨s, hws⟩ (hwz i).1
    obtain rfl : d = comp i := by
      by_contra hne
      exact disjoint_left.1 (L.pairwise_disjoint_range hne) ⟨t, hzt⟩ (hwz i).2
    simp only [Knot.Link.toCircle_exp]
    exact ⟨s, t, ε, hε, hws, hzt, hu⟩
  have hnear : ∀ {i : Fin k} {θ : ℝ}, L.toCircle (comp i) (Circle.exp θ) = ι (P.w i) →
      ∀ᶠ u in 𝓝[>] (0 : ℝ), L.toCircle (comp i) (Circle.exp (θ - u)) ∉ H₂ ∧
        L.toCircle (comp i) (Circle.exp (θ + u)) ∉ H₁ := fun {i θ} hθ => by
    obtain ⟨s, _, ε, hε, hs', -, hu⟩ := hcross i
    have he : Circle.exp θ = Circle.exp s := L.injective_toCircle _ (hθ.trans hs'.symm)
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_add, he, ← Circle.exp_add, ← Circle.exp_add,
      ← sub_eq_add_neg]
    exact ⟨(hu u hu').1, (hu u hu').2.1⟩
  have hinside : ∀ {θ θ' : ℝ}, θ < θ' →
      ∀ᶠ u in 𝓝[>] (0 : ℝ), θ + u ∈ Icc θ θ' ∧ θ' - u ∈ Icc θ θ' := fun {θ θ'} hlt => by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with u hu'
    exact ⟨⟨by linarith [hu'.1], by linarith [hu'.2]⟩, by linarith [hu'.2], by linarith [hu'.1]⟩
  have hcirc : ∀ c : Fin P.D.d → Circle → P.D.Surface,
      ι '' (⋃ j, range (c j)) ⊆ Manifold3.circleSet
        fun i => ι ∘ c (Fin.cast P.genus_add_sub_one i) := fun c => by
    rintro - ⟨x, hx, rfl⟩
    obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨Fin.cast P.genus_add_sub_one.symm j, v, by simp⟩
  refine ⟨interior H₁, ι,
    { isEmbedding := hc.isEmbedding
      contMDiff := hc.contMDiff
      injective_mfderiv := hc.injective_mfderiv
      range_eq := hc.range_eq.trans hfr.symm
      oriented := isPositiveFrame_of_isSurfaceComplexStructure hc
      lower_null := fun j => by
        rw [hcl]; simpa using hlower (Fin.cast P.genus_add_sub_one.symm j)
      upper_null := fun j => by
        rw [hUc]; simpa using hupper (Fin.cast P.genus_add_sub_one.symm j)
      isSide := BP.isSide_interior_fst hs hc.contMDiff hc.isEmbedding hc.injective_mfderiv
        hc.range_eq
      crossesOut := fun i => ?_
      crossesIn := fun i => ?_
      inter_eq := ?_
      z_injective := fun i j hij => hL.isPointed.2.basepoint_injective (congrArg ι hij)
      lower_arc := fun i => ?_
      upper_arc := fun i => ?_ }⟩
  · obtain ⟨s, _, ε, hε, hs', -, hu⟩ := hcross i
    refine ⟨s, hs', ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
    rw [hcl]
    exact ⟨(hu u hu').2.1, hU.ge (hu u hu').1⟩
  · obtain ⟨_, t, ε, hε, -, ht, hu⟩ := hcross i
    refine ⟨t, ht, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
    rw [hcl]
    exact ⟨hU.ge (hu u hu').2.2.2, (hu u hu').2.2.1⟩
  · rw [hfr, hL.carrier_inter, image_union, ← range_comp, ← range_comp]
  · obtain ⟨F, hF, -, hFB, hFL, hcov⟩ := hL.lower_arcs
    obtain ⟨θ, θ', hlt, hor, hendsB, hA, hB, hsh⟩ := exists_hasShadow_of_arcs hc.isEmbedding
      hc.range_eq.ge (hcirc P.D.lower) hF hFB hFL hcov (hwK i) (hwH i).1 (hwH i).2
    have hfirst : L.toCircle (comp i) (Circle.exp θ) ≠ ι (P.w i) := fun hl => by
      obtain ⟨u, hu, hu'⟩ := ((hnear hl).and (hinside hlt)).exists
      exact hu.2 (hA _ hu'.1)
    exact ⟨θ, θ', hlt, (hmark (hA θ (left_mem_Icc.2 hlt.le)) hendsB.1).resolve_left hfirst,
      (hor.resolve_left (Ne.symm hfirst)).symm, fun s hs' => hU.ge (hB s hs'), hcl.symm ▸ hsh⟩
  · obtain ⟨F, hF, -, hFB, hFL, hcov⟩ := hL.upper_arcs
    obtain ⟨θ, θ', hlt, hor, hendsB, hA, hB, hsh⟩ := exists_hasShadow_of_arcs hc.isEmbedding
      (show H₂ ∩ H₁ ⊆ range ι by rw [inter_comm]; exact hc.range_eq.ge)
      (hcirc P.D.upper) hF hFB hFL hcov (hwK i) (hwH i).2 (hwH i).1
    have hlast : L.toCircle (comp i) (Circle.exp θ') ≠ ι (P.w i) := fun hl => by
      obtain ⟨u, hu, hu'⟩ := ((hnear hl).and (hinside hlt)).exists
      exact hu.1 (hA _ hu'.2)
    refine ⟨θ, θ', hlt, ?_, (hor.resolve_right (Ne.symm hlast)).symm,
      fun s hs' => hcl.symm ▸ hB s hs', hUc.symm ▸ hsh⟩
    rw [(hmark hendsB.2 (hA θ' (right_mem_Icc.2 hlt.le))).resolve_left hlast]
    exact mem_image_of_mem ι (mem_range_self i)

end LinkPointed

end FloerAnalysis.Link

end
