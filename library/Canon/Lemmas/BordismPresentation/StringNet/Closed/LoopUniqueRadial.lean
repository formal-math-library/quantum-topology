import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueNodes
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Finset.Sort

/-!
# Radial loops in a disc round a puncture

In a disc round a puncture, disjoint from a graph, all radial polygons with near neighbouring
corners give loops of one class: their corners are moved one at a time along their rays by short
steps, each a change of the loop in a small place.

## Main definitions and results

* `BordismPresentation.StringNets.IsPunctureDisc`: a disc round a puncture, disjoint from a graph.
* `BordismPresentation.StringNets.exists_nodeTimes`: times with short intervals through given ones.
* `BordismPresentation.StringNets.IsLocalIn.exists_fine_loopValue_eq_rim`: fine radial loops give
  local functions the value for the rim.
* `BordismPresentation.StringNets.IsLocalIn.loopValue_scaled_rim`: so do the shrunk rims.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

/-- Short intervals between times, some of them given. -/
theorem exists_nodeTimes (F : Finset ℝ) (hF : ↑F ⊆ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (t : ℕ → ℝ), IsNodeTimes N t ∧ (∀ k < N, t (k + 1) - t k < δ) ∧
      ∀ x ∈ F, ∃ i ≤ N, t i = x := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM0 : (0 : ℝ) < M := (one_div_pos.2 hδ).trans hM
  have hMδ : 1 / (M : ℝ) < δ := by rwa [one_div_lt hM0 hδ]
  set F' := F ∪ (Finset.range (M + 1)).image fun i : ℕ => (i : ℝ) / M with hF'
  have hIcc : ∀ x ∈ F', x ∈ Icc (0 : ℝ) 1 := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hF hx
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hi
      exact ⟨by positivity, (div_le_one hM0).2 (by exact_mod_cast Nat.lt_succ_iff.1 hi)⟩
  have h0 : (0 : ℝ) ∈ F' := Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, by simp, by simp⟩)
  have h1 : (1 : ℝ) ∈ F' := Finset.mem_union_right _ (Finset.mem_image.2 ⟨M, by simp, by
    field_simp⟩)
  have hcard : 1 < F'.card := Finset.one_lt_card.2 ⟨0, h0, 1, h1, zero_ne_one⟩
  set N := F'.card - 1
  let e := F'.orderEmbOfFin (show F'.card = N + 1 by omega)
  let t : ℕ → ℝ := fun i => if h : i < N + 1 then e ⟨i, h⟩ else 1
  have ht : ∀ i (hi : i < N + 1), t i = e ⟨i, hi⟩ := fun i hi => dif_pos hi
  have hmem : ∀ x ∈ F', ∃ i, ∃ hi : i < N + 1, e ⟨i, hi⟩ = x := fun x hx => by
    have : x ∈ range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := this
    exact ⟨i, i.2, hi⟩
  refine ⟨N, t, ⟨?_, ?_, fun i hi => ?_⟩, fun k hk => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, hie⟩ := hmem 0 h0
    rw [ht 0 (by omega)]
    exact le_antisymm (hie ▸ e.monotone (show (⟨0, by omega⟩ : Fin (N + 1)) ≤ ⟨i, hi⟩ from
      Nat.zero_le i)) (hIcc _ (Finset.orderEmbOfFin_mem _ _ _)).1
  · obtain ⟨i, hi, hie⟩ := hmem 1 h1
    rw [ht N (by omega)]
    exact le_antisymm (hIcc _ (Finset.orderEmbOfFin_mem _ _ _)).2 (hie ▸ e.monotone
      (show (⟨i, hi⟩ : Fin (N + 1)) ≤ ⟨N, by omega⟩ from Nat.lt_succ_iff.1 hi))
  · rw [ht i (by omega), ht (i + 1) (by omega)]
    exact e.strictMono (Nat.lt_succ_self i : (⟨i, _⟩ : Fin (N + 1)) < ⟨i + 1, _⟩)
  · rw [ht k (by omega), ht (k + 1) (by omega)]
    by_contra hge
    set a := e ⟨k, by omega⟩
    have ha := hIcc a (Finset.orderEmbOfFin_mem _ _ _)
    have hb := hIcc (e ⟨k + 1, by omega⟩) (Finset.orderEmbOfFin_mem _ _ _)
    set i := ⌊a * M⌋₊ + 1 with hi
    have hlo : a < (i : ℝ) / M := by
      rw [lt_div_iff₀ hM0, hi]
      push_cast
      exact Nat.lt_floor_add_one _
    have hhi : (i : ℝ) / M < e ⟨k + 1, by omega⟩ := by
      have : (i : ℝ) / M ≤ a + 1 / M := by
        rw [div_le_iff₀ hM0, add_mul, one_div_mul_cancel hM0.ne', hi]
        push_cast
        linarith [Nat.floor_le (show 0 ≤ a * M by have := ha.1; positivity)]
      linarith [not_lt.1 hge]
    have hiM : i ∈ Finset.range (M + 1) := Finset.mem_range.2 (by
      have := (div_lt_iff₀ hM0).1 (hhi.trans_le hb.2)
      rw [one_mul] at this
      exact Nat.lt_succ_of_lt (by exact_mod_cast this))
    obtain ⟨j, hj, hje⟩ := hmem _ (Finset.mem_union_right F
      (Finset.mem_image.2 ⟨i, hiM, rfl⟩))
    rw [← hje] at hlo hhi
    have h2 : k < j := e.lt_iff_lt.1 hlo
    have h3 : j < k + 1 := e.lt_iff_lt.1 hhi
    omega
  · obtain ⟨i, hi, hie⟩ := hmem x (Finset.mem_union_left _ hx)
    exact ⟨i, Nat.lt_succ_iff.1 hi, (ht i hi).trans hie⟩

/-- Times through the corners are times between which the rim is straight. -/
theorem isRimTimes_of_corners {N : ℕ} {t : ℕ → ℝ} (ht : IsNodeTimes N t)
    (hc : ∀ q ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ), ∃ i ≤ N, t i = q) : IsRimTimes N t where
  toIsNodeTimes := ht
  straight k hk u hu := rim_combination (ht.lt k hk).le (fun q hq hI => by
    obtain ⟨i, hi, rfl⟩ := hc q hq
    rcases le_or_gt i k with h | h
    · exact hI.1.not_ge (ht.mono h hk.le)
    · exact hI.2.not_ge (ht.mono h hi)) hu
  half := hc _ (by simp)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {P : Set S} {p : S} {h : ℂ → S}

/-- A disc with a puncture at its centre, no other one in it and disjoint from a graph. -/
structure IsPunctureDisc (σ : SurfaceOrientation S) (P : Set S) (p : S) (G : GraphData C S)
    (h : ℂ → S) : Prop where
  disc : IsEmbeddedDisc σ univ h
  centre : h squareCentre = p
  only : h '' unitSquare ∩ P = {p}
  disjoint : Disjoint G.support (h '' unitSquare)

/-- Off its centre the disc avoids the punctures and the graph. -/
theorem IsPunctureDisc.mem_off {G : GraphData C S} (hh : IsPunctureDisc σ P p G h) {z : ℂ}
    (hz : z ∈ unitSquare) (hne : z ≠ squareCentre) : h z ∈ Pᶜ \ G.support := by
  refine ⟨fun hp => hne ?_, fun hs => disjoint_left.1 hh.disjoint hs (mem_image_of_mem h hz)⟩
  have : h z ∈ h '' unitSquare ∩ P := ⟨mem_image_of_mem h hz, hp⟩
  rw [hh.only, mem_singleton_iff, ← hh.centre] at this
  exact hh.disc.injOn hz (openUnitSquare_subset squareCentre_mem) this

/-- A simple closed path in the disc off its centre is a free loop. -/
theorem IsPunctureDisc.isFreeLoop {G : GraphData C S} (hh : IsPunctureDisc σ P p G h)
    {γ : ℝ → ℂ} (hPL : IsPLPath (h ∘ γ)) (hcl : γ 1 = γ 0) (hinj : InjOn γ (Ico 0 1))
    (hmem : ∀ x ∈ Icc (0 : ℝ) 1, γ x ∈ unitSquare ∧ γ x ≠ squareCentre) :
    IsFreeLoop Pᶜ G (h ∘ γ) where
  isPLPath := hPL
  closed := congrArg h hcl
  injOn a ha b hb e := hinj ha hb (hh.disc.injOn (hmem a (Ico_subset_Icc_self ha)).1
    (hmem b (Ico_subset_Icc_self hb)).1 e)
  mapsTo x hx := hh.mem_off (hmem x hx).1 (hmem x hx).2

variable {N : ℕ} {t r : ℕ → ℝ}

/-- The points of a radial polygon and their distance from the centre. -/
theorem radialPath_mem (ht : IsRimTimes N t) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr : ∀ i ≤ N, r i ∈ Icc r₀ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    nodePath N t (radialNode t r) x ∈ unitSquare ∧
      r₀ / 2 ≤ ‖nodePath N t (radialNode t r) x - squareCentre‖ := by
  obtain ⟨k, hk, hxk, -⟩ := ht.exists_interval hx
  obtain ⟨u, ρ, w, hu, huI, hρ, hρ0, -, hw, e⟩ := radialPath_eq ht r hk hxk
    (hr₀.trans_le (hr k hk.le).1) (hr₀.trans_le (hr (k + 1) hk).1)
  have h0 : ∀ i ≤ N, r i ∈ Icc (0 : ℝ) 1 := fun i hi => ⟨hr₀.le.trans (hr i hi).1, (hr i hi).2⟩
  refine ⟨?_, ?_⟩
  · rw [nodePath_eq ht.toIsNodeTimes _ hk hxk, ← hu]
    exact isPiece_unitSquare.convex.add_smul_sub_mem
      (radialNode_mem ht.toIsNodeTimes hk.le (h0 k hk.le))
      (radialNode_mem ht.toIsNodeTimes hk (h0 (k + 1) hk)) huI
  · have hρr : r₀ ≤ ρ := by
      rw [hρ]
      nlinarith [mul_le_mul_of_nonneg_left (hr k hk.le).1 (sub_nonneg.2 huI.2),
        mul_le_mul_of_nonneg_left (hr (k + 1) hk).1 huI.1]
    have hθ : (1 - w) * t k + w * t (k + 1) ∈ Icc (0 : ℝ) 1 :=
      convex_Icc (0 : ℝ) 1 (ht.mem_Icc hk.le) (ht.mem_Icc hk) (by linarith [hw.2]) hw.1 (by ring)
    rw [e, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le]
    nlinarith [(norm_rim_sub_centre hθ).1]

/-- A radial polygon in the disc is a free loop. -/
theorem IsPunctureDisc.isFreeLoop_radial {G : GraphData C S} (hh : IsPunctureDisc σ P p G h)
    (ht : IsRimTimes N t) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr : ∀ i ≤ N, r i ∈ Icc r₀ 1)
    (hrN : r N = r 0) : IsFreeLoop Pᶜ G (h ∘ nodePath N t (radialNode t r)) := by
  refine hh.isFreeLoop (isPLPath_nodePath hh.disc ht.toIsNodeTimes fun i hi =>
    radialNode_mem ht.toIsNodeTimes hi ⟨hr₀.le.trans (hr i hi).1, (hr i hi).2⟩) ?_
    (injOn_radialPath ht fun i hi => hr₀.trans_le (hr i hi).1) fun x hx => ?_
  · conv_lhs => rw [← ht.last, nodePath_node ht.toIsNodeTimes _ le_rfl]
    conv_rhs => rw [← ht.zero, nodePath_node ht.toIsNodeTimes _ (Nat.zero_le N)]
    simp only [radialNode, ht.last, ht.zero, RimLoop.rim_one, RimLoop.rim_zero, hrN]
  · obtain ⟨h1, h2⟩ := radialPath_mem ht hr₀ hr hx
    refine ⟨h1, fun e => ?_⟩
    rw [e, sub_self, norm_zero] at h2
    linarith

variable [PivotalCategoryB C] [T2Space S] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {M : Type*} [AddCommGroup M] [Module k M] {U : Set S} {G : ColouredGraph C σ U}
  {f : ColouredGraph C σ U → M}

/-- **One corner moved a little** along its ray keeps the value. -/
theorem IsLocalIn.exists_step_loopValue_eq (hf : IsLocalIn k Pᶜ f) (hC : IsUnitCentral C)
    (hU : IsOpen U) (hP : P.Finite) (hPU : Pᶜ ⊆ U) (hh : IsPunctureDisc σ P p G.toGraphData h)
    (X : C) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ δ > 0, ∀ (N : ℕ) (t r r' : ℕ → ℝ) (j : ℕ), IsRimTimes N t → j ≤ N →
      (∀ i ≤ N, r i ∈ Icc r₀ 1) → (∀ i ≤ N, r' i ∈ Icc r₀ 1) → r N = r 0 → r' N = r' 0 →
      (∀ i < N, dist (radialNode t r i) (radialNode t r (i + 1)) < δ ∧
        dist (radialNode t r' i) (radialNode t r' (i + 1)) < δ) →
      (∀ i ≤ N, r i ≠ r' i →
        radialNode t r i = radialNode t r j ∧ radialNode t r' i = radialNode t r' j) →
      dist (radialNode t r' j) (radialNode t r j) < δ →
      loopValue f G X (h ∘ nodePath N t (radialNode t r)) =
        loopValue f G X (h ∘ nodePath N t (radialNode t r')) := by
  set A := unitSquare ∩ {z : ℂ | r₀ / 2 ≤ ‖z - squareCentre‖} with hA
  have hAc : IsCompact A := isCompact_unitSquare.inter_right
    (isClosed_le continuous_const (by fun_prop))
  set seg : ℝ → Set ℂ := fun θ =>
    (fun ρ : ℝ => squareCentre + ρ • (rim θ - squareCentre)) '' Icc r₀ 1 with hseg
  have hsegsq : ∀ θ ∈ Icc (0 : ℝ) 1, seg θ ⊆ unitSquare := by
    rintro θ hθ _ ⟨ρ, hρ, rfl⟩
    exact isPiece_unitSquare.convex.add_smul_sub_mem
      (openUnitSquare_subset squareCentre_mem) (rim_mem hθ).1
      ⟨hr₀.le.trans hρ.1, hρ.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hloc : ∀ z ∈ A, ∃ O : Set ℂ, IsOpen O ∧ z ∈ O ∧ ∀ γ γ' : ℝ → ℂ,
      IsFreeLoop Pᶜ G.toGraphData (h ∘ γ) → IsFreeLoop Pᶜ G.toGraphData (h ∘ γ') →
      (∀ x ∈ Icc (0 : ℝ) 1, EqOrBothMem (O ∩ unitSquare) (γ' x) (γ x)) →
      (∃ x ∈ Icc (0 : ℝ) 1, γ x ∈ seg 0) → (∃ x ∈ Icc (0 : ℝ) 1, γ x ∈ seg (1 / 2)) →
      loopValue f G X (h ∘ γ) = loopValue f G X (h ∘ γ') := by
    intro z hz
    have hzc : z ≠ squareCentre := fun e => by
      have := hz.2
      simp only [mem_ofPred_eq, e, sub_self, norm_zero] at this
      linarith
    obtain ⟨θ, hθ, hθI, hzθ⟩ : ∃ θ, (θ = 0 ∨ θ = 1 / 2) ∧ θ ∈ Icc (0 : ℝ) 1 ∧ z ∉ seg θ := by
      by_contra hall
      push Not at hall
      obtain ⟨ρ, hρ, e⟩ := hall 0 (.inl rfl) h0
      obtain ⟨ρ', hρ', e'⟩ := hall (1 / 2) (.inr rfl) hhalf
      have := (rim_ray_inj (hr₀.trans_le hρ.1) (hr₀.trans_le hρ'.1) ⟨le_rfl, one_pos⟩
        ⟨by norm_num, by norm_num⟩ (add_left_cancel (e.trans e'.symm))).1
      norm_num at this
    have hcl : IsClosed (h '' seg θ) := (((isCompact_Icc.image (by fun_prop))).image_of_continuousOn
      ((continuousOn_disc hh.disc).mono (hsegsq θ hθI))).isClosed
    obtain ⟨V, hV, hVeq⟩ := hf.exists_nhds_loopValue_eq hC hU hP.isClosed.isOpen_compl G X
      (hh.mem_off hz.1 hzc) (N := (h '' seg θ)ᶜ) (hcl.isOpen_compl.mem_nhds fun ⟨y, hy, e⟩ =>
        hzθ (hh.disc.injOn (hsegsq θ hθI hy) hz.1 e ▸ hy))
    obtain ⟨O, hO, hzO, hOV⟩ := mem_nhdsWithin.1 ((continuousOn_disc hh.disc) z hz.1 hV)
    refine ⟨O, hO, hzO, fun γ γ' hγ hγ' hch hm0 hm1 =>
      hVeq _ _ (hγ.mono hPU) (hγ'.mono hPU) (fun x hx => ?_) ?_⟩
    · exact (hch x hx).imp (congrArg h) fun e => ⟨hOV e.1, hOV e.2⟩
    · obtain ⟨x, hx, hxs⟩ : ∃ x ∈ Icc (0 : ℝ) 1, γ x ∈ seg θ := by
        rcases hθ with rfl | rfl
        exacts [hm0, hm1]
      exact ⟨x, hx, fun e => e (mem_image_of_mem h hxs)⟩
  choose! O hO hzO hOeq using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hAc
    (c := fun z : A => O z) (fun z => hO z z.2)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzO z hz⟩
  refine ⟨δ / 2, half_pos hδ, fun N t r r' j ht hj hr hr' hrN hrN' hmesh hch hdist => ?_⟩
  have hmem : ∀ {r : ℕ → ℝ}, (∀ i ≤ N, r i ∈ Icc r₀ 1) → ∀ i ≤ N, radialNode t r i ∈ A ∧
      (t i = 0 → radialNode t r i ∈ seg 0) ∧ (t i = 1 / 2 → radialNode t r i ∈ seg (1 / 2)) := by
    intro r hr i hi
    refine ⟨?_, fun e => ⟨r i, hr i hi, by simp [radialNode, e]⟩,
      fun e => ⟨r i, hr i hi, by simp [radialNode, e]⟩⟩
    have := radialPath_mem ht hr₀ hr (ht.mem_Icc hi)
    rwa [nodePath_node ht.toIsNodeTimes _ hi] at this
  obtain ⟨⟨z, hz⟩, hsub⟩ := hball (radialNode t r j) (hmem hr j hj).1
  refine hOeq z hz _ _ (hh.isFreeLoop_radial ht hr₀ hr hrN)
    (hh.isFreeLoop_radial ht hr₀ hr' hrN') (fun x hx => ?_)
    ⟨0, h0, ?_⟩ ?_
  · obtain ⟨i, hi, hxi, -⟩ := ht.exists_interval hx
    by_cases hsame : r i = r' i ∧ r (i + 1) = r' (i + 1)
    · refine .inl ?_
      simp only [nodePath_eq ht.toIsNodeTimes _ hi hxi, radialNode, hsame.1, hsame.2]
    -- the four corners are near the corner that moves
    set c := radialNode t r j
    have hfour : dist (radialNode t r i) c < δ ∧ dist (radialNode t r (i + 1)) c < δ ∧
        dist (radialNode t r' i) c < δ ∧ dist (radialNode t r' (i + 1)) c < δ := by
      obtain ⟨m1, m2⟩ := hmesh i hi
      rw [not_and_or] at hsame
      rcases hsame with hne | hne
      · obtain ⟨e1, e2⟩ := hch i hi.le hne
        rw [e1] at m1
        rw [e2] at m2
        rw [e1, e2, dist_self, dist_comm (radialNode t r (i + 1))]
        exact ⟨hδ, by linarith, by linarith,
          (dist_triangle_left _ _ (radialNode t r' j)).trans_lt (by linarith)⟩
      · obtain ⟨e1, e2⟩ := hch (i + 1) hi hne
        rw [e1] at m1
        rw [e2] at m2
        rw [e1, e2, dist_self]
        exact ⟨by linarith, hδ, (dist_triangle _ (radialNode t r' j) _).trans_lt (by linarith),
          by linarith⟩
    have hin : ∀ {r : ℕ → ℝ}, (∀ i ≤ N, r i ∈ Icc r₀ 1) → dist (radialNode t r i) c < δ →
        dist (radialNode t r (i + 1)) c < δ → nodePath N t (radialNode t r) x ∈ O z ∩ unitSquare :=
      fun {r} hr d1 d2 => by
        refine ⟨hsub ?_, (radialPath_mem ht hr₀ hr hx).1⟩
        rw [nodePath_eq ht.toIsNodeTimes _ hi hxi]
        exact (convex_ball c δ).add_smul_sub_mem d1 d2
          ⟨div_nonneg (by linarith [hxi.1]) (by linarith [ht.lt i hi]),
            (div_le_one (by linarith [ht.lt i hi])).2 (by linarith [hxi.2])⟩
    exact .inr ⟨hin hr' hfour.2.2.1 hfour.2.2.2, hin hr hfour.1 hfour.2.1⟩
  · rw [← ht.zero, nodePath_node ht.toIsNodeTimes _ (Nat.zero_le N)]
    have := (hmem hr 0 (Nat.zero_le N)).2.1 ht.zero
    rwa [← ht.zero] at this
  · obtain ⟨i, hi, hti⟩ := ht.half
    refine ⟨t i, ht.mem_Icc hi, ?_⟩
    rw [nodePath_node ht.toIsNodeTimes _ hi]
    exact (hmem hr i hi).2.2 hti

/-- **Fine radial loops give the value for the rim.** -/
theorem IsLocalIn.exists_fine_loopValue_eq_rim (hf : IsLocalIn k Pᶜ f) (hC : IsUnitCentral C)
    (hU : IsOpen U) (hP : P.Finite) (hPU : Pᶜ ⊆ U) (hh : IsPunctureDisc σ P p G.toGraphData h)
    (X : C) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) :
    ∃ δ > 0, ∀ (N : ℕ) (t r : ℕ → ℝ), IsRimTimes N t → (∀ i ≤ N, r i ∈ Icc r₀ 1) → r N = r 0 →
      (∀ i < N, |r i - r (i + 1)| < δ ∧ ‖rim (t i) - rim (t (i + 1))‖ < δ) →
      loopValue f G X (h ∘ nodePath N t (radialNode t r)) = loopValue f G X (h ∘ rim) := by
  obtain ⟨δ, hδ, hstep⟩ := hf.exists_step_loopValue_eq hC hU hP hPU hh X hr₀
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / δ)
  have hM0 : (0 : ℝ) < M := (by positivity : (0 : ℝ) < 4 / δ).trans hM
  have hMδ : 1 / (M : ℝ) < δ / 4 := by
    rw [one_div_lt hM0 (by positivity), one_div_div]
    exact hM
  refine ⟨δ / 4, by positivity, fun N t r ht hr hrN hfine => ?_⟩
  set step : ℕ → ℕ → ℝ := fun m i => (1 - m / M) * r i + m / M
  have hstepI : ∀ m ≤ M, ∀ i ≤ N, step m i ∈ Icc r₀ 1 := fun m hm i hi => by
    have ha : (m : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM0).2 (by exact_mod_cast hm)⟩
    exact convex_Icc r₀ 1 (hr i hi) (right_mem_Icc.2 hr₀1) (sub_nonneg.2 ha.2) ha.1 (by ring)
      |>.imp (fun h => by simpa [step] using h) fun h => by simpa [step] using h
  have hstep1 : ∀ m < M, ∀ i ≤ N, |step (m + 1) i - step m i| ≤ 1 / M := fun m _ i hi => by
    have : step (m + 1) i - step m i = (1 / M) * (1 - r i) := by
      simp only [step]
      push_cast
      ring
    rw [this, abs_mul, abs_of_pos (one_div_pos.2 hM0)]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [abs_of_nonneg (by linarith [(hr i hi).2])]
    linarith [(hr i hi).1, hr₀]
  have hmesh : ∀ m ≤ M, ∀ i < N, |step m i - step m (i + 1)| < δ / 4 := fun m hm i hi => by
    have ha : (m : ℝ) / M ≤ 1 := (div_le_one hM0).2 (by exact_mod_cast hm)
    have hm0 : (0 : ℝ) ≤ m / M := by positivity
    have : step m i - step m (i + 1) = (1 - m / M) * (r i - r (i + 1)) := by
      simp only [step]; ring
    rw [this, abs_mul, abs_of_nonneg (sub_nonneg.2 ha)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt (hfine i hi).1
  -- the corners before `j` already moved
  let mixed : ℕ → ℕ → ℕ → ℝ := fun m j i => if i % N < j then step (m + 1) i else step m i
  have hNmod : ∀ i < N, i % N = i := fun i hi => Nat.mod_eq_of_lt hi
  have hwrap : ∀ m, step m N = step m 0 := fun m => by simp only [step, hrN]
  have hmI : ∀ m < M, ∀ j, ∀ i ≤ N, mixed m j i ∈ Icc r₀ 1 := fun m hm j i hi => by
    simp only [mixed]
    split_ifs
    exacts [hstepI _ hm i hi, hstepI _ hm.le i hi]
  have hmN : ∀ m j, mixed m j N = mixed m j 0 := fun m j => by
    simp only [mixed, Nat.mod_self, Nat.zero_mod]
    by_cases hj : 0 < j <;> simp [hj, hwrap]
  have hdist : ∀ (a b : ℕ → ℝ) (i i' : ℕ), i' ≤ N → i ≤ N → b i' ∈ Icc r₀ 1 →
      dist (radialNode t a i) (radialNode t b i') ≤
        |a i - b i'| + ‖rim (t i) - rim (t i')‖ := fun a b i i' hi' hi hb => by
    rw [dist_eq_norm, show radialNode t a i - radialNode t b i' =
      (a i - b i') • (rim (t i) - squareCentre) + b i' • (rim (t i) - rim (t i')) by
        simp only [radialNode]; module]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_rim_sub_centre (ht.mem_Icc hi)).2
    · rw [norm_smul, Real.norm_of_nonneg (hr₀.le.trans hb.1)]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
  have hmm : ∀ m < M, ∀ j, ∀ i < N, dist (radialNode t (mixed m j) i)
      (radialNode t (mixed m j) (i + 1)) < δ := fun m hm j i hi => by
    refine (hdist _ _ i (i + 1) hi hi.le (hmI m hm j (i + 1) hi)).trans_lt ?_
    have h1 : |mixed m j i - mixed m j (i + 1)| < δ / 2 := by
      have a := abs_lt.1 (hmesh m hm.le i hi)
      have b := abs_lt.1 (hmesh (m + 1) hm i hi)
      have c := abs_le.1 (hstep1 m hm i hi.le)
      have d := abs_le.1 (hstep1 m hm (i + 1) hi)
      simp only [mixed]
      split_ifs <;> rw [abs_lt] <;> constructor <;> linarith
    linarith [(hfine i hi).2]
  have hone : ∀ m < M, ∀ j < N,
      loopValue f G X (h ∘ nodePath N t (radialNode t (mixed m j))) =
        loopValue f G X (h ∘ nodePath N t (radialNode t (mixed m (j + 1)))) := fun m hm j hj => by
    refine hstep N t _ _ j ht hj.le (hmI m hm j) (hmI m hm _) (hmN m j) (hmN m _)
      (fun i hi => ⟨hmm m hm j i hi, hmm m hm _ i hi⟩) (fun i hi hne => ?_) ?_
    · have hij : i % N = j := by
        simp only [mixed] at hne
        split_ifs at hne <;> first | exact absurd rfl hne | omega
      rcases hi.eq_or_lt with rfl | hlt
      · rw [Nat.mod_self] at hij
        subst hij
        simp only [radialNode, hmN, ht.last, ht.zero, RimLoop.rim_one, RimLoop.rim_zero, and_self]
      · rw [hNmod i hlt] at hij
        subst hij
        exact ⟨rfl, rfl⟩
    · refine (hdist _ _ j j hj.le hj.le (hmI m hm j j hj.le)).trans_lt ?_
      simp only [sub_self, norm_zero, add_zero, mixed, hNmod j hj, Nat.lt_succ_self, lt_irrefl,
        if_true, if_false]
      linarith [hstep1 m hm j hj.le]
  have hrow : ∀ m < M, ∀ j ≤ N,
      loopValue f G X (h ∘ nodePath N t (radialNode t (step m))) =
        loopValue f G X (h ∘ nodePath N t (radialNode t (mixed m j))) := fun m hm j hj => by
    induction j with
    | zero => simp [mixed]
    | succ j ih => exact (ih (by omega)).trans (hone m hm j hj)
  have hall : ∀ m ≤ M, loopValue f G X (h ∘ nodePath N t (radialNode t r)) =
      loopValue f G X (h ∘ nodePath N t (radialNode t (step m))) := fun m hm => by
    induction m with
    | zero => simp [step]
    | succ m ih =>
      refine (ih (by omega)).trans ((hrow m hm N le_rfl).trans ?_)
      congr
      funext i
      simp [mixed, Nat.mod_lt _ ht.pos]
  rw [hall M le_rfl]
  have hM1 : ∀ i, step M i = 1 := fun i => by simp [step, hM0.ne']
  rw [show step M = fun _ => (1 : ℝ) from funext hM1]
  have hfree := hh.isFreeLoop_radial (r := fun _ => (1 : ℝ)) ht one_pos
    (fun _ _ => right_mem_Icc.2 le_rfl) rfl
  have heq : ∀ x ∈ Icc (0 : ℝ) 1, h (rim x) = h (nodePath N t (radialNode t fun _ => 1) x) :=
    fun x hx => by rw [radialPath_const ht one_pos hx, one_smul, add_sub_cancel]
  refine hf.loopValue_reparam hU G X (hfree.mono hPU) (IsFreeLoop.mono ?_ hPU) strictMonoOn_id
    continuousOn_id rfl rfl heq
  exact hh.isFreeLoop (isPLPath_comp hh.disc RimLoop.isPLPath_rim fun x hx => (rim_mem hx).1)
    (by rw [RimLoop.rim_one, RimLoop.rim_zero]) rim_injOn fun x hx =>
      ⟨(rim_mem hx).1, fun e => (rim_mem hx).2 (e ▸ squareCentre_mem)⟩

/-- **The shrunk rims give the value for the rim.** -/
theorem IsLocalIn.loopValue_scaled_rim (hf : IsLocalIn k Pᶜ f) (hC : IsUnitCentral C)
    (hU : IsOpen U) (hP : P.Finite) (hPU : Pᶜ ⊆ U) (hh : IsPunctureDisc σ P p G.toGraphData h)
    (X : C) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ γ : ℝ → S, IsFreeLoop Pᶜ G.toGraphData γ ∧
      (∀ x ∈ Icc (0 : ℝ) 1, γ x = h (squareCentre + R • (rim x - squareCentre))) ∧
      loopValue f G X γ = loopValue f G X (h ∘ rim) := by
  obtain ⟨δ, hδ, hfine⟩ := hf.exists_fine_loopValue_eq_rim hC hU hP hPU hh X hR hR1
  obtain ⟨η, hη, hrim⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuous_rim.continuousOn (s := Icc 0 1)))
    δ hδ
  obtain ⟨N, t, ht, hmesh, hF⟩ := exists_nodeTimes {1 / 4, 1 / 2, 3 / 4}
    (by simp [Set.insert_subset_iff]; norm_num) hη
  have hrt : IsRimTimes N t := isRimTimes_of_corners ht fun q hq => hF q (by simpa using hq)
  refine ⟨_, hh.isFreeLoop_radial hrt hR (r := fun _ => R) (fun _ _ => ⟨le_rfl, hR1⟩) rfl,
    fun x hx => congrArg h (radialPath_const hrt hR hx),
    hfine N t _ hrt (fun _ _ => ⟨le_rfl, hR1⟩) rfl fun i hi => ⟨by simpa using hδ, ?_⟩⟩
  rw [← dist_eq_norm]
  refine hrim _ (ht.mem_Icc hi.le) _ (ht.mem_Icc hi) ?_
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 (ht.lt i hi))]
  exact hmesh i hi

end BordismPresentation.StringNets
