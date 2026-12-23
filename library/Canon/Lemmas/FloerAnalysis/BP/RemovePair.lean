/-
A pair of round circles in a disc with nothing else in it is a free stabilisation.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.BP.PairFrame

/-!
# Recognising a free stabilisation

Let a diagram with further points show, in some disc, a lower and an upper circle as the two unit
circles about `∓ 1 / 2`, a basepoint at the centre and two further points at `± 1`, with nothing
else in the closed disc of radius two.  Without the two circles and the basepoint it is again a
diagram: the small disc inside either circle joins the component outside.  The given diagram is
its free stabilisation at the centre, which becomes a further point.

## Main results

* `FloerAnalysis.BP.existsUnique_mem_component_erase_disc`: erasing one round circle.
* `FloerAnalysis.BP.exists_isFreeDisc_of_pair`: the smaller diagram and its free stabilisation.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- Erasing the circle of a disc joins the open disc to the component outside it: when only the
point `m` lies in the closed disc, each component holds one of the others. -/
theorem existsUnique_mem_component_erase_disc {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ψ : ℂ → S} {O : Set ℂ} (hψ : IsDisc ψ O)
    {c : ℂ} {R : ℝ} (hR : 1 < R) (hcO : ball c R ⊆ O) {L : Set S}
    (hL : Disjoint (ψ '' ball c R) L) {k k' : ℕ} {w : Fin k → S} {m : Fin k}
    (hm : w m ∈ ψ '' closedBall c 1) (hoff : ∀ n, n ≠ m → w n ∉ ψ '' closedBall c 1)
    {f : Fin k' → Fin k} (hfi : Injective f) (hf : range f = {m}ᶜ)
    (hex : ∀ q ∉ range (discCircle ψ c) ∪ L,
      ∃! n, w n ∈ connectedComponentIn (range (discCircle ψ c) ∪ L)ᶜ q) :
    ∀ q ∉ L, ∃! n, w (f n) ∈ connectedComponentIn Lᶜ q := by
  intro q hq
  set T : Set S := (range (discCircle ψ c) ∪ L)ᶜ
  set V : Set S := connectedComponentIn Lᶜ q with hV
  set K : Set S := ψ '' closedBall c 1
  have hqV : q ∈ V := mem_connectedComponentIn hq
  have h1R : closedBall c 1 ⊆ ball c R := closedBall_subset_ball hR
  have hdisc : (V ∩ K).Nonempty → ψ '' ball c R ⊆ V := fun ⟨x, hxV, hxK⟩ => by
    rw [hV, connectedComponentIn_eq hxV]
    exact ((convex_ball c R).isPreconnected.image _
      (hψ.contMDiffOn.continuousOn.mono hcO)).subset_connectedComponentIn
      (image_mono h1R hxK) fun y hy => disjoint_left.1 hL hy
  have hVK : IsPreconnected (V \ K) := by
    by_cases hmeet : (V ∩ K).Nonempty
    · exact hψ.isPreconnected_diff_image_closedBall zero_le_one hR hcO
        isPreconnected_connectedComponentIn (hdisc hmeet)
    · rw [show V \ K = V from sdiff_eq_left.2 (disjoint_left.2
        fun x h h' => hmeet ⟨x, h, h'⟩)]
      exact isPreconnected_connectedComponentIn
  obtain ⟨q', hq'⟩ : (V \ K).Nonempty := by
    by_cases hqK : q ∈ K
    · set z : ℂ := c + (((1 + R) / 2 : ℝ) : ℂ) with hz
      have hd : dist z c = (1 + R) / 2 := by
        rw [hz, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      have hzR : z ∈ ball c R := by rw [mem_ball, hd]; linarith
      refine ⟨ψ z, hdisc ⟨q, hqV, hqK⟩ (mem_image_of_mem ψ hzR), fun h => ?_⟩
      obtain ⟨z', hz', he⟩ := h
      obtain rfl := hψ.injOn (hcO (h1R hz')) (hcO hzR) he
      rw [mem_closedBall, hd] at hz'
      linarith
    · exact ⟨q, hqV, hqK⟩
  have hVT : V \ K ⊆ T := by
    rintro x ⟨hxV, hxK⟩ (h | h)
    · rw [range_discCircle] at h
      exact hxK (image_mono sphere_subset_closedBall h)
    · exact connectedComponentIn_subset _ _ hxV h
  have hq'L : q' ∉ range (discCircle ψ c) ∪ L := hVT hq'
  set C : Set S := connectedComponentIn T q'
  have hCV : C ⊆ V := by
    rw [hV, connectedComponentIn_eq hq'.1]
    exact connectedComponentIn_mono q' (compl_subset_compl.2 subset_union_right)
  have hVC : V \ K ⊆ C := hVK.subset_connectedComponentIn hq' hVT
  have hball : ψ '' ball c 1 ⊆ K := image_mono ball_subset_closedBall
  have hCK : Disjoint C K := by
    have hKc : IsClosed K := ((isCompact_closedBall c 1).image_of_continuousOn
      (hψ.contMDiffOn.continuousOn.mono (h1R.trans hcO))).isClosed
    refine disjoint_left.2 fun x hx hxK => ?_
    have hsub : C ⊆ Kᶜ := by
      refine (isPreconnected_connectedComponentIn (F := T) (x := q')).subset_right_of_subset_union
        (hψ.isOpen_image isOpen_ball ((ball_subset_ball hR.le).trans hcO)) hKc.isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' (hball hy)) (fun y hy => ?_)
        ⟨q', mem_connectedComponentIn hq'L, hq'.2⟩
      by_cases hyK : y ∈ K
      · obtain ⟨z, hz, rfl⟩ := hyK
        rw [← ball_union_sphere] at hz
        rcases hz with hz | hz
        · exact Or.inl ⟨z, hz, rfl⟩
        · exact absurd (Or.inl (range_discCircle ψ c ▸ mem_image_of_mem ψ hz))
            (connectedComponentIn_subset T q' hy)
      · exact Or.inr hyK
    exact hsub hx hxK
  obtain ⟨n₀, hn₀, huniq⟩ := hex q' hq'L
  have hne : n₀ ≠ m := by
    rintro rfl
    exact disjoint_left.1 hCK hn₀ hm
  obtain ⟨n, rfl⟩ : n₀ ∈ range f := hf ▸ hne
  refine ⟨n, hCV hn₀, fun n' hn' => hfi (huniq _ (hVC ⟨hn', hoff _ ?_⟩))⟩
  exact (hf ▸ mem_range_self n' : f n' ∈ ({m}ᶜ : Set (Fin k)))

/-- The indices of a family other than a given one, numbered afresh. -/
theorem exists_injective_range_eq_compl {n : ℕ} (i : Fin n) :
    ∃ f : Fin (n - 1) → Fin n, Injective f ∧ range f = {i}ᶜ := by
  obtain _ | n := n
  · exact i.elim0
  · exact ⟨i.succAbove, Fin.succAbove_right_injective, Fin.range_succAbove i⟩

/-- **A pair in a free disc is a free stabilisation.**  If a disc shows a lower and an upper
circle about `∓ 1 / 2`, a basepoint at the centre and two further points at `± 1`, and holds
nothing else of the diagram, then deleting the three gives a diagram with the centre as a further
point, whose free stabilisation in the disc is the given one. -/
theorem exists_isFreeDisc_of_pair {D : PointedDiagram} {Z : Set D.Surface}
    (hZ : IsFurtherPoints D Z) (hd : 2 ≤ D.d) {i j : Fin D.d} {m : Fin D.k} {ψ : ℂ → D.Surface}
    {O : Set ℂ} (hψ : IsDisc ψ O) (hO : closedBall (0 : ℂ) 2 ⊆ O) (h0 : ψ 0 = D.w m)
    (h1 : ψ 1 ∈ Z) (h1' : ψ (-1) ∈ Z) (ha : range (D.lower i) = ψ '' sphere (-(1 / 2)) 1)
    (hb : range (D.upper j) = ψ '' sphere (1 / 2) 1)
    (hfree : Disjoint (ψ '' closedBall (0 : ℂ) 2)
      ((⋃ l ∈ ({i}ᶜ : Set (Fin D.d)), range (D.lower l)) ∪
        (⋃ l ∈ ({j}ᶜ : Set (Fin D.d)), range (D.upper l)) ∪ (range D.w \ {ψ 0}) ∪
          (Z \ {ψ 1, ψ (-1)}))) :
    ∃ (E : PointedDiagram) (Z' : Set E.Surface) (q : E.Surface) (χ : ℂ → E.Surface) (O' : Set ℂ)
      (h : IsFreeDisc E Z' q χ O'), q ∈ Z' ∧ IsFurtherPoints E Z' ∧ E.k + 1 = D.k ∧
        PlainStep ⟨D, Z⟩ ⟨h.stabilised, newPoints χ Z' q⟩ := by
  obtain ⟨fi, hfii, hfi⟩ := exists_injective_range_eq_compl i
  obtain ⟨fj, hfji, hfj⟩ := exists_injective_range_eq_compl j
  obtain ⟨fm, hfmi, hfm⟩ := exists_injective_range_eq_compl m
  have hlow : (⋃ l, range (D.lower (fi l))) = ⋃ l ∈ ({i}ᶜ : Set (Fin D.d)), range (D.lower l) := by
    rw [← hfi, biUnion_range]
  have hupp : (⋃ l, range (D.upper (fj l))) = ⋃ l ∈ ({j}ᶜ : Set (Fin D.d)), range (D.upper l) := by
    rw [← hfj, biUnion_range]
  have hne : ∀ l, fm l ≠ m := fun l => (hfm ▸ mem_range_self l : fm l ∈ ({m}ᶜ : Set (Fin D.k)))
  have hwfree : ∀ n, n ≠ m → D.w n ∉ ψ '' closedBall (0 : ℂ) 2 := fun n hn h =>
    disjoint_left.1 hfree h (Or.inl (Or.inr ⟨⟨n, rfl⟩, fun e =>
      hn (D.w_injective ((mem_singleton_iff.1 e).trans h0))⟩))
  have hsplit : ∀ {γ : Fin D.d → Circle → D.Surface} {l : Fin D.d}
      {g : Fin (D.d - 1) → Fin D.d}, range g = {l}ᶜ →
      range (γ l) ∪ (⋃ n, range (γ (g n))) = ⋃ n, range (γ n) := fun {γ l g} hg => by
    refine subset_antisymm (union_subset (subset_iUnion (fun n => range (γ n)) l)
      (iUnion_subset fun n => subset_iUnion (fun n => range (γ n)) (g n))) (iUnion_subset ?_)
    intro n
    by_cases hn : n = l
    · exact hn ▸ subset_union_left
    · obtain ⟨n, rfl⟩ : n ∈ range g := hg ▸ hn
      exact (subset_iUnion (fun n => range (γ (g n))) n).trans subset_union_right
  have hcomp : ∀ {γ : Fin D.d → Circle → D.Surface} {l : Fin D.d}
      {g : Fin (D.d - 1) → Fin D.d} {c : ℂ}, range g = {l}ᶜ → ‖c‖ = 1 / 2 →
      range (γ l) = ψ '' sphere c 1 →
      Disjoint (ψ '' closedBall (0 : ℂ) 2) (⋃ n, range (γ (g n))) →
      (∀ p ∉ ⋃ n, range (γ n), ∃! n, D.w n ∈ connectedComponentIn (⋃ n, range (γ n))ᶜ p) →
      ∀ p ∉ ⋃ n, range (γ (g n)),
        ∃! n, D.w (fm n) ∈ connectedComponentIn (⋃ n, range (γ (g n)))ᶜ p := by
    intro γ l g c hg hc hl hdis hex
    obtain ⟨hball, -, hcb⟩ := ball_half_subset hc
    refine existsUnique_mem_component_erase_disc hψ (by norm_num : (1 : ℝ) < 7 / 5)
      (hball.trans hO) (hdis.mono_left (image_mono hball)) (w := D.w) (m := m) ⟨0, ?_, h0⟩
      (fun n hn h => hwfree n hn (image_mono hcb h)) hfmi hfm ?_
    · rw [mem_closedBall, dist_comm, dist_zero_right, hc]
      norm_num
    · rw [range_discCircle, ← hl, hsplit hg]
      exact hex
  let E : PointedDiagram :=
    { genus := D.genus
      k := D.k - 1
      d := D.d - 1
      d_add_one := by have := D.d_add_one; have := m.pos; omega
      d_pos := by omega
      Surface := D.Surface
      isOfType := D.isOfType
      lower := D.lower ∘ fi
      upper := D.upper ∘ fj
      w := D.w ∘ fm
      lower_isSmoothEmbedding := fun l => D.lower_isSmoothEmbedding (fi l)
      upper_isSmoothEmbedding := fun l => D.upper_isSmoothEmbedding (fj l)
      lower_disjoint := fun l l' hll => D.lower_disjoint (hfii.ne hll)
      upper_disjoint := fun l l' hll => D.upper_disjoint (hfji.ne hll)
      transverse := fun l l' => D.transverse (fi l) (fj l')
      w_injective := D.w_injective.comp hfmi
      w_notMem := fun n hn => D.w_notMem (fm n) (hn.imp
        (fun h => iUnion_subset (fun l => subset_iUnion (fun l => range (D.lower l)) (fi l)) h)
        fun h => iUnion_subset (fun l => subset_iUnion (fun l => range (D.upper l)) (fj l)) h)
      lower_component := hcomp hfi (c := -(1 / 2)) (by simp) ha
        (hfree.mono_right fun x hx => Or.inl (Or.inl (Or.inl (hlow ▸ hx)))) D.lower_component
      upper_component := hcomp hfj (c := 1 / 2) (by simp) hb
        (hfree.mono_right fun x hx => Or.inl (Or.inl (Or.inr (hupp ▸ hx)))) D.upper_component }
  set Z' : Set D.Surface := insert (ψ 0) (Z \ {ψ 1, ψ (-1)}) with hZ'
  have h0Z : ψ 0 ∉ Z := fun h => disjoint_left.1 hZ.disjoint h (Or.inr ⟨m, h0.symm⟩)
  have hZ'diff : Z' \ {ψ 0} = Z \ {ψ 1, ψ (-1)} := by
    rw [hZ', insert_sdiff_of_mem _ (mem_singleton _)]
    exact sdiff_singleton_eq_self fun h => h0Z h.1
  have hfin : Z'.Finite := hZ.finite.sdiff.insert _
  have hav : Disjoint (ψ '' closedBall (0 : ℂ) 2) (obstacles E Z' (ψ 0)) := by
    refine hfree.mono_right ?_
    rintro x (((hx | hx) | ⟨n, rfl⟩) | hx)
    · exact Or.inl (Or.inl (Or.inl (hlow ▸ hx)))
    · exact Or.inl (Or.inl (Or.inr (hupp ▸ hx)))
    · exact Or.inl (Or.inr ⟨⟨fm n, rfl⟩, fun e =>
        hne n (D.w_injective ((mem_singleton_iff.1 e).trans h0))⟩)
    · exact Or.inr (hZ'diff ▸ hx)
  have h : IsFreeDisc E Z' (ψ 0) ψ O := ⟨hfin, hψ, hO, rfl, hav⟩
  refine ⟨E, Z', ψ 0, ψ, O, h, mem_insert _ _, ⟨hfin, ?_⟩,
    show D.k - 1 + 1 = D.k by have := m.pos; omega, Or.inl ?_⟩
  · refine disjoint_left.2 ?_
    rintro x (rfl | hx) hxE
    · rcases hxE with (hxE | hxE) | ⟨n, hn⟩
      · exact D.w_notMem m (h0 ▸ Or.inl (iUnion_subset
          (fun l => subset_iUnion (fun l => range (D.lower l)) (fi l)) hxE))
      · exact D.w_notMem m (h0 ▸ Or.inr (iUnion_subset
          (fun l => subset_iUnion (fun l => range (D.upper l)) (fj l)) hxE))
      · exact hne n (D.w_injective (hn.trans h0))
    · refine disjoint_left.1 hZ.disjoint hx.1 ?_
      rcases hxE with (hxE | hxE) | ⟨n, rfl⟩
      · exact Or.inl (Or.inl (iUnion_subset
          (fun l => subset_iUnion (fun l => range (D.lower l)) (fi l)) hxE))
      · exact Or.inl (Or.inr (iUnion_subset
          (fun l => subset_iUnion (fun l => range (D.upper l)) (fj l)) hxE))
      · exact Or.inr ⟨fm n, rfl⟩
  · have hins : ∀ {γ : Fin D.d → Circle → D.Surface} {l : Fin D.d}
        {g : Fin (D.d - 1) → Fin D.d}, range g = {l}ᶜ →
        insert (range (γ l)) (range (range ∘ fun n => γ (g n))) = range (range ∘ γ) :=
      fun {γ l g} hg => by
        rw [show (range ∘ fun n => γ (g n)) = (range ∘ γ) ∘ g from rfl, range_comp (range ∘ γ),
          hg, show range (γ l) = (range ∘ γ) l from rfl, ← image_insert_eq,
          insert_eq, union_compl_self, image_univ]
    refine ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞, ⟨fun x _ => ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [show ⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) = id from rfl, mfderiv_id]
      show 0 < (ContinuousLinearMap.id ℝ ℂ).det
      simp [ContinuousLinearMap.det]
    · rw [h.range_lower, range_discCircle, ← ha]
      exact (hins hfi).symm
    · rw [h.range_upper, range_discCircle, ← hb]
      exact (hins hfj).symm
    · rw [h.range_w, show ⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) = id from rfl, image_id,
        show range E.w = D.w '' ({m}ᶜ : Set (Fin D.k)) from (range_comp D.w fm).trans
          (congrArg (D.w '' ·) hfm)]
      show range D.w = insert (ψ 0) (D.w '' ({m}ᶜ : Set (Fin D.k)))
      rw [show insert (ψ 0) (D.w '' ({m}ᶜ : Set (Fin D.k))) = D.w '' insert m {m}ᶜ by
        rw [image_insert_eq, h0], insert_eq, union_compl_self, image_univ]
    · show id '' Z = {ψ 1, ψ (-1)} ∪ (Z' \ {ψ 0})
      rw [image_id, hZ'diff, union_sdiff_cancel (insert_subset h1 (singleton_subset_iff.2 h1'))]

end FloerAnalysis.BP

end
