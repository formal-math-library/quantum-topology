/-
A tree clasper with leaves as a strict tree clasper in the manifold with the holes filled.
-/
import Canon.Bridge.Proofs.Clasper.TreeIncidence
import Canon.Clasper.YSurgery
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LeafGluing
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LeafProfile
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.PairOfPants
import Canon.Lemmas.Clasper.TreeWinding

/-!
# Filling the holes of a tree clasper

A tree clasper whose constituents at the ends are leaves becomes a strict tree clasper when
cylinders are glued into the holes of the leaves, some parallel axes of each being the link.  For
each choice of one axis in every leaf the filled manifold off the chosen axes maps into the given
one, alike on the solid tori.

## Main results

* `FiniteTypeFoundations.Slots.exists_filling`: the filled clasper and the map.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

open Clasper

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The box at a slot of a place lies in the domain of the chart of its constituent. -/
theorem slotRot_mem_chartDomain_of_mem_stdOverlap {nl nd nn : ℕ}
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    slotRot (endSlot x) q ∈ chartDomain (endConstituent x) := by
  rcases x with l | d | ⟨v, k⟩
  · show slotRot 0 q ∈ leafDomain
    rw [slotRot_zero]
    exact stdOverlap_subset_leafDomain hq
  · show slotRot 0 q ∈ diskLeafDomain
    rw [slotRot_zero]
    exact (stdOverlap_subset_leafDomain hq).1
  · exact Or.inr (mem_iUnion.2 ⟨k, q, stdOverlap_subset_stdStrip hq, rfl⟩)

omit [T2Space M] in
/-- A point of the chart of a constituent meets the inner part of the chart of a leaf only as
the same point of the same chart. -/
theorem eq_of_chart_eq_innerLeaf {G : GraphClasper o (∅ : Set M)}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (hχ : IsAtlas o (∅ : Set M) G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes} {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) {l : Fin G.numLeaves} {p' : ℝ × ℂ} (h1 : |p'.1| < 1)
    (h2 : 2 / 5 < ‖p'.2‖) (h3 : ‖p'.2‖ < 1) (e : χ c p = χ (Sum.inl l) p') :
    c = Sum.inl l ∧ p = p' := by
  rcases (hχ.2.2.2.2.2.2.1 c (Sum.inl l) p p' hp ⟨Or.inl ⟨h1, by linarith⟩, h2⟩).1 e with
    h | ⟨x, y, -, -, -, hy, q, hq, -, hp'⟩
  · exact h
  · exfalso
    have hs : endSlot y = 0 := by
      rcases y with l' | d | v <;> simp_all [endConstituent, endSlot]
    rw [hs, slotRot_zero] at hp'
    have h := (stdOverlap_stdFlip_mem (twist (ends x).1) hq).2.1
    rw [← hp'] at h
    linarith [(le_abs_self _).trans (Complex.abs_re_le_norm p'.2)]

/-- **The filling of a tree clasper.**  A tree clasper with leaves gives a strict tree clasper in
a manifold with a set `L` of `N` axes for each leaf, with disjoint neighbourhoods `O`, and for each
choice of axes a positive embedding of the complement of those chosen which carries the solid tori
of the one to those of the other. -/
theorem exists_filling {G : GraphClasper o (∅ : Set M)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable) (ht : G.numEdges + 1 = G.numLeaves + G.numNodes) {U : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ) (na : ℕ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W) (_ : IsManifold (𝓡 3) ∞ W)
      (oW : Manifold.Orientation (𝓡 3) W) (L : Set W) (T : GraphClasper oW L) (N : Set W)
      (κ' : Fin T.numEdges × Bool → ℝ × ℂ → W)
      (e : Fin G.numEdges × Bool ≃ Fin T.numEdges × Bool)
      (O : Fin G.numLeaves × Fin na → Set W) (q : (Fin G.numLeaves → Fin na) → W → M),
      T.IsTree ∧ T.IsStrict ∧ T.numNodes = G.numNodes ∧ T.IsSurgeryTube N κ' ∧
      (∀ a, IsOpen (O a)) ∧ (∀ a b, a ≠ b → Disjoint (O a) (O b)) ∧ L ⊆ ⋃ a, O a ∧
      (∀ s, ∀ x, (∀ l, x ∈ L → x ∉ O (l, s l)) →
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ (q s) x ∧ oW.PreservesAt o (q s) x) ∧
      (∀ s, InjOn (q s) {x | ∀ l, x ∈ L → x ∉ O (l, s l)}) ∧
      ∀ i t w, ‖w‖ ≤ 1 → κ' (e i) (t, w) ∉ L ∧ ∀ s, q s (κ' (e i) (t, w)) = κ i (t, w) := by
  classical
  obtain ⟨ends, twist, χ, hχ, hU, hκ⟩ := hκ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := id hχ
  have hd : IsEmpty (Fin G.numDiskLeaves) := ⟨fun d => (Fin.cast ha.1 d).elim0⟩
  have hcount : G.numLeaves + 3 * G.numNodes = 2 * G.numEdges := by
    have := Fintype.card_congr ends
    simp [ha.1] at this
    omega
  have : Nonempty (Fin G.numLeaves) := ⟨⟨0, by omega⟩⟩
  have hdom : ∀ c, ∀ p ∈ chartDomain c, |p.1| < 1 → χ c p ∈ U := fun c p hp _ =>
    hU ▸ mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩
  let UO : TopologicalSpace.Opens M := ⟨U, hU ▸ hχ.isOpen_iUnion_image⟩
  have hkey : ∀ {c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes} {p : ℝ × ℂ},
      p ∈ chartDomain c → ∀ {l : Fin G.numLeaves} {p' : ℝ × ℂ}, |p'.1| < 1 → 2 / 5 < ‖p'.2‖ →
        ‖p'.2‖ < 1 → χ c p = χ (Sum.inl l) p' → c = Sum.inl l ∧ p = p' :=
    fun hp _ _ a b c e => eq_of_chart_eq_innerLeaf hχ hp a b c e
  have hmem : ∀ (l : Fin G.numLeaves) (p : ℝ × ℂ), |p.1| < 1 → 2 / 5 < ‖p.2‖ → ‖p.2‖ < 1 →
      p ∈ chartDomain (Sum.inl l : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :=
    fun l p a b c => ⟨Or.inl ⟨a, by linarith⟩, b⟩
  let outer : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → Set (ℝ × ℂ) :=
    Sum.elim (fun _ => {p | 19 / 20 < ‖p.2‖}) fun _ => univ
  have hnear : ∀ a ∈ U, (∀ l p, |p.1| < 1 → 2 / 5 < ‖p.2‖ → ‖p.2‖ < 1 → χ (Sum.inl l) p ≠ a) →
      ∃ O ∈ 𝓝 a, ∀ b ∈ O, b ∈ U ∧
        ∀ l p, |p.1| < 1 → 2 / 5 < ‖p.2‖ → ‖p.2‖ < 1 → χ (Sum.inl l) p = b →
          19 / 20 < ‖p.2‖ := by
    intro a haU hna
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (show a ∈ ⋃ c, χ c '' chartDomain c from hU ▸ haU)
    have hO : IsOpen (chartDomain c ∩ outer c) := (isOpen_chartDomain c).inter (by
      rcases c with l | c
      · exact isOpen_lt continuous_const continuous_snd.norm
      · exact isOpen_univ)
    have hpo : p ∈ outer c := by
      rcases c with l | c
      · show 19 / 20 < ‖p.2‖
        by_contra hn
        exact hna l p (by rcases hp.1 with h | h <;> exact h.1) hp.2 (by linarith) rfl
      · trivial
    refine ⟨_, (hχ.isOpen_image c hO inter_subset_left).mem_nhds
      (mem_image_of_mem _ ⟨hp, hpo⟩), ?_⟩
    rintro _ ⟨p', ⟨hp', hpo'⟩, rfl⟩
    refine ⟨hU ▸ mem_iUnion.2 ⟨c, mem_image_of_mem _ hp'⟩, fun l p'' k1 k2 k3 e => ?_⟩
    obtain ⟨rfl, rfl⟩ := hkey hp' k1 k2 k3 e.symm
    exact hpo'
  obtain ⟨W, _, _, _, _, oW, ι, R, hι, hιi, hR, hRi, hιR, hcov⟩ :=
    exists_leafGluing (o := o) (fun l => χ (Sum.inl l)) UO
      (fun l p a b c => ⟨hdom _ p (hmem l p a b c) a,
        (h1 _).contMDiffAt ((isOpen_chartDomain _).mem_nhds (hmem l p a b c)),
        (h2 _ p (hmem l p a b c)).2⟩)
      (fun l l' p p' a b c a' b' c' e => by
        obtain ⟨e1, e2⟩ := hkey (hmem l p a b c) a' b' c' e
        exact ⟨Sum.inl_injective e1, e2⟩)
      fun a haU hna => by
        obtain ⟨O, hO, hOb⟩ := hnear a haU hna
        exact ⟨O, hO, fun l p a b c hmem => by
          linarith [(hOb _ hmem).2 l p a b (by linarith) rfl]⟩
  -- the link and the map
  obtain ⟨z, r, hz, hz', hr'⟩ := exists_axisPushes na
  let L : Set W := {x | ∃ l p, |p.1| < 1 ∧ p.2 ∈ range z ∧ R l p = x}
  let sq : Fin na → ℝ × ℂ → ℝ × ℂ := fun k p => (p.1, r k p.2)
  have : Nonempty M := ⟨hc.nonempty.some⟩
  let q : (Fin G.numLeaves → Fin na) → W → M := fun s x =>
    if h : ∃ lp : Fin G.numLeaves × (ℝ × ℂ), |lp.2.1| < 1 ∧ ‖lp.2.2‖ < 1 ∧ R lp.1 lp.2 = x
      then χ (Sum.inl h.choose.1) (sq (s h.choose.1) h.choose.2) else invFunOn ι U x
  let near : Fin na → Set (ℝ × ℂ) := fun k =>
    {p | |p.1| < 1 ∧ ‖p.2‖ < 1 ∧ ∀ k', k' ≠ k → ‖p.2 - z k‖ < ‖p.2 - z k'‖}
  let Oax : Fin G.numLeaves × Fin na → Set W := fun a => R a.1 '' near a.2
  have hmemO : ∀ {l p}, |p.1| < 1 → ∀ {k}, p.2 = z k → ∀ a,
      (R l p ∈ Oax a ↔ a = (l, k)) := fun {l p} hp {k} hk a => by
    have hp2 : ‖p.2‖ < 1 := by rw [hk]; linarith [hz' k]
    refine ⟨fun ⟨p', hp', e⟩ => ?_, fun h => ⟨p, ⟨hp, hp2, ?_⟩, by rw [h]⟩⟩
    · obtain ⟨e1, e2⟩ := hRi _ _ _ _ hp'.1 hp'.2.1 hp hp2 e
      refine Prod.ext e1 (by_contra fun hne => ?_)
      have := hp'.2.2 k (Ne.symm hne)
      rw [e2, hk, sub_self, norm_zero] at this
      exact absurd this (not_lt.2 (norm_nonneg _))
    · intro k' hk'
      rw [h] at hk'
      simp only [h, hk, sub_self, norm_zero, norm_pos_iff]
      exact sub_ne_zero.2 (hz.ne hk'.symm)
  have hqR : ∀ s l p, |p.1| < 1 → ‖p.2‖ < 1 →
      q s (R l p) = χ (Sum.inl l) (sq (s l) p) := fun s l p a b => by
    have h : ∃ lp : Fin G.numLeaves × (ℝ × ℂ),
        |lp.2.1| < 1 ∧ ‖lp.2.2‖ < 1 ∧ R lp.1 lp.2 = R l p := ⟨(l, p), a, b, rfl⟩
    obtain ⟨a', b', e⟩ := h.choose_spec
    obtain ⟨e1, e2⟩ := hRi _ _ _ _ a' b' a b e
    simp only [q, dif_pos h, e1, e2]
  have hqι : ∀ s, ∀ a ∈ U, (∀ l p, |p.1| < 1 → 2 / 5 < ‖p.2‖ → ‖p.2‖ < 1 →
      χ (Sum.inl l) p = a → 9 / 10 ≤ ‖p.2‖) → q s (ι a) = a := fun s a haU hfix => by
    by_cases h : ∃ lp : Fin G.numLeaves × (ℝ × ℂ), |lp.2.1| < 1 ∧ ‖lp.2.2‖ < 1 ∧
        R lp.1 lp.2 = ι a
    · obtain ⟨⟨l, p⟩, a', b', e⟩ := h
      obtain ⟨hlow, heq⟩ := (hιR a haU l p a' b').1 e.symm
      rw [← e, hqR s l p a' b']
      simp only [sq, (hr' (s l)).2.2.2.1 _ (hfix l p a' hlow b' heq)]
      exact heq
    · simp only [q, dif_neg h]
      exact hιi.leftInvOn_invFunOn haU
  have hιL : ∀ a ∈ U, ι a ∉ L := fun a haU ⟨l, p, a', ⟨k, b'⟩, e⟩ => by
    have := ((hιR a haU l p a' (by rw [← b']; linarith [hz' k])).1 e.symm).1
    rw [← b'] at this
    linarith [hz' k]
  have hsq : ∀ k, ∀ p : ℝ × ℂ, |p.1| < 1 → p.2 ≠ z k → ‖p.2‖ < 1 →
      SmoothPosAt (sq k) p ∧ |(sq k p).1| < 1 ∧ 2 / 5 < ‖(sq k p).2‖ ∧ ‖(sq k p).2‖ < 1 := by
    intro k p a hp b
    obtain ⟨hrd, -, hrpos, -, hrlow, hr1⟩ := hr' k
    have hrAt : ContDiffAt ℝ ∞ (r k) p.2 := hrd.contDiffAt (isOpen_compl_singleton.mem_nhds hp)
    refine ⟨⟨contDiffAt_fst.prodMk (hrAt.comp p contDiffAt_snd), ?_⟩, a, hrlow _ hp, hr1 _ b⟩
    have hf : HasFDerivAt (sq k)
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (r k) p.2)) p :=
      (hasFDerivAt_id p.1).prodMap p (hrAt.differentiableAt (by simp)).hasFDerivAt
    rw [hf.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
      LinearMap.det_prodMap, ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul]
    exact hrpos _ hp
  -- the index translation
  let σ : Fin 0 ⊕ Fin G.numLeaves ⊕ Fin G.numNodes ≃
      Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes :=
    (Equiv.emptySum (Fin 0) _).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.emptySum (Fin G.numDiskLeaves) _).symm)
  let π : Fin 0 ⊕ Fin G.numLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 :=
    (Equiv.emptySum (Fin 0) _).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.emptySum (Fin G.numDiskLeaves) _).symm)
  have hπc : ∀ x, endConstituent (π x) = σ (endConstituent x) := by
    rintro (i | l | v)
    exacts [i.elim0, rfl, rfl]
  have hπs : ∀ x, endSlot (π x) = endSlot x := by
    rintro (i | l | v)
    exacts [i.elim0, rfl, rfl]
  let χ' : Fin 0 ⊕ Fin G.numLeaves ⊕ Fin G.numNodes → ℝ × ℂ → W :=
    Sum.elim (fun i => i.elim0) (Sum.elim
      (fun l p => if 2 / 5 < ‖p.2‖ then ι (χ (Sum.inl l) p) else R l p)
      fun v => ι ∘ χ (Sum.inr (Sum.inr v)))
  have hlow : ∀ l p, |p.1| < 1 → ‖p.2‖ < 1 → χ' (Sum.inr (Sum.inl l)) p = R l p := by
    intro l p a b
    show (if 2 / 5 < ‖p.2‖ then ι (χ (Sum.inl l) p) else R l p) = R l p
    split_ifs with h
    · exact (hιR _ (hdom _ p (hmem l p a h b) a) l p a b).2 ⟨h, rfl⟩
    · rfl
  have hhigh : ∀ c, ∀ p ∈ chartDomain (σ c), χ' c p = ι (χ (σ c) p) ∧ χ (σ c) p ∈ U := by
    intro c p hp
    refine ⟨?_, hU ▸ mem_iUnion.2 ⟨σ c, mem_image_of_mem _ hp⟩⟩
    rcases c with i | l | v
    · exact i.elim0
    · exact if_pos hp.2
    · rfl
  have hcases : ∀ c, ∀ p ∈ chartDomain c, p ∈ chartDomain (σ c) ∨
      ∃ l, c = Sum.inr (Sum.inl l) ∧ |p.1| < 1 ∧ ‖p.2‖ ≤ 2 / 5 ∧ χ' c p = R l p := by
    rintro (i | l | v) p hp
    · exact i.elim0
    · by_cases h : 2 / 5 < ‖p.2‖
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨l, rfl, by rcases hp with hp | hp <;> exact hp.1, not_lt.1 h, if_neg h⟩
    · exact Or.inl hp
  have hsub : ∀ c, chartDomain (σ c) ⊆ chartDomain c := by
    rintro (i | l | v) p hp
    exacts [i.elim0, hp.1, hp]
  let ends' := π.trans ends
  have hat : IsAtlas oW L (fun i : Fin 0 => i.elim0)
      (fun l => χ' (Sum.inr (Sum.inl l)) '' stdDisc) (fun v => ι '' G.node v)
      (fun i => ι '' G.edge i) ends' twist χ' := by
    have hAt : ∀ c, ∀ p ∈ chartDomain c, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (χ' c) p ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt oW (χ' c) p := by
      intro c p hp
      rcases hcases c p hp with hh | ⟨l, rfl, a, b, -⟩
      · have hev : χ' c =ᶠ[𝓝 p] ι ∘ χ (σ c) :=
          eventually_of_mem ((isOpen_chartDomain _).mem_nhds hh) fun x hx => (hhigh c x hx).1
        obtain ⟨hd, ho⟩ := hι _ (hhigh c p hh).2
        have hdc := (h1 (σ c)).contMDiffAt ((isOpen_chartDomain _).mem_nhds hh)
        exact ⟨(hd.comp p hdc).congr_of_eventuallyEq hev,
          (Manifold.Orientation.PreservesAt.comp ho (h2 _ p hh).2
            (hd.mdifferentiableAt (by simp))
            (hdc.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm⟩
      · have hev : χ' (Sum.inr (Sum.inl l)) =ᶠ[𝓝 p] R l := by
          filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst)
            continuous_const).mem_nhds a, (isOpen_lt continuous_snd.norm
            continuous_const).mem_nhds (show ‖p.2‖ < 1 by linarith)] with x ha' hb'
          exact hlow l x ha' hb'
        obtain ⟨hd, ho⟩ := hR l p a (by linarith)
        exact ⟨hd.congr_of_eventuallyEq hev, ho.congr_of_eventuallyEq hev.symm⟩
    have hνL : ∀ v, ∀ p ∈ nodeDomain, χ' (Sum.inr (Sum.inr v)) p ∉ L := fun v p hp =>
      hιL _ (hhigh (Sum.inr (Sum.inr v)) p hp).2
    refine ⟨fun c p hp => (hAt c p hp).1.contMDiffWithinAt,
      fun c p hp => ⟨BoundarylessManifold.isInteriorPoint, (hAt c p hp).2⟩, fun i => i.elim0,
      fun l => rfl, fun v => ?_, fun x => ?_, fun c c' p p' hp hp' => ⟨fun e => ?_, ?_⟩,
      fun i => i.elim0, hνL, fun l => ⟨Finset.univ.image z, fun ζ hζ => ?_, fun p hp => ?_⟩⟩
    · show ι '' G.node v = _
      rw [h5 v, image_image]
      rfl
    · show ι '' G.edge (ends (π x)).1 = _
      rw [h6 (π x), image_image, hπc, hπs, image_image, image_image]
      refine image_congr fun z hz => ((hhigh (endConstituent x) _ ?_).1).symm
      rw [← hπc, ← hπs]
      exact slotRot_mem_chartDomain_of_mem_stdOverlap _ (mem_stdOverlap_of_mem_stdBand hz)
    · rcases hcases c p hp with hh | ⟨l, rfl, a, b, ec⟩ <;>
        rcases hcases c' p' hp' with hh' | ⟨l', rfl, a', b', ec'⟩
      · rw [(hhigh c p hh).1, (hhigh c' p' hh').1] at e
        rcases (h7 _ _ _ _ hh hh').1 (hιi (hhigh c p hh).2 (hhigh c' p' hh').2 e) with
          ⟨ec, ep⟩ | ⟨x, y, hne, hxy, hx, hy, z, hz, e1, e2⟩
        · exact Or.inl ⟨σ.injective ec, ep⟩
        · have hs : ∀ x, endSlot x = endSlot (π.symm x) := fun x => by
            rw [← hπs, π.apply_symm_apply]
          have hk : ∀ x, σ (endConstituent (π.symm x)) = endConstituent x := fun x => by
            rw [← hπc, π.apply_symm_apply]
          refine Or.inr ⟨π.symm x, π.symm y, π.symm.injective.ne hne,
            by simpa [ends'] using hxy, σ.injective ((hk x).trans hx),
            σ.injective ((hk y).trans hy), z, hz, hs x ▸ e1, ?_⟩
          simpa [ends', ← hs] using e2
      · rw [(hhigh c p hh).1, ec'] at e
        linarith [((hιR _ (hhigh c p hh).2 l' p' a' (by linarith)).1 e).1]
      · rw [ec, (hhigh c' p' hh').1] at e
        linarith [((hιR _ (hhigh c' p' hh').2 l p a (by linarith)).1 e.symm).1]
      · rw [ec, ec'] at e
        obtain ⟨e1, e2⟩ := hRi _ _ _ _ a (by linarith) a' (by linarith) e
        exact Or.inl ⟨by rw [e1], e2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨x, y, hne, hxy, hx, hy, z, hz, rfl, rfl⟩)
      · rfl
      · subst hx hy
        have k : ∀ x z, z ∈ stdOverlap →
            slotRot (endSlot x) z ∈ chartDomain (σ (endConstituent x)) := fun x z hz => by
          rw [← hπc, ← hπs]
          exact slotRot_mem_chartDomain_of_mem_stdOverlap _ hz
        have k' := stdOverlap_stdFlip_mem (twist (ends' x).1) hz
        rw [(hhigh _ _ (k x z hz)).1, (hhigh _ _ (k y _ k')).1]
        refine congrArg ι ((h7 _ _ _ _ (k x z hz) (k y _ k')).2 (Or.inr ⟨π x, π y,
          π.injective.ne hne, hxy, hπc x, hπc y, z, hz, ?_, ?_⟩))
        · rw [hπs]
        · rw [hπs]
          rfl
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hζ
      linarith [hz' k]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rcases hcases (Sum.inr (Sum.inl l)) p hp with hh | ⟨l', hl', a, b, ec⟩
      · refine iff_of_false (fun h => ?_) fun ⟨k, hk⟩ => ?_
        · rw [(hhigh _ p hh).1] at h
          exact hιL _ (hhigh _ p hh).2 h
        · have h' : (2 : ℝ) / 5 < ‖p.2‖ := hh.2
          rw [← hk] at h'
          linarith [hz' k]
      · rw [ec]
        refine ⟨fun ⟨m, p'', a', ⟨k, b'⟩, e⟩ => ⟨k, ?_⟩, fun h => ⟨l', p, a, h, rfl⟩⟩
        rw [← (hRi _ _ _ _ a' (by rw [← b']; linarith [hz' k]) a (by linarith) e).2, b']
  -- the clasper
  let T : GraphClasper oW L :=
    { numLeaves := 0
      numDiskLeaves := G.numLeaves
      numNodes := G.numNodes
      numEdges := G.numEdges
      leaf := fun i => i.elim0
      diskLeaf := fun l => χ' (Sum.inr (Sum.inl l)) '' stdDisc
      node := fun v => ι '' G.node v
      edge := fun i => ι '' G.edge i
      exists_atlas' := ⟨ends', twist, χ', hat⟩ }
  have hconn : (incidenceGraph ends').Connected := by
    refine (SimpleGraph.Iso.connected_iff (G := incidenceGraph ends') (H := incidenceGraph ends)
      ⟨σ, fun {c c'} => ?_⟩).2 (hχ.connected_incidenceGraph hc)
    refine ⟨fun ⟨hne, x, y, hx, hy, hxy⟩ => ⟨fun h => hne (h ▸ rfl), π.symm x, π.symm y,
      σ.injective ?_, σ.injective ?_, by simpa [ends'] using hxy⟩,
      fun ⟨hne, x, y, hx, hy, hxy⟩ =>
        ⟨σ.injective.ne hne, π x, π y, hx ▸ hπc x, hy ▸ hπc y, hxy⟩⟩
    · rw [← hπc, π.apply_symm_apply]
      exact hx
    · rw [← hπc, π.apply_symm_apply]
      exact hy
  have htree : T.IsTree := GraphClasper.isTree_of_incidence (G := T) hat hconn (by
    show G.numEdges + 1 = 0 + G.numLeaves + G.numNodes
    omega)
  have hstrict : T.IsStrict := by
    refine ⟨fun x hx => ⟨⟨0, by show 0 < G.numLeaves; omega⟩, ?_⟩, rfl⟩
    rw [htree.1.isPreconnected.connectedComponentIn hx]
    exact fun y hy => Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨_, hy⟩)))
  let κ' : Fin T.numEdges × Bool → ℝ × ℂ → W := fun i p =>
    χ' (endConstituent (ends'.symm i)) (slotRot (endSlot (ends'.symm i)) (stdTube p))
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, oW, L, T, _, κ',
    Equiv.refl _, Oax, q, htree, hstrict, rfl, ⟨ends', twist, χ', hat, rfl, fun x t w _ => ?_⟩,
    fun a => ?_, fun a b hab => ?_, ?_, fun s x hx => ?_, fun s x hx y hy e => ?_,
    fun i t w hw => ?_⟩
  · simp only [κ', Equiv.symm_apply_apply]
  · have hV : IsOpen (near a.2) := by
      simp only [near, ofPred_and, ofPred_forall]
      exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isOpen_lt continuous_snd.norm continuous_const).inter (isOpen_iInter_of_finite fun k =>
          isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_snd.sub continuous_const).norm
            (continuous_snd.sub continuous_const).norm))
    refine isOpen_image_of_injOn_of_finrank_eq_three (𝓡 3) (by simp) hV
      (fun p hp => (hR a.1 p hp.1 hp.2.1).1.continuousAt.continuousWithinAt)
      fun p hp p' hp' e => (hRi _ _ _ _ hp.1 hp.2.1 hp'.1 hp'.2.1 e).2
  · refine disjoint_left.2 fun x ⟨p, hp, e⟩ ⟨p', hp', e'⟩ => hab ?_
    obtain ⟨e1, rfl⟩ := hRi _ _ _ _ hp.1 hp.2.1 hp'.1 hp'.2.1 (e.trans e'.symm)
    refine Prod.ext e1 (by_contra fun hne => ?_)
    linarith [hp.2.2 b.2 (Ne.symm hne), hp'.2.2 a.2 hne]
  · rintro x ⟨l, p, a, ⟨k, hk⟩, rfl⟩
    exact mem_iUnion.2 ⟨(l, k), (hmemO a hk.symm _).2 rfl⟩
  · by_cases hg : ∃ l p, |p.1| < 1 ∧ ‖p.2‖ < 1 ∧ R l p = x
    · obtain ⟨l, p, a, b, rfl⟩ := hg
      have hp : p.2 ≠ z (s l) := fun h =>
        hx l ⟨l, p, a, ⟨_, h.symm⟩, rfl⟩ ((hmemO a h _).2 rfl)
      obtain ⟨hs, k1, k2, k3⟩ := hsq (s l) p a hp b
      obtain ⟨hd, ho⟩ := hR l p a b
      have hev : ∀ᶠ v in 𝓝 p, q s (R l v) = (χ (Sum.inl l) ∘ sq (s l)) v := by
        filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst)
          continuous_const).mem_nhds a, (isOpen_lt continuous_snd.norm
          continuous_const).mem_nhds b] with v az bz
        exact hqR s l v az bz
      have hdc := (h1 (Sum.inl l)).contMDiffAt
        ((isOpen_chartDomain _).mem_nhds (hmem l _ k1 k2 k3))
      have hq := Manifold.contMDiffAt_of_comp_eventuallyEq_of_corners (φ := q s) (by simp) hd
        (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt ho) (hdc.comp p hs.contMDiffAt) hev
      exact ⟨hq, Manifold.Orientation.PreservesAt.of_comp_right ho
        ((Manifold.Orientation.PreservesAt.comp (h2 _ _ (hmem l _ k1 k2 k3)).2 hs.preservesAt
          (hdc.mdifferentiableAt (by simp))
          (hs.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq
            (hev.mono fun z e => e.symm))
        (hq.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩
    · obtain ⟨a, haU, rfl⟩ : ∃ a ∈ U, ι a = x := (hcov x).resolve_right
        fun ⟨l, p, a, b, e⟩ => hg ⟨l, p, a, by linarith, e⟩
      obtain ⟨O, hO, hOb⟩ := hnear a haU fun l p a' b' c' e =>
        hg ⟨l, p, a', c', ((hιR a haU l p a' c').2 ⟨b', e⟩).symm⟩
      obtain ⟨hd, ho⟩ := hι a haU
      have hev : ∀ᶠ v in 𝓝 a, q s (ι v) = id v := eventually_of_mem hO fun v hv =>
        hqι s v (hOb v hv).1 fun l p a' b' c' e => by linarith [(hOb v hv).2 l p a' b' c' e]
      have hq := Manifold.contMDiffAt_of_comp_eventuallyEq_of_corners (φ := q s) (by simp) hd
        (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt ho) contMDiffAt_id hev
      exact ⟨hq, Manifold.Orientation.PreservesAt.of_comp_right ho
        ((Manifold.Orientation.preservesAt_id o a).congr_of_eventuallyEq
          (hev.mono fun z e => e.symm))
        (hq.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩
  · -- injectivity
    have hsplit : ∀ x ∈ {x | ∀ l, x ∈ L → x ∉ Oax (l, s l)},
        (∃ l p, |p.1| < 1 ∧ ‖p.2‖ < 1 ∧ p.2 ≠ z (s l) ∧ R l p = x) ∨
        ∃ a ∈ U, ι a = x ∧ q s x = a ∧
          ∀ l p, |p.1| < 1 → 2 / 5 < ‖p.2‖ → ‖p.2‖ < 1 → χ (Sum.inl l) p ≠ a := by
      intro x hx
      by_cases hg : ∃ l p, |p.1| < 1 ∧ ‖p.2‖ < 1 ∧ R l p = x
      · obtain ⟨l, p, a, b, rfl⟩ := hg
        exact Or.inl ⟨l, p, a, b,
          fun h => hx l ⟨l, p, a, ⟨_, h.symm⟩, rfl⟩ ((hmemO a h _).2 rfl), rfl⟩
      · obtain ⟨a, haU, rfl⟩ : ∃ a ∈ U, ι a = x := (hcov x).resolve_right
          fun ⟨l, p, a, b, e⟩ => hg ⟨l, p, a, by linarith, e⟩
        have hna : ∀ l p, |p.1| < 1 → 2 / 5 < ‖p.2‖ → ‖p.2‖ < 1 → χ (Sum.inl l) p ≠ a :=
          fun l p a' b' c' e => hg ⟨l, p, a', c', ((hιR a haU l p a' c').2 ⟨b', e⟩).symm⟩
        exact Or.inr ⟨a, haU, rfl, hqι s a haU fun l p a' b' c' e => absurd e (hna l p a' b' c'),
          hna⟩
    rcases hsplit x hx with ⟨l, p, a, b, hp, rfl⟩ | ⟨u, hu, rfl, hqu, hnu⟩ <;>
      rcases hsplit y hy with ⟨l', p', a', b', hp', rfl⟩ | ⟨v, hv, rfl, hqv, hnv⟩
    · rw [hqR s l p a b, hqR s l' p' a' b'] at e
      obtain ⟨-, k1, k2, k3⟩ := hsq (s l) p a hp b
      obtain ⟨-, k1', k2', k3'⟩ := hsq (s l') p' a' hp' b'
      obtain ⟨e1, e2⟩ := hkey (hmem l _ k1 k2 k3) k1' k2' k3' e
      obtain rfl := Sum.inl_injective e1
      simp only [sq, Prod.mk.injEq] at e2
      rw [Prod.ext e2.1 ((hr' (s l)).2.1 hp hp' e2.2)]
    · rw [hqR s l p a b, hqv] at e
      obtain ⟨-, k1, k2, k3⟩ := hsq (s l) p a hp b
      exact absurd e (hnv l _ k1 k2 k3)
    · rw [hqR s l' p' a' b', hqu] at e
      obtain ⟨-, k1, k2, k3⟩ := hsq (s l') p' a' hp' b'
      exact absurd e.symm (hnu l' _ k1 k2 k3)
    · rw [show u = v from hqu.symm.trans (e.trans hqv)]
  · obtain ⟨x, rfl⟩ := ends'.surjective i
    show χ' _ _ ∉ L ∧ ∀ s, q s (χ' _ _) = κ (ends (π x)) (t, w)
    simp only [Equiv.refl_apply, Equiv.symm_apply_apply]
    rw [hκ (π x) t w hw, hπc, hπs]
    have hp : slotRot (endSlot x) (stdTube (t, w)) ∈ chartDomain (σ (endConstituent x)) := by
      rw [← hπc, ← hπs]
      exact slotRot_stdTube_mem_chartDomain_of_norm_le_two _ t (by show ‖w‖ ≤ 2; linarith)
    obtain ⟨e1, e2⟩ := hhigh _ _ hp
    rw [e1]
    refine ⟨hιL _ e2, fun s => hqι s _ e2 fun l p a b c e => ?_⟩
    obtain ⟨k1, k2⟩ := hkey hp a b c e.symm
    have hslot : endSlot x = 0 := by
      rcases x with i' | l' | ⟨v, k⟩
      · exact i'.elim0
      · rfl
      · exact absurd k1 Sum.inr_ne_inl
    rw [← k2, hslot, slotRot_zero]
    have hre := (Complex.abs_re_le_norm w).trans hw
    have hn := norm_stdTube_snd_sub_one t (w := w) (by linarith [(abs_le.1 hre).1])
    have := norm_sub_le (stdTube (t, w)).2 1
    rw [hn, norm_one] at this
    linarith [(abs_le.1 hre).1]

end FiniteTypeFoundations.Slots

end
