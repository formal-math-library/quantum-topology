/-
A disc with a null return replaced by the two band sums.
-/
import Canon.Bridge.Proofs.Waldhausen.PairLoop
import Canon.Bridge.Proofs.Waldhausen.PushNull
import Canon.Bridge.Proofs.Waldhausen.Reaches
import Canon.Bridge.Proofs.Waldhausen.ReturnCircle
import Canon.Bridge.Proofs.Waldhausen.RimStrip
import Canon.Bridge.Proofs.Waldhausen.Transverse
import Canon.Bridge.Proofs.Waldhausen.BandSum

/-!
# Replacing a disc along a null return

When a band of the surgered surface returns to a rim and the return closed up in the rim is null
in that surface with the discs, a level move fixed on the discs carries the return off the slabs
of the other side.  The two band sums of the rim along it then are rims of new discs, and the old
disc can be left out.  The system is reached, and the bands cross its rims fewer times.

## Main results

* `WaldhausenSphere.exists_replace`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {f₀ h h₂ g₂ k : N → ℝ} {D₂ : DiscSystem h₂}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Periodic maps homotopic in a set are so in a larger one. -/
theorem PeriodicHomotopic.mono {S A : Set N} {F G : ℝ → N} (hFG : PeriodicHomotopic S F G)
    (hSA : S ⊆ A) : PeriodicHomotopic A F G :=
  let ⟨H, hH, hper, hS, h0, h1⟩ := hFG
  ⟨H, hH, hper, fun p => hSA (hS p), h0, h1⟩

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A rim that returns null is replaced by its two band sums along the return, after a level move
fixed on the rims.  The new system is reached and the bands cross its rims fewer times. -/
theorem exists_replace (o : Manifold.Orientation (𝓡 3) N) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hneg : ∀ x, h₂ x = -h x)
    (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀)
    (hfreg : ∀ x, f₀ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ x ≠ 0)
    (hpos : ∀ x, 0 ≤ f₀ x → 0 < h x) {D : DiscSystem h} (hD : D.slabs ⊆ {x | f₀ x < 0})
    (hDE : Disjoint D.rims D₂.slabs) {n : ℕ} (B : Fin n → Band k)
    (hB : Pairwise (Disjoint on fun i => (B i).core)) (ht : ∀ i, D.IsTransverse (B i)) (i : Fin n)
    (R : D.Return (B i))
    (hnull : ∀ β, ContinuousOn β (Icc 0 1) → MapsTo β (Icc 0 1) (D.rim R.index) →
      β 0 = R.path 1 → β 1 = R.path 0 → IsNullPair ({x | k x = 0} ∪ D.discs) R.path β) :
    ∃ D' Φ, ∃ hR : Reaches f₀ D₂ k D D' Φ,
      (∀ i', D'.IsTransverse ((B i').move hR.isLevelMove)) ∧
      (∑ i', (((B i').move hR.isLevelMove).core ∩ D'.rims).ncard) <
        (∑ i', ((B i').core ∩ D.rims).ncard) ∧
      (∀ j, j ≠ R.index → ∃ j', D'.rim j' = D.rim j) ∧ ∀ x ∈ D.rims, Φ x = x := by
  classical
  have hk' : k = fun x => -g₂ x := funext hk
  have hkc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := hk' ▸ hg₂.contMDiff.neg
  have hkreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0 := fun x hx hd => by
    rw [hk'] at hd
    exact hg₂.regular x (neg_eq_zero.1 ((hk x).symm.trans hx))
      (neg_eq_zero.1 ((mfderiv_neg (f := g₂) (x := x)).symm.trans hd))
  have hs := signsAgree_of_isCut hneg hg₂ hk
  have hkh := eventually_signs_of_disjoint hneg hg₂ hk hDE
  have hkh₀ : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0 := fun x hx =>
    (hkh x hx).mono fun _ hy => hy.2
  set idx := R.index
  set S : Set N := {x | k x = 0}
  -- the discs but the one of the return, and the slabs of the other side
  set others : Set N := ⋃ j ∈ {j | j ≠ idx}, D.disc j
  have hothers : IsClosed others := (toFinite _).isClosed_biUnion fun j _ =>
    ((isCompact_closedBall 0 1).image_of_continuousOn ((D.chart j).continuousOn.comp
      (by fun_prop) fun z hz => D.disc_subset_source (mem_closedBall_zero_iff.1 hz))).isClosed
  set O : Set N := (D₂.slabs ∪ others)ᶜ
  have hO : IsOpen O :=
    ((isClosed_iUnion_of_finite D₂.isClosed_slab).union hothers).isOpen_compl
  have hdd : Pairwise (Disjoint on D.disc) := fun a b hab =>
    (D.pairwise_disjoint hab).mono (D.disc_subset_slab a) (D.disc_subset_slab b)
  have hrimO : D.rim idx ⊆ O := fun x hx hx' => by
    rcases hx' with hx' | hx'
    · exact disjoint_left.1 hDE (mem_iUnion.2 ⟨idx, hx⟩) hx'
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
      exact disjoint_left.1 (hdd hj) hxj (D.rim_subset_disc idx hx)
  have hSO : ∀ {x}, k x = 0 → x ∈ O → h x = 0 := fun hx hxO =>
    (hs.eq_zero_iff _ fun hxs => hxO (Or.inl hxs)).1 hx
  -- the strip of the rim and its closing arcs
  obtain ⟨r, hr, hrimg⟩ := D.exists_rimStrip hkh idx hO hrimO
  have hrcore := hr.core_eq
  have hrc : Continuous fun y => r.strip (0, y) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact ContinuousAt.comp (f := fun y : ℝ => ((0 : ℝ), y))
      (r.contMDiffAt_strip (p := (0, y)) (by simpa using Real.log_pos one_lt_two)).continuousAt
      (by fun_prop)
  have hrrim : ∀ y, r.strip (0, y) ∈ D.rim idx := fun y =>
    hrcore ▸ r.range_strip_zero ▸ mem_range_self y
  have hrexists : ∀ {x}, x ∈ D.rim idx → ∃ y, r.strip (0, y) = x := fun hx => by
    rwa [← hrcore, ← r.range_strip_zero] at hx
  have hp1 : R.path 1 = (B i).curve R.last := by simp [DiscSystem.Return.path]
  have hp0 : R.path 0 = (B i).curve R.first := by simp [DiscSystem.Return.path]
  -- the circle of the return, pushed off the other slabs
  obtain ⟨u, L, huc, hui, hum, hL, hLW, hLrim, hLD, hRuL, huL, hiff⟩ := R.exists_circle hkh hO hrimO
  obtain ⟨F, hF, hFA, hFu⟩ : ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) (S ∪ D.discs) ∧ EqOn F u (sphere 0 1) := by
    obtain ⟨ya, hya⟩ := hrexists (hp1.symm ▸ R.last_mem : R.path 1 ∈ D.rim idx)
    obtain ⟨yb, hyb⟩ := hrexists (hp0.symm ▸ R.first_mem : R.path 0 ∈ D.rim idx)
    have hβ : Continuous fun s : ℝ => r.strip (0, ya + s * (yb - ya)) := hrc.comp (by fun_prop)
    refine (hiff (S ∪ D.discs) id continuousOn_id ?_ _ hβ.continuousOn (fun s _ => hrrim _)
      (by simp [hya]) (by simp [hyb])).1
      (hnull _ hβ.continuousOn (fun s _ => hrrim _) (by simp [hya]) (by simp [hyb]))
    rintro x ((⟨z, hz, rfl⟩ | hx) | hx)
    exacts [Or.inl (hum hz).1, Or.inl (hLW hx).2, Or.inr (mem_iUnion.2 ⟨idx, hx⟩)]
  obtain ⟨Φ, hΦ, hΦoff, G, hG, hGA, hGu⟩ := exists_levelMove_null hh.continuous hneg hg₂ hk D hDE
    (fun z hz => (hum hz).1) (disjoint_left.2 fun _ ⟨_, hz, hzx⟩ hx => (hum hz).2 (hzx ▸ hx))
    hui hF hFA hFu hL (fun x hx => (hLW hx).2)
    (disjoint_left.2 fun x hx hxs => (hLW hx).1 (Or.inl hxs)) huL
  have hfixd : ∀ x ∈ D.discs, Φ x = x := fun x hx => hΦ.eq_self (not_not.2 hx)
  have hrd : D.rims ⊆ D.discs := iUnion_mono D.rim_subset_disc
  have hfix : ∀ x ∈ D.rims, Φ x = x := fun x hx => hfixd x (hrd hx)
  have hΦk : ∀ x, k x = 0 → k (Φ x) = 0 := fun x hx => (hΦ.apply_eq x).trans hx
  -- the pair of the moved return is null in both surfaces with discs
  have hpair : ∀ A : Set N,
      (A = {x | h x = 0} ∪ D.discs ∨ A = S ∪ D.discs) → ∀ ya yb : ℝ,
      r.strip (0, ya) = R.path 1 → r.strip (0, yb) = R.path 0 →
      IsNullPair A (Φ ∘ R.path) fun s => r.strip (0, ya + s * (yb - ya)) :=
    fun A hA ya yb ha hb => by
    have hβ : Continuous fun s : ℝ => r.strip (0, ya + s * (yb - ya)) := hrc.comp (by fun_prop)
    have hfill : ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧
        MapsTo F' (closedBall 0 1) A ∧ EqOn F' (Φ ∘ u) (sphere 0 1) := by
      rcases hA with rfl | rfl
      · exact ⟨G, hG, hGA, fun z hz => hGu z hz⟩
      · obtain ⟨H, hH, h0, h1, hHk, -⟩ := id hΦ
        have hc : ContinuousOn (fun p : ℝ × ℂ => H (p.1, u p.2)) (Icc (0 : ℝ) 1 ×ˢ sphere 0 1) :=
          hH.comp_continuousOn (continuous_fst.continuousOn.prodMk
            (huc.comp continuousOn_snd fun _ hp => hp.2))
        exact Manifold3.Sweep.SpansIn.of_homotopy ⟨F, hF, hFA, hFu⟩ hc
          (fun p hp => Or.inl ((hHk _ _).trans (hum hp.2).1)) (fun z _ => h0 _) fun z _ => h1 _
    refine ((hiff A Φ Φ.continuous.continuousOn ?_ _ hβ.continuousOn (fun s _ => hrrim _)
      (by simp [ha]) (by simp [hb])).2 hfill).congr (fun _ _ => rfl)
      fun s _ => hfix _ (mem_iUnion.2 ⟨idx, hrrim _⟩)
    intro x hx
    rcases hx with hx | hx
    · have hx0 : k x = 0 := by
        rcases hx with ⟨z, hz, rfl⟩ | hx
        exacts [(hum hz).1, (hLW hx).2]
      have hsl : Φ x ∉ D₂.slabs := disjoint_left.1 hΦoff (mem_image_of_mem Φ hx)
      rcases hA with rfl | rfl
      · exact Or.inl ((hs.eq_zero_iff _ hsl).1 (hΦk x hx0))
      · exact Or.inl (hΦk x hx0)
    · have hxd : x ∈ D.discs := mem_iUnion.2 ⟨idx, hx⟩
      rcases hA with rfl | rfl <;>
      · rw [hfixd x hxd]
        exact Or.inr hxd
  -- the moved bands and return
  obtain ⟨R', hidx, hfirst, hlast⟩ := R.exists_map hkh Φ hΦk hfix
  have hr' : D.IsRimStrip R'.index r := by rw [hidx]; exact hr
  set C : Fin n → Band k := fun i' => (B i').map Φ hΦk
  have hC : ∀ i', D.IsTransverse (C i') ∧ (C i').core ∩ D.rims = (B i').core ∩ D.rims := fun i' =>
    ⟨(ht i').map_of_fixed hkh₀ Φ hΦk hfix, D.core_map_inter_rims _ Φ hΦk hfix⟩
  have hCd : ∀ i' : {i' // i' ≠ i}, Disjoint (C i').core (C i).core := fun i' => by
    rw [show (C i').core = Φ '' (B i').core from (image_image Φ (B i').toFun _).symm,
      show (C i).core = Φ '' (B i).core from (image_image Φ (B i).toFun _).symm]
    exact disjoint_image_of_injective Φ.injective (hB i'.2)
  set v₀ : ℝ := R.first / (2 * π)
  set v₁ : ℝ := R.last / (2 * π)
  have hπ : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hgv : ∀ v, (C i).strip (0, v) = Φ ((B i).curve (2 * π * v)) := fun v =>
    ((C i).strip_zero_eq_curve v).trans rfl
  have hgend : ∀ t, (B i).curve t ∈ D.rim idx →
      (C i).strip (0, t / (2 * π)) = (B i).curve t := fun t ht' => by
    rw [hgv, mul_div_cancel₀ _ hπ.ne', hfix _ (mem_iUnion.2 ⟨idx, ht'⟩)]
  have harc : ∀ v ∈ Icc v₀ v₁, 2 * π * v ∈ Icc R.first R.last := fun v hv =>
    ⟨(div_le_iff₀' hπ).1 hv.1, (le_div_iff₀' hπ).1 hv.2⟩
  have hgpath : ∀ s : ℝ, (C i).strip (0, v₀ + s * (v₁ - v₀)) = Φ (R.path s) := fun s => by
    rw [hgv, DiscSystem.Return.path]
    congr 2
    simp only [v₀, v₁]
    field_simp
  obtain ⟨l₁, l₂, hl⟩ := Band.exists_bandSum o hkc hkreg (a := r) (g := C i)
    ((hC i).1.band hkh₀ hrcore) (v₀ := v₀) (v₁ := v₁)
    (div_lt_div_of_pos_right R.first_lt_last hπ)
    (by rw [div_lt_iff₀ hπ, add_mul, div_mul_cancel₀ _ hπ.ne', one_mul]; exact R.last_lt)
    (by rw [hgend _ R.first_mem, hrcore]; exact R.first_mem)
    (by rw [hgend _ R.last_mem, hrcore]; exact R.last_mem)
    (fun v hv hm => by
      rw [hrcore, (C i).strip_zero_eq_curve] at hm
      refine R'.notMem_rims (2 * π * v) ?_ (mem_iUnion.2 ⟨idx, hm⟩)
      rw [hfirst, hlast]
      exact ⟨(div_lt_iff₀' hπ).1 hv.1, (lt_div_iff₀' hπ).1 hv.2⟩)
    (by simpa only [hfirst, hlast] using R'.side_rimStrip hr')
    (K := fun i' : {i' // i' ≠ i} => C i') (fun i' => (hC i').1.band hkh₀ hrcore) hCd hO
    (hrcore ▸ hrimO) (by
      rintro _ ⟨v, hv, rfl⟩ hmem
      show False
      simp only [hgv] at hmem
      obtain ⟨s, hs', hse⟩ : ∃ s ∈ Icc (0 : ℝ) 1, R.path s = (B i).curve (2 * π * v) := by
        obtain ⟨h1, h2⟩ := harc v hv
        refine ⟨(2 * π * v - R.first) / (R.last - R.first), ⟨div_nonneg (by linarith)
          (sub_nonneg.2 R.first_lt_last.le), (div_le_one (sub_pos.2 R.first_lt_last)).2
            (by linarith)⟩, ?_⟩
        rw [DiscSystem.Return.path, div_mul_cancel₀ _ (sub_ne_zero.2 R.first_lt_last.ne')]
        simp
      rcases hmem with hmem | hmem
      · exact disjoint_left.1 hΦoff
          (mem_image_of_mem Φ (hRuL ⟨s, hs', hse⟩ : (B i).curve (2 * π * v) ∈ _)) hmem
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hmem
        have hxd : Φ ((B i).curve (2 * π * v)) ∈ D.discs := mem_iUnion.2 ⟨j, hxj⟩
        have hp : (B i).curve (2 * π * v) ∈ D.disc j := by
          have e : Φ ((B i).curve (2 * π * v)) = (B i).curve (2 * π * v) :=
            Φ.injective (hfixd _ hxd)
          rwa [e] at hxj
        have hpr : (B i).curve (2 * π * v) ∈ D.rims :=
          (D.mem_rims_or_pos (mem_iUnion.2 ⟨j, hp⟩)).resolve_right fun h0 =>
            (hs.pos_of_pos _ h0).ne' ((B i).curve_eq_zero _)
        have hidxmem : (B i).curve (2 * π * v) ∈ D.rim idx := by
          rcases (harc v hv).1.lt_or_eq with h1 | h1
          · rcases (harc v hv).2.lt_or_eq with h2 | h2
            · exact absurd hpr (R.notMem_rims _ ⟨h1, h2⟩)
            · exact h2 ▸ R.last_mem
          · exact h1 ▸ R.first_mem
        exact disjoint_left.1 (hdd hj) hp (D.rim_subset_disc idx hidxmem))
  -- both sums are null
  obtain ⟨y₀, y₁, -, -, hy₀, hy₁, hh₁, hh₂⟩ := hl.homotopic
  have hy₀' : r.strip (0, y₀) = R.path 0 := hy₀.trans ((hgend _ R.first_mem).trans hp0.symm)
  have hy₁' : r.strip (0, y₁) = R.path 1 := hy₁.trans ((hgend _ R.last_mem).trans hp1.symm)
  have hnullA : ∀ A : Set N, (A = {x | h x = 0} ∪ D.discs ∨ A = S ∪ D.discs) →
      l₁.IsNullIn A ∧ l₂.IsNullIn A := fun A hA => by
    have hsub : S ∩ O ⊆ A := fun x hx => by
      rcases hA with rfl | rfl
      exacts [Or.inl (hSO hx.1 hx.2), Or.inl hx.1]
    constructor
    · refine l₁.isNullIn_of_periodicHomotopic (β := fun s => r.strip (0, y₀ + s * (y₁ - y₀)))
        (γ := fun s => (C i).strip (0, v₁ + s * (v₀ - v₁))) ?_ (hh₁.mono hsub)
      refine ((hpair A hA y₁ y₀ hy₁' hy₀').reverse).congr (fun s _ => ?_) fun s _ => ?_
      · show Φ (R.path (1 - s)) = _
        rw [← hgpath]
        congr 2
        ring
      · show r.strip (0, _) = r.strip (0, _)
        congr 2
        ring
    · refine l₂.isNullIn_of_periodicHomotopic (β := fun s => r.strip (0, y₁ + s * (y₀ + 1 - y₁)))
        (γ := fun s => (C i).strip (0, v₀ + s * (v₁ - v₀))) ?_ (hh₂.mono hsub)
      exact (hpair A hA y₁ (y₀ + 1) hy₁'
        (by simpa using (r.strip_add_int 0 y₀ 1).trans hy₀')).congr
        (fun s _ => (hgpath s).symm) fun s _ => rfl
  -- their cores keep off the old rims and the other slabs
  have hoff : ∀ l : Band k, l.core ⊆ O → Disjoint l.core r.core →
      Disjoint l.core D.rims ∧ Disjoint l.core D₂.slabs := fun l hlO hlr => by
    refine ⟨disjoint_left.2 fun x hx hxr => ?_, disjoint_left.2 fun x hx hxs => hlO hx (Or.inl hxs)⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxr
    by_cases hji : j = idx
    · exact disjoint_left.1 hlr hx (hrcore.symm ▸ hji ▸ hj)
    · exact hlO hx (Or.inr (mem_iUnion₂.2 ⟨j, hji, D.rim_subset_disc j hj⟩))
  obtain ⟨hl₁D, hl₁E⟩ := hoff l₁ hl.core_subset.1 hl.disjoint_core.1
  obtain ⟨hl₂D, hl₂E⟩ := hoff l₂ hl.core_subset.2 hl.disjoint_core.2
  -- two discs more
  obtain ⟨F₁, hF₁, hF₁A, hF₁l⟩ := (hnullA _ (Or.inl rfl)).1
  obtain ⟨E₁, hRE₁, hE₁rims, hE₁discs, hE₁⟩ := exists_cons_null hh hneg hg₂ hk hreg hf hfreg hpos
    hD hDE l₁ hl₁D hl₁E hF₁ hF₁A hF₁l (hnullA _ (Or.inr rfl)).1
  obtain ⟨F₂, hF₂, hF₂A, hF₂l⟩ := (hnullA _ (Or.inl rfl)).2
  obtain ⟨E, hRE, hErims, hEdiscs, hE⟩ := exists_cons_null hh hneg hg₂ hk hreg hf hfreg hpos
    hRE₁.slabs_subset hRE₁.rims_disjoint l₂
    (hE₁rims ▸ disjoint_union_right.2 ⟨hl₂D, hl.disjoint.symm⟩) hl₂E hF₂
    (hF₂A.mono_right (union_subset_union_right _ hE₁discs)) hF₂l
    ((hnullA _ (Or.inr rfl)).2.mono (union_subset_union_right _ hE₁discs))
  have hcls : ∀ j, E.rim j = l₁.core ∨ E.rim j = l₂.core ∨ ∃ j', E.rim j = D.rim j' := fun j => by
    rcases hE j with hj | ⟨j₁, hj⟩
    · exact Or.inr (Or.inl hj)
    · rcases hE₁ j₁ with hj₁ | ⟨j', hj₁⟩
      exacts [Or.inl (hj.trans hj₁), Or.inr (Or.inr ⟨j', hj.trans hj₁⟩)]
  have hne : ∀ {E : DiscSystem h} (j : Fin E.card), (E.rim j).Nonempty := fun j =>
    ⟨_, mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 norm_one)⟩
  have hErd : Pairwise (Disjoint on E.rim) := fun a b hab => (E.pairwise_disjoint hab).mono
    ((E.rim_subset_disc a).trans (E.disc_subset_slab a))
    ((E.rim_subset_disc b).trans (E.disc_subset_slab b))
  have hEr : E.rims = D.rims ∪ l₁.core ∪ l₂.core := by rw [hErims, hE₁rims]
  have hrimj : ∀ j, ∃ j', E.rim j' = D.rim j := fun j => by
    obtain ⟨x, hx⟩ := hne j
    have hxE : x ∈ E.rims := hEr.symm ▸ Or.inl (Or.inl (mem_iUnion.2 ⟨j, hx⟩))
    obtain ⟨j', hj'⟩ := mem_iUnion.1 hxE
    refine ⟨j', ?_⟩
    rcases hcls j' with e | e | ⟨j'', e⟩
    · exact absurd (e ▸ hj') (disjoint_right.1 hl₁D (mem_iUnion.2 ⟨j, hx⟩))
    · exact absurd (e ▸ hj') (disjoint_right.1 hl₂D (mem_iUnion.2 ⟨j, hx⟩))
    · obtain rfl : j'' = j := by_contra fun hne' => disjoint_left.1 (hdd hne')
        (D.rim_subset_disc _ (e ▸ hj')) (D.rim_subset_disc _ hx)
      exact e
  obtain ⟨i₀, hi₀⟩ := hrimj idx
  have hl_of : ∀ {l l' : Band k}, Disjoint l.core D.rims → Disjoint l.core l'.core →
      (∀ j, E.rim j = l.core ∨ E.rim j = l'.core ∨ ∃ j', E.rim j = D.rim j') →
      l.core ⊆ E.rims → ∃ j, j ≠ i₀ ∧ E.rim j = l.core := fun {l l'} hlD hll hc hsub => by
    obtain ⟨z, hz⟩ : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub (mem_image_of_mem l.toFun hz))
    have hxl : l.toFun z ∈ l.core := mem_image_of_mem _ hz
    refine ⟨j, fun e => ?_, ?_⟩
    · rw [e, hi₀] at hj
      exact disjoint_left.1 hlD hxl (mem_iUnion.2 ⟨idx, hj⟩)
    · rcases hc j with e | e | ⟨j', e⟩
      · exact e
      · exact absurd (e ▸ hj) (disjoint_left.1 hll hxl)
      · exact absurd (mem_iUnion.2 ⟨j', e ▸ hj⟩) (disjoint_left.1 hlD hxl)
  obtain ⟨j₁, hj₁, hj₁e⟩ := hl_of hl₁D hl.disjoint hcls
    (hEr ▸ fun x hx => Or.inl (Or.inr hx))
  obtain ⟨j₂, hj₂, hj₂e⟩ := hl_of hl₂D hl.disjoint.symm (fun j => by
    rcases hcls j with e | e | e
    exacts [Or.inr (Or.inl e), Or.inl e, Or.inr (Or.inr e)]) (hEr ▸ fun x hx => Or.inr hx)
  -- the old disc left out
  set m := Fintype.card {j // j ≠ i₀}
  set φ : Fin m → Fin E.card := fun q => ((Fintype.equivFin {j // j ≠ i₀}).symm q).1
  have hφ : Injective φ := Subtype.val_injective.comp (Equiv.injective _)
  have hφne : ∀ q, φ q ≠ i₀ := fun q => ((Fintype.equivFin {j // j ≠ i₀}).symm q).2
  have hφsur : ∀ {j}, j ≠ i₀ → ∃ q, φ q = j := fun {j} hj =>
    ⟨Fintype.equivFin _ ⟨j, hj⟩, by simp [φ]⟩
  set D' : DiscSystem h := E.restrict φ hφ
  have hD'r : D'.rims ⊆ E.rims := iUnion_subset fun q => subset_iUnion E.rim (φ q)
  have hD'E : Disjoint D'.rims D₂.slabs := hRE.rims_disjoint.mono_left hD'r
  -- bands on the rims of the new system
  have hin : ∀ {j}, j ≠ i₀ → ∀ b : Band k, b.core = E.rim j → b.IsNullIn D'.discs :=
    fun hj b hb => by
    obtain ⟨q, rfl⟩ := hφsur hj
    obtain ⟨rb, -, hrb, hrbn⟩ := D'.exists_rimBand q
    exact (hrbn.mono (subset_iUnion D'.disc q)).of_core_eq (hb.trans hrb.symm)
  have hrnull : ∀ A : Set N, S ∩ O ⊆ A → D'.discs ⊆ A → r.IsNullIn A := fun A hA hA' =>
    hl.isNullIn A hA ((hin hj₁ l₁ hj₁e.symm).mono hA') ((hin hj₂ l₂ hj₂e.symm).mono hA')
  obtain ⟨rE, hrE, hrEc, -⟩ := E.exists_rimBand i₀
  obtain ⟨F₀, hF₀, hF₀A, hF₀r⟩ := (hrnull ({x | h x = 0} ∪ D'.discs)
    (fun x hx => Or.inl (hSO hx.1 hx.2)) subset_union_right).of_core_eq (b := rE)
    (hrEc.trans (hi₀.trans hrcore.symm))
  have hweight : D'.weight = E.weight := E.exists_erase hh hreg φ hφ i₀ hφne
    (fun j => (em (j = i₀)).imp id hφsur) hF₀ hF₀A fun z hz => (hF₀r hz).trans (hrE z hz)
  have hnew : ∀ q, D'.rim q = l₁.core ∨ D'.rim q = l₂.core ∨
      ∃ j, j ≠ idx ∧ D'.rim q = D.rim j := fun q => by
    rcases hcls (φ q) with e | e | ⟨j, e⟩
    exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr ⟨j, fun hji => hφne q (by_contra fun hne' =>
      (hne (φ q)).ne_empty (disjoint_self.1 (by
        have := hErd hne'
        rwa [onFun, show E.rim i₀ = E.rim (φ q) by rw [e, hji, hi₀]] at this))), e⟩)]
  -- the moved bands cross the rims of both new systems transversely
  have hEt : ∀ i', E.IsTransverse (C i') := fun i' => DiscSystem.isTransverse_of_bands
    (fun x hx => (eventually_signs_of_disjoint hneg hg₂ hk hRE.rims_disjoint x hx).mono
      fun _ hy => hy.2) fun q => by
      rcases hcls q with e | e | ⟨j, e⟩
      · refine ⟨l₁, e.symm, ?_⟩
        by_cases hii : i' = i
        exacts [hii ▸ hl.transverse.1, (hl.transverse_family ⟨i', hii⟩).1]
      · refine ⟨l₂, e.symm, ?_⟩
        by_cases hii : i' = i
        exacts [hii ▸ hl.transverse.2, (hl.transverse_family ⟨i', hii⟩).2]
      · obtain ⟨b, -, hb⟩ := exists_rimBand_surgered hneg hg₂ hk hDE j
        exact ⟨b, hb.trans e.symm, (hC i').1.band hkh₀ hb⟩
  have hreach : Reaches f₀ D₂ k D D' Φ :=
    { isLevelMove := hΦ.mono (subset_univ _)
      slabs_subset := (iUnion_subset fun q =>
        subset_iUnion (fun j => E.chart j '' slab (E.height j)) (φ q)).trans hRE.slabs_subset
      rims_disjoint := hD'E
      weight_le := hweight.le.trans (hRE.weight_le.trans hRE₁.weight_le)
      rimsNullIn := rimsNullIn_of_bands hneg hg₂ hk hD'E fun q => by
        rcases hnew q with e | e | ⟨j, -, e⟩
        · exact ⟨l₁, e.symm, (hnullA _ (Or.inr rfl)).1⟩
        · exact ⟨l₂, e.symm, (hnullA _ (Or.inr rfl)).2⟩
        · obtain ⟨b, -, hb⟩ := exists_rimBand_surgered hneg hg₂ hk hDE j
          obtain ⟨rb, -, hrb, hrbn⟩ := D.exists_rimBand j
          exact ⟨b, hb.trans e.symm, ((hrbn.mono (subset_iUnion D.disc j)).of_core_eq
            (hb.trans hrb.symm)).mono subset_union_right⟩
      rimsNullIn' := rimsNullIn_of_bands hneg hg₂ hk hDE fun j => by
        by_cases hji : j = idx
        · exact ⟨r, hji ▸ hrcore, hrnull _ (fun x hx => Or.inl hx.1) subset_union_right⟩
        obtain ⟨b, -, hb⟩ := exists_rimBand_surgered hneg hg₂ hk hDE j
        obtain ⟨j', hj'⟩ := hrimj j
        refine ⟨b, hb, (hin (fun e => ?_) b (hb.trans hj'.symm)).mono subset_union_right⟩
        rw [e, hi₀] at hj'
        obtain ⟨x, hx⟩ := hne j
        exact disjoint_left.1 (hdd hji) (D.rim_subset_disc j hx)
          (D.rim_subset_disc idx (hj'.symm ▸ hx)) }
  refine ⟨D', Φ, hreach, fun i' => ?_, ?_, fun j hj => ?_, hfix⟩
  · show D'.IsTransverse (C i')
    exact D'.isTransverse_of_deriv _ fun t q htq => (hEt i').exists_deriv t (φ q) htq
  · show ∑ i', ((C i').core ∩ D'.rims).ncard < ∑ i', ((B i').core ∩ D.rims).ncard
    set P : Set N := D.rims \ D.rim idx
    have hsub : D'.rims ⊆ P ∪ (l₁.core ∪ l₂.core) := iUnion_subset fun q => by
      rcases hnew q with e | e | ⟨j, hj, e⟩ <;> rw [e]
      · exact fun x hx => Or.inr (Or.inl hx)
      · exact fun x hx => Or.inr (Or.inr hx)
      · exact fun x hx => Or.inl ⟨mem_iUnion.2 ⟨j, hx⟩, fun hxi =>
          disjoint_left.1 (hdd hj) (D.rim_subset_disc j hx) (D.rim_subset_disc idx hxi)⟩
    have hle : ∀ i', ((C i').core ∩ D'.rims).ncard ≤ ((C i').core ∩ P).ncard +
        (((C i').core ∩ l₁.core).ncard + ((C i').core ∩ l₂.core).ncard) := fun i' => by
      have hfin : ∀ X ⊆ E.rims, ((C i').core ∩ X).Finite := fun X hX =>
        (hEt i').finite_core_inter_rims.subset (inter_subset_inter_right _ hX)
      have hP : P ⊆ E.rims := hEr ▸ fun x hx => Or.inl (Or.inl hx.1)
      have hl₁' : l₁.core ⊆ E.rims := hEr ▸ fun x hx => Or.inl (Or.inr hx)
      have hl₂' : l₂.core ⊆ E.rims := hEr ▸ fun x hx => Or.inr hx
      refine (ncard_le_ncard (inter_subset_inter_right _ hsub)
        (hfin _ (union_subset hP (union_subset hl₁' hl₂')))).trans ?_
      rw [inter_union_distrib_left, inter_union_distrib_left]
      exact (ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_union_le _ _) _)
    have hsplit : ∀ i', ((B i').core ∩ D.rims).ncard =
        ((C i').core ∩ P).ncard + ((C i').core ∩ r.core).ncard := fun i' => by
      rw [← (hC i').2, hrcore, ← ncard_union_eq ?_ ?_ ?_, ← inter_union_distrib_left,
        show P ∪ D.rim idx = D.rims from sdiff_union_of_subset (subset_iUnion D.rim idx)]
      · exact disjoint_sdiff_left.mono inter_subset_right inter_subset_right
      · exact ((hC i').1.finite_core_inter_rims).subset
          (inter_subset_inter_right _ sdiff_subset)
      · exact ((hC i').1.finite_core_inter_rims).subset
          (inter_subset_inter_right _ (subset_iUnion D.rim idx))
    refine Finset.sum_lt_sum (fun i' _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · have := hle i'
      rw [hsplit]
      by_cases hii : i' = i
      · subst hii
        have := hl.ncard_le
        omega
      · have : ((C i').core ∩ l₁.core).ncard + ((C i').core ∩ l₂.core).ncard =
            ((C i').core ∩ r.core).ncard := hl.ncard_family ⟨i', hii⟩
        omega
    · have := hle i
      have := hl.ncard_le
      rw [hsplit]
      omega
  · obtain ⟨j', hj'⟩ := hrimj j
    obtain ⟨q, hq⟩ := hφsur (j := j') fun e => by
      rw [e, hi₀] at hj'
      obtain ⟨x, hx⟩ := hne j
      exact disjoint_left.1 (hdd hj) (D.rim_subset_disc j hx)
        (D.rim_subset_disc idx (hj'.symm ▸ hx))
    exact ⟨q, (congrArg E.rim hq).trans hj'⟩

end WaldhausenSphere
