/-
Making two layouts with held arcs agree near the nodes and along the forest.
-/
import Canon.Lemmas.Diagram.Layout.Held.BranchMatch
import Canon.Lemmas.Diagram.Layout.Held.NodeMatch

/-!
# Matching the forests of layouts with held arcs

Two layouts with the same held arcs, whose forest is one rooted at the held arcs, differ near the
prohibited parameters by the end of an isotopy of the plane that moves nothing in the region of the
held arcs.  So one of them is joined to a layout that agrees with the other at the prohibited
parameters.

## Main definitions and results

* `Diagram.Layout.Frame.IsForestOff`: a forest none of whose leaves is on a held arc.
* `Diagram.Layout.IsLayoutOff.exists_treeMatch`: the match.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Diagram.Layout

variable {k : ℕ} {F : Frame k} {H : Finset F.Arc} {O : Set (EuclideanSpace ℝ (Fin 2))}
  {η η₁ η₂ : ℝ} {rank rank' : F.Arc → ℕ} {p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
  {z w : Fin k → ℝ → ℝ}

/-- The forest is one that starts from the held arcs: its arcs are not held and can be listed so
that each has an end, its leaf, at a node which is on no held arc and is neither its other end nor
an end of an arc listed before it. -/
def Frame.IsForestOff (F : Frame k) (H : Finset F.Arc) : Prop :=
  ∃ (m : ℕ) (l : Fin m ↪ F.Arc) (leaf : Fin m → Bool),
    (∀ e, e ∈ F.tree ↔ ∃ a, l a = e) ∧
      (∀ a, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l a) (!leaf a))) ∧
      (∀ a b, b < a → ∀ v, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l b) v)) ∧
      ∀ a, l a ∉ H ∧ F.endPoint (l a) (leaf a) ∉ F.held H

/-- The ends of a held arc are held. -/
theorem Frame.endPoint_mem_held {e : F.Arc} (he : e ∈ H) (v : Bool) :
    F.endPoint e v ∈ F.held H := by
  have := (F.start_lt_stop e).le
  refine ⟨e, he, rfl, 0, ?_⟩
  cases v <;> simp [Frame.endPoint, this]

/-- An arc that is not held, without its first end and with a bit beyond its last, meets no held arc
if its last end does not. -/
theorem notMem_held_arcParam (hm : F.IsMargin η) {e : F.Arc} {v : Bool} (he : e ∉ H)
    (hleaf : F.endPoint e v ∉ F.held H) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ F.stop e - F.start e + η) : (F.comp e, arcParam F e v t) ∉ F.held H := by
  rcases lt_trichotomy t (F.stop e - F.start e) with ht | rfl | ht
  · exact (inArc_arcParam e v h0 ht).notMem_held he
  · rwa [arcParam_length e v]
  · obtain ⟨e', he'⟩ : ∃ e', SamePoint (F.endPoint e v) (F.endPoint e' (!v)) := by
      rcases Bool.eq_false_or_eq_true v with hb | hb <;> rw [hb]
      · exact Frame.isNode_endPoint e true
      · exact Frame.exists_endPoint_true (Frame.isNode_endPoint _ _)
    exact (inGerm_arcParam he' hm ht h1).1.notMem_held fun h =>
      hleaf (Frame.held_congr he' (Frame.endPoint_mem_held h _))

namespace IsLayoutOff

variable {m : ℕ} {l : Fin m ↪ F.Arc} {leaf : Fin m → Bool}

/-- **Matching one arc of the forest.** -/
theorem exists_treeMatch_step (hO : IsClosed O) (hp : IsLayoutOff F H O η rank p z)
    (hq : IsLayoutOff F H O η rank' q w) (htree : ∀ a, l a ∈ F.tree)
    (hloop : ∀ a, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l a) (!leaf a)))
    (horder : ∀ a b, b < a → ∀ v, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l b) v))
    (j : Fin m) (hjH : l j ∉ H) (hleafH : F.endPoint (l j) (leaf j) ∉ F.held H)
    (h : ∀ x, Built F l leaf j x → Agree p q x) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧ C ⊆ Oᶜ ∧
        ∀ x, Built F l leaf ((j : ℕ) + 1) x → Agree (fun i t => φ 1 (p i t)) q x := by
  set e := l j with he
  set v := leaf j with hv
  set L := F.stop e - F.start e with hLdef
  set i₀ := F.comp e
  set τ := arcParam F e v with hτ
  have hη := hp.margin.1
  have hηL : 2 * η < L := hp.margin.2 e
  -- the points of the arc and of its neighbour beyond the leaf
  set xt : ℝ → CirclePoint k := fun t => (i₀, τ t) with hxt
  have hxL : xt L = F.endPoint e v := arcParam_length e v
  obtain ⟨hrootB, -, -, -⟩ := hp.toIsProjection.treeArc_spec htree hloop horder j
  have hmiss : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      ∀ t, 0 < t → t ≤ L + η → ∀ y, Built F l leaf j y → f i₀ (τ t) ≠ f y.1 y.2 :=
    fun hf => (hf.treeArc_spec htree hloop horder j).2.1
  have hinj : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      InjOn (fun t => f i₀ (τ t)) (Icc 0 (L + η)) :=
    fun hf => (hf.treeArc_spec htree hloop horder j).2.2.1
  have hτd : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2)} (t : ℝ),
      deriv (fun s => f (τ s)) t = (if v then (1 : ℝ) else -1) • deriv f (τ t) := fun {f} t =>
    deriv_comp_arcParam e v f t
  have hτc : ContDiff ℝ ∞ τ := contDiff_arcParam e v
  have hne : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      ∀ t ∈ Icc 0 (L + η), deriv (fun s => f i₀ (τ s)) t ≠ 0 :=
    fun hf => (hf.treeArc_spec htree hloop horder j).2.2.2
  have hmissO : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {r : F.Arc → ℕ} {u : Fin k → ℝ → ℝ},
      IsLayoutOff F H O η r f u → ∀ t, 0 < t → t ≤ L + η → f i₀ (τ t) ∉ O := fun hf t h0 h1 hm =>
    notMem_held_arcParam hp.margin hjH hleafH h0 h1 ((hf.mem_iff (i₀, τ t)).1 hm)
  -- both arcs are shrunk into what agrees at the root
  obtain ⟨ρ₁, hρ₁, hρ₁e⟩ := Metric.eventually_nhds_iff.1
    ((hτc.continuous.continuousAt (x := 0)).eventually (h _ hrootB))
  set ρ := min ρ₁ η with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ hη
  have hρη : ρ ≤ η := min_le_right _ _
  have hρe : ∀ t ∈ Icc 0 (ρ / 2), p i₀ (τ t) = q i₀ (τ t) := fun t ht =>
    hρ₁e (show dist t 0 < ρ₁ by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left ρ₁ η])
  obtain ⟨θ, -, hθd, hθfix, hθe, -, hθ⟩ := ArcPush.exists_shrink
    (E := EuclideanSpace ℝ (Fin 2)) (A := 0) (B := L + ρ / 2) (a := ρ / 4) (b := L + ρ / 3)
    (m := ρ / 2) (e := L + ρ / 4) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hsub : Icc 0 (L + ρ / 2) ⊆ Icc 0 (L + η) := Icc_subset_Icc le_rfl (by linarith)
  have hshrink : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {r : F.Arc → ℕ}
      {u : Fin k → ℝ → ℝ}, IsLayoutOff F H O η r f u →
      ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
        (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        CompactFamily.IsIsotopy C φ ∧ C ⊆ Oᶜ ∧ (∀ y, Built F l leaf j y → f y.1 y.2 ∉ C) ∧
          ∀ t ∈ Icc 0 (L + ρ / 2), φ 1 (f i₀ (τ t)) = f i₀ (τ (θ t)) := fun {f} _ _ hf => by
    have hf' := hf.toIsProjection
    obtain ⟨C, φ, hCU, hφ, hφe⟩ := hθ (fun t => f i₀ (τ t))
      ((fun x : CirclePoint k => f x.1 x.2) '' {x | Built F l leaf j x} ∪ O)ᶜ
      ((hf.contDiff _).comp hτc) ((hinj hf').mono hsub) (fun t ht => hne hf' t (hsub ht))
      ((isClosed_image_built hf' l leaf j).union hO).isOpen_compl (by
        rintro _ ⟨t, ht, rfl⟩ (⟨y, hy, hyt⟩ | hm)
        · exact hmiss hf' t (by linarith [ht.1]) (by linarith [ht.2]) y hy hyt.symm
        · exact hmissO hf t (by linarith [ht.1]) (by linarith [ht.2]) hm)
    exact ⟨C, φ, hφ, fun v hv hm => hCU hv (Or.inr hm),
      fun y hy hC => hCU hC (Or.inl ⟨y, hy, rfl⟩), hφe⟩
  obtain ⟨Cp, φp, hφp, hCpO, hCp, hep⟩ := hshrink hp
  obtain ⟨Cq, φq, hφq, hCqO, hCq, heq⟩ := hshrink hq
  have hiso := hφq.inverse.comp hφp
  set p₁ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun i t => Function.invFun (φq 1) (φp 1 (p i t)) with hp₁def
  have hp₁O : IsLayoutOff F H O η rank p₁ z := hp.comp_isotopy hiso (union_subset hCqO hCpO) 1
  have hp₁ : IsProjection F η p₁ := hp₁O.toIsProjection
  have hq' : IsProjection F η q := hq.toIsProjection
  have hold₁ : ∀ y, Built F l leaf j y → Agree p₁ q y := fun y hy => by
    refine (h y hy).comp_fixed (T := fun u => Function.invFun (φq 1) (φp 1 u))
      (hp.continuous _) ?_
    refine hiso.eventually_eq_self 1 ?_
    rintro (hC | hC)
    · exact hCq y hy ((h y hy).self_of_nhds ▸ hC)
    · exact hCp y hy hC
  have heq₁ : ∀ t ∈ Icc 0 (L + ρ / 4), p₁ i₀ (τ t) = q i₀ (τ t) := fun t ht => by
    have htI : t ∈ Icc 0 (L + ρ / 2) := ⟨ht.1, by linarith [ht.2]⟩
    have hmono := (strictMono_of_deriv_pos hθd).monotone
    have hθt : θ t ∈ Icc 0 (ρ / 2) := by
      refine ⟨?_, ?_⟩
      · have h1 : θ 0 ≤ θ t := hmono ht.1
        rwa [hθfix 0 fun h' => by linarith [h'.1]] at h1
      · exact hθe ▸ hmono ht.2
    show Function.invFun (φq 1) (φp 1 (p i₀ (τ t))) = q i₀ (τ t)
    rw [hep t htI, hρe _ hθt, ← heq t htI]
    exact Function.leftInverse_invFun (hφq.bijective 1).1 _
  have harc₁ : ∀ t ∈ Ioc 0 L, Agree p₁ q (xt t) := fun t ht => by
    have hev : ∀ᶠ u in 𝓝 t, p₁ i₀ (τ u) = q i₀ (τ u) := by
      filter_upwards [Ioo_mem_nhds ht.1 (show t < L + ρ / 4 by linarith [ht.2])] with u hu
      exact heq₁ u (Ioo_subset_Icc_self hu)
    filter_upwards [((continuous_arcDist e v).tendsto' (τ t) t
      (arcDist_arcParam e v t)).eventually hev] with s hs
    rw [show τ (arcDist F e v s) = s from arcParam_arcDist e v s] at hs
    exact hs
  have hLmem : L ∈ Ioc 0 L := ⟨by linarith, le_rfl⟩
  -- the second branch at the leaf
  obtain ⟨C₂, φ₂, hφ₂, hC₂O, hS, harcfix, hpairfix⟩ :
      ∃ (C₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (φ₂ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        CompactFamily.IsIsotopy C₂ φ₂ ∧ C₂ ⊆ Oᶜ ∧
        (∀ y, Built F l leaf j y → ∀ᶠ u in 𝓝 (p₁ y.1 y.2), φ₂ 1 u = u) ∧
        (∀ t ∈ Ioc 0 L, Agree (fun i s => φ₂ 1 (p₁ i s)) q (xt t)) ∧
        ∀ y, F.IsPair (xt L) y → Agree (fun i s => φ₂ 1 (p₁ i s)) q y := by
    by_cases hpair : ∃ y, F.IsPair (xt L) y
    swap
    · exact ⟨∅, _, CompactFamily.isIsotopy_id, empty_subset _,
        fun y _ => Eventually.of_forall fun u => rfl, harc₁, fun y hy => absurd ⟨y, hy⟩ hpair⟩
    obtain ⟨y, hy⟩ := hpair
    have hd₁ : deriv (p₁ i₀) (τ L) = deriv (q i₀) (τ L) :=
      Filter.EventuallyEq.deriv_eq (harc₁ L hLmem)
    have hdet : 0 < planeDet (deriv (fun t => q i₀ (τ t)) L) (deriv (p₁ y.1) y.2) *
        planeDet (deriv (fun t => q i₀ (τ t)) L) (deriv (q y.1) y.2) := by
      have h1 := hp₁.pair_sign hq' hy
      simp only [hxt, hd₁] at h1
      rw [hτd]
      calc (0 : ℝ) < _ := h1
        _ = _ := by
          cases v <;>
            simp only [planeDet, PiLp.smul_apply, smul_eq_mul, if_true, Bool.false_eq_true,
              if_false] <;> ring
    have haB : q i₀ (τ L) = q y.1 y.2 := hq.sameNode_apply_eq (x := xt L) (Or.inr hy)
    have hab : q i₀ (τ L) = p₁ y.1 y.2 :=
      (harc₁ L hLmem).self_of_nhds.symm.trans (hp₁.sameNode_apply_eq (x := xt L) (Or.inr hy))
    obtain ⟨δ, hδ, hbr⟩ := exists_branchMatch_compl (a := fun t => q i₀ (τ t)) (s₀ := L)
      ((hq.contDiff i₀).comp hτc) (hp₁.contDiff y.1) (hq.contDiff y.1) hab haB hdet
    set d := min (δ / 2) (L / 2)
    have hd0 : 0 < d := lt_min (by linarith) (by linarith)
    have hdδ : d ≤ δ / 2 := min_le_left _ _
    have hdL : d ≤ L / 2 := min_le_right _ _
    set S := ((fun x : CirclePoint k => q x.1 x.2) '' {x | Built F l leaf j x} ∪
      (fun t => q i₀ (τ t)) '' Icc 0 (L - d)) ∪ O
    have hSc : IsClosed S := ((isClosed_image_built hq' l leaf j).union
      (isCompact_Icc.image ((hq.continuous _).comp hτc.continuous)).isClosed).union hO
    have hNS : q i₀ (τ L) ∉ S := by
      rintro ((⟨z, hz, hzL⟩ | ⟨t, ht, htL⟩) | hm)
      · exact hmiss hq' L (by linarith) (by linarith) z hz hzL.symm
      · have := hinj hq' ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩ htL
        linarith [ht.2]
      · exact hmissO hq L (by linarith) (by linarith) hm
    obtain ⟨C₂, φ₂, hφ₂, hC₂, hfa, hfb⟩ := hbr S hSc hNS
    have hfix : ∀ y ∈ S, ∀ᶠ x in 𝓝 y, φ₂ 1 x = x := fun y hy =>
      hφ₂.eventually_eq_self 1 fun hm => hC₂ hm hy
    refine ⟨C₂, φ₂, hφ₂, fun v hv hm => hC₂ hv (Or.inr hm), fun z hz => ?_, fun t ht => ?_,
      fun z hz => ?_⟩
    · rw [(hold₁ z hz).self_of_nhds]
      exact hfix _ (Or.inl (Or.inl ⟨z, hz, rfl⟩))
    · rcases le_or_gt t (L - d) with htd | htd
      · refine (harc₁ t ht).comp_fixed (hp₁.continuous _) ?_
        rw [(harc₁ t ht).self_of_nhds]
        exact hfix _ (Or.inl (Or.inr ⟨t, ⟨ht.1.le, htd⟩, rfl⟩))
      · filter_upwards [harc₁ t ht, ((continuous_arcDist e v).tendsto' (τ t) t
          (arcDist_arcParam e v t)).eventually
          (Metric.ball_mem_nhds t (show 0 < δ / 2 by linarith))] with s hs hgs
        rw [Real.dist_eq, abs_sub_lt_iff] at hgs
        have hfs := hfa (arcDist F e v s) (abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith⟩)
        rw [show τ (arcDist F e v s) = s from arcParam_arcDist e v s] at hfs
        show φ₂ 1 (p₁ i₀ s) = q i₀ s
        rw [hs]
        exact hfs
    · exact Agree.congr (hp₁.comp_isotopy hφ₂ 1) hq' (hz.unique hy) hfb
  refine ⟨_, _, hφ₂.comp hiso, union_subset hC₂O (union_subset hCqO hCpO), fun x hx => ?_⟩
  have hp₂ : IsProjection F η fun i t => φ₂ 1 (p₁ i t) := hp₁.comp_isotopy hφ₂ 1
  have hold₂ : ∀ y, Built F l leaf j y → Agree (fun i t => φ₂ 1 (p₁ i t)) q y := fun y hy =>
    (hold₁ y hy).comp_fixed (hp₁.continuous _) (hS y hy)
  show Agree (fun i t => φ₂ 1 (p₁ i t)) q x
  rcases hx with ⟨hn, hna⟩ | ⟨a, ha, hst⟩
  · by_cases hxl : F.SameNode x (F.endPoint e v)
    · rw [← hxL] at hxl
      rcases hxl with hxl | hxl
      · exact Agree.congr hp₂ hq' hxl (harcfix L hLmem)
      · exact hpairfix x hxl.symm
    · refine hold₂ x (Or.inl ⟨hn, fun b hb => ?_⟩)
      rcases hb.eq_or_lt with hb | hb
      · obtain rfl : j = b := Fin.ext hb
        exact hxl
      · exact hna b hb
  · rcases (Nat.lt_succ_iff.1 ha).eq_or_lt with ha | ha
    swap
    · exact hold₂ x (Or.inr ⟨a, ha, hst⟩)
    obtain rfl : a = j := Fin.ext ha
    obtain ⟨t, ht, hsp⟩ := exists_arcParam v hst
    refine Agree.congr hp₂ hq' hsp ?_
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      exact hold₂ _ hrootB
    · exact harcfix t ⟨h0, ht.2⟩

/-- **Matching two layouts with held arcs.**  A layout with held arcs whose forest starts from them
is joined, with its heights, to a layout that agrees with a given one at the prohibited parameters,
if the two agree near the held arcs. -/
theorem exists_treeMatch (hO : IsClosed O) (hOc : IsPreconnected Oᶜ)
    (hp : IsLayoutOff F H O η₁ rank p z) (hq : IsLayoutOff F H O η₂ rank' q w)
    (hF : F.IsForestOff H) (hpq : ∀ x ∈ F.held H, Agree p q x) :
    ∃ (η : ℝ) (p' : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)), 0 < η ∧
      IsLayoutOff F H O η rank p' z ∧ IsLayoutOff F H O η rank' q w ∧
        JoinedOff (F.held H) O p z p' z ∧ (∀ x ∈ F.held H, Agree p' q x) ∧
          ∀ x, F.Prohibited η x → p' x.1 x.2 = q x.1 x.2 := by
  have h0 : 0 < min η₁ η₂ := lt_min hp.margin.1 hq.margin.1
  have hp' := hp.mono h0 (min_le_left _ _)
  have hq' := hq.mono h0 (min_le_right _ _)
  obtain ⟨m, l, leaf, hmem, hloop, horder, hoff⟩ := hF
  have htree : ∀ a, l a ∈ F.tree := fun a => (hmem _).2 ⟨a, rfl⟩
  have key : ∀ j ≤ m, ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧ C ⊆ Oᶜ ∧
        ∀ x, Built F l leaf j x → Agree (fun i t => φ 1 (p i t)) q x := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨C, φ, hφ, hC, h⟩ := exists_nodeMatch hO hOc hp' hq' hpq
      refine ⟨C, φ, hφ, hC, fun x hx => ?_⟩
      rcases hx with ⟨hn, -⟩ | ⟨a, ha, -⟩
      · exact h x hn
      · exact absurd ha (Nat.not_lt_zero _)
    | succ j ih =>
      intro hj
      obtain ⟨C, φ, hφ, hC, h⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨C', ψ, hψ, hC', h'⟩ := exists_treeMatch_step hO (hp'.comp_isotopy hφ hC 1) hq' htree
        hloop horder ⟨j, hj⟩ (hoff _).1 (hoff _).2 h
      exact ⟨_, _, hψ.comp hφ, union_subset hC' hC, h'⟩
  obtain ⟨C, φ, hφ, hC, h⟩ := key m le_rfl
  have hnode : ∀ e v, Agree (fun i t => φ 1 (p i t)) q (F.endPoint e v) := fun e v =>
    h _ (Or.inl ⟨Frame.isNode_endPoint e v, fun a ha => absurd a.2 (not_lt.2 ha)⟩)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : F.Arc × Bool, ∀ s,
      |s - (F.endPoint x.1 x.2).2| ≤ r →
        φ 1 (p (F.comp x.1) s) = q (F.comp x.1) s := by
    rw [eventually_all]
    intro x
    obtain ⟨d, hd, hds⟩ := Metric.eventually_nhds_iff.1 (hnode x.1 x.2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with r hr s hs
    exact hds (y := s) (by rw [Real.dist_eq]; exact lt_of_le_of_lt hs hr)
  obtain ⟨η, hη, h0η, hle⟩ := (hev.and (Ioc_mem_nhdsGT h0)).exists
  refine ⟨η, fun i t => φ 1 (p i t), h0η, (hp'.comp_isotopy hφ hC 1).mono h0η hle,
    hq'.mono h0η hle, hp'.joinedOff_comp_isotopy hφ hC, fun x hx =>
      (hpq x hx).comp_fixed (hp.continuous _)
        (hφ.eventually_eq_self 1 fun hm => hC hm ((hp.mem_iff x).2 hx)), fun x hx => ?_⟩
  have hper : ∀ (n : ℤ) {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)},
      (∀ i, Function.Periodic (f i) (2 * Real.pi)) →
      f x.1 (x.2 + n * (2 * Real.pi)) = f x.1 x.2 := fun n f hf => (hf x.1).int_mul n x.2
  show φ 1 (p x.1 x.2) = q x.1 x.2
  rcases hx with ⟨e, he⟩ | ⟨e, he, hst⟩
  · rcases he with ⟨hc, n, hn⟩ | ⟨hc, n, hn⟩
    · rw [← hper n hp.periodic, ← hper n hq.periodic, hc]
      refine hη (e, false) _ (abs_le.2 ?_)
      simp only [Frame.endPoint, Bool.false_eq_true, if_false]
      constructor <;> linarith [hn.1, hn.2]
    · rw [← hper n hp.periodic, ← hper n hq.periodic, hc]
      refine hη (e, true) _ (abs_le.2 ?_)
      simp only [Frame.endPoint, if_true]
      constructor <;> linarith [hn.1, hn.2]
  · obtain ⟨a, rfl⟩ := (hmem e).1 he
    exact (h x (Or.inr ⟨a, a.2, hst⟩)).self_of_nhds

end IsLayoutOff

end Diagram.Layout
