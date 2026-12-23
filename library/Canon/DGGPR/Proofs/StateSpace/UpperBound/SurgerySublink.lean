/-
Surgery inside a bordism done one tube at a time.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# Surgery inside a bordism, the last tube last

Surgery inside a bordism along a family of tubes may be done first along all tubes but the last:
the last tube is carried into the intermediate bordism by the gluing map, and surgery on it there
gives the bordism with all surgeries done.

## Main results

* `Canon.Bordism.IsSurgeryAlong.exists_last`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism.IsSurgeryAlong

variable {X Y : ClosedOrientedManifold 2} {W W₁ W' : Bordism X Y} {n : ℕ}
  {τ : Fin (n + 1) → Circle × ℂ → W.carrier} {σ : Fin n → Circle × ℂ → W₁.carrier}
  {ψ : W.carrier → W₁.carrier} {σ' : Fin (n + 1) → Circle × ℂ → W'.carrier}
  {ψ' : W.carrier → W'.carrier}

/-- **The last tube last.** If surgery along all tubes gives `W'` and along all but the last
gives `W₁`, then surgery in `W₁` along the carried last tube gives `W'`. -/
theorem exists_last (h₁ : W.IsSurgeryAlong W₁ (fun i => τ i.castSucc) σ ψ)
    (h : W.IsSurgeryAlong W' τ σ' ψ') :
    ∃ φ : W₁.carrier → W'.carrier, W₁.IsSurgeryAlong W' (fun _ : Fin 1 => ψ ∘ τ (Fin.last n))
      (fun _ => σ' (Fin.last n)) φ := by
  set l := Fin.last n
  set U : Set W.carrier := (⋃ i : Fin n, coreCircle (τ i.castSucc))ᶜ
  set V : Set W.carrier := (⋃ i, coreCircle (τ i))ᶜ
  set D : Set W₁.carrier := (coreCircle (ψ ∘ τ l))ᶜ
  have hVU : V ⊆ U := compl_subset_compl.2 (iUnion_subset fun i =>
    subset_iUnion_of_subset i.castSucc subset_rfl)
  have hτU : range (τ l) ⊆ U := fun p hp hm => by
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (h.gluing.link.disjoint i.castSucc_lt_last.ne')
      hp (mem_range_self (z, 0))
  have hVD : ∀ p ∈ V, ψ p ∈ D := fun p hp ⟨z, hz⟩ =>
    hp (mem_iUnion.2 ⟨l, z, h₁.gluing.injOn (hτU (mem_range_self _)) (hVU hp) hz⟩)
  have hnot : ∀ p ∈ U, ∀ a : Fin n, ψ p ∉ coreCircle (σ a) := fun p hp a hm =>
    h₁.gluing.image_compl.subset (mem_image_of_mem ψ hp) (mem_iUnion.2 ⟨a, hm⟩)
  have hnot' : ∀ p ∈ V, ∀ i, ψ' p ∉ coreCircle (σ' i) := fun p hp i hm =>
    h.gluing.image_compl.subset (mem_image_of_mem ψ' hp) (mem_iUnion.2 ⟨i, hm⟩)
  have hne : ∀ i {q : Circle × ℂ}, q.2 ≠ 0 → τ i q ∈ V := fun i q hq hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    by_cases hij : i = j
    · exact (h.gluing.link.tube i).notMem hq (hij ▸ hj)
    · obtain ⟨z, hz⟩ := hj
      exact disjoint_left.1 (h.gluing.link.disjoint hij) (mem_range_self q) ⟨_, hz⟩
  have hoff : ∀ i {q : Circle × ℂ}, q.2 ≠ 0 → τ i (exchangeCircles q) ∈ V :=
    fun i q hq => hne i (exchangeCircles_snd_ne_zero hq)
  have hnew : ∀ a {q : Circle × ℂ}, q.2 ≠ 0 → σ a q = ψ (τ (Fin.castSucc a) (exchangeCircles q)) :=
    fun a q hq => by
      rw [h₁.gluing.gluing a (exchangeCircles q).1 _ (exchangeCircles_snd_ne_zero hq), Prod.mk.eta,
        exchangeCircles_exchangeCircles hq]
  have hnew' : ∀ i {q : Circle × ℂ}, q.2 ≠ 0 → σ' i q = ψ' (τ i (exchangeCircles q)) :=
    fun i q hq => by
      rw [h.gluing.gluing i (exchangeCircles q).1 _ (exchangeCircles_snd_ne_zero hq), Prod.mk.eta,
        exchangeCircles_exchangeCircles hq]
  have hσD : ∀ a q, σ a q ∈ D := fun a q ⟨z, hz⟩ => by
    by_cases hq : q.2 = 0
    · refine hnot _ (hτU (mem_range_self (z, 0))) a ⟨q.1, ?_⟩
      show σ a (q.1, 0) = ψ (τ l (z, 0))
      rw [show (q.1, (0 : ℂ)) = q from Prod.ext rfl hq.symm]
      exact hz.symm
    · rw [hnew a hq] at hz
      have e := h₁.gluing.injOn (hτU (mem_range_self _)) (hVU (hoff a.castSucc hq)) hz
      exact hoff a.castSucc hq (mem_iUnion.2 ⟨l, z, e⟩)
  have hcases : ∀ y ∈ D, (∃ p ∈ V, ψ p = y) ∨ ∃ a z, σ a (z, 0) = y := fun y hy => by
    by_cases hc : y ∈ ⋃ a, coreCircle (σ a)
    · obtain ⟨a, z, hz⟩ := mem_iUnion.1 hc
      exact .inr ⟨a, z, hz⟩
    · obtain ⟨p, hp, rfl⟩ := h₁.gluing.image_compl.superset hc
      refine .inl ⟨p, fun hm => ?_, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      refine Fin.lastCases (fun hi => ?_) (fun a ha => hp (mem_iUnion.2 ⟨a, ha⟩)) i hi
      obtain ⟨z, rfl⟩ := hi
      exact hy ⟨z, rfl⟩
  have hcore : ∀ {a b : Fin n} {z w : Circle}, σ a (z, 0) = σ b (w, 0) → a = b ∧ z = w :=
    fun {a b z w} e => by
      by_cases hab : a = b
      · subst hab
        exact ⟨rfl, congrArg Prod.fst ((h₁.gluing.newTube_isOpenEmbedding a).injective e)⟩
      · exact absurd ⟨w, e.symm⟩ (disjoint_left.1 (h₁.gluing.newTube_disjoint hab) ⟨z, rfl⟩)
  have hcore' : ∀ {i j : Fin (n + 1)} {z w : Circle},
      σ' i (z, 0) = σ' j (w, 0) → i = j ∧ z = w := fun {i j z w} e => by
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, congrArg Prod.fst ((h.gluing.newTube_isOpenEmbedding i).injective e)⟩
    · exact absurd ⟨w, e.symm⟩ (disjoint_left.1 (h.gluing.newTube_disjoint hij) ⟨z, rfl⟩)
  have hex : ∀ y : W₁.carrier, ∃ y' : W'.carrier, (∀ p ∈ V, ψ p = y → y' = ψ' p) ∧
      ∀ a z, σ a (z, 0) = y → y' = σ' a.castSucc (z, 0) := fun y => by
    by_cases hc : ∃ a z, σ a (z, 0) = y
    · obtain ⟨a, z, rfl⟩ := hc
      refine ⟨σ' a.castSucc (z, 0), fun p hp e => (hnot p (hVU hp) a ⟨z, e.symm⟩).elim,
        fun a' z' e => ?_⟩
      obtain ⟨rfl, rfl⟩ := hcore e
      rfl
    · by_cases hp : ∃ p ∈ V, ψ p = y
      · obtain ⟨p, hp, rfl⟩ := hp
        exact ⟨ψ' p, fun q hq e => by rw [h₁.gluing.injOn (hVU hq) (hVU hp) e],
          fun a z e => (hc ⟨a, z, e⟩).elim⟩
      · exact ⟨σ' l (1, 0), fun p hp' e => (hp ⟨p, hp', e⟩).elim,
          fun a z e => (hc ⟨a, z, e⟩).elim⟩
  choose φ hφψ hφcore using hex
  have hψ : ∀ p ∈ V, φ (ψ p) = ψ' p := fun p hp => hφψ _ p hp rfl
  have hσ : ∀ a q, φ (σ a q) = σ' a.castSucc q := fun a q => by
    by_cases hq : q.2 = 0
    · obtain ⟨z, x⟩ := q
      obtain rfl : x = 0 := hq
      exact hφcore _ a z rfl
    · rw [hnew a hq, hψ _ (hoff a.castSucc hq), hnew' a.castSucc hq]
  have hVo : IsOpen V := h.isClosed_cores.isOpen_compl
  have hdiff : ∀ y ∈ D, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ φ y := fun y hy => by
    rcases hcases y hy with ⟨p, hp, rfl⟩ | ⟨a, z, rfl⟩
    · refine (h₁.isLocalDiffeomorphAt (hVU hp)).of_comp_right
        ((h.isLocalDiffeomorphAt hp).congr_of_eventuallyEq ?_)
      filter_upwards [hVo.mem_nhds hp] with q hq using hψ q hq
    · refine (h₁.gluing.newTube_isLocalDiffeomorph a (z, 0)).of_comp_right ?_
      rw [show φ ∘ σ a = σ' a.castSucc from funext (hσ a)]
      exact h.gluing.newTube_isLocalDiffeomorph a.castSucc (z, 0)
  have ho : ∀ p ∈ U, PreservesOrientationAt W.orientation W₁.orientation ψ p := fun p hp =>
    h₁.gluing.orientation p fun a ha => hp (mem_iUnion.2 ⟨a, ha⟩)
  have hpres : ∀ p ∈ V, PreservesOrientationAt W₁.orientation W'.orientation φ (ψ p) :=
    fun p hp => (ho p (hVU hp)).of_comp_right
      (PreservesOrientationAt.congr (h.gluing.orientation p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩))
        (by filter_upwards [hVo.mem_nhds hp] with q hq using hψ q hq))
      ((hdiff _ (hVD p hp)).mdifferentiableAt (by simp))
      ((h₁.isLocalDiffeomorphAt (hVU hp)).mdifferentiableAt (by simp))
  have hbdry : ∀ p, (collarModel 2).IsBoundaryPoint p → p ∈ V := fun p hp hm => by
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
    exact ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.range_subset i (mem_range_self (z, 0))) hp
  have hout : ∀ {Z : ClosedOrientedManifold 2} {c : Z.Collar → W.carrier}
      {c₁ : Z.Collar → W₁.carrier} {c' : Z.Collar → W'.carrier} (x : Z.carrier),
      ContinuousAt c (x, 0) → c (x, 0) ∈ V → ψ ∘ c =ᶠ[𝓝 (x, 0)] c₁ →
      ψ' ∘ c =ᶠ[𝓝 (x, 0)] c' → φ ∘ c₁ =ᶠ[𝓝 (x, 0)] c' := fun {Z c c₁ c'} x hcont hm e e' => by
    filter_upwards [e, e', hcont.preimage_mem_nhds (hVo.mem_nhds hm)] with q hq hq' hqV
    rw [← hq', comp_apply, ← hq]
    exact hψ _ hqV
  refine ⟨φ, ⟨⟨⟨fun _ => ?_, fun a b hab => absurd (Subsingleton.elim a b) hab, inferInstance⟩,
    fun _ => h.gluing.newTube_isOpenEmbedding l, fun _ => h.gluing.newTube_isLocalDiffeomorph l,
    fun a b hab => absurd (Subsingleton.elim a b) hab, ?_, ?_, ?_, fun y hy => ?_,
    fun _ z x hx => ?_, fun y hy _ => ?_⟩, fun _ => ?_, fun _ => h.range_newTube_subset l,
    fun x => ?_, fun y => ?_⟩⟩
  · exact (h.gluing.link.tube l).comp_of_range_subset hτU h₁.gluing.injOn
      (fun p hp => h₁.isLocalDiffeomorphAt hp) ho
  · rw [iUnion_const]
    exact fun y hy => (hdiff y hy).contMDiffAt.contMDiffWithinAt
  · rw [iUnion_const]
    intro y hy y' hy' e
    rcases hcases y hy with ⟨p, hp, rfl⟩ | ⟨a, z, rfl⟩ <;>
      rcases hcases y' hy' with ⟨p', hp', rfl⟩ | ⟨a', z', rfl⟩
    · rw [hψ p hp, hψ p' hp'] at e
      rw [h.gluing.injOn hp hp' e]
    · rw [hψ p hp, hσ] at e
      exact (hnot' p hp _ ⟨z', e.symm⟩).elim
    · rw [hψ p' hp', hσ] at e
      exact (hnot' p' hp' _ ⟨z, e⟩).elim
    · rw [hσ, hσ] at e
      obtain ⟨hi, rfl⟩ := hcore' e
      rw [Fin.castSucc_injective _ hi]
  · rw [iUnion_const, iUnion_const]
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨z, hz⟩
      rcases hcases y hy with ⟨p, hp, rfl⟩ | ⟨a, z', rfl⟩
      · rw [hψ p hp] at hz
        exact hnot' p hp l ⟨z, hz⟩
      · rw [hσ] at hz
        exact a.castSucc_lt_last.ne' (hcore' hz).1
    · intro hw
      by_cases hc : w ∈ ⋃ a : Fin n, coreCircle (σ' a.castSucc)
      · obtain ⟨a, z, rfl⟩ := mem_iUnion.1 hc
        exact ⟨σ a (z, 0), hσD a _, hσ a _⟩
      · have hw' : w ∈ (⋃ i, coreCircle (σ' i))ᶜ := fun hm => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hm
          exact Fin.lastCases (fun hi => hw hi) (fun a ha => hc (mem_iUnion.2 ⟨a, ha⟩)) i hi
        obtain ⟨p, hp, rfl⟩ := h.gluing.image_compl.ge hw'
        exact ⟨ψ p, hVD p hp, hψ p hp⟩
  · show PreservesOrientationAt W₁.orientation W'.orientation φ y
    have hy' : y ∈ D := hy 0
    rcases hcases y hy' with ⟨p, hp, rfl⟩ | ⟨a, z, rfl⟩
    · exact hpres p hp
    · refine PreservesOrientationAt.of_frequently ((hdiff _ hy').contMDiffAt.of_le (by simp))
        (bijective_differential (hdiff _ hy') (by simp)) ?_
      have hcl : (z, (0 : ℂ)) ∈ closure {q : Circle × ℂ | q.2 ≠ 0} :=
        (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd _
      refine (h₁.gluing.newTube_isOpenEmbedding a).continuous.continuousAt.tendsto.frequently ?_
      refine (mem_closure_iff_frequently.1 hcl).mono fun q hq => ?_
      rw [hnew a hq]
      exact hpres _ (hoff a.castSucc hq)
  · rw [comp_apply, hψ _ (hne l hx)]
    exact h.gluing.gluing l z x hx
  · obtain ⟨Φ, hm, he⟩ := hdiff y (hy 0)
    rw [he hm, Filter.map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hm))]
    exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hm).ge
  · rintro _ ⟨q, rfl⟩
    exact ((h₁.isLocalDiffeomorphAt (hτU (mem_range_self q))).isInteriorPoint_iff (by simp)).1
      (h.range_subset l (mem_range_self q))
  · exact hout x W.isOpenEmbedding_inCollar.continuous.continuousAt
      (hbdry _ (W.boundary_eq.ge (Or.inl ⟨(x, 0), rfl, rfl⟩)))
      (h₁.comp_inCollar x) (h.comp_inCollar x)
  · exact hout y W.isOpenEmbedding_outCollar.continuous.continuousAt
      (hbdry _ (W.boundary_eq.ge (Or.inr ⟨(y, 0), rfl, rfl⟩)))
      (h₁.comp_outCollar y) (h.comp_outCollar y)

end Canon.Bordism.IsSurgeryAlong
