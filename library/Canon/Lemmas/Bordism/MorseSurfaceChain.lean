/-
The chain of slab maps of an embedded Morse surface.
-/
import Canon.Lemmas.Bordism.MorseSurfaceTop
import Canon.Lemmas.Bordism.MorseSurfaceBottom
import Canon.Lemmas.Bordism.SlabChartExists
import Canon.Lemmas.Bordism.SlabChartCritical
import Canon.Lemmas.Bordism.SlabChartTransition
import Canon.Lemmas.Bordism.RegularLevels
import Canon.Lemmas.Knot.Concordance.SlabChain

/-!
# The chain of slab maps of an embedded Morse surface

A connected surface in `ℝ³ × ℝ` with one boundary circle at the top, on which the height is a
Morse function, is cut by regular levels into slabs with at most one critical point each.  Every
slab has a slab chart, and the embedding read in the charts gives a chain of slab maps.

## Main results

* `BordismB.IsMorseEmbedding.exists_isSlabChain_of_levels`: the chain of slab maps of given
  regular levels, for any bordism.
* `BordismB.IsMorseEmbedding.exists_isSlabChain`: the chain of slab maps of an embedded Morse
  surface.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-! ### Auxiliary lemmas -/

/-- Finitely many pairwise disjoint closed preconnected subsets of a set `F` which cover `F` are
its connected components: the component of a point of one of them is this subset. -/
theorem _root_.connectedComponentIn_eq_of_disjoint_closed_cover {X : Type*} [TopologicalSpace X]
    {F : Set X} {n : ℕ} {C : Fin n → Set X} (hconn : ∀ a, IsPreconnected (C a))
    (hclosed : ∀ a, IsClosed (C a)) (hsub : ∀ a, C a ⊆ F)
    (hdisj : ∀ a b, a ≠ b → Disjoint (C a) (C b)) (hcover : F ⊆ ⋃ a, C a) {a : Fin n} {x : X}
    (hx : x ∈ C a) : connectedComponentIn F x = C a := by
  refine Subset.antisymm ?_ ((hconn a).subset_connectedComponentIn hx (hsub a))
  have hpre : IsPreconnected (connectedComponentIn F x) := isPreconnected_connectedComponentIn
  have hclosed' : IsClosed (⋃ b : {b : Fin n // b ≠ a}, C b) :=
    isClosed_iUnion_of_finite fun b => hclosed b
  have hxv : x ∉ ⋃ b : {b : Fin n // b ≠ a}, C b := by
    rw [mem_iUnion]
    rintro ⟨b, hb⟩
    exact (hdisj a b b.2.symm).le_bot ⟨hx, hb⟩
  have hcov : connectedComponentIn F x ⊆ C a ∪ ⋃ b : {b : Fin n // b ≠ a}, C b := by
    intro y hy
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hcover (connectedComponentIn_subset F x hy))
    by_cases hba : b = a
    · exact Or.inl (hba ▸ hb)
    · exact Or.inr (mem_iUnion.2 ⟨⟨b, hba⟩, hb⟩)
  have hint : connectedComponentIn F x ∩ (C a ∩ ⋃ b : {b : Fin n // b ≠ a}, C b) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨-, hya, hyv⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hyv
    exact (hdisj a b b.2.symm).le_bot ⟨hya, hb⟩
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hpre) _ _ (hclosed a) hclosed' hcov
      hint with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn (hsub a hx))) hxv

namespace IsSlabChart

variable {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ} {g : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → W.carrier}

/-- Between its levels a slab chart is continuous. -/
theorem continuousAt (hc : IsSlabChart W f a b g ψ) {p : ℝ × ℝ} (hp : g p ∈ Ioo a b) :
    ContinuousAt ψ p := by
  have h1 := (hc.isStripDiffeoAt p hp).1.contMDiffAt.continuousAt
  have h2 : ContinuousAt (fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * Complex.I) p := by fun_prop
  have h3 : ψ = (fun z : ℂ => ψ (z.im, z.re)) ∘ fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * Complex.I := by
    funext q
    simp
  rw [h3]
  exact ContinuousAt.comp (by exact h1) h2

/-- A path of the plane along which the height stays in a closed interval between the levels of
a slab chart is carried by the chart into one connected component of the corresponding slab of
the bordism. -/
theorem mem_connectedComponentIn_of_path (hc : IsSlabChart W f a b g ψ) {a₀ b₀ : ℝ}
    (ha : a < a₀) (hb : b₀ < b) {δ : ℝ → ℝ × ℝ} (hδ : Continuous δ)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, g (δ r) ∈ Icc a₀ b₀) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Icc (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Icc (0 : ℝ) 1) :
    ψ (δ r₂) ∈ connectedComponentIn (f ⁻¹' Icc a₀ b₀) (ψ (δ r₁)) := by
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, g (δ r) ∈ Ioo a b := fun r hr =>
    ⟨ha.trans_le (h r hr).1, (h r hr).2.trans_lt hb⟩
  have hcont : ContinuousOn (fun r => ψ (δ r)) (Icc (0 : ℝ) 1) := fun r hr =>
    ((hc.continuousAt (hmem r hr)).comp hδ.continuousAt).continuousWithinAt
  have hpre : IsPreconnected ((fun r => ψ (δ r)) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ hcont
  refine hpre.subset_connectedComponentIn ⟨r₁, hr₁, rfl⟩ ?_ ⟨r₂, hr₂, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  show f (ψ (δ r)) ∈ Icc a₀ b₀
  rw [hc.apply_eq _ (hmem r hr)]
  exact h r hr

end IsSlabChart

open Knot Classical in
/-- **The chain of slab maps of given levels.**  Let a bordism be embedded in `ℝ³ × ℝ` by `Φ`
and the normalised Morse function `f`, and let regular levels `t j` cut it into slabs with one
critical point `z i` each, or none, such that the circles of the levels are joined through the
slabs.  Then the slabs give a chain of slab maps: the level links at a level `t j` are the level
set, read by a slab chart, the signed count of the critical points is that of the points `z i`,
a maximum of a slab is one of `f`, and the circles are joined. -/
theorem IsMorseEmbedding.exists_isSlabChain_of_levels {W : BordismB M N} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ) {m : ℕ}
    {t : Fin (m + 1) → ℝ} {z : Fin m → W.carrier} {η : ℝ} (ht : StrictMono t) (hη : 0 < η)
    (ht0 : 0 < t 0 - η) (htN1 : t (Fin.last m) + η < 1)
    (hval : ∀ v, v ∈ Icc (t 0 - η) (t (Fin.last m) + η) → ∃ y, f y = v)
    (hreg : ∀ j, ∀ x ∈ criticalSet W f, f x ∉ Icc (t j - η) (t j + η))
    (hslab : ∀ i : Fin m,
      (z i ∈ criticalSet W f ∧ f (z i) ∈ Ioo (t i.castSucc) (t i.succ) ∧
        ∀ x ∈ criticalSet W f, f x ∈ Icc (t i.castSucc) (t i.succ) → x = z i) ∨
      (z i ∉ criticalSet W f ∧
        ∀ x ∈ criticalSet W f, f x ∉ Icc (t i.castSucc) (t i.succ)))
    (hjoin : ∀ (n : Fin (m + 1) → ℕ) (C : ∀ j, Fin (n j) → Set W.carrier),
      (∀ j, Function.Injective (C j)) →
      (∀ j, Set.range (C j) =
        {A | ∃ x, f x = t j ∧ A = connectedComponentIn (f ⁻¹' {t j}) x}) →
      ∀ R : ∀ i : Fin m, Fin (n i.castSucc) → Fin (n i.succ) → Prop,
        (∀ i a b, R i a b → ∃ x ∈ C i.castSucc a, ∃ y ∈ C i.succ b,
          y ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ)) x) →
        (∀ i a, (∃ b, R i a b) ∨ (z i ∈ criticalSet W f ∧
          Manifold.morseIndexB (𝓡∂ 2) f (z i) = 2 ∧ ∃ x ∈ C i.castSucc a,
            z i ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ)) x)) →
        (∀ i b, (∃ a, R i a b) ∨ (z i ∈ criticalSet W f ∧
          Manifold.morseIndexB (𝓡∂ 2) f (z i) = 0 ∧ ∃ y ∈ C i.succ b,
            z i ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ)) y)) →
        ∀ S : ∀ j, Fin (n j) → Bool,
          (∀ (i : Fin m) a b, R i a b → S i.castSucc a = S i.succ b) →
          ∀ j a j' a', S j a = S j' a') :
    ∃ (G : Fin (m + 1) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (S : Fin (m + 1) → Set ℝ)
      (c : Fin m → ℝ × ℝ), IsSlabChain G S t c ∧
      (∀ j, ∃ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (γ : Fin n → ℝ → ℝ × ℝ), IsLevelLink (G j) (t j) L γ) ∧
      (∀ j (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (γ : Fin n → ℝ → ℝ × ℝ), IsLevelLink (G j) (t j) L γ →
          L.carrier = Φ '' (f ⁻¹' {t j})) ∧
      (∀ j, ∃ (a b : ℝ) (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier), IsSlabChart W f a b g ψ ∧
        t j ∈ Ioo a b ∧ (∀ p, (G j p).2 = g p) ∧ ∀ p, g p = t j → (G j p).1 = Φ (ψ p)) ∧
      IsSlabChain.euler G c = ∑ i : Fin m, (if z i ∈ criticalSet W f then
        (if Manifold.morseIndexB (𝓡∂ 2) f (z i) = 1 then (-1 : ℤ) else 1) else 0) ∧
      (∀ i : Fin m, IsMaxAt (fun p => (G i.castSucc p).2) (c i) →
        z i ∈ criticalSet W f ∧ Manifold.morseIndexB (𝓡∂ 2) f (z i) = 2) ∧
      IsSlabChain.IsJoined G t c := by
  classical
  have hf := h.isMorseOn
  have hfc : Continuous f := hf.contMDiff.continuous
  have hΦc : Continuous Φ := h.contMDiff.continuous
  have htmono : ∀ j j' : Fin (m + 1), j ≤ j' → t j ≤ t j' := fun j j' hjj' =>
    ht.monotone hjj'
  -- the upper level of the slab of each map
  obtain ⟨hi, hhiN, hhi⟩ : ∃ hi : Fin (m + 1) → ℝ, hi (Fin.last m) = t (Fin.last m) ∧
      ∀ i : Fin m, hi i.castSucc = t i.succ :=
    ⟨fun j => Fin.lastCases (t (Fin.last m)) (fun i => t i.succ) j, by simp, by simp⟩
  have hhi' : ∀ j, ∃ j', hi j = t j' ∧ j ≤ j' := by
    intro j
    induction j using Fin.lastCases with
    | last => exact ⟨Fin.last m, hhiN, le_rfl⟩
    | cast i => exact ⟨i.succ, hhi i, (Fin.castSucc_lt_succ (i := i)).le⟩
  have hthi : ∀ j, t j ≤ hi j := fun j => by
    obtain ⟨j', hj', hjj'⟩ := hhi' j
    rw [hj']
    exact htmono j j' hjj'
  have hhi1 : ∀ j, hi j + η < 1 := fun j => by
    obtain ⟨j', hj', -⟩ := hhi' j
    rw [hj']
    linarith [htmono j' (Fin.last m) (Fin.le_last j')]
  have ht0j : ∀ j, 0 < t j - η := fun j => by
    linarith [htmono 0 j (Fin.zero_le j)]
  -- critical points with values near a slab
  have hcritval : ∀ (j : Fin (m + 1)), ∀ y ∈ criticalSet W f, f y ∈ Icc (t j - η) (hi j + η) →
      ∃ i : Fin m, j = i.castSucc ∧ y = z i ∧ z i ∈ criticalSet W f := by
    intro j y hy hfy
    induction j using Fin.lastCases with
    | last =>
      rw [hhiN] at hfy
      exact absurd hfy (hreg _ y hy)
    | cast i =>
      rw [hhi i] at hfy
      have h1 := hreg i.castSucc y hy
      have h2 := hreg i.succ y hy
      have h3 : f y ∈ Icc (t i.castSucc) (t i.succ) := by
        constructor
        · by_contra hlt
          exact h1 ⟨hfy.1, by linarith [not_le.1 hlt]⟩
        · by_contra hlt
          exact h2 ⟨by linarith [not_le.1 hlt], hfy.2⟩
      rcases hslab i with ⟨hz, -, huniq⟩ | ⟨-, hnone⟩
      · exact ⟨i, rfl, huniq y hy h3, hz⟩
      · exact absurd h3 (hnone y hy)
  -- the slab charts
  have hchart : ∀ j : Fin (m + 1), ∃ (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier),
      IsSlabChart W f (t j - 2 * η / 3) (hi j + 2 * η / 3) g ψ := by
    intro j
    obtain ⟨j', hj', -⟩ := hhi' j
    refine hf.exists_isSlabChart h.injOn (a' := t j - η) (b' := hi j + η) (by linarith [ht0j j])
      (by linarith) (by linarith [hthi j]) (by linarith) (hhi1 j) ?_ ?_
      ⟨hval _ ⟨by linarith [htmono 0 j (Fin.zero_le j)], by linarith [htmono j _ (Fin.le_last j)]⟩,
        hval _ ⟨by linarith [htmono 0 j (Fin.zero_le j), hthi j],
          by linarith [htmono j' _ (Fin.le_last j'), hj'.le, hj'.ge]⟩⟩
    · intro y hy y' hy'
      obtain ⟨i, hi1, hi2, -⟩ := hcritval j y hy.1 hy.2
      obtain ⟨i', hi1', hi2', -⟩ := hcritval j y' hy'.1 hy'.2
      have : i = i' := Fin.castSucc_injective _ (hi1.symm.trans hi1')
      rw [hi2, hi2', this]
    · intro y hy
      refine ⟨fun h1 => hreg j y hy ⟨by linarith, by linarith⟩, fun h1 => ?_⟩
      rw [hj'] at h1
      exact hreg j' y hy ⟨by linarith, by linarith⟩
  choose g ψ hc using hchart
  have hmap : ∀ j : Fin (m + 1), ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
      IsSlabMap F (Ioo (t j - η / 3) (hi j + η / 3)) ∧ (∀ p, (F p).2 = g j p) ∧
      ∀ p, g j p ∈ Ioo (t j - η / 3) (hi j + η / 3) → (F p).1 = Φ (ψ j p) := fun j =>
    (hc j).exists_isSlabMap h.contMDiff h.injective h.injective_mfderiv (by linarith)
      (by linarith)
  choose G hG hG2 hG1 using hmap
  have hgA : ∀ j, IsAnnulusHeight (g j) := fun j => (hc j).isAnnulusHeight
  have ht01 : ∀ i : Fin m, t i.castSucc < t i.succ := fun i => ht (Fin.castSucc_lt_succ (i := i))
  -- the critical points of the slabs, in the charts
  have hcex : ∀ i : Fin m, ∃ c : ℝ × ℝ,
      (z i ∈ criticalSet W f → g i.castSucc c ∈
          Ioo (t i.castSucc - 2 * η / 3) (hi i.castSucc + 2 * η / 3) ∧ ψ i.castSucc c = z i) ∧
        (z i ∉ criticalSet W f → c = (0, -1)) := by
    intro i
    by_cases hz : z i ∈ criticalSet W f
    · rcases hslab i with ⟨-, hzval, -⟩ | ⟨hz', -⟩
      · obtain ⟨p, hp, hpz⟩ := (hc i.castSucc).surj (z i)
          ⟨by linarith [hzval.1], by rw [hhi i]; linarith [hzval.2]⟩
        exact ⟨p, fun _ => ⟨hp, hpz⟩, fun h' => absurd hz h'⟩
      · exact absurd hz hz'
    · exact ⟨(0, -1), fun h' => absurd h' hz, fun _ => rfl⟩
  choose c hc1 hc2 using hcex
  -- a critical point of the height of a chart in its slab
  have hslabcrit : ∀ (i : Fin m) (p : ℝ × ℝ), g i.castSucc p ∈ Icc (t i.castSucc) (t i.succ) →
      fderiv ℝ (g i.castSucc) p = 0 → z i ∈ criticalSet W f ∧ ψ i.castSucc p = z i := by
    intro i p hpI hp0
    have hpw : g i.castSucc p ∈ Ioo (t i.castSucc - 2 * η / 3) (hi i.castSucc + 2 * η / 3) :=
      ⟨by linarith [hpI.1], by rw [hhi i]; linarith [hpI.2]⟩
    have hpc : ψ i.castSucc p ∈ criticalSet W f :=
      ((hc i.castSucc).critical hf.contMDiff hpw).1.1 hp0
    have hfp : f (ψ i.castSucc p) ∈ Icc (t i.castSucc) (t i.succ) := by
      rw [(hc i.castSucc).apply_eq _ hpw]
      exact hpI
    rcases hslab i with ⟨hz, -, huniq⟩ | ⟨-, hnone⟩
    · exact ⟨hz, huniq _ hpc hfp⟩
    · exact absurd hfp (hnone _ hpc)
  -- the point `(0, -1)` is not critical
  have hbase : ∀ j, fderiv ℝ (g j) (0, -1) ≠ 0 := by
    intro j
    obtain ⟨ε₀, hε₀, hfd⟩ := (hgA j).exists_fderiv_eq_of_lt
    rw [hfd (0, -1) (by show (-1 : ℝ) < ε₀; linarith)]
    intro h0
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h0
    simp at this
  -- the chain
  have hchain : IsSlabChain G (fun j => Ioo (t j - η / 3) (hi j + η / 3)) t c := by
    refine ⟨ht, hG, fun j => ⟨by linarith, by linarith [hthi j]⟩,
      fun i v hv => ?_, fun i => ?_, fun i p hp => ?_, fun i q hq => ?_⟩
    · show v ∈ Ioo (t i.castSucc - η / 3) (hi i.castSucc + η / 3)
      rw [hhi i]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · have key : (fderiv ℝ (g i.castSucc) (c i) = 0 ∧
            Function.Injective (fderiv ℝ (fderiv ℝ (g i.castSucc)) (c i)) ∧
            g i.castSucc (c i) ∈ Ioo (t i.castSucc) (t i.succ) ∧
            ∀ p, fderiv ℝ (g i.castSucc) p = 0 → g i.castSucc p ∈ Icc (t i.castSucc) (t i.succ) →
              ∃ k : ℤ, p = c i + deck k) ∨
          (fderiv ℝ (g i.castSucc) (c i) ≠ 0 ∧
            ∀ p, g i.castSucc p ∈ Icc (t i.castSucc) (t i.succ) →
              fderiv ℝ (g i.castSucc) p ≠ 0) := by
        by_cases hz : z i ∈ criticalSet W f
        · left
          obtain ⟨hcw, hcz⟩ := hc1 i hz
          have hval : g i.castSucc (c i) = f (z i) := by
            rw [← hcz, (hc i.castSucc).apply_eq _ hcw]
          rcases hslab i with ⟨-, hzval, -⟩ | ⟨hz', -⟩
          · have hB := (hc i.castSucc).critical hf.contMDiff hcw
            have hzc : Manifold.IsCriticalPoint (𝓡∂ 2) f (ψ i.castSucc (c i)) := by
              rw [hcz]
              exact hz
            refine ⟨hB.1.2 hzc, (hB.2 (hf.nondegenerate _ hzc)).1, by rw [hval]; exact hzval,
              fun p hp0 hpI => ?_⟩
            have hpw : g i.castSucc p ∈
                Ioo (t i.castSucc - 2 * η / 3) (hi i.castSucc + 2 * η / 3) :=
              ⟨by linarith [hpI.1], by rw [hhi i]; linarith [hpI.2]⟩
            exact (hc i.castSucc).exists_eq_add_deck p (c i) hpw hcw
              ((hslabcrit i p hpI hp0).2.trans hcz.symm)
          · exact absurd hz hz'
        · right
          rw [hc2 i hz]
          exact ⟨hbase _, fun p hpI hp0 => hz (hslabcrit i p hpI hp0).1⟩
      simpa only [hG2] using key
    · have hgp : g i.castSucc p = t i.succ := by
        rw [← hG2]
        exact hp
      have hp1 : g i.castSucc p ∈ Ioo (t i.castSucc - 2 * η / 3) (hi i.castSucc + 2 * η / 3) := by
        rw [hgp, hhi i]
        exact ⟨by linarith [ht01 i], by linarith⟩
      have hp2 : g i.castSucc p ∈ Ioo (t i.succ - 2 * η / 3) (hi i.succ + 2 * η / 3) := by
        rw [hgp]
        exact ⟨by linarith, by linarith [hthi i.succ]⟩
      obtain ⟨τ, hτ, hev, hdet⟩ := (hc i.castSucc).exists_transition (hc i.succ) hp1 hp2
      refine ⟨τ, hτ, ?_, hdet⟩
      have hcont : ContinuousAt (g i.castSucc) p :=
        (hgA i.castSucc).contDiff.continuous.continuousAt
      have hnear1 : ∀ᶠ x in 𝓝 p, g i.castSucc x ∈
          Ioo (t i.castSucc - η / 3) (hi i.castSucc + η / 3) :=
        hcont.preimage_mem_nhds (Ioo_mem_nhds (by rw [hgp]; linarith [ht01 i])
          (by rw [hgp, hhi i]; linarith))
      have hnear2 : ∀ᶠ x in 𝓝 p, g i.castSucc x ∈ Ioo (t i.succ - η / 3) (hi i.succ + η / 3) :=
        hcont.preimage_mem_nhds (Ioo_mem_nhds (by rw [hgp]; linarith)
          (by rw [hgp]; linarith [hthi i.succ]))
      filter_upwards [hev, hnear1, hnear2] with y hy h1 h2
      refine Prod.ext ?_ ?_
      · rw [hG1 i.succ _ (by rw [hy.2]; exact h2), hG1 i.castSucc _ h1, hy.1]
      · rw [hG2, hG2, hy.2]
    · have hgq : g i.succ q = t i.succ := by
        rw [← hG2]
        exact hq
      have hq2 : g i.succ q ∈ Ioo (t i.succ - 2 * η / 3) (hi i.succ + 2 * η / 3) := by
        rw [hgq]
        exact ⟨by linarith, by linarith [hthi i.succ]⟩
      have hfx : f (ψ i.succ q) = t i.succ := by rw [(hc i.succ).apply_eq _ hq2, hgq]
      obtain ⟨p, hp, hpx⟩ := (hc i.castSucc).surj (ψ i.succ q) (by
        rw [hfx, hhi i]
        exact ⟨by linarith [ht01 i], by linarith⟩)
      have hgp : g i.castSucc p = t i.succ := by
        rw [← (hc i.castSucc).apply_eq _ hp, hpx, hfx]
      refine ⟨p, Prod.ext ?_ ?_⟩
      · rw [hG1 i.castSucc p (by rw [hgp, hhi i]; exact ⟨by linarith [ht01 i], by linarith⟩),
          hG1 i.succ q (by rw [hgq]; exact ⟨by linarith, by linarith [hthi i.succ]⟩), hpx]
      · rw [hG2, hG2, hgp, hgq]
  -- level links of the maps, read in the bordism
  have hlift : ∀ (j : Fin (m + 1)) (τ : ℝ), τ ∈ Ioo (t j - η / 3) (hi j + η / 3) →
      ∀ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (γ : Fin n →
          ℝ → ℝ × ℝ), IsLevelLink (G j) τ L γ →
      ∀ a s, g j (γ a s) = τ ∧ f (ψ j (γ a s)) = τ ∧ Φ (ψ j (γ a s)) = L a s := by
    intro j τ hτ n L γ hL a s
    have h1 := hL.apply a s
    have h2 : g j (γ a s) = τ := by rw [← hG2, h1]
    have h3 : g j (γ a s) ∈ Ioo (t j - η / 3) (hi j + η / 3) := by
      rw [h2]
      exact hτ
    refine ⟨h2, ?_, ?_⟩
    · rw [(hc j).apply_eq _ ⟨by linarith [h3.1], by linarith [h3.2]⟩, h2]
    · rw [← hG1 j _ h3, h1]
  have hlevel : ∀ (j : Fin (m + 1)) (τ : ℝ), τ ∈ Ioo (t j - η / 3) (hi j + η / 3) →
      ∀ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (γ : Fin n →
          ℝ → ℝ × ℝ), IsLevelLink (G j) τ L γ →
      ∀ y : W.carrier, f y = τ → ∃ a s, y = ψ j (γ a s) := by
    intro j τ hτ n L γ hL y hy
    obtain ⟨p, hp, hpy⟩ := (hc j).surj y (by
      rw [hy]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hgp : g j p = τ := by rw [← (hc j).apply_eq _ hp, hpy, hy]
    obtain ⟨a, s, k, hk⟩ := hL.surj p (by rw [hG2, hgp])
    exact ⟨a, s, by rw [← hpy, hk, (hc j).apply_add_deck]⟩
  have hnarrow : ∀ j, t j ∈ Ioo (t j - η / 3) (hi j + η / 3) := fun j =>
    ⟨by linarith, by linarith [hthi j]⟩
  have hnarrow' : ∀ i : Fin m, t i.succ ∈ Ioo (t i.castSucc - η / 3) (hi i.castSucc + η / 3) :=
    fun i => by
      rw [hhi i]
      exact ⟨by linarith [ht01 i], by linarith⟩
  -- a maximum or a minimum of the height of a chart at the chosen point
  have hext : ∀ i : Fin m, fderiv ℝ (g i.castSucc) (c i) = 0 →
      z i ∈ criticalSet W f ∧ ψ i.castSucc (c i) = z i ∧
        (IsMinAt (g i.castSucc) (c i) → Manifold.morseIndexB (𝓡∂ 2) f (z i) = 0) ∧
        (IsMaxAt (g i.castSucc) (c i) → Manifold.morseIndexB (𝓡∂ 2) f (z i) = 2) := by
    intro i h0
    have hz : z i ∈ criticalSet W f := by
      by_contra hz
      rw [hc2 i hz] at h0
      exact hbase _ h0
    obtain ⟨hcw, hcz⟩ := hc1 i hz
    have hzc : Manifold.IsCriticalPoint (𝓡∂ 2) f (ψ i.castSucc (c i)) := by
      rw [hcz]
      exact hz
    obtain ⟨-, hmn, -, hmx⟩ :=
      ((hc i.castSucc).critical hf.contMDiff hcw).2 (hf.nondegenerate _ hzc)
    rw [hcz] at hmn hmx
    exact ⟨hz, hcz, hmn.1, hmx.1⟩
  refine ⟨G, fun j => Ioo (t j - η / 3) (hi j + η / 3), c, hchain, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the level links exist
    intro j
    refine (hG j).exists_isLevelLink (hnarrow j) (fun p hp h0 => ?_)
    have hh : (fun p => (G j p).2) = g j := funext (hG2 j)
    rw [hh] at h0
    rw [hG2] at hp
    have hpw : g j p ∈ Ioo (t j - 2 * η / 3) (hi j + 2 * η / 3) := by
      rw [hp]
      exact ⟨by linarith, by linarith [hthi j]⟩
    have hpc : ψ j p ∈ criticalSet W f := ((hc j).critical hf.contMDiff hpw).1.1 h0
    refine hreg j _ hpc ?_
    rw [(hc j).apply_eq _ hpw, hp]
    exact ⟨by linarith, by linarith⟩
  · -- the level links carry the level set
    intro j n L γ hL
    ext v
    simp only [Link.carrier, mem_iUnion, mem_range, mem_image, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨a, s, rfl⟩
      obtain ⟨-, h2, h3⟩ := hlift j (t j) (hnarrow j) n L γ hL a s
      exact ⟨_, h2, h3⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, s, rfl⟩ := hlevel j (t j) (hnarrow j) n L γ hL y hy
      exact ⟨a, s, ((hlift j (t j) (hnarrow j) n L γ hL a s).2.2).symm⟩
  · -- the slab charts
    intro j
    exact ⟨_, _, g j, ψ j, hc j, ⟨by linarith, by linarith [hthi j]⟩, hG2 j,
      fun p hp => hG1 j p (by rw [hp]; exact hnarrow j)⟩
  · -- the signed count of the critical points
    rw [IsSlabChain.euler]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh : (fun p => (G i.castSucc p).2) = g i.castSucc := funext (hG2 _)
    rw [hh]
    by_cases hz : z i ∈ criticalSet W f
    · rw [if_pos hz]
      obtain ⟨hcw, hcz⟩ := hc1 i hz
      have hzc : Manifold.IsCriticalPoint (𝓡∂ 2) f (ψ i.castSucc (c i)) := by
        rw [hcz]
        exact hz
      have hB := (hc i.castSucc).critical hf.contMDiff hcw
      obtain ⟨hinj, -, hsad, -⟩ := hB.2 (hf.nondegenerate _ hzc)
      rw [hcz] at hsad
      by_cases hidx : Manifold.morseIndexB (𝓡∂ 2) f (z i) = 1
      · rw [if_pos (hsad.2 hidx), if_pos hidx]
      · rw [if_neg (fun hs => hidx (hsad.1 hs)), if_neg hidx]
        rcases isMinAt_or_isMaxAt_or_isSaddleAt (hgA _).contDiff (hB.1.2 hzc) hinj with
          h1 | h1 | h1
        · rw [if_pos (Or.inl h1)]
        · rw [if_pos (Or.inr h1)]
        · exact absurd (hsad.1 h1) hidx
    · rw [if_neg hz, hc2 i hz, if_neg (fun hs => hbase _ hs.1), if_neg]
      rintro (hs | hs) <;> exact hbase _ hs.1
  · -- the maxima
    intro i hM
    have hh : (fun p => (G i.castSucc p).2) = g i.castSucc := funext (hG2 _)
    rw [hh] at hM
    obtain ⟨hz, -, -, hmx⟩ := hext i hM.1
    exact ⟨hz, hmx hM⟩
  · -- the circles of the levels are joined
    intro n L γ γ' hL hL' R hR hmax hmin' T hT
    have hCmem : ∀ j a s, ψ j (γ j a s) ∈ {y | f y = t j ∧ Φ y ∈ range (L j a)} := fun j a s => by
      obtain ⟨-, h2, h3⟩ := hlift j (t j) (hnarrow j) _ _ _ (hL j) a s
      exact ⟨h2, s, h3.symm⟩
    have hCmem' : ∀ (i : Fin m) b s, ψ i.castSucc (γ' i b s) ∈
        {y | f y = t i.succ ∧ Φ y ∈ range (L i.succ b)} := fun i b s => by
      obtain ⟨-, h2, h3⟩ := hlift i.castSucc (t i.succ) (hnarrow' i) _ _ _ (hL' i) b s
      exact ⟨h2, s, h3.symm⟩
    have hCeq : ∀ j a, {y | f y = t j ∧ Φ y ∈ range (L j a)} = range fun s => ψ j (γ j a s) := by
      intro j a
      ext y
      constructor
      · rintro ⟨hy, s, hs⟩
        obtain ⟨-, h2, h3⟩ := hlift j (t j) (hnarrow j) _ _ _ (hL j) a s
        exact ⟨s, h.injective (Prod.ext (h3.trans hs) (h2.trans hy.symm))⟩
      · rintro ⟨s, rfl⟩
        exact hCmem j a s
    have hCconn : ∀ j a, IsPreconnected {y | f y = t j ∧ Φ y ∈ range (L j a)} := by
      intro j a
      rw [hCeq]
      refine isPreconnected_range (continuous_iff_continuousAt.2 fun s => ?_)
      have h1 := (hlift j (t j) (hnarrow j) _ _ _ (hL j) a s).1
      exact ((hc j).continuousAt (by
        rw [h1]
        exact ⟨by linarith, by linarith [hthi j]⟩)).comp
        ((hL j).contDiff a).continuous.continuousAt
    have hCclosed : ∀ j a, IsClosed {y | f y = t j ∧ Φ y ∈ range (L j a)} := fun j a =>
      (isClosed_singleton.preimage hfc).inter
        (((L j).isCompact_range_component a).isClosed.preimage hΦc)
    have hCdisj : ∀ j a a', a ≠ a' → Disjoint {y | f y = t j ∧ Φ y ∈ range (L j a)}
        {y | f y = t j ∧ Φ y ∈ range (L j a')} := by
      intro j a a' hne
      rw [Set.disjoint_left]
      rintro y ⟨-, s, hs⟩ ⟨-, s', hs'⟩
      exact hne ((L j).injective' a a' s s' (hs.trans hs'.symm)).1
    have hCcover : ∀ j, f ⁻¹' {t j} ⊆ ⋃ a, {y | f y = t j ∧ Φ y ∈ range (L j a)} := by
      intro j y hy
      obtain ⟨a, s, rfl⟩ := hlevel j (t j) (hnarrow j) _ _ _ (hL j) y hy
      exact mem_iUnion.2 ⟨a, hCmem j a s⟩
    have hCcomp : ∀ j a y, y ∈ {y | f y = t j ∧ Φ y ∈ range (L j a)} →
        connectedComponentIn (f ⁻¹' {t j}) y = {y | f y = t j ∧ Φ y ∈ range (L j a)} :=
      fun j a y hy => connectedComponentIn_eq_of_disjoint_closed_cover (hCconn j) (hCclosed j)
        (fun a y hy => hy.1) (hCdisj j) (hCcover j) hy
    -- paths of the strip inside a slab, read in the bordism
    have hpath : ∀ (i : Fin m) (p q : ℝ × ℝ),
        SlabJoined (fun p => (G i.castSucc p).2) (t i.castSucc) (t i.succ) p q →
        ψ i.castSucc q ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ))
            (ψ i.castSucc p) ∧
          ψ i.castSucc p ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ))
            (ψ i.castSucc q) := by
      rintro i p q ⟨δ', hδ', hmem, h0, k', hk'⟩
      have hmem' : ∀ r ∈ Icc (0 : ℝ) 1, g i.castSucc (δ' r) ∈ Icc (t i.castSucc) (t i.succ) :=
        fun r hr => by
          rw [← hG2]
          exact hmem r hr
      have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have h1 := (hc i.castSucc).mem_connectedComponentIn_of_path (by linarith)
        (by rw [hhi i]; linarith) hδ' hmem' h01 h11
      have h2 := (hc i.castSucc).mem_connectedComponentIn_of_path (by linarith)
        (by rw [hhi i]; linarith) hδ' hmem' h11 h01
      rw [h0, hk', (hc i.castSucc).apply_add_deck] at h1 h2
      exact ⟨h1, h2⟩
    have hh : ∀ i : Fin m, (fun p => (G i.castSucc p).2) = g i.castSucc := fun i =>
      funext (hG2 _)
    refine hjoin n (fun j a => {y | f y = t j ∧ Φ y ∈ range (L j a)}) (fun j a a' haa' => ?_)
      (fun j => ?_) R (fun i a b hab => ?_) (fun i a => ?_) (fun i b => ?_) T hT
    · by_contra hne
      have h1 := hCmem j a 0
      have h2 := hCmem j a 0
      rw [show {y | f y = t j ∧ Φ y ∈ range (L j a)} = {y | f y = t j ∧ Φ y ∈ range (L j a')}
        from haa'] at h2
      exact Set.disjoint_left.1 (hCdisj j a a' hne) h1 h2
    · ext A
      simp only [mem_range, mem_ofPred_eq]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨ψ j (γ j a 0), (hCmem j a 0).1, (hCcomp j a _ (hCmem j a 0)).symm⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hCcover j hy)
        exact ⟨a, (hCcomp j a y ha).symm⟩
    · exact ⟨_, hCmem i.castSucc a 0, _, hCmem' i b 0, (hpath i _ _ (hR i a b hab)).1⟩
    · rcases hmax i a with h1 | ⟨hM, hJ⟩
      · exact Or.inl h1
      · rw [hh i] at hM
        obtain ⟨hz, hcz, -, hmx⟩ := hext i hM.1
        refine Or.inr ⟨hz, hmx hM, _, hCmem i.castSucc a 0, ?_⟩
        rw [← hcz]
        exact (hpath i _ _ hJ).2
    · rcases hmin' i b with h1 | ⟨hM, hJ⟩
      · exact Or.inl h1
      · rw [hh i] at hM
        obtain ⟨hz, hcz, hmn, -⟩ := hext i hM.1
        refine Or.inr ⟨hz, hmn hM, _, hCmem' i b 0, ?_⟩
        rw [← hcz]
        exact (hpath i _ _ hJ).2


open Knot in
/-- **The chain of slab maps of an embedded Morse surface.**  Let the connected bordism `W`
from the empty manifold to the circle be embedded in `ℝ³ × ℝ` by `Φ` and the normalised Morse
function `f`, and let the knot `k` of `ℝ³` be the boundary circle, run in the direction of the
circle.  Then there is a chain of slab maps whose first level, just above the lowest critical
point of `f`, carries a level link with one component and a diagram without crossings, all of
whose level links at the last level have one component and diagrams which are diagrams of `k`,
whose signed count of critical points is minus twice the genus of `W`, and whose level circles
are joined through the slabs. -/
theorem IsMorseEmbedding.exists_isSlabChain
    {W : BordismB (ClosedOrientedManifold.empty 1) circle} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ)
        [ConnectedSpace W.carrier]
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hk : ∀ θ : ℝ, Φ (W.outCollar (Manifold.halfLineMk 0, Circle.exp θ)) = k 0 θ) (x : W.carrier) :
    ∃ (N : ℕ) (G : Fin (N + 1) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (S : Fin (N + 1) → Set ℝ)
      (t : Fin (N + 1) → ℝ) (c : Fin N → ℝ × ℝ), IsSlabChain G S t c ∧
      (∃ (X₀ : LevelDiagram (G 0) (t 0)) (D₀ : Diagram.PlaneDiagram 1),
        (⟨X₀.n, X₀.diagram⟩ : Diagram.PlaneLevel) = ⟨1, D₀⟩ ∧ D₀.crossings = ∅) ∧
      (∀ Y : LevelDiagram (G (Fin.last N)) (t (Fin.last N)), ∃ D₁ : Diagram.PlaneDiagram 1,
        (⟨Y.n, Y.diagram⟩ : Diagram.PlaneLevel) = ⟨1, D₁⟩ ∧ D₁.IsDiagramOf k) ∧
      IsSlabChain.euler G c = -2 * (genus W (ConnectedComponents.mk x) : ℤ) ∧
      IsSlabChain.IsJoined G t c := by
  have hf := h.isMorseOn
  have hfc : Continuous f := hf.contMDiff.continuous
  -- the levels
  obtain ⟨p₀, hp₀, hmin, hlev⟩ := hf.exists_regular_levels h.injOn x
  obtain ⟨ε, hε, hbot⟩ := hf.exists_forall_crossings_eq_empty h.injOn h.contMDiff
    h.injective_mfderiv hp₀ hmin
  obtain ⟨δ, hδ, htop⟩ := h.exists_forall_isotopic_of_isLevelLink k hk
  obtain ⟨N, t, z, η, ht, ht0, htN, hη, hp₀t, htN1, hreg, hslab, heuler, hjoin⟩ :=
    hlev ε hε δ hδ
  have hp₀0 : 0 < f p₀ := (hf.mem_Ioo p₀ (hf.not_mem_boundary_of_mem_criticalSet hp₀)).1
  have hval : ∀ v : ℝ, v ∈ Icc (t 0 - η) (t (Fin.last N) + η) → ∃ y, f y = v := by
    intro v hv
    have h1 := intermediate_value_univ p₀
      (W.outCollar (Manifold.halfLineMk 0, Circle.exp 0)) hfc
    have h2 : f (W.outCollar (Manifold.halfLineMk 0, Circle.exp 0)) = 1 :=
      hf.apply_outCollar_zero _
    rw [h2] at h1
    exact h1 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨G, S, c, hchain, hlinks, hcarrier, hcharts, heuler', -, hjoined⟩ :=
    h.exists_isSlabChain_of_levels ht hη (by linarith) htN1 hval hreg hslab hjoin
  refine ⟨N, G, S, t, c, hchain, ?_, ?_, heuler'.trans heuler, hjoined⟩
  · -- the first level
    obtain ⟨n, L, γ, hL⟩ := hlinks 0
    obtain ⟨e, D₀, hD₀, hcross⟩ := hbot (t 0) ⟨by linarith, ht0⟩ n L (hcarrier 0 n L γ hL)
    exact ⟨⟨1, L.sublink e.toEmbedding, fun j => γ (e j), D₀, hL.sublink e, hD₀⟩, D₀, rfl,
      hcross⟩
  · -- the last level
    rintro ⟨n, L, γ, D, hL, hD⟩
    obtain ⟨a, b, g, ψ, hc, hab, hG2, hG1⟩ := hcharts (Fin.last N)
    obtain ⟨e, hiso⟩ := htop (t (Fin.last N)) ⟨htN, by linarith⟩ a b g ψ (G (Fin.last N)) hc hab
      hG2 hG1 n L γ hL
    have hn : n = 1 := by simpa using (Fintype.card_congr e).symm
    subst hn
    refine ⟨D, rfl, hD.of_isotopic ?_⟩
    have he : L.sublink e.toEmbedding = L := by
      ext i s
      have : e i = i := Subsingleton.elim _ _
      simp [Link.sublink, this]
    rwa [he] at hiso

end BordismB
