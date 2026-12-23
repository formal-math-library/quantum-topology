/-
The holonomy of clusters of points that follow a loop of configurations.
-/
import Canon.Lemmas.Braid.Cable.Slots
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.StrandLayer
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Order.Compact

/-!
# Clusters that follow a path of configurations

Let a path of configurations of `n` points (the companion) read a word, and let `s a` points stay
close to its point `a`, how close depending only on the companion, in a constant radial order
inside each cluster.  Then the holonomy of all these points is the cabled braid of the word
(`Braid.exists_holonomy_cluster`).  While the companion rests, a word read inside one cluster
appears as the same word moved to the slots of the cluster (`Braid.exists_readsOn_cluster`).

## Main definitions

* `Braid.clusterSlots`: the slots of the points when the clusters stand side by side.
* `Braid.IsClusterOf`, `Braid.HasInnerOrder`.
* `Braid.cableOffset`: the first slot of a cable.

## Main results

* `Braid.exists_holonomy_cluster`, `Braid.exists_readsOn_cluster`.
-/

noncomputable section

namespace Braid

open Set

variable {n M : ℕ} {s : Fin n → ℕ}

/-- The slots of the points of the clusters: the clusters stand in the slots `e`, the points
inside the cluster `a` in the order `p a`. -/
def clusterSlots (hN : ∑ a, s a = M + 1) (ν : (Σ a, Fin (s a)) ≃ Fin (M + 1))
    (e : Fin n ≃ Fin n) (p : ∀ a, Fin (s a) ≃ Fin (s a)) : Fin (M + 1) ≃ Fin (M + 1) :=
  ν.symm.trans ((Equiv.sigmaCongrRight p).trans (cableSlot s hN e))

/-- The slot of a point of a cluster. -/
theorem clusterSlots_apply (hN : ∑ a, s a = M + 1) (ν : (Σ a, Fin (s a)) ≃ Fin (M + 1))
    (e : Fin n ≃ Fin n) (p : ∀ a, Fin (s a) ≃ Fin (s a)) (x : Σ a, Fin (s a)) :
    clusterSlots hN ν e p (ν x) = cableSlot s hN e ⟨x.1, p x.1 x.2⟩ := by
  simp [clusterSlots, Equiv.sigmaCongrRight]

/-- The points `ν ⟨a, j⟩` stay `η`-close to the point `a` of the companion over the angles from
`α` to `β`, the radii being compared through `f`. -/
def IsClusterOf (ν : (Σ a, Fin (s a)) ≃ Fin (M + 1)) (f : ℝ → ℝ) (η : ℝ) (r z : Fin n → ℝ → ℝ)
    (R Z : Fin (M + 1) → ℝ → ℝ) (α β : ℝ) : Prop :=
  ∀ θ ∈ Icc α β, ∀ x : Σ a, Fin (s a),
    |f (R (ν x) θ) - r x.1 θ| < η ∧ |Z (ν x) θ - z x.1 θ| < η

/-- Inside each cluster the radii are in the strict order `p` over the angles from `α` to `β`. -/
def HasInnerOrder (ν : (Σ a, Fin (s a)) ≃ Fin (M + 1)) (p : ∀ a, Fin (s a) ≃ Fin (s a))
    (R : Fin (M + 1) → ℝ → ℝ) (α β : ℝ) : Prop :=
  ∀ θ ∈ Icc α β, ∀ (a : Fin n) (i j : Fin (s a)), p a i < p a j →
    R (ν ⟨a, j⟩) θ < R (ν ⟨a, i⟩) θ

variable {ν : (Σ a, Fin (s a)) ≃ Fin (M + 1)} {f : ℝ → ℝ} {η : ℝ} {r z : Fin n → ℝ → ℝ}
  {R Z : Fin (M + 1) → ℝ → ℝ} {α β α' β' : ℝ} {p : ∀ a, Fin (s a) ≃ Fin (s a)}

/-- Clusters over an interval are clusters over a smaller one, and for a larger tolerance. -/
theorem IsClusterOf.mono (h : IsClusterOf ν f η r z R Z α β) (hα : α ≤ α') (hβ : β' ≤ β) {η' : ℝ}
    (hη : η ≤ η') : IsClusterOf ν f η' r z R Z α' β' := fun θ hθ x =>
  ⟨(h θ ⟨hα.trans hθ.1, hθ.2.trans hβ⟩ x).1.trans_le hη,
    (h θ ⟨hα.trans hθ.1, hθ.2.trans hβ⟩ x).2.trans_le hη⟩

/-- An inner order over an interval is one over a smaller interval. -/
theorem HasInnerOrder.mono (h : HasInnerOrder ν p R α β) (hα : α ≤ α') (hβ : β' ≤ β) :
    HasInnerOrder ν p R α' β' := fun θ hθ => h θ ⟨hα.trans hθ.1, hθ.2.trans hβ⟩

/-- Finitely many functions that are continuous and positive on a closed interval have a positive
common lower bound there. -/
theorem exists_gap {ι : Type*} [Finite ι] (g : ι → ℝ → ℝ) {α β : ℝ}
    (hg : ∀ i, ContinuousOn (g i) (Icc α β)) (hpos : ∀ i, ∀ θ ∈ Icc α β, 0 < g i θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∀ θ ∈ Icc α β, δ ≤ g i θ := by
  rcases (Icc α β).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun i θ hθ => by simp [h] at hθ⟩
  · have hi : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Icc α β, δ ≤ g i θ := fun i => by
      obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn h (hg i)
      exact ⟨g i θ₀, hpos i θ₀ hθ₀, fun θ hθ => hmin hθ⟩
    choose d hd hd' using hi
    obtain ⟨δ, hδ, hδd⟩ := exists_pos_le_of_finite d hd
    exact ⟨δ, hδ, fun i θ hθ => (hδd i).trans (hd' i θ hθ)⟩

/-- Clusters of companion points whose radii differ by at least twice the tolerance are in the
same radial order. -/
theorem radius_lt_of_close (hf : MonotoneOn f (Ioi 0)) (hR : ∀ k θ, 0 < R k θ)
    (hc : IsClusterOf ν f η r z R Z α β) {θ : ℝ} (hθ : θ ∈ Icc α β) {x y : Σ a, Fin (s a)}
    (h : 2 * η ≤ r x.1 θ - r y.1 θ) : R (ν y) θ < R (ν x) θ := by
  by_contra hle
  have h1 := hf (hR (ν x) θ) (hR (ν y) θ) (not_lt.1 hle)
  have hx := (abs_lt.1 (hc θ hθ x).1).1
  have hy := (abs_lt.1 (hc θ hθ y).1).2
  linarith

/-- While the companion rests, clusters close enough to it rest side by side. -/
theorem exists_idleOn_cluster (hN : ∑ a, s a = M + 1) (ν : (Σ a, Fin (s a)) ≃ Fin (M + 1))
    (hr : ∀ a, Continuous (r a)) {e : Fin n ≃ Fin n} (hi : IdleOn r e α β) :
    ∃ η : ℝ, 0 < η ∧ ∀ (R Z : Fin (M + 1) → ℝ → ℝ) (f : ℝ → ℝ)
      (p : ∀ a, Fin (s a) ≃ Fin (s a)) (z : Fin n → ℝ → ℝ) (α' β' : ℝ), α ≤ α' → β' ≤ β →
      MonotoneOn f (Ioi 0) → (∀ k θ, 0 < R k θ) → IsClusterOf ν f η r z R Z α' β' →
      HasInnerOrder ν p R α' β' → IdleOn R (clusterSlots hN ν e p) α' β' := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap
    (fun q : {q : Fin n × Fin n // e q.1 < e q.2} => fun θ => r q.1.1 θ - r q.1.2 θ)
    (fun q => ((hr _).sub (hr _)).continuousOn)
    fun q θ hθ => sub_pos.2 (hi θ hθ _ _ q.2)
  refine ⟨δ / 2, by positivity, fun R Z f p z α' β' hα hβ hf hR hc hp θ hθ k l hkl => ?_⟩
  obtain ⟨x, rfl⟩ := ν.surjective k
  obtain ⟨y, rfl⟩ := ν.surjective l
  rw [clusterSlots_apply, clusterSlots_apply, cableSlot_lt_iff] at hkl
  rcases hkl with h | ⟨h, h'⟩
  · refine radius_lt_of_close hf hR hc hθ ?_
    linarith [hgap ⟨(x.1, y.1), h⟩ θ ⟨hα.trans hθ.1, hθ.2.trans hβ⟩]
  · obtain ⟨a, i⟩ := x
    obtain ⟨b, j⟩ := y
    obtain rfl : a = b := h
    exact hp θ hθ a i j (Fin.lt_def.2 h')

/-- The exchange of two neighbouring slots reverses the order of their occupants only. -/
theorem slots_of_inverted {e : Fin n ≃ Fin n} {i : Fin (n - 1)} {a b : Fin n} (h : e a < e b)
    (h' : e.trans (slotSwap i) b < e.trans (slotSwap i) a) :
    (e a : ℕ) = i ∧ (e b : ℕ) = i + 1 := by
  simp only [Equiv.trans_apply, slotSwap_eq_adjSwap, Fin.lt_def, adjSwap_val] at h'
  rw [Fin.lt_def] at h
  split_ifs at h' <;> omega

/-- **The holonomy of clusters is the cabled braid.**  If the companion reads the word `w`, then
all clusters that are close enough to it, with constant inner orders, have the holonomy
`cableBraid s hN w e`. -/
theorem exists_holonomy_cluster (hN : ∑ a, s a = M + 1) (ν : (Σ a, Fin (s a)) ≃ Fin (M + 1))
    (hr : ∀ a, Continuous (r a)) (hz : ∀ a, Continuous (z a)) :
    ∀ {w : List (Fin (n - 1) × Bool)} {e : Fin n ≃ Fin n} {α β : ℝ}, ReadsOn r z w e α β →
      ∃ η : ℝ, 0 < η ∧ ∀ (R Z : Fin (M + 1) → ℝ → ℝ) (f : ℝ → ℝ)
        (p : ∀ a, Fin (s a) ≃ Fin (s a)), MonotoneOn f (Ioi 0) → (∀ k θ, 0 < R k θ) →
        IsClusterOf ν f η r z R Z α β → HasInnerOrder ν p R α β →
        Holonomy R Z α β (cableBraid s hN w e)
  | [], e, α, β, h => by
    obtain ⟨η, hη, hidle⟩ := exists_idleOn_cluster hN ν hr h.2
    refine ⟨η, hη, fun R Z f p hf hR hc hp => ?_⟩
    have hI := hidle R Z f p z α β le_rfl le_rfl hf hR hc hp
    have h1 := Holonomy.piece h.1.le (IdleOn.patternOn Z hI)
    have h2 : transportAt R Z α β = 1 :=
      transport_eq_one_of_idle (e := clusterSlots hN ν e p) (hI α ⟨le_rfl, h.1.le⟩)
        (hI β ⟨h.1.le, le_rfl⟩)
    rw [h2] at h1
    exact h1
  | l :: w, e, α, β, ⟨t, u, h1, h2, h3, h4, h5, h6⟩ => by
    obtain ⟨η₁, hη₁, hidle⟩ := exists_idleOn_cluster hN ν hr h4
    obtain ⟨η₂, hη₂, hstart⟩ := exists_idleOn_cluster hN ν hr
      (show IdleOn r (e.trans (slotSwap l.1)) u u from fun θ hθ a b hab => by
        obtain rfl : θ = u := le_antisymm hθ.2 hθ.1
        exact h6.idle_start a b hab)
    obtain ⟨η₃, hη₃, hrest⟩ := exists_holonomy_cluster hN ν hr hz h6
    obtain ⟨δr, hδr, hgapr⟩ := exists_gap (fun q : {q : Fin n × Fin n // e q.1 < e q.2 ∧
        ¬((e q.1 : ℕ) = l.1 ∧ (e q.2 : ℕ) = l.1 + 1)} => fun θ => r q.1.1 θ - r q.1.2 θ)
      (α := t) (β := u) (fun q => ((hr _).sub (hr _)).continuousOn)
      fun q θ hθ => sub_pos.2 ((h5 θ hθ).1 _ _ q.2.1 q.2.2)
    obtain ⟨δz, hδz, hgapz⟩ := exists_gap (fun q : {q : Fin n × Fin n //
        (e q.1 : ℕ) = l.1 ∧ (e q.2 : ℕ) = l.1 + 1} => fun θ =>
          if l.2 then z q.1.2 θ - z q.1.1 θ else z q.1.1 θ - z q.1.2 θ)
      (α := t) (β := u) (fun q => by
        cases l.2
        · simp only [Bool.false_eq_true, if_false]
          exact ((hz _).sub (hz _)).continuousOn
        · simp only [if_true]
          exact ((hz _).sub (hz _)).continuousOn)
      fun q θ hθ => by
        have := (h5 θ hθ).2 _ _ q.2.1 q.2.2
        cases hl : l.2 <;> simp [hl] at this ⊢ <;> linarith
    refine ⟨min (min η₁ η₂) (min η₃ (min (δr / 2) (δz / 2))), by positivity,
      fun R Z f p hf hR hc hp => ?_⟩
    have htu := h2.le
    have hu := h6.lt.le
    set η := min (min η₁ η₂) (min η₃ (min (δr / 2) (δz / 2))) with hηdef
    have hmid : IsClusterOf ν f η r z R Z t u := hc.mono h1.le hu le_rfl
    have hIt := hidle R Z f p z α t le_rfl le_rfl hf hR
      (hc.mono le_rfl (htu.trans hu) ((min_le_left _ _).trans (min_le_left _ _)))
      (hp.mono le_rfl (htu.trans hu))
    have hIu := hstart R Z f p z u u le_rfl le_rfl hf hR
      (hc.mono (h1.le.trans htu) hu ((min_le_left _ _).trans (min_le_right _ _)))
      (hp.mono (h1.le.trans htu) hu)
    have hrec := hrest R Z f p hf hR
      (hc.mono (h1.le.trans htu) le_rfl ((min_le_right _ _).trans (min_le_left _ _)))
      (hp.mono (h1.le.trans htu) le_rfl)
    have hη_r : 2 * η ≤ δr := by
      have : η ≤ δr / 2 :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      linarith
    have hη_z : 2 * η ≤ δz := by
      have : η ≤ δz / 2 :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      linarith
    -- two points of the clusters that exchange their slots are ordered by height
    have hzlt : ∀ θ ∈ Icc t u, ∀ x y : Σ a, Fin (s a), (e x.1 : ℕ) = l.1 →
        (e y.1 : ℕ) = l.1 + 1 →
        if l.2 then Z (ν x) θ < Z (ν y) θ else Z (ν y) θ < Z (ν x) θ := by
      intro θ hθ x y hx hy
      have hg := hgapz ⟨(x.1, y.1), hx, hy⟩ θ hθ
      have e1 := abs_lt.1 (hmid θ hθ x).2
      have e2 := abs_lt.1 (hmid θ hθ y).2
      cases hl : l.2 <;> simp [hl] at hg ⊢ <;> linarith
    have hpat : PatternOn R Z t u := by
      intro θ hθ θ' hθ' k k' hkk
      obtain ⟨x, rfl⟩ := ν.surjective k
      obtain ⟨y, rfl⟩ := ν.surjective k'
      have key : ∀ x y : Σ a, Fin (s a), e x.1 < e y.1 ∨ x.1 = y.1 →
          (x ≠ y) →
          0 < (R (ν x) θ - R (ν y) θ) * (R (ν x) θ' - R (ν y) θ') ∨
            0 < (Z (ν x) θ - Z (ν y) θ) * (Z (ν x) θ' - Z (ν y) θ') := by
        intro x y hxy hne
        rcases hxy with hlt | heq
        · by_cases hcr : (e x.1 : ℕ) = l.1 ∧ (e y.1 : ℕ) = l.1 + 1
          · right
            have a1 := hzlt θ hθ x y hcr.1 hcr.2
            have a2 := hzlt θ' hθ' x y hcr.1 hcr.2
            cases hl : l.2 <;> simp [hl] at a1 a2 <;> nlinarith
          · left
            have a1 := radius_lt_of_close hf hR hmid hθ
              (hη_r.trans (hgapr ⟨(x.1, y.1), hlt, hcr⟩ θ hθ))
            have a2 := radius_lt_of_close hf hR hmid hθ'
              (hη_r.trans (hgapr ⟨(x.1, y.1), hlt, hcr⟩ θ' hθ'))
            nlinarith
        · left
          obtain ⟨a, i⟩ := x
          obtain ⟨b, j⟩ := y
          obtain rfl : a = b := heq
          have hθ₁ : ∀ {φ}, φ ∈ Icc t u → φ ∈ Icc α β := fun hφ =>
            ⟨h1.le.trans hφ.1, hφ.2.trans hu⟩
          rcases lt_or_gt_of_ne (fun h => hne (by rw [(p a).injective h]) : p a i ≠ p a j) with
            h | h
          · have a1 := hp θ (hθ₁ hθ) a i j h
            have a2 := hp θ' (hθ₁ hθ') a i j h
            nlinarith
          · have a1 := hp θ (hθ₁ hθ) a j i h
            have a2 := hp θ' (hθ₁ hθ') a j i h
            nlinarith
      have hne : x ≠ y := fun h => hkk (h ▸ rfl)
      rcases lt_trichotomy (e x.1) (e y.1) with h | h | h
      · exact key x y (Or.inl h) hne
      · exact key x y (Or.inr (e.injective h)) hne
      · refine (key y x (Or.inl h) hne.symm).imp (fun h => ?_) (fun h => ?_) <;> linarith
    have hcross : Holonomy R Z t u (cableStep s hN e l) := by
      have h7 := Holonomy.piece htu hpat
      have hcomp : ∀ e₁ e₂ : Fin n ≃ Fin n,
          (clusterSlots hN ν e₁ p).symm.trans (clusterSlots hN ν e₂ p) =
            (cableSlot s hN e₁).symm.trans (cableSlot s hN e₂) := fun e₁ e₂ =>
        Equiv.ext fun k => by simp [clusterSlots]
      have hinv : ∀ k k', clusterSlots hN ν e p k < clusterSlots hN ν e p k' →
          clusterSlots hN ν (e.trans (slotSwap l.1)) p k' <
            clusterSlots hN ν (e.trans (slotSwap l.1)) p k →
          if l.2 then Z k t < Z k' t else Z k' t < Z k t := by
        intro k k' hlt hgt
        obtain ⟨x, rfl⟩ := ν.surjective k
        obtain ⟨y, rfl⟩ := ν.surjective k'
        rw [clusterSlots_apply, clusterSlots_apply, cableSlot_lt_iff] at hlt hgt
        rcases hlt with hlt | ⟨heq, hlt⟩
        · rcases hgt with hgt | ⟨heq, -⟩
          · obtain ⟨hx, hy⟩ := slots_of_inverted hlt hgt
            exact hzlt t ⟨le_rfl, htu⟩ x y hx hy
          · exact absurd hlt (by simp only at heq; rw [heq]; exact lt_irrefl _)
        · rcases hgt with hgt | ⟨-, hgt⟩
          · exact absurd hgt (by simp only at heq; rw [heq]; exact lt_irrefl _)
          · simp only at hgt hlt
            omega
      have hval : transportAt R Z t u = cableStep s hN e l := by
        unfold transportAt cableStep
        cases hl : l.2
        · simp only [cond_false]
          rw [← hcomp]
          exact transport_eq_positivePermBraid_inv (hIt t ⟨h1.le, le_rfl⟩)
            (hIu u ⟨le_rfl, le_rfl⟩) fun k k' a b => by simpa [hl] using hinv k k' a b
        · simp only [cond_true]
          rw [← hcomp]
          exact transport_eq_positivePermBraid (hIt t ⟨h1.le, le_rfl⟩)
            (hIu u ⟨le_rfl, le_rfl⟩) fun k k' a b => by simpa [hl] using hinv k k' a b
      rwa [hval] at h7
    have hpre : Holonomy R Z α t 1 := by
      have h7 := Holonomy.piece h1.le (IdleOn.patternOn Z hIt)
      have h8 : transportAt R Z α t = 1 :=
        transport_eq_one_of_idle (e := clusterSlots hN ν e p) (hIt α ⟨le_rfl, h1.le⟩)
          (hIt t ⟨h1.le, le_rfl⟩)
      rwa [h8] at h7
    have h9 := (hpre.trans hcross).trans hrec
    rw [one_mul] at h9
    exact h9

/-! ### A word read inside one cluster -/

/-- The first slot of the cable `a`. -/
def cableOffset (s : Fin n → ℕ) (e : Fin n ≃ Fin n) (a : Fin n) : ℕ :=
  ∑ k : Fin (e a : ℕ), s (e.symm (Fin.castLE (e a).isLt.le k))

/-- The strand `j` of a cable is in the `j`-th slot from its first one. -/
theorem cableSlot_val {N : ℕ} (hN : ∑ a, s a = N) (e : Fin n ≃ Fin n) (a : Fin n) (j : Fin (s a)) :
    (cableSlot s hN e ⟨a, j⟩ : ℕ) = cableOffset s e a + j := by
  generalize hx : (⟨a, j⟩ : Σ a, Fin (s a)) = x
  obtain ⟨⟨k, i⟩, rfl⟩ := (Equiv.sigmaCongrLeft (β := fun a => Fin (s a)) e.symm).surjective x
  simp only [Equiv.sigmaCongrLeft, Equiv.coe_fn_mk, Sigma.mk.inj_iff] at hx
  obtain ⟨rfl, hj⟩ := hx
  obtain rfl := eq_of_heq hj
  simp only [cableSlot, Equiv.trans_apply, Equiv.symm_apply_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply, cableOffset]
  have key : ∀ (p q : Fin n), p = q → ∀ (hp : (p : ℕ) ≤ n) (hq : (q : ℕ) ≤ n),
      (∑ x : Fin (p : ℕ), s (e.symm (Fin.castLE hp x))) + (j : ℕ) =
        (∑ x : Fin (q : ℕ), s (e.symm (Fin.castLE hq x))) + j := by
    rintro p _ rfl _ _
    rfl
  exact key _ _ (e.apply_symm_apply k).symm _ _

/-- A cable lies among the slots. -/
theorem cableOffset_add_le {N : ℕ} (hN : ∑ a, s a = N) (e : Fin n ≃ Fin n) (a : Fin n) :
    cableOffset s e a + s a ≤ N := by
  rcases Nat.eq_zero_or_pos (s a) with h | h
  · rw [h, add_zero, ← hN, cableOffset, ← Equiv.sum_comp e.symm s]
    calc ∑ k : Fin (e a : ℕ), s (e.symm (Fin.castLE (e a).isLt.le k))
        = ∑ k ∈ Finset.univ.map (Fin.castLEEmb (e a).isLt.le), s (e.symm k) := by
          simp [Finset.sum_map]
      _ ≤ ∑ k, s (e.symm k) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · have := cableSlot_val hN e a ⟨s a - 1, by omega⟩
    have := (cableSlot s hN e ⟨a, ⟨s a - 1, by omega⟩⟩).isLt
    simp only at *
    omega

/-- A letter inside a cluster exchanges two slots of the cluster. -/
theorem clusterSlots_trans_shiftLetter (hN : ∑ a, s a = M + 1)
    (ν : (Σ a, Fin (s a)) ≃ Fin (M + 1)) (e : Fin n ≃ Fin n) (p : ∀ a, Fin (s a) ≃ Fin (s a))
    (a : Fin n) (l : Fin (s a - 1) × Bool) :
    (clusterSlots hN ν e p).trans (slotSwap
        (shiftLetter (cableOffset s e a) (cableOffset_add_le hN e a) l).1) =
      clusterSlots hN ν e (Function.update p a ((p a).trans (slotSwap l.1))) := by
  refine Equiv.ext fun k => ?_
  obtain ⟨⟨b, j⟩, rfl⟩ := ν.surjective k
  rw [Equiv.trans_apply, clusterSlots_apply, clusterSlots_apply, slotSwap_eq_adjSwap]
  apply Fin.ext
  simp only [adjSwap_val, shiftLetter]
  by_cases hb : b = a
  · subst hb
    simp only [Function.update_self, Equiv.trans_apply, slotSwap_eq_adjSwap, cableSlot_val,
      adjSwap_val]
    split_ifs <;> omega
  · simp only [Function.update_of_ne hb]
    have hout : ∀ i : Fin (s a), (cableSlot s hN e ⟨b, p b j⟩ : ℕ) ≠ cableOffset s e a + i :=
      fun i h => hb (congrArg Sigma.fst ((cableSlot s hN e).injective
        (Fin.ext (h.trans (cableSlot_val hN e a i).symm))))
    have hl := l.1.isLt
    have h0 := hout ⟨l.1, by omega⟩
    have h1 := hout ⟨l.1 + 1, by omega⟩
    simp only at h0 h1
    split_ifs <;> omega

/-- **A word inside a cluster.**  While the companion rests, a word read inside one cluster, the
others keeping their inner order, is read by all points in the slots of that cluster. -/
theorem exists_readsOn_cluster (hN : ∑ a, s a = M + 1) (ν : (Σ a, Fin (s a)) ≃ Fin (M + 1))
    (hr : ∀ a, Continuous (r a)) {e : Fin n ≃ Fin n} {α β : ℝ} (hi : IdleOn r e α β) :
    ∃ η : ℝ, 0 < η ∧ ∀ (R Z : Fin (M + 1) → ℝ → ℝ) (f : ℝ → ℝ) (a : Fin n)
      (u : List (Fin (s a - 1) × Bool)) (p : ∀ a, Fin (s a) ≃ Fin (s a)) (α' β' : ℝ),
      α ≤ α' → β' ≤ β →
      MonotoneOn f (Ioi 0) → (∀ k θ, 0 < R k θ) → IsClusterOf ν f η r z R Z α' β' →
      (∀ θ ∈ Icc α' β', ∀ b, b ≠ a → ∀ i j, p b i < p b j → R (ν ⟨b, j⟩) θ < R (ν ⟨b, i⟩) θ) →
      ReadsOn (fun j θ => R (ν ⟨a, j⟩) θ) (fun j θ => Z (ν ⟨a, j⟩) θ) u (p a) α' β' →
      ReadsOn R Z (u.map (shiftLetter (cableOffset s e a) (cableOffset_add_le hN e a)))
        (clusterSlots hN ν e p) α' β' := by
  obtain ⟨η, hη, hidle⟩ := exists_idleOn_cluster hN ν hr hi
  obtain ⟨δ, hδ, hgap⟩ := exists_gap
    (fun q : {q : Fin n × Fin n // e q.1 < e q.2} => fun θ => r q.1.1 θ - r q.1.2 θ)
    (fun q => ((hr _).sub (hr _)).continuousOn)
    fun q θ hθ => sub_pos.2 (hi θ hθ _ _ q.2)
  refine ⟨min η (δ / 2), lt_min hη (by linarith), fun R Z f a u => ?_⟩
  induction u with
  | nil =>
    intro p α' β' hα hβ hf hR hc hp hread
    refine ⟨hread.1, hidle R Z f p z α' β' hα hβ hf hR (hc.mono le_rfl le_rfl (min_le_left _ _))
      fun θ hθ b i j hij => ?_⟩
    by_cases hb : b = a
    · subst hb
      exact hread.2 θ hθ i j hij
    · exact hp θ hθ b hb i j hij
  | cons l u ih =>
    intro p α' β' hα hβ hf hR hc hp hread
    obtain ⟨t, v, h1, h2, h3, h4, h5, h6⟩ := hread
    have hv := h6.lt.le
    have hI : ∀ c d, α' ≤ c → d ≤ β' →
        IdleOn (fun j θ => R (ν ⟨a, j⟩) θ) (p a) c d →
        IdleOn R (clusterSlots hN ν e p) c d := fun c d hc' hd hia =>
      hidle R Z f p z c d (hα.trans hc') (hd.trans hβ) hf hR
        (hc.mono hc' hd (min_le_left _ _)) fun θ hθ b i j hij => by
          by_cases hb : b = a
          · subst hb
            exact hia θ hθ i j hij
          · exact hp θ ⟨hc'.trans hθ.1, hθ.2.trans hd⟩ b hb i j hij
    refine ⟨t, v, h1, h2, h3, hI α' t le_rfl (h2.le.trans hv) h4, fun θ hθ => ?_, ?_⟩
    · have hθ' : θ ∈ Icc α' β' := ⟨h1.le.trans hθ.1, hθ.2.trans hv⟩
      refine ⟨fun k k' hlt hn => ?_, fun k k' hk hk' => ?_⟩
      · obtain ⟨x, rfl⟩ := ν.surjective k
        obtain ⟨y, rfl⟩ := ν.surjective k'
        rw [clusterSlots_apply, clusterSlots_apply] at hn
        rw [clusterSlots_apply, clusterSlots_apply, cableSlot_lt_iff] at hlt
        rcases hlt with h | ⟨h, h'⟩
        · refine radius_lt_of_close hf hR hc hθ' ?_
          have := hgap ⟨(x.1, y.1), h⟩ θ ⟨hα.trans hθ'.1, hθ'.2.trans hβ⟩
          have := min_le_right η (δ / 2)
          linarith
        · obtain ⟨b, i⟩ := x
          obtain ⟨b', j⟩ := y
          obtain rfl : b = b' := h
          by_cases hb : b = a
          · subst hb
            refine (h5 θ hθ).1 i j (Fin.lt_def.2 h') fun hij => hn ?_
            simp only [cableSlot_val, shiftLetter]
            omega
          · exact hp θ hθ' b hb i j (Fin.lt_def.2 h')
      · obtain ⟨⟨b, i⟩, rfl⟩ := ν.surjective k
        obtain ⟨⟨b', j⟩, rfl⟩ := ν.surjective k'
        rw [clusterSlots_apply] at hk hk'
        simp only [shiftLetter] at hk hk'
        have hl := l.1.isLt
        have e1 : (⟨b, p b i⟩ : Σ a, Fin (s a)) = ⟨a, ⟨l.1, by omega⟩⟩ :=
          (cableSlot s hN e).injective (Fin.ext
            (hk.trans (cableSlot_val hN e a ⟨l.1, by omega⟩).symm))
        have e2 : (⟨b', p b' j⟩ : Σ a, Fin (s a)) = ⟨a, ⟨l.1 + 1, by omega⟩⟩ :=
          (cableSlot s hN e).injective (Fin.ext (hk'.trans
            ((Nat.add_assoc _ _ _).trans (cableSlot_val hN e a ⟨l.1 + 1, by omega⟩).symm)))
        obtain ⟨rfl, e1⟩ := Sigma.mk.inj_iff.1 e1
        obtain ⟨rfl, e2⟩ := Sigma.mk.inj_iff.1 e2
        exact (h5 θ hθ).2 i j (congrArg Fin.val (eq_of_heq e1))
          (congrArg Fin.val (eq_of_heq e2))
    · rw [clusterSlots_trans_shiftLetter]
      refine ih _ v β' (hα.trans (h1.le.trans h2.le)) hβ hf hR
        (hc.mono (h1.le.trans h2.le) le_rfl le_rfl) (fun θ hθ b hb i j hij => ?_) ?_
      · rw [Function.update_of_ne hb] at hij
        exact hp θ ⟨(h1.le.trans h2.le).trans hθ.1, hθ.2⟩ b hb i j hij
      · rw [Function.update_self]
        exact h6

end Braid
