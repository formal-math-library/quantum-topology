/-
Tests for `Canon.Knot.HopfChain`.
-/
import Canon.Knot.HopfChain
import Canon.Lemmas.Knot.HopfChainWitness
import Canon.Knot.SplitLink.Sanity
import Canon.Knot.Standard.Sanity
import Canon.Lemmas.Knot.LinkSumCard
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.HopfWithCircleLinking
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.ConnectedSumUnique

/-!
# Tests for Hopf chains

* Examples: the Hopf link with any orientations, its mirror image, and a chain of three circles,
  the connected sum of two Hopf links.
* Values: a Hopf chain has at least two components, and with two it is the Hopf link.
* Properties: invariance under equivalence of unoriented links, closure under connected sums; all
  components are unknots, and each has nonzero linking number with another one.
* Property: Hopf chains are non-split.
* Non-examples: knots, trivial links, the Hopf link with a distant circle, and links with a
  trefoil component.
-/

namespace Knot

open scoped Manifold ContDiff

namespace Link

namespace HopfChainSanity

open Standard.Sanity

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-! ### Examples -/

/-- Example. The Hopf link is a Hopf chain. -/
theorem isHopfChain_hopfLink : hopfLink.IsHopfChain :=
  .hopf (UnorientedEquivalent.refl _)

/-- Example. The Hopf link with any orientations of its components is a Hopf chain. -/
theorem isHopfChain_reorient_hopfLink (ε : Fin 2 → Bool) :
    (hopfLink.reorient ε).IsHopfChain :=
  .hopf (unorientedEquivalent_reorient hopfLink ε).symm

/-- Example. The mirror image of the Hopf link, with linking number `1`, is a Hopf chain. -/
theorem isHopfChain_mirror_hopfLink : hopfLink.mirror.IsHopfChain := by
  rw [mirror_hopfLink]
  exact isHopfChain_reorient_hopfLink _

/-- Example. The chain of three circles is a Hopf chain: it is a connected sum of two links
isotopic to the Hopf link. -/
theorem isHopfChain_chain : HopfChainWitness.chain.IsHopfChain :=
  .connectedSum (.hopf (HopfChainWitness.pair_isotopic_hopfLink _ _ _).equivalent.unorientedEquivalent)
    (.hopf (HopfChainWitness.pair_isotopic_hopfLink _ _ _).equivalent.unorientedEquivalent)
    HopfChainWitness.chain_isConnectedSum (UnorientedEquivalent.refl _)

/-! ### Closure properties -/

/-- Property. Equivalent unoriented links are Hopf chains together. -/
theorem isHopfChain_of_unorientedEquivalent (h : L.IsHopfChain)
    (e : L.UnorientedEquivalent L') : L'.IsHopfChain := by
  cases h with
  | hopf h => exact .hopf (e.symm.trans h)
  | connectedSum h₁ h₂ hs h => exact .connectedSum h₁ h₂ hs (h.trans e)

/-- Property. A connected sum of two Hopf chains is a Hopf chain. -/
theorem isHopfChain_of_isConnectedSum {n₁ n₂ : ℕ}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    (h₁ : L₁.IsHopfChain) (h₂ : L₂.IsHopfChain) (hs : L₁.IsConnectedSum L₂ L) : L.IsHopfChain :=
  .connectedSum h₁ h₂ hs (UnorientedEquivalent.refl _)

/-! ### Numbers of components -/

/-- Value. A Hopf chain has at least two components. -/
theorem two_le (h : L.IsHopfChain) : 2 ≤ n := by
  induction h with
  | hopf _ => exact le_rfl
  | connectedSum _ _ hs _ ih₁ ih₂ =>
    have := hs.card_eq
    omega

/-- Value. With two components the Hopf chains are exactly the links equivalent to the Hopf
link. -/
theorem isHopfChain_two_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    K.IsHopfChain ↔ K.UnorientedEquivalent hopfLink := by
  refine ⟨fun h => ?_, .hopf⟩
  cases h with
  | hopf h => exact h
  | connectedSum h₁ h₂ hs _ =>
    have := hs.card_eq
    have := two_le h₁
    have := two_le h₂
    omega

/-- Non-example. No knot is a Hopf chain. -/
theorem not_isHopfChain_knot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬K.IsHopfChain := fun h => absurd (two_le h) (by decide)

/-- Non-example. The trivial link with two components is not a Hopf chain. -/
theorem not_isHopfChain_unlink_two : ¬(unlink 2).IsHopfChain := fun h =>
  SplitLinkSanity.hopfLink_not_unorientedEquivalent_unlink ((isHopfChain_two_iff _).1 h).symm

/-! ### Components -/

/-- Unknottedness of all components passes to equivalent unoriented links. -/
theorem forall_isUnknot_component_of_unorientedEquivalent (e : L.UnorientedEquivalent L')
    (h : ∀ i, (L.component i).IsUnknot) : ∀ i, (L'.component i).IsUnknot := by
  obtain ⟨σ, ε, e⟩ := e
  intro i
  refine (isUnknot_congr (e.component i)).1 ?_
  have h' : (L.component (σ i)).UnorientedEquivalent (((L.reindex σ).reorient ε).component i) := by
    convert unorientedEquivalent_reorient (L.component (σ i)) fun _ => ε i using 1
    exact Link.ext fun _ _ => rfl
  exact (isUnknot_iff_unorientedEquivalent _).2
    (h'.symm.trans ((isUnknot_iff_unorientedEquivalent _).1 (h (σ i))))

/-- A component of a connected sum is an unknot when all components of the two summands are. -/
theorem forall_isUnknot_component_of_isConnectedSum {n₁ n₂ : ℕ}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    (hs : L₁.IsConnectedSum L₂ L) (h₁ : ∀ i, (L₁.component i).IsUnknot)
    (h₂ : ∀ i, (L₂.component i).IsUnknot) : ∀ i, (L.component i).IsUnknot := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, g₁, g₂, g, hp, -, -, hall⟩ := hs
  intro k
  refine (isUnknot_congr (g.component k)).1 ?_
  by_cases hk : k = i
  · subst hk
    have hc : Knot.IsConnectedSum (l₁.component i₁) (l₂.component i₂) (l.component k) :=
      ⟨_, _, _, .refl _, .refl _, .refl _, hp⟩
    have hc' : Knot.IsConnectedSum unknot unknot (l.component k) :=
      hc.congr ((g₁.component i₁).trans (h₁ i₁)) ((g₂.component i₂).trans (h₂ i₂)) (.refl _)
    exact (isConnectedSum_unknot_right_iff.1 hc').symm
  · rcases hall k hk with ⟨j, -, e⟩ | ⟨j, -, e⟩
    · have e' : l.component k = l₁.component j := Link.ext fun _ t => (congrFun e t).symm
      rw [e']
      exact (g₁.component j).trans (h₁ j)
    · have e' : l.component k = l₂.component j := Link.ext fun _ t => (congrFun e t).symm
      rw [e']
      exact (g₂.component j).trans (h₂ j)

/-- Property. Every component of a Hopf chain is an unknot. -/
theorem isUnknot_component (h : L.IsHopfChain) : ∀ i, (L.component i).IsUnknot := by
  induction h with
  | hopf h =>
    exact forall_isUnknot_component_of_unorientedEquivalent h.symm isUnknot_component_hopfLink
  | connectedSum _ _ hs he ih₁ ih₂ =>
    exact forall_isUnknot_component_of_unorientedEquivalent he
      (forall_isUnknot_component_of_isConnectedSum hs ih₁ ih₂)

/-- Non-example. A link with a component isotopic to the left trefoil is not a Hopf chain: a
connected sum of a Hopf link and a trefoil is not one. -/
theorem not_isHopfChain_of_leftTrefoil_component (i : Fin n)
    (hi : (L.component i).IsotopicB leftTrefoil) : ¬L.IsHopfChain := fun h =>
  leftTrefoil_not_isUnknot ((isUnknot_congr hi).1 (isUnknot_component h i))

/-! ### Linking numbers -/

/-- Two closed curves that differ only inside one closed half-space of the plane `x = 0` have the
same linking integral with a closed curve of the opposite open half-space. -/
theorem linkingIntegral_eq_of_halfSpace {a b c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (pa : Function.Periodic a (2 * Real.pi)) (pb : Function.Periodic b (2 * Real.pi))
    (pc : Function.Periodic c (2 * Real.pi)) (e : ℝ) (hac : ∀ s t, a s ≠ c t)
    (hab : ∀ s, a s = b s ∨ 0 ≤ e * a s 0 ∧ 0 ≤ e * b s 0) (hc0 : ∀ t, e * c t 0 < 0) :
    linkingIntegral a c = linkingIntegral b c := by
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => (1 - Real.smoothTransition u) • a s + Real.smoothTransition u • b s)
    (g₂ := fun _ t => c t)
    ((((contDiff_const.sub hφ).smul (ha.comp contDiff_snd)).add
      (hφ.smul (hb.comp contDiff_snd))).of_le h2)
    ((hc.comp contDiff_snd).of_le h2)
    (fun u s => by show _ = _; simp [pa s, pb s]) (fun _ => pc)
    (fun u s t h => by
      rcases hab s with hs | ⟨h₁, h₂⟩
      · apply hac s t
        rw [← h, ← hs, ← add_smul]
        simp
      · have hx := congrArg (fun p => e * p 0) h
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx
        have := hc0 t
        nlinarith [mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one u)) h₁,
          mul_nonneg (Real.smoothTransition.nonneg u) h₂]) 0 1
  simpa using this

/-- The property that each component has nonzero linking number with another one passes to
equivalent unoriented links. -/
theorem forall_exists_linked_of_unorientedEquivalent (e : L.UnorientedEquivalent L')
    (h : ∀ a, ∃ b, L.linkingNumber a b ≠ 0) : ∀ a, ∃ b, L'.linkingNumber a b ≠ 0 := by
  obtain ⟨σ, ε, e⟩ := e
  intro a
  obtain ⟨b, hb⟩ := h (σ a)
  refine ⟨σ.symm b, ?_⟩
  rw [← e.linkingNumber_eq, linkingNumber_reorient, linkingNumber_reindex, Equiv.apply_symm_apply]
  cases ε a <;> cases ε (σ.symm b) <;> simpa using hb

/-- In a connected sum the components of each summand go to components of the sum with the same
linking numbers, the two joined components to one, and every component is reached. -/
theorem exists_components_of_isConnectedSum {n₁ n₂ : ℕ}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    (hs : L₁.IsConnectedSum L₂ L) :
    ∃ (φ₁ : Fin n₁ → Fin n) (φ₂ : Fin n₂ → Fin n) (i₁ : Fin n₁) (i₂ : Fin n₂),
      φ₁ i₁ = φ₂ i₂ ∧
      (∀ x y, L₁.linkingNumber x y ≠ 0 → L.linkingNumber (φ₁ x) (φ₁ y) ≠ 0) ∧
      (∀ x y, L₂.linkingNumber x y ≠ 0 → L.linkingNumber (φ₂ x) (φ₂ y) ≠ 0) ∧
      ∀ a, (∃ x, φ₁ x = a) ∨ ∃ x, φ₂ x = a := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, g₁, g₂, g, hp, hl, hr, hall⟩ := hs
  simp only [← g₁.linkingNumber_eq, ← g₂.linkingNumber_eq, ← g.linkingNumber_eq]
  obtain ⟨hc₁, hc₂, hpos, hneg⟩ := hp
  have eq₁ : ∀ j, j ≠ i₁ → ∀ j', j' ≠ i → l j' = l₁ j →
      l.linkingNumber i j' = l₁.linkingNumber i₁ j := by
    intro j hj j' hj' e
    rw [linkingNumber_of_ne _ (Ne.symm hj'), linkingNumber_of_ne _ (Ne.symm hj), e,
      linkingIntegral_eq_of_halfSpace (l.contDiff i) (l₁.contDiff i₁) (l₁.contDiff j)
        (l.periodic i) (l₁.periodic i₁) (l₁.periodic j) 1
        (fun s t he => Ne.symm hj' (l.injective (he.trans (congrFun e t).symm)).1) ?_
        fun t => by simpa using (hl j hj).1 t]
    intro s
    rcases le_or_gt (Real.cos s) 0 with hs | hs
    · exact Or.inl (hneg s hs)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [one_mul, hpos s hs.le]
        exact (hc₂.apply_zero_pos hs).le
      · rw [one_mul, hc₁.eq_circle hs.le]
        simpa using hs.le
  have eq₂ : ∀ j, j ≠ i₂ → ∀ j', j' ≠ i → l j' = l₂ j →
      l.linkingNumber i j' = l₂.linkingNumber i₂ j := by
    intro j hj j' hj' e
    rw [linkingNumber_of_ne _ (Ne.symm hj'), linkingNumber_of_ne _ (Ne.symm hj), e,
      linkingIntegral_eq_of_halfSpace (l.contDiff i) (l₂.contDiff i₂) (l₂.contDiff j)
        (l.periodic i) (l₂.periodic i₂) (l₂.periodic j) (-1)
        (fun s t he => Ne.symm hj' (l.injective (he.trans (congrFun e t).symm)).1) ?_
        fun t => by simpa using (hr j hj).1 t]
    intro s
    rcases le_or_gt 0 (Real.cos s) with hs | hs
    · exact Or.inl (hpos s hs)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [neg_one_mul, hneg s hs.le]
        linarith [hc₁.apply_zero_neg hs]
      · rw [neg_one_mul, hc₂.eq_circle hs.le]
        simpa using hs.le
  classical
  have key : ∀ {m : ℕ} (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (i' : Fin m),
      (∀ j, j ≠ i' → ∃ j', j' ≠ i ∧ l j' = k j) →
      (∀ j, j ≠ i' → ∀ j', j' ≠ i → l j' = k j → l.linkingNumber i j' = k.linkingNumber i' j) →
      ∃ φ : Fin m → Fin n, φ i' = i ∧
        (∀ x y, k.linkingNumber x y ≠ 0 → l.linkingNumber (φ x) (φ y) ≠ 0) ∧
        ∀ a, a ≠ i → ∀ j, j ≠ i' → k j = l a → φ j = a := by
    intro m k i' hk heq
    choose f hf using hk
    refine ⟨fun x => if hx : x = i' then i else f x hx, by simp, ?_, ?_⟩
    · intro x y hxy
      have hne : x ≠ y := fun h => hxy (by simp [h])
      by_cases hx : x = i'
      · have hy : y ≠ i' := fun h => hne (hx.trans h.symm)
        simp only [hx, hy, dite_true, dite_false]
        rw [heq y hy _ (hf y hy).1 (hf y hy).2]
        exact hx ▸ hxy
      · by_cases hy : y = i'
        · simp only [hx, hy, dite_true, dite_false]
          rw [linkingNumber_symm, heq x hx _ (hf x hx).1 (hf x hx).2, linkingNumber_symm]
          exact hy ▸ hxy
        · simp only [hx, hy, dite_false]
          have hff : f x hx ≠ f y hy := fun h => hne
            (k.injective (congrFun ((hf x hx).2.symm.trans ((congrArg l h).trans (hf y hy).2)) 0)).1
          rw [linkingNumber_of_ne _ hff, (hf x hx).2, (hf y hy).2, ← linkingNumber_of_ne _ hne]
          exact hxy
    · intro a _ j hj e
      simp only [hj, dite_false]
      exact (l.injective (congrFun ((hf j hj).2.trans e) 0)).1
  obtain ⟨φ₁, hφ₁, he₁, hsur₁⟩ := key l₁ i₁ (fun j hj => (hl j hj).2) eq₁
  obtain ⟨φ₂, hφ₂, he₂, hsur₂⟩ := key l₂ i₂ (fun j hj => (hr j hj).2) eq₂
  refine ⟨φ₁, φ₂, i₁, i₂, hφ₁.trans hφ₂.symm, he₁, he₂, fun a => ?_⟩
  by_cases ha : a = i
  · exact Or.inl ⟨i₁, hφ₁.trans ha.symm⟩
  · rcases hall a ha with ⟨j, hj, e⟩ | ⟨j, hj, e⟩
    · exact Or.inl ⟨j, hsur₁ a ha j hj e⟩
    · exact Or.inr ⟨j, hsur₂ a ha j hj e⟩

/-- In a connected sum of two links in each of which every component is linked with another one,
every component is linked with another one. -/
theorem forall_exists_linked_of_isConnectedSum {n₁ n₂ : ℕ}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    (hs : L₁.IsConnectedSum L₂ L) (h₁ : ∀ a, ∃ b, L₁.linkingNumber a b ≠ 0)
    (h₂ : ∀ a, ∃ b, L₂.linkingNumber a b ≠ 0) : ∀ a, ∃ b, L.linkingNumber a b ≠ 0 := by
  obtain ⟨φ₁, φ₂, -, -, -, he₁, he₂, hall⟩ := exists_components_of_isConnectedSum hs
  intro a
  rcases hall a with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact (h₁ x).elim fun y hy => ⟨φ₁ y, he₁ x y hy⟩
  · exact (h₂ x).elim fun y hy => ⟨φ₂ y, he₂ x y hy⟩

/-- The linking graph of a Hopf chain is connected: any two components are joined by a sequence
of components in which neighbours have nonzero linking number. -/
theorem reflTransGen_linked (h : L.IsHopfChain) : ∀ a b,
    Relation.ReflTransGen (fun x y => L.linkingNumber x y ≠ 0) a b := by
  induction h with
  | hopf h =>
    obtain ⟨σ, ε, e⟩ := h.symm
    intro a b
    by_cases hab : a = b
    · exact hab ▸ .refl
    · refine .single ?_
      rw [← e.linkingNumber_eq, linkingNumber_reorient, linkingNumber_reindex,
        linkingNumber_hopfLink fun h => hab (σ.injective h)]
      cases ε a <;> cases ε b <;> simp
  | @connectedSum _ _ _ _ _ M _ _ _ hs he ih₁ ih₂ =>
    obtain ⟨φ₁, φ₂, i₁, i₂, hi, he₁, he₂, hall⟩ := exists_components_of_isConnectedSum hs
    obtain ⟨σ, ε, e⟩ := he
    have hto : ∀ a, Relation.ReflTransGen (fun x y => M.linkingNumber x y ≠ 0) a (φ₁ i₁) ∧
        Relation.ReflTransGen (fun x y => M.linkingNumber x y ≠ 0) (φ₁ i₁) a := by
      intro a
      rcases hall a with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨(ih₁ x i₁).lift φ₁ he₁, (ih₁ i₁ x).lift φ₁ he₁⟩
      · exact hi ▸ ⟨(ih₂ x i₂).lift φ₂ he₂, (ih₂ i₂ x).lift φ₂ he₂⟩
    intro a b
    rw [← σ.symm_apply_apply a, ← σ.symm_apply_apply b]
    refine ((hto (σ a)).1.trans (hto (σ b)).2).lift σ.symm fun x y hxy => ?_
    dsimp only [Function.onFun]
    rw [← e.linkingNumber_eq, linkingNumber_reorient, linkingNumber_reindex,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    cases ε (σ.symm x) <;> cases ε (σ.symm y) <;> simpa using hxy

/-- Two components that a homeomorphism of space carries to opposite sides of a plane have
linking number zero. -/
theorem linkingNumber_eq_zero_of_separated (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {v : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hi : ∀ t, inner ℝ v (h (L i t)) < c)
    (hj : ∀ t, c < inner ℝ v (h (L j t))) : L.linkingNumber i j = 0 := by
  refine linkingNumber_eq_zero_of_linkingIntegral_eq_zero _ ?_
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hK := (L.contDiff i).of_le h1
  have hγ := (L.contDiff j).of_le h1
  have hne : ∀ u t, L i u ≠ L j t := fun u t e => lt_asymm (hi u) (e ▸ hj t)
  let b : ↥(Set.range (L i))ᶜ := ⟨L j 0, fun ⟨u, hu⟩ => hne u 0 hu⟩
  let p : Path b b :=
    { toFun := fun s => ⟨L j (2 * Real.pi * s), fun ⟨u, hu⟩ => hne u _ hu⟩
      continuous_toFun := (hγ.continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [b])
      target' := Subtype.ext (by simpa [b] using L.periodic j 0) }
  let z : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 3) := fun q =>
    (1 - (q.1 : ℝ)) • h (L j (2 * Real.pi * q.2)) + (q.1 : ℝ) • h (L j 0)
  have hz : ∀ q, h.symm (z q) ∉ Set.range (L i) := by
    rintro q ⟨u, hu⟩
    have := congrArg h hu
    rw [Homeomorph.apply_symm_apply] at this
    refine lt_asymm (hi u) (this ▸ ?_)
    exact convex_halfSpace_gt (innerSL ℝ v).isLinear c (hj _) (hj _)
      (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)
  have hzc : Continuous z := by
    have hc := hγ.continuous
    fun_prop
  have hhom : Path.Homotopic p (Path.refl b) := ⟨
    { toFun := fun q => ⟨h.symm (z q), hz q⟩
      continuous_toFun := (h.symm.continuous.comp hzc).subtype_mk _
      map_zero_left := fun s => Subtype.ext (by simp [z, p])
      map_one_left := fun s => Subtype.ext (by simp [z, b])
      prop' := fun u s hs => by
        rcases hs with rfl | hs
        · exact Subtype.ext (by simp [z, p, ← add_smul])
        · rcases (Set.mem_singleton_iff.1 hs) with rfl
          exact Subtype.ext (by
            have := L.periodic j 0
            simp only [zero_add] at this
            simp [z, p, this, ← add_smul]) }⟩
  rw [← toAdd_linkingHom_mul hK (L.periodic i) hγ hne p (fun _ => rfl),
    Path.Homotopic.Quotient.eq.2 hhom,
    toAdd_linkingHom_mul hK (L.periodic i) contDiff_const (fun u _ => hne u 0) (Path.refl b)
      (fun _ => rfl), linkingIntegral_const_right]

/-- Property. A Hopf chain is non-split, so with its two or more components it lies in the setting
in which Shumakovitch's exceptions are read. -/
theorem not_isSplitLink (h : L.IsHopfChain) : ¬L.IsSplitLink := by
  intro hL
  obtain ⟨g, v, c, S, -, ⟨a, ha⟩, ⟨b, hb⟩, h₁, h₂⟩ := hL.exists_homeomorph_inner_lt
  have hS : ∀ x, Relation.ReflTransGen (fun x y => L.linkingNumber x y ≠ 0) a x → x ∈ S := by
    intro x hx
    induction hx with
    | refl => exact ha
    | tail _ hxy ih =>
      by_contra hy
      exact hxy (linkingNumber_eq_zero_of_separated L g (h₁ _ ih) (h₂ _ hy))
  exact hb (hS b (reflTransGen_linked h a b))

/-- Property. Every component of a Hopf chain has nonzero linking number with another
component. -/
theorem exists_linkingNumber_ne_zero (h : L.IsHopfChain) :
    ∀ a, ∃ b, L.linkingNumber a b ≠ 0 := by
  induction h with
  | hopf h =>
    refine forall_exists_linked_of_unorientedEquivalent h.symm fun a => ?_
    obtain ⟨b, hb⟩ : ∃ b, a ≠ b := by fin_cases a <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]
    exact ⟨b, by simp [linkingNumber_hopfLink hb]⟩
  | connectedSum _ _ hs he ih₁ ih₂ =>
    exact forall_exists_linked_of_unorientedEquivalent he
      (forall_exists_linked_of_isConnectedSum hs ih₁ ih₂)

/-- Non-example. No trivial link is a Hopf chain, whatever its number of components. -/
theorem not_isHopfChain_unlink (n : ℕ) : ¬(unlink n).IsHopfChain := fun h => by
  obtain ⟨b, hb⟩ := exists_linkingNumber_ne_zero h ⟨0, by linarith [two_le h]⟩
  exact hb (linkingNumber_unlink n _ b)

/-- The distant circle has linking number `0` with the vertical circle of the Hopf link: it can be
shrunk to a point on its side of the plane `x = 5`. -/
theorem linkingNumber_hopfWithCircle_one_two : hopfWithCircle.linkingNumber 1 2 = 0 := by
  refine linkingNumber_eq_zero_of_linkingIntegral_eq_zero _ ?_
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => xzCircle 1 s)
    (g₂ := fun u t => (1 - Real.smoothTransition u) • xyCircle 10 t +
      Real.smoothTransition u • (!₂[10, 0, 0] : EuclideanSpace ℝ (Fin 3)))
    (((contDiff_xzCircle 1).comp contDiff_snd).of_le h2)
    ((((contDiff_const.sub hφ).smul ((contDiff_xyCircle 10).comp contDiff_snd)).add
      (hφ.smul contDiff_const)).of_le h2)
    (fun _ => periodic_xzCircle 1) (fun u t => by show _ = _; simp [periodic_xyCircle 10 t])
    (fun u s t h => by
      have hx : 1 + Real.cos s = (1 - Real.smoothTransition u) * (10 + Real.cos t) +
          Real.smoothTransition u * 10 := congrArg (fun p => p 0) h
      nlinarith [Real.cos_le_one s, Real.neg_one_le_cos t,
        mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one u))
          (by linarith [Real.neg_one_le_cos t] : 0 ≤ Real.cos t + 1),
        Real.smoothTransition.nonneg u]) 0 1
  simp [linkingIntegral_const_right] at this
  exact this

/-- Non-example. The Hopf link with a distant circle, a split union of a Hopf chain and a trivial
knot, is not a Hopf chain. -/
theorem not_isHopfChain_hopfWithCircle : ¬hopfWithCircle.IsHopfChain := fun h => by
  obtain ⟨b, hb⟩ := exists_linkingNumber_ne_zero h 2
  fin_cases b
  · exact hb (by rw [linkingNumber_symm]; exact linkingNumber_hopfWithCircle_zero_two)
  · exact hb (by rw [linkingNumber_symm]; exact linkingNumber_hopfWithCircle_one_two)
  · exact hb (linkingNumber_self _ _)

end HopfChainSanity

end Link

end Knot
