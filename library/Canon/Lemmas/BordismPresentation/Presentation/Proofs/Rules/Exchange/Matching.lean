/-
Every admissible side has an opposite side.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.NullSides

/-!
# Matching

Over every two pairs of components there is a square; as distinct patterns have distinct
configurations, up to exchanges of two spheres, every configuration is that of some square, save
when the second handle joins a sphere which the first does not meet: then a sphere under the first
handle makes the sides translates.  So every admissible side has an opposite one.

## Main results

* `BordismPresentation.Surgery.Side.exists_opposite`: the opposite side.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {S : StandardPieces D Z} {K M : ClosedOrientedManifold 2} {p q r : Bool → K.carrier}

/-- Pairs meet their own components. -/
theorem SameComponents.refl (p : Bool → K.carrier) : SameComponents p p :=
  ⟨fun i => ⟨i, mem_connectedComponent⟩, fun i => ⟨i, mem_connectedComponent⟩⟩

/-- Meeting the same components is symmetric. -/
theorem SameComponents.symm (h : SameComponents p q) : SameComponents q p :=
  ⟨fun j => (h.2 j).imp fun _ hi => mem_connectedComponent_symm hi,
    fun i => (h.1 i).imp fun _ hj => mem_connectedComponent_symm hj⟩

/-- Meeting the same components is transitive. -/
theorem SameComponents.trans (h : SameComponents p q) (h' : SameComponents q r) :
    SameComponents p r := by
  refine ⟨fun i => ?_, fun k => ?_⟩
  · obtain ⟨j, hj⟩ := h.1 i
    obtain ⟨k, hk⟩ := h'.1 j
    exact ⟨k, mem_connectedComponent_trans hk hj⟩
  · obtain ⟨j, hj⟩ := h'.2 k
    obtain ⟨i, hi⟩ := h.2 j
    exact ⟨i, mem_connectedComponent_trans hj hi⟩

/-- Diffeomorphisms keep pairs with the same components. -/
theorem SameComponents.map (h : SameComponents p q) (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) :
    SameComponents (f ∘ p) (f ∘ q) :=
  ⟨fun i => (h.1 i).imp fun _ hj => (apply_mem_connectedComponent f.toHomeomorph).2 hj,
    fun j => (h.2 j).imp fun _ hi => (apply_mem_connectedComponent f.toHomeomorph).2 hi⟩

/-- The configuration of a square read with another pair of the same components. -/
def ConfiguredSquare.withPair {r' : Bool → K.carrier} (s : ConfiguredSquare S p r q)
    (h : SameComponents r' q) : ConfiguredSquare S p r r' :=
  { s with
    config := s.config.congr
      (fun c i => by cases c; exacts [⟨i, mem_connectedComponent⟩, h.1 i])
      fun c j => by cases c; exacts [⟨j, mem_connectedComponent⟩, h.2 j] }

/-- Two spheres are exchanged by a diffeomorphism which fixes all points off them and exchanges
their pair. -/
theorem exists_exchange_pair (hne : p true ∉ connectedComponent (p false))
    (hs : ∀ i, Surface.IsOfType (connectedComponent (p i)) 0 0 0) :
    ∃ τ : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier, K.orientation.Preserves K.orientation τ ∧
      (∀ i, τ (p i) ∈ connectedComponent (p (!i))) ∧ SameComponents (τ ∘ p) p ∧
        ∀ z, ¬OnPair p z → τ z = z := by
  obtain ⟨τ, hτ, h₀, h₁, hfix⟩ := exists_exchange_spheres (hs false) (hs true) hne
  have hall : ∀ i, τ (p i) ∈ connectedComponent (p (!i)) := fun i => by
    cases i
    exacts [h₀, h₁]
  refine ⟨τ, hτ, hall, ⟨fun i => ⟨!i, hall i⟩, fun j => ⟨!j, ?_⟩⟩, fun z hz =>
    hfix z (fun h => hz ⟨false, h⟩) fun h => hz ⟨true, h⟩⟩
  simpa using hall (!j)

namespace Side

variable {X : K ⟶ M} {a b : C(Circle, M.carrier)}

/-- An opposite side from a square with a corresponding configuration. -/
theorem exists_opposite_of_configured {r' : Bool → K.carrier} (Q : Side X a b)
    (hQ : IsConfiguration Q.fst Q.snd Q.belt₁ Q.belt₂ b (pairPoints p r))
    (s : ConfiguredSquare S p r' q) (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier)
    (hf : K.orientation.Preserves K.orientation f) (hp : SameComponents (f ∘ p) p)
    (hr : SameComponents (f ∘ r) q) :
    ∃ N : Side X b a, N.value S = Q.value S ∧ IsMixed S Q N ∧ IsMixed S N Q ∧
      ∀ z, Linked N.fst z (N.belt₁ 1) ↔ OnPair r' (f z) := by
  obtain ⟨N, h₁, h₂, h₃, h₄⟩ := exists_opposite_of_isConfiguration Q hQ s.value_eq s.mixed
    s.mixed' (s.config.congr (pts' := fun c => f (pairPoints p r c))
      (fun c i => by cases c; exacts [hp.1 i, hr.1 i])
      fun c j => by cases c; exacts [hp.2 j, hr.2 j]) f hf fun c => mem_connectedComponent
  exact ⟨N, h₁, h₂, h₃, fun z => (h₄ z).trans (s.standsOn_snd (f z))⟩

variable (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
include hsq

/-- The opposite side when both points of the second pair lie on the first. -/
theorem exists_opposite_of_onPair (Q : Side X a b)
    (hQ : IsConfiguration Q.fst Q.snd Q.belt₁ Q.belt₂ b (pairPoints p r))
    (hne : p true ∉ connectedComponent (p false)) (hr : ∀ i, OnPair p (r i)) :
    ∃ N : Side X b a, N.value S = Q.value S ∧ IsMixed S Q N ∧ IsMixed S N Q := by
  let cand : Option Bool → Bool → K.carrier := fun k => k.elim p fun j _ => p j
  have hex : ∀ {q : Bool → K.carrier}, (∀ i, OnPair p (q i)) →
      ∃ k, SameComponents (cand k) q := fun {q} hq => by
    choose j hj using hq
    by_cases he : j true = j false
    · refine ⟨some (j false), fun i => ⟨false, mem_connectedComponent_symm (hj false)⟩,
        fun i => ⟨false, ?_⟩⟩
      cases i
      exacts [mem_connectedComponent_symm (hj false),
        he ▸ mem_connectedComponent_symm (hj true)]
    · have hj' : ∀ i, j i = (j false ^^ i) := fun i => by
        revert he
        cases i <;> cases j false <;> cases j true <;> simp
      refine ⟨none, fun i => ⟨(j false ^^ i), ?_⟩, fun i => ⟨j i, ?_⟩⟩
      · have := mem_connectedComponent_symm (hj (j false ^^ i))
        rwa [hj' (j false ^^ i), ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at this
      · exact mem_connectedComponent_symm (hj i)
  have hcand : ∀ k i, OnPair p (cand k i) := fun k i => by
    cases k
    exacts [⟨i, mem_connectedComponent⟩, ⟨_, mem_connectedComponent⟩]
  have hm : ∀ k, ∃ m, Nonempty (ConfiguredSquare S p (cand k) (cand m)) := fun k => by
    obtain ⟨q, ⟨s⟩, h₁, -⟩ := exists_configuredSquare hsq p (cand k)
    obtain ⟨m, hm⟩ := hex (q := q) fun i => by
      obtain ⟨j, hj | hj⟩ := h₁ i
      exacts [(hcand k j).congr hj, hj.1]
    exact ⟨m, ⟨s.withPair hm⟩⟩
  choose m hm using hm
  have s : ∀ k, ConfiguredSquare S p (cand k) (cand (m k)) := fun k => (hm k).some
  -- loops and joins have different configurations
  have hlj : ∀ (j : Bool) (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier),
      K.orientation.Preserves K.orientation f → SameComponents (f ∘ p) p →
      ¬SameComponents (f ∘ cand (m (some j))) (cand (m none)) := fun j f hf hp h => by
    obtain ⟨N, hN⟩ := (s (some j)).exists_side (s none) f hf hp h
    refine (s (some j)).false_of_loop_of_join (hcand _) hN hne (fun i => ?_) mem_connectedComponent
      (hcand _)
    obtain ⟨l, hl⟩ := hp.1 i
    refine ⟨l, ?_⟩
    have := (apply_mem_connectedComponent f.symm.toHomeomorph).2 hl
    simpa [cand] using this
  -- the two loops as well, spheres apart
  have hll : m (some false) = m (some true) →
      ∀ i, Surface.IsOfType (connectedComponent (p i)) 0 0 0 := fun h => by
    obtain ⟨N, hN⟩ := (s (some false)).exists_side (s (some true))
      (Diffeomorph.refl (𝓡 2) K.carrier ∞) (preserves_refl K) (SameComponents.refl p)
      (h ▸ SameComponents.refl (cand (m (some false))))
    have h' := ConfiguredSquare.spheres_of_ne (s (some false)).B N (s (some false)).standsOn_snd
      hN (z := p false) (z' := p true) ⟨false, mem_connectedComponent⟩
      (fun ⟨_, h⟩ => hne (mem_connectedComponent_symm h)) ⟨false, mem_connectedComponent⟩
      (fun ⟨_, h⟩ => hne h) (fun _ _ => mem_connectedComponent) fun _ _ => mem_connectedComponent
    intro i
    cases i
    exacts [h'.1, h'.2]
  obtain ⟨k₀, hk₀⟩ := hex hr
  suffices ∃ k f, K.orientation.Preserves K.orientation (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) ∧
      SameComponents (f ∘ p) p ∧ SameComponents (f ∘ cand k₀) (cand (m k)) by
    obtain ⟨k, f, hf, hp, hk⟩ := this
    obtain ⟨N, h₁, h₂, h₃, -⟩ := exists_opposite_of_configured Q hQ (s k) f hf hp
      ((hk₀.symm.map f).trans hk)
    exact ⟨N, h₁, h₂, h₃⟩
  have hid : ∀ k, m k = k₀ → ∃ k f,
      K.orientation.Preserves K.orientation (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) ∧
      SameComponents (f ∘ p) p ∧ SameComponents (f ∘ cand k₀) (cand (m k)) := fun k hk =>
    ⟨k, Diffeomorph.refl (𝓡 2) K.carrier ∞, preserves_refl K, SameComponents.refl p,
      hk ▸ SameComponents.refl (cand (m k))⟩
  by_cases hs : ∀ i, Surface.IsOfType (connectedComponent (p i)) 0 0 0
  · obtain ⟨τ, hτ, hτp, hτpp, -⟩ := exists_exchange_pair hne hs
    have hswap : ∀ j, SameComponents (τ ∘ cand (some j)) (cand (some !j)) := fun j =>
      ⟨fun i => ⟨i, hτp j⟩, fun i => ⟨i, hτp j⟩⟩
    have hne₀ := hlj false (Diffeomorph.refl (𝓡 2) K.carrier ∞) (preserves_refl K)
      (SameComponents.refl p)
    rcases hA : m (some false) with _ | j <;> rcases hB : m none with _ | j'
    · exact absurd (by rw [hA, hB]; exact SameComponents.refl _) hne₀
    · cases k₀ with
      | none => exact hid _ hA
      | some l =>
        by_cases hlj' : l = j'
        · exact hid none (by rw [hB, hlj'])
        · refine ⟨none, τ, hτ, hτpp, ?_⟩
          rw [hB, show j' = !l by revert hlj'; cases l <;> cases j' <;> simp]
          exact hswap l
    · cases k₀ with
      | none => exact hid _ hB
      | some l =>
        by_cases hlj' : l = j
        · exact hid (some false) (by rw [hA, hlj'])
        · refine ⟨some false, τ, hτ, hτpp, ?_⟩
          rw [hA, show j = !l by revert hlj'; cases l <;> cases j <;> simp]
          exact hswap l
    · exfalso
      by_cases hlj' : j = j'
      · exact hne₀ (by rw [hA, hB, hlj']; exact SameComponents.refl _)
      · refine hlj false τ hτ hτpp ?_
        rw [hA, hB, show j' = !j by revert hlj'; cases j <;> cases j' <;> simp]
        exact hswap j
  · have hinj : Function.Injective m := fun k k' h => by
      rcases k with _ | j <;> rcases k' with _ | j'
      · rfl
      · exact absurd (h ▸ SameComponents.refl _) (hlj j' (Diffeomorph.refl (𝓡 2) K.carrier ∞)
          (preserves_refl K) (SameComponents.refl p))
      · exact absurd (h ▸ SameComponents.refl _) (hlj j (Diffeomorph.refl (𝓡 2) K.carrier ∞)
          (preserves_refl K) (SameComponents.refl p))
      · cases j <;> cases j'
        exacts [rfl, absurd (hll h) hs, absurd (hll h.symm) hs, rfl]
    obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.1 hinj k₀
    exact hid k hk

/-- The opposite side when one point of the second pair lies off the first. -/
theorem exists_opposite_of_notOnPair (Q : Side X a b) (hab : Apart (some a) (some b))
    (hadm : Q.IsAdmissible)
    (hQ : IsConfiguration Q.fst Q.snd Q.belt₁ Q.belt₂ b (pairPoints p r))
    (hfeet : Q.HasFeetOver r) (hne : p true ∉ connectedComponent (p false)) {i₀ : Bool}
    (h₁ : ¬OnPair p (r i₀)) (h₀ : OnPair p (r (!i₀))) :
    ∃ N : Side X b a, N.value S = Q.value S ∧ IsMixed S Q N ∧ IsMixed S N Q ∧
      Linked N.fst (r i₀) (N.belt₁ 1) := by
  have hpQ : StandsOn Q.fst Q.belt₁ p := hQ.standsOn
  by_cases ht : Surface.IsOfType (connectedComponent (r i₀)) 0 0 0
  · -- the sphere off the first pair
    obtain ⟨j, hs⟩ : ∃ j, Surface.IsOfType (connectedComponent (p j)) 0 0 0 := by
      rcases hadm with ha | hc | hloop
      · obtain ⟨l, hl, hst, hlne⟩ := hfeet.exists_images hpQ h₁ h₀
        refine absurd ?_ ha
        refine Q.sameCircle.symm.nullhomotopic (hst.nullhomotopic Q.isBelt_snd (i := i₀)
          (Q.isBelt_fst.isOfType_zero_of_linked (fun h => h₁ ((hpQ _).1 h)) (hl i₀) ht) ?_)
        cases i₀
        exacts [hlne, fun hm => hlne (mem_connectedComponent_symm hm)]
      · exact hpQ.exists_isOfType_zero Q.isBelt_fst hc
      · exact absurd (hloop _ _ (hpQ.linked false) (hpQ.linked true)) hne
    obtain ⟨M', X₀, u, v, A, B, huv, hV, -, hm, hm', hpA, hrB⟩ := hsq K p r
    have hA : A.HasFeetOver r := fun l => ⟨fun h => A.exists_linked_of_linked_snd B hm.1 hrB h,
      fun ⟨i, hi⟩ => A.linked_snd_of_linked B hrB hi⟩
    obtain ⟨f, hf, g₁, hg₁, g, hg, e₁, e₂, hb, hfix⟩ :=
      Q.exists_isTranslate_of_sphere A hab huv hpQ hpA hfeet hA hne hs h₁ h₀ ht
    obtain ⟨N, h₁', h₂', h₃', h₄'⟩ := exists_opposite_of_isTranslate Q hV hm hm' e₁ e₂ hb
    exact ⟨N, h₁', h₂', h₃', (h₄' _).2 ((hrB _).2
      ⟨i₀, hfix _ h₁⟩)⟩
  -- the patterns
  let cand : Bool → Bool → K.carrier := fun j i => bif i then r i₀ else p j
  have hm : ∀ j, ∃ m, Nonempty (ConfiguredSquare S p (cand j) (cand m)) := fun j => by
    obtain ⟨q, ⟨s⟩, -, h₂⟩ := exists_configuredSquare hsq p (cand j)
    obtain ⟨i, hi⟩ := h₂ false
    obtain ⟨i', hi'⟩ := h₂ true
    have hi' : q i' ∈ connectedComponent (r i₀) := hi'.resolve_right fun h => h₁ h.2
    obtain ⟨l, hl⟩ : OnPair p (q i) := hi.elim (fun h => ⟨j, h⟩) And.left
    have hii : i' = !i := by
      by_contra hne'
      obtain rfl : i' = i := by revert hne'; cases i <;> cases i' <;> simp
      exact h₁ ⟨l, mem_connectedComponent_trans hl (mem_connectedComponent_symm hi')⟩
    subst hii
    refine ⟨l, ⟨s.withPair ⟨fun c => ?_, fun c => ?_⟩⟩⟩
    · cases c
      exacts [⟨i, mem_connectedComponent_symm hl⟩, ⟨!i, mem_connectedComponent_symm hi'⟩]
    · obtain rfl | rfl : c = i ∨ c = !i := by cases c <;> cases i <;> simp
      exacts [⟨false, mem_connectedComponent_symm hl⟩, ⟨true, mem_connectedComponent_symm hi'⟩]
  choose m hm using hm
  have s : ∀ j, ConfiguredSquare S p (cand j) (cand (m j)) := fun j => (hm j).some
  obtain ⟨l₀, hl₀⟩ := h₀
  have hr₀ : SameComponents r (cand l₀) :=
    ⟨fun i => by
      obtain rfl | rfl : i = i₀ ∨ i = !i₀ := by cases i <;> cases i₀ <;> simp
      exacts [⟨true, mem_connectedComponent⟩, ⟨false, hl₀⟩],
    fun c => by cases c; exacts [⟨!i₀, hl₀⟩, ⟨i₀, mem_connectedComponent⟩]⟩
  suffices ∃ j f, K.orientation.Preserves K.orientation (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) ∧
      SameComponents (f ∘ p) p ∧ SameComponents (f ∘ cand l₀) (cand (m j)) ∧
      f (r i₀) = r i₀ by
    obtain ⟨j, f, hf, hp, hk, hfix⟩ := this
    obtain ⟨N, h₁', h₂', h₃', h₄'⟩ := exists_opposite_of_configured Q hQ (s j) f hf hp
      ((hr₀.map f).trans hk)
    exact ⟨N, h₁', h₂', h₃', (h₄' _).2 ⟨true, by rw [hfix]; exact mem_connectedComponent⟩⟩
  have hid : ∀ j, m j = l₀ → ∃ j f,
      K.orientation.Preserves K.orientation (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) ∧
      SameComponents (f ∘ p) p ∧ SameComponents (f ∘ cand l₀) (cand (m j)) ∧
      f (r i₀) = r i₀ := fun j hj =>
    ⟨j, Diffeomorph.refl (𝓡 2) K.carrier ∞, preserves_refl K, SameComponents.refl p,
      hj ▸ SameComponents.refl (cand (m j)), rfl⟩
  by_cases hs : ∀ i, Surface.IsOfType (connectedComponent (p i)) 0 0 0
  · by_cases hl : m l₀ = l₀
    · exact hid l₀ hl
    obtain ⟨τ, hτ, hτp, hτpp, hfix⟩ := exists_exchange_pair hne hs
    refine ⟨l₀, τ, hτ, hτpp, ?_, hfix _ h₁⟩
    rw [show m l₀ = !l₀ by revert hl; cases m l₀ <;> cases l₀ <;> simp]
    refine ⟨fun c => ⟨c, ?_⟩, fun c => ⟨c, ?_⟩⟩
    all_goals cases c
    all_goals first
      | exact hτp l₀
      | exact (congrArg (· ∈ connectedComponent (r i₀)) (hfix _ h₁)).mpr mem_connectedComponent
  · have hinj : Function.Injective m := fun j j' h => by
      by_contra hjj
      obtain rfl : j' = !j := by revert hjj; cases j <;> cases j' <;> simp
      obtain ⟨N, hN⟩ := (s j).exists_side (s !j) (Diffeomorph.refl (𝓡 2) K.carrier ∞)
        (preserves_refl K) (SameComponents.refl p) (h ▸ SameComponents.refl (cand (m j)))
      have hjne : ∀ l : Bool, p (!l) ∉ connectedComponent (p l) := fun l => by
        cases l
        exacts [hne, fun hm => hne (mem_connectedComponent_symm hm)]
      have hoff : ∀ l, ¬OnPair (cand (!l)) (p l) := fun l => by
        rintro ⟨_ | _, h'⟩
        · exact hjne l (mem_connectedComponent_symm h')
        · exact h₁ ⟨l, mem_connectedComponent_symm h'⟩
      have hsph : ∀ (l i : Bool), Surface.IsOfType (connectedComponent (cand l i)) 0 0 0 →
          cand l i ∈ connectedComponent (p l) := fun l i hi => by
        cases i
        exacts [mem_connectedComponent, absurd hi ht]
      have h' := ConfiguredSquare.spheres_of_ne (s j).B N (s j).standsOn_snd hN
        (z := p j) (z' := p !j) ⟨false, mem_connectedComponent⟩ (hoff j)
        ⟨false, mem_connectedComponent⟩ (by simpa using hoff (!j)) (hsph j) (hsph (!j))
      exact hs fun i => by
        obtain rfl | rfl : i = j ∨ i = !j := by cases i <;> cases j <;> simp
        exacts [h'.1, h'.2]
    obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.1 hinj l₀
    exact hid j hj

/-- **The opposite side.**  An admissible side has an opposite side with the same value which
passes it both ways; its first handle has feet on every component which alone lies over a foot
of the second handle. -/
theorem exists_opposite (Q : Side X a b) (hab : Apart (some a) (some b)) (hadm : Q.IsAdmissible) :
    ∃ N : Side X b a, N.value S = Q.value S ∧ IsMixed S Q N ∧ IsMixed S N Q ∧
      ∀ t l, Linked Q.fst t l → Linked Q.snd l (Q.belt₂ 1) →
        (∀ t', Linked Q.fst t' l → t' ∈ connectedComponent t) →
        Linked N.fst t (N.belt₁ 1) := by
  obtain ⟨pts, hc⟩ := exists_isConfiguration Q.isBelt_fst Q.isBelt_snd Q.carried
    (hab.symm.congr (SameCircle.refl b) Q.sameCircle)
  let p : Bool → K.carrier := fun i => pts (false, i)
  let r : Bool → K.carrier := fun i => pts (true, i)
  have hQ : IsConfiguration Q.fst Q.snd Q.belt₁ Q.belt₂ b (pairPoints p r) := by
    rw [show pairPoints p r = pts from funext fun ⟨c, i⟩ => by cases c <;> rfl]
    exact hc
  have hpQ : StandsOn Q.fst Q.belt₁ p := hc.standsOn
  obtain ⟨l, hl, hst⟩ := hc.exists_standsOn Q.isBelt_snd
  have hfeet : Q.HasFeetOver r := fun y => ⟨fun h => by
    obtain ⟨i, hi⟩ := (hst y).1 h
    exact ⟨i, (hl i).congr mem_connectedComponent hi⟩, fun ⟨i, hi⟩ =>
    (hst y).2 ⟨i, (hl i).mem Q.isBelt_fst.separated hi⟩⟩
  suffices ∃ N : Side X b a, N.value S = Q.value S ∧ IsMixed S Q N ∧ IsMixed S N Q ∧
      ∀ i, (¬OnPair p (r i) ∨ p true ∈ connectedComponent (p false)) →
        Linked N.fst (r i) (N.belt₁ 1) by
    obtain ⟨N, h₁, h₂, h₃, h₄⟩ := this
    refine ⟨N, h₁, h₂, h₃, fun t y hty hy huniq => ?_⟩
    obtain ⟨i, hi⟩ := (hfeet y).1 hy
    refine (h₄ i ?_).congr (mem_connectedComponent_symm (huniq _ hi)) mem_connectedComponent
    by_cases hon : OnPair p (r i)
    · have hall : ∀ j, p j ∈ connectedComponent t := fun j => huniq _
        (hpQ.linked_of_onPair Q.isBelt_fst hi hon ⟨j, mem_connectedComponent⟩)
      exact .inr (mem_connectedComponent_trans (mem_connectedComponent_symm (hall false))
        (hall true))
    · exact .inl hon
  by_cases hU : p true ∈ connectedComponent (p false) ∨ ∀ i, ¬OnPair p (r i)
  · obtain ⟨q, ⟨s⟩, hq₁, hq₂⟩ := exists_configuredSquare hsq p r
    have hone : ∀ {i j}, (q i ∈ connectedComponent (r j) ∨ (OnPair p (q i) ∧ OnPair p (r j))) →
        q i ∈ connectedComponent (r j) := fun {i j} h => h.elim id fun ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ => by
      rcases hU with hloop | hno
      · have hall : ∀ k k', p k ∈ connectedComponent (p k') := fun k k' => by
          cases k <;> cases k'
          exacts [mem_connectedComponent, mem_connectedComponent_symm hloop, hloop,
            mem_connectedComponent]
        exact mem_connectedComponent_trans (mem_connectedComponent_symm hk')
          (mem_connectedComponent_trans (hall k k') hk)
      · exact absurd ⟨k', hk'⟩ (hno j)
    obtain ⟨N, h₁, h₂, h₃, h₄⟩ := exists_opposite_of_configured Q hQ s
      (Diffeomorph.refl (𝓡 2) K.carrier ∞) (preserves_refl K) (SameComponents.refl p)
      (SameComponents.symm ⟨fun i => (hq₁ i).imp fun _ h => hone h,
        fun j => (hq₂ j).imp fun _ h => hone h⟩)
    exact ⟨N, h₁, h₂, h₃, fun i _ => (h₄ _).2 ⟨i, mem_connectedComponent⟩⟩
  push Not at hU
  obtain ⟨hne, i₁, hi₁⟩ := hU
  by_cases hi₀ : OnPair p (r (!i₁))
  · have hall : ∀ i, OnPair p (r i) := fun i => by
      obtain rfl | rfl : i = i₁ ∨ i = !i₁ := by cases i <;> cases i₁ <;> simp
      exacts [hi₁, hi₀]
    obtain ⟨N, h₁, h₂, h₃⟩ := exists_opposite_of_onPair hsq Q hQ hne hall
    exact ⟨N, h₁, h₂, h₃, fun i h => (h.elim (absurd (hall i)) (absurd · hne) :)⟩
  · obtain ⟨N, h₁, h₂, h₃, h₄⟩ := exists_opposite_of_notOnPair hsq Q hab hadm hQ hfeet hne hi₀
      (by rwa [Bool.not_not])
    refine ⟨N, h₁, h₂, h₃, fun i h => ?_⟩
    obtain rfl | rfl : i = i₁ ∨ i = !i₁ := by cases i <;> cases i₁ <;> simp
    exacts [(h.elim (absurd hi₁) (absurd · hne) :), h₄]

end Side

end BordismPresentation.Surgery
