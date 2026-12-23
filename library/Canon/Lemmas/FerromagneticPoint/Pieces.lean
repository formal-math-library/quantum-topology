/-
Gluing on an event, when pieces of the told sets are told together.
-/
import Canon.Lemmas.FerromagneticPoint.EventGluing

/-!
# Pieces that are told together

An event near the end of a told set `S` may see the spins of `S` there, up to a common sign.  So we
glue on such an event after the vertices of this piece of `S` have been put together.

## Main definitions

* `AdditionalLemmas.RandomBond.fold`: a network with some vertices put together.

## Main results

* `AdditionalLemmas.RandomBond.exists_le_noiseMean_mul_setError_of_pieces`: gluing on an event that sees
  the common sign of a piece only.
-/

open Finset
open scoped Classical
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

section Fold

variable {V E : Type*} {ends : E → V × V} {p : E → ℝ} {φ : V → V} {K A S : Set V}
  {σ : V → ZMod 2} {u v : V}

/-- The network in which every vertex `v` has been put to the vertex `φ v`. -/
def fold (φ : V → V) (ends : E → V × V) (e : E) : V × V :=
  Prod.map φ φ (ends e)

/-- The spins after the vertices have been put together. -/
theorem cut_fold (σ : V → ZMod 2) : cut (fold φ ends) σ = cut ends (σ ∘ φ) :=
  rfl

/-- Paths stay paths. -/
theorem joined_fold (h : Joined ends p (σ ∘ φ) u v) :
    Joined (fold φ ends) p σ (φ u) (φ v) :=
  Relation.ReflTransGen.lift φ (fun _ _ h => ⟨h.1, h.2.imp fun e he => ⟨he.1, he.2.imp
    (fun h => by rw [fold, h, Prod.map_apply]) fun h => by
      rw [fold, h, Prod.map_apply]⟩⟩) _ _ h

/-- A path between two places that vertices have been put to comes from a path, if each vertex is
joined with its place. -/
theorem joined_of_fold (hφ : ∀ v, φ (φ v) = φ v) (hφ' : ∀ v, Joined ends p (σ ∘ φ) v (φ v))
    (h : Joined (fold φ ends) p σ u v) :
    u = v ∨ (φ u = u ∧ φ v = v) ∧ Joined ends p (σ ∘ φ) u v := by
  induction h with
  | refl => exact .inl rfl
  | @tail v w _ h ih =>
    obtain ⟨h1, e, he, h2⟩ := h
    have h3 : (φ v = v ∧ φ w = w) ∧ Joined ends p (σ ∘ φ) v w := by
      have h4 : (φ (ends e).1 = v ∧ φ (ends e).2 = w) ∨ φ (ends e).1 = w ∧ φ (ends e).2 = v :=
        h2.imp Prod.mk.inj Prod.mk.inj
      rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨hφ _, hφ _⟩, ((hφ' _).symm.tail ⟨h1, e, he, .inl rfl⟩).trans (hφ' _)⟩
      · exact ⟨⟨hφ _, hφ _⟩, ((hφ' _).symm.tail ⟨h1, e, he, .inr rfl⟩).trans (hφ' _)⟩
    rcases ih with rfl | ih
    · exact .inr h3
    · exact .inr ⟨⟨ih.1.1, h3.1.2⟩, ih.2.trans h3.2⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- The likelihoods do not change if told vertices are put to told vertices. -/
theorem toldWeight_fold (h : ∀ v, φ v = v ∨ v ∈ K ∧ φ v ∈ K) (c : E → ZMod 2) :
    toldWeight (fold φ ends) p K c = toldWeight ends p K c := by
  rw [toldWeight_eq_sum, toldWeight_eq_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have h1 : σ ∘ φ = σ := funext fun v => by
    rcases h v with h | h
    · rw [Function.comp_apply, h]
    · rw [Function.comp_apply, (mem_filter.1 hσ).2 v h.1, (mem_filter.1 hσ).2 _ h.2]
  rw [cut_fold, h1]

/-- The error does not change if told vertices with the same sign are put together. -/
theorem setError_fold (hAS : Disjoint A S)
    (h : ∀ v, φ v = v ∨ v ∈ A ∧ φ v ∈ A ∨ v ∈ S ∧ φ v ∈ S) :
    setError (fold φ ends) p A S = setError ends p A S := by
  have h1 := toldWeight_fold (ends := ends) (p := p) (K := A ∪ S) fun v => (h v).imp_right fun h =>
    h.elim (fun h => ⟨.inl h.1, .inl h.2⟩) fun h => ⟨.inr h.1, .inr h.2⟩
  have h2 : border (fold φ ends) A = border ends A := by
    rw [border, border, cut_fold]
    refine congrArg _ (funext fun v => ?_)
    have h3 : φ v ∈ A ↔ v ∈ A := by
      rcases h v with h | h | h
      · rw [h]
      · exact iff_of_true h.2 h.1
      · exact iff_of_false (Set.disjoint_right.1 hAS h.2) (Set.disjoint_right.1 hAS h.1)
    simp only [Function.comp_apply, Set.indicator_apply, h3, Pi.one_apply]
  funext c
  simp only [setError, h1, h2]

end Fold

section Gluing

/-- **Gluing on an event that sees pieces of the told sets.**  The event may see the common sign of
the piece `B₁` of `S` and that of the piece `B₂` of `T`. -/
theorem exists_le_noiseMean_mul_setError_of_pieces {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hq : q < 1 / 2) {c : ℝ} (hc : 0 < c) :
    ∃ c' > 0, ∀ (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (ends : E → V × V) (P Q : E → ℝ) (D₁ D₂ : Set E) (A S T B₁ B₂ A₁ S₁ A₂ T₂ : Set V)
      (r : V → ℤ) (f₁ f₂ : (E → ZMod 2) → ℝ), (∀ e, 0 < P e ∧ P e < 1) → Disjoint D₁ D₂ →
      (∀ e ∈ D₁ ∪ D₂, Q e = P e) →
      (∀ e ∉ D₁ ∪ D₂, P e = 1 / 2 ∧ Q e = 1 / 2 ∨ P e = p ∧ Q e = q) →
      A.Nonempty → S.Nonempty → (∀ u ∈ S, ∀ v ∈ A, r u < r v) → (∀ u ∈ A, ∀ v ∈ T, r u < r v) →
      Set.InjOn r (S ∪ T) → B₁ ⊆ S → B₂ ⊆ T →
      (∀ B ∈ ({A, B₁, B₂} : Set (Set V)), ∀ σ : V → ZMod 2, (∀ u ∈ B, ∀ v ∈ B, σ u = σ v) →
        ∀ u ∈ B, ∀ v ∈ B, Joined ends Q σ u v) →
      (∀ σ : V → ZMod 2, ∀ u₁ ∈ A ∪ S ∪ T, ∀ u₂ ∈ A ∪ S ∪ T, ∀ u₃ ∈ A ∪ S ∪ T, ∀ u₄ ∈ A ∪ S ∪ T,
        r u₁ < r u₂ → r u₂ < r u₃ → r u₃ < r u₄ → Joined ends Q σ u₁ u₃ → Joined ends Q σ u₂ u₄ →
          Joined ends Q σ u₁ u₂) →
      (∀ c, 0 ≤ f₁ c) → (∀ c, 0 ≤ f₂ c) → DependsOn f₁ D₁ → DependsOn f₂ D₂ →
      (∀ c σ, (∀ B ∈ ({A, B₁, B₂} : Set (Set V)), ∀ u ∈ B, ∀ v ∈ B, σ u = σ v) →
        f₁ (c + cut ends σ) = f₁ c ∧ f₂ (c + cut ends σ) = f₂ c) →
      A ⊆ A₁ → S ⊆ S₁ → Disjoint A₁ S₁ → A ⊆ A₂ → T ⊆ T₂ → Disjoint A₂ T₂ → B₂ ⊆ A₁ → B₁ ⊆ A₂ →
      DependsOn (setError ends P A₁ S₁) D₂ᶜ → DependsOn (setError ends Q A₂ T₂) D₁ᶜ →
      c * noiseMean P f₁ ≤ noiseMean P (fun a => f₁ a * setError ends P A₁ S₁ a) →
      c * noiseMean Q f₂ ≤ noiseMean Q (fun a => f₂ a * setError ends Q A₂ T₂ a) →
      c' * noiseMean Q (fun a => f₁ a * f₂ a) ≤
        noiseMean Q fun a => f₁ a * f₂ a * setError ends Q A (S ∪ T) a := by
  obtain ⟨c', hc', h⟩ := exists_le_noiseMean_mul_setError hp hpq hq hc
  refine ⟨c', hc', ?_⟩
  intro V E _ _ _ _ ends P Q D₁ D₂ A S T B₁ B₂ A₁ S₁ A₂ T₂ r f₁ f₂ hP hD hQP hPQ hA hS hSA hAT hr
    hB₁ hB₂ hJ hX hf₁ hf₂ hf₁D hf₂D hfσ hAA₁ hSS₁ hAS₁ hAA₂ hTT₂ hAT₂ hB₂A hB₁A hXD hYD hcX hcY
  have hSA' : Disjoint A (S ∪ T) := Set.disjoint_left.2 fun v hv hv' => hv'.elim
    (fun h => (hSA v h v hv).false) fun h => (hAT v hv v h).false
  have hST : Disjoint S T := Set.disjoint_left.2 fun v hv hv' => by
    obtain ⟨u, hu⟩ := hA
    exact ((hSA v hv u hu).trans (hAT u hu v hv')).false
  -- put the pieces together
  set φ : V → V := fun v => if h : v ∈ B₁ then (Set.nonempty_of_mem h).some else
    if h : v ∈ B₂ then (Set.nonempty_of_mem h).some else v with hφ
  have hφ₁ : ∀ v ∈ B₁, φ v ∈ B₁ ∧ ∀ u ∈ B₁, φ u = φ v := fun v hv => by
    simp only [hφ, dif_pos hv]
    exact ⟨Set.Nonempty.some_mem _, fun u hu => by rw [dif_pos hu]⟩
  have hφ₂ : ∀ v ∈ B₂, φ v ∈ B₂ ∧ ∀ u ∈ B₂, φ u = φ v := fun v hv => by
    have h1 : ∀ v ∈ B₂, v ∉ B₁ := fun v hv hv' => Set.disjoint_left.1 hST (hB₁ hv') (hB₂ hv)
    simp only [hφ, dif_neg (h1 v hv), dif_pos hv]
    exact ⟨Set.Nonempty.some_mem _, fun u hu => by rw [dif_neg (h1 u hu), dif_pos hu]⟩
  have hφ₀ : ∀ v, v ∈ B₁ ∨ v ∈ B₂ ∨ φ v = v := fun v => by
    by_cases h1 : v ∈ B₁
    · exact .inl h1
    by_cases h2 : v ∈ B₂
    · exact .inr (.inl h2)
    · exact .inr (.inr ((dif_neg h1).trans (dif_neg h2)))
  have hφφ : ∀ v, φ (φ v) = φ v := fun v => by
    rcases hφ₀ v with h | h | h
    · exact (hφ₁ v h).2 _ (hφ₁ v h).1
    · exact (hφ₂ v h).2 _ (hφ₂ v h).1
    · rw [h, h]
  have hφS : ∀ {S₁ S₂ : Set V}, B₁ ⊆ S₁ ∨ B₁ ⊆ S₂ → B₂ ⊆ S₁ ∨ B₂ ⊆ S₂ →
      ∀ v, φ v = v ∨ v ∈ S₁ ∧ φ v ∈ S₁ ∨ v ∈ S₂ ∧ φ v ∈ S₂ := fun {S₁ S₂} h₁ h₂ v => by
    rcases hφ₀ v with h | h | h
    · exact .inr (h₁.imp (fun h' => ⟨h' h, h' (hφ₁ v h).1⟩) fun h' => ⟨h' h, h' (hφ₁ v h).1⟩)
    · exact .inr (h₂.imp (fun h' => ⟨h' h, h' (hφ₂ v h).1⟩) fun h' => ⟨h' h, h' (hφ₂ v h).1⟩)
    · exact .inl h
  have hφA : ∀ v ∈ A, φ v = v := fun v hv => ((hφ₀ v).resolve_left fun h =>
    Set.disjoint_left.1 hSA' hv (.inl (hB₁ h))).resolve_left fun h =>
      Set.disjoint_left.1 hSA' hv (.inr (hB₂ h))
  have h1 := setError_fold (ends := ends) (p := P) hAS₁ (hφS (.inr (hB₁.trans hSS₁)) (.inl hB₂A))
  have h2 := setError_fold (ends := ends) (p := Q) hAT₂ (hφS (.inl hB₁A) (.inr (hB₂.trans hTT₂)))
  have h3 := setError_fold (ends := ends) (p := Q) hSA'
    (hφS (.inr (hB₁.trans Set.subset_union_left)) (.inr (hB₂.trans Set.subset_union_right)))
  have hσ : ∀ σ : V → ZMod 2, (∀ u ∈ A, ∀ v ∈ A, σ u = σ v) → ∀ B ∈ ({A, B₁, B₂} : Set (Set V)),
      ∀ u ∈ B, ∀ v ∈ B, (σ ∘ φ) u = (σ ∘ φ) v := by
    rintro σ hσ B (rfl | rfl | rfl) u hu v hv
    · rw [Function.comp_apply, Function.comp_apply, hφA u hu, hφA v hv, hσ u hu v hv]
    · exact congrArg σ ((hφ₁ v hv).2 u hu)
    · exact congrArg σ ((hφ₂ v hv).2 u hu)
  have hJφ : ∀ (σ : V → ZMod 2) v, Joined ends Q (σ ∘ φ) v (φ v) := fun σ v => by
    rcases hφ₀ v with h | h | h
    · exact hJ B₁ (.inr (.inl rfl)) _ (fun u hu v hv => congrArg σ ((hφ₁ v hv).2 u hu)) v h _
        (hφ₁ v h).1
    · exact hJ B₂ (.inr (.inr rfl)) _ (fun u hu v hv => congrArg σ ((hφ₂ v hv).2 u hu)) v h _
        (hφ₂ v h).1
    · rw [h]
      exact .refl
  have key := h V E (fold φ ends) P Q D₁ D₂ A S T A₁ S₁ A₂ T₂ r f₁ f₂ hP hD hQP hPQ hA hS hSA hAT
    (hr.mono Set.subset_union_left) (hr.mono Set.subset_union_right) (fun σ hσA u hu v hv => ?_)
    (fun σ u₁ h₁ u₂ h₂ u₃ h₃ u₄ h₄ h₁₂ h₂₃ h₃₄ h₁₃ h₂₄ => ?_) hf₁ hf₂ hf₁D hf₂D
    (fun c σ hσA => (hfσ c _ (hσ σ hσA)).1) (fun c σ hσA => (hfσ c _ (hσ σ hσA)).2) hAA₁ hSS₁
    hAS₁ hAA₂ hTT₂ hAT₂ (by rwa [h1]) (by rwa [h2]) (by simpa only [h1] using hcX)
    (by simpa only [h2] using hcY)
  · simpa only [h3] using key
  · have h4 := joined_fold (hJ A (.inl rfl) _ (hσ σ hσA A (.inl rfl)) u hu v hv)
    rwa [hφA u hu, hφA v hv] at h4
  · have h5 := (joined_of_fold hφφ (hJφ σ) h₁₃).resolve_left
      fun h => (h₁₂.trans h₂₃).ne (congrArg r h)
    have h6 := (joined_of_fold hφφ (hJφ σ) h₂₄).resolve_left
      fun h => (h₂₃.trans h₃₄).ne (congrArg r h)
    have h7 := joined_fold (hX _ u₁ h₁ u₂ h₂ u₃ h₃ u₄ h₄ h₁₂ h₂₃ h₃₄ h5.2 h6.2)
    rwa [h5.1.1, h6.1.1] at h7

end Gluing

end AdditionalLemmas.RandomBond
