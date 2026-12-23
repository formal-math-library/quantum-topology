/-
The code of a link diagram made of two link diagrams that share one component.
-/
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Lemmas.Diagram.MarkingWindow

/-!
# The code of a sum of two link diagrams

Let the crossings of a link diagram `D` be those of a diagram `D₁` and those of a diagram `D₂`,
passed through in the same way, and let `D₁` and `D₂` have one component of `D` in common, which
runs through the crossings of `D₁` on the left half of the circle and through those of `D₂` on the
right half (`Diagram.PlaneDiagram.IsLinkSum`).  This is the picture of a connected sum of links.

## Main definitions

* `Diagram.PlaneDiagram.FollowsAtCrossings`: a diagram runs through the crossings of another one.
* `Diagram.PlaneDiagram.IsLinkSum`: a diagram is a sum of two others along one component of each.

## Main results

* `Diagram.PD.presents_of_followsAtCrossings`: a code with the crossings of codes of `D₁` and `D₂`
  and with the arcs of `D` is a code of `D`.
* `Diagram.PlaneDiagram.IsLinkSum.card_free`: the components without crossings.
* `Diagram.PlaneDiagram.IsLinkSum.exists_presents_connectSum`: if the common component has crossings
  in both summands, a connected sum of codes, `Diagram.PD.connectSum`, is a code of `D`.
-/

open Set

namespace Diagram

variable {m n n₁ n₂ : ℕ} {D₁ : PlaneDiagram n₁} {D₂ : PlaneDiagram n₂} {D : PlaneDiagram n}
  {e₁ : Fin n₁ ↪ Fin n} {e₂ : Fin n₂ ↪ Fin n} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {P₁ P₂ Q : PD} {o₁ : P₁.Orientation} {o₂ : P₂.Orientation} {q : Q.Orientation}

namespace PlaneDiagram

/-- The diagram `D` runs through the crossings of the diagram `D'`: its component `e b` passes
through them with the component `b` of `D'`, at the same parameters, with the same tangent vectors
and with the same branches on top. -/
def FollowsAtCrossings (D : PlaneDiagram n) (D' : PlaneDiagram m) (e : Fin m ↪ Fin n) : Prop :=
  ∀ b t, D' b t ∈ D'.crossings → D (e b) t = D' b t ∧ deriv (D (e b)) t = deriv (D' b) t ∧
    (D.IsOver (e b) t ↔ D'.IsOver b t)

/-- A diagram that follows another one at its crossings meets them nowhere else. -/
theorem FollowsAtCrossings.mem_iff {D' : PlaneDiagram m} {e : Fin m ↪ Fin n}
    (h : D.FollowsAtCrossings D' e) {k : Fin n} {t : ℝ} :
    D k t ∈ D'.crossings ↔ ∃ b, e b = k ∧ D' b t ∈ D'.crossings := by
  constructor
  · intro hp
    obtain ⟨i, j, s, s', hi, hj, hne⟩ := id hp
    have h1 := (h i s (hi ▸ hp)).1.trans hi
    have h2 := (h j s' (hj ▸ hp)).1.trans hj
    rcases D.no_triple (h1.trans h2.symm) h2 with h3 | h3 | h3
    · exact (hne ⟨e.injective h3.1, h3.2⟩).elim
    · exact ⟨j, h3.1, by rw [← D'.apply_eq_of_sameParam (i := j) ⟨rfl, h3.2⟩, hj]; exact hp⟩
    · exact ⟨i, h3.1, by rw [← D'.apply_eq_of_sameParam (i := i) ⟨rfl, h3.2⟩, hi]; exact hp⟩
  · rintro ⟨b, rfl, hb⟩
    rwa [(h b t hb).1]

end PlaneDiagram

namespace PD

/-- A marking on a diagram `D'` places the crossings on every diagram that runs through the
crossings of `D'`. -/
theorem IsMarking.crossing_of_followsAtCrossings {D' : PlaneDiagram m} {e : Fin m ↪ Fin n}
    {P : PD} {o : P.Orientation} {comp : P.Dart → Fin m} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D' comp par) (h : D.FollowsAtCrossings D' e) (c : P.Crossing) :
    (D (e (comp (c, 0))) (par (c, 0)) = D (e (comp (c, 1))) (par (c, 1)) ∧
      ¬ SameParam (e (comp (c, 0))) (e (comp (c, 1))) (par (c, 0)) (par (c, 1))) ∧
    (P.oddOver c = true ↔ D.IsOver (e (comp (c, 1))) (par (c, 1))) ∧
    (o.out (c, 0) = o.out (c, 1) ↔ 0 < planeDet (deriv (D (e (comp (c, 0)))) (par (c, 0)))
      (deriv (D (e (comp (c, 1)))) (par (c, 1)))) := by
  obtain ⟨a0, b0, -⟩ := h _ _ (hm.mem_crossings (c, 0))
  obtain ⟨a1, b1, c1⟩ := h _ _ (hm.mem_crossings (c, 1))
  rw [a0, a1, b0, b1, c1]
  exact ⟨⟨hm.apply_eq c, fun hs => hm.not_sameParam c ⟨e.injective hs.1, hs.2⟩⟩,
    hm.oddOver_iff c, hm.out_eq_iff c⟩

/-- A marking on a diagram `D'` places an arc on every diagram `D` that has no further crossings on
the component of this arc. -/
theorem IsMarking.exists_arc_of_imp {P : PD} {o : P.Orientation} {D' : PlaneDiagram m}
    {comp : P.Dart → Fin m} {par : P.Dart → ℝ} (hm : P.IsMarking o D' comp par)
    (e : Fin m ↪ Fin n) {d : P.Dart} (hd : o.out d = true)
    (hcr : ∀ t, D (e (comp d)) t ∈ D.crossings → D' (comp d) t ∈ D'.crossings) :
    ∃ δ > 0, SameParam (e (comp (P.edge d))) (e (comp d)) (par (P.edge d)) (par d + δ) ∧
      ∀ θ ∈ Ioo 0 δ, D (e (comp d)) (par d + θ) ∉ D.crossings := by
  obtain ⟨δ, hδ, hs, hfree⟩ := hm.2.2.2.2.2.1 d hd
  exact ⟨δ, hδ, ⟨congrArg e hs.1, hs.2⟩, fun θ hθ h => hfree θ hθ (hcr _ h)⟩

/-- **The code of two diagrams side by side.**  Let the crossings of the diagram `D` be those of
`D₁` and those of `D₂`, followed in the same way, and let the code `Q` have the crossings of a code
of `D₁` and of a code of `D₂`.  If its arcs are those of `D`, then it is a code of `D`. -/
theorem presents_of_followsAtCrossings {comp₁ : P₁.Dart → Fin n₁} {par₁ : P₁.Dart → ℝ}
    {comp₂ : P₂.Dart → Fin n₂} {par₂ : P₂.Dart → ℝ} (h₁ : D.FollowsAtCrossings D₁ e₁)
    (h₂ : D.FollowsAtCrossings D₂ e₂)
    (hcr : D.crossings = D₁.crossings ∪ D₂.crossings) (hdisj : Disjoint D₁.crossings D₂.crossings)
    (m₁ : P₁.IsMarking o₁ D₁ comp₁ par₁) (m₂ : P₂.IsMarking o₂ D₂ comp₂ par₂)
    (κ : P₁.Crossing ⊕ P₂.Crossing ≃ Q.Crossing)
    (hov₁ : ∀ c, Q.oddOver (κ (.inl c)) = P₁.oddOver c)
    (hov₂ : ∀ c, Q.oddOver (κ (.inr c)) = P₂.oddOver c)
    (hout₁ : ∀ c i, q.out (κ (.inl c), i) = o₁.out (c, i))
    (hout₂ : ∀ c i, q.out (κ (.inr c), i) = o₂.out (c, i))
    (F : P₁.Dart ⊕ P₂.Dart → Q.Dart)
    (hF : F = Sum.elim (fun d => (κ (.inl d.1), d.2)) fun d => (κ (.inr d.1), d.2))
    (harc : ∀ x, Sum.elim o₁.out o₂.out x = true → ∃ y, Q.edge (F x) = F y ∧ ∃ δ > 0,
      SameParam (Sum.elim (e₁ ∘ comp₁) (e₂ ∘ comp₂) y) (Sum.elim (e₁ ∘ comp₁) (e₂ ∘ comp₂) x)
        (Sum.elim par₁ par₂ y) (Sum.elim par₁ par₂ x + δ) ∧
      ∀ θ ∈ Ioo 0 δ, D (Sum.elim (e₁ ∘ comp₁) (e₂ ∘ comp₂) x) (Sum.elim par₁ par₂ x + θ) ∉
        D.crossings)
    (hloops : Q.loops = Nat.card {i : Fin n // ∀ t, D i t ∉ D.crossings}) : Q.Presents q D := by
  let comp : Q.Dart → Fin n := fun d =>
    Sum.elim (fun c => e₁ (comp₁ (c, d.2))) (fun c => e₂ (comp₂ (c, d.2))) (κ.symm d.1)
  let par : Q.Dart → ℝ := fun d =>
    Sum.elim (fun c => par₁ (c, d.2)) (fun c => par₂ (c, d.2)) (κ.symm d.1)
  have c₁ : ∀ c i, comp (κ (.inl c), i) = e₁ (comp₁ (c, i)) := fun c i => by simp [comp]
  have c₂ : ∀ c i, comp (κ (.inr c), i) = e₂ (comp₂ (c, i)) := fun c i => by simp [comp]
  have r₁ : ∀ c i, par (κ (.inl c), i) = par₁ (c, i) := fun c i => by simp [par]
  have r₂ : ∀ c i, par (κ (.inr c), i) = par₂ (c, i) := fun c i => by simp [par]
  have hFC : ∀ x, comp (F x) = Sum.elim (e₁ ∘ comp₁) (e₂ ∘ comp₂) x := by
    rw [hF]; rintro (d | d); exacts [c₁ _ _, c₂ _ _]
  have hFR : ∀ x, par (F x) = Sum.elim par₁ par₂ x := by
    rw [hF]; rintro (d | d); exacts [r₁ _ _, r₂ _ _]
  have hFs : ∀ d, ∃ x, F x = d := by
    rintro ⟨c, i⟩
    obtain ⟨c | c, rfl⟩ := κ.surjective c
    · exact ⟨.inl (c, i), by rw [hF]; rfl⟩
    · exact ⟨.inr (c, i), by rw [hF]; rfl⟩
  have pt₁ : ∀ c : P₁.Crossing,
      D (e₁ (comp₁ (c, 0))) (par₁ (c, 0)) = D₁ (comp₁ (c, 0)) (par₁ (c, 0)) :=
    fun c => (h₁ _ _ (m₁.mem_crossings _)).1
  have pt₂ : ∀ c : P₂.Crossing,
      D (e₂ (comp₂ (c, 0))) (par₂ (c, 0)) = D₂ (comp₂ (c, 0)) (par₂ (c, 0)) :=
    fun c => (h₂ _ _ (m₂.mem_crossings _)).1
  refine ⟨comp, par, ?_, fun c => ?_, fun c => ?_, fun c => ?_,
    ⟨fun c _ => ?_, fun c _ c' _ h => ?_, fun p hp => ?_⟩, fun d hd => ?_, hloops⟩
  · rintro ⟨c, i⟩
    obtain ⟨c | c, rfl⟩ := κ.surjective c
    · exact ⟨(c₁ _ _).trans ((congrArg e₁ (m₁.comp_opp (c, i))).trans (c₁ _ _).symm),
        (r₁ _ _).trans ((m₁.par_opp (c, i)).trans (r₁ _ _).symm)⟩
    · exact ⟨(c₂ _ _).trans ((congrArg e₂ (m₂.comp_opp (c, i))).trans (c₂ _ _).symm),
        (r₂ _ _).trans ((m₂.par_opp (c, i)).trans (r₂ _ _).symm)⟩
  · obtain ⟨c | c, rfl⟩ := κ.surjective c
    · rw [c₁, c₁, r₁, r₁]; exact (m₁.crossing_of_followsAtCrossings h₁ c).1
    · rw [c₂, c₂, r₂, r₂]; exact (m₂.crossing_of_followsAtCrossings h₂ c).1
  · obtain ⟨c | c, rfl⟩ := κ.surjective c
    · rw [c₁, r₁, hov₁]; exact (m₁.crossing_of_followsAtCrossings h₁ c).2.1
    · rw [c₂, r₂, hov₂]; exact (m₂.crossing_of_followsAtCrossings h₂ c).2.1
  · obtain ⟨c | c, rfl⟩ := κ.surjective c
    · rw [c₁, c₁, r₁, r₁, hout₁, hout₁]; exact (m₁.crossing_of_followsAtCrossings h₁ c).2.2
    · rw [c₂, c₂, r₂, r₂, hout₂, hout₂]; exact (m₂.crossing_of_followsAtCrossings h₂ c).2.2
  · show D (comp (c, 0)) (par (c, 0)) ∈ D.crossings
    obtain ⟨c | c, rfl⟩ := κ.surjective c
    · rw [c₁, r₁, pt₁, hcr]; exact .inl (m₁.mem_crossings _)
    · rw [c₂, r₂, pt₂, hcr]; exact .inr (m₂.mem_crossings _)
  · replace h : D (comp (c, 0)) (par (c, 0)) = D (comp (c', 0)) (par (c', 0)) := h
    obtain ⟨c | c, rfl⟩ := κ.surjective c <;> obtain ⟨c' | c', rfl⟩ := κ.surjective c'
    · rw [c₁, r₁, pt₁, c₁, r₁, pt₁] at h
      rw [m₁.bijOn.injOn (mem_univ _) (mem_univ _) h]
    · rw [c₁, r₁, pt₁, c₂, r₂, pt₂] at h
      exact (disjoint_left.1 hdisj (m₁.mem_crossings (c, 0)) (h ▸ m₂.mem_crossings (c', 0))).elim
    · rw [c₂, r₂, pt₂, c₁, r₁, pt₁] at h
      exact (disjoint_left.1 hdisj (m₁.mem_crossings (c', 0)) (h ▸ m₂.mem_crossings (c, 0))).elim
    · rw [c₂, r₂, pt₂, c₂, r₂, pt₂] at h
      rw [m₂.bijOn.injOn (mem_univ _) (mem_univ _) h]
  · rw [hcr] at hp
    rcases hp with hp | hp
    · obtain ⟨c, -, hc⟩ := m₁.bijOn.surjOn hp
      refine ⟨κ (.inl c), mem_univ _, ?_⟩
      show D (comp _) (par _) = p
      rw [c₁, r₁, pt₁]; exact hc
    · obtain ⟨c, -, hc⟩ := m₂.bijOn.surjOn hp
      refine ⟨κ (.inr c), mem_univ _, ?_⟩
      show D (comp _) (par _) = p
      rw [c₂, r₂, pt₂]; exact hc
  · obtain ⟨x, rfl⟩ := hFs d
    have hx : Sum.elim o₁.out o₂.out x = true := by
      rw [← hd, hF]
      rcases x with x | x
      exacts [(hout₁ _ _).symm, (hout₂ _ _).symm]
    obtain ⟨y, hy, hδ⟩ := harc x hx
    rwa [hy, hFC, hFC, hFR, hFR]

end PD

namespace PlaneDiagram

open PD

/-- The diagram `D` is a sum of the diagrams `D₁` and `D₂` along their components `i₁` and `i₂`:
its crossings are those of `D₁` and those of `D₂`, followed in the same way; its components are
those of `D₁` and `D₂`, except that one component runs through the crossings of `i₁` on the left
half of the circle and through the crossings of `i₂` on the right half. -/
structure IsLinkSum (D₁ : PlaneDiagram n₁) (D₂ : PlaneDiagram n₂) (D : PlaneDiagram n)
    (e₁ : Fin n₁ ↪ Fin n) (e₂ : Fin n₂ ↪ Fin n) (i₁ : Fin n₁) (i₂ : Fin n₂) : Prop where
  /-- The sum follows the first summand at its crossings. -/
  left : D.FollowsAtCrossings D₁ e₁
  /-- The sum follows the second summand at its crossings. -/
  right : D.FollowsAtCrossings D₂ e₂
  /-- The sum has no further crossings. -/
  crossings_eq : D.crossings = D₁.crossings ∪ D₂.crossings
  /-- The two summands have no common crossing. -/
  disjoint : Disjoint D₁.crossings D₂.crossings
  /-- The two summands have one component of the sum in common. -/
  apply_eq_iff : ∀ b c, e₁ b = e₂ c ↔ b = i₁ ∧ c = i₂
  /-- The sum has no further components. -/
  card_eq : n + 1 = n₁ + n₂
  /-- The crossings of the first summand on the common component. -/
  cos_neg : ∀ t, D₁ i₁ t ∈ D₁.crossings → Real.cos t < 0
  /-- The crossings of the second summand on the common component. -/
  cos_pos : ∀ t, D₂ i₂ t ∈ D₂.crossings → 0 < Real.cos t

namespace IsLinkSum

/-- The parameters at which a sum passes through its crossings. -/
theorem mem_iff (h : IsLinkSum D₁ D₂ D e₁ e₂ i₁ i₂) {k : Fin n} {t : ℝ} : D k t ∈ D.crossings ↔
    (∃ b, e₁ b = k ∧ D₁ b t ∈ D₁.crossings) ∨ ∃ c, e₂ c = k ∧ D₂ c t ∈ D₂.crossings := by
  rw [h.crossings_eq, mem_union, h.left.mem_iff, h.right.mem_iff]

/-- The components without crossings of a sum are those of the summands if both common components
have crossings, and one less otherwise. -/
theorem card_free (h : IsLinkSum D₁ D₂ D e₁ e₂ i₁ i₂) :
    (((∃ t, D₁ i₁ t ∈ D₁.crossings) ∧ ∃ t, D₂ i₂ t ∈ D₂.crossings) →
      Nat.card {k // ∀ t, D k t ∉ D.crossings} = Nat.card {b // ∀ t, D₁ b t ∉ D₁.crossings} +
        Nat.card {c // ∀ t, D₂ c t ∉ D₂.crossings}) ∧
    (¬ ((∃ t, D₁ i₁ t ∈ D₁.crossings) ∧ ∃ t, D₂ i₂ t ∈ D₂.crossings) →
      Nat.card {k // ∀ t, D k t ∉ D.crossings} + 1 = Nat.card {b // ∀ t, D₁ b t ∉ D₁.crossings} +
        Nat.card {c // ∀ t, D₂ c t ∉ D₂.crossings}) := by
  have hfree : ∀ {m : ℕ} (X : PlaneDiagram m), Nat.card {k // ∀ t, X k t ∉ X.crossings} +
      {k | ∃ t, X k t ∈ X.crossings}.ncard = m := fun {m} X => by
    have h1 := Set.ncard_add_ncard_compl {k | ∀ t, X k t ∉ X.crossings}
    have h2 : {k | ∀ t, X k t ∉ X.crossings}ᶜ = {k | ∃ t, X k t ∈ X.crossings} := by ext; simp
    rwa [Nat.card_fin, h2] at h1
  have hu : {k | ∃ t, D k t ∈ D.crossings} = e₁ '' {b | ∃ t, D₁ b t ∈ D₁.crossings} ∪
      e₂ '' {c | ∃ t, D₂ c t ∈ D₂.crossings} := by
    ext k
    simp only [h.mem_iff, mem_ofPred_eq, mem_union, mem_image, exists_or]
    constructor
    · rintro (⟨t, b, hb, ht⟩ | ⟨t, c, hc, ht⟩)
      exacts [.inl ⟨b, ⟨t, ht⟩, hb⟩, .inr ⟨c, ⟨t, ht⟩, hc⟩]
    · rintro (⟨b, ⟨t, ht⟩, hb⟩ | ⟨c, ⟨t, ht⟩, hc⟩)
      exacts [.inl ⟨t, b, hb, ht⟩, .inr ⟨t, c, hc, ht⟩]
  have hi : ∀ k, k ∈ e₁ '' {b | ∃ t, D₁ b t ∈ D₁.crossings} ∩
      e₂ '' {c | ∃ t, D₂ c t ∈ D₂.crossings} ↔
        k = e₁ i₁ ∧ (∃ t, D₁ i₁ t ∈ D₁.crossings) ∧ ∃ t, D₂ i₂ t ∈ D₂.crossings := by
    intro k
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, c, hc, hbc⟩
      obtain ⟨rfl, rfl⟩ := (h.apply_eq_iff b c).1 hbc.symm
      exact ⟨rfl, hb, hc⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨⟨_, h1, rfl⟩, _, h2, ((h.apply_eq_iff i₁ i₂).2 ⟨rfl, rfl⟩).symm⟩
  have hn := Set.ncard_union_add_ncard_inter (e₁ '' {b | ∃ t, D₁ b t ∈ D₁.crossings})
    (e₂ '' {c | ∃ t, D₂ c t ∈ D₂.crossings})
  rw [← hu, Set.ncard_image_of_injective _ e₁.injective,
    Set.ncard_image_of_injective _ e₂.injective] at hn
  have f := hfree D
  have f₁ := hfree D₁
  have f₂ := hfree D₂
  have hc := h.card_eq
  constructor
  · intro hb
    have : e₁ '' {b | ∃ t, D₁ b t ∈ D₁.crossings} ∩ e₂ '' {c | ∃ t, D₂ c t ∈ D₂.crossings} =
        {e₁ i₁} := by ext k; rw [hi]; simp [hb]
    rw [this, Set.ncard_singleton] at hn
    omega
  · intro hb
    have : e₁ '' {b | ∃ t, D₁ b t ∈ D₁.crossings} ∩ e₂ '' {c | ∃ t, D₂ c t ∈ D₂.crossings} = ∅ := by
      ext k; rw [hi]; simp [hb]
    rw [this, Set.ncard_empty] at hn
    omega

/-- If both common components have crossings, a connected sum of codes of the two summands is a code
of the sum. -/
theorem exists_presents_connectSum (h : IsLinkSum D₁ D₂ D e₁ e₂ i₁ i₂)
    (h₁ : P₁.Presents o₁ D₁) (h₂ : P₂.Presents o₂ D₂) (hc₁ : ∃ t, D₁ i₁ t ∈ D₁.crossings)
    (hc₂ : ∃ t, D₂ i₂ t ∈ D₂.crossings) :
    ∃ (a : P₁.Dart) (b : P₂.Dart) (ha : o₁.out a = true) (hb : o₂.out b = true),
      (P₁.connectSum a P₂ b).Presents (o₁.connectSum o₂ (ha.trans hb.symm)) D := by
  classical
  have hpi := Real.pi_pos
  obtain ⟨comp₁, par₁', hm₁'⟩ := h₁
  obtain ⟨comp₂, par₂', hm₂'⟩ := h₂
  obtain ⟨par₁, a, m₁, hai, ha, w₁, harc₁, hlast₁⟩ :=
    hm₁'.exists_window hc₁ (ω := Real.pi / 2) (fun t ht hcr => by
      have hcos := h.cos_neg t hcr
      refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, ?_⟩
      · rw [← e, Real.cos_pi_div_two] at hcos
        exact lt_irrefl _ hcos
      · by_contra hcon
        rw [not_lt] at hcon
        have := Real.cos_nonneg_of_mem_Icc (x := t - 2 * Real.pi)
          ⟨by linarith, by linarith [ht.2]⟩
        rw [Real.cos_sub_two_pi] at this
        linarith)
  obtain ⟨par₂, b, m₂, hbi, hb, w₂, harc₂, hlast₂⟩ :=
    hm₂'.exists_window hc₂ (ω := -(Real.pi / 2)) (fun t ht hcr => by
      have hcos := h.cos_pos t hcr
      refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, ?_⟩
      · rw [← e, Real.cos_neg, Real.cos_pi_div_two] at hcos
        exact lt_irrefl _ hcos
      · by_contra hcon
        rw [not_lt] at hcon
        have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := t) (by linarith)
          (by linarith [ht.2])
        linarith)
  have hi : e₁ i₁ = e₂ i₂ := (h.apply_eq_iff _ _).2 ⟨rfl, rfl⟩
  have hae : comp₁ (P₁.edge a) = i₁ := (m₁.comp_edge a).trans hai
  have hbe : comp₂ (P₂.edge b) = i₂ := (m₂.comp_edge b).trans hbi
  have wa := w₁ a hai
  have wb := w₂ b hbi
  have wa' := w₁ _ hae
  have wb' := w₂ _ hbe
  -- the crossings of the sum on the common component
  have hmem : ∀ t, D (e₁ i₁) t ∈ D.crossings → D₁ i₁ t ∈ D₁.crossings ∨ D₂ i₂ t ∈ D₂.crossings := by
    intro t ht
    rcases h.mem_iff.1 ht with ⟨c, hc, hct⟩ | ⟨c, hc, hct⟩
    · exact .inl (e₁.injective hc ▸ hct)
    · exact .inr (((h.apply_eq_iff _ _).1 hc.symm).2 ▸ hct)
  refine ⟨a, b, ha, hb, presents_of_followsAtCrossings h.left h.right h.crossings_eq h.disjoint
    m₁ m₂ finSumFinEquiv connectSum_oddOver_castAdd connectSum_oddOver_natAdd
    (fun c i => Orientation.connectSum_out_sumInl (c, i))
    (fun c i => Orientation.connectSum_out_sumInr (c, i)) _ rfl ?_ ?_⟩
  · rintro (d | d) hd
    · by_cases hda : d = a
      · subst hda
        refine ⟨.inr (P₂.edge b), connectSum_edge_sumInl_self,
          par₂ (P₂.edge b) + 2 * Real.pi - par₁ d, by linarith [wa.2, wb'.1], ⟨?_, -1, ?_⟩,
          fun θ hθ hx => ?_⟩
        · show e₂ (comp₂ (P₂.edge b)) = e₁ (comp₁ d)
          rw [hbe, hai, hi]
        · simp only [Sum.elim_inl, Sum.elim_inr]
          push_cast
          ring
        · replace hx : D (e₁ (comp₁ d)) (par₁ d + θ) ∈ D.crossings := hx
          rw [hai] at hx
          rcases hmem _ hx with hx | hx
          · exact hlast₁ _ ⟨by linarith [hθ.1], by linarith [hθ.2, wb'.2, wa'.1]⟩ hx
          · exact hlast₂ _ ⟨by linarith [hθ.1, wa.1, wb.2], by linarith [hθ.2]⟩ hx
      · have hde : d ≠ P₁.edge a := by
          rintro rfl
          rw [Sum.elim_inl, o₁.out_edge, ha] at hd
          exact Bool.false_ne_true hd
        refine ⟨.inl (P₁.edge d), connectSum_edge_sumInl_of_ne hda hde, ?_⟩
        by_cases hdi : comp₁ d = i₁
        · obtain ⟨hlt, hfree⟩ := harc₁ d hdi hd hda
          have v := w₁ d hdi
          have v' := w₁ (P₁.edge d) ((m₁.comp_edge d).trans hdi)
          refine ⟨par₁ (P₁.edge d) - par₁ d, by linarith, ⟨congrArg e₁ (m₁.comp_edge d), 0, ?_⟩,
            fun θ hθ hx => ?_⟩
          · simp only [Sum.elim_inl]
            push_cast
            ring
          · replace hx : D (e₁ (comp₁ d)) (par₁ d + θ) ∈ D.crossings := hx
            rw [hdi] at hx
            rcases hmem _ hx with hx | hx
            · exact hfree _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hx
            · have := h.cos_pos _ hx
              have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := par₁ d + θ)
                (by linarith [hθ.1, v.1]) (by linarith [hθ.2, v'.2])
              linarith
        · refine m₁.exists_arc_of_imp e₁ hd fun t ht => ?_
          rcases h.mem_iff.1 ht with ⟨c, hc, hct⟩ | ⟨c, hc, hct⟩
          · exact e₁.injective hc ▸ hct
          · exact absurd ((h.apply_eq_iff _ _).1 hc.symm).1 hdi
    · by_cases hdb : d = b
      · subst hdb
        refine ⟨.inl (P₁.edge a), connectSum_edge_sumInr_self, par₁ (P₁.edge a) - par₂ d,
          by linarith [wb.2, wa'.1], ⟨?_, 0, ?_⟩, fun θ hθ hx => ?_⟩
        · show e₁ (comp₁ (P₁.edge a)) = e₂ (comp₂ d)
          rw [hae, hbi, hi]
        · simp only [Sum.elim_inl, Sum.elim_inr]
          push_cast
          ring
        · replace hx : D (e₂ (comp₂ d)) (par₂ d + θ) ∈ D.crossings := hx
          rw [hbi, ← hi] at hx
          rcases hmem _ hx with hx | hx
          · rw [← D₁.periodic] at hx
            exact hlast₁ _ ⟨by linarith [hθ.1, wb.1, wa.2], by linarith [hθ.2]⟩ hx
          · exact hlast₂ _ ⟨by linarith [hθ.1], by linarith [hθ.2, wa'.2, wb'.1]⟩ hx
      · have hde : d ≠ P₂.edge b := by
          rintro rfl
          rw [Sum.elim_inr, o₂.out_edge, hb] at hd
          exact Bool.false_ne_true hd
        refine ⟨.inr (P₂.edge d), connectSum_edge_sumInr_of_ne hdb hde, ?_⟩
        by_cases hdi : comp₂ d = i₂
        · obtain ⟨hlt, hfree⟩ := harc₂ d hdi hd hdb
          have v := w₂ d hdi
          have v' := w₂ (P₂.edge d) ((m₂.comp_edge d).trans hdi)
          refine ⟨par₂ (P₂.edge d) - par₂ d, by linarith, ⟨congrArg e₂ (m₂.comp_edge d), 0, ?_⟩,
            fun θ hθ hx => ?_⟩
          · simp only [Sum.elim_inr]
            push_cast
            ring
          · replace hx : D (e₂ (comp₂ d)) (par₂ d + θ) ∈ D.crossings := hx
            rw [hdi, ← hi] at hx
            rcases hmem _ hx with hx | hx
            · have := h.cos_neg _ hx
              have := Real.cos_pos_of_mem_Ioo (x := par₂ d + θ)
                ⟨by linarith [hθ.1, v.1], by linarith [hθ.2, v'.2]⟩
              linarith
            · exact hfree _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hx
        · refine m₂.exists_arc_of_imp e₂ hd fun t ht => ?_
          rcases h.mem_iff.1 ht with ⟨c, hc, hct⟩ | ⟨c, hc, hct⟩
          · exact absurd ((h.apply_eq_iff _ _).1 hc).2 hdi
          · exact e₂.injective hc ▸ hct
  · rw [connectSum_loops, m₁.loops_eq, m₂.loops_eq, h.card_free.1 ⟨hc₁, hc₂⟩]

end IsLinkSum

end PlaneDiagram

end Diagram
