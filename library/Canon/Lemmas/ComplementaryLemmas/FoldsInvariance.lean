import Canon.CategoryTheory.Folds.Basic

/-!
# Formulas are invariant under equivalence of structures

A fibrewise surjection `σ : P ⟶ M` preserves and reflects the truth of every well-formed formula
under every interpretation of its free variables
(`ComplementaryLemmas.Folds.satisfies_iff_of_isFiberwiseSurjective`). So two structures that are
equivalent in a context satisfy the same formulas in it (Makkai's theorem,
`ComplementaryLemmas.Folds.satisfies_iff_of_equivalentInContext`).

## See more

* Riehl–Verity, Elements of ∞-category theory, Theorem 11.2.28.
-/

universe w v u

open CategoryTheory MorphismProperty FoldsSignature FoldsSignature.Formula

namespace ComplementaryLemmas.Folds

variable {C : Type u} [Category.{v} C] {L : FoldsSignature C} {Γ P M N : C ⥤ Type w}
  {S : Set (Var Γ)} {x : Var Γ}

/-- A family of elements of `M`, one for each variable in `S`, respects dependencies: it commutes
with the action of the arrows between kinds. -/
def RespectsDep (α : (z : S) → M.obj z.1.1) : Prop :=
  ∀ (z w : S) (g : z.1.1 ⟶ w.1.1), Γ.map g z.1.2 = w.1.2 → M.map g (α z) = α w

/-- `a` lies in the fibre in which the values of `x` range, given the values `α` of the variables
on which `x` depends. -/
def MemFibre (α : (z : ↑(S ∪ dep x)) → M.obj z.1.1) (a : M.obj x.1) : Prop :=
  ∀ p : NonidArrow x.1, M.map p.1.2 a = α ⟨⟨p.1.1, Γ.map p.1.2 x.2⟩, .inr ⟨p, rfl⟩⟩

open Classical in
/-- The family `α(a/x)`: the value `a` at `x`, and `α` at the other variables in `S`. -/
noncomputable def substValue (α : (z : ↑((S \ {x}) ∪ dep x)) → M.obj z.1.1) (a : M.obj x.1)
    (z : S) : M.obj z.1.1 :=
  if h : z.1 = x then h ▸ a else α ⟨z, .inl ⟨z.2, h⟩⟩

theorem apply_congr (α : (z : S) → M.obj z.1.1) {K : C} {c c' : Γ.obj K} (h : c = c')
    (hc : ⟨K, c⟩ ∈ S) (hc' : ⟨K, c'⟩ ∈ S) : α ⟨⟨K, c⟩, hc⟩ = α ⟨⟨K, c'⟩, hc'⟩ := by
  subst h
  rfl

/-- If no variable in `S` depends on `x`, then `α(a/x)` respects dependencies. -/
theorem respectsDep_substValue (hx : ∀ z ∈ S, x ∉ dep z)
    {α : (z : ↑((S \ {x}) ∪ dep x)) → M.obj z.1.1} (hα : RespectsDep α) {a : M.obj x.1}
    (ha : MemFibre α a) : RespectsDep (substValue α a) := by
  rintro ⟨z, hz⟩ ⟨w, hw⟩ g hg
  by_cases hg' : identities C g
  · obtain ⟨K, c⟩ := z
    obtain ⟨K', c'⟩ := w
    dsimp only at g hg hg'
    cases hg'
    obtain rfl : c = c' := by
      rw [← hg]
      exact (congrArg (fun f : Γ.obj K ⟶ Γ.obj K ↦ f c) (Γ.map_id K)).symm
    exact congrArg (fun f : M.obj K ⟶ M.obj K ↦ f _) (M.map_id K)
  · have hwx : w ≠ x := by
      rintro rfl
      exact hx z hz ⟨⟨⟨_, g⟩, hg'⟩, Sigma.ext rfl (heq_of_eq hg)⟩
    by_cases hzx : z = x
    · subst hzx
      rw [substValue, substValue, dif_pos rfl, dif_neg hwx]
      exact (ha ⟨⟨_, g⟩, hg'⟩).trans (apply_congr α hg _ _)
    · rw [substValue, substValue, dif_neg hzx, dif_neg hwx]
      exact hα ⟨z, .inl ⟨hz, hzx⟩⟩ ⟨w, .inl ⟨hw, hwx⟩⟩ g hg

theorem app_substValue (σ : P ⟶ M) (α : (z : ↑((S \ {x}) ∪ dep x)) → P.obj z.1.1)
    (a : P.obj x.1) (z : S) :
    σ.app _ (substValue α a z) = substValue (fun z ↦ σ.app _ (α z)) (σ.app _ a) z := by
  obtain ⟨z, hz⟩ := z
  by_cases h : z = x
  · subst h
    rw [substValue, substValue, dif_pos rfl, dif_pos rfl]
  · rw [substValue, substValue, dif_neg h, dif_neg h]

theorem MemFibre.app {α : (z : ↑(S ∪ dep x)) → P.obj z.1.1} {a : P.obj x.1} (ha : MemFibre α a)
    (σ : P ⟶ M) : MemFibre (fun z ↦ σ.app _ (α z)) (σ.app _ a) := fun p ↦
  (congrArg (fun f : P.obj x.1 ⟶ M.obj p.1.1 ↦ f a) (σ.naturality p.1.2)).symm.trans
    (congrArg (σ.app p.1.1) (ha p))

/-- Along a fibrewise surjection every element of the fibre of `M` comes from the fibre of `P`. -/
theorem exists_memFibre_app_eq {σ : P ⟶ M} (hσ : IsFiberwiseSurjective σ)
    {α : (z : ↑(S ∪ dep x)) → P.obj z.1.1} (hα : RespectsDep α) {b : M.obj x.1}
    (hb : MemFibre (fun z ↦ σ.app _ (α z)) b) : ∃ a, MemFibre α a ∧ σ.app _ a = b :=
  hσ x.1 b ⟨fun p ↦ α ⟨⟨p.1.1, Γ.map p.1.2 x.2⟩, .inr ⟨p, rfl⟩⟩, fun p q g hg ↦
    hα ⟨⟨p.1.1, Γ.map p.1.2 x.2⟩, .inr ⟨p, rfl⟩⟩ ⟨⟨q.1.1, Γ.map q.1.2 x.2⟩, .inr ⟨q, rfl⟩⟩ g
      ((congrArg (fun f : Γ.obj x.1 ⟶ Γ.obj q.1.1 ↦ f x.2) (Γ.map_comp p.1.2 g)).symm.trans
        (congrArg (fun f ↦ Γ.map f x.2) hg))⟩
    fun p ↦ (hb p).symm

/-- The step of the induction at a quantifier. -/
theorem satisfies_substValue_iff {σ : P ⟶ M} {φ : L.Formula Γ}
    (hφ : φ.WellFormed ∧ ∀ z ∈ φ.vars, x ∉ dep z)
    (ih : φ.WellFormed → ∀ α : (z : φ.vars) → P.obj z.1.1, RespectsDep α →
      (φ.Satisfies P α ↔ φ.Satisfies M fun z ↦ σ.app _ (α z)))
    {α : (z : ↑((φ.vars \ {x}) ∪ dep x)) → P.obj z.1.1} (hα : RespectsDep α) {a : P.obj x.1}
    (ha : MemFibre α a) :
    φ.Satisfies P (substValue α a) ↔
      φ.Satisfies M (substValue (fun z ↦ σ.app _ (α z)) (σ.app _ a)) := by
  rw [ih hφ.1 _ (respectsDep_substValue hφ.2 hα ha), ← funext (app_substValue σ α a)]

/-- A fibrewise surjection preserves and reflects the truth of well-formed formulas. -/
theorem satisfies_iff_of_isFiberwiseSurjective {σ : P ⟶ M} (hσ : IsFiberwiseSurjective σ)
    (φ : L.Formula Γ) (hφ : φ.WellFormed) (α : (z : φ.vars) → P.obj z.1.1) (hα : RespectsDep α) :
    φ.Satisfies P α ↔ φ.Satisfies M fun z ↦ σ.app _ (α z) := by
  induction φ with
  | atom r =>
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨σ.app _ m, fun p ↦ (congrArg (fun f : P.obj r.rel ⟶ M.obj p.1.1 ↦ f m)
        (σ.naturality p.1.2)).symm.trans (congrArg (σ.app p.1.1) (hm p))⟩
    · rintro ⟨m, hm⟩
      obtain ⟨z, hz, -⟩ := hσ r.rel m ⟨fun p ↦ α ⟨⟨p.1.1, r.args.1 p⟩, p, rfl⟩, fun p q g hg ↦
        hα ⟨⟨p.1.1, r.args.1 p⟩, p, rfl⟩ ⟨⟨q.1.1, r.args.1 q⟩, q, rfl⟩ g (r.args.2 p q g hg)⟩
        fun p ↦ (hm p).symm
      exact ⟨z, hz⟩
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ hφ.1 _ fun z w g h ↦ hα ⟨z, .inl z.2⟩ ⟨w, .inl w.2⟩ g h)
      (ihψ hφ.2 _ fun z w g h ↦ hα ⟨z, .inr z.2⟩ ⟨w, .inr w.2⟩ g h)
  | or φ ψ ihφ ihψ =>
    exact or_congr (ihφ hφ.1 _ fun z w g h ↦ hα ⟨z, .inl z.2⟩ ⟨w, .inl w.2⟩ g h)
      (ihψ hφ.2 _ fun z w g h ↦ hα ⟨z, .inr z.2⟩ ⟨w, .inr w.2⟩ g h)
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ hφ.1 _ fun z w g h ↦ hα ⟨z, .inl z.2⟩ ⟨w, .inl w.2⟩ g h)
      (ihψ hφ.2 _ fun z w g h ↦ hα ⟨z, .inr z.2⟩ ⟨w, .inr w.2⟩ g h)
  | all x φ ih =>
    refine ⟨fun h b hb ↦ ?_, fun h a ha ↦
      (satisfies_substValue_iff hφ.2 ih hα ha).2 (h _ (MemFibre.app ha σ))⟩
    obtain ⟨a, ha, rfl⟩ := exists_memFibre_app_eq hσ hα hb
    exact (satisfies_substValue_iff hφ.2 ih hα ha).1 (h a ha)
  | ex x φ ih =>
    refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨_, MemFibre.app ha σ, (satisfies_substValue_iff hφ.2 ih hα ha).1 h⟩,
      fun ⟨b, hb, h⟩ ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := exists_memFibre_app_eq hσ hα hb
    exact ⟨a, ha, (satisfies_substValue_iff hφ.2 ih hα ha).2 h⟩

/-- Makkai's theorem: structures that are equivalent in a context satisfy the same formulas in it
(Riehl–Verity, Theorem 11.2.28). -/
theorem satisfies_iff_of_equivalentInContext {α : Γ ⟶ M} {β : Γ ⟶ N}
    (h : L.EquivalentInContext α β) (φ : L.Formula Γ) (hφ : φ.WellFormed) :
    φ.Satisfies M (fun z ↦ α.app _ z.1.2) ↔ φ.Satisfies N fun z ↦ β.app _ z.1.2 := by
  obtain ⟨P, -, γ, σ, ρ, hσ, hρ, rfl, rfl⟩ := h
  have hγ : RespectsDep fun z : φ.vars ↦ γ.app _ z.1.2 := fun z w g hg ↦
    (congrArg (fun f : Γ.obj z.1.1 ⟶ P.obj w.1.1 ↦ f z.1.2) (γ.naturality g)).symm.trans
      (congrArg (γ.app w.1.1) hg)
  exact (satisfies_iff_of_isFiberwiseSurjective hσ φ hφ _ hγ).symm.trans
    (satisfies_iff_of_isFiberwiseSurjective hρ φ hφ _ hγ)

end ComplementaryLemmas.Folds
