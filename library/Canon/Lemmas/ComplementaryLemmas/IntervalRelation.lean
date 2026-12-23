import Canon.ChainFactorization.CalabiYau.Extended

/-!
# The functor of a relation

For a relation `r` on a set `Λ`, the ground ring at every sequence of intervals that join related
objects and zero at the other sequences form an h-split symmetric monoidal functor on sequences of
intervals.  It belongs to a category with set of objects `Λ` only if the relation is a preorder.
-/

universe w u

open CategoryTheory ChainFactorization
open scoped TensorProduct

namespace ComplementaryLemmas.IntervalRelation

noncomputable section

variable (K : Type w) [CommRing K] {Λ : Type u} (r : Λ → Λ → Prop)

/-- All intervals of the sequence are pairs of related objects. -/
def Related (α : List (Λ × Λ)) : Prop := ∀ p ∈ α, r p.1 p.2

variable {r} in
theorem related_append {α β : List (Λ × Λ)} : Related r (α ++ β) ↔ Related r α ∧ Related r β := by
  simp only [Related, List.mem_append, or_imp, forall_and]

variable {r} in
theorem Related.perm {α β : List (Λ × Λ)} (h : Related r α) (σ : IntervalPerm α β) :
    Related r β := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.get_of_mem hp
  obtain ⟨j, rfl⟩ := σ.equiv.surjective i
  rw [σ.get_equiv]
  exact h _ (List.get_mem _ _)

/-- The ground ring if all intervals are pairs of related objects, and zero otherwise. -/
def value (α : List (Λ × Λ)) : Submodule K K where
  carrier := {x | ¬ Related r α → x = 0}
  zero_mem' _ := rfl
  add_mem' hx hy h := by rw [hx h, hy h, add_zero]
  smul_mem' c x hx h := by rw [hx h, smul_zero]

/-- The complexes, in degree zero. -/
abbrev relationFamily : ComplexFamily.{w, w} K (List (Λ × Λ)) where
  obj α := ModuleCat.of K (value K r α)
  deg _ n := if n = 0 then ⊤ else ⊥
  decomposition _ := DirectSum.IsInternal.chooseDecomposition _ (by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun n => ?_, top_unique (le_iSup_of_le (0 : ℤ) (by simp))⟩
    by_cases h : n = 0
    · subst h
      simp +contextual
    · simp [h])
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl

/-- The product of two values. -/
def mulValue (α β : List (Λ × Λ)) :
    value K r α ⊗[K] value K r β →ₗ[K] value K r (α ++ β) :=
  TensorProduct.lift (LinearMap.mk₂ K (fun x y => ⟨x.1 * y.1, fun h => by
      by_cases hα : Related r α
      · rw [y.2 fun hβ => h (related_append.2 ⟨hα, hβ⟩), mul_zero]
      · rw [x.2 hα, zero_mul]⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _)))

/-- The comparison maps are isomorphisms: the example is split. -/
theorem bijective_mulValue (α β : List (Λ × Λ)) : Function.Bijective (mulValue K r α β) := by
  by_cases h : Related r (α ++ β)
  · obtain ⟨hα, hβ⟩ := related_append.1 h
    let e (γ : List (Λ × Λ)) (hγ : Related r γ) : value K r γ ≃ₗ[K] K :=
      LinearEquiv.ofBijective (value K r γ).subtype
        ⟨Subtype.val_injective, fun x => ⟨⟨x, fun h => (h hγ).elim⟩, rfl⟩⟩
    have he : mulValue K r α β = ((TensorProduct.congr (e α hα) (e β hβ)).trans
        ((TensorProduct.lid K K).trans (e _ h).symm)).toLinearMap :=
      TensorProduct.ext' fun x y => (e _ h).injective (by
        change x.1 * y.1 = e _ h ((e _ h).symm (x.1 • y.1))
        rw [LinearEquiv.apply_symm_apply, smul_eq_mul])
    rw [he]
    exact LinearEquiv.bijective _
  · have h₁ : Subsingleton (value K r (α ++ β)) :=
      ⟨fun x y => Subtype.ext ((x.2 h).trans (y.2 h).symm)⟩
    have h₂ : ∀ z : value K r α ⊗[K] value K r β, z = 0 := fun z => by
      induction z with
      | zero => rfl
      | add x y hx hy => rw [hx, hy, add_zero]
      | tmul x y =>
        by_cases hα : Related r α
        · rw [show y = 0 from Subtype.ext (y.2 fun hβ => h (related_append.2 ⟨hα, hβ⟩)),
            TensorProduct.tmul_zero]
        · rw [show x = 0 from Subtype.ext (x.2 hα), TensorProduct.zero_tmul]
    exact ⟨fun x y _ => (h₂ x).trans (h₂ y).symm, fun x => ⟨0, Subsingleton.elim _ _⟩⟩

variable {r} in
/-- Values of non-zero degree vanish. -/
theorem eq_zero_of_mem {α : List (Λ × Λ)} {p : ℤ} {x : value K r α} (hp : p ≠ 0)
    (hx : x ∈ (if p = 0 then (⊤ : Submodule K (value K r α)) else ⊥)) : x = 0 := by
  rwa [if_neg hp, Submodule.mem_bot] at hx

/-- The h-split symmetric monoidal functor of a relation. -/
abbrev relationFunctor : IntervalFunctor.{w, u, w} K Λ where
  toComplexFamily := relationFamily K r
  perm {α β} σ := (value K r α).subtype.codRestrict (value K r β) fun x h =>
    x.2 fun hα => h (hα.perm σ)
  comparison := mulValue K r
  perm_mem {α β} σ {p x} hx := by
    change value K r α at x
    by_cases hp : p = 0
    · subst hp
      exact Submodule.mem_top
    · obtain rfl := eq_zero_of_mem K hp hx
      exact zero_mem _
  d_perm _ _ := rfl
  perm_refl _ _ := rfl
  perm_trans _ _ _ := rfl
  comparison_mem {α β p q x y} hx hy := by
    change value K r α at x
    change value K r β at y
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp hq
        exact Submodule.mem_top
      · obtain rfl := eq_zero_of_mem K hq hy
        rw [TensorProduct.tmul_zero, map_zero]
        exact zero_mem _
    · obtain rfl := eq_zero_of_mem K hp hx
      rw [TensorProduct.zero_tmul, map_zero]
      exact zero_mem _
  d_comparison {α β p x} y hx := by simp
  comparison_perm _ _ _ _ := rfl
  comparison_assoc α β γ x y z := Subtype.ext (mul_assoc (x : value K r α).1 (y : value K r β).1
    (z : value K r γ).1)
  comparison_symm {α β p q x y} hx hy := by
    change value K r α at x
    change value K r β at y
    by_cases hp : p = 0
    · subst hp
      rw [zero_mul, Int.negOnePow_zero, one_smul]
      exact Subtype.ext (mul_comm x.1 y.1)
    · obtain rfl := eq_zero_of_mem K hp hx
      rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero, map_zero, smul_zero]
  isHomologyIso_comparison α β := by
    have hD : tensorD (relationFamily K r) (relationFamily K r) α β = 0 :=
      TensorProduct.ext' fun x y => by simp [tensorD]
    rw [hD]
    refine ⟨rfl, fun x _ ⟨y, hy⟩ => ⟨0, ?_⟩, fun z _ => ?_⟩
    · exact (bijective_mulValue K r α β).1 ((map_zero _).trans hy)
    · obtain ⟨x, hx⟩ := (bijective_mulValue K r α β).2 z
      exact ⟨x, rfl, 0, (sub_eq_zero.2 hx.symm).symm⟩

end

end ComplementaryLemmas.IntervalRelation
