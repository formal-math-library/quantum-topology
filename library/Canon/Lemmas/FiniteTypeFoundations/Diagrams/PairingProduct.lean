import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAId

/-!
# Pairing products and tensor products

When the glued colours split into two sets, pairing two products that respect the splitting is
the product of the two pairings, so the tensor product of top-substantial series commutes with
the composition.

## Main results

* `DiagramSpace.degreeProj_mul`, `JacobiSeries.truncation_mul`: degrees of a product.
* `DiagramSpace.pairing_mul`: the pairing of products.
* `TsA.tensor_comp`: interchange; `TsA.id_tensor_id`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C C₁ C₂ C' C'₁ C'₂ S S₁ S₂ : Type}

namespace DiagramSpace

/-- The terms of a given degree of a product. -/
theorem degreeProj_mul (n : ℕ) (x y : DiagramSpace k C) :
    degreeProj n (x * y) =
      ∑ p ∈ Finset.antidiagonal n, degreeProj p.1 x * degreeProj p.2 y := by
  have h : (mulHom k C).compr₂ (degreeProj n) = ∑ p ∈ Finset.antidiagonal n,
      (mulHom k C).compl₁₂ (degreeProj p.1) (degreeProj p.2) := by
    refine hom_ext fun a L _ _ G col => hom_ext fun b M _ _ H col' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
      mulHom_of_of, degreeProj_of, Fintype.card_sum, Fintype.card_fin]
    obtain ⟨r, hr⟩ := even_card_vertices G
    obtain ⟨t, ht⟩ := even_card_vertices H
    rw [Fintype.card_fin] at hr ht
    by_cases hn : r + t = n
    · rw [if_pos (by omega), Finset.sum_eq_single (r, t)]
      · rw [if_pos (by omega), if_pos (by omega), mulHom_of_of]
      · intro p _ hp
        by_cases h1 : p.1 = r
        · have h2 : p.2 ≠ t := fun h2 => hp (Prod.ext h1 h2)
          simp [show ¬ (b + Fintype.card M = 2 * p.2) by omega]
        · simp [show ¬ (a + Fintype.card L = 2 * p.1) by omega]
      · exact fun h => absurd (Finset.mem_antidiagonal.mpr hn) h
    · rw [if_neg (by omega), Finset.sum_eq_zero]
      intro p hp
      have := Finset.mem_antidiagonal.mp hp
      by_cases h1 : p.1 = r
      · simp [show ¬ (b + Fintype.card M = 2 * p.2) by omega]
      · simp [show ¬ (a + Fintype.card L = 2 * p.1) by omega]
  exact (LinearMap.congr_fun (LinearMap.congr_fun h x) y).trans (by
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply]
    rfl)

/-- Gluing a product whose factors have their glued colours apart. -/
theorem wick_mul (δ : k) (w : Sym2 S → k) (u₁ : C₁ → C) (u₂ : C₂ → C) (t₁ : S₁ → S) (t₂ : S₂ → S)
    (hw : ∀ a b, w s(t₁ a, t₂ b) = 0) (x : DiagramSpace k (C₁ ⊕ S₁))
    (y : DiagramSpace k (C₂ ⊕ S₂)) :
    wick δ w (recolour k (Sum.map u₁ t₁) x * recolour k (Sum.map u₂ t₂) y) =
      recolour k u₁ (wick δ (fun z => w (z.map t₁)) x) *
        recolour k u₂ (wick δ (fun z => w (z.map t₂)) y) := by
  have h₁ : (fun z : Sym2 (C₁ ⊕ S₁) => rightWeight (C := C) w (z.map (Sum.map u₁ t₁))) =
      rightWeight fun z => w (z.map t₁) := by
    funext z
    induction z using Sym2.ind with
    | _ a b => rcases a with a | a <;> rcases b with b | b <;> simp
  have h₂ : (fun z : Sym2 (C₂ ⊕ S₂) => rightWeight (C := C) w (z.map (Sum.map u₂ t₂))) =
      rightWeight fun z => w (z.map t₂) := by
    funext z
    induction z using Sym2.ind with
    | _ a b => rcases a with a | a <;> rcases b with b | b <;> simp
  rw [wick_apply, glueExp_mul, h₁, h₂, map_mul, keepLeft_recolour_map, keepLeft_recolour_map,
    wick_apply, wick_apply]
  rintro (a | a) (b | b) <;> simp [hw]

/-- **The pairing of two products** whose glued colours lie in two separate sets. -/
theorem pairing_mul (u₁ : C₁ → C) (u₂ : C₂ → C) (v₁ : C'₁ → C') (v₂ : C'₂ → C') {t₁ : S₁ → S}
    {t₂ : S₂ → S} (h₁ : Function.Injective t₁) (h₂ : Function.Injective t₂)
    (hd : ∀ a b, t₁ a ≠ t₂ b) (x₁ : DiagramSpace k (C₁ ⊕ S₁)) (x₂ : DiagramSpace k (C₂ ⊕ S₂))
    (y₁ : DiagramSpace k (C'₁ ⊕ S₁)) (y₂ : DiagramSpace k (C'₂ ⊕ S₂)) :
    pairing k C C' S (recolour k (Sum.map u₁ t₁) x₁ * recolour k (Sum.map u₂ t₂) x₂)
        (recolour k (Sum.map v₁ t₁) y₁ * recolour k (Sum.map v₂ t₂) y₂) =
      recolour k (Sum.map u₁ v₁) (pairing k C₁ C'₁ S₁ x₁ y₁) *
        recolour k (Sum.map u₂ v₂) (pairing k C₂ C'₂ S₂ x₂ y₂) := by
  classical
  have hcross : ∀ {T : Type} (t : T → S), Function.Injective t →
      (fun z => crossWeight k S (z.map (Sum.map t t))) = crossWeight k T := by
    intro T t ht
    funext z
    induction z using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, crossWeight_mk]
      refine if_congr ?_ rfl rfl
      rcases a with a | a <;> rcases b with b | b <;> simp [ht.eq_iff]
  rw [pairing_eq_wick, pairing_eq_wick, pairing_eq_wick, ← hcross t₁ h₁, ← hcross t₂ h₂,
    ← wick_mul 0 (crossWeight k S) (Sum.map u₁ v₁) (Sum.map u₂ v₂) (Sum.map t₁ t₁) (Sum.map t₂ t₂)]
  · simp only [map_mul, recolour_recolour_apply]
    rw [mul_mul_mul_comm]
    congr 3 <;>
      exact congrArg (fun u => recolour k u _) (funext fun z => by rcases z with z | z <;> rfl)
  · rintro (a | a) (b | b) <;> simp [crossWeight_mk, hd]

end DiagramSpace

namespace JacobiSeries

/-- A truncation of a product. -/
theorem truncation_mul (x y : JacobiSeries k C) (M : ℕ) :
    truncation (x * y) M =
      DiagramSpace.degreeTrunc k C M (truncation x M * truncation y M) := by
  simp only [DiagramSpace.degreeTrunc, LinearMap.sum_apply, truncation]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [GradedCompletion.component_mul, DiagramSpace.degreeProj_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  exact (congrArg₂ (· * ·) (degreeProj_truncation x (show p.1 < M by omega))
    (degreeProj_truncation y (show p.2 < M by omega))).symm

/-- **The pairing of two products of series** whose glued colours lie in two separate sets. -/
theorem pairing_mul (u₁ : C₁ → C) (u₂ : C₂ → C) (v₁ : C'₁ → C') (v₂ : C'₂ → C') {t₁ : S₁ → S}
    {t₂ : S₂ → S} (h₁ : Function.Injective t₁) (h₂ : Function.Injective t₂)
    (hd : ∀ a b, t₁ a ≠ t₂ b) {x₁ : JacobiSeries k (C₁ ⊕ S₁)} {x₂ : JacobiSeries k (C₂ ⊕ S₂)}
    (hx₁ : x₁ ∈ substantial k (Set.range Sum.inr)) (hx₂ : x₂ ∈ substantial k (Set.range Sum.inr))
    (y₁ : JacobiSeries k (C'₁ ⊕ S₁)) (y₂ : JacobiSeries k (C'₂ ⊕ S₂)) :
    pairing k C C' S (recolour k (Sum.map u₁ t₁) x₁ * recolour k (Sum.map u₂ t₂) x₂)
        (recolour k (Sum.map v₁ t₁) y₁ * recolour k (Sum.map v₂ t₂) y₂) =
      recolour k (Sum.map u₁ v₁) (pairing k C₁ C'₁ S₁ x₁ y₁) *
        recolour k (Sum.map u₂ v₂) (pairing k C₂ C'₂ S₂ x₂ y₂) := by
  refine GradedCompletion.ext fun n => ?_
  have hr₁ : recolour k (Sum.map u₁ t₁) x₁ ∈ substantial k (Set.range Sum.inr) :=
    recolour_mem_substantial _ (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) hx₁
  have hr₂ : recolour k (Sum.map u₂ t₂) x₂ ∈ substantial k (Set.range Sum.inr) :=
    recolour_mem_substantial _ (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) hx₂
  have hM : 4 * n < 4 * n + 1 := Nat.lt_succ_self _
  have hP := DiagramSpace.mul_mem_substantialPart
    (truncation_mem_substantialPart hr₁ (4 * n + 1))
    (truncation_mem_substantialPart hr₂ (4 * n + 1))
  rw [component_pairing_of_lt _ (mul_mem_substantial hr₁ hr₂) hM, truncation_mul, truncation_mul,
    DiagramSpace.degreeProj_pairing_left hM hP, DiagramSpace.degreeProj_pairing_right hM hP,
    GradedCompletion.component_mul]
  simp only [truncation_recolour]
  rw [DiagramSpace.pairing_mul u₁ u₂ v₁ v₂ h₁ h₂ hd, DiagramSpace.degreeProj_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  simp only [DiagramSpace.degreeProj_recolour, recolour, GradedCompletion.component_map]
  rw [component_pairing_of_lt _ hx₁ (show 4 * p.1 < 4 * n + 1 by omega),
    component_pairing_of_lt _ hx₂ (show 4 * p.2 < 4 * n + 1 by omega)]

end JacobiSeries

namespace TsA

variable {g g' f f' h h' : ℕ}

/-- **The tensor product commutes with the composition.** -/
theorem tensor_comp (x : TsA k g f) (x' : TsA k g' f') (y : TsA k h g) (y' : TsA k h' g') :
    comp (tensor x x') (tensor y y') = tensor (comp x y) (comp x' y') := by
  refine Subtype.ext ?_
  have hswap : ∀ (a : Fin g → Fin (g + g')) (b : Fin f → Fin (f + f')),
      (Sum.swap ∘ Sum.map a b : Fin g ⊕ Fin f → _) = Sum.map b a ∘ Sum.swap := fun a b => by
    funext z
    rcases z with z | z <;> rfl
  have hswap' : ∀ (a : Fin g' → Fin (g + g')) (b : Fin f' → Fin (f + f')),
      (Sum.swap ∘ Sum.map a b : Fin g' ⊕ Fin f' → _) = Sum.map b a ∘ Sum.swap := fun a b => by
    funext z
    rcases z with z | z <;> rfl
  simp only [comp, tensor, map_mul, JacobiSeries.recolour_recolour_apply, hswap, hswap']
  rw [← JacobiSeries.recolour_recolour_apply Sum.swap, ← JacobiSeries.recolour_recolour_apply Sum.swap]
  rw [JacobiSeries.pairing_mul _ _ _ _ (Fin.castAdd_injective g g') (Fin.natAdd_injective g' g)
    (fun a b e => by simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at e; omega)
    (JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) x.2)
    (JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) x'.2), map_mul]
  simp only [JacobiSeries.recolour_recolour_apply]
  congr 2 <;>
    exact congrArg (JacobiSeries.recolour k) (funext fun z => by rcases z with z | z <;> rfl)

/-- **The tensor product of two identities is the identity.** -/
theorem id_tensor_id [Algebra ℚ k] (g g' : ℕ) :
    tensor (TsA.id k g) (TsA.id k g') = TsA.id k (g + g') := by
  refine Subtype.ext ?_
  simp only [tensor, TsA.id, JacobiSeries.recolour, GradedCompletion.map_exp]
  rw [← GradedCompletion.exp_add]
  · refine congrArg GradedCompletion.exp (GradedCompletion.ext fun n => ?_)
    rw [map_add, GradedCompletion.component_map, GradedCompletion.component_map,
      GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous,
      GradedCompletion.component_ofHomogeneous]
    split_ifs
    · simp only [map_sum, DiagramSpace.recolour_strut, Fin.sum_univ_add, Sum.map_inl, Sum.map_inr]
    · simp
  · rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
      if_neg (by omega), map_zero]
  · rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
      if_neg (by omega), map_zero]
  · exact Commute.all _ _

end TsA

end FiniteTypeFoundations

end
