/-
A bound on the multiplicity of a simple 1-morphism in its composites.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Carrier
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Multiplicities of simple 1-morphisms

Let the categories of 1-morphisms of a linear bicategory be finite semisimple over an
algebraically closed field, let `Q` be a 1-endomorphism of `a` and `l : a ⟶ b` a simple
1-morphism. The multiplicity of `l` in `Q ≫ l` is at most a number depending only on `Q`
(`CategoryTheory.Bicategory.exists_forall_finrank_comp_le`): its `n`-th power is at most the
multiplicity of `l` in `Qⁿ ≫ l`, and the number of simple summands of `Qⁿ` grows at most as the
`n`-th power of such a number.

A 1-endomorphism whose hom spaces from the simple ones have bounded dimension is one of finitely
many sums of simple ones (`CategoryTheory.Bicategory.exists_iso_biproduct_le`).
-/

universe w w' v u

namespace CategoryTheory

open Limits

variable {k : Type w} [Field k]

section Category

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- In a finite semisimple category every object is a direct sum of members of a finite family
of simple objects. -/
theorem Linear.IsFiniteSemisimple.exists_family (h : Linear.IsFiniteSemisimple k C) :
    ∃ (J : Type) (_ : Fintype J) (S : J → C), (∀ j, Simple (S j)) ∧
      haveI := h.1
      ∀ X : C, ∃ (n : ℕ) (idx : Fin n → J), Nonempty (X ≅ ⨁ fun i => S (idx i)) := by
  classical
  obtain ⟨s, hs⟩ := h.2.2
  have := h.1
  let t := s.filter fun S => Simple S
  refine ⟨Fin t.card, inferInstance, fun j => (t.equivFin.symm j).1,
    fun j => (Finset.mem_filter.1 (t.equivFin.symm j).2).2, fun X => ?_⟩
  obtain ⟨n, A, b, hA, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  have hmem : ∀ i, ∃ T ∈ t, Nonempty (A i ≅ T) := fun i => by
    obtain ⟨T, hT, ⟨f⟩⟩ := hs (A i) (hA i)
    have := hA i
    exact ⟨T, Finset.mem_filter.2 ⟨hT, Simple.of_iso f.symm⟩, ⟨f⟩⟩
  choose T hT f using hmem
  refine ⟨n, fun i => t.equivFin ⟨T i, hT i⟩, ⟨?_⟩⟩
  exact e.symm ≪≫ (biproduct.uniqueUpToIso A hb) ≪≫
    biproduct.mapIso fun i => (f i).some ≪≫ eqToIso (by simp)

/-- Finitely many retracts, indexed by members of a family, whose sum is the identity. -/
def IsCoveredBy {J : Type} (S : J → C) (X : C) (N : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (idx : α → J) (ι : ∀ i, S (idx i) ⟶ X) (π : ∀ i, X ⟶ S (idx i)),
    Fintype.card α ≤ N ∧ ∑ i, π i ≫ ι i = 𝟙 X

/-- An object isomorphic to a direct sum of members of a family is covered by them. -/
theorem isCoveredBy_of_iso [HasFiniteBiproducts C] {J : Type} {S : J → C} {X : C} {n : ℕ}
    {idx : Fin n → J} (e : X ≅ ⨁ fun i => S (idx i)) : IsCoveredBy S X n := by
  refine ⟨Fin n, inferInstance, idx, fun i => biproduct.ι (fun i => S (idx i)) i ≫ e.inv,
    fun i => e.hom ≫ biproduct.π (fun i => S (idx i)) i, (Fintype.card_fin n).le, ?_⟩
  calc ∑ i, (e.hom ≫ biproduct.π (fun i => S (idx i)) i) ≫
        biproduct.ι (fun i => S (idx i)) i ≫ e.inv
      = e.hom ≫ (∑ i, biproduct.π (fun i => S (idx i)) i ≫ biproduct.ι (fun i => S (idx i)) i) ≫
          e.inv := by simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 X := by simp [biproduct.total]

end Category

namespace Bicategory

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

variable (k) in
/-- Whiskering on the left, as a linear map. -/
def whiskerLeftLinear {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) : (g ⟶ h) →ₗ[k] (f ≫ g ⟶ f ≫ h) where
  toFun η := f ◁ η
  map_add' := LocallyLinear.whiskerLeft_add k f
  map_smul' := LocallyLinear.whiskerLeft_smul f

variable (k) in
/-- Whiskering on the right, as a linear map. -/
def whiskerRightLinear {a b c : B} (f g : a ⟶ b) (h : b ⟶ c) : (f ⟶ g) →ₗ[k] (f ≫ h ⟶ g ≫ h) where
  toFun η := η ▷ h
  map_add' η θ := LocallyLinear.add_whiskerRight k η θ h
  map_smul' r η := LocallyLinear.smul_whiskerRight r η h

variable {a b : B}

variable (k) in
include k in
/-- A composite is covered by the covers of the composites of the summands. -/
theorem isCoveredBy_comp {J : Type} {S : J → (a ⟶ a)} {W Q : a ⟶ a} {N D : ℕ}
    (hW : IsCoveredBy S W N) (hQ : ∀ j, IsCoveredBy S (S j ≫ Q) D) :
    IsCoveredBy S (W ≫ Q) (N * D) := by
  obtain ⟨α, _, idx, ι, π, hα, hsum⟩ := hW
  choose β hβ idx' ι' π' hcard hsum' using fun i => hQ (idx i)
  refine ⟨Σ i, β i, inferInstance, fun p => idx' p.1 p.2, fun p => ι' p.1 p.2 ≫ ι p.1 ▷ Q,
    fun p => π p.1 ▷ Q ≫ π' p.1 p.2, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum fun i _ => hcard i).trans (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right D hα)
  · rw [Fintype.sum_sigma]
    have h : ∀ i, ∑ p, (π i ▷ Q ≫ π' i p) ≫ ι' i p ≫ ι i ▷ Q = (π i ≫ ι i) ▷ Q := fun i => by
      calc _ = π i ▷ Q ≫ (∑ p, π' i p ≫ ι' i p) ≫ ι i ▷ Q := by
            simp only [Category.assoc, Preadditive.comp_sum, Preadditive.sum_comp]
        _ = _ := by rw [hsum', Category.id_comp, comp_whiskerRight]
    simp only [h]
    change ∑ i, whiskerRightLinear k W W Q (π i ≫ ι i) = _
    rw [← map_sum, hsum]
    exact id_whiskerRight W Q

variable {l : a ⟶ b}

/-- The multiplicity of `l` in `W ≫ l` is bounded by a cover of `W`. -/
theorem finrank_comp_le_of_isCoveredBy {J : Type} {S : J → (a ⟶ a)} {W : a ⟶ a} {N K : ℕ}
    (hfin : ∀ f : a ⟶ a, Module.Finite k (f ≫ l ⟶ l)) (hW : IsCoveredBy S W N)
    (hK : ∀ j, Module.finrank k (S j ≫ l ⟶ l) ≤ K) :
    Module.finrank k (W ≫ l ⟶ l) ≤ N * K := by
  obtain ⟨α, _, idx, ι, π, hα, hsum⟩ := hW
  have := fun i => hfin (S (idx i))
  let φ : (W ≫ l ⟶ l) →ₗ[k] ∀ i, (S (idx i) ≫ l ⟶ l) :=
    LinearMap.pi fun i => Linear.leftComp k l (ι i ▷ l)
  have hφ : Function.Injective φ := by
    intro t t' h
    have key : ∀ s : W ≫ l ⟶ l, s = ∑ i, π i ▷ l ≫ (φ s i) := fun s => by
      calc s = (∑ i, π i ≫ ι i) ▷ l ≫ s := by rw [hsum, id_whiskerRight, Category.id_comp]
        _ = ∑ i, (π i ≫ ι i) ▷ l ≫ s := by
          rw [← Preadditive.sum_comp]
          exact congrArg (· ≫ s) (map_sum (whiskerRightLinear k W W l) _ _)
        _ = _ := Finset.sum_congr rfl fun i _ => by simp [φ]
    rw [key t, key t', h]
  refine (LinearMap.finrank_le_finrank_of_injective hφ).trans ?_
  rw [Module.finrank_pi_fintype]
  exact (Finset.sum_le_sum fun i _ => hK (idx i)).trans (by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right K hα)

variable [IsAlgClosed k] (hB : ∀ a b : B, Linear.IsFiniteSemisimple k (a ⟶ b))
include hB

omit [LocallyLinear k B] in
/-- A simple 1-morphism has only scalar endomorphisms. -/
theorem exists_smul_id_of_simple [Simple l] (f : l ⟶ l) : ∃ c : k, f = c • 𝟙 l :=
  SemisimpleAbelian.exists_smul_id_of_division k
    (fun f => (eq_or_ne f 0).imp_right (hB a b).isIso_of_ne_zero) ((hB a b).2.1 l l) f

omit [LocallyLinear k B] in
/-- A simple 1-morphism occurs in `Q ≫ l` at least as many times as the dimension of the maps
`Q ≫ l ⟶ l`. -/
theorem exists_orthogonal_retracts [Simple l] (Q : a ⟶ a) :
    ∃ (α : Type) (_ : Fintype α) (ι : α → (l ⟶ Q ≫ l)) (π : α → (Q ≫ l ⟶ l)),
      (∀ i, ι i ≫ π i = 𝟙 l) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
      Module.finrank k (Q ≫ l ⟶ l) ≤ Fintype.card α := by
  classical
  have := (hB a b).1
  obtain ⟨n, A, c, hA, ⟨hc⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject (Q ≫ l)
  let α := {i : Fin n // Nonempty (A i ≅ l)}
  let φ : ∀ i : α, A i ≅ l := fun i => i.2.some
  let πl : α → (Q ≫ l ⟶ l) := fun i => e.inv ≫ c.π i ≫ (φ i).hom
  refine ⟨α, inferInstance, fun i => (φ i).inv ≫ c.ι i ≫ e.hom, πl, fun i => ?_,
    fun i j hij => ?_, ?_⟩
  · simp [πl, bicone_ι_π_self_assoc]
  · simp [πl, bicone_ι_π_ne_assoc c fun h => hij (Subtype.ext h)]
  · have := (hB a b).2.1 (Q ≫ l) l
    have htop : ⊤ ≤ Submodule.span k (Set.range πl) := by
      rintro t -
      have ht : t = ∑ i, e.inv ≫ c.π i ≫ c.ι i ≫ e.hom ≫ t := by
        rw [← Preadditive.comp_sum]
        simp only [← Category.assoc, ← Preadditive.sum_comp, IsBilimit.total hc,
          Iso.inv_hom_id, Category.id_comp]
      rw [ht]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases h : Nonempty (A i ≅ l)
      · obtain ⟨r, hr⟩ := exists_smul_id_of_simple hB ((φ ⟨i, h⟩).inv ≫ c.ι i ≫ e.hom ≫ t)
        have hr' : c.ι i ≫ e.hom ≫ t = r • (φ ⟨i, h⟩).hom := by
          rw [← cancel_epi (φ ⟨i, h⟩).inv, hr, Linear.comp_smul, Iso.inv_hom_id]
        rw [hr', Linear.comp_smul, Linear.comp_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, h⟩, rfl⟩)
      · have := hA i
        have h0 : c.ι i ≫ e.hom ≫ t = 0 := by
          by_contra hne
          have := (hB a b).isIso_of_ne_zero hne
          exact h ⟨asIso (c.ι i ≫ e.hom ≫ t)⟩
        rw [h0, comp_zero, comp_zero]
        exact Submodule.zero_mem _
    have h := finrank_range_le_card (R := k) πl
    rw [Set.finrank, top_le_iff.1 htop, finrank_top] at h
    exact h

omit [IsAlgClosed k] in
/-- Retracts of `Q ≫ l` multiply the multiplicity in a further composite. -/
theorem card_mul_finrank_le {Q W : a ⟶ a} {α : Type} [Fintype α] (ι : α → (l ⟶ Q ≫ l))
    (π : α → (Q ≫ l ⟶ l)) (h1 : ∀ i, ι i ≫ π i = 𝟙 l) (h0 : ∀ i j, i ≠ j → ι i ≫ π j = 0) :
    Fintype.card α * Module.finrank k (W ≫ l ⟶ l) ≤ Module.finrank k ((W ≫ Q) ≫ l ⟶ l) := by
  have := (hB a b).2.1 ((W ≫ Q) ≫ l) l
  have := (hB a b).2.1 (W ≫ l) l
  let φ : (α → (W ≫ l ⟶ l)) →ₗ[k] ((W ≫ Q) ≫ l ⟶ l) :=
    ∑ i, (Linear.leftComp k l ((α_ W Q l).hom ≫ W ◁ π i)) ∘ₗ LinearMap.proj i
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    funext j
    have h := congrArg (fun s => W ◁ ι j ≫ (α_ W Q l).inv ≫ s) ht
    simp only [φ, LinearMap.sum_apply, LinearMap.coe_comp, LinearMap.coe_proj,
      Function.comp_apply, Function.eval, Linear.leftComp_apply, Category.assoc,
      Preadditive.comp_sum, Iso.inv_hom_id_assoc, comp_zero] at h
    rw [Finset.sum_eq_single j] at h
    · rwa [← whiskerLeft_comp_assoc, h1, whiskerLeft_id, Category.id_comp] at h
    · intro i _ hij
      rw [← whiskerLeft_comp_assoc, h0 _ _ (Ne.symm hij),
        show W ◁ (0 : l ⟶ l) = 0 from (whiskerLeftLinear k W l l).map_zero, zero_comp]
    · simp
  have := LinearMap.finrank_le_finrank_of_injective hφ
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this

variable (a) in
/-- **The multiplicity of a simple 1-morphism `l : a ⟶ b` in `Q ≫ l` is bounded in terms of
`Q` alone.** -/
theorem exists_forall_finrank_comp_le (Q : a ⟶ a) :
    ∃ D : ℕ, ∀ (b : B) (l : a ⟶ b), Simple l → Module.finrank k (Q ≫ l ⟶ l) ≤ D := by
  classical
  have := (hB a a).1
  obtain ⟨J, _, S, hS, hdec⟩ := (hB a a).exists_family
  choose n idx e using fun j => hdec (S j ≫ Q)
  obtain ⟨n₀, idx₀, ⟨e₀⟩⟩ := hdec (𝟙 a)
  let D := ∑ j, n j
  have hQ : ∀ j, IsCoveredBy S (S j ≫ Q) D := fun j => by
    obtain ⟨α, hα, i, ι, π, hc, hs⟩ := isCoveredBy_of_iso (e j).some
    exact ⟨α, hα, i, ι, π, hc.trans (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)), hs⟩
  refine ⟨D, fun b l hl => ?_⟩
  have hfin := fun f : a ⟶ a => (hB a b).2.1 (f ≫ l) l
  obtain ⟨α, _, ι, π, h1, h0, hle⟩ := exists_orthogonal_retracts hB (l := l) Q
  refine hle.trans ?_
  let W : ℕ → (a ⟶ a) := fun m => Nat.rec (𝟙 a) (fun _ w => w ≫ Q) m
  have hcov : ∀ m, IsCoveredBy S (W m) (n₀ * D ^ m) := fun m => by
    induction m with
    | zero => simpa [W] using isCoveredBy_of_iso e₀
    | succ m ih =>
      have h := isCoveredBy_comp k ih hQ
      rwa [mul_assoc, ← pow_succ] at h
  have hlow : ∀ m, Fintype.card α ^ m ≤ Module.finrank k (W m ≫ l ⟶ l) := fun m => by
    induction m with
    | zero =>
      rw [pow_zero]
      refine Module.finrank_pos_iff.2 ⟨⟨(λ_ l).hom, 0, fun h => id_nonzero l ?_⟩⟩
      rw [← (λ_ l).inv_hom_id, h, comp_zero]
    | succ m ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ ih).trans (card_mul_finrank_le hB ι π h1 h0)
  let K := ∑ j, Module.finrank k (S j ≫ l ⟶ l)
  have hup : ∀ m, Fintype.card α ^ m ≤ n₀ * D ^ m * K := fun m =>
    (hlow m).trans (finrank_comp_le_of_isCoveredBy hfin (hcov m) fun j =>
      Finset.single_le_sum (f := fun j => Module.finrank k (S j ≫ l ⟶ l))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  by_contra! hD
  rcases Nat.eq_zero_or_pos D with hD0 | hD0
  · have := hup 1
    rw [hD0] at this hD
    simp at this
    omega
  · have hq : 1 < (Fintype.card α : ℚ) / D := (one_lt_div (by positivity)).2 (by exact_mod_cast hD)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((n₀ : ℚ) * K) hq
    rw [div_pow, lt_div_iff₀ (by positivity)] at hm
    have hm' : (n₀ * K * D ^ m : ℕ) < Fintype.card α ^ m := by exact_mod_cast hm
    have := hup m
    rw [mul_right_comm] at this
    omega

omit [IsAlgClosed k] [LocallyLinear k B] in
variable (a) in
/-- Finitely many 1-endomorphisms represent those whose hom spaces from a family of simple ones
have dimension at most given bounds. -/
theorem exists_iso_biproduct_le {J : Type} [Fintype J] (S : J → (a ⟶ a))
    (hS : ∀ j, Simple (S j)) [HasFiniteBiproducts (a ⟶ a)]
    (hdec : ∀ X : a ⟶ a, ∃ (n : ℕ) (idx : Fin n → J), Nonempty (X ≅ ⨁ fun i => S (idx i)))
    (D : J → ℕ) (X : a ⟶ a) (hX : ∀ j, Module.finrank k (S j ⟶ X) ≤ D j) :
    ∃ (n : Fin (∑ j, D j + 1)) (idx : Fin n → J), Nonempty (X ≅ ⨁ fun i => S (idx i)) := by
  classical
  obtain ⟨n, idx, ⟨e⟩⟩ := hdec X
  have := fun j => (hB a a).2.1 (S j) X
  let φ : (Fin n → k) →ₗ[k] ∀ j, (S j ⟶ X) :=
    LinearMap.pi fun j => ∑ i, (LinearMap.proj i).smulRight
      (if h : idx i = j then eqToHom (congrArg S h.symm) ≫ biproduct.ι (fun i => S (idx i)) i ≫
        e.inv else 0)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext i₀
    have h := congrArg (fun t : ∀ j, (S j ⟶ X) => t (idx i₀) ≫ e.hom ≫
      biproduct.π (fun i => S (idx i)) i₀) hc
    simp only [φ, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, Preadditive.sum_comp, Linear.smul_comp, Pi.zero_apply,
      zero_comp] at h
    rw [Finset.sum_eq_single i₀] at h
    · simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Category.assoc,
        Iso.inv_hom_id_assoc, biproduct.ι_π_self] at h
      have := hS (idx i₀)
      exact (smul_eq_zero.1 h).resolve_right (id_nonzero (S (idx i₀)))
    · intro i _ hi
      split_ifs with h'
      · simp [biproduct.ι_π_ne _ hi]
      · simp
    · simp
  have hn : n ≤ ∑ j, D j := by
    have h := LinearMap.finrank_le_finrank_of_injective hφ
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at h
    exact h.trans (Finset.sum_le_sum fun j _ => hX j)
  exact ⟨⟨n, Nat.lt_succ_of_le hn⟩, idx, ⟨e⟩⟩

end Bicategory

end CategoryTheory
