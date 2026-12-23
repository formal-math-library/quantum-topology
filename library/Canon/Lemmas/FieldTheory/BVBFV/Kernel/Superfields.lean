/-
Functionals of boundary superfields given by distributional forms.
-/
import Canon.FieldTheory.BVBFV.GraphOrder
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.DistributionalForm
import Canon.Lemmas.FieldTheory.BVBFV.ReorderingRules
import Canon.Lemmas.FieldTheory.BVBFV.State.Regular

/-!
# Functionals of boundary superfields

A distributional form `γ` on `(∂₁M)^m₁ × (∂₂M)^m₂` gives the functional
`(𝔸, 𝔹) ↦ ∫ γ π₁₁*𝔸 ⋯ π₁ₘ*𝔸 π₂₁*𝔹 ⋯ π₂ₘ*𝔹` of the boundary superfields.  Its coefficients are sums
over the ways of placing the given boundary fields at the factors of this manifold.  A formal
function of the boundary fields is a sum of such functionals if its values at the products of fields
in order are those of distributional forms.

## Main definitions

* `BVBFV.superfieldIntegral γ`: this functional.

## Main results

* `BVBFV.sum_superfieldIntegral`: a formal function as a sum of these functionals.
-/

open Manifold Published3 Published3.DeRhamForms

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Symmetric

variable {W : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R] {ι : Type}

/-- **A formal function with its last arguments in another order.** -/
theorem apply_map_perm {f : List W.Point → R} (hf : f ∈ formalFunctions W R) (x : ι → W.Point)
    {l l' : List ι} (h : l.Perm l') (hn : l'.Nodup) (pre : List W.Point) :
    f (pre ++ l.map x) =
      ((reorderingSign (fun k => W.degree (x k).1) l l' : ℤˣ) : ℤ) * f (pre ++ l'.map x) := by
  induction h generalizing pre with
  | nil => simp [reorderingSign_self]
  | @cons k l l' h ih =>
    have hn' := List.nodup_cons.1 hn
    have h1 := ih hn'.2 (pre ++ [x k])
    have h2 := reorderingSign_append (fun k => W.degree (x k).1) (l := [k]) (l' := [k]) hn
      (List.Perm.refl _) h
    rw [reorderingSign_self _ (List.nodup_singleton k), one_mul] at h2
    simp only [List.map_cons, List.append_assoc, List.singleton_append] at h1 h2 ⊢
    rw [h1, h2]
  | swap k k' l =>
    rw [reorderingSign_swap _ hn, List.map_cons, List.map_cons, hf.2.2]
    rfl
  | trans h h' ih ih' =>
    have hn' := h'.nodup_iff.2 hn
    rw [ih hn', ih' hn, reorderingSign_trans _ hn' h h', Units.val_mul, Int.cast_mul, mul_assoc]

end Symmetric

variable {n : ℕ} {P : PolarisedManifold n} {m₁ m₂ m : ℕ}

/-! ### The factors and the placements of fields -/

theorem nodup_boundaryFactors : (boundaryFactors m₁ m₂).Nodup := by
  refine List.nodup_append.2 ⟨(List.nodup_finRange m₁).map Sum.inl_injective,
    (List.nodup_finRange m₂).map Sum.inr_injective, ?_⟩
  simp

theorem mem_boundaryFactors (a : Fin m₁ ⊕ Fin m₂) : a ∈ boundaryFactors m₁ m₂ := by
  rcases a with i | j <;> simp [boundaryFactors]

/-- A placement gives the fields in another order. -/
theorem perm_map_boundaryFactors (π : Fin m₁ ⊕ Fin m₂ ≃ Fin m) :
    ((boundaryFactors m₁ m₂).map π).Perm (List.finRange m) :=
  (List.perm_ext_iff_of_nodup (nodup_boundaryFactors.map π.injective) (List.nodup_finRange m)).2
    fun k => ⟨fun _ => List.mem_finRange k, fun _ =>
      List.mem_map.2 ⟨π.symm k, mem_boundaryFactors _, π.apply_symm_apply k⟩⟩

/-- Fields of two kinds have a placement with the first kind at the first factors. -/
theorem exists_placement (c : Fin m → Bool) :
    ∃ (m₁ m₂ : ℕ) (π : Fin m₁ ⊕ Fin m₂ ≃ Fin m), ∀ a, c (π a) = a.isLeft := by
  refine ⟨_, _, ((Fintype.equivFin {k // c k}).symm.sumCongr
    (Fintype.equivFin {k // ¬c k}).symm).trans (Equiv.sumCompl fun k => c k), ?_⟩
  rintro (i | j)
  · exact ((Fintype.equivFin {k // c k}).symm i).2
  · exact eq_false_of_ne_true ((Fintype.equivFin {k // ¬c k}).symm j).2

/-- The number of first factors of such a placement is that of the fields of the first kind. -/
theorem eq_card_of_placement {c : Fin m → Bool} {π : Fin m₁ ⊕ Fin m₂ ≃ Fin m}
    (h : ∀ a, c (π a) = a.isLeft) : m₁ = Fintype.card {k // c k} := by
  have hb : Function.Bijective fun i : Fin m₁ => (⟨π (.inl i), h _⟩ : {k // c k}) := by
    refine ⟨fun i j hij => Sum.inl_injective (π.injective (congrArg Subtype.val hij)),
      fun ⟨k, hk⟩ => ?_⟩
    obtain ⟨a, rfl⟩ := π.surjective k
    rcases a with i | j
    · exact ⟨i, rfl⟩
    · exact absurd ((h _).symm.trans hk) Bool.false_ne_true
  rw [← Fintype.card_of_bijective hb, Fintype.card_fin]

/-- The number of placements with the first kind at the first factors. -/
def placementCount (m₁ m₂ : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin m₁ ⊕ Fin m₂) // ∀ a, (σ a).isLeft = a.isLeft}

theorem placementCount_ne_zero (m₁ m₂ : ℕ) : placementCount m₁ m₂ ≠ 0 :=
  (Fintype.card_pos_iff.2 ⟨⟨1, fun _ => rfl⟩⟩).ne'

/-! ### Signs -/

/-- The degrees of the factors of `∫ γ (t₁ x₁) ⋯ (tₘ xₘ)` for boundary fields `x` of the kinds `i`
and parameters `t`: those of the integral `∫ γ`, which takes forms to numbers, of the parameters
and of the forms. -/
def superfieldDegree {ι : Type} [Fintype ι] (i : ι → (boundaryFields P).Index) :
    Option (ι ⊕ ι) → ℤ
  | none => ∑ k, (boundaryDegree (i k) : ℤ)
  | some (.inl k) => (boundaryFields P).degree (i k)
  | some (.inr k) => boundaryDegree (i k)

/-- The Koszul sign `s` with `∫ γ (t_{π 1} x_{π 1}) ⋯ (t_{π m} x_{π m}) =
s · t₁ ⋯ tₘ ∫ γ x_{π 1} ⋯ x_{π m}` for boundary fields of the kinds `i`. -/
def superfieldSign (i : Fin m → (boundaryFields P).Index) (π : Fin m₁ ⊕ Fin m₂ ≃ Fin m) : ℤˣ :=
  reorderingSign (superfieldDegree i)
    (none :: (boundaryFactors m₁ m₂).flatMap fun a => [some (.inl (π a)), some (.inr (π a))])
    ((List.finRange m).map (fun k => some (.inl k)) ++
      none :: (boundaryFactors m₁ m₂).map fun a => some (.inr (π a)))

/-- The Koszul sign of bringing the parameters to the front, in the order of the factors. -/
def frontSign (i : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Index) : ℤˣ :=
  reorderingSign (superfieldDegree i)
    (none :: (boundaryFactors m₁ m₂).flatMap fun a => [some (.inl a), some (.inr a)])
    ((boundaryFactors m₁ m₂).map (fun a => some (.inl a)) ++
      none :: (boundaryFactors m₁ m₂).map fun a => some (.inr a))

theorem perm_flatMap_pair {α β : Type*} (f g : α → β) (l : List α) :
    (l.flatMap fun a => [f a, g a]).Perm (l.map f ++ l.map g) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    exact (List.Perm.cons _ ((ih.cons _).trans List.perm_middle.symm))

/-- The parameters are brought to the front and then into the order of the fields. -/
theorem superfieldSign_eq (i : Fin m → (boundaryFields P).Index) (π : Fin m₁ ⊕ Fin m₂ ≃ Fin m) :
    superfieldSign i π = frontSign (i ∘ π) *
      reorderingSign (fun k => (boundaryFields P).degree (i k)) ((boundaryFactors m₁ m₂).map π)
        (List.finRange m) := by
  have hE : Function.Injective (Option.map (Sum.map π π)) :=
    Option.map_injective (π.injective.sumMap π.injective)
  have hd : superfieldDegree i ∘ Option.map (Sum.map π π) = superfieldDegree (i ∘ π) := by
    funext c
    rcases c with _ | k | k
    · exact (Equiv.sum_comp π fun k => (boundaryDegree (i k) : ℤ)).symm
    · rfl
    · rfl
  let p : Fin m → Option (Fin m ⊕ Fin m) := fun k => some (.inl k)
  let q : Fin m → Option (Fin m ⊕ Fin m) := fun k => some (.inr k)
  have hpi : Function.Injective p := fun _ _ h => Sum.inl_injective (Option.some_injective _ h)
  have hqi : Function.Injective q := fun _ _ h => Sum.inr_injective (Option.some_injective _ h)
  let A := boundaryFactors m₁ m₂
  have hp : (none :: A.flatMap fun a => [p (π a), q (π a)]).Perm
      ((A.map π).map p ++ none :: A.map (q ∘ π)) := by
    rw [List.map_map]
    exact ((perm_flatMap_pair (p ∘ π) (q ∘ π) A).cons _).trans List.perm_middle.symm
  have hm := (perm_map_boundaryFactors π).map p
  have hn : ((List.finRange m).map p ++ none :: A.map (q ∘ π)).Nodup := by
    refine List.nodup_append.2 ⟨(List.nodup_finRange m).map hpi, List.nodup_cons.2
      ⟨by simp [q], nodup_boundaryFactors.map (hqi.comp π.injective)⟩, ?_⟩
    rintro _ ha _ hb rfl
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
    simp [p, q] at hb
  have hn' := (hm.append_right (none :: A.map (q ∘ π))).nodup_iff.2 hn
  refine (reorderingSign_trans _ hn' hp (hm.append_right _)).trans (congrArg₂ (· * ·) ?_ ?_)
  · rw [frontSign, ← hd, ← reorderingSign_map _ hE]
    simp [List.map_flatMap, Function.comp_def, A, p, q]
  · rw [reorderingSign_append _ hn hm (List.Perm.refl _),
      reorderingSign_self _ hn.of_append_right, mul_one]
    exact reorderingSign_map _ hpi _ _

/-! ### The functional of a distributional form -/

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The functional `(𝔸, 𝔹) ↦ ∫ γ π₁₁*𝔸 ⋯ π₁ₘ*𝔸 π₂₁*𝔹 ⋯ π₂ₘ*𝔹` of the boundary superfields for a
distributional form `γ` on `(∂₁M)^m₁ × (∂₂M)^m₂`.  Its value on boundary fields `x₁, …, xₘ` is the
coefficient of `t₁ ⋯ tₘ` at the superfield `𝔸 + 𝔹 = t₁ x₁ + ⋯ + tₘ xₘ`: the sum over the ways `π` of
placing the fields at the factors of `∫ γ π₁*x_{π 1} ⋯ πₘ*x_{π m}` with its Koszul sign.

See more: cmr-perturbative-quantum-gauge p.42 -/
def superfieldIntegral
    (γ : DeRhamForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) →ₗ[ℝ] F)
    (x : List (boundaryFields P).Point) : F :=
  ∑ π : Fin m₁ ⊕ Fin m₂ ≃ Fin x.length,
    (superfieldSign (fun k => (x.get k).1) π : ℤ) • γ (boundaryProduct fun a => x.get (π a))

/-- A product of boundary fields vanishes if a field on one part is placed at a factor that is the
other part. -/
theorem boundaryProduct_eq_zero {y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point}
    {a : Fin m₁ ⊕ Fin m₂} (h : (y a).1.isLeft ≠ a.isLeft) : boundaryProduct y = 0 := by
  refine List.prod_eq_zero (List.mem_map.2 ⟨a, mem_boundaryFactors a, ?_⟩)
  rw [pullback_of]
  refine (congrArg _ (Subtype.ext (funext fun z => ?_))).trans (map_zero _)
  have h0 : stateFieldForm (y a).1 (y a).2 (BoundaryPower.point a z) = 0 := by
    rcases hy : y a with ⟨j | j, β⟩ <;> rcases a with i | i <;> simp only [hy] at h
    · simp at h
    · exact β.2.2 _ (z.2 i).2
    · exact β.2.2 _ fun h' => h' (z.1 i).2
    · simp at h
  show Manifold.pullback _ _ _ _ z = 0
  ext v
  simp [Manifold.pullback, h0]

/-- A linear map of the values may be applied to the distributional form. -/
theorem map_superfieldIntegral {G : Type*} [AddCommGroup G] [Module ℝ G] (φ : F →ₗ[ℝ] G)
    (γ : DeRhamForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) →ₗ[ℝ] F)
    (x : List (boundaryFields P).Point) :
    φ (superfieldIntegral γ x) = superfieldIntegral (φ ∘ₗ γ) x := by
  simp [superfieldIntegral]

/-- The functional vanishes on fields that have no placement. -/
theorem superfieldIntegral_eq_zero
    {γ : DeRhamForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) →ₗ[ℝ] F}
    {x : List (boundaryFields P).Point}
    (h : ∀ π : Fin m₁ ⊕ Fin m₂ ≃ Fin x.length, ¬∀ a, (x.get (π a)).1.isLeft = a.isLeft) :
    superfieldIntegral γ x = 0 := by
  refine Finset.sum_eq_zero fun π _ => ?_
  obtain ⟨a, ha⟩ := not_forall.1 (h π)
  rw [boundaryProduct_eq_zero (a := a) ha, map_zero, smul_zero]

/-- If all placements of the fields contribute the same, they may be counted. -/
theorem superfieldIntegral_eq_of_placement
    {γ : DeRhamForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) →ₗ[ℝ] ℂ}
    {x : List (boundaryFields P).Point} {G : ℂ}
    (h : ∀ π : Fin m₁ ⊕ Fin m₂ ≃ Fin x.length, (∀ a, (x.get (π a)).1.isLeft = a.isLeft) →
      (superfieldSign (fun k => (x.get k).1) π : ℤ) • γ (boundaryProduct fun a => x.get (π a)) =
        (placementCount m₁ m₂ : ℂ)⁻¹ * G)
    {π₀ : Fin m₁ ⊕ Fin m₂ ≃ Fin x.length} (h₀ : ∀ a, (x.get (π₀ a)).1.isLeft = a.isLeft) :
    superfieldIntegral γ x = G := by
  classical
  have hcard : (Finset.univ.filter fun π : Fin m₁ ⊕ Fin m₂ ≃ Fin x.length =>
      ∀ a, (x.get (π a)).1.isLeft = a.isLeft).card = placementCount m₁ m₂ := by
    rw [← Fintype.card_subtype, placementCount]
    refine Fintype.card_congr (((Equiv.refl _).equivCongr π₀.symm).subtypeEquiv fun π =>
      forall_congr' fun a => ?_)
    show _ ↔ (π₀.symm (π a)).isLeft = a.isLeft
    rw [← h₀ (π₀.symm (π a)), π₀.apply_symm_apply]
  rw [superfieldIntegral, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun π =>
    ∀ a, (x.get (π a)).1.isLeft = a.isLeft,
    Finset.sum_congr rfl fun π hπ => h π (Finset.mem_filter.1 hπ).2, Finset.sum_const, hcard,
    Finset.sum_eq_zero fun π hπ => ?_, add_zero, nsmul_eq_mul,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (placementCount_ne_zero m₁ m₂))]
  obtain ⟨a, ha⟩ := not_forall.1 (Finset.mem_filter.1 hπ).2
  rw [boundaryProduct_eq_zero (a := a) ha, map_zero, smul_zero]

/-! ### Formal functions -/

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

theorem intCast_units_mul_self (s : ℤˣ) : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- A formal function with its boundary fields placed at the factors of `(∂₁M)^m₁ × (∂₂M)^m₂`. -/
theorem apply_map_placement
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (pre : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)
    (x : List (boundaryFields P).Point) (π : Fin m₁ ⊕ Fin m₂ ≃ Fin x.length) :
    f (pre ++ x.map fun z => boundaryPoint V z.2) =
      ((reorderingSign (fun k => (boundaryFields P).degree (x.get k).1)
        ((boundaryFactors m₁ m₂).map π) (List.finRange x.length) : ℤˣ) : ℤ) *
        f (pre ++ (boundaryFactors m₁ m₂).map fun a => boundaryPoint V (x.get (π a)).2) := by
  have h1 := apply_map_perm hf (fun k => boundaryPoint V (x.get k).2)
    (perm_map_boundaryFactors π) (List.nodup_finRange _) pre
  have h2 : (List.finRange x.length).map (fun k => boundaryPoint V (x.get k).2) =
      x.map fun z => boundaryPoint V z.2 := by
    conv_rhs => rw [← List.map_get_finRange x, List.map_map]
    rfl
  rw [List.map_map, h2] at h1
  refine (Eq.trans (congrArg _ h1) ?_).symm
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (intCast_units_mul_self _)).trans
    (one_mul _))

/-- The sign of a placement is the one by which a formal function changes, up to that of bringing
the parameters to the front. -/
theorem superfieldSign_mul_apply
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (pre : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)
    (x : List (boundaryFields P).Point) (π : Fin m₁ ⊕ Fin m₂ ≃ Fin x.length) :
    ((superfieldSign (fun k => (x.get k).1) π : ℤ) : ℂ) *
      ((frontSign fun a => (x.get (π a)).1 : ℤ) *
        f (pre ++ (boundaryFactors m₁ m₂).map fun a => boundaryPoint V (x.get (π a)).2)) =
      f (pre ++ x.map fun z => boundaryPoint V z.2) := by
  rw [apply_map_placement hf pre x π, superfieldSign_eq, Units.val_mul, Int.cast_mul,
    mul_mul_mul_comm]
  exact (congrArg (· * _) (intCast_units_mul_self _)).trans (one_mul _)

/-- **A formal function as a sum of integrals of superfields**: if its values on boundary fields in
the order of the factors are given by distributional forms, up to the sign of bringing the
parameters to the front and the number of placements, then it is the sum of their functionals. -/
theorem sum_superfieldIntegral
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (pre : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)
    {γ : ∀ m₁ m₂, DeRhamForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) →ₗ[ℝ] ℂ}
    (h : ∀ m₁ m₂ (y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point),
      (∀ a, (y a).1.isLeft = a.isLeft) → γ m₁ m₂ (boundaryProduct y) =
        (placementCount m₁ m₂ : ℂ)⁻¹ * (frontSign fun a => (y a).1 : ℤ) *
          f (pre ++ (boundaryFactors m₁ m₂).map fun a => boundaryPoint V (y a).2))
    (x : List (boundaryFields P).Point) :
    ∑ m ∈ Finset.antidiagonal x.length, superfieldIntegral (γ m.1 m.2) x =
      f (pre ++ x.map fun z => boundaryPoint V z.2) := by
  obtain ⟨a, b, π₀, h₀⟩ := exists_placement fun k => (x.get k).1.isLeft
  have hm : ∀ {m₁ m₂}, (Fin m₁ ⊕ Fin m₂ ≃ Fin x.length) → m₁ + m₂ = x.length := fun π => by
    simpa using Fintype.card_congr π
  have hc := fun {m₁ m₂} {π : Fin m₁ ⊕ Fin m₂ ≃ Fin x.length} =>
    eq_card_of_placement (c := fun k => (x.get k).1.isLeft) (π := π)
  refine (Finset.sum_eq_single (a, b) (fun c _ hne => superfieldIntegral_eq_zero fun π hπ => ?_)
    fun h => absurd (Finset.mem_antidiagonal.2 (hm π₀)) h).trans
      (superfieldIntegral_eq_of_placement (fun π hπ => ?_) h₀)
  · have h1 := (hc hπ).trans (hc h₀).symm
    exact hne (Prod.ext h1 (by have := hm π; have := hm π₀; dsimp only at *; omega))
  · rw [← superfieldSign_mul_apply hf pre x π, zsmul_eq_mul]
    refine (congrArg _ (h _ _ _ hπ)).trans ?_
    rw [mul_assoc]
    exact mul_left_comm _ _ _

end BVBFV

end
