/-
The disc gives the unit of the bulk product.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.ClosedUnit
import Canon.Lemmas.ComplementaryLemmas.OpenClosedTFT.JoinedStates

/-!
# The disc gives the unit of the bulk product

In an open-closed topological field theory the disc with an outgoing closed string makes a bulk
state.  This state is the unit of the bulk product, the product of the disc with two holes: with
one hole filled by a disc, the disc with two holes is a cylinder.

## Main result

* `ComplementaryLemmas.OpenClosedTFT.Φ_disc_mul`
-/

open Set TensorProduct OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

noncomputable section

namespace ComplementaryLemmas.OpenClosedTFT

open DiscHoles

/-- Equality up to the sign of a product is transitive. -/
theorem eq_or_neg_trans {p : Prop} {M : Type*} [AddCommGroup M] {x y z : M}
    (h : x = y ∨ p ∧ x = -y) (h' : y = z ∨ p ∧ y = -z) : x = z ∨ p ∧ x = -z := by
  rcases h with rfl | ⟨hp, rfl⟩
  · exact h'
  · rcases h' with rfl | ⟨-, rfl⟩
    · exact .inr ⟨hp, rfl⟩
    · exact .inl (neg_neg z)

theorem eq_or_neg_symm {p : Prop} {M : Type*} [AddCommGroup M] {x y : M}
    (h : x = y ∨ p ∧ x = -y) : y = x ∨ p ∧ y = -x :=
  h.imp Eq.symm fun h => ⟨h.1, (neg_eq_iff_eq_neg.2 h.2).symm⟩

variable {L : Type} {H : Option (L × L) → Type} [∀ s, AddCommGroup (H s)] [∀ s, Module ℂ (H s)]
  {G : ∀ s, SuperVectorSpace ℂ (H s)}
  {Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
    IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))}

/-- Two maps that are the same product have the same values, up to sign. -/
theorem IsSameProduct.apply {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] {f g : M →ₗ[ℂ] N} (h : IsSameProduct G Φ f g) (x : M) :
    f x = g x ∨ HasOddMetric G Φ ∧ f x = -g x := by
  rcases h with rfl | ⟨hp, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨hp, rfl⟩

variable (T : OpenClosedTopologicalFieldTheory.{0} L) {S : OpenClosedBorderedSurface.{0} L}
  {m n m₁ m₂ : ℕ}

/-- Equal lists of sectors give the same product. -/
theorem Φ_tprod_congr {p : Prop} {a a' : Fin m → Option (L × L)} {b b' : Fin n → Option (L × L)}
    {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n} (ha : a = a') (hb : b = b')
    (h : IsEnumeration S a b inc out) (h' : IsEnumeration S a' b' inc out)
    {x : ∀ i, T.H (a i)} {x' : ∀ i, T.H (a' i)} {y : ∀ i, T.H (b i)} {y' : ∀ i, T.H (b' i)}
    (hx : x ≍ x') (hy : y ≍ y')
    (e : T.Φ S h (⨂ₜ[ℂ] i, x i) = (⨂ₜ[ℂ] j, y j) ∨ p ∧ T.Φ S h (⨂ₜ[ℂ] i, x i) = -⨂ₜ[ℂ] j, y j) :
    T.Φ S h' (⨂ₜ[ℂ] i, x' i) = (⨂ₜ[ℂ] j, y' j) ∨
      p ∧ T.Φ S h' (⨂ₜ[ℂ] i, x' i) = -⨂ₜ[ℂ] j, y' j := by
  subst ha hb
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  exact e

/-- Two joined lists of bulk states. -/
theorem rec_heq_append (x₁ : Fin m₁ → T.H none) (x₂ : Fin m₂ → T.H none) :
    (fun i : Fin (m₁ + m₂) => (Sum.rec x₁ x₂ (finSumFinEquiv.symm i) : T.H (Sum.elim
      (fun _ : Fin m₁ => (none : Option (L × L))) (fun _ : Fin m₂ => none)
        (finSumFinEquiv.symm i)))) ≍ Fin.append x₁ x₂ := by
  refine Function.hfunext rfl fun i j hij => ?_
  obtain rfl := eq_of_heq hij
  induction i using Fin.addCases with
  | left i => rw [finSumFinEquiv_symm_apply_castAdd, Fin.append_left]; exact HEq.rfl
  | right i => rw [finSumFinEquiv_symm_apply_natAdd, Fin.append_right]; exact HEq.rfl

/-- The bulk state of a surface without inputs, next to a cylinder. -/
theorem Φ_union_cylinder {S₁ S₂ : OpenClosedBorderedSurface.{0} L} {inc₁ : Fin 0 → Fin S₁.n}
    {out₁ : Fin 1 → Fin S₁.n} {inc₂ out₂ : Fin 1 → Fin S₂.n} {inc : Fin (0 + 1) → Fin S.n}
    {out : Fin (1 + 1) → Fin S.n}
    (h₁ : IsEnumeration S₁ (fun _ => none) (fun _ => none) inc₁ out₁)
    (h₂ : IsEnumeration S₂ (fun _ => none) (fun _ => none) inc₂ out₂)
    (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out)
    (hu : IsDisjointUnion S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out)
    (hI : IsIdentity S₂ (fun _ => none) inc₂ out₂)
    {e : T.H none} (he : T.Φ S₁ h₁ (⨂ₜ[ℂ] i : Fin 0, i.elim0) = ⨂ₜ[ℂ] _, e) (x : T.H none) :
    T.Φ S h (⨂ₜ[ℂ] i, Fin.append (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => x) i) =
        (⨂ₜ[ℂ] i, Fin.append (fun _ : Fin 1 => e) (fun _ : Fin 1 => x) i) ∨
      HasOddMetric T.grading T.Φ ∧
        T.Φ S h (⨂ₜ[ℂ] i, Fin.append (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => x) i) =
          -⨂ₜ[ℂ] i, Fin.append (fun _ : Fin 1 => e) (fun _ : Fin 1 => x) i := by
  have h' : IsEnumeration S
      (fun i => Sum.elim (fun _ : Fin 0 => none) (fun _ : Fin 1 => none) (finSumFinEquiv.symm i))
      (fun i => Sum.elim (fun _ : Fin 1 => none) (fun _ : Fin 1 => none) (finSumFinEquiv.symm i))
      inc out := by
    rw [elim_none_eq, elim_none_eq]
    exact h
  refine Φ_tprod_congr T (elim_none_eq 0 1) (elim_none_eq 1 1) h' h (rec_heq_append T _ _)
    (rec_heq_append T _ _) ?_
  obtain ⟨δ, -, hδ⟩ := T.union h₁ h₂ h' hu
  have h3 := hδ.apply ((⨂ₜ[ℂ] i : Fin 0, i.elim0) ⊗ₜ[ℂ] (⨂ₜ[ℂ] _ : Fin 1, x))
  have h4 : signOperator (fun _ : Fin 0 => T.grading none) δ (⨂ₜ[ℂ] i : Fin 0, i.elim0) =
      ⨂ₜ[ℂ] i : Fin 0, i.elim0 :=
    (PiTensorProduct.map_tprod _ _).trans (congrArg _ (funext fun i => i.elim0))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
    h4, he, T.normalization h₂ hI, LinearMap.id_apply, joinTensors_tmul, joinTensors_tmul] at h3
  exact h3

/-- **The disc is the unit of the bulk product.**  The product of the disc with two holes, applied
to the state of the disc and to `x`, is `x`. -/
theorem Φ_disc_mul (D : DiscHoles 2) (E : DiscHoles 0) {e : T.H none}
    (he : T.Φ (E.surface L) (E.isEnumeration_surface L) (⨂ₜ[ℂ] i : Fin 0, i.elim0) = ⨂ₜ[ℂ] _, e)
    (x : T.H none) :
    T.Φ (D.surface L) (D.isEnumeration_surface L) (⨂ₜ[ℂ] i, ![e, x] i) = (⨂ₜ[ℂ] _, x) ∨
      HasOddMetric T.grading T.Φ ∧
        T.Φ (D.surface L) (D.isEnumeration_surface L) (⨂ₜ[ℂ] i, ![e, x] i) = -⨂ₜ[ℂ] _, x := by
  let F : DiscHoles 1 :=
    { centre := fun _ => 0
      radius := fun _ => 1 / 2
      radius_pos := fun _ => by norm_num
      norm_add_lt := fun _ => by norm_num
      add_lt_norm_sub := fun i j h => absurd (Subsingleton.elim i j) h }
  have hU := Φ_union_cylinder T (E.isEnumeration_surface L) (F.isEnumeration_surface L)
    (E.isEnumeration_union F L) (isFreeUnion_disjointUnion _ _ _ _) (F.isIdentity_surface L rfl)
    he x
  have hS := (T.sewing (E.isEnumeration_union F L) (D.isEnumeration_surface L)
    ((D.fill E F).isEnumeration_surface L) (D.isSewing_fill E F L)).apply
    (⨂ₜ[ℂ] i, Fin.append (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => x) i)
  have hx : Fin.append (fun i : Fin 0 => (i.elim0 : T.H none)) (fun _ : Fin 1 => x) = fun _ => x :=
    funext fun i => by
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i => rw [Fin.append_right]
  have hex : Fin.append (fun _ : Fin 1 => e) (fun _ : Fin 1 => x) = ![e, x] :=
    funext fun i => by fin_cases i <;> rfl
  rw [hex] at hU
  rw [T.normalization ((D.fill E F).isEnumeration_surface L)
    ((D.fill E F).isIdentity_surface L rfl), LinearMap.id_apply, hx] at hS
  rw [hx] at hU
  refine eq_or_neg_trans ?_ (eq_or_neg_symm hS)
  rcases hU with hU | ⟨hp, hU⟩
  · exact .inl (congrArg _ hU.symm)
  · refine .inr ⟨hp, ?_⟩
    rw [LinearMap.comp_apply, hU, map_neg, neg_neg]

end ComplementaryLemmas.OpenClosedTFT

end
