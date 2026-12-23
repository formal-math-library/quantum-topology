import Canon.Algebra.QuadraticForm.GaussSum
import Mathlib.LinearAlgebra.Dimension.Constructions

universe u v

namespace GaussSumWitt

open QuadraticMap

/-- The characters of a finite abelian group `A` with values in `kˣ`, `k` a field, as a map to the
monoid homomorphisms `Multiplicative A →* k`; it is injective.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, §A.7.1, unnumbered
(auxiliary; the printed notion is `MetricGroup.WittEquiv`).
Catalogue: qt-def-witt-equivalence. -/
theorem toMonoidHom_injective (A : Type u) [AddCommGroup A] (k : Type v) [Field k] :
    ∃ φ : (A →ₗ[ℤ] Additive kˣ) → (Multiplicative A →* k), Function.Injective φ := by
  refine ⟨fun f =>
    { toFun := fun a => ((Additive.toMul (f (Multiplicative.toAdd a)) : kˣ) : k)
      map_one' := by rw [toAdd_one, map_zero, toMul_zero, Units.val_one]
      map_mul' := fun a b => by rw [toAdd_mul, map_add, toMul_add, Units.val_mul] }, ?_⟩
  intro f g h
  refine LinearMap.ext fun a => ?_
  have h' := DFunLike.congr_fun h (Multiplicative.ofAdd a)
  exact Additive.toMul.injective (Units.ext h')

/-- A finite abelian group `A` has finitely many homomorphisms to `kˣ`, `k` a field.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, §A.7.1, unnumbered
(auxiliary; the printed notion is `MetricGroup.WittEquiv`).
Catalogue: qt-def-witt-equivalence. -/
theorem finite_hom (A : Type u) [AddCommGroup A] [Finite A] (k : Type v) [Field k] :
    Finite (A →ₗ[ℤ] Additive kˣ) := by
  obtain ⟨φ, hφ⟩ := toMonoidHom_injective A k
  exact ((linearIndependent_monoidHom (Multiplicative A) k).comp φ hφ).finite

/-- A finite abelian group `A` has at most `|A|` homomorphisms to `kˣ`, `k` a field: by the
independence of characters (Dedekind) they are linearly independent in `A → k`, of dimension
`|A|`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, §A.7.1, unnumbered
(auxiliary; the printed notion is `MetricGroup.WittEquiv`).
Catalogue: qt-def-witt-equivalence. -/
theorem card_hom_le (A : Type u) [AddCommGroup A] [Finite A] (k : Type v) [Field k] :
    Nat.card (A →ₗ[ℤ] Additive kˣ) ≤ Nat.card A := by
  classical
  obtain ⟨φ, hφ⟩ := toMonoidHom_injective A k
  have hli := (linearIndependent_monoidHom (Multiplicative A) k).comp φ hφ
  have := finite_hom A k
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (Multiplicative A)
  have := Fintype.ofFinite (A →ₗ[ℤ] Additive kˣ)
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h.trans (le_of_eq (Fintype.card_congr (Equiv.refl A)))

/-- The orthogonal complement of a sum of subgroups is the intersection of the complements,
`(A + B)^⊥ = A^⊥ ∩ B^⊥`, for any quadratic form on any abelian group.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, §A.7.1, unnumbered
(auxiliary; the printed notion is `MetricGroup.WittEquiv`).
Catalogue: qt-def-witt-equivalence. -/
theorem orthogonal_sup {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) (A B : Submodule ℤ G) :
    Q.orthogonal (A ⊔ B) = Q.orthogonal A ⊓ Q.orthogonal B := by
  refine le_antisymm (le_inf (Submodule.orthogonalBilin_le le_sup_left)
    (Submodule.orthogonalBilin_le le_sup_right)) ?_
  rintro x ⟨hA, hB⟩ y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, LinearMap.add_apply, hA a ha, hB b hb, add_zero]

/-- The polar form is symmetric for the orthogonality relation: `b(x, y) = 1` iff `b(y, x) = 1`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, §A.7.1, unnumbered
(auxiliary; the printed notion is `MetricGroup.WittEquiv`).
Catalogue: qt-def-witt-equivalence. -/
theorem polarBilin_isRefl {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) : Q.polarBilin.IsRefl := fun x y h => by
  rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]
  exact h

/-- For a metric group `(G, q)` with values in `kˣ`, `k` a field, and a subgroup `K`:
`|K| |K^⊥| = |G|`. By `b̂ : G ≅ Hom(G, kˣ)`, `K^⊥` is the kernel of the restriction
`Hom(G, kˣ) → Hom(K, kˣ)`, which embeds in `Hom(G/K, kˣ)`; both character groups are bounded by
`card_hom_le`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, §A.7.1, unnumbered
(auxiliary; the printed notion is `MetricGroup.WittEquiv`).
Catalogue: qt-def-witt-equivalence. -/
theorem card_mul_card_orthogonal {k : Type v} [Field k] (G : MetricGroup.{u} kˣ)
    (K : Submodule ℤ G.carrier) :
    Nat.card K * Nat.card (G.form.orthogonal K) = Nat.card G.carrier := by
  have : Finite (G.carrier ⧸ K) := Finite.of_surjective _ (Submodule.mkQ_surjective K)
  have := finite_hom G.carrier k
  have := finite_hom K k
  have := finite_hom (G.carrier ⧸ K) k
  let r : (G.carrier →ₗ[ℤ] Additive kˣ) →+ (K →ₗ[ℤ] Additive kˣ) :=
    { toFun := fun f => f.comp K.subtype
      map_zero' := LinearMap.zero_comp _
      map_add' := fun f g => LinearMap.add_comp _ _ _ }
  have hb := G.polarNondegenerate
  have hker : Nat.card (G.form.orthogonal K) = Nat.card r.ker := by
    refine Nat.card_congr ((Equiv.ofBijective _ hb).subtypeEquiv fun x => ?_)
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro hx
      refine LinearMap.ext fun n => ?_
      have h := hx n n.2
      rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply] at h
      exact h
    · intro hx n hn
      have h := LinearMap.congr_fun hx ⟨n, hn⟩
      rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]
      exact h
  have hker_le : Nat.card r.ker ≤ Nat.card (G.carrier ⧸ K) := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun f : r.ker => K.liftQ f.1 fun n hn => ?_) fun f g h => ?_)
      (card_hom_le (G.carrier ⧸ K) k)
    · have h := LinearMap.congr_fun (AddMonoidHom.mem_ker.mp f.2) ⟨n, hn⟩
      exact h
    · refine Subtype.ext (LinearMap.ext fun x => ?_)
      have h' := LinearMap.congr_fun h (Submodule.Quotient.mk x)
      exact h'
  have hrange : Nat.card r.range ≤ Nat.card K :=
    le_trans (Nat.card_le_card_of_injective (fun f : r.range => f.1) Subtype.val_injective)
      (card_hom_le K k)
  have hhom : Nat.card (G.carrier →ₗ[ℤ] Additive kˣ) = Nat.card G.carrier :=
    (Nat.card_congr (Equiv.ofBijective _ hb)).symm
  have hsplit : Nat.card (G.carrier →ₗ[ℤ] Additive kˣ) = Nat.card r.range * Nat.card r.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup r.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange r).toEquiv]
  have hG : Nat.card G.carrier = Nat.card (G.carrier ⧸ K) * Nat.card K :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K.toAddSubgroup
  rw [hker]
  apply le_antisymm
  · rw [hG, mul_comm]
    exact Nat.mul_le_mul_right _ hker_le
  · rw [← hhom, hsplit]
    exact Nat.mul_le_mul_right _ hrange

/-- For a metric group `(G, q)` with values in `kˣ`, `k` a field: `(K^⊥)^⊥ = K` for every
subgroup `K`, by `card_mul_card_orthogonal` applied to `K` and to `K^⊥`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, §A.7.1, unnumbered
(auxiliary; the printed notion is `MetricGroup.WittEquiv`).
Catalogue: qt-def-witt-equivalence. -/
theorem orthogonal_orthogonal {k : Type v} [Field k] (G : MetricGroup.{u} kˣ)
    (K : Submodule ℤ G.carrier) : G.form.orthogonal (G.form.orthogonal K) = K := by
  have hle : K ≤ G.form.orthogonal (G.form.orthogonal K) :=
    Submodule.le_orthogonalBilin_orthogonalBilin (polarBilin_isRefl G.form)
  have h1 := card_mul_card_orthogonal G K
  have h2 := card_mul_card_orthogonal G (G.form.orthogonal K)
  have hpos : 0 < Nat.card (G.form.orthogonal K) := Nat.card_pos
  have hcard : Nat.card (G.form.orthogonal (G.form.orthogonal K)) = Nat.card K := by
    rw [← h1, mul_comm (Nat.card K)] at h2
    exact Nat.eq_of_mul_eq_mul_left hpos h2
  refine (Submodule.toAddSubgroup_injective
    (AddSubgroup.eq_of_le_of_card_ge hle (le_of_eq hcard))).symm

/-- The polar form of the induced form on `H^⊥/H` is `b̃(x + H, y + H) = b(x, y)`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, §A.7.1, unnumbered
(auxiliary; the printed notion is `MetricGroup.WittEquiv`).
Catalogue: qt-def-witt-equivalence. -/
theorem subquotientForm_polarBilin {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
    (Q : QuadraticMap ℤ G (Additive M)) (H : Submodule ℤ G) (hH : ∀ x ∈ H, Q x = 0)
    (x y : H.orthogonalBilin Q.polarBilin) :
    (Q.subquotientForm H hH).polarBilin (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Q.polarBilin x y := by
  rw [polarBilin_apply_apply, polarBilin_apply_apply, polar, polar, ← Submodule.Quotient.mk_add]
  rfl

/-- For a metric group `(G, q)` with values in `kˣ`, `k` a field, and `H` isotropic, the
subquotient `H^⊥/H` with its induced form is again non-degenerate: `b̃` has trivial kernel since
`(H^⊥)^⊥ = H`, and an injective map from `H^⊥/H` to `Hom(H^⊥/H, kˣ)`, which has at most
`|H^⊥/H|` elements, is bijective.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, §A.7.1, unnumbered
(auxiliary; the printed notion is `MetricGroup.WittEquiv`).
Catalogue: qt-def-witt-equivalence. -/
theorem subquotient_polarNondegenerate {k : Type v} [Field k] (G : MetricGroup.{u} kˣ)
    (H : Submodule ℤ G.carrier) (hH : ∀ x ∈ H, G.form x = 0) :
    Function.Bijective (G.form.subquotientForm H hH).polarBilin := by
  have : Finite (H.orthogonalBilin G.form.polarBilin ⧸
      H.comap (H.orthogonalBilin G.form.polarBilin).subtype) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have := finite_hom (H.orthogonalBilin G.form.polarBilin ⧸
      H.comap (H.orthogonalBilin G.form.polarBilin).subtype) k
  have hinj : Function.Injective (G.form.subquotientForm H hH).polarBilin := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ p
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hx : (x : G.carrier) ∈ G.form.orthogonal (G.form.orthogonal H) := fun y hy => by
      have h := LinearMap.congr_fun hp (Submodule.Quotient.mk ⟨y, hy⟩)
      rw [Submodule.mkQ_apply, subquotientForm_polarBilin, LinearMap.zero_apply] at h
      exact polarBilin_isRefl G.form _ _ h
    rw [orthogonal_orthogonal] at hx
    exact hx
  exact hinj.bijective_of_nat_card_le (card_hom_le _ k)

end GaussSumWitt
