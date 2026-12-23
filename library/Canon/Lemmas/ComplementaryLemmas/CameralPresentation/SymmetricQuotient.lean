import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.FiniteTorsor
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# The plane as a double cover of its symmetric quotient

Two numbers up to order are the same as their sum and product. So the plane with coordinates `x`,
`y` maps onto the plane with coordinates `s = x + y`, `p = x y`, and this is the quotient by the
group of permutations of the coordinates. Where the discriminant `s ^ 2 - 4 p` does not vanish it is
a torsor under this group.

## Main definitions and results

* `ComplementaryLemmas.CameralPresentation.symmetricCover`: the cover with the action of the permutations.
* `ComplementaryLemmas.CameralPresentation.existsUnique_symmetricCover_comp_eq`: it is the quotient.
* `ComplementaryLemmas.CameralPresentation.isFiniteGroupTorsor_symmetricCover`: it is a torsor where the
  discriminant does not vanish.
* `ComplementaryLemmas.CameralPresentation.dense_discriminantOpen`: this happens on a dense open.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial

noncomputable section

namespace ComplementaryLemmas.CameralPresentation

variable (k : Type u) [CommRing k]

/-- The polynomials in the sum and the product of two variables. -/
def sumProdHom : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![X 0 + X 1, X 0 * X 1]

theorem sumProdHom_eq (a : MvPolynomial (Fin 2) k) :
    sumProdHom k a = (esymmAlgHom (Fin 2) k 2 a).val := by
  rw [esymmAlgHom_apply, sumProdHom]
  congr 2
  ext i : 1
  fin_cases i
  · simp [esymm_one]
  · have h : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := rfl
    simp [esymm, h]

theorem sumProdHom_injective : Function.Injective (sumProdHom k) := fun a b h => by
  rw [sumProdHom_eq, sumProdHom_eq] at h
  exact (esymmAlgEquiv (Fin 2) k (Fintype.card_fin 2)).injective (Subtype.ext h)

/-- A polynomial in two variables that does not change when they are permuted is a polynomial in
their sum and product. -/
theorem exists_sumProdHom_eq {b : MvPolynomial (Fin 2) k}
    (hb : ∀ w : Equiv.Perm (Fin 2), rename w b = b) : ∃ a, sumProdHom k a = b := by
  obtain ⟨a, ha⟩ := (esymmAlgEquiv (Fin 2) k (Fintype.card_fin 2)).surjective ⟨b, hb⟩
  exact ⟨a, (sumProdHom_eq k a).trans (congrArg Subtype.val ha)⟩

theorem rename_sumProdHom (w : Equiv.Perm (Fin 2)) (a : MvPolynomial (Fin 2) k) :
    rename w (sumProdHom k a) = sumProdHom k a := by
  rw [sumProdHom_eq]
  exact (esymmAlgHom (Fin 2) k 2 a).2 w

/-- The map from the plane to the plane that takes two numbers to their sum and product. -/
def sumProdMap : Spec (.of (MvPolynomial (Fin 2) k)) ⟶ Spec (.of (MvPolynomial (Fin 2) k)) :=
  Spec.map (CommRingCat.ofHom (sumProdHom k).toRingHom)

/-- The permutation `w` of the coordinates of the plane, which takes the point `(x i)` to
`(x (w⁻¹ i))`. -/
def permute (w : Equiv.Perm (Fin 2)) :
    Spec (.of (MvPolynomial (Fin 2) k)) ⟶ Spec (.of (MvPolynomial (Fin 2) k)) :=
  Spec.map (CommRingCat.ofHom (rename (R := k) ⇑w⁻¹).toRingHom)

theorem permute_comp_sumProdMap (w : Equiv.Perm (Fin 2)) :
    permute k w ≫ sumProdMap k = sumProdMap k := by
  rw [permute, sumProdMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (RingHom.ext (rename_sumProdHom k w⁻¹))

/-- The plane over the plane of the values of the sum and the product, with the permutations of the
coordinates. -/
def symmetricCover : Action (Over (Spec (.of (MvPolynomial (Fin 2) k)))) (Equiv.Perm (Fin 2)) where
  V := Over.mk (sumProdMap k)
  ρ :=
    { toFun := fun w => Over.homMk (permute k w) (permute_comp_sumProdMap k w)
      map_one' := Over.OverMorphism.ext <| (congrArg (fun f => Spec.map (CommRingCat.ofHom f))
        (RingHom.ext fun a => rename_id_apply a)).trans (Spec.map_id _)
      map_mul' := fun v w => Over.OverMorphism.ext <| (congrArg
        (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun a =>
          (rename_rename (⇑v⁻¹) (⇑w⁻¹) a).symm)).trans (Spec.map_comp _ _) }

/-- The plane of the values of the sum and the product has as functions the symmetric functions on
the plane. -/
theorem isInvariantQuotient_symmetricCover :
    IsInvariantQuotient (schemeAction (symmetricCover k)) (symmetricCover k).V.hom :=
  isInvariantQuotient_specMap
    (τ := fun w => CommRingCat.ofHom (rename (R := k) (w⁻¹ : Equiv.Perm (Fin 2))).toRingHom)
    (fun _ => rfl) (fun w => CommRingCat.hom_ext (RingHom.ext (rename_sumProdHom k w⁻¹)))
    (sumProdHom_injective k) fun b hb => exists_sumProdHom_eq k fun w => by
      simpa using hb w⁻¹

/-- **The quotient by the permutations**: a morphism from the plane to any scheme that does not
change when the coordinates are permuted factors uniquely through the sum and the product. -/
theorem existsUnique_symmetricCover_comp_eq {Z : Scheme.{u}} (f : (symmetricCover k).V.left ⟶ Z)
    (hf : ∀ w, Over.Hom.left ((symmetricCover k).ρ w) ≫ f = f) :
    ∃! g : Spec (.of (MvPolynomial (Fin 2) k)) ⟶ Z, (symmetricCover k).V.hom ≫ g = f :=
  (isInvariantQuotient_symmetricCover k).existsUnique_comp_eq hf

/-- The open where the discriminant `s ^ 2 - 4 p` does not vanish. -/
def discriminantOpen : (Spec (.of (MvPolynomial (Fin 2) k))).Opens :=
  PrimeSpectrum.basicOpen (X 0 ^ 2 - 4 * X 1)

theorem sumProdHom_discriminant :
    sumProdHom k (X 0 ^ 2 - 4 * X 1) = (X 0 - X 1) ^ 2 := by
  simp only [sumProdHom, map_sub, map_mul, map_pow, aeval_X, map_ofNat, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- **The torsor**: where the discriminant does not vanish, the permutations act freely and
transitively on the pairs with a given sum and product. -/
theorem isFiniteGroupTorsor_symmetricCover : IsFiniteGroupTorsor
    (((Over.pullback (discriminantOpen k).ι).mapAction (Equiv.Perm (Fin 2))).obj
      (symmetricCover k)) := by
  refine isFiniteGroupTorsor_pullback (isInvariantQuotient_symmetricCover k) _
    fun w hw K _ x y hxy hx => ?_
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x
  have hw' : w⁻¹ 0 = 1 :=
    (by decide : ∀ w : Equiv.Perm (Fin 2), w ≠ 1 → w⁻¹ 0 = 1) w hw
  have hφ : φ (X 1) = φ (X 0) := by
    have h := congrArg (fun f => f (X 0)) (congrArg CommRingCat.Hom.hom
      (Spec.map_injective ((Spec.map_comp _ _).trans hx)))
    rwa [← hw', ← rename_X (R := k) ⇑w⁻¹]
  have hz : (Spec.map φ ≫ sumProdMap k) (IsLocalRing.closedPoint K) ∈ discriminantOpen k :=
    hxy ▸ (y (IsLocalRing.closedPoint K)).2
  refine hz ?_
  change φ (sumProdHom k (X 0 ^ 2 - 4 * X 1)) ∈ (IsLocalRing.closedPoint K).asIdeal
  rw [sumProdHom_discriminant, map_pow, map_sub, hφ, sub_self, zero_pow two_ne_zero]
  exact Ideal.zero_mem _

/-- The discriminant does not vanish on a dense open. -/
theorem dense_discriminantOpen [IsDomain k] :
    Dense (discriminantOpen k : Set (Spec (.of (MvPolynomial (Fin 2) k)))) := by
  refine (discriminantOpen k).2.dense ⟨⟨⊥, Ideal.isPrime_bot⟩, fun h => ?_⟩
  simpa using congrArg (eval ![1, 0]) (Ideal.mem_bot.1 h)

end ComplementaryLemmas.CameralPresentation
