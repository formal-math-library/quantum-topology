/-
Tests for the identity symmetric monoidal homomorphism data: its values, the axioms of a
symmetric monoidal homomorphism on every symmetric monoidal bicategory, the double deloopings
of `ℤ/4` and of `ℤ/2`, the thin bicategories of ordered commutative monoids, and the chaotic
bicategories of monoids, where a tensor product of identity 1-cells need not be an identity 1-cell.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite.Sanity
import Canon.Lemmas.Bicategory.ChaoticSymmetric
import Canon.Lemmas.Bicategory.DeloopFourSymmetric
import Canon.Lemmas.Bicategory.DeloopPermBoolSymmetric
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA2
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2

namespace SymBicatId.Sanity

universe w₁ v₁ u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Values

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M} {π : Pentagonator S}
  {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
  (Sm : SymmetricMonoidalBicategory S π hπ U ν)

/-- The identity data fix objects, 1-cells and 2-cells. -/
theorem symId_apply {a b : M} {f g : a ⟶ b} (η : f ⟶ g) :
    (symId Sm).obj a = a ∧ (symId Sm).map f = f ∧ (symId Sm).map₂ η = η :=
  ⟨rfl, rfl, rfl⟩

/-- The comparison `χ` of the identity data, and its adjoint inverse, have identity 1-cells as
components. -/
theorem symId_χ_app (a b : M) :
    (symId Sm).χ.hom.app (a, b) = 𝟙 (S.tensorObj a b) ∧
      (symId Sm).χ.inv.app (a, b) = 𝟙 (S.tensorObj a b) :=
  ⟨rfl, rfl⟩

/-- The naturality cells of the comparison `χ` of the identity data are unit constraints:
`(f ⊗ g) ≫ 𝟙 ≅ 𝟙 ≫ (f ⊗ g)` is the right unitor followed by the inverse left unitor. -/
theorem symId_χ_naturality {a b a' b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    (symId Sm).χ.hom.naturality (f ×ₘ g) =
      ρ_ (S.tensor.map (f ×ₘ g)) ≪≫ (λ_ (S.tensor.map (f ×ₘ g))).symm :=
  rfl

/-- The unit comparison `ι` of the identity data is the identity 1-cell of the unit object, in
both directions. -/
theorem symId_ι : (symId Sm).ι.hom = 𝟙 U.unit ∧ (symId Sm).ι.inv = 𝟙 U.unit :=
  ⟨rfl, rfl⟩

/-- The braiding cell `u` of the identity data is the unit constraint of the braiding 1-cell:
the right unitor followed by the inverse left unitor. -/
theorem symId_u (a b : M) :
    (symId Sm).u a b = ρ_ (Sm.braiding.bApp a b) ≪≫ (λ_ (Sm.braiding.bApp a b)).symm :=
  rfl

/-- The identity data are strict: the constraints of the underlying homomorphism are
identities, `χ` and `ι` have identity components, and every cell is a transport along an
equality of 1-cells. -/
theorem symId_isStrict : (symId Sm).IsStrict :=
  law_symId_isStrict

end Values

section Deloop

open DeloopFour

/-- In the double delooping of `ℤ/4` the cells `ω`, `γ`, `δ`, `u` of the identity data are
zero, whatever the structure cells `π = p`, `μ⁻¹ = m` and `S = y` of the bicategory. -/
theorem deloop_symId_cells (p m y : ZMod 4) :
    val ((symId (symmetricOver p m y)).ω pt pt pt).hom = 0 ∧
      val ((symId (symmetricOver p m y)).γ pt).hom = 0 ∧
      val ((symId (symmetricOver p m y)).δ pt).hom = 0 ∧
      val ((symId (symmetricOver p m y)).u pt pt).hom = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In the double delooping of `ℤ/4` the identity data satisfy the axioms (HTA1), (HTA2),
(BHA1), (BHA2) of a symmetric monoidal homomorphism, for all structure cells: in (HTA1) both
sides are the pentagonator `p`, in (HTA2) the middle 2-unitor `m`, in (BHA1) and (BHA2) the
hexagonators. -/
theorem deloop_symId_axioms (p m y : ZMod 4) :
    (symId (symmetricOver p m y)).toMonoidalHomomorphismData.HTA1 (monoidal p m)
        (monoidal p m) ∧
      (symId (symmetricOver p m y)).toMonoidalHomomorphismData.HTA2 (monoidal p m)
        (monoidal p m) ∧
      (symId (symmetricOver p m y)).toBraidedMonoidalHomomorphismData.BHA1 ∧
      (symId (symmetricOver p m y)).toBraidedMonoidalHomomorphismData.BHA2 := by
  refine ⟨fun A B C D => ?_, fun A B => ?_, fun A B C => ?_, fun A B C => ?_⟩
  · cases A; cases B; cases C; cases D
    revert p m y
    decide +kernel
  · cases A; cases B
    revert p m y
    decide +kernel
  · cases A; cases B; cases C
    revert p m y
    decide +kernel
  · cases A; cases B; cases C
    revert p m y
    decide +kernel

/-- The values of the two sides of (HTA1) for the identity data in the double delooping of
`ℤ/4`: both are the pentagonator `p`. -/
theorem deloop_symId_hta1_val (p m y : ZMod 4) :
    val ((symId (symmetricOver p m y)).toMonoidalHomomorphismData.hta1Left
        (monoidal p m).pentagonator pt pt pt pt) = p ∧
      val ((symId (symmetricOver p m y)).toMonoidalHomomorphismData.hta1Right
        (monoidal p m).pentagonator pt pt pt pt) = p := by
  revert p m y
  decide +kernel

/-- The values of the two sides of (HTA2) for the identity data in the double delooping of
`ℤ/4`: both are the middle 2-unitor `m`. -/
theorem deloop_symId_hta2_val (p m y : ZMod 4) :
    val ((symId (symmetricOver p m y)).toMonoidalHomomorphismData.hta2Left
        (monoidal p m).twoUnitors pt pt) = m ∧
      val ((symId (symmetricOver p m y)).toMonoidalHomomorphismData.hta2Right
        (monoidal p m).twoUnitors pt pt) = m := by
  revert p m y
  decide +kernel

/-- The values of the two sides of (HTA1) and of (HTA2) for the identity data in the double
delooping of `ℤ/4`: the pentagonator `p` and the middle 2-unitor `m`. -/
theorem deloop_symId_hta_val (p m y : ZMod 4) :
    val ((symId (symmetricOver p m y)).toMonoidalHomomorphismData.hta1Left
        (monoidal p m).pentagonator pt pt pt pt) = p ∧
      val ((symId (symmetricOver p m y)).toMonoidalHomomorphismData.hta1Right
        (monoidal p m).pentagonator pt pt pt pt) = p ∧
      val ((symId (symmetricOver p m y)).toMonoidalHomomorphismData.hta2Left
        (monoidal p m).twoUnitors pt pt) = m ∧
      val ((symId (symmetricOver p m y)).toMonoidalHomomorphismData.hta2Right
        (monoidal p m).twoUnitors pt pt) = m :=
  ⟨(deloop_symId_hta1_val p m y).1, (deloop_symId_hta1_val p m y).2,
    (deloop_symId_hta2_val p m y).1, (deloop_symId_hta2_val p m y).2⟩

/-- The identity monoidal homomorphism data of `Deloop` are the member of `homData` on
multiplication by `1` with zero cells. -/
theorem deloop_monoidalId_eq : monoidalId tensorUnit = homData 1 0 0 0 := by
  have hh := homData_χ_ι_val 1 0 0 0
  have hc : val ((monoidalId tensorUnit).χ.hom.naturality (𝟙 (pt, pt))).hom = 0 ∧
      val ((monoidalId tensorUnit).χ.inv.naturality (𝟙 (pt, pt))).hom = 0 ∧
      val ((monoidalId tensorUnit).χ.unit.hom.as.app (pt, pt)) = 0 ∧
      val ((monoidalId tensorUnit).χ.counit.hom.as.app (pt, pt)) = 0 ∧
      val (monoidalId tensorUnit).ι.unit.hom = 0 ∧
      val (monoidalId tensorUnit).ι.counit.hom = 0 := by
    decide +kernel
  refine monoidalHomomorphismData_ext _ _ scale_one.symm ?_ ?_ ?_ ?_
    (hc.2.2.2.2.1.trans hh.2.2.2.2.1.symm) (hc.2.2.2.2.2.trans hh.2.2.2.2.2.symm) ?_ ?_ ?_
  · rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    exact hc.1.trans hh.1.symm
  · rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    exact hc.2.1.trans hh.2.1.symm
  · rintro ⟨⟨⟩, ⟨⟩⟩
    exact hc.2.2.1.trans hh.2.2.1.symm
  · rintro ⟨⟨⟩, ⟨⟩⟩
    exact hc.2.2.2.1.trans hh.2.2.2.1.symm
  · rintro ⟨⟩ ⟨⟩ ⟨⟩
    rfl
  · rintro ⟨⟩
    rfl
  · rintro ⟨⟩
    rfl

/-- The identity data computed in the double delooping of `ℤ/4`, where homomorphism data are
determined by the values of their 2-cells: they are the data on multiplication by `1` with
zero cells `ω`, `γ`, `δ`, `u`. -/
theorem deloop_symId_eq (p m y : ZMod 4) (h : 2 * (0 : ZMod 4) = 2 * (1 * (p + y) + p + y)) :
    symId (symmetricOver p m y) = syllepticData p m y p m y 1 0 0 0 0 h := by
  refine syllepticMonoidalHomomorphismData_ext _ _ (braidedMonoidalHomomorphismData_ext _ _
    deloop_monoidalId_eq ?_)
  rintro ⟨⟩ ⟨⟩
  rfl

/-- The identity data of the double delooping of `ℤ/4` are the data of a symmetric monoidal
homomorphism: those of `symHom` on multiplication by `1` with `γ = 0`. -/
theorem deloop_symId_symHom (p m y : ZMod 4) :
    symId (symmetricOver p m y) =
      (symHom p m y p m y 1 0).toSyllepticMonoidalHomomorphismData := by
  have h : ∀ p y p' y' k : ZMod 4,
      2 * (k * y - y' + (k * p - p')) = 2 * (k * (p + y) + p' + y') := by
    decide
  have h₁ : ∀ p y : ZMod 4, 2 * (0 : ZMod 4) = 2 * (1 * (p + y) + p + y) := by decide
  refine (deloop_symId_eq p m y (h₁ p y)).trans ?_
  change syllepticData p m y p m y 1 0 0 0 0 _ =
    syllepticData p m y p m y _ _ _ _ _ (h p y p y 1)
  congr 1 <;> ring

/-- The identity data are a unit for composition, on both sides and on the nose, in the double
delooping of `ℤ/4`: composing the data `(k; ω, γ, δ, u)` with the identity data of the source
or of the target gives the same data back. -/
theorem deloop_compData_symId (p m y p' m' y' k w g d v : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) :
    SymBicatComp.compositeData (symId (symmetricOver p m y))
        (syllepticData p m y p' m' y' k w g d v h) = syllepticData p m y p' m' y' k w g d v h ∧
      SymBicatComp.compositeData (syllepticData p m y p' m' y' k w g d v h)
        (symId (symmetricOver p' m' y')) = syllepticData p m y p' m' y' k w g d v h := by
  have h₁ : ∀ p y : ZMod 4, 2 * (0 : ZMod 4) = 2 * (1 * (p + y) + p + y) := by decide
  rw [deloop_symId_eq p m y (h₁ p y), deloop_symId_eq p' m' y' (h₁ p' y'),
    SymBicatComp.Sanity.deloop_compData_eq, SymBicatComp.Sanity.deloop_compData_eq]
  constructor <;> congr 1 <;> simp

end Deloop

section DeloopTwo

open HomomorphismSanity.PrepWitness in
/-- The double delooping of `ℤ/2` has one object and one 1-cell, its 2-cells are the two
permutations of `Bool` and its pentagonator is the transposition; its identity data are strict. -/
theorem deloopTwo_symId_isStrict :
    (∀ f g : pt ⟶ pt, (f ⟶ g) = Equiv.Perm Bool) ∧ (symId symmetricDeloop).IsStrict :=
  ⟨fun _ _ => rfl, symId_isStrict _⟩

open HomomorphismSanity.PrepWitness in
/-- In the double delooping of `ℤ/2` the cells `ω`, `γ`, `δ`, `u` of the identity data are the
identity permutation. -/
theorem deloopTwo_symId_cells :
    ((symId symmetricDeloop).ω pt pt pt).hom = Equiv.refl Bool ∧
      ((symId symmetricDeloop).γ pt).hom = Equiv.refl Bool ∧
      ((symId symmetricDeloop).δ pt).hom = Equiv.refl Bool ∧
      ((symId symmetricDeloop).u pt pt).hom = Equiv.refl Bool :=
  ⟨rfl, rfl, rfl, rfl⟩

open HomomorphismSanity.PrepWitness in
/-- In the double delooping of `ℤ/2` both sides of (HTA1) for the identity data are the
pentagonator, the transposition of `Bool`. -/
theorem deloopTwo_symId_hta1_val :
    (symId symmetricDeloop).toMonoidalHomomorphismData.hta1Left pentagonatorDeloop
        pt pt pt pt = (Equiv.swap false true : Equiv.Perm Bool) ∧
      (symId symmetricDeloop).toMonoidalHomomorphismData.hta1Right pentagonatorDeloop
        pt pt pt pt = (Equiv.swap false true : Equiv.Perm Bool) := by
  constructor
  · change (_ : Equiv.Perm Bool) = _
    decide +kernel
  · change (_ : Equiv.Perm Bool) = _
    decide +kernel

end DeloopTwo

section Thin

variable (P : Type u) [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- In the thin bicategory of an ordered commutative monoid the identity data satisfy the axioms
(HTA1), (HTA2), (BHA1), (BHA2) of a symmetric monoidal homomorphism. -/
theorem thin_symId_axioms :
    (symId (ThinModel.symmetric P)).toMonoidalHomomorphismData.HTA1 (ThinModel.monoidal P)
        (ThinModel.monoidal P) ∧
      (symId (ThinModel.symmetric P)).toMonoidalHomomorphismData.HTA2 (ThinModel.monoidal P)
        (ThinModel.monoidal P) ∧
      (symId (ThinModel.symmetric P)).toBraidedMonoidalHomomorphismData.BHA1 ∧
      (symId (ThinModel.symmetric P)).toBraidedMonoidalHomomorphismData.BHA2 :=
  ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- In the thin bicategory of `P` the identity data and the data of the identity map of `P` are
joined by transformation data, subject to (MBTA1)–(MBTA3), whose components are
equivalences. -/
theorem thin_symId_equivalent_id :
    ∃ θ : BraidedMonoidalTransformationData
        (symId (ThinModel.symmetric P)).toBraidedMonoidalHomomorphismData
        (ThinModel.syllepticData (OrderAddMonoidHom.id P)).toBraidedMonoidalHomomorphismData,
      θ.IsBraidedMonoidalTransformation ∧ θ.toStrongTrans.IsPseudonaturalEquivalence :=
  ThinModel.exists_transData_isPseudonaturalEquivalence _ _ fun _ => rfl

/-- Doubling `n ↦ n + n` on `ℕ`, a monotone additive map. -/
def double : ℕ →+o ℕ where
  toFun n := n + n
  map_zero' := rfl
  map_add' a b := by omega
  monotone' a b h := by
    change a + a ≤ b + b
    omega

/-- Data that are not the identity: no transformation from the data of doubling on `ℕ` to the
identity data has equivalences as components, since `1 + 1 ≠ 1`. -/
theorem thin_double_not_equivalent_symId
    (θ : BraidedMonoidalTransformationData
      (ThinModel.syllepticData double).toBraidedMonoidalHomomorphismData
      (symId (ThinModel.symmetric ℕ)).toBraidedMonoidalHomomorphismData) :
    ¬ θ.toStrongTrans.IsPseudonaturalEquivalence := fun h => by
  obtain ⟨e, -⟩ := h ⟨1⟩
  have h1 : (1 : ℕ) + 1 = 1 := ThinModel.eq_of_equivalence e
  exact absurd h1 (by decide)

/-- A transformation from the identity data of `thin ℕ` to the data of doubling exists, and
none exists in the other direction: `n ≤ n + n`, and `1 + 1 ≤ 1` fails. -/
theorem thin_symId_double :
    Nonempty (BraidedMonoidalTransformationData
        (symId (ThinModel.symmetric ℕ)).toBraidedMonoidalHomomorphismData
        (ThinModel.syllepticData double).toBraidedMonoidalHomomorphismData) ∧
      IsEmpty (BraidedMonoidalTransformationData
        (ThinModel.syllepticData double).toBraidedMonoidalHomomorphismData
        (symId (ThinModel.symmetric ℕ)).toBraidedMonoidalHomomorphismData) :=
  ⟨⟨ThinModel.transDataOfLE _ _ fun a => Nat.le_add_right a.as a.as⟩,
    ⟨fun θ => absurd (ThinModel.le_of_hom (θ.app ⟨1⟩) : (1 : ℕ) + 1 ≤ 1) (by decide)⟩⟩

end Thin

section Chaotic

/-- In the chaotic bicategory of a monoid `N` the tensor product `t` of 1-cells is any function,
so the 1-cell `𝟙 ⊗ 𝟙 = t 1 1` need not be the identity 1-cell `1`. For the identity data the
components of `χ` and of its inverse `χ•` are the identity 1-cell all the same, not `𝟙 ⊗ 𝟙`. -/
theorem chaotic_symId_χ_app {N : Type} [Monoid N] (t : N → N → N) (a b : N)
    (X Y : MonoidalSingleObj (ChaoticMonoid N)) :
    ChaoticSymmetric.elt ((symId (ChaoticSymmetric.sm t a b)).χ.hom.app (X, Y)) = 1 ∧
      ChaoticSymmetric.elt ((symId (ChaoticSymmetric.sm t a b)).χ.inv.app (X, Y)) = 1 :=
  ⟨rfl, rfl⟩

/-- For `t = fun _ _ => 0` on `ℕ` under multiplication the tensor product `𝟙 ⊗ 𝟙` of identity
1-cells is the 1-cell `0`, not the identity 1-cell `1`: there the component of `χ•` for the
identity data is not `𝟙 ⊗ 𝟙`. -/
theorem chaotic_symId_χ_inv_app_ne (X Y : MonoidalSingleObj (ChaoticMonoid ℕ)) :
    (symId (ChaoticSymmetric.sm (fun _ _ => (0 : ℕ)) 1 1)).χ.inv.app (X, Y) ≠
      (ChaoticSymmetric.assoc (fun _ _ => (0 : ℕ)) 1).tensorHom (𝟙 X) (𝟙 Y) := fun h => by
  have h1 : (1 : ℕ) = 0 := congrArg ChaoticSymmetric.elt h
  exact absurd h1 (by decide)

end Chaotic

section General

/-- On every symmetric monoidal bicategory `M`, with no strictness and no commutativity of
2-cells assumed, the identity data satisfy the four axioms (HTA1), (HTA2), (BHA1), (BHA2) of a
symmetric monoidal homomorphism: the pasted unit constraints on the two sides of each axiom
agree by the coherence of the unit cells of `M`, not by a property of a model. -/
theorem symId_axioms (M : SymMonBicat.{w₁, v₁, u₁}) :
    (symId M.symmetric).toMonoidalHomomorphismData.HTA1 M.monoidal M.monoidal ∧
      (symId M.symmetric).toMonoidalHomomorphismData.HTA2 M.monoidal M.monoidal ∧
      (symId M.symmetric).toBraidedMonoidalHomomorphismData.BHA1 ∧
      (symId M.symmetric).toBraidedMonoidalHomomorphismData.BHA2 :=
  ⟨monoidalId_hta1 M.monoidal, monoidalId_hta2 M.monoidal, braidedId_bha1,
    braidedId_bha2 M.symmetric⟩

end General

end SymBicatId.Sanity
