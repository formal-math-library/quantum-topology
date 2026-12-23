import Canon.AlgebraicGeometry.EtaleCohomology.ConstantSheaf
import Canon.AlgebraicGeometry.EtaleCohomology.Cycle
import Canon.GroupTheory.SpecificGroups.Cyclic.Elementary
import Canon.Topology.Sheaves.Classical
import Mathlib.AlgebraicGeometry.Morphisms.Finite

universe u w v₁ u₁

open CategoryTheory Limits Opposite TopologicalSpace

namespace AddCommGroup

variable (p : ℕ) (M : Type*) [AddCommGroup M]

/-- The *prime-to-`p` part* `M(non-p) = lim_→ M_m` of an abelian group: the union, over the
integers `m > 0` prime to `p`, of the `m`-torsion subgroups `M_m`.
See more: Milne, Arithmetic duality theorems, §1 'Higher dimensional schemes', prose, before
Theorem 1.16.
Catalogue: nt-not-m-non-p-the-prime-to-p-part-of-an-abelian-group-or-sheaf. -/
def primeToPart : AddSubgroup M where
  carrier := {x | ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ m • x = 0}
  add_mem' := by
    rintro x y ⟨m, hm, hmp, hx⟩ ⟨n, hn, hnp, hy⟩
    have hx' : (m * n) • x = 0 := by rw [mul_comm, mul_smul, hx, smul_zero]
    have hy' : (m * n) • y = 0 := by rw [mul_smul, hy, smul_zero]
    exact ⟨m * n, Nat.mul_pos hm hn, Nat.coprime_mul_iff_left.2 ⟨hmp, hnp⟩,
      by rw [smul_add, hx', hy', add_zero]⟩
  zero_mem' := ⟨1, one_pos, Nat.coprime_one_left p, smul_zero 1⟩
  neg_mem' := by
    rintro x ⟨m, hm, hmp, hx⟩
    exact ⟨m, hm, hmp, by rw [smul_neg, hx, neg_zero]⟩

end AddCommGroup

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]

/-- The presheaf `U ↦ P(U)(non-p)` of prime-to-`p` parts of a presheaf of abelian groups, with the
restrictions of `P`.
See more: Milne, Arithmetic duality theorems, §1 'Higher dimensional schemes', prose, before
Theorem 1.16.
Catalogue: nt-not-m-non-p-the-prime-to-p-part-of-an-abelian-group-or-sheaf. -/
def primeToPartPresheaf (p : ℕ) (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj U := AddCommGrpCat.of (AddCommGroup.primeToPart p (P.obj U))
  map f := AddCommGrpCat.ofHom <|
    ((P.map f).hom.comp (AddCommGroup.primeToPart p _).subtype).codRestrict _ fun x => by
      obtain ⟨m, hm, hmp, hx⟩ := x.2
      exact ⟨m, hm, hmp, by
        simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply,
          ← map_nsmul, hx, map_zero]⟩
  map_id U := by
    ext x
    simp only [Functor.map_id, AddCommGrpCat.hom_id, AddMonoidHom.id_comp,
      ConcreteCategory.hom_ofHom, AddMonoidHom.codRestrict_apply, AddSubgroup.subtype_apply,
      Subtype.coe_eta, AddMonoidHom.id_apply]
  map_comp f g := by
    ext x
    simp only [Functor.map_comp, AddCommGrpCat.hom_comp, ConcreteCategory.hom_ofHom,
      AddMonoidHom.codRestrict_apply, AddMonoidHom.coe_comp, AddSubgroup.coe_subtype,
      Function.comp_apply]

/-- The inclusion `P(non-p) ⟶ P` of the prime-to-`p` part of a presheaf of abelian groups:
on each `U` the inclusion of the subgroup `P(U)(non-p) ⊆ P(U)`.
See more: Milne, Arithmetic duality theorems, §1 'Higher dimensional schemes', prose, before
Theorem 1.16.
Catalogue: nt-not-m-non-p-the-prime-to-p-part-of-an-abelian-group-or-sheaf. -/
def primeToPartPresheaf.ι (p : ℕ) (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : primeToPartPresheaf p P ⟶ P where
  app U := AddCommGrpCat.ofHom (AddSubgroup.subtype _)

/-- The *prime-to-`p` part* `F(non-p) = lim_→ F_m` of a sheaf of abelian groups, the colimit in
sheaves of its `m`-torsion subsheaves, `m > 0` prime to `p`: the sheafification of
`U ↦ F(U)(non-p)`.
See more: Milne, Arithmetic duality theorems, §1 'Higher dimensional schemes', prose, before
Theorem 1.16.
Catalogue: nt-not-m-non-p-the-prime-to-p-part-of-an-abelian-group-or-sheaf. -/
noncomputable def Sheaf.primeToPart {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] (p : ℕ) (F : Sheaf J AddCommGrpCat.{w}) :
    Sheaf J AddCommGrpCat.{w} :=
  (presheafToSheaf J AddCommGrpCat.{w}).obj (primeToPartPresheaf p F.obj)

/-- The inclusion `F(non-p) ⟶ F` of the prime-to-`p` part of a sheaf of abelian groups: the
morphism adjoint, through the sheafification adjunction, to the presheaf inclusion
`U ↦ (F(U)(non-p) ⊆ F(U))`.
See more: Milne, Arithmetic duality theorems, §1 'Higher dimensional schemes', prose, before
Theorem 1.16.
Catalogue: nt-not-m-non-p-the-prime-to-p-part-of-an-abelian-group-or-sheaf. -/
noncomputable def Sheaf.primeToPart.ι {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] (p : ℕ) (F : Sheaf J AddCommGrpCat.{w}) :
    F.primeToPart p ⟶ F :=
  ((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv _ F).symm
    (primeToPartPresheaf.ι p F.obj)

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- A sheaf `F` on `X_et` (`X` of Krull dimension one) is *constructible* if there is a dense open
`U ⊆ X` and a finite étale covering `U' → U` with `F|U'` the constant sheaf of a finite group, and
the stalks `F_x` at the points `x ∉ U` are finite.
See more: Milne, Arithmetic duality theorems, §0, unnumbered, 'Constructible sheaves' (Chapter II).
Catalogue: nt-def-constructible-sheaf. -/
def IsConstructibleEtaleCurve (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) : Prop :=
  ∃ U : X.Opens, Dense (U : Set X) ∧
    (∃ (U' : Scheme.{u}) (π : U' ⟶ U.toScheme) (_ : IsFinite π) (_ : Etale π) (_ : Surjective π)
      (M : AddCommGrpCat.{u}) (_ : Finite M),
      Nonempty ((π ≫ U.ι).etaleCompose.op ⋙ F.obj ≅
        ((constantSheaf (smallEtaleTopology U') AddCommGrpCat.{u}).obj M).obj)) ∧
    ∀ x : X.GeometricPoint, x.hom default ∉ U →
      Finite (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj F)

/-- A sheaf `F` on `X_et` (`X` of Krull dimension one) is *`ℤ`-constructible* if there is a dense
open `U ⊆ X` and a finite étale covering `U' → U` with `F|U'` the constant sheaf of a finitely
generated abelian group, and the stalks `F_x` at the points `x ∉ U` are finitely generated.
See more: Milne, Arithmetic duality theorems, §0, unnumbered, 'Constructible sheaves' (Chapter II).
Catalogue: nt-def-z-constructible-sheaf. -/
def IsZConstructibleEtaleCurve (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) : Prop :=
  ∃ U : X.Opens, Dense (U : Set X) ∧
    (∃ (U' : Scheme.{u}) (π : U' ⟶ U.toScheme) (_ : IsFinite π) (_ : Etale π) (_ : Surjective π)
      (M : AddCommGrpCat.{u}) (_ : AddGroup.FG M),
      Nonempty ((π ≫ U.ι).etaleCompose.op ⋙ F.obj ≅
        ((constantSheaf (smallEtaleTopology U') AddCommGrpCat.{u}).obj M).obj)) ∧
    ∀ x : X.GeometricPoint, x.hom default ∉ U →
      AddGroup.FG (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj F)

/-- A sheaf `F` on `X_et` is *countable* if `F(V)` is countable for every (quasi-compact) `V`
étale over `X`.
See more: Milne, Arithmetic duality theorems, §4, p. 189, prose ('Nonconstructible sheaves').
Catalogue: nt-def-countable-sheaf. -/
def IsCountableEtale (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) : Prop :=
  ∀ V : X.Etale, CompactSpace V.left → Countable (F.obj.obj (op V))

/-- The *support* of a section `s ∈ Γ(V, F)`, `V` étale over `X`: the points `v` of `V` with
`s_v ≠ 0`, i.e. such that `s` is nonzero on every étale `W → V` whose image contains `v`.
See more: Milne, Arithmetic duality theorems, §4, p. 189, prose.
Catalogue: nt-def-section-with-finite-support. -/
def etaleSupport (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {V : X.Etale}
    (s : F.obj.obj (op V)) : Set V.left :=
  {v | ∀ ⦃W : X.Etale⦄ (g : W ⟶ V), v ∈ Set.range g.left → F.obj.map g.op s ≠ 0}

/-- A section `s ∈ Γ(V, F)` has finite support if `s_v = 0` for all but finitely many points
`v` of `V`, i.e. if `etaleSupport F s` is finite.
See more: Milne, Arithmetic duality theorems, §4, p. 189, prose.
Catalogue: nt-def-section-with-finite-support. -/
def HasFiniteSupport (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {V : X.Etale}
    (s : F.obj.obj (op V)) : Prop :=
  (etaleSupport F s).Finite

end AlgebraicGeometry.Scheme
