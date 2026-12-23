import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.FieldTheory.RatFunc.Degree

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace CategoryTheory.GrpObj.KernelTypes

/-- The group `ℤ` (written multiplicatively) as a group object of `Type`.
See more: brinon-conrad-cmi, Definition 7.1.1, pdf p. 85.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
noncomputable abbrev intGrp : Grp (Type) :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Multiplicative ℤ))

/-- The group `ℤ/2` (written multiplicatively) as a group object of `Type`.
See more: brinon-conrad-cmi, Definition 7.1.1, pdf p. 85.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
noncomputable abbrev zmodTwoGrp : Grp (Type) :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Multiplicative (ZMod 2)))

/-- The reduction `ℤ → ℤ/2`, a homomorphism of group objects of `Type`.
See more: brinon-conrad-cmi, Definition 7.1.1, pdf p. 85.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
noncomputable abbrev reduction : intGrp ⟶ zmodTwoGrp :=
  GrpTypeEquivalenceGrp.inverse.map
    (GrpCat.ofHom (Int.castAddHom (ZMod 2)).toMultiplicative)

end CategoryTheory.GrpObj.KernelTypes

namespace AlgebraicGeometry.KernelTypes

open Scheme

/-- The `S`-scheme `Spec κ(s)(t)`, the rational function field over the residue field at `s`,
over `S` by `Spec κ(s)(t) ⟶ Spec κ(s) ⟶ S`.
See more: brinon-conrad-cmi, Definition 7.1.1, pdf p. 85.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
noncomputable abbrev ratFuncOver (S : Scheme.{u}) (s : S) : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
    (RatFunc (S.residueField s)))) ≫ S.fromSpecResidueField s)

/-- The `S`-scheme `Spec κ(s)[t]`, over `S` by `Spec κ(s)[t] ⟶ Spec κ(s) ⟶ S`.
See more: brinon-conrad-cmi, Definition 7.1.1, pdf p. 85.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
noncomputable abbrev polyOver (S : Scheme.{u}) (s : S) : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
    (Polynomial (S.residueField s)))) ≫ S.fromSpecResidueField s)

/-- The `S`-morphism `Spec κ(s)(t) ⟶ Spec κ(s)[t]` of the `κ(s)`-algebra map `t ↦ c`.
See more: brinon-conrad-cmi, Definition 7.1.1, pdf p. 85.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
noncomputable def evalOver (S : Scheme.{u}) (s : S) (c : RatFunc (S.residueField s)) :
    ratFuncOver S s ⟶ polyOver S s :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.aeval c).toRingHom)) (by
    change _ ≫ Spec.map _ ≫ _ = Spec.map _ ≫ _
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact (Polynomial.aeval c).commutes x)

/-- The two `S`-morphisms `t ↦ 0` and `t ↦ 1` from `Spec κ(s)(t)` to `Spec κ(s)[t]` differ: the
`S`-scheme `Spec κ(s)(t)` is not initial in `Over S`.
See more: brinon-conrad-cmi, Definition 7.1.1, pdf p. 85.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
theorem evalOver_zero_ne_one (S : Scheme.{u}) (s : S) :
    evalOver S s 0 ≠ evalOver S s 1 := fun h => by
  have h1 := Spec.map_injective (congrArg CommaMorphism.left h)
  have h2 := congrArg (fun g => g.hom Polynomial.X) h1
  simp at h2

/-- The `S`-scheme `Spec κ(s)(t)` has no section over `S`: a section would make the inclusion
`κ(s) → κ(s)(t)` surjective on global sections.
See more: brinon-conrad-cmi, Definition 7.1.1, pdf p. 85.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
theorem isEmpty_section_ratFuncOver (S : Scheme.{u}) (s : S) :
    IsEmpty (Over.mk (𝟙 S) ⟶ ratFuncOver S s) := by
  refine ⟨fun σ => ?_⟩
  set κ := S.residueField s
  let K : CommRingCat.{u} := CommRingCat.of (RatFunc κ)
  let i : κ ⟶ K := CommRingCat.ofHom (algebraMap κ (RatFunc κ))
  have w : σ.left ≫ Spec.map i ≫ S.fromSpecResidueField s = 𝟙 S := Over.w σ
  have hw := congrArg Scheme.Hom.appTop w
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hw
  have hcba : ∀ y, σ.left.appTop.hom ((Spec.map i).appTop.hom
      ((S.fromSpecResidueField s).appTop.hom y)) = y := fun y => by
    have := congrArg (fun φ => φ.hom y) hw
    simpa using this
  let a := σ.left.appTop.hom
  let b := (Spec.map i).appTop.hom
  let c := (S.fromSpecResidueField s).appTop.hom
  let ψ := (Scheme.ΓSpecIso K).commRingCatIsoToRingEquiv
  let e' : RatFunc κ →+* RatFunc κ :=
    ψ.toRingHom.comp (b.comp (c.comp (a.comp ψ.symm.toRingHom)))
  have he : ∀ x y, b (c (a x)) = b (c (a y)) → x = y := fun x y hxy => by
    have h' : e' (ψ x) = e' (ψ y) := by
      simp only [e', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.symm_apply_apply]
      rw [hxy]
    exact ψ.injective (e'.injective h')
  have hb : ∀ x, b (c (a x)) = x := fun x =>
    he _ _ (by simp only [a, b, c]; rw [hcba])
  have hi : Function.Surjective i.hom := fun z => by
    refine ⟨(Scheme.ΓSpecIso κ).hom (c (a ((Scheme.ΓSpecIso K).inv z))), ?_⟩
    have hn := congrArg (fun φ => φ.hom (c (a ((Scheme.ΓSpecIso K).inv z))))
      (Scheme.ΓSpecIso_naturality i)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hn
    rw [← hn, hb]
    simp
  obtain ⟨t, ht⟩ := hi RatFunc.X
  have hd := congrArg RatFunc.intDegree ht
  change RatFunc.intDegree (algebraMap κ (RatFunc κ) t) = _ at hd
  rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_C, RatFunc.intDegree_X] at hd
  exact absurd hd (by decide)

/-- The category `Type u` is not equivalent to `Over S` for any scheme `S : Scheme.{u}`: the ambient
category of
`GrpObj.ker` at the instance of this file is no category of `S`-schemes. Over an empty `S` all
morphisms with the same ends agree; over a nonempty `S` the `S`-scheme `Spec κ(s)(t)` has no
section and is not initial, while a type with no point is empty.
See more: brinon-conrad-cmi, Definition 7.1.1, pdf p. 85.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
theorem not_nonempty_equivalence_over (S : Scheme.{u}) : ¬ Nonempty (Type u ≌ Over S) := by
  rintro ⟨e⟩
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
  · have thin : ∀ {A B : Over S} (f g : A ⟶ B), f = g := fun {A} _ f g => by
      have : IsEmpty A.left := ⟨fun x => hS.false (A.hom x)⟩
      exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
    have h := e.functor.map_injective
      (thin (e.functor.map (𝟙 (ULift.{u} Bool)))
        (e.functor.map (TypeCat.ofHom fun b : ULift.{u} Bool => ULift.up (!b.down))))
    have h' : (𝟙 (ULift.{u} Bool) : ULift.{u} Bool ⟶ ULift.{u} Bool) (ULift.up true) =
        (TypeCat.ofHom fun b : ULift.{u} Bool => ULift.up (!b.down)) (ULift.up true) := by
      rw [h]
    simp at h'
  · by_cases hX : Nonempty (e.inverse.obj (ratFuncOver S s))
    · obtain ⟨x⟩ := hX
      exact (isEmpty_section_ratFuncOver S s).false
        (e.counitIso.inv.app (Over.mk (𝟙 S)) ≫
          e.functor.map (TypeCat.ofHom fun _ : e.inverse.obj (Over.mk (𝟙 S)) => x) ≫
            e.counitIso.hom.app (ratFuncOver S s))
    · refine evalOver_zero_ne_one S s (e.inverse.map_injective ?_)
      exact ConcreteCategory.hom_ext _ _ fun x => (hX ⟨x⟩).elim

/-- The source's standing assumption fails at the instance of this file: `Type` (where the kernel
of `ℤ → ℤ/2` was evaluated) is not the category `Over S` of `S`-schemes for any scheme `S :
Scheme.{0}`.
See more: brinon-conrad-cmi, Definition 7.1.1, pdf p. 85.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
theorem type_not_over_scheme : ∀ S : Scheme.{0}, ¬ Nonempty (Type ≌ Over S) :=
  not_nonempty_equivalence_over

end AlgebraicGeometry.KernelTypes
