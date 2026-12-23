import Canon.DerivedGeometry.DG.Quotient

/-!
# Maps out of quotients of commutative dg algebras

The quotient of a commutative dg algebra by a dg ideal receives the algebra surjectively in each
degree, and a map that kills the ideal factors through it.

## Main definitions

* `DerivedGeometry.DGQuotient.commQuotient`: the quotient, in commutative dg algebras.
* `DerivedGeometry.DGQuotient.commQuotientMap`: the map to it.
* `DerivedGeometry.DGQuotient.desc`: the factorisation.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.DGQuotient

variable {k : Type v} [CommRing k] {A B : CommDGAlgCat.{u} k} {I : TwoSidedIdeal A.obj.carrier}

/-- The quotient of a commutative dg algebra by a dg ideal. -/
noncomputable def commQuotient (h : IsDGIdeal A.obj I) : CommDGAlgCat.{u} k :=
  ⟨quotient h, isGradedCommutative_quotient h A.property⟩

/-- The map to the quotient. -/
noncomputable def commQuotientMap (h : IsDGIdeal A.obj I) : A ⟶ commQuotient h :=
  ObjectProperty.homMk (quotientMap h)

variable {h : IsDGIdeal A.obj I}

/-- The kernel of the map to the quotient is the ideal. -/
theorem commQuotientMap_eq_zero_iff {x : A.obj.carrier} :
    (commQuotientMap h).hom.toAlgHom x = 0 ↔ x ∈ I :=
  mk_eq_zero

/-- The map to the quotient is surjective in each degree. -/
theorem exists_commQuotientMap_eq {n : ℤ} {q : (commQuotient h).obj.carrier}
    (hq : q ∈ (commQuotient h).obj.deg n) :
    ∃ x ∈ A.obj.deg n, (commQuotientMap h).hom.toAlgHom x = q := by
  obtain ⟨x, hx, rfl⟩ := hq
  exact ⟨x, hx, rfl⟩

/-- The map to the quotient is surjective. -/
theorem commQuotientMap_surjective : Function.Surjective (commQuotientMap h).hom.toAlgHom :=
  mk_surjective

/-- A map that kills the ideal, as a map of the underlying algebra of the quotient. -/
noncomputable def descAlgHom (f : A ⟶ B) (hf : ∀ x ∈ I, f.hom.toAlgHom x = 0) :
    I.ringCon.Quotient →ₐ[k] B.obj.carrier :=
  AlgHom.ofLinearMap
    { toFun := fun q => Quotient.liftOn' q f.hom.toAlgHom fun x y hxy => sub_eq_zero.1
        ((map_sub f.hom.toAlgHom x y).symm.trans (hf _ ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)))
      map_add' := fun p q => Quotient.inductionOn₂' p q fun x y => map_add f.hom.toAlgHom x y
      map_smul' := fun c p => Quotient.inductionOn' p fun x => map_smul f.hom.toAlgHom c x }
    (map_one f.hom.toAlgHom)
    fun p q => Quotient.inductionOn₂' p q fun x y => map_mul f.hom.toAlgHom x y

variable (h) in
/-- A map that kills the ideal factors through the quotient. -/
noncomputable def desc (f : A ⟶ B) (hf : ∀ x ∈ I, f.hom.toAlgHom x = 0) : commQuotient h ⟶ B :=
  ObjectProperty.homMk
    { toAlgHom := descAlgHom f hf
      map_mem := fun hx => by
        obtain ⟨x, hx, rfl⟩ := hx
        exact f.hom.map_mem hx
      map_d := fun q => Quotient.inductionOn' q fun x => f.hom.map_d x }

/-- The factorisation gives back the map. -/
@[reassoc (attr := simp)]
theorem commQuotientMap_desc (f : A ⟶ B) (hf : ∀ x ∈ I, f.hom.toAlgHom x = 0) :
    commQuotientMap h ≫ desc h f hf = f :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl))

/-- The factorisation on a class. -/
theorem desc_commQuotientMap (f : A ⟶ B) (hf : ∀ x ∈ I, f.hom.toAlgHom x = 0)
    (x : A.obj.carrier) :
    (desc h f hf).hom.toAlgHom ((commQuotientMap h).hom.toAlgHom x) = f.hom.toAlgHom x :=
  rfl

end DerivedGeometry.DGQuotient
