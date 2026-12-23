/-
Algebras over the oriented discs, read in a category equivalent to the value at the plane.
-/
import Canon.FactorizationHomology.Coefficient
import Canon.Lemmas.InfinityCat.OperadicNerveUnion
import Canon.Lemmas.PrOperad.Morphisms
import Canon.Lemmas.PrOperad.Reading.Products

/-!
# Algebras over the oriented discs in a category

* `isOperadic_of_isDiskAlgebra`: an algebra over the oriented discs is operadic data.
* `DiskFrame D A`: a category `A` equivalent to the value of the data at the plane, with a functor
  of two variables and an object that correspond to the values at the multiplication and at the
  unit; `exists_diskFrame`.
* `DiskFrame.mul`, `DiskFrame.one`: the products and the unit of readings.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.DiskRecognition

open PrTensor PrTensor.PrOp.Fam Bridge CellMap Disk2Op

universe w

variable {k : Type w} [CommRing k]

/-- The families of oriented surfaces whose members are unions of discs. -/
abbrev IsDiskFamily (X : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)) : Prop :=
  ∀ i, Surface.IsDiskUnion false (X.2 i)

theorem isDiskFamily_planes (n : ℕ) : IsDiskFamily.{w} (planes n) :=
  fun _ => isDiskUnion_plane

/-- An algebra over the oriented discs gives operadic data. -/
theorem isOperadic_of_isDiskAlgebra
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (h : IsDiskAlgebra false false (PrOp.proj k) 𝔸)
    {D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2})} (hD : D.toHom = 𝔸) :
    IsOperadic D where
  proj := (congrArg (· ≫ PrOp.proj k) hD).trans h.2.1
  inert {X} hX j hj := by
    have e := D.toHom_app_edge (partEdge (P := fullPart IsDiskFamily.{w}) (X := ⟨X, hX⟩)
      (Y := ⟨_, hj⟩) (OperadicNerve.Fam.memberHom X j))
    refine Eq.mp (congrArg (IsCoCartesianEdge (PrOp.proj k)) e) ?_
    rw [hD]
    exact h.2.2 _ (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _
      (CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (OperadicNerve.Fam.indexFunctor _ _)
        (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) (OperadicNerve.proj _ _)
        (fun _ _ => rfl) _ (OperadicNerve.Fam.isStrictlyCoCartesian_memberHom _ _)))

/-- The frame of the empty family of planes. -/
abbrev emptyFrame {D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2})}
    (h : IsOperadic D) : Frame D :=
  h.frame ⟨planes 0, isDiskFamily_planes 0⟩ (B := ![]) fun j => j.elim0

/-- A category `A` equivalent to the value of operadic data at the plane, with a functor of two
variables and an object that correspond to the values at the multiplication and the unit. -/
structure DiskFrame (D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2}))
    (A : CategoryTheory.Pr.{w, w, w+1} k) where
  isOperadic : IsOperadic D
  /-- The equivalence. -/
  plane : MemberFrame D (Surface.plane.{w + 1} false) A
  /-- The functor of two variables. -/
  product : isOperadic.Product plane (isDiskFamily_planes 2) mulMap.toHom
  /-- The object. -/
  unit : A.carrier
  /-- The correspondence of the object. -/
  unitIso : (emptyFrame isOperadic).lift ≫ Hom.ofObj unit ⟶
    readHom D (X := ⟨planes 0, isDiskFamily_planes 0⟩) (Y := ⟨_, plane.mem⟩) unitMap.toHom ≫
      plane.lift

/-- Every algebra over the oriented discs can be read in a category. -/
theorem exists_diskFrame {D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2})}
    (h : IsOperadic D) : ∃ A, Nonempty (DiskFrame D A) := by
  obtain ⟨A, ⟨a⟩⟩ := h.exists_memberFrame (isDiskFamily_planes 1)
  obtain ⟨μ⟩ := h.nonempty_product a (isDiskFamily_planes 2) mulMap.toHom fun _ => rfl
  obtain ⟨⟨f, u, i⟩, hη⟩ := Frame.exists_hom_eq (emptyFrame h) a.frame unitMap.toHom
  subst hη
  exact ⟨A, ⟨⟨h, a, μ, Hom.toObj u,
    eqToHom (congrArg ((emptyFrame h).lift ≫ ·) (Hom.ofObj_toObj u)) ≫ i⟩⟩⟩

end FactorizationHomology.DiskRecognition

end
