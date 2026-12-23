import Canon.BraidedDualizability.BrFus.Proofs.Closure.Existence
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Assembly
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.FiniteEquivalence
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Inverse
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Sides
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Membership

/-!
# Endomorphisms fixing point and copoint are invertible

Let a central algebra `C` from an object `X` of a presented `BrFus` to itself label a morphism `c`
that fixes the labelled point and copoint, and let `d` be the label of the inverse opposite of `C`.
Composed with the point, `c ≫ d` is `d`, so the composite of `C` with its opposite has only scalar
central endomorphisms of the unit and `c ≫ d = 𝟙`. Then `d` fixes the point, and the same
argument gives `d` an inverse on the right. So every object has a dual.

## Main results

* `BraidedDualizability.Objects.isIso_of_fixing`
* `BraidedDualizability.Objects.exists_exactPairing`, `admitsAdjoints_one`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.Objects

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) (hS : S.IsBrFus)

/-- Bijectivity on morphisms passes between isomorphic functors. -/
theorem bijective_map_of_iso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (i : F ≅ G)
    {a a' : C} (h : Function.Bijective fun f : a ⟶ a' => G.map f) :
    Function.Bijective fun f : a ⟶ a' => F.map f := by
  refine ⟨fun f g e => h.1 ?_, fun g => ?_⟩
  · rw [← cancel_epi (i.hom.app a)]
    simp only [← NatTrans.naturality]
    exact congrArg (· ≫ i.hom.app a') e
  · obtain ⟨f, hf⟩ := h.2 (i.inv.app a ≫ g ≫ i.hom.app a')
    refine ⟨f, ?_⟩
    change F.map f = g
    rw [← cancel_mono (i.hom.app a'), i.hom.naturality f]
    exact (congrArg (i.hom.app a ≫ ·) hf).trans (Iso.hom_inv_id_app_assoc i a _)

include hS

attribute [local instance] brBraided

variable {X Y : S.Obj}

/-- An algebra of the other part of the library, as a 1-morphism, labels a morphism. -/
noncomputable abbrev backLabel (Z : Canon.CentralAlgebra (br X.1) (br Y.1))
    (hZ : Z.IsMultifusion) : objLabel P X ⟶ objLabel P Y :=
  arrLabel P ⟨algBack Z, one_algBack hS hZ⟩

/-- Algebras with one label are finitely equivalent. -/
theorem areFiniteEquivalent_of_algBack {Z W : Canon.CentralAlgebra (br X.1) (br Y.1)}
    (hZ : S.one (algBack Z)) (hW : S.one (algBack W))
    (h : arrLabel P (⟨algBack Z, hZ⟩ : S.One X Y) = arrLabel P ⟨algBack W, hW⟩) :
    AreFiniteEquivalent Z W :=
  (((arrLabel_eq_iff hS P).1 h).of_iso_left (algBackIso Z)).of_iso_right (algBackIso W)

/-- A 1-morphism and its translation there and back label one morphism. -/
theorem backLabel_alg (C : S.One X Y) :
    backLabel P hS (alg C.1) (isMultifusion_alg hS C) = arrLabel P C :=
  (arrLabel_eq_iff hS P).2 (((arrLabel_eq_iff hS P (C := C) (D := C)).1 rfl).of_iso_left
    (algBackIso (alg C.1)).symm)

/-- A label followed by a label of an algebra and fixing the point gives an equivalence of the
restrictions to the vector spaces. -/
theorem areFiniteEquivalent_restrictSource (C D : S.One X Y)
    (h : pointLabel P hS X ≫ arrLabel P C = pointLabel P hS X ≫ arrLabel P D) :
    AreFiniteEquivalent
      (restrictSource (alg C.1) (scalars X.1) (isCocontinuousLinear_scalars X.1))
      (restrictSource (alg D.1) (scalars X.1) (isCocontinuousLinear_scalars X.1)) := by
  obtain ⟨⟨T, hT⟩, rfl, hC⟩ := exists_composite_point P hS C
  obtain ⟨⟨U, hU⟩, rfl, hD⟩ := exists_composite_point P hS D
  exact areFiniteEquivalent_of_algBack P hS hT hU (hC.symm.trans (h.trans hD))

/-- An algebra whose label fixes the point restricts to the point. -/
theorem areFiniteEquivalent_point (C : S.One X X)
    (h : pointLabel P hS X ≫ arrLabel P C = pointLabel P hS X) :
    AreFiniteEquivalent (restrictSource (alg C.1) (scalars X.1) (isCocontinuousLinear_scalars X.1))
      (point X.1) := by
  obtain ⟨⟨T, hT⟩, rfl, hC⟩ := exists_composite_point P hS C
  exact areFiniteEquivalent_of_algBack P hS hT (one_point hS X) (hC.symm.trans h)

/-- An algebra whose label fixes the copoint restricts to the copoint. -/
theorem areFiniteEquivalent_copoint (C : S.One X X)
    (h : arrLabel P C ≫ copointLabel P hS X = copointLabel P hS X) :
    AreFiniteEquivalent (restrictTarget (alg C.1) (scalars X.1) (isCocontinuousLinear_scalars X.1))
      (copoint X.1) := by
  obtain ⟨⟨T, hT⟩, rfl, hC⟩ := exists_composite_copoint P hS C
  exact areFiniteEquivalent_of_algBack P hS hT (one_copoint hS X) (hC.symm.trans h)

/-- The label of an algebra and that of its inverse opposite compose to the identity when the
first central functor is fully faithful onto the centraliser of the second and the first label
fixes the point. -/
theorem backLabel_comp_mopInv (Z : Canon.CentralAlgebra (br X.1) (br X.1)) (hZ : Z.IsMultifusion)
    (hff : ∀ a a', Function.Bijective fun f : a ⟶ a' => Z.central.left.map f)
    (hcent : ∀ W : Canon.DrinfeldCenter Z.carrier, IsFinitelyPresentable.{u} W.1 →
      (∀ b : (br X.1).carrier, ((Z.central.right.obj b).2.β W.1).hom ≫
        (W.2.β (Z.central.right.obj b).1).hom = 𝟙 _) →
      ∃ a, Nonempty (Retract W (Z.central.left.obj a)))
    (hp : pointLabel P hS X ≫ backLabel P hS Z hZ = pointLabel P hS X) :
    backLabel P hS Z hZ ≫ backLabel P hS Z.mopInv hZ.mopInv = 𝟙 _ := by
  have := hS.1
  let C : S.One X X := ⟨algBack Z, one_algBack hS hZ⟩
  let D : S.One X X := ⟨algBack Z.mopInv, one_algBack hS hZ.mopInv⟩
  obtain ⟨E, hE, ⟨c⟩⟩ := Closure.exists_one_composite S C.1 D.1 C.2 D.2
  have hX : (br X.1).IsBraidedFusion := (Closure.isObj_iff X.1).1 ((hS.2.1 X.1).1 X.2)
  let γ := CentralStructureIso.compositionSnd (algBackIso Z.mopInv)
    (CentralStructureIso.compositionFst (algBackIso Z) (algComposition c))
  have hl : arrLabel P C ≫ arrLabel P D = arrLabel P ⟨E, hE⟩ := arrLabel_composite P c
  have hQ := areFiniteEquivalent_restrictSource P hS ⟨E, hE⟩ D (by
    rw [← hl]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ arrLabel P D) hp))
  have hD : Function.Bijective fun f : 𝟙_ (br X.1).carrier ⟶ 𝟙_ (br X.1).carrier =>
      (alg D.1).central.right.map f :=
    bijective_map_of_iso (algBackIso Z.mopInv).rightIso
      ((Canon.DrinfeldCenter.bijective_mopFunctor_map _ _).comp (hff _ _))
  have hid := areFiniteEquivalent_id_of_centraliser γ hX hX hZ (fun a a' _ _ => hff a a') hcent
    (fun e he => exists_smul_eq_unit_of_areEquivalent (Q := restrictSource (alg E) (scalars X.1)
      (isCocontinuousLinear_scalars X.1)) hQ.areEquivalent hX hD e he)
  refine hl.trans (((arrLabel_eq_iff hS P).2 ?_).trans (arrLabel_regular P X))
  exact AreFiniteEquivalent.of_iso_right (C := alg E) (regularIso X.1) hid

/-- An endomorphism of a labelled object that fixes its point and copoint is invertible. -/
theorem isIso_of_fixing (X : S.Obj) (W : objLabel P X ⟶ objLabel P X)
    (hp : pointLabel P hS X ≫ W = pointLabel P hS X)
    (hq : W ≫ copointLabel P hS X = copointLabel P hS X) : IsIso W := by
  obtain ⟨C, rfl⟩ := arrLabel_surjective P W
  have hX : (br X.1).IsBraidedFusion := (Closure.isObj_iff X.1).1 ((hS.2.1 X.1).1 X.2)
  have ep := (areFiniteEquivalent_point P hS C hp).areEquivalent
  have eq := (areFiniteEquivalent_copoint P hS C hq).areEquivalent
  let Z := alg C.1
  have hZ : Z.IsMultifusion := isMultifusion_alg hS C
  let d := backLabel P hS Z.mopInv hZ.mopInv
  have h₁ : arrLabel P C ≫ d = 𝟙 _ := by
    rw [← backLabel_alg P hS C]
    exact backLabel_comp_mopInv P hS Z hZ (fun a a' => bijective_left eq a a')
      (fun W hc hW => exists_retract_left ep eq hX hZ W hc hW)
      (by rw [backLabel_alg]; exact hp)
  have hd : pointLabel P hS X ≫ d = pointLabel P hS X := by
    conv_lhs => rw [← hp]
    rw [Category.assoc, h₁, Category.comp_id]
  have h₂ := backLabel_comp_mopInv P hS Z.mopInv hZ.mopInv
    (fun a a' => (Canon.DrinfeldCenter.bijective_mopFunctor_map _ _).comp
      (bijective_right ep a a'))
    (fun W hc hW => exists_retract_mopInv_left ep eq hX hZ W hc hW) hd
  have h₃ : arrLabel P C = backLabel P hS Z.mopInv.mopInv hZ.mopInv.mopInv := by
    rw [← Category.comp_id (arrLabel P C), ← h₂, ← Category.assoc, h₁, Category.id_comp]
  exact ⟨d, h₁, (congrArg (d ≫ ·) h₃).trans h₂⟩

/-- Every object of the category on points has a dual. -/
theorem exists_exactPairing :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∀ x : gammaLevel (hoPointsDiagram P.monoidal.1) 1, ∃ y, Nonempty (ExactPairing x y) :=
  exists_exactPairing_of_fixing P hS (isIso_of_fixing P hS)

include P in
/-- The delooping of a presented `BrFus` admits adjoints for 1-morphisms. -/
theorem admitsAdjoints_one : AdmitsAdjoints 1 (deloopingSpace A) :=
  admitsAdjoints_one_of_fixing P hS (isIso_of_fixing P hS)

end BraidedDualizability.Objects
