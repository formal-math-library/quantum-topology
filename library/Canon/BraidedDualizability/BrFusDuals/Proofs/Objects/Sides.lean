import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Centraliser
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Indecomposable
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Monodromy
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Restriction
import Canon.Other.Proofs.Category.Center.QuantumDouble
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Equivalence
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity

/-!
# The two sides of an algebra that fixes point and copoint

Let `C` be a multifusion central algebra from a braided fusion category `X` to itself which,
restricted along one functor on each side, is equivalent to the restricted identity of `X`. Then
both central functors of `C` are fully faithful on compact objects, each reaches the centraliser
of the other up to direct summands, as the comparison of the composites of `C` with its opposites
and the identity asks.

* `BraidedDualizability.Objects.bijective_left`, `bijective_right`: full faithfulness.
* `BraidedDualizability.Objects.exists_retract_left`, `exists_retract_mopInv_left`: centralisers.
* `BraidedDualizability.Objects.exists_smul_eq_unit_of_areEquivalent`: central scalars.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.Objects

open Canon

universe u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular Cardinal.fact_isRegular_aleph0

variable {k : Type u} [Field k] {A B : BraidedTensorCat.{u, u, u + 1} k}

/-- An equivalence of central algebras carries full faithfulness of the first central functor
back along its bimodule. -/
theorem bijective_left_map_of_areEquivalent {C D : CentralAlgebra A B} (h : C.AreEquivalent D)
    {a a' : A.carrier} (hD : Function.Bijective fun f : a ⟶ a' => D.central.left.map f) :
    Function.Bijective fun f : a ⟶ a' => C.central.left.map f := by
  obtain ⟨e⟩ := h
  obtain ⟨T₁, hT₁, -, -⟩ := e.hom_inv
  obtain ⟨T₂, hT₂, -, -⟩ := e.inv_hom
  exact bijective_map_of_centred e.hom.centeredLeft hT₁ hT₂ hD

/-- An equivalence of central algebras carries full faithfulness of the second central functor
back along its bimodule. -/
theorem bijective_right_map_of_areEquivalent {C D : CentralAlgebra A B} (h : C.AreEquivalent D)
    {b b' : B.carrier} (hD : Function.Bijective fun f : b ⟶ b' => D.central.right.map f) :
    Function.Bijective fun f : b ⟶ b' => C.central.right.map f := by
  obtain ⟨e⟩ := h
  obtain ⟨T₁, hT₁, -, -⟩ := e.hom_inv
  obtain ⟨T₂, hT₂, -, -⟩ := e.inv_hom
  exact bijective_map_of_centred e.hom.centeredRight hT₁ hT₂ hD

/-- If the second central functor of an algebra equivalent to `Q` is bijective on endomorphisms of
the unit and the unit of the second category has only scalar endomorphisms, then so are the
central endomorphisms of the unit of `Q`. -/
theorem exists_smul_eq_unit_of_areEquivalent {Q D : CentralAlgebra A B}
    (h : Q.AreEquivalent D) (hB : B.IsBraidedFusion)
    (hD : Function.Bijective fun f : 𝟙_ B.carrier ⟶ 𝟙_ B.carrier => D.central.right.map f)
    (e : 𝟙_ Q.carrier ⟶ 𝟙_ Q.carrier) (he : ∀ X, leftScalar e X = rightScalar e X) :
    ∃ c : k, c • 𝟙 (𝟙_ Q.carrier) = e := by
  obtain ⟨iB, hfB⟩ := hB
  let R := Q.central.right
  let f : 𝟙_ (DrinfeldCenter Q.carrier) ⟶ 𝟙_ (DrinfeldCenter Q.carrier) :=
    ⟨e, fun U => by
      have h' : e ▷ U ≫ (λ_ U).hom = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ e ≫ (ρ_ U).hom := by
        have h' := he U
        simp only [leftScalar, rightScalar] at h'
        rw [← h', Iso.hom_inv_id_assoc]
      change e ▷ U ≫ ((λ_ U).hom ≫ (ρ_ U).inv) = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ e
      simp [reassoc_of% h']⟩
  let ε := Functor.Monoidal.εIso R
  obtain ⟨g, hg⟩ := (bijective_right_map_of_areEquivalent h hD).2 (ε.inv ≫ f ≫ ε.hom)
  obtain ⟨c, hc⟩ := hfB.end_unit g
  refine ⟨c, ?_⟩
  have := Q.central.right_linear
  have := Q.central.right_additive
  have hR : R.map g = c • 𝟙 _ := DrinfeldCenter.hom_ext (by
    rw [← hc]
    exact ((R ⋙ DrinfeldCenter.forget Q.carrier).map_smul c (𝟙 _)).trans
      (congrArg (c • ·) ((R ⋙ DrinfeldCenter.forget Q.carrier).map_id _)))
  have h₁ : f = c • 𝟙 _ := by
    rw [← cancel_epi ε.inv, ← cancel_mono ε.hom, Category.assoc, ← hg]
    change R.map g = _
    rw [hR]
    simp
  exact (congrArg (fun t => t.f) h₁).symm

section

variable {X : BraidedTensorCat.{u, u, u + 1} k} {C : CentralAlgebra X X}
  {F : A.carrier ⥤ X.carrier} [F.Braided] {hF : IsCocontinuousLinear k F}

/-- The centralised images have trivial double braiding in the reversed order too. -/
theorem monodromy_left_right (a : X.carrier) (b : X.carrier) :
    ((C.central.right.obj b).2.β (C.central.left.obj a).1).hom ≫
      ((C.central.left.obj a).2.β (C.central.right.obj b).1).hom = 𝟙 _ := by
  have h : ((C.central.left.obj a).2.β (C.central.right.obj b).1).hom ≫
      ((C.central.right.obj b).2.β (C.central.left.obj a).1).hom = 𝟙 _ :=
    congrArg (fun t => t.f) (C.central.centralize a b)
  rw [← cancel_epi ((C.central.left.obj a).2.β (C.central.right.obj b).1).hom, reassoc_of% h,
    Category.comp_id]

/-- Restricted on the second side to a copoint, an algebra is fully faithful on the first. -/
theorem bijective_left (h : (restrictTarget C F hF).AreEquivalent
      (restrictTarget (CentralAlgebra.id X) F hF)) (a a' : X.carrier) :
    Function.Bijective fun f : a ⟶ a' => C.central.left.map f :=
  bijective_left_map_of_areEquivalent h
    ⟨(DrinfeldCenter.ofBraided X.carrier).map_injective,
      (DrinfeldCenter.ofBraided X.carrier).map_surjective⟩

/-- Restricted on the first side to a point, an algebra is fully faithful on the second. -/
theorem bijective_right (h : (restrictSource C F hF).AreEquivalent
      (restrictSource (CentralAlgebra.id X) F hF)) (b b' : X.carrier) :
    Function.Bijective fun f : b ⟶ b' => C.central.right.map f :=
  bijective_right_map_of_areEquivalent h
    ⟨fun _ _ e => congrArg (fun t => t.f) e,
      fun g => ⟨g.f, DrinfeldCenter.hom_ext rfl⟩⟩

variable {G : B.carrier ⥤ X.carrier} [G.Braided] {hG : IsCocontinuousLinear k G}
  (hp : (restrictSource C F hF).AreEquivalent (restrictSource (CentralAlgebra.id X) F hF))
  (hq : (restrictTarget C G hG).AreEquivalent (restrictTarget (CentralAlgebra.id X) G hG))
  (hX : X.IsBraidedFusion) (hC : C.IsMultifusion)

include hp hq hX hC

/-- Every compact object of the centre that centralises the second side is a retract of an image
of the first. -/
theorem exists_retract_left (W : DrinfeldCenter C.carrier)
    (hc : IsFinitelyPresentable.{u} W.1)
    (hW : ∀ b : X.carrier, ((C.central.right.obj b).2.β W.1).hom ≫
      (W.2.β (C.central.right.obj b).1).hom = 𝟙 _) :
    ∃ a : X.carrier, Nonempty (Retract W (C.central.left.obj a)) := by
  obtain ⟨e⟩ := hp
  obtain ⟨T₁, hT₁, -, -⟩ := e.hom_inv
  obtain ⟨T₂, hT₂, -, -⟩ := e.inv_hom
  have ⟨iX, hfX⟩ := hX
  exact exists_retract_of_centraliser hT₁ hT₂ e.hom.centeredRight (fun y => ⟨y, ⟨Iso.refl _⟩⟩)
    hX hC ⟨iX, hfX.toIsIndFiniteSemisimple⟩ (fun a a' _ _ => bijective_left hq a a')
    C.central.left_additive monodromy_left_right le_rfl W hc hW

/-- Every compact object of the centre of the opposite that centralises its second side is a
retract of an image of its first. -/
theorem exists_retract_mopInv_left (W : DrinfeldCenter C.mopInv.carrier)
    (hc : IsFinitelyPresentable.{u} W.1)
    (hW : ∀ b : X.carrier, ((C.mopInv.central.right.obj b).2.β W.1).hom ≫
      (W.2.β (C.mopInv.central.right.obj b).1).hom = 𝟙 _) :
    ∃ a : X.carrier, Nonempty (Retract W (C.mopInv.central.left.obj a)) := by
  let W' : DrinfeldCenter C.carrierᴹᵒᵖ := W
  have hc' : IsFinitelyPresentable.{u} W'.1 := hc
  obtain ⟨W₀, hW₀, ⟨i⟩⟩ := DrinfeldCenter.exists_mopFunctor_obj_iso W'
  have : IsFinitelyPresentable.{u} W₀.1 := by
    rw [hW₀]
    exact isCardinalPresentable_of_equivalence W'.1 _ (mopEquiv C.carrier).symm
  obtain ⟨e⟩ := hq
  obtain ⟨T₁, hT₁, -, -⟩ := e.hom_inv
  obtain ⟨T₂, hT₂, -, -⟩ := e.inv_hom
  have ⟨iX, hfX⟩ := hX
  obtain ⟨a, ⟨r⟩⟩ := exists_retract_of_centraliser (L := C.central.right) (R := C.central.left)
    hT₁ hT₂ e.hom.centeredLeft (fun y => ⟨y, ⟨Iso.refl _⟩⟩) hX hC
    ⟨iX, hfX.toIsIndFiniteSemisimple⟩ (fun b b' _ _ => bijective_right hp b b')
    C.central.right_additive (fun a b => congrArg (fun t => t.f) (C.central.centralize b a))
    le_rfl W₀ this fun b => by
      let z : DrinfeldCenter C.carrierᴹᵒᵖ := DrinfeldCenter.mopFunctor.obj (C.central.left.obj b)
      have h'' : (β_ z W').hom ≫ (β_ W' z).hom = 𝟙 _ := DrinfeldCenter.hom_ext (hW b)
      have h' : (β_ W' z).hom ≫ (β_ z W').hom = 𝟙 _ := by
        rw [← cancel_epi (β_ z W').hom, reassoc_of% h'', Category.comp_id]
      exact monodromy_eq_of_mop W₀ (C.central.left.obj b) (monodromy_eq_of_iso i.symm z h')
  exact ⟨a, ⟨(Retract.ofIso i.symm).trans (r.map DrinfeldCenter.mopFunctor)⟩⟩

end

end BraidedDualizability.Objects
