/-
The data of the circle in a componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Determined
import Canon.Lemmas.BordismPresentation.Signature.Forget.CircleInput
import Canon.Lemmas.BordismPresentation.Signature.HomExists
import Canon.Lemmas.BordismPresentation.Signature.Model.BallTrees
import Canon.Lemmas.BordismPresentation.Signature.Model.CellPredicate
import Canon.Lemmas.BordismPresentation.Signature.Model.CircleCells
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodWeights
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ZeroLift

/-!
# The data of the circle

Every class of bordisms is that of a 2-cell of weight zero.  So a componentwise-signature bordism
bicategory has, on a circle bounded by a disc, a pair of pants and a disc bounded by balls with
five invertible cells of weight zero which are cells of the circle, and the remaining generators,
so that all generators are forwarded to those of an input of the circle in the bordism
bicategory.

## Main definitions

* `BordismPresentation.Signature.IsGoodZero η`: weight zero and good at the target.
* `BordismPresentation.Signature.ForwardsData K D I …`: every generator of `D` is forwarded to
  that of the input `I`.

## Main results

* `BordismPresentation.Signature.exists_circle_forwarded_data`: such data exist.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open BordismPresentation.Model
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- The 2-cell has signature weight zero and is good at its target. -/
def IsGoodZero {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  (B.hom₂ η).HasZeroSignature ∧ IsTargetGoodCell (B := B) η

/-- There is a 2-cell of weight zero over every class of bordisms. -/
theorem exists_cell_of_class {a b : B.toSymMonBicat.carrier} (f g : a ⟶ b)
    (C : TwoBordism.Class (B.hom f).bordism (B.hom g).bordism) :
    ∃ η : f ⟶ g, (B.hom₂ η).bordismClass = C ∧ (B.hom₂ η).HasZeroSignature := by
  obtain ⟨c, hc, hz⟩ := CSig.exists_hasZeroSignature (B.hom f) (B.hom g) C
  exact ⟨B.hom₂.symm c, by rw [Equiv.apply_symm_apply, hc], by rwa [Equiv.apply_symm_apply]⟩

/-- There is a 2-cell of weight zero forwarded to a given 2-cell. -/
theorem exists_cell_forwards {a b : B.toSymMonBicat.carrier}
    {X Y : (BordismBicat 1).carrier} {hx : (B.obj a).manifold = X} {hy : (B.obj b).manifold = Y}
    {f g : a ⟶ b} {f' g' : X ⟶ Y} (i : B.cells.bord hx hy f ≅ f')
    (j : B.cells.bord hx hy g ≅ g') (η' : f' ⟶ g') :
    ∃ η : f ⟶ g, B.cells.Forwards hx hy i j η η' ∧ (B.hom₂ η).HasZeroSignature := by
  suffices h : ∀ c : B.cells.bord hx hy f ⟶ B.cells.bord hx hy g,
      ∃ η : f ⟶ g, B.cells.forget hx hy η = c ∧ (B.hom₂ η).HasZeroSignature by
    obtain ⟨η, hη, hz⟩ := h (i.hom ≫ η' ≫ j.inv)
    exact ⟨η, by rw [MonoidalCells.Forwards, hη]; simp, hz⟩
  subst hx hy
  exact fun c => exists_cell_of_class f g c

/-- **An invertible 2-cell over an isomorphism of bordisms.**  Where weights determine, a class
of a mapping cylinder between ends with the extension property underlies an invertible 2-cell
with both directions of weight zero and good. -/
theorem exists_iso_of_isMappingCylinder {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    (hdet : WeightsDetermine (B.obj a) (B.obj b)) {η : f ⟶ g}
    (hz : (B.hom₂ η).HasZeroSignature)
    {ψ : (B.hom f).bordism.carrier → (B.hom g).bordism.carrier}
    (hψ : (B.hom₂ η).bordismClass.IsMappingCylinder ψ)
    [TietzeExtension.{0, 0} (B.hom f).bounding.carrier]
    [TietzeExtension.{0, 0} (B.hom g).bounding.carrier] :
    ∃ e : f ≅ g, e.hom = η ∧ HoldsBothWays (IsGoodZero (B := B)) e := by
  obtain ⟨P, -, hP⟩ := hψ.exists_eq_ofDiffeo
  obtain ⟨θ, hθ, hθz⟩ := exists_cell_of_class g f (TwoBordism.Class.ofDiffeo P.symm)
  have key : ∀ {u v : a ⟶ b} (x : u ⟶ v) (y : v ⟶ u) (Q : CollarDiffeo (B.hom u).bordism
      (B.hom v).bordism), (B.hom₂ x).bordismClass = TwoBordism.Class.ofDiffeo Q →
      (B.hom₂ y).bordismClass = TwoBordism.Class.ofDiffeo Q.symm →
      (B.hom₂ x).HasZeroSignature → (B.hom₂ y).HasZeroSignature →
      IsTargetGoodCell (B := B) x → x ≫ y = 𝟙 u := by
    intro u v x y Q hx hy zx zy gx
    refine B.hom₂.injective (WeightsDetermine.eq_of_hasZeroSignature hdet
      (hasZeroSignature_comp_of_isTargetGood zx zy gx) (B.bicategoryCells.hom₂_id u) ?_)
    refine ((B.cells.isVComp x y).eq_vcomp).trans ?_
    rw [hx, hy, TwoBordism.Class.vcomp_ofDiffeo_symm]
    exact (B.cells.hom₂_id u).symm
  have hP' : (B.hom₂ η).bordismClass = TwoBordism.Class.ofDiffeo P.symm.symm := by
    rw [hP]
    exact congrArg TwoBordism.Class.ofDiffeo (Subtype.ext (Diffeomorph.ext fun _ => rfl))
  exact ⟨⟨η, θ, key η θ P hP hθ hz hθz (isTargetGoodCell_of_tietzeExtension η),
      key θ η P.symm hθ hP' hθz hz (isTargetGoodCell_of_tietzeExtension θ)⟩, rfl,
    ⟨hz, isTargetGoodCell_of_tietzeExtension η⟩, hθz, isTargetGoodCell_of_tietzeExtension θ⟩

/-- The 1-cell over a given bordism. -/
theorem exists_hom_forwards (a b : B.toSymMonBicat.carrier) {X Y : (BordismBicat 1).carrier}
    (hx : (B.obj a).manifold = X) (hy : (B.obj b).manifold = Y) (S : X ⟶ Y) :
    ∃ f : a ⟶ b, Nonempty (B.cells.bord hx hy f ≅ S) := by
  suffices h : ∃ f : a ⟶ b, B.cells.bord hx hy f = S from
    h.imp fun f hf => ⟨eqToIso hf⟩
  subst hx hy
  obtain ⟨h, hh⟩ := CSig.exists_hom (B.obj a) (B.obj b) S
  exact ⟨B.hom.symm h, (congrArg CSig.Hom.bordism (B.hom.apply_symm_apply h)).trans hh⟩

/-- Every generator of the data `D` is forwarded to that of the input `I` of the circle. -/
structure ForwardsData (K : MonoidalCells 1 B.toSymMonBicat (fun a => (B.obj a).manifold)
    (fun f => (B.hom f).bordism) fun η => (B.hom₂ η).bordismClass)
    (D : ModularObjectData B.toSymMonBicat) (I : BuildInput)
    (hx : (B.obj D.obj).manifold = circleObj)
    (em : K.bord (K.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul)
    (ec : K.bord hx (K.obj_tensor_eq hx hx) D.comul ≅ I.data.comul)
    (eu : K.bord K.obj_unit_eq hx D.unit ≅ I.data.unit)
    (ee : K.bord hx K.obj_unit_eq D.counit ≅ I.data.counit) : Prop where
  assoc : K.Forwards (K.obj_tensor_eq (K.obj_tensor_eq hx hx) hx) hx
    (K.compCmp (K.tensorCmp em (K.idIso hx)) em)
    (K.compCmp (K.assocCmp hx hx hx) (K.compCmp (K.tensorCmp (K.idIso hx) em) em))
    D.assoc.hom I.data.assoc.hom
  leftUnit : K.Forwards (K.obj_tensor_eq K.obj_unit_eq hx) hx
    (K.compCmp (K.tensorCmp eu (K.idIso hx)) em) (K.leftUnitorCmp hx) D.leftUnit.hom
    I.data.leftUnit.hom
  rightUnit : K.Forwards (K.obj_tensor_eq hx K.obj_unit_eq) hx
    (K.compCmp (K.tensorCmp (K.idIso hx) eu) em) (K.rightUnitorCmp hx) D.rightUnit.hom
    I.data.rightUnit.hom
  braid : K.Forwards (K.obj_tensor_eq hx hx) hx em (K.compCmp (K.braidCmp hx hx) em) D.braid.hom
    I.data.braid.hom
  twist : K.Forwards hx hx (K.idIso hx) (K.idIso hx) D.twist.hom I.data.twist.hom
  eta : K.Forwards (K.obj_tensor_eq hx hx) (K.obj_tensor_eq hx hx) (K.idIso _) (K.compCmp em ec)
    D.eta I.data.eta
  epsilon : K.Forwards hx hx (K.compCmp ec em) (K.idIso hx) D.epsilon I.data.epsilon
  etaDagger : K.Forwards (K.obj_tensor_eq hx hx) (K.obj_tensor_eq hx hx) (K.compCmp em ec)
    (K.idIso _) D.etaDagger I.data.etaDagger
  epsilonDagger : K.Forwards hx hx (K.idIso hx) (K.compCmp ec em) D.epsilonDagger
    I.data.epsilonDagger
  nu : K.Forwards K.obj_unit_eq K.obj_unit_eq (K.idIso _) (K.compCmp eu ee) D.nu I.data.nu
  mu : K.Forwards hx hx (K.compCmp ee eu) (K.idIso hx) D.mu I.data.mu
  nuDagger : K.Forwards K.obj_unit_eq K.obj_unit_eq (K.compCmp eu ee) (K.idIso _) D.nuDagger
    I.data.nuDagger
  muDagger : K.Forwards hx hx (K.idIso hx) (K.compCmp ee eu) D.muDagger I.data.muDagger

variable (B)

/-- **The data of the circle.**  Where weights determine, there are data of weight zero over
cells of the circle, forwarded to an input of the circle. -/
theorem exists_circle_forwarded_data
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b)) :
    ∃ D : ModularObjectData B.toSymMonBicat,
      (∃ ι κ, B.cells.IsCircleCells D.mul ι κ D.assoc.hom D.leftUnit.hom D.rightUnit.hom
        D.braid.hom D.twist.hom) ∧
      IsDiscBounded (B.obj D.obj) ∧ IsBallBounded (B.hom D.mul) ∧ IsBallBounded (B.hom D.unit) ∧
      (HoldsBothWays (IsGoodZero (B := B)) D.assoc ∧
        HoldsBothWays (IsGoodZero (B := B)) D.leftUnit ∧
        HoldsBothWays (IsGoodZero (B := B)) D.rightUnit ∧
        HoldsBothWays (IsGoodZero (B := B)) D.braid ∧
        HoldsBothWays (IsGoodZero (B := B)) D.twist) ∧
      ∃ I : BuildInput, I.IsCircleInput ∧ ∃ hx em ec eu ee,
        ForwardsData B.cells D I hx em ec eu ee := by
  obtain ⟨A, m, u, ι, κ, hA, hAd, hmb, hub, hm, hu⟩ := exists_circle_data B
  obtain ⟨a, b, c, d, t, hcells⟩ := exists_isCircleCells_of_classes B.cells hA hm hu
  obtain ⟨α, hα, zα⟩ := exists_cell_of_class _ _ a
  obtain ⟨l, hl, zl⟩ := exists_cell_of_class _ _ b
  obtain ⟨r, hr, zr⟩ := exists_cell_of_class _ _ c
  obtain ⟨β, hβ, zβ⟩ := exists_cell_of_class _ _ d
  obtain ⟨θ, hθ, zθ⟩ := exists_cell_of_class _ _ t
  have hc := hcells α l r β θ hα hl hr hβ hθ
  obtain ⟨-, -, σ, δ, -, -, ⟨_, _, ⟨ψa, pa, -⟩, -⟩, ⟨_, _, ⟨ψl, pl, -⟩, -⟩,
    ⟨_, _, ⟨ψr, pr, -⟩, -⟩, ⟨_, _, ψb, -, pb, -⟩, ψt, pt, -⟩ := id hc
  -- the ends of the five cells have the extension property
  have := tietzeExtension_of_isDiscBounded hAd
  have hball := tietzeExtension_closedBall.{0} (n := 3)
  obtain ⟨em₀⟩ := id hmb
  obtain ⟨eu₀⟩ := id hub
  have := TietzeExtension.of_homeo.{0, 0} em₀
  have := TietzeExtension.of_homeo.{0, 0} eu₀
  have := tietzeExtension_hom_id hAd
  have := tietzeExtension_hom_tensor_comp m (𝟙 A) m
  have := tietzeExtension_hom_tensor_comp (𝟙 A) m m
  have := tietzeExtension_hom_tensor_comp u (𝟙 A) m
  have := tietzeExtension_hom_tensor_comp (𝟙 A) u m
  have := tietzeExtension_hom_assocApp_comp
    (B.toSymMonBicat.monoidal.tensorHom (𝟙 A) m ≫ m)
  have := tietzeExtension_hom_bApp_comp (a := A) (b := A) m
  have := tietzeExtension_hom_lApp (M := B) (a := A)
  have := tietzeExtension_hom_rApp (M := B) (a := A)
  obtain ⟨eα, rfl, gα⟩ := exists_iso_of_isMappingCylinder (hdet _ _) zα pa
  obtain ⟨el, rfl, gl⟩ := exists_iso_of_isMappingCylinder (hdet _ _) zl pl
  obtain ⟨er, rfl, gr⟩ := exists_iso_of_isMappingCylinder (hdet _ _) zr pr
  obtain ⟨eβ, rfl, gβ⟩ := exists_iso_of_isMappingCylinder (hdet _ _) zβ pb
  obtain ⟨eθ, rfl, gθ⟩ := exists_iso_of_isMappingCylinder (hdet _ _) zθ pt
  obtain ⟨I, hI, em, eu, fα, fl, fr, fβ, fθ, -⟩ := hc.exists_forward_input B.cells hA
  -- the other generators
  obtain ⟨co, ⟨ec⟩⟩ := exists_hom_forwards A (B.toSymMonBicat.monoidal.tensorObj A A) hA
    (B.cells.obj_tensor_eq hA hA) (I.data.comul)
  obtain ⟨ce, ⟨ee⟩⟩ := exists_hom_forwards A B.toSymMonBicat.monoidal.tensorUnit.unit hA
    B.cells.obj_unit_eq (I.data.counit)
  let hAA := B.cells.obj_tensor_eq hA hA
  obtain ⟨x₁, f₁, -⟩ := exists_cell_forwards (B.cells.idIso hAA) (B.cells.compCmp em ec) I.data.eta
  obtain ⟨x₂, f₂, -⟩ := exists_cell_forwards (B.cells.compCmp ec em) (B.cells.idIso hA)
    I.data.epsilon
  obtain ⟨x₃, f₃, -⟩ := exists_cell_forwards (B.cells.compCmp em ec) (B.cells.idIso hAA)
    I.data.etaDagger
  obtain ⟨x₄, f₄, -⟩ := exists_cell_forwards (B.cells.idIso hA) (B.cells.compCmp ec em)
    I.data.epsilonDagger
  obtain ⟨x₅, f₅, -⟩ := exists_cell_forwards (B.cells.idIso B.cells.obj_unit_eq)
    (B.cells.compCmp eu ee) I.data.nu
  obtain ⟨x₆, f₆, -⟩ := exists_cell_forwards (B.cells.compCmp ee eu) (B.cells.idIso hA) I.data.mu
  obtain ⟨x₇, f₇, -⟩ := exists_cell_forwards (B.cells.compCmp eu ee)
    (B.cells.idIso B.cells.obj_unit_eq) I.data.nuDagger
  obtain ⟨x₈, f₈, -⟩ := exists_cell_forwards (B.cells.idIso hA) (B.cells.compCmp ee eu)
    I.data.muDagger
  exact ⟨⟨A, m, co, u, ce, eα, el, er, eβ, eθ, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈⟩, ⟨ι, κ, hc⟩, hAd,
    hmb, hub, ⟨gα, gl, gr, gβ, gθ⟩, I, hI, hA, em, ec, eu, ee,
    ⟨fα, fl, fr, fβ, fθ, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈⟩⟩

end BordismPresentation.Signature
