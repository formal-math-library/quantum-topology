/-
Relabellings of Moore bordisms in the unoriented bordism bicategory.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelGlue
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedFunctor
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedTensorSquare

/-!
# Relabellings as squares of the unoriented companion system

For signs of any kind the bijection of the points at an end is a diffeomorphism, so a relabelling
gives, without orientations, a map of slabs over two tight morphisms.  The comparisons of
composites with gluings carry the square of a concatenated relabelling to the glued square.

## Main definitions

* `Bridge.Bord2.unorientedRepTight e`: the tight morphism of a bijection of points.
* `Bridge.Bord2.unorientedSlabCompIso`: the comparison of a composite with the gluing.

## Main results

* `Bridge.Bord2.isCellMap_unorientedRelabelSlab`: the map of slabs lies over the bijections.
* `Bridge.Bord2.cell_unorientedRelabelSlab_hcomp`: the square of a concatenation.
-/

open Set Manifold CategoryTheory Bicategory
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon MooreBordism Unoriented Unoriented.BordismB Unoriented.BordismB.TwoBordism
  Unoriented.CobBicat

variable {ε : Type} [InvolutiveNeg ε] {X Y Z X' Y' Z' : BordismPoints ε}

/-- The bijection of points as a tight morphism between unoriented manifolds. -/
abbrev unorientedRepTight (e : X.DiffeoRep X') :
    Tight (unorientedPoints X) (unorientedPoints X') :=
  repDiffeo e

/-- Two bijections with the same values have the same tight morphism. -/
theorem unorientedRepTight_congr {e e' : X.DiffeoRep X'}
    (h : EqOn e.toFun e'.toFun X.toSubmanifold.carrier) :
    unorientedRepTight e = unorientedRepTight e' :=
  Diffeomorph.ext fun p => X'.toSubmanifold.incl_injective
    ((incl_repDiffeo e p).trans
      ((h (X.toSubmanifold.incl_mem p)).trans (incl_repDiffeo e' p).symm))

/-- The tight morphism of the identity. -/
theorem unorientedRepTight_refl (X : BordismPoints ε) :
    unorientedRepTight (BordismPoints.DiffeoRep.refl X) = Tight.refl _ :=
  Diffeomorph.ext fun p => X.toSubmanifold.incl_injective
    (incl_repDiffeo (BordismPoints.DiffeoRep.refl X) p)

variable {A : MooreBordism X Y} {B : MooreBordism Y Z} {A' : MooreBordism X' Y'}
  {B' : MooreBordism Y' Z'}

/-- The map of slabs lies over the bijections at the ends. -/
theorem isCellMap_unorientedRelabelSlab (φ : A.Relabelling A') :
    IsCellMap (f := slab A) (g := slab A') (unorientedRepTight φ.source)
      (unorientedRepTight φ.target) (relabelSlab φ) := by
  set Φ := (exists_relabelDiffeo φ).choose
  obtain ⟨η, hη, hi, ho⟩ := (exists_relabelDiffeo φ).choose_spec.2
  exact ⟨Φ, fun _ => rfl, η, hη, hi, ho⟩

/-- The comparison of the slab of a composite with the gluing of the slabs. -/
abbrev unorientedSlabCompIso (A : MooreBordism X Y) (B : MooreBordism Y Z) :
    unorientedSlabHom (A.comp B) ≅ unorientedSlabHom A ≫ unorientedSlabHom B :=
  mapCyl (unorientedCompDiffeo A B)

variable (φ : A.Relabelling A') (ψ : B.Relabelling B')
  (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier)

/-- The comparisons of composites with gluings carry the square of a concatenated relabelling to
the square glued from the pieces. -/
theorem cell_unorientedRelabelSlab_hcomp
    {σ : Tight (unorientedPoints X) (unorientedPoints X')}
    {τ : Tight (unorientedPoints Y) (unorientedPoints Y')}
    {χ : Tight (unorientedPoints Z) (unorientedPoints Z')}
    (hp : IsCellMap (f := unorientedSlabHom A) (g := unorientedSlabHom A') σ τ (relabelSlab φ))
    (hq : IsCellMap (f := unorientedSlabHom B) (g := unorientedSlabHom B') τ χ (relabelSlab ψ))
    (hpq : IsCellMap (f := unorientedSlabHom (A.comp B)) (g := unorientedSlabHom (A'.comp B')) σ χ
      (relabelSlab (φ.hcomp ψ h))) :
    Bicategory.whiskerRight (unorientedSlabCompIso A B).hom (companion χ) ≫
        (cell σ χ (glueSquare (squareDiffeo hp) (squareDiffeo hq))).hom =
      (cell σ χ (squareDiffeo hpq)).hom ≫
        Bicategory.whiskerLeft (companion σ) (unorientedSlabCompIso A' B').hom := by
  obtain ⟨a, b, hS, hS', hl, hr⟩ := exists_seam_relabelSlab_hcomp φ ψ h
  obtain ⟨a₀, b₀, h₀, h₀l, h₀r⟩ := exists_standardSeam_unorientedCompDiffeo A B
  obtain ⟨a₁, b₁, h₁, h₁l, h₁r⟩ := exists_standardSeam_unorientedCompDiffeo A' B'
  obtain ⟨c₀, c₀l, c₀r, hc₀⟩ := hS.exists_change h₀
  obtain ⟨c₁, c₁l, c₁r, hc₁⟩ := hS'.exists_change h₁
  have e₀ : Class.ofDiffeo (unorientedCompDiffeo A B) =
      Class.ofDiffeo (c₀.trans (unorientedCompDiffeo A B)) := by
    rw [← Class.vcomp_ofDiffeo, hc₀, Class.id_vcomp]
  have e₁ : Class.ofDiffeo (unorientedCompDiffeo A' B') =
      Class.ofDiffeo (c₁.trans (unorientedCompDiffeo A' B')) := by
    rw [← Class.vcomp_ofDiffeo, hc₁, Class.id_vcomp]
  refine cell_natural σ χ (squareDiffeo hpq) (glueSquare (squareDiffeo hp) (squareDiffeo hq)) _ _
    ?_
  change Class.vcomp ((Class.ofDiffeo (unorientedCompDiffeo A B)).relabelOut χ) _ =
    Class.vcomp _ ((Class.ofDiffeo (unorientedCompDiffeo A' B')).relabelIn σ)
  rw [e₀, e₁, Class.relabelOut_ofDiffeo, Class.relabelIn_ofDiffeo]
  refine (Class.vcomp_ofDiffeo _ _).trans (Eq.trans ?_ (Class.vcomp_ofDiffeo _ _).symm)
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  show glueSquare (squareDiffeo hp) (squareDiffeo hq) (unorientedCompDiffeo A B (c₀ x)) =
    unorientedCompDiffeo A' B' (c₁ (squareDiffeo hpq x))
  rw [squareDiffeo_apply hpq x]
  rcases hS.isGluing.exists_eq x with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact (congrArg _ ((congrArg _ (c₀l z)).trans (h₀l z))).trans
      ((glueSquare_glueL _ _ z).trans ((congrArg _ (squareDiffeo_apply hp z)).trans
        ((congrArg _ ((congrArg _ (hl z)).trans (c₁l _))).trans (h₁l _)).symm))
  · exact (congrArg _ ((congrArg _ (c₀r z)).trans (h₀r z))).trans
      ((glueSquare_glueR _ _ z).trans ((congrArg _ (squareDiffeo_apply hq z)).trans
        ((congrArg _ ((congrArg _ (hr z)).trans (c₁r _))).trans (h₁r _)).symm))

end Bridge.Bord2
