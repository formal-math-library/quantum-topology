import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.Quasicategory.InitialVertex

/-!
# The point of an affine given by a map of algebras

A map of dg algebras `φ : R ⟶ S` is a point of `Spec R` with values in `S`, with an edge to it from
the identity point.

## Main definitions

* `DerivedGeometry.Prestack.Spec.algebraPoint φ`: the point;
* `DerivedGeometry.Prestack.Spec.algebraPointEdge φ`: the edge.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.InitialVertex (minMap)

noncomputable section

namespace DerivedGeometry

section Slice

variable {X : SSet.{u + 1}} {a b : X _⦋0⦌} (e : SSet.Edge a b)

/-- An edge out of `a`, as a point of the slice under `a`. -/
def slicePointOfEdge : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌ :=
  ⟨⟨snd _ _ ≫ SSet.yonedaEquiv.symm e.edge, SSet.const b⟩, by
    constructor
    · rw [ι₀_snd_assoc, const_comp, comp_const]
      exact congrArg _ (((δ_one_yonedaEquiv _).symm.trans (by simp)).trans e.src_eq)
    · rw [ι₁_snd_assoc, const_comp, comp_const]
      exact congrArg _ (((δ_zero_yonedaEquiv _).symm.trans (by simp)).trans e.tgt_eq)⟩

/-- The edge of the slice from the identity to an edge. -/
def sliceEdgeOfEdge : SSet.Edge (altSlice.coconeVertexOf (p := (SSet.const a : Δ[0] ⟶ X))
    (SSet.const a) a (comp_const _ _) (comp_const _ _)) (slicePointOfEdge e) :=
  have h₁ : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a :=
    ((δ_one_yonedaEquiv _).symm.trans (by simp)).trans e.src_eq
  SSet.Edge.mk
    ⟨⟨((snd Δ[0] Δ[1]) ▷ Δ[1]) ≫ minMap ≫ SSet.yonedaEquiv.symm e.edge,
        SSet.yonedaEquiv.symm e.edge⟩, by
      constructor
      · have h : (ι₀ : Δ[0] ⊗ Δ[1] ⟶ (Δ[0] ⊗ Δ[1]) ⊗ Δ[1]) ≫ ((snd Δ[0] Δ[1]) ▷ Δ[1]) ≫ minMap =
            SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          ext n x
          exact SSet.stdSimplex.ext _ _ fun i => min_eq_right (Fin.zero_le _)
        rw [← Category.assoc, ← Category.assoc, Category.assoc ι₀, h, const_comp, comp_const, h₁]
      · have h : (ι₁ : Δ[0] ⊗ Δ[1] ⟶ (Δ[0] ⊗ Δ[1]) ⊗ Δ[1]) ≫ ((snd Δ[0] Δ[1]) ▷ Δ[1]) ≫ minMap =
            snd Δ[0] Δ[1] := by
          ext n x
          exact SSet.stdSimplex.ext _ _ fun i => min_eq_left (Fin.le_last _)
        rw [← Category.assoc, ← Category.assoc, Category.assoc ι₁, h]⟩
    (by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show ((Δ[0] ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ▷ Δ[1]) ≫
          ((snd Δ[0] Δ[1]) ▷ Δ[1]) ≫ minMap ≫ SSet.yonedaEquiv.symm e.edge =
            (fst Δ[0] Δ[0] ▷ Δ[1]) ≫ SSet.const a
        have h : ((Δ[0] ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ▷ Δ[1]) ≫
            ((snd Δ[0] Δ[1]) ▷ Δ[1]) ≫ minMap = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          ext n x
          refine SSet.stdSimplex.ext _ _ fun i => ?_
          change min ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv x.1.2).toOrderHom i))
            ((SSet.stdSimplex.objEquiv x.2).toOrderHom i) = 0
          rw [Subsingleton.elim (α := Fin 1) ((SSet.stdSimplex.objEquiv x.1.2).toOrderHom i) 0]
          exact min_eq_left (Fin.zero_le _)
        refine Eq.trans ?_ ((const_comp _ _).trans ((congrArg SSet.const h₁).trans
          (comp_const _ _).symm))
        rw [← h]
        simp only [Category.assoc]
      · refine SSet.yonedaEquiv.injective (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
        exact ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).trans (by simp)).trans e.src_eq)
    (by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show ((Δ[0] ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ▷ Δ[1]) ≫
          ((snd Δ[0] Δ[1]) ▷ Δ[1]) ≫ minMap ≫ SSet.yonedaEquiv.symm e.edge =
            snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
        have h : ((Δ[0] ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ▷ Δ[1]) ≫
            ((snd Δ[0] Δ[1]) ▷ Δ[1]) ≫ minMap = snd _ _ := by
          ext n x
          refine SSet.stdSimplex.ext _ _ fun i => ?_
          change min ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv x.1.2).toOrderHom i))
            ((SSet.stdSimplex.objEquiv x.2).toOrderHom i) =
              (SSet.stdSimplex.objEquiv x.2).toOrderHom i
          rw [Subsingleton.elim (α := Fin 1) ((SSet.stdSimplex.objEquiv x.1.2).toOrderHom i) 0]
          exact min_eq_right (Fin.le_last _)
        rw [← h]
        simp only [Category.assoc]
      · refine SSet.yonedaEquiv.injective (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
        exact ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).trans (by simp)).trans e.tgt_eq)

/-- It lies over the edge. -/
theorem forget_sliceEdgeOfEdge :
    (altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ (sliceEdgeOfEdge e).edge = e.edge :=
  Equiv.apply_symm_apply SSet.yonedaEquiv e.edge

end Slice

namespace Prestack.Spec

variable {k : Type u} [CommRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (φ : R.1 ⟶ S.1)

/-- The point of `Spec R` with values in `S` given by a map of dg algebras `R ⟶ S`. -/
def algebraPoint :
    (dgPoints (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(slicePointOfEdge ((algebraEdge φ).map (toAnimated k)), algebraVertex S),
    SSet.yonedaEquiv_const _⟩

/-- The edge to it from the identity of `Spec R`. -/
def algebraPointEdge : SSet.Edge (dgIdentityPoint (algebraVertex R)) (algebraPoint φ) :=
  SSet.Edge.mk ⟨((sliceEdgeOfEdge ((algebraEdge φ).map (toAnimated k))).edge,
      (algebraEdge φ).edge), forget_sliceEdgeOfEdge _⟩
    (Subtype.ext (Prod.ext (sliceEdgeOfEdge ((algebraEdge φ).map (toAnimated k))).src_eq
      (algebraEdge φ).src_eq))
    (Subtype.ext (Prod.ext (sliceEdgeOfEdge ((algebraEdge φ).map (toAnimated k))).tgt_eq
      (algebraEdge φ).tgt_eq))

/-- `Spec R` is smooth over itself. -/
theorem isSmoothPoint_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    IsSmoothPoint (Spec A) (identityPoint A) :=
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (Spec A).points :=
    inferInstanceAs (Quasicategory (altSlice (SSet.const A : Δ[0] ⟶ animatedAlgebras k)))
  isSmoothPoint_of_isHomInitial _ (HomInitial.isStronglyInitial_identity A).isHomInitial

end Prestack.Spec

end DerivedGeometry

end
