import Canon.InfinityCat.TensorPairing.Proofs.Transpose
import Canon.Lemmas.InfinityCat.CommutativeModules.TransformationsConservative

/-!
# Universal arrows from the objects over the empty set

Let `F ⊣ U` be an adjunction over the base of two modules over a symmetric monoidal
infinity-category and `κ` a transformation over the base from `f` to `g ≫ U`.  When the objects of
the source have edges forgetting all points that `f ≫ F` and `g` take to coCartesian edges, the
components of `κ` are universal arrows to `U` as soon as those over the empty set are: the
transpose of `κ` is then invertible, the Segal condition of the target detecting it.

See more: Lurie, *Higher algebra*, Theorem 4.8.4.6.

## Main results

* `InfinityCat.Adjunction.IsOver.isUniversalArrow_of_forgetEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

variable {V B Z : SSet.{u}} {q : V ⟶ NFin.{u}} {pV : B ⟶ V} {pS : B ⟶ NMarked.{u} Unit}
  {M₀ T₀ : SSet.QCat.{u}} {mM : M₀.obj ⟶ B} {mT : T₀.obj ⟶ B} {F : M₀ ⟶ T₀} {U : T₀ ⟶ M₀}
  {adj : Adjunction F U} {mZ : Z ⟶ B}

/-- **The components of a transformation to a right adjoint over modules are universal arrows as
soon as those over the empty set are**, for a source whose objects have edges forgetting all
points that the transpose takes to coCartesian edges. -/
theorem Adjunction.IsOver.isUniversalArrow_of_forgetEdge [InnerFibration mM] [InnerFibration mT]
    [Quasicategory B] (hadj : adj.IsOver mM mT)
    (hT : IsCommutativeModule q (mT ≫ pS) (mT ≫ pV))
    {x : (sectionsWith mM mZ (fun _ => True) : SSet.{u}) _⦋0⦌}
    {y : (sectionsWith mT mZ (fun _ => True) : SSet.{u}) _⦋0⦌}
    (κ : Edge x ((sectionsPostcomposition (Q := fun _ => True) hadj.2.1
      (fun _ _ _ => trivial)).app _ y))
    {z z₀ : Z _⦋0⦌} (c : Edge z z₀) {n : ℕ}
    (hc : pS.app _ (mZ.app _ c.edge) = (NMarked.forgetEdge Unit n).edge)
    (hx : IsCoCartesianEdge (mT ≫ pS)
      (F.hom.app _ (((homVertexEquiv Z M₀.obj).symm x.1).app _ c.edge)))
    (hy : IsCoCartesianEdge (mT ≫ pS) (((homVertexEquiv Z T₀.obj).symm y.1).app _ c.edge))
    (hκ : ∀ e : Edge (((homVertexEquiv Z M₀.obj).symm x.1).app _ z₀)
        (U.hom.app _ (((homVertexEquiv Z T₀.obj).symm y.1).app _ z₀)),
      e.edge = (edgeComponent κ z₀).edge → IsUniversalArrow U.hom e)
    (e : Edge (((homVertexEquiv Z M₀.obj).symm x.1).app _ z)
      (U.hom.app _ (((homVertexEquiv Z T₀.obj).symm y.1).app _ z)))
    (he : e.edge = (edgeComponent κ z).edge) : IsUniversalArrow U.hom e := by
  have : Quasicategory M₀.obj := M₀.property
  have : Quasicategory T₀.obj := T₀.property
  obtain ⟨n', ψ, hn, heq⟩ := hadj.exists_transposeEdge κ
  let e₀ : Edge (((homVertexEquiv Z M₀.obj).symm x.1).app _ z₀)
      (U.hom.app _ (((homVertexEquiv Z T₀.obj).symm y.1).app _ z₀)) :=
    Edge.mk (edgeComponent κ z₀).edge (edgeComponent κ z₀).src_eq
      ((edgeComponent κ z₀).tgt_eq.trans (congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) z₀)
        (homVertexEquiv_symm_sectionsPostcomposition hadj.2.1 _ y)))
  obtain ⟨u₀, p₀, hu₀, hp₀, hcomp₀⟩ := hadj.exists_universal_comp_transpose hn heq z₀ e₀ rfl
  obtain ⟨γ, hγ, hγe⟩ := IsUniversalArrow.exists_iso hu₀ (hκ e₀ rfl)
  have hpγ := IsUniversalArrow.homotopic hu₀ (g₁ := p₀) (g₂ := γ) (f := e₀)
    ((TwoCells.nonempty_compStruct_iff _ _ _).2 hcomp₀)
    ((TwoCells.nonempty_compStruct_iff _ _ _).2 hγe)
  have hψ₀ : IsInvertibleEdge (MapEdge.component (edgeFamily ψ) rfl rfl z₀) :=
    isInvertibleEdge_of_edge_eq (f := p₀) hp₀ ((isInvertibleEdge_iff_isIso_class p₀).2 (by
      rw [hpγ]
      exact hγ))
  have h₀ : ι₀ ≫ edgeFamily ψ = (homVertexEquiv Z M₀.obj).symm x.1 ≫ F.hom := by
    rw [ι₀_edgeFamily, homVertexEquiv_symm_sectionsPostcomposition]
  have hψ := hT.isInvertibleEdge_component_of_forgetEdge (mZ ≫ pS) (mZ ≫ pV) (edgeFamily ψ)
    (by rw [reassoc_of% (edgeFamily_comp ψ)]) (by rw [reassoc_of% (edgeFamily_comp ψ)]) c hc
    (by rw [h₀]; exact hx) (by rw [ι₁_edgeFamily]; exact hy) hψ₀
  obtain ⟨u, p, hu, hp, hcomp⟩ := hadj.exists_universal_comp_transpose hn heq z e he
  have : IsIso (HomotopyCategory.homMk p.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class p).1
      (isInvertibleEdge_of_edge_eq (f := MapEdge.component (edgeFamily ψ) rfl rfl z) hp.symm hψ)
  exact hu.of_homMk_eq p hcomp

end InfinityCat
