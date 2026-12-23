import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.FlatDescent.ApexHomology

/-!
# The edges of an extension to an initial object

A diagram of modules on a category with an initial object adjoined has coCartesian edges as soon
as those of the category itself are and the edge from the initial object to one object that maps
to all the others is.  For a diagram on the simplices that is extended along a quasi-isomorphism
to the cones, and whose algebras are a faithfully flat descent system, that edge is coCartesian,
so the extension has coCartesian edges.

## Main results

* `DerivedGeometry.ModuleDiagram.isCoCartesianEdge_simplex_withInitial`;
* `DerivedGeometry.ModuleDiagram.AlgebraCone.isCoCartesianEdge_extension`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CoherentNerve DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] [Algebra ℚ k] {P : Type u} [Category.{u} P]

/-- If the edges of `P` are coCartesian and so is that from the initial object to an object that
maps to every object, all edges are. -/
theorem isCoCartesianEdge_simplex_withInitial (E : ModuleDiagram k (WithInitial P))
    (hP : ∀ σ : ComposableArrows P 1,
      IsCoCartesianEdge (moduleFamilyProj k) (E.simplex (σ ⋙ WithInitial.incl)))
    {p₀ : P} (hp₀ : ∀ q : P, Nonempty (p₀ ⟶ q))
    (h₀ : IsCoCartesianEdge (moduleFamilyProj k)
      (E.simplex (ComposableArrows.mk₁ (WithInitial.starInitial.to (WithInitial.of p₀)))))
    (x : ComposableArrows (WithInitial P) 1) :
    IsCoCartesianEdge (moduleFamilyProj k) (E.simplex x) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have hp := innerFibration_moduleFamilyProj k
  obtain ⟨a, b, h, rfl⟩ := ComposableArrows.mk₁_surjective x
  cases a with
  | of p =>
    cases b with
    | of q =>
      let h' : p ⟶ q := WithInitial.down h
      have e : ComposableArrows.mk₁ h' ⋙ WithInitial.incl = ComposableArrows.mk₁ h :=
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact e ▸ hP (ComposableArrows.mk₁ h')
    | star => exact (WithInitial.false_of_to_star h).elim
  | star =>
    cases b with
    | star =>
      have e : (ComposableArrows.mk₀ (WithInitial.star : WithInitial P)).whiskerLeft
          (SimplexCategory.toCat.map (SimplexCategory.σ (0 : Fin 1))).toFunctor =
            ComposableArrows.mk₁ h :=
        ComposableArrows.ext₁ rfl rfl (WithInitial.starInitial.hom_ext _ _)
      rw [← e, ← E.simplex_comap (SimplexCategory.σ (0 : Fin 1))]
      exact isCoCartesianEdge_σ hp _
    | of q =>
      obtain ⟨i⟩ := hp₀ q
      let t : ComposableArrows (WithInitial P) 2 := ComposableArrows.mk₂
        (WithInitial.starInitial.to (WithInitial.of p₀)) (WithInitial.incl.map i)
      have face : ∀ (j : Fin 3) (y : ComposableArrows (WithInitial P) 1),
          t.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ j)).toFunctor = y →
            (moduleFamily k).δ j (E.simplex t) = E.simplex y := fun j y hy =>
        (E.simplex_comap (SimplexCategory.δ j) t).trans (congrArg E.simplex hy)
      have h₁ := face 1 (ComposableArrows.mk₁ h)
        (ComposableArrows.ext₁ rfl rfl (WithInitial.starInitial.hom_ext _ _))
      rw [← h₁]
      refine IsCoCartesianEdge.long_of_triangle hp (E.simplex t) ?_ ?_
      · rw [face 2 (ComposableArrows.mk₁ (WithInitial.starInitial.to (WithInitial.of p₀)))
          (ComposableArrows.ext₁ rfl rfl (WithInitial.starInitial.hom_ext _ _))]
        exact h₀
      · rw [face 0 (ComposableArrows.mk₁ i ⋙ WithInitial.incl)
          (ComposableArrows.ext₁ rfl rfl
            (by exact ((Category.id_comp _).trans (Category.comp_id _)).symm))]
        exact hP _

namespace AlgebraCone

omit [Algebra ℚ k] in
/-- A map of pairs whose edge lies over the edge of a map of algebras is over that map. -/
theorem algMap_eq_of_edge {X Y : SemifreePair k} {f : X ⟶ Y} {φ : X.alg.1 ⟶ Y.alg.1}
    (h : (moduleFamilyToAlgebra k).app (op ⦋1⦌) (SemifreePair.edge f) = (algebraEdge φ).edge) :
    SemifreePair.algMap f = φ :=
  eq_of_heq ((heq_of_eq (simplexMap_algebraEdge (SemifreePair.algMap f)).symm).trans
    ((congr_arg_heq (fun σ : (DGAlgebra k).obj (op ⦋1⦌) => simplexMap σ (Fin.zero_le (1 : Fin 2)))
      ((SemifreePair.moduleFamilyToAlgebra_edge f).symm.trans h)).trans
        (heq_of_eq (simplexMap_algebraEdge φ))))

variable {D : ModuleDiagram k SmallSimplex.{u}} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (Y : D.AlgebraCone R) {K : SemifreeModule R.1.obj} (g : K.toDGModule ⟶ D.coneModule Y.scalars)

/-- If the edges of the diagram are coCartesian, its algebras are a descent system along a
faithfully flat map `φ` and `g` is a quasi-isomorphism, the edges of the extension are
coCartesian. -/
theorem isCoCartesianEdge_extension
    (hD : ∀ σ : ComposableArrows SmallSimplex.{u} 1,
      IsCoCartesianEdge (moduleFamilyProj k) (D.simplex σ))
    (h : D.DescentSystem (𝟭 _) R.1.zeroHomology) (hh : (h.scalars ⦋0⦌).FaithfullyFlat)
    {φ : R.1 ⟶ (D.tuple (smallSimplex 0)).alg.1} (hφ : CommDGAlgCat.IsFlatMap φ)
    (hedge : Y.simplex (ComposableArrows.mk₁
      (WithInitial.starInitial.to (WithInitial.of (smallSimplex 0)))) = (algebraEdge φ).edge)
    (hscalars : (CommDGAlgCat.zeroHomologyMap φ).toRingHom = h.scalars ⦋0⦌)
    (hg : DGModule.quasiIsomorphisms R.1.obj g)
    (x : ComposableArrows (WithInitial SmallSimplex.{u}) 1) :
    IsCoCartesianEdge (moduleFamilyProj k) ((Y.extension g).simplex x) := by
  refine isCoCartesianEdge_simplex_withInitial (Y.extension g)
    (fun σ => (Y.extension_incl g σ).symm ▸ hD σ) (p₀ := smallSimplex 0)
    (fun q => ⟨AsSmall.up.map (SimplexCategory.const ⦋0⦌ (AsSmall.down.obj q) 0)⟩) ?_ x
  obtain ⟨f, hf, -, hval⟩ := Y.exists_apexPairHom g (smallSimplex 0)
  obtain rfl : SemifreePair.algMap f = φ := algMap_eq_of_edge
    ((congrArg _ hf).trans ((Y.algebra_extension g _).trans hedge))
  rw [← hf, SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange f hφ]
  intro e
  have hex : D.complex.HasExactVertexHomology := h.hasExactVertexHomology hh
  let g' : K.toDGModule.homology e →ₛₗ[h.scalars ⦋0⦌] D.homologyGroup (smallSimplex 0) e :=
    { toFun := DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) e
      map_add' := map_add _
      map_smul' := fun r a => ((DGModule.homologyMapAlong (SemifreePair.algMap f)
        (DGModuleOver.Hom.map f) e).map_smulₛₗ r a).trans
          (congrArg (fun ψ : _ →+* _ => ψ r • _) hscalars) }
  have := h.isSemilinearBaseChange g' hh.flat
    (injective_homologyMapAlong_apex hval hex hg e)
    (homologyCoboundary_eq_zero_iff hval hex hg e)
  exact this.of_equiv (DGModule.homologyMapAlong (SemifreePair.algMap f)
    (DGModuleOver.Hom.map f) e) (RingHom.id _) (RingHom.id _) (AddMonoidHom.id _)
    (AddMonoidHom.id _) Function.surjective_id Function.surjective_id Function.bijective_id
    (fun r => congrArg (fun ψ : _ →+* _ => ψ r) hscalars.symm)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl

end AlgebraCone

end DerivedGeometry.ModuleDiagram
