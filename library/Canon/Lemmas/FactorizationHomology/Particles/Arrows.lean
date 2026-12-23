import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Maps
import Canon.Lemmas.FactorizationHomology.Particles.Decay

/-!
# Decays of particles as functors to arrows of spaces

A decay of particles gives, on every surface, a map from the configurations of the given particles
to those of its products. This is a functor from surfaces to arrows of spaces.

## Main definitions and results

* `InfinityCat.SpaceArrows`: the arrows of spaces.
* `FactorizationHomology.ParticleKind.Decay.toSpaces`: the decay as a transformation of functors.
* `FactorizationHomology.ParticleKind.Decay.exists_toArrows`: the functor to arrows of spaces.
-/

open CategoryTheory SSet Simplicial Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory InfinityCat

universe u

noncomputable section

/-- The infinity-category of arrows of spaces, with their products. -/
abbrev InfinityCat.SpaceArrows : SSet.{u + 1} :=
  (strongMaps (𝟙 SpacesTimes.{u}) SpacesTimes.proj Δ[1] : SSet.{u + 1})

/-- Its projection to pointed finite sets. -/
abbrev InfinityCat.SpaceArrows.proj : SpaceArrows.{u} ⟶ NFin.{u + 1} :=
  strongMaps.proj _ _ (stdSimplex.obj₀Equiv.symm 0)

namespace FactorizationHomology.ParticleKind.Decay

variable {s : Bool} {K L : ParticleKind s} {ι : Type} [Finite ι] (D : Decay K L ι)

/-- The configurations of both kinds on a family have its number of members. -/
theorem card_endValue (t : Fin 2) (X : Families s) :
    (CoherentNerve.endValue K.ofFamilies L.ofFamilies t X).obj.card = X.1 := by
  fin_cases t <;> rfl

/-- The index map of a vertex of the morphisms is that of the morphism. -/
theorem index_eq_of_vertex {X Y : Families s} (x : (sHom X Y) _⦋0⦌) :
    index x = OperadicNerve.Fam.Hom.index ((homEquiv' _ _).symm x) := by
  rw [OperadicNerve.Fam.homEquiv'_symm_eq]
  exact (index_simplexMap x default).symm

/-- The morphisms between the configurations of both kinds keep the index maps. -/
theorem index_endApp (t t' : Fin 2) (h : t ≤ t') {X Y : Families s} (x : (sHom X Y) _⦋0⦌) :
    SpaceFamily.indexFunctor.map ((homEquiv' (C := SpaceFamily.{0}) _ _).symm
      (CoherentNerve.endApp D.hom t t' h x)) ≍
        (OperadicNerve.Fam.indexFunctor _ _).map ((homEquiv' _ _).symm x) := by
  fin_cases t <;> fin_cases t'
  · exact heq_of_eq (index_eq_of_vertex x)
  · exact heq_of_eq ((funext fun i => Option.bind_fun_some (index x i)).trans
      (index_eq_of_vertex x))
  · exact absurd h (by decide)
  · exact heq_of_eq (index_eq_of_vertex x)

/-- A decay as a transformation of functors from surfaces to spaces. -/
def toSpaces : (Mfld2Op.{0} s).1 ⊗ Δ[1] ⟶ SpacesTimes.{0} :=
  CoherentNerve.transformation D.hom D.isNatural_hom

/-- The transformation starts at the configurations of the given particles. -/
theorem ι₀_toSpaces : ι₀ ≫ D.toSpaces = K.toSpaces :=
  CoherentNerve.ι₀_comp_transformation D.hom D.isNatural_hom

/-- The transformation ends at the configurations of the products. -/
theorem ι₁_toSpaces : ι₁ ≫ D.toSpaces = L.toSpaces :=
  CoherentNerve.ι₁_comp_transformation D.hom D.isNatural_hom

/-- The transformation lies over the pointed finite sets. -/
theorem toSpaces_comp_proj : D.toSpaces ≫ SpacesTimes.proj = fst _ _ ≫ (Mfld2Op.{0} s).2 := by
  ext m T
  obtain ⟨S, τ⟩ := T
  change CoherentNerve.toNerveApp SpaceFamily.isConstantOnEdges_indexFunctor m.unop.len
    (CoherentNerve.transformationDiagram D.hom D.isNatural_hom S
      (stdSimplex.asOrderHom τ)).toFunctor =
      CoherentNerve.toNerveApp (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) m.unop.len S
  unfold CoherentNerve.toNerveApp
  refine congrArg (CoherentNerve.up m.unop.len ⋙ ·)
    (CategoryTheory.Functor.hext (fun i => congrArg FinPtd.of (card_endValue _ _))
      fun i j hij => ?_)
  refine (heq_of_eq (congrArg SpaceFamily.indexFunctor.map
    (CoherentNerve.underlying_map _ _))).trans (HEq.trans ?_ (heq_of_eq
      (congrArg (OperadicNerve.Fam.indexFunctor _ _).map (CoherentNerve.underlying_map _ _)).symm))
  exact D.index_endApp _ _ _ _

/-- A decay is a functor from surfaces to arrows of spaces. -/
theorem exists_toArrows :
    ∃ F : (Mfld2Op.{0} s).1 ⟶ SpaceArrows, strongMaps.family F = (β_ _ _).hom ≫ D.toSpaces ∧
      F ≫ SpaceArrows.proj = (Mfld2Op.{0} s).2 ∧
      F ≫ strongMaps.eval _ _ (stdSimplex.obj₀Equiv.symm 0) = K.toSpaces ∧
      F ≫ strongMaps.eval _ _ (stdSimplex.obj₀Equiv.symm 1) = L.toSpaces := by
  obtain ⟨F, h, h', ha⟩ := strongMaps.exists_hom (d := 𝟙 _) (p := SpacesTimes.proj)
    (stdSimplex.obj₀Equiv.symm 0) ((β_ Δ[1] (Mfld2Op.{0} s).1).hom ≫ D.toSpaces) (Mfld2Op.{0} s).2
    (by rw [Category.assoc, toSpaces_comp_proj]; rfl)
    (fun v => lift (𝟙 _) (SSet.const v) ≫ D.toSpaces) fun v => rfl
  exact ⟨F, h, h', (ha _).trans D.ι₀_toSpaces, (ha _).trans D.ι₁_toSpaces⟩

end FactorizationHomology.ParticleKind.Decay

end
