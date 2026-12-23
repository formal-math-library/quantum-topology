import Canon.FactorizationHomology.Models.Push
import Canon.Lemmas.InfinityCat.CoherentChains

/-!
# The morphism to the disjoint unions is strictly coCartesian

For a finite family `X` of manifolds and a map of pointed sets `α`, the morphism from `X` to
the family `push X α` of the disjoint unions of its members along `α` is strictly coCartesian
for the functor to pointed finite sets: a continuous family of morphisms out of `X` whose index
map is `β ∘ α` is the composite of this morphism and a unique continuous family of morphisms
out of `push X α` with index map `β`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace FactorizationHomology

namespace MfldOp.Fam

variable {n : ℕ}

/-- The continuous family of morphisms of families, parametrised by the topological simplex,
that a simplex of a mapping object of the simplicial category of families is. -/
noncomputable def simplexMap {X Y : MfldOp.Fam.{u} n} {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) : C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y) :=
  TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d x

/-- A simplex of a mapping object is determined by its continuous family of morphisms. -/
theorem simplexMap_injective {X Y : MfldOp.Fam.{u} n} {d : SimplexCategoryᵒᵖ} :
    Function.Injective (simplexMap : (sHom X Y).obj d → _) :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).injective

/-- The family of the composite of two simplices of mapping objects is the pointwise composite
of their families. -/
theorem simplexMap_sComp {X Y Z : MfldOp.Fam.{u} n} {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) (y : (sHom Y Z).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    simplexMap (CoherentNerve.sComp x y) t = simplexMap x t ≫ simplexMap y t := by
  have hc : sHomComp X Y Z = Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)) ≫ TopCat.toSSet.map (eComp TopCat X Y Z) := rfl
  set w := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z))).app d
    (x, y) with hw
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = x :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = y :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  change simplexMap ((sHomComp X Y Z).app d (x, y)) t = _
  rw [hc]
  change (eComp TopCat X Y Z) (TopCat.toSSetObjEquiv _ d w t) = _
  rw [← h1, ← h2]
  rfl

/-- The family of the constant simplex at a morphism is constant. -/
theorem simplexMap_constSimplex {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    simplexMap (CoherentNerve.constSimplex f d) t = f := by
  unfold CoherentNerve.constSimplex
  rw [homEquiv'_eq]
  rfl

/-- A simplex of a mapping object lies over a map `γ` of pointed sets, for the functor to
pointed finite sets, exactly when every morphism of its family has the index map `γ`: the
index map is locally constant and the simplex is connected. -/
theorem over_indexFunctor_iff {X Y : MfldOp.Fam.{u} n}
    (γ : (indexFunctor.{u} n).obj X ⟶ (indexFunctor.{u} n).obj Y) {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) :
    CoherentNerve.Over (indexFunctor.{u} n) γ x ↔ ∀ t, Hom.index (simplexMap x t) = γ := by
  have hv : ∀ i : Fin (d.unop.len + 1),
      (indexFunctor.{u} n).map ((homEquiv' X Y).symm
        ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) =
      Hom.index (simplexMap x (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop i) default)) :=
    fun i => by
      rw [homEquiv'_symm_eq]
      rfl
  constructor
  · intro h t
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
    have hloc : IsLocallyConstant fun t => Hom.index (simplexMap x t) :=
      (isLocallyConstant_hom_index X Y).comp_continuous (simplexMap x).continuous
    rw [hloc.apply_eq_of_preconnectedSpace t
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop 0) default), ← hv 0]
    exact h 0
  · intro h i
    rw [hv i]
    exact h _

/-- A morphism out of `push X α` is determined by its composite with the morphism from `X`:
its map of pointed disjoint unions is the map of the composite after the map back to `X`. -/
theorem map_eq_of_pushHom_comp_eq (X : MfldOp.Fam.{u} n) {l : ℕ}
    (α : Fin X.1 → Option (Fin l)) {Z : MfldOp.Fam.{u} n} {g' : push X α ⟶ Z} {g : X ⟶ Z}
    (h : pushHom X α ≫ g' = g) : Hom.map g' = (Hom.map g).comp (pullMap X α) := by
  refine ContinuousMap.ext fun q => ?_
  rw [← h]
  change Hom.map g' q = Hom.map g' (pushMap X α (pullMap X α q))
  rw [pushMap_pullMap]

/-- The morphism from a family to the family of the disjoint unions of its members along a map
of pointed sets is strictly coCartesian for the functor to pointed finite sets. -/
theorem isStrictlyCoCartesian_pushHom (X : MfldOp.Fam.{u} n) {l : ℕ}
    (α : Fin X.1 → Option (Fin l)) :
    CoherentNerve.IsStrictlyCoCartesian (indexFunctor.{u} n) (pushHom X α) := by
  intro Z β d x hx
  have hidx : ∀ t i, Hom.index (simplexMap x t) i = (α i).bind β := fun t i =>
    congrFun ((over_indexFunctor_iff _ x).1 hx t) i
  choose F hF hFuniq using fun t =>
    existsUnique_pushHom_comp_eq X α β (simplexMap x t) (hidx t)
  have hmap : (fun t => (F t).1.2) =
      fun t => (Hom.map (simplexMap x t)).comp (pullMap X α) :=
    funext fun t => map_eq_of_pushHom_comp_eq X α (hF t).2
  have hcont : Continuous F := by
    refine continuous_hom_of ?_ ?_
    · rw [hmap]
      exact (ContinuousMap.continuous_precomp (pullMap X α)).comp
        ((continuous_hom_map X Z).comp (simplexMap x).continuous)
    · have : (fun t => (F t).1.1) = fun _ => β := funext fun t => (hF t).1
      rw [this]
      exact IsLocallyConstant.const β
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (push X α ⟶ Z)) d).symm ⟨F, hcont⟩, ⟨?_, ?_⟩, ?_⟩
  · refine (over_indexFunctor_iff β _).2 fun t => ?_
    change Hom.index ((TopCat.toSSetObjEquiv (TopCat.of (push X α ⟶ Z)) d)
      ((TopCat.toSSetObjEquiv (TopCat.of (push X α ⟶ Z)) d).symm ⟨F, hcont⟩) t) = β
    rw [Equiv.apply_symm_apply]
    exact (hF t).1
  · refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
    rw [simplexMap_sComp, simplexMap_constSimplex]
    change pushHom X α ≫ (TopCat.toSSetObjEquiv (TopCat.of (push X α ⟶ Z)) d)
      ((TopCat.toSSetObjEquiv (TopCat.of (push X α ⟶ Z)) d).symm ⟨F, hcont⟩) t = _
    rw [Equiv.apply_symm_apply]
    exact (hF t).2
  · rintro y ⟨hy1, hy2⟩
    refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
    change simplexMap y t = (TopCat.toSSetObjEquiv (TopCat.of (push X α ⟶ Z)) d)
      ((TopCat.toSSetObjEquiv (TopCat.of (push X α ⟶ Z)) d).symm ⟨F, hcont⟩) t
    rw [Equiv.apply_symm_apply]
    refine hFuniq t _ ⟨(over_indexFunctor_iff β y).1 hy1 t, ?_⟩
    rw [← hy2, simplexMap_sComp, simplexMap_constSimplex]

end MfldOp.Fam

end FactorizationHomology
