import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.Bridge.Proofs.FactorizationHomology.Finality.FibreUnit
import Canon.Bridge.Proofs.InfinityCat.Equivalence.OfFullyFaithful

/-!
# Spaces of maps of a coherent nerve

For a simplicial category whose mapping objects are Kan complexes, the mapping object between two
objects maps to the mapping space of the coherent nerve by a weak equivalence.  The cylinder of
this map is explicit: a simplex of maps together with a simplex of the interval goes to the simplex
which reads the maps on the last vertices before the interval is at its end.

## Main definitions

* `SSet.coneSlice.homCylinder`

## Main results

* `SSet.coneSlice.exists_isWeakEquivalence_homSpace`
* `SSet.coneSlice.value_homCylinder_cross`, `SSet.coneSlice.value_homCylinder_of_eq`
-/

universe w v

open CategoryTheory MonoidalCategory Simplicial Opposite
open CategoryTheory.SimplicialNerve.HornFilling (pt mkChain le_of_chain le_of_mem chain_mono)
open Canon.coherentNerve (Chain cube cubeSpace cubeUnit)
open CoherentNerve (sId)

noncomputable section

namespace SSet.coneSlice

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  (x y : (SimplicialNerve C) _⦋0⦌)

/-- A simplex of maps read in the fibre of the slice on the last vertices of chains. -/
def homToFibre : coneSlice.homSpace x y ⟶
    (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x) : SSet.{max w v}) :=
  cubeUnit _ ≫ (fibreIso x y).inv

theorem isWeakEquivalence_homToFibre [KanComplex (coneSlice.homSpace x y)] :
    Canon.IsWeakEquivalence (homToFibre x y) :=
  Canon.coherentNerve.isWeakEquivalence_cubeUnit.comp (.of_isIso _)

/-- The cylinder of a space of maps in the coherent nerve. -/
def homCylinder : Δ[1] ⊗ coneSlice.homSpace x y ⟶ SimplicialNerve C :=
  (β_ _ _).hom ≫
    (homToFibre x y ≫ (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x)).ι) ▷ Δ[1] ≫
      InfinityCat.altSliceOver.slimCocone y

/-- The space of maps is weakly equivalent to the mapping space of the coherent nerve, by the map
with the explicit cylinder. -/
theorem exists_isWeakEquivalence_homSpace
    (hC : ∀ A B : C, KanComplex (SimplicialCategory.sHom A B))
    [KanComplex (coneSlice.homSpace x y)] :
    ∃ φ : coneSlice.homSpace x y ⟶ SSet.homSpace (SimplicialNerve C) x y,
      Canon.IsWeakEquivalence φ ∧ homSpaceCylinder φ = homCylinder x y := by
  have : Quasicategory (SimplicialNerve C) := simplicialNerve_isQuasicategory C hC
  obtain ⟨ψ, hψ, eψ⟩ := InfinityCat.exists_isWeakEquivalence_vertexFibre
    (x := yonedaEquiv.symm x) (InfinityCat.altSliceOver.yonedaEquiv_symm_eq_const x) y
  refine ⟨homToFibre x y ≫ ψ, (isWeakEquivalence_homToFibre x y).comp hψ, ?_⟩
  rw [homCylinder, comp_whiskerRight_assoc, ← eψ, homSpaceCylinder_comp,
    BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc]

variable {x y} {m L : SimplexCategoryᵒᵖ}

theorem collapseMap_of_zero {t : m.unop ⟶ ⦋1⦌} {a : Fin (m.unop.len + 1)}
    (ha : t.toOrderHom a = 0) : (overVertex.collapseMap m.unop t).toOrderHom a = a.castSucc :=
  if_pos ha

theorem collapseMap_of_one {t : m.unop ⟶ ⦋1⦌} {a : Fin (m.unop.len + 1)}
    (ha : t.toOrderHom a = 1) : (overVertex.collapseMap m.unop t).toOrderHom a = Fin.last _ :=
  if_neg (ha ▸ by decide)

/-- The simplex of the cylinder is a degeneracy of the simplex of the slice. -/
theorem homCylinder_app (t : (Δ[1] : SSet.{max w v}).obj m)
    (s : (coneSlice.homSpace x y).obj m) :
    (homCylinder x y).app m (t, s) = (SimplicialNerve C).map
      (overVertex.collapseMap m.unop (stdSimplex.objEquiv t)).op
      (ofCube ((cubeUnit (coneSlice.homSpace x y)).app m s)).1 := by
  show (SimplicialNerve C).map (overVertex.initialFace m.unop).op ((SimplicialNerve C).map
    (overVertex.collapseExtend (stdSimplex.objEquiv t)).op _) = _
  rw [← Functor.map_comp_apply, ← op_comp]
  refine congrArg (fun f ↦ (SimplicialNerve C).map (Quiver.Hom.op f) _) ?_
  ext i : 3
  exact overVertex.collapseExtend_castSucc _ i

/-- The objects of the cylinder. -/
theorem homCylinder_obj (t : (Δ[1] : SSet.{max w v}).obj m)
    (s : (coneSlice.homSpace x y).obj m) (a : Fin (m.unop.len + 1)) :
    ((homCylinder x y).app m (t, s)).obj (pt a) =
      ends (point x) (point y) ((stdSimplex.objEquiv t).toOrderHom a) := by
  rw [homCylinder_app]
  show ends (point x) (point y)
    (endOf ((overVertex.collapseMap m.unop (stdSimplex.objEquiv t)).toOrderHom a)) = _
  rcases Fin.eq_zero_or_eq_succ ((stdSimplex.objEquiv t).toOrderHom a) with h | ⟨j, h⟩
  · rw [collapseMap_of_zero h, endOf_castSucc, h]
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [collapseMap_of_one h, endOf_last, h]
    rfl

/-- On paths on one side the cylinder takes identities. -/
theorem value_homCylinder_of_eq (t : (Δ[1] : SSet.{max w v}).obj m)
    (s : (coneSlice.homSpace x y).obj m) {a b : Fin (m.unop.len + 1)}
    (h : (stdSimplex.objEquiv t).toOrderHom a = (stdSimplex.objEquiv t).toOrderHom b)
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L) :
    value ((homCylinder x y).app m (t, s)) p ≍
      sId (ends (point x) (point y) ((stdSimplex.objEquiv t).toOrderHom a)) L := by
  rw [homCylinder_app]
  rcases Fin.eq_zero_or_eq_succ ((stdSimplex.objEquiv t).toOrderHom a) with ha | ⟨j, ha⟩
  · rw [ha]
    have hb := h.symm.trans ha
    exact endsHom_heq_sId _ ((congrArg endOf (collapseMap_of_zero ha)).trans (endOf_castSucc a))
      ((congrArg endOf (collapseMap_of_zero hb)).trans (endOf_castSucc b)) _
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [ha]
    have hb := h.symm.trans ha
    have key : ∀ {u u' : Fin 2} (_ : u = 1) (_ : u' = 1) (h : u ≤ u')
        (f : (SimplicialCategory.sHom (point x) (point y)).obj L),
        endsHom f u u' h ≍ sId (point y) L := by
      intro u u' hu hu' h f
      subst hu hu'
      rfl
    exact key ((congrArg endOf (collapseMap_of_one ha)).trans (endOf_last _))
      ((congrArg endOf (collapseMap_of_one hb)).trans (endOf_last _)) _ _

/-- On paths across, the cylinder reads the maps on the last vertices before the interval is at
its end. -/
theorem value_homCylinder_cross (t : (Δ[1] : SSet.{max w v}).obj m)
    (s : (coneSlice.homSpace x y).obj m) {a b : Fin (m.unop.len + 1)}
    (ha : (stdSimplex.objEquiv t).toOrderHom a = 0)
    (hb : (stdSimplex.objEquiv t).toOrderHom b = 1)
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L) (g : L.unop ⟶ m.unop)
    (hg : ∀ k, (⟨g.toOrderHom k⟩ : ULift.{v} _) ∈ (p.obj k).I ∧
      (stdSimplex.objEquiv t).toOrderHom (g.toOrderHom k) = 0)
    (hmax : ∀ k c, (⟨c⟩ : ULift.{v} _) ∈ (p.obj k).I →
      (stdSimplex.objEquiv t).toOrderHom c = 0 → c ≤ g.toOrderHom k) :
    value ((homCylinder x y).app m (t, s)) p ≍
      (SimplicialCategory.sHom (point x) (point y)).map g.op s.down := by
  rw [homCylinder_app]
  let φ := (overVertex.collapseMap m.unop (stdSimplex.objEquiv t)).toOrderHom
  let p₁ : SimplicialNerve.HornFilling.Chain.{v} (φ a) (φ b) L :=
    ((SimplicialThickening.functor φ.uliftMap).map (pt a) (pt b)).app L p
  refine (endsHom_heq_of_eq ((congrArg endOf (collapseMap_of_zero ha)).trans (endOf_castSucc a))
    ((congrArg endOf (collapseMap_of_one hb)).trans (endOf_last _)) _).trans ?_
  refine heq_of_eq (congrArg (fun f : L.unop ⟶ m.unop ↦
    (SimplicialCategory.sHom (point x) (point y)).map f.op s.down) ?_)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
  show Chain.top (chainOf.{max w v} p₁) k = g.toOrderHom k
  refine (Chain.top_ofSets _ _ _ k).trans (le_antisymm (Finset.max'_le _ _ _ fun c hc ↦ ?_)
    (Finset.le_max' _ _ ((mem_pathSets (p := p₁)).2 (Or.inr (show ∃ d ∈ (p.obj k).I,
      φ.uliftMap d = ⟨(g.toOrderHom k).castSucc⟩ from
        ⟨⟨g.toOrderHom k⟩, (hg k).1, ULift.ext _ _ (collapseMap_of_zero (hg k).2)⟩)))))
  rcases (mem_pathSets (p := p₁)).1 hc with rfl | ⟨⟨d⟩, hd, e⟩
  · have hφ : φ a = a.castSucc := collapseMap_of_zero ha
    rw [hφ, Fin.lastCases_castSucc]
    exact hmax k a (p.obj k).left ha
  · have e' : φ d = c.castSucc := congrArg ULift.down e
    rcases Fin.eq_zero_or_eq_succ ((stdSimplex.objEquiv t).toOrderHom d) with h | ⟨j, h⟩
    · obtain rfl : d = c := Fin.castSucc_injective _ ((collapseMap_of_zero h).symm.trans e')
      exact hmax k d hd h
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact absurd ((collapseMap_of_one h).symm.trans e') (Fin.castSucc_lt_last c).ne'

end SSet.coneSlice

end
