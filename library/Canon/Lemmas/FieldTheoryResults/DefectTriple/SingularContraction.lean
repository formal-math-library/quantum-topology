/-
Extending maps into singular simplices that lie in a contractible set.
-/
import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.InfinityCat.SingularKan
import Mathlib.Topology.UnitInterval

/-!
# Maps into singular simplices with values in a contracted set

If the values of a map into the singular simplices of a space lie in a set that is deformed to a
point inside the space, the map extends along every monomorphism.

## Main results

* `FieldTheoryResults.DefectTriple.exists_extension_of_contraction`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The last barycentric coordinate of a point of the interval. -/
def intervalCoord : C(stdSimplex ℝ (Fin 2), I) :=
  ⟨fun p => ⟨(p : Fin 2 → ℝ) 1, p.2.1 1,
      le_of_le_of_eq (Finset.single_le_sum (fun i _ => p.2.1 i) (Finset.mem_univ 1)) p.2.2⟩,
    (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)⟩

/-- A point of a simplex in the interval, read as a number. -/
def segmentCoord {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{0}).obj d) :
    C(stdSimplex ℝ (Fin (d.unop.len + 1)), I) :=
  intervalCoord.comp ⟨stdSimplex.map (stdSimplex.objEquiv s).toOrderHom,
    stdSimplex.continuous_map _⟩

/-- The coordinate is natural in the simplex. -/
theorem segmentCoord_map {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (s : (Δ[1] : SSet.{0}).obj d)
    (t : stdSimplex ℝ (Fin (d'.unop.len + 1))) :
    segmentCoord ((Δ[1] : SSet.{0}).map g s) t = segmentCoord s (stdSimplex.map g.unop t) := by
  change intervalCoord (stdSimplex.map (g.unop ≫ stdSimplex.objEquiv s).toOrderHom t) = _
  have hm := stdSimplex.map_comp_apply (S := ℝ) (X := Fin (d'.unop.len + 1))
    (Y := Fin (d.unop.len + 1)) (Z := Fin 2) g.unop.toOrderHom
    (stdSimplex.objEquiv s).toOrderHom t
  exact congrArg intervalCoord hm.symm

/-- On a constant simplex at a vertex the coordinate is that vertex. -/
theorem segmentCoord_const {d : SimplexCategoryᵒᵖ} (i : Fin 2)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    segmentCoord (stdSimplex.const 1 i d) t = intervalCoord (stdSimplex.vertex i) := by
  refine congrArg intervalCoord (Subtype.ext (funext fun j => ?_))
  change (stdSimplex.map (fun _ => i) t : Fin 2 → ℝ) j = (stdSimplex.vertex i : Fin 2 → ℝ) j
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Ne.symm h]

/-- A map into singular simplices with values in a set that the space contracts to a point
extends along a monomorphism. -/
theorem exists_extension_of_contraction {X : TopCat.{0}} (S : Set X) (x₀ : X) (H : C(S × I, X))
    (h₀ : ∀ x : S, H (x, 0) = x.1) (h₁ : ∀ x : S, H (x, 1) = x₀) {A B : SSet.{0}} (i : A ⟶ B)
    [Mono i] (β : A ⟶ TopCat.toSSet.obj X)
    (hβ : ∀ (d : SimplexCategoryᵒᵖ) (a : A.obj d) t, TopCat.toSSetObjEquiv X d (β.app d a) t ∈ S) :
    ∃ τ : B ⟶ TopCat.toSSet.obj X, i ≫ τ = β := by
  let c : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ := 𝟙 _
  let h : A ⊗ Δ[1] ⟶ TopCat.toSSet.obj X :=
    { app := fun d => ↾fun p => (TopCat.toSSetObjEquiv X d).symm
        ⟨fun t => H (⟨TopCat.toSSetObjEquiv X d (β.app d p.1) t, hβ d p.1 t⟩, segmentCoord p.2 t),
          H.continuous.comp (((TopCat.toSSetObjEquiv X d (β.app d p.1)).continuous.subtype_mk
            _).prodMk (segmentCoord p.2).continuous)⟩
      naturality := fun d d' g => by
        ext p
        apply (TopCat.toSSetObjEquiv X d').injective
        ext t
        refine congrArg H (Prod.ext (Subtype.ext ?_) (segmentCoord_map g p.2 t))
        change TopCat.toSSetObjEquiv X d' (β.app d' (A.map g p.1)) t = _
        rw [NatTrans.naturality_apply β g p.1]
        rfl }
  have hval : ∀ (d : SimplexCategoryᵒᵖ) (p : (A ⊗ Δ[1] : SSet.{0}).obj d) t,
      TopCat.toSSetObjEquiv X d (h.app d p) t =
        H (⟨TopCat.toSSetObjEquiv X d (β.app d p.1) t, hβ d p.1 t⟩, segmentCoord p.2 t) :=
    fun d p t => DFunLike.congr_fun ((TopCat.toSSetObjEquiv X d).apply_symm_apply _) t
  have hz : ∀ (d : SimplexCategoryᵒᵖ) t,
      segmentCoord (stdSimplex.const 1 0 d) t = (0 : I) := fun d t =>
    (segmentCoord_const (d := d) 0 t).trans (Subtype.ext (by simp [intervalCoord]))
  have ho : ∀ (d : SimplexCategoryᵒᵖ) t,
      segmentCoord (stdSimplex.const 1 1 d) t = (1 : I) := fun d t =>
    (segmentCoord_const (d := d) 1 t).trans (Subtype.ext (by simp [intervalCoord]))
  have hι₀ : ι₀ ≫ h = β := by
    ext d a
    apply (TopCat.toSSetObjEquiv X d).injective
    ext t
    refine ((hval d (a, stdSimplex.const 1 0 d) t).trans ?_)
    rw [hz, h₀]
    rfl
  have hι₁ : ι₁ ≫ h = toUnit A ≫ SSet.const ((TopCat.toSSetObj₀Equiv (X := X)).symm x₀) := by
    ext d a
    apply (TopCat.toSSetObjEquiv X d).injective
    ext t
    refine ((hval d (a, stdSimplex.const 1 1 d) t).trans ?_)
    rw [ho, h₁]
    rfl
  have H' : SSet.Homotopy β (toUnit A ≫ SSet.const ((TopCat.toSSetObj₀Equiv (X := X)).symm x₀)) :=
    { h := h
      h₀ := hι₀
      h₁ := hι₁
      rel := by
        ext k x
        exact x.1.2.elim }
  exact (SSet.exists_extension_iff_of_homotopy i H').2
    ⟨toUnit B ≫ SSet.const _, by rw [← Category.assoc, toUnit_unique (i ≫ toUnit B) (toUnit A)]⟩

end FieldTheoryResults.DefectTriple
