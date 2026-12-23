import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.Quasicategory.NerveLimit

/-!
# Maps to the nerve of a category over pointed finite sets

For a faithful functor `F` from a category to pointed finite sets, a map to the nerve of the
category is determined by its composite with `F` and its values on vertices.  So a simplicial
set of maps over a fixed map to pointed finite sets is separated by its vertices, and with only
one vertex that vertex is final.

## Main results

* `ChainFactorization.NerveOver.hom_ext`, `ChainFactorization.NerveOver.vertexSeparated`.
* `ChainFactorization.NerveOver.isHomTerminal_of_forall_eq`.
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace ChainFactorization

/-- The map that a vertex of a simplicial set of maps stands for, applied to a vertex. -/
theorem symm_app_apply {A T V : SSet.{u}} (f : T ⟶ (ihom A).obj V) (a : A _⦋0⦌) (t : T _⦋0⦌) :
    ((homVertexEquiv A V).symm (f.app _ t)).app _ a =
      (MonoidalClosed.uncurry f).app _ (a, t) := by
  change (MonoidalClosed.uncurry' ((unitHomEquiv _).symm (f.app _ t))).app _ a = _
  rw [unitHomEquiv_symm_app, MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left]
  exact congrArg (fun z => (MonoidalClosed.uncurry f).app _ (a, z))
    ((unitHomEquiv T).apply_symm_apply t)

namespace NerveOver

variable {C : Type u} [Category.{0} C] (F : C ⥤ FinPtd.{u}) [F.Faithful] {A T : SSet.{u}}

/-- Two maps over the same map to pointed finite sets that agree on vertices are equal. -/
theorem hom_ext {G H : A ⟶ nerve C} (h : G ≫ nerveMap F = H ≫ nerveMap F)
    (hv : ∀ a, G.app (op ⦋0⦌) a = H.app _ a) : G = H := by
  ext Δ p
  let x : ComposableArrows C Δ.unop.len := G.app Δ p
  let y : ComposableArrows C Δ.unop.len := H.app Δ p
  have ho : ∀ i, x.obj i = y.obj i := fun i => by
    let θ : ⦋0⦌ ⟶ Δ.unop := SimplexCategory.const ⦋0⦌ Δ.unop i
    have hG := NatTrans.naturality_apply G θ.op p
    have hH := NatTrans.naturality_apply H θ.op p
    exact congrArg (fun z : ComposableArrows C 0 => z.obj 0)
      ((hG.symm.trans (hv _)).trans hH)
  have hxy : x ⋙ F = y ⋙ F := congrArg (fun φ => φ.app Δ p) h
  refine CategoryTheory.Functor.ext ho fun i j f => F.map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hxy f

variable {π : A ⟶ NFin.{u}} {Q : ((ihom A).obj (nerve C)).Subcomplex}
  (hQ : Q ≤ fibre ((ihom A).map (nerveMap F)) (homVertexEquiv A NFin.{u} π))

include hQ

omit [F.Faithful] in
/-- Maps to a simplicial set of maps over `π` lie over `π`. -/
theorem uncurry_comp_proj (G : T ⟶ (Q : SSet.{u})) :
    MonoidalClosed.uncurry (G ≫ Q.ι) ≫ nerveMap F =
      MonoidalClosed.uncurry (SSet.const (homVertexEquiv A NFin.{u} π) :
        T ⟶ (ihom A).obj NFin.{u}) := by
  rw [← MonoidalClosed.uncurry_natural_right]
  refine congrArg MonoidalClosed.uncurry ?_
  ext Δ t
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (hQ _ (G.app _ t).2)
  refine hφ.symm.trans ?_
  obtain rfl : φ = SimplexCategory.const Δ.unop ⦋0⦌ 0 := Subsingleton.elim _ _
  rfl

/-- A simplicial set of maps over a fixed map is separated by its vertices. -/
theorem vertexSeparated : SSet.NerveLimit.VertexSeparated (Q : SSet.{u}) := by
  intro T G H hGH
  rw [← cancel_mono Q.ι]
  apply MonoidalClosed.uncurry_injective
  refine hom_ext F ((uncurry_comp_proj F hQ G).trans (uncurry_comp_proj F hQ H).symm) ?_
  rintro ⟨a, t⟩
  rw [← symm_app_apply (G ≫ Q.ι) a t, ← symm_app_apply (H ≫ Q.ι) a t]
  exact congrArg (fun z : (Q : SSet.{u}) _⦋0⦌ => ((homVertexEquiv A _).symm z.1).app _ a)
    (hGH t)

/-- The only vertex of such a simplicial set of maps is final. -/
theorem isHomTerminal_of_forall_eq (z : (Q : SSet.{u}) _⦋0⦌) (hz : ∀ v, v = z) :
    IsHomTerminal (Q : SSet.{u}) z := fun v => by
  obtain rfl := hz v
  exact (vertexSeparated F hQ).trivialFibrations_toUnit_homSpace (SSet.const v)
    (SSet.const_app_vertex _ _) (SSet.const_app_vertex _ _)

omit hQ

/-- A simplex of maps over a fixed map restricts to a given map as soon as its vertices do. -/
theorem mem_fibre_pre_of_forall {A' : SSet.{u}} (j : A' ⟶ A) (y : ((ihom A').obj (nerve C)) _⦋0⦌)
    {Δ : SimplexCategoryᵒᵖ} (x : ((ihom A).obj (nerve C)).obj Δ)
    (hx : x ∈ (fibre ((ihom A).map (nerveMap F)) (homVertexEquiv A NFin.{u} π)).obj Δ)
    (hv : ∀ v : ⦋0⦌ ⟶ Δ.unop, ((ihom A).obj (nerve C)).map v.op x ∈
      (fibre ((MonoidalClosed.pre j).app (nerve C)) y).obj _) :
    x ∈ (fibre ((MonoidalClosed.pre j).app (nerve C)) y).obj Δ := by
  let P := (MonoidalClosed.pre j).app (nerve C)
  let b : ((ihom A').obj NFin.{u}) _⦋0⦌ :=
    ((MonoidalClosed.pre j).app NFin.{u}).app _ (homVertexEquiv A NFin.{u} π)
  let Q := fibre ((ihom A').map (nerveMap F)) (homVertexEquiv A' NFin.{u}
    ((homVertexEquiv A' NFin.{u}).symm b))
  have hxQ : P.app Δ x ∈ Q.obj Δ := by
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨φ, ?_⟩
    rw [Equiv.apply_symm_apply]
    refine (NatTrans.naturality_apply ((MonoidalClosed.pre j).app NFin.{u}) φ.op _).symm.trans ?_
    refine (congrArg (((MonoidalClosed.pre j).app NFin.{u}).app Δ) hφ).trans ?_
    exact congrArg (fun χ => χ.app Δ x) ((MonoidalClosed.pre j).naturality (nerveMap F))
  have hvy (θ : ⦋0⦌ ⟶ Δ.unop) : ((ihom A').obj (nerve C)).map θ.op (P.app Δ x) = y := by
    rw [← NatTrans.naturality_apply]
    exact (vertex_mem_fibre_iff _ _ _).1 (hv θ)
  have hy : y ∈ Q.obj _ :=
    (congrArg (· ∈ Q.obj _) (hvy (SimplexCategory.const _ _ 0))).mp (Q.map _ hxQ)
  let s : (Q : SSet.{u}).obj Δ := ⟨P.app Δ x, hxQ⟩
  let t : (Q : SSet.{u}).obj Δ := (Q : SSet.{u}).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ⟨y, hy⟩
  have hst : (yonedaEquiv.symm s : Δ[Δ.unop.len] ⟶ (Q : SSet.{u})) = yonedaEquiv.symm t := by
    refine vertexSeparated F le_rfl _ _ fun v => ?_
    obtain ⟨θ, rfl⟩ : ∃ θ : ⦋0⦌ ⟶ Δ.unop, stdSimplex.objEquiv.symm θ = v :=
      ⟨_, Equiv.symm_apply_apply _ v⟩
    refine Subtype.ext ((hvy θ).trans ?_)
    change y = ((ihom A').obj (nerve C)).map θ.op (((ihom A').obj (nerve C)).map _ y)
    rw [← Functor.map_comp_apply, ← op_comp,
      show θ ≫ SimplexCategory.const Δ.unop ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
      op_id, Functor.map_id_apply]
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const Δ.unop ⦋0⦌ 0, ?_⟩
  exact congrArg Subtype.val (yonedaEquiv.symm.injective hst.symm)

end NerveOver

end ChainFactorization
