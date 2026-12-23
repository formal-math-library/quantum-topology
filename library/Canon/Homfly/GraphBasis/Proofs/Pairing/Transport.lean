/-
A connected decorated surface carried onto a model surface with marks on the upper sheet.
-/
import Canon.DGGPR.GraphFunctor
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.Homfly.GraphBasis.Proofs.Pairing.SheetMarks
import Canon.Lemmas.DGGPR.Universal.GraphCategory
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Connected surfaces as marked models

An orientation-preserving diffeomorphism carries the marked points of a connected decorated
surface, with their vectors, colours and signs, onto any row of as many points of the upper sheet
of the model surface of its genus.  For some Lagrangian subspace of the model it is an isomorphism
of decorated surfaces, which a functor on decorated cobordisms takes to an isomorphism.

## Main results

* `SkeinStructure.GraphBasis.Pairing.exists_surfaceIso_markedSurface`
* `SkeinStructure.GraphBasis.finrank_obj_eq_of_surfaceIso`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

section Functor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- A functor gives isomorphic decorated surfaces spaces of one dimension. -/
theorem finrank_obj_eq_of_surfaceIso (hfun : IsGraphFunctor obj map μ u)
    {S T : DecoratedSurface C} (g : SurfaceIso S T) :
    Module.finrank k (obj S) = Module.finrank k (obj T) := by
  obtain ⟨A, hA⟩ := Quotient.exists_rep (GraphCob.ofIso (S := ⟨S⟩) (T := ⟨T⟩) g)
  obtain ⟨B, hB⟩ := Quotient.exists_rep (GraphCob.ofIso (S := ⟨T⟩) (T := ⟨S⟩) g.symm)
  have hid : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T S),
      GraphCob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M ≫ GraphCob.homMk (S := ⟨T⟩) (T := ⟨S⟩) N =
        𝟙 (⟨S⟩ : GraphCob C) → map M ≫ map N = 𝟙 (obj S) := by
    intro S T M N h
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M N
    obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl S)
    rw [GraphCob.homMk_comp hX, ← GraphCob.ofIso_refl,
      GraphCob.ofIso_eq_homMk (S := ⟨S⟩) (T := ⟨S⟩) _ hI] at h
    rw [← hfun.map_comp M N X hX, hfun.map_congr X I (Quotient.exact h), hfun.map_id S I hI]
  let e : obj S ≅ obj T :=
    { hom := map A
      inv := map B
      hom_inv_id := hid A B (by
        rw [show GraphCob.homMk A = _ from hA, show GraphCob.homMk B = _ from hB]
        exact (GraphCob.isoMk (S := ⟨S⟩) (T := ⟨T⟩) g).hom_inv_id)
      inv_hom_id := hid B A (by
        rw [show GraphCob.homMk A = _ from hA, show GraphCob.homMk B = _ from hB]
        exact (GraphCob.isoMk (S := ⟨S⟩) (T := ⟨T⟩) g).inv_hom_id) }
  exact e.toLinearEquiv.finrank_eq

end Functor

namespace Pairing

variable {C : Type u}

/-- **A connected surface is a marked model.**  For some genus and some numbering of the marked
points, every row of as many points of the upper sheet with one vector, given the colours and
signs of the marked points, makes the model with some Lagrangian subspace isomorphic to the
surface. -/
theorem exists_surfaceIso_markedSurface (S : DecoratedSurface C)
    [ConnectedSpace S.surface.carrier] :
    ∃ (G n : ℕ) (enum : Fin n ↪ MarkedPoint C S.surface), range enum = S.marks ∧
      ∀ (place : Fin n → {q : ℝ × ℝ // q ∈ Model.flat G}) (hplace : Function.Injective place)
        (v : {v : ℝ × ℝ // v ≠ 0}),
        ∃ l : Model.Lagrangian G, Nonempty (SurfaceIso (Model.markedSurface G l place hplace v
          (fun i => ((enum i).colour, (enum i).positive))) S) := by
  obtain ⟨G, e, he⟩ := Model.exists_diffeomorph S.surface
  obtain ⟨n, enum, henum⟩ := S.finite_marks.fin_embedding
  refine ⟨G, n, enum, henum, fun place hplace v => ?_⟩
  let row : Fin n → C × Bool := fun i => ((enum i).colour, (enum i).positive)
  let p : Fin n → MarkedPoint C (Model.surface G) := fun i =>
    Model.sheetMark G (place i) v (row i)
  have hp : Function.Injective fun i => (p i).pt := fun i j h =>
    hplace (Subtype.ext (Model.sheetPoint_injOn G (place i).2 (place j).2 h))
  let a : Fin n → TangentBundle (𝓡 2) (Model.surface G).carrier := fun i => ⟨(p i).pt, (p i).vec⟩
  let b : Fin n → TangentBundle (𝓡 2) (Model.surface G).carrier := fun i =>
    ⟨e (enum i).pt, (MarkedPoint.map e (enum i)).vec⟩
  obtain ⟨f, hf, hfb⟩ := Canon.exists_isCompactlyIsotopicToId_vectors
    (Model.surface G).toOther.orientation (p := a) (q := b) hp
    (fun i j h => enum.injective (S.injOn_pt (henum ▸ mem_range_self i) (henum ▸ mem_range_self j)
      (e.injective h)))
    (fun i => (p i).vec_ne_zero) (fun i => (MarkedPoint.map e (enum i)).vec_ne_zero)
  obtain ⟨φ, rfl⟩ := hf.isIsotopicToIdIn_univ.exists_diffeomorph
  have hφ : (Model.surface G).orientation.Preserves (Model.surface G).orientation φ :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hf.isOrientationPreserving
  obtain ⟨L, hL, g, -⟩ := exists_surfaceIso_withLagrangian
    (S := Model.markedSurface G (Classical.indefiniteDescription _ (exists_isLagrangianB _))
      place hplace v row) (T := S) (φ.trans e.symm)
    (Manifold.Orientation.Preserves.diffeomorph_trans hφ
      (Manifold.Orientation.Preserves.diffeomorph_symm he)) (by
      show MarkedPoint.map (φ.trans e.symm) '' range p = S.marks
      rw [← henum, ← range_comp]
      congr 1
      funext i
      have h1 : φ (p i).pt = e (enum i).pt := (congrArg Bundle.TotalSpace.proj (hfb i)).symm
      have h2 : MarkedPoint.map φ (p i) = MarkedPoint.map e (enum i) :=
        MarkedPoint.ext_of h1 rfl (eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hfb i)).2).symm rfl
      show MarkedPoint.map (φ.trans e.symm) (p i) = enum i
      exact (MarkedPoint.map_trans φ e.symm (p i)).trans
        ((congrArg (MarkedPoint.map e.symm) h2).trans (map_symm_map e (enum i))))
  exact ⟨⟨L, hL⟩, ⟨g⟩⟩

end Pairing

end SkeinStructure.GraphBasis

end
