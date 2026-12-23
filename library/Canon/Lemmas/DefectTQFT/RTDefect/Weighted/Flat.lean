/-
Weighted defect bordisms that carry the Lagrangian subspaces of their ends onto each other.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.FunctorTheory
import Canon.Lemmas.DefectTQFT.RTDefect.Weighted.Category
import Canon.Lemmas.FurtherTheory.RTDefect.Category.Unions

/-!
# Flat weighted bordisms and disjoint unions

A weighted defect bordism is flat when its weight is zero and it carries the Lagrangian subspaces
of its two ends onto each other.  Its composites have the sum of the weights.  The cylinders that
rebracket or exchange the summands of a disjoint union or remove an empty one are flat.

## Main definitions and results

* `DefectTQFT.RTDefect.WeightedBordism.tensor`: disjoint unions.
* `DefectTQFT.RTDefect.WeightedBordism.IsFlat`.
* `DefectTQFT.RTDefect.IsFlatHom`: the classes of flat bordisms, with the structure maps of
  disjoint unions.
-/

open CategoryTheory MonoidalCategory LinearMap.BilinForm FieldTheoryResults.RTDefect FurtherTheory.RTDefect
  AlgebraicTopology BordismB
open scoped Manifold ContDiff

noncomputable section

universe u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3} {R S S' S'' T T' T'' U : DefectSurface D} {N : ℕ}

namespace WeightedBordism

/-- The disjoint union of two weighted defect bordisms: that of the bordisms, with the sum of the
weights. -/
def tensor (f : WeightedBordism S S' N) (g : WeightedBordism T T' N) :
    WeightedBordism (sumSurface S T) (sumSurface S' T') N where
  bordism := f.bordism ⊗ₘ g.bordism
  weight := f.weight + g.weight
  exists_toHom_eq := by
    obtain ⟨M, rfl⟩ := f.exists_toWeighted_eq
    obtain ⟨M', rfl⟩ := g.exists_toWeighted_eq
    exact ⟨sumCobordism M M', rfl⟩

/-- The pair of a disjoint union is the disjoint union of the pairs. -/
theorem tensor_toWeighted (M : DefectCobordism S S') (M' : DefectCobordism T T') :
    (M.toWeighted N).tensor (M'.toWeighted N) = (sumCobordism M M').toWeighted N :=
  WeightedBordism.ext rfl (Int.cast_add M.weight M'.weight).symm

theorem push_tensor (f : WeightedBordism S S' N) (g : WeightedBordism T T' N) :
    (f.tensor g).push = sumLagrangian f.push g.push := by
  obtain ⟨M, rfl⟩ := f.exists_toWeighted_eq
  obtain ⟨M', rfl⟩ := g.exists_toWeighted_eq
  rw [tensor_toWeighted, push_toWeighted, push_toWeighted, push_toWeighted]
  exact map_comap_map_inEnd_sum M.toBordismB M'.toBordismB S.lagrangian T.lagrangian

theorem pull_tensor (f : WeightedBordism S S' N) (g : WeightedBordism T T' N) :
    (f.tensor g).pull = sumLagrangian f.pull g.pull := by
  obtain ⟨M, rfl⟩ := f.exists_toWeighted_eq
  obtain ⟨M', rfl⟩ := g.exists_toWeighted_eq
  rw [tensor_toWeighted, pull_toWeighted, pull_toWeighted, pull_toWeighted]
  exact map_comap_map_outEnd_sum M.toBordismB M'.toBordismB S'.lagrangian T'.lagrangian

/-- Disjoint unions respect composition. -/
theorem tensor_comp_tensor (f : WeightedBordism S S' N) (g : WeightedBordism T T' N)
    (f' : WeightedBordism S' S'' N) (g' : WeightedBordism T' T'' N) :
    (f.tensor g).comp (f'.tensor g') = (f.comp f').tensor (g.comp g') := by
  refine WeightedBordism.ext (tensorHom_comp_tensorHom _ _ _ _) ?_
  have := singularCohomologyB.finite_one_of_compactSpace (R := ℝ) (A := ℝ) (𝓡 2) S'.surface.carrier
  have := singularCohomologyB.finite_one_of_compactSpace (R := ℝ) (A := ℝ) (𝓡 2) T'.surface.carrier
  have e : surfaceIntersectionForm (S'.surface.sum T'.surface) = singularCohomologyB.sumForm
      (surfaceIntersectionForm S'.surface) (surfaceIntersectionForm T'.surface) :=
    (isCupPairing_surfaceIntersectionForm _).eq (k := 1)
      ((isCupPairing_surfaceIntersectionForm S'.surface).sumForm
        (isCupPairing_surfaceIntersectionForm T'.surface))
  have h : (surfaceIntersectionForm (S'.surface.sum T'.surface)).maslovIndexB (f.tensor g).push
      (sumLagrangian S'.lagrangian T'.lagrangian) (f'.tensor g').pull =
      (surfaceIntersectionForm S'.surface).maslovIndexB f.push S'.lagrangian f'.pull +
        (surfaceIntersectionForm T'.surface).maslovIndexB g.push T'.lagrangian g'.pull := by
    rw [push_tensor, pull_tensor, e]
    exact maslovIndex_sumForm_sumLagrangian _ _ _ _ _ _ _ _
  refine (congrArg (fun z : ℤ => (f.weight + g.weight) + (f'.weight + g'.weight) - (z : ZMod N))
    h).trans ?_
  show _ = (f.weight + f'.weight - _) + (g.weight + g'.weight - _)
  push_cast
  ring

/-- The weight is zero and the bordism carries the Lagrangian subspaces of its ends onto each
other. -/
structure IsFlat (f : WeightedBordism S T N) : Prop where
  weight_eq : f.weight = 0
  push_eq : f.push = T.lagrangian
  pull_eq : f.pull = S.lagrangian

/-- A flat weighted bordism is determined by its class. -/
theorem IsFlat.eq {f g : WeightedBordism S T N} (hf : f.IsFlat) (hg : g.IsFlat)
    (h : f.bordism = g.bordism) : f = g :=
  WeightedBordism.ext h (hf.weight_eq.trans hg.weight_eq.symm)

theorem isFlat_id (S : DefectSurface D) : (id S N).IsFlat :=
  ⟨rfl, push_id S, pull_id S⟩

theorem IsFlat.comp {f : WeightedBordism S T N} {g : WeightedBordism T U N} (hf : f.IsFlat)
    (hg : g.IsFlat) : (f.comp g).IsFlat := by
  refine ⟨by rw [comp_weight_of_push g hf.push_eq, hf.weight_eq, hg.weight_eq, add_zero],
    ?_, ?_⟩ <;>
    obtain ⟨M, rfl⟩ := f.exists_toWeighted_eq <;> obtain ⟨M', rfl⟩ := g.exists_toWeighted_eq <;>
    obtain ⟨X, hX⟩ := FurtherTheory.RTDefect.exists_isGluing M M' <;>
    rw [comp_toWeighted hX] <;> obtain ⟨⟨_, _, hj, -⟩, -⟩ := hX
  · rw [push_toWeighted, hj.pushLagrangian_eq, ← push_toWeighted (N := N), hf.push_eq,
      ← push_toWeighted (N := N), hg.push_eq]
  · rw [pull_toWeighted, hj.pullLagrangian_eq, ← pull_toWeighted (N := N), hg.pull_eq,
      ← pull_toWeighted (N := N), hf.pull_eq]

theorem IsFlat.tensor {f : WeightedBordism S S' N} {g : WeightedBordism T T' N} (hf : f.IsFlat)
    (hg : g.IsFlat) : (f.tensor g).IsFlat where
  weight_eq := by
    show f.weight + g.weight = 0
    rw [hf.weight_eq, hg.weight_eq, add_zero]
  push_eq := by
    rw [push_tensor, hf.push_eq, hg.push_eq]
    rfl
  pull_eq := by
    rw [pull_tensor, hf.pull_eq, hg.pull_eq]
    rfl

end WeightedBordism

/-- Some defect cobordism of the class `φ` carries the Lagrangian subspaces of its ends onto each
other. -/
def IsFlatHom (φ : S.shape ⟶ T.shape) : Prop :=
  ∃ M : DefectCobordism S T, M.shape.toHom = φ ∧
    M.toBordismB.pushLagrangian S.lagrangian = T.lagrangian ∧
      M.toBordismB.pullLagrangian T.lagrangian = S.lagrangian

namespace IsFlatHom

/-- The class with the weight zero. -/
def weighted {φ : S.shape ⟶ T.shape} (h : IsFlatHom φ) (N : ℕ) : WeightedBordism S T N :=
  ⟨φ, 0, h.imp fun _ h => h.1⟩

theorem isFlat_weighted {φ : S.shape ⟶ T.shape} (h : IsFlatHom φ) : (h.weighted N).IsFlat := by
  obtain ⟨M, hM, hp, hq⟩ := id h
  refine ⟨rfl, ?_, ?_⟩
  · exact (pushLagrangian_eq_of_toHom_eq
      ((h.weighted N).exists_toHom_eq.choose_spec.trans hM.symm) _).trans hp
  · exact (pullLagrangian_eq_of_toHom_eq
      ((h.weighted N).exists_toHom_eq.choose_spec.trans hM.symm) _).trans hq

theorem of_isFlat {f : WeightedBordism S T N} (h : f.IsFlat) : IsFlatHom f.bordism := by
  obtain ⟨M, rfl⟩ := f.exists_toWeighted_eq
  exact ⟨M, rfl, (WeightedBordism.push_toWeighted M).symm.trans h.push_eq,
    (WeightedBordism.pull_toWeighted M).symm.trans h.pull_eq⟩

theorem comp {φ : S.shape ⟶ T.shape} {ψ : T.shape ⟶ U.shape} (h : IsFlatHom φ)
    (h' : IsFlatHom ψ) : IsFlatHom (φ ≫ ψ) :=
  of_isFlat ((h.isFlat_weighted (N := 0)).comp h'.isFlat_weighted)

/-- Pulling a class back along two maps. -/
theorem map_map {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (c : singularCohomologyB ℝ Z ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 f (singularCohomologyB.map ℝ ℝ 1 g c) =
      singularCohomologyB.map ℝ ℝ 1 (g.comp f) c :=
  (LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1 g f) c).symm

/-- A renaming of vertices along a diffeomorphism that carries one Lagrangian subspace onto the
other. -/
theorem renameHom {f : ℕ → ℕ} (hf : Set.InjOn f S.shape.complex.vertices)
    (hN : T.shape.complex = S.shape.complex.map f)
    (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hg : S.surface.orientation.Preserves T.surface.orientation g) (h : Renames S T f g)
    (hL : T.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g.symm, g.symm.continuous⟩) =
      S.lagrangian) : IsFlatHom (DefectObj.renameHom f hf hN) := by
  obtain ⟨A, hA, hB⟩ := exists_renamingCylinder S T f hf hN g hg h
  refine ⟨A, hA.toHom_eq hf hN, ?_, ?_⟩ <;> rw [hB]
  · change (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (cylinder S.surface).inEnd)).map
      (singularCohomologyB.map ℝ ℝ 1
        ((cylinder S.surface).outEnd.comp ⟨g.symm, g.symm.continuous⟩)) = _
    rw [singularCohomologyB.map_comp, Submodule.map_comp, map_comap_map_inEnd_cylinder, ← hL]
    exact Submodule.map_comap_eq_of_surjective
      (CGP.surjective_map_of_leftInverse _ ⟨g, g.continuous⟩ g.apply_symm_apply) _
  · change (T.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      ((cylinder S.surface).outEnd.comp ⟨g.symm, g.symm.continuous⟩))).map
        (singularCohomologyB.map ℝ ℝ 1 (cylinder S.surface).inEnd) = _
    rw [singularCohomologyB.map_comp, Submodule.comap_comp, map_comap_map_outEnd_cylinder, hL]

/-- The inverse renaming. -/
theorem renameHom_symm {f f' : ℕ → ℕ} (hf : Set.InjOn f S.shape.complex.vertices)
    (hN : T.shape.complex = S.shape.complex.map f)
    (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hg : S.surface.orientation.Preserves T.surface.orientation g) (h : Renames S T f g)
    (hL : T.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g.symm, g.symm.continuous⟩) =
      S.lagrangian) (hf' : Set.InjOn f' T.shape.complex.vertices)
    (hN' : S.shape.complex = T.shape.complex.map f')
    (hff' : ∀ v ∈ S.shape.complex.vertices, f' (f v) = v) :
    IsFlatHom (DefectObj.renameHom f' hf' hN') := by
  refine renameHom hf' hN' g.symm (preserves_symm g hg)
    (Renames.symm (g := g.toEquiv) h hf hN hff') ?_
  ext c
  rw [← hL]
  refine iff_of_eq (congrArg (· ∈ T.lagrangian) ((map_map _ _ c).trans ?_))
  have e : (⟨g.symm.symm, g.symm.symm.continuous⟩ : C(S.surface.carrier, T.surface.carrier)).comp
      ⟨g.symm, g.symm.continuous⟩ = ContinuousMap.id _ := ContinuousMap.ext g.apply_symm_apply
  rw [e, singularCohomologyB.map_id, LinearMap.id_apply]

/-- The exchange of the summands of a disjoint union. -/
theorem braiding (S T : DefectSurface D) : IsFlatHom (S := sumSurface S T) (T := sumSurface T S)
    (β_ S.shape T.shape).hom := by
  refine renameHom (S := sumSurface S T) (T := sumSurface T S) injective_swapRename.injOn
    (DefectObj.complex_swap _ _) (ClosedOrientedManifold.sumComm S.surface T.surface)
    (ClosedOrientedManifold.preserves_sumComm _ _) (renames_swap S T) ?_
  ext c
  refine (and_congr ?_ ?_).trans and_comm
  · exact iff_of_eq (congrArg (· ∈ T.lagrangian) (map_map _ _ c))
  · exact iff_of_eq (congrArg (· ∈ S.lagrangian) (map_map _ _ c))

/-- The subspace of a surface and that of its disjoint union with the empty surface. -/
theorem comap_sumEmpty (S : DefectSurface D) :
    S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      ⟨(ClosedOrientedManifold.sumEmpty S.surface).symm,
        (ClosedOrientedManifold.sumEmpty S.surface).symm.continuous⟩) =
      (sumSurface S (emptyDefectSurface D)).lagrangian := by
  have : Subsingleton (singularCohomologyB ℝ ExtendedSurface.empty.surface.carrier ℝ 1) := by
    have := isEmpty_singularSimplex (X := ExtendedSurface.empty.surface.carrier) 1
    unfold singularCohomologyB
    infer_instance
  have h0 : ∀ (L : Submodule ℝ (singularCohomologyB ℝ ExtendedSurface.empty.surface.carrier ℝ 1)) x,
      x ∈ L := fun L x => Subsingleton.elim 0 x ▸ L.zero_mem
  ext c
  exact ⟨fun h => ⟨h, Submodule.mem_comap.2 (h0 _ _)⟩, fun h => h.1⟩

/-- The removal of an empty second summand. -/
theorem rightUnitor (S : DefectSurface D) :
    IsFlatHom (S := sumSurface S (emptyDefectSurface D)) (T := S) (ρ_ S.shape).hom :=
  renameHom (S := sumSurface S (emptyDefectSurface D)) (T := S)
    (DefectObj.injOn_half_tensorEmpty S.shape) (DefectObj.complex_half_tensorEmpty S.shape)
    (ClosedOrientedManifold.sumEmpty S.surface) (ClosedOrientedManifold.preserves_sumEmpty _)
    (renames_half S) (comap_sumEmpty S)

/-- The addition of an empty second summand. -/
theorem rightUnitor_inv (S : DefectSurface D) :
    IsFlatHom (S := S) (T := sumSurface S (emptyDefectSurface D)) (ρ_ S.shape).inv :=
  renameHom_symm (S := sumSurface S (emptyDefectSurface D)) (T := S)
    (DefectObj.injOn_half_tensorEmpty S.shape) (DefectObj.complex_half_tensorEmpty S.shape)
    (ClosedOrientedManifold.sumEmpty S.surface) (ClosedOrientedManifold.preserves_sumEmpty _)
    (renames_half S) (comap_sumEmpty S) (injOn_two_mul _) (DefectObj.complex_tensor_empty S.shape)
    (DefectObj.half_inverse_right S.shape)

/-- The subspaces of three summands in the two bracketings. -/
theorem comap_sumAssoc (R S T : DefectSurface D) :
    (sumSurface R (sumSurface S T)).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      ⟨(ClosedOrientedManifold.sumAssoc R.surface S.surface T.surface).symm,
        (ClosedOrientedManifold.sumAssoc R.surface S.surface T.surface).symm.continuous⟩) =
      (sumSurface (sumSurface R S) T).lagrangian := by
  ext c
  refine (and_congr ?_ (and_congr ?_ ?_)).trans and_assoc.symm
  · exact iff_of_eq (congrArg (· ∈ R.lagrangian) ((map_map _ _ c).trans (map_map
      (ContinuousMap.sumInl : C(R.surface.carrier, R.surface.carrier ⊕ S.surface.carrier))
      (ContinuousMap.sumInl (Y := T.surface.carrier)) c).symm))
  · exact iff_of_eq (congrArg (· ∈ S.lagrangian) ((map_map _ _ _).trans ((map_map _ _ c).trans
      (map_map (ContinuousMap.sumInr : C(S.surface.carrier, R.surface.carrier ⊕ S.surface.carrier))
        (ContinuousMap.sumInl (Y := T.surface.carrier)) c).symm)))
  · exact iff_of_eq (congrArg (· ∈ T.lagrangian) ((map_map _ _ _).trans (map_map _ _ c)))

/-- The rebracketing of three summands. -/
theorem associator (R S T : DefectSurface D) :
    IsFlatHom (S := sumSurface (sumSurface R S) T) (T := sumSurface R (sumSurface S T))
      (α_ R.shape S.shape T.shape).hom :=
  renameHom (S := sumSurface (sumSurface R S) T) (T := sumSurface R (sumSurface S T))
    injective_assocRename.injOn (DefectObj.complex_assoc _ _ _)
    (ClosedOrientedManifold.sumAssoc R.surface S.surface T.surface)
    (ClosedOrientedManifold.preserves_sumAssoc _ _ _) (renames_assoc R S T) (comap_sumAssoc R S T)

/-- The rebracketing back. -/
theorem associator_inv (R S T : DefectSurface D) :
    IsFlatHom (S := sumSurface R (sumSurface S T)) (T := sumSurface (sumSurface R S) T)
      (α_ R.shape S.shape T.shape).inv :=
  renameHom_symm (S := sumSurface (sumSurface R S) T) (T := sumSurface R (sumSurface S T))
    injective_assocRename.injOn (DefectObj.complex_assoc _ _ _)
    (ClosedOrientedManifold.sumAssoc R.surface S.surface T.surface)
    (ClosedOrientedManifold.preserves_sumAssoc _ _ _) (renames_assoc R S T) (comap_sumAssoc R S T)
    (DefectObj.injOn_assocRenameInv _ _ _) (DefectObj.complex_assocInv _ _ _)
    fun v _ => assocRenameInv_assocRename v

end IsFlatHom

end DefectTQFT.RTDefect

end
