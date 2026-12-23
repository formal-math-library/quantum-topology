import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.MemberSimplices
import Canon.Lemmas.InfinityCat.OperadicNerveMemberEdge
import Canon.Lemmas.InfinityCat.PiLift

/-!
# The operad of presentable quasicategories is symmetric monoidal

The morphisms to the members form, on the fibre over the pointed set with `m` points besides the
base point, transformations over the edges `ρ^i` with coCartesian components, and the functors at
their ends exhibit the fibre as the product of copies of the fibre over one point.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.15.

## Main results

* `InfinityCat.PrLTensor.segal_proj`: the Segal condition.
* `InfinityCat.PrLTensor.isSymmetricMonoidal_proj`: the symmetric monoidal structure, given
  universal maps of two variables and a universal object.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

namespace PresentableFamily

/-- The operation of the morphism to a member is universal. -/
theorem isUniversalHom_memberHom (X : subcategory.{w, u}.Obj) (i : Fin X.1) :
    IsUniversalHom (memberHom X i) := by
  intro k
  let σ : Unit → {q // keepIndex i q = some k} :=
    fun _ => ⟨i, (keepIndex_eq_some_iff i i k).2 rfl⟩
  have hσ : Function.Bijective σ := ⟨fun _ _ _ => rfl,
    fun b => ⟨(), Subtype.ext ((keepIndex_eq_some_iff i b.1 k).1 b.2).symm⟩⟩
  refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_)
    (isUniversalMultilinear_reindex.{w}
      (X := fun q : {q // keepIndex i q = some k} => (X.2 q.1).carrier) hσ)
  exact congrArg piSSetLift (funext fun _ => (CatFamily.operation_homMk
    (X := toCatFamily X) (Y := toCatFamily (single (X.2 i))) (keepIndex i) (fun k => piSSetProj
      (X := fun q : {q // keepIndex i q = some k} => (X.2 q.1).carrier)
      ⟨i, (keepIndex_eq_some_iff i i k).2 rfl⟩) k).symm)

/-- A cylinder on a degenerate edge is the edge of the morphism to a member. -/
theorem cylData_functor_degenerate {m : ℕ}
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      subcategory.{w, u}.Obj) (hS : IsOver m S) (i : Fin m) :
    (cylData (isOver_comap hS (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap) i
        ⟨ULift.down, fun _ _ h => h⟩).functor =
      CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁
        (memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i))) := by
  have h2 : (CoherentNerve.underlying ((SimplicialThickening.functor
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet S)).map
        (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) = 𝟙 (S.obj ⟨⟨0⟩⟩) := by
    rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_functor_map_edgePath]
    exact (congrArg (CoherentNerve.underlying S).map (CoherentNerve.edgePath_self _ _)).trans
      ((CoherentNerve.underlying S).map_id _)
  have key : (CoherentNerve.underlying (cylData (isOver_comap hS
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap) i
        ⟨ULift.down, fun _ _ h => h⟩).functor).map
      (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i) := by
    rw [CoherentNerve.RetractData.underlying_functor_map]
    refine (Category.id_comp _).trans ?_
    exact (congrArg (· ≫ memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i)) h2).trans
      (Category.id_comp _)
  exact (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans
    (congrArg (fun f => CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f)) key)

end PresentableFamily

namespace PrLTensor

open PresentableFamily

/-- The transformation from the fibre over `m` points to the members of one index. -/
def memberTransformation (m : ℕ) (i : Fin m) :
    (fibre proj.{w, u} (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⊗ Δ[1] ⟶ PrLTensor.{w, u} where
  app d := ↾fun x =>
    (cylData (isOver_of_mem_ofSimplex x.1.2) i (OperadicNerve.coord x.2)).functor
  naturality d d' θ := by
    ext x
    exact (CoherentNerve.RetractData.functor_comap
      (cylData (isOver_of_mem_ofSimplex x.1.2) i (OperadicNerve.coord x.2))
      θ.unop.toOrderHom.uliftMap).symm

/-- The transformation starts at the inclusion of the fibre. -/
theorem ι₀_comp_memberTransformation (m : ℕ) (i : Fin m) :
    SSet.ι₀ ≫ memberTransformation.{w, u} m i = (fibre proj (NFin.pt.{u + 1} m)).ι := by
  ext d x
  exact cylData_functor_zero (isOver_of_mem_ofSimplex x.2) i

/-- The transformation ends at the simplices of members. -/
theorem ι₁_comp_memberTransformation_app (m : ℕ) (i : Fin m) {d : SimplexCategoryᵒᵖ}
    (x : (fibre proj.{w, u} (NFin.pt.{u + 1} m) : SSet.{u + 1}).obj d) :
    (SSet.ι₁ ≫ memberTransformation m i).app d x =
      memberSimplex (isOver_of_mem_ofSimplex x.2) i :=
  rfl

/-- The components are the edges of the morphisms to the members. -/
theorem memberTransformation_component (m : ℕ) (i : Fin m)
    (k : (fibre proj.{w, u} (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ memberTransformation m i) =
      (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (memberHom (k.1.obj ⟨⟨0⟩⟩)
          (Fin.cast ((isOver_of_mem_ofSimplex k.2).card ⟨0⟩).symm i))) :=
  cylData_functor_degenerate k.1 (isOver_of_mem_ofSimplex k.2) i

/-- The edge of the morphism to a member lies over `ρ^i`. -/
theorem proj_app_memberHom (x : PresentableFamily.subcategory.{w, u}.Obj) {m : ℕ} (h : x.1 = m)
    (i : Fin m) :
    proj.app (op ⦋1⦌) ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (memberHom x (Fin.cast h.symm i)))) =
      (NFin.rho.{u + 1} m i).edge := by
  subst h
  refine (proj_app_edge_ofNerve _).trans (ComposableArrows.ext₁ rfl rfl ?_)
  change (keepIndex (Fin.cast rfl i) : FinPtd.of.{u + 1} x.1 ⟶ FinPtd.of 1) =
    𝟙 _ ≫ FinPtd.rho.{u + 1} x.1 i ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- The transformation lies over `ρ^i`. -/
theorem memberTransformation_comp_proj (m : ℕ) (i : Fin m) :
    memberTransformation.{w, u} m i ≫ proj =
      snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u + 1} m i).edge := by
  have : (NFin.{u + 1}).IsStrictSegal :=
    inferInstanceAs (nerve FinPtd.{u + 1}).IsStrictSegal
  refine cylinder_hom_ext ?_ ?_ fun k => ?_
  · rw [← Category.assoc, ι₀_comp_memberTransformation, fibre_ι_comp, ι₀_snd_yonedaEquiv_symm,
      (NFin.rho m i).src_eq]
  · ext d x
    refine eq_of_mem_ofSimplex_vertex (NFin.pt 1) ?_ ?_
    · have h := ι₁_comp_memberTransformation_app m i x
      change proj.app d ((SSet.ι₁ ≫ memberTransformation m i).app d x) ∈ _
      rw [h]
      exact mem_ofSimplex_of_isOver (isOver_memberSimplex _ i)
    · rw [ι₁_snd_yonedaEquiv_symm, (NFin.rho m i).tgt_eq]
      exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩
  · rw [← component_eq_app_σ, ← component_eq_app_σ, component_comp,
      memberTransformation_component, component_snd_yonedaEquiv_symm]
    exact proj_app_memberHom _ ((isOver_of_mem_ofSimplex k.2).card ⟨0⟩) i

/-- The functor that takes the member of one index. -/
def memberFunctor (m : ℕ) (i : Fin m) :
    (fibre proj.{w, u} (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⟶ fibre proj.{w, u} (NFin.pt 1) :=
  SSet.Subcomplex.lift (SSet.ι₁ ≫ memberTransformation m i) (range_le_fibre _ _ _ (by
    rw [Category.assoc, memberTransformation_comp_proj, ι₁_snd_yonedaEquiv_symm]
    exact congrArg SSet.const (NFin.rho.{u + 1} m i).tgt_eq))

/-- Taking a member is associated to `ρ^i`. -/
theorem isAssociatedFunctor_memberFunctor (m : ℕ) (i : Fin m) :
    IsAssociatedFunctor proj.{w, u} (NFin.rho m i) (memberFunctor m i) :=
  ⟨memberTransformation m i, ⟨memberTransformation_comp_proj m i, fun k => by
      rw [memberTransformation_component]
      exact isCoCartesianEdge_of_isUniversalHom _ (isUniversalHom_memberHom _ _)⟩,
    ι₀_comp_memberTransformation m i, rfl⟩

/-- The fibre over `m` points is isomorphic to the product of fibres over one point. -/
theorem isIso_pi_lift_memberFunctor (m : ℕ) :
    IsIso (Limits.Pi.lift (memberFunctor.{w, u} m)) := by
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) (fun d z => ?_)
  · exact Subtype.ext (eq_of_memberSimplex_eq (isOver_of_mem_ofSimplex x.2)
      (isOver_of_mem_ofSimplex y.2) fun i => congrArg (fun v => v.1) (h i))
  · obtain ⟨σ, hσ, hτ⟩ := exists_memberSimplex_eq (fun i => (z i).1)
      (fun i => isOver_of_mem_ofSimplex (z i).2)
    exact ⟨⟨σ, mem_ofSimplex_of_isOver hσ⟩, fun i => Subtype.ext (hτ i)⟩

/-- **The Segal condition for the operad of presentable quasicategories.** -/
theorem segal_proj (m : ℕ) :
    ∃ F : Fin m → ((fibre proj.{w, u} (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⟶
        fibre proj.{w, u} (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor proj (NFin.rho m i) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  have : SSet.InnerFibration proj.{w, u} := innerFibration_proj
  have := isIso_pi_lift_memberFunctor.{w, u} m
  exact ⟨memberFunctor m, isAssociatedFunctor_memberFunctor m, isEquivalence_of_isIso _⟩

/-- **The operad of presentable quasicategories is symmetric monoidal**, given universal maps of
two variables and a universal object. -/
theorem isSymmetricMonoidal_proj (hB : HasUniversalBilinearMaps.{w, u})
    (hS : HasUniversalObject.{w, u}) : IsSymmetricMonoidal proj.{w, u} :=
  ⟨isCoCartesianFibration_proj hB hS, segal_proj⟩

end PrLTensor

end InfinityCat
