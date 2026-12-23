import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization

universe u

namespace SimplexCategory.realizationBifunctor.WideningProbe

open CategoryTheory Simplicial SimplexCategory.Truncated Opposite

/-- The inclusion of `Δ_{≤1}` into Δ is not the identity of Δ: no object of `Δ_{≤1}` is sent to
an object isomorphic to `⦋2⦌`. Yet at that index functor, for the bifunctor fed the truncated
constant simplicial space at a point, its value at `(⦋0⦌, ⦋0⦌)` is a subsingleton, while
its value at `(⦋0⦌, ⦋1⦌)`, the point times the topological `1`-simplex, has two distinct points. -/
theorem truncation_inclusion_one :
    (¬ ∃ k : SimplexCategory.Truncated 1,
        Nonempty ((SimplexCategory.Truncated.inclusion 1).obj k ≅ ⦋2⦌)) ∧
      Subsingleton ((((realizationBifunctor (SimplexCategory.Truncated.inclusion 1)).obj
        ((SimplicialObject.truncation 1).obj
          ((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit.{u + 1})))).obj
            (op ⦋0⦌₁)).obj ⦋0⦌₁) ∧
      ¬ Subsingleton ((((realizationBifunctor (SimplexCategory.Truncated.inclusion 1)).obj
        ((SimplicialObject.truncation 1).obj
          ((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit.{u + 1})))).obj
            (op ⦋0⦌₁)).obj ⦋1⦌₁) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, ⟨e⟩⟩
    have h₁ : 2 ≤ k.obj.len := SimplexCategory.len_le_of_mono e.inv
    have h₂ : k.obj.len ≤ 1 := k.property
    omega
  · change Subsingleton (PUnit.{u + 1} × ULift.{u} (stdSimplex ℝ (Fin 1)))
    infer_instance
  · intro h
    change Subsingleton (PUnit.{u + 1} × ULift.{u} (stdSimplex ℝ (Fin 2))) at h
    obtain ⟨a, b, hab⟩ := exists_pair_ne (stdSimplex ℝ (Fin 2))
    exact hab (congrArg (fun p ↦ p.2.down)
      (Subsingleton.elim (⟨PUnit.unit, ⟨a⟩⟩ : PUnit.{u + 1} × ULift.{u} (stdSimplex ℝ (Fin 2)))
        ⟨PUnit.unit, ⟨b⟩⟩))

open Limits

/-- The levels may be more general than compactly generated Hausdorff spaces (May's setting): at
the constant simplicial space at the Sierpiński space `Prop`
(open sets `∅`, `{True}` and all of `Prop`), which is not Hausdorff, the realization is
homeomorphic to `Prop`, so it has two points that no two disjoint open sets separate. -/
theorem sierpinski_const :
    ¬ T2Space Prop ∧
      Nonempty (SimplicialObject.geometricRealization.obj
        ((SimplicialObject.const TopCat.{0}).obj (TopCat.of Prop)) ≅ TopCat.of Prop) ∧
      ¬ T2Space (SimplicialObject.geometricRealization.obj
        ((SimplicialObject.const TopCat.{0}).obj (TopCat.of Prop))) := by
  have hP : ¬ T2Space Prop := fun h ↦ by
    have hd : Disjoint (nhds True) (nhds False) :=
      t2Space_iff_disjoint_nhds.mp h (show True ≠ False from fun e ↦ e ▸ trivial)
    rw [nhds_false, disjoint_top] at hd
    exact (nhds_neBot (x := True)).ne hd
  have hR : Nonempty (SimplicialObject.geometricRealization.obj
      ((SimplicialObject.const TopCat.{0}).obj (TopCat.of Prop)) ≅ TopCat.of Prop) := by
    let Z := TopCat.of Prop
    let F := (realizationBifunctor (𝟭 SimplexCategory)).obj
      ((Functor.const SimplexCategoryᵒᵖ).obj Z)
    change Nonempty (coend F ≅ Z)
    have hS : Subsingleton (toTop.{0}.obj ⦋0⦌) :=
      ⟨fun ⟨a⟩ ⟨b⟩ ↦ congrArg ULift.up (Subsingleton.elim a b)⟩
    let x0 : toTop.{0}.obj ⦋0⦌ := default
    let r : coend F ⟶ Z := coend.desc (F := F)
      (fun a ↦ CartesianMonoidalCategory.fst Z (toTop.{0}.obj a))
      (fun _ _ _ ↦ by ext p; rfl)
    let s : Z ⟶ coend F := CartesianMonoidalCategory.lift (𝟙 Z)
        (TopCat.ofHom (ContinuousMap.const Z x0)) ≫ coend.ι F ⦋0⦌
    refine ⟨{ hom := r, inv := s, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
    · refine coend.hom_ext fun j ↦ ?_
      simp only [r, s, Category.comp_id]
      erw [coend.ι_desc_assoc]
      ext p
      have h := ConcreteCategory.congr_hom (coend.condition F (isTerminalZero.from j)) p
      change coend.ι F ⦋0⦌ (p.1, x0) = coend.ι F j p
      refine Eq.trans ?_ h.symm
      exact congrArg (fun y ↦ coend.ι F ⦋0⦌ y)
        (Prod.ext rfl (Subsingleton.elim (α := toTop.{0}.obj ⦋0⦌) _ _))
    · simp only [r, s]
      erw [Category.assoc, coend.ι_desc, CartesianMonoidalCategory.lift_fst]
  obtain ⟨e⟩ := hR
  exact ⟨hP, ⟨e⟩, fun h ↦ hP (TopCat.homeoOfIso e).t2Space⟩

end SimplexCategory.realizationBifunctor.WideningProbe
