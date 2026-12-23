import Canon.AlgebraicTopology.Quasicategory.MappingSpace

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

namespace SSet

private abbrev v₁ (i : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

theorem homR_edge_mem :
    stdSimplex.edge 1 0 1 (by decide) ∈ (homR Δ[1] (v₁ 0) (v₁ 1)).obj (op ⦋0⦌) := by
  show _ ∧ _
  decide

theorem homR_edge_not_mem_reversed :
    stdSimplex.edge 1 0 1 (by decide) ∉ (homR Δ[1] (v₁ 1) (v₁ 0)).obj (op ⦋0⦌) := by
  show ¬ (_ ∧ _)
  decide

theorem homR_triangle_mem :
    stdSimplex.triangle 0 0 1 (by decide) (by decide) ∈
      (homR Δ[1] (v₁ 0) (v₁ 1)).obj (op ⦋1⦌) := by
  show _ ∧ _
  decide

theorem homR_triangle_not_mem :
    stdSimplex.triangle 0 1 1 (by decide) (by decide) ∉
      (homR Δ[1] (v₁ 0) (v₁ 1)).obj (op ⦋1⦌) := by
  show ¬ (_ ∧ _)
  decide

theorem homL_edge_mem :
    stdSimplex.edge 1 0 1 (by decide) ∈ (homL Δ[1] (v₁ 0) (v₁ 1)).obj (op ⦋0⦌) := by
  show _ ∧ _
  decide

theorem homL_triangle_mem :
    stdSimplex.triangle 0 1 1 (by decide) (by decide) ∈
      (homL Δ[1] (v₁ 0) (v₁ 1)).obj (op ⦋1⦌) := by
  show _ ∧ _
  decide

theorem homL_triangle_not_mem :
    stdSimplex.triangle 0 0 1 (by decide) (by decide) ∉
      (homL Δ[1] (v₁ 0) (v₁ 1)).obj (op ⦋1⦌) := by
  show ¬ (_ ∧ _)
  decide

private def pinchToBase (P : Over (Δ[1] : SSet.{0})) (n : SimplexCategoryᵒᵖ) :
    (pinchObj P).obj n → (Δ[1] : SSet.{0}).obj n :=
  Quot.lift (Sum.elim (fun a ↦ P.hom.app n a)
      fun e ↦ stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋1⦌ e)) (by
    rintro _ _ ⟨a, e, rfl, rfl, h⟩
    exact (Equiv.eq_symm_apply _).2 h)

theorem collapsedSimplex_basepoints_ne (n : ℕ) (i : Fin n) :
    (Quot.mk _ (.inr 0) : (collapsedSimplex.{0} n i).right _⦋0⦌) ≠ Quot.mk _ (.inr 1) :=
  fun h ↦ absurd (congrArg (pinchToBase _ (op ⦋0⦌)) h) (by change v₁ 0 ≠ v₁ 1; decide)

theorem collapsedSimplex_two_zero_vertices_eq :
    (Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 1)) : (collapsedSimplex.{0} 2 0).right _⦋0⦌) =
      Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 2)) :=
  (Quot.sound ⟨_, 1, rfl, rfl, by decide⟩).trans (Quot.sound ⟨_, 1, rfl, rfl, by decide⟩).symm

theorem collapsedSimplex_two_zero_vertices_ne :
    (Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 0)) : (collapsedSimplex.{0} 2 0).right _⦋0⦌) ≠
      Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 1)) :=
  fun h ↦ absurd (congrArg (pinchToBase _ (op ⦋0⦌)) h) (by decide)

theorem mappingSpace_basepoints_isIso (X : TwicePointed.{0}) :
    IsIso (pullback.snd (eHomWhiskerRight SSet (Under.mk (𝟙 (Δ[0] ⨿ Δ[0] : SSet.{0}))).hom
      X.right) (eHomEquiv SSet X.hom) : mappingSpace (Under.mk (𝟙 _)) X ⟶ _) := by
  have : IsIso (eHomWhiskerRight SSet (Under.mk (𝟙 (Δ[0] ⨿ Δ[0] : SSet.{0}))).hom X.right) := by
    show IsIso (eHomWhiskerRight SSet (𝟙 _) X.right)
    rw [eHomWhiskerRight_id]
    infer_instance
  infer_instance

theorem mappingSpace_vertex_of_hom {A X : TwicePointed.{0}} (g : A ⟶ X) :
    ∃ v : 𝟙_ SSet.{0} ⟶ mappingSpace A X,
      v ≫ pullback.fst (eHomWhiskerRight SSet A.hom X.right) (eHomEquiv SSet X.hom) =
        eHomEquiv SSet g.right :=
  ⟨pullback.lift (eHomEquiv SSet g.right) (𝟙 _) (by
    rw [Category.id_comp, ← Under.w g, eHomEquiv_comp]
    simp only [eHomWhiskerRight, leftUnitor_inv_naturality_assoc, tensorHom_def',
      Category.assoc]), pullback.lift_fst _ _ _⟩

theorem retractionR_vertex_zero :
    (retractionR.{0} ⦋1⦌).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.obj₀Equiv.symm 1 :=
  rfl

theorem retractionR_vertex_one :
    (retractionR.{0} ⦋1⦌).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
      stdSimplex.obj₀Equiv.symm 2 :=
  rfl

theorem retractionL_vertices :
    (retractionL.{0} ⦋1⦌).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.obj₀Equiv.symm 0 ∧
    (retractionL.{0} ⦋1⦌).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
      stdSimplex.obj₀Equiv.symm 2 :=
  ⟨rfl,
    rfl⟩

theorem CR_one_vertices :
    (Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 0)) : (CR.{0}.obj ⦋1⦌).right _⦋0⦌) =
        Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 1)) ∧
      (Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 1)) : (CR.{0}.obj ⦋1⦌).right _⦋0⦌) ≠
        Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 2)) :=
  ⟨(Quot.sound ⟨_, 0, rfl, rfl, by decide⟩).trans (Quot.sound ⟨_, 0, rfl, rfl, by decide⟩).symm,
    fun h ↦ absurd (congrArg (pinchToBase _ (op ⦋0⦌)) h) (by decide)⟩

theorem CL_one_vertices :
    (Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 1)) : (CL.{0}.obj ⦋1⦌).right _⦋0⦌) =
        Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 2)) ∧
      (Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 0)) : (CL.{0}.obj ⦋1⦌).right _⦋0⦌) ≠
        Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 1)) :=
  ⟨(Quot.sound ⟨_, 1, rfl, rfl, by decide⟩).trans (Quot.sound ⟨_, 1, rfl, rfl, by decide⟩).symm,
    fun h ↦ absurd (congrArg (pinchToBase _ (op ⦋0⦌)) h) (by decide)⟩

theorem Ccyl_zero_vertices_ne :
    (Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 0, v₁ 0)) : (Ccyl.{0}.obj ⦋0⦌).right _⦋0⦌) ≠
      Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 0, v₁ 1)) :=
  fun h ↦ absurd (congrArg (pinchToBase _ (op ⦋0⦌)) h) (by change v₁ 0 ≠ v₁ 1; decide)

theorem CR_one_vertex_two_ne_basepoint :
    (Quot.mk _ (.inl (stdSimplex.obj₀Equiv.symm 2)) : (CR.{0}.obj ⦋1⦌).right _⦋0⦌) ≠
      Quot.mk _ (.inr 0) :=
  fun h ↦ absurd (congrArg (pinchToBase _ (op ⦋0⦌)) h) (by decide)

end SSet
