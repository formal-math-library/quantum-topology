import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.RelativeCylinderLift

/-!
# Homotopies of transformations with fixed ends

Transformations between two maps `x` and `y` to a quasicategory have the homotopy extension
property: a homotopy of transformations that is given on a part and does not move the ends extends.

## Main result

* `ComplementaryLemmas.RelativeMappingSpace.exists_transformation_extension`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas.RelativeMappingSpace

/-- **Homotopy extension for transformations with fixed ends**: when a transformation is homotopic
on a part to another one, relative to the ends, then the other one extends. -/
theorem exists_transformation_extension {M Z : SSet.{u}} [Quasicategory M] (S : Z.Subcomplex)
    {x y : Z ⟶ M} (F₀ : Z ⊗ Δ[1] ⟶ M) (h₀ : ι₀ ≫ F₀ = x) (h₁ : ι₁ ≫ F₀ = y)
    (K : Δ[1] ⊗ ((S : SSet.{u}) ⊗ Δ[1]) ⟶ M)
    (hK₀ : (Δ[1] : SSet.{u}) ◁ ι₀ ≫ K = snd _ _ ≫ S.ι ≫ x)
    (hK₁ : (Δ[1] : SSet.{u}) ◁ ι₁ ≫ K = snd _ _ ≫ S.ι ≫ y)
    (hK : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ K = S.ι ▷ Δ[1] ≫ F₀) :
    ∃ F : Z ⊗ Δ[1] ⟶ M, ι₀ ≫ F = x ∧ ι₁ ≫ F = y ∧
      S.ι ▷ Δ[1] ≫ F = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ K := by
  subst h₀ h₁
  let S' : (Δ[1] ⊗ Z : SSet.{u}).Subcomplex := S.preimage (snd _ _)
  let G : (S' : SSet.{u}) ⊗ Δ[1] ⟶ M :=
    lift (fst _ _ ≫ S'.ι ≫ fst _ _) (lift (fst _ _ ≫ Subcomplex.lift (S'.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2)) (snd _ _)) ≫ K
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S' G (snd _ _ ≫ ι₀ ≫ F₀) (snd _ _ ≫ ι₁ ≫ F₀)
    (by
      ext d ⟨⟨s, z⟩, hz⟩
      exact congrArg (fun φ : Δ[1] ⊗ (S : SSet.{u}) ⟶ M => φ.app d (s, ⟨z, hz⟩)) hK₀)
    (by
      ext d ⟨⟨s, z⟩, hz⟩
      exact congrArg (fun φ : Δ[1] ⊗ (S : SSet.{u}) ⟶ M => φ.app d (s, ⟨z, hz⟩)) hK₁)
  let A : (Z ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let r : Δ[1] ⊗ (Z ⊗ Δ[1]) ⟶ (Δ[1] ⊗ Z) ⊗ Δ[1] :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  have hr : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ A.ι ≫ r) ≤
      S'.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) := by
    rintro d _ ⟨⟨s, ⟨⟨z, t⟩, hz⟩⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 hz)
  obtain ⟨l, hl, hl₀⟩ := InfinityCat.HomInitial.exists_extension_zero A
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ])))
    (Subcomplex.lift _ hr ≫ f) F₀
    (by
      ext d ⟨⟨z, t⟩, hz⟩
      change f.app d ⟨(((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (A : SSet.{u}) ⟶ Δ[1]).app d
        ⟨(z, t), hz⟩, z), t), _⟩ = F₀.app d (z, t)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with h | h
      · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        fin_cases j
        · exact hf₀ d _ rfl
        · exact hf₁ d _ rfl
      · exact (hfG d ⟨(((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (A : SSet.{u}) ⟶ Δ[1]).app d
            ⟨(z, t), hz⟩, z), t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)⟩ h).trans
          (congrArg (fun φ : (S : SSet.{u}) ⊗ Δ[1] ⟶ M => φ.app d (⟨z, h⟩, t)) hK))
    fun m b _ hb => by
      have ht : b.2 0 = 0 := (endpoints_of_notMem_boundary fun h =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))).1
      refine ⟨(ι₀ ≫ F₀).app _ (Z.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1), ?_⟩
      refine (hf₀ _ _ (stdSimplex.ext _ _ fun _ => ht)).trans ?_
      change (ι₀ ≫ F₀).app _ _ = M.σ 0 _
      rw [← SSet.σ_naturality_apply]
      exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (ι₀ ≫ F₀).app _
        (Z.map r.op (Z.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1))) (Subsingleton.elim _ _)
  have key (d : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj d) (b : (A : SSet.{u}).obj d) :
      l.app d (s, b.1) = f.app d ⟨((s, b.1.1), b.1.2),
        (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 b.2)⟩ :=
    congrArg (fun φ : Δ[1] ⊗ (A : SSet.{u}) ⟶ M => φ.app d (s, b)) hl
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l, ?_, ?_, ?_⟩
  · ext d z
    exact (key d _ ⟨(z, endSimplex d 0), mem_unionProd_endSimplex S z 0⟩).trans (hf₀ d _ rfl)
  · ext d z
    exact (key d _ ⟨(z, endSimplex d 1), mem_unionProd_endSimplex S z 1⟩).trans (hf₁ d _ rfl)
  · ext d ⟨⟨z, hz⟩, t⟩
    exact (key d _ ⟨(z, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz)⟩).trans
      (hfG d ⟨((_, z), t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz)⟩ hz)

end ComplementaryLemmas.RelativeMappingSpace
