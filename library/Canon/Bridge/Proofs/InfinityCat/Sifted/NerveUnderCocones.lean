import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeSpaceRestriction
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Cocones under an object in the nerve of a category

The cocones under an object `a` in the nerve of a category are the nerve of the category under
`a`: a chain under `a` gives the homotopy from the constant chain along its structure maps, and a
homotopy from a constant chain is given by its components.

## Main definitions and results

* `SSet.underCocones a`, with `SSet.underCocones_apex` and `SSet.bijective_underCocones`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

variable {I : Type u} [SmallCategory I]

/-- An object, as a point of the nerve. -/
abbrev nervePoint (a : I) : (Δ[0] : SSet.{u}) ⟶ nerve I :=
  yonedaEquiv.symm (nerveEquiv.symm a)

/-- The structure maps of the objects under `a`, from the constant functor at `a`. -/
def underHomTransformation (a : I) : (Functor.const (Under a)).obj a ⟶ Under.forget a where
  app s := s.hom
  naturality _ _ f := (Category.id_comp _).trans (Under.w f).symm

/-- The chains under `a`, as cocones under the point `a`. -/
def underCocones (a : I) : nerve (Under a) ⟶ coconeSpace_o (nervePoint a) :=
  coconeSpace_o.ofCylinder (nerveMap (Under.forget a))
    (snd (Δ[0] : SSet.{u}) (nerve (Under a)) ▷ Δ[1] ≫
      InfinityCat.nerveHomotopy (underHomTransformation a))
    (by
      rw [ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy]
      refine InfinityCat.hom_ext_of_app_one fun z => ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (by rw [ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy])

theorem underCocones_apex (a : I) :
    underCocones a ≫ coconeSpace_o.apex (nervePoint a) = nerveMap (Under.forget a) :=
  rfl

/-- The edge of a cylinder over a vertex of a standard simplex. -/
abbrev coneVerticalEdge {n : ℕ} (i : Fin (n + 1)) : (((Δ[0] : SSet.{u}) ⊗ Δ[n]) ⊗ Δ[1]) _⦋1⦌ :=
  ((((stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) : (Δ[0] : SSet.{u}) _⦋1⦌),
    (Δ[n] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i)) : ((Δ[0] : SSet.{u}) ⊗ Δ[n]) _⦋1⦌),
    yonedaEquiv (𝟙 Δ[1]))

/-- The component of a chain under `a` at a vertex is its structure map there. -/
theorem underCocones_coneVerticalEdge {a : I} {n : ℕ} (s : ComposableArrows (Under a) n)
    (i : Fin (n + 1)) :
    ((underCocones a).app (op ⦋n⦌) s).hom.app (op ⦋1⦌) (coneVerticalEdge i) =
      ComposableArrows.mk₁ (s.obj i).hom := by
  refine Eq.trans ?_ (((InfinityCat.component_eq_app_σ
    (InfinityCat.nerveHomotopy (underHomTransformation a))
    (nerveEquiv.symm (s.obj i))).symm.trans
      (InfinityCat.component_nerveHomotopy (underHomTransformation a) (s.obj i))))
  refine congrArg ((InfinityCat.nerveHomotopy (underHomTransformation a)).app (op ⦋1⦌))
    (Prod.ext ?_ rfl)
  change ((yonedaEquiv (X := nerve (Under a))).symm s).app (op ⦋1⦌)
    ((Δ[n] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i)) = _
  rw [σ_naturality_apply]
  refine congrArg ((nerve (Under a)).σ 0) ?_
  exact ComposableArrows.ext₀ rfl

/-- A chain under `a` is determined by its cocone. -/
theorem injective_underCocones (a : I) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((underCocones a).app m) := by
  obtain ⟨⟨n⟩⟩ := m
  intro (s : ComposableArrows (Under a) n) (t : ComposableArrows (Under a) n) h
  have hf : s ⋙ Under.forget a = t ⋙ Under.forget a :=
    congrArg CoconeSimplex.apex h
  have ho : ∀ i, s.obj i = t.obj i := fun i => by
    have e : ComposableArrows.mk₁ (s.obj i).hom = ComposableArrows.mk₁ (t.obj i).hom :=
      (underCocones_coneVerticalEdge s i).symm.trans
        ((congrArg (fun x : CoconeSimplex (nervePoint a) (op ⦋n⦌) =>
          x.hom.app (op ⦋1⦌) (coneVerticalEdge i)) h).trans (underCocones_coneVerticalEdge t i))
    obtain ⟨_, hr, hh⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 e
    refine StructuredArrow.obj_ext _ _ hr ?_
    exact (congrArg (· ≫ eqToHom hr) hh).trans (by simp)
  refine CategoryTheory.Functor.ext ho fun i j f => ?_
  ext
  have := Functor.congr_hom hf f
  simpa using this

/-- Every cocone under a point comes from a chain under it. -/
theorem surjective_underCocones (a : I) (m : SimplexCategoryᵒᵖ) :
    Function.Surjective ((underCocones a).app m) := by
  obtain ⟨⟨n⟩⟩ := m
  intro (x : CoconeSimplex (nervePoint a) (op ⦋n⦌))
  let c : ComposableArrows I n := x.apex
  let H : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ nerve I :=
    lift (toPt_o _) (𝟙 _) ▷ Δ[1] ≫ x.hom
  have h₀ : ι₀ ≫ H = toPt_o _ ≫ nervePoint a := by
    rw [ι₀_comp_assoc, x.hom_zero, lift_fst_assoc]
  have h₁ : ι₁ ≫ H = yonedaEquiv.symm x.apex := by
    rw [ι₁_comp_assoc, x.hom_one, lift_snd_assoc, Category.id_comp]
  let v : Fin (n + 1) → (Δ[n] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let u : ∀ i, a ⟶ c.obj i := fun i => nerve.homEquiv (InfinityCat.componentEdge H h₀ h₁ (v i))
  have hu : ∀ {i j} (f : i ⟶ j), u i ≫ c.map f = u j := fun {i j} f => by
    let g : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe i j (leOfHom f)
    let e : Edge (v i) (v j) := Edge.mk (stdSimplex.objEquiv.symm g)
      (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
    have key := InfinityCat.homEquiv_map_comp_componentEdge H h₀ h₁ e
    have k₀ : nerve.homEquiv (e.map (toPt_o Δ[n] ≫ nervePoint a)) = 𝟙 a :=
      (Category.id_comp _).trans (Category.comp_id _)
    have k₁ : nerve.homEquiv (e.map (yonedaEquiv.symm x.apex)) = c.map f :=
      (Category.id_comp _).trans ((Category.comp_id _).trans
        (congrArg c.map (Subsingleton.elim _ f)))
    rw [k₀, k₁] at key
    exact key.symm.trans (Category.id_comp (u j))
  let s : ComposableArrows (Under a) n :=
    { obj := fun i => Under.mk (u i)
      map := fun f => Under.homMk (c.map f) (hu f)
      map_id := fun i => Under.UnderMorphism.ext (c.map_id i)
      map_comp := fun f g => Under.UnderMorphism.ext (c.map_comp f g) }
  have hs : s ⋙ Under.forget a = c := rfl
  have : IsIso (lift (toPt_o (Δ[n] : SSet.{u})) (𝟙 _)) :=
    ⟨snd _ _, lift_snd _ _, CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)⟩
  refine ⟨s, CoconeSimplex.ext hs ?_⟩
  have : IsIso (lift (toPt_o (Δ[n] : SSet.{u})) (𝟙 _) ▷ (Δ[1] : SSet.{u})) := inferInstance
  refine (cancel_epi (lift (toPt_o (Δ[n] : SSet.{u})) (𝟙 _) ▷ (Δ[1] : SSet.{u}))).1 ?_
  change _ = H
  refine InfinityCat.cylinder_hom_ext ?_ ?_ fun y => ?_
  · rw [h₀, ι₀_comp_assoc]
    exact (congrArg (lift _ _ ≫ ·) (CoconeSimplex.hom_zero _)).trans (lift_fst_assoc _ _ _)
  · rw [h₁, ι₁_comp_assoc]
    refine (congrArg (lift _ _ ≫ ·) (CoconeSimplex.hom_one _)).trans ?_
    exact (lift_snd_assoc _ _ _).trans ((Category.id_comp _).trans rfl)
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  refine Eq.trans ?_ ((underCocones_coneVerticalEdge s i).trans
    (((nerve.mk₁_homEquiv_apply (InfinityCat.componentEdge H h₀ h₁ (v i))).trans
      (ComposableArrows.mk₁_hom _))))
  refine congrArg (CoconeSimplex.hom ((underCocones a).app (op ⦋n⦌) s) |>.app (op ⦋1⦌)) ?_
  exact Prod.ext (Prod.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) rfl) rfl

/-- **The cocones under an object are the nerve of the category under it.** -/
theorem bijective_underCocones (a : I) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((underCocones a).app m) :=
  ⟨injective_underCocones a m, surjective_underCocones a m⟩

end SSet

end
