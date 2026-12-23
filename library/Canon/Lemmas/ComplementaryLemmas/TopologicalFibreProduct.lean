/-
Homotopy fibre products of topological spaces and of simplicial sets.
-/
import Canon.Lemmas.CobordismProgram.Realization.ProdInterval
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# Homotopy fibre products of topological spaces

The homotopy fibre product of continuous maps `f : X ⟶ Z` and `g : Y ⟶ Z` is the space of triples
`(x, y, p)` of two points and a path `p` in `Z` from `f x` to `g y`.  Its singular complex is the
homotopy fibre product of the singular complexes.

## Main statements

* `Checks.TopologicalSpaces.fibreProduct`: the homotopy fibre product of spaces.
* `Checks.TopologicalSpaces.isIso_comparison`: the singular complex of the homotopy fibre product of
  spaces is that of simplicial sets.
* `Checks.TopologicalSpaces.exists_iso_hoPullback_toSSet`: the same, with the projections.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open CobordismProgram.Realization
open scoped unitInterval

namespace Checks.TopologicalSpaces

variable (Z : TopCat.{u})

/-- The space of paths in `Z`. -/
abbrev paths : TopCat.{u} := TopCat.of C(I, Z)

/-- A family of paths in `Z` is a homotopy in `Z`. -/
noncomputable def homotopyEquiv (K : SSet.{u}) :
    (SSet.toTop.obj (K ⊗ Δ[1]) ⟶ Z) ≃ (SSet.toTop.obj K ⟶ paths Z) where
  toFun h := TopCat.ofHom (h.hom.comp ⟨_, (prodInterval K).symm.continuous⟩).curry
  invFun h := TopCat.ofHom (h.hom.uncurry.comp ⟨_, (prodInterval K).continuous⟩)
  left_inv h := by
    ext q
    exact congrArg h ((prodInterval K).symm_apply_apply q)
  right_inv h := by
    ext p r
    exact congrArg (fun q : SSet.toTop.obj K × I => h q.1 q.2)
      ((prodInterval K).apply_symm_apply (p, r))

/-- Families of paths in the singular complex of `Z` are families of paths in `Z`. -/
noncomputable def pathsEquiv (K : SSet.{u}) :
    (K ⟶ pathSpace (TopCat.toSSet.obj Z)) ≃ (K ⟶ TopCat.toSSet.obj (paths Z)) :=
  (((ihom.adjunction Δ[1]).homEquiv K _).symm.trans (β_ Δ[1] K).homFromEquiv).trans
    ((sSetTopAdj.homEquiv _ _).symm.trans ((homotopyEquiv Z K).trans (sSetTopAdj.homEquiv _ _)))

/-- The correspondence is natural in the parameters. -/
theorem pathsEquiv_comp {K K' : SSet.{u}} (g : K' ⟶ K) (φ : K ⟶ pathSpace (TopCat.toSSet.obj Z)) :
    pathsEquiv Z K' (g ≫ φ) = g ≫ pathsEquiv Z K φ := by
  have h₁ : (β_ Δ[1] K').inv ≫ MonoidalClosed.uncurry (g ≫ φ) =
      (g ▷ Δ[1]) ≫ (β_ Δ[1] K).inv ≫ MonoidalClosed.uncurry φ := by
    rw [MonoidalClosed.uncurry_natural_left, BraidedCategory.braiding_inv_naturality_left_assoc]
  have h₂ (h : SSet.toTop.obj (K ⊗ Δ[1]) ⟶ Z) : homotopyEquiv Z K' (SSet.toTop.map (g ▷ Δ[1]) ≫ h) =
      SSet.toTop.map g ≫ homotopyEquiv Z K h := by
    ext p r
    exact congrArg h (prodInterval_symm_naturality g p r).symm
  change sSetTopAdj.homEquiv _ _ (homotopyEquiv Z K' ((sSetTopAdj.homEquiv _ _).symm
    ((β_ Δ[1] K').inv ≫ MonoidalClosed.uncurry (g ≫ φ)))) = _
  rw [h₁, Adjunction.homEquiv_naturality_left_symm, h₂, Adjunction.homEquiv_naturality_left]
  rfl

/-- Evaluation of paths at a time. -/
def paths.ev (r : I) : paths Z ⟶ Z := TopCat.ofHom ⟨fun γ => γ r, continuous_eval_const r⟩

/-- The correspondence keeps the start of a path. -/
theorem pathsEquiv_start {K : SSet.{u}} (φ : K ⟶ pathSpace (TopCat.toSSet.obj Z)) :
    pathsEquiv Z K φ ≫ TopCat.toSSet.map (paths.ev Z 0) = φ ≫ pathSpace.ev _ 0 := by
  have h (h : SSet.toTop.obj (K ⊗ Δ[1]) ⟶ Z) :
      homotopyEquiv Z K h ≫ paths.ev Z 0 = SSet.toTop.map SSet.ι₀ ≫ h := by
    ext p
    exact congrArg h (prodInterval_symm_zero p)
  refine (Adjunction.homEquiv_naturality_right _ _ _).symm.trans ?_
  refine (congrArg (sSetTopAdj.homEquiv _ _) (h _)).trans ?_
  rw [← Adjunction.homEquiv_naturality_left_symm, Equiv.apply_symm_apply, pathSpace.comp_ev]
  rfl

/-- The correspondence keeps the finish of a path. -/
theorem pathsEquiv_finish {K : SSet.{u}} (φ : K ⟶ pathSpace (TopCat.toSSet.obj Z)) :
    pathsEquiv Z K φ ≫ TopCat.toSSet.map (paths.ev Z 1) = φ ≫ pathSpace.ev _ 1 := by
  have h (h : SSet.toTop.obj (K ⊗ Δ[1]) ⟶ Z) :
      homotopyEquiv Z K h ≫ paths.ev Z 1 = SSet.toTop.map SSet.ι₁ ≫ h := by
    ext p
    exact congrArg h (prodInterval_symm_one p)
  refine (Adjunction.homEquiv_naturality_right _ _ _).symm.trans ?_
  refine (congrArg (sSetTopAdj.homEquiv _ _) (h _)).trans ?_
  rw [← Adjunction.homEquiv_naturality_left_symm, Equiv.apply_symm_apply, pathSpace.comp_ev]
  rfl

variable {X Y Z} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The homotopy fibre product of two continuous maps `f : X ⟶ Z` and `g : Y ⟶ Z`: triples of a
point `x` of `X`, a point `y` of `Y` and a path in `Z` from `f x` to `g y`. -/
def fibreProduct : TopCat.{u} :=
  TopCat.of {t : X × Y × C(I, Z) // t.2.2 0 = f t.1 ∧ t.2.2 1 = g t.2.1}

/-- The point of `X`. -/
def fibreProduct.fst : fibreProduct f g ⟶ X := TopCat.ofHom ⟨fun t => t.1.1, by fun_prop⟩

/-- The point of `Y`. -/
def fibreProduct.snd : fibreProduct f g ⟶ Y := TopCat.ofHom ⟨fun t => t.1.2.1, by fun_prop⟩

/-- The path in `Z`. -/
def fibreProduct.path : fibreProduct f g ⟶ paths Z := TopCat.ofHom ⟨fun t => t.1.2.2, by fun_prop⟩

/-- The path of a triple starts at the image of its first point. -/
theorem fibreProduct.path_start :
    fibreProduct.path f g ≫ paths.ev Z 0 = fibreProduct.fst f g ≫ f := by
  ext t
  exact t.2.1

/-- The path of a triple ends at the image of its second point. -/
theorem fibreProduct.path_finish :
    fibreProduct.path f g ≫ paths.ev Z 1 = fibreProduct.snd f g ≫ g := by
  ext t
  exact t.2.2

/-- The triple of a singular simplex of the homotopy fibre product. -/
noncomputable def comparison : TopCat.toSSet.obj (fibreProduct f g) ⟶
    hoPullback (TopCat.toSSet.map f) (TopCat.toSSet.map g) :=
  hoPullback.mk (TopCat.toSSet.map (fibreProduct.fst f g))
    (TopCat.toSSet.map (fibreProduct.snd f g))
    ((pathsEquiv Z _).symm (TopCat.toSSet.map (fibreProduct.path f g)))
    (by
      rw [← pathsEquiv_start, Equiv.apply_symm_apply, ← Functor.map_comp, ← Functor.map_comp,
        fibreProduct.path_start])
    (by
      rw [← pathsEquiv_finish, Equiv.apply_symm_apply, ← Functor.map_comp, ← Functor.map_comp,
        fibreProduct.path_finish])

/-- **Homotopy fibre products.** The singular complex of the homotopy fibre product of two
continuous maps is the homotopy fibre product of their maps of singular complexes. -/
theorem isIso_comparison : IsIso (comparison f g) := by
  refine isIso_of_yoneda_map_bijective _ fun K => ⟨fun a b h => ?_, fun φ => ?_⟩
  · have h₁ := congrArg (· ≫ hoPullback.fst _ _) h
    have h₂ := congrArg (· ≫ hoPullback.snd _ _) h
    have h₃ := congrArg (fun φ => pathsEquiv Z K (φ ≫ hoPullback.path _ _)) h
    simp only [comparison, Category.assoc, hoPullback.mk_fst, hoPullback.mk_snd,
      hoPullback.mk_path, pathsEquiv_comp, Equiv.apply_symm_apply] at h₁ h₂ h₃
    apply (sSetTopAdj.homEquiv _ _).symm.injective
    have h₁' := congrArg (sSetTopAdj.homEquiv _ _).symm h₁
    have h₂' := congrArg (sSetTopAdj.homEquiv _ _).symm h₂
    have h₃' := congrArg (sSetTopAdj.homEquiv _ _).symm h₃
    simp only [Adjunction.homEquiv_naturality_right_symm] at h₁' h₂' h₃'
    ext k
    exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom h₁' k)
      (Prod.ext (ConcreteCategory.congr_hom h₂' k) (ConcreteCategory.congr_hom h₃' k)))
  · let a := (sSetTopAdj.homEquiv _ _).symm (φ ≫ hoPullback.fst _ _)
    let b := (sSetTopAdj.homEquiv _ _).symm (φ ≫ hoPullback.snd _ _)
    let p := (sSetTopAdj.homEquiv _ _).symm (pathsEquiv Z K (φ ≫ hoPullback.path _ _))
    have h₀ : p ≫ paths.ev Z 0 = a ≫ f := by
      rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_right_symm,
        pathsEquiv_start, Category.assoc, Category.assoc, hoPullback.condition₀]
    have h₁ : p ≫ paths.ev Z 1 = b ≫ g := by
      rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_right_symm,
        pathsEquiv_finish, Category.assoc, Category.assoc, hoPullback.condition₁]
    let t : SSet.toTop.obj K ⟶ fibreProduct f g :=
      TopCat.ofHom ⟨fun k => ⟨(a k, b k, p k), ConcreteCategory.congr_hom h₀ k,
        ConcreteCategory.congr_hom h₁ k⟩, by fun_prop⟩
    refine ⟨sSetTopAdj.homEquiv _ _ t, hoPullback.hom_ext ?_ ?_ ((pathsEquiv Z K).injective ?_)⟩
    · rw [Category.assoc, comparison, hoPullback.mk_fst, ← Adjunction.homEquiv_naturality_right]
      exact (sSetTopAdj.homEquiv _ _).apply_symm_apply _
    · rw [Category.assoc, comparison, hoPullback.mk_snd, ← Adjunction.homEquiv_naturality_right]
      exact (sSetTopAdj.homEquiv _ _).apply_symm_apply _
    · rw [Category.assoc, comparison, hoPullback.mk_path, pathsEquiv_comp, Equiv.apply_symm_apply,
        ← Adjunction.homEquiv_naturality_right]
      exact (sSetTopAdj.homEquiv _ _).apply_symm_apply _

/-- The singular complex of the space of triples `(x, y, p)` with a path `p` from `f x` to `g y` is
the homotopy fibre product `hoPullback` of the singular complexes, with the same projections to the
singular complexes of `X` and `Y`. -/
theorem exists_iso_hoPullback_toSSet : ∃ e : TopCat.toSSet.obj (fibreProduct f g) ≅
      hoPullback (TopCat.toSSet.map f) (TopCat.toSSet.map g),
    e.hom ≫ hoPullback.fst _ _ = TopCat.toSSet.map (fibreProduct.fst f g) ∧
      e.hom ≫ hoPullback.snd _ _ = TopCat.toSSet.map (fibreProduct.snd f g) :=
  have := isIso_comparison f g
  ⟨asIso (comparison f g), by simp [comparison, hoPullback.mk_fst],
    by simp [comparison, hoPullback.mk_snd]⟩

end Checks.TopologicalSpaces
