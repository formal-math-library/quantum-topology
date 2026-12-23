import Canon.InfinityCat.ActivePushforward
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.PrismTetrahedron

/-!
# Cones of active morphisms factor through the corolla

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be a coCartesian fibration.  A cone of active morphisms whose vertex lies
in the fibre over the corolla factors as an active pushforward followed by a cone in that fibre.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_activeFactorisation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComparisonTheorems.CompositeAlgebra

open InfinityCat

variable {n : ℕ} {C K : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- The degeneracy of `Δ[2]` that repeats the vertex `1` restricts to the identity on the face
opposite to the vertex `2`. -/
theorem whiskerLeft_δ_two_σ_one (K : SSet.{u}) :
    K ◁ stdSimplex.δ (2 : Fin 3) ≫ K ◁ stdSimplex.σ (1 : Fin 2) = 𝟙 (K ⊗ Δ[1]) := by
  rw [← MonoidalCategory.whiskerLeft_comp]
  exact (congrArg (K ◁ ·) (CosimplicialObject.δ_comp_σ_succ stdSimplex (i := (1 : Fin 2)))).trans
    (MonoidalCategory.whiskerLeft_id _ _)

/-- The degeneracy of `Δ[2]` that repeats the vertex `1` restricts to the identity on the face
opposite to the vertex `1`. -/
theorem whiskerLeft_δ_one_σ_one (K : SSet.{u}) :
    K ◁ stdSimplex.δ (1 : Fin 3) ≫ K ◁ stdSimplex.σ (1 : Fin 2) = 𝟙 (K ⊗ Δ[1]) := by
  rw [← MonoidalCategory.whiskerLeft_comp]
  exact (congrArg (K ◁ ·) (CosimplicialObject.δ_comp_σ_self stdSimplex (i := (1 : Fin 2)))).trans
    (MonoidalCategory.whiskerLeft_id _ _)

/-- The degeneracy of `Δ[2]` that repeats the vertex `1` is constant on the face opposite to the
vertex `0`. -/
theorem whiskerLeft_δ_zero_σ_one (K : SSet.{u}) :
    K ◁ stdSimplex.δ (0 : Fin 3) ≫ K ◁ stdSimplex.σ (1 : Fin 2) = fst K Δ[1] ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  have h : ∀ i : Fin 2, (1 : Fin 2).predAbove ((0 : Fin 3).succAbove i) = 1 := by decide
  ext d x
  exact SSet.stdSimplex.ext _ _ fun i => h _

/-- A homotopy factors through a homotopy with coCartesian components that begins at the same
diagram and lies over the same homotopy of the base, if the latter ends at a constant diagram: the
remaining factor lies in the fibre. -/
theorem exists_coCartesianFactorisation {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    (hq : InnerFibration q) {s : S _⦋0⦌} {g d : K ⊗ Δ[1] ⟶ X} (h₀ : ι₀ ≫ d = ι₀ ≫ g)
    (hdq : d ≫ q = g ≫ q) (hs : ι₁ ≫ g ≫ q = const s)
    (hd : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ d))) :
    ∃ (G : K ⊗ Δ[2] ⟶ X) (h : K ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})),
      K ◁ stdSimplex.δ 1 ≫ G = g ∧ K ◁ stdSimplex.δ 2 ≫ G = d ∧
        K ◁ stdSimplex.δ 0 ≫ G = h ≫ (fibre q s).ι := by
  have hd' : IsCoCartesianEdge ((ihom K).map q) (SSet.yonedaEquiv (MonoidalClosed.curry d)) :=
    isCoCartesianEdge_ihom_map hq _ fun k => by rw [ev_app_yonedaEquiv_curry]; exact hd k
  obtain ⟨z, hz₂, hz₁, hzq⟩ := hd'.exists_two_simplex (SSet.yonedaEquiv (MonoidalClosed.curry g))
    (by
      rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, whiskerLeft_δ_eq_fst_ι 1 0 (by decide),
        Category.assoc, Category.assoc]
      exact congrArg (fun φ => SSet.yonedaEquiv (MonoidalClosed.curry (fst K Δ[0] ≫ φ))) h₀.symm)
    (SSet.yonedaEquiv (MonoidalClosed.curry (K ◁ stdSimplex.σ (1 : Fin 2) ≫ g ≫ q)))
    (by rw [δ_yonedaEquiv_curry, ihom_map_yonedaEquiv_curry, ← Category.assoc,
      whiskerLeft_δ_two_σ_one, Category.id_comp, hdq])
    (by rw [δ_yonedaEquiv_curry, ihom_map_yonedaEquiv_curry, ← Category.assoc,
      whiskerLeft_δ_one_σ_one, Category.id_comp])
  obtain ⟨G, rfl⟩ := exists_eq_yonedaEquiv_curry z
  rw [δ_yonedaEquiv_curry] at hz₂ hz₁
  rw [ihom_map_yonedaEquiv_curry] at hzq
  have hG : (K ◁ stdSimplex.δ 0 ≫ G) ≫ q = const s := by
    rw [Category.assoc, yonedaEquiv_curry_injective hzq, ← Category.assoc,
      whiskerLeft_δ_zero_σ_one, Category.assoc, hs, comp_const]
  exact ⟨G, Subcomplex.lift _ (range_le_fibre q s _ hG), yonedaEquiv_curry_injective hz₁,
    yonedaEquiv_curry_injective hz₂, (Subcomplex.lift_ι _ _).symm⟩

/-- **Cones of active morphisms factor through the corolla.**  A cone in `C` over active edges
whose vertex `x` lies in the fibre over the corolla is the composite of an active pushforward and a
cone with vertex `x` in that fibre. -/
theorem exists_activeFactorisation (hp : IsCoCartesianFibration p) {g : K ⊗ Δ[1] ⟶ C}
    {x : (deltaUnderlying n p : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ g = const x.1)
    (hg : ∀ k : K _⦋0⦌, NDelta.IsActiveEdge
      (p.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)))) :
    ∃ (G : K ⊗ Δ[2] ⟶ C) (h : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})),
      K ◁ stdSimplex.δ 1 ≫ G = g ∧ IsActivePushforward p (K ◁ stdSimplex.δ 2 ≫ G) ∧
        K ◁ stdSimplex.δ 0 ≫ G = h ≫ (deltaUnderlying n p).ι ∧ ι₁ ≫ h = const x := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have hx' : ι₁ ≫ g = const x ≫ (deltaUnderlying n p).ι :=
    hx.trans (const_comp x (deltaUnderlying n p).ι).symm
  have hxp : ι₁ ≫ g ≫ p = const (NDelta.corolla n) := by
    rw [← Category.assoc, hx', Category.assoc, fibre_ι_comp, comp_const]
  obtain ⟨d, hdp, hd₀, hd⟩ :=
    hp.exists_coCartesian_homotopy (ι₀ ≫ g) (g ≫ p) (Category.assoc _ _ _).symm
  obtain ⟨G, h, h₁, h₂, h₀⟩ := exists_coCartesianFactorisation hp.1 hd₀ hdp hxp hd
  refine ⟨G, h, h₁, fun k => ?_, h₀, ?_⟩
  · rw [h₂]
    refine ⟨hd k, ?_⟩
    have := hg k
    rw [← SSet.yonedaEquiv_comp, Category.assoc] at this ⊢
    rwa [hdp]
  · rw [← cancel_mono (deltaUnderlying n p).ι, Category.assoc, ← h₀, ← Category.assoc,
      ι₁_whiskerLeft_δ_zero, Category.assoc, h₁, hx']

end ComparisonTheorems.CompositeAlgebra
