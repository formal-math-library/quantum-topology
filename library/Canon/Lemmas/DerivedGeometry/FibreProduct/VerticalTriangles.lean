import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictLevelPoints
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.StrictTriangles

/-!
# Triangles of vertical edges over discrete algebras

In a prestack with a strongly initial point the points over ordinary algebras form a left
fibration over their category with a strongly initial point.  So vertical edges over one algebra
form triangles over the degenerate one.

## Main results

* `DerivedGeometry.exists_edge_pullbackSimplex`: edges over maps of algebras in the base change.
* `DerivedGeometry.isOverComposite_of_vertical`: the triangles.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Limits
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {P : SSet.{u + 1}} {q : P ⟶ animatedAlgebras k}

/-- An edge over a map of algebras lifts to the base change to ordinary algebras. -/
theorem exists_edge_pullbackSimplex {A B : CommAlgCat.{u} k} (χ : A ⟶ B) {p p' : P _⦋0⦌}
    (hp : q.app _ p = discreteVertex A) (hp' : q.app _ p' = discreteVertex B) (e : Edge p p')
    (he : q.app _ e.edge = (discreteEdge χ).edge) :
    ∃ e' : Edge (X := (pullback q (animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}))
        (pullbackSimplex p (nerveEquiv.symm A) hp) (pullbackSimplex p' (nerveEquiv.symm B) hp'),
      (pullback.fst q (animatedAlgebras.ofAlgebraFunctor k)).app _ e'.edge = e.edge ∧
      (pullback.snd q (animatedAlgebras.ofAlgebraFunctor k)).app _ e'.edge =
        (nerve.edgeMk χ).edge := by
  refine ⟨Edge.mk (pullbackSimplex e.edge (nerve.edgeMk χ).edge he) ?_ ?_,
    fst_pullbackSimplex _ _ he, snd_pullbackSimplex _ _ he⟩
  · refine pullbackSimplex_ext ?_ ?_
    · exact (δ_naturality_apply _ _ _).trans ((congrArg (P.δ 1) (fst_pullbackSimplex _ _ he)).trans
        (e.src_eq.trans (fst_pullbackSimplex _ _ hp).symm))
    · exact (δ_naturality_apply _ _ _).trans
        ((congrArg ((nerve (CommAlgCat.{u} k)).δ 1) (snd_pullbackSimplex _ _ he)).trans
          ((nerve.edgeMk χ).src_eq.trans (snd_pullbackSimplex _ _ hp).symm))
  · refine pullbackSimplex_ext ?_ ?_
    · exact (δ_naturality_apply _ _ _).trans ((congrArg (P.δ 0) (fst_pullbackSimplex _ _ he)).trans
        (e.tgt_eq.trans (fst_pullbackSimplex _ _ hp').symm))
    · exact (δ_naturality_apply _ _ _).trans
        ((congrArg ((nerve (CommAlgCat.{u} k)).δ 0) (snd_pullbackSimplex _ _ he)).trans
          ((nerve.edgeMk χ).tgt_eq.trans (snd_pullbackSimplex _ _ hp').symm))

end DerivedGeometry

namespace DerivedGeometry

open SupportConditions

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The edge of a map of algebras among the discrete animated algebras. -/
theorem discretePoints_app_mk₁ {A B : CommAlgCat.{u} k} (χ : A ⟶ B) :
    (discretePoints k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map χ)) = (discreteEdge χ).edge :=
  congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {P : SSet.{u + 1}} {q : P ⟶ animatedAlgebras k}

/-- Vertical edges over an ordinary algebra are over the identity. -/
theorem isOverArrow_id_iff_discreteEdge {T : CommAlgCat.{u} k} {p p' : P _⦋0⦌} (e : Edge p p') :
    IsOverArrow (discretePoints k) q (𝟙 (ULiftHom.objUp T)) e ↔
      q.app _ e.edge = (discreteEdge (𝟙 T)).edge := by
  rw [IsOverArrow, ← discretePoints_app_mk₁]
  rfl

/-- **Vertical edges form triangles over the degenerate one**, in a left fibration with a strongly
initial point. -/
theorem isOverComposite_of_vertical (hq : leftFibrations q) {c : P _⦋0⦌}
    (hc : IsStronglyInitial c) {T : CommAlgCat.{u} k} {p₀ p₁ p₂ : P _⦋0⦌} (e₁ : Edge p₀ p₁)
    (e₂ : Edge p₁ p₂) (e₃ : Edge p₀ p₂)
    (h₁ : IsOverArrow (discretePoints k) q (𝟙 (ULiftHom.objUp T)) e₁)
    (h₂ : IsOverArrow (discretePoints k) q (𝟙 (ULiftHom.objUp T)) e₂)
    (h₃ : IsOverArrow (discretePoints k) q (𝟙 (ULiftHom.objUp T)) e₃) :
    IsOverComposite (discretePoints k) q (𝟙 (ULiftHom.objUp T)) (𝟙 _) e₁ e₂ e₃ := by
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  let G := animatedAlgebras.ofAlgebraFunctor k
  let b : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm T
  have hsnd : leftFibrations (pullback.snd q G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hq
  have := quasicategory_of_leftFibrations hq
  have : Quasicategory (pullback q G : SSet.{u + 1}) := by
    have := hsnd.innerFibration
    exact quasicategory_of_innerFibration (pullback.snd q G)
  obtain ⟨c', hc', -⟩ := adj.exists_isStronglyInitial_pullback q hq hc
  rw [isOverArrow_id_iff_discreteEdge] at h₁ h₂ h₃
  have hp : ∀ {x y : P _⦋0⦌} (e : Edge x y), q.app _ e.edge = (discreteEdge (𝟙 T)).edge →
      q.app _ x = discreteVertex T ∧ q.app _ y = discreteVertex T := fun e he => by
    refine ⟨?_, ?_⟩
    · rw [← e.src_eq, δ_naturality_apply, he]
      exact (discreteEdge (𝟙 T)).src_eq
    · rw [← e.tgt_eq, δ_naturality_apply, he]
      exact (discreteEdge (𝟙 T)).tgt_eq
  obtain ⟨u₁, hu₁, hv₁⟩ := exists_edge_pullbackSimplex (𝟙 T) (hp e₁ h₁).1 (hp e₁ h₁).2 e₁ h₁
  obtain ⟨u₂, hu₂, hv₂⟩ := exists_edge_pullbackSimplex (𝟙 T) (hp e₁ h₁).2 (hp e₂ h₂).2 e₂ h₂
  obtain ⟨u₃, hu₃, hv₃⟩ := exists_edge_pullbackSimplex (𝟙 T) (hp e₁ h₁).1 (hp e₂ h₂).2 e₃ h₃
  -- triangles of vertical edges lie over the degenerate triangle
  let s : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋2⦌ :=
    ComposableArrows.mk₂ (𝟙 T) (𝟙 T)
  have hs : ∀ {x y z : (pullback q G : SSet.{u + 1}) _⦋0⦌} {a : Edge x y} {a' : Edge y z}
      {a'' : Edge x z} (t : Edge.CompStruct a a' a''),
      (pullback.snd q G).app _ a.edge = (nerve.edgeMk (𝟙 T)).edge →
      (pullback.snd q G).app _ a'.edge = (nerve.edgeMk (𝟙 T)).edge →
      (pullback.snd q G).app _ t.simplex = s := fun t ha ha' => nerve_ext_two
    (by rw [← δ_naturality_apply, t.d₂, ha]; exact (nerve.δ₂_mk₂_eq _ _).symm)
    (by rw [← δ_naturality_apply, t.d₀, ha']; exact (nerve.δ₀_mk₂_eq _ _).symm)
  obtain ⟨u, hu⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (pullback q G)) u₁.toTruncated ≫
      Truncated.HomotopyCategory.homMk u₂.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff u₁ u₂ u).2 hu.symm
  have hdeg : ∀ x : (pullback q G : SSet.{u + 1}) _⦋0⦌, (pullback.snd q G).app _ x = b →
      (nerve.edgeMk (𝟙 T)).edge = (nerve (CommAlgCat.{u} k)).σ 0 ((pullback.snd q G).app _ x) :=
    fun x hx => by
      rw [hx]
      exact (nerve.σ₀_mk₀_eq T).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))
  have hv : (pullback.snd q G).app _ u.edge = (nerve.edgeMk (𝟙 T)).edge := by
    rw [← t.d₁, δ_naturality_apply, hs t hv₁ hv₂]
    refine (nerve.δ₁_mk₂_eq _ _).trans ?_
    rw [Category.comp_id]
    rfl
  have hsrc := hdeg (pullbackSimplex p₀ b (hp e₁ h₁).1) (snd_pullbackSimplex _ _ _)
  obtain ⟨r⟩ := hsnd.nonempty_compStruct_vertical hc' u u₃ (hv.trans hsrc) (hv₃.trans hsrc)
  obtain ⟨t'⟩ := (TwoCells.nonempty_compStruct_iff u₁ u₂ u₃).2 (by
    rw [← hu, ← (TwoCells.nonempty_compStruct_iff u _ u₃).1 ⟨r⟩]
    exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).symm)
  refine ⟨(t'.map (pullback.fst q G)).ofEq hu₁ hu₂ hu₃, ?_⟩
  refine (app_fst_pullback q G t'.simplex).trans ((congrArg (G.app _) (hs t' hv₁ hv₂)).trans ?_)
  exact congrArg (G.app _) (ComposableArrows.ext₂ rfl rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

end DerivedGeometry

end
