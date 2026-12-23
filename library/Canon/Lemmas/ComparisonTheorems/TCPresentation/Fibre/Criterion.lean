/-
Colimits in a fibre from universal cocones over the base.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ActiveFactorisation
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.CoCartesianCells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.ImageReading
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.TriangleReading
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges

/-!
# Colimits in a fibre from universal cocones over the base

Let the Duskin nerve of a bicategory `B` be coCartesian over the nerve of pointed finite sets, such
that the fibre over `{*, 1}` is the Duskin nerve of a bicategory `C`.  A cocone of active morphisms
that is universal among the cocones over the same morphisms is an active pushforward followed by a
colimit cocone in the fibre.

* `ComparisonTheorems.TCPresentation.Diagrams.IsUniversalAmong.isColimitCocone`,
  `ComparisonTheorems.TCPresentation.Diagrams.IsUniversalAmong.exists_isColimitCocone`
-/

universe v

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve
open MonoidalCategory CartesianMonoidalCategory InfinityCat Limits

namespace ComparisonTheorems.TCPresentation

open Diagrams

variable {B C : Type (v + 1)} [Bicategory.{v, v} B] [Bicategory.{v, v} C]
  {J : StrictlyUnitaryPseudofunctor C B} {K : SSet.{v + 1}} {q : duskinNerve B ⟶ NFin.{v + 1}}

/-- The image of a 1-cell in the fibre lies over an identity. -/
theorem app_cellEdge_map {e : duskinNerve C ⟶ (underlying q : SSet.{v + 1})}
    (he : e ≫ (underlying q).ι = duskinMap J) {a b : C} (f : a ⟶ b) :
    q.app _ (cellEdge (J.map f)) = NFin.{v + 1}.σ 0 (NFin.pt 1) := by
  rw [← duskinMap_cellEdge, ← he]
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (e.app _ (cellEdge f)).2
  exact hf.symm.trans (congrArg (fun f => NFin.{v + 1}.map f _) (Subsingleton.elim _ _))

/-- Composition with the 1-cells of a transformation to a diagram in the fibre is bijective on
invertible 2-cells if they are coCartesian. -/
theorem isFullOn_of_isCoCartesianEdge {e : duskinNerve C ⟶ (underlying q : SSet.{v + 1})}
    (he : e ≫ (underlying q).ι = duskinMap J)
    (hJ : ∀ {a b : C} (f g : a ⟶ b), Function.Bijective fun θ : f ≅ g => J.map₂Iso θ)
    {X : Diagrams K B} {Y : Diagrams K C} {Λ : X ⟶ (⟨mapDiagram J Y.as⟩ : Diagrams K B)}
    (hΛ : ∀ x, IsCoCartesianEdge q (cellEdge (Λ.app x))) : IsFullOn Λ := by
  intro x W g g'
  exact (Function.Bijective.comp ⟨whiskerLeftIso_injective (hΛ x), exists_whiskerLeftIso_eq (hΛ x)
    ((app_cellEdge_map he g).trans (app_cellEdge_map he g').symm)⟩ (hJ g g') :)

/-- **Colimits in the fibre from universal cocones over the base.**  A cocone in the fibre is a
colimit cocone if its composite with a coCartesian transformation is read as a cocone `F` that is
universal among cocones that include those over the same morphisms as `F`. -/
theorem Diagrams.IsUniversalAmong.isColimitCocone
    {e : duskinNerve C ⟶ (underlying q : SSet.{v + 1})} (he : e ≫ (underlying q).ι = duskinMap J)
    (hJ : ∀ {a b : C} (f g : a ⟶ b), Function.Bijective fun θ : f ≅ g => J.map₂Iso θ)
    {G : K ⊗ Δ[2] ⟶ duskinNerve B} {h : K ⊗ Δ[1] ⟶ duskinNerve C} {Z : C}
    (h₀ : K ◁ stdSimplex.δ 0 ≫ G = h ≫ duskinMap J) (h₁ : ι₁ ≫ h = SSet.const (cellVertex Z))
    (h₂ : ∀ x : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ 2 ≫ G)))
    {X : Diagrams K B} {F : X ⟶ const K (J.obj Z)} (hF : IsReadAs (K ◁ stdSimplex.δ 1 ≫ G) F)
    {P : ∀ (x : K _⦋0⦌) {W : C}, (X.as.obj x ⟶ J.obj W) → Prop}
    (hP : ∀ (x : K _⦋0⦌) {W : C} (f : X.as.obj x ⟶ J.obj W),
      q.app _ (cellEdge f) = q.app _ (cellEdge (leg F x)) → P x f) (hu : IsUniversalAmong J P F) :
    IsColimitCocone h (cellVertex Z) := by
  obtain ⟨Y, F', hF'⟩ := exists_isReadAs_const h₁
  have hm := hF'.mapCocone J
  rw [← h₀] at hm
  obtain ⟨Λ, hΛ, ⟨θ⟩⟩ := exists_isReadAs_of_faces hF hm
  have hΛ' (x) : IsCoCartesianEdge q (cellEdge (Λ.app x)) := hΛ.component x ▸ h₂ x
  have univ : IsUniversal F' := (isFullOn_of_isCoCartesianEdge he hJ hΛ').isUniversal
    (fun x W f => hP x _ ((app_cellEdge_eq (Iso.refl _) (app_cellEdge_map he f)).trans
      (app_cellEdge_eq (isoApp θ x) (app_cellEdge_map he _)).symm)) hu θ
  exact univ.isColimitCocone hF' h₁

/-- **Active pushforwards and colimits from universal cocones over the base.**  Let `E` be the
pullback along the cut functor.  A cocone `g` of active morphisms in `E` whose image is read as a
cocone `F` with vertex in `C` is an active pushforward followed by a colimit cocone in the fibre, if
`F` is universal among the cocones with vertex in `C` whose 1-cells lie over the same morphisms as
those of `F`. -/
theorem Diagrams.IsUniversalAmong.exists_isColimitCocone {n : ℕ} {E : SSet.{v + 1}}
    {t : E ⟶ duskinNerve B} {p : E ⟶ NDelta.{v + 1} n} (hq : IsCoCartesianFibration q)
    (sq : IsPullback t p q (NDelta.cut.{v + 1} n))
    {e : duskinNerve C ≅ (underlying q : SSet.{v + 1})}
    (he : e.hom ≫ (underlying q).ι = duskinMap J)
    (hJ : ∀ {a b : C} (f g : a ⟶ b), Function.Bijective fun θ : f ≅ g => J.map₂Iso θ)
    {g : K ⊗ Δ[1] ⟶ E} {x : (deltaUnderlying n p : SSet.{v + 1}) _⦋0⦌}
    (hx : ι₁ ≫ g = SSet.const x.1) (hg : ∀ k : K _⦋0⦌, NDelta.IsActiveEdge
      (p.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g))))
    {X : Diagrams K B} {Z : C} (hZ : t.app _ x.1 = cellVertex (J.obj Z)) {F : X ⟶ const K (J.obj Z)}
    (hF : IsReadAs (g ≫ t) F) (hu : IsUniversalAmong J (fun x _ f =>
      q.app _ (cellEdge f) = q.app _ (cellEdge (leg F x))) F) :
    ∃ (G : K ⊗ Δ[2] ⟶ E) (h : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{v + 1})),
      K ◁ stdSimplex.δ 1 ≫ G = g ∧ IsActivePushforward p (K ◁ stdSimplex.δ 2 ≫ G) ∧
        K ◁ stdSimplex.δ 0 ≫ G = h ≫ (deltaUnderlying n p).ι ∧ IsColimitCocone h x := by
  have : Quasicategory (NDelta.{v + 1} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{v + 1} := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨G, h, h₁, h₂, h₀, hx'⟩ := ComparisonTheorems.CompositeAlgebra.exists_activeFactorisation
    (IsCoCartesianFibration.of_isPullback sq hq) hx hg
  obtain ⟨ε, hε⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  have hh : (h ≫ ε.hom ≫ e.inv) ≫ duskinMap J = K ◁ stdSimplex.δ 0 ≫ G ≫ t := by
    rw [← he, Category.assoc, Category.assoc, e.inv_hom_id_assoc, hε, ← Category.assoc, ← h₀,
      Category.assoc]
  have hy : ε.hom.app _ x = e.hom.app _ (cellVertex Z) := Subtype.ext
    ((congrArg (fun φ => φ.app _ x) hε).trans (hZ.trans ((duskinMap_cellVertex J Z).symm.trans
      (congrArg (fun φ => φ.app _ (cellVertex Z)) he).symm)))
  have hc : (ε.hom ≫ e.inv).app _ x = cellVertex Z :=
    (congrArg (e.inv.app _) hy).trans (congrArg (fun φ => φ.app _ (cellVertex Z)) e.hom_inv_id)
  have key := (hu.isColimitCocone he hJ (G := G ≫ t) hh.symm
    (by rw [← Category.assoc, hx', const_comp, hc]) (fun k => by
      have := hq.isCoCartesianEdge_app_of_isPullback sq (h₂ k).1
      rwa [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc] at this)
    (by rwa [← Category.assoc, h₁]) fun _ _ _ h => h).comp_iso (e ≪≫ ε.symm)
  refine ⟨G, h, h₁, h₂, h₀, (congrArg₂ IsColimitCocone ?_ ?_).mp key⟩
  · simp
  · exact (congrArg (ε.inv.app _) hy).symm.trans (congrArg (fun φ => φ.app _ x) ε.hom_inv_id)

end ComparisonTheorems.TCPresentation
