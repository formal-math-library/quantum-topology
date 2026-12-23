import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FromTargetRings
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ProductLevels

/-!
# The classes from the levels of `U` to the level points

The moves of the levels of `U` to strict points and to the models and the homotopy of the square
of the level points compose to a natural family of classes from the levels of `U` to the images
of the level points.  On rings it is surjective, with kernels generated at the one-point set.

## Main results

* `DerivedGeometry.SupportConditions.ker_map_comp_le_map`: generation of kernels.
* `DerivedGeometry.SupportConditions.StrictLevels.exists_edge_inv`: the edge to the strict point.
* `DerivedGeometry.SupportConditions.ProductLevels.exists_classes`: the classes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton onePoint)

noncomputable section

namespace DerivedGeometry.SupportConditions

/-- Kernels generated from earlier ones stay so after a natural map that a functor to algebras
makes bijective. -/
theorem ker_map_comp_le_map {k : Type u} [CommRing k] {J : Type (u + 1)} [SmallCategory J]
    {C : Type*} [Category C] (π : C ⥤ CommAlgCat.{u} k) {F G H : J ⥤ C} (β : F ⟶ G) (φ : G ⟶ H)
    (hβ : ∀ j, Function.Bijective (π.map (β.app j)).hom) {a b : J} (f : a ⟶ b)
    (hφ : RingHom.ker (π.map (φ.app b)).hom ≤
      (RingHom.ker (π.map (φ.app a)).hom).map (π.map (G.map f)).hom) :
    RingHom.ker (π.map ((β ≫ φ).app b)).hom ≤
      (RingHom.ker (π.map ((β ≫ φ).app a)).hom).map (π.map (F.map f)).hom := by
  rw [NatTrans.comp_app, NatTrans.comp_app, π.map_comp, π.map_comp]
  exact ker_comp_le_map (Functor.whiskerRight β π) (Functor.whiskerRight φ π) hβ f hφ

/-- Natural maps that a functor to algebras makes surjective have surjective composites. -/
theorem surjective_map_comp {k : Type u} [CommRing k] {J : Type (u + 1)} [SmallCategory J]
    {C : Type*} [Category C] (π : C ⥤ CommAlgCat.{u} k) {F G H : J ⥤ C} (β : F ⟶ G) (φ : G ⟶ H)
    (T : J) (hβ : Function.Surjective (π.map (β.app T)).hom)
    (hφ : Function.Surjective (π.map (φ.app T)).hom) :
    Function.Surjective (π.map ((β ≫ φ).app T)).hom := by
  rw [NatTrans.comp_app, π.map_comp]
  exact hφ.comp hβ

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- **The edge to the strict point**, over the inverse of the comparison of algebras. -/
theorem StrictLevels.exists_edge_inv
    {Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {W : Prestack k} [Quasicategory W.points] {A : CommAlgCat.{u} k} {z : W.points _⦋0⦌}
    (S : StrictLevels Φ' W A z) (hz : W.proj.app _ z = discreteVertex A) :
    ∃ (η : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ animatedAlgebras k)
      (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ W.points) (u₀ : ι₀ ≫ H = S.L) (u₁ : ι₁ ≫ H = S.pts)
      (j : Edge z (S.pts.app (op ⦋0⦌) onePoint)),
      IsInvertibleTransformation η ∧ H ≫ W.proj = η ∧
        W.proj.app _ j.edge = (discreteEdge S.iso.inv).edge ∧
        homMk (component H u₀ u₁ onePoint).toTruncated =
          homMk (j.ofEq S.L_one.symm rfl).toTruncated := by
  obtain ⟨η, H, u₀, u₁, hη, hH, -, he⟩ := S.transport
  let Z : DiscretePoint W.proj := ⟨z, A, hz⟩
  let P : DiscretePoint W.proj :=
    ⟨S.pts.app _ onePoint, _, proj_app_eq_discreteVertex S.pts_proj singleton⟩
  obtain ⟨j, hj, hj'⟩ := DiscretePoint.exists_edge_over_homMk (x := Z) (y := P) W.property
    ((component H u₀ u₁ onePoint).ofEq S.L_one rfl)
  have hcomp : DiscretePoint.hom (x := Z) (y := P)
      ((component H u₀ u₁ onePoint).ofEq S.L_one rfl) = S.iso.inv := by
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ S.edge (Edge.id z)).2
      (he.trans (SSet.Truncated.HomotopyCategory.homMk_id _).symm)
    have h := DiscretePoint.hom_comp (x := Z) (y := P) (z := Z) t
    rw [DiscretePoint.hom_eq_of_edge (x := P) (y := Z) S.edge_over, DiscretePoint.hom_id] at h
    exact (Iso.comp_hom_eq_id S.iso).1 h
  refine ⟨η, H, u₀, u₁, j, hη, hH, hj.trans (congrArg (fun φ => (discreteEdge φ).edge) hcomp), ?_⟩
  have key : ∀ {a a' b : W.points _⦋0⦌} (ha : a = a') (E : Edge a b) (E' : Edge a' b),
      homMk E'.toTruncated = homMk (E.ofEq ha rfl).toTruncated →
      homMk E.toTruncated = homMk (E'.ofEq ha.symm rfl).toTruncated := by
    rintro a a' b rfl E E' h
    exact h.symm
  exact key S.L_one _ j hj'

variable {X V U : Prestack k} [Quasicategory X.points] [Quasicategory V.points]
  [Quasicategory U.points] {f : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V}
  {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Prestack.Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points} {m : ℕ} {K : Fin m → Prestack.KoszulChart f s g}
  {Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {D : Prestack.ProductDatum h₀ h₁ K}

/-- The images in `U` of the level points. -/
abbrev ProductLevels.ySnd (P : ProductLevels Φ' D) : nerve SmallIndex.{u} ⟶ U.points :=
  P.y ≫ (Prestack.dgPoints _).ι ≫ fst _ _ ≫
    Prestack.Hom.points (Prestack.fibreProduct.snd s g)

set_option maxHeartbeats 800000 in
-- the categories of classes of the points unfold slowly
/-- **The classes from the levels of `U` to the level points**, with the square at the one-point
set and the value there; on rings they are surjective with kernels generated at one point. -/
theorem ProductLevels.exists_classes (hΦ'₁ : ι₁ ≫ Φ' =
      nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hΦ' : IsInvertibleTransformation Φ') (P : ProductLevels Φ' D) :
    ∃ (γ : nerveClasses P.lU.L ⟶ nerveClasses P.ySnd)
      (j : Edge D.w (P.lU.pts.app (op ⦋0⦌) onePoint))
      (b : Edge (P.lU.modelPts.app (op ⦋0⦌) onePoint) (P.ySnd.app (op ⦋0⦌) onePoint)),
      U.proj.app _ j.edge = (discreteEdge P.lU.iso.inv).edge ∧
      IsLevelSquarePoint P.gamma P.section_eps s g singleton
        (x := P.lX.modelPts.app _ onePoint) (w := P.lU.modelPts.app _ onePoint)
        (P.lV.modelPts.app _ onePoint)
        ((P.y ≫ (Prestack.dgPoints _).ι ≫ fst _ _).app _ onePoint) b ∧
      γ.app singleton = homMk (j.ofEq P.lU.L_one.symm rfl).toTruncated ≫
        homMk P.lU.modelEdge.toTruncated ≫ homMk b.toTruncated ∧
      (∀ T, Function.Surjective
        ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map (γ.app T)).hom) ∧
      ∀ {T : SmallIndex.{u}} (θ : singleton ⟶ T),
        RingHom.ker ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map (γ.app T)).hom ≤
          (RingHom.ker
            ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map (γ.app singleton)).hom).map
              ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
                ((nerveClasses P.lU.L).map θ)).hom := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨η, H₁, a₀, a₁, j, hη, hH₁, hj, hja⟩ := P.lU.exists_edge_inv D.w_proj
  obtain ⟨H₂, b₀, b₁, hH₂, hme⟩ := P.lU.modelEdge_lift
  obtain ⟨Hb, c₀, c₁, hHb, hsq⟩ := P.square
  let π := indexFunctor (U.proj ≫ animatedAlgebras.piZero k)
  let t₁ := componentClassTransformation H₁ a₀ a₁
  let t₂ := componentClassTransformation H₂ b₀ b₁
  let t₃ := componentClassTransformation Hb c₀ c₁
  have i₁ : ∀ T, Function.Bijective (π.map (t₁.app T)).hom := fun T =>
    bijective_classes_of_lift U hη H₁ a₀ a₁ hH₁ T
  have i₂ : ∀ T, Function.Bijective (π.map (t₂.app T)).hom := fun T =>
    bijective_classes_of_lift U (isInvertibleTransformation_whiskerRight _ hΦ') H₂ b₀ b₁ hH₂ T
  have i₁₂ : ∀ T, Function.Bijective (π.map ((t₁ ≫ t₂).app T)).hom := fun T => by
    rw [NatTrans.comp_app, π.map_comp]
    exact (i₂ T).comp (i₁ T)
  have hw : P.lU.modelPts ≫ U.proj =
      nerveMap (P.lU.algebras ⋙ discreteModelFunctor k) ≫ modelPoints k := by
    rw [← b₁, Category.assoc, hH₂, ι₁_comp_assoc, hΦ'₁]
    rfl
  have hZ : P.ySnd ≫ U.proj =
      nerveMap (levelDiagram P.eps P.gamma ⋙ modelFunctor k) ≫ modelPoints k := by
    refine (congrArg (· ≫ U.proj) c₁.symm).trans ((Category.assoc _ _ _).trans ?_)
    rw [hHb, ← Category.assoc, InfinityCat.ι₁_nerveHomotopy]
  obtain ⟨hs, hk⟩ := surjective_and_ker_fromTarget_classes P.eps P.gamma hw hZ Hb c₀ c₁ hHb
  refine ⟨(t₁ ≫ t₂) ≫ t₃, j, componentEdge Hb c₀ c₁ onePoint, hj, hsq singleton, ?_,
    fun T => ?_, fun {T} θ => ?_⟩
  · rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, componentClassTransformation_app,
      componentClassTransformation_app, componentClassTransformation_app]
    refine congrArg₂ (· ≫ ·) hja (congrArg₂ (· ≫ ·)
      (congrArg (fun E : Edge _ _ => homMk E.toTruncated) hme) ?_)
    exact congrArg (fun E : Edge _ _ => homMk E.toTruncated) (Edge.ext rfl)
  · exact surjective_map_comp π (t₁ ≫ t₂) t₃ T (i₁₂ T).2 (hs T)
  · have hk' := hk θ (P.ker_eps θ).le
    exact ker_map_comp_le_map _ (t₁ ≫ t₂) t₃ i₁₂ θ hk'

end DerivedGeometry.SupportConditions
