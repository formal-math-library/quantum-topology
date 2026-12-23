import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointCarriage

/-!
# Faces and images of the cap of a point

Functors of rows which carry the strands of points carry the cap of a point to that of its
image. So restriction along a map of chains and maps of ambients send caps of points to caps of
points.

## Main results

* `HigherCat.Bridge.resM_capChain`, `HigherCat.Bridge.map_capChain`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred.Mor

open Fam

variable {P P' : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (hP : HasSegalEquivalences P)
  (hP' : HasSegalEquivalences P') {N M : ℕ}

/-- The restriction of an arrow into the empty family, by functors equal to the restrictions. -/
theorem resM_capMor_of_eq (θ : op ⦋N⦌ ⟶ op ⦋M⦌)
    (F : ∀ q : SegalGamma, P.obj (q, op ⦋N⦌) ⥤ P.obj (q, op ⦋M⦌))
    (hF : ∀ q, (P.map (hom₂ (𝟙 q) θ)).toFunctor = F q)
    {x₁ x₂ : P.obj (((1 : ℕ) : SegalGamma), op ⦋N⦌)}
    {z : P.obj (((2 : ℕ) : SegalGamma), op ⦋N⦌)} {w : P.obj (((0 : ℕ) : SegalGamma), op ⦋N⦌)}
    {u₁ : x₁ ⟶ entry z 0} {u₂ : x₂ ⟶ entry z 1} {v : fold z ⟶ fold w}
    {y₁ y₂ : P.obj (((1 : ℕ) : SegalGamma), op ⦋M⦌)}
    {r : P.obj (((2 : ℕ) : SegalGamma), op ⦋M⦌)} {r₀ : P.obj (((0 : ℕ) : SegalGamma), op ⦋M⦌)}
    {u₁' : y₁ ⟶ entry r 0} {u₂' : y₂ ⟶ entry r 1} {v' : fold r ⟶ fold r₀}
    (hx₁ : (F _).obj x₁ = y₁) (hx₂ : (F _).obj x₂ = y₂) (hz : (F _).obj z = r)
    (hw : (F _).obj w = r₀) (h₁ : HEq ((F _).map u₁) u₁') (h₂ : HEq ((F _).map u₂) u₂')
    (h : HEq ((F _).map v) v') :
    resM θ (capMor hP u₁ u₂ v) = capMor hP u₁' u₂' v' := by
  obtain rfl : (fun q => (P.map (hom₂ (𝟙 q) θ)).toFunctor) = F := funext hF
  exact resM_capMor hP θ u₁ u₂ v u₁' u₂' v' hx₁ hx₂ hz hw h₁ h₂ h

/-- The image of an arrow into the empty family, by functors equal to the components. -/
theorem map_capMor_of_eq (η : P ⟶ P')
    (F : ∀ q : SegalGamma, P.obj (q, op ⦋N⦌) ⥤ P'.obj (q, op ⦋N⦌))
    (hF : ∀ q, (η.app (q, op ⦋N⦌)).toFunctor = F q)
    {x₁ x₂ : P.obj (((1 : ℕ) : SegalGamma), op ⦋N⦌)}
    {z : P.obj (((2 : ℕ) : SegalGamma), op ⦋N⦌)} {w : P.obj (((0 : ℕ) : SegalGamma), op ⦋N⦌)}
    {u₁ : x₁ ⟶ entry z 0} {u₂ : x₂ ⟶ entry z 1} {v : fold z ⟶ fold w}
    {y₁ y₂ : P'.obj (((1 : ℕ) : SegalGamma), op ⦋N⦌)}
    {r : P'.obj (((2 : ℕ) : SegalGamma), op ⦋N⦌)} {r₀ : P'.obj (((0 : ℕ) : SegalGamma), op ⦋N⦌)}
    {u₁' : y₁ ⟶ entry r 0} {u₂' : y₂ ⟶ entry r 1} {v' : fold r ⟶ fold r₀}
    (hx₁ : (F _).obj x₁ = y₁) (hx₂ : (F _).obj x₂ = y₂) (hz : (F _).obj z = r)
    (hw : (F _).obj w = r₀) (h₁ : HEq ((F _).map u₁) u₁') (h₂ : HEq ((F _).map u₂) u₂')
    (h : HEq ((F _).map v) v') :
    (squareDataHom hP hP' η).mor (n := N) (capMor hP u₁ u₂ v) = capMor hP' u₁' u₂' v' := by
  obtain rfl : (fun q => (η.app (q, op ⦋N⦌)).toFunctor) = F := funext hF
  exact map_capMor hP hP' η u₁ u₂ v u₁' u₂' v' hx₁ hx₂ hz hw h₁ h₂ h

section Functors

variable {A B : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hA : IsSegalDiagram A) (hB : IsSegalDiagram B) {C D : Type u} [Category.{u} C] [Category.{u} D]
  {R : C → D}

/-- The restriction of the arrow into the empty family of carried transformations. -/
theorem resM_capMor_app (θ : op ⦋N⦌ ⟶ op ⦋M⦌)
    (F : ∀ q : SegalGamma, HoPoint (hA.row q (op ⦋N⦌)) ⥤ HoPoint (hA.row q (op ⦋M⦌)))
    (hF : ∀ q, ((hoFunctor hA).map (hom₂ (𝟙 q) θ)).toFunctor = F q)
    {G₁ G₂ : C ⥤ (hoFunctor hA).obj (((1 : ℕ) : SegalGamma), op ⦋N⦌)}
    {Z : C ⥤ HoPoint (hA.row ((2 : ℕ) : SegalGamma) (op ⦋N⦌))}
    {W : C ⥤ HoPoint (hA.row ((0 : ℕ) : SegalGamma) (op ⦋N⦌))}
    {G₁' G₂' : D ⥤ (hoFunctor hA).obj (((1 : ℕ) : SegalGamma), op ⦋M⦌)}
    {Z' : D ⥤ HoPoint (hA.row ((2 : ℕ) : SegalGamma) (op ⦋M⦌))}
    {W' : D ⥤ HoPoint (hA.row ((0 : ℕ) : SegalGamma) (op ⦋M⦌))}
    (σ₁ : Z ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 _))).toFunctor ⟶ G₁)
    (σ₂ : Z ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 _))).toFunctor ⟶ G₂)
    (e : Z ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor ⟶
      W ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.foldMorphism 0) (𝟙 _))).toFunctor)
    (σ₁' : Z' ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 _))).toFunctor ⟶ G₁')
    (σ₂' : Z' ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 _))).toFunctor ⟶ G₂')
    (e' : Z' ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor ⟶
      W' ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.foldMorphism 0) (𝟙 _))).toFunctor)
    (i₁ : IsIso σ₁) (i₂ : IsIso σ₂) (i₁' : IsIso σ₁') (i₂' : IsIso σ₂')
    (hz : ∀ x, (F _).obj (Z.obj x) = Z'.obj (R x)) (hw : ∀ x, (F _).obj (W.obj x) = W'.obj (R x))
    (h₁ : HoPoint.IsCarried (F ((1 : ℕ) : SegalGamma)) R σ₁ σ₁')
    (h₂ : HoPoint.IsCarried (F ((1 : ℕ) : SegalGamma)) R σ₂ σ₂')
    (h : HoPoint.IsCarried (F ((1 : ℕ) : SegalGamma)) R e e') (x : C) :
    resM θ (capMor (hasSegalEquivalences_hoFunctor hA) (inv (σ₁.app x)) (inv (σ₂.app x))
      (e.app x)) =
    capMor (hasSegalEquivalences_hoFunctor hA) (inv (σ₁'.app (R x))) (inv (σ₂'.app (R x)))
      (e'.app (R x)) :=
  by
  have e₁ : (F _).obj (G₁.obj x) = G₁'.obj (R x) := HoPoint.eq_of_arrow_eq_right (h₁ x)
  have e₂ : (F _).obj (G₂.obj x) = G₂'.obj (R x) := HoPoint.eq_of_arrow_eq_right (h₂ x)
  refine resM_capMor_of_eq (hasSegalEquivalences_hoFunctor hA) θ (fun q => F q) hF
    (x₁ := G₁.obj x) (x₂ := G₂.obj x) (z := Z.obj x) (w := W.obj x) (y₁ := G₁'.obj (R x))
    (y₂ := G₂'.obj (R x)) (r := Z'.obj (R x)) (r₀ := W'.obj (R x)) e₁ e₂ (hz x) (hw x) ?_ ?_ ?_
  · exact h₁.heq_inv i₁ i₁' x
  · exact h₂.heq_inv i₂ i₂' x
  · exact HoPoint.heq_of_arrow_eq (h x)

/-- The image of the arrow into the empty family of carried transformations. -/
theorem map_capMor_app (η : hoFunctor hA ⟶ hoFunctor hB)
    (F : ∀ q : SegalGamma, HoPoint (hA.row q (op ⦋N⦌)) ⥤ HoPoint (hB.row q (op ⦋N⦌)))
    (hF : ∀ q, (η.app (q, op ⦋N⦌)).toFunctor = F q)
    {G₁ G₂ : C ⥤ (hoFunctor hA).obj (((1 : ℕ) : SegalGamma), op ⦋N⦌)}
    {Z : C ⥤ HoPoint (hA.row ((2 : ℕ) : SegalGamma) (op ⦋N⦌))}
    {W : C ⥤ HoPoint (hA.row ((0 : ℕ) : SegalGamma) (op ⦋N⦌))}
    {G₁' G₂' : D ⥤ (hoFunctor hB).obj (((1 : ℕ) : SegalGamma), op ⦋N⦌)}
    {Z' : D ⥤ HoPoint (hB.row ((2 : ℕ) : SegalGamma) (op ⦋N⦌))}
    {W' : D ⥤ HoPoint (hB.row ((0 : ℕ) : SegalGamma) (op ⦋N⦌))}
    (σ₁ : Z ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 _))).toFunctor ⟶ G₁)
    (σ₂ : Z ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 _))).toFunctor ⟶ G₂)
    (e : Z ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor ⟶
      W ⋙ ((hoFunctor hA).map (hom₂ (SegalGamma.foldMorphism 0) (𝟙 _))).toFunctor)
    (σ₁' : Z' ⋙ ((hoFunctor hB).map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 _))).toFunctor ⟶ G₁')
    (σ₂' : Z' ⋙ ((hoFunctor hB).map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 _))).toFunctor ⟶ G₂')
    (e' : Z' ⋙ ((hoFunctor hB).map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor ⟶
      W' ⋙ ((hoFunctor hB).map (hom₂ (SegalGamma.foldMorphism 0) (𝟙 _))).toFunctor)
    (i₁ : IsIso σ₁) (i₂ : IsIso σ₂) (i₁' : IsIso σ₁') (i₂' : IsIso σ₂')
    (hz : ∀ x, (F _).obj (Z.obj x) = Z'.obj (R x)) (hw : ∀ x, (F _).obj (W.obj x) = W'.obj (R x))
    (h₁ : HoPoint.IsCarried (F ((1 : ℕ) : SegalGamma)) R σ₁ σ₁')
    (h₂ : HoPoint.IsCarried (F ((1 : ℕ) : SegalGamma)) R σ₂ σ₂')
    (h : HoPoint.IsCarried (F ((1 : ℕ) : SegalGamma)) R e e') (x : C) :
    (squareDataHom (hasSegalEquivalences_hoFunctor hA) (hasSegalEquivalences_hoFunctor hB) η).mor
      (n := N) (capMor (hasSegalEquivalences_hoFunctor hA) (inv (σ₁.app x)) (inv (σ₂.app x))
        (e.app x)) =
    capMor (hasSegalEquivalences_hoFunctor hB) (inv (σ₁'.app (R x))) (inv (σ₂'.app (R x)))
      (e'.app (R x)) :=
  by
  have e₁ : (F _).obj (G₁.obj x) = G₁'.obj (R x) := HoPoint.eq_of_arrow_eq_right (h₁ x)
  have e₂ : (F _).obj (G₂.obj x) = G₂'.obj (R x) := HoPoint.eq_of_arrow_eq_right (h₂ x)
  refine map_capMor_of_eq (hasSegalEquivalences_hoFunctor hA) (hasSegalEquivalences_hoFunctor hB)
    η (fun q => F q) hF (x₁ := G₁.obj x) (x₂ := G₂.obj x) (z := Z.obj x) (w := W.obj x)
    (y₁ := G₁'.obj (R x)) (y₂ := G₂'.obj (R x)) (r := Z'.obj (R x)) (r₀ := W'.obj (R x))
    e₁ e₂ (hz x) (hw x) ?_ ?_ ?_
  · exact h₁.heq_inv i₁ i₁' x
  · exact h₂.heq_inv i₂ i₂' x
  · exact HoPoint.heq_of_arrow_eq (h x)

end Functors

end HigherCat.GammaFibred.Mor

namespace HigherCat.Bridge

open GammaFibred

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {a a' : ℕ} (ha : a ≤ 1) (ha' : a' ≤ 1)
  (x : GroundPoints S hn hgood hj₀ hj a)

/-- **The restriction of the cap of a point is the cap of its restriction.** -/
theorem resM_capChain (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    (chains (cellsSegal S hn hgood hj₀ hj)).resM θ (capChain S hn hgood hj₀ hj ha x) =
      capChain S hn hgood hj₀ hj ha' ((pointsResFun S hn hgood hj₀ hj θ).obj x) := by
  let κ := resCarriage hn hgood hj₀ hj ha ha' θ
  have i₁ := isIso_strandFst S hn hgood hj₀ hj ha true
  have i₂ := isIso_strandSnd S hn hgood hj₀ hj ha true
  have i₁' := isIso_strandFst S hn hgood hj₀ hj ha' true
  have i₂' := isIso_strandSnd S hn hgood hj₀ hj ha' true
  exact (Mor.resM_capMor_app (cellsSegal S hn hgood hj₀ hj) θ.op κ.row
    (fun q => GammaFibred.hoFunctor_map_toFunctor _ (𝟙 q) θ.op)
    (R := κ.point) (strandFst S hn hgood hj₀ hj ha true) (strandSnd S hn hgood hj₀ hj ha true)
    (capEdge S hn hgood hj₀ hj ha) (strandFst S hn hgood hj₀ hj ha' true)
    (strandSnd S hn hgood hj₀ hj ha' true) (capEdge S hn hgood hj₀ hj ha')
    i₁ i₂ i₁' i₂' (fun y => κ.obj_curveFun _ y) (fun y => κ.obj_curveFun _ y)
    (κ.isCarried_strandFst true)
    (κ.isCarried_strandSnd true) κ.isCarried_capEdge x).trans
    (congrArg (capChain S hn hgood hj₀ hj ha')
      (show κ.point x = (pointsResFun S hn hgood hj₀ hj θ).obj x from rfl))

variable {S} {S' : Canon.SymmetricMonoidalQuasicategory.{u}} (η : S.diagram ⟶ S'.diagram)
  (h : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : Canon.MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
    (s : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram n).obj p)),
      Canon.IsMoritaFamily (S.gridDiagram n) s →
        Canon.IsMoritaFamily (S'.gridDiagram n)
          (s.push ((Canon.SymmetricMonoidalQuasicategory.gridDiagramMap S S' η n).app p)))
  (hgood' : Canon.HasGoodEnRelativeTensorProducts (S'.underlyingEn n))

/-- **Maps of ambients send caps of points to caps of points.** -/
theorem map_capChain :
    (chainsMap (cellsSegal S hn hgood hj₀ hj) (cellsSegal S' hn hgood' hj₀ hj)
        (gammaCellsMap j (Canon.moritaSpaceMap
          (Canon.SymmetricMonoidalQuasicategory.gridDiagramMap S S' η n) h))).mor
      (capChain S hn hgood hj₀ hj ha x) =
      capChain S' hn hgood' hj₀ hj ha
        ((pointsAmbientFun η h hn hgood hgood' hj₀ hj a).obj x) := by
  let κ := ambientCarriage hn hgood hgood' hj₀ hj ha η h
  have i₁ := isIso_strandFst S hn hgood hj₀ hj ha true
  have i₂ := isIso_strandSnd S hn hgood hj₀ hj ha true
  have i₁' := isIso_strandFst S' hn hgood' hj₀ hj ha true
  have i₂' := isIso_strandSnd S' hn hgood' hj₀ hj ha true
  exact (Mor.map_capMor_app (cellsSegal S hn hgood hj₀ hj) (cellsSegal S' hn hgood' hj₀ hj) _ κ.row
    (fun q => GammaFibred.hoFunctorMap_app_toFunctor _ _ _ q _)
    (R := κ.point) (strandFst S hn hgood hj₀ hj ha true) (strandSnd S hn hgood hj₀ hj ha true)
    (capEdge S hn hgood hj₀ hj ha) (strandFst S' hn hgood' hj₀ hj ha true)
    (strandSnd S' hn hgood' hj₀ hj ha true) (capEdge S' hn hgood' hj₀ hj ha)
    i₁ i₂ i₁' i₂' (fun y => κ.obj_curveFun _ y) (fun y => κ.obj_curveFun _ y)
    (κ.isCarried_strandFst true)
    (κ.isCarried_strandSnd true) κ.isCarried_capEdge x).trans
    (congrArg (capChain S' hn hgood' hj₀ hj ha)
      (show κ.point x = (pointsAmbientFun η h hn hgood hgood' hj₀ hj a).obj x from rfl))

end HigherCat.Bridge
