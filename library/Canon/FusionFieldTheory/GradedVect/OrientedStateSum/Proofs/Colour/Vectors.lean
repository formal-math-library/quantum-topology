/-
The vectors of the bundles on a closed manifold, and their naturality along coloured paths.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Classes
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Cut
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Paths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathHom
import Canon.Lemmas.Bordism.Higher.ClosedFamilySimplex
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyLift

/-!
# Vectors of bundles

Let `p` be a closed structured bordism of dimension two whose points are a surface `S`, and let a
morphism be given for every coloured closed surface, natural along paths of these.  The colours
of `S` pulling the bundle of colours back to one class give one morphism, the vector of the class.
A path of structured surfaces that moves `S` to `S'` carries the vector of a class to that of its
transport, by one morphism for all classes: colours only lift the path, they do not move it.

## Main definitions

* `FusionFieldTheory.IsPathNatural`: naturality along paths of coloured surfaces.
* `FusionFieldTheory.colouredVector`, `FusionFieldTheory.bundleVector`: the vectors.

## Main results

* `FusionFieldTheory.colouredVector_eq_bundleVector`: every colour of a class gives its vector.
* `FusionFieldTheory.bundleVector_comp_pathHom`: **naturality along paths of surfaces.**
-/

open CategoryTheory Opposite Simplicial Bundle MonoidalCategory HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Topology Set

noncomputable section

namespace HigherBord

open FusionFieldTheory

variable {X : Type} [TopologicalSpace X] {B : Type} [TopologicalSpace B] {F : Type} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n d m l : ℕ} {k : Fin d → ℕ}

/-- Coloured tuples over one tuple without points are equal. -/
theorem StableStrTuple.eq_of_forgetColour_eq {p q : StableStrTuple F (colourBundle B E) n d m k l}
    (h : p.forgetColour = q.forgetColour) (hq : ∀ β, q.1.2 β = ∅) : p = q := by
  refine Subtype.ext (Prod.ext (congrArg (fun t => t.1.1) h :) (funext fun β => ?_))
  have e : GraphInf.forgetColour '' p.1.2 β = GraphInf.forgetColour '' q.1.2 β :=
    congrArg (fun t => t.1.2 β) h
  rw [hq β, image_empty, image_eq_empty] at e
  rw [e, hq β]

/-- A cell of the unit part has no points. -/
theorem PBordStrGamma.unit_graph_eq_empty (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (e : (((PBordStrGamma F E n d).obj (0 : ℕ)).obj K).obj L)
    (β : Fin 1) :
    ((((PBordStrGamma F E n d).map (SegalGamma.unitHom (1 : ℕ))).app K).app L e).1.2 β = ∅ :=
  iUnion_eq_empty.2 fun γ => (Fin.elim0 (γ : Fin 0))

end HigherBord

namespace FusionFieldTheory

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {B : Type} [TopologicalSpace B]

variable (E) in
/-- The bordisms of dimension two with structure. -/
abbrev planar : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2) :=
  PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2

variable (B E) in
/-- The bordisms of dimension two with structure and colours. -/
abbrev colouredPlanar : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2) :=
  PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2

variable (B E) in
/-- Forgetting the colours. -/
abbrev planarForget : colouredPlanar E B ⟶ planar E :=
  PBordStrGamma.forgetColour B (EuclideanSpace ℝ (Fin 2)) E 2 2

/-- A family of coloured surfaces whose colourless family has unit faces has unit faces. -/
theorem hasUnitFaceFamily_of_comp_forget {W : SSet.{0}}
    {γ : W ⟶ ((colouredPlanar E B).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))}
    (h : HasUnitFaceFamily 2 (planar E) (zeroIndex 0)
      (γ ≫ ((planarForget E B).app (1 : ℕ)).app _)) :
    HasUnitFaceFamily 2 (colouredPlanar E B) (zeroIndex 0) γ := by
  intro L φ i hi hφ
  ext K w
  have hL := congrArg (fun f => f.app K w) (h L φ i hi hφ)
  refine StableStrTuple.eq_of_forgetColour_eq ?_ fun β => ?_
  · have e₁ : ∀ t, ((((colouredPlanar E B).obj (1 : ℕ)).map φ.op).app K t).forgetColour =
        (((planar E).obj (1 : ℕ)).map φ.op).app K (StableStrTuple.forgetColour t) := fun t =>
      StableStrTuple.forgetColour_reindex _ t
    have e₂ : ∀ t, ((((colouredPlanar E B).map (SegalGamma.unitHom (1 : ℕ))).app
          (op (loopIndex 2 (zeroIndex 0)))).app K
          ((((colouredPlanar E B).map (SegalGamma.zeroHom (1 : ℕ))).app
            (op (loopIndex 2 (zeroIndex 0)))).app K t)).forgetColour =
        (((planar E).map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex 2 (zeroIndex 0)))).app K
          ((((planar E).map (SegalGamma.zeroHom (1 : ℕ))).app
            (op (loopIndex 2 (zeroIndex 0)))).app K (StableStrTuple.forgetColour t)) := fun t =>
      (StableStrTuple.forgetColour_gamma _ _).trans
        (congrArg _ (StableStrTuple.forgetColour_gamma _ t))
    exact (e₁ _).trans (hL.trans ((e₁ _).trans (congrArg _ (e₂ _))).symm)
  · refine subset_empty_iff.1 fun z hz => ?_
    exact (PBordStrGamma.unit_graph_eq_empty _ _ _ β).le hz.1

/-- The colouring of a closed surface has unit faces. -/
theorem hasUnitFaces_colouredPlanar
    {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p) (C : TotalInf 2 0 → B)
    (hC : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 β))) :
    closedCells.HasUnitFaces 2 (n := 0) (colouredPlanar E B) (zeroIndex 0)
      (StableStrTuple.colour p C hC) :=
  PBordStrGamma.hasUnitFaces_colour (EuclideanSpace ℝ (Fin 2)) E 2 2 (zeroIndex 0) p
    (fun L φ i hi hφ => by
      rw [hp L φ i hi hφ]
      exact subset_empty_iff.1 fun z hz => (PBordStrGamma.unit_graph_eq_empty _ _ _ 0).le hz.1)
    C hC

/-- The coloured closed surface. -/
abbrev colouredCell {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p) (C : TotalInf 2 0 → B)
    (hC : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 β))) :
    ((closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0))) _⦋0⦌ :=
  closedCells.ofCell 2 (n := 0) (colouredPlanar E B) (zeroIndex 0) _
    (hasUnitFaces_colouredPlanar hp C hC)

variable {m : ℕ} {D : NUpleSimplicialSpace.{0} (m + 1)}
  (g : (closedCells 2 (n := 0) (planar E)).obj (op (zeroIndex 0)) ⟶
    D.obj (op (zeroIndex (m + 1))))

variable (B) in
/-- The objects under the coloured closed surfaces. -/
abbrev colourlessObj : (closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0)) ⟶
    D.obj (op (zeroIndex (m + 1))) :=
  (closedCellsMap 2 (planarForget E B)).app (op (zeroIndex 0)) ≫ g

/-- The object under a coloured surface is that of the surface. -/
theorem colourlessObj_app_colouredCell
    {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p) (C : TotalInf 2 0 → B)
    (hC : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 β))) :
    (colourlessObj B g).app (op ⦋0⦌) (colouredCell hp C hC) =
      g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp) := by
  refine congrArg (g.app (op ⦋0⦌)) ((closedCellsMap_app_ofCell 2 _ _ _ _).trans ?_)
  have h : ∀ (q : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
      (hq : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) q), q = p →
      closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) q hq =
        closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp := by
    rintro q hq rfl
    rfl
  exact h _ _ (StableStrTuple.forgetColour_colour p C hC)

variable (B) in
/-- Morphisms to the objects under the coloured closed surfaces are natural along the paths of
coloured surfaces: the image of the morphism of the path carries that of one end to the other. -/
def IsPathNatural {C : Type*} [Category C] {one : C} (Λ : hoCat D ⥤ C)
    (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B g).app (op ⦋0⦌) c))) : Prop :=
  ∀ (c c') (δ : Δ[1] ⟶ (closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0)))
    (_ : intervalVertex 0 ≫ δ = SSet.const c) (_ : intervalVertex 1 ≫ δ = SSet.const c')
    (e₀ : intervalVertex 0 ≫ δ ≫ colourlessObj B g =
      SSet.const ((colourlessObj B g).app (op ⦋0⦌) c))
    (e₁ : intervalVertex 1 ≫ δ ≫ colourlessObj B g =
      SSet.const ((colourlessObj B g).app (op ⦋0⦌) c')),
    v c ≫ Λ.map (pathHom (δ ≫ colourlessObj B g) e₀ e₁) = v c'

variable {C₁ : Type*} [Category C₁] {one : C₁} (Λ : hoCat D ⥤ C₁)
  (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B g).app (op ⦋0⦌) c)))
  (hv : IsPathNatural B g Λ v)

/-- The vector of a coloured surface, into the value of the object of the surface. -/
def colouredVector {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p) (C : TotalInf 2 0 → B)
    (hC : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 β))) :
    one ⟶ Λ.obj (hoCat.mk (X := D)
      (g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp))) :=
  v (colouredCell hp C hC) ≫
    Λ.map (eqToHom (congrArg hoCat.mk (colourlessObj_app_colouredCell g hp C hC)))

/-- The morphism of a path depends only on the path and on its ends. -/
theorem eqToHom_comp_pathHom {a b a' b' : D.Obj} (ha : a = a') (hb : b = b')
    {δ δ' : Δ[1] ⟶ D.obj (op (zeroIndex (m + 1)))} (hδ : δ = δ')
    (h₀ : intervalVertex 0 ≫ δ = SSet.const a) (h₁ : intervalVertex 1 ≫ δ = SSet.const b)
    (h₀' : intervalVertex 0 ≫ δ' = SSet.const a') (h₁' : intervalVertex 1 ≫ δ' = SSet.const b') :
    eqToHom (congrArg hoCat.mk ha) ≫ pathHom δ' h₀' h₁' =
      pathHom δ h₀ h₁ ≫ eqToHom (congrArg hoCat.mk hb) := by
  subst ha hb hδ
  simp

/-- The morphism of a constant path is the identity. -/
theorem pathHom_const {a : D.Obj} (h₀ : intervalVertex 0 ≫ (SSet.const a : Δ[1] ⟶ _) = SSet.const a)
    (h₁ : intervalVertex 1 ≫ (SSet.const a : Δ[1] ⟶ _) = SSet.const a) :
    pathHom (SSet.const a) h₀ h₁ = 𝟙 (hoCat.mk a) := by
  refine Eq.trans ?_ (homMk_degenerateArrow_self (SSet.const (D.objZero a))
    (SSet.comp_const _ _) (SSet.comp_const _ _))
  refine congrArg hoCat.homMk ?_
  have key : ∀ (q : Δ[1] ⟶ D.zeroSlice _⦋0⦌) (_ : q = SSet.const (D.objZero a))
      (hq₀ : intervalVertex 0 ≫ q = SSet.const (D.objZero a))
      (hq₁ : intervalVertex 1 ≫ q = SSet.const (D.objZero a)),
      degenerateArrow (x := a) (SSet.const (D.objZero a)) q (SSet.comp_const _ _)
        (SSet.comp_const _ _) hq₀ hq₁ =
      degenerateArrow (x := a) (SSet.const (D.objZero a)) (SSet.const (D.objZero a))
        (SSet.comp_const _ _) (SSet.comp_const _ _) (SSet.comp_const _ _)
        (SSet.comp_const _ _) := by
    rintro q rfl hq₀ hq₁
    rfl
  exact key _ (SSet.const_comp _ _) _ _

/-- The end of an edge at a vertex of the interval. -/
theorem intervalVertex_comp_eq_spatial
    (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) (i : Fin 2) :
    intervalVertex i ≫ σ =
      SSet.const (StableStrTuple.spatial (fun _ : Fin 1 => i) (SSet.yonedaEquiv σ)) := by
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  rw [Equiv.apply_symm_apply]
  fin_cases i
  · refine (congrArg (· ≫ _) SSet.stdSimplex.δ_one_eq_const.symm).trans ?_
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    exact congrArg (fun f => StableStrTuple.spatial f s) (funext fun a => by fin_cases a; rfl)
  · refine (congrArg (· ≫ _) SSet.stdSimplex.δ_zero_eq_const.symm).trans ?_
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    exact congrArg (fun f => StableStrTuple.spatial f s) (funext fun a => by fin_cases a; rfl)

variable {S S' : Type} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace S']
  {p p' : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}

include hv in
/-- **Coloured vectors along a path.** A path of structured surfaces that moves `S` carries the
vector of a colour of its start to that of every homotopic colour of its end, by the morphism of
the path. -/
theorem colouredVector_comp_pathHom
    (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p)
    (hp' : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p')
    (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
    (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
    (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p)
    (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p')
    (Φ : C(ℝ × S, TotalInf 2 1)) (hinj : Function.Injective Φ)
    (hrange : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((SSet.yonedaEquiv σ).1.2 0) = range Φ)
    (htime : ∀ t x, (Φ (t, x)).2.2.1 1 = t)
    {C₀ C₁ : TotalInf 2 0 → B}
    (hC₀ : ∀ β, ContinuousOn C₀ (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 β)))
    (hC₁ : ∀ β, ContinuousOn C₁ (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p'.1.2 β)))
    (c₀ c₁ : C(S, B)) (h₀ : ∀ x, C₀ (atVertex (Φ (0, x))) = c₀ x)
    (h₁ : ∀ x, C₁ (atVertex (Φ (1, x))) = c₁ x) (hc : c₀.Homotopic c₁)
    (e₀ : intervalVertex 0 ≫ familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ g =
      SSet.const (g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp)))
    (e₁ : intervalVertex 1 ≫ familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ g =
      SSet.const (g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p' hp'))) :
    colouredVector g Λ v hp C₀ hC₀ ≫
        Λ.map (pathHom (familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ g) e₀ e₁) =
      colouredVector g Λ v hp' C₁ hC₁ := by
  subst hσ₀ hσ₁
  obtain ⟨τ, hτ, hτ₀, hτ₁⟩ := exists_colouredEdge (SSet.yonedaEquiv σ) Φ hinj hrange htime hC₀ hC₁
    c₀ c₁ h₀ h₁ hc
  let γ : Δ[1] ⟶ ((colouredPlanar E B).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))) :=
    SSet.yonedaEquiv.symm τ
  have hγ : γ ≫ ((planarForget E B).app (1 : ℕ)).app _ = σ := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    exact (congrArg _ (Equiv.apply_symm_apply _ τ)).trans hτ
  have hfam : HasUnitFaceFamily 2 (colouredPlanar E B) (zeroIndex 0) γ :=
    hasUnitFaceFamily_of_comp_forget (hγ.symm ▸ hσ)
  have hend : ∀ i : Fin 2, intervalVertex i ≫ γ =
      SSet.const (τ.spatial (fun _ : Fin 1 => i)) := fun i =>
    (intervalVertex_comp_eq_spatial (E := colourBundle B E) γ i).trans
      (congrArg SSet.const (congrArg (StableStrTuple.spatial fun _ : Fin 1 => i)
        (show SSet.yonedaEquiv γ = τ from Equiv.apply_symm_apply _ _)))
  let δ := familyLift 2 (colouredPlanar E B) (zeroIndex 0) γ hfam
  have hδ : ∀ (i : Fin 2) (C : TotalInf 2 0 → B) (q : (((planar E).obj (1 : ℕ)).obj
      (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
      (hq : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) q)
      (hC : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (q.1.2 β))),
      τ.spatial (fun _ : Fin 1 => i) = StableStrTuple.colour q C hC →
        intervalVertex i ≫ δ = SSet.const (colouredCell hq C hC) := fun i C q hq hC e => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    refine familyLift_app_vertex 2 _ _ γ hfam _ _ ?_ (hasUnitFaces_colouredPlanar hq C hC)
    have := congrArg SSet.yonedaEquiv ((hend i).trans (congrArg SSet.const e))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at this
    exact this.trans (SSet.yonedaEquiv_const _)
  have k := hv _ _ δ (hδ 0 C₀ _ hp hC₀ hτ₀) (hδ 1 C₁ _ hp' hC₁ hτ₁)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hδ 0 C₀ _ hp hC₀ hτ₀)).trans (SSet.const_comp _ _)))
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hδ 1 C₁ _ hp' hC₁ hτ₁)).trans (SSet.const_comp _ _)))
  have hlift : δ ≫ colourlessObj B g =
      familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ g :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g) (familyLift_comp_map 2 (planarForget E B) _ γ hfam σ hγ hσ))
  unfold colouredVector
  rw [Category.assoc, ← Λ.map_comp,
    eqToHom_comp_pathHom (colourlessObj_app_colouredCell g hp C₀ hC₀)
      (colourlessObj_app_colouredCell g hp' C₁ hC₁) hlift
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hδ 0 C₀ _ hp hC₀ hτ₀)).trans (SSet.const_comp _ _)))
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hδ 1 C₁ _ hp' hC₁ hτ₁)).trans (SSet.const_comp _ _))) e₀ e₁,
    Λ.map_comp, ← Category.assoc, k]

variable {G : Type} [Group G] (W : PrincipalBundleB G B) [Nonempty W.TotalSpace]
  (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
  [T2Space S] [T2Space S'] [CompactSpace S'] {d : ℕ}
  (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S (Fin d → ℝ), x ∈ e.source)
  (hS' : ∀ x : S', ∃ e : OpenPartialHomeomorph S' (Fin d → ℝ), x ∈ e.source)
  (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p)
  (j : C(S, TotalInf 2 0)) (hj : IsEmbedding j)
  (hjp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range j)

include hW hS hj hjp in
/-- Every class of bundles on the surface has a colour. -/
theorem exists_colour_of_bundleClass (P : BundleClass G S) :
    ∃ C : TotalInf 2 0 → B,
      (∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 β))) ∧
        ∃ c : C(S, B), (∀ x, C (j x) = c x) ∧ classPullback c ⟦W⟧ = P := by
  obtain ⟨c, hc⟩ := exists_classPullback_eq hS W hW P
  have : Nonempty B := ⟨W.proj (Classical.arbitrary W.TotalSpace)⟩
  obtain ⟨C, hC, hCj⟩ := exists_continuousOn_range hj c
  refine ⟨C, fun β => ?_, c, hCj, hc⟩
  rw [Subsingleton.elim (α := Fin 1) β 0, hjp]
  exact hC

/-- The vector of a class of bundles on the surface. -/
def bundleVector (P : BundleClass G S) :
    one ⟶ Λ.obj (hoCat.mk (X := D)
      (g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp))) :=
  colouredVector g Λ v hp
    (exists_colour_of_bundleClass W hW hS j hj hjp P).choose
    (exists_colour_of_bundleClass W hW hS j hj hjp P).choose_spec.1

include hv in
/-- Every colour of a class gives its vector. -/
theorem colouredVector_eq_bundleVector (C : TotalInf 2 0 → B)
    (hC : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 β)))
    (c : C(S, B)) (hc : ∀ x, C (j x) = c x) :
    colouredVector g Λ v hp C hC =
      bundleVector g Λ v W hW hS hp j hj hjp (classPullback c ⟦W⟧) := by
  obtain ⟨c', hc', hP⟩ :=
    (exists_colour_of_bundleClass W hW hS j hj hjp (classPullback c ⟦W⟧)).choose_spec.2
  -- the constant path of the surface
  let f := SSet.stdSimplex.isTerminalObj₀.from Δ[1]
  let Φ : C(ℝ × S, TotalInf 2 1) :=
    ⟨fun z => ((j z.2).1, (j z.2).2.1, timePoint fun _ => z.1),
      (continuous_fst.comp (j.continuous.comp continuous_snd)).prodMk
        (((continuous_fst.comp continuous_snd).comp (j.continuous.comp continuous_snd)).prodMk
          ((contDiff_timePoint.continuous.comp (continuous_pi fun _ => continuous_fst)).subtype_mk
            _))⟩
  have hΦ : ∀ t x, atVertex (Φ (t, x)) = j x := fun t x =>
    Prod.ext rfl (Prod.ext rfl (ExtSimplex.eq_vertex_zero _).symm)
  have hσp : f ≫ SSet.const p = (SSet.const p : Δ[1] ⟶ _) := SSet.comp_const _ _
  have hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) (SSet.const p : Δ[1] ⟶ _) :=
    hσp ▸ ((hasUnitFaceFamily_const_iff 2 (planar E) (zeroIndex 0) p).2 hp).comp f
  have hspat : ∀ i : Fin 2, StableStrTuple.spatial (fun _ : Fin 1 => i)
      (SSet.yonedaEquiv (SSet.const p : Δ[1] ⟶ _)) = p := fun i => by
    refine (StableStrTuple.spatial_comp (fun _ : Fin 1 => i) (fun _ : Fin 2 => (0 : Fin 1))
      p).symm.trans ?_
    exact (congrArg (fun v => StableStrTuple.spatial v p)
      (show ((fun _ : Fin 2 => (0 : Fin 1)) ∘ fun _ : Fin 1 => i) = id from
        Subsingleton.elim _ _)).trans
      p.spatial_id
  have hg := familyLift_const 2 (planar E) (zeroIndex 0) p hp hσ
  have hge : familyLift 2 (planar E) (zeroIndex 0) (SSet.const p : Δ[1] ⟶ _) hσ ≫ g =
      SSet.const (g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp)) :=
    (congrArg (· ≫ g) hg).trans (SSet.const_comp _ _)
  have key := colouredVector_comp_pathHom g Λ v hv hp hp
    (SSet.const p : Δ[1] ⟶ _) hσ (hspat 0) (hspat 1) Φ ?_ ?_ (fun t x => ?_) hC
    (exists_colour_of_bundleClass W hW hS j hj hjp (classPullback c ⟦W⟧)).choose_spec.1 c c'
    (fun x => (congrArg C (hΦ 0 x)).trans (hc x))
    (fun x => (congrArg _ (hΦ 1 x)).trans (hc' x))
    (homotopic_of_classPullback_eq hS W hW hP.symm)
    ((congrArg (intervalVertex 0 ≫ ·) hge).trans (SSet.comp_const _ _))
    ((congrArg (intervalVertex 1 ≫ ·) hge).trans (SSet.comp_const _ _))
  · refine Eq.trans ?_ key
    symm
    have : ∀ {δ : Δ[1] ⟶ D.obj (op (zeroIndex (m + 1)))} {a : D.Obj} (_ : δ = SSet.const a)
        (h₀ : intervalVertex 0 ≫ δ = SSet.const a) (h₁ : intervalVertex 1 ≫ δ = SSet.const a),
        pathHom δ h₀ h₁ = 𝟙 (hoCat.mk a) := by
      rintro δ a rfl h₀ h₁
      exact pathHom_const h₀ h₁
    rw [this hge, Λ.map_id, Category.comp_id]
  · rintro ⟨t, x⟩ ⟨t', x'⟩ h
    refine Prod.ext ?_ (hj.injective ?_)
    · have := congrArg (fun z : TotalInf 2 1 => z.2.2.1 1) h
      simpa [Φ, timePoint] using this
    · rw [← hΦ t x, ← hΦ t' x', h]
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h : TotalInf.map (fun _ : Fin 2 => (0 : Fin 1)) z.1.1 ∈
          GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) := ⟨_, hz, rfl⟩
      rw [hjp] at h
      obtain ⟨x, hx⟩ := h
      exact ⟨(z.1.1.2.2.1 1, x), Prod.ext (congrArg Prod.fst hx :) (Prod.ext
        (congrArg (fun w => w.2.1) hx :)
        ((congrArg timePoint (funext fun i => by fin_cases i; rfl)).trans
          (timePoint_tail z.1.1.2.2)))⟩
    · rintro ⟨⟨t, x⟩, rfl⟩
      have h : j x ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) := hjp ▸ ⟨x, rfl⟩
      obtain ⟨w, hw, hwx⟩ := h
      refine ⟨((Φ (t, x), w.1.2), w.2), ?_, rfl⟩
      have e : TotalInf.map (fun _ : Fin 2 => (0 : Fin 1)) (Φ (t, x)) = w.1.1 :=
        (Eq.trans (b := j x) (Prod.ext rfl (Prod.ext rfl ((ExtSimplex.eq_vertex_zero _).trans
          (ExtSimplex.eq_vertex_zero _).symm))) hwx.symm)
      change ((TotalInf.map (fun _ : Fin 2 => (0 : Fin 1)) (Φ (t, x)), w.1.2), w.2) ∈ p.1.2 0
      rw [e]
      exact hw
  · simp [Φ, timePoint]

include hv hp in
/-- **Naturality of the vectors of bundles.** A path of structured surfaces that moves `S` to
`S'` along `h` carries the vector of every class to that of its pull-back along the inverse. -/
theorem bundleVector_comp_pathHom
    (hp' : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p')
    (j' : C(S', TotalInf 2 0)) (hj' : IsEmbedding j')
    (hjp' : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p'.1.2 0) = range j') (h : S ≃ₜ S')
    (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
    (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
    (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p)
    (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p')
    (Φ : C(ℝ × S, TotalInf 2 1)) (hinj : Function.Injective Φ)
    (hrange : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((SSet.yonedaEquiv σ).1.2 0) = range Φ)
    (htime : ∀ t x, (Φ (t, x)).2.2.1 1 = t)
    (hΦ₀ : ∀ x, atVertex (Φ (0, x)) = j x) (hΦ₁ : ∀ x, atVertex (Φ (1, x)) = j' (h x))
    (e₀ : intervalVertex 0 ≫ familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ g =
      SSet.const (g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp)))
    (e₁ : intervalVertex 1 ≫ familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ g =
      SSet.const (g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p' hp')))
    (P : BundleClass G S) :
    bundleVector g Λ v W hW hS hp j hj hjp P ≫
        Λ.map (pathHom (familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ g) e₀ e₁) =
      bundleVector g Λ v W hW hS' hp' j' hj' hjp'
        (classPullback (h.symm : C(S', S)) P) := by
  obtain ⟨c, hc, hP⟩ := (exists_colour_of_bundleClass W hW hS j hj hjp P).choose_spec.2
  obtain ⟨c', hc', hP'⟩ := (exists_colour_of_bundleClass W hW hS' j' hj' hjp'
    (classPullback (h.symm : C(S', S)) P)).choose_spec.2
  refine colouredVector_comp_pathHom g Λ v hv hp hp' σ hσ hσ₀ hσ₁ Φ hinj hrange
    htime _ _ c (c'.comp (h : C(S, S'))) (fun x => (congrArg _ (hΦ₀ x)).trans (hc x))
    (fun x => (congrArg _ (hΦ₁ x)).trans (hc' (h x)))
    (homotopic_of_classPullback_eq hS W hW ?_) e₀ e₁
  rw [← classPullback_comp c' (h : C(S, S')), hP', ← hP, classPullback_comp, classPullback_comp]
  exact congrArg (classPullback · ⟦W⟧) (ContinuousMap.ext fun x => by simp)

end FusionFieldTheory
