import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Exact
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.ModelDual
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Realize
import Canon.CobordismLow.DimensionOne.Proofs.Power.Duals

/-!
# Goodness is constant on components

A path of pairings gives a path of their points, a path of their units and a path of their
arrows, so isomorphisms of the points and the units which carry the arrow of its start to that of
its end.  Hence goodness of a pairing only depends on its component.

## Main results

* `CobordismLow.DimensionOne.exists_iso_pairingHom_of_path`
* `CobordismLow.DimensionOne.isGoodPairing_iff_of_edge`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {G : Diagram}

/-- A vertex of the arrow of a path of pairings is the image of the matching path of its
objects. -/
theorem comp_arrow_vertex_eq (γ : Δ[1] ⟶ mapSpace dualBase G) {i j : Fin 2}
    (hij : j = i.succAbove 0) {m : SegalGamma} {u : (m, (Index.mk 1 0).2) ⟶ Index.mk 1 0}
    {φ : m ⟶ (1 : ℕ)} (hu : u = (φ, 𝟙 _)) {f : corep (m, (Index.mk 1 0).2) ⟶ dualBase}
    (hf : corepMap (endArrow i) ≫ dualBase.arrow = corepMap u ≫ f) :
    (γ ≫ (Canon.mapSpace.precomp dualBase.arrow G ≫ (Canon.mapSpace.evalCorep _ G).hom) ≫
        G.map arrowLevel) ≫
        ((levelsOf G).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
      (γ ≫ (Canon.mapSpace.precomp f G ≫ (Canon.mapSpace.evalCorep _ G).hom) ≫
          ((levelsOf G).obj m).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) ≫
        (Bridge.zeroSliceMap ((levelsOf G).map φ)).app (op ⦋0⦌) := by
  let toSlice := fun m : SegalGamma =>
    ((levelsOf G).obj m).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (γ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  have e₁ : G.map arrowLevel ≫
      ((levelsOf G).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        G.map (endArrow i) ≫ toSlice _ := by
    refine (G.map_comp arrowLevel (vertexLevel j)).symm.trans
      ((congrArg G.map (arrowLevel_comp_vertexLevel i j hij)).trans (G.map_comp _ _))
  have e₂ : toSlice m ≫ (Bridge.zeroSliceMap ((levelsOf G).map φ)).app (op ⦋0⦌) =
      G.map u ≫ toSlice _ := by
    subst hu
    exact ((levelsOf G).map φ).naturality _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans (Eq.trans ?_
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₂)).symm))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toSlice _)
    (precomp_evalCorep_map_eq _ _ hf)).trans (Category.assoc _ _ _))

/-- A path of pairings gives isomorphisms of the points and of the units which carry the arrow of
its start to that of its end. -/
theorem exists_iso_pairingHom_of_path (hK : ∀ d, SSet.KanComplex (G.obj d))
    (hA : IsSymmetricMonoidal (levelsOf G)) {p q : (mapSpace dualBase G) _⦋0⦌}
    (γ : Δ[1] ⟶ mapSpace dualBase G) (h₀ : intervalVertex 0 ≫ γ = SSet.const p)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const q) :
    ∃ (Φ : hoCat.mk (X := (levelsOf G).obj (2 : ℕ)) (pairingPoints p) ≅
        hoCat.mk (pairingPoints q))
      (ζ : hoCat.mk (X := (levelsOf G).obj (0 : ℕ)) (pairingUnit p) ≅
        hoCat.mk (pairingUnit q)),
      (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map Φ.hom ≫
          pairingHom q =
        pairingHom p ≫
          (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![]))).map ζ.hom := by
  let A := levelsOf G
  have : ∀ (m : SegalGamma) (k : SimplexCategoryᵒᵖ),
      SSet.KanComplex ((A.obj m).zeroSlice.obj k) := fun m k => hK _
  have : ∀ (m : SegalGamma) (k l : SimplexCategoryᵒᵖ),
      SSet.KanComplex ((A.obj m).zeroSlice.obj k ⊗ (A.obj m).zeroSlice.obj l) :=
    fun m k l => Canon.kanComplex_tensor
  have : ∀ (m : SegalGamma) (k l r : SimplexCategoryᵒᵖ), SSet.KanComplex
      ((A.obj m).zeroSlice.obj k ⊗ ((A.obj m).zeroSlice.obj l ⊗ (A.obj m).zeroSlice.obj r)) :=
    fun m k l r => Canon.kanComplex_tensor
  have hS : ∀ m, IsSegalSpace (A.obj m).zeroSlice := fun m => (hA.1 m).isSegalSpace_zeroSlice
  let toSlice := fun m : SegalGamma =>
    (A.obj m).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  let γT : Δ[1] ⟶ (A.obj (2 : ℕ)).zeroSlice _⦋0⦌ :=
    γ ≫ (Canon.mapSpace.precomp dualBase.points G ≫ (Canon.mapSpace.evalCorep _ G).hom) ≫
      toSlice _
  let γU : Δ[1] ⟶ (A.obj (0 : ℕ)).zeroSlice _⦋0⦌ :=
    γ ≫ (Canon.mapSpace.precomp dualBase.unit G ≫ (Canon.mapSpace.evalCorep _ G).hom) ≫
      toSlice _
  let σ : Δ[1] ⟶ (A.obj (1 : ℕ)).zeroSlice _⦋1⦌ :=
    γ ≫ (Canon.mapSpace.precomp dualBase.arrow G ≫ (Canon.mapSpace.evalCorep _ G).hom) ≫
      G.map arrowLevel
  have hT₀ : intervalVertex 0 ≫ γT = SSet.const ((A.obj (2 : ℕ)).objZero (pairingPoints p)) := by
    rw [reassoc_of% h₀, SSet.const_comp]; rfl
  have hT₁ : intervalVertex 1 ≫ γT = SSet.const ((A.obj (2 : ℕ)).objZero (pairingPoints q)) := by
    rw [reassoc_of% h₁, SSet.const_comp]; rfl
  have hU₀ : intervalVertex 0 ≫ γU = SSet.const ((A.obj (0 : ℕ)).objZero (pairingUnit p)) := by
    rw [reassoc_of% h₀, SSet.const_comp]; rfl
  have hU₁ : intervalVertex 1 ≫ γU = SSet.const ((A.obj (0 : ℕ)).objZero (pairingUnit q)) := by
    rw [reassoc_of% h₁, SSet.const_comp]; rfl
  have hσ₀ : intervalVertex 0 ≫ σ = SSet.const (levelEdge (pairingArrow p)) := by
    rw [reassoc_of% h₀, SSet.const_comp]; rfl
  have hσ₁ : intervalVertex 1 ≫ σ = SSet.const (levelEdge (pairingArrow q)) := by
    rw [reassoc_of% h₁, SSet.const_comp]; rfl
  obtain ⟨T', k₀, k₁, hT, hT'⟩ := exists_pathHom_inv (hS _) γT hT₀ hT₁
  obtain ⟨U', l₀, l₁, hU, hU'⟩ := exists_pathHom_inv (hS _) γU hU₀ hU₁
  refine ⟨⟨pathHom γT hT₀ hT₁, pathHom T' k₀ k₁, hT, hT'⟩,
    ⟨pathHom γU hU₀ hU₁, pathHom U' l₀ l₁, hU, hU'⟩, ?_⟩
  have eT := comp_arrow_vertex_eq γ (i := 1) (j := 0) rfl (u := foldTwo) rfl dualBase.source_arrow
  have eU := comp_arrow_vertex_eq γ (i := 0) (j := 1) rfl (u := unitArrow) rfl dualBase.target_arrow
  have v : ∀ {m : ℕ} (f : A.obj m ⟶ A.obj (1 : ℕ)) {r : Δ[1] ⟶ (A.obj m).zeroSlice _⦋0⦌}
      {i : Fin 2} {x : (A.obj m).Obj}, intervalVertex i ≫ r = SSet.const ((A.obj m).objZero x) →
      intervalVertex i ≫ r ≫ (Bridge.zeroSliceMap f).app (op ⦋0⦌) =
        SSet.const ((A.obj (1 : ℕ)).objZero (objMap f x)) := fun f _ _ x h => by
    rw [← Category.assoc, h, SSet.const_comp]
    exact congrArg SSet.const
      (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality _) (op ⦋0⦌)) x)
  let fold := A.map (SegalGamma.ofFun (m' := 1) ![1, 1])
  let unit := A.map (SegalGamma.ofFun (m' := 1) ![])
  refine (congrArg (· ≫ pairingHom q) (map_pathHom fold γT hT₀ hT₁ (v fold hT₀)
    (v fold hT₁))).trans (Eq.trans ?_ (congrArg (pairingHom p ≫ ·)
      (map_pathHom unit γU hU₀ hU₁ (v unit hU₀) (v unit hU₁))).symm)
  exact (homOfEdge_comp_pathHom (hS _) σ hσ₀ hσ₁ _ _ _ _ _ _ eT.symm eU.symm (v fold hT₀)
    (v fold hT₁) (v unit hU₀) (v unit hU₁)).symm

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- Goodness of pairings is constant along edges. -/
theorem isGoodPairing_iff_of_edge (hC : IsSymmetricMonoidalComplete C)
    {Z W : (coherentNat dualBase (Functor.uncurry.obj C)) _⦋0⦌} (e : SSet.Edge Z W) :
    IsGoodPairing hC Z ↔ IsGoodPairing hC W := by
  refine and_congr ?_ ?_
  · refine nonempty_hasRightDual_hoSymmMonoidal_iff hC.1 ?_
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, SSet.π₀.sound e]
  · let θ := (Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).hom
    let γ := SSet.yonedaEquiv.symm e.edge ≫ θ
    have h₀ : intervalVertex 0 ≫ γ = SSet.const (θ.app _ Z) := by
      rw [← Category.assoc, intervalVertex_zero_comp_edge e, SSet.const_comp]
    have h₁ : intervalVertex 1 ≫ γ = SSet.const (θ.app _ W) := by
      rw [← Category.assoc, intervalVertex_one_comp_edge e, SSet.const_comp]
    obtain ⟨Φ, ζ, h⟩ := exists_iso_pairingHom_of_path
      (fun d =>
        (isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidalComplete hC)).kanComplex_obj d)
      (isSymmetricMonoidal_model hC) γ h₀ h₁
    let u := (hoCat.map ((levelsOf (model C)).map (SegalGamma.ofFun (m' := 1) ![]))).mapIso ζ
    refine ⟨fun hZ => hZ.of_iso Φ.symm u ?_, fun hW => hW.of_iso Φ u.symm ?_⟩
    · rw [← cancel_epi ((hoCat.map ((levelsOf (model C)).map
        (SegalGamma.ofFun (m' := 1) ![1, 1]))).map Φ.hom), h, ← Functor.map_comp_assoc]
      simp [u]
      rfl
    · rw [← Category.assoc, h, Category.assoc]
      simp [u, ← Functor.map_comp]
      rfl

end CobordismLow.DimensionOne
