import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.FusionFieldTheory.GradedVect.Proofs.Scalar.LoopClass
import Canon.FusionFieldTheory.Proofs.Boundary.EdgeLoops
import Canon.FusionFieldTheory.Proofs.Converse.PinnedInclusion
import Canon.FusionFieldTheory.Proofs.RotationSphere.PathMorphisms
import Canon.HigherCat.Core
import Canon.HigherCat.HoInvertible.Witnesses.EdgeClass
import Canon.HigherCat.NCategory
import Canon.Lemmas.HigherCat.ToComponents

/-!
# Paths of objects and isomorphisms

In a complete Segal space the components of the paths between two objects are the isomorphisms
between them in the homotopy category, naturally in maps of spaces, and the paths are homotopy
discrete where the arrows are.

## Main definitions

* `HigherFusion.objPaths p q`: the space of paths between two objects.
* `HigherFusion.pathHom c`: the morphism of a component.

## Main results

* `HigherFusion.pathHom_injective`, `exists_pathHom_eq`, `pathHom_map`, `pathHom_const`
* `HigherFusion.isHomotopicallyDiscrete_objPaths`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory

noncomputable section

namespace HigherFusion

variable {V W : NUpleSimplicialSpace.{0} 1} (p q : V.Obj)

/-- The space of paths between two objects. -/
abbrev objPaths : SSet.{0} :=
  hoPullback (SSet.const p : Δ[0] ⟶ V.core) (SSet.const q : Δ[0] ⟶ V.core)

/-- The objects as the lowest level of the arrows. -/
abbrev toLevel (V : NUpleSimplicialSpace.{0} 1) : V.core ⟶ V.zeroSlice _⦋0⦌ :=
  V.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op

/-- A path between objects as an arrow. -/
def pathSpaceArrows : objPaths p q ⟶ mapSpace V.zeroSlice (V.objZero p) (V.objZero q) :=
  hoPullback.map (𝟙 Δ[0]) (𝟙 Δ[0]) (toLevel V)
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm) ≫
    Core.pathToInvArrow V.zeroSlice (V.objZero p) (V.objZero q) ≫
      Core.invMapInclusion V.zeroSlice (V.objZero p) (V.objZero q)

variable {p q}

/-- The morphism of a component of arrows. -/
def arrowClassHom (c : SSet.π₀ (mapSpace V.zeroSlice (V.objZero p) (V.objZero q))) :
    hoCat.mk p ⟶ hoCat.mk q :=
  SSet.π₀.lift (fun a : (V.homSpace p q).Obj => hoCat.homMk a)
    (fun _ _ e => hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_edge _ e)) c

/-- The morphism of a component of paths between two objects. -/
def pathHom (c : SSet.π₀ (objPaths p q)) : hoCat.mk p ⟶ hoCat.mk q :=
  arrowClassHom (SSet.mapπ₀ (pathSpaceArrows p q) c)

/-- Every point of the paths between two vertices is a path. -/
theorem exists_pathVertex_eq {K : SSet.{0}} {x y : K _⦋0⦌}
    (v : (hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)) _⦋0⦌) :
    ∃ (Q : Δ[1] ⟶ K) (h₀ : intervalVertex 0 ≫ Q = SSet.const x)
      (h₁ : intervalVertex 1 ≫ Q = SSet.const y), pathVertex Q h₀ h₁ = v := by
  let f : Δ[0] ⟶ K := SSet.const x
  let g : Δ[0] ⟶ K := SSet.const y
  obtain ⟨Q, hQ⟩ := pathSpace.exists_ofHom_eq (SSet.yonedaEquiv.symm v ≫ hoPullback.path f g)
  have h₀ : intervalVertex 0 ≫ Q = SSet.const x := by
    refine (pathSpace.ofHom_ev Q 0).symm.trans ?_
    rw [hQ, Category.assoc, ← hoPullback.condition₀]
    exact SSet.comp_const (SSet.yonedaEquiv.symm v ≫ hoPullback.fst f g) x
  have h₁ : intervalVertex 1 ≫ Q = SSet.const y := by
    refine (pathSpace.ofHom_ev Q 1).symm.trans ?_
    rw [hQ, Category.assoc, ← hoPullback.condition₁]
    exact SSet.comp_const (SSet.yonedaEquiv.symm v ≫ hoPullback.snd f g) y
  refine ⟨Q, h₀, h₁, ?_⟩
  refine (congrArg SSet.yonedaEquiv (hoPullback.hom_ext (f := f) (g := g)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    ?_)).trans (Equiv.apply_symm_apply _ v)
  exact (hoPullback.mk_path _ _ _ _ _).trans hQ

/-- A map carries the point of a path to the point of its image. -/
theorem map_pathVertex {K L : SSet.{0}} {x y : K _⦋0⦌} {x' y' : L _⦋0⦌} (φ : K ⟶ L)
    (hx : (SSet.const x : Δ[0] ⟶ K) ≫ φ = 𝟙 _ ≫ SSet.const x')
    (hy : (SSet.const y : Δ[0] ⟶ K) ≫ φ = 𝟙 _ ≫ SSet.const y') (Q : Δ[1] ⟶ K)
    (h₀ : intervalVertex 0 ≫ Q = SSet.const x) (h₁ : intervalVertex 1 ≫ Q = SSet.const y)
    (g₀ : intervalVertex 0 ≫ Q ≫ φ = SSet.const x')
    (g₁ : intervalVertex 1 ≫ Q ≫ φ = SSet.const y') :
    (hoPullback.map (𝟙 Δ[0]) (𝟙 Δ[0]) φ hx hy).app (op ⦋0⦌) (pathVertex Q h₀ h₁) =
      pathVertex (Q ≫ φ) g₀ g₁ := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  exact (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ (Category.comp_id _) (Category.comp_id _)
      (pathSpace.ofHom_map Q φ))

/-- The ends of the image of a path in the lowest level. -/
theorem toLevel_ends {Q : Δ[1] ⟶ V.core} {i : Fin 2} {x : V.Obj}
    (h : intervalVertex i ≫ Q = SSet.const x) :
    intervalVertex i ≫ Q ≫ toLevel V = SSet.const (V.objZero x) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toLevel V) h).trans (SSet.const_comp _ _))

/-- The morphism of a path is the one given by its image in the lowest level. -/
theorem pathHom_mk (Q : Δ[1] ⟶ V.core) (h₀ : intervalVertex 0 ≫ Q = SSet.const p)
    (h₁ : intervalVertex 1 ≫ Q = SSet.const q) :
    pathHom (SSet.π₀.mk (pathVertex Q h₀ h₁ : (objPaths p q) _⦋0⦌)) =
      hoCat.homOfPath (Q ≫ toLevel V) (toLevel_ends h₀) (toLevel_ends h₁) := by
  rw [pathHom, SSet.mapπ₀_mk]
  refine congrArg hoCat.homMk ?_
  change ((pathSpaceArrows p q).app (op ⦋0⦌)) (pathVertex Q h₀ h₁) = _
  refine (congrArg (fun v => (Core.invMapInclusion V.zeroSlice _ _).app (op ⦋0⦌)
    ((Core.pathToInvArrow V.zeroSlice _ _).app (op ⦋0⦌) v))
    (map_pathVertex (toLevel V) _ _ Q h₀ h₁ (toLevel_ends h₀) (toLevel_ends h₁))).trans ?_
  exact pathToInvArrow_pathVertex V.zeroSlice _ _ _ _ _

/-- The constant path gives the identity. -/
theorem pathHom_const (p : V.Obj) :
    pathHom (SSet.π₀.mk (pathVertex (SSet.const p) (SSet.comp_const _ _) (SSet.comp_const _ _) :
      (objPaths p p) _⦋0⦌)) = 𝟙 (hoCat.mk p) := by
  refine (pathHom_mk (SSet.const p) (SSet.comp_const _ _) (SSet.comp_const _ _)).trans ?_
  have key : ∀ (Q : Δ[1] ⟶ V.zeroSlice _⦋0⦌) (_ : Q = SSet.const (V.objZero p)) g₀ g₁,
      hoCat.homOfPath (x := p) (y := p) Q g₀ g₁ = 𝟙 (hoCat.mk p) := by
    rintro _ rfl g₀ g₁
    exact RotationSphere.homOfPath_const_eq g₀ g₁
  exact key _ (SSet.const_comp _ _) _ _

/-- A map of spaces on paths of objects. -/
abbrev objPathsMap (f : V ⟶ W) (p q : V.Obj) : objPaths p q ⟶ objPaths (objMap f p) (objMap f q) :=
  hoPullback.map (𝟙 Δ[0]) (𝟙 Δ[0]) (f.app (op (zeroIndex 1)))
    ((SSet.const_comp _ _).trans (Category.id_comp _).symm)
    ((SSet.const_comp _ _).trans (Category.id_comp _).symm)

/-- **The morphisms of paths are natural.** -/
theorem pathHom_map (f : V ⟶ W) (c : SSet.π₀ (objPaths p q)) :
    (hoCat.map f).map (pathHom c) = pathHom (SSet.mapπ₀ (objPathsMap f p q) c) := by
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨Q, h₀, h₁, rfl⟩ := exists_pathVertex_eq (K := V.core) (x := p) (y := q) v
  have e : ∀ {i : Fin 2} {x : V.Obj}, intervalVertex i ≫ Q = SSet.const x →
      intervalVertex i ≫ Q ≫ f.app (op (zeroIndex 1)) = SSet.const (objMap f x) := fun h =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (SSet.const_comp _ _))
  erw [pathHom_mk Q h₀ h₁, SSet.mapπ₀_mk]
  erw [map_pathVertex (f.app (op (zeroIndex 1))) _ _ Q h₀ h₁ (e h₀) (e h₁)]
  erw [pathHom_mk (Q ≫ f.app (op (zeroIndex 1))) (e h₀) (e h₁)]
  obtain ⟨g₀, g₁, h⟩ := RotationSphere.exists_map_homOfPath_eq f (Q ≫ toLevel V)
    (toLevel_ends h₀) (toLevel_ends h₁)
  refine h.trans ?_
  have key : ∀ (A B : Δ[1] ⟶ W.zeroSlice _⦋0⦌) (_ : A = B) a₀ a₁ b₀ b₁,
      hoCat.homOfPath (x := objMap f p) (y := objMap f q) A a₀ a₁ =
        hoCat.homOfPath (x := objMap f p) (y := objMap f q) B b₀ b₁ := by
    rintro A _ rfl _ _ _ _
    rfl
  refine key _ _ ?_ _ _ _ _
  exact (Category.assoc _ _ _).trans ((congrArg (Q ≫ ·) (f.naturality
    (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)).trans (Category.assoc _ _ _).symm)

variable (hV : IsCompleteNFoldSegal V)

include hV

/-- The paths map to the arrows by a weak homotopy equivalence onto a union of components. -/
theorem exists_pathArrows_eq (p q : V.Obj) :
    ∃ φ : objPaths p q ⟶ Core.invMapSpace V.zeroSlice (V.objZero p) (V.objZero q),
      IsWeakEquivalence φ ∧
        IsComponentInclusion (Core.invMapInclusion V.zeroSlice (V.objZero p) (V.objZero q)) ∧
        pathSpaceArrows p q = φ ≫ Core.invMapInclusion V.zeroSlice (V.objZero p) (V.objZero q) := by
  have hZ := isCompleteSegalSpace_zeroSlice hV
  have := hZ.1.1 0
  have : SSet.KanComplex V.core := hV.1.kanComplex_level _
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have ht : IsIso (toLevel V) := by
    have h : toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) =
        fun i => Fin.cases (𝟙 ⦋0⦌) (fun j => j.elim0) i :=
      funext fun i => Fin.cases (SimplexCategory.isTerminalZero.hom_ext _ _) (fun j => j.elim0) i
    have : IsIso (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) :=
      (CategoryTheory.isIso_pi_iff _).2 fun i => by
        rw [h]
        induction i using Fin.cases with
        | zero => exact IsIso.id _
        | succ j => exact j.elim0
    exact Functor.map_isIso V _
  refine ⟨_, (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso (toLevel V))
      _ _).comp (Core.isWeakEquivalence_pathToInvArrow _ _ _ hZ), ?_, (Category.assoc _ _ _).symm⟩
  exact (isComponentInclusion_invSpace_ι hZ.1.1).hoPullback_map (.of_isIso (𝟙 _))
    (.of_isIso (𝟙 _)) _ _

/-- **The morphisms of paths are isomorphisms that determine the components.** -/
theorem pathHom_injective : Function.Injective (pathHom (p := p) (q := q)) := fun c c' h => by
  obtain ⟨φ, hφ, hi, e⟩ := exists_pathArrows_eq hV p q
  have hZ := isCompleteSegalSpace_zeroSlice hV
  have := hZ.1.1 0
  have := hZ.1.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (V.zeroSlice _⦋0⦌) (V.zeroSlice _⦋0⦌)
  have : SSet.KanComplex (mapSpace V.zeroSlice (V.objZero p) (V.objZero q)) :=
    kanComplex_hoPullback _ _
  have inj : Function.Injective (arrowClassHom (p := p) (q := q)) := fun a b hab => by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    exact hoCat.π₀_mk_eq_of_homMk_eq hZ.1 hab
  refine hφ.bijective_mapπ₀.1 (injective_mapπ₀_of_componentInclusion hi ?_)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, ← e]
  exact inj h

/-- The morphism of a path is an isomorphism. -/
theorem isIso_pathHom (c : SSet.π₀ (objPaths p q)) : IsIso (pathHom c) := by
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨Q, h₀, h₁, rfl⟩ := exists_pathVertex_eq (K := V.core) (x := p) (y := q) v
  erw [pathHom_mk Q h₀ h₁]
  have := (isCompleteSegalSpace_zeroSlice hV).1.1 0
  exact RotationSphere.isIso_homOfPath_of_kan _ _ _

omit hV in
/-- Composable arrows of a complete space with composite the identity compose to it. -/
theorem isComposite_idPoint_of_homMk_comp_eq {n : ℕ} {V : NUpleSimplicialSpace.{0} (n + 1)}
    (hV : IsCompleteNFoldSegal V) {x y : V.Obj} (u : (V.homSpace x y).Obj)
    (v : (V.homSpace y x).Obj) (huv : hoCat.homMk u ≫ hoCat.homMk v = 𝟙 _) :
    IsComposite V.zeroSlice (x := V.objZero x) (y := V.objZero y) (z := V.objZero x)
      (SSet.π₀.mk u) (SSet.π₀.mk v)
      (SSet.π₀.mk (mapSpace.idPoint V.zeroSlice (V.objZero x))) := by
  have hZ := (isCompleteSegalSpace_zeroSlice hV).1
  obtain ⟨w, ⟨t, h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique hZ
    (x := V.objZero x) (y := V.objZero y) (z := V.objZero x) (SSet.π₀.mk u) (SSet.π₀.mk v)
  let t' : (V.compSpace x y x).Obj := t
  have e₁ : hoCat.homMk (objMap (V.compFirst x y x) t') = hoCat.homMk u :=
    hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₁)
  have e₂ : hoCat.homMk (objMap (V.compSecond x y x) t') = hoCat.homMk v :=
    hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₂)
  have e : hoCat.homMk (objMap (V.compComposite x y x) t') = hoCat.homMk (V.idHom x) :=
    (hoCat.homMk_comp t').symm.trans
      ((congrArg₂ (· ≫ ·) e₁ e₂).trans (huv.trans (hoCat.homMk_idHom x).symm))
  exact ⟨t, h₁, h₂, (π₀_mk_eq_of_homMk_eq hV e).trans
    (congrArg SSet.π₀.mk (V.idHom_eq_idPoint x))⟩

omit hV in
/-- An arrow with invertible class is among the invertible arrows. -/
theorem exists_invMapInclusion_eq_of_isIso {n : ℕ} {V : NUpleSimplicialSpace.{0} (n + 1)}
    {p q : V.Obj} (hV : IsCompleteNFoldSegal V) (a : (V.homSpace p q).Obj)
    (ha : IsIso (hoCat.homMk a)) :
    ∃ v, (Core.invMapInclusion V.zeroSlice (V.objZero p) (V.objZero q)).app (op ⦋0⦌) v = a := by
  have hZ := (isCompleteSegalSpace_zeroSlice hV).1
  obtain ⟨g, hg₁, hg₂⟩ := ha
  obtain ⟨g, rfl⟩ := hoCat.exists_homMk_eq hZ g
  have g₁ := isComposite_idPoint_of_homMk_comp_eq hV a g hg₁
  have g₂ := isComposite_idPoint_of_homMk_comp_eq hV g a hg₂
  let a' : (mapSpace V.zeroSlice (V.objZero p) (V.objZero q)) _⦋0⦌ := a
  obtain ⟨b, r, s, hr₀, hr₁, hs₀, hs₁, e⟩ :=
    mapSpace.exists_eq_pathPoint V.zeroSlice (SSet.yonedaEquiv.symm a')
  have e' : a' = SSet.yonedaEquiv (mapSpace.pathPoint V.zeroSlice b r s hr₀ hr₁ hs₀ hs₁) :=
    (Equiv.apply_symm_apply _ a').symm.trans (congrArg SSet.yonedaEquiv e)
  refine (Core.exists_invMapInclusion_eq_iff V.zeroSlice _ _ a').2 ?_
  have hfst : (hoPullback.fst _ _ :
      mapSpace V.zeroSlice (V.objZero p) (V.objZero q) ⟶ _).app (op ⦋0⦌) a' = b := by
    refine (congrArg _ e').trans ((SSet.yonedaEquiv_comp _ _).symm.trans ?_)
    exact (congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans
      (SSet.yonedaEquiv_const b)
  refine hfst ▸ (isInvertible_iff_pathPoint V.zeroSlice hZ.1 b r s hr₀ hr₁ hs₀ hs₁).2 ?_
  rw [← e']
  exact ⟨⟨_, g₁⟩, _, g₂⟩

/-- **Every isomorphism is the morphism of a path.** -/
theorem exists_pathHom_eq (u : hoCat.mk p ⟶ hoCat.mk q) [IsIso u] : ∃ c, pathHom c = u := by
  obtain ⟨φ, hφ, -, e⟩ := exists_pathArrows_eq hV p q
  have hZ := (isCompleteSegalSpace_zeroSlice hV).1
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hZ u
  obtain ⟨v, hv⟩ := exists_invMapInclusion_eq_of_isIso hV a inferInstance
  obtain ⟨c, hc⟩ := hφ.bijective_mapπ₀.2 (SSet.π₀.mk v)
  refine ⟨c, ?_⟩
  refine congrArg arrowClassHom (a₂ := SSet.π₀.mk a) ?_
  rw [e, SSet.mapπ₀_comp_apply, hc, SSet.mapπ₀_mk, hv]
  rfl

/-- **Where the arrows are homotopy discrete, so are the paths.** -/
theorem isHomotopicallyDiscrete_objPaths
    (hd : IsHomotopicallyDiscrete ((V.homSpace p q).obj (op (zeroIndex 0)))) :
    IsHomotopicallyDiscrete (objPaths p q) := by
  obtain ⟨φ, hφ, hi, -⟩ := exists_pathArrows_eq hV p q
  have hZ := isCompleteSegalSpace_zeroSlice hV
  have := hZ.1.1 0
  have := hZ.1.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (V.zeroSlice _⦋0⦌) (V.zeroSlice _⦋0⦌)
  let M := mapSpace V.zeroSlice (V.objZero p) (V.objZero q)
  have : SSet.KanComplex M := kanComplex_hoPullback _ _
  have : SSet.KanComplex (discrete.obj (SSet.π₀ M)) := discrete_kanComplex _
  let ι := Core.invMapInclusion V.zeroSlice (V.objZero p) (V.objZero q)
  refine (isWeakEquivalence_toComponents_iff_of_isWeakEquivalence hφ).2 ?_
  refine IsComponentInclusion.isWeakEquivalence hi
    (IsComponentInclusion.discrete_map (injective_mapπ₀_of_componentInclusion hi))
    (f := discreteHomEquiv.symm id) ?_ ?_ hd
  · refine discrete_hom_ext fun a => ?_
    change SSet.mapπ₀ ι ((discreteHomEquiv.symm id).app (op ⦋0⦌) a) =
      (discreteHomEquiv.symm id).app (op ⦋0⦌) (ι.app (op ⦋0⦌) a)
    rw [discreteHomEquiv_symm_app, discreteHomEquiv_symm_app]
    exact SSet.mapπ₀_mk _ _
  · rintro x ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    refine (hi.mem_range_of_π₀_eq ?_).1 ⟨a, rfl⟩
    rw [← SSet.mapπ₀_mk]
    exact hc.trans (discreteHomEquiv_symm_app _ _)

end HigherFusion
