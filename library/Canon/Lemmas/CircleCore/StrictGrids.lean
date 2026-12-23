import Canon.Lemmas.CircleCore.StrictChains
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.LoopEquivalence
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.InducedIsos
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopPullback

/-!
# Strict grids of double loops

The strict grids of endomorphisms of the identity of an object `x` are the cells of a multiple
simplicial space with vertices `x` in the first two directions. In an injectively fibrant fold Segal
space the strict double loops have the same homotopy category as the double loops.

## Main definitions and results

* `AdditionalLemmas.CircleCore.strictGrids x a b`: the strict grids, with their structure maps
  `strictGrids.map` and the maps `strictGrids.lift` to them.
* `AdditionalLemmas.CircleCore.toGrids`, `AdditionalLemmas.CircleCore.toLoops`: strict grids as grids, strict
  double loops as double loops.
* `AdditionalLemmas.CircleCore.isEquivalence_toLoops`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

section Chains

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj)

/-- The degenerate chains, as a map from the point. -/
def degenerateChain (a : SimplexCategory) :
    (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}) ⟶ strictChains y a :=
  strictChains.lift (Y.objPoint y ≫ Y.curry.map (SimplexCategory.const a ⦋0⦌ 0).op) fun v => by
    rw [Category.assoc, ← Functor.map_comp, ← op_comp, show SimplexCategory.const ⦋0⦌ a v ≫
      SimplexCategory.const a ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl

/-- The strict chain of identities of `y`. -/
def strictIdentities (a : SimplexCategory) : (strictChains y a).Obj :=
  SSet.yonedaEquiv ((degenerateChain y a).app (op (zeroIndex n)))

/-- It is the chain of identities. -/
theorem objMap_toEndChains (a : SimplexCategory) :
    objMap (toEndChains a) (strictIdentities y a) = idChain Y y a := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.comp_lift (NatTrans.congr_app (strictChains.ι_comp_vertices a) _) _).trans ?_
  exact hoPullback.lift_congr _ rfl (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Structure maps preserve the strict chains of identities. -/
theorem objMap_strictChains_map {a b : SimplexCategory} (φ : b ⟶ a) :
    objMap (strictChains.map φ) (strictIdentities y a) = strictIdentities y b := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  have h : degenerateChain y a ≫ strictChains.map φ = degenerateChain y b := by
    rw [← cancel_mono (strictChains.ι y b)]
    refine (Category.assoc _ _ _).trans ((congrArg (Y.objPoint y ≫ ·)
      ((Y.curry.map_comp _ φ.op).symm.trans (congrArg Y.curry.map ?_))))
    exact Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact NatTrans.congr_app h _

end Chains

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} (x : X.Obj)

/-- The strict grids of endomorphisms of the identity of `x`: cells with vertices `x` in the first
two directions. -/
abbrev strictGrids (a b : SimplexCategory) : NUpleSimplicialSpace.{u} (n + 1) :=
  strictChains (strictIdentities x a) b

variable {x}

/-- The structure maps of strict grids. -/
def strictGrids.map {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    strictGrids x a b ⟶ strictGrids x a' b' :=
  strictChains.push (strictChains.map φ) (objMap_strictChains_map x φ) b ≫ strictChains.map ψ

/-- The underlying cells of strict grids. -/
def strictGrids.ι (a b : SimplexCategory) :
    strictGrids x a b ⟶ (X.curry.obj (op a)).curry.obj (op b) :=
  strictChains.ι _ b ≫ (curryMap (strictChains.ι x a)).app (op b)

instance (a b : SimplexCategory) : Mono (strictGrids.ι (x := x) a b) := by
  have (M : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
      Mono (((curryMap (strictChains.ι x a)).app (op b)).app M) :=
    inferInstanceAs (Mono ((strictChains.ι x a).app (op ((consFunctor _).obj (b, M.unop)))))
  have : Mono ((curryMap (strictChains.ι x a)).app (op b)) := NatTrans.mono_of_mono_app _
  exact mono_comp _ _

theorem strictGrids.map_ι {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    strictGrids.map (x := x) φ ψ ≫ strictGrids.ι a' b' =
      strictGrids.ι a b ≫ (curryMap (X.curry.map φ.op)).app (op b) ≫
        (X.curry.obj (op a')).curry.map ψ.op :=
  rfl

/-- The underlying cell of the strict chain of identities. -/
theorem ι_strictIdentities (a : SimplexCategory) :
    objMap (strictChains.ι x a) (strictIdentities x a) =
      (X.map (toZero ((consFunctor _).obj (a, zeroIndex (n + 2)))).op).app (op ⦋0⦌) x := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv (SSet.const_comp (X := Δ[0]) _ _)).trans
    ((SSet.yonedaEquiv_const _).trans ?_)
  have h : (toZero ((consFunctor _).obj (⦋0⦌, zeroIndex (n + 2)))).op ≫ ((consFunctor _).map
      (Prod.mkHom (SimplexCategory.const a ⦋0⦌ 0) (𝟙 (zeroIndex (n + 2))))).op =
        (toZero ((consFunctor _).obj (a, zeroIndex (n + 2)))).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  exact congrArg (fun q => q.app (op ⦋0⦌) x) ((X.map_comp _ _).symm.trans (congrArg X.map h))

/-- A map to cells with vertices `x` in the first two directions, as a map to strict grids. -/
def strictGrids.lift {Z : NUpleSimplicialSpace.{u} (n + 1)} {a b : SimplexCategory}
    (f : Z ⟶ (X.curry.obj (op a)).curry.obj (op b))
    (h₀ : ∀ v M, f.app M ≫
      ((curryMap (X.curry.map (SimplexCategory.const ⦋0⦌ a v).op)).app (op b)).app M =
        SSet.const ((X.map (toZero _).op).app (op ⦋0⦌) x))
    (h₁ : ∀ w M, f.app M ≫
      ((X.curry.obj (op a)).curry.map (SimplexCategory.const ⦋0⦌ b w).op).app M =
        SSet.const ((X.map (toZero _).op).app (op ⦋0⦌) x)) :
    Z ⟶ strictGrids x a b :=
  let g : Z ⟶ (strictChains x a).curry.obj (op b) :=
    { app M :=
        { app l := ↾fun p => ⟨(f.app M).app l p, fun v =>
            congrArg (fun q => q.app l p) (h₀ v M)⟩
          naturality l l' θ := ConcreteCategory.hom_ext _ _ fun p =>
            Subtype.ext (NatTrans.naturality_apply (f.app M) θ p) }
      naturality M M' φ := by
        ext l p
        exact Subtype.ext (congrArg (fun q => q.app l p) (f.naturality φ)) }
  strictChains.lift g fun w => by
    ext M l p
    refine Subtype.ext ((congrArg (fun q => q.app l p) (h₁ w M)).trans ?_)
    have h := congrArg (fun q => (q.app M).app l ((toPoint Z).app M |>.app l p))
      (objPoint_comp_curryMap (strictChains.ι x a) (strictIdentities x a))
    refine Eq.trans ?_ h.symm
    rw [ι_strictIdentities]
    have h' : (toZero ((consFunctor (n + 2)).obj (a, zeroIndex (n + 2)))).op ≫
        ((consFunctor (n + 2)).map (Prod.mkHom (𝟙 a)
          (toZero ((consFunctor (n + 1)).obj (⦋0⦌, M.unop))))).op = (toZero _).op :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    exact congrArg (fun q => (SSet.const (q.app (op ⦋0⦌) x)).app l p)
      ((congrArg X.map h').symm.trans (X.map_comp _ _))

/-- Strict grids as grids. -/
def toGrids (a b : SimplexCategory) : strictGrids x a b ⟶ gridSpace X x a b :=
  toEndChains b ≫ endChainsPush (toEndChains a) (objMap_toEndChains x a) b

/-- Strict grids as grids, under structure maps. -/
theorem toGrids_comp_map {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    toGrids a b ≫ gridMap X x φ ψ = strictGrids.map φ ψ ≫ toGrids a' b' := by
  have h : endChainsPush (toEndChains a) (objMap_toEndChains x a) b ≫
      endChainsPush (endChainsMap x φ) (objMap_endChainsMap_idChain x φ) b =
        endChainsPush (strictChains.map φ) (objMap_strictChains_map x φ) b ≫
          endChainsPush (toEndChains a') (objMap_toEndChains x a') b :=
    (endChainsPush_comp _ _ _ _ b).trans (Eq.trans
      (endChainsPush_congr (toEndChains_comp_map φ) _ _ b) (endChainsPush_comp _ _ _ _ b).symm)
  have paste {C : Type _} [Category C] {A B G G' G'' A' B' A'' B'' : C} {e : A ⟶ B} {p : B ⟶ G}
      {q : G ⟶ G'} {m : G' ⟶ G''} {s : A ⟶ A'} {e' : A' ⟶ B'} {p' : B' ⟶ G'} {t : A' ⟶ A''}
      {e'' : A'' ⟶ B''} {p'' : B'' ⟶ G''} {k : B ⟶ B'} {l : B' ⟶ B''} (h : p ≫ q = k ≫ p')
      (h₁ : l ≫ p'' = p' ≫ m) (h₂ : e ≫ k = s ≫ e') (h₃ : e' ≫ l = t ≫ e'') :
      (e ≫ p) ≫ q ≫ m = (s ≫ t) ≫ e'' ≫ p'' := by
    rw [Category.assoc, reassoc_of% h, ← h₁, reassoc_of% h₂, reassoc_of% h₃, Category.assoc]
  exact paste h (endChainsMap_comp_endChainsPush (toEndChains a') (objMap_toEndChains x a') ψ)
    (toEndChains_comp_push (strictChains.map φ) (objMap_strictChains_map x φ) b)
    (toEndChains_comp_map ψ)

/-- Strict double loops as double loops. -/
def toLoops : strictGrids x ⦋1⦌ ⦋1⦌ ⟶ (X.homSpace x x).homSpace (X.idHom x) (X.idHom x) :=
  toGrids ⦋1⦌ ⦋1⦌ ≫ gridColumn X x (𝟙 ⦋1⦌) ≫ chainEdge (X.idHom x) (𝟙 ⦋1⦌)

/-- The cells of a strict grid. -/
theorem toGrids_comp_cell {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) :
    toGrids a b ≫ gridColumn X x f ≫ chainEdge (X.idHom x) g = strictGrids.map f g ≫ toLoops := by
  have h := gridMap_comp_gridColumn (X := X) (x := x) f g (𝟙 ⦋1⦌)
  have h₁ := endChainsMap_comp_chainEdge (X.idHom x) g (𝟙 ⦋1⦌)
  rw [Category.id_comp] at h h₁
  rw [toLoops, ← reassoc_of% toGrids_comp_map f g, reassoc_of% h, h₁]

/-- Strict double loops as double loops of strict arrows, followed by the map of double loops. -/
theorem toLoops_eq {h : objMap (toEndChains ⦋1⦌ ≫ chainEdge x (𝟙 ⦋1⦌)) (strictIdentities x ⦋1⦌) =
      X.idHom x} :
    toLoops (x := x) = toEndChains ⦋1⦌ ≫ chainEdge (strictIdentities x ⦋1⦌) (𝟙 ⦋1⦌) ≫
      homSpaceMapOfEq (toEndChains ⦋1⦌ ≫ chainEdge x (𝟙 ⦋1⦌)) h h := by
  have h₁ := endChainsPush_comp (toEndChains ⦋1⦌) (chainEdge x (𝟙 ⦋1⦌)) (objMap_toEndChains x ⦋1⦌)
    (objMap_chainEdge_idChain x (𝟙 ⦋1⦌)) ⦋1⦌
  have h₂ := chainEdge_comp_homSpaceMapOfEq (toEndChains ⦋1⦌ ≫ chainEdge x (𝟙 ⦋1⦌)) h (𝟙 ⦋1⦌)
  have paste {C : Type _} [Category C] {A B G G' G'' K : C} {e : A ⟶ B} {p : B ⟶ G}
      {q : G ⟶ G'} {m : G' ⟶ G''} {r : B ⟶ G'} {c : B ⟶ K} {k : K ⟶ G''} (h₁ : p ≫ q = r)
      (h₂ : c ≫ k = r ≫ m) : (e ≫ p) ≫ q ≫ m = e ≫ c ≫ k := by
    rw [h₂, Category.assoc, reassoc_of% h₁]
  exact paste h₁ h₂

/-- **Strict double loops are double loops**, up to weak equivalence, if the multiple simplicial
space is injectively fibrant. -/
theorem isWeakEquivalence_toLoops (hX : IsInjectivelyFibrant X) (M) :
    IsWeakEquivalence ((toLoops (x := x)).app M) := by
  have h : objMap (toEndChains ⦋1⦌ ≫ chainEdge x (𝟙 ⦋1⦌)) (strictIdentities x ⦋1⦌) = X.idHom x :=
    (congrArg (objMap (chainEdge x (𝟙 ⦋1⦌))) (objMap_toEndChains x ⦋1⦌)).trans
      (objMap_chainEdge_idChain x (𝟙 ⦋1⦌))
  have hs := isInjectivelyFibrant_strictChains (y := x) hX ⦋1⦌
  have hi {m : ℕ} {Y : NUpleSimplicialSpace.{u} (m + 1)} (y : Y.Obj) (M) :
      IsWeakEquivalence ((chainEdge y (𝟙 ⦋1⦌)).app M) := by
    have := isIso_endChainsOneToHom y
    rw [chainEdge, show endChainsMap y (𝟙 ⦋1⦌) = 𝟙 _ from (endChains Y y).map_id (op ⦋1⦌),
      Category.id_comp]
    exact isWeakEquivalence_of_isIso _
  rw [toLoops_eq (h := h)]
  refine (isWeakEquivalence_toEndChains hs ⦋1⦌ M).comp ((hi _ M).comp ?_)
  exact isWeakEquivalence_homSpaceMapOfEq_app _ h h (kanComplex_obj hs)
    (kanComplex_homSpace_obj (kanComplex_obj hX) x x)
    (fun M => (isWeakEquivalence_toEndChains hX ⦋1⦌ M).comp (hi _ M)) M

/-- A levelwise weak equivalence to a Segal space gives an equivalence of homotopy categories. -/
theorem isEquivalence_hoCat_map_of_target {Z Z' : NUpleSimplicialSpace.{u} 1} (f : Z ⟶ Z')
    (hf : ∀ M, IsWeakEquivalence (f.app M)) (kZ : ∀ M, SSet.KanComplex (Z.obj M))
    (kZ' : ∀ M, SSet.KanComplex (Z'.obj M)) (hZ' : IsSegalSpace Z'.zeroSlice) :
    (hoCat.map f).IsEquivalence :=
  BraidedDualizability.FFT.isEquivalence_hoCatMap f hf kZ kZ'
    ((isSegalSpace_iff_of_isWeakEquivalence
      (Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex 0))))
      (fun _ => hf _) (fun _ => kZ _) fun _ => kZ' _).2 hZ')

/-- The levels of the strict double loops are Kan complexes. -/
theorem kanComplex_strictGrids (hX : IsInjectivelyFibrant X) (a b : SimplexCategory) (M) :
    SSet.KanComplex ((strictGrids x a b).obj M) :=
  kanComplex_obj (isInjectivelyFibrant_strictChains (isInjectivelyFibrant_strictChains hX a) b) M

theorem kanComplex_loops (hX : IsInjectivelyFibrant X) (M) :
    SSet.KanComplex (((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).obj M) :=
  kanComplex_homSpace_obj (kanComplex_homSpace_obj (kanComplex_obj hX) x x) _ _ M

theorem isNFoldSegal_loops (hX : IsNFoldSegal X) :
    IsNFoldSegal ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) :=
  (hX.homSpace x x).homSpace _ _

/-- **Strict double loops have the homotopy category of all double loops**, in an injectively
fibrant threefold Segal space. -/
theorem isEquivalence_toLoops {X : NUpleSimplicialSpace.{u} 3} {x : X.Obj}
    (hX : IsInjectivelyFibrant X) (hS : IsNFoldSegal X) :
    (hoCat.map (toLoops (n := 0) (X := X) (x := x))).IsEquivalence :=
  isEquivalence_hoCat_map_of_target (toLoops (n := 0)) (isWeakEquivalence_toLoops (n := 0) hX)
    (kanComplex_strictGrids (n := 0) hX _ _) (kanComplex_loops (n := 0) hX)
    (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      (isNFoldSegal_loops (n := 0) hS))

end AdditionalLemmas.CircleCore
