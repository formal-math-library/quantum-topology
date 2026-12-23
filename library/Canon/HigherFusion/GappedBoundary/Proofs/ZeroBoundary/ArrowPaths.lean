/-
Points of spaces of arrows over one component of arrows.
-/
import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.LiftOver
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.LoopingSlice
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Points over one component of arrows

Two points of spaces of arrows, between possibly different objects, whose arrows lie in one
component are the ends of a path: a point of a space of arrows of the paths, between paths of
objects.  So what is invariant under evaluation of paths does not depend on the choice of ends.

* `HigherFusion.exists_arrowPath`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

section PathOfTriples

variable {A B O : SSet.{u}}

/-- Paths in a product as pairs of paths. -/
def pathPair (O : SSet.{u}) : pathSpace (O ⊗ O) ⟶ pathSpace O ⊗ pathSpace O :=
  lift ((ihom Δ[1]).map (fst O O)) ((ihom Δ[1]).map (snd O O))

/-- The ends of a pair of paths. -/
theorem pathPair_ev (O : SSet.{u}) (i : Fin 2) :
    pathPair O ≫ (pathSpace.ev O i ⊗ₘ pathSpace.ev O i) = pathSpace.ev (O ⊗ O) i := by
  rw [pathPair, lift_map, pathSpace.map_ev, pathSpace.map_ev]
  ext1 <;> simp

variable {f : A ⟶ O ⊗ O} {g : B ⟶ O ⊗ O} (q : Δ[0] ⟶ pathSpace (hoPullback f g))

/-- A path of triples as a triple of paths. -/
def pathTriple :
    Δ[0] ⟶ hoPullback ((ihom Δ[1]).map f ≫ pathPair O)
      (q ≫ (ihom Δ[1]).map (hoPullback.snd f g) ≫ (ihom Δ[1]).map g ≫ pathPair O) :=
  hoPullback.mk (q ≫ (ihom Δ[1]).map (hoPullback.fst f g)) (𝟙 _)
    (q ≫ (ihom Δ[1]).map (hoPullback.path f g) ≫ pathSpace.flip _ ≫ (ihom Δ[1]).map (pathPair O))
    (by
      simp only [Category.assoc, pathSpace.map_ev, pathSpace.flip_ev_assoc]
      rw [← Functor.map_comp_assoc, hoPullback.condition₀, ← Functor.map_comp_assoc])
    (by
      simp only [Category.assoc, pathSpace.map_ev, pathSpace.flip_ev_assoc, Category.id_comp]
      rw [← Functor.map_comp_assoc, hoPullback.condition₁, ← Functor.map_comp_assoc])

/-- The ends of the triple of paths are the ends of the path of triples. -/
theorem pathTriple_ev (i : Fin 2) {u : (hoPullback f g) _⦋0⦌}
    (hu : q ≫ pathSpace.ev _ i = SSet.const u) {g' : Δ[0] ⟶ O ⊗ O} {b : Δ[0] ⟶ B}
    (hg' : b ≫ g = g') {t : (hoPullback f g') _⦋0⦌}
    (ht : (hoPullback.map (g' := g) (𝟙 A) b (𝟙 _) (by simp) (by simp [hg'])).app (op ⦋0⦌) t = u)
    (h₁ : (q ≫ (ihom Δ[1]).map (hoPullback.snd f g) ≫ (ihom Δ[1]).map g ≫ pathPair O) ≫
      (pathSpace.ev O i ⊗ₘ pathSpace.ev O i) = 𝟙 _ ≫ g') :
    SSet.yonedaEquiv (pathTriple q ≫ hoPullback.map (pathSpace.ev A i) (𝟙 _)
      (pathSpace.ev O i ⊗ₘ pathSpace.ev O i)
      (by rw [Category.assoc, pathPair_ev, pathSpace.map_ev]) h₁) = t := by
  refine SSet.yonedaEquiv.symm.injective ?_
  rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero]
  have hu' : q ≫ pathSpace.ev _ i =
      SSet.const t ≫ hoPullback.map (g' := g) (𝟙 A) b (𝟙 _) (by simp) (by simp [hg']) := by
    rw [hu, SSet.const_comp, ht]
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · have := congrArg (· ≫ hoPullback.fst f g) hu'
    simp only [Category.assoc, hoPullback.map_fst, Category.comp_id] at this
    simp only [pathTriple, Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc,
      pathSpace.map_ev]
    exact this
  · have := congrArg (· ≫ hoPullback.path f g) hu'
    simp only [Category.assoc, hoPullback.map_path, CategoryTheory.Functor.map_id,
      Category.comp_id, ← pathSpace.map_ev] at this
    simp only [pathTriple, Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc]
    rw [← Functor.map_comp, pathPair_ev, pathSpace.flip_map_ev]
    exact this

end PathOfTriples

/-- The objects, degenerate at the level `K`, as both ends. -/
def endsBase (X : NUpleSimplicialSpace.{u} (n + 1)) (K : Fin n → SimplexCategory) :
    X.core ⊗ X.core ⟶ (X.curry _⦋0⦌).obj (op K) ⊗ (X.curry _⦋0⦌).obj (op K) :=
  X.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op ⊗ₘ
    X.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op

/-- Degenerate objects are weakly all objects. -/
theorem isWeakEquivalence_endsBase (hX : IsCompleteNFoldSegal X) (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (endsBase X K) := by
  have h : IsWeakEquivalence (X.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op) :=
    CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hX.1.2 0) _
      (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K)) := hX.2.1 _
  have : SSet.KanComplex X.core := hX.2.1 _
  exact isWeakEquivalence_tensorHom_of_kanComplex h h

/-- The ends of arrows at the level `K`. -/
def arrowEndsMap (X : NUpleSimplicialSpace.{u} (n + 1)) (K : Fin n → SimplexCategory) :
    (X.curry _⦋1⦌).obj (op K) ⟶ (X.curry _⦋0⦌).obj (op K) ⊗ (X.curry _⦋0⦌).obj (op K) :=
  (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op K)

theorem lift_const_endsBase (x y : X.Obj) (K : Fin n → SimplexCategory) :
    lift (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X.core) (SSet.const y) ≫ endsBase X K =
      (lift (X.objPoint x) (X.objPoint y)).app (op K) := by
  refine (lift_map _ _ _ _).trans ?_
  exact congrArg₂ lift (SSet.const_comp _ _) (SSet.const_comp _ _)

/-- The paths of the image of an arrow are the images of its paths. -/
theorem homSpaceMapOfEq_app_path_of_ne {Y Z : NUpleSimplicialSpace.{u} (n + 1)} (f : Y ⟶ Z)
    {x y : Y.Obj} {x' y' : Z.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
    (L : (Fin n → SimplexCategory)ᵒᵖ) :
    (homSpaceMapOfEq f hx hy).app L ≫ hoPullback.path _ _ = hoPullback.path _ _ ≫
      (ihom Δ[1]).map (((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app L) :=
  hoPullback.map_path _ _ _
    (congrArg (fun t => t.app L) (ends_comp_tensorHom f))
    (congrArg (fun t => t.app L)
      (show lift (Y.objPoint x) (Y.objPoint y) ≫
          ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (Z.objPoint x') (Z.objPoint y') by
        subst hx hy; ext : 1 <;> simp [objPoint_comp_curryMap]))

/-- An arrow with named ends as an arrow with any ends. -/
def toFreeEnds (x y : X.Obj) (K : Fin n → SimplexCategory) :
    (X.homSpace x y).obj (op K) ⟶ hoPullback (arrowEndsMap X K) (endsBase X K) :=
  hoPullback.map (𝟙 _)
    (lift (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X.core) (SSet.const y)) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (lift_const_endsBase x y K).symm)

section PathArrow

variable {K : Fin n → SimplexCategory}
  (q : Δ[0] ⟶ pathSpace (hoPullback (arrowEndsMap X K) (endsBase X K)))

/-- The path of sources of a path of arrows with free ends. -/
def srcPath : (pathUple X).Obj :=
  SSet.yonedaEquiv
    ((q ≫ (ihom Δ[1]).map (hoPullback.snd _ _)) ≫ (ihom Δ[1]).map (fst X.core X.core))

/-- The path of targets of a path of arrows with free ends. -/
def tgtPath : (pathUple X).Obj :=
  SSet.yonedaEquiv
    ((q ≫ (ihom Δ[1]).map (hoPullback.snd _ _)) ≫ (ihom Δ[1]).map (snd X.core X.core))

theorem const_srcPath : (SSet.const (srcPath q) : (Δ[0] : SSet.{u}) ⟶ _) =
    (q ≫ (ihom Δ[1]).map (hoPullback.snd _ _)) ≫ (ihom Δ[1]).map (fst X.core X.core) :=
  (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)

theorem const_tgtPath : (SSet.const (tgtPath q) : (Δ[0] : SSet.{u}) ⟶ _) =
    (q ≫ (ihom Δ[1]).map (hoPullback.snd _ _)) ≫ (ihom Δ[1]).map (snd X.core X.core) :=
  (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)

/-- An object at the level `K`, as the constant map at its degeneracy. -/
theorem objPoint_app (p : (pathUple X).Obj) :
    ((pathUple X).objPoint p).app (op K) = SSet.const p ≫
      (pathUple X).map (toZero ((consFunctor n).obj (⦋0⦌, K))).op :=
  (SSet.const_comp _ _).symm

theorem endsMap_eq : arrowEndsMap X K =
    lift ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op K))
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op K)) :=
  rfl

theorem pathPair_endsMap :
    (ihom Δ[1]).map (arrowEndsMap X K) ≫ pathPair _ = arrowEndsMap (pathUple X) K := by
  refine (comp_lift _ _ _).trans ?_
  rw [endsMap_eq (X := pathUple X), ← Functor.map_comp, ← Functor.map_comp, endsMap_eq,
    lift_fst, lift_snd]
  rfl

theorem pathPair_endsBase :
    (ihom Δ[1]).map (endsBase X K) ≫ pathPair _ = lift
      ((ihom Δ[1]).map (fst X.core X.core) ≫
        (ihom Δ[1]).map (X.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op))
      ((ihom Δ[1]).map (snd X.core X.core) ≫
        (ihom Δ[1]).map (X.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op)) := by
  refine (comp_lift _ _ _).trans ?_
  exact congrArg₂ lift
    ((Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (tensorHom_fst _ _)).trans (Functor.map_comp _ _ _)))
    ((Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (tensorHom_snd _ _)).trans (Functor.map_comp _ _ _)))

theorem comp_pathPair_endsBase :
    q ≫ (ihom Δ[1]).map (hoPullback.snd _ _) ≫ (ihom Δ[1]).map (endsBase X K) ≫ pathPair _ =
      lift (((pathUple X).objPoint (srcPath q)).app (op K))
        (((pathUple X).objPoint (tgtPath q)).app (op K)) := by
  refine ((congrArg (fun t => q ≫ (ihom Δ[1]).map (hoPullback.snd _ _) ≫ t)
    pathPair_endsBase).trans (Category.assoc _ _ _).symm).trans ((comp_lift _ _ _).trans ?_)
  exact congrArg₂ lift
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (const_srcPath q).symm).trans (objPoint_app _).symm))
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (const_tgtPath q).symm).trans (objPoint_app _).symm))

/-- The arrow of paths of a path of arrows with free ends. -/
def arrowPath : (((pathUple X).homSpace (srcPath q) (tgtPath q)).obj (op K)) _⦋0⦌ :=
  SSet.yonedaEquiv (pathTriple q ≫ hoPullback.map (𝟙 _) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (pathPair_endsMap.trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans ((comp_pathPair_endsBase q).trans (Category.id_comp _).symm)))

variable {q} {i : Fin 2} {x y : X.Obj} {v : ((X.homSpace x y).obj (op K)) _⦋0⦌}
  (hq : q ≫ pathSpace.ev _ i = SSet.const ((toFreeEnds x y K).app (op ⦋0⦌) v))
include hq

theorem comp_ev_snd :
    (q ≫ (ihom Δ[1]).map (hoPullback.snd _ _)) ≫ pathSpace.ev _ i =
      lift (SSet.const x) (SSet.const y) := by
  rw [Category.assoc, pathSpace.map_ev, reassoc_of% hq, ← SSet.const_comp, Category.assoc]
  refine (congrArg (SSet.const v ≫ ·) (hoPullback.map_snd _ _ _ _ _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ lift _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _))

theorem objMap_srcPath : objMap (pathUple.ev X i) (srcPath q) = x := by
  refine SSet.yonedaEquiv.symm.injective ?_
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
  refine (SSet.const_comp (Y := (pathUple X).core) _ (pathSpace.ev X.core i)).symm.trans ?_
  refine (congrArg (· ≫ pathSpace.ev X.core i) (const_srcPath q)).trans ?_
  rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, comp_ev_snd hq]
  exact lift_fst _ _

theorem objMap_tgtPath : objMap (pathUple.ev X i) (tgtPath q) = y := by
  refine SSet.yonedaEquiv.symm.injective ?_
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
  refine (SSet.const_comp (Y := (pathUple X).core) _ (pathSpace.ev X.core i)).symm.trans ?_
  refine (congrArg (· ≫ pathSpace.ev X.core i) (const_tgtPath q)).trans ?_
  rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, comp_ev_snd hq]
  exact lift_snd _ _

theorem homSpaceMapOfEq_arrowPath :
    ((homSpaceMapOfEq (pathUple.ev X i) (objMap_srcPath hq) (objMap_tgtPath hq)).app (op K)).app
      (op ⦋0⦌) (arrowPath q) = v := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (pathTriple_ev q i hq
    (b := lift (SSet.const x) (SSet.const y)) ?_ rfl ?_)
  · refine (Category.assoc _ _ _).trans (congrArg (pathTriple q ≫ ·) ?_)
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg (fun t => t.app (op K))
        (NUpleSimplicialSpace.homSpaceMapOfEq_comp_fst _ _ _))).trans
        (Category.assoc _ _ _).symm)).trans ?_
      refine Eq.trans ?_ (hoPullback.map_fst _ _ _ _ _).symm
      exact congrArg (· ≫ _) ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _))
    · refine ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (homSpaceMapOfEq_app_path_of_ne _ _ _ _)).trans
        (Category.assoc _ _ _).symm)).trans ?_
      refine Eq.trans ?_ (hoPullback.map_path _ _ _ _ _).symm
      exact congrArg (· ≫ _) ((hoPullback.map_path _ _ _ _ _).trans
          ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))
  · exact lift_const_endsBase x y K
  · rw [Category.assoc, Category.assoc, Category.assoc, pathPair_ev, pathSpace.map_ev]
    refine Eq.trans ?_ ((lift_const_endsBase x y K).trans (Category.id_comp _).symm)
    exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm.trans
      (congrArg (· ≫ endsBase X K) (comp_ev_snd hq))

end PathArrow

/-- **Points over one component of arrows are the ends of a path.** -/
theorem exists_arrowPath (hX : IsCompleteNFoldSegal X) {x y x' y' : X.Obj}
    {K : Fin n → SimplexCategory}
    (v : ((X.homSpace x y).obj (op K)) _⦋0⦌) (v' : ((X.homSpace x' y').obj (op K)) _⦋0⦌)
    (h : SSet.π₀.mk (((TCPresentation.homSpaceArrow X x y).app (op K)).app (op ⦋0⦌) v) =
      SSet.π₀.mk (((TCPresentation.homSpaceArrow X x' y').app (op K)).app (op ⦋0⦌) v')) :
    ∃ (γ δ : (pathUple X).Obj) (hγ : objMap (pathUple.ev X 0) γ = x)
      (hδ : objMap (pathUple.ev X 0) δ = y) (hγ' : objMap (pathUple.ev X 1) γ = x')
      (hδ' : objMap (pathUple.ev X 1) δ = y')
      (w : (((pathUple X).homSpace γ δ).obj (op K)) _⦋0⦌),
      ((homSpaceMapOfEq (pathUple.ev X 0) hγ hδ).app (op K)).app (op ⦋0⦌) w = v ∧
        ((homSpaceMapOfEq (pathUple.ev X 1) hγ' hδ').app (op K)).app (op ⦋0⦌) w = v' := by
  have : SSet.KanComplex X.core := hX.2.1 _
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj (op K)) := hX.2.1 _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K)) := hX.2.1 _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj (op K)) ((X.curry _⦋0⦌).obj (op K))
  have := kanComplex_tensor X.core X.core
  have := kanComplex_hoPullback (arrowEndsMap X K) (endsBase X K)
  have hfst : ∀ {a b : X.Obj} (u : ((X.homSpace a b).obj (op K)) _⦋0⦌),
      (hoPullback.fst _ _).app (op ⦋0⦌) ((toFreeEnds a b K).app (op ⦋0⦌) u) =
        ((TCPresentation.homSpaceArrow X a b).app (op K)).app (op ⦋0⦌) u := fun u => by
    exact congrArg (fun t => t.app (op ⦋0⦌) u)
      ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _))
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (K := hoPullback (arrowEndsMap X K) (endsBase X K))
    ((isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (arrowEndsMap X K)
      (isWeakEquivalence_endsBase hX K)).bijective_mapπ₀.1
      (a₁ := SSet.π₀.mk ((toFreeEnds x y K).app (op ⦋0⦌) v))
      (a₂ := SSet.π₀.mk ((toFreeEnds x' y' K).app (op ⦋0⦌) v'))
      (by rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hfst, hfst]; exact h))
  obtain ⟨q, hq₀, hq₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  exact ⟨srcPath q, tgtPath q, objMap_srcPath hq₀, objMap_tgtPath hq₀, objMap_srcPath hq₁,
    objMap_tgtPath hq₁, arrowPath q, homSpaceMapOfEq_arrowPath hq₀,
    homSpaceMapOfEq_arrowPath hq₁⟩

end HigherFusion

end
