import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian
import Canon.Lemmas.AdditionalLemmas.PinnedSection
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.StepEnds
import Canon.Lemmas.HigherCat.HoPullbackAlongPath
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.UnderlyingSegalProduct
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Canon.Lemmas.HigherCat.UnderlyingSegalZero
import Canon.Lemmas.HigherCat.ValueArrow

/-!
# Spaces of arrows of the underlying fold Segal space

Let the source and the target of the arrows of an uple simplicial space `Y` with Kan levels form a
Kan fibration.  The underlying fold Segal space of the arrows of `Y` whose ends are the degenerate
images of two objects is, up to levelwise weak equivalence, the space of arrows of the underlying
fold Segal space of `Y` between any two objects over the given ones.

The first direction of the underlying fold Segal space of `Y` consists of the underlying fold Segal
spaces of the levels of the step, and the underlying fold Segal space keeps homotopy pullbacks.  So
the arrows with given ends become the homotopy fibre over the images of these ends, which are joined
by paths to the two objects.

## Main results

* `Checks.MoritaMapping.exists_isWeakEquivalence_homSpace_of_π₀_eq`: homotopy fibres over joined
  objects.
* `Checks.MoritaMapping.isHomotopyPullback_underlyingSegal_ends`: arrows with given ends.
* `Checks.MoritaMapping.exists_isWeakEquivalence_underlyingSegal_homSpace`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

noncomputable section

namespace Checks.MoritaMapping

variable {n : ℕ}

section Paths

variable {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj}

/-- The degenerate images of a path of objects. -/
def levelPath (e : SSet.Edge x y) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (Δ[1] : SSet.{u}) ⟶ (X.curry _⦋0⦌).obj k :=
  SSet.yonedaEquiv.symm e.edge ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op

/-- The degenerate images of a path start at those of its start. -/
theorem intervalVertex_zero_comp_levelPath (e : SSet.Edge x y)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    intervalVertex 0 ≫ levelPath e k = (X.objPoint x).app k :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (intervalVertex_zero_comp_edge e)).trans (SSet.const_comp _ _))

/-- The degenerate images of a path end at those of its end. -/
theorem intervalVertex_one_comp_levelPath (e : SSet.Edge x y) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    intervalVertex 1 ≫ levelPath e k = (X.objPoint y).app k :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (intervalVertex_one_comp_edge e)).trans (SSet.const_comp _ _))

/-- The degenerate images of a path are compatible. -/
theorem levelPath_comp_map (e : SSet.Edge x y) {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    levelPath e k ≫ (X.curry _⦋0⦌).map f = levelPath e k' :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((X.map_comp _ _).symm.trans (congrArg X.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))))

end Paths

/-- Let `T` be a diagram over the arrows of `X` which is, level by level and by constant paths, the
homotopy fibre over two objects.  Then it is, up to levelwise weak equivalence, the space of arrows
between any two objects in the components of these. -/
theorem exists_isWeakEquivalence_homSpace_of_π₀_eq (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ k, SSet.KanComplex (X.obj k)) {a b a' b' : X.Obj}
    (ha : SSet.π₀.mk a' = SSet.π₀.mk a) (hb : SSet.π₀.mk b' = SSet.π₀.mk b)
    {T : NUpleSimplicialSpace.{u} n} (t : T ⟶ X.curry _⦋1⦌)
    (w : ∀ k, t.app k ≫ endsAt X.curry k =
      (toTerminal T).app k ≫ lift ((X.objPoint a').app k) ((X.objPoint b').app k))
    (h : ∀ k, IsWeakEquivalence (hoPullback.lift (w k))) :
    ∃ φ : T ⟶ X.homSpace a b, ∀ k, IsWeakEquivalence (φ.app k) := by
  have := hX
  have kX : ∀ i k, SSet.KanComplex ((X.curry.obj i).obj k) := fun i k =>
    hX (op ((consFunctor n).obj (i.unop, k.unop)))
  obtain ⟨α⟩ := nonempty_edge_of_π₀_mk_eq _ ha
  obtain ⟨β⟩ := nonempty_edge_of_π₀_mk_eq _ hb
  let ρ : ∀ k, (Δ[1] : SSet.{u}) ⟶ (X.curry _⦋0⦌).obj k ⊗ (X.curry _⦋0⦌).obj k := fun k =>
    lift (levelPath α k) (levelPath β k)
  have ρ₀ : ∀ k, intervalVertex 0 ≫ ρ k = lift ((X.objPoint a').app k) ((X.objPoint b').app k) :=
    fun k => by
      rw [comp_lift, intervalVertex_zero_comp_levelPath, intervalVertex_zero_comp_levelPath]
  have ρ₁ : ∀ k, intervalVertex 1 ≫ ρ k = lift ((X.objPoint a).app k) ((X.objPoint b).app k) :=
    fun k => by
      rw [comp_lift, intervalVertex_one_comp_levelPath, intervalVertex_one_comp_levelPath]
  let p : T ⟶ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌) ⋙ ihom Δ[1] :=
    { app := fun k => (toTerminal T).app k ≫ pathSpace.ofHom (ρ k)
      naturality := fun k k' f => by
        have hf : pathSpace.ofHom (ρ k) ≫ (ihom Δ[1]).map ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map f) =
            pathSpace.ofHom (ρ k') :=
          (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ((lift_map _ _ _ _).trans
            (congrArg₂ lift (levelPath_comp_map α f) (levelPath_comp_map β f))))
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans
          ((congrArg (_ ≫ ·) hf.symm).trans (Category.assoc _ _ _).symm)
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have e₀ : ∀ k, t.app k ≫ endsAt X.curry k =
      ((toTerminal T).app k ≫ pathSpace.ofHom (ρ k)) ≫ pathSpace.ev _ 0 := fun k => by
    rw [w, Category.assoc, pathSpace.ofHom_ev, ρ₀]
  have e₁ : ∀ k, (toTerminal T).app k ≫ lift ((X.objPoint a).app k) ((X.objPoint b).app k) =
      ((toTerminal T).app k ≫ pathSpace.ofHom (ρ k)) ≫ pathSpace.ev _ 1 := fun k => by
    rw [Category.assoc, pathSpace.ofHom_ev, ρ₁]
  exact ⟨AdditionalLemmas.hoPullbackFunctorMk t (toTerminal T) p e₀ e₁, fun k =>
    have := kanComplex_tensor ((X.curry _⦋0⦌).obj k) ((X.curry _⦋0⦌).obj k)
    isWeakEquivalence_hoPullback_mk_ofHom (ρ k) (ρ₀ k) (ρ₁ k) (w k) (h k) (e₀ k) (e₁ k)⟩

/-- An object is determined by its degenerate images. -/
theorem objPoint_injective (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Function.Injective X.objPoint := fun x y h => by
  rw [← X.map_toConsZero_objPoint x, h, X.map_toConsZero_objPoint]

/-- A compatible family of points of the spaces of objects consists of the degenerate images of an
object. -/
theorem objPoint_surjective (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Function.Surjective X.objPoint := fun q => by
  obtain ⟨x, hx⟩ := X.exists_objPoint_eq (SSet.yonedaEquiv (q.app (op (zeroIndex n))))
  refine ⟨x, NatTrans.ext (funext fun k => ?_)⟩
  have h : ∀ r : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}) ⟶ X.curry _⦋0⦌,
      r.app k = r.app (op (zeroIndex n)) ≫ (X.curry _⦋0⦌).map (toZero k.unop).op := fun r =>
    (Category.id_comp _).symm.trans (r.naturality (toZero k.unop).op)
  rw [h, h q, hx, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

section Step

variable {S : SimplicialObject (NUpleSimplicialSpace.{u} n)} {F : NUpleSimplicialSpace.{u} n}

/-- The constant diagram on a point. -/
abbrev pointLevels (n : ℕ) : NUpleSimplicialSpace.{u} n :=
  (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})

/-- The source and the target of the arrows, at all levels. -/
abbrev endsMap (S : SimplicialObject (NUpleSimplicialSpace.{u} n)) :
    S _⦋1⦌ ⟶ S _⦋0⦌ ⊗ S _⦋0⦌ :=
  lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The arrows with given ends in the step are those with the images of these ends. -/
theorem exists_isPullback_restrictObjects {e : F ⟶ S _⦋1⦌} {p q : pointLevels.{u} n ⟶ S _⦋0⦌}
    (h : IsPullback e (toTerminal F) (endsMap S) (lift p q))
    {c d : pointLevels.{u} n ⟶ ((restrictObjects n).obj S) _⦋0⦌}
    (hc : c ≫ ((restrictObjectsι n).app S).app (op ⦋0⦌) = p)
    (hd : d ≫ ((restrictObjectsι n).app S).app (op ⦋0⦌) = q) :
    ∃ ε : F ⟶ ((restrictObjects n).obj S) _⦋1⦌,
      IsPullback ε (toTerminal F) (endsMap ((restrictObjects n).obj S)) (lift c d) := by
  have sq : IsPullback (((restrictObjectsι n).app S).app (op ⦋1⦌))
      (endsMap ((restrictObjects n).obj S)) (endsMap S)
      (((restrictObjectsι n).app S).app (op ⦋0⦌) ⊗ₘ ((restrictObjectsι n).app S).app (op ⦋0⦌)) :=
    .of_forall_isPullback_app fun k => isPullback_restrictObjects_ends S k
  have hp : lift c d ≫ (((restrictObjectsι n).app S).app (op ⦋0⦌) ⊗ₘ
      ((restrictObjectsι n).app S).app (op ⦋0⦌)) = lift p q := by
    rw [lift_map, hc, hd]
  refine ⟨sq.lift e (toTerminal F ≫ lift c d) (by rw [Category.assoc, hp, h.w]), ?_⟩
  refine IsPullback.of_right ?_ (sq.lift_snd _ _ _) sq
  rw [sq.lift_fst, hp]
  exact h

/-- The underlying fold Segal space of the diagram of points is that diagram. -/
instance isIso_underlyingSegalCounit_pointLevels (n : ℕ) :
    IsIso ((underlyingSegalCounit n).app (pointLevels.{u} n)) :=
  isIso_underlyingSegalCounit_of_isTerminal n _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩

/-- The image of a compatible family of points in the underlying fold Segal space. -/
def segalPoint {A : NUpleSimplicialSpace.{u} n} (c : pointLevels.{u} n ⟶ A) :
    pointLevels.{u} n ⟶ (underlyingSegal n).obj A :=
  inv ((underlyingSegalCounit n).app (pointLevels.{u} n)) ≫ (underlyingSegal n).map c

/-- The image of a family of points lies over it. -/
theorem segalPoint_comp_counit {A : NUpleSimplicialSpace.{u} n} (c : pointLevels.{u} n ⟶ A) :
    segalPoint c ≫ (underlyingSegalCounit n).app A = c := by
  rw [segalPoint, Category.assoc]
  refine (congrArg (_ ≫ ·) ((underlyingSegalCounit n).naturality c)).trans ?_
  exact IsIso.inv_hom_id_assoc _ _

/-- Let the ends of the arrows of `S` form a Kan fibration.  Then the underlying fold Segal space of
the arrows with given ends is the homotopy fibre over the images of these ends. -/
theorem isHomotopyPullback_underlyingSegal_ends (kS : ∀ a k, SSet.KanComplex ((S.obj a).obj k))
    (hS : ∀ k, Fibration (endsAt S k)) {e : F ⟶ S _⦋1⦌} {p q : pointLevels.{u} n ⟶ S _⦋0⦌}
    (h : IsPullback e (toTerminal F) (endsMap S) (lift p q)) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback (((underlyingSegal n).map e).app k)
      ((toTerminal ((underlyingSegal n).obj F)).app k) (endsAt (S ⋙ underlyingSegal n) k)
      (lift ((segalPoint p).app k) ((segalPoint q).app k)) := by
  have := kS
  have hS' : ∀ k, Fibration ((endsMap S).app k) := hS
  have kpt : ∀ k, SSet.KanComplex ((pointLevels.{u} n).obj k) := fun _ => kanComplex_stdSimplex_zero
  have kF : ∀ k, SSet.KanComplex (F.obj k) := fun k =>
    have : Fibration ((toTerminal F).app k) := fibration_of_isPullback (h.app k)
    isFibrant_of_fibration ((toTerminal F).app k)
  have kS₀ : ∀ k, SSet.KanComplex ((S _⦋0⦌ ⊗ S _⦋0⦌).obj k) := fun k =>
    kanComplex_tensor ((S _⦋0⦌).obj k) ((S _⦋0⦌).obj k)
  have key := preservesHomotopyCartesian_underlyingSegal n h.w kF (kS (op ⦋1⦌)) kpt kS₀
    (fun k => .of_isWeakEquivalence_lift (h.app k).w
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst (h.app k))) k
  let π := CartesianMonoidalCategory.prodComparison (underlyingSegal.{u} n) (S _⦋0⦌) (S _⦋0⦌)
  have hγ : IsWeakEquivalence (π.app k) := isWeakEquivalence_of_isIso _
  have hβ : IsWeakEquivalence (((underlyingSegalCounit n).app (pointLevels.{u} n)).app k) :=
    isWeakEquivalence_of_isIso _
  have hl : ∀ {A : NUpleSimplicialSpace.{u} n} (u v : A ⟶ S _⦋0⦌),
      (underlyingSegal n).map (lift u v) ≫ π =
        lift ((underlyingSegal n).map u) ((underlyingSegal n).map v) := fun u v => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
        lift_fst, lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
        lift_snd, lift_snd]
  have hf : ((underlyingSegal n).map (endsMap S)).app k ≫ π.app k =
      endsAt (S ⋙ underlyingSegal n) k :=
    congrArg (fun t => NatTrans.app t k) (hl (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
  have hg : ((underlyingSegal n).map (lift p q)).app k ≫ π.app k =
      ((underlyingSegalCounit n).app (pointLevels.{u} n)).app k ≫
        lift ((segalPoint p).app k) ((segalPoint q).app k) := by
    have hs : ∀ c : pointLevels.{u} n ⟶ S _⦋0⦌, (underlyingSegal n).map c =
        (underlyingSegalCounit n).app (pointLevels.{u} n) ≫ segalPoint c := fun c =>
      (IsIso.hom_inv_id_assoc _ _).symm
    refine (congrArg (fun t => NatTrans.app t k) (hl p q)).trans ?_
    rw [hs p, hs q, ← comp_lift]
    rfl
  have hb : ((underlyingSegal n).map (toTerminal F)).app k ≫
      ((underlyingSegalCounit n).app (pointLevels.{u} n)).app k =
        (toTerminal ((underlyingSegal n).obj F)).app k :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hβ hγ ((Category.comp_id _).trans (Category.id_comp _).symm)
    (hb.trans (Category.id_comp _).symm) (hf.trans (Category.id_comp _).symm) hg key.w ?_).1 key
  rw [← hf, ← Category.assoc, key.w, Category.assoc, hg]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hb)

end Step

/-- Let `V` consist of the levels of `U` in the first direction, and let `T` be, level by level, the
homotopy fibre of the ends of the arrows of `V` over two families of points.  Then `T` is, up to
levelwise weak equivalence, the space of arrows of `U` between any two objects in the components of
these points. -/
theorem exists_isWeakEquivalence_homSpace_of_iso {U : NUpleSimplicialSpace.{u} (n + 1)}
    (kU : ∀ k, SSet.KanComplex (U.obj k)) {V : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    (E : U.curry ≅ V) {a b a' b' : U.Obj} (ha : SSet.π₀.mk a' = SSet.π₀.mk a)
    (hb : SSet.π₀.mk b' = SSet.π₀.mk b) {T : NUpleSimplicialSpace.{u} n} {t : T ⟶ V _⦋1⦌}
    {p q : pointLevels.{u} n ⟶ V _⦋0⦌} (hp : p ≫ E.inv.app (op ⦋0⦌) = U.objPoint a')
    (hq : q ≫ E.inv.app (op ⦋0⦌) = U.objPoint b')
    (h : ∀ k, IsHomotopyPullback (t.app k) ((toTerminal T).app k) (endsAt V k)
      (lift (p.app k) (q.app k))) :
    ∃ φ : T ⟶ U.homSpace a b, ∀ k, IsWeakEquivalence (φ.app k) := by
  have kU' : ∀ i k, SSet.KanComplex ((U.curry.obj i).obj k) := fun i k =>
    kU (op ((consFunctor n).obj (i.unop, k.unop)))
  have kpt : ∀ k, SSet.KanComplex ((pointLevels.{u} n).obj k) := fun _ => kanComplex_stdSimplex_zero
  have h' : ∀ k, IsHomotopyPullback ((t ≫ E.inv.app (op ⦋1⦌)).app k) ((toTerminal T).app k)
      (endsAt U.curry k) (lift ((U.objPoint a').app k) ((U.objPoint b').app k)) := fun k => by
    let i := (E.inv.app (op ⦋0⦌)).app k
    have hv : ∀ v : Fin 2, vertexAt V (op ⦋1⦌) k v ≫ i =
        (E.inv.app (op ⦋1⦌)).app k ≫ vertexAt U.curry (op ⦋1⦌) k v := fun v =>
      congrArg (fun t => t.app k) (E.inv.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)
    have hf : endsAt V k ≫ (i ⊗ₘ i) = (E.inv.app (op ⦋1⦌)).app k ≫ endsAt U.curry k := by
      rw [lift_map, comp_lift, hv, hv]
    have hg : lift (p.app k) (q.app k) ≫ (i ⊗ₘ i) =
        lift ((U.objPoint a').app k) ((U.objPoint b').app k) := by
      rw [lift_map, ← hp, ← hq]
      rfl
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_of_isIso ((E.inv.app (op ⦋1⦌)).app k)) (isWeakEquivalence_id _)
      (isWeakEquivalence_of_isIso (i ⊗ₘ i)) (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm) hf
      (hg.trans (Category.id_comp _).symm) (h k).w ?_).1 (h k)
    refine (Category.assoc _ _ _).trans ?_
    rw [← hf, ← hg, ← Category.assoc, (h k).w, Category.assoc]
  refine exists_isWeakEquivalence_homSpace_of_π₀_eq U kU ha hb (t ≫ E.inv.app (op ⦋1⦌))
    (fun k => (h' k).w) fun k => ?_
  have := kanComplex_tensor ((U.curry _⦋0⦌).obj k) ((U.curry _⦋0⦌).obj k)
  exact (h' k).isWeakEquivalence_lift

/-- Let the levels of `U` in the first direction be the underlying fold Segal spaces of those of the
step for `Y`, compatibly with a map `f : U ⟶ Y` which is injective on components of objects.  If the
ends of the arrows of `Y` form a Kan fibration, then the underlying fold Segal space of the arrows
of `Y` with given ends is the space of arrows of `U` between any two objects over these ends. -/
theorem exists_isWeakEquivalence_homSpace_of_curry {U Y : NUpleSimplicialSpace.{u} (n + 1)}
    {f : U ⟶ Y} (kU : ∀ k, SSet.KanComplex (U.obj k)) (kY : ∀ k, SSet.KanComplex (Y.obj k))
    (hf : Function.Injective (SSet.mapπ₀ (f.app (op (zeroIndex (n + 1))))))
    (h : ∃ E : (splitFirst n).obj U ≅ (restrictObjects n).obj ((splitFirst n).obj Y) ⋙
        underlyingSegal n, (splitFirst n).map f = E.hom ≫ Functor.whiskerLeft _
          (underlyingSegalCounit n) ≫ (restrictObjectsι n).app ((splitFirst n).obj Y)) (a b : U.Obj)
    {F : NUpleSimplicialSpace.{u} n} (e : F ⟶ Y.curry _⦋1⦌)
    (hY : ∀ k, Fibration (endsAt Y.curry k))
    (he : ∀ k, IsPullback (e.app k) ((toTerminal F).app k) (endsAt Y.curry k)
      (lift ((Y.objPoint (objMap f a)).app k) ((Y.objPoint (objMap f b)).app k))) :
    ∃ φ : (underlyingSegal n).obj F ⟶ U.homSpace a b, ∀ k, IsWeakEquivalence (φ.app k) := by
  obtain ⟨E, hE⟩ : ∃ E : U.curry ≅ (restrictObjects n).obj Y.curry ⋙ underlyingSegal n,
      (curryMap f).app (op ⦋0⦌) = E.hom.app (op ⦋0⦌) ≫ (Functor.whiskerLeft _
        (underlyingSegalCounit n) ≫ (restrictObjectsι n).app Y.curry).app (op ⦋0⦌) := by
    obtain ⟨E, hE⟩ := h
    exact ⟨E, congrArg (fun t => NatTrans.app t (op ⦋0⦌)) hE⟩
  let R := (restrictObjects n).obj Y.curry
  -- the objects as points of the step, over the given ones
  let c : U.Obj → (pointLevels.{u} n ⟶ R _⦋0⦌) := fun z =>
    U.objPoint z ≫ E.hom.app (op ⦋0⦌) ≫ (underlyingSegalCounit n).app (R _⦋0⦌)
  have hc : ∀ z, c z ≫ ((restrictObjectsι n).app Y.curry).app (op ⦋0⦌) =
      Y.objPoint (objMap f z) := fun z => by
    rw [← objPoint_comp_curryMap, hE]
    simp only [c, Category.assoc]
    rfl
  have he' : IsPullback e (toTerminal F) (endsMap Y.curry)
      (lift (Y.objPoint (objMap f a)) (Y.objPoint (objMap f b))) := .of_forall_isPullback_app he
  obtain ⟨ε, hε⟩ := exists_isPullback_restrictObjects he' (hc a) (hc b)
  have hR : ∀ k, Fibration (endsAt R k) := fun k =>
    have := hY k
    fibration_of_isPullback (isPullback_restrictObjects_ends Y.curry k)
  have kR : ∀ i k, SSet.KanComplex ((R.obj i).obj k) := kanComplex_restrictObjects_obj_obj _
    fun i k => kY (op ((consFunctor n).obj (i.unop, k.unop)))
  -- the images of these points in the underlying fold Segal space
  choose o ho using fun z => objPoint_surjective U (segalPoint (c z) ≫ E.inv.app (op ⦋0⦌))
  have hπ : ∀ z, SSet.π₀.mk (o z) = SSet.π₀.mk z := fun z => hf (by
    have : objMap f (o z) = objMap f z := objPoint_injective Y (by
      rw [← objPoint_comp_curryMap, ho, hE, Category.assoc, Iso.inv_hom_id_app_assoc, ← hc z]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (segalPoint_comp_counit (c z))))
    exact (SSet.mapπ₀_mk _ _).trans ((congrArg SSet.π₀.mk this).trans (SSet.mapπ₀_mk _ _).symm))
  exact exists_isWeakEquivalence_homSpace_of_iso kU E (hπ a) (hπ b) (ho a).symm (ho b).symm
    fun k => isHomotopyPullback_underlyingSegal_ends kR hR hε k

/-- **Spaces of arrows of the underlying fold Segal space.**  Let the source and the target of the
arrows of `Y` form a Kan fibration.  The underlying fold Segal space of the arrows of `Y` whose ends
are the degenerate images of two objects is, level by level, the space of arrows of the underlying
fold Segal space of `Y` between any two objects over the given ones. -/
theorem exists_isWeakEquivalence_underlyingSegal_homSpace
    (Y : NUpleSimplicialSpace.{u} (n + 1 + 1)) (kY : ∀ k, SSet.KanComplex (Y.obj k))
    (a b : ((underlyingSegal (n + 1 + 1)).obj Y).Obj) {x y : Y.Obj}
    (ha : objMap ((underlyingSegalCounit (n + 1 + 1)).app Y) a = x)
    (hb : objMap ((underlyingSegalCounit (n + 1 + 1)).app Y) b = y)
    {F : NUpleSimplicialSpace.{u} (n + 1)} (e : F ⟶ Y.curry _⦋1⦌)
    (hY : ∀ k, Fibration (endsAt Y.curry k))
    (h : ∀ k, IsPullback (e.app k) ((toTerminal F).app k) (endsAt Y.curry k)
      (lift ((Y.objPoint x).app k) ((Y.objPoint y).app k))) :
    ∃ φ : (underlyingSegal (n + 1)).obj F ⟶ ((underlyingSegal (n + 1 + 1)).obj Y).homSpace a b,
      ∀ k, IsWeakEquivalence (φ.app k) := by
  subst ha hb
  exact exists_isWeakEquivalence_homSpace_of_curry
    (kanComplex_underlyingSegal_obj (n + 1 + 1) Y kY) kY
    (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex (n + 1 + 1) Y kY).bijective_mapπ₀.1
    (exists_iso_splitFirst_map_underlyingSegalCounit n Y) a b e hY h

end Checks.MoritaMapping

end
