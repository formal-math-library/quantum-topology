import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedFull
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathArrow
import Canon.FusionFieldTheory.Proofs.LaxCoslice.CompleteOver
import Canon.Lemmas.HigherCat.CoherentYoneda

/-!
# The décalage of a marked bisimplicial space at a mark

For a marked bisimplicial space `W` and a mark `s`, the levels `(a, q)` of the décalage are the
points of `W (1 + a, q)` with first vertex marked `s`, whose face opposite to the first vertex is,
up to a given path, degenerate in the second direction. At `a = 0` it is the space of edges out of
`s`, with all the cells between them.

## Main definitions and results

* `FusionFieldTheory.coneFunctor`: adjoining a first vertex.
* `FusionFieldTheory.MarkedDecalage.space σ s`: the décalage, with `forget` to the shifted space.
* `FusionFieldTheory.MarkedDecalage.point`: its points from simplices of `W`.
* `FusionFieldTheory.MarkedDecalage.fullyFaithfulForget`: the cells between its objects.
* `FusionFieldTheory.MarkedDecalage.exists_arrow`: its morphisms over the cells of `W` whose face
  opposite to the first vertex is a path.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open HigherCat HigherCat.Bridge

noncomputable section

namespace FusionFieldTheory

/-- Adjoining a first vertex. -/
def coneFunctor : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋n.len + 1⦌
  map θ := shiftHom θ
  map_id n := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    obtain ⟨_ | i, hi⟩ := i <;> rfl
  map_comp θ φ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    obtain ⟨_ | i, hi⟩ := i <;> rfl

/-- Adjoining a first vertex commutes with the face opposite to it. -/
theorem δ_zero_comp_shiftHom {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    SimplexCategory.δ 0 ≫ shiftHom θ = θ ≫ SimplexCategory.δ 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  rfl

/-- Adjoining a first vertex keeps the first vertex. -/
theorem const_zero_comp_shiftHom {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0 ≫ shiftHom θ = SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  rfl

namespace MarkedDecalage

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

variable (W) in
/-- The levels after a first vertex. -/
abbrev shifted : SimplicialObject (SimplicialObject SSet.{u}) :=
  coneFunctor.op ⋙ W

variable (W) in
/-- The face opposite to the first vertex. -/
def outerFace : shifted W ⟶ W where
  app a := W.map (SimplexCategory.δ (0 : Fin (a.unop.len + 2))).op
  naturality a b θ := by
    change W.map (shiftHom θ.unop).op ≫ W.map _ = W.map _ ≫ W.map θ.unop.op
    exact (W.map_comp _ _).symm.trans ((congrArg (fun k => W.map (Quiver.Hom.op k))
      (δ_zero_comp_shiftHom θ.unop)).trans (W.map_comp _ _))

variable {S : Type u} (σ : W _⦋0⦌ ⟶ discreteSpace S)

/-- The mark of the first vertex. -/
def firstMark : shifted W ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (discreteSpace S) where
  app a := W.map (SimplexCategory.const ⦋0⦌ ⦋a.unop.len + 1⦌ 0).op ≫ σ
  naturality a b θ := by
    change W.map (shiftHom θ.unop).op ≫ W.map _ ≫ σ = (W.map _ ≫ σ) ≫ 𝟙 _
    rw [Category.comp_id, ← W.map_comp_assoc, ← op_comp, const_zero_comp_shiftHom]

/-- A mark, as a map from the point. -/
def markPoint (s : S) : terminalSpace.{u} ⟶ discreteSpace S :=
  (Functor.const SimplexCategoryᵒᵖ).map (SSet.const (X := Δ[0]) (Y := discrete.obj S) s)

variable (s : S)

/-- The levels whose first vertex is marked `s`. -/
abbrev pointed : SimplicialObject (SimplicialObject SSet.{u}) :=
  hoPullbackRows (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map (markPoint s))

variable (W) in
/-- The degenerate cells on the levels `(a, 0)`. -/
def lowerRows : SimplicialObject (SimplicialObject SSet.{u}) :=
  W ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ Functor.const SimplexCategoryᵒᵖ

variable (W) in
/-- The degeneracies from the levels `(a, 0)`. -/
def lowerMap : lowerRows W ⟶ W where
  app a := constMap (W.obj a)
  naturality _ _ θ := constMap_naturality (W.map θ)

/-- **The décalage at a mark.** -/
def space : SimplicialObject (SimplicialObject SSet.{u}) :=
  hoPullbackRows (hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
    (markPoint s)) ≫ outerFace W) (lowerMap W)

/-- The underlying simplices. -/
def forget : space σ s ⟶ shifted W :=
  hoPullbackRows.fst _ _ ≫ hoPullbackRows.fst _ _

variable {σ} (h : IsMarked σ)

/-- The rows of the pointed levels are Segal spaces. -/
theorem isSegalSpace_pointed (h : IsMarked σ) (s : S) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((pointed σ s).obj a) :=
  isSegalSpace_hoPullbackFunctor _ _ (h.row _) (isSegalSpace_discreteSpace S)
    (have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
     isSegalSpace_const _)

/-- The rows of the décalage are Segal spaces. -/
theorem isSegalSpace_space (h : IsMarked σ) (s : S) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((space σ s).obj a) :=
  isSegalSpace_hoPullbackFunctor _ _ (isSegalSpace_pointed h s a) (h.row a)
    (@isSegalSpace_const _ ((h.row a).kanComplex_obj (op ⦋0⦌)))

variable {s}

/-- The pointed simplex of a simplex with first vertex marked `s`. -/
def pointedPoint {a : ℕ} (ω : levelPoint W (a + 1))
    (hω : markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) ω) = s) :
    levelPoint (pointed σ s) a :=
  hoPullbackFunctor.pairPoint ((firstMark σ).app (op ⦋a⦌))
    (((Functor.const SimplexCategoryᵒᵖ).map (markPoint s)).app (op ⦋a⦌)) (x := ω)
    (x' := pointVertex) hω

/-- The simplex under a pointed simplex. -/
theorem fst_pointedPoint {a : ℕ} (ω : levelPoint W (a + 1))
    (hω : markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) ω) = s) :
    (((hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
      (markPoint s))).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (pointedPoint ω hω) = ω :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))

/-- The point of the décalage of a simplex with first vertex marked `s`. -/
def point {a : ℕ} (ω : levelPoint W (a + 1))
    (hω : markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) ω) = s) :
    levelPoint (space σ s) a :=
  hoPullbackFunctor.pairPoint _ _ (x := pointedPoint ω hω)
    (x' := levelMap (SimplexCategory.δ 0) ω) (by
      refine Eq.trans ?_ (constMap_app_zero_apply (W _⦋a⦌) _).symm
      exact congrArg (((W.map (SimplexCategory.δ (0 : Fin (a + 2))).op).app (op ⦋0⦌)).app (op ⦋0⦌))
        (fst_pointedPoint ω hω))

/-- The simplex under a point of the décalage. -/
theorem forget_point {a : ℕ} (ω : levelPoint W (a + 1))
    (hω : markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) ω) = s) :
    (((forget σ s).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (point ω hω) = ω :=
  (congrArg ((((hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
      (markPoint s))).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _)))).trans
    (fst_pointedPoint ω hω)

/-- The image of the point of a lift of two vertices is that of their images. -/
theorem pairPoint_map {A B C A' B' C' : SimplicialObject SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}
    {f' : A' ⟶ C'} {g' : B' ⟶ C'} (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (h₁ : f ≫ γ = α ≫ f')
    (h₂ : g ≫ γ = β ≫ g') {x : (A _⦋0⦌) _⦋0⦌} {y : (B _⦋0⦌) _⦋0⦌}
    (e : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = (g.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    {x' : (A' _⦋0⦌) _⦋0⦌} {y' : (B' _⦋0⦌) _⦋0⦌} (hx : (α.app (op ⦋0⦌)).app (op ⦋0⦌) x = x')
    (hy : (β.app (op ⦋0⦌)).app (op ⦋0⦌) y = y')
    (e' : (f'.app (op ⦋0⦌)).app (op ⦋0⦌) x' = (g'.app (op ⦋0⦌)).app (op ⦋0⦌) y') :
    ((hoPullbackFunctor.map α β γ h₁ h₂).app (op ⦋0⦌)).app (op ⦋0⦌)
        (hoPullbackFunctor.pairPoint f g e) = hoPullbackFunctor.pairPoint f' g' e' := by
  subst hx hy
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.lift_map _ _ _ _ (congrArg (fun t => t.app (op ⦋0⦌)) h₁)
    (congrArg (fun t => t.app (op ⦋0⦌)) h₂)).trans ?_
  exact hoPullback.lift_congr _ (SSet.const_comp _ _) (SSet.const_comp _ _)

/-- Equal pairs have equal points. -/
theorem pairPoint_congr {A B C : SimplicialObject SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}
    {x x' : (A _⦋0⦌) _⦋0⦌} {y y' : (B _⦋0⦌) _⦋0⦌}
    (e : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = (g.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    (e' : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x' = (g.app (op ⦋0⦌)).app (op ⦋0⦌) y')
    (hx : x = x') (hy : y = y') :
    hoPullbackFunctor.pairPoint f g e = hoPullbackFunctor.pairPoint f g e' := by
  subst hx hy
  rfl

/-- The operators carry points to points. -/
theorem levelMap_point {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (ω : levelPoint W (a + 1))
    (hω : markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) ω) = s)
    {ω' : levelPoint W (c + 1)} (e : levelMap (shiftHom θ) ω = ω')
    (hω' : markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋c + 1⦌ 0) ω') = s) :
    levelMap θ (point ω hω) = point (σ := σ) ω' hω' := by
  refine pairPoint_map _ _ _
    (((hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map (markPoint s)) ≫
      outerFace W).naturality θ.op).symm) ((lowerMap W).naturality θ.op).symm _ ?_ ?_ _
  · exact pairPoint_map _ _ _ ((firstMark σ).naturality θ.op).symm
      (((Functor.const SimplexCategoryᵒᵖ).map (markPoint s)).naturality θ.op).symm _ e
      (subsingleton_terminalSpace_point _ _) _
  · subst e
    exact (IsPinned.levelMap_levelMap rfl ω).trans
      ((congrArg (fun k => levelMap k ω) (δ_zero_comp_shiftHom θ).symm).trans
        (IsPinned.levelMap_levelMap rfl ω).symm)

variable (s)

include h in
/-- The degeneracies of the objects are weak equivalences. -/
theorem isWeakEquivalence_lowerMap_zero (q : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((lowerMap W).app (op ⦋0⦌)).app q) := by
  refine (h.mark q).of_comp_right ?_
  have e : ((lowerMap W).app (op ⦋0⦌)).app q ≫ σ.app q = σ.app (op ⦋0⦌) :=
    (σ.naturality (SimplexCategory.const q.unop ⦋0⦌ 0).op).trans (Category.comp_id _)
  rw [e]
  exact h.mark (op ⦋0⦌)

/-- The pointed levels are homotopy pullbacks of the levels along the mark. -/
theorem isHomotopyPullback_pointed (h : IsMarked σ) (a : SimplexCategoryᵒᵖ)
    (q : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback (((hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
        (markPoint s))).app a).app q)
      (((hoPullbackRows.snd (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
        (markPoint s))).app a).app q)
      (((firstMark σ).app a).app q) ((markPoint s).app q) := by
  have : SSet.KanComplex (((shifted W).obj a).obj q) := (h.row _).kanComplex_obj q
  have : SSet.KanComplex
      ((((Functor.const SimplexCategoryᵒᵖ).obj (discreteSpace S)).obj a).obj q) :=
    discrete_kanComplex S
  have : SSet.KanComplex
      ((((Functor.const SimplexCategoryᵒᵖ).obj terminalSpace.{u}).obj a).obj q) :=
    kanComplex_stdSimplex_zero
  refine .of_isWeakEquivalence_lift
    ((hasConstantPaths_discrete S).hoPullback_condition _ _) ?_
  have e : hoPullback.lift ((hasConstantPaths_discrete S).hoPullback_condition
      (((firstMark σ).app a).app q) ((markPoint s).app q)) = 𝟙 _ := by
    apply hoPullback.hom_ext
    · rw [hoPullback.lift_fst, Category.id_comp]
    · rw [hoPullback.lift_snd, Category.id_comp]
    · rw [hoPullback.lift_path, Category.id_comp, ← Category.assoc, hoPullback.condition₀,
        Category.assoc]
      exact (congrArg (_ ≫ ·) ((hasConstantPaths_discrete S).ev_comp_const 0)).trans
        (Category.comp_id _)
  exact (congrArg IsWeakEquivalence e).mpr (isWeakEquivalence_id _)

/-- Arrows of the pointed levels are the cells of the shifted ones. -/
theorem bijective_mapπ₀_pointed (h : IsMarked σ) {a : ℕ} (x y : levelPoint (pointed σ s) a) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map ((hoPullbackRows.fst (firstMark σ)
      ((Functor.const SimplexCategoryᵒᵖ).map (markPoint s))).app (op ⦋a⦌)) x y)) := by
  have hT : IsSegalSpace terminalSpace.{u} :=
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
    isSegalSpace_const _
  have hb := bijective_mapπ₀_pair (b := (hoPullbackRows.snd (firstMark σ)
      ((Functor.const SimplexCategoryᵒᵖ).map (markPoint s))).app (op ⦋a⦌))
    (𝟙 (discreteSpace S)) (isSegalSpace_pointed h s _) (h.row _) hT
    (isSegalSpace_discreteSpace S) (fun _ => isWeakEquivalence_id _)
    (fun q => isHomotopyPullback_pointed s h (op ⦋a⦌) q) x y
  have hu : ∀ (p q : (terminalSpace.{u} _⦋0⦌) _⦋0⦌) (c c' : SSet.π₀ (mapSpace terminalSpace p q)),
      c = c' := fun p q c c' => eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj
    (subsingleton_terminalSpace_arrow.elim (⟨p, q, c⟩ : HoArrow terminalSpace) ⟨p, q, c'⟩)).2)).2
  have hne : ∀ p q : (terminalSpace.{u} _⦋0⦌) _⦋0⦌,
      Nonempty (SSet.π₀ (mapSpace terminalSpace p q)) := fun p q => by
    obtain rfl := subsingleton_terminalSpace_point p q
    exact ⟨SSet.π₀.mk (mapSpace.idPoint _ _)⟩
  refine ⟨fun c c' e => hb.1 (Prod.ext e (hu _ _ _ _)), fun c => ?_⟩
  obtain ⟨d⟩ := hne
    ((((hoPullbackRows.snd (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
      (markPoint s))).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x)
    ((((hoPullbackRows.snd (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
      (markPoint s))).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y)
  obtain ⟨z, hz⟩ := hb.2 (c, d)
  exact ⟨z, congrArg Prod.fst hz⟩

/-- The functor to the edges out of `s`, with their cells. -/
def forgetFunctor (h : IsMarked σ) (s : S) :
    HoPoint (isSegalSpace_space h s (op ⦋0⦌)) ⥤ HoPoint (h.isPinned.segal 1) :=
  HoPoint.map ((forget σ s).app (op ⦋0⦌))

/-- Between objects of the décalage the arrows are the cells between their edges. -/
theorem bijective_forgetFunctor_map (h : IsMarked σ)
    (x y : HoPoint (isSegalSpace_space h s (op ⦋0⦌))) :
    Function.Bijective ((forgetFunctor h s).map : (x ⟶ y) → _) := by
  have h₁ : Function.Bijective (SSet.mapπ₀ (mapSpace.map ((hoPullbackRows.fst
      (hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map (markPoint s)) ≫
        outerFace W) (lowerMap W)).app (op ⦋0⦌)) x.point y.point)) := by
    refine mapSpace.bijective_mapπ₀_map _ (isSegalSpace_space h s _).kanComplex_obj
      (isSegalSpace_pointed h s _).kanComplex_obj (fun q => ?_) _ _
    have := (isSegalSpace_pointed h s (op ⦋0⦌)).kanComplex_obj q
    have := (h.row (op ⦋0⦌)).kanComplex_obj q
    have : SSet.KanComplex (((lowerRows W).obj (op ⦋0⦌)).obj q) :=
      (h.row (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
    exact isWeakEquivalence_hoPullback_fst_of_right _ (isWeakEquivalence_lowerMap_zero h q)
  have e : (forgetFunctor h s).map = fun c : x ⟶ y => SSet.mapπ₀ (mapSpace.map
      ((hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
        (markPoint s))).app (op ⦋0⦌)) _ _) (SSet.mapπ₀ (mapSpace.map ((hoPullbackRows.fst
      (hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map (markPoint s)) ≫
        outerFace W) (lowerMap W)).app (op ⦋0⦌)) x.point y.point) c) := funext fun c =>
    eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj
      (HoArrow.map_map _ _ (HoPoint.arrow c)).symm).2)).2
  exact e ▸ (bijective_mapπ₀_pointed s h _ _).comp h₁

/-- A cell whose face opposite to the first vertex is a path lifts to the décalage, between given
points over its ends. -/
theorem exists_arrow (h : IsMarked σ) {a : ℕ} {ω ω' : levelPoint W (a + 1)}
    (hω : markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) ω) = s)
    (hω' : markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) ω') = s)
    (Φ : h.isPinned.Cell ω ω')
    (hΦ : HoPoint.IsPath (h.isPinned.face (SimplexCategory.δ (0 : Fin (a + 2))) rfl rfl Φ)) :
    ∃ u : HoArrow ((space σ s).obj (op ⦋a⦌)), u.src = point ω hω ∧ u.tgt = point ω' hω' ∧
      u.map ((forget σ s).app (op ⦋a⦌)) = HoPoint.arrow Φ := by
  obtain ⟨β, hβs, hβt, hβ⟩ := hΦ
  have hP := isSegalSpace_pointed h s (op ⦋a⦌)
  let fstMap := (hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
    (markPoint s))).app (op ⦋a⦌)
  have hs : (fstMap.app (op ⦋0⦌)).app (op ⦋0⦌) (pointedPoint ω hω) = ω := fst_pointedPoint ω hω
  have ht : (fstMap.app (op ⦋0⦌)).app (op ⦋0⦌) (pointedPoint ω' hω') = ω' :=
    fst_pointedPoint ω' hω'
  obtain ⟨α, hαs, hαt, hα⟩ : ∃ α : HoArrow ((pointed σ s).obj (op ⦋a⦌)),
      α.src = pointedPoint ω hω ∧ α.tgt = pointedPoint ω' hω' ∧
        α.map fstMap = HoPoint.arrow Φ := by
    obtain ⟨c, hc⟩ : ∃ c : (⟨pointedPoint ω hω⟩ : HoPoint hP) ⟶ ⟨pointedPoint ω' hω'⟩,
        (HoPoint.arrow c).map fstMap = HoPoint.arrow Φ := by
      obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := h.row (op ⦋a + 1⦌)) (HoPoint.arrow Φ)
        (p := ⟨(fstMap.app (op ⦋0⦌)).app (op ⦋0⦌) (pointedPoint ω hω)⟩)
        (q := ⟨(fstMap.app (op ⦋0⦌)).app (op ⦋0⦌) (pointedPoint ω' hω')⟩) hs.symm ht.symm
      obtain ⟨c, hc⟩ := (bijective_mapπ₀_pointed s h (pointedPoint ω hω)
        (pointedPoint ω' hω')).2 w
      exact ⟨c, (congrArg (fun k => (⟨_, _, k⟩ : HoArrow _)) hc).trans hw⟩
    exact ⟨HoPoint.arrow c, rfl, rfl, hc⟩
  have e : α.map (fstMap ≫ (outerFace W).app (op ⦋a⦌)) =
      β.map ((lowerMap W).app (op ⦋a⦌)) := by
    rw [← HoArrow.map_map, hα]
    exact (h.isPinned.arrow_face _ rfl rfl Φ).symm.trans hβ.symm
  have hK := (h.row (op ⦋a⦌)).kanComplex_obj
  have := hK (op ⦋0⦌)
  have := hK (op ⦋1⦌)
  obtain ⟨hs', ht', γ, hγs, hγt, hγ₁, -⟩ :=
    HoArrow.exists_arrow_over (fstMap ≫ (outerFace W).app (op ⦋a⦌))
      ((lowerMap W).app (op ⦋a⦌)) α β e
  refine ⟨γ, hγs.trans ?_, hγt.trans ?_, ?_⟩
  · exact pairPoint_congr _ _ hαs hβs
  · exact pairPoint_congr _ _ hαt hβt
  · exact (HoArrow.map_map (hoPullbackFunctor.fst _ _) fstMap γ).symm.trans
      ((congrArg (HoArrow.map fstMap) hγ₁).trans hα)

end MarkedDecalage

end FusionFieldTheory
