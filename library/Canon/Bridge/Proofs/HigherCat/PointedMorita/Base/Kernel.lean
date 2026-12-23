import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ProductArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.CartesianSquares
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.Suspension

/-!
# Arrows of a homotopy fibre of Segal spaces

Let `j : M ⟶ E` exhibit a Segal space `M` as the levelwise homotopy fibre of a map `p : E ⟶ A` of
Segal spaces over a point `u`.  An arrow of `E` between points of `M` with the identity as image
comes from `M`; two arrows of `M` with the same image differ by an automorphism at the source,
whose image is an identity; and an arrow of `M` with invertible image is invertible.

The route: pairs of points of `M` with a path between their images split as the product of `M`
and the space of loops of `A` at `u`, naturally in the level.

## Main results

* `HigherCat.Bridge.IsFibreOver.exists_arrow_lift`
* `HigherCat.Bridge.IsFibreOver.exists_twist_left`
* `HigherCat.Bridge.IsFibreOver.isIso_of_map`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The levels of a Segal space are Kan complexes, at every index. -/
theorem IsSegalSpace.kanComplex_obj {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    (n : SimplexCategoryᵒᵖ) : SSet.KanComplex (Z.obj n) := by
  obtain ⟨⟨n⟩⟩ := n
  exact hZ.1 n

/-- Composites in a Segal space are unique. -/
theorem IsSegalSpace.composite_unique {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    {f g k k' : HoArrow Z} (h : HoArrow.IsComposite f g k) (h' : HoArrow.IsComposite f g k') :
    k = k' := by
  obtain ⟨x, y, z, a, b, c, hc, rfl, rfl, rfl⟩ := h
  obtain ⟨d, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hZ) k' (p := ⟨x⟩) (q := ⟨z⟩)
    h'.endpoints.2.1 h'.endpoints.2.2
  exact congrArg (fun e => (⟨x, z, e⟩ : HoArrow Z)) ((HoPoint.composite_eq hZ hc).symm.trans
    ((HoPoint.isComposite_arrow_iff (hZ := hZ) (p := ⟨x⟩) (q := ⟨y⟩) (r := ⟨z⟩) a b d).1 h'))

/-- Composable arrows of a Segal space have a composite. -/
theorem IsSegalSpace.exists_composite {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    {f g : HoArrow Z} (h : f.tgt = g.src) : ∃ k, HoArrow.IsComposite f g k := by
  obtain ⟨x, y, a⟩ := f
  obtain ⟨y', z, b⟩ := g
  obtain rfl : y = y' := h
  exact ⟨_, HoPoint.isComposite_arrow (hZ := hZ) (p := ⟨x⟩) (q := ⟨y⟩) (r := ⟨z⟩) a b⟩

/-- An identity composed with an arrow is the arrow. -/
theorem IsSegalSpace.id_composite {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    (f : HoArrow Z) : HoArrow.IsComposite (HoArrow.id f.src) f f := by
  obtain ⟨x, y, a⟩ := f
  exact (HoPoint.isComposite_arrow_iff (hZ := hZ) (p := ⟨x⟩) (r := ⟨y⟩) (𝟙 _) a a).2
    (Category.id_comp _)

/-- An arrow composed with an identity is the arrow. -/
theorem IsSegalSpace.composite_id {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    (f : HoArrow Z) : HoArrow.IsComposite f (HoArrow.id f.tgt) f := by
  obtain ⟨x, y, a⟩ := f
  exact (HoPoint.isComposite_arrow_iff (hZ := hZ) (p := ⟨x⟩) (q := ⟨y⟩) a (𝟙 _) a).2
    (Category.comp_id _)

namespace Bridge

/-- The constant simplicial space on a point. -/
abbrev terminalSpace : SimplicialObject SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj Δ[0]

/-- The map to the constant simplicial space on a point. -/
noncomputable def toTerminalSpace (M : SimplicialObject SSet.{u}) : M ⟶ terminalSpace where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The point of the constant simplicial space on a point is unique. -/
theorem subsingleton_terminalSpace_point (x y : (terminalSpace.{u} _⦋0⦌) _⦋0⦌) : x = y :=
  SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The constant simplicial space on a point has one arrow. -/
theorem subsingleton_terminalSpace_arrow : Subsingleton (HoArrow terminalSpace.{u}) := by
  refine ⟨fun ⟨x, y, c⟩ ⟨x', y', c'⟩ => ?_⟩
  obtain rfl := subsingleton_terminalSpace_point x x'
  obtain rfl := subsingleton_terminalSpace_point y y'
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨c', rfl⟩ := SSet.π₀.mk_surjective c'
  obtain rfl : c = c' := by
    refine SSet.yonedaEquiv.symm.injective (hoPullback.hom_ext ?_ ?_ ?_)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · refine MonoidalClosed.uncurry_injective ?_
      ext : 1 <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rfl

/-- A point with a commuting image is sent to the pair of its two images. -/
theorem lift_app_eq_pairPoint {W F G H : SimplicialObject SSet.{u}} {a : W ⟶ F} {b : W ⟶ G}
    {f : F ⟶ H} {g : G ⟶ H} (w : a ≫ f = b ≫ g) (z : (W _⦋0⦌) _⦋0⦌) {x : (F _⦋0⦌) _⦋0⦌}
    {x' : (G _⦋0⦌) _⦋0⦌} (hx : (a.app (op ⦋0⦌)).app (op ⦋0⦌) z = x)
    (hx' : (b.app (op ⦋0⦌)).app (op ⦋0⦌) z = x')
    (e : (f.app (op ⦋0⦌)).app (op ⦋0⦌) x = (g.app (op ⦋0⦌)).app (op ⦋0⦌) x') :
    hoPullbackFunctor.pairPoint f g e =
      ((hoPullbackFunctor.lift w).app (op ⦋0⦌)).app (op ⦋0⦌) z := by
  subst hx hx'
  refine Eq.trans ?_ ((SSet.yonedaEquiv_comp (SSet.const z) _).trans
    (congrArg (((hoPullbackFunctor.lift w).app (op ⦋0⦌)).app (op ⦋0⦌)) (SSet.yonedaEquiv_const z)))
  refine congrArg SSet.yonedaEquiv (Eq.symm ?_)
  exact (hoPullback.comp_lift (congrArg (fun φ => φ.app (op ⦋0⦌)) w) (SSet.const z)).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (SSet.const_comp _ _))

/-- The projection of a levelwise homotopy fibre product to its paths. -/
noncomputable def pathProj {F G H : SimplicialObject SSet.{u}} (f : F ⟶ H) (g : G ⟶ H) :
    hoPullbackFunctor f g ⟶ H ⋙ ihom (Δ[1] : SSet.{u}) where
  app n := hoPullback.path (f.app n) (g.app n)
  naturality _ _ φ := hoPullback.map_path _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- The levelwise evaluation of paths. -/
noncomputable def pathEv (H : SimplicialObject SSet.{u}) (i : Fin 2) :
    H ⋙ ihom (Δ[1] : SSet.{u}) ⟶ H where
  app n := pathSpace.ev (H.obj n) i
  naturality _ _ φ := pathSpace.map_ev (H.map φ) i

/-- The levelwise constant paths. -/
noncomputable def pathConst (H : SimplicialObject SSet.{u}) :
    H ⟶ H ⋙ ihom (Δ[1] : SSet.{u}) where
  app n := pathSpace.const (H.obj n)
  naturality _ _ φ := (pathSpace.const_map (H.map φ)).symm

/-- Over the homotopy fibre `M` of `p : E ⟶ A` at a point `u`, the pairs of points of `M` with a
path between their images split as the product of `M` and the loops of `A` at `u`. -/
theorem isWeakEquivalence_lift_fst_map {M E A : SSet.{u}} [SSet.KanComplex M] [SSet.KanComplex E]
    [SSet.KanComplex A] {j : M ⟶ E} {p : E ⟶ A} {t : M ⟶ Δ[0]} {u : Δ[0] ⟶ A}
    (w : j ≫ p = t ≫ u) (hX : IsWeakEquivalence (hoPullback.lift w)) :
    IsWeakEquivalence (lift (hoPullback.fst j j)
      (hoPullback.map (f' := u) (g' := u) t t p w w)) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  set l := hoPullback.map (f := j) (g := j) (f' := u) (g' := u) t t p w w
  set k := hoPullback.fst u u
  have := kanComplex_hoPullback j j
  have := kanComplex_hoPullback u u
  have := kanComplex_hoPullback (𝟙 E) (𝟙 E)
  have := kanComplex_hoPullback (𝟙 A) (𝟙 A)
  have wm : hoPullback.map (f := j) (g := j) (f' := 𝟙 E) (g' := 𝟙 E) j j (𝟙 _) (by simp) (by simp) ≫
        hoPullback.map (f' := 𝟙 A) (g' := 𝟙 A) p p p (by simp) (by simp) =
      l ≫ hoPullback.map (f' := 𝟙 A) (g' := 𝟙 A) u u (𝟙 _) (by simp) (by simp) := by
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ w w (by simp)
  have key := IsHomotopyPullback.of_isWeakEquivalence_lift wm
    (isWeakEquivalence_lift_hoPullback_map _ _ _ _ _ _ _ _ (wX := w) (wY := w)
      (wZ := show 𝟙 _ ≫ p = p ≫ 𝟙 _ by simp)
      hX hX (isWeakEquivalence_hoPullback_lift_id p) wm)
  have wG : (hoPullback.fst j j ≫ j) ≫ p = l ≫ k ≫ u := by
    rw [← Category.assoc l, hoPullback.map_fst, Category.assoc, Category.assoc, w]
  have hG := (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_fst_of_isIso (𝟙 E) (𝟙 E))
    (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_fst_of_isIso (𝟙 A) (𝟙 A))
    (a' := hoPullback.fst j j ≫ j) (b' := l) (f' := p) (g' := k ≫ u)
    ((hoPullback.map_fst _ _ _ _ _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (hoPullback.map_fst _ _ _ _ _)
    ((hoPullback.map_fst _ _ _ _ _).trans (Category.id_comp _).symm) wm wG).1 key
  -- the same square of the product
  have wP : (fst M _ ≫ j) ≫ p = snd M (hoPullback u u) ≫ k ≫ u := by
    rw [Category.assoc, w, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ u) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have sq := isPullback_hoPullback_map_snd k p u
  let m := lift (hoPullback.map (f := p) (g := k ≫ u) (f' := p) (g' := u) (𝟙 _) k (𝟙 _) (by simp)
    (by simp)) (hoPullback.snd p (k ≫ u))
  have : IsIso m := ⟨sq.lift (fst _ _) (snd _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    sq.hom_ext (by simp [m]) (by simp [m]), by ext : 1 <;> simp [m]⟩
  have hm : hoPullback.lift wP ≫ m = hoPullback.lift w ⊗ₘ 𝟙 (hoPullback u u) := by
    ext : 1
    · rw [Category.assoc, lift_fst, tensorHom_fst, hoPullback.lift_map wP, hoPullback.comp_lift w]
      exact hoPullback.lift_congr _ (Category.comp_id _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp [m]
  have := kanComplex_tensor M (hoPullback u u)
  have := kanComplex_hoPullback p u
  have hP : IsWeakEquivalence (hoPullback.lift wP) :=
    IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso m)
      (hm ▸ isWeakEquivalence_tensorHom_of_kanComplex hX (isWeakEquivalence_id _))
  refine IsWeakEquivalence.of_comp_right hP ?_
  have e : lift (hoPullback.fst j j) l ≫ hoPullback.lift wP = hoPullback.lift wG := by
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (lift_fst_assoc _ _ _) (lift_snd _ _)
  exact e ▸ hG.isWeakEquivalence_lift

/-- The space `M` is the levelwise homotopy fibre of `p` over the point `u`, along `j`. -/
structure IsFibreOver {M E A : SimplicialObject SSet.{u}} (j : M ⟶ E) (p : E ⟶ A)
    (u : terminalSpace ⟶ A) : Prop where
  segal_fibre : IsSegalSpace M
  segal_total : IsSegalSpace E
  segal_base : IsSegalSpace A
  isHomotopyPullback : ∀ n,
    IsHomotopyPullback (j.app n) ((toTerminalSpace M).app n) (p.app n) (u.app n)

namespace IsFibreOver

variable {M E A : SimplicialObject SSet.{u}} {j : M ⟶ E} {p : E ⟶ A} {u : terminalSpace ⟶ A}
  (h : IsFibreOver j p u)

/-- The square of a homotopy fibre commutes. -/
theorem w (h : IsFibreOver j p u) : j ≫ p = toTerminalSpace M ≫ u :=
  NatTrans.ext (funext fun n => (h.isHomotopyPullback n).w)

/-- An arrow between the images of two points whose image is an identity comes from the fibre. -/
theorem exists_arrow_lift (h : IsFibreOver j p u) (x y : (M _⦋0⦌) _⦋0⦌) (α : HoArrow E)
    (hs : α.src = (j.app (op ⦋0⦌)).app (op ⦋0⦌) x) (ht : α.tgt = (j.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    (hp : α.map p = HoArrow.id ((p.app (op ⦋0⦌)).app (op ⦋0⦌) α.src)) :
    ∃ γ : HoArrow M, γ.src = x ∧ γ.tgt = y ∧ γ.map j = α := by
  have hE := h.segal_total.kanComplex_obj
  have hA := h.segal_base.kanComplex_obj
  have : SSet.KanComplex (A _⦋0⦌) := hA _
  have : SSet.KanComplex (A _⦋1⦌) := hA _
  have hpt : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let z := ((toTerminalSpace M).app (op ⦋0⦌)).app (op ⦋0⦌) x
  have hz : ((u.app (op ⦋0⦌)).app (op ⦋0⦌)) z = (p.app (op ⦋0⦌)).app (op ⦋0⦌) α.src :=
    (congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) h.w).symm.trans
      (congrArg ((p.app (op ⦋0⦌)).app (op ⦋0⦌)) hs.symm)
  obtain ⟨es, et, γ', hγs, hγt, hγ₁, -⟩ := HoArrow.exists_arrow_over p u α (HoArrow.id z)
    (hp.trans ((congrArg HoArrow.id hz.symm).trans (HoArrow.map_id_arrow u z).symm))
  have hK : ∀ n, SSet.KanComplex ((hoPullbackFunctor p u).obj n) := fun n => by
    have := hE n
    have := hA n
    have : SSet.KanComplex (terminalSpace.{u}.obj n) := kanComplex_stdSimplex_zero
    exact kanComplex_hoPullback _ _
  have hw : ∀ n, IsWeakEquivalence ((hoPullbackFunctor.lift h.w).app n) := fun n => by
    have := hE n
    have := hA n
    have : SSet.KanComplex (terminalSpace.{u}.obj n) := kanComplex_stdSimplex_zero
    exact (h.isHomotopyPullback n).isWeakEquivalence_lift
  obtain ⟨γ, hs', ht', hγ⟩ := HoArrow.exists_lift (hoPullbackFunctor.lift h.w)
    h.segal_fibre.kanComplex_obj hK hw γ'
    (hγs.trans (lift_app_eq_pairPoint h.w x hs.symm rfl es))
    (hγt.trans (lift_app_eq_pairPoint h.w y ht.symm (subsingleton_terminalSpace_point _ _) et))
  refine ⟨γ, hs', ht', ?_⟩
  have e : hoPullbackFunctor.lift h.w ≫ hoPullbackFunctor.fst p u = j :=
    NatTrans.ext (funext fun n => hoPullback.lift_fst (h.isHomotopyPullback n).w)
  rw [← e, ← HoArrow.map_map, hγ, hγ₁]

/-- The loops of the base at the point, from the pairs of points of the fibre. -/
noncomputable def toLoops (h : IsFibreOver j p u) :
    hoPullbackFunctor j j ⟶ hoPullbackFunctor u u :=
  hoPullbackFunctor.map (toTerminalSpace M) (toTerminalSpace M) p h.w h.w

/-- The pair of a point with itself. -/
noncomputable def diag (_h : IsFibreOver j p u) : M ⟶ hoPullbackFunctor j j :=
  hoPullbackFunctor.lift (show 𝟙 M ≫ j = 𝟙 M ≫ j from rfl)

/-- The splitting of the pairs of points of the fibre. -/
noncomputable def split (h : IsFibreOver j p u) :
    hoPullbackFunctor j j ⟶ M ⊗ hoPullbackFunctor u u :=
  lift (hoPullbackFunctor.fst j j) h.toLoops

/-- Pairs of points of the fibre split as the product of the fibre and the loops. -/
theorem isWeakEquivalence_split (h : IsFibreOver j p u) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (h.split.app n) := by
  have := h.segal_fibre.kanComplex_obj n
  have := h.segal_total.kanComplex_obj n
  have := h.segal_base.kanComplex_obj n
  have : SSet.KanComplex (terminalSpace.{u}.obj n) := kanComplex_stdSimplex_zero
  exact isWeakEquivalence_lift_fst_map (h.isHomotopyPullback n).w
    (h.isHomotopyPullback n).isWeakEquivalence_lift

/-- The loop at the point. -/
noncomputable def baseLoop (_h : IsFibreOver j p u) : terminalSpace ⟶ hoPullbackFunctor u u :=
  hoPullbackFunctor.lift (show 𝟙 _ ≫ u = 𝟙 _ ≫ u from rfl)

/-- The loop of a pair of equal points is the loop at the point. -/
theorem diag_toLoops (h : IsFibreOver j p u) :
    h.diag ≫ h.toLoops = toTerminalSpace M ≫ h.baseLoop := by
  refine NatTrans.ext (funext fun n => ?_)
  have w := (h.isHomotopyPullback n).w
  have ww : (𝟙 M : M ⟶ M).app n ≫ j.app n = (𝟙 M : M ⟶ M).app n ≫ j.app n := rfl
  have wu : (𝟙 terminalSpace : terminalSpace ⟶ terminalSpace).app n ≫ u.app n =
      (𝟙 terminalSpace : terminalSpace ⟶ terminalSpace).app n ≫ u.app n := rfl
  refine (hoPullback.lift_map ww (hf := w) (hg := w)).trans
    (Eq.trans ?_ (hoPullback.comp_lift wu _).symm)
  exact hoPullback.lift_congr _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The pair of a point with itself, projected. -/
theorem diag_fst (h : IsFibreOver j p u) : h.diag ≫ hoPullbackFunctor.fst j j = 𝟙 M :=
  NatTrans.ext (funext fun n =>
    hoPullback.lift_fst (a := (𝟙 M : M ⟶ M).app n) (b := (𝟙 M : M ⟶ M).app n) (f := j.app n) rfl)

/-- The pair of a point with itself, projected. -/
theorem diag_snd (h : IsFibreOver j p u) : h.diag ≫ hoPullbackFunctor.snd j j = 𝟙 M :=
  NatTrans.ext (funext fun n =>
    hoPullback.lift_snd (a := (𝟙 M : M ⟶ M).app n) (b := (𝟙 M : M ⟶ M).app n) (f := j.app n) rfl)

/-- The pairs of points form a Segal space. -/
theorem segal_pairs (h : IsFibreOver j p u) : IsSegalSpace (hoPullbackFunctor j j) :=
  isSegalSpace_hoPullbackFunctor j j h.segal_fibre h.segal_total h.segal_fibre

/-- The loops form a Segal space. -/
theorem segal_loops (h : IsFibreOver j p u) : IsSegalSpace (hoPullbackFunctor u u) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact isSegalSpace_hoPullbackFunctor u u (isSegalSpace_const _) h.segal_base
    (isSegalSpace_const _)

/-- The image of the point of a pair, projected. -/
theorem map_diag_fst (h : IsFibreOver j p u) (γ : HoArrow M) :
    (γ.map h.diag).map (hoPullbackFunctor.fst j j) = γ := by
  rw [HoArrow.map_map, h.diag_fst, HoPoint.map_id_arrow_eq]

/-- The image of the point of a pair, projected. -/
theorem map_diag_snd (h : IsFibreOver j p u) (γ : HoArrow M) :
    (γ.map h.diag).map (hoPullbackFunctor.snd j j) = γ := by
  rw [HoArrow.map_map, h.diag_snd, HoPoint.map_id_arrow_eq]

/-- The loop of an arrow between pairs of equal points, when both projections agree. -/
theorem map_diag_toLoops (h : IsFibreOver j p u) (γ : HoArrow M) :
    (γ.map h.diag).map h.toLoops =
      HoArrow.id (((h.diag ≫ h.toLoops).app (op ⦋0⦌)).app (op ⦋0⦌) γ.src) := by
  rw [HoArrow.map_map, h.diag_toLoops, ← HoArrow.map_map,
    subsingleton_terminalSpace_arrow.elim (γ.map (toTerminalSpace M))
      (HoArrow.id (((toTerminalSpace M).app (op ⦋0⦌)).app (op ⦋0⦌) γ.src)),
    HoArrow.map_id_arrow]
  rfl

/-- The loop at the pair of a point with itself does not depend on the point. -/
theorem toLoops_diag_eq (h : IsFibreOver j p u) (x y : (M _⦋0⦌) _⦋0⦌) :
    ((h.diag ≫ h.toLoops).app (op ⦋0⦌)).app (op ⦋0⦌) x =
      ((h.diag ≫ h.toLoops).app (op ⦋0⦌)).app (op ⦋0⦌) y := by
  rw [h.diag_toLoops]
  exact congrArg ((h.baseLoop.app (op ⦋0⦌)).app (op ⦋0⦌)) (subsingleton_terminalSpace_point _ _)

/-- Arrows between pairs are determined by their first projection and their loop. -/
theorem eq_of_split (h : IsFibreOver j p u) {δ δ' : HoArrow (hoPullbackFunctor j j)}
    (hs : δ.src = δ'.src) (ht : δ.tgt = δ'.tgt)
    (h₁ : δ.map (hoPullbackFunctor.fst j j) = δ'.map (hoPullbackFunctor.fst j j))
    (h₂ : δ.map h.toLoops = δ'.map h.toLoops) : δ = δ' := by
  refine HoArrow.eq_of_map_eq h.split h.segal_pairs.kanComplex_obj (fun n => ?_)
    h.isWeakEquivalence_split hs ht (HoArrow.eq_of_map_fst_snd ?_ ?_ ?_ ?_)
  · have := h.segal_fibre.kanComplex_obj n
    have := h.segal_loops.kanComplex_obj n
    exact kanComplex_tensor (M.obj n) ((hoPullbackFunctor u u).obj n)
  · rw [HoArrow.src_map, HoArrow.src_map, hs]
  · rw [HoArrow.tgt_map, HoArrow.tgt_map, ht]
  · rw [HoArrow.map_map, HoArrow.map_map, split, lift_fst]
    exact h₁
  · rw [HoArrow.map_map, HoArrow.map_map, split, lift_snd]
    exact h₂

/-- Every loop class is the loop of an endomorphism of a pair over the identity of a point. -/
theorem exists_loop_lift (h : IsFibreOver j p u) (x : (M _⦋0⦌) _⦋0⦌)
    (ℓ : HoArrow (hoPullbackFunctor u u))
    (hs : ℓ.src = ((h.diag ≫ h.toLoops).app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht : ℓ.tgt = ((h.diag ≫ h.toLoops).app (op ⦋0⦌)).app (op ⦋0⦌) x) :
    ∃ ε : HoArrow (hoPullbackFunctor j j), ε.src = (h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) x ∧
      ε.tgt = (h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) x ∧
      ε.map (hoPullbackFunctor.fst j j) = HoArrow.id x ∧ ε.map h.toLoops = ℓ := by
  let P := ((h.diag ≫ h.split).app (op ⦋0⦌)).app (op ⦋0⦌) x
  have e₁ : ((fst M _).app (op ⦋0⦌)).app (op ⦋0⦌) P = (HoArrow.id x).src := by
    have e : (h.diag ≫ h.split) ≫ fst M _ = 𝟙 M := by
      rw [Category.assoc, split, lift_fst, h.diag_fst]
    exact congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) e
  have e₂ : ((snd M _).app (op ⦋0⦌)).app (op ⦋0⦌) P =
      ((h.diag ≫ h.toLoops).app (op ⦋0⦌)).app (op ⦋0⦌) x := by
    have e : (h.diag ≫ h.split) ≫ snd M _ = h.diag ≫ h.toLoops := by
      rw [Category.assoc, split, lift_snd]
    exact congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) e
  obtain ⟨w, hws, hwt, hw₁, hw₂⟩ := HoArrow.exists_map_fst_snd (HoArrow.id x) ℓ (x := P) (y := P)
    e₁ (e₂.trans hs.symm) e₁ (e₂.trans ht.symm)
  obtain ⟨ε, hεs, hεt, hε⟩ := HoArrow.exists_lift h.split h.segal_pairs.kanComplex_obj
    (fun n => by
      have := h.segal_fibre.kanComplex_obj n
      have := h.segal_loops.kanComplex_obj n
      exact kanComplex_tensor (M.obj n) ((hoPullbackFunctor u u).obj n))
    h.isWeakEquivalence_split w hws hwt
  refine ⟨ε, hεs, hεt, ?_, ?_⟩
  · rw [← hw₁, ← hε, HoArrow.map_map, split, lift_fst]
  · rw [← hw₂, ← hε, HoArrow.map_map, split, lift_snd]

/-- An arrow between pairs of equal points has projections with the same image. -/
theorem map_fst_eq_map_snd (h : IsFibreOver j p u) {δ : HoArrow (hoPullbackFunctor j j)}
    {x y : (M _⦋0⦌) _⦋0⦌} (hs : δ.src = (h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht : δ.tgt = (h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) y) :
    (δ.map (hoPullbackFunctor.fst j j)).map j = (δ.map (hoPullbackFunctor.snd j j)).map j := by
  have e₀ : hoPullbackFunctor.fst j j ≫ j = pathProj j j ≫ pathEv E 0 :=
    NatTrans.ext (funext fun n => hoPullback.condition₀ _ _)
  have e₁ : hoPullbackFunctor.snd j j ≫ j = pathProj j j ≫ pathEv E 1 :=
    NatTrans.ext (funext fun n => hoPullback.condition₁ _ _)
  have ed : h.diag ≫ pathProj j j = j ≫ pathConst E :=
    NatTrans.ext (funext fun n => (hoPullback.lift_path (a := (𝟙 M : M ⟶ M).app n)
      (b := (𝟙 M : M ⟶ M).app n) (f := j.app n) rfl).trans (Category.id_comp _))
  have ec : ∀ i, pathConst E ≫ pathEv E i = 𝟙 E := fun i =>
    NatTrans.ext (funext fun n => pathSpace.const_ev _ i)
  rw [HoArrow.map_map, HoArrow.map_map, e₀, e₁, ← HoArrow.map_map, ← HoArrow.map_map]
  set c := (δ.map (pathProj j j)).map (pathEv E 0) with hc
  have hE := h.segal_total.kanComplex_obj
  have hcc : ∀ i, (c.map (pathConst E)).map (pathEv E i) = c := fun i =>
    (HoArrow.map_map _ _ c).trans ((congrArg (fun φ => c.map φ) (ec i)).trans
      (HoPoint.map_id_arrow_eq c))
  have hc' : δ.map (pathProj j j) = c.map (pathConst E) := by
    have hp : ∀ z, ((pathProj j j).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) z) =
        ((pathConst E).app (op ⦋0⦌)).app (op ⦋0⦌)
          (((pathEv E 0).app (op ⦋0⦌)).app (op ⦋0⦌) (((pathProj j j).app (op ⦋0⦌)).app (op ⦋0⦌)
            ((h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) z))) := by
      intro z
      have e : h.diag ≫ pathProj j j = h.diag ≫ pathProj j j ≫ pathEv E 0 ≫ pathConst E := by
        rw [reassoc_of% ed, ed, reassoc_of% ec 0]
      exact congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) z) e
    refine HoArrow.eq_of_map_eq (pathEv E 0) (fun n => ?_) hE
      (fun n => isWeakEquivalence_pathSpace_ev _ _) ?_ ?_ ?_
    · have := hE n
      exact kanComplex_pathSpace (E.obj n)
    · change ((pathProj j j).app (op ⦋0⦌)).app (op ⦋0⦌) δ.src =
        ((pathConst E).app (op ⦋0⦌)).app (op ⦋0⦌) (((pathEv E 0).app (op ⦋0⦌)).app (op ⦋0⦌)
          (((pathProj j j).app (op ⦋0⦌)).app (op ⦋0⦌) δ.src))
      rw [hs]
      exact hp x
    · change ((pathProj j j).app (op ⦋0⦌)).app (op ⦋0⦌) δ.tgt =
        ((pathConst E).app (op ⦋0⦌)).app (op ⦋0⦌) (((pathEv E 0).app (op ⦋0⦌)).app (op ⦋0⦌)
          (((pathProj j j).app (op ⦋0⦌)).app (op ⦋0⦌) δ.tgt))
      rw [ht]
      exact hp y
    · exact hc.symm.trans (hcc 0).symm
  rw [hc']
  exact (hcc 1).symm

/-- Two arrows with the same image are the projections of an arrow between pairs of equal
points. -/
theorem exists_pair (h : IsFibreOver j p u) {γ γ' : HoArrow M} (hs : γ'.src = γ.src)
    (ht : γ'.tgt = γ.tgt) (hj : γ.map j = γ'.map j) :
    ∃ δ : HoArrow (hoPullbackFunctor j j), δ.src = (h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) γ.src ∧
      δ.tgt = (h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) γ.tgt ∧
      δ.map (hoPullbackFunctor.fst j j) = γ ∧ δ.map (hoPullbackFunctor.snd j j) = γ' := by
  have : SSet.KanComplex (E _⦋0⦌) := h.segal_total.1 0
  have : SSet.KanComplex (E _⦋1⦌) := h.segal_total.1 1
  obtain ⟨es, et, δ, hδs, hδt, hδ₁, hδ₂⟩ := HoArrow.exists_arrow_over j j γ γ' hj
  have ww : 𝟙 M ≫ j = 𝟙 M ≫ j := rfl
  refine ⟨δ, hδs.trans ?_, hδt.trans ?_, hδ₁, hδ₂⟩
  · exact lift_app_eq_pairPoint (f := j) (g := j) ww γ.src (x := γ.src) (x' := γ'.src) rfl
      hs.symm es
  · exact lift_app_eq_pairPoint (f := j) (g := j) ww γ.tgt (x := γ.tgt) (x' := γ'.tgt) rfl
      ht.symm et

/-- Two arrows with the same image differ by an endomorphism over an identity, at the source. -/
theorem exists_twist_left (h : IsFibreOver j p u) {γ γ' : HoArrow M} (hs : γ'.src = γ.src)
    (ht : γ'.tgt = γ.tgt) (hj : γ.map j = γ'.map j) :
    ∃ e : HoArrow M, e.src = γ.src ∧ e.tgt = γ.src ∧
      e.map j = HoArrow.id ((j.app (op ⦋0⦌)).app (op ⦋0⦌) γ.src) ∧
      HoArrow.IsComposite e γ γ' := by
  obtain ⟨δ, hδs, hδt, hδ₁, hδ₂⟩ := h.exists_pair hs ht hj
  obtain ⟨ε, hεs, hεt, hε₁, hε₂⟩ := h.exists_loop_lift γ.src (δ.map h.toLoops)
    (by rw [HoArrow.src_map, hδs]; rfl)
    (by rw [HoArrow.tgt_map, hδt, h.toLoops_diag_eq γ.src γ.tgt]; rfl)
  obtain ⟨δ', hδ'⟩ := h.segal_pairs.exists_composite (f := ε) (g := γ.map h.diag)
    (by rw [hεt, HoArrow.src_map])
  have heq : δ' = δ := by
    refine h.eq_of_split ?_ ?_ ?_ ?_
    · rw [hδ'.endpoints.2.1, hεs, hδs]
    · rw [hδ'.endpoints.2.2, HoArrow.tgt_map, hδt]
    · have := hδ'.map (hoPullbackFunctor.fst j j)
      rw [hε₁, h.map_diag_fst] at this
      rw [hδ₁]
      exact h.segal_fibre.composite_unique this (h.segal_fibre.id_composite γ)
    · have := hδ'.map h.toLoops
      rw [hε₂, h.map_diag_toLoops] at this
      refine h.segal_loops.composite_unique this ?_
      have e := h.segal_loops.composite_id (δ.map h.toLoops)
      rw [HoArrow.tgt_map, hδt, show (h.toLoops.app (op ⦋0⦌)).app (op ⦋0⦌)
          ((h.diag.app (op ⦋0⦌)).app (op ⦋0⦌) γ.tgt) =
        ((h.diag ≫ h.toLoops).app (op ⦋0⦌)).app (op ⦋0⦌) γ.tgt from rfl,
        h.toLoops_diag_eq γ.tgt γ.src] at e
      exact e
  subst heq
  refine ⟨ε.map (hoPullbackFunctor.snd j j), ?_, ?_, ?_, ?_⟩
  · rw [HoArrow.src_map, hεs]
    exact congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) γ.src) h.diag_snd
  · rw [HoArrow.tgt_map, hεt]
    exact congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) γ.src) h.diag_snd
  · rw [← h.map_fst_eq_map_snd hεs hεt, hε₁, HoArrow.map_id_arrow]
  · have := hδ'.map (hoPullbackFunctor.snd j j)
    rwa [h.map_diag_snd, hδ₂] at this

/-- An endomorphism over an identity has a left inverse of the same kind. -/
theorem exists_left_inverse {x : HoPoint h.segal_fibre} (k : x ⟶ x)
    (hk : (HoPoint.arrow k).map j = HoArrow.id ((j.app (op ⦋0⦌)).app (op ⦋0⦌) x.point)) :
    ∃ e : x ⟶ x, (HoPoint.arrow e).map j = HoArrow.id ((j.app (op ⦋0⦌)).app (op ⦋0⦌) x.point) ∧
      e ≫ k = 𝟙 x := by
  obtain ⟨e, hes, het, hej, he⟩ := h.exists_twist_left (γ := HoPoint.arrow k)
    (γ' := HoArrow.id x.point) rfl rfl (hk.trans (HoArrow.map_id_arrow j x.point).symm)
  obtain ⟨e, rfl⟩ := HoPoint.exists_arrow_eq (hZ := h.segal_fibre) e (p := x) (q := x) hes het
  exact ⟨e, hej, (HoPoint.isComposite_arrow_iff e k (𝟙 x)).1 he⟩

/-- An endomorphism over an identity is invertible. -/
theorem isIso_of_map_eq_id {x : HoPoint h.segal_fibre} (k : x ⟶ x)
    (hk : (HoPoint.arrow k).map j = HoArrow.id ((j.app (op ⦋0⦌)).app (op ⦋0⦌) x.point)) :
    IsIso k := by
  obtain ⟨e, he, hek⟩ := h.exists_left_inverse k hk
  obtain ⟨e', -, hee⟩ := h.exists_left_inverse e he
  have : e' = k := by rw [← Category.comp_id e', ← hek, reassoc_of% hee]
  exact ⟨e, this ▸ hee, hek⟩

/-- An arrow with invertible image is invertible. -/
theorem isIso_of_map {x y : HoPoint h.segal_fibre} (γ : x ⟶ y)
    [IsIso ((HoPoint.map (hZ' := h.segal_total) j).map γ)] : IsIso γ := by
  set J := HoPoint.map (hZ := h.segal_fibre) (hZ' := h.segal_total) j
  set P := HoPoint.map (hZ := h.segal_total) (hZ' := h.segal_base) p
  have idOf : ∀ {a b : HoPoint h.segal_fibre} (f : a ⟶ b), HoPoint.arrow (P.map (J.map f)) =
      HoArrow.id ((p.app (op ⦋0⦌)).app (op ⦋0⦌) ((j.app (op ⦋0⦌)).app (op ⦋0⦌) a.point)) := by
    intro a b f
    change ((HoPoint.arrow f).map j).map p = _
    rw [HoArrow.map_map, h.w, ← HoArrow.map_map,
      subsingleton_terminalSpace_arrow.elim ((HoPoint.arrow f).map (toTerminalSpace M))
        (HoArrow.id (((toTerminalSpace M).app (op ⦋0⦌)).app (op ⦋0⦌) a.point)),
      HoArrow.map_id_arrow]
    exact congrArg HoArrow.id
      (congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) a.point) h.w).symm
  have hz : P.obj (J.obj y) = P.obj (J.obj x) :=
    congrArg HoPoint.mk (congrArg HoArrow.tgt (idOf γ))
  have hγ : P.map (J.map γ) = eqToHom hz.symm :=
    HoPoint.arrow_injective ((idOf γ).trans (HoPoint.arrow_eqToHom hz.symm).symm)
  have hinv : HoPoint.arrow (P.map (inv (J.map γ))) = HoArrow.id (P.obj (J.obj y)).point := by
    rw [P.map_inv]
    simp only [hγ, inv_eqToHom, HoPoint.arrow_eqToHom]
  obtain ⟨w, hws, hwt, hw⟩ := h.exists_arrow_lift y.point x.point
    (HoPoint.arrow (inv (J.map γ))) rfl rfl hinv
  obtain ⟨w, rfl⟩ := HoPoint.exists_arrow_eq (hZ := h.segal_fibre) w (p := y) (q := x) hws hwt
  have hJw : J.map w = inv (J.map γ) := HoPoint.arrow_injective hw
  have h₁ : IsIso (γ ≫ w) := h.isIso_of_map_eq_id _ (by
    change HoPoint.arrow (J.map (γ ≫ w)) = _
    rw [J.map_comp, hJw, IsIso.hom_inv_id]
    rfl)
  have h₂ : IsIso (w ≫ γ) := h.isIso_of_map_eq_id _ (by
    change HoPoint.arrow (J.map (w ≫ γ)) = _
    rw [J.map_comp, hJw, IsIso.inv_hom_id]
    rfl)
  refine ⟨w ≫ inv (γ ≫ w), by rw [← Category.assoc, IsIso.hom_inv_id], ?_⟩
  have e : w ≫ inv (γ ≫ w) = inv (w ≫ γ) ≫ w := by
    rw [← cancel_epi (w ≫ γ), IsIso.hom_inv_id_assoc, Category.assoc, ← Category.assoc γ,
      IsIso.hom_inv_id, Category.comp_id]
  rw [e, Category.assoc, IsIso.inv_hom_id]

end IsFibreOver

end Bridge

end HigherCat
