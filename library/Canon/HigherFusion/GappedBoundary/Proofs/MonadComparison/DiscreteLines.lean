import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.DiscreteSegalMonoid
import Canon.Lemmas.HigherCat.StrictSegalGlue

/-!
# Segal spaces with homotopy discrete vertices and arrows

In a Segal space whose first two levels are homotopy discrete all levels are, and the components
form a strict Segal set. An element of such a set over a simplex of another is a family of
elements over its edges, as soon as the vertices are those of the other.

## Main results

* `HigherFusion.isWeakEquivalence_toComponentsSSet_of_isHomotopyPullback`
* `HigherFusion.isStrictSegal_componentsSet`
* `HigherFusion.existsUnique_over_of_isStrictSegal`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat SimplexCategory

noncomputable section

namespace HigherFusion

variable {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]

/-- In a homotopy pullback square with three homotopy discrete corners the fourth is homotopy
discrete, and the components form a pullback square. -/
theorem isWeakEquivalence_toComponentsSSet_of_isHomotopyPullback
    (sq : IsHomotopyPullback a b f g) (hX : IsWeakEquivalence (toComponentsSSet.app X))
    (hY : IsWeakEquivalence (toComponentsSSet.app Y))
    (hZ : IsWeakEquivalence (toComponentsSSet.app Z)) :
    IsWeakEquivalence (toComponentsSSet.app W) ∧
      IsPullback (SSet.π₀Functor.map a) (SSet.π₀Functor.map b) (SSet.π₀Functor.map f)
        (SSet.π₀Functor.map g) := by
  let f₀ := SSet.π₀Functor.map f
  let g₀ := SSet.π₀Functor.map g
  have : ∀ K : SSet.{u}, SSet.KanComplex (componentsSSet.obj K) := fun K => discrete_kanComplex _
  have : SSet.KanComplex ((𝟭 SSet.{u}).obj X) := inferInstanceAs (SSet.KanComplex X)
  have : SSet.KanComplex ((𝟭 SSet.{u}).obj Y) := inferInstanceAs (SSet.KanComplex Y)
  have : SSet.KanComplex ((𝟭 SSet.{u}).obj Z) := inferInstanceAs (SSet.KanComplex Z)
  have hM : IsWeakEquivalence (hoPullback.map (f := f) (g := g) (f' := componentsSSet.map f)
      (g' := componentsSSet.map g) (toComponentsSSet.app X) (toComponentsSSet.app Y)
      (toComponentsSSet.app Z) (toComponentsSSet.naturality f) (toComponentsSSet.naturality g)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hX hY hZ _ _
  obtain ⟨w, hw⟩ := (exists_isWeakEquivalence_hoPullback_lift_discrete_iff (pullback.fst f₀ g₀)
    (pullback.snd f₀ g₀) f₀ g₀).2 (IsPullback.of_hasPullback f₀ g₀)
  have hd := (isWeakEquivalence_toComponents_iff_of_isWeakEquivalence hw).1
    (isWeakEquivalence_toComponents_discrete (pullback f₀ g₀))
  have : SSet.KanComplex (hoPullback f g) := kanComplex_hoPullback _ _
  have hW : IsWeakEquivalence (toComponentsSSet.app W) :=
    (isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
      (sq.isWeakEquivalence_lift.comp hM)).2 hd
  refine ⟨hW, (isHomotopyPullback_discrete_iff _ _ _ _).1
    ((isHomotopyPullback_iff_of_isWeakEquivalence hW hX hY hZ (toComponentsSSet.naturality a)
      (toComponentsSSet.naturality b) (toComponentsSSet.naturality f)
      (toComponentsSSet.naturality g) sq.w ?_).1 sq)⟩
  exact (componentsSSet.map_comp _ _).symm.trans
    ((congrArg componentsSSet.map sq.w).trans (componentsSSet.map_comp _ _))

variable {T : SimplicialObject SSet.{u}}

/-- In a Segal space whose first two levels are homotopy discrete all levels are. -/
theorem isWeakEquivalence_toComponentsSSet_level (hT : IsSegalSpace T)
    (h₀ : IsWeakEquivalence (toComponentsSSet.app (T _⦋0⦌)))
    (h₁ : IsWeakEquivalence (toComponentsSSet.app (T _⦋1⦌))) :
    ∀ m : ℕ, IsWeakEquivalence (toComponentsSSet.app (T _⦋m⦌))
  | 0 => h₀
  | m + 1 => by
    have := hT.1
    exact (isWeakEquivalence_toComponentsSSet_of_isHomotopyPullback (hT.2 m 1)
      (isWeakEquivalence_toComponentsSSet_level hT h₀ h₁ m) h₁ h₀).1

/-- The components of such a Segal space form a strict Segal set. -/
theorem isStrictSegal_componentsSet (hT : IsSegalSpace T)
    (h₀ : IsWeakEquivalence (toComponentsSSet.app (T _⦋0⦌)))
    (h₁ : IsWeakEquivalence (toComponentsSSet.app (T _⦋1⦌))) :
    (componentsSet T).IsStrictSegal := by
  refine isStrictSegal_of_existsUnique_glue fun m y z h => ?_
  have := hT.1
  have sq := ((Types.isPullback_iff _ _ _ _).1
    (isWeakEquivalence_toComponentsSSet_of_isHomotopyPullback (hT.2 m 1)
      (isWeakEquivalence_toComponentsSSet_level hT h₀ h₁ m) h₁ h₀).2)
  obtain ⟨x, hx⟩ := sq.2.2 y z h
  exact ⟨x, hx, fun x' hx' => sq.2.1 x' x ⟨hx'.1.trans hx.1.symm, hx'.2.trans hx.2.symm⟩⟩

/-- An element over a simplex of a strict Segal set is a family of elements over its edges, when
the elements over a vertex are one. -/
theorem existsUnique_over_of_isStrictSegal {P Q : SSet.{u}} (hP : P.IsStrictSegal)
    (hQ : Q.IsStrictSegal) (p : P ⟶ Q) (h₀ : Function.Bijective (p.app (op ⦋0⦌))) {m : ℕ}
    (w : Q _⦋m⦌) (x : Fin m → P _⦋1⦌)
    (hx : ∀ i, p.app _ (x i) = Q.map (mkOfSucc i).op w) :
    ∃! y : P _⦋m⦌, p.app _ y = w ∧ ∀ i, P.map (mkOfSucc i).op y = x i := by
  have := hP
  have := hQ
  let q := (Equiv.ofBijective _ h₀).symm
  have hq : ∀ v, p.app _ (q v) = v := fun v => (Equiv.ofBijective _ h₀).apply_symm_apply v
  have nat : ∀ {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (z : P.obj k),
      p.app l (P.map θ z) = Q.map θ (p.app k z) := fun θ z =>
    ConcreteCategory.congr_hom (p.naturality θ) z
  have hv : ∀ (i : Fin m) (c : Fin 2),
      P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op (x i) =
        q (Q.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ ((mkOfSucc i).toOrderHom c)).op w) :=
    fun i c => h₀.1 (by
      rw [hq, nat, hx, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp])
  let path : P.Path m :=
    { vertex := fun i => q (Q.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op w)
      arrow := x
      arrow_src := fun i => by
        change P.map (SimplexCategory.δ (1 : Fin 2)).op (x i) = _
        rw [SimplexCategory.δ_one_eq_const]
        exact hv i 0
      arrow_tgt := fun i => by
        change P.map (SimplexCategory.δ (0 : Fin 2)).op (x i) = _
        rw [SimplexCategory.δ_zero_eq_const]
        exact hv i 1 }
  obtain ⟨y, hy⟩ := (hP.segal m).2 path
  have harr : ∀ i, P.map (mkOfSucc i).op y = x i := fun i =>
    congrFun (congrArg SSet.Path.arrow hy) i
  have hvert : ∀ i, P.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op y =
      q (Q.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op w) := fun i =>
    congrFun (congrArg SSet.Path.vertex hy) i
  refine ⟨y, ⟨(hQ.segal m).1 ?_, harr⟩, fun y' hy' => (hP.segal m).1 ?_⟩
  · refine SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact (nat _ y).symm.trans ((congrArg (p.app _) (hvert i)).trans (hq _))
    · exact (nat _ y).symm.trans ((congrArg (p.app _) (harr i)).trans (hx i))
  · refine Eq.trans (?_ : P.spine m y' = path) hy.symm
    refine SSet.Path.ext (funext fun i => ?_) (funext fun i => hy'.2 i)
    refine h₀.1 (Eq.trans ?_ (hq _).symm)
    exact (nat _ y').trans (congrArg (fun t => Q.map _ t) hy'.1)

end HigherFusion
