import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# The fibres of families on correspondences over tuples of one colour

Over a tuple `X` with one position the only operation from `X` to itself that is seen by the
degenerate chains is the identity, so sections of the coefficients along any space under the
points over it give simplices of the family on correspondences in the fibre over `X`.

## Main definitions

* `InfinityCat.Operation.identity X r`: the identity operation of a tuple at a position.
* `InfinityCat.correspondenceFamily.sectionsToFibre`: the map from the coCartesian sections along
  a space `K` to the fibre over `X`, for a map to `K` from the points over the identity.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}

/-- The identity operation of a tuple, with a position of it as output. -/
abbrev Operation.identity (X : O) (r : Fin (π.obj X).card) : Operation π :=
  ⟨X, X, 𝟙 X, r⟩

/-- The constant chain of length `n` at a tuple: the degeneracy of the vertex of the tuple. -/
abbrev constChain (X : O) (n : ℕ) : ComposableArrows O n :=
  (ComposableArrows.mk₀ X).whiskerLeft
    ((⦋n⦌).const ⦋0⦌ 0).toOrderHom.monotone.functor

namespace SubOperation

variable {n : ℕ} {X : O} {r : Fin (π.obj X).card}

lemma toOperation_constChain (hr : ∀ s, s = r) (n : ℕ) :
    toOperation (constChain X n) =
      (Functor.const (SubOperation π (constChain X n))).obj (Operation.identity X r) := by
  have hx : ∀ x : SubOperation π (constChain X n),
      (toOperation (constChain X n)).obj x = Operation.identity X r := fun x =>
    congrArg (fun s => (⟨X, X, 𝟙 X, s⟩ : Operation π)) (hr x.root)
  refine CategoryTheory.Functor.hext hx fun x y f => ?_
  have key : ∀ {A A' : Operation π} (_ : A = Operation.identity X r)
      (_ : A' = Operation.identity X r) (g : A ⟶ A'),
      HEq g.pre (𝟙 X) → HEq g.post (𝟙 X) → HEq g (𝟙 (Operation.identity X r)) := by
    rintro _ _ rfl rfl g h h'
    exact heq_of_eq (Operation.Hom.ext (eq_of_heq h) (eq_of_heq h'))
  exact key (hx x) (hx y) _ HEq.rfl HEq.rfl

lemma leaves_constChain (hr : ∀ s, s = r) {n : ℕ} (x : SubOperation π (constChain X n)) :
    x.leaves = {r} := by
  refine Finset.ext fun s => ⟨fun _ => Finset.mem_singleton.2 (hr s), fun _ => mem_leaves.2 ?_⟩
  exact (congrFun (positionMap_id π X) s).trans (congrArg some ((hr s).trans (hr x.root).symm))

lemma toFinPtd_constChain (hr : ∀ s, s = r) (n : ℕ) :
    toFinPtd (constChain X n) =
      (Functor.const (SubOperation π (constChain X n))).obj (FinPtd.of.{w} 1) := by
  have hc : ∀ x : SubOperation π (constChain X n), x.leaves.card = 1 := fun x =>
    (congrArg Finset.card (leaves_constChain hr x)).trans (Finset.card_singleton r)
  refine CategoryTheory.Functor.hext (fun x => congrArg FinPtd.of (hc x)) fun x y f => ?_
  have key : ∀ {c c' : ℕ} (_ : c = 1) (_ : c' = 1) (g : Fin c → Option (Fin c')),
      (∀ i, (g i).isSome) → HEq g (some : Fin 1 → Option (Fin 1)) := by
    rintro _ _ rfl rfl g hg
    exact heq_of_eq (funext fun i => by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hg i)
      rw [hj, Subsingleton.elim j i])
  refine key (hc x) (hc y) (leavesMap f) fun i => ?_
  rw [leavesMap, show (constChain X n).map (homOfLE f.level_le) = 𝟙 X from rfl]
  erw [positionMap_id]
  refine (congrArg Option.isSome (dif_pos ?_)).trans rfl
  exact (Finset.ext_iff.1 (leaves_constChain hr y) _).2 (Finset.mem_singleton.2 (hr _))

/-- The level of a part, as a map to the simplex of the chain. -/
def levelMap (σ : ComposableArrows O n) : nerve (SubOperation π σ) ⟶ (Δ[n] : SSet.{w}) where
  app _ := ↾fun F => SSet.stdSimplex.objMk
    { toFun := fun i => (F.obj i).level
      monotone' := fun _ _ h => (F.map (homOfLE h)).level_le }
  naturality _ _ _ := rfl

lemma restrict_levelMap {m n : ℕ} (σ : ComposableArrows O n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (restrict (π := π) σ θ.toOrderHom) ≫ levelMap σ =
      levelMap (σ.whiskerLeft θ.toOrderHom.monotone.functor) ≫ SSet.stdSimplex.map θ :=
  rfl

/-- The levels of an edge of constant level are a degenerate edge. -/
lemma levelMap_eq_of_isLevelEdge {σ : ComposableArrows O n}
    (e : ComposableArrows (SubOperation π σ) 1) (h : IsLevelEdge e) :
    (levelMap σ).app (op ⦋1⦌) e =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n⦌ (e.obj 0).level) := by
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
  funext i
  match i with
  | 0 => rfl
  | 1 => exact h.symm

end SubOperation

variable {X : O} {r : Fin (π.obj X).card} (hr : ∀ s, s = r) {B E W K : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)
  (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K)
  (hj : j ≫ a = pullback.snd _ _ ≫ β)

/-- The points over the parts of a constant chain, as points over the identity. -/
def partPoints.toIdentity (n : ℕ) :
    partPoints ω (constChain X n) ⟶
      pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
        Δ[0] ⟶ nerve (Operation π)) ω :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (pullback.snd _ _) (by
    refine (SSet.comp_const _ _).trans (Eq.trans ?_ pullback.condition)
    exact (congrArg (pullback.fst (nerveMap (SubOperation.toOperation (constChain X n))) ω ≫ ·)
      (congrArg nerveMap (SubOperation.toOperation_constChain hr n))).trans rfl |>.symm)

lemma partPoints.restrict_toIdentity {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    partPoints.restrict ω (constChain X n) θ.toOrderHom ≫ partPoints.toIdentity hr ω n =
      partPoints.toIdentity (π := π) hr ω m :=
  pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by
    refine (Category.assoc _ _ _).trans ((congrArg
      (partPoints.restrict ω (constChain X n) θ.toOrderHom ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)

/-- The points over the parts of a constant chain, in the space `K` and with their level. -/
def partPoints.toSpace (n : ℕ) : partPoints ω (constChain X n) ⟶ K ⊗ Δ[n] :=
  lift (partPoints.toIdentity hr ω n ≫ j) (pullback.fst _ _ ≫ SubOperation.levelMap _)

lemma partPoints.restrict_toSpace {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    partPoints.restrict ω (constChain X n) θ.toOrderHom ≫ partPoints.toSpace hr ω j n =
      partPoints.toSpace hr ω j m ≫ K ◁ SSet.stdSimplex.map θ := by
  rw [partPoints.toSpace, partPoints.toSpace, comp_lift, lift_whiskerLeft]
  refine congrArg₂ lift ?_ ?_
  · rw [← partPoints.restrict_toIdentity hr ω θ]
    exact (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ SubOperation.levelMap _) (pullback.lift_fst _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (pullback.fst _ _ ≫ ·) (SubOperation.restrict_levelMap _ θ)

/-- The sections as a map of two variables to the coefficients. -/
def sectionsEvaluation : K ⊗ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
    E :=
  MonoidalClosed.uncurry ((underlying (coCartesianSectionsProj p (a ▷ NFin.{w}))).ι ≫
    (coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _)

/-- The sections lie over their base and over the pointed set with one point. -/
lemma sectionsEvaluation_comp : sectionsEvaluation p a ≫ p =
    lift (fst _ _ ≫ a) (SSet.const (NFin.pt 1)) := by
  rw [sectionsEvaluation, ← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
    coCartesianSectionsFamily_comp, ← Category.assoc, ← Category.assoc,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp only [Category.assoc, whiskerRight_snd, whiskerLeft_snd, lift_snd]
  exact (congrArg (snd K _ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)

/-- On the copy of `K` over an object every edge goes to a coCartesian edge. -/
lemma isCoCartesianEdge_sectionsEvaluation
    (v : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) _⦋0⦌) (e : K _⦋1⦌) :
    IsCoCartesianEdge p ((sectionsEvaluation p a).app _
      ((lift (𝟙 K) (SSet.const v)).app _ e)) := by
  have h := v.1.2.2 (𝟙 _) e
  rw [op_id, Functor.map_id_apply] at h
  exact h

/-- A simplex of sections, as a section on the parts of the constant chain: a point over a part
goes to the value at its point of `K` and at its level. -/
def sectionsToSimplex {d : SimplexCategoryᵒᵖ}
    (x : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}).obj d) :
    partPoints ω (constChain X d.unop.len) ⟶ E :=
  partPoints.toSpace hr ω j d.unop.len ≫ K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a

include hj in
lemma isCorrespondenceSection_sectionsToSimplex {d : SimplexCategoryᵒᵖ}
    (x : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}).obj d) :
    IsCorrespondenceSection ω β p (constChain X d.unop.len)
      (sectionsToSimplex hr ω p a j x) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [sectionsToSimplex, Category.assoc, Category.assoc, sectionsEvaluation_comp,
      partPoints.base, partPoints.toSpace]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst_assoc, lift_fst_assoc, hj]
      rw [partPoints.toIdentity, pullback.lift_snd_assoc]
    · simp only [Category.assoc, lift_snd, SSet.comp_const]
      rw [SubOperation.toFinPtd_constChain hr]
      rfl
  · have h := SubOperation.levelMap_eq_of_isLevelEdge _ he
    have h' := isCoCartesianEdge_sectionsEvaluation p a
      ((underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}).map
        (SimplexCategory.const ⦋0⦌ ⦋d.unop.len⦌
          ((((pullback.fst (nerveMap (SubOperation.toOperation _)) ω).app _ e).obj 0).level)).op x)
      ((partPoints.toIdentity hr ω _ ≫ j).app _ e)
    refine Eq.mp (congrArg (IsCoCartesianEdge p) ?_) h'
    refine congrArg ((sectionsEvaluation p a).app _) (Prod.ext rfl ?_)
    refine Eq.trans ?_ (congrArg ((SSet.yonedaEquiv.symm x).app (op ⦋1⦌)) h).symm
    exact ((underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) :
      SSet.{w}).map_comp_apply _ _ x).symm.trans rfl

/-- Sections on the parts of constant chains are natural in the simplex. -/
lemma restrict_sectionsToSimplex {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}).obj d) :
    partPoints.restrict ω (constChain X d.unop.len) θ.unop.toOrderHom ≫
        sectionsToSimplex hr ω p a j x =
      sectionsToSimplex hr ω p a j
        ((underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}).map θ x) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a)
    (partPoints.restrict_toSpace hr ω j θ.unop)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (partPoints.toSpace hr ω j d'.unop.len ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sectionsEvaluation p a) ?_)
  refine (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (K ◁ ·) ?_)
  exact SSet.yonedaEquiv.injective rfl

namespace correspondenceFamily

/-- The map from coCartesian sections of the coefficients along `K` to the family on
correspondences: a simplex goes to its values at the points and levels of the parts of the
degeneracy of the tuple. -/
def ofSections : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
    correspondenceFamily ω β p where
  app d := ↾fun x => ⟨constChain X d.unop.len, sectionsToSimplex hr ω p a j x,
    isCorrespondenceSection_sectionsToSimplex hr ω β p a j hj x⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CorrespondenceSimplex.ext ω β p rfl ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact (restrict_sectionsToSimplex hr ω p a j θ x).symm

lemma range_ofSections_le :
    SSet.Subcomplex.range (ofSections hr ω β p a j hj) ≤ fibre (proj ω β p) (nerveEquiv.symm X) := by
  rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
  exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨⦋n⦌.const ⦋0⦌ 0, rfl⟩

/-- For a tuple `X` with one position, a space `K` over the base and a map to it from the points
over the identity of `X`, the map from the infinity-category of coCartesian sections of the
coefficients along `K` to the fibre of the family on correspondences over `X`. -/
def sectionsToFibre : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
    fibre (proj ω β p) (nerveEquiv.symm X) :=
  SSet.Subcomplex.lift (ofSections hr ω β p a j hj) (range_ofSections_le hr ω β p a j hj)

end correspondenceFamily

end InfinityCat
