import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.Fibrant
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.SmashFunctors
import Mathlib.CategoryTheory.PUnit

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace TensorProductSanity

/-- The constant functor `Fin∗^I → Fin∗` at `⟨n⟩`. -/
abbrev constFin (I : Type) (n : ℕ) : (I → FinPointed) ⥤ FinPointed :=
  (Functor.const _).obj (FinPointed.of n)

/-- `⟨0⟩` is initial in `Fin∗`. -/
def isInitialZero : IsInitial (FinPointed.of 0) :=
  IsInitial.ofUniqueHom (fun _ => FinPointed.ofPartial Fin.elim0) fun _ m =>
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
      rcases o with _ | k
      · exact m.hom.map_point
      · exact k.elim0))

/-- Every edge is `𝟙`-coCartesian. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- The commutative ∞-operad `𝟙 : N(Fin∗) ⟶ N(Fin∗)` (HA Example 2.1.1.18). -/
def commOperad : InfinityOperad.{u} where
  toSSet := finPointedNerve.{u}
  proj := 𝟙 _
  isInfinityOperad := by
    refine ⟨MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩,
      ?_, ?_⟩
    · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
      exact ⟨τ₀, by simpa using h₀, by simp, fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
    · intro n c hc
      exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
        ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
          Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
            (hc i).symm, rfl, isCocartesianEdge_id _⟩⟩

/-- Zero variables: the constant functor at `⟨1⟩` on `Fin∗^∅` is a smash product functor. -/
theorem isSmashProductFunctor_constOne_empty :
    FinPointed.IsSmashProductFunctor (constFin Empty 1) :=
  ⟨⟨Iso.refl _⟩, fun i => i.elim⟩

/-- Zero variables: the constant functor at `⟨0⟩` on `Fin∗^∅` is not a smash product functor. -/
theorem not_isSmashProductFunctor_constZero_empty :
    ¬ FinPointed.IsSmashProductFunctor (constFin Empty 0) := by
  rintro ⟨⟨e⟩, -⟩
  have h0 : ∀ o : Option (Fin 0), o = none := fun o => by
    rcases o with _ | k
    · rfl
    · exact k.elim0
  have h2 : e.hom.hom.toFun none = none := e.hom.hom.map_point
  have hi : e.hom.hom.toFun (e.inv.hom.toFun (some 0)) = some 0 :=
    congrArg (fun g : FinPointed.of 1 ⟶ FinPointed.of 1 => g.hom.toFun (some 0)) e.inv_hom_id
  rw [h0 (e.inv.hom.toFun (some 0)), h2] at hi
  cases hi

/-- One variable: the identity `Fin∗^{pt} = Fin∗ → Fin∗` is a smash product functor (HA Example
2.2.5.10, `k = 1`). -/
theorem isSmashProductFunctor_eval_unit :
    FinPointed.IsSmashProductFunctor (Pi.eval (fun _ : Unit => FinPointed) ()) := by
  refine ⟨⟨Iso.refl _⟩, fun i a => ?_⟩
  have e : FinPointed.insertAt i a ⋙ Pi.eval (fun _ : Unit => FinPointed) () ≅ 𝟭 FinPointed :=
    Functor.pi'CompEval _ () ≪≫ eqToIso (if_pos (Subsingleton.elim () i))
  exact ⟨fun _ => preservesColimitsOfShape_of_natIso e.symm⟩

/-- One variable: the constant functor at `⟨1⟩` is not a smash product functor (it does not carry
the empty coproduct `⟨0⟩` to an initial object). -/
theorem not_isSmashProductFunctor_constOne_unit :
    ¬ FinPointed.IsSmashProductFunctor (constFin Unit 1) := by
  rintro ⟨-, h⟩
  have := h () fun _ => FinPointed.of 0
  have hI := IsInitial.isInitialObj (FinPointed.insertAt () (fun _ => FinPointed.of 0) ⋙
    constFin Unit 1) _ isInitialZero
  have := congrArg (fun g : FinPointed.of 1 ⟶ FinPointed.of 1 => g.hom.toFun (some 0))
    (hI.hom_ext (𝟙 _) (FinPointed.ofPartial fun _ => none))
  exact Option.some_ne_none _ this

/-- The value of a map of `Fin∗` on a point. -/
abbrev ap {X Y : FinPointed} (f : X ⟶ Y) (x : Option (Fin X)) : Option (Fin Y) := f.hom.toFun x

/-- Maps of `Fin∗` fix the base point. -/
theorem ap_none {X Y : FinPointed} (f : X ⟶ Y) : ap f none = none := f.hom.map_point

/-- `ap` of a composite. -/
theorem ap_comp {X Y Z : FinPointed} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Option (Fin X)) :
    ap (f ≫ g) x = ap g (ap f x) := rfl

/-- `ap` of `ofPartial f` on a non-base point. -/
theorem ap_ofPartial {m n : ℕ} (f : Fin m → Option (Fin n)) (k : Fin m) :
    ap (FinPointed.ofPartial f) (some k) = f k := rfl

/-- Maps of `Fin∗` agreeing on non-base points are equal. -/
theorem hom_ext' {X Y : FinPointed} {f g : X ⟶ Y} (h : ∀ k : Fin X, ap f (some k) = ap g (some k)) :
    f = g :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    rcases o with _ | k
    · exact (ap_none f).trans (ap_none g).symm
    · exact h k))

/-- A cocone over a discrete diagram in `Fin∗` is *coproduct-like*: the legs send
non-base points to non-base points, and every non-base point of the apex is hit exactly once. -/
def CoprodLike {K : Type} {X : Discrete K ⥤ FinPointed} (c : Cocone X) : Prop :=
  (∀ j (k : Fin (X.obj j)), ap (c.ι.app j) (some k) ≠ none) ∧
    ∀ p : Fin c.pt, ∃! q : Σ j, Fin (X.obj j), ap (c.ι.app q.1) (some q.2) = some p

/-- The cocone of indicator maps into `⟨1⟩`. -/
def indicatorCocone {K : Type} (X : Discrete K ⥤ FinPointed) (χ : (Σ j, Fin (X.obj j)) → Prop) :
    Cocone X where
  pt := FinPointed.of 1
  ι := Discrete.natTrans fun j => FinPointed.ofPartial (n := 1) fun k =>
    by classical exact if χ ⟨j, k⟩ then some (0 : Fin 1) else none

/-- A colimit cocone over a discrete diagram in `Fin∗` is coproduct-like. -/
theorem coprodLike_of_isColimit {K : Type} {X : Discrete K ⥤ FinPointed} {c : Cocone X}
    (hc : IsColimit c) : CoprodLike c := by
  classical
  refine ⟨fun j k h => ?_, fun p => ?_⟩
  · have := congrArg (fun g => ap g (some k)) (hc.fac (indicatorCocone X (· = ⟨j, k⟩)) j)
    simp only [ap_comp, h, ap_none] at this
    exact absurd this.symm (by simp [indicatorCocone, ap_ofPartial])
  · by_cases hp : ∃ q : Σ j, Fin (X.obj j), ap (c.ι.app q.1) (some q.2) = some p
    · obtain ⟨q, hq⟩ := hp
      refine ⟨q, hq, fun q' hq' => by_contra fun hne => ?_⟩
      have h1 := congrArg (fun g => ap g (some q.2)) (hc.fac (indicatorCocone X (· = q)) q.1)
      have h2 := congrArg (fun g => ap g (some q'.2)) (hc.fac (indicatorCocone X (· = q)) q'.1)
      simp only [ap_comp] at h1 h2
      rw [hq] at h1; rw [hq', h1] at h2
      simp [indicatorCocone, ap_ofPartial, hne] at h2
    · exfalso
      let d1 : c.pt ⟶ FinPointed.of 1 :=
        FinPointed.ofPartial fun q => if q = p then some 0 else none
      have := congrArg (fun g => ap g (some p)) (hc.hom_ext (f := d1)
        (f' := FinPointed.ofPartial fun _ => none) fun j => hom_ext' fun k => by
          rw [ap_comp, ap_comp]
          rcases h : ap (c.ι.app j) (some k) with _ | q
          · simp [ap_none]
          · have : q ≠ p := fun e => hp ⟨⟨j, k⟩, h.trans (congrArg _ e)⟩
            simp [d1, ap_ofPartial, this])
      simp [d1, ap_ofPartial] at this

/-- A coproduct-like cocone is a colimit. -/
def isColimitOfCoprodLike {K : Type} {X : Discrete K ⥤ FinPointed} {c : Cocone X}
    (h : CoprodLike c) : IsColimit c where
  desc s := FinPointed.ofPartial fun p =>
    (fun q : Σ j, Fin (X.obj j) => ap (s.ι.app q.1) (some q.2)) (h.2 p).exists.choose
  fac s j := hom_ext' fun k => by
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (h.1 j k)
    rw [ap_comp, hp, ap_ofPartial]
    exact congrArg (fun q : Σ j, Fin (X.obj j) => ap (s.ι.app q.1) (some q.2))
      ((h.2 p).unique (h.2 p).exists.choose_spec (y₂ := ⟨j, k⟩) hp)
  uniq s m hm := hom_ext' fun p => by
    obtain ⟨q, hq⟩ : ∃ q, q = (h.2 p).exists.choose := ⟨_, rfl⟩
    have hqs : ap (c.ι.app q.1) (some q.2) = some p := hq ▸ (h.2 p).exists.choose_spec
    rw [ap_ofPartial, ← hq, ← hqs, ← ap_comp, hm]

/-- A functor `G : Fin∗ → Fin∗` of the form `X ↦ X ∧ ⟨n⟩` (up to a chosen encoding `E`
of the non-base points of `G X` as `X × ⟨n⟩`) carries coproduct-like cocones to coproduct-like
cocones. -/
theorem coprodLike_map {G : FinPointed ⥤ FinPointed} {n : ℕ}
    (E : ∀ X : FinPointed, Fin (G.obj X) ≃ Fin X × Fin n)
    (hG : ∀ {X Y : FinPointed} (f : X ⟶ Y) (q : Fin (G.obj X)),
      ap (G.map f) (some q) = (ap f (some (E X q).1)).map fun a => (E Y).symm (a, (E X q).2))
    {K : Type} {X : Discrete K ⥤ FinPointed} {c : Cocone X} (h : CoprodLike c) :
    CoprodLike (G.mapCocone c) := by
  refine ⟨fun j q => ?_, fun p => ?_⟩
  · change ap (G.map (c.ι.app j)) (some q) ≠ none
    rw [hG]
    exact fun h0 => h.1 j _ (Option.map_eq_none_iff.1 h0)
  · obtain ⟨⟨j, x⟩, hx, hu⟩ := h.2 (E c.pt p).1
    refine ⟨⟨j, (E (X.obj j)).symm (x, (E c.pt p).2)⟩, ?_, ?_⟩
    · change ap (G.map (c.ι.app j)) (some _) = some p
      rw [hG]
      simp [hx]
    · rintro ⟨j', q'⟩ hq'
      change ap (G.map (c.ι.app j')) (some q') = some p at hq'
      rw [hG] at hq'
      obtain ⟨a, ha, hap⟩ := Option.map_eq_some_iff.1 hq'
      have hap' : (a, (E (X.obj j') q').2) = E c.pt p := by rw [← hap]; simp
      have hu' := hu ⟨j', (E (X.obj j') q').1⟩ (by show ap _ _ = _; rw [ha, ← hap'])
      cases hu'
      refine Sigma.ext rfl (heq_of_eq ?_)
      rw [← congrArg Prod.snd hap']
      simp

/-- A functor `Fin∗ → Fin∗` of the form `X ↦ X ∧ ⟨n⟩` preserves finite coproducts. -/
theorem preservesFiniteCoproducts_of_smashLike {G : FinPointed ⥤ FinPointed} {n : ℕ}
    (E : ∀ X : FinPointed, Fin (G.obj X) ≃ Fin X × Fin n)
    (hG : ∀ {X Y : FinPointed} (f : X ⟶ Y) (q : Fin (G.obj X)),
      ap (G.map f) (some q) = (ap f (some (E X q).1)).map fun a => (E Y).symm (a, (E X q).2)) :
    PreservesFiniteCoproducts G :=
  ⟨fun _ => ⟨fun {_} => ⟨fun hc =>
    ⟨isColimitOfCoprodLike (coprodLike_map E hG (coprodLike_of_isColimit hc))⟩⟩⟩⟩

/-- The binary smash product `Fin∗^{Bool} → Fin∗`. -/
abbrev smashBool : (Bool → FinPointed) ⥤ FinPointed :=
  Functor.prod' (Pi.eval (fun _ : Bool => FinPointed) false)
    (Pi.eval (fun _ : Bool => FinPointed) true) ⋙ FinPointed.smash

/-- `x ↦ x ∧ a(true)` on maps, on non-base points. -/
theorem ap_smashBool_false (a : Bool → FinPointed) {X Y : FinPointed} (f : X ⟶ Y)
    (q : Fin ((FinPointed.insertAt false a ⋙ smashBool).obj X)) :
    ap ((FinPointed.insertAt false a ⋙ smashBool).map f) (some q) =
      ((ap f (some ((finProdFinEquiv (m := X) (n := a true)).symm q).1)).map fun x =>
        finProdFinEquiv (m := Y) (n := a true) (x, (finProdFinEquiv.symm q).2) :
          Option (Fin (Nat.mul (Y : ℕ) (a true : ℕ)))) := by
  rw [Option.map_eq_bind]
  rfl

/-- `x ↦ a(false) ∧ x` on maps, on non-base points. -/
theorem ap_smashBool_true (a : Bool → FinPointed) {X Y : FinPointed} (f : X ⟶ Y)
    (q : Fin ((FinPointed.insertAt true a ⋙ smashBool).obj X)) :
    ap ((FinPointed.insertAt true a ⋙ smashBool).map f) (some q) =
      ((ap f (some ((finProdFinEquiv (m := a false) (n := X)).symm q).2)).map fun x =>
        finProdFinEquiv (m := a false) (n := Y) ((finProdFinEquiv.symm q).1, x) :
          Option (Fin (Nat.mul (a false : ℕ) (Y : ℕ)))) :=
  rfl

/-- The binary smash product `Fin∗^{Bool} → Fin∗`, `(⟨m⟩, ⟨n⟩) ↦ ⟨mn⟩`, is a smash product
functor (HA Example 2.2.5.10, `k = 2`). -/
theorem isSmashProductFunctor_smash_bool : FinPointed.IsSmashProductFunctor
    (Functor.prod' (Pi.eval (fun _ : Bool => FinPointed) false)
      (Pi.eval (fun _ : Bool => FinPointed) true) ⋙ FinPointed.smash) := by
  refine ⟨⟨Iso.refl _⟩, fun i a => ?_⟩
  cases i
  · exact preservesFiniteCoproducts_of_smashLike (n := a true)
      (fun _ => finProdFinEquiv.symm) fun f q => ap_smashBool_false a f q
  · exact preservesFiniteCoproducts_of_smashLike (n := a false)
      (fun _ => finProdFinEquiv.symm.trans (Equiv.prodComm _ _)) fun f q => ap_smashBool_true a f q

section

attribute [local instance 2000] Classical.decEq

/-- There is a smash product functor of every finite set of variables. -/
theorem exists_isSmashProductFunctor (I : Type) [Finite I] :
    ∃ F : (I → FinPointed) ⥤ FinPointed, FinPointed.IsSmashProductFunctor F := by
  induction I using Finite.induction_empty_option with
  | of_equiv e h =>
    obtain ⟨F, hF⟩ := h
    exact ⟨_, FinPointed.Aux.isSmashProductFunctor_relabel e.symm hF⟩
  | h_empty => exact ⟨constFin PEmpty 1, ⟨Iso.refl _⟩, fun i => i.elim⟩
  | @h_option α _ h =>
    have h' (b : Bool) : ∃ G : ((bif b then PUnit else α) → FinPointed) ⥤ FinPointed,
        FinPointed.IsSmashProductFunctor G := by
      cases b
      · exact h
      · exact ⟨_, FinPointed.Aux.isSmashProductFunctor_eval_punit⟩
    choose G hG using h'
    exact ⟨_, FinPointed.Aux.isSmashProductFunctor_relabel
      ((Equiv.optionEquivSumPUnit α).trans (Equiv.sumEquivSigmaBool α PUnit))
        (FinPointed.Aux.isSmashProductFunctor_sigmaComp (I := fun b => bif b then PUnit else α)
          (by convert isSmashProductFunctor_smash_bool) hG)⟩

end

/-- For a finite set `I` there is exactly one morphism between two smash product functors, so `S(I)`
is equivalent to the category with one object and one morphism (HA Notation 2.2.5.11). -/
theorem nonempty_smashProductFunctors_equivalence (I : Type) [DecidableEq I] [Finite I] :
    Nonempty (FinPointed.SmashProductFunctors I ≌ Discrete PUnit.{1}) := by
  refine (equiv_punit_iff_unique _).2 ⟨?_, ComplementaryLemmas.SmashFunctors.nonempty_unique_hom⟩
  obtain ⟨F, hF⟩ := exists_isSmashProductFunctor I
  exact ⟨⟨⟨F, by convert hF⟩⟩⟩

/-- `N(∧) : N(Fin∗) × N(Fin∗) → N(Fin∗)` is a bifunctor `Comm^⊗ × Comm^⊗ → Comm^⊗`. -/
theorem isBifunctor_finPointedSmash :
    InfinityOperad.IsBifunctor (O := commOperad.{u}) (O' := commOperad.{u})
      (O'' := commOperad.{u}) Preoperad.finPointedSmash := by
  refine ⟨by simp [commOperad], fun e e' he he' => ⟨?_, isCocartesianEdge_id _⟩⟩
  exact (Preoperad.smashProd commOperad.toPreoperad commOperad.toPreoperad).marked_inert (e, e')
    ⟨Or.inl he, Or.inl he'⟩

/-- The first projection `N(Fin∗) × N(Fin∗) → N(Fin∗)` is not a bifunctor of `Comm^⊗`: it sends
`(⟨1⟩, ⟨0⟩)` to `⟨1⟩`, not to `⟨1⟩ ∧ ⟨0⟩ = ⟨0⟩`. -/
theorem not_isBifunctor_fst :
    ¬ InfinityOperad.IsBifunctor (O := commOperad.{u}) (O' := commOperad.{u})
      (O'' := commOperad.{u}) (fst _ _) := by
  rintro ⟨h, -⟩
  have := congrArg (fun φ : finPointedNerve.{u} ⊗ finPointedNerve.{u} ⟶ finPointedNerve.{u} =>
    ((φ.app _ ((finStarVertex 1, finStarVertex 0) :
      (finPointedNerve.{u} ⊗ finPointedNerve.{u}) _⦋0⦌)).down.obj 0 : FinPointed)) h
  exact absurd this (by decide : (1 : ℕ) ≠ 0)

/-- A bifunctor carries every pair of inert edges to an inert edge. -/
theorem IsBifunctor.isInertOver {O O' O'' : InfinityOperad.{u}}
    {f : O.toSSet ⊗ O'.toSSet ⟶ O''.toSSet} (h : InfinityOperad.IsBifunctor f)
    (e : O.toSSet _⦋1⦌) (e' : O'.toSSet _⦋1⦌) (he : IsInertOver O.proj e)
    (he' : IsInertOver O'.proj e') : IsInertOver O''.proj (f.app _ (e, e')) :=
  h.2 e e' he he'

/-- A tensor product `f` is a bifunctor. -/
theorem IsTensorProduct.isBifunctor {O O' O'' : InfinityOperad.{u}}
    {f : O.toSSet ⊗ O'.toSSet ⟶ O''.toSSet} (h : InfinityOperad.IsTensorProduct f) :
    InfinityOperad.IsBifunctor f :=
  h.2.1

/-- For a tensor product `f`, every restriction `θ : Alg_{O''}(C) → BiFunc(O, O'; C)` of
composition with `f` is an equivalence of ∞-categories. -/
theorem IsTensorProduct.isCategoricalEquivalence {O O' O'' : InfinityOperad.{u}}
    {f : O.toSSet ⊗ O'.toSSet ⟶ O''.toSSet} (h : InfinityOperad.IsTensorProduct f)
    (C : InfinityOperad.{u})
    (θ : (operadAlgebras O''.proj C.proj : SSet.{u}) ⟶ InfinityOperad.bifunctors O O' C)
    (hθ : θ ≫ (InfinityOperad.bifunctors O O' C).ι =
      (operadAlgebras O''.proj C.proj).ι ≫ relativeFunctorSpace.precomp f h.1 C.proj) :
    IsCategoricalEquivalence θ := by
  obtain ⟨θ', h', e⟩ := h.2.2 C
  obtain rfl : θ = θ' := (cancel_mono (InfinityOperad.bifunctors O O' C).ι).1 (hθ.trans h'.symm)
  exact e

/-- Restriction along `g` acts on vertices by precomposition with `g`. -/
theorem toHom_precomp_app {A A' S C : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S} (g : A' ⟶ A)
    (h : g ≫ f = f') (q : C ⟶ S) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp g h q).app _ v) =
      g ≫ relativeFunctorSpace.toHom v := by
  have h1 : relativeFunctorSpace.precomp g h q ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pre g).app C := pullback.lift_fst _ _ _
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, ← NatTrans.comp_app_apply, h1,
    NatTrans.comp_app_apply, homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp,
    uncurry_pre_app, lift_whiskerRight_assoc, comp_lift_assoc, Category.comp_id,
    Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext (g ≫ _)
      (stdSimplex.isTerminalObj₀.from _)]

/-- The first projection `N(Fin∗) × N(Fin∗) → N(Fin∗)` does not exhibit `Comm^⊗` as a tensor
product of `Comm^⊗` with itself (it is not even a bifunctor). -/
theorem not_isTensorProduct_fst :
    ¬ InfinityOperad.IsTensorProduct (O := commOperad.{u}) (O' := commOperad.{u})
      (O'' := commOperad.{u}) (fst _ _) :=
  fun h => not_isBifunctor_fst h.2.1

/-- For a tensor product `f`, `θ : Alg_{O''}(C) → BiFunc(O, O'; C)` is composition with `f`: an
algebra `A : O''^⊗ → C^⊗` goes to the bifunctor `A ∘ f`. -/
theorem IsTensorProduct.toHom_theta {O O' O'' : InfinityOperad.{u}}
    {f : O.toSSet ⊗ O'.toSSet ⟶ O''.toSSet} (h : InfinityOperad.IsTensorProduct f)
    (C : InfinityOperad.{u})
    (θ : (operadAlgebras O''.proj C.proj : SSet.{u}) ⟶ InfinityOperad.bifunctors O O' C)
    (hθ : θ ≫ (InfinityOperad.bifunctors O O' C).ι =
      (operadAlgebras O''.proj C.proj).ι ≫ relativeFunctorSpace.precomp f h.1 C.proj)
    (A : (operadAlgebras O''.proj C.proj : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((InfinityOperad.bifunctors O O' C).ι.app _ (θ.app _ A)) =
      f ≫ relativeFunctorSpace.toHom ((operadAlgebras O''.proj C.proj).ι.app _ A) := by
  rw [← toHom_precomp_app f h.1, ← NatTrans.comp_app_apply, hθ, NatTrans.comp_app_apply]

section MulOp

variable {I : Type} [DecidableEq I]

/-- The multimorphism `g : ∏ᵢ Oᵢ^⊗ → O'^⊗`, lying over `F ∘ ∏ᵢ pᵢ`, as a vertex of
`Fun(∏ᵢ Oᵢ^⊗, O'^⊗) ×_{Fun(∏ᵢ Oᵢ^⊗, N(Fin∗))} N(S(I))`. -/
def mulVertex (O : I → InfinityOperad.{u}) (O' : InfinityOperad.{u})
    (g : (∏ᶜ fun i => (O i).toSSet) ⟶ O'.toSSet) (F : FinPointed.SmashProductFunctors I)
    (hg : curry (fst _ (Δ[0] : SSet.{u}) ≫ g) ≫ (ihom (∏ᶜ fun i => (O i).toSSet)).map O'.proj =
      SSet.const (ULift.up (ComposableArrows.mk₀ F) : InfinityOperad.smashFunctorsNerve.{u} I _⦋0⦌)
        ≫ curry (InfinityOperad.multiEvaluation O)) :
    (pullback ((ihom (∏ᶜ fun i => (O i).toSSet)).map O'.proj)
      (curry (InfinityOperad.multiEvaluation O))) _⦋0⦌ :=
  yonedaEquiv (pullback.lift _ _ hg)

/-- Every edge of `mulVertex g` sends `(e, t)` to `g(e)`. -/
theorem uncurry_mulVertex_app (O : I → InfinityOperad.{u}) (O' : InfinityOperad.{u})
    (g : (∏ᶜ fun i => (O i).toSSet) ⟶ O'.toSSet) (F : FinPointed.SmashProductFunctors I) (hg)
    (f : ⦋1⦌ ⟶ ⦋0⦌) (e : (∏ᶜ fun i => (O i).toSSet) _⦋1⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    (uncurry (yonedaEquiv.symm ((pullback.fst ((ihom (∏ᶜ fun i => (O i).toSSet)).map O'.proj)
      (curry (InfinityOperad.multiEvaluation O))).app _
        ((pullback ((ihom (∏ᶜ fun i => (O i).toSSet)).map O'.proj)
          (curry (InfinityOperad.multiEvaluation O))).map f.op (mulVertex O O' g F hg))))).app _
            (e, t) = g.app _ e := by
  rw [NatTrans.naturality_apply, mulVertex, ← yonedaEquiv_comp, pullback.lift_fst]
  rw [yonedaEquiv_naturality, Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry]
  rfl

/-- A simplex all of whose `n`-faces satisfy `R` lies in `largestWith X n R`. -/
theorem mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {k : ℕ} {s : X _⦋k⦌}
    (h : ∀ g : ⦋n⦌ ⟶ ⦋k⦌, R (X.map g.op s)) :
    s ∈ (Subcomplex.largestWith X n R).obj (op ⦋k⦌) := by
  let A : X.Subcomplex :=
    { obj := fun U => {t | ∀ g : ⦋n⦌ ⟶ U.unop, R (X.map g.op t)}
      map := fun {U V} f t ht g => by
        have := ht (g ≫ f.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this }
  have hA : A ∈ Set.ofPred fun B : X.Subcomplex => ∀ t ∈ B.obj (op ⦋n⦌), R t := fun t ht => by
    simpa using ht (𝟙 _)
  exact (le_sSup hA : A ≤ Subcomplex.largestWith X n R) (op ⦋k⦌) h

/-- `mulVertex g` lies in `MulOp∞^Δ` when `g` carries inert families to inert edges. -/
theorem mulVertex_mem (O : I → InfinityOperad.{u}) (O' : InfinityOperad.{u})
    (g : (∏ᶜ fun i => (O i).toSSet) ⟶ O'.toSSet) (F : FinPointed.SmashProductFunctors I) (hg)
    (hinert : ∀ e : (∏ᶜ fun i => (O i).toSSet) _⦋1⦌,
      (∀ i, IsInertOver (O i).proj ((Pi.π (fun i => (O i).toSSet) i).app _ e)) →
        IsInertOver O'.proj (g.app _ e)) :
    mulVertex O O' g F hg ∈ (InfinityOperad.multimorphismSpace O O').obj (op ⦋0⦌) :=
  mem_largestWith fun f e he => by
    rw [uncurry_mulVertex_app]
    exact hinert e he

/-- A vertex of the fibre product whose multimorphism sends some family of inert edges to a
non-inert edge of `O'^⊗` is not in `MulOp∞^Δ({Oᵢ}, O')`. -/
theorem not_mem_multimorphismSpace (O : I → InfinityOperad.{u}) (O' : InfinityOperad.{u})
    (s : (pullback ((ihom (∏ᶜ fun i => (O i).toSSet)).map O'.proj)
      (curry (InfinityOperad.multiEvaluation O))) _⦋0⦌)
    (e : (∏ᶜ fun i => (O i).toSSet) _⦋1⦌)
    (he : ∀ i, IsInertOver (O i).proj ((Pi.π (fun i => (O i).toSSet) i).app _ e))
    (t : (Δ[0] : SSet.{u}) _⦋1⦌)
    (hne : ¬ IsInertOver O'.proj ((uncurry (yonedaEquiv.symm ((pullback.fst
      ((ihom (∏ᶜ fun i => (O i).toSSet)).map O'.proj)
        (curry (InfinityOperad.multiEvaluation O))).app _ s))).app _ (e, t))) :
    s ∉ (InfinityOperad.multimorphismSpace O O').obj (op ⦋0⦌) := by
  intro hs
  have h := InfinityOperad.Aux.of_mem_largestWith ((InfinityOperad.multimorphismSpace O O').map
    (SimplexCategory.σ 0).op hs) e he
  rw [NatTrans.naturality_apply, ← yonedaEquiv_symm_naturality_left, uncurry_natural_left] at h
  have key : ∀ (u : (∏ᶜ fun i => (O i).toSSet) ⊗ Δ[0] ⟶ O'.toSSet) (x : (Δ[1] : SSet.{u}) _⦋1⦌),
      ((_ ◁ SSet.stdSimplex.map (SimplexCategory.σ 0)) ≫ u).app _ (e, x) = u.app _ (e, t) :=
    fun u x => congrArg (u.app _) (Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
  exact hne (key _ _ ▸ h)

/-- The evaluation functor, as an object of `S(Unit)`. -/
abbrev evalUnit : FinPointed.SmashProductFunctors Unit :=
  ⟨⟨Pi.eval (fun _ : Unit => FinPointed) (), isSmashProductFunctor_eval_unit⟩⟩

/-- The projection `∏_{Unit} O^⊗ → O^⊗` lies over the evaluation functor. -/
theorem hg_id (O : InfinityOperad.{u}) :
    curry (fst _ (Δ[0] : SSet.{u}) ≫ Pi.π (fun _ : Unit => O.toSSet) ()) ≫
        (ihom (∏ᶜ fun _ : Unit => O.toSSet)).map O.proj =
      SSet.const (ULift.up (ComposableArrows.mk₀ evalUnit) :
        InfinityOperad.smashFunctorsNerve.{u} Unit _⦋0⦌) ≫
          curry (InfinityOperad.multiEvaluation fun _ : Unit => O) := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry]
  ext n ⟨x, t⟩
  refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) fun k k' φ => ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (Category.id_comp _).symm

/-- The identity multimorphism: the projection `∏_{Unit} O^⊗ → O^⊗`, over the evaluation functor
`Fin∗^{Unit} → Fin∗` of `S(Unit)`, is a vertex of `MulOp∞^Δ({O}, O)`. -/
theorem mulVertex_id_mem (O : InfinityOperad.{u}) :
    mulVertex (fun _ : Unit => O) O (Pi.π (fun _ : Unit => O.toSSet) ()) evalUnit (hg_id O) ∈
      (InfinityOperad.multimorphismSpace (fun _ : Unit => O) O).obj (op ⦋0⦌) :=
  mulVertex_mem _ _ _ _ _ fun _ he => he ()

/-- The constant functor at `⟨1⟩`, the object of `S(∅)`. -/
abbrev constOneEmpty : FinPointed.SmashProductFunctors Empty :=
  ⟨⟨constFin Empty 1, isSmashProductFunctor_constOne_empty⟩⟩

/-- The constant map at `⟨1⟩` lies over the constant functor of `S(∅)`. -/
theorem hg_unit :
    curry (fst _ (Δ[0] : SSet.{u}) ≫
        (SSet.const (finStarVertex 1) : (∏ᶜ fun i : Empty => (i.elim : InfinityOperad.{u}).toSSet)
          ⟶ commOperad.{u}.toSSet)) ≫
        (ihom (∏ᶜ fun i : Empty => (i.elim : InfinityOperad.{u}).toSSet)).map commOperad.proj =
      SSet.const (ULift.up (ComposableArrows.mk₀ constOneEmpty) :
        InfinityOperad.smashFunctorsNerve.{u} Empty _⦋0⦌) ≫
          curry (InfinityOperad.multiEvaluation
            fun i : Empty => (i.elim : InfinityOperad.{u})) := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry]
  ext n ⟨x, t⟩
  refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) fun k k' φ => ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (Category.id_comp _).symm

/-- Degenerate case `I = ∅`: the nullary multimorphism at `⟨1⟩` (the unit of `Comm^⊗`), over the
constant functor of `S(∅)`, is a vertex of `MulOp∞^Δ(∅, Comm)`. -/
theorem mulVertex_unit_mem :
    mulVertex (fun i : Empty => (i.elim : InfinityOperad.{u})) commOperad
      (SSet.const (finStarVertex 1)) constOneEmpty hg_unit ∈
      (InfinityOperad.multimorphismSpace (fun i : Empty => (i.elim : InfinityOperad.{u}))
        commOperad).obj (op ⦋0⦌) :=
  mulVertex_mem _ _ _ _ _ fun _ _ =>
    ⟨fun j => ⟨some j, rfl, fun _ hi => hi⟩, isCocartesianEdge_id _⟩

/-- The binary smash product, as an object of `S(Bool)` (for the classical decidable
equality that `MulSimplex` uses). -/
abbrev smashBoolObj : @FinPointed.SmashProductFunctors Bool (Classical.decEq Bool) :=
  ⟨⟨smashBool, by convert isSmashProductFunctor_smash_bool⟩⟩

/-- The pair of factors `∏_{Bool} N(Fin∗) → N(Fin∗) × N(Fin∗)`. -/
abbrev commPair : (∏ᶜ fun _ : Bool => commOperad.{u}.toSSet) ⟶
    commOperad.{u}.toSSet ⊗ commOperad.{u}.toSSet :=
  lift (Pi.π (fun _ : Bool => commOperad.{u}.toSSet) false)
    (Pi.π (fun _ : Bool => commOperad.{u}.toSSet) true)

/-- The multiplication of the commutative ∞-operad as an `m`-simplex of
`MulOp∞^Δ({Comm, Comm}, Comm)`: the map `N(∧) : ∏_{Bool} N(Fin∗) × Δ[m] → N(Fin∗)`
(constant in `Δ[m]`) over the constant chain at the binary smash product functor
`Fin∗^{Bool} → Fin∗` of `S(Bool)` (HA Example 2.2.5.10, `k = 2`). -/
def commMulSimplex (m : SimplexCategory) :
    InfinityOperad.Aux.MulSimplex (fun _ : Bool => commOperad.{u}) commOperad.{u} m where
  hom := fst _ _ ≫ commPair ≫ Preoperad.finPointedSmash
  fn := (Functor.const _).obj smashBoolObj
  comm := InfinityOperad.Aux.MulSimplex.comm_of_app fun _ _ _ => ULift.ext _ _
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  inert _ _ he := IsBifunctor.isInertOver isBifunctor_finPointedSmash _ _ (he false) (he true)

/-- The multiplication of `Comm` on the edge `Δ[1]`: a `1`-simplex of
`MulOp∞^Δ({Comm, Comm}, Comm)` (HA Construction 2.2.5.12 with Example 2.2.5.10, `k = 2`,
pdf p. 222). -/
def commMulEdge :
    InfinityOperad.Aux.MulSimplex (fun _ : Bool => commOperad.{0}) commOperad.{0} ⦋1⦌ :=
  commMulSimplex ⦋1⦌

/-- The identity multimorphism of `Comm` on the edge `Δ[1]`. -/
def commIdentityEdge :
    InfinityOperad.Aux.MulSimplex (fun _ : PUnit => commOperad.{0}) commOperad.{0} ⦋1⦌ :=
  InfinityOperad.Aux.MulSimplex.identity _ _

end MulOp

section OpInfinity

attribute [local instance 2000] Classical.decEq

/-- The projection `∏_{PUnit} O^⊗ → O^⊗` lies over the evaluation functor, the unit of
`S(PUnit)`. -/
theorem hg_punit (O : InfinityOperad.{u}) :
    curry (fst _ (Δ[0] : SSet.{u}) ≫ Pi.π (fun _ : PUnit => O.toSSet) PUnit.unit) ≫
        (ihom (∏ᶜ fun _ : PUnit => O.toSSet)).map O.proj =
      SSet.const (ULift.up (ComposableArrows.mk₀ FinPointed.SmashProductFunctors.unit) :
        InfinityOperad.smashFunctorsNerve.{u} PUnit _⦋0⦌) ≫
          curry (InfinityOperad.multiEvaluation fun _ : PUnit => O) := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry]
  ext n ⟨x, t⟩
  refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) fun k k' φ => ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (Category.id_comp _).symm

/-- The identity of `Op∞^Δ` at `O` is the vertex of `mulVertex_id_mem` (here indexed by `PUnit`
with the classical decidable equality): the projection `∏_{PUnit} O^⊗ → O^⊗` over the
evaluation functor `Fin∗^{PUnit} → Fin∗`. -/
theorem simplicialColoredOperad_id (O : InfinityOperad.{u}) :
    ((InfinityOperad.simplicialColoredOperad.{u}.level (op ⦋0⦌)).id O).1 =
      mulVertex (fun _ : PUnit => O) O (Pi.π (fun _ : PUnit => O.toSSet) PUnit.unit)
        FinPointed.SmashProductFunctors.unit (hg_punit O) := by
  refine congrArg SSet.yonedaEquiv (pullback.hom_ext ?_ ?_)
  · rw [pullback.lift_fst, pullback.lift_fst]
    rfl
  · rw [pullback.lift_snd, pullback.lift_snd]
    exact (yonedaEquiv_symm_zero _).trans
      (congrArg SSet.const (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))

/-- The identity of `Op∞^Δ` at `O` lies in `MulOp∞^Δ({O}, O)`, as `mulVertex_id_mem` says (a
projection of the identity's own membership proof, `mulVertex_id_mem` re-indexed by `PUnit`; it
tests nothing beyond `simplicialColoredOperad_id`). -/
theorem simplicialColoredOperad_id_mem (O : InfinityOperad.{u}) :
    mulVertex (fun _ : PUnit => O) O (Pi.π (fun _ : PUnit => O.toSSet) PUnit.unit)
        FinPointed.SmashProductFunctors.unit (hg_punit O) ∈
      (InfinityOperad.multimorphismSpace (fun _ : PUnit => O) O).obj (op ⦋0⦌) :=
  simplicialColoredOperad_id O ▸ ((InfinityOperad.simplicialColoredOperad.{u}.level
    (op ⦋0⦌)).id O).2

/-- `μ`, the multiplication of `Comm`, as a vertex of `MulOp∞^Δ({Comm, Comm}, Comm)`. -/
abbrev commMulVertex :
    (InfinityOperad.multimorphismSpace (fun _ : Bool => commOperad.{u}) commOperad.{u} :
      SSet.{u}) _⦋0⦌ :=
  (commMulSimplex.{u} ⦋0⦌).toSimplex

/-- The `j`-th block `∏_{(j', i)} N(Fin∗) → ∏_i N(Fin∗)` followed by the pair of factors. -/
theorem commPair_block (j : Bool) :
    (Pi.lift fun i => Pi.π (fun _ : (Σ _ : Bool, Bool) => commOperad.{u}.toSSet) ⟨j, i⟩) ≫
        commPair.{u} =
      lift (Pi.π (fun _ : (Σ _ : Bool, Bool) => commOperad.{u}.toSSet) ⟨j, false⟩)
        (Pi.π (fun _ : (Σ _ : Bool, Bool) => commOperad.{u}.toSSet) ⟨j, true⟩) :=
  CartesianMonoidalCategory.hom_ext _ _
    (by simp only [commPair, Category.assoc, lift_fst, Pi.lift_π])
    (by simp only [commPair, Category.assoc, lift_snd, Pi.lift_π])

/-- Composition in `Op∞^Δ` (HA Construction 2.2.5.12): for the multiplication `μ = N(∧)` of
`Comm`, the composite `μ ∘ (μ, μ)` computed by `(simplicialColoredOperad.level ⦋0⦌).comp` is the
four-fold smash product `((x₀₀ ∧ x₀₁) ∧ (x₁₀ ∧ x₁₁))` on `∏_{Σ_{Bool} Bool} N(Fin∗)`. -/
theorem simplicialColoredOperad_comp_commMul :
    (InfinityOperad.Aux.MulSimplex.ofSimplex
      ((InfinityOperad.simplicialColoredOperad.{u}.level (op ⦋0⦌)).comp
        (fun _ : Bool => commMulVertex.{u}) commMulVertex.{u})).hom =
    fst _ _ ≫ lift
      (lift (Pi.π (fun _ : (Σ _ : Bool, Bool) => finPointedNerve.{u}) ⟨false, false⟩)
        (Pi.π (fun _ : (Σ _ : Bool, Bool) => finPointedNerve.{u}) ⟨false, true⟩) ≫
          Preoperad.finPointedSmash)
      (lift (Pi.π (fun _ : (Σ _ : Bool, Bool) => finPointedNerve.{u}) ⟨true, false⟩)
        (Pi.π (fun _ : (Σ _ : Bool, Bool) => finPointedNerve.{u}) ⟨true, true⟩) ≫
          Preoperad.finPointedSmash) ≫ Preoperad.finPointedSmash := by
  change (InfinityOperad.Aux.MulSimplex.ofSimplex (InfinityOperad.Aux.MulSimplex.comp
    (fun _ => InfinityOperad.Aux.MulSimplex.ofSimplex commMulVertex.{u})
      (InfinityOperad.Aux.MulSimplex.ofSimplex commMulVertex.{u})).toSimplex).hom = _
  simp only [InfinityOperad.Aux.MulSimplex.ofSimplex_toSimplex]
  change lift _ _ ≫ fst _ _ ≫ commPair ≫ Preoperad.finPointedSmash = _
  rw [lift_fst_assoc]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ Preoperad.finPointedSmash) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  all_goals
    simp only [commPair, Category.assoc, lift_fst, lift_snd, Pi.lift_π]
    exact (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Preoperad.finPointedSmash)
        (commPair_block _))))

/-- Relabelling in `Op∞^Δ` (HA Construction 2.2.5.12): `μ = N(∧)` relabelled along the swap of
`Bool` by `(simplicialColoredOperad.level ⦋0⦌).relabel` is `N(∧) ∘ swap`, `(x, y) ↦ y ∧ x`. -/
theorem simplicialColoredOperad_relabel_commMul :
    (InfinityOperad.Aux.MulSimplex.ofSimplex
      ((InfinityOperad.simplicialColoredOperad.{u}.level (op ⦋0⦌)).relabel
        (Equiv.swap false true) commMulVertex.{u})).hom =
    fst _ _ ≫ lift (Pi.π (fun _ : Bool => finPointedNerve.{u}) true)
      (Pi.π (fun _ : Bool => finPointedNerve.{u}) false) ≫ Preoperad.finPointedSmash := by
  change (InfinityOperad.Aux.MulSimplex.ofSimplex (InfinityOperad.Aux.MulSimplex.toSimplex
    (InfinityOperad.Aux.MulSimplex.relabel (Equiv.swap false true)
      (InfinityOperad.Aux.MulSimplex.ofSimplex commMulVertex.{u})))).hom = _
  simp only [InfinityOperad.Aux.MulSimplex.ofSimplex_toSimplex]
  change ((Pi.reindex (Equiv.swap false true) fun _ : Bool => commOperad.{u}.toSSet).hom ▷ _) ≫
    fst _ _ ≫ commPair ≫ Preoperad.finPointedSmash = _
  have h1 := Pi.reindex_hom_π (Equiv.swap false true) (fun _ : Bool => commOperad.{u}.toSSet) true
  have h2 := Pi.reindex_hom_π (Equiv.swap false true) (fun _ : Bool => commOperad.{u}.toSSet) false
  rw [Equiv.swap_apply_right] at h1
  rw [Equiv.swap_apply_left] at h2
  refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Preoperad.finPointedSmash)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))))
  · refine Eq.trans ?_ (lift_fst _ _).symm
    simp only [commPair, Category.assoc, lift_fst]
    exact h1
  · refine Eq.trans ?_ (lift_snd _ _).symm
    simp only [commPair, Category.assoc, lift_snd]
    exact h2

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The multilinear maps from ∞-operads `X i` to an ∞-operad `Y` form a Kan fibration over
`N(S(I))` (HA Construction 2.2.5.12). -/
theorem fibration_multimorphismSpace_proj {I : Type} (X : I → InfinityOperad.{u})
    (Y : InfinityOperad.{u}) : Fibration (InfinityOperad.multimorphismSpace.proj X Y) :=
  ComplementaryLemmas.Fibrant.fibration_proj X Y

/-- The simplicial coloured operad `Op∞^Δ` is fibrant: its spaces of operations are Kan complexes
(HA Construction 2.2.5.12). -/
theorem isFibrant_simplicialColoredOperad :
    InfinityOperad.simplicialColoredOperad.{u}.IsFibrant :=
  ComplementaryLemmas.Fibrant.isFibrant_simplicialColoredOperad

end OpInfinity

/-- The identity of the commutative ∞-operad is a map of ∞-operads. -/
theorem isOperadMap_id_commOperad :
    IsOperadMap commOperad.{u}.proj commOperad.{u}.proj (𝟙 _) :=
  ⟨Category.id_comp _, fun _ he => he⟩

/-- The diagonal `N(Fin∗) → N(Fin∗) × N(Fin∗)`, over the first projection, is not a map of
∞-operads: it sends the inert edge `⟨1⟩ → ⟨0⟩` of `Comm^⊗` to an edge that is not coCartesian
(the horn with edges `(α, α)` and `(α, id⟨1⟩)` over `(α, id⟨0⟩)` has no filler, since
`id⟨1⟩` does not factor through `⟨0⟩`). -/
theorem not_isOperadMap_diagonal :
    ¬ IsOperadMap (𝟙 finPointedNerve.{u}) (fst finPointedNerve.{u} finPointedNerve.{u})
      (lift (𝟙 _) (𝟙 _)) := by
  rintro ⟨-, h⟩
  let α : FinPointed.of 1 ⟶ FinPointed.of 0 := FinPointed.ofPartial fun _ => none
  have hc := (h (finStarEdge α) ⟨fun j => j.elim0, isCocartesianEdge_id _⟩).2
  let a : Δ[1] ⟶ finPointedNerve.{u} := yonedaEquiv.symm (finStarEdge α)
  let b : Δ[1] ⟶ finPointedNerve.{u} := yonedaEquiv.symm (finStarEdge (𝟙 (FinPointed.of 1)))
  let t : Δ[2] ⟶ finPointedNerve.{u} :=
    yonedaEquiv.symm (ULift.up (ComposableArrows.mk₂ α (𝟙 (FinPointed.of 0))))
  have hab : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ a = SSet.stdSimplex.δ 1 ≫ b :=
    (SSet.yonedaEquiv_symm_naturality_left _ _).trans ((congrArg yonedaEquiv.symm (by
      apply ULift.ext
      exact ComposableArrows.ext₀ rfl)).trans (SSet.yonedaEquiv_symm_naturality_left _ _).symm)
  have hw : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ lift a a =
      SSet.stdSimplex.δ 1 ≫ lift a b := by
    rw [comp_lift, comp_lift, hab]
  have h₂ : SSet.stdSimplex.{u}.δ (2 : Fin 3) ≫ t = a :=
    (SSet.yonedaEquiv_symm_naturality_left _ _).trans (congrArg yonedaEquiv.symm (by
      apply ULift.ext
      exact ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have h₁ : SSet.stdSimplex.{u}.δ (1 : Fin 3) ≫ t = a :=
    (SSet.yonedaEquiv_symm_naturality_left _ _).trans (congrArg yonedaEquiv.symm (by
      apply ULift.ext
      exact ComposableArrows.ext₁ rfl rfl (Category.id_comp _).symm))
  have sq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (fst _ _) t := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, lift_fst]
      exact h₂.symm
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, lift_fst]
      exact h₁.symm⟩
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ _ (by
    rw [he, ← SSet.yonedaEquiv_comp, horn₂₀.isPushout.inl_desc]
    rfl) sq
  let x : ULift.{u} (ComposableArrows FinPointed 2) := SSet.yonedaEquiv (l ≫ snd _ _)
  have k₂ : SSet.stdSimplex.{u}.δ (2 : Fin 3) ≫ l ≫ snd _ _ = a :=
    (horn.ι_ι_assoc (0 : Fin 3) 2 (by decide) (l ≫ snd _ _)).symm.trans
      ((congrArg (horn₂₀.ι₀₁ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ snd _ _) hl))).trans
          ((horn₂₀.isPushout.inl_desc_assoc _ _ _ _).trans (lift_snd _ _)))
  have k₁ : SSet.stdSimplex.{u}.δ (1 : Fin 3) ≫ l ≫ snd _ _ = b :=
    (horn.ι_ι_assoc (0 : Fin 3) 1 (by decide) (l ≫ snd _ _)).symm.trans
      ((congrArg (horn₂₀.ι₀₂ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ snd _ _) hl))).trans
          ((horn₂₀.isPushout.inr_desc_assoc _ _ _ _).trans (lift_snd _ _)))
  have e₂ : finPointedNerve.{u}.map (SimplexCategory.δ (2 : Fin 3)).op x = finStarEdge α :=
    (SSet.yonedaEquiv_naturality _ _).trans ((congrArg SSet.yonedaEquiv k₂).trans
      (SSet.yonedaEquiv.apply_symm_apply _))
  have e₁ : finPointedNerve.{u}.map (SimplexCategory.δ (1 : Fin 3)).op x =
      finStarEdge (𝟙 (FinPointed.of 1)) :=
    (SSet.yonedaEquiv_naturality _ _).trans ((congrArg SSet.yonedaEquiv k₁).trans
      (SSet.yonedaEquiv.apply_symm_apply _))
  have kE : ∀ y : finPointedNerve.{u} _⦋1⦌, y = finStarEdge α → IsEmpty (Fin (y.down.obj 1)) := by
    rintro y rfl
    exact inferInstanceAs (IsEmpty (Fin 0))
  have kS : ∀ y : finPointedNerve.{u} _⦋1⦌, y = finStarEdge (𝟙 (FinPointed.of 1)) →
      ∃ k : Fin (y.down.obj 0), (ap y.down.hom (some k)).isSome := by
    rintro y rfl
    exact ⟨(0 : Fin 1), rfl⟩
  have hE : IsEmpty (Fin (x.down.obj 1)) := kE _ e₂
  obtain ⟨k, hk⟩ := kS _ e₁
  change (ap (x.down.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) (some k)).isSome at hk
  have hcomp : x.down.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) =
      x.down.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
        x.down.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) :=
    x.down.map_comp _ _
  rw [hcomp, ap_comp] at hk
  rcases hf : ap (x.down.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))) (some k) with _ | j
  · rw [hf, ap_none] at hk
    exact Bool.false_ne_true hk
  · exact hE.false j

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The functor named by `vertexOfHom F` is `F`. -/
theorem toHom_vertexOfHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom,
    ← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- The vertex of `Fun_{N(Fin∗)}(N(Fin∗) × N(Fin∗), N(Fin∗))` named by `N(∧)` lies in
`BiFunc(Comm, Comm; Comm)`. -/
theorem vertexOfHom_finPointedSmash_mem_bifunctors :
    vertexOfHom (A := commOperad.{u}.toSSet ⊗ commOperad.{u}.toSSet) (C := commOperad.{u}.toSSet)
        (f := (commOperad.{u}.proj ⊗ₘ commOperad.{u}.proj) ≫ Preoperad.finPointedSmash)
        (q := commOperad.{u}.proj) (F := Preoperad.finPointedSmash) (by simp [commOperad]) ∈
      (InfinityOperad.bifunctors commOperad.{u} commOperad.{u} commOperad.{u}).obj (op ⦋0⦌) :=
  mem_largestWith fun g e he => by
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    erw [toHom_vertexOfHom]
    exact isBifunctor_finPointedSmash.2 e.1 e.2 he.1 he.2

/-- `IsOperadMap` agrees with the catalogued notion of a map of ∞-operads
(qt-def-algebras-over-an-operad): `f` over `N(Fin∗)` is a map of ∞-operads iff the vertex of
`Fun_{N(Fin∗)}(A, B)` it names lies in `Alg_A(B) = operadAlgebras p q`. -/
theorem isOperadMap_iff_mem_operadAlgebras {A B : SSet.{u}} (p : A ⟶ finPointedNerve.{u})
    (q : B ⟶ finPointedNerve.{u}) (f : A ⟶ B) (hf : f ≫ q = p) :
    IsOperadMap p q f ↔ vertexOfHom f hf ∈ (operadAlgebras p q).obj (op ⦋0⦌) := by
  constructor
  · rintro ⟨-, h⟩
    refine mem_largestWith fun g e he => ?_
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    erw [toHom_vertexOfHom]
    exact h e he
  · intro h
    refine ⟨hf, fun e he => ?_⟩
    have h' := InfinityOperad.Aux.of_mem_largestWith h e he
    erw [toHom_vertexOfHom] at h'
    exact h'

end TensorProductSanity
