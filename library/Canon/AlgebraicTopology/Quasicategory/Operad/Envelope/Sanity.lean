import Canon.AlgebraicTopology.Quasicategory.Operad.Envelope
import Canon.Lemmas.ComplementaryLemmas.LegRestriction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace EnvelopeSanity

/-- `ofPartial f` extends `f` by `∗ ↦ ∗`. -/
theorem toFun_ofPartial {m n : ℕ} (f : Fin m → Option (Fin n)) (x : Option (Fin m)) :
    (FinPointed.ofPartial f).hom.toFun x = x.bind f := rfl

/-- The `n`-simplices of `largestWith X n R` satisfy `R`. -/
theorem of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {s : X _⦋n⦌}
    (h : s ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R s := by
  rw [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at h
  obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h
  exact hA s hs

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

/-- The vertex of `Fun(Δ¹, O)` named by an edge of `O`. -/
def arrowVertex {O : SSet.{u}} (e : O _⦋1⦌) : ((ihom Δ[1]).obj O) _⦋0⦌ :=
  yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e))

/-- `edgeOfArrowVertex` recovers the edge named by `arrowVertex`. -/
theorem edgeOfArrowVertex_arrowVertex {O : SSet.{u}} (e : O _⦋1⦌) :
    edgeOfArrowVertex (arrowVertex e) = e := by
  simp [edgeOfArrowVertex, arrowVertex, uncurry_curry]

/-- Evaluation at a vertex is natural. -/
theorem evalAt_natural {K X Y : SSet.{u}} (g : X ⟶ Y) (k : K _⦋0⦌) :
    (ihom K).map g ≫ evalAt Y k = evalAt X k ≫ g := by
  rw [evalAt, evalAt, Category.assoc, ← ihom.ev_naturality]
  simp only [comp_lift_assoc, lift_whiskerLeft_assoc, comp_const, Category.comp_id,
    Category.id_comp]

/-- `(⟨2⟩, {∗, 1}, {∗, 2})`, the object `a₋ ⊕ a₊` of `J` (the source of the binary operation
of `Q`, `nonempty_hom_pairCover_aBoth`).
See more: Lurie, Higher Algebra, Notation 5.3.3.8. -/
def pairCover : FinPointed.BinaryCover :=
  ⟨2, {x | x ≠ some 1}, {x | x ≠ some 0}, by simp, by simp, Set.eq_univ_of_forall fun x => by
    rcases eq_or_ne x (some 1) with rfl | h
    exacts [Or.inr (by simp), Or.inl h]⟩

/-- Every object of `J` over `⟨1⟩` is one of the three colours `a₋, a±, a₊`.
Catalogue: qt-con-the-category-j-and-the-operad-q. -/
theorem exists_colour_of_n_eq_one (x : FinPointed.BinaryCover) (hx : x.n = 1) :
    ∃ k, x = FinPointed.BinaryCover.colour k := by
  obtain ⟨n, S, T, hS, hT, hU⟩ := x
  change n = 1 at hx
  subst hx
  have key : ∀ A : Set (Option (Fin 1)), none ∈ A → A = Set.univ ∨ A = {none} := by
    intro A hA
    by_cases h : some 0 ∈ A
    · refine Or.inl (Set.eq_univ_of_forall fun a => ?_)
      rcases a with _ | a
      exacts [hA, Subsingleton.elim a 0 ▸ h]
    · refine Or.inr (Set.ext fun a => ?_)
      rcases a with _ | a
      · simpa using hA
      · rw [Subsingleton.elim a 0]; simpa using h
  have h0 : some 0 ∈ S ∪ T := by rw [hU]; trivial
  rcases key S hS with rfl | rfl <;> rcases key T hT with rfl | rfl
  exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, absurd h0 (by simp)]

/-- There is no morphism `a₋ → a±` in `J`: `{∗} → ⟨1⟩` does not restrict to an inert map.
Catalogue: qt-con-the-category-j-and-the-operad-q. -/
theorem isEmpty_hom_aMinus_aBoth :
    IsEmpty (FinPointed.BinaryCover.colour 0 ⟶ FinPointed.BinaryCover.colour 1) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨i, ⟨hi, hij⟩, -⟩ := f.2.2.2 (0 : Fin 1) trivial
  have hi' : i = none := hi
  subst hi'
  exact Option.some_ne_none _ (hij.symm.trans f.1.hom.map_point)

/-- The fold map `⟨2⟩ → ⟨1⟩` restricts to an inert map `{x ≠ b} → ⟨1⟩`. -/
theorem restrictsInert_fold {a b : Fin 2} (hab : a ≠ b) :
    FinPointed.RestrictsInert (FinPointed.ofPartial fun _ : Fin 2 => some (0 : Fin 1))
      {x | x ≠ some b} Set.univ := by
  refine ⟨fun _ _ => trivial, fun j _ => ⟨some a, ⟨by simpa using hab, by
    simp [toFun_ofPartial, Subsingleton.elim j 0]⟩, ?_⟩⟩
  rintro (_ | i) ⟨hi, hij⟩
  · simp [toFun_ofPartial] at hij
  · simp only [Set.mem_ofPred_eq, ne_eq, Option.some.injEq] at hi
    fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all

/-- The binary operation of `Q`: the fold map is a morphism `a₋ ⊕ a₊ → a±` of `J`.
Catalogue: qt-con-the-category-j-and-the-operad-q. -/
theorem nonempty_hom_pairCover_aBoth : Nonempty (pairCover ⟶ FinPointed.BinaryCover.colour 1) :=
  ⟨⟨FinPointed.ofPartial fun _ => some (0 : Fin 1),
    restrictsInert_fold (a := 0) (b := 1) (by decide),
    restrictsInert_fold (a := 1) (b := 0) (by decide)⟩⟩

variable {C O : SSet.{u}}

/-- The cone point `X` of `(X_S → X ← X_T) ∈ Q(O)-bar` lies over `⟨n⟩` of its image in `Q^⊗`.
Catalogue: qt-con-the-correspondence-q-o-bar-built-from-the-horn. -/
theorem correspondenceOperad.cone_over (κ : CospanPresentation.{u}) (p : O ⟶ finPointedNerve.{u}) :
    (pullback.fst _ _ : correspondenceOperad κ p ⟶ _) ≫ evalAt O hornConePoint ≫ p =
      pullback.snd _ _ ≫ binaryCoverOperad.proj := by
  rw [← κ.eval_cone, ← evalAt_natural, pullback.condition_assoc]

/-- At `a₋ = (⟨1⟩, ⟨1⟩, {∗})` the leg `T → ⟨1⟩` of `κ` is the unit map `⟨0⟩ → ⟨1⟩`.
Catalogue: qt-con-the-correspondence-q-o-bar-built-from-the-horn. -/
theorem CospanPresentation.leg_aMinus (κ : CospanPresentation.{u}) :
    ∃ ι : FinPointed.of 0 ⟶ FinPointed.of 1, (homOfVertex (κ.toFun.app _
      (ULift.up (ComposableArrows.mk₀ (FinPointed.BinaryCover.colour 0))))).app _ (hornLeg 1) =
        finStarEdge ι := by
  obtain ⟨m, ι, he, hinj, hr⟩ := κ.leg (FinPointed.BinaryCover.colour 0) 1
  cases m with
  | zero => exact ⟨ι, he⟩
  | succ m =>
    have hm : ι.hom.toFun (some 0) ∈ Set.range ι.hom.toFun := ⟨_, rfl⟩
    rw [hr, if_neg (by decide)] at hm
    have h0 : ι.hom.toFun (some 0) = none := hm
    exact (Option.some_ne_none _ (hinj (h0.trans ι.hom.map_point.symm))).elim

/-- A vertex of `Q(O)^⊗ = O^⊗ ×_{N(Fin∗)} Q^⊗` over a colour `a₋, a±, a₊` of `Q` has its `O^⊗`
component over `⟨1⟩`.
Catalogue: qt-con-the-correspondence-q-o-bar-built-from-the-horn. -/
theorem binaryCoverPullback.fst_colour (p : O ⟶ finPointedNerve.{u})
    (v : (binaryCoverPullback p) _⦋0⦌) (k : Fin 3)
    (hv : (pullback.snd p binaryCoverOperad.proj).app _ v =
      ULift.up (ComposableArrows.mk₀ (FinPointed.BinaryCover.colour k))) :
    p.app _ ((pullback.fst p binaryCoverOperad.proj).app _ v) = finStarVertex 1 := by
  rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply, hv]
  fin_cases k <;> rfl

/-- Degenerate case `O^⊗ = N(Fin∗)`: the projection `Q(N(Fin∗))^⊗ → Q^⊗` is an isomorphism.
Catalogue: ht-con-the-operad-q-o. -/
theorem binaryCoverPullback.isIso_snd_id :
    IsIso (pullback.snd (𝟙 finPointedNerve.{u}) binaryCoverOperad.proj.{u} :
      binaryCoverPullback (𝟙 finPointedNerve.{u}) ⟶ binaryCoverOperad.{u}) :=
  inferInstance

/-- The forgetful functor `Q(O)-bar → Q(O)^⊗` is the cone point `X` on `O^⊗` and the identity on
`Q^⊗`.
Catalogue: qt-con-the-correspondence-q-o-bar-built-from-the-horn. -/
theorem correspondenceOperad.forget_fst_snd (κ : CospanPresentation.{u})
    (p : O ⟶ finPointedNerve.{u}) :
    correspondenceOperad.forget κ p ≫ pullback.fst _ _ = correspondenceOperad.conePoint κ p ∧
      correspondenceOperad.forget κ p ≫ pullback.snd _ _ = pullback.snd _ _ :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- The arrow of every object of `Env_O(C)^⊗` is active.
Catalogue: qt-con-monoidal-envelope-of-an-operad-2. -/
theorem operadicEnvelope.isActiveOver_arrow (f : C ⟶ O) (p : O ⟶ finPointedNerve.{u})
    (v : (operadicEnvelope f p) _⦋0⦌) :
    IsActiveOver p (edgeOfArrowVertex ((operadicEnvelope.arrow f p).app _ v)) :=
  of_mem_largestWith (R := fun w : ((ihom Δ[1]).obj O) _⦋0⦌ => IsActiveOver p (edgeOfArrowVertex w))
    ((pullback.snd _ _ : operadicEnvelope f p ⟶ _).app _ v).2

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` is not active. -/
theorem not_active_proj : ¬ FinPointed.IsActive (FinPointed.proj 2 0) := fun h =>
  Option.some_ne_none (1 : Fin 2) (h (some 1) (by simp [FinPointed.proj, toFun_ofPartial]))

/-- For the commutative ∞-operad `N(Fin∗)`, the inert `ρ¹ : ⟨2⟩ → ⟨1⟩` is the arrow of no object
of `Env(N(Fin∗))^⊗`.
Catalogue: qt-con-monoidal-envelope-of-an-operad-2. -/
theorem operadicEnvelope.arrow_ne_rho (v : (selfEnvelope (𝟙 finPointedNerve.{u})) _⦋0⦌) :
    (operadicEnvelope.arrow (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u})).app _ v ≠
      arrowVertex (finStarEdge (FinPointed.proj 2 0)) := by
  intro h
  have := operadicEnvelope.isActiveOver_arrow _ _ v
  rw [h, edgeOfArrowVertex_arrowVertex] at this
  exact not_active_proj this

/-- A constant map takes the value `y` at every vertex. -/
theorem const_app_vertex {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _)]; simp
  exact key _

/-- Evaluating a vertex `F` of `Fun(K, D)` at `k` is applying `homOfVertex F` to `k`. -/
theorem evalAt_app_vertex {K D : SSet.{u}} (F : ((ihom K).obj D) _⦋0⦌) (k : K _⦋0⦌) :
    (evalAt D k).app (op ⦋0⦌) F = (homOfVertex F).app (op ⦋0⦌) k := by
  have h : homOfVertex F = lift (𝟙 K) (const F) ≫ (ihom.ev K).app D := by
    rw [homOfVertex, uncurry_eq, lift_whiskerLeft_assoc]
    congr 2
  rw [h]
  change ((ihom.ev K).app D).app _ ((const k).app _ F, F) =
    ((ihom.ev K).app D).app _ (k, (const F).app _ k)
  rw [const_app_vertex, const_app_vertex]

/-- Evaluating a vertex of `Fun(Δ¹, O)` at `1` is the target of its edge. -/
theorem evalAt_one_eq_target (w : ((ihom Δ[1]).obj O) _⦋0⦌) :
    (evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm 1)).app _ w =
      O.δ 0 (edgeOfArrowVertex w) := by
  have h1 : Δ[1].δ 0 (yonedaEquiv (𝟙 Δ[1])) = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
    apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  have h2 : edgeOfArrowVertex w = (homOfVertex w).app _ (yonedaEquiv (𝟙 Δ[1])) := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]; rfl
  rw [evalAt_app_vertex, h2, SimplicialObject.δ, ← NatTrans.naturality_apply, ← h1]
  rfl

/-- The `O`-monoidal structure map of `Env_O(C)^⊗` is the target of the active arrow (not its
source).
Catalogue: qt-con-monoidal-envelope-of-an-operad-2. -/
theorem operadicEnvelope.proj_eq_target (f : C ⟶ O) (p : O ⟶ finPointedNerve.{u})
    (v : (operadicEnvelope f p) _⦋0⦌) :
    (operadicEnvelope.proj f p).app _ v =
      O.δ 0 (edgeOfArrowVertex ((operadicEnvelope.arrow f p).app _ v)) :=
  evalAt_one_eq_target _

/-- Degenerate case: if `C^⊗` has no objects, neither has `Env_O(C)^⊗`.
Catalogue: qt-con-monoidal-envelope-of-an-operad-2. -/
theorem operadicEnvelope.isEmpty (f : C ⟶ O) (p : O ⟶ finPointedNerve.{u})
    [IsEmpty (C _⦋0⦌)] : IsEmpty ((operadicEnvelope f p) _⦋0⦌) :=
  ⟨fun v => isEmptyElim ((pullback.fst _ _ : operadicEnvelope f p ⟶ C).app _ v)⟩

/-- `Env_O(C)^⊗ → Env_O(C')^⊗` commutes with the `O`-monoidal structure maps.
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem operadicEnvelope.map_proj {C' : SSet.{u}} {f : C ⟶ O} {f' : C' ⟶ O} (g : C ⟶ C')
    (h : g ≫ f' = f) (p : O ⟶ finPointedNerve.{u}) :
    operadicEnvelope.map g h p ≫ operadicEnvelope.proj f' p = operadicEnvelope.proj f p := by
  simp only [operadicEnvelope.map, operadicEnvelope.proj, operadicEnvelope.arrow, pullback.map,
    pullback.lift_snd_assoc, Category.comp_id, Category.assoc]

/-- `Env_O(Triv(O))^⊗ → Env_O(O)^⊗` is a monomorphism: `Env_O(Triv(O))^⊗` is a subcategory.
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem mono_trivialEnvelope_selfEnvelope (p : O ⟶ finPointedNerve.{u}) :
    Mono (operadicEnvelope.map (trivialSuboperad p).ι (Category.comp_id _) p :
      trivialEnvelope p ⟶ selfEnvelope p) := by
  refine ⟨fun a b hab => pullback.hom_ext ?_ ?_⟩
  · have h := hab =≫ pullback.fst _ _
    simp only [operadicEnvelope.map, pullback.map, Category.assoc, pullback.lift_fst] at h
    rw [← cancel_mono (trivialSuboperad p).ι, Category.assoc, Category.assoc, h]
  · have h := hab =≫ pullback.snd _ _
    simp only [operadicEnvelope.map, pullback.map, Category.assoc, pullback.lift_snd,
      Category.comp_id] at h
    exact h

/-- The diagonal `O^⊗ → Env_O(O)^⊗`, `X ↦ (X, id_X)`, is a section of the `O`-monoidal structure.
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem selfEnvelope.diagonal_proj (p : O ⟶ finPointedNerve.{u}) :
    selfEnvelope.diagonal p ≫ operadicEnvelope.proj (𝟙 O) p = 𝟙 O := by
  have h : selfEnvelope.diagonal p ≫ operadicEnvelope.arrow (𝟙 O) p = curry (snd Δ[1] O) := by
    rw [selfEnvelope.diagonal, operadicEnvelope.arrow, pullback.lift_snd_assoc]
    exact Subcomplex.lift_ι _ _
  rw [operadicEnvelope.proj, reassoc_of% h, evalAt, ← Category.assoc, comp_lift, comp_const,
    Category.comp_id]
  have h' : lift (const (stdSimplex.obj₀Equiv.symm 1)) (curry (snd Δ[1] O)) =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 O) ≫ Δ[1] ◁ curry (snd Δ[1] O) := by
    simp only [lift_whiskerLeft, Category.id_comp]
  rw [h', Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]

/-- `max(t, 0) = t`: `maxOne` restricted to `Δ¹ × {0}` is the identity.
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem stdSimplex.maxOne_zero {X : SSet.{u}} (f : X ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 0)) ≫ stdSimplex.maxOne = f := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec
  apply SSet.stdSimplex.ext
  intro j
  exact max_eq_left (Fin.zero_le _)

/-- `max(t, 1) = 1`: `maxOne` restricted to `Δ¹ × {1}` is constant at `1`.
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem stdSimplex.maxOne_one {X : SSet.{u}} (f : X ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 1)) ≫ stdSimplex.maxOne =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec
  apply SSet.stdSimplex.ext
  intro j
  exact max_eq_right (Fin.le_last _)

/-- A map into `Env_O(O)^⊗` is determined by its arrow component. -/
theorem selfEnvelope.hom_ext {X : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {g₁ g₂ : X ⟶ selfEnvelope p}
    (h : g₁ ≫ operadicEnvelope.arrow (𝟙 O) p = g₂ ≫ operadicEnvelope.arrow (𝟙 O) p) :
    g₁ = g₂ := by
  have hsnd : g₁ ≫ pullback.snd _ _ = g₂ ≫ pullback.snd _ _ := by
    rw [← cancel_mono (activeArrowCategory p).ι]
    simpa only [operadicEnvelope.arrow, Category.assoc] using h
  refine pullback.hom_ext ?_ hsnd
  rw [← Category.comp_id (g₁ ≫ pullback.fst _ _), ← Category.comp_id (g₂ ≫ pullback.fst _ _),
    Category.assoc, Category.assoc, pullback.condition, reassoc_of% hsnd]

/-- The reindexing `(t, (q, a)) ↦ (max(t, a), q)` of `LegTransformation` at `a = c`. -/
theorem whiskerLeft_lift_const_maxOne {X : SSet.{u}} (c : Δ[1] _⦋0⦌) :
    Δ[1] ◁ lift (𝟙 X) (const c) ≫ lift (lift (fst Δ[1] (X ⊗ Δ[1])) (snd _ _ ≫ snd X Δ[1]) ≫
      stdSimplex.maxOne) (snd _ _ ≫ fst X Δ[1]) =
    lift (lift (fst Δ[1] X) (const c) ≫ stdSimplex.maxOne) (snd Δ[1] X) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [comp_lift_assoc, Category.assoc, lift_fst, whiskerLeft_fst, whiskerLeft_snd_assoc,
      lift_snd, comp_const]
  · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_fst, Category.comp_id]

/-- The transformation `ι_i → δ` starts (`a = 0`) at `ι_i`, included in `Env_O(O)^⊗`.
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem LegTransformation.htpy_zero {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    {i : Fin 2} {ι : LegRestriction κ p i} (T : LegTransformation ι) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ T.htpy =
      ι.toHom ≫ operadicEnvelope.map (trivialSuboperad p).ι (Category.comp_id _) p := by
  apply selfEnvelope.hom_ext
  have hm : operadicEnvelope.map (trivialSuboperad p).ι (Category.comp_id _) p ≫
      operadicEnvelope.arrow (𝟙 O) p = operadicEnvelope.arrow (trivialSuboperad p).ι p := by
    simp only [operadicEnvelope.map, operadicEnvelope.arrow, pullback.map, pullback.lift_snd_assoc,
      Category.comp_id]
  rw [Category.assoc, Category.assoc, hm, ι.restrict, T.arrow_eq]
  refine (curry_natural_left _ _).symm.trans ?_
  conv_rhs => rw [← curry_uncurry (pullback.fst _ _ ≫ _)]
  congr 1
  erw [reassoc_of% (whiskerLeft_lift_const_maxOne (X := correspondenceOperad κ p)
    (stdSimplex.obj₀Equiv.symm 0))]
  rw [stdSimplex.maxOne_zero, lift_fst_snd]
  exact Category.id_comp _

/-- The transformation `ι_i → δ` ends (`a = 1`) at `δ`.
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem LegTransformation.htpy_one {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    {i : Fin 2} {ι : LegRestriction κ p i} (T : LegTransformation ι) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ T.htpy =
      correspondenceOperad.diagonal κ p := by
  apply selfEnvelope.hom_ext
  have hd : selfEnvelope.diagonal p ≫ operadicEnvelope.arrow (𝟙 O) p = curry (snd Δ[1] O) := by
    rw [selfEnvelope.diagonal, operadicEnvelope.arrow, pullback.lift_snd_assoc]
    exact Subcomplex.lift_ι _ _
  rw [Category.assoc, T.arrow_eq, correspondenceOperad.diagonal, Category.assoc, hd]
  refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_natural_left _ _))
  erw [reassoc_of% (whiskerLeft_lift_const_maxOne (X := correspondenceOperad κ p)
    (stdSimplex.obj₀Equiv.symm 1))]
  rw [stdSimplex.maxOne_one, whiskerLeft_snd, uncurry_eq]
  erw [lift_whiskerLeft_assoc]

/-- `ι_i` is determined by its law: any two agree.
Catalogue: qt-con-maps-of-operads-q-o-bar-envo-triv-o. -/
theorem LegRestriction.toHom_eq {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    {i : Fin 2} (ι ι' : LegRestriction κ p i) : ι.toHom = ι'.toHom := by
  have hsnd : ι.toHom ≫ pullback.snd _ _ = ι'.toHom ≫ pullback.snd _ _ := by
    rw [← cancel_mono (activeArrowCategory p).ι]
    simpa [operadicEnvelope.arrow] using ι.restrict.trans ι'.restrict.symm
  refine pullback.hom_ext ?_ hsnd
  rw [← cancel_mono (trivialSuboperad p).ι]
  simp only [Category.assoc, pullback.condition, reassoc_of% hsnd]

/-- For an ∞-operad whose underlying ∞-category is a Kan complex, so in particular for one whose
underlying ∞-category is a contractible Kan complex, `ι_i` exists and is the only map with its law.
See more: Lurie, Higher Algebra, Notation 5.3.3.17. -/
theorem LegRestriction.exists_unique (κ : CospanPresentation.{u}) {p : O ⟶ finPointedNerve.{u}}
    (hp : SSet.IsInfinityOperad p) [KanComplex (underlyingCategory p)] (i : Fin 2) :
    Nonempty (Unique (LegRestriction κ p i)) := by
  obtain ⟨ι⟩ := ComplementaryLemmas.InertArrows.nonempty_legRestriction κ hp i
  refine ⟨⟨⟨ι⟩, fun ι' => ?_⟩⟩
  have h := LegRestriction.toHom_eq ι' ι
  cases ι
  cases ι'
  cases h
  rfl

/-- `ι_i` sends `(X_S → X ← X_T)` to an object over the source of the leg `i` (`X_S`, `X_T`).
Catalogue: qt-con-maps-of-operads-q-o-bar-envo-triv-o. -/
theorem LegRestriction.fst_trivialSuboperad {κ : CospanPresentation.{u}}
    {p : O ⟶ finPointedNerve.{u}} {i : Fin 2} (ι : LegRestriction κ p i) :
    ι.toHom ≫ pullback.fst _ _ ≫ (trivialSuboperad p).ι =
      (pullback.fst _ _ : correspondenceOperad κ p ⟶ _) ≫
        (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O ≫
          evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm 0) := by
  have h := ι.restrict =≫ evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm 0)
  rw [pullback.condition]
  exact h

/-- Objects of `(O^⊗)^act_{/Z}` are arrows with target `Z` (an over-, not an under-, slice).
Catalogue: qt-con-the-functors-and-the-fiber-products-k-l-attached-to-a-point. -/
theorem activeSlice.target (p : O ⟶ finPointedNerve.{u})
    (Z : (activeSubcategory p : SSet.{u}) _⦋0⦌) :
    (pullback.fst _ _ : activeSlice p Z ⟶ _) ≫
        evalAt (K := Δ[1]) _ (stdSimplex.obj₀Equiv.symm 1) = pullback.snd _ _ ≫ const Z :=
  pullback.condition

/-- Evaluating the identity arrow `X ↦ id_X` at a vertex of `Δ¹` gives back `X`. -/
theorem curry_snd_evalAt {X : SSet.{u}} (k : Δ[1] _⦋0⦌) :
    curry (snd Δ[1] X) ≫ evalAt X k = 𝟙 X := by
  rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  have h : lift (const k) (curry (snd Δ[1] X)) =
      lift (const k) (𝟙 X) ≫ Δ[1] ◁ curry (snd Δ[1] X) := by
    simp only [lift_whiskerLeft, Category.id_comp]
  rw [h, Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]

/-- Degenerate case: the identity arrow `(Z, id_Z)` is an object of `(O^⊗)^act_{/Z}`, with source
`Z`.
Catalogue: qt-con-the-functors-and-the-fiber-products-k-l-attached-to-a-point. -/
theorem activeSlice.exists_id (p : O ⟶ finPointedNerve.{u})
    (Z : (activeSubcategory p : SSet.{u}) _⦋0⦌) :
    ∃ v : (activeSlice p Z) _⦋0⦌,
      (pullback.fst _ _ : activeSlice p Z ⟶ _).app _ v =
        (curry (snd Δ[1] (activeSubcategory p : SSet.{u}))).app _ Z ∧
      (activeSlice.source p Z).app _ v = (activeSubcategory p).ι.app _ Z := by
  obtain ⟨x⟩ : Nonempty ((Δ[0] : SSet.{u}) _⦋0⦌) := ⟨stdSimplex.obj₀Equiv.symm 0⟩
  let f : Δ[0] ⟶ activeSlice p Z := pullback.lift (const Z ≫ curry (snd Δ[1] _)) (𝟙 _) (by
    rw [Category.assoc, curry_snd_evalAt, Category.comp_id, Category.id_comp])
  have hf : f ≫ pullback.fst _ _ = const Z ≫ curry (snd Δ[1] _) := pullback.lift_fst _ _ _
  have he : (const (X := Δ[0]) Z ≫ curry (snd Δ[1] (activeSubcategory p : SSet.{u}))) ≫
      evalAt (K := Δ[1]) _ (stdSimplex.obj₀Equiv.symm 0) ≫ (activeSubcategory p).ι =
      const (X := Δ[0]) Z ≫ (activeSubcategory p).ι := by
    rw [Category.assoc, reassoc_of% curry_snd_evalAt]
  have hs : f ≫ activeSlice.source p Z = const Z ≫ (activeSubcategory p).ι :=
    (Category.assoc _ _ _).symm.trans ((hf =≫ _).trans he)
  refine ⟨f.app _ x, ?_, ?_⟩
  · exact (congrArg (fun φ => φ.app (op ⦋0⦌) x) hf).trans
      (congrArg ((curry (snd Δ[1] _)).app (op ⦋0⦌)) (const_app_vertex Z x))
  · exact (congrArg (fun φ => φ.app (op ⦋0⦌) x) hs).trans (const_app_vertex _ _)

/-- `ρ_i` sends `(X_S → X ← X_T, X → Z)` to an object over the source of the leg `i`.
Catalogue: qt-con-the-functors-and-the-fiber-products-k-l-attached-to-a-point. -/
theorem SliceLegRestriction.fst_trivialSuboperad {κ : CospanPresentation.{u}}
    {p : O ⟶ finPointedNerve.{u}} {i : Fin 2} {ι : LegRestriction κ p i}
    {Z : (activeSubcategory p : SSet.{u}) _⦋0⦌} (ρ : SliceLegRestriction ι Z) :
    ρ.toHom ≫ pullback.fst _ _ ≫ (trivialSuboperad p).ι =
      (pullback.fst _ _ : sliceCorrespondence κ p Z ⟶ _) ≫
        (pullback.fst _ _ : correspondenceOperad κ p ⟶ _) ≫
          (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O ≫
            evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm 0) := by
  exact (ρ.fst_eq =≫ (trivialSuboperad p).ι).trans
    (congrArg (fun φ : correspondenceOperad κ p ⟶ O =>
      (pullback.fst _ _ : sliceCorrespondence κ p Z ⟶ _) ≫ φ)
      (LegRestriction.fst_trivialSuboperad ι))

/-- The slice component of `ρ_i` at `(X_S → X ← X_T, X → Z)` is an arrow `X_S → Z`: its source is
the source of the leg `i` and its target is `Z`.
Catalogue: qt-con-the-functors-and-the-fiber-products-k-l-attached-to-a-point. -/
theorem SliceLegRestriction.slice_source_target {κ : CospanPresentation.{u}}
    {p : O ⟶ finPointedNerve.{u}} {i : Fin 2} {ι : LegRestriction κ p i}
    {Z : (activeSubcategory p : SSet.{u}) _⦋0⦌} (ρ : SliceLegRestriction ι Z) :
    ρ.toHom ≫ pullback.snd _ _ ≫ activeSlice.source p Z =
      (pullback.fst _ _ : sliceCorrespondence κ p Z ⟶ _) ≫
        (pullback.fst _ _ : correspondenceOperad κ p ⟶ _) ≫
          (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O ≫
            evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm 0) ∧
    ρ.toHom ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫
        evalAt (K := Δ[1]) _ (stdSimplex.obj₀Equiv.symm 1) =
      ρ.toHom ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ const Z := by
  refine ⟨?_, congrArg (fun φ => ρ.toHom ≫ pullback.snd _ _ ≫ φ) (activeSlice.target p Z)⟩
  exact (congrArg (fun φ => ρ.toHom ≫ φ)
    (pullback.condition (f := (trivialSuboperad p).ι) (g := activeSlice.source p Z))).symm.trans
      (SliceLegRestriction.fst_trivialSuboperad ρ)

/-- `ψ_i` is precomposition with `ι_i` on underlying functors.
Catalogue: qt-con-forgetful-functors-c-alg-q-o-o-c-extending-an-object-by-the. -/
theorem LegRestriction.overHom_toHom {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    {i : Fin 2} (ι : LegRestriction κ p i) (q : C ⟶ O)
    (v : (relativeFunctorSpace (operadicEnvelope.proj (trivialSuboperad p).ι p) q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((ι.overHom q).app _ v) =
      ι.toHom ≫ relativeFunctorSpace.toHom v := by
  have h1 : ι.overHom q ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (pre ι.toHom).app C :=
    pullback.lift_fst _ _ _
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, ← NatTrans.comp_app_apply, h1,
    NatTrans.comp_app_apply, homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp,
    uncurry_pre_app, lift_whiskerRight_assoc, comp_lift_assoc, Category.comp_id,
    Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext (ι.toHom ≫ _)
      (stdSimplex.isTerminalObj₀.from _)]

/-- Restriction along `𝟙` is the identity of `Fun_S(A, C)`.
Catalogue: qt-con-forgetful-functors-c-alg-q-o-o-c-extending-an-object-by-the. -/
theorem relativeFunctorSpace.precomp_id {A S : SSet.{u}} {f : A ⟶ S} (q : C ⟶ S) :
    relativeFunctorSpace.precomp (𝟙 A) (Category.id_comp f) q = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [relativeFunctorSpace.precomp, pre_id]
  · simp [relativeFunctorSpace.precomp]

/-- `homOfVertex` of a restriction `(pre g) F` is `g` followed by `homOfVertex F`. -/
theorem homOfVertex_pre {A B D : SSet.{u}} (g : B ⟶ A) (F : ((ihom A).obj D) _⦋0⦌) :
    homOfVertex (((pre g).app D).app _ F) = g ≫ homOfVertex F := by
  rw [homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp, uncurry_pre_app,
    lift_whiskerRight_assoc, comp_lift_assoc, Category.comp_id, Category.id_comp,
    stdSimplex.isTerminalObj₀.hom_ext (g ≫ _) (stdSimplex.isTerminalObj₀.from _)]

/-- Vertex `0` of the leg `i` of `Λ²₂` is its source. -/
theorem yonedaEquiv_symm_hornLeg_zero (i : Fin 2) :
    (SSet.yonedaEquiv.symm (hornLeg i)).app _ (stdSimplex.obj₀Equiv.symm 0) =
      (Λ[2, 2] : SSet.{u}).δ 1 (hornLeg i) := by
  fin_cases i <;> apply Subtype.ext <;> apply SSet.stdSimplex.ext <;> intro j <;>
    fin_cases j <;> rfl

/-- The source of `ι_i(x)` lies over the source of the leg `i` of `κ` at the image of `x`
in `Q^⊗`. -/
theorem LegRestriction.source_over {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    {i : Fin 2} (ι : LegRestriction κ p i) (x : (correspondenceOperad κ p) _⦋0⦌) :
    p.app _ ((pullback.fst _ _ ≫ (trivialSuboperad p).ι).app _ (ι.toHom.app _ x)) =
      finPointedNerve.δ 1 ((homOfVertex (κ.toFun.app _
        ((pullback.snd _ _ : correspondenceOperad κ p ⟶ _).app _ x))).app _ (hornLeg i)) := by
  have h1 : ι.toHom ≫ pullback.fst _ _ ≫ (trivialSuboperad p).ι = pullback.fst _ _ ≫
      (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O ≫
        evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm 0) :=
    LegRestriction.fst_trivialSuboperad ι
  have hm : ∀ k : (Δ[1] : SSet.{u}) _⦋0⦌,
      (pullback.fst _ _ ≫ (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O ≫ evalAt O k) ≫ p =
        (pullback.snd _ _ : correspondenceOperad κ p ⟶ _) ≫ κ.toFun ≫
          (pre (SSet.yonedaEquiv.symm (hornLeg i))).app _ ≫ evalAt _ k := by
    intro k
    rw [Category.assoc, Category.assoc, ← evalAt_natural, ← (pre _).naturality_assoc,
      pullback.condition_assoc]
  change ((ι.toHom ≫ pullback.fst _ _ ≫ (trivialSuboperad p).ι) ≫ p).app _ x = _
  rw [h1]
  refine (congrArg (fun φ => φ.app _ x) (hm (stdSimplex.obj₀Equiv.symm 0))).trans ?_
  change (evalAt (K := Δ[1]) finPointedNerve.{u} (stdSimplex.obj₀Equiv.symm 0)).app _
    (((pre (SSet.yonedaEquiv.symm (hornLeg i))).app finPointedNerve.{u}).app _
      (κ.toFun.app _ ((pullback.snd _ _ : correspondenceOperad κ p ⟶ _).app _ x))) = _
  rw [evalAt_app_vertex, homOfVertex_pre]
  refine (congrArg _ (yonedaEquiv_symm_hornLeg_zero i)).trans ?_
  exact NatTrans.naturality_apply (homOfVertex _) (SimplexCategory.δ 1).op (hornLeg i)

/-- The source of the edge `f : ⟨m⟩ → ⟨n⟩` of `N(Fin∗)` is `⟨m⟩`. -/
theorem δ_one_finStarEdge {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) :
    finPointedNerve.{u}.δ 1 (finStarEdge f) = finStarVertex m :=
  congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- Colour value of `ψ₋` at `a₊`: over `a₊ = (⟨1⟩, {∗}, ⟨1⟩)` the source `X_S` of `ι₋(x)` lies over
`⟨0⟩`, so `(ψ₋ G)(a₊)` is `G` at an arrow out of the unit fibre.
Catalogue: qt-con-forgetful-functors-c-alg-q-o-o-c-extending-an-object-by-the. -/
theorem LegRestriction.source_aPlus {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    (ι : LegRestriction κ p 0) (x : (correspondenceOperad κ p) _⦋0⦌)
    (hx : (pullback.snd _ _ : correspondenceOperad κ p ⟶ _).app _ x =
      ULift.up (ComposableArrows.mk₀ (FinPointed.BinaryCover.colour 2))) :
    p.app _ ((pullback.fst _ _ ≫ (trivialSuboperad p).ι).app _ (ι.toHom.app _ x)) =
      finStarVertex 0 := by
  rw [LegRestriction.source_over, hx]
  obtain ⟨m, ι', he, hinj, hr⟩ := κ.leg (FinPointed.BinaryCover.colour 2) 0
  refine (congrArg (finPointedNerve.δ 1) he).trans ?_
  cases m with
  | zero => exact δ_one_finStarEdge ι'
  | succ m =>
    have hm : ι'.hom.toFun (some 0) ∈ Set.range ι'.hom.toFun := ⟨_, rfl⟩
    rw [hr, if_pos rfl] at hm
    have h0 : ι'.hom.toFun (some 0) = none := hm
    exact (Option.some_ne_none _ (hinj (h0.trans ι'.hom.map_point.symm))).elim

/-- Colour value of `ψ₋` at `a₋`: over `a₋ = (⟨1⟩, ⟨1⟩, {∗})` the source `X_S` of `ι₋(x)` lies over
`⟨1⟩`, so `(ψ₋ G)(a₋)` is `G` at an arrow between objects over `⟨1⟩`.
Catalogue: qt-con-forgetful-functors-c-alg-q-o-o-c-extending-an-object-by-the. -/
theorem LegRestriction.source_aMinus {κ : CospanPresentation.{u}} {p : O ⟶ finPointedNerve.{u}}
    (ι : LegRestriction κ p 0) (x : (correspondenceOperad κ p) _⦋0⦌)
    (hx : (pullback.snd _ _ : correspondenceOperad κ p ⟶ _).app _ x =
      ULift.up (ComposableArrows.mk₀ (FinPointed.BinaryCover.colour 0))) :
    p.app _ ((pullback.fst _ _ ≫ (trivialSuboperad p).ι).app _ (ι.toHom.app _ x)) =
      finStarVertex 1 := by
  rw [LegRestriction.source_over, hx]
  obtain ⟨m, ι', he, hinj, hr⟩ := κ.leg (FinPointed.BinaryCover.colour 0) 0
  refine (congrArg (finPointedNerve.δ 1) he).trans ?_
  have hs : Function.Surjective (ι'.hom.toFun : Option (Fin m) → Option (Fin 1)) :=
    Set.range_eq_univ.1 ((hr.trans (if_pos rfl)))
  have hc := Fintype.card_of_bijective ⟨hinj, hs⟩
  simp only [Fintype.card_option, Fintype.card_fin, Nat.add_right_cancel_iff] at hc
  subst hc
  exact δ_one_finStarEdge ι'

/-- `Alg_{Q(O)/O}(C)` is exactly the functors carrying inert edges of `Q(O)-bar` to inert edges of
`C^⊗`.
Catalogue: qt-con-forgetful-functors-c-alg-q-o-o-c-extending-an-object-by-the. -/
theorem correspondenceAlgebras.mem_iff (κ : CospanPresentation.{u}) (p : O ⟶ finPointedNerve.{u})
    (q : C ⟶ O) (v : (relativeFunctorSpace (correspondenceOperad.conePoint κ p) q) _⦋0⦌) :
    v ∈ (correspondenceAlgebras κ p q).obj (op ⦋0⦌) ↔
      ∀ e, IsInertOver (correspondenceOperad.conePoint κ p ≫ p) e →
        IsInertOver (q ≫ p) ((relativeFunctorSpace.toHom v).app _ e) :=
  ⟨of_mem_largestWith, fun h => mem_largestWith fun g => by
    rw [Subsingleton.elim g (𝟙 _), op_id, Functor.map_id_apply]
    exact h⟩

/-- An algebra over `Q(O)-bar` sends an inert edge to an edge of `C^⊗` over an inert map of `Fin∗`.
Catalogue: qt-con-forgetful-functors-c-alg-q-o-o-c-extending-an-object-by-the. -/
theorem correspondenceAlgebras.inert_image {κ : CospanPresentation.{u}}
    {p : O ⟶ finPointedNerve.{u}} {q : C ⟶ O}
    {v : (relativeFunctorSpace (correspondenceOperad.conePoint κ p) q) _⦋0⦌}
    (hv : v ∈ (correspondenceAlgebras κ p q).obj (op ⦋0⦌)) {e : (correspondenceOperad κ p) _⦋1⦌}
    (he : IsInertOver (correspondenceOperad.conePoint κ p ≫ p) e) :
    FinPointed.inert ((q ≫ p).app _ ((relativeFunctorSpace.toHom v).app _ e)).down.hom :=
  ((correspondenceAlgebras.mem_iff κ p q v).1 hv e he).1

/-- `Fun^⊗_O(Env_O(Triv(O)), C)` is exactly the functors carrying coCartesian edges over `O^⊗` to
`q`-coCartesian edges.
Catalogue: qt-con-forgetful-functors-c-alg-q-o-o-c-extending-an-object-by-the. -/
theorem envelopeFunctors.mem_iff (p : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (v : (relativeFunctorSpace (operadicEnvelope.proj (trivialSuboperad p).ι p) q) _⦋0⦌) :
    v ∈ (envelopeFunctors p q).obj (op ⦋0⦌) ↔
      ∀ e, IsCocartesianEdge (operadicEnvelope.proj _ p) e →
        IsCocartesianEdge q ((relativeFunctorSpace.toHom v).app _ e) :=
  ⟨of_mem_largestWith, fun h => mem_largestWith fun g => by
    rw [Subsingleton.elim g (𝟙 _), op_id, Functor.map_id_apply]
    exact h⟩

/-- Restriction along `g` on underlying functors is precomposition with `g`. -/
theorem relativeFunctorSpace.toHom_precomp {A A' S : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S}
    (g : A' ⟶ A) (h : g ≫ f = f') (q : C ⟶ S) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp g h q).app _ v) =
      g ≫ relativeFunctorSpace.toHom v := by
  have h1 : relativeFunctorSpace.precomp g h q ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pre g).app C :=
    pullback.lift_fst _ _ _
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, ← NatTrans.comp_app_apply, h1,
    NatTrans.comp_app_apply, homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp,
    uncurry_pre_app, lift_whiskerRight_assoc, comp_lift_assoc, Category.comp_id,
    Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext (g ≫ _)
      (stdSimplex.isTerminalObj₀.from _)]

/-- The map `ψ_i(A) → A|Q(O)-bar` starts (`a = 0`) at `ψ_i` of the restriction of `G` to
`Env_O(Triv(O))^⊗`.
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem LegTransformation.inducedMap_zero {κ : CospanPresentation.{u}}
    {p : O ⟶ finPointedNerve.{u}} {i : Fin 2} {ι : LegRestriction κ p i}
    (T : LegTransformation ι) (q : C ⟶ O)
    (G : (edgePreservingFunctors (operadicEnvelope.proj (𝟙 O) p) q
      (IsCocartesianEdge (operadicEnvelope.proj _ p)) (IsCocartesianEdge q) : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ T.inducedMap q G =
      relativeFunctorSpace.toHom ((ι.overHom q).app _
        ((relativeFunctorSpace.precomp
          (operadicEnvelope.map (trivialSuboperad p).ι (Category.comp_id _) p)
          (operadicEnvelope.map_proj _ _ p) q).app _ G.1)) := by
  rw [LegRestriction.overHom_toHom, relativeFunctorSpace.toHom_precomp,
    LegTransformation.inducedMap, ← Category.assoc, LegTransformation.htpy_zero T, Category.assoc]

/-- The map `ψ_i(A) → A|Q(O)-bar` ends (`a = 1`) at `G ∘ δ`, the restriction of `A` to `Q(O)-bar`.
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem LegTransformation.inducedMap_one {κ : CospanPresentation.{u}}
    {p : O ⟶ finPointedNerve.{u}} {i : Fin 2} {ι : LegRestriction κ p i}
    (T : LegTransformation ι) (q : C ⟶ O)
    (G : (edgePreservingFunctors (operadicEnvelope.proj (𝟙 O) p) q
      (IsCocartesianEdge (operadicEnvelope.proj _ p)) (IsCocartesianEdge q) : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ T.inducedMap q G =
      correspondenceOperad.diagonal κ p ≫ relativeFunctorSpace.toHom G.1 := by
  rw [LegTransformation.inducedMap, ← Category.assoc, LegTransformation.htpy_one T]

/-- Remark 5.3.3.18's example: over `a₊`, the `a = 0` end of `ψ₋(A) → A|Q(O)-bar` is `G` at the
object `ι₋(x)` of `Env_O(O)^⊗`, whose source lies over `⟨0⟩` (the unit of `A`).
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem LegTransformation.inducedMap_zero_aPlus {κ : CospanPresentation.{u}}
    {p : O ⟶ finPointedNerve.{u}} {ι : LegRestriction κ p 0}
    (T : LegTransformation ι) (q : C ⟶ O)
    (G : (edgePreservingFunctors (operadicEnvelope.proj (𝟙 O) p) q
      (IsCocartesianEdge (operadicEnvelope.proj _ p)) (IsCocartesianEdge q) : SSet.{u}) _⦋0⦌)
    (x : (correspondenceOperad κ p) _⦋0⦌)
    (hx : (pullback.snd _ _ : correspondenceOperad κ p ⟶ _).app _ x =
      ULift.up (ComposableArrows.mk₀ (FinPointed.BinaryCover.colour 2))) :
    (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ T.inducedMap q G).app _ x =
      (relativeFunctorSpace.toHom G.1).app _
        ((operadicEnvelope.map (trivialSuboperad p).ι (Category.comp_id _) p).app _
          (ι.toHom.app _ x)) ∧
    p.app _ ((pullback.fst _ _ ≫ (trivialSuboperad p).ι).app _ (ι.toHom.app _ x)) =
      finStarVertex 0 := by
  refine ⟨?_, LegRestriction.source_aPlus ι x hx⟩
  rw [LegTransformation.inducedMap, ← Category.assoc, LegTransformation.htpy_zero T]
  rfl

/-- Degenerate edges are equivalences. -/
theorem isEquivalenceEdge_degenerate {X : SSet.{u}} (x : X _⦋0⦌) :
    IsEquivalenceEdge (X.map (SimplexCategory.σ 0).op x) := by
  unfold IsEquivalenceEdge
  have key : ∀ {A B : Arrow (Truncated.HomotopyCategory ((truncation 2).obj X))},
      A = B → IsIso B.hom → IsIso A.hom := by
    rintro _ _ rfl h; exact h
  refine key (Truncated.HomotopyCategory.congr_arrowMk_homMk
    (Edge.mk' (X.map (SimplexCategory.σ 0).op x)).toTruncated
    (Truncated.Edge.id (X := (truncation 2).obj X) x) rfl) ?_
  dsimp only [Arrow.mk_hom]
  have h1 := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) x
  erw [h1]
  exact IsIso.id _

/-- Identity arrows are equivalences: the diagonal `X ↦ (X, id_X)` lands in `Env^0_O(O)`.
Catalogue: qt-con-the-sub-envelope-env-0-e-e-and-the-induced-subcategory-c-0-o. -/
theorem selfEnvelope.diagonal_mem_reducedEnvelope (p : O ⟶ finPointedNerve.{u}) (x : O _⦋0⦌) :
    (selfEnvelope.diagonal p).app _ x ∈ (reducedEnvelope (𝟙 O) p).obj (op ⦋0⦌) := by
  refine mem_largestWith fun g => ?_
  rw [Subsingleton.elim g (𝟙 _), op_id, Functor.map_id_apply]
  have hd : selfEnvelope.diagonal p ≫ operadicEnvelope.arrow (𝟙 O) p = curry (snd Δ[1] O) := by
    rw [selfEnvelope.diagonal, operadicEnvelope.arrow, pullback.lift_snd_assoc]
    exact Subcomplex.lift_ι _ _
  have h : edgeOfArrowVertex ((curry (snd Δ[1] O)).app _ x) =
      O.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := by
    rw [edgeOfArrowVertex, ← yonedaEquiv_symm_comp, ← curry_natural_left, uncurry_curry,
      whiskerLeft_snd, lift_snd_assoc, yonedaEquiv_comp]
    rfl
  change IsEquivalenceEdge (edgeOfArrowVertex
    ((selfEnvelope.diagonal p ≫ operadicEnvelope.arrow (𝟙 O) p).app _ x))
  rw [hd, h, Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
  exact isEquivalenceEdge_degenerate x

/-- The fold map `⟨2⟩ → ⟨1⟩` is not an isomorphism of `Fin∗`. -/
theorem not_isIso_fold : ¬ IsIso (FinPointed.fold 2) := by
  intro h
  have key : ∀ x, (inv (FinPointed.fold 2)).hom.toFun ((FinPointed.fold 2).hom.toFun x) = x :=
    fun x => congrArg (fun g : FinPointed.of 2 ⟶ FinPointed.of 2 => g.hom.toFun x)
      (IsIso.hom_inv_id (FinPointed.fold 2))
  have h01 : (some 0 : Option (Fin 2)) = some 1 := (key (some 0)).symm.trans (key (some 1))
  exact absurd h01 (by decide)

/-- `ULift.down : N(Fin∗) → N(Fin∗)` out of the ulifted nerve, truncated. -/
def finPointedNerveDown : (truncation 2).obj finPointedNerve.{0} ⟶
    (truncation 2).obj (nerve FinPointed) :=
  (truncation 2).map { app := fun _ => TypeCat.ofHom ULift.down, naturality := fun _ _ _ => rfl }

/-- The fold map `⟨2⟩ → ⟨1⟩` is not an equivalence edge of `N(Fin∗)`. -/
theorem not_isEquivalenceEdge_fold :
    ¬ IsEquivalenceEdge (finStarEdge.{0} (FinPointed.fold 2)) := by
  intro (h : IsIso _)
  have h' := (Truncated.HomotopyCategory.descOfTruncation finPointedNerveDown).map_isIso
    (Truncated.HomotopyCategory.homMk (Edge.mk' (finStarEdge.{0} (FinPointed.fold 2))).toTruncated)
  erw [Truncated.HomotopyCategory.descOfTruncation_map_homMk] at h'
  have key : ∀ {a b c d : FinPointed} (e₁ : a = b) (f : b ⟶ c) (e₂ : c = d),
      IsIso (eqToHom e₁ ≫ f ≫ eqToHom e₂) → IsIso f := by
    rintro _ _ _ _ rfl f rfl h
    simpa using h
  exact not_isIso_fold (key _ (FinPointed.fold 2) _ h')

/-- Exclusion: for `O^⊗ = N(Fin∗)`, an object of `Env(N(Fin∗))^⊗` whose arrow is the fold map
`⟨2⟩ → ⟨1⟩` (active, not invertible) is not in `Env^0`.
Catalogue: qt-con-the-sub-envelope-env-0-e-e-and-the-induced-subcategory-c-0-o. -/
theorem reducedEnvelope.not_mem_of_arrow_fold
    (v : (selfEnvelope (𝟙 finPointedNerve.{0})) _⦋0⦌)
    (hv : (operadicEnvelope.arrow (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0})).app _ v =
      arrowVertex (finStarEdge (FinPointed.fold 2))) :
    v ∉ (reducedEnvelope (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0})).obj (op ⦋0⦌) := by
  intro hm
  have h := of_mem_largestWith (R := fun w => IsEquivalenceEdge (edgeOfArrowVertex
    ((operadicEnvelope.arrow (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0})).app _ w))) hm
  rw [hv, edgeOfArrowVertex_arrowVertex] at h
  exact not_isEquivalenceEdge_fold h

/-- The object `F(n)` of `F`. -/
abbrev freeObj (n : ℕ) : FinFreeGrp := n

/-- `F(0)` is the trivial group: any two morphisms into it agree.
Catalogue: qt-con-the-sifted-colimit-extension-of-classifying-spaces-of-finite. -/
theorem finFreeGrp_hom_zero_ext (n : ℕ) (f g : freeObj n ⟶ freeObj 0) :
    f = g :=
  InducedCategory.hom_ext (GrpCat.hom_ext (MonoidHom.ext fun _ =>
    Subsingleton.elim (α := FreeGroup (Fin 0)) _ _))

/-- `F(1) ≅ ℤ` has two different endomorphisms, `𝟙` and the trivial one.
Catalogue: qt-con-the-sifted-colimit-extension-of-classifying-spaces-of-finite. -/
theorem finFreeGrp_one_not_subsingleton :
    ¬ ∀ f g : freeObj 1 ⟶ freeObj 1, f = g := fun h =>
  FreeGroup.of_ne_one (0 : Fin 1)
    (congrArg (fun f : freeObj 1 ⟶ freeObj 1 => f.hom.hom (FreeGroup.of (0 : Fin 1)))
      (h (𝟙 _) (InducedCategory.homMk (GrpCat.ofHom 1))))

/-- The components of a coCartesian transport along `f` lie over `f`.
Catalogue: qt-not-canonical-tensor-product-diagram-on-powers-of-a-symmetric-mo. -/
theorem CocartesianTransport.app_component {p : C ⟶ finPointedNerve.{u}} {m n : ℕ}
    {f : FinPointed.of m ⟶ FinPointed.of n} (T : CocartesianTransport p f)
    (x : (fiber p (finStarVertex m)) _⦋0⦌) :
    p.app _ (natTransComponent T.htpy x) = finStarEdge f := by
  rw [natTransComponent, ← yonedaEquiv_comp, Category.assoc, T.over, lift_snd_assoc,
    Category.id_comp, Equiv.apply_symm_apply]

/-- The fold map `⟨n⟩ → ⟨1⟩` is active. -/
theorem active_fold (n : ℕ) : FinPointed.IsActive (FinPointed.fold n) := by
  rintro (_ | i) h
  · rfl
  · simp [FinPointed.fold, toFun_ofPartial] at h

/-- `ρⁱ : ⟨n⟩ → ⟨1⟩` is inert. -/
theorem inert_proj (n : ℕ) (i : Fin n) : FinPointed.inert (FinPointed.proj n i) := by
  intro j
  refine ⟨some i, by simp [FinPointed.proj, toFun_ofPartial, Subsingleton.elim j 0], ?_⟩
  rintro (_ | k) hk
  · simp [FinPointed.proj, toFun_ofPartial] at hk
  · by_cases h : k = i
    · rw [h]
    · simp [FinPointed.proj, toFun_ofPartial, h] at hk

/-- In a tensor diagram the multiplication components are active edges.
Catalogue: qt-not-canonical-tensor-product-diagram-on-powers-of-a-symmetric-mo. -/
theorem TensorDiagram.isActiveOver_multiply {p : C ⟶ finPointedNerve.{u}} {n : ℕ}
    (T : TensorDiagram p n) (x : (fiber p (finStarVertex n)) _⦋0⦌) :
    IsActiveOver p (natTransComponent T.multiply.htpy x) := by
  rw [IsActiveOver, CocartesianTransport.app_component T.multiply]
  exact active_fold n

/-- In a tensor diagram the restriction components are inert edges.
Catalogue: qt-not-canonical-tensor-product-diagram-on-powers-of-a-symmetric-mo. -/
theorem TensorDiagram.isInertOver_restrict {p : C ⟶ finPointedNerve.{u}} {n : ℕ}
    (T : TensorDiagram p n) (i : Fin n) (x : (fiber p (finStarVertex n)) _⦋0⦌) :
    IsInertOver p (natTransComponent (T.restrict i).htpy x) := by
  refine ⟨?_, (T.restrict i).cocartesian x⟩
  rw [CocartesianTransport.app_component (T.restrict i)]
  exact inert_proj n i

/-- The pushforward `f_!` is the end (`t = 1`) of the transport along `f`, not its start.
Catalogue: qt-not-canonical-tensor-product-diagram-on-powers-of-a-symmetric-mo. -/
theorem CocartesianTransport.pushforward_fst {p : C ⟶ finPointedNerve.{u}} {m n : ℕ}
    {f : FinPointed.of m ⟶ FinPointed.of n} (T : CocartesianTransport p f) :
    T.pushforward ≫ pullback.fst _ _ =
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ T.htpy :=
  pullback.lift_fst _ _ _

/-- The `i`-th component of `V_{I₊} → V^I` is the pushforward along `ρⁱ`.
Catalogue: qt-not-canonical-tensor-product-diagram-on-powers-of-a-symmetric-mo. -/
theorem TensorDiagram.toPow_π {p : C ⟶ finPointedNerve.{u}} {n : ℕ} (T : TensorDiagram p n)
    (i : Fin n) : T.toPow ≫ Pi.π _ i = (T.restrict i).pushforward :=
  Pi.lift_π _ _

/-- Degenerate case `n = 0`: `V^∅` is a point, so `V_{⟨0⟩} → V^∅` is the same for every tensor
diagram (it does not depend on the transports).
Catalogue: qt-not-canonical-tensor-product-diagram-on-powers-of-a-symmetric-mo. -/
theorem TensorDiagram.toPow_zero {p : C ⟶ finPointedNerve.{u}} (T T' : TensorDiagram p 0) :
    T.toPow = T'.toPow :=
  Pi.hom_ext _ _ fun i => i.elim0

/-- `⊗ ∘ (V_{I₊} → V^I) ≃ mul`: the unit of the inverse followed by `mul` is a homotopy from the
multiplication `V_{I₊} → V` to `⊗` after `V_{I₊} → V^I`.
Catalogue: qt-not-canonical-tensor-product-diagram-on-powers-of-a-symmetric-mo. -/
theorem TensorDiagram.unit_mul {p : C ⟶ finPointedNerve.{u}} {n : ℕ} {T : TensorDiagram p n}
    (P : T.PowInverse) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ P.unit ≫ T.mul = T.mul ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ P.unit ≫ T.mul =
        T.toPow ≫ TensorDiagram.tensor P := by
  refine ⟨?_, ?_⟩
  · rw [reassoc_of% P.unit_zero]
  · rw [reassoc_of% P.unit_one, TensorDiagram.tensor]

end EnvelopeSanity

namespace EnvelopeSanity.Prep

section Elements
variable {C : Type} [Category.{0} C] {F : C ⥤ Type}

theorem eqToHom_val' {e e' : F.Elements} (h : e = e') :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

theorem elem_eq {e₀ e e' : F.Elements} (f : e₀ ⟶ e) (g : e₀ ⟶ e') (h : e.1 = e'.1)
    (hfg : f.1 ≫ eqToHom h = g.1) : e = e' := by
  obtain ⟨c, x⟩ := e
  obtain ⟨c', x'⟩ := e'
  obtain rfl : c = c' := h
  simp only [eqToHom_refl, Category.comp_id] at hfg
  have h1 := f.2
  have h2 := g.2
  rw [hfg] at h1
  exact Functor.Elements.ext _ _ rfl (by simpa using h1.symm.trans h2)

theorem eqToHom_sandwich {a b c d : C} (x : b ⟶ c) (p : a = b) (q : c = d) (r : d = c)
    (p' : a = b) : (eqToHom p ≫ x ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ x := by
  subst p q; simp

/-- Simplices of `N(∫F)` are determined by their image in `N(C)` and their first vertex. -/
theorem simplex_eq {k : ℕ} (L L' : ComposableArrows F.Elements k)
    (hπ : L ⋙ CategoryOfElements.π F = L' ⋙ CategoryOfElements.π F)
    (h0 : L.obj 0 = L'.obj 0) : L = L' := by
  have hobj : ∀ i, L.obj i = L'.obj i := fun i =>
    elem_eq (L.map (homOfLE (Fin.zero_le i))) (eqToHom h0 ≫ L'.map (homOfLE (Fin.zero_le i)))
      (Functor.congr_obj hπ i) (by
        have := Functor.congr_hom hπ (homOfLE (Fin.zero_le i))
        simp only [Functor.comp_map] at this
        change (L.map _).1 = _ at this
        rw [this, CategoryOfElements.comp_val, eqToHom_val']
        exact eqToHom_sandwich _ _ _ _ _)
  refine CategoryTheory.Functor.ext hobj fun i j φ => (CategoryOfElements.π F).map_injective ?_
  have := Functor.congr_hom hπ φ
  simp only [Functor.comp_map] at this
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

/-- The lift of a simplex of `N(C)` to `N(∫F)` with prescribed first vertex. -/
def liftSimplex {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements) (h : e₀.1 = G.obj 0) :
    ComposableArrows F.Elements k where
  obj i := ⟨G.obj i, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le i))) e₀.2⟩
  map {i j} φ := ⟨G.map φ, by
    rw [← Functor.map_comp_apply, Category.assoc, ← G.map_comp]; rfl⟩
  map_id i := CategoryOfElements.ext _ _ _ (G.map_id i)
  map_comp φ ψ := CategoryOfElements.ext _ _ _ (G.map_comp φ ψ)

theorem liftSimplex_π {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : liftSimplex G e₀ h ⋙ CategoryOfElements.π F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm)

theorem liftSimplex_obj_zero {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : (liftSimplex G e₀ h).obj 0 = e₀ := by
  obtain ⟨c, x⟩ := e₀
  change (⟨G.obj 0, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le 0))) x⟩ : F.Elements) = _
  rw [show (homOfLE (Fin.zero_le (0 : Fin (k + 1)))) = 𝟙 _ from rfl, G.map_id,
    Category.comp_id]
  simp only at h
  generalize G.obj 0 = d at h ⊢
  subst h
  simp

/-- The vertex `0` of the horn `Λ[n+2, 0]`. -/
def hornVertexZero (n : ℕ) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff_notMem_range]
    exact ⟨1, by simp, by
      rintro ⟨i, hi⟩
      change (0 : Fin (n + 3)) = 1 at hi
      simp at hi⟩⟩

/-- Prepending the vertex `0` to a simplex of `Λ[n+2, 0]`. -/
def hornCone {n d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d + 1⦌ :=
  ⟨stdSimplex.objMk ⟨Fin.cons 0 fun i => t.1 i, by
      intro a b hab
      induction a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (by simp)
        | succ b => simpa using stdSimplex.monotone_apply t.1 (Fin.succ_le_succ_iff.1 hab)⟩, by
    obtain ⟨j, hj, hr⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3)) 0 = j :=
        hi
      exact hj (by simpa using hi'.symm)
    | succ i =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        i.succ = j := hi
      exact hr ⟨i, by simpa using hi'⟩⟩

variable (F) in
/-- The map `N(∫F) ⟶ N(C)` (ulifted). -/
abbrev elemProj : uliftFunctor.{0}.obj (nerve F.Elements) ⟶ uliftFunctor.{0}.obj (nerve C) :=
  uliftFunctor.map (nerveMap (CategoryOfElements.π F))

/-- Every edge of `N(∫F) ⟶ N(C)` is coCartesian (it is a left fibration). -/
theorem isCocartesianEdge_elemProj (e : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋1⦌) :
    IsCocartesianEdge (elemProj F) e := by
  intro n σ τ _ sq
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let e₀ := (σ.app _ (hornVertexZero n)).down.obj 0
  have h : e₀.1 = g.down.obj 0 :=
    congrArg (fun φ => ((φ.app _ (hornVertexZero n)).down.obj 0 : C)) sq.w
  let s : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋n + 2⦌ :=
    ULift.up (liftSimplex g.down e₀ h)
  have hs : SSet.yonedaEquiv.symm s ≫ elemProj F = SSet.yonedaEquiv.symm g := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm s, ?_, hs⟩⟩⟩
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨d⟩ := m
  have ht : t = (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.δ 0).op (hornCone t) :=
    Subtype.ext (DFunLike.ext _ _ fun i => by
      change _ = (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        ((SimplexCategory.δ (0 : Fin (d + 2))).toOrderHom i)
      simp [SimplexCategory.δ])
  have hp : Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s ≫ elemProj F = σ ≫ elemProj F := by
    rw [hs, sq.w]
  have key : (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ (hornCone t) =
      σ.app _ (hornCone t) := by
    apply ULift.ext
    apply simplex_eq
    · exact congrArg (fun φ => (φ.app _ (hornCone t)).down) hp
    · have hv : (Λ[n + 2, 0] : SSet.{0}).map (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t) =
          hornVertexZero n := Subtype.ext (DFunLike.ext _ _ fun i => by
            fin_cases i; rfl)
      have h1 := congrArg (fun x => x.down.obj 0) (σ.naturality_apply
        (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t))
      simp only [hv] at h1
      refine Eq.trans ?_ h1
      exact liftSimplex_obj_zero _ _ _
  have n1 := NatTrans.naturality_apply (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s)
    (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  have n2 := NatTrans.naturality_apply σ (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  show (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ t = σ.app _ t
  rw [ht, n1, n2, key]

end Elements

/-- Pushing an `n`-tuple along a based map, summing over fibres. -/
def push {X Y : FinPointed} (f : X ⟶ Y) (a : Fin X → ℕ) (j : Fin Y) : ℕ :=
  ∑ i : Fin X, if f.hom.toFun (some i) = some j then a i else 0

theorem push_id (X : FinPointed) (a : Fin X → ℕ) : push (𝟙 X) a = a := by
  funext j
  simp [push]

theorem push_comp {X Y Z : FinPointed} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin X → ℕ) :
    push (f ≫ g) a = push g (push f a) := by
  funext l
  have hn : g.hom.toFun none = none := g.hom.map_point
  simp only [push]
  have : ∀ k : Fin Y, (if g.hom.toFun (some k) = some l then
      ∑ i, (if f.hom.toFun (some i) = some k then a i else 0) else 0) =
      ∑ i, if g.hom.toFun (some k) = some l ∧ f.hom.toFun (some i) = some k then a i else 0 := by
    intro k
    split_ifs with h
    · exact Finset.sum_congr rfl fun i _ => by simp [h]
    · exact (Finset.sum_eq_zero fun i _ => by simp [h]).symm
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if g.hom.toFun (f.hom.toFun (some i)) = some l then a i else 0) = _
  cases h : f.hom.toFun (some i) with
  | none => simp [hn]
  | some k0 =>
    rw [Finset.sum_eq_single k0 (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp

/-- The commutative monoid `(ℕ, +)` as a Γ-set `⟨n⟩ ↦ ℕⁿ` (Segal's `HN`). -/
def natGamma : FinPointed ⥤ Type where
  obj X := Fin X → ℕ
  map f := TypeCat.ofHom (push f)
  map_id X := by ext a; exact congrFun (push_id X a) _
  map_comp f g := by ext a; exact congrFun (push_comp f g a) _

/-- `(ℕ, +)^⊗ = N(∫ HN)`. -/
abbrev natTotal : SSet.{0} := uliftFunctor.{0}.obj (nerve natGamma.Elements)

/-- `(ℕ, +)^⊗ ⟶ N(Fin∗)`. -/
abbrev natProj : natTotal ⟶ finPointedNerve.{0} := elemProj natGamma

/-- The object `(a, b)` over `⟨2⟩`. -/
def pairObj (a b : ℕ) : natGamma.Elements := ⟨FinPointed.of 2, ![a, b]⟩

/-- The entries of an object lying over `⟨m⟩`. -/
def vecOf {m : ℕ} (e : natGamma.Elements) (h : e.1 = FinPointed.of m) : Fin m → ℕ :=
  fun j => e.2 (Fin.cast h.symm j)

theorem eq_vecOf {m : ℕ} (e : natGamma.Elements) (h : e.1 = FinPointed.of m) :
    e = ⟨FinPointed.of m, vecOf e h⟩ := by
  obtain ⟨X, a⟩ := e
  change X = m at h
  subst h
  rfl

/-- The constant simplicial set on `ℕᵐ`. -/
abbrev vecConst (m : ℕ) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin m → ℕ)

/-- The constant `k`-simplex at an object. -/
def constSimplex (e : natGamma.Elements) (k : SimplexCategoryᵒᵖ) : natTotal.obj k :=
  ULift.up ((Functor.const _).obj e)

theorem fiber_obj_zero {m : ℕ} (k : SimplexCategoryᵒᵖ)
    (u : (fiber natProj (finStarVertex.{0} m)).obj k) :
    (((pullback.fst _ _ : fiber natProj (finStarVertex.{0} m) ⟶ _).app k u).down.obj 0).1 =
      FinPointed.of m :=
  Functor.congr_obj (congrArg (fun φ => (φ.app k u).down) (pullback.condition (f := natProj)
    (g := const (X := Δ[0]) (finStarVertex.{0} m)))) 0

/-- The entries of a simplex of the fibre `(ℕ, +)^⊗_⟨m⟩` (it is constant). -/
def fiberVecFun {m : ℕ} (k : SimplexCategoryᵒᵖ)
    (u : (fiber natProj (finStarVertex.{0} m)).obj k) : Fin m → ℕ :=
  vecOf _ (fiber_obj_zero k u)

theorem fiber_fst {m : ℕ} (k : SimplexCategoryᵒᵖ)
    (u : (fiber natProj (finStarVertex.{0} m)).obj k) :
    (pullback.fst _ _ : fiber natProj (finStarVertex.{0} m) ⟶ _).app k u =
      constSimplex ⟨FinPointed.of m, fiberVecFun k u⟩ k := by
  have hc := congrArg (fun φ => (φ.app k u).down) (pullback.condition (f := natProj)
    (g := const (X := Δ[0]) (finStarVertex.{0} m)))
  apply ULift.ext
  apply simplex_eq
  · exact hc
  · exact eq_vecOf _ _

/-- The fibre `(ℕ, +)^⊗_⟨m⟩` is the discrete simplicial set on `ℕᵐ`. -/
def fiberVec (m : ℕ) : fiber natProj (finStarVertex.{0} m) ⟶ vecConst m where
  app k := TypeCat.ofHom (fiberVecFun k)
  naturality k k' θ := by
    ext u
    change fiberVecFun k' ((fiber natProj (finStarVertex.{0} m)).map θ u) = fiberVecFun k u
    have h1 := fiber_fst k' ((fiber natProj (finStarVertex.{0} m)).map θ u)
    rw [NatTrans.naturality_apply, fiber_fst k u] at h1
    have h2 : (⟨FinPointed.of m, fiberVecFun k u⟩ : natGamma.Elements) =
        ⟨FinPointed.of m, fiberVecFun k' ((fiber natProj (finStarVertex.{0} m)).map θ u)⟩ :=
      congrArg (fun x : natTotal.obj k' => x.down.obj 0) h1
    exact (eq_of_heq (Sigma.mk.inj h2).2).symm

/-- The edge of `(ℕ, +)^⊗` named by a morphism. -/
abbrev edgeOf {x y : natGamma.Elements} (f : x ⟶ y) : natTotal _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

theorem edgeOf_proj {x y : natGamma.Elements} (f : x ⟶ y) :
    natProj.app _ (edgeOf f) = ULift.up (ComposableArrows.mk₁ f.1) :=
  ULift.ext _ _ (nerveMap_app_mk₁ (CategoryOfElements.π natGamma) f)

theorem edgeOf_app_const {x y : natGamma.Elements} (f : x ⟶ y) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) (v : Fin 2) :
    (SSet.yonedaEquiv.symm (edgeOf f)).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm v) : A ⟶ Δ[1]).app k a) =
        constSimplex ((ComposableArrows.mk₁ f).obj v) k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  simp only [constSimplex, Functor.const_obj_map]
  exact (ComposableArrows.mk₁ f).map_id v

/-- The object `a ∈ ℕᵐ` over `⟨m⟩`. -/
abbrev elt (m : ℕ) (a : Fin m → ℕ) : natGamma.Elements := ⟨FinPointed.of m, a⟩

/-- The morphism `a ⟶ f_! a = push f a` of `∫ HN` over `f`. -/
def pushHom {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) (a : Fin m → ℕ) :
    elt m a ⟶ elt n (push f a) :=
  ⟨f, rfl⟩

/-- The homotopy `ℕᵐ × Δ¹ ⟶ (ℕ, +)^⊗` whose edge at `a` is `a ⟶ push f a`. -/
def transHom {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) :
    vecConst m ⊗ Δ[1] ⟶ natTotal where
  app k := TypeCat.ofHom fun x =>
    (SSet.yonedaEquiv.symm (edgeOf (pushHom f ((fst (vecConst m) Δ[1]).app k x)))).app k
      ((snd (vecConst m) Δ[1]).app k x)
  naturality k k' θ := by
    ext x
    have h1 := NatTrans.naturality_apply (fst (vecConst m) Δ[1]) θ x
    have h3 := NatTrans.naturality_apply (snd (vecConst m) Δ[1]) θ x
    change (SSet.yonedaEquiv.symm (edgeOf _)).app k' _ = natTotal.map θ _
    erw [h1, h3]
    exact NatTrans.naturality_apply _ θ _

section Kappa

open FinPointed

open Classical in
/-- The non-base points of a pointed subset `S ⊆ ⟨n⟩`. -/
def subPts {n : ℕ} (S : Set (Option (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun j => some j ∈ S

theorem mem_subPts {n : ℕ} {S : Set (Option (Fin n))} {j : Fin n} :
    j ∈ subPts S ↔ some j ∈ S := by
  simp [subPts]

/-- The increasing enumeration `⟨m⟩ ≅ S` of a pointed subset `S ⊆ ⟨n⟩`. -/
def enum {n : ℕ} (S : Set (Option (Fin n))) : Fin (subPts S).card ≃ subPts S :=
  (Finset.orderIsoOfFin _ rfl).toEquiv

/-- The inclusion `⟨m⟩ ≅ S ⊆ ⟨n⟩`. -/
def incl {n : ℕ} (S : Set (Option (Fin n))) : of (subPts S).card ⟶ of n :=
  ofPartial fun i => some (enum S i).1

theorem hom_ext' {a b : FinPointed} {f g : a ⟶ b} (h : ∀ x, f.hom.toFun x = g.hom.toFun x) :
    f = g :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext h))

theorem incl_injective {n : ℕ} (S : Set (Option (Fin n))) :
    Function.Injective (incl S).hom.toFun := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd h (by simp [incl, EnvelopeSanity.toFun_ofPartial])
  · exact absurd h (by simp [incl, EnvelopeSanity.toFun_ofPartial])
  · simp only [incl, EnvelopeSanity.toFun_ofPartial, Option.bind_some, Option.some.injEq] at h
    rw [(enum S).injective (Subtype.ext h)]

theorem range_incl {n : ℕ} (S : Set (Option (Fin n))) (hS : none ∈ S) :
    Set.range (incl S).hom.toFun = S := by
  ext (_ | j)
  · simp only [Set.mem_range, hS, iff_true]
    exact ⟨none, rfl⟩
  · refine ⟨?_, fun h => ⟨some ((enum S).symm ⟨j, mem_subPts.2 h⟩), ?_⟩⟩
    · rintro ⟨(_ | i), hi⟩
      · exact absurd hi (by simp [incl, EnvelopeSanity.toFun_ofPartial])
      · simp only [incl, EnvelopeSanity.toFun_ofPartial, Option.bind_some,
          Option.some.injEq] at hi
        exact hi ▸ mem_subPts.1 (enum S i).2
    · simp [incl, EnvelopeSanity.toFun_ofPartial]

theorem incl_cancel {n m : ℕ} {S : Set (Option (Fin n))} {f g : of m ⟶ of (subPts S).card}
    (h : f ≫ incl S = g ≫ incl S) : f = g :=
  hom_ext' fun x => incl_injective S (congrArg (fun φ : of m ⟶ of n => φ.hom.toFun x) h)

/-- The restriction `S → S'` of `α : ⟨n⟩ → ⟨n'⟩` with `α(S) ⊆ S'`, read in the enumerations. -/
def restr {n n' : ℕ} (α : of n ⟶ of n') (S : Set (Option (Fin n)))
    (S' : Set (Option (Fin n'))) : of (subPts S).card ⟶ of (subPts S').card :=
  ofPartial fun i => (α.hom.toFun (some (enum S i).1)).bind fun j =>
    if h : j ∈ subPts S' then some ((enum S').symm ⟨j, h⟩) else none

theorem restr_comp_incl {n n' : ℕ} (α : of n ⟶ of n') {S : Set (Option (Fin n))}
    {S' : Set (Option (Fin n'))} (h : ∀ i ∈ S, α.hom.toFun i ∈ S') :
    restr α S S' ≫ incl S' = incl S ≫ α := by
  refine hom_ext' fun x => ?_
  rcases x with _ | i
  · exact (incl S' |>.hom.map_point).trans (α.hom.map_point.symm.trans
      (congrArg α.hom.toFun (incl S |>.hom.map_point).symm))
  change ((α.hom.toFun (some (enum S i).1)).bind _).bind _ = α.hom.toFun (some (enum S i).1)
  have hm := h _ (mem_subPts.1 (enum S i).2)
  generalize α.hom.toFun (some (enum S i).1) = y at hm ⊢
  rcases y with _ | j
  · rfl
  · simp [mem_subPts.2 hm]

theorem isActive_incl {n : ℕ} (S : Set (Option (Fin n))) : IsActive (incl S) := by
  rintro (_ | a) h
  · rfl
  · exact absurd h (by simp [incl, EnvelopeSanity.toFun_ofPartial])

end Kappa

theorem curry_evalAt {K Y X : SSet.{0}} (g : K ⊗ Y ⟶ X) (c : K _⦋0⦌) :
    curry g ≫ evalAt X c = lift (const c) (𝟙 Y) ≫ g := by
  rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  have : lift (const c) (curry g) = lift (const c) (𝟙 _) ≫ K ◁ curry g := by
    simp only [lift_whiskerLeft, Category.id_comp]
  rw [this, Category.assoc, ← uncurry_eq, uncurry_curry]

theorem homOfVertex_curry {K Y X : SSet.{0}} (g : K ⊗ Y ⟶ X) (v : Y _⦋0⦌) :
    homOfVertex ((curry g).app _ v) = lift (𝟙 K) (const v) ≫ g := by
  rw [homOfVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    lift_whiskerLeft_assoc]
  congr 2

theorem pre_evalAt {A B X : SSet.{0}} (g : A ⟶ B) (c : A _⦋0⦌) :
    (pre g).app X ≫ evalAt X c = evalAt X (g.app _ c) := by
  rw [evalAt, evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  have : lift (const c) ((pre g).app X) = lift (const c) (𝟙 _) ≫ A ◁ (pre g).app X := by
    simp only [lift_whiskerLeft, Category.id_comp]
  rw [this, Category.assoc, id_tensor_pre_app_comp_ev, lift_whiskerRight_assoc, const_comp]

theorem square_pre {A B O N P Y : SSet.{0}} {fst : P ⟶ (ihom B).obj O} {snd : P ⟶ Y}
    {κ : Y ⟶ (ihom B).obj N} {p : O ⟶ N} (hc : fst ≫ (ihom B).map p = snd ≫ κ) (g : A ⟶ B) :
    (fst ≫ (pre g).app O) ≫ (ihom A).map p = snd ≫ κ ≫ (pre g).app N := by
  rw [Category.assoc, ← (pre g).naturality, reassoc_of% hc]

theorem square_pre_evalAt {A B O N P Y : SSet.{0}} {fst : P ⟶ (ihom B).obj O} {snd : P ⟶ Y}
    {κ : Y ⟶ (ihom B).obj N} {p : O ⟶ N} (hc : fst ≫ (ihom B).map p = snd ≫ κ) (g : A ⟶ B)
    (c : A _⦋0⦌) :
    ((fst ≫ (pre g).app O) ≫ evalAt O c) ≫ p = snd ≫ κ ≫ (pre g).app N ≫ evalAt N c := by
  rw [Category.assoc, ← EnvelopeSanity.evalAt_natural, ← Category.assoc, square_pre hc g,
    Category.assoc, Category.assoc]

theorem edgeOfArrowVertex_map {X Y : SSet.{0}} (f : X ⟶ Y) (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    f.app _ (edgeOfArrowVertex v) = edgeOfArrowVertex (((ihom Δ[1]).map f).app _ v) := by
  rw [edgeOfArrowVertex, edgeOfArrowVertex, ← yonedaEquiv_comp, Category.assoc,
    ← uncurry_natural_right, yonedaEquiv_symm_comp]

/-- A vertex `(x, a)` of `X × Δ¹` is `x` paired with `a = 0` or `a = 1`. -/
theorem vertex_eq {X : SSet.{0}} (v : (X ⊗ Δ[1]) _⦋0⦌) :
    v = (lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0))).app _ v.1 ∨
      v = (lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1))).app _ v.1 := by
  have h : ∀ c : Fin 2, stdSimplex.obj₀Equiv v.2 = c →
      v = (lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm c))).app _ v.1 := by
    rintro c rfl
    refine Prod.ext rfl ?_
    change v.2 = Δ[1].map _ (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv v.2))
    have h1 : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 _ := by
      ext i
      fin_cases i
      rfl
    rw [Equiv.symm_apply_apply]
    erw [h1, op_id, Functor.map_id_apply]
  rcases (show ∀ c : Fin 2, c = 0 ∨ c = 1 by decide) (stdSimplex.obj₀Equiv v.2) with h0 | h0
  exacts [Or.inl (h _ h0), Or.inr (h _ h0)]

/-- Transposition `Hom(K, Fun(A, X)) ≃ Hom(A, Fun(K, X))`. -/
def swapHom {A K X : SSet.{0}} (f : K ⟶ (ihom A).obj X) : A ⟶ (ihom K).obj X :=
  curry ((β_ K A).hom ≫ uncurry f)

theorem swapHom_swapHom {A K X : SSet.{0}} (f : K ⟶ (ihom A).obj X) :
    swapHom (swapHom f) = f := by
  rw [swapHom, swapHom, uncurry_curry, SymmetricCategory.symmetry_assoc, curry_uncurry]

theorem swapHom_comp {A B K X : SSet.{0}} (g : B ⟶ A) (f : K ⟶ (ihom A).obj X) :
    swapHom (f ≫ (pre g).app X) = g ≫ swapHom f := by
  rw [swapHom, swapHom, uncurry_pre_app, ← curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc]

theorem swapHom_precomp {A B K X : SSet.{0}} (g : B ⟶ A) (σ : A ⟶ (ihom K).obj X) :
    swapHom (g ≫ σ) = swapHom σ ≫ (pre g).app X := by
  conv_lhs => rw [← swapHom_swapHom σ, ← swapHom_comp]
  exact swapHom_swapHom _

/-- A simplicial set isomorphic to a quasi-category is one. -/
theorem quasicategory_of_iso {X Y : SSet.{0}} (e : X ≅ Y) [Quasicategory X] : Quasicategory Y where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ e.inv) h0 hn
    exact ⟨σ ≫ e.hom, by rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id,
      Category.comp_id]⟩

/-- `(ℕ, +)^⊗ = N(∫ HN)` is a quasi-category: it is (the `ULift` of) a nerve. -/
instance : Quasicategory natTotal :=
  quasicategory_of_iso (X := nerve natGamma.Elements)
    { hom := { app := fun _ => TypeCat.ofHom ULift.up, naturality := fun _ _ _ => rfl }
      inv := { app := fun _ => TypeCat.ofHom ULift.down, naturality := fun _ _ _ => rfl } }

theorem isActive_comp {a b c : FinPointed} {f : a ⟶ b} {g : b ⟶ c} (hf : FinPointed.IsActive f)
    (hg : FinPointed.IsActive g) : FinPointed.IsActive (f ≫ g) :=
  fun x hx => hf x (hg _ hx)

theorem isActive_of_comp {a b c : FinPointed} {f : a ⟶ b} {g : b ⟶ c}
    (h : FinPointed.IsActive (f ≫ g)) : FinPointed.IsActive f := fun x hx => h x (by
  change g.hom.toFun (f.hom.toFun x) = none
  rw [hx]
  exact g.hom.map_point)

/-- In `N(Fin∗)` the face `d₁` of a 2-simplex is the composite of `d₂` and `d₀`. -/
theorem finPointedNerve_δ_one (x : finPointedNerve.{0} _⦋2⦌) :
    (finPointedNerve.{0}.δ 1 x).down.hom =
      (finPointedNerve.{0}.δ 2 x).down.hom ≫ (finPointedNerve.{0}.δ 0 x).down.hom := by
  let y : ComposableArrows FinPointed 2 := x.down
  change y.map' 0 2 = y.map' 0 1 ≫ y.map' 1 2
  exact y.map'_comp 0 1 2

theorem isActiveOver_δ_one {O : SSet.{0}} {p : O ⟶ finPointedNerve.{0}} {σ : O _⦋2⦌}
    (h2 : IsActiveOver p (O.δ 2 σ)) (h0 : IsActiveOver p (O.δ 0 σ)) :
    IsActiveOver p (O.δ 1 σ) := by
  rw [IsActiveOver, δ_naturality_apply] at h2 h0 ⊢
  rw [finPointedNerve_δ_one]
  exact isActive_comp h2 h0

theorem isActiveOver_δ_two {O : SSet.{0}} {p : O ⟶ finPointedNerve.{0}} {σ : O _⦋2⦌}
    (h1 : IsActiveOver p (O.δ 1 σ)) : IsActiveOver p (O.δ 2 σ) := by
  rw [IsActiveOver, δ_naturality_apply] at h1 ⊢
  rw [finPointedNerve_δ_one] at h1
  exact isActive_of_comp h1

/-- A map `G : Δ² × K → O^⊗` whose restriction along `d⁰` (the slice arrows) is active and whose
edges `(0 → 1, id_v)` (the legs at vertices) are active has active restriction along `d¹`. -/
theorem active_δ_one {O K : SSet.{0}} {p : O ⟶ finPointedNerve.{0}} (G : Δ[2] ⊗ K ⟶ O)
    (hA : ∀ (t : Δ[1] _⦋1⦌) (k : K _⦋1⦌),
      IsActiveOver p (G.app _ ((stdSimplex.{0}.δ 0 : Δ[1] ⟶ Δ[2]).app _ t, k)))
    (hB : ∀ v : K _⦋0⦌, IsActiveOver p (G.app _ (stdSimplex.edge 2 0 1 (by decide),
      K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v)))
    (t : Δ[1] _⦋1⦌) (k : K _⦋1⦌) :
    IsActiveOver p (G.app _ ((stdSimplex.{0}.δ 1 : Δ[1] ⟶ Δ[2]).app _ t, k)) := by
  have face (j : Fin 3) (τ : Δ[2] _⦋2⦌) (s : K _⦋2⦌) :
      O.δ j (G.app _ (τ, s)) = G.app _ (Δ[2].δ j τ, K.δ j s) :=
    (δ_naturality_apply G j (τ, s)).symm
  have δσ (j : Fin 3) (i : Fin 2) : K.δ j (K.σ i k) =
      K.map (SimplexCategory.δ j ≫ SimplexCategory.σ i).op k := by
    simp only [SimplicialObject.δ, SimplicialObject.σ, op_comp, Functor.map_comp_apply]
  have hid (j : Fin 3) (i : Fin 2)
      (h : (SimplexCategory.δ j ≫ SimplexCategory.σ i : ⦋1⦌ ⟶ ⦋1⦌) = 𝟙 _) :
      K.δ j (K.σ i k) = k := by
    rw [δσ, h, op_id, Functor.map_id_apply]
  have hA' (t : Δ[1] _⦋1⦌) (τ : Δ[2] _⦋1⦌)
      (h : (stdSimplex.{0}.δ 0 : Δ[1] ⟶ Δ[2]).app _ t = τ) : IsActiveOver p (G.app _ (τ, k)) := by
    rw [← h]
    exact hA t k
  have h11 := hA' (stdSimplex.edge 1 0 0 (by decide)) (stdSimplex.edge 2 1 1 (by decide))
    (by decide)
  have h12 := hA' (stdSimplex.edge 1 0 1 (by decide)) (stdSimplex.edge 2 1 2 (by decide))
    (by decide)
  have h22 := hA' (stdSimplex.edge 1 1 1 (by decide)) (stdSimplex.edge 2 2 2 (by decide))
    (by decide)
  have hleg : IsActiveOver p (G.app _ (stdSimplex.edge 2 0 1 (by decide), K.δ 2 (K.σ 0 k))) := by
    rw [δσ, show (SimplexCategory.δ 2 ≫ SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋1⦌) =
      SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1 by decide, op_comp,
      Functor.map_comp_apply]
    exact hB _
  have h01 : IsActiveOver p (G.app _ (stdSimplex.edge 2 0 1 (by decide), k)) := by
    have := isActiveOver_δ_one (p := p)
      (σ := G.app _ (stdSimplex.triangle 0 1 1 (by decide) (by decide), K.σ 0 k))
    rw [face, face, face, hid 0 0 (by decide), hid 1 0 (by decide),
      show Δ[2].δ 0 (stdSimplex.triangle 0 1 1 (by decide) (by decide)) =
        stdSimplex.edge 2 1 1 (by decide) by decide,
      show Δ[2].δ 1 (stdSimplex.triangle 0 1 1 (by decide) (by decide)) =
        stdSimplex.edge 2 0 1 (by decide) by decide,
      show Δ[2].δ 2 (stdSimplex.triangle 0 1 1 (by decide) (by decide)) =
        stdSimplex.edge 2 0 1 (by decide) by decide] at this
    exact this hleg h11
  have h00 : IsActiveOver p (G.app _ (stdSimplex.edge 2 0 0 (by decide), k)) := by
    have := isActiveOver_δ_two (p := p)
      (σ := G.app _ (stdSimplex.triangle 0 0 1 (by decide) (by decide), K.σ 1 k))
    rw [face, face, hid 1 1 (by decide), hid 2 1 (by decide),
      show Δ[2].δ 1 (stdSimplex.triangle 0 0 1 (by decide) (by decide)) =
        stdSimplex.edge 2 0 1 (by decide) by decide,
      show Δ[2].δ 2 (stdSimplex.triangle 0 0 1 (by decide) (by decide)) =
        stdSimplex.edge 2 0 0 (by decide) by decide] at this
    exact this h01
  have h02 : IsActiveOver p (G.app _ (stdSimplex.edge 2 0 2 (by decide), k)) := by
    have := isActiveOver_δ_one (p := p)
      (σ := G.app _ (stdSimplex.triangle 0 1 2 (by decide) (by decide), K.σ 0 k))
    rw [face, face, face, hid 0 0 (by decide), hid 1 0 (by decide),
      show Δ[2].δ 0 (stdSimplex.triangle 0 1 2 (by decide) (by decide)) =
        stdSimplex.edge 2 1 2 (by decide) by decide,
      show Δ[2].δ 1 (stdSimplex.triangle 0 1 2 (by decide) (by decide)) =
        stdSimplex.edge 2 0 2 (by decide) by decide,
      show Δ[2].δ 2 (stdSimplex.triangle 0 1 2 (by decide) (by decide)) =
        stdSimplex.edge 2 0 1 (by decide) by decide] at this
    exact this hleg h12
  obtain ⟨a, b, hab, rfl⟩ : ∃ (a b : Fin 2) (hab : a ≤ b), t = stdSimplex.edge 1 a b hab :=
    ⟨t 0, t 1, stdSimplex.monotone_apply t (by decide : (0 : Fin 2) ≤ 1),
      SSet.stdSimplex.ext _ _ (fun j => by fin_cases j <;> rfl)⟩
  fin_cases a <;> fin_cases b
  · change IsActiveOver p (G.app _ ((stdSimplex.{0}.δ 1 : Δ[1] ⟶ Δ[2]).app _
      (stdSimplex.edge 1 0 0 (by decide)), k))
    rwa [show (stdSimplex.{0}.δ 1 : Δ[1] ⟶ Δ[2]).app (op ⦋1⦌) (stdSimplex.edge 1 0 0 (by decide)) =
      stdSimplex.edge 2 0 0 (by decide) by decide]
  · change IsActiveOver p (G.app _ ((stdSimplex.{0}.δ 1 : Δ[1] ⟶ Δ[2]).app _
      (stdSimplex.edge 1 0 1 (by decide)), k))
    rwa [show (stdSimplex.{0}.δ 1 : Δ[1] ⟶ Δ[2]).app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (by decide)) =
      stdSimplex.edge 2 0 2 (by decide) by decide]
  · exact absurd hab (by decide)
  · change IsActiveOver p (G.app _ ((stdSimplex.{0}.δ 1 : Δ[1] ⟶ Δ[2]).app _
      (stdSimplex.edge 1 1 1 (by decide)), k))
    rwa [show (stdSimplex.{0}.δ 1 : Δ[1] ⟶ Δ[2]).app (op ⦋1⦌) (stdSimplex.edge 1 1 1 (by decide)) =
      stdSimplex.edge 2 2 2 (by decide) by decide]

/-- The edge of `O` named by the vertex `f(y)` of `Fun(Δ¹, O)` is `uncurry f` at `(0 → 1, id_y)`. -/
theorem edgeOfArrowVertex_app {Y X : SSet.{0}} (f : Y ⟶ (ihom Δ[1]).obj X) (y : Y _⦋0⦌) :
    edgeOfArrowVertex (f.app _ y) = (uncurry f).app _ (stdSimplex.edge 1 0 1 (by decide),
      Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) := by
  rw [edgeOfArrowVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left, ← Category.assoc,
    lift_whiskerLeft, yonedaEquiv_comp]
  congr 1
  refine Prod.ext ?_ ?_
  · change SSet.yonedaEquiv (𝟙 Δ[1]) = stdSimplex.edge 1 0 1 (by decide)
    decide
  · change Y.map (stdSimplex.objEquiv.{0} _).op y = _
    congr 2

/-- Maps into `Fun(Δ⁰, X)` are determined by evaluation at the vertex. -/
theorem ihom_zero_ext {Y X : SSet.{0}} {f g : Y ⟶ (ihom Δ[0]).obj X}
    (h : f ≫ evalAt X (stdSimplex.obj₀Equiv.symm 0) = g ≫ evalAt X (stdSimplex.obj₀Equiv.symm 0)) :
    f = g := by
  have e (φ : Y ⟶ (ihom Δ[0]).obj X) :
      uncurry φ = snd _ _ ≫ φ ≫ evalAt X (stdSimplex.obj₀Equiv.symm 0) := by
    have h1 : snd Δ[0] Y ≫ φ ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) = Δ[0] ◁ φ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [uncurry_eq, ← h1, evalAt]
    simp only [Category.assoc]
  rw [← curry_uncurry f, ← curry_uncurry g, e f, e g, h]

/-- The components of the constant homotopy are degenerate, hence equivalences. -/
theorem isEquivalenceEdge_fst {X : SSet.{0}} (x : X _⦋0⦌) :
    IsEquivalenceEdge (natTransComponent (fst X Δ[1]) x) := by
  have h : natTransComponent (fst X Δ[1]) x = X.map (SimplexCategory.σ 0).op x := by
    rw [natTransComponent, lift_fst]
    exact congrArg (fun g => X.map (Quiver.Hom.op g) x) (Subsingleton.elim _ _)
  rw [h]
  exact EnvelopeSanity.isEquivalenceEdge_degenerate x

theorem push_proj {n : ℕ} (i : Fin n) (a : Fin n → ℕ) : push (FinPointed.proj n i) a 0 = a i := by
  simp [push, FinPointed.proj, EnvelopeSanity.toFun_ofPartial]

end EnvelopeSanity.Prep

namespace EnvelopeSanity.Prep

/-- The coCartesian transport of `(ℕ, +)^⊗` along `f : ⟨m⟩ → ⟨n⟩`: `a ↦ (a ⟶ push f a)`. -/
def transport {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) :
    CocartesianTransport natProj f where
  htpy := lift (fst _ _ ≫ fiberVec m) (snd _ _) ≫ transHom f
  over := by
    have h (a : Fin m → ℕ) : SSet.yonedaEquiv.symm (edgeOf (pushHom f a)) ≫ natProj =
        SSet.yonedaEquiv.symm (finStarEdge f) := by
      rw [yonedaEquiv_symm_comp, edgeOf_proj]
      rfl
    ext k x
    exact congrArg (fun g => g.app k ((snd _ Δ[1]).app k x)) (h _)
  zero := by
    ext k u
    exact (edgeOf_app_const (A := fiber natProj (finStarVertex.{0} m))
      (pushHom f (fiberVecFun k u)) k u 0).trans (fiber_fst k u).symm
  cocartesian _ := isCocartesianEdge_elemProj _

/-- A coCartesian transport in `(ℕ, +)^⊗` along the active fold `⟨2⟩ → ⟨1⟩`: addition
`(a, b) ↦ a + b`, with coCartesian components.
Catalogue: qt-not-canonical-tensor-product-diagram-on-powers-of-a-symmetric-mo. -/
def transport_prepWitness : CocartesianTransport natProj (FinPointed.fold 2) :=
  transport (FinPointed.fold 2)

/-- The tensor diagram `ℕ² ← (ℕ, +)^⊗_⟨2⟩ → ℕ` of `(ℕ, +)^⊗`: the two projections and
addition.
Catalogue: qt-not-canonical-tensor-product-diagram-on-powers-of-a-symmetric-mo. -/
def tensorDiagram_prepWitness : TensorDiagram natProj 2 where
  restrict i := transport (FinPointed.proj 2 i)
  multiply := transport (FinPointed.fold 2)

section Kappa

open FinPointed

/-- The subset `S` (`i = 0`) or `T` (`i = 1`) of an object of `J`. -/
def legSet (x : BinaryCover) (i : Fin 2) : Set (Option (Fin x.n)) := if i = 0 then x.S else x.T

theorem restrictsInert_legSet {x y : BinaryCover} (f : x ⟶ y) (i : Fin 2) :
    RestrictsInert f.1 (legSet x i) (legSet y i) := by
  fin_cases i
  exacts [f.2.1, f.2.2]

theorem base_mem_legSet (x : BinaryCover) (i : Fin 2) : none ∈ legSet x i := by
  fin_cases i
  exacts [x.base_mem_S, x.base_mem_T]

/-- The functor `J → Fin∗`, `(⟨n⟩, S, T) ↦ S` (`i = 0`) or `T` (`i = 1`), skeletally. -/
def side (i : Fin 2) : BinaryCover ⥤ FinPointed where
  obj x := of (subPts (legSet x i)).card
  map f := restr f.1 _ _
  map_id x := incl_cancel ((restr_comp_incl _ (restrictsInert_legSet (𝟙 x) i).1).trans
    (Category.comp_id _)
      |>.trans (Category.id_comp _).symm)
  map_comp {x y z} f g := incl_cancel (by
    rw [restr_comp_incl _ (restrictsInert_legSet (f ≫ g) i).1, Category.assoc,
      restr_comp_incl _ (restrictsInert_legSet g i).1, ← Category.assoc,
      restr_comp_incl _ (restrictsInert_legSet f i).1, Category.assoc]
    rfl)

/-- The functor `J → Fin∗`, `(⟨n⟩, S, T) ↦ ⟨n⟩`. -/
def base : BinaryCover ⥤ FinPointed where
  obj x := of x.n
  map f := f.1

/-- The inclusions `S → ⟨n⟩ ← T`, natural in `J`. -/
def legι (i : Fin 2) : side i ⟶ base where
  app x := incl (legSet x i)
  naturality _ _ f := restr_comp_incl _ (restrictsInert_legSet f i).1

theorem inert_restr {n n' : ℕ} (α : of n ⟶ of n') {S : Set (Option (Fin n))}
    {S' : Set (Option (Fin n'))} (hS : none ∈ S) (h : RestrictsInert α S S') :
    inert (restr α S S') := by
  have hc := restr_comp_incl α h.1
  have key : ∀ b j, (restr α S S').hom.toFun b = some j ↔
      α.hom.toFun ((incl S).hom.toFun b) = some (enum S' j).1 := by
    intro b j
    rw [← (incl_injective S').eq_iff]
    exact Iff.of_eq (congrArg (· = some (enum S' j).1)
      (congrArg (fun φ : of (subPts S).card ⟶ of n' => φ.hom.toFun b) hc))
  intro j
  obtain ⟨i, ⟨hi, hij⟩, hu⟩ := h.2 (enum S' j).1 (mem_subPts.1 (enum S' j).2)
  rw [← range_incl S hS] at hi
  obtain ⟨b, rfl⟩ := hi
  refine ⟨b, (key b j).2 hij, fun b' hb' => incl_injective S ?_⟩
  exact hu _ ⟨(range_incl S hS).le ⟨b', rfl⟩, (key b' j).1 hb'⟩

end Kappa

section KappaMap

open FinPointed

/-- The vertices `0, 1, 2` of `Λ²₂` as the objects `left, right, one` of the walking cospan. -/
def cob (a : Fin 3) : WalkingCospan :=
  match a with
  | ⟨0, _⟩ => WalkingCospan.left
  | ⟨1, _⟩ => WalkingCospan.right
  | _ => WalkingCospan.one

/-- The edges `0 → 2`, `1 → 2` (and identities) of `Λ²₂` in the walking cospan. -/
def cHom (a b : Fin 3) (hab : a ≤ b) (hh : ¬ (a = 0 ∧ b = 1)) : cob a ⟶ cob b :=
  match a, b, hab, hh with
  | ⟨0, _⟩, ⟨0, _⟩, _, _ => 𝟙 _
  | ⟨1, _⟩, ⟨1, _⟩, _, _ => 𝟙 _
  | ⟨2, _⟩, ⟨2, _⟩, _, _ => 𝟙 _
  | ⟨0, _⟩, ⟨2, _⟩, _, _ => WalkingCospan.Hom.inl
  | ⟨1, _⟩, ⟨2, _⟩, _, _ => WalkingCospan.Hom.inr
  | ⟨0, _⟩, ⟨1, _⟩, _, h => absurd ⟨rfl, rfl⟩ h
  | ⟨1, _⟩, ⟨0, _⟩, hle, _ => absurd hle (by simp)
  | ⟨2, _⟩, ⟨0, _⟩, hle, _ => absurd hle (by simp)
  | ⟨2, _⟩, ⟨1, _⟩, hle, _ => absurd hle (by simp)
  | ⟨n + 3, h⟩, _, _, _ => absurd h (by omega)
  | _, ⟨n + 3, h⟩, _, _ => absurd h (by omega)

theorem horn_not_zero_one {k : SimplexCategoryᵒᵖ} (h : (Λ[2, 2] : SSet.{0}).obj k)
    (i j : Fin (k.unop.len + 1)) :
    ¬ ((stdSimplex.objEquiv h.1).toOrderHom i = 0 ∧
      (stdSimplex.objEquiv h.1).toOrderHom j = 1) := by
  rintro ⟨hi, hj⟩
  obtain ⟨l, hl, hr⟩ := (mem_horn_iff_notMem_range h.1 2).1 h.2
  have : l = 0 ∨ l = 1 := by fin_cases l <;> simp_all
  rcases this with rfl | rfl
  exacts [hr ⟨i, hi⟩, hr ⟨j, hj⟩]

/-- A simplex of `Λ²₂` as a simplex of the nerve of the walking cospan. -/
def hornCospan {k : SimplexCategoryᵒᵖ} (h : (Λ[2, 2] : SSet.{0}).obj k) :
    ComposableArrows WalkingCospan k.unop.len where
  obj i := cob ((stdSimplex.objEquiv h.1).toOrderHom i)
  map {i j} φ := cHom _ _ ((stdSimplex.objEquiv h.1).toOrderHom.monotone (leOfHom φ))
    (horn_not_zero_one h i j)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The cospan functor `S → ⟨n⟩ ← T` on `(walking cospan) × J`. -/
def cospanFunctor : WalkingCospan × BinaryCover ⥤ FinPointed :=
  Functor.uncurry.obj (cospan (legι 0) (legι 1))

/-- `Λ²₂ × Q^⊗ → N(Fin∗)`, `(h, x) ↦ (S_x → ⟨n_x⟩ ← T_x)` restricted along `h`. -/
def kappaUncurried : (Λ[2, 2] : SSet.{0}) ⊗ binaryCoverOperad.{0} ⟶ finPointedNerve.{0} where
  app _ := TypeCat.ofHom fun x =>
    ULift.up ((hornCospan x.1).prod' x.2.down ⋙ cospanFunctor)
  naturality _ _ _ := rfl

theorem kappa_cone (k : SimplexCategoryᵒᵖ) (x : binaryCoverOperad.{0}.obj k) :
    (lift (const hornConePoint) (𝟙 _) ≫ kappaUncurried).app k x =
      binaryCoverOperad.proj.app k x := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  dsimp only
  exact Category.id_comp _

/-- The evident `κ : Q^⊗ → Fun(Λ²₂, N(Fin∗))`: `(⟨n⟩, S, T) ↦ (S → ⟨n⟩ ← T)`, `S, T`
enumerated increasingly. -/
def kappa : CospanPresentation.{0} where
  toFun := curry kappaUncurried
  eval_cone := by
    rw [curry_evalAt]
    ext k x
    exact kappa_cone k x
  leg x i := ⟨_, (legι i).app x, by
    refine (congrArg (fun f : (Λ[2, 2] : SSet.{0}) ⟶ finPointedNerve.{0} =>
      f.app (op ⦋1⦌) (hornLeg i)) (homOfVertex_curry kappaUncurried
        (ULift.up (ComposableArrows.mk₀ x)))).trans ?_
    apply ULift.ext
    fin_cases i
    all_goals
      refine ComposableArrows.ext₁ rfl rfl ?_
      dsimp only
      exact Category.comp_id _, incl_injective _, by
    change Set.range (incl (legSet x i)).hom.toFun = _
    rw [range_incl _ (base_mem_legSet x i)]
    rfl⟩

end KappaMap

/-- The evident `κ : Q^⊗ → Fun(Λ²₂, N(Fin∗))`, `(⟨n⟩, S, T) ↦ (S → ⟨n⟩ ← T)` with `S, T`
enumerated increasingly by the injections `incl`.
Catalogue: qt-con-the-correspondence-q-o-bar-built-from-the-horn. -/
def cospanPresentation_prepWitness : CospanPresentation.{0} := kappa

section Leg

open FinPointed

theorem kappa_src_app (i : Fin 2) (k : SimplexCategoryᵒᵖ) (x : binaryCoverOperad.{0}.obj k) :
    (lift (const ((Λ[2, 2] : SSet.{0}).δ 1 (hornLeg i))) (𝟙 _) ≫ kappaUncurried).app k x =
      ULift.up (x.down ⋙ side i) := by
  apply ULift.ext
  fin_cases i
  all_goals
    refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
    dsimp only
    exact Category.id_comp _

/-- The source `S` (`T`) of the leg `i` of `κ` is the functor `side i`. -/
theorem kappa_src (i : Fin 2) :
    kappa.toFun ≫ (pre (SSet.yonedaEquiv.symm (hornLeg i))).app _ ≫
      evalAt _ (stdSimplex.obj₀Equiv.symm 0) = SSet.uliftFunctor.map (nerveMap (side i)) := by
  rw [pre_evalAt, EnvelopeSanity.yonedaEquiv_symm_hornLeg_zero]
  change curry kappaUncurried ≫ _ = _
  rw [curry_evalAt]
  ext k x
  exact kappa_src_app i k x

variable {O : SSet.{0}} (p : O ⟶ finPointedNerve.{0})

/-- The arrow `X_S → X` (`i = 0`) or `X_T → X` (`i = 1`) of `(X_S → X ← X_T) ∈ Q(O)-bar`. -/
def legArrow (i : Fin 2) : correspondenceOperad kappa p ⟶ (ihom Δ[1]).obj O :=
  pullback.fst _ _ ≫ (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O

/-- The source `X_S` (`X_T`) of the leg. -/
def legSource (i : Fin 2) : correspondenceOperad kappa p ⟶ O :=
  legArrow p i ≫ evalAt O (stdSimplex.obj₀Equiv.symm 0)

theorem legSource_proj (i : Fin 2) :
    legSource p i ≫ p = pullback.snd _ _ ≫ SSet.uliftFunctor.map (nerveMap (side i)) := by
  rw [← kappa_src]
  exact square_pre_evalAt pullback.condition _ _

theorem legArrow_active (i : Fin 2) (w : (correspondenceOperad kappa p) _⦋0⦌) :
    IsActiveOver p (edgeOfArrowVertex ((legArrow p i).app _ w)) := by
  rw [IsActiveOver, edgeOfArrowVertex_map]
  have h1 : legArrow p i ≫ (ihom Δ[1]).map p =
      pullback.snd _ _ ≫ kappa.toFun ≫ (pre (SSet.yonedaEquiv.symm (hornLeg i))).app _ := by
    exact square_pre pullback.condition _
  have h2 : ((ihom Δ[1]).map p).app _ ((legArrow p i).app _ w) =
      ((pre (SSet.yonedaEquiv.symm (hornLeg i))).app finPointedNerve.{0}).app _
        (kappa.toFun.app _ ((pullback.snd _ _ : correspondenceOperad kappa p ⟶ _).app _ w)) :=
    congrArg (fun f => f.app _ w) h1
  rw [h2]
  generalize (pullback.snd _ _ : correspondenceOperad kappa p ⟶ _).app _ w = v
  obtain ⟨v⟩ := v
  have hv0 : v = ComposableArrows.mk₀ (v.obj 0) := ComposableArrows.ext₀ rfl
  obtain ⟨m, ι, he, hinj, -⟩ := kappa.leg (v.obj 0) i
  rw [hv0, show ∀ F : ((ihom Δ[1]).obj finPointedNerve.{0}) _⦋0⦌,
    edgeOfArrowVertex F = SSet.yonedaEquiv (homOfVertex F) from fun _ => rfl,
    EnvelopeSanity.homOfVertex_pre, yonedaEquiv_comp, Equiv.apply_symm_apply, he]
  intro a ha
  exact hinj (ha.trans ι.hom.map_point.symm)

theorem legSource_inert (hp : ∀ e, IsCocartesianEdge p e) (i : Fin 2)
    (w : (correspondenceOperad kappa p) _⦋1⦌) : IsInertOver p ((legSource p i).app _ w) := by
  refine ⟨?_, hp _⟩
  have h2 : p.app _ ((legSource p i).app _ w) =
      (SSet.uliftFunctor.map (nerveMap (side i))).app _
        ((pullback.snd _ _ : correspondenceOperad kappa p ⟶ _).app _ w) :=
    congrArg (fun f => f.app _ w) (legSource_proj p i)
  rw [h2]
  generalize (pullback.snd _ _ : correspondenceOperad kappa p ⟶ _).app _ w = v
  obtain ⟨v⟩ := v
  exact inert_restr _ (base_mem_legSet _ i) (restrictsInert_legSet _ i)

/-- `ι_i : Q(O)-bar → Env_O(Triv(O))^⊗`, `(X_S → X ← X_T) ↦ (X_S → X)` (`i = 0`), for `O^⊗`
whose edges are all coCartesian (the nerve of a discrete opfibration over `Fin∗`). -/
def legRestriction (hp : ∀ e, IsCocartesianEdge p e) (i : Fin 2) :
    LegRestriction kappa p i where
  toHom := pullback.lift
    (Subcomplex.lift (legSource p i) (by
      refine le_sSup (s := Set.ofPred fun A : O.Subcomplex =>
        ∀ s ∈ A.obj (op ⦋1⦌), IsInertOver p s) ?_
      rintro _ ⟨w, rfl⟩
      exact legSource_inert p hp i w))
    (Subcomplex.lift (legArrow p i) (by
      refine le_sSup (s := Set.ofPred fun A : ((ihom Δ[1]).obj O).Subcomplex =>
        ∀ s ∈ A.obj (op ⦋0⦌), IsActiveOver p (edgeOfArrowVertex s)) ?_
      rintro _ ⟨w, rfl⟩
      exact legArrow_active p i w))
    rfl
  restrict := (pullback.lift_snd_assoc _ _ _ _).trans rfl

end Leg

/-- `ι₋ : Q(O)-bar → Env_O(Triv(O))^⊗`, `(X_S → X ← X_T) ↦ (X_S → X)`, for `O^⊗ = (ℕ, +)^⊗` and
the evident `κ`: the restricted maps `S → S'` are inert, the legs active
page.
Catalogue: qt-con-maps-of-operads-q-o-bar-envo-triv-o. -/
def legRestriction_prepWitness : LegRestriction kappa natProj 0 :=
  legRestriction natProj isCocartesianEdge_elemProj 0

section LegTransformation

variable {O : SSet.{0}} (p : O ⟶ finPointedNerve.{0})

/-- The arrow component `(x, a) ↦ (t ↦ X_{max(t, a)})` of `ι_i → δ`, along the leg `i`. -/
def legHtpyArrow (i : Fin 2) : correspondenceOperad kappa p ⊗ Δ[1] ⟶ (ihom Δ[1]).obj O :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ stdSimplex.maxOne) (snd _ _ ≫ fst _ _) ≫
    uncurry (legArrow p i))

theorem legHtpyArrow_zero (i : Fin 2) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ legHtpyArrow p i = legArrow p i := by
  rw [legHtpyArrow]
  refine (curry_natural_left _ _).symm.trans ?_
  conv_rhs => rw [← curry_uncurry (legArrow p i)]
  congr 1
  erw [reassoc_of% (whiskerLeft_lift_const_maxOne (X := correspondenceOperad kappa p)
    (stdSimplex.obj₀Equiv.symm 0))]
  rw [EnvelopeSanity.stdSimplex.maxOne_zero, lift_fst_snd]
  exact Category.id_comp _

theorem legHtpyArrow_one (i : Fin 2) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ legHtpyArrow p i =
      (legArrow p i ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1)) ≫ curry (snd Δ[1] O) := by
  rw [legHtpyArrow]
  refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_natural_left _ _))
  erw [reassoc_of% (whiskerLeft_lift_const_maxOne (X := correspondenceOperad kappa p)
    (stdSimplex.obj₀Equiv.symm 1))]
  rw [EnvelopeSanity.stdSimplex.maxOne_one, whiskerLeft_snd, uncurry_eq]
  simp only [evalAt, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.comp_id]

theorem legHtpyArrow_active (i : Fin 2) (v : (correspondenceOperad kappa p ⊗ Δ[1]) _⦋0⦌) :
    IsActiveOver p (edgeOfArrowVertex ((legHtpyArrow p i).app _ v)) := by
  rcases vertex_eq v with hv | hv <;> rw [hv, ← NatTrans.comp_app_apply]
  · rw [legHtpyArrow_zero]
    exact legArrow_active p i v.1
  · rw [legHtpyArrow_one]
    have hd : selfEnvelope.diagonal p ≫ operadicEnvelope.arrow (𝟙 O) p =
        curry (snd Δ[1] O) := by
      rw [selfEnvelope.diagonal, operadicEnvelope.arrow, pullback.lift_snd_assoc]
      exact Subcomplex.lift_ι _ _
    set x := (legArrow p i ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1)).app _ v.1
    have hm := ((pullback.snd _ _ : selfEnvelope p ⟶ _).app _ ((selfEnvelope.diagonal p).app _ x)).2
    have hx : ((legArrow p i ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1)) ≫
        curry (snd Δ[1] O)).app _ v.1 =
        ((pullback.snd _ _ : selfEnvelope p ⟶ _).app _ ((selfEnvelope.diagonal p).app _ x)).1 :=
      (congrArg (fun f => f.app _ x) hd).symm
    rw [hx]
    exact EnvelopeSanity.of_mem_largestWith (X := (ihom Δ[1]).obj O) (n := 0)
      (R := fun v => IsActiveOver p (edgeOfArrowVertex v)) hm

/-- `ι_i → δ` for the evident `κ` and `O^⊗` whose edges are all coCartesian: at
`(X_S → X ← X_T)` and `a ∈ Δ¹` the active arrow `t ↦ X_{max(t, a)}`. -/
def legTransformation (hp : ∀ e, IsCocartesianEdge p e) (i : Fin 2) :
    LegTransformation (legRestriction p hp i) where
  htpy := pullback.lift (legHtpyArrow p i ≫ evalAt O (stdSimplex.obj₀Equiv.symm 0))
    (Subcomplex.lift (legHtpyArrow p i) (by
      refine le_sSup (s := Set.ofPred fun A : ((ihom Δ[1]).obj O).Subcomplex =>
        ∀ s ∈ A.obj (op ⦋0⦌), IsActiveOver p (edgeOfArrowVertex s)) ?_
      rintro _ ⟨w, rfl⟩
      exact legHtpyArrow_active p i w))
    (by
      rw [Category.comp_id, ← Category.assoc]
      exact congrArg (· ≫ evalAt O _) (Subcomplex.lift_ι _ _).symm)
  arrow_eq := by
    rw [operadicEnvelope.arrow, pullback.lift_snd_assoc]
    exact Subcomplex.lift_ι _ _

end LegTransformation

/-- `ι₋ → δ` for `O^⊗ = (ℕ, +)^⊗` and the evident `κ`: the squares from `(X_S → X)` to
`(X = X)` with arrows `X_{max(t, a)}` (the leg at `a = 0`, `id_X` at `a = 1`).
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
def legTransformation_prepWitness :
    LegTransformation (legRestriction natProj isCocartesianEdge_elemProj 0) :=
  legTransformation natProj isCocartesianEdge_elemProj 0

section SliceLeg

open EnvelopeSanity

variable {O : SSet.{0}} (κ : CospanPresentation.{0}) {p : O ⟶ finPointedNerve.{0}}
  (Z : (activeSubcategory p : SSet.{0}) _⦋0⦌)

/-- The leg `X_S → X` (`i = 0`) or `X_T → X` (`i = 1`) of a point of `K`. -/
def sliceLeg (i : Fin 2) : sliceCorrespondence κ p Z ⟶ (ihom Δ[1]).obj O :=
  (pullback.fst _ _ : sliceCorrespondence κ p Z ⟶ correspondenceOperad κ p) ≫
    (pullback.fst _ _ : correspondenceOperad κ p ⟶ _) ≫
      (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O

/-- The slice arrow `X → Z` of a point of `K`, as an arrow of `O^⊗`. -/
def sliceArrow : sliceCorrespondence κ p Z ⟶ (ihom Δ[1]).obj O :=
  (pullback.snd _ _ : sliceCorrespondence κ p Z ⟶ activeSlice p Z) ≫
    (pullback.fst _ _ : activeSlice p Z ⟶ _) ≫ (ihom Δ[1]).map (activeSubcategory p).ι

theorem hornLeg_one (i : Fin 2) :
    (SSet.yonedaEquiv.symm (hornLeg i)).app _ (stdSimplex.obj₀Equiv.symm 1) =
      (hornConePoint : (Λ[2, 2] : SSet.{0}) _⦋0⦌) := by
  fin_cases i <;> apply Subtype.ext <;> apply SSet.stdSimplex.ext <;> intro j <;>
    fin_cases j <;> rfl

/-- The target of the leg is the source of the slice arrow (the cone point `X`). -/
theorem sliceLeg_evalAt (i : Fin 2) :
    sliceLeg κ Z i ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1) =
      sliceArrow κ Z ≫ evalAt O (stdSimplex.obj₀Equiv.symm 0) := by
  have h1 : (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O ≫
      evalAt O (stdSimplex.obj₀Equiv.symm 1) = evalAt O hornConePoint := by
    rw [pre_evalAt, hornLeg_one]
  have h2 : (ihom Δ[1]).map (activeSubcategory p).ι ≫ evalAt O (stdSimplex.obj₀Equiv.symm 0) =
      evalAt _ (stdSimplex.obj₀Equiv.symm 0) ≫ (activeSubcategory p).ι := evalAt_natural _ _
  have e1 : sliceLeg κ Z i ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1) =
      (pullback.fst _ _ : sliceCorrespondence κ p Z ⟶ correspondenceOperad κ p) ≫
        (pullback.fst _ _ : correspondenceOperad κ p ⟶ _) ≫ evalAt O hornConePoint :=
    (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1)))
  have e2 : sliceArrow κ Z ≫ evalAt O (stdSimplex.obj₀Equiv.symm 0) =
      (pullback.snd _ _ : sliceCorrespondence κ p Z ⟶ activeSlice p Z) ≫
        (pullback.fst _ _ : activeSlice p Z ⟶ _) ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 0) ≫
          (activeSubcategory p).ι :=
    (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))
  rw [e1, e2]
  exact pullback.condition

theorem sliceLeg_compat (i : Fin 2) :
    sliceLeg κ Z i ≫ (pre (stdSimplex.{0}.δ 0)).app O =
      sliceArrow κ Z ≫ (pre (stdSimplex.{0}.δ 1)).app O := by
  apply ihom_zero_ext
  rw [Category.assoc, Category.assoc, pre_evalAt, pre_evalAt,
    show (stdSimplex.{0}.δ 0 : Δ[0] ⟶ Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.obj₀Equiv.symm 1 by decide,
    show (stdSimplex.{0}.δ 1 : Δ[0] ⟶ Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.obj₀Equiv.symm 0 by decide]
  exact sliceLeg_evalAt κ Z i

/-- The horn `Λ²₁ → Fun(K, O^⊗)` with edges the legs `X_S → X` and the slice arrows `X → Z`. -/
def sliceHorn (i : Fin 2) : (Λ[2, 1] : SSet.{0}) ⟶ (ihom (sliceCorrespondence κ p Z)).obj O :=
  horn₂₁.isPushout.desc (swapHom (sliceLeg κ Z i)) (swapHom (sliceArrow κ Z)) (by
    rw [← swapHom_comp, ← swapHom_comp, sliceLeg_compat])

theorem exists_sliceFiller [Quasicategory O] (i : Fin 2) :
    ∃ σ : Δ[2] ⟶ (ihom (sliceCorrespondence κ p Z)).obj O, sliceHorn κ Z i = Λ[2, 1].ι ≫ σ :=
  Quasicategory.hornFilling (by decide) (by decide) _

/-- The 2-simplices `X_S → X → Z` over `K`: a filler of `sliceHorn`, transposed. -/
def sliceWitness [Quasicategory O] (i : Fin 2) :
    sliceCorrespondence κ p Z ⟶ (ihom Δ[2]).obj O :=
  swapHom (exists_sliceFiller κ Z i).choose

theorem sliceWitness_face [Quasicategory O] (i : Fin 2) (j : Fin 3) (hj : j ≠ 1) :
    sliceWitness κ Z i ≫ (pre (stdSimplex.{0}.δ j)).app O =
      swapHom (horn.ι 1 j hj ≫ sliceHorn κ Z i) := by
  rw [sliceWitness, ← swapHom_precomp]
  exact congrArg swapHom ((horn.ι_ι_assoc _ _ _ _).symm.trans
    (congrArg (horn.ι 1 j hj ≫ ·) (exists_sliceFiller κ Z i).choose_spec.symm))

@[reassoc]
theorem sliceWitness_leg [Quasicategory O] (i : Fin 2) :
    sliceWitness κ Z i ≫ (pre (stdSimplex.{0}.δ 2)).app O = sliceLeg κ Z i := by
  rw [sliceWitness_face κ Z i 2 (by decide)]
  exact (congrArg swapHom (horn₂₁.isPushout.inl_desc _ _ _)).trans (swapHom_swapHom _)

@[reassoc]
theorem sliceWitness_slice [Quasicategory O] (i : Fin 2) :
    sliceWitness κ Z i ≫ (pre (stdSimplex.{0}.δ 0)).app O = sliceArrow κ Z := by
  rw [sliceWitness_face κ Z i 0 (by decide)]
  exact (congrArg swapHom (horn₂₁.isPushout.inr_desc _ _ _)).trans (swapHom_swapHom _)

/-- The composite `X_S → Z` over `K`, the face `d₁` of the witness. -/
def sliceComposite [Quasicategory O] (i : Fin 2) :
    sliceCorrespondence κ p Z ⟶ (ihom Δ[1]).obj O :=
  sliceWitness κ Z i ≫ (pre (stdSimplex.{0}.δ 1)).app O

theorem sliceComposite_active [Quasicategory O] {i : Fin 2} (ι : LegRestriction κ p i) :
    ∀ s ∈ (Subcomplex.range (uncurry (sliceComposite κ Z i))).obj (op ⦋1⦌), IsActiveOver p s := by
  rintro _ ⟨⟨t, k⟩, rfl⟩
  have hc : uncurry (sliceComposite κ Z i) = stdSimplex.δ 1 ▷ _ ≫ uncurry (sliceWitness κ Z i) := by
    rw [sliceComposite, uncurry_pre_app]
  rw [hc]
  show IsActiveOver p ((uncurry (sliceWitness κ Z i)).app _
    ((stdSimplex.{0}.δ 1 : Δ[1] ⟶ Δ[2]).app _ t, k))
  refine active_δ_one (p := p) _ (fun t k => ?_) (fun v => ?_) t k
  · have h : stdSimplex.δ 0 ▷ _ ≫ uncurry (sliceWitness κ Z i) =
        uncurry (pullback.snd _ _ ≫ pullback.fst _ _) ≫ (activeSubcategory p).ι := by
      rw [← uncurry_pre_app, sliceWitness_slice, sliceArrow, ← uncurry_natural_right]
      exact congrArg uncurry (Category.assoc _ _ _).symm
    have e : (uncurry (sliceWitness κ Z i)).app _ ((stdSimplex.{0}.δ 0 : Δ[1] ⟶ Δ[2]).app _ t, k) =
        (uncurry (pullback.snd _ _ ≫ pullback.fst _ _) ≫ (activeSubcategory p).ι).app _ (t, k) := by
      rw [← h]
      rfl
    rw [e]
    exact of_mem_largestWith (R := IsActiveOver p) (Subtype.property _)
  · have h : stdSimplex.δ 2 ▷ _ ≫ uncurry (sliceWitness κ Z i) = uncurry (sliceLeg κ Z i) := by
      rw [← uncurry_pre_app, sliceWitness_leg]
    have hl : sliceLeg κ Z i = pullback.fst _ _ ≫ ι.toHom ≫ operadicEnvelope.arrow _ p :=
      congrArg (pullback.fst _ _ ≫ ·) ι.restrict.symm
    have e : (uncurry (sliceWitness κ Z i)).app _ (stdSimplex.edge 2 0 1 (by decide),
        (sliceCorrespondence κ p Z).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) =
        edgeOfArrowVertex ((sliceLeg κ Z i).app _ v) := by
      rw [edgeOfArrowVertex_app, ← h]
      change _ = (uncurry (sliceWitness κ Z i)).app _
        ((stdSimplex.{0}.δ 2 : Δ[1] ⟶ Δ[2]).app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (by decide)),
          (sliceCorrespondence κ p Z).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v)
      rw [show (stdSimplex.{0}.δ 2 : Δ[1] ⟶ Δ[2]).app (op ⦋1⦌)
        (stdSimplex.edge 1 0 1 (by decide)) = stdSimplex.edge 2 0 1 (by decide) by decide]
    rw [e, hl]
    exact of_mem_largestWith (R := fun v => IsActiveOver p (edgeOfArrowVertex v))
      ((pullback.snd _ _ : trivialEnvelope p ⟶ _).app _ (ι.toHom.app _
        ((pullback.fst _ _ : sliceCorrespondence κ p Z ⟶ _).app _ v))).2

/-- The composite `X_S → Z` as an arrow of `O^act`. -/
def sliceCompositeAct [Quasicategory O] {i : Fin 2} (ι : LegRestriction κ p i) :
    sliceCorrespondence κ p Z ⟶ (ihom Δ[1]).obj (activeSubcategory p : SSet.{0}) :=
  curry (Subcomplex.lift (uncurry (sliceComposite κ Z i)) (by
    refine le_sSup (s := Set.ofPred fun A : O.Subcomplex =>
      ∀ s ∈ A.obj (op ⦋1⦌), IsActiveOver p s) ?_
    exact sliceComposite_active κ Z ι))

theorem sliceCompositeAct_ι [Quasicategory O] {i : Fin 2} (ι : LegRestriction κ p i) :
    sliceCompositeAct κ Z ι ≫ (ihom Δ[1]).map (activeSubcategory p).ι = sliceComposite κ Z i := by
  rw [sliceCompositeAct, ← curry_natural_right, curry_eq_iff]
  exact Subcomplex.lift_ι _ _

theorem sliceComposite_evalAt [Quasicategory O] (i : Fin 2) (c c' : Fin 2)
    (j : Fin 3) (h : (stdSimplex.{0}.δ 1 : Δ[1] ⟶ Δ[2]).app _ (stdSimplex.obj₀Equiv.symm c) =
      (stdSimplex.{0}.δ j : Δ[1] ⟶ Δ[2]).app _ (stdSimplex.obj₀Equiv.symm c')) :
    sliceComposite κ Z i ≫ evalAt O (stdSimplex.obj₀Equiv.symm c) =
      sliceWitness κ Z i ≫ (pre (stdSimplex.{0}.δ j)).app O ≫
        evalAt O (stdSimplex.obj₀Equiv.symm c') := by
  rw [sliceComposite, Category.assoc, pre_evalAt, pre_evalAt]
  exact congrArg (fun v => sliceWitness κ Z i ≫ evalAt O v) h

theorem sliceCompositeAct_source [Quasicategory O] {i : Fin 2} (ι : LegRestriction κ p i) :
    sliceCompositeAct κ Z ι ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 0) ≫ (activeSubcategory p).ι =
      sliceLeg κ Z i ≫ evalAt O (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← evalAt_natural, ← Category.assoc, sliceCompositeAct_ι,
    sliceComposite_evalAt κ Z i 0 0 2 (by decide), sliceWitness_leg_assoc]

theorem sliceCompositeAct_target [Quasicategory O] {i : Fin 2} (ι : LegRestriction κ p i) :
    sliceCompositeAct κ Z ι ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 1) ≫ (activeSubcategory p).ι =
      sliceArrow κ Z ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1) := by
  rw [← evalAt_natural, ← Category.assoc, sliceCompositeAct_ι,
    sliceComposite_evalAt κ Z i 1 1 0 (by decide), sliceWitness_slice_assoc]

/-- The target of the slice arrow is `Z`. -/
theorem sliceArrow_evalAt_one :
    sliceArrow κ Z ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1) =
      stdSimplex.isTerminalObj₀.from _ ≫ const Z ≫ (activeSubcategory p).ι := by
  have h2 : (ihom Δ[1]).map (activeSubcategory p).ι ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1) =
      evalAt _ (stdSimplex.obj₀Equiv.symm 1) ≫ (activeSubcategory p).ι := evalAt_natural _ _
  have e2 : sliceArrow κ Z ≫ evalAt O (stdSimplex.obj₀Equiv.symm 1) =
      (pullback.snd _ _ : sliceCorrespondence κ p Z ⟶ activeSlice p Z) ≫
        ((pullback.fst _ _ : activeSlice p Z ⟶ _) ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 1)) ≫
          (activeSubcategory p).ι :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))
  have ht : (pullback.snd _ _ : sliceCorrespondence κ p Z ⟶ activeSlice p Z) ≫ pullback.snd _ _ =
      stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e2]
  exact (congrArg (fun φ => (pullback.snd _ _ : sliceCorrespondence κ p Z ⟶ activeSlice p Z) ≫
    φ ≫ (activeSubcategory p).ι) (activeSlice.target p Z)).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ht)))

/-- `ρ_i : K → L` for a quasi-category `O^⊗`: the `Triv(O)^⊗`-component of `ι_i`, the slice
component the face `d₁` (`X_S → Z`) of a filler of the horn (leg, slice arrow) in `Fun(K, O^⊗)`. -/
def sliceLegRestriction [Quasicategory O] {i : Fin 2} (ι : LegRestriction κ p i) :
    SliceLegRestriction ι Z where
  toHom := pullback.lift
    ((pullback.fst _ _ : sliceCorrespondence κ p Z ⟶ correspondenceOperad κ p) ≫ ι.toHom ≫
      pullback.fst _ _)
    (pullback.lift (sliceCompositeAct κ Z ι) (stdSimplex.isTerminalObj₀.from _) (by
      rw [← cancel_mono (activeSubcategory p).ι]
      simp only [Category.assoc]
      rw [sliceCompositeAct_target, sliceArrow_evalAt_one]))
    (by
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (LegRestriction.fst_trivialSuboperad ι))).trans ?_)).trans
        ((pullback.lift_fst_assoc _ _ _ _).trans (sliceCompositeAct_source κ Z ι)).symm
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm)
  fst_eq := pullback.lift_fst _ _ _
  witness := sliceWitness κ Z i
  witness_leg := sliceWitness_leg κ Z i
  witness_slice := sliceWitness_slice κ Z i
  witness_comp := (sliceCompositeAct_ι κ Z ι).symm.trans
    ((pullback.lift_fst_assoc _ _ _ _).symm.trans (pullback.lift_snd_assoc _ _ _ _).symm)

end SliceLeg

/-- The object `Z = (1, 2)` of `(ℕ, +)^⊗` over `⟨2⟩`, a vertex of `O^act` (identities are
active). -/
def pairVertex : (activeSubcategory natProj : SSet.{0}) _⦋0⦌ :=
  ⟨constSimplex (pairObj 1 2) (op ⦋0⦌), by
    unfold activeSubcategory Subcomplex.largestWith
    rw [Subfunctor.sSup_obj]
    simp only [Set.sSup_eq_sUnion, Set.sUnion_image, Set.mem_iUnion]
    refine ⟨Subcomplex.ofSimplex (constSimplex (pairObj 1 2) (op ⦋0⦌)), fun s hs => ?_, ?_⟩
    · obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ s).1 hs
      intro i h
      exact h
    · exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, by simp⟩⟩

/-- `ρ₋ : K → L` for `O^⊗ = (ℕ, +)^⊗`, the evident `κ` and `Z = (1, 2)` over `⟨2⟩`: at
`(X_S → X ← X_T, X → Z)` the composite `X_S → Z`, witnessed by a 2-simplex `X_S → X → Z` of
`N(∫ HN)` filling the inner horn.
Catalogue: qt-con-the-functors-and-the-fiber-products-k-l-attached-to-a-point. -/
def sliceLeg_prepWitness : SliceLegRestriction legRestriction_prepWitness pairVertex :=
  sliceLegRestriction kappa pairVertex legRestriction_prepWitness

/-- The fibre inclusion `ℕᵐ → (ℕ, +)^⊗_⟨m⟩`: the constant simplex at `a` over `⟨m⟩`. -/
def vecFiber (m : ℕ) : vecConst m ⟶ fiber natProj (finStarVertex.{0} m) :=
  pullback.lift
    { app := fun k => TypeCat.ofHom fun a => constSimplex (elt m a) k
      naturality := fun _ _ _ => rfl }
    (stdSimplex.isTerminalObj₀.from _) (by
      ext k a
      apply ULift.ext
      exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => rfl))

theorem vecFiber_fst (m : ℕ) : vecFiber m ≫ pullback.fst _ _ =
    { app := fun k => TypeCat.ofHom fun a => constSimplex (elt m a) k
      naturality := fun _ _ _ => rfl } :=
  pullback.lift_fst _ _ _

theorem fiberVecFun_eq {m : ℕ} {k : SimplexCategoryᵒᵖ}
    (u : (fiber natProj (finStarVertex.{0} m)).obj k) (a : Fin m → ℕ)
    (h : (pullback.fst _ _ : fiber natProj (finStarVertex.{0} m) ⟶ _).app k u =
      constSimplex (elt m a) k) : fiberVecFun k u = a := by
  have h2 : (⟨FinPointed.of m, fiberVecFun k u⟩ : natGamma.Elements) = elt m a :=
    congrArg (fun x : natTotal.obj k => x.down.obj 0) ((fiber_fst k u).symm.trans h)
  exact eq_of_heq (Sigma.mk.inj h2).2

theorem vecFiber_fiberVec (m : ℕ) : vecFiber m ≫ fiberVec m = 𝟙 _ := by
  ext k a
  exact fiberVecFun_eq _ a (congrArg (fun f : vecConst m ⟶ natTotal => f.app k a) (vecFiber_fst m))

theorem fiberVec_vecFiber (m : ℕ) : fiberVec m ≫ vecFiber m = 𝟙 _ := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  ext k u
  rw [Category.assoc, vecFiber, pullback.lift_fst, Category.id_comp]
  exact (fiber_fst k u).symm

/-- `(ℕ, +)^⊗_⟨m⟩ ≅ ℕᵐ`: the fibre is discrete. -/
def fiberIso (m : ℕ) : fiber natProj (finStarVertex.{0} m) ≅ vecConst m where
  hom := fiberVec m
  inv := vecFiber m
  hom_inv_id := fiberVec_vecFiber m
  inv_hom_id := vecFiber_fiberVec m

theorem fiberVecFun_pushforward {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n)
    (k : SimplexCategoryᵒᵖ) (u : (fiber natProj (finStarVertex.{0} m)).obj k) :
    fiberVecFun k ((transport f).pushforward.app k u) = push f (fiberVecFun k u) := by
  refine fiberVecFun_eq _ _ ?_
  have h0 : (transport f).pushforward ≫ pullback.fst _ _ =
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ (transport f).htpy :=
    pullback.lift_fst _ _ _
  have h1 := congrArg (fun g : fiber natProj (finStarVertex.{0} m) ⟶ natTotal => g.app k u) h0
  refine h1.trans ?_
  exact edgeOf_app_const (A := fiber natProj (finStarVertex.{0} m))
    (pushHom f (fiberVecFun k u)) k u 1

/-- `∏ᵢ (ℕ, +)^⊗_⟨1⟩`, the target `V^{n}` of `V_{⟨n⟩} → V^{n}`. -/
abbrev PowFib (n : ℕ) : SSet.{0} := ∏ᶜ fun _ : Fin n => fiber natProj (finStarVertex.{0} 1)

/-- The projection `V^{n} → V`. -/
abbrev powπ {n : ℕ} (j : Fin n) : PowFib n ⟶ fiber natProj (finStarVertex.{0} 1) :=
  Pi.π (fun _ : Fin n => fiber natProj (finStarVertex.{0} 1)) j

/-- The entries `(a₁, …, aₙ)` of a simplex of `∏ᵢ (ℕ, +)^⊗_⟨1⟩`. -/
def powVec (n : ℕ) : PowFib n ⟶ vecConst n where
  app k := TypeCat.ofHom fun x j => fiberVecFun k ((powπ j).app k x) 0
  naturality k k' θ := by
    ext x
    funext j
    change fiberVecFun k' ((powπ j).app k' ((PowFib n).map θ x)) 0 = _
    rw [NatTrans.naturality_apply]
    exact congrFun (NatTrans.naturality_apply (fiberVec 1) θ ((powπ j).app k x)) 0

/-- The tensor diagram `ℕⁿ ← (ℕ, +)^⊗_⟨n⟩ → ℕ` of `(ℕ, +)^⊗`: projections and summation. -/
def tensorDiagram (n : ℕ) : TensorDiagram natProj n where
  restrict i := transport (FinPointed.proj n i)
  multiply := transport (FinPointed.fold n)

theorem toPow_powVec (n : ℕ) : (tensorDiagram n).toPow ≫ powVec n = fiberVec n := by
  ext k u
  funext j
  change fiberVecFun k ((powπ j).app k ((tensorDiagram n).toPow.app k u)) 0 = _
  rw [← NatTrans.comp_app_apply, TensorDiagram.toPow, Pi.lift_π]
  exact (congrFun (fiberVecFun_pushforward _ k u) 0).trans (push_proj j _)

/-- The inverse `ℕⁿ → (ℕ, +)^⊗_⟨n⟩` of `V_{⟨n⟩} → V^{n}`, `(a₁, …, aₙ) ↦ (a₁, …, aₙ)`. -/
def powInv (n : ℕ) : PowFib n ⟶ fiber natProj (finStarVertex.{0} n) :=
  powVec n ≫ vecFiber n

theorem toPow_powInv (n : ℕ) : (tensorDiagram n).toPow ≫ powInv n = 𝟙 _ := by
  rw [powInv, ← Category.assoc, toPow_powVec, fiberVec_vecFiber]

theorem powInv_toPow (n : ℕ) : powInv n ≫ (tensorDiagram n).toPow = 𝟙 _ := by
  refine Pi.hom_ext _ _ fun i => ?_
  rw [Category.assoc, TensorDiagram.toPow, Pi.lift_π, Category.id_comp,
    ← cancel_mono (fiberIso 1).hom]
  ext k x
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change fiberVecFun k ((transport _).pushforward.app k ((powInv n).app k x)) 0 = _
  rw [fiberVecFun_pushforward, push_proj]
  have h := congrArg (fun g => g.app k ((powVec n).app k x)) (vecFiber_fiberVec n)
  exact congrFun h i

/-- The homotopy inverse of `(ℕ, +)^⊗_⟨n⟩ → ∏ (ℕ, +)^⊗_⟨1⟩`: the fibres are discrete, so
`V_{⟨n⟩} ≃ V^{n}` is an isomorphism and the (co)unit homotopies are constant. -/
def powInverse (n : ℕ) : (tensorDiagram n).PowInverse where
  inv := powInv n
  unit := fst _ _
  unit_zero := lift_fst _ _
  unit_one := (lift_fst _ _).trans (toPow_powInv n).symm
  unit_iso := isEquivalenceEdge_fst
  counit := fst _ _
  counit_zero := lift_fst _ _
  counit_one := (lift_fst _ _).trans (powInv_toPow n).symm
  counit_iso := isEquivalenceEdge_fst

/-- The inverse of `(ℕ, +)^⊗_⟨2⟩ → ℕ × ℕ` (the two projections), so that `⊗ : ℕ × ℕ → ℕ` is
addition: `ℕ² ≃ (ℕ, +)^⊗_⟨2⟩` with constant (co)unit homotopies.
Catalogue: qt-not-canonical-tensor-product-diagram-on-powers-of-a-symmetric-mo. -/
def powInverse_prepWitness : TensorDiagram.PowInverse (tensorDiagram 2) := powInverse 2

end EnvelopeSanity.Prep

namespace EnvelopeSanity

/-- `δ : Q(O)-bar → Env_O(O)^⊗` lies over the cone point: `(X_S → X ← X_T) ↦ (X, id_X)` has
`O^⊗`-component `X`. Catches a `δ` built at the source `X_S` (or `X_T`) of a leg instead.
Catalogue: qt-con-the-envelope-envo-o-the-morphism-and-the-induced-natural-map. -/
theorem correspondenceOperad.diagonal_proj {O : SSet.{u}} (κ : CospanPresentation.{u})
    (p : O ⟶ finPointedNerve.{u}) :
    correspondenceOperad.diagonal κ p ≫ operadicEnvelope.proj (𝟙 O) p =
      correspondenceOperad.conePoint κ p := by
  rw [correspondenceOperad.diagonal, Category.assoc, selfEnvelope.diagonal_proj,
    Category.comp_id]

end EnvelopeSanity
