import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.AlgebraicTopology.Operad.Assoc
import Canon.AlgebraicTopology.Operad.Monad
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Canon.Models.NatGammaTensor
import Canon.AlgebraicTopology.Quasicategory.Operad.Envelope
import Canon.Lemmas.SSet.ArrowVertex
import Canon.Lemmas.SSet.ArrowTriangle
import Canon.Lemmas.SSet.NerveCocartesianLift
import Canon.Lemmas.SSet.NerveCocartesianEdge
import Canon.Lemmas.SSet.VertexFullSubcomplex
import Canon.Lemmas.SSet.HornStdSimplex
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.HT.Witnesses.AlgebraicTopology.Spectrum.Tate.Diagonal
import Canon.Lemmas.InfinityCat.FinPointedArrowsFibration

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet HomotopicalAlgebra

noncomputable section

namespace SymmetricMonoidalBasicSanity

/-- Every edge is `𝟙`-coCartesian. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- The `n`-simplices of `largestWith X n R` satisfy `R`. -/
theorem of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {s : X _⦋n⦌}
    (h : s ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R s := by
  rw [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at h
  obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h
  exact hA s hs

/-- The empty simplicial set over `N(Fin∗)`. -/
abbrev emptyOver : ((⊥ : finPointedNerve.{u}.Subcomplex) : SSet.{u}) ⟶ finPointedNerve.{u} :=
  (⊥ : finPointedNerve.{u}.Subcomplex).ι

/-- The unit symmetric monoidal ∞-category: `𝟙 : N(Fin∗) ⟶ N(Fin∗)` is symmetric
monoidal. -/
theorem isSymmetricMonoidal_id :
    IsSymmetricMonoidalInfinityCategory (𝟙 finPointedNerve.{u}) := by
  refine ⟨⟨MorphismProperty.id_mem _ _,
    fun _ g hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩⟩,
    MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩, ?_, ?_⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
    exact ⟨τ₀, by simpa using h₀, by simp,
      fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
  · intro n c hc
    exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
      ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
        Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm, rfl, isCocartesianEdge_id _⟩⟩

/-- The empty simplicial set over `N(Fin∗)` is not symmetric monoidal: `C^⊗_⟨0⟩` is empty.
-/
theorem not_isSymmetricMonoidal_empty : ¬ IsSymmetricMonoidalInfinityCategory emptyOver.{u} := by
  rintro ⟨-, -, -, -, h⟩
  obtain ⟨x, -⟩ := h 0 Fin.elim0 fun i => i.elim0
  exact x.2

/-- Consequence of the laws (true of every term): a symmetric monoidal ∞-category has an object
over `⟨0⟩` (the empty tensor product). -/
theorem exists_unit {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    (h : IsSymmetricMonoidalInfinityCategory p) : ∃ x, p.app _ x = finStarVertex 0 := by
  obtain ⟨x, -, hx, -⟩ := h.2.2.2.2 0 Fin.elim0 fun i => i.elim0
  exact ⟨x, hx⟩

/-- Consequence of the laws (true of every term): every object `(X, α)` of `Env(O)^⊗` carries
an active map `α` of `Fin∗`. -/
theorem envelope_active {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (x : (symmetricMonoidalEnvelope p) _⦋0⦌) :
    IsActiveOver (𝟙 finPointedNerve.{u}) (edgeOfArrowVertex
      ((pullback.snd p (Subcomplex.ι _ ≫ evalArrow _ 0)).app _ x).1) :=
  of_mem_largestWith (n := 0)
    (R := fun v => IsActiveOver (𝟙 finPointedNerve.{u}) (edgeOfArrowVertex v))
    ((pullback.snd p (Subcomplex.ι _ ≫ evalArrow _ 0)).app _ x).2

/-- Evaluating the constant arrow `id_x` at either end gives back `x`. -/
theorem constArrow_evalArrow (X : SSet.{u}) (i : Fin 2) :
    constArrow X ≫ evalArrow X i = 𝟙 X := by
  rw [evalArrow, comp_lift_assoc, show lift (constArrow X ≫ const (stdSimplex.obj₀Equiv.symm i))
    (constArrow X ≫ 𝟙 _) = lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      (Δ[1] ◁ constArrow X) by simp [constArrow], Category.assoc, constArrow,
    whiskerLeft_curry_ihom_ev_app, lift_snd]

/-- The inclusion `O^⊗ ⟶ Env(O)^⊗`, `X ↦ (X, id)`, lies over `N(Fin∗)`: `incl ≫ proj =
p`. -/
theorem incl_proj {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) :
    symmetricMonoidalEnvelope.incl p ≫ symmetricMonoidalEnvelope.proj p = p := by
  rw [symmetricMonoidalEnvelope.incl, symmetricMonoidalEnvelope.proj]
  erw [pullback.lift_snd_assoc]
  change (p ≫ constArrow _) ≫ evalArrow _ 1 = p
  rw [Category.assoc, constArrow_evalArrow, Category.comp_id]

/-- The envelope of the unit `𝟙 : N(Fin∗) ⟶ N(Fin∗)` has an object over every `⟨n⟩`. -/
theorem exists_envelope_vertex (n : ℕ) :
    ∃ x, (symmetricMonoidalEnvelope.proj (𝟙 finPointedNerve.{u})).app _ x = finStarVertex n :=
  ⟨(symmetricMonoidalEnvelope.incl _).app _ (finStarVertex n), by
    rw [← NatTrans.comp_app_apply, incl_proj]; rfl⟩

/-- Degenerate case: the envelope of the empty simplicial set over `N(Fin∗)` has no objects. -/
theorem envelope_empty (x : (symmetricMonoidalEnvelope emptyOver.{u}) _⦋0⦌) : False :=
  have y : ((⊥ : finPointedNerve.{u}.Subcomplex) : SSet.{u}) _⦋0⦌ :=
    (pullback.fst emptyOver.{u} _).app _ x
  y.2

/-- The morphism `⟨2⟩ → ⟨1⟩` of `Assoc^⊗` over the fold map with the order `σ`.
-/
def foldAss (σ : List (Fin 2)) (hσ : σ.Nodup) (hmem : ∀ i, i ∈ σ) : Ass.Hom 2 1 :=
  ⟨FinPointed.ofPartial fun _ => some 0, fun _ => σ, fun _ => hσ, fun i j => by
    simp only [hmem i, true_iff]; exact congrArg some (Subsingleton.elim _ _)⟩

/-- `Assoc^⊗` is not `Fin∗`: the fold map `⟨2⟩ → ⟨1⟩` has two lifts, `x₁x₂` and
`x₂x₁`. -/
theorem foldAss_ne :
    foldAss [0, 1] (by decide) (by decide) ≠ foldAss [1, 0] (by decide) (by decide) :=
  fun h => by
    have := congrFun (congrArg Ass.Hom.fibre h) 0
    change ([0, 1] : List (Fin 2)) = [1, 0] at this
    exact absurd this (by decide)

/-- The unique `E₁`-algebra in the unit symmetric monoidal ∞-category: `N(Assoc^⊗) ⟶
N(Fin∗)`. -/
theorem isAssociativeAlgebra_assProj :
    IsAssociativeAlgebra (𝟙 finPointedNerve.{u}) assProj :=
  ⟨Category.comp_id _, fun _ he => ⟨he.1, isCocartesianEdge_id _⟩⟩

/-- The constant map at `⟨0⟩` is not an `E₁`-algebra in the unit: it does not lie over
`N(Fin∗)`. -/
theorem not_isAssociativeAlgebra_const :
    ¬ IsAssociativeAlgebra (𝟙 finPointedNerve.{u}) (const (finStarVertex 0)) := by
  rintro ⟨h, -⟩
  have := congrArg (fun g : assNerve.{u} ⟶ finPointedNerve.{u} =>
    ((g.app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ ((1 : ℕ) : Assoc)))).down.obj 0 : ℕ)) h
  change (0 : ℕ) = 1 at this
  omega

/-- `Y` is subterminal: any two maps into `Y` agree. -/
def Subterminal (Y : SSet.{u}) : Prop := ∀ ⦃Z : SSet.{u}⦄ (a b : Z ⟶ Y), a = b

/-- `Δ⁰` is subterminal. -/
theorem sub_point : Subterminal (Δ[0] : SSet.{u}) :=
  fun _ a b => stdSimplex.isTerminalObj₀.hom_ext a b

/-- `Fun(A, Y)` is subterminal if `Y` is. -/
theorem sub_ihom {A Y : SSet.{u}} (hY : Subterminal Y) : Subterminal ((ihom A).obj Y) :=
  fun _ _ _ => uncurry_injective (hY _ _)

/-- A product of subterminal simplicial sets is subterminal. -/
theorem sub_tensor {A B : SSet.{u}} (hA : Subterminal A) (hB : Subterminal B) :
    Subterminal (A ⊗ B) :=
  fun _ _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA _ _) (hB _ _)

/-- A pullback of subterminal simplicial sets is subterminal. -/
theorem sub_pullback {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} (hA : Subterminal A)
    (hB : Subterminal B) : Subterminal (pullback f g) :=
  fun _ _ _ => pullback.hom_ext (hA _ _) (hB _ _)

/-- The constant vertex of `Fun(A, Y)` at a point of `Y`. -/
def ptIhom {A Y : SSet.{u}} (p : Δ[0] ⟶ Y) : Δ[0] ⟶ (ihom A).obj Y :=
  curry (stdSimplex.isTerminalObj₀.from _ ≫ p)

/-- A subterminal simplicial set with a point is trivially fibrant over `Δ⁰`. -/
theorem triv {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    trivialFibrations (toUnit Y) := by
  intro A B i _
  exact ⟨fun {_ _} _ =>
    ⟨⟨⟨stdSimplex.isTerminalObj₀.from B ≫ p, hY _ _, toUnit_unique _ _⟩⟩⟩⟩

/-- Every vertex of a pointed subterminal simplicial set is terminal and initial. -/
theorem terminal_initial {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) (v : Y _⦋0⦌) :
    IsHomTerminal Y v ∧ IsHomInitial Y v := by
  have hs (v w : Y _⦋0⦌) : Subterminal (homSpace Y v w) := by
    unfold homSpace; exact sub_pullback (sub_ihom hY) sub_point
  have pt (v w : Y _⦋0⦌) : Δ[0] ⟶ homSpace Y v w := by
    unfold homSpace; exact pullback.lift (ptIhom p) (𝟙 _) (sub_tensor hY hY _ _)
  exact ⟨fun w => triv (hs w v) (pt w v), fun w => triv (hs v w) (pt v w)⟩

/-- A subterminal simplicial set has at most one simplex in each degree. -/
theorem simplex_eq {X : SSet.{u}} (hX : Subterminal X) {n : ℕ} (a b : X _⦋n⦌) : a = b :=
  yonedaEquiv.symm.injective (hX _ _)

/-- Every vertex of a pointed subterminal simplicial set is a zero object. -/
theorem isZeroVertex_of_subterminal {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    (v : Y _⦋0⦌) : IsZeroVertex Y v :=
  ⟨(terminal_initial hY p v).2, (terminal_initial hY p v).1⟩

/-- Every square of a pointed subterminal simplicial set is a pullback. -/
theorem isPullbackSquare_of_subterminal {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    {x'' x y'' y : Y _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
    {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPullbackSquare τ₁ τ₂ := by
  have hs : Subterminal (coneSpace (hornCospan f g)) :=
    sub_pullback (sub_ihom (sub_ihom hY)) hY
  have pt : Δ[0] ⟶ coneSpace (hornCospan f g) := pullback.lift (ptIhom (ptIhom p)) p
    (sub_tensor (sub_ihom (sub_ihom hY)) (sub_ihom (sub_ihom hY)) _ _)
  exact ⟨yonedaEquiv pt, simplex_eq hY _ _, simplex_eq hY _ _,
    simplex_eq hY _ _, simplex_eq hY _ _, (terminal_initial hs pt _).1⟩

/-- Every square of a pointed subterminal simplicial set is a pushout. -/
theorem isPushoutSquare_of_subterminal {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    {x'' x y'' y : Y _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
    {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPushoutSquare τ₁ τ₂ := by
  have hs : Subterminal (coconeSpace (hornSpan g'' f'')) :=
    sub_pullback (sub_ihom (sub_ihom hY)) hY
  have pt : Δ[0] ⟶ coconeSpace (hornSpan g'' f'') := pullback.lift (ptIhom (ptIhom p)) p
    (sub_tensor (sub_ihom (sub_ihom hY)) (sub_ihom (sub_ihom hY)) _ _)
  exact ⟨yonedaEquiv pt, simplex_eq hY _ _, simplex_eq hY _ _,
    simplex_eq hY _ _, simplex_eq hY _ _, (terminal_initial hs pt _).2⟩

/-- A pointed subterminal simplicial set (a copy of `Δ⁰`) is a stable ∞-category,
as in `isStableCategory_stdSimplex_zero`. -/
theorem isStableCategory_of_subterminal {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    IsStableCategory Y where
  quasicategory := ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _ ≫ p, hY _ _⟩⟩
  exists_zero := ⟨yonedaEquiv p, isZeroVertex_of_subterminal hY p _⟩
  exists_fiber := fun ⦃x _⦄ f => ⟨x, x, .id x, f, .id x, f, .idComp f, .idComp f,
    isZeroVertex_of_subterminal hY p _, isPullbackSquare_of_subterminal hY p _ _⟩
  exists_cofiber := fun ⦃x'' x⦄ g'' => ⟨x'', x, .id x'', g'', .id x, g'', .idComp g'',
    .compId g'', isZeroVertex_of_subterminal hY p _, isPushoutSquare_of_subterminal hY p _ _⟩
  pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ τ₁ τ₂ _ =>
    iff_of_true (isPullbackSquare_of_subterminal hY p τ₁ τ₂)
      (isPushoutSquare_of_subterminal hY p τ₁ τ₂)

/-- Every map into a pointed subterminal simplicial set is exact. -/
theorem isExactFunctor_of_subterminal {X Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    (F : X ⟶ Y) : IsExactFunctor F :=
  ⟨fun _ _ => isZeroVertex_of_subterminal hY p _,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => isPushoutSquare_of_subterminal hY p _ _⟩

/-- Consequence of the laws (true of every term): `x ⊗ 0 ≃ 0`: a tensor functor of a stably
symmetric monoidal ∞-category sends `(x, 0)` to a zero object. -/
theorem tensor_zero {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    (h : IsStablySymmetricMonoidal p) :
    ∃ T : TensorFunctor p, ∀ x z, IsZeroVertex _ z →
      IsZeroVertex _ ((lift (const x) (𝟙 _) ≫ T.tensor).app _ z) := by
  obtain ⟨-, -, T, hT⟩ := h
  exact ⟨T, fun x z hz => (hT x).2.1 z hz⟩

/-- Consequence of the laws (true of every term): `0 ⊗ y ≃ 0`: a tensor functor of a stably
symmetric monoidal ∞-category sends `(0, y)` to a zero object. -/
theorem zero_tensor {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    (h : IsStablySymmetricMonoidal p) :
    ∃ T : TensorFunctor p, ∀ z y, IsZeroVertex _ z →
      IsZeroVertex _ ((lift (𝟙 _) (const y) ≫ T.tensor).app _ z) := by
  obtain ⟨-, -, T, hT⟩ := h
  exact ⟨T, fun z y hz => (hT y).1.1 z hz⟩

/-- The underlying ∞-category of the unit lies over `⟨1⟩`. -/
theorem underlyingι_id {A : SSet.{u}} (g : A ⟶ underlyingCategory (𝟙 finPointedNerve.{u})) :
    g ≫ underlyingι _ = const (finStarVertex 1) := by
  have h := pullback.condition (f := 𝟙 finPointedNerve.{u})
    (g := const (X := Δ[0]) (finStarVertex.{u} 1))
  rw [Category.comp_id] at h
  rw [underlyingι, h, comp_const, comp_const]

/-- The underlying ∞-category of the unit `𝟙 : N(Fin∗) ⟶ N(Fin∗)` is a point. -/
theorem subterminal_underlying_id : Subterminal (underlyingCategory (𝟙 finPointedNerve.{u})) :=
  fun _ a b => pullback.hom_ext ((underlyingι_id a).trans (underlyingι_id b).symm) (sub_point _ _)

/-- The object `⟨1⟩` of the underlying ∞-category of the unit. -/
def underlyingPoint : Δ[0] ⟶ underlyingCategory (𝟙 finPointedNerve.{u}) :=
  pullback.lift (const (finStarVertex 1)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])

/-- Over the unit, the constant homotopy along `f` is a coCartesian transport. -/
theorem isCocartesianTransport_id {A : SSet.{u}} {m n : ℕ}
    (f : FinPointed.of m ⟶ FinPointed.of n) :
    IsCocartesianTransport (𝟙 finPointedNerve.{u}) (finStarEdge f)
      (const (X := A) (finStarVertex m)) (const (finStarVertex n))
      (snd _ _ ≫ yonedaEquiv.symm (finStarEdge f)) := by
  refine ⟨?_, ?_, Category.comp_id _, fun _ => isCocartesianEdge_id _⟩
  · rw [lift_snd_assoc, const_comp]
    congr 1
  · rw [lift_snd_assoc, const_comp]
    congr 1

/-- Degenerate case: the tensor functor of the unit (underlying ∞-category a point): `pair` is
constant at `⟨2⟩`, `⊗` the projection. -/
def unitTensorFunctor : TensorFunctor (𝟙 finPointedNerve.{u}) where
  pair := const (finStarVertex 2)
  tensor := fst _ _
  transport_fst := ⟨_, by
    rw [underlyingι_id]; exact isCocartesianTransport_id (FinPointed.proj 2 0)⟩
  transport_snd := ⟨_, by
    rw [underlyingι_id]; exact isCocartesianTransport_id (FinPointed.proj 2 1)⟩
  transport_tensor := ⟨_, by
    rw [underlyingι_id]
    exact isCocartesianTransport_id (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0)⟩

/-- Degenerate instance: the unit `𝟙 : N(Fin∗) ⟶ N(Fin∗)`, with underlying ∞-category a point (the
zero stable ∞-category), is stably symmetric monoidal. -/
theorem isStablySymmetricMonoidal_id : IsStablySymmetricMonoidal (𝟙 finPointedNerve.{u}) :=
  ⟨isSymmetricMonoidal_id, isStableCategory_of_subterminal subterminal_underlying_id
    underlyingPoint, unitTensorFunctor, fun _ =>
      ⟨isExactFunctor_of_subterminal subterminal_underlying_id underlyingPoint _,
        isExactFunctor_of_subterminal subterminal_underlying_id underlyingPoint _⟩⟩

/-- Non-instance: the empty simplicial set over `N(Fin∗)` is not stably symmetric monoidal. -/
theorem not_isStablySymmetricMonoidal_empty : ¬ IsStablySymmetricMonoidal emptyOver.{u} :=
  fun h => not_isSymmetricMonoidal_empty h.1

/-- Degenerate case: every edge over `id_⟨0⟩` lies in `W^⊗`, for any `W` (even `W = ∅`). -/
theorem isTensorWeakEquivalence_zero {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (W : (underlyingCategory p) _⦋1⦌ → Prop) (e : O _⦋1⦌)
    (he : p.app _ e = finStarEdge (𝟙 (FinPointed.of 0))) : IsTensorWeakEquivalence p W e :=
  ⟨0, he, fun i => i.elim0⟩

/-- Non-instance: the inert edge `ρ¹ : ⟨2⟩ → ⟨1⟩` of the unit is not in `W^⊗`, even
for `W` all edges: it does not lie over an identity. -/
theorem not_isTensorWeakEquivalence_rho :
    ¬ IsTensorWeakEquivalence (𝟙 finPointedNerve.{u}) (fun _ => True)
      (finStarEdge (FinPointed.proj 2 0)) := by
  rintro ⟨n, hn, -⟩
  have h₀ := congrArg (fun a : finPointedNerve.{u} _⦋1⦌ => (a.down.obj 0 : ℕ)) hn
  have h₁ := congrArg (fun a : finPointedNerve.{u} _⦋1⦌ => (a.down.obj 1 : ℕ)) hn
  change (2 : ℕ) = n at h₀
  change (1 : ℕ) = n at h₁
  omega

/-- The based map `α : ⟨6⟩ → ⟨2⟩` (0-indexed): `0, 2, 4 ↦ 0`, `1, 5 ↦ 1`, `3 ↦ ∗`. -/
def assWordMap : Fin 6 → Option (Fin 2) :=
  ![some 0, some 1, some 0, none, some 0, some 1]

/-- Example: the morphism `(α, {≤₀, ≤₁}) : ⟨6⟩ → ⟨2⟩` of `Assoc^⊗` (0-indexed), where
`α = assWordMap` sends `0, 2, 4 ↦ 0`, `1, 5 ↦ 1` and `3` to the base point, `≤₀` orders
`α⁻¹{0}` as `4 < 0 < 2`, and `≤₁` orders `α⁻¹{1}` as `5 < 1`.
Clauses doing the work: `toFinPointed` (a based map that is neither active nor injective, has two
nonempty fibres, and sends `3` to `∗`); `fibre` (linear orders that are not the orders induced
from `Fin 6`; one of them is a word of length 3); `nodup` and `mem_fibre` (each list is a
linear ordering of exactly its fibre).
See more: Lurie, Higher Algebra, Remark 4.1.1.4, p. 455, which describes the morphisms of
`Assoc^⊗` as a based map `⟨m⟩ → ⟨n⟩` together with linear orderings `≤ᵢ` of its fibres.
Compare HA Remark 4.1.1.13, p. 457, which concerns the active morphisms `⟨n⟩ → ⟨1⟩`;
`assFoldRev` below is such a morphism at `n = 2` with the reversed ordering. -/
def assWord : Ass.Hom 6 2 :=
  ⟨FinPointed.ofPartial assWordMap, ![[4, 0, 2], [5, 1]],
    fun j => by fin_cases j <;> decide,
    fun i j => by fin_cases i <;> fin_cases j <;> decide⟩

/-- The active morphism `⟨2⟩ → ⟨1⟩` of `Assoc^⊗` with the reversed order `1 < 0` on the
fibre (HA Remark 4.1.1.13, p. 457, at `n = 2` with the non-standard ordering). -/
def assFoldRev : Ass.Hom 2 1 :=
  foldAss [1, 0] (by decide) (by decide)

/-- Composition `g ∘ f` in the category `Assoc^⊗`. -/
def assComp {a b c : ℕ} (f : Ass.Hom a b) (g : Ass.Hom b c) : Ass.Hom a c :=
  @CategoryStruct.comp Assoc _ a b c f g

/-- The source's composition law, HA Remark 4.1.1.4, p. 455, at `assWord`: the fibre of
`assFoldRev ∘ assWord` is ordered lexicographically. Concretely, for distinct `a, b`,
`a` precedes `b` in the composite iff `α a` precedes `α b` in `assFoldRev`, or `α a = α b` and
`a` precedes `b` in `assWord`. -/
theorem assWord_comp_lex : ∀ a b : Fin 6, a ≠ b →
    ([a, b].Sublist ((assComp assWord assFoldRev).fibre 0) ↔
      ∃ i j : Fin 2, a ∈ assWord.fibre i ∧ b ∈ assWord.fibre j ∧
        ([i, j].Sublist (assFoldRev.fibre 0) ∨ (i = j ∧ [a, b].Sublist (assWord.fibre i)))) := by
  decide

/-- The composite `assFoldRev ∘ assWord : ⟨6⟩ → ⟨1⟩` of HA Remark 4.1.1.4, p. 455, computed: its
fibre is the word `5 1 4 0 2`, and `3` goes to the base point. -/
theorem assWord_comp_fibre :
    (assComp assWord assFoldRev).fibre 0 = [5, 1, 4, 0, 2] ∧
      (assComp assWord assFoldRev).toFinPointed.hom.toFun (some 3) = none :=
  ⟨rfl, rfl⟩

/-- The nearest degenerate model, the lift of the same `α` with the orders induced from
`Fin 6` (the standard-ordering section `Fin∗ → Assoc^⊗`, under which `Assoc^⊗` carries no more
information than `Fin∗`). -/
def assWordStd : Ass.Hom 6 2 :=
  ⟨FinPointed.ofPartial assWordMap, ![[0, 2, 4], [1, 5]],
    fun j => by fin_cases j <;> decide,
    fun i j => by fin_cases i <;> fin_cases j <;> decide⟩

/-- Separation: `assWord` is not the standard-ordering lift `assWordStd` of the same based map,
its fibre over `0` is not increasing, and its composite with `assFoldRev` differs from that of
`assWordStd`. -/
theorem assWord_separation :
    assWord.toFinPointed = assWordStd.toFinPointed ∧ assWord ≠ assWordStd ∧
      ¬ (assWord.fibre 0).Pairwise (· < ·) ∧
      (assComp assWord assFoldRev).fibre 0 ≠ (assComp assWordStd assFoldRev).fibre 0 := by
  refine ⟨rfl, fun h => ?_, by decide, by decide⟩
  have := congrFun (congrArg Ass.Hom.fibre h) 0
  exact absurd this (by decide)

/-- Example: the tensor functor of `(ℕ, +)^⊗ ⟶ N(Fin∗)`, the nerve of the Grothendieck
construction of the Γ-set `⟨n⟩ ↦ ℕⁿ` (a based map sums over fibres), modelled on the category
`C^⊗` of HA Construction 2.0.0.1 (the comparison is not formalized) at the discrete symmetric
monoidal category `(ℕ, +)`.
Its underlying category is the discrete category on `ℕ`, so every edge of `natProj` is
coCartesian and `⊗` is tested on objects only; `pair(a, b)` is `(a, b)` over `⟨2⟩`, with
coCartesian transports to `a` and `b` over `ρ¹, ρ²` and to `a ⊗ b = a + b` over the fold.
The source gives the construction for a general `(C, ⊗)`, not this instance.
See more: Lurie, Higher Algebra, Construction 2.0.0.1, printed and pdf p. 165, which defines the
category `C^⊗` over `N(Fin∗)`; and §2.0, prose after Remark 2.0.0.6, item (b), printed and pdf
p. 167, where the maps `α, ρ¹, ρ²` are used to recover the tensor product.
The source does not treat `(ℕ, +)`. Discrete model: every edge of `natProj` is coCartesian
and the fibre has only identity maps. -/
def natTensorFunctor : TensorFunctor NatGammaTensor.natProj where
  pair := NatGammaTensor.natPair
  tensor := NatGammaTensor.natTensor
  transport_fst := NatGammaTensor.transport_fst
  transport_snd := NatGammaTensor.transport_snd
  transport_tensor := NatGammaTensor.transport_tensor

/-- Identification: on objects the tensor product is addition, `a ⊗ b = a + b`. -/
theorem natTensorFunctor_tensor_apply (a b : ℕ) :
    natTensorFunctor.tensor.app (op ⦋0⦌)
      (NatGammaTensor.inc.app _ a, NatGammaTensor.inc.app _ b) =
      NatGammaTensor.inc.app _ (a + b : ℕ) :=
  NatGammaTensor.natTensor_apply a b

/-- The conclusion of HA §2.0, item (c), p. 167, stated right after `⊗` is defined: the tensor
product is symmetric. Here it is proved from `Nat.add_comm`, not by the source's argument from
`α ∘ σ = α`. At `natTensorFunctor` the source's statement compares the tensor functor with its
precomposition by the swap. Here the fibre is discrete, so the two functors are equal. -/
theorem natTensorFunctor_comm :
    lift (snd _ _) (fst _ _) ≫ natTensorFunctor.tensor = natTensorFunctor.tensor :=
  NatGammaTensor.natTensor_comm

/-- Separation from `unitTensorFunctor`: there the tensor product is the first projection
(its underlying ∞-category is a point by `subterminal_underlying_id`, not restated here); here
`0 ⊗ 1 = 1`, and `0 ≠ 1` are two objects. -/
theorem natTensorFunctor_separation :
    unitTensorFunctor.{0}.tensor = fst _ _ ∧ natTensorFunctor.tensor ≠ fst _ _ ∧
      ¬ Subterminal (underlyingCategory NatGammaTensor.natProj) :=
  ⟨rfl, NatGammaTensor.natTensor_ne_fst, fun h => Nat.succ_ne_zero 0
    (NatGammaTensor.inc_injective (simplex_eq h (NatGammaTensor.inc.app _ (1 : ℕ))
      (NatGammaTensor.inc.app _ (0 : ℕ))))⟩

/-- Uniqueness: every tensor functor of `(ℕ, +)^⊗ ⟶ N(Fin∗)` has the tensor product of
`natTensorFunctor`. The three transports force `ρ(x ⊗ y) = ρ x + ρ y` at every vertex, and the
fibre is the constant simplicial set `ℕ`. In the source (HA §2.0, item (b), p. 167) the functor
is determined only up to isomorphism. On this discrete fibre it is determined outright. -/
theorem tensorFunctor_natProj_unique (T : TensorFunctor NatGammaTensor.natProj) :
    T.tensor = natTensorFunctor.tensor :=
  NatGammaTensor.eq_natTensor T.transport_fst T.transport_snd T.transport_tensor

/-- Every tensor functor of `(ℕ, +)^⊗ ⟶ N(Fin∗)` is addition on objects: `a ⊗ b = a + b`. -/
theorem tensorFunctor_natProj_apply (T : TensorFunctor NatGammaTensor.natProj) (a b : ℕ) :
    T.tensor.app (op ⦋0⦌) (NatGammaTensor.inc.app _ a, NatGammaTensor.inc.app _ b) =
      NatGammaTensor.inc.app _ (a + b : ℕ) := by
  rw [tensorFunctor_natProj_unique]
  exact natTensorFunctor_tensor_apply a b

/-- Every tensor functor of `(ℕ, +)^⊗ ⟶ N(Fin∗)` is commutative: `(x, y) ↦ x ⊗ y` and
`(x, y) ↦ y ⊗ x` are equal. -/
theorem tensorFunctor_natProj_comm (T : TensorFunctor NatGammaTensor.natProj) :
    lift (snd _ _) (fst _ _) ≫ T.tensor = T.tensor := by
  rw [tensorFunctor_natProj_unique]
  exact natTensorFunctor_comm

/-- No tensor functor of `(ℕ, +)^⊗ ⟶ N(Fin∗)` has the first projection as tensor product. -/
theorem tensorFunctor_natProj_ne_fst (T : TensorFunctor NatGammaTensor.natProj) :
    T.tensor ≠ fst _ _ := by
  rw [tensorFunctor_natProj_unique]
  exact NatGammaTensor.natTensor_ne_fst

/-! ### Plumbing: `evalArrow` is the evaluation `evalAt` of the arrow complex, by definition -/

/-- Link: `evalArrow X i` is the evaluation `evalAt` of `Fun(Δ¹, X)` at the vertex `i` of `Δ¹`. -/
theorem evalArrow_eq_evalAt (X : SSet.{u}) (i : Fin 2) :
    evalArrow X i = evalAt X (stdSimplex.obj₀Equiv.symm i) := rfl

/-! ### Arrows of `N(Fin∗)`, their two ends, and the symmetric monoidal envelope -/

/-- Evaluation at `0` sends an arrow to its source. -/
theorem evalArrow_zero_app {X : SSet.{u}} (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    (evalArrow X 0).app _ v = X.δ 1 (edgeOfArrowVertex v) :=
  ArrowVertex.evalAt_zero_app v

/-- Evaluation at `1` sends an arrow to its target. -/
theorem evalArrow_one_app {X : SSet.{u}} (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    (evalArrow X 1).app _ v = X.δ 0 (edgeOfArrowVertex v) :=
  ArrowVertex.evalAt_one_app v

/-- The source of the edge of `N(Fin∗)` given by a map `⟨m⟩ → ⟨n⟩` is `⟨m⟩`. -/
theorem δ_one_finStarEdge {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) :
    finPointedNerve.{u}.δ 1 (finStarEdge f) = finStarVertex m :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The target of the edge of `N(Fin∗)` given by a map `⟨m⟩ → ⟨n⟩` is `⟨n⟩`. -/
theorem δ_zero_finStarEdge {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) :
    finPointedNerve.{u}.δ 0 (finStarEdge f) = finStarVertex n :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- `⟨m⟩` and `⟨n⟩` are different objects of `N(Fin∗)` for `m ≠ n`. -/
theorem finStarVertex_injective : Function.Injective (finStarVertex.{u}) := fun _ _ h =>
  congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => (a.down.obj 0 : ℕ)) h

/-- The fold map `⟨2⟩ → ⟨1⟩`, as an arrow of `N(Fin∗)`: evaluation at `0` gives its source
`⟨2⟩`, evaluation at `1` its target `⟨1⟩`. -/
theorem evalArrow_fold :
    (evalArrow finPointedNerve.{u} 0).app _
        (ArrowVertex.ofEdge (finStarEdge (FinPointed.fold 2))) = finStarVertex 2 ∧
      (evalArrow finPointedNerve.{u} 1).app _
        (ArrowVertex.ofEdge (finStarEdge (FinPointed.fold 2))) = finStarVertex 1 := by
  rw [evalArrow_zero_app, evalArrow_one_app, ArrowVertex.edgeOfArrowVertex_ofEdge]
  exact ⟨δ_one_finStarEdge _, δ_zero_finStarEdge _⟩

/-- The two evaluations `Fun(Δ¹, N(Fin∗)) ⟶ N(Fin∗)` differ. -/
theorem evalArrow_zero_ne_one : evalArrow finPointedNerve.{u} 0 ≠ evalArrow finPointedNerve.{u} 1 :=
  fun h => by
    have h₀ := evalArrow_fold.{u}.1
    rw [h, evalArrow_fold.{u}.2] at h₀
    exact absurd (finStarVertex_injective h₀) (by decide)

/-- Evaluating a homotopy `h : Δ¹ × A ⟶ X`, seen as a map `A ⟶ Fun(Δ¹, X)`, at the end `i`
gives the restriction of `h` to `{i} × A`. -/
theorem curry_evalArrow {A X : SSet.{u}} (h : Δ[1] ⊗ A ⟶ X) (i : Fin 2) :
    curry h ≫ evalArrow X i = lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ h := by
  rw [evalArrow, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (const (stdSimplex.obj₀Equiv.symm i)) (curry h) =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ (Δ[1] ◁ curry h) by
        simp only [lift_whiskerLeft, Category.id_comp],
    Category.assoc, ← uncurry_eq, uncurry_curry]

/-- The object `X` of `O^⊗` under an object `(X, α)` of the envelope. -/
def envObj {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (v : (symmetricMonoidalEnvelope p) _⦋0⦌) : O _⦋0⦌ :=
  (pullback.fst p (Subcomplex.ι _ ≫ evalArrow _ 0)).app _ v

/-- The arrow `α` of an object `(X, α)` of the envelope, as an edge of `N(Fin∗)`. -/
def envArrow {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (v : (symmetricMonoidalEnvelope p) _⦋0⦌) : finPointedNerve.{u} _⦋1⦌ :=
  edgeOfArrowVertex ((pullback.snd p (Subcomplex.ι _ ≫ evalArrow _ 0)).app _ v).1

/-- The arrow `α` of an object `(X, α)` of the envelope starts at the image of `X` in
`N(Fin∗)`. -/
theorem δ_one_envArrow {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (v : (symmetricMonoidalEnvelope p) _⦋0⦌) :
    finPointedNerve.{u}.δ 1 (envArrow p v) = p.app _ (envObj p v) := by
  rw [envArrow, ← evalArrow_zero_app]
  exact (ArrowVertex.pullback_vertex_condition (f := p)
    (g := Subcomplex.ι _ ≫ evalArrow _ 0) v).symm

/-- The structure map of the envelope sends an object `(X, α)` to the target of `α` (not to
its source, the image of `X`). -/
theorem proj_app {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (v : (symmetricMonoidalEnvelope p) _⦋0⦌) :
    (symmetricMonoidalEnvelope.proj p).app _ v = finPointedNerve.{u}.δ 0 (envArrow p v) := by
  rw [envArrow, ← evalArrow_one_app]
  rfl

/-- An object of the envelope is determined by its object of `O^⊗` and its arrow of `Fin∗`. -/
theorem envelope_vertex_ext {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    {v w : (symmetricMonoidalEnvelope p) _⦋0⦌} (h₁ : envObj p v = envObj p w)
    (h₂ : envArrow p v = envArrow p w) : v = w :=
  ArrowVertex.pullback_vertex_ext (f := p) (g := Subcomplex.ι _ ≫ evalArrow _ 0) h₁
    (Subtype.ext (ArrowVertex.equivEdge.injective h₂))

/-- The object `(x, e)` of the envelope made of an object `x` of `O^⊗` and an active
arrow `e` of `Fin∗` that starts at the image of `x`. -/
def envMk {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) (x : O _⦋0⦌)
    (e : finPointedNerve.{u} _⦋1⦌) (he : FinPointed.IsActive e.down.hom)
    (hs : finPointedNerve.{u}.δ 1 e = p.app _ x) : (symmetricMonoidalEnvelope p) _⦋0⦌ :=
  ArrowVertex.pullbackMk (f := p) (g := Subcomplex.ι _ ≫ evalArrow _ 0) x
    (⟨ArrowVertex.ofEdge e, ArrowVertex.mem_largestWith_zero.2 (by
      rw [ArrowVertex.edgeOfArrowVertex_ofEdge]
      exact he)⟩ : (activeArrowCategory (𝟙 finPointedNerve.{u})).toSSet _⦋0⦌)
    (hs.symm.trans ((congrArg (finPointedNerve.{u}.δ 1)
      (ArrowVertex.edgeOfArrowVertex_ofEdge e)).symm.trans
        (evalArrow_zero_app (ArrowVertex.ofEdge e)).symm))

/-- Every object `x` of `O^⊗` and every active arrow `e` of `Fin∗` starting at the image of
`x` make up an object of the envelope with that object and that arrow. -/
theorem envObj_envMk {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) (x : O _⦋0⦌)
    (e : finPointedNerve.{u} _⦋1⦌) (he : FinPointed.IsActive e.down.hom)
    (hs : finPointedNerve.{u}.δ 1 e = p.app _ x) :
    envObj p (envMk p x e he hs) = x ∧ envArrow p (envMk p x e he hs) = e := by
  constructor
  · exact ArrowVertex.fst_pullbackMk _ _ _
  · exact (congrArg (fun b : (activeArrowCategory (𝟙 finPointedNerve.{u})).toSSet _⦋0⦌ =>
      edgeOfArrowVertex b.1) (ArrowVertex.snd_pullbackMk (f := p)
        (g := Subcomplex.ι _ ≫ evalArrow _ 0) _ _ _)).trans
          (ArrowVertex.edgeOfArrowVertex_ofEdge e)

/-- Non-instance: the inert map `ρ¹ : ⟨2⟩ → ⟨1⟩`, which forgets the second point, is not
active, so no object of the envelope of the unit has it as its arrow: the pair `(⟨2⟩, ρ¹)` is
not an object of the envelope. -/
theorem envArrow_ne_rho (v : (symmetricMonoidalEnvelope (𝟙 finPointedNerve.{u})) _⦋0⦌) :
    envArrow (𝟙 finPointedNerve.{u}) v ≠ finStarEdge (FinPointed.proj 2 0) := fun h => by
  have ha : FinPointed.IsActive (envArrow (𝟙 finPointedNerve.{u}) v).down.hom :=
    envelope_active _ v
  rw [h] at ha
  have hn : ¬ FinPointed.IsActive (FinPointed.proj 2 0) := fun h' =>
    Option.some_ne_none (1 : Fin 2) (h' (some 1) (by decide))
  exact hn ha

/-- The fold map `⟨n⟩ → ⟨1⟩` is active. -/
theorem isActive_fold (n : ℕ) : FinPointed.IsActive (FinPointed.fold n) := fun i h => by
  cases i with
  | none => rfl
  | some j => exact absurd h (by simp [FinPointed.fold, FinPointed.ofPartial])

/-- The object `(⟨2⟩, fold)` of the envelope of the unit `𝟙 : N(Fin∗) ⟶ N(Fin∗)`: the
object `⟨2⟩` with the fold map `⟨2⟩ → ⟨1⟩`. -/
def foldVertex : (symmetricMonoidalEnvelope (𝟙 finPointedNerve.{u})) _⦋0⦌ :=
  envMk (𝟙 _) (finStarVertex 2) (finStarEdge (FinPointed.fold 2)) (isActive_fold 2)
    (δ_one_finStarEdge _)

/-- The object `(⟨2⟩, fold)` of the envelope of the unit lies over `⟨1⟩`, the target of the
fold map, while its object of `N(Fin∗)` is `⟨2⟩`, the source. -/
theorem proj_foldVertex :
    (symmetricMonoidalEnvelope.proj (𝟙 finPointedNerve.{u})).app _ foldVertex = finStarVertex 1 ∧
      envObj (𝟙 finPointedNerve.{u}) foldVertex = finStarVertex 2 :=
  ⟨(proj_app _ _).trans ((congrArg (finPointedNerve.{u}.δ 0) (envObj_envMk _ _ _ _ _).2).trans
    (δ_zero_finStarEdge _)), (envObj_envMk _ _ _ _ _).1⟩

/-- The structure map of the envelope is not the map through the first projection: for the
unit they differ at `(⟨2⟩, fold)`. -/
theorem proj_ne_fst :
    symmetricMonoidalEnvelope.proj (𝟙 finPointedNerve.{u}) ≠ pullback.fst _ _ ≫ 𝟙 _ := fun h => by
  have h₁ := proj_foldVertex.{u}.1
  rw [h] at h₁
  exact absurd (finStarVertex_injective (proj_foldVertex.{u}.2.symm.trans h₁)) (by decide)

/-- The inclusion `O^⊗ ⟶ Env(O)^⊗` is a section of the first projection: the object of `O^⊗`
under the image of `X` is `X`. -/
theorem incl_fst {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) :
    symmetricMonoidalEnvelope.incl p ≫ pullback.fst _ _ = 𝟙 O :=
  pullback.lift_fst _ _ _

/-- The edge of the constant arrow at a vertex is the degenerate edge. -/
theorem edgeOfArrowVertex_constArrow {X : SSet.{u}} (y : X _⦋0⦌) :
    edgeOfArrowVertex ((constArrow X).app _ y) = X.σ 0 y := by
  rw [edgeOfArrowVertex, ← yonedaEquiv_symm_comp, constArrow, uncurry_natural_left,
    uncurry_curry]
  simp only [whiskerLeft_snd, lift_snd_assoc]
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[1])
    (SSet.stdSimplex.map (SimplexCategory.σ 0)), SSet.yonedaEquiv_symm_naturality_left,
    Equiv.apply_symm_apply]
  rfl

/-- The inclusion sends `X` to `(X, id)`: the object is `X` and the arrow is the identity of
the image of `X`, the degenerate edge. -/
theorem incl_app {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) (x : O _⦋0⦌) :
    envObj p ((symmetricMonoidalEnvelope.incl p).app _ x) = x ∧
      envArrow p ((symmetricMonoidalEnvelope.incl p).app _ x) =
        finPointedNerve.{u}.σ 0 (p.app _ x) := by
  constructor
  · exact congrArg (fun f => f.app (op ⦋0⦌) x) (incl_fst p)
  · have h : symmetricMonoidalEnvelope.incl p ≫ pullback.snd _ _ ≫ Subcomplex.ι _ =
        p ≫ constArrow _ := by
      rw [symmetricMonoidalEnvelope.incl]
      erw [pullback.lift_snd_assoc]
      rfl
    have h' := congrArg (fun f => f.app (op ⦋0⦌) x) h
    rw [envArrow, ← edgeOfArrowVertex_constArrow]
    exact congrArg edgeOfArrowVertex h'

/-- The inclusion `O^⊗ ⟶ Env(O)^⊗` is a monomorphism. -/
theorem mono_incl {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) :
    Mono (symmetricMonoidalEnvelope.incl p) :=
  ⟨fun {Z} a b h => by
    have key : ∀ c : Z ⟶ O, c = (c ≫ symmetricMonoidalEnvelope.incl p) ≫
        pullback.fst p (Subcomplex.ι _ ≫ evalArrow _ 0) := fun c =>
      ((Category.comp_id c).symm.trans (congrArg (c ≫ ·) (incl_fst p).symm)).trans
        (Category.assoc _ _ _).symm
    exact (key a).trans ((congrArg (· ≫ pullback.fst p (Subcomplex.ι _ ≫ evalArrow _ 0)) h).trans
      (key b).symm)⟩

/-- The envelope is larger than `O^⊗`: the object `(⟨2⟩, fold)` of the envelope of the unit is
not in the image of the inclusion. -/
theorem incl_ne_foldVertex (x : finPointedNerve.{u} _⦋0⦌) :
    (symmetricMonoidalEnvelope.incl (𝟙 finPointedNerve.{u})).app _ x ≠ foldVertex := fun h => by
  have h₁ : x = finStarVertex 1 := by
    have := congrArg (fun f => f.app (op ⦋0⦌) x) (incl_proj (𝟙 finPointedNerve.{u}))
    exact this.symm.trans ((congrArg _ h).trans proj_foldVertex.1)
  have h₂ : x = finStarVertex 2 :=
    (incl_app (𝟙 finPointedNerve.{u}) x).1.symm.trans ((congrArg _ h).trans proj_foldVertex.2)
  exact absurd (finStarVertex_injective (h₁.symm.trans h₂)) (by decide)

/-- Two active maps into `⟨1⟩` with the same source agree. -/
theorem active_to_one_unique {a b : FinPointed} (hb : b = FinPointed.of 1) (f g : a ⟶ b)
    (hf : FinPointed.IsActive f) (hg : FinPointed.IsActive g) : f = g := by
  subst hb
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i => ?_))
  cases i with
  | none => exact f.hom.map_point.trans g.hom.map_point.symm
  | some j =>
    have h1 : f.hom.toFun (some j) ≠ none := fun h => Option.some_ne_none j (hf _ h)
    have h2 : g.hom.toFun (some j) ≠ none := fun h => Option.some_ne_none j (hg _ h)
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h1
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h2
    rw [hx, hy, Subsingleton.elim x y]

/-- An active map stays active when its ends are renamed. -/
theorem isActive_eqToHom_comp {a a' b b' : FinPointed} (h : a = a') (h' : b' = b) (f : a' ⟶ b')
    (hf : FinPointed.IsActive f) : FinPointed.IsActive (eqToHom h ≫ f ≫ eqToHom h') := by
  subst h
  subst h'
  rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Two active edges of `N(Fin∗)` with the same source and the same target `⟨1⟩` are
equal. -/
theorem active_edge_ext {e e' : finPointedNerve.{u} _⦋1⦌} (he : FinPointed.IsActive e.down.hom)
    (he' : FinPointed.IsActive e'.down.hom)
    (h₁ : finPointedNerve.{u}.δ 1 e = finPointedNerve.{u}.δ 1 e')
    (h₀ : finPointedNerve.{u}.δ 0 e = finPointedNerve.{u}.δ 0 e')
    (ht : finPointedNerve.{u}.δ 0 e = finStarVertex 1) : e = e' := by
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := e'
  have hl : e.left = e'.left :=
    congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => (a.down.obj 0 : FinPointed)) h₁
  have hr : e.right = e'.right :=
    congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => (a.down.obj 0 : FinPointed)) h₀
  have hr1 : e.right = FinPointed.of 1 :=
    congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => (a.down.obj 0 : FinPointed)) ht
  exact congrArg ULift.up (ComposableArrows.ext₁ hl hr
    (active_to_one_unique hr1 _ _ he (isActive_eqToHom_comp hl hr.symm _ he')))

/-- The degenerate edge at a vertex of `N(Fin∗)` is active, and both its ends are that
vertex. -/
theorem σ_zero_finPointedNerve (y : finPointedNerve.{u} _⦋0⦌) :
    FinPointed.IsActive (finPointedNerve.{u}.σ 0 y).down.hom ∧
      finPointedNerve.{u}.δ 1 (finPointedNerve.{u}.σ 0 y) = y ∧
      finPointedNerve.{u}.δ 0 (finPointedNerve.{u}.σ 0 y) = y := by
  refine ⟨?_, ULift.ext _ _ (ComposableArrows.ext₀ rfl), ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩
  rw [show (finPointedNerve.{u}.σ 0 y).down.hom = 𝟙 _ from y.down.map_id _]
  exact fun _ h => h

/-- The underlying ∞-category of the envelope has the objects of `O^⊗`: over every object `x`
of `O^⊗` there is exactly one object of the envelope that lies over `⟨1⟩`, the object `x` with
the active map from its image to `⟨1⟩`. -/
theorem existsUnique_envelope_vertex_over_one {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (x : O _⦋0⦌) :
    ∃! v, envObj p v = x ∧ (symmetricMonoidalEnvelope.proj p).app _ v = finStarVertex 1 := by
  have hx : finPointedNerve.{u}.δ 1 (finStarEdge (FinPointed.fold ((p.app _ x).down.obj 0))) =
      p.app _ x := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have hmk := envObj_envMk p x _ (isActive_fold _) hx
  refine ⟨envMk p x _ (isActive_fold _) hx, ⟨hmk.1, ?_⟩, ?_⟩
  · exact (proj_app _ _).trans ((congrArg (finPointedNerve.{u}.δ 0) hmk.2).trans
      (δ_zero_finStarEdge _))
  · rintro w ⟨hw₁, hw₂⟩
    refine envelope_vertex_ext p (hw₁.trans hmk.1.symm) (Eq.trans ?_ hmk.2.symm)
    have hw₀ : finPointedNerve.{u}.δ 0 (envArrow p w) = finStarVertex 1 :=
      (proj_app p w).symm.trans hw₂
    exact active_edge_ext (envelope_active p w) (isActive_fold _)
      ((δ_one_envArrow p w).trans ((congrArg (fun y => p.app _ y) hw₁).trans hx.symm))
      (hw₀.trans (δ_zero_finStarEdge _).symm) hw₀

/-- The inclusion is onto the part of the underlying ∞-category of the envelope indexed by a
one-element set: an object of the envelope over `⟨1⟩` is the image of an object of `O^⊗`
exactly when its object of `O^⊗` lies over `⟨1⟩`. -/
theorem exists_incl_app_eq_iff {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (v : (symmetricMonoidalEnvelope p) _⦋0⦌)
    (hv : (symmetricMonoidalEnvelope.proj p).app _ v = finStarVertex 1) :
    (∃ x, (symmetricMonoidalEnvelope.incl p).app _ x = v) ↔
      p.app _ (envObj p v) = finStarVertex 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    have h := congrArg (fun f => f.app (op ⦋0⦌) x) (incl_proj p)
    exact (congrArg (fun y => p.app _ y) (incl_app p x).1).trans (h.symm.trans hv)
  · intro h
    have hσ := σ_zero_finPointedNerve (p.app _ (envObj p v))
    refine ⟨envObj p v, envelope_vertex_ext p (incl_app p _).1 ((incl_app p _).2.trans ?_)⟩
    exact active_edge_ext hσ.1 (envelope_active p v) (hσ.2.1.trans (δ_one_envArrow p v).symm)
      (hσ.2.2.trans (h.trans (hv.symm.trans (proj_app p v)))) (hσ.2.2.trans h)

/-- Link: the envelope is the envelope `operadicEnvelope` of `O^⊗` relative to the commutative
∞-operad `𝟙 : N(Fin∗) ⟶ N(Fin∗)`, with the same structure map. -/
theorem symmetricMonoidalEnvelope_eq_operadicEnvelope {O : SSet.{u}}
    (p : O ⟶ finPointedNerve.{u}) :
    symmetricMonoidalEnvelope p = operadicEnvelope p (𝟙 finPointedNerve.{u}) ∧
      symmetricMonoidalEnvelope.proj p = operadicEnvelope.proj p (𝟙 finPointedNerve.{u}) :=
  ⟨rfl, rfl⟩

/-- As soon as `O^⊗` has an object, the envelope has an object over `⟨1⟩`: every object of
`O^⊗`, whatever it lies over, is an object of the underlying ∞-category of the envelope. -/
theorem exists_envelope_vertex_over_one {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (x : O _⦋0⦌) : ∃ v, (symmetricMonoidalEnvelope.proj p).app _ v = finStarVertex 1 :=
  (existsUnique_envelope_vertex_over_one p x).exists.imp fun _ h => h.2

/-- The source of an active map to `⟨0⟩` is `⟨0⟩`. -/
theorem source_of_active_to_zero {a b : FinPointed} (f : a ⟶ b) (hf : FinPointed.IsActive f)
    (hb : b = FinPointed.of 0) : a = FinPointed.of 0 := by
  subst hb
  by_contra h
  have j : Fin a := ⟨0, Nat.pos_of_ne_zero h⟩
  cases hj : f.hom.toFun (some j) with
  | none => exact Option.some_ne_none j (hf _ hj)
  | some k => exact k.elim0

/-- Two maps to `⟨0⟩` with the same source agree. -/
theorem maps_to_zero_unique {a b : FinPointed} (hb : b = FinPointed.of 0) (f g : a ⟶ b) :
    f = g := by
  subst hb
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i => ?_))
  cases hf : f.hom.toFun i with
  | none =>
    cases hg : g.hom.toFun i with
    | none => rfl
    | some k => exact k.elim0
  | some k => exact k.elim0

/-- An active edge of `N(Fin∗)` with target `⟨0⟩` is the degenerate edge at its
source. -/
theorem active_edge_to_zero {e : finPointedNerve.{u} _⦋1⦌}
    (he : FinPointed.IsActive e.down.hom) (ht : finPointedNerve.{u}.δ 0 e = finStarVertex 0) :
    finPointedNerve.{u}.σ 0 (finPointedNerve.{u}.δ 1 e) = e := by
  obtain ⟨e⟩ := e
  have hr0 : e.right = FinPointed.of 0 :=
    congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => (a.down.obj 0 : FinPointed)) ht
  have hl0 : e.left = FinPointed.of 0 := source_of_active_to_zero e.hom he hr0
  exact congrArg ULift.up (ComposableArrows.ext₁ rfl (hl0.trans hr0.symm)
    (maps_to_zero_unique hl0 _ _))

/-- The objects of the envelope over `⟨0⟩` are the images of objects of `O^⊗`: the only
active maps to `⟨0⟩` are identities. -/
theorem envelope_vertex_over_zero {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (v : (symmetricMonoidalEnvelope p) _⦋0⦌)
    (hv : (symmetricMonoidalEnvelope.proj p).app _ v = finStarVertex 0) :
    ∃ x, (symmetricMonoidalEnvelope.incl p).app _ x = v := by
  have h0 : finPointedNerve.{u}.δ 0 (envArrow p v) = finStarVertex 0 :=
    (proj_app p v).symm.trans hv
  refine ⟨envObj p v, envelope_vertex_ext p (incl_app p _).1 ((incl_app p _).2.trans ?_)⟩
  rw [← δ_one_envArrow]
  exact active_edge_to_zero (envelope_active p v) h0

/-- The family `(a, b)` of two natural numbers, an object of `(ℕ, +)^⊗` over `⟨2⟩`. -/
def natPairVertex (a b : ℕ) : NatGammaTensor.natTotal _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ (NatGammaTensor.pairObj a b))

/-- In the envelope of `(ℕ, +)^⊗`, the family `(a, b)` is an object of the underlying
∞-category, over `⟨1⟩`, and it is not the image of an object of `(ℕ, +)^⊗`: the envelope keeps
the family, where the tensor product of `(ℕ, +)^⊗` keeps only the sum `a + b`. -/
theorem natEnvelope_pair (a b : ℕ) :
    ∃ v : (symmetricMonoidalEnvelope NatGammaTensor.natProj) _⦋0⦌,
      envObj NatGammaTensor.natProj v = natPairVertex a b ∧
      (symmetricMonoidalEnvelope.proj NatGammaTensor.natProj).app _ v = finStarVertex 1 ∧
      ∀ x, (symmetricMonoidalEnvelope.incl NatGammaTensor.natProj).app _ x ≠ v := by
  obtain ⟨v, ⟨hv₁, hv₂⟩, -⟩ :=
    existsUnique_envelope_vertex_over_one NatGammaTensor.natProj (natPairVertex a b)
  refine ⟨v, hv₁, hv₂, fun x hx => ?_⟩
  have h := (exists_incl_app_eq_iff NatGammaTensor.natProj v hv₂).1 ⟨x, hx⟩
  rw [hv₁] at h
  have h2 : NatGammaTensor.natProj.app _ (natPairVertex a b) = finStarVertex 2 :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  exact absurd (finStarVertex_injective (h2.symm.trans h)) (by decide)

/-- The morphisms of the envelope that are identities on `O^⊗`: let `τ` be a triangle of
`N(Fin∗)` with edges `α : ⟨n⟩ → ⟨m⟩`, `β : ⟨m⟩ → ⟨k⟩` and `βα`, where `α` and `βα` are active,
and let `x` be an object of `O^⊗` over `⟨n⟩`.  Then the envelope has an edge from `(x, α)` to
`(x, βα)` whose edge of `O^⊗` is the degenerate edge at `x` and which lies over `β`. -/
theorem exists_envelope_edge_of_triangle {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (x : O _⦋0⦌) (τ : finPointedNerve.{u} _⦋2⦌)
    (hα : FinPointed.IsActive (finPointedNerve.{u}.δ 2 τ).down.hom)
    (hβα : FinPointed.IsActive (finPointedNerve.{u}.δ 1 τ).down.hom)
    (hx : finPointedNerve.{u}.δ 1 (finPointedNerve.{u}.δ 2 τ) = p.app _ x) :
    ∃ E : (symmetricMonoidalEnvelope p) _⦋1⦌,
      (pullback.fst p (Subcomplex.ι _ ≫ evalArrow _ 0)).app _ E = O.σ 0 x ∧
      (symmetricMonoidalEnvelope.proj p).app _ E = finPointedNerve.{u}.δ 0 τ ∧
      envArrow p ((symmetricMonoidalEnvelope p).δ 1 E) = finPointedNerve.{u}.δ 2 τ ∧
      envArrow p ((symmetricMonoidalEnvelope p).δ 0 E) = finPointedNerve.{u}.δ 1 τ := by
  have hmem : ArrowVertex.triangleEdge τ ∈
      (activeArrowCategory (𝟙 finPointedNerve.{u})).obj (op ⦋1⦌) := by
    refine ArrowVertex.mem_largestWith_zero_of_ends ?_ ?_
    · rw [ArrowVertex.δ_one_triangleEdge, ArrowVertex.edgeOfArrowVertex_ofEdge]
      exact hα
    · rw [ArrowVertex.δ_zero_triangleEdge, ArrowVertex.edgeOfArrowVertex_ofEdge]
      exact hβα
  have hc : p.app _ (O.σ 0 x) = (evalArrow finPointedNerve.{u} 0).app _
      (ArrowVertex.triangleEdge τ) := by
    rw [SSet.σ_naturality_apply, ← hx]
    exact (ArrowVertex.evalAt_zero_triangleEdge τ).symm
  let b : (activeArrowCategory (𝟙 finPointedNerve.{u})).toSSet _⦋1⦌ :=
    ⟨ArrowVertex.triangleEdge τ, hmem⟩
  let E : (symmetricMonoidalEnvelope p) _⦋1⦌ :=
    ArrowVertex.pullbackSimplex (f := p) (g := Subcomplex.ι _ ≫ evalArrow _ 0) (O.σ 0 x) b hc
  have hsnd : (pullback.snd p (Subcomplex.ι _ ≫ evalArrow _ 0)).app _ E = b :=
    ArrowVertex.snd_pullbackSimplex _ _ _
  refine ⟨E, ArrowVertex.fst_pullbackSimplex _ _ _, ?_, ?_, ?_⟩
  · exact (congrArg (fun c : (activeArrowCategory (𝟙 finPointedNerve.{u})).toSSet _⦋1⦌ =>
      (evalArrow finPointedNerve.{u} 1).app _ c.1) hsnd).trans
        (ArrowVertex.evalAt_one_triangleEdge τ)
  · have h1 : (pullback.snd p (Subcomplex.ι _ ≫ evalArrow _ 0)).app _
        ((symmetricMonoidalEnvelope p).δ 1 E) =
        (activeArrowCategory (𝟙 finPointedNerve.{u})).toSSet.δ 1 b :=
      (SSet.δ_naturality_apply (pullback.snd p (Subcomplex.ι _ ≫ evalArrow _ 0)) 1 E).trans
        (congrArg _ hsnd)
    exact (congrArg (fun c : (activeArrowCategory (𝟙 finPointedNerve.{u})).toSSet _⦋0⦌ =>
      edgeOfArrowVertex c.1) h1).trans
        ((congrArg edgeOfArrowVertex (ArrowVertex.δ_one_triangleEdge τ)).trans
          (ArrowVertex.edgeOfArrowVertex_ofEdge _))
  · have h0 : (pullback.snd p (Subcomplex.ι _ ≫ evalArrow _ 0)).app _
        ((symmetricMonoidalEnvelope p).δ 0 E) =
        (activeArrowCategory (𝟙 finPointedNerve.{u})).toSSet.δ 0 b :=
      (SSet.δ_naturality_apply (pullback.snd p (Subcomplex.ι _ ≫ evalArrow _ 0)) 0 E).trans
        (congrArg _ hsnd)
    exact (congrArg (fun c : (activeArrowCategory (𝟙 finPointedNerve.{u})).toSSet _⦋0⦌ =>
      edgeOfArrowVertex c.1) h0).trans
        ((congrArg edgeOfArrowVertex (ArrowVertex.δ_zero_triangleEdge τ)).trans
          (ArrowVertex.edgeOfArrowVertex_ofEdge _))

/-- Concatenation: in the envelope of `(ℕ, +)^⊗` the family `(a, b)`, split by the identity of
`⟨2⟩` into its two members, is an object over `⟨2⟩`: the pair of the one-member families `(a)`
and `(b)`.  Over the fold map `⟨2⟩ → ⟨1⟩` there is a morphism from it to the family `(a, b)`
over `⟨1⟩` which is the identity of the family `(a, b)` of `(ℕ, +)^⊗`: the tensor product of
the envelope puts the two families side by side, where that of `(ℕ, +)^⊗` adds. -/
theorem natEnvelope_concat (a b : ℕ) :
    ∃ E : (symmetricMonoidalEnvelope NatGammaTensor.natProj) _⦋1⦌,
      (pullback.fst NatGammaTensor.natProj (Subcomplex.ι _ ≫ evalArrow _ 0)).app _ E =
        NatGammaTensor.natTotal.σ 0 (natPairVertex a b) ∧
      (symmetricMonoidalEnvelope.proj NatGammaTensor.natProj).app _ E =
        finStarEdge (FinPointed.fold 2) ∧
      envArrow NatGammaTensor.natProj
        ((symmetricMonoidalEnvelope NatGammaTensor.natProj).δ 1 E) =
          finPointedNerve.{0}.σ 0 (finStarVertex 2) ∧
      envArrow NatGammaTensor.natProj
        ((symmetricMonoidalEnvelope NatGammaTensor.natProj).δ 0 E) =
          finStarEdge (FinPointed.fold 2) := by
  have h2 : finPointedNerve.{0}.δ 2 (finPointedNerve.{0}.σ 0 (finStarEdge (FinPointed.fold 2))) =
      finPointedNerve.{0}.σ 0 (finStarVertex 2) := by
    have h := SSet.δ_comp_σ_of_gt_apply (S := finPointedNerve.{0}) (n := 0) (i := 1) (j := 0)
      (by decide) (finStarEdge (FinPointed.fold 2))
    rw [δ_one_finStarEdge] at h
    simpa only [Fin.succ_one_eq_two, Fin.castSucc_zero] using h
  have h1 : finPointedNerve.{0}.δ 1 (finPointedNerve.{0}.σ 0 (finStarEdge (FinPointed.fold 2))) =
      finStarEdge (FinPointed.fold 2) := by
    have h := SSet.δ_comp_σ_succ_apply (S := finPointedNerve.{0}) (n := 1) 0
      (finStarEdge (FinPointed.fold 2))
    simpa only [Fin.succ_zero_eq_one] using h
  have h0 : finPointedNerve.{0}.δ 0 (finPointedNerve.{0}.σ 0 (finStarEdge (FinPointed.fold 2))) =
      finStarEdge (FinPointed.fold 2) := by
    have h := SSet.δ_comp_σ_self_apply (S := finPointedNerve.{0}) (n := 1) 0
      (finStarEdge (FinPointed.fold 2))
    simpa only [Fin.castSucc_zero] using h
  obtain ⟨E, hE₁, hE₂, hE₃, hE₄⟩ := exists_envelope_edge_of_triangle NatGammaTensor.natProj
    (natPairVertex a b) (finPointedNerve.{0}.σ 0 (finStarEdge (FinPointed.fold 2)))
    (by rw [h2]; exact (σ_zero_finPointedNerve _).1) (by rw [h1]; exact isActive_fold 2)
    (by rw [h2, (σ_zero_finPointedNerve _).2.1]; exact ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  exact ⟨E, hE₁, hE₂.trans h0, hE₃.trans h2, hE₄.trans h1⟩

/-! ### Associative algebra objects: a target that is not the unit, and the inert clause -/

section AssociativeAlgebra

open NatGammaTensor

/-- Summing zeros over the fibres of a map of finite pointed sets gives zeros. -/
theorem push_zero {X Y : FinPointed} (f : X ⟶ Y) : push f (fun _ => 0) = fun _ => 0 :=
  funext fun _ => Finset.sum_eq_zero fun _ _ => ite_self 0

/-- The section of `∫ ℕ^• → Fin∗` over `Assoc^⊗` with all entries `0`. -/
def zeroSection : Assoc ⥤ natGamma.Elements where
  obj n := ⟨FinPointed.of n, fun _ => 0⟩
  map f := ⟨f.toFinPointed, push_zero _⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

/-- The map of nerves of `zeroSection`. -/
def natZero : assNerve.{0} ⟶ natTotal := uliftFunctor.{0}.map (nerveMap zeroSection)

theorem natZero_comp_natProj : natZero ≫ natProj = assProj.{0} :=
  rfl

/-- An associative algebra object of a symmetric monoidal ∞-category that is not the unit one:
in the natural numbers under addition (as a discrete symmetric monoidal category, whose objects
over `⟨n⟩` are the `n`-tuples of numbers) the number `0`, with `0 + 0 = 0`. -/
theorem isAssociativeAlgebra_natZero : IsAssociativeAlgebra natProj natZero :=
  ⟨natZero_comp_natProj, fun _ he => ⟨he.1, isCocartesianEdge_elemProj _⟩⟩

/-- The morphism of `Assoc^⊗` over the projection `⟨2⟩ → ⟨1⟩` to the point `i`. -/
def projAss (i : Fin 2) : Ass.Hom 2 1 :=
  ⟨FinPointed.proj 2 i, fun _ => [i], fun _ => List.nodup_singleton _, fun j k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    change j ∈ [i] ↔ (if j = i then some (0 : Fin 1) else none) = some 0
    by_cases h : j = i <;> simp [h]⟩

/-- The multiplication `⟨2⟩ → ⟨1⟩` of `Assoc^⊗` in the order `x₁ x₂`. -/
def mulAss : Ass.Hom 2 1 :=
  ⟨FinPointed.ofPartial fun _ => some 0, fun _ => [0, 1], fun _ => by decide, fun i j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact iff_of_true (by fin_cases i <;> decide) rfl⟩

/-- A functor over `N(Fin∗)` from `N(Assoc^⊗)` to the natural numbers sends a morphism
`f : ⟨m⟩ → ⟨n⟩` to a morphism from a tuple `x` over `⟨m⟩` to the tuple of the sums of `x` over
the fibres of `f`, between the images of `⟨m⟩` and `⟨n⟩`. -/
theorem exists_app_assVertex {A : assNerve.{0} ⟶ natTotal} (hA : A ≫ natProj = assProj.{0})
    {m n : ℕ} (f : Ass.Hom m n) :
    ∃ x : Fin m → ℕ, (A.app _ (assVertex m)).down.obj 0 = ⟨FinPointed.of m, x⟩ ∧
      (A.app _ (assVertex n)).down.obj 0 = ⟨FinPointed.of n, push f.toFinPointed x⟩ := by
  have he : natProj.app _ (A.app _ (assEdge f)) = finStarEdge f.toFinPointed := by
    have h1 : natProj.app _ (A.app _ (assEdge f)) = assProj.{0}.app _ (assEdge f) :=
      congrArg (fun φ : assNerve.{0} ⟶ finPointedNerve.{0} => φ.app _ (assEdge f)) hA
    exact h1.trans (ULift.ext _ _ (nerveMap_app_mk₁ Ass.toFinPointed
      (x := (show Assoc from m)) (y := (show Assoc from n)) f))
  obtain ⟨x, h0, h1⟩ := edge_over f.toFinPointed _ he
  have hs : A.app _ (assVertex m) = natTotal.δ 1 (A.app _ (assEdge f)) :=
    (congrArg (A.app _) (ULift.ext _ _ (ComposableArrows.ext₀ rfl) :
      assVertex.{0} m = assNerve.{0}.δ 1 (assEdge f))).trans
      (congrFun (congrArg (fun φ => (ConcreteCategory.hom φ : _ → _))
        (A.naturality (SimplexCategory.δ (1 : Fin 2)).op)) (assEdge f))
  have ht : A.app _ (assVertex n) = natTotal.δ 0 (A.app _ (assEdge f)) :=
    (congrArg (A.app _) (ULift.ext _ _ (ComposableArrows.ext₀ rfl) :
      assVertex.{0} n = assNerve.{0}.δ 0 (assEdge f))).trans
      (congrFun (congrArg (fun φ => (ConcreteCategory.hom φ : _ → _))
        (A.naturality (SimplexCategory.δ (0 : Fin 2)).op)) (assEdge f))
  exact ⟨x, (congrArg (fun v : natTotal _⦋0⦌ => v.down.obj 0) hs).trans h0,
    (congrArg (fun v : natTotal _⦋0⦌ => v.down.obj 0) ht).trans h1⟩

/-- In the natural numbers under addition the underlying object of an associative algebra
object is `0`, the only number `a` with `a + a = a`: the multiplication and the two inert
projections `⟨2⟩ → ⟨1⟩` go to morphisms out of one pair `(x₁, x₂)` with `x₁ + x₂ = x₁ = x₂`. -/
theorem app_assVertex_one_of_isAssociativeAlgebra {A : assNerve.{0} ⟶ natTotal}
    (hA : IsAssociativeAlgebra natProj A) :
    A.app _ (assVertex 1) = ULift.up (ComposableArrows.mk₀ (unitObj 0)) := by
  obtain ⟨x, hx, hμ⟩ := exists_app_assVertex hA.1 mulAss
  obtain ⟨x0, hx0, h0⟩ := exists_app_assVertex hA.1 (projAss 0)
  obtain ⟨x1, hx1, h1⟩ := exists_app_assVertex hA.1 (projAss 1)
  obtain rfl : x0 = x := eq_of_heq (Sigma.mk.inj (hx0.symm.trans hx)).2
  obtain rfl : x1 = x0 := eq_of_heq (Sigma.mk.inj (hx1.symm.trans hx)).2
  have e0 : push mulAss.toFinPointed x1 = push (projAss 0).toFinPointed x1 :=
    eq_of_heq (Sigma.mk.inj (hμ.symm.trans h0)).2
  have e1 : push mulAss.toFinPointed x1 = push (projAss 1).toFinPointed x1 :=
    eq_of_heq (Sigma.mk.inj (hμ.symm.trans h1)).2
  have hm : push mulAss.toFinPointed x1 0 = x1 0 + x1 1 := by
    simp [push, mulAss, FinPointed.ofPartial, Fin.sum_univ_two]
  have hp0 : push (projAss 0).toFinPointed x1 0 = x1 0 := by
    simp [push, projAss, FinPointed.proj, FinPointed.ofPartial]
  have hp1 : push (projAss 1).toFinPointed x1 0 = x1 1 := by
    simp [push, projAss, FinPointed.proj, FinPointed.ofPartial]
  have s0 : x1 0 + x1 1 = x1 0 := hm.symm.trans ((congrFun e0 0).trans hp0)
  have s1 : x1 0 + x1 1 = x1 1 := hm.symm.trans ((congrFun e1 0).trans hp1)
  refine ULift.ext _ _ (ComposableArrows.ext₀ ?_)
  refine hμ.trans (congrArg (Sigma.mk (FinPointed.of 1)) (funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [hm]
  omega

/-- The morphism `⟨1⟩ → ⟨0⟩` of `Assoc^⊗`. -/
def assPointToZero : Ass.Hom 1 0 :=
  ⟨FinPointed.ofPartial fun _ => none, fun j => j.elim0, fun j => j.elim0, fun _ j => j.elim0⟩

/-- A functor over `N(Fin∗)` that is not an associative algebra object, because it does not take
inert morphisms to inert morphisms: over the projection `N(Fin∗ × Fin∗) → N(Fin∗)` to the first
factor, the diagonal of `N(Assoc^⊗) → N(Fin∗)`. It sends the inert morphism `⟨1⟩ → ⟨0⟩` to the pair
`(⟨1⟩ → ⟨0⟩, ⟨1⟩ → ⟨0⟩)`, which is not coCartesian: the morphism `(⟨1⟩ → ⟨0⟩, id)` out of
`(⟨1⟩, ⟨1⟩)` lies over the same map and does not factor through it. -/
theorem not_isAssociativeAlgebra_diagonal :
    ¬ IsAssociativeAlgebra
      (uliftFunctor.{0}.map (nerveMap (CategoryTheory.Prod.fst FinPointed FinPointed)))
      (uliftFunctor.{0}.map (nerveMap (Ass.toFinPointed.prod' Ass.toFinPointed))) := by
  rintro ⟨-, hin⟩
  have hinert : FinPointed.inert (assProj.{0}.app _ (assEdge assPointToZero)).down.hom :=
    fun j => j.elim0
  have hc := (hin (assEdge assPointToZero)
    ⟨hinert, AssCocartesian.isCocartesianEdge_assProj _ hinert⟩).2
  have he : (uliftFunctor.{0}.map (nerveMap (Ass.toFinPointed.prod' Ass.toFinPointed))).app _
      (assEdge assPointToZero) = ULift.up (ComposableArrows.mk₁
        (X₀ := (FinPointed.of 1, FinPointed.of 1)) (X₁ := (FinPointed.of 0, FinPointed.of 0))
        (assPointToZero.toFinPointed, assPointToZero.toFinPointed)) :=
    ULift.ext _ _ (nerveMap_app_mk₁ (Ass.toFinPointed.prod' Ass.toFinPointed)
      (x := (show Assoc from (1 : ℕ))) (y := (show Assoc from (0 : ℕ))) assPointToZero)
  rw [he] at hc
  obtain ⟨h, h1, -⟩ := exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap
    (CategoryTheory.Prod.fst FinPointed FinPointed) _ hc
    (z := (FinPointed.of 0, FinPointed.of 1))
    (assPointToZero.toFinPointed, 𝟙 (FinPointed.of 1)) (𝟙 (FinPointed.of 0)) (Category.comp_id _)
  have h2 : assPointToZero.toFinPointed ≫ h.2 = 𝟙 (FinPointed.of 1) := congrArg Prod.snd h1
  have h3 := congrArg (fun φ : FinPointed.of 1 ⟶ FinPointed.of 1 => φ.hom.toFun (some 0)) h2
  have h4 : h.2.hom.toFun none = some (0 : Fin 1) := h3
  rw [h.2.hom.map_point] at h4
  exact absurd h4 (by simp)

/-- Not every morphism of `Assoc^⊗` is coCartesian over `N(Fin∗)`: the multiplication
`⟨2⟩ → ⟨1⟩` in the order `x₁x₂` is not, since the multiplication in the order `x₂x₁` lies over
the same fold map and does not factor through it: a morphism `⟨1⟩ → ⟨1⟩` of `Assoc^⊗` cannot
reverse the order of a fibre. -/
theorem not_isCocartesianEdge_assProj_foldAss :
    ¬ IsCocartesianEdge assProj.{0} (assEdge (foldAss [0, 1] (by decide) (by decide))) := by
  intro hc
  obtain ⟨h, h1, -⟩ := exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap Ass.toFinPointed
    (x := show Assoc from (2 : ℕ)) (y := show Assoc from (1 : ℕ)) (z := show Assoc from (1 : ℕ))
    (foldAss [0, 1] (by decide) (by decide)) hc (foldAss [1, 0] (by decide) (by decide))
    (𝟙 _) (Category.comp_id _)
  have h2 : (Ass.Hom.fibre h 0).flatMap (fun _ => ([0, 1] : List (Fin 2))) = [1, 0] :=
    congrFun (congrArg Ass.Hom.fibre h1) 0
  cases hl : Ass.Hom.fibre h 0 with
  | nil => rw [hl] at h2; exact absurd h2 (by simp)
  | cons a l => rw [hl] at h2; simp at h2

/-- The universal associative algebra object: the identity of `N(Assoc^⊗)` is an associative
algebra object of `Assoc^⊗` itself.  This is the notion at its wider generality, for a target
over `N(Fin∗)` that need not be symmetric monoidal; in this target the multiplication is not
coCartesian (`not_isCocartesianEdge_assProj_foldAss`), so an algebra object need not take every
morphism to a coCartesian one: only the inert morphisms are asked to go to inert morphisms. -/
theorem isAssociativeAlgebra_id : IsAssociativeAlgebra assProj.{0} (𝟙 assNerve.{0}) :=
  ⟨Category.id_comp _, fun _ he => he⟩

end AssociativeAlgebra

section AssocOperations

/-! ### The operations of `Assoc^⊗`: `M(n) = Σ_n`, and what `assProj` forgets -/

/-- Two maps `⟨m⟩ → ⟨n⟩` of `Assoc^⊗` with the same pointed map whose fibres have at most one
element are equal: a fibre with at most one element has one linear order. -/
theorem ass_hom_ext_of_fibre_length_le_one {m n : ℕ} (f g : Ass.Hom m n)
    (h : f.toFinPointed = g.toFinPointed) (hf : ∀ j, (f.fibre j).length ≤ 1) : f = g := by
  refine Ass.Hom.ext h (funext fun j => ?_)
  have hmem : ∀ i, i ∈ f.fibre j ↔ i ∈ g.fibre j := fun i => by
    rw [f.mem_fibre, g.mem_fibre, h]
  have hperm : (f.fibre j).Perm (g.fibre j) :=
    (List.perm_ext_iff_of_nodup (f.nodup j) (g.nodup j)).2 hmem
  have hlen := hperm.length_eq
  have hfj := hf j
  match hl : f.fibre j, hl' : g.fibre j with
  | [], [] => rfl
  | [], _ :: _ => rw [hl, hl'] at hlen; simp at hlen
  | _ :: _, [] => rw [hl, hl'] at hlen; simp at hlen
  | [a], [b] =>
    have := (hmem a).1 (by rw [hl]; exact List.mem_singleton_self a)
    rw [hl', List.mem_singleton] at this
    rw [this]
  | _ :: _ :: _, _ => rw [hl] at hfj; simp at hfj
  | [_], _ :: _ :: _ => rw [hl, hl'] at hlen; simp at hlen

/-- `M(1)` is a point: the identity is the only map `⟨1⟩ → ⟨1⟩` of `Assoc^⊗` over the identity
of `⟨1⟩`. -/
theorem ass_hom_one_one_unique (f : Ass.Hom 1 1) (hf : f.toFinPointed = 𝟙 (FinPointed.of 1)) :
    f = 𝟙 (show Assoc from (1 : ℕ)) :=
  ass_hom_ext_of_fibre_length_le_one f _ hf fun j =>
    (f.nodup j).length_le_card.trans (by simp only [Fintype.card_fin, le_refl])

/-- `M(0)` is a point: there is exactly one map `⟨0⟩ → ⟨1⟩` of `Assoc^⊗`, the unit. -/
theorem ass_hom_zero_one_unique :
    Nonempty (Ass.Hom 0 1) ∧ ∀ f g : Ass.Hom 0 1, f = g := by
  refine ⟨⟨⟨FinPointed.ofPartial fun i : Fin 0 => i.elim0, fun _ => [], fun _ => List.nodup_nil,
    fun i => i.elim0⟩⟩, fun f g => ass_hom_ext_of_fibre_length_le_one f g
      (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) fun j => ?_⟩
  · cases o with
    | none => exact f.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
    | some i => exact i.elim0
  · cases f.fibre j with
    | nil => exact Nat.zero_le 1
    | cons i _ => exact i.elim0

/-- `M(n) = Σ_n`: the maps `⟨n⟩ → ⟨1⟩` of `Assoc^⊗` over the fold map, the active map sending
every place to the place of `⟨1⟩`, are the `n!` linear orders of `⟨n⟩°`. -/
theorem card_ass_hom_over_fold (n : ℕ) :
    Nat.card {f : Ass.Hom n 1 // f.toFinPointed = FinPointed.fold n} = n.factorial := by
  have e : {f : Ass.Hom n 1 // f.toFinPointed = FinPointed.fold n} ≃
      {l : List (Fin n) // l ∈ (List.finRange n).permutations.toFinset} :=
    { toFun := fun f => ⟨f.1.fibre 0, List.mem_toFinset.2 (List.mem_permutations.2
        ((List.perm_ext_iff_of_nodup (f.1.nodup 0) (List.nodup_finRange n)).2 fun i => by
          rw [f.1.mem_fibre, f.2]
          exact ⟨fun _ => List.mem_finRange i, fun _ => rfl⟩))⟩
      invFun := fun l =>
        have hl := List.mem_permutations.1 (List.mem_toFinset.1 l.2)
        ⟨⟨FinPointed.fold n, fun _ => l.1, fun _ => hl.nodup_iff.2 (List.nodup_finRange n),
          fun i j => ⟨fun _ => congrArg some (Subsingleton.elim 0 j),
            fun _ => hl.mem_iff.2 (List.mem_finRange i)⟩⟩, rfl⟩
      left_inv := fun f => Subtype.ext (Ass.Hom.ext f.2.symm (funext fun j => by
        rw [Subsingleton.elim j 0]))
      right_inv := fun l => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_finRange n)),
    List.length_permutations, List.length_finRange]

/-- A vertex `⟨n⟩` of `N(Assoc^⊗)` lies over the vertex `⟨n⟩` of `N(Fin∗)`. -/
theorem assProj_app_vertex (n : ℕ) :
    assProj.{u}.app _ (ULift.up (ComposableArrows.mk₀ (show Assoc from n)) : assNerve.{u} _⦋0⦌) =
      finStarVertex n :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The edge of a map of `Assoc^⊗` lies over the edge of its pointed map. -/
theorem assProj_app_edge {m n : ℕ} (f : Ass.Hom m n) :
    assProj.{u}.app _ (ULift.up (ComposableArrows.mk₁ (X₀ := show Assoc from m)
      (X₁ := show Assoc from n) f) : assNerve.{u} _⦋1⦌) = finStarEdge f.toFinPointed :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- Every edge of `N(Assoc^⊗)` is the edge of a map of `Assoc^⊗`. -/
theorem exists_eq_edge (e : assNerve.{u} _⦋1⦌) : ∃ (m n : ℕ) (f : Ass.Hom m n),
    e = ULift.up (ComposableArrows.mk₁ (X₀ := show Assoc from m) (X₁ := show Assoc from n) f) :=
  ⟨e.down.left, e.down.right, e.down.hom, ULift.ext _ _ (ComposableArrows.mk₁_hom e.down).symm⟩

/-- The fibre of `assProj` over the fold edge `⟨n⟩ → ⟨1⟩` of `N(Fin∗)` is `Σ_n`: exactly `n!`
edges of `N(Assoc^⊗)` lie over it, one for each linear order of `⟨n⟩°`. -/
theorem card_assProj_fibre_fold (n : ℕ) :
    Nat.card {e : assNerve.{u} _⦋1⦌ // assProj.app _ e = finStarEdge (FinPointed.fold n)} =
      n.factorial := by
  rw [← card_ass_hom_over_fold n]
  refine (Nat.card_congr (Equiv.ofBijective (fun f : {f : Ass.Hom n 1 //
      f.toFinPointed = FinPointed.fold n} => (⟨ULift.up (ComposableArrows.mk₁
        (X₀ := show Assoc from n) (X₁ := show Assoc from (1 : ℕ)) f.1), by
          rw [assProj_app_edge, f.2]⟩ : {e : assNerve.{u} _⦋1⦌ //
            assProj.app _ e = finStarEdge (FinPointed.fold n)}))
    ⟨fun f g h => ?_, fun e => ?_⟩)).symm
  · have h1 : ComposableArrows.mk₁ (X₀ := show Assoc from n) (X₁ := show Assoc from (1 : ℕ)) f.1 =
        ComposableArrows.mk₁ (X₀ := show Assoc from n) (X₁ := show Assoc from (1 : ℕ)) g.1 :=
      congrArg (fun e : assNerve.{u} _⦋1⦌ => e.down) (congrArg Subtype.val h)
    have h2 : (⟨n, (1 : ℕ), f.1⟩ : Σ a b : Assoc, (a ⟶ b)) = ⟨n, (1 : ℕ), g.1⟩ :=
      congrArg (fun F : ComposableArrows Assoc 1 =>
        (⟨F.left, F.right, F.hom⟩ : Σ a b : Assoc, (a ⟶ b))) h1
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2)
  · obtain ⟨e, he⟩ := e
    obtain ⟨m, k, f, rfl⟩ := exists_eq_edge e
    replace he : finStarEdge.{u} f.toFinPointed = finStarEdge (FinPointed.fold n) :=
      (assProj_app_edge f).symm.trans he
    have hm : m = n := congrArg (fun v : finPointedNerve.{u} _⦋1⦌ => (v.down.left : FinPointed)) he
    have hk : k = 1 := congrArg (fun v : finPointedNerve.{u} _⦋1⦌ => (v.down.right : FinPointed)) he
    subst hm hk
    have h2 : (⟨FinPointed.of m, FinPointed.of 1, f.toFinPointed⟩ : Σ a b : FinPointed, (a ⟶ b)) =
        ⟨FinPointed.of m, FinPointed.of 1, FinPointed.fold m⟩ :=
      congrArg (fun v : finPointedNerve.{u} _⦋1⦌ =>
        (⟨v.down.left, v.down.right, v.down.hom⟩ : Σ a b : FinPointed, (a ⟶ b))) he
    exact ⟨⟨f, eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2⟩, rfl⟩

/-- The unit: the map `⟨1⟩ → ⟨2⟩` of `Assoc^⊗` putting the place in the first slot and nothing in
the second (the second slot receives the unit `e` of `M(0)`), followed by any of the two
multiplications `⟨2⟩ → ⟨1⟩`, is the identity of `⟨1⟩`: `μ ∘ (id, e) = id`. -/
theorem exists_unit_insertion :
    ∃ u : Ass.Hom 1 2, u.fibre 0 = [0] ∧ u.fibre 1 = [] ∧ ∀ μ : Ass.Hom 2 1,
      μ.toFinPointed = FinPointed.fold 2 →
        @CategoryStruct.comp Assoc _ (1 : ℕ) (2 : ℕ) (1 : ℕ) u μ = 𝟙 (show Assoc from (1 : ℕ)) := by
  refine ⟨⟨FinPointed.ofPartial fun _ => some 0, fun j => ![[0], []] j, fun j => by
    fin_cases j <;> simp, fun i j => by
      rw [Subsingleton.elim i 0]
      fin_cases j
      · exact ⟨fun _ => rfl, fun _ => List.mem_singleton_self _⟩
      · exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h (by decide)⟩⟩, rfl, rfl,
    fun μ hμ => ass_hom_one_one_unique _ ?_⟩
  change FinPointed.ofPartial (fun _ => some 0) ≫ μ.toFinPointed = _
  rw [hμ]
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  cases o with
  | none => rfl
  | some i => rw [Subsingleton.elim i 0]; rfl

/-- The automorphism of `⟨n⟩` in `Assoc^⊗` of a permutation `π` of the places: the place `i` goes
to the place `π i`, and every fibre is a single place. -/
def permAss {n : ℕ} (π : Equiv.Perm (Fin n)) : Ass.Hom n n :=
  ⟨FinPointed.ofPartial fun i => some (π i), fun j => [π.symm j], fun _ => List.nodup_singleton _,
    fun i j => by
      rw [List.mem_singleton, Equiv.eq_symm_apply]
      exact ⟨fun h => congrArg some h, fun h => Option.some_injective _ h⟩⟩

/-- The right action of `Σ_n` on `M(n)`: precomposing a multiplication `⟨n⟩ → ⟨1⟩` with the
automorphism of a permutation `π` relabels its linear order along `π⁻¹`: the `i`-th input takes
the position which the input `π i` had in the product. -/
theorem permAss_comp_fibre {n : ℕ} (π : Equiv.Perm (Fin n)) (μ : Ass.Hom n 1) :
    (@CategoryStruct.comp Assoc _ (n : ℕ) (n : ℕ) (1 : ℕ) (permAss π) μ).fibre 0 =
      (μ.fibre 0).map π.symm :=
  (List.map_eq_flatMap ..).symm

/-- The action of `Σ_n` on `M(n)` is free and transitive, as the right multiplication of `Σ_n` on
itself is: any two multiplications `⟨n⟩ → ⟨1⟩` differ by exactly one permutation of the
places. -/
theorem existsUnique_permAss_comp_eq {n : ℕ} (μ ν : Ass.Hom n 1)
    (hμ : μ.toFinPointed = FinPointed.fold n) (hν : ν.toFinPointed = FinPointed.fold n) :
    ∃! π : Equiv.Perm (Fin n),
      @CategoryStruct.comp Assoc _ (n : ℕ) (n : ℕ) (1 : ℕ) (permAss π) μ = ν := by
  have hμm : ∀ i, i ∈ μ.fibre 0 := fun i => (μ.mem_fibre i 0).2 (by rw [hμ]; rfl)
  have hνm : ∀ i, i ∈ ν.fibre 0 := fun i => (ν.mem_fibre i 0).2 (by rw [hν]; rfl)
  let eμ := (μ.nodup 0).getEquivOfForallMemList _ hμm
  let eν := (ν.nodup 0).getEquivOfForallMemList _ hνm
  have hlen : (μ.fibre 0).length = (ν.fibre 0).length :=
    Fin.equiv_iff_eq.1 ⟨eμ.trans eν.symm⟩
  let ρ : Equiv.Perm (Fin n) := eμ.symm.trans ((finCongr hlen).trans eν)
  have hρ : (μ.fibre 0).map ρ = ν.fibre 0 := by
    refine List.ext_get (by rw [List.length_map, hlen]) fun k h1 h2 => ?_
    rw [List.get_eq_getElem, List.getElem_map]
    have h3 : k < (μ.fibre 0).length := by rwa [List.length_map] at h1
    have h4 : eμ ⟨k, h3⟩ = (μ.fibre 0)[k] := rfl
    rw [← h4]
    change eν (finCongr hlen (eμ.symm (eμ ⟨k, h3⟩))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have key : ∀ π : Equiv.Perm (Fin n),
      @CategoryStruct.comp Assoc _ (n : ℕ) (n : ℕ) (1 : ℕ) (permAss π) μ = ν ↔ π.symm = ρ := by
    intro π
    constructor
    · intro h
      have h1 : (μ.fibre 0).map π.symm = (μ.fibre 0).map ρ := by
        rw [← permAss_comp_fibre, h, hρ]
      exact Equiv.ext fun i => List.map_inj_left.1 h1 i (hμm i)
    · intro h
      refine Ass.Hom.ext ?_ (funext fun j => ?_)
      · change FinPointed.ofPartial (fun i => some (π i)) ≫ μ.toFinPointed = ν.toFinPointed
        rw [hμ, hν]
        refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
        cases o with
        | none => rfl
        | some i => rfl
      · rw [Subsingleton.elim j 0, permAss_comp_fibre, h, hρ]
  exact ⟨ρ.symm, (key _).2 (Equiv.symm_symm ρ), fun π hπ => by
    rw [← (key π).1 hπ, Equiv.symm_symm]⟩

/-- The permutations act through a homomorphism to the automorphisms of `⟨n⟩`: the identity
permutation gives the identity, and the composite of the automorphisms of `π` and of `ρ` is the
automorphism of `ρ ∘ π`. -/
theorem permAss_one_and_comp {n : ℕ} :
    permAss (1 : Equiv.Perm (Fin n)) = 𝟙 (show Assoc from n) ∧ ∀ π ρ : Equiv.Perm (Fin n),
      @CategoryStruct.comp Assoc _ (n : ℕ) (n : ℕ) (n : ℕ) (permAss π) (permAss ρ) =
        permAss (ρ * π) := by
  refine ⟨Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) rfl,
    fun π ρ => Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) rfl⟩
  · cases o with
    | none => rfl
    | some i => rfl
  · cases o with
    | none => rfl
    | some i => rfl

/-- The map `⟨j₁ + ⋯ + j_k⟩ → ⟨k⟩` of `Assoc^⊗` which sends the block `i` to `i` and orders it by
the word `dᵢ`: the tuple `(d₁, …, d_k)` of operations of the associative operad. -/
def blockAss {k : ℕ} (js : Fin k → ℕ) (d : ∀ i, Equiv.Perm (Fin (js i))) :
    Ass.Hom (∑ i, js i) k :=
  ⟨FinPointed.ofPartial fun a => some (finSigmaFinEquiv.symm a).1,
    fun i => (List.ofFn (d i)).map fun r => finSigmaFinEquiv ⟨i, r⟩,
    fun i => (List.nodup_ofFn.2 (d i).injective).map fun r r' h => by
      simpa using finSigmaFinEquiv.injective h,
    fun a i => by
      obtain ⟨⟨i', r⟩, rfl⟩ := finSigmaFinEquiv.surjective a
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨r', -, h'⟩ := List.mem_map.1 h
        exact congrArg some ((congrArg (fun x => (finSigmaFinEquiv.symm x).1) h').symm.trans
          (by simp only [Equiv.symm_apply_apply]))
      · have h' : (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i', r⟩)).1 = i :=
          Option.some_injective _ h
        rw [Equiv.symm_apply_apply] at h'
        subst h'
        exact List.mem_map.2 ⟨r, List.mem_ofFn.2 ⟨(d i').symm r, (d i').apply_symm_apply r⟩, rfl⟩⟩

/-- Composition in `Assoc^⊗` is the composition `γ` of May's associative operad: the tuple
`(d₁, …, d_k)` followed by a multiplication with the order `c` has the order `γ(c; d₁, …, d_k)`. -/
theorem blockAss_comp_fibre {k : ℕ} (js : Fin k → ℕ) (c : Equiv.Perm (Fin k))
    (d : ∀ i, Equiv.Perm (Fin (js i))) (μ : Ass.Hom k 1) (hμ : μ.fibre 0 = List.ofFn c) :
    (@CategoryStruct.comp Assoc _ (∑ i, js i : ℕ) (k : ℕ) (1 : ℕ) (blockAss js d) μ).fibre 0 =
      List.ofFn ⇑(Operad.associative.comp js c d : Equiv.Perm (Fin (∑ i, js i))) := by
  refine Eq.trans ?_ (Equiv.Perm.ofFn_ofWord _
    ((List.isWord_ofFn c).wordComp js fun i => List.isWord_ofFn (d i))).symm
  exact congrArg (fun l => List.flatMap (blockAss js d).fibre l) hμ

/-- `γ(e_k; e_{j₁}, …, e_{j_k}) = e_j`: the standard multiplication of `k` places after the
standard multiplications of the blocks is the standard multiplication of all `j₁ + ⋯ + j_k`
places. -/
theorem blockAss_one_comp_fibre {k : ℕ} (js : Fin k → ℕ) (μ : Ass.Hom k 1)
    (hμ : μ.fibre 0 = List.finRange k) :
    (@CategoryStruct.comp Assoc _ (∑ i, js i : ℕ) (k : ℕ) (1 : ℕ) (blockAss js fun _ => 1) μ).fibre 0 =
      List.finRange (∑ i, js i) := by
  refine (congrArg (fun l => List.flatMap (blockAss js fun _ => 1).fibre l) hμ).trans ?_
  rw [← List.ofFn_id (∑ i, js i), List.ofFn_eq_flatten_ofFn_finSigmaFinEquiv,
    ← List.ofFn_id k, List.flatMap_def, List.map_ofFn]
  exact congrArg List.flatten (List.ofFn_inj.2 (funext fun i => List.map_ofFn.trans rfl))

open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative in
/-- `Assoc^⊗` is an ∞-operad: the projection `N(Assoc^⊗) → N(Fin∗)` is an inner fibration, the
inert maps of `Fin∗` have coCartesian lifts, an object `⟨n⟩` is the relative product of `n`
copies of `⟨1⟩` along the lifts of the maps `ρⁱ`, and any `n` objects over `⟨1⟩` are the
projections of an object over `⟨n⟩` (Lurie, Higher Algebra, Definition 4.1.1.3). -/
theorem isInfinityOperad_assProj : IsInfinityOperad assProj.{0} := by
  have h := PtUnderlying.isInfinityOperad_assQ
  let ψ : nerve Assoc ≅ assNerve.{0} :=
    ⟨BoolModel.NerveTools.up _, BoolModel.NerveTools.down _, BoolModel.NerveTools.up_down _,
      BoolModel.NerveTools.down_up _⟩
  have w₁ : (Iso.refl (nerve Assoc)).hom ≫ PtUnderlying.assQ ≫ assProj.{0} =
      ((PtUnderlying.assQ ≫ assProj.{0}) ≫ InfinityCat.nfinIso.inv) ≫ InfinityCat.nfinIso.hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Category.id_comp _
  have w₂ : ψ.hom ≫ assProj.{0} =
      ((PtUnderlying.assQ ≫ assProj.{0}) ≫ InfinityCat.nfinIso.inv) ≫ InfinityCat.nfinIso.hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨(InfinityCat.quasicategory_iff_innerFibrations ψ w₂).1
      ((InfinityCat.quasicategory_iff_innerFibrations _ w₁).2 h.1),
    (InfinityCat.inert_lift_iff ψ w₂).1 ((InfinityCat.inert_lift_iff _ w₁).2 h.2.1),
    (InfinityCat.relative_product_iff ψ w₂).1 ((InfinityCat.relative_product_iff _ w₁).2 h.2.2.1),
    (InfinityCat.segal_exists_iff ψ w₂).1 ((InfinityCat.segal_exists_iff _ w₁).2 h.2.2.2)⟩

end AssocOperations

section SymmetricMonoidalExamples

/-! ### A symmetric monoidal ∞-category that is not the unit, and an ∞-operad that is none -/

/-- The symmetric monoidal category `(ℕ, +)`: the nerve of the category of elements of the
Γ-object `⟨n⟩ ↦ ℕⁿ`, in which a map over `α : ⟨m⟩ → ⟨n⟩` adds up the entries over each fibre of
`α`, is a symmetric monoidal ∞-category over `N(Fin∗)`. Its underlying category is the discrete
category `ℕ` and its tensor product is addition (`tensorFunctor_natProj_apply`). -/
theorem isSymmetricMonoidal_natProj :
    IsSymmetricMonoidalInfinityCategory NatGammaTensor.natProj :=
  HT.Witnesses.AlgebraicTopology.Spectrum.Tate.Diagonal.isSymmetricMonoidal_natProj

/-- The symmetric monoidal category `(ℕ, +)` is not stably symmetric monoidal: its underlying
∞-category is the discrete category `ℕ`, which has no zero object, as a zero object has an edge to
every object. So stability is part of the notion. -/
theorem not_isStablySymmetricMonoidal_natProj :
    ¬ IsStablySymmetricMonoidal NatGammaTensor.natProj := by
  rintro ⟨-, hs, -⟩
  obtain ⟨z, hz, -⟩ := hs.exists_zero
  have key (n : ℕ) : NatGammaTensor.under.app (op ⦋0⦌) z = n := by
    obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (hz (NatGammaTensor.inc.app _ n))
    obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ v
    have h₀ := (e.map NatGammaTensor.under).src_eq
    have h₁ := (e.map NatGammaTensor.under).tgt_eq
    exact (h₀.symm.trans h₁).trans (NatGammaTensor.under_inc n)
  exact Nat.zero_ne_one ((key 0).symm.trans (key 1))

/-- `Assoc^⊗` is an ∞-operad (`isInfinityOperad_assProj`) and not a symmetric monoidal
∞-category: the fold map `⟨2⟩ → ⟨1⟩` has no coCartesian lift. Its lifts are the multiplications
`x₁x₂` and `x₂x₁`, and neither factors through the other, as a map `⟨1⟩ → ⟨1⟩` of `Assoc^⊗`
cannot reverse the order of a fibre. So the coCartesian lifts of all maps, not only of the inert
ones, are part of the notion. -/
theorem not_isSymmetricMonoidal_assProj : ¬ IsSymmetricMonoidalInfinityCategory assProj.{0} := by
  rintro ⟨⟨-, hl⟩, -⟩
  obtain ⟨e, -, he, hc⟩ := hl (ULift.up (ComposableArrows.mk₀ (show Assoc from (2 : ℕ))))
    (finStarEdge (FinPointed.fold 2)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  obtain ⟨m, k, f, rfl⟩ := exists_eq_edge e
  replace he : finStarEdge.{0} f.toFinPointed = finStarEdge (FinPointed.fold 2) :=
    (assProj_app_edge f).symm.trans he
  have hm : m = 2 := congrArg (fun v : finPointedNerve.{0} _⦋1⦌ => (v.down.left : FinPointed)) he
  have hk : k = 1 := congrArg (fun v : finPointedNerve.{0} _⦋1⦌ => (v.down.right : FinPointed)) he
  subst hm hk
  have h2 : (⟨FinPointed.of 2, FinPointed.of 1, f.toFinPointed⟩ : Σ a b : FinPointed, (a ⟶ b)) =
      ⟨FinPointed.of 2, FinPointed.of 1, FinPointed.fold 2⟩ :=
    congrArg (fun v : finPointedNerve.{0} _⦋1⦌ =>
      (⟨v.down.left, v.down.right, v.down.hom⟩ : Σ a b : FinPointed, (a ⟶ b))) he
  have hf : f.toFinPointed = FinPointed.fold 2 :=
    eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2
  have hmem : ∀ i, i ∈ f.fibre 0 := fun i => (f.mem_fibre i 0).2 (by rw [hf]; rfl)
  let g : Ass.Hom 2 1 := ⟨FinPointed.fold 2, fun _ => (f.fibre 0).reverse,
    fun _ => List.nodup_reverse.2 (f.nodup 0), fun i j => by
      rw [List.mem_reverse, Subsingleton.elim j 0]
      exact ⟨fun _ => rfl, fun _ => hmem i⟩⟩
  obtain ⟨h, h1, -⟩ := exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap Ass.toFinPointed
    (x := show Assoc from (2 : ℕ)) (y := show Assoc from (1 : ℕ)) (z := show Assoc from (1 : ℕ))
    f hc g (𝟙 _) ((Category.comp_id _).trans hf)
  have h3 : (Ass.Hom.fibre h 0).flatMap f.fibre = (f.fibre 0).reverse :=
    congrFun (congrArg Ass.Hom.fibre h1) 0
  have hlen : (f.fibre 0).length = 2 := by
    have h4 := (List.Nodup.getEquivOfForallMemList _ (f.nodup 0) hmem)
    simpa using Fintype.card_congr h4
  match hl : f.fibre 0, hlen with
  | [a, b], _ =>
    have hab : a ≠ b := by
      have := f.nodup 0
      rw [hl] at this
      exact (List.nodup_cons.1 this).1 ∘ fun h => by simp [h]
    match hh : Ass.Hom.fibre h 0 with
    | [] => rw [hh, hl] at h3; simp at h3
    | [c] =>
      rw [hh, hl, Subsingleton.elim c 0] at h3
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hl, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, List.cons.injEq, and_true] at h3
      exact hab h3.1
    | c :: d :: l =>
      have := h.nodup 0
      rw [hh, Subsingleton.elim c d] at this
      simp at this

/-- The trivial ∞-operad `Triv^⊗`, the nerve of the inert maps of `Fin∗`, is an ∞-operad. -/
theorem isInfinityOperad_triv : IsInfinityOperad (arrowsSubcomplex.{u} FinPointed.inert).ι :=
  arrowsSubcomplex.isInfinityOperad_ι_inert

/-- The trivial ∞-operad `Triv^⊗` is not a symmetric monoidal ∞-category: the fold map
`⟨2⟩ → ⟨1⟩` is not inert, so it has no lift to `Triv^⊗` at all. An ∞-operad need not be a
coCartesian fibration. -/
theorem not_isSymmetricMonoidal_triv :
    ¬ IsSymmetricMonoidalInfinityCategory (arrowsSubcomplex.{u} FinPointed.inert).ι := by
  rintro ⟨⟨-, hl⟩, -⟩
  obtain ⟨e, -, he, -⟩ := hl ⟨finStarVertex 2, arrowsSubcomplex.vertex_mem FinPointed.inert_id _⟩
    (finStarEdge (FinPointed.fold 2)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have h1 : FinPointed.inert (finStarEdge.{u} (FinPointed.fold 2)).down.hom := by
    rw [← he]
    exact (arrowsSubcomplex.mem_one_iff FinPointed.inert_id _).1 e.2
  obtain ⟨x, -, hx⟩ := h1 (0 : Fin 1)
  exact absurd ((hx (some (0 : Fin 2)) rfl).trans (hx (some (1 : Fin 2)) rfl).symm) (by decide)

end SymmetricMonoidalExamples

section UnderlyingInclusion

/-! ### The inclusion of the underlying ∞-category `C = C^⊗_⟨1⟩` -/

/-- The underlying ∞-category lies over the vertex `⟨1⟩`: its inclusion followed by `p` is the
constant map at `⟨1⟩`. -/
theorem underlyingι_comp {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) :
    underlyingι p ≫ p = const (finStarVertex 1) := by
  rw [underlyingι, pullback.condition, comp_const]

/-- The inclusion of the underlying ∞-category is a monomorphism: it is the inclusion of a
fibre. -/
theorem mono_underlyingι {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) : Mono (underlyingι p) :=
  haveI : Mono (const (X := Δ[0]) (finStarVertex.{u} 1)) := ⟨fun a b _ => sub_point a b⟩
  inferInstanceAs (Mono (pullback.fst p (const (X := Δ[0]) (finStarVertex.{u} 1))))

/-- The universal property of the fibre: a map `g : A ⟶ C^⊗` lying over the vertex `⟨1⟩` factors
through the inclusion of the underlying ∞-category, in exactly one way. -/
theorem existsUnique_comp_underlyingι {O A : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) (g : A ⟶ O)
    (hg : g ≫ p = const (finStarVertex 1)) :
    ∃! l : A ⟶ underlyingCategory p, l ≫ underlyingι p = g := by
  have := mono_underlyingι p
  refine ⟨pullback.lift g (const (stdSimplex.obj₀Equiv.symm 0)) (by rw [hg, const_comp]; rfl),
    pullback.lift_fst _ _ _, fun l hl => ?_⟩
  rw [← cancel_mono (underlyingι p), hl]
  exact (pullback.lift_fst _ _ _).symm

/-- A map that does not lie over `⟨1⟩` does not factor: no object over `⟨0⟩` is in the
underlying ∞-category. -/
theorem comp_underlyingι_ne {O A : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) (g : A ⟶ O)
    (a : A _⦋0⦌) (ha : p.app _ (g.app _ a) = finStarVertex 0) (l : A ⟶ underlyingCategory p) :
    l ≫ underlyingι p ≠ g := fun h => by
  have h1 := congrArg (fun φ : A ⟶ finPointedNerve.{u} => φ.app _ a)
    (by rw [← h, Category.assoc, underlyingι_comp, comp_const] :
      g ≫ p = const (finStarVertex 1))
  exact absurd (finStarVertex_injective (ha.symm.trans h1)) (by decide)

/-- For `(ℕ, +)`: the object `a` of the underlying category, the discrete category `ℕ`, is
included as the tuple `(a)` with one entry over `⟨1⟩`. -/
theorem inc_comp_underlyingι_natProj :
    NatGammaTensor.inc ≫ underlyingι NatGammaTensor.natProj = NatGammaTensor.unitMap :=
  pullback.lift_fst _ _ _

end UnderlyingInclusion

section CocartesianTransport

/-! ### CoCartesian transport in `(ℕ, +)`: along the fold map a pair goes to its sum -/

/-- In `(ℕ, +)` the pair `(a, b)` over `⟨2⟩` is transported along the map `ρ¹ : ⟨2⟩ → ⟨1⟩` to its
first entry `a`. -/
theorem exists_isCocartesianTransport_natPair_proj :
    ∃ H, IsCocartesianTransport NatGammaTensor.natProj (finStarEdge (FinPointed.proj 2 0))
      NatGammaTensor.natPair (fst _ _ ≫ underlyingι NatGammaTensor.natProj) H :=
  NatGammaTensor.transport_fst

/-- In `(ℕ, +)` the pair `(a, b)` over `⟨2⟩` is transported along the fold map `⟨2⟩ → ⟨1⟩` to the
sum `a + b` (`NatGammaTensor.natTensor_apply`). -/
theorem exists_isCocartesianTransport_natPair_fold :
    ∃ H, IsCocartesianTransport NatGammaTensor.natProj
      (finStarEdge (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0))
      NatGammaTensor.natPair (NatGammaTensor.natTensor ≫ underlyingι NatGammaTensor.natProj) H :=
  NatGammaTensor.transport_tensor

/-- The transport depends on the map of `Fin∗` that it covers: along the fold map the pair
`(a, b)` is not transported to its first entry `a`, as it is along `ρ¹`. -/
theorem not_exists_isCocartesianTransport_natPair_fold_fst :
    ¬ ∃ H, IsCocartesianTransport NatGammaTensor.natProj
      (finStarEdge (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0))
      NatGammaTensor.natPair (fst _ _ ≫ underlyingι NatGammaTensor.natProj) H :=
  fun h => tensorFunctor_natProj_ne_fst ⟨NatGammaTensor.natPair, fst _ _,
    NatGammaTensor.transport_fst, NatGammaTensor.transport_snd, h⟩ rfl

/-- A transport lies over its edge of `N(Fin∗)`. In the simplicial subset of `N(Fin∗)` on the
vertex `⟨1⟩` every edge is coCartesian over `N(Fin∗)`, yet no homotopy from a functor to itself is
a transport along the fold map `⟨2⟩ → ⟨1⟩`, over which nothing lies: not even the constant
homotopy. -/
theorem not_exists_isCocartesianTransport_fullAt_fold
    (F : Δ[0] ⟶ (Subcomplex.fullAt (finStarVertex.{u} 1) : SSet.{u})) :
    ¬ ∃ H, IsCocartesianTransport (Subcomplex.fullAt (finStarVertex.{u} 1)).ι
      (finStarEdge (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0)) F F H := by
  rintro ⟨H, h0, -, hp, -⟩
  have h := congrArg (fun φ => lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ φ) hp
  simp only [← Category.assoc, h0] at h
  rw [lift_snd] at h
  have h' := congrArg (fun φ => (φ.app _ (stdSimplex.obj₀Equiv.symm 0)).down.obj
    (0 : Fin 1)) h
  have hv := Subcomplex.fullAt_vertex (finStarVertex.{u} 1)
    (F.app _ (stdSimplex.obj₀Equiv.symm 0))
  have h2 : (FinPointed.of 1) = FinPointed.of 2 := by
    have := congrArg (fun v : finPointedNerve.{u} _⦋0⦌ => v.down.obj (0 : Fin 1)) hv
    exact this.symm.trans h'
  have h3 := congrArg (fun X : FinPointed => Fintype.card X) h2
  simp [FinPointed.of] at h3

/-- The components of a transport are coCartesian edges. In the product `Δ[1] ⊗ N(Fin∗)` with its
projection to `N(Fin∗)`, the homotopy that runs along `Δ[1]` over the vertex `⟨1⟩` is no transport
along the degenerate edge at `⟨1⟩`: its one component is not coCartesian
(`HornStdSimplex.not_isCocartesianEdge_snd`). -/
theorem not_isCocartesianTransport_snd :
    ¬ IsCocartesianTransport (A := Δ[0]) (snd (Δ[1] : SSet.{u}) finPointedNerve.{u})
      (yonedaEquiv (const (finStarVertex.{u} 1)))
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (const (finStarVertex.{u} 1)))
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (const (finStarVertex.{u} 1)))
      (snd _ _ ≫ lift (𝟙 Δ[1]) (const (finStarVertex.{u} 1))) := by
  rintro ⟨-, -, -, h⟩
  have h' := h (stdSimplex.obj₀Equiv.symm 0)
  rw [lift_snd_assoc, Category.id_comp] at h'
  exact HornStdSimplex.not_isCocartesianEdge_snd _ h'

/-- The homotopy of `not_isCocartesianTransport_snd` joins the two copies of `⟨1⟩` and lies over
the degenerate edge at `⟨1⟩`: of the clauses of a transport it fails only the one on its
components. -/
theorem snd_homotopy_ends_and_over :
    lift (𝟙 (Δ[0] : SSet.{u})) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (snd _ _ ≫ lift (𝟙 Δ[1]) (const (finStarVertex.{u} 1))) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (const (finStarVertex.{u} 1)) ∧
    lift (𝟙 (Δ[0] : SSet.{u})) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
        (snd _ _ ≫ lift (𝟙 Δ[1]) (const (finStarVertex.{u} 1))) =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (const (finStarVertex.{u} 1)) ∧
    (snd (Δ[0] : SSet.{u}) Δ[1] ≫ lift (𝟙 Δ[1]) (const (finStarVertex.{u} 1))) ≫
        snd (Δ[1] : SSet.{u}) finPointedNerve.{u} =
      snd _ _ ≫ yonedaEquiv.symm (yonedaEquiv (const (finStarVertex.{u} 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lift_snd_assoc]; rfl
  · rw [lift_snd_assoc]; rfl
  · rw [Category.assoc, lift_snd, Equiv.symm_apply_apply]

end CocartesianTransport

section NoncommutativeAlgebra

/-! ### An associative algebra object that is not commutative -/

/-- A word of finite sets: `n` of them, the `i`-th with `card i` elements; an object over `⟨n⟩`
of the category of operators of finite sets under product. -/
structure SetWord where
  /-- The length. -/
  n : ℕ
  /-- The numbers of elements. -/
  card : Fin n → ℕ

namespace SetWord

/-- A morphism of words: a based map `α` with, for each place `j` of the target, a map from the
product of the sets of `α⁻¹ {j}` to the set at `j`. -/
@[ext] structure Hom (x y : SetWord) where
  /-- The based map. -/
  base : FinPointed.of x.n ⟶ FinPointed.of y.n
  /-- The multimaps. -/
  map : ∀ j, (∀ i, base.hom.toFun (some i) = some j → Fin (x.card i)) → Fin (y.card j)

instance : Category SetWord where
  Hom := Hom
  id x := ⟨𝟙 _, fun j v => v j rfl⟩
  comp {x y z} f g := ⟨f.base ≫ g.base, fun k v => g.map k fun j hj => f.map j fun i hi =>
    v i (by change g.base.hom.toFun (f.base.hom.toFun (some i)) = _; rw [hi, hj])⟩
  id_comp f := rfl
  comp_id f := rfl
  assoc f g h := rfl

/-- The word forgets to its length. -/
def length : SetWord ⥤ FinPointed where
  obj x := FinPointed.of x.n
  map f := f.base

end SetWord

/-- The product on three letters in which `0` is the unit and `a * b = a` otherwise. -/
def threeMul (a b : Fin 3) : Fin 3 := if a = 0 then b else a

/-- The product on three letters is associative. -/
theorem threeMul_assoc : ∀ a b c, threeMul (threeMul a b) c = threeMul a (threeMul b c) := by
  decide

/-- The letter `0` is the unit. -/
theorem threeMul_zero : ∀ a, threeMul a 0 = a ∧ threeMul 0 a = a := by decide

/-- The product of a list of letters. -/
def threeProd (l : List (Fin 3)) : Fin 3 := l.foldr threeMul 0

/-- The product of a concatenation. -/
theorem threeProd_append (l l' : List (Fin 3)) :
    threeProd (l ++ l') = threeMul (threeProd l) (threeProd l') := by
  induction l with
  | nil => exact ((threeMul_zero _).2).symm
  | cons a l ih =>
    change threeMul a (threeProd (l ++ l')) = threeMul (threeMul a (threeProd l)) (threeProd l')
    rw [ih, threeMul_assoc]

/-- The product of one letter. -/
theorem threeProd_singleton (a : Fin 3) : threeProd [a] = a := (threeMul_zero a).1

/-- The product of a concatenation of lists is the product of their products. -/
theorem threeProd_flatMap {α β : Type} (l : List α) (F : α → List β) (w : β → Fin 3) :
    threeProd ((l.flatMap F).map w) = threeProd (l.map fun j => threeProd ((F j).map w)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, threeProd_append, ih]; rfl

/-- Values on a fibre, extended by the unit. -/
def extendFibre {m n : ℕ} (α : FinPointed.of m ⟶ FinPointed.of n) (j : Fin n)
    (v : ∀ i, α.hom.toFun (some i) = some j → Fin 3) (i : Fin m) : Fin 3 :=
  if h : α.hom.toFun (some i) = some j then v i h else 0

/-- On the fibre the extension is the given value. -/
theorem extendFibre_pos {m n : ℕ} {α : FinPointed.of m ⟶ FinPointed.of n} {j : Fin n}
    (v : ∀ i, α.hom.toFun (some i) = some j → Fin 3) {i : Fin m}
    (h : α.hom.toFun (some i) = some j) : extendFibre α j v i = v i h :=
  dif_pos h

/-- The monoid as a functor to words of finite sets: each fibre is multiplied in its order. -/
def monoidWord : Assoc ⥤ SetWord where
  obj n := ⟨n, fun _ => 3⟩
  map f := ⟨Ass.Hom.toFinPointed f,
    fun j v => threeProd ((Ass.Hom.fibre f j).map (extendFibre _ j v))⟩
  map_id n := SetWord.Hom.ext rfl (heq_of_eq (funext fun j => funext fun v => by
    change threeProd [extendFibre _ j v j] = v j rfl
    rw [threeProd_singleton]
    exact extendFibre_pos v rfl))
  map_comp {x y z} f g := SetWord.Hom.ext rfl (heq_of_eq (funext fun k => funext fun v => by
    change threeProd (((Ass.Hom.fibre g k).flatMap (Ass.Hom.fibre f)).map (extendFibre _ k v)) =
      threeProd ((Ass.Hom.fibre g k).map (extendFibre _ k fun j hj =>
        threeProd ((Ass.Hom.fibre f j).map (extendFibre _ j _))))
    rw [threeProd_flatMap]
    refine congrArg threeProd (List.map_congr_left fun j hj => ?_)
    rw [extendFibre_pos _ ((Ass.Hom.mem_fibre g j k).1 hj)]
    refine congrArg threeProd (List.map_congr_left fun i hi => ?_)
    rw [extendFibre_pos _ ((Ass.Hom.mem_fibre f i j).1 hi)]
    exact extendFibre_pos v _))

/-- The nerve of the words of finite sets, over `N(Fin∗)`. -/
def setWordProj : uliftFunctor.{0}.obj (nerve SetWord) ⟶ finPointedNerve.{0} :=
  uliftFunctor.{0}.map (nerveMap SetWord.length)

/-- The algebra of the monoid. -/
def monoidAlgebra : assNerve.{0} ⟶ uliftFunctor.{0}.obj (nerve SetWord) :=
  uliftFunctor.{0}.map (nerveMap monoidWord)

/-- The three-element monoid is an associative algebra object of finite sets under product. -/
theorem isAssociativeAlgebra_monoidAlgebra :
    IsAssociativeAlgebra setWordProj monoidAlgebra := by
  refine ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hin : FinPointed.inert (Ass.toFinPointed.map f) := he.1
  obtain ⟨s, hs⟩ := LMCocartesian.exists_inert_section (m := x) (n := y) f.toFinPointed hin
  have key := isCocartesianEdge_uliftFunctor_nerveMap.{0} SetWord.length (monoidWord.map f)
    fun {z} g w hw => by
      have hb : ∀ i, w.hom.toFun (f.toFinPointed.hom.toFun (some i)) = g.base.hom.toFun (some i) :=
        fun i => congrArg (fun φ : FinPointed.of x ⟶ FinPointed.of z.n => φ.hom.toFun (some i)) hw
      have hfix : ∀ (j : Fin y) (v : ∀ i, f.toFinPointed.hom.toFun (some i) = some j → Fin 3),
          threeProd ((f.fibre j).map (extendFibre _ j v)) = v (s j) ((hs _ _).2 rfl) := fun j v => by
        rw [LMCocartesian.fibre_eq_singleton f s hs j, List.map_singleton, threeProd_singleton]
        exact extendFibre_pos v _
      refine ⟨(⟨w, fun k v => g.map k fun i hi =>
        match hc : f.toFinPointed.hom.toFun (some i) with
        | some j => v j (by have := hb i; rw [hc, hi] at this; exact this)
        | none => absurd ((hb i).trans hi) (by
            rw [hc]; intro h'; exact absurd (w.hom.map_point.symm.trans h') (by simp))⟩ :
          monoidWord.obj y ⟶ z), ⟨rfl, ?_⟩, ?_⟩
      · obtain ⟨gb, gm⟩ := g
        obtain rfl : (monoidWord.map f).base ≫ w = gb := hw
        refine SetWord.Hom.ext rfl (heq_of_eq (funext fun k => funext fun v => ?_))
        refine congrArg (gm k) (funext fun i => funext fun hi => ?_)
        split
        · rename_i j hc
          refine (hfix j _).trans ?_
          obtain rfl : i = s j := (hs i j).1 hc
          rfl
        · rename_i hc
          exact absurd ((hb i).trans hi) (by
            rw [hc]; intro h'; exact absurd (w.hom.map_point.symm.trans h') (by simp))
      · rintro ⟨hbase, hmap⟩ ⟨hl, hh⟩
        obtain rfl : hbase = w := hl
        subst hh
        refine SetWord.Hom.ext rfl (heq_of_eq (funext fun k => funext fun v => ?_))
        refine congrArg (hmap k) (funext fun j => funext fun hj => ?_)
        refine Eq.symm ((hfix j _).trans ?_)
        beta_reduce
        split
        · rename_i j' hc
          obtain rfl : j' = j := Option.some_injective _ (hc.symm.trans ((hs _ _).2 rfl))
          rfl
        · rename_i hc
          exact absurd (hc.symm.trans ((hs (s j) j).2 rfl)) (by simp)
  have he' : ((ULift.up (ComposableArrows.mk₁ (monoidWord.map f))) :
      (uliftFunctor.{0}.obj (nerve SetWord)) _⦋1⦌) =
        monoidAlgebra.app (op ⦋1⦌)
          ((ULift.up (ComposableArrows.mk₁ f)) : (assNerve.{0}) _⦋1⦌) :=
    ULift.ext _ _ (nerveMap_app_mk₁ monoidWord f).symm
  exact he' ▸ key

/-- The two multiplications of two letters have different images. -/
theorem monoidWord_map_mul_ne :
    monoidWord.map (X := (2 : ℕ)) (Y := (1 : ℕ)) mulAss ≠
      monoidWord.map (X := (2 : ℕ)) (Y := (1 : ℕ)) assFoldRev := by
  intro h
  have h' := congrArg (fun φ : SetWord.Hom ⟨2, fun _ => 3⟩ ⟨1, fun _ => 3⟩ =>
    φ.map 0 fun i _ => (![1, 2] : Fin 2 → Fin 3) i) h
  exact absurd h' (by decide)

/-- The algebra of a noncommutative monoid does not factor through `N(Assoc^⊗) → N(Fin∗)`: it is
no commutative algebra object. -/
theorem monoidAlgebra_not_factor :
    ¬ ∃ B : finPointedNerve.{0} ⟶ uliftFunctor.{0}.obj (nerve SetWord),
      assProj.{0} ≫ B = monoidAlgebra := by
  rintro ⟨B, hB⟩
  have hp : assProj.{0}.app _ (assEdge mulAss) = assProj.{0}.app _ (assEdge assFoldRev) := by
    rw [assProj_app_edge, assProj_app_edge]
    exact congrArg finStarEdge (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
      cases o <;> rfl)))
  have h1 : monoidAlgebra.app _ (assEdge mulAss) = monoidAlgebra.app _ (assEdge assFoldRev) := by
    rw [← hB]; exact congrArg (B.app _) hp
  refine monoidWord_map_mul_ne ?_
  have h2 : ComposableArrows.mk₁ (monoidWord.map mulAss) =
      ComposableArrows.mk₁ (monoidWord.map (X := (2 : ℕ)) (Y := (1 : ℕ)) assFoldRev) :=
    (nerveMap_app_mk₁ monoidWord mulAss).symm.trans ((congrArg ULift.down h1).trans
      (nerveMap_app_mk₁ monoidWord assFoldRev))
  have h3 : monoidWord.map (X := (2 : ℕ)) (Y := (1 : ℕ)) mulAss =
      eqToHom rfl ≫ monoidWord.map (X := (2 : ℕ)) (Y := (1 : ℕ)) assFoldRev ≫ eqToHom rfl :=
    Functor.congr_hom h2 (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  simpa using h3

end NoncommutativeAlgebra

section NoTensorFunctor

/-! ### A product with two points has no tensor functor -/

/-- A homotopy into a constant simplicial set has the same label at both ends. -/
theorem label_eq_of_homotopy {A : SSet.{0}} {S : Type}
    (H : A ⊗ Δ[1] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) (a : A _⦋0⦌) :
    (lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H).app _ a =
      (lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H).app _ a := by
  let e : (A ⊗ Δ[1] : SSet.{0}) _⦋1⦌ := (A.σ 0 a, SSet.yonedaEquiv (𝟙 Δ[1]))
  have h0 : (lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 0))).app _ a =
      (A ⊗ Δ[1] : SSet.{0}).δ 1 e :=
    Prod.ext (A.δ_comp_σ_succ_apply (0 : Fin 1) a).symm
      (DFunLike.ext _ _ fun j => by fin_cases j; rfl)
  have h1 : (lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 1))).app _ a =
      (A ⊗ Δ[1] : SSet.{0}).δ 0 e :=
    Prod.ext (A.δ_comp_σ_self_apply (0 : Fin 1) a).symm
      (DFunLike.ext _ _ fun j => by fin_cases j; rfl)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, h0, h1]
  exact (NatTrans.naturality_apply H (SimplexCategory.δ (1 : Fin 2)).op e).trans
    (NatTrans.naturality_apply H (SimplexCategory.δ (0 : Fin 2)).op e).symm

/-- The object over `⟨1⟩` with a given label. -/
def labelled (b : Bool) :
    (underlyingCategory (fst finPointedNerve.{0}
      ((Functor.const SimplexCategoryᵒᵖ).obj Bool))) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (lift (const (finStarVertex 1)) (const b)) (𝟙 _)
    (by rw [lift_fst, Category.id_comp]))

/-- The projection of `N(Fin∗) × {0, 1}` to `N(Fin∗)` has no tensor functor: the transports to the
two members would make every two labels equal. -/
theorem isEmpty_tensorFunctor_fst_discrete :
    IsEmpty (TensorFunctor (fst finPointedNerve.{0}
      ((Functor.const SimplexCategoryᵒᵖ).obj Bool))) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨H, h0, h1, -, -⟩ := T.transport_fst
  obtain ⟨G, g0, g1, -, -⟩ := T.transport_snd
  let x : (underlyingCategory (fst finPointedNerve.{0}
      ((Functor.const SimplexCategoryᵒᵖ).obj Bool)) ⊗ underlyingCategory (fst finPointedNerve.{0}
      ((Functor.const SimplexCategoryᵒᵖ).obj Bool)) : SSet.{0}) _⦋0⦌ :=
    (labelled false, labelled true)
  have eh := label_eq_of_homotopy (H ≫ snd _ _) x
  have eg := label_eq_of_homotopy (G ≫ snd _ _) x
  rw [← Category.assoc, h0, ← Category.assoc, h1] at eh
  rw [← Category.assoc, g0, ← Category.assoc, g1] at eg
  have key : ∀ b, (underlyingι (fst finPointedNerve.{0}
      ((Functor.const SimplexCategoryᵒᵖ).obj Bool)) ≫ snd _ _).app _ (labelled b) = b := fun b => by
    rw [labelled, ← yonedaEquiv_comp, pullback.lift_fst_assoc, lift_snd]
    rfl
  exact Bool.false_ne_true ((key false).symm.trans ((eh.symm.trans eg).trans (key true)))

end NoTensorFunctor

end SymmetricMonoidalBasicSanity

