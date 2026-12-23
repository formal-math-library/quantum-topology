import Canon.AlgebraicTopology.Quasicategory.Operad.FunctionOperad
import Canon.AlgebraicTopology.Quasicategory.Monad.Module
import Canon.Lemmas.ComplementaryLemmas.Operad.ContractibleFibre
import Canon.Lemmas.ComplementaryLemmas.TensorFunctor.ExistsUnique
import Canon.Lemmas.DerivedGeometry.ContractiblePrestack

universe u

open CategoryTheory Limits MonoidalCategory
open MonoidalClosed CartesianMonoidalCategory
open Simplicial Opposite SSet

noncomputable section

namespace FunctionOperadSanity

open ComplementaryLemmas

/-- The vertex of `Fun(Δ¹, O)` named by an edge of `O`. -/
def arrowVertex {P : SSet.{u}} (a : P _⦋1⦌) :
    ((ihom Δ[1]).obj P) _⦋0⦌ :=
  yonedaEquiv <| curry <|
    fst Δ[1] Δ[0] ≫ yonedaEquiv.symm a

/-- `edgeOfArrowVertex` recovers the edge named by `arrowVertex`. -/
theorem edgeOfArrowVertex_arrowVertex {P : SSet.{u}} (a : P _⦋1⦌) :
    edgeOfArrowVertex (arrowVertex a) = a := by
  simp [edgeOfArrowVertex, arrowVertex, uncurry_curry]

/-- `ofPartial f` extends `f` by `∗ ↦ ∗`. -/
theorem toFun_ofPartial {a b : ℕ} (t : Fin a → Option (Fin b))
    (z : Option (Fin a)) :
    (FinPointed.ofPartial t).hom.toFun z = z.bind t :=
  rfl

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` is inert. -/
theorem inert_rho :
    FinPointed.inert (FinPointed.proj 2 0) := by
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  refine ⟨some 0, rfl, ?_⟩
  rintro (_ | k) hk
  · change none = _ at hk
    cases hk
  · simp only [FinPointed.proj, toFun_ofPartial, Option.bind_some] at hk
    split_ifs at hk with h
    subst h
    rfl

/-- The fold map `⟨2⟩ → ⟨1⟩` is not inert. -/
theorem not_inert_fold : ¬ FinPointed.inert (FinPointed.fold 2) := by
  intro hin
  obtain ⟨x, -, huniq⟩ := hin 0
  have h₀ := huniq (some 0) rfl
  have h₁ := huniq (some 1) rfl
  exact absurd (h₀.trans h₁.symm) (by simp)

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` is not active. -/
theorem not_active_rho : ¬ FinPointed.IsActive (FinPointed.proj 2 0) := by
  intro hact
  have hbad := hact (some 1) (by simp [FinPointed.proj, toFun_ofPartial])
  exact absurd hbad (by simp)

/-- Every edge is `𝟙`-coCartesian. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (s : X _⦋1⦌) :
    IsCocartesianEdge (𝟙 X) s :=
  fun _ _ b _ hsq =>
    ⟨⟨{ l := b
        fac_left := by simpa using hsq.w.symm
        fac_right := by simp }⟩⟩

/-- `{⟨1⟩} ⟶ N(Fin∗)` is not an ∞-operad (nothing over `⟨0⟩`). -/
theorem not_isInfinityOperad_point : ¬ IsInfinityOperad
    (const (X := Δ[0]) (finStarVertex.{u} 1)) := by
  intro hop
  obtain ⟨-, -, -, hprod⟩ := hop
  obtain ⟨v, -, hv, -⟩ := hprod 0 Fin.elim0 fun i => i.elim0
  have hbad := congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => (a.down.obj 0 : FinPointed)) hv
  exact absurd hbad (by decide : (1 : ℕ) ≠ 0)

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` is an object of `Fun^in(Δ¹, N(Fin∗))`. -/
theorem rho_mem_inertArrowCategory : arrowVertex (finStarEdge (FinPointed.proj 2 0)) ∈
    (inertArrowCategory (𝟙 finPointedNerve.{u})).obj
      (op ⦋0⦌) := by
  refine InfinityOperad.Aux.mem_largestWith_of_forall fun θ => ?_
  rw [Subsingleton.elim θ (𝟙 _), op_id, Functor.map_id_apply, edgeOfArrowVertex_arrowVertex]
  refine ⟨inert_rho, ?_⟩
  exact isCocartesianEdge_id _

/-- The (active) fold map `⟨2⟩ → ⟨1⟩` is not an object of `Fun^in(Δ¹, N(Fin∗))`. -/
theorem fold_not_mem_inertArrowCategory : arrowVertex (finStarEdge (FinPointed.fold 2)) ∉
    (inertArrowCategory (𝟙 finPointedNerve.{u})).obj
      (op ⦋0⦌) := by
  intro hmem
  have hin := InfinityOperad.Aux.of_mem_largestWith hmem
  simp only [edgeOfArrowVertex_arrowVertex] at hin
  exact not_inert_fold hin.1

/-- `ρⁱ : ⟨n⟩ → ⟨1⟩` is inert. -/
theorem inert_proj (m : ℕ) (t : Fin m) :
    FinPointed.inert (FinPointed.proj m t) := by
  intro j
  refine ⟨some t, ?_, ?_⟩
  · simp [toFun_ofPartial, FinPointed.proj, Subsingleton.elim j 0]
  · rintro (_ | k) hk
    · simp [toFun_ofPartial, FinPointed.proj] at hk
    · rcases eq_or_ne k t with rfl | hne
      · rfl
      · simp [toFun_ofPartial, FinPointed.proj, hne] at hk

/-- The fold map `⟨n⟩ → ⟨1⟩` is active. -/
theorem isActive_fold (m : ℕ) :
    FinPointed.IsActive (FinPointed.fold m) := by
  rintro (_ | k) hk
  · rfl
  · exact (Option.some_ne_none (0 : Fin 1) hk).elim

/-- `yonedaEquiv.symm g` sends the vertex `0` of `Δ¹` to the source of `g`. -/
theorem yonedaEquiv_symm_app_zero {X : SSet.{u}} (s : X _⦋1⦌) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm 0) =
      X.δ 1 s := by
  have hδ : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌).down =
      SimplexCategory.δ 1 := by
    apply SimplexCategory.Hom.ext
    ext k
    fin_cases k
    rfl
  change X.map _ s = X.map _ s
  rw [hδ]

/-- `yonedaEquiv.symm g` sends the vertex `1` of `Δ¹` to the target of `g`. -/
theorem yonedaEquiv_symm_app_one {X : SSet.{u}} (s : X _⦋1⦌) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm 1) =
      X.δ 0 s := by
  have hδ : (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌).down =
      SimplexCategory.δ 0 := by
    apply SimplexCategory.Hom.ext
    ext k
    fin_cases k
    rfl
  change X.map _ s = X.map _ s
  rw [hδ]

/-- The fibre of `𝟙 X` over `x` maps to `X` constantly at `x`. -/
theorem fst_fiber_id {X : SSet.{u}} (v : X _⦋0⦌) :
    pullback.fst (𝟙 X) (const v) =
      (const v : fiber (𝟙 X) v ⟶ X) := by
  have hsq := pullback.condition (f := 𝟙 X) (g := const (X := Δ[0]) v)
  rw [Category.comp_id, comp_const] at hsq
  exact hsq

/-- Along an edge `g : x → y`, every functor between the fibres (points) of `𝟙 X` is
induced by `g`. -/
theorem isFibreTransport_id {X : SSet.{u}} (s : X _⦋1⦌) {a b : X _⦋0⦌}
    (ha : X.δ 1 s = a) (hb : X.δ 0 s = b)
    (T : fiber (𝟙 X) a ⟶ fiber (𝟙 X) b) :
    IsFibreTransport (𝟙 X) s T := by
  refine ⟨snd _ _ ≫ yonedaEquiv.symm s, ?_, ?_, Category.comp_id _,
    fun _ => isCocartesianEdge_id _⟩
  · rw [lift_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, ha, fst_fiber_id]
  · rw [lift_snd_assoc, const_comp, yonedaEquiv_symm_app_one, hb, fst_fiber_id, comp_const]

/-- The fibre of `𝟙 X` over a vertex is a point. -/
def isTerminal_fiber_id {X : SSet.{u}} (v : X _⦋0⦌) :
    IsTerminal (fiber (𝟙 X) v) :=
  IsTerminal.ofUniqueHom
    (fun S => pullback.lift (stdSimplex.isTerminalObj₀.from S ≫ const v)
      (stdSimplex.isTerminalObj₀.from S) (by simp))
    fun S m => pullback.hom_ext (by simp only [fst_fiber_id, comp_const]) <|
      stdSimplex.isTerminalObj₀.hom_ext _ _

/-- `Fun(K, X)` is a point when `X` is. -/
def isTerminal_ihom (B : SSet.{u}) {Y : SSet.{u}}
    (hY : IsTerminal Y) : IsTerminal ((ihom B).obj Y) :=
  IsTerminal.ofUniqueHom (fun S => curry (hY.from _)) fun S m => by
    rw [← curry_uncurry m]; exact congrArg curry (hY.hom_ext _ _)

/-- A product of points is a point. -/
def isTerminal_tensor {P Q : SSet.{u}}
    (hP : IsTerminal P) (hQ : IsTerminal Q) : IsTerminal (P ⊗ Q) :=
  IsTerminal.ofUniqueHom
    (fun S => lift (hP.from S) (hQ.from S))
    fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hP.hom_ext _ _) (hQ.hom_ext _ _)

/-- A pullback of points is a point. -/
def isTerminal_pullback {P Q R : SSet.{u}} (a : P ⟶ R) (b : Q ⟶ R)
    (hP : IsTerminal P) (hQ : IsTerminal Q) (hR : IsTerminal R) :
    IsTerminal (pullback a b) :=
  IsTerminal.ofUniqueHom
    (fun S => pullback.lift (hP.from S) (hQ.from S) (hR.hom_ext _ _))
    fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _)

/-- Every vertex of a point is initial. -/
theorem isHomInitial_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T)
    (t : T _⦋0⦌) : IsHomInitial T t := fun w => by
  have hMap : IsTerminal (homSpace T t w) := by
    unfold homSpace
    exact isTerminal_pullback _ _ (isTerminal_ihom _ hT)
      stdSimplex.isTerminalObj₀ (isTerminal_tensor hT hT)
  have hIso : IsIso (toUnit (homSpace T t w)) :=
    isIso_of_isTerminal hMap isTerminalTensorUnit _
  exact fun _ _ _ _ => inferInstance

/-- `sHom A X` is a point when `X` is. -/
def isTerminal_sHom (B : SSet.{u}) {Y : SSet.{u}}
    (hY : IsTerminal Y) : IsTerminal (SimplicialCategory.sHom B Y) :=
  isTerminal_ihom B hY

/-- The cocone ∞-category of a diagram in a point is a point. -/
def isTerminal_coconeSpace {J Y : SSet.{u}} (d : J ⟶ Y)
    (hY : IsTerminal Y) : IsTerminal (coconeSpace d) :=
  isTerminal_pullback _ _ (isTerminal_ihom _ (isTerminal_sHom _ hY)) hY
    (isTerminal_tensor (isTerminal_ihom _ (isTerminal_sHom _ hY))
      (isTerminal_ihom _ (isTerminal_sHom _ hY)))

/-- A point has one vertex. -/
theorem vertex_eq_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) (v w : Y _⦋0⦌) : v = w := by
  refine yonedaEquiv.symm.injective ?_
  exact hY.hom_ext _ _

/-- The non-active `ρ¹` has no tensor product functor `ρ¹_⊗` in `N(Fin∗)`. -/
theorem not_isMultimorphismTensorFunctor_rho {m : ℕ} (a b : finPointedNerve.{u} _⦋0⦌)
    (Y : Fin m → finPointedNerve.{u} _⦋0⦌) (r : Fin m → finPointedNerve.{u} _⦋1⦌)
    (T : (∏ᶜ fun k => fiber (𝟙 finPointedNerve.{u}) (Y k)) ⟶
      fiber (𝟙 finPointedNerve.{u}) b) :
    ¬ IsMultimorphismTensorFunctor (𝟙 _) (𝟙 _) a Y r
      (finStarEdge (FinPointed.proj 2 0)) T := by
  intro hT
  obtain ⟨-, -, -, -, S, U, -, hU, -⟩ := hT
  exact not_active_rho hU.1.1

/-- The non-active `ρ¹` induces no operation on the fibres of `Fun(N(Fin∗), N(Fin∗))^⊗`. -/
theorem not_isFunctionOperadFiberOperation_rho {m : ℕ} (a b : finPointedNerve.{u} _⦋0⦌)
    (Y : Fin m → finPointedNerve.{u} _⦋0⦌) (r : Fin m → finPointedNerve.{u} _⦋1⦌)
    (T : ∀ k, fiber (𝟙 finPointedNerve.{u}) (Y k) ⟶
      fiber (𝟙 finPointedNerve.{u}) (Y k))
    (U : fiber (𝟙 finPointedNerve.{u}) b ⟶
      fiber (𝟙 finPointedNerve.{u}) b) :
    ¬ IsFunctionOperadFiberOperation (𝟙 _) (𝟙 _) (𝟙 _) a Y r
      (finStarEdge (FinPointed.proj 2 0)) T U := by
  intro hop
  obtain ⟨V, W, hV, -, -⟩ := hop
  exact not_isMultimorphismTensorFunctor_rho a b Y r V hV

/-- The edges `ρⁱ : ⟨2⟩ → ⟨1⟩` of `N(Fin∗)`. -/
abbrev rhoTwo (k : Fin 2) : finPointedNerve.{u} _⦋1⦌ :=
  finStarEdge (FinPointed.proj 2 k)

/-- At `Comm^⊗ = N(Fin∗)` with `p = 𝟙`, every `F : C_⟨1⟩ × C_⟨1⟩ → C_⟨1⟩` is the tensor product
functor of the fold `⟨2⟩ → ⟨1⟩`, split by `ρ¹, ρ²`. -/
theorem isMultimorphismTensorFunctor_fold (T : (∏ᶜ fun _ : Fin 2 =>
      fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1)) ⟶ fiber (𝟙 finPointedNerve.{u})
        (finStarVertex 1)) :
    IsMultimorphismTensorFunctor (𝟙 _) (𝟙 _) (finStarVertex 2)
      (fun _ => finStarVertex 1) rhoTwo
      (finStarEdge (FinPointed.fold 2)) T := by
  have hpt := isTerminal_fiber_id (X := finPointedNerve.{u})
  refine ⟨rfl,
    fun k => ⟨⟨inert_proj 2 k, isCocartesianEdge_id _⟩,
      ULift.ext _ _ <| ComposableArrows.ext₀ rfl,
      ULift.ext _ _ <| ComposableArrows.ext₀ rfl,
      rfl⟩,
    ULift.ext _ _ <| ComposableArrows.ext₀ rfl,
    ULift.ext _ _ <| ComposableArrows.ext₀ rfl,
    (hpt _).from _,
    (hpt _).from _,
    fun k => ⟨(hpt _).from _,
      isFibreTransport_id _ (by exact ULift.ext _ _ <| ComposableArrows.ext₀ rfl)
        (by exact ULift.ext _ _ <| ComposableArrows.ext₀ rfl) _,
      areEquivalentFunctors_of_eq ((hpt _).hom_ext _ _)⟩,
    ⟨⟨isActive_fold 2, ULift.ext _ _ <| ComposableArrows.ext₀ rfl⟩,
      isFibreTransport_id _ (by exact ULift.ext _ _ <| ComposableArrows.ext₀ rfl)
        (by exact ULift.ext _ _ <| ComposableArrows.ext₀ rfl) _⟩,
    ?_⟩
  exact areEquivalentFunctors_of_eq ((hpt _).hom_ext _ _)

/-- `n = 0`: the binary fold `⟨2⟩ → ⟨1⟩` is not an element of `Mul(∅, ⟨1⟩)` of `Comm^⊗`, since its
source lies over `⟨2⟩`, not `⟨0⟩`. -/
theorem not_isMultimorphismTensorFunctor_nullary_fold
    (b : finPointedNerve.{u} _⦋0⦌)
    (T : (∏ᶜ fun k : Fin 0 => fiber (𝟙 finPointedNerve.{u}) (Fin.elim0 k)) ⟶
      fiber (𝟙 finPointedNerve.{u}) b) :
    ¬ IsMultimorphismTensorFunctor (𝟙 _) (𝟙 _) (finStarVertex 2)
      Fin.elim0 Fin.elim0 (finStarEdge (FinPointed.fold 2)) T := by
  intro hT
  have hbad := congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => (a.down.obj 0 : FinPointed)) hT.1
  exact absurd hbad (by decide : (2 : ℕ) ≠ 0)

/-- Into a point every `(Ψ, η)` has the universal property of a left Kan extension (the
comma is a point). -/
theorem isLeftKanExtension_of_isTerminal {K L M : SSet.{u}} (j : L ⟶ K) (p : L ⟶ M)
    (hM : IsTerminal M) (q : K ⟶ M) (h : Δ[1] ⊗ L ⟶ M) :
    IsUniversalUnit j p q h := by
  have hLM := isTerminal_sHom L hM
  have hComma : IsTerminal (comma (curry (fst L Δ[0] ≫ p) : Δ[0] ⟶ SimplicialCategory.sHom L M)
      (eHomWhiskerRight SSet j M)) :=
    isTerminal_pullback _ _ (isTerminal_sHom _ hLM)
      (isTerminal_tensor stdSimplex.isTerminalObj₀ (isTerminal_sHom _ hM))
      (isTerminal_tensor (isTerminal_sHom _ hLM) (isTerminal_sHom _ hLM))
  refine ⟨yonedaEquiv (hComma.from Δ[0]), ?_, ?_, isHomInitial_of_isTerminal hComma _⟩
  · exact (isTerminal_sHom _ hLM).hom_ext _ _
  · exact (isTerminal_sHom _ hM).hom_ext _ _

/-- The fibre formula at `Comm^⊗` with `p = q = 𝟙` and `φ` the fold: every `G` is the operation
induced by any `(F₁, F₂)`, `G(c)` being the apex of a colimit cocone and `G` a left Kan extension
(both initial in a point). -/
theorem isFunctionOperadFiberOperation_fold (T : ∀ _ : Fin 2,
      fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1) ⟶ fiber (𝟙 finPointedNerve.{u})
        (finStarVertex 1))
    (U : fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1) ⟶ fiber (𝟙 finPointedNerve.{u})
      (finStarVertex 1)) :
    IsFunctionOperadFiberOperation (𝟙 _) (𝟙 _) (𝟙 _) (finStarVertex 2)
      (fun _ => finStarVertex 1) rhoTwo
      (finStarEdge (FinPointed.fold 2)) T U := by
  have hpt := isTerminal_fiber_id (finStarVertex.{u} 1)
  refine ⟨hpt.from _, hpt.from _, isMultimorphismTensorFunctor_fold _,
    isMultimorphismTensorFunctor_fold _, fun z => ?_, hpt.from _,
    isLeftKanExtension_of_isTerminal _ _ hpt _ _⟩
  have hCocone := isTerminal_coconeSpace (comma.toProd (hpt.from _) (const (X := Δ[0]) z) ≫
    fst _ _ ≫ Limits.Pi.map T ≫ hpt.from _) hpt
  refine ⟨yonedaEquiv (hCocone.from Δ[0]), isHomInitial_of_isTerminal hCocone _, ?_⟩
  exact vertex_eq_of_isTerminal hpt _ _

/-- A functor equivalent to a tensor product functor is one: these functors are well defined up to
equivalence. -/
theorem isMultimorphismTensorFunctor_congr {O C : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}}
    {p : C ⟶ O} {n : ℕ} {x y : O _⦋0⦌} {X : Fin n → O _⦋0⦌} {ρ : Fin n → O _⦋1⦌} {φ : O _⦋1⦌}
    {F F' : (∏ᶜ fun i => fiber p (X i)) ⟶ fiber p y}
    (h : IsMultimorphismTensorFunctor pO p x X ρ φ F) (e : InfinityCat.AreEquivalentFunctors F' F) :
    IsMultimorphismTensorFunctor pO p x X ρ φ F' := by
  obtain ⟨h₁, h₂, h₃, h₄, s, G, hs, hG, hF⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, s, G, hs, hG, ⟨e.some ≪≫ hF.some⟩⟩

/-- In an `O`-monoidal ∞-category every operation has a tensor product functor, and any two of them
are equivalent. -/
theorem exists_isMultimorphismTensorFunctor {O C : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}}
    {p : C ⟶ O} (h : IsOMonoidal pO p) {n : ℕ} {x y : O _⦋0⦌} {X : Fin n → O _⦋0⦌}
    {ρ : Fin n → O _⦋1⦌} (hx : pO.app _ x = finStarVertex n)
    (hρ : ∀ i, IsInertOver pO (ρ i) ∧ O.δ 1 (ρ i) = x ∧ O.δ 0 (ρ i) = X i ∧
      pO.app _ (ρ i) = finStarEdge (FinPointed.proj n i))
    {φ : O _⦋1⦌} (hφ : IsMultimorphism pO φ) (hφx : O.δ 1 φ = x) (hφy : O.δ 0 φ = y) :
    ∃ F, IsMultimorphismTensorFunctor pO p x (y := y) X ρ φ F ∧
      ∀ F', IsMultimorphismTensorFunctor pO p x X ρ φ F' → InfinityCat.AreEquivalentFunctors F' F :=
  have ⟨F, hF⟩ := TensorFunctor.exists_isMultimorphismTensorFunctor h hx hρ hφ hφx hφy
  ⟨F, hF, fun _ hF' => TensorFunctor.areEquivalentFunctors_of_isMultimorphismTensorFunctor h hF' hF⟩

section TwoIsomorphicObjects

/-- A symmetric monoidal ∞-category with two isomorphic objects and one arrow between any two
objects: the projection `Comm^⊗ × E → Comm^⊗`, where `E` is the nerve of the indiscrete category
on two objects. -/
abbrev pairProj :
    finPointedNerve.{u} ⊗ nerve (Codiscrete (ULift.{u} Bool)) ⟶ finPointedNerve.{u} :=
  fst _ _

/-- `pairProj` is a trivial fibration, so its fibres are contractible. -/
theorem trivialFibrations_pairProj : trivialFibrations pairProj.{u} :=
  DerivedGeometry.trivialFibrations_fst_nerve_codiscrete _ ⟨true⟩

/-- On `pairProj` every functor `C_⟨1⟩ × C_⟨1⟩ → C_⟨1⟩` is a tensor product functor of the fold
`⟨2⟩ → ⟨1⟩`.  A functor `s` from `C_⟨1⟩ × C_⟨1⟩`, with four objects, to `C_⟨2⟩`, with two, followed
by the functors of `ρ¹` and `ρ²` is equivalent to the two projections, but never equal to them. -/
theorem isMultimorphismTensorFunctor_pair
    (F : (∏ᶜ fun _ : Fin 2 => fiber pairProj.{u} (finStarVertex 1)) ⟶
      fiber pairProj.{u} (finStarVertex 1)) :
    IsMultimorphismTensorFunctor (𝟙 _) pairProj.{u} (finStarVertex 2) (fun _ => finStarVertex 1)
      rhoTwo (finStarEdge (FinPointed.fold 2)) F := by
  have e₀ (i : Fin 2) : finPointedNerve.{u}.δ 1 (rhoTwo i) = finStarVertex 2 :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have e₁ (i : Fin 2) : finPointedNerve.{u}.δ 0 (rhoTwo i) = finStarVertex 1 :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have e₂ : finPointedNerve.{u}.δ 1 (finStarEdge (FinPointed.fold 2)) = finStarVertex 2 :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have e₃ : finPointedNerve.{u}.δ 0 (finStarEdge (FinPointed.fold 2)) = finStarVertex 1 :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  let v (n : ℕ) : (fiber pairProj.{u} (finStarVertex n)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (lift (const (finStarVertex n)) (const (X := Δ[0])
      (nerveEquiv.symm ⟨⟨true⟩⟩))) (𝟙 Δ[0]) (by simp))
  exact ⟨rfl, fun i => ⟨⟨inert_proj 2 i, isCocartesianEdge_id _⟩, e₀ i, e₁ i, rfl⟩, e₂, e₃,
    const (v 2), const (v 1), fun i => ⟨const (v 1),
      isFibreTransport_of_trivialFibrations trivialFibrations_pairProj (e₀ i) (e₁ i) _,
      areEquivalentFunctors_fiber trivialFibrations_pairProj _ _⟩,
    ⟨⟨isActive_fold 2, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩,
      isFibreTransport_of_trivialFibrations trivialFibrations_pairProj e₂ e₃ _⟩,
    areEquivalentFunctors_fiber trivialFibrations_pairProj _ _⟩

/-- The binary operation of `Fun(C, D)^⊗` for `C^⊗` the symmetric monoidal ∞-category `pairProj` and
`D^⊗ = Comm^⊗`: it carries every pair of functors `C_⟨1⟩ → D_⟨1⟩` to the one functor there is. -/
theorem isFunctionOperadFiberOperation_pair
    (F : ∀ _ : Fin 2, fiber pairProj.{u} (finStarVertex 1) ⟶
      fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1))
    (G : fiber pairProj.{u} (finStarVertex 1) ⟶
      fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1)) :
    IsFunctionOperadFiberOperation (𝟙 _) pairProj.{u} (𝟙 _) (finStarVertex 2)
      (fun _ => finStarVertex 1) rhoTwo (finStarEdge (FinPointed.fold 2)) F G := by
  have hT := isTerminal_fiber_id (finStarVertex.{u} 1)
  let Tc : (∏ᶜ fun _ : Fin 2 => fiber pairProj.{u} (finStarVertex 1)) ⟶
    fiber pairProj.{u} (finStarVertex 1) := Pi.π _ 0
  refine ⟨Tc, hT.from _, isMultimorphismTensorFunctor_pair _,
    isMultimorphismTensorFunctor_fold _, fun c => ?_, hT.from _,
    isLeftKanExtension_of_isTerminal _ _ hT _ _⟩
  have hC := isTerminal_coconeSpace (comma.toProd Tc (const (X := Δ[0]) c) ≫
    fst _ _ ≫ Limits.Pi.map F ≫ hT.from _) hT
  exact ⟨SSet.yonedaEquiv (hC.from Δ[0]), isHomInitial_of_isTerminal hC _,
    vertex_eq_of_isTerminal hT _ _⟩

end TwoIsomorphicObjects

section ColimitClause

namespace CoconeLeg

/-- Vertex `i` of an `n`-simplex. -/
def vtx {A : SSet.{u}} {n : ℕ} (s : A _⦋n⦌)
    (k : Fin (n + 1)) : A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op s

theorem vtx_app {A B : SSet.{u}} (t : A ⟶ B) {n : ℕ}
    (s : A _⦋n⦌) (k : Fin (n + 1)) :
    t.app _ (vtx s k) = vtx (t.app _ s) k :=
  NatTrans.naturality_apply t (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op s

theorem vtx_map {A : SSet.{u}} {m n : ℕ} (t : ⦋m⦌ ⟶ ⦋n⦌)
    (s : A _⦋n⦌) (k : Fin (m + 1)) :
    vtx (A.map t.op s) k = vtx s (t.toOrderHom k) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}} (s : S _⦋0⦌) (k : Fin 1) :
    vtx s k = s := by
  rw [Subsingleton.elim k 0, vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The degenerate edge at a vertex. -/
def degEdge {S : SSet.{u}} (s : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op s

theorem vtx_degEdge {S : SSet.{u}} (s : S _⦋0⦌) (k : Fin 2) :
    vtx (degEdge s) k = s := by
  unfold degEdge
  exact (vtx_map _ s k).trans (vtx_zero s _)

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌)
    (k : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm k) = vtx s k :=
  rfl

theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ} (t : Δ[d] ⟶ S)
    (k : Fin (d + 1)) :
    vtx (yonedaEquiv t) k = t.app _ (stdSimplex.obj₀Equiv.symm k) :=
  (yonedaEquiv_symm_app_vtx _ k).symm.trans (by rw [Equiv.symm_apply_apply])

/-- The vertex of `Δ[0]`. -/
abbrev pt :
    (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt := by
  refine stdSimplex.obj₀Equiv.injective ?_
  exact Subsingleton.elim (α := Fin 1) _ _

theorem comp_app_apply {P Q R : SSet.{u}} (s : P ⟶ Q) (t : Q ⟶ R)
    {m : SimplexCategoryᵒᵖ} (z : P.obj m) :
    (s ≫ t).app _ z = t.app _ (s.app _ z) :=
  rfl

theorem const_app_zero {P Q : SSet.{u}} (b : Q _⦋0⦌) (a : P _⦋0⦌) :
    (const b : P ⟶ Q).app _ a = b :=
  vtx_zero b 0

theorem yonedaEquiv_symm_app_pt {S : SSet.{u}} (s : S _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (yonedaEquiv.symm s).app _ v = s := by
  rw [eq_pt v]
  exact (yonedaEquiv_symm_app_vtx s 0).trans (vtx_zero s 0)

theorem yonedaEquiv_symm_comp' {P Q : SSet.{u}} {d : ℕ} (s : P _⦋d⦌)
    (t : P ⟶ Q) :
    yonedaEquiv.symm s ≫ t = yonedaEquiv.symm (t.app _ s) := by
  rw [Equiv.eq_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]

theorem pullback_cond_app {P Q R : SSet.{u}} (s : P ⟶ R) (t : Q ⟶ R)
    {m : SimplexCategoryᵒᵖ} (z : (pullback s t).obj m) :
    s.app _ ((pullback.fst s t).app _ z) = t.app _ ((pullback.snd s t).app _ z) := by
  have key := congrArg (fun w : pullback s t ⟶ R => w.app m z)
    (pullback.condition (f := s) (g := t))
  exact key

/-- A simplex of a product. -/
abbrev pair {K A : SSet.{u}} {n : ℕ}
    (v : K _⦋n⦌) (w : A _⦋n⦌) :
    (K ⊗ A) _⦋n⦌ :=
  (v, w)

theorem vtx_pair {P Q : SSet.{u}} {d : ℕ} (v : P _⦋d⦌)
    (w : Q _⦋d⦌) (j : Fin (d + 1)) :
    vtx (pair v w) j = pair (vtx v j) (vtx w j) :=
  rfl

theorem whiskerLeft_app_pair {P Q R : SSet.{u}} (t : Q ⟶ R) {d : ℕ}
    (v : P _⦋d⦌) (w : Q _⦋d⦌) :
    (P ◁ t).app _ (pair v w) = pair v (t.app _ w) :=
  rfl

/-- `Y` represents maps `K ⊗ - ⟶ Q` (an exponential `Q^K`). -/
structure ExpData (T B Z : SSet.{u}) where
  /-- The transposition. -/
  Φ {S : SSet.{u}} : (S ⟶ T) ≃ (B ⊗ S ⟶ Z)
  nat {S S' : SSet.{u}} (a : S ⟶ S') (b : S' ⟶ T) :
    Φ (a ≫ b) = B ◁ a ≫ Φ b

namespace ExpData

variable {T B Z : SSet.{u}} (D : ExpData T B Z)

/-- Evaluation of a vertex of `Q^K` at a vertex of `K`. -/
def ev (b : B _⦋0⦌) (t : T _⦋0⦌) : Z _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm t)).app _ (pair b pt)

theorem Φ_app {S : SSet.{u}} (a : S ⟶ T) (b : B _⦋0⦌) (s : S _⦋0⦌) :
    (D.Φ a).app _ (pair b s) = D.ev b (a.app _ s) := by
  have hD := D.nat (yonedaEquiv.symm s) a
  rw [yonedaEquiv_symm_comp'] at hD
  rw [ev, hD, comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_pt]

theorem ev_symm_app {S : SSet.{u}} (w : B ⊗ S ⟶ Z) (b : B _⦋0⦌)
    (s : S _⦋0⦌) :
    D.ev b ((D.Φ.symm w).app _ s) = w.app _ (pair b s) := by
  have key := D.Φ_app (D.Φ.symm w) b s
  rw [Equiv.apply_symm_apply] at key
  exact key.symm

/-- The vertex of `Q^K` transposed from a map `K ⟶ Q`. -/
def vert (w : B ⟶ Z) : T _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst B Δ[0] ≫ w))

theorem ev_vert (w : B ⟶ Z) (b : B _⦋0⦌) :
    D.ev b (D.vert w) = w.app _ b := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact comp_app_apply (fst B Δ[0]) w (pair b pt)

end ExpData

/-- `ihom K Q` is an exponential. -/
def expIhom (B Z : SSet.{u}) :
    ExpData ((ihom B).obj Z) B Z where
  Φ := .mk uncurry curry curry_uncurry uncurry_curry
  nat a b := uncurry_natural_left a b

/-- `sHom K Q` is an exponential. -/
def expSHom (B Z : SSet.{u}) :
    ExpData (SimplicialCategory.sHom B Z) B Z where
  Φ {S} := (Functor.functorHomEquiv B Z S).trans (Functor.homObjEquiv B Z S)
  nat _ _ := rfl

theorem expIhom_ev {B Z : SSet.{u}} (b : B _⦋0⦌)
    (w : ((ihom B).obj Z) _⦋0⦌) :
    (expIhom B Z).ev b w = ((ihom.ev B).app Z).app _ (pair b w) := by
  have key : (expIhom B Z).ev b w =
      (uncurry (yonedaEquiv.symm w)).app _ (pair b pt) := rfl
  rw [key, uncurry_eq, comp_app_apply, whiskerLeft_app_pair,
    yonedaEquiv_symm_app_pt]

theorem expIhom_ev_map {B Z Z' : SSet.{u}} (t : Z ⟶ Z')
    (b : B _⦋0⦌) (w : ((ihom B).obj Z) _⦋0⦌) :
    (expIhom B Z').ev b (((ihom B).map t).app _ w) =
      t.app _ ((expIhom B Z).ev b w) := by
  rw [expIhom_ev, expIhom_ev]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (ihom.ev_naturality B t) _) (pair (A := (ihom B).obj Z) b w)

theorem evS_evVertex (S : SSet.{u}) (j : Fin 2)
    (w : (SimplicialCategory.sHom Δ[1] S) _⦋0⦌) :
    (expSHom Δ[0] S).ev pt ((S.evVertex j).app _ w) =
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm j) w := by
  have key : (expSHom Δ[0] S).ev pt ((S.evVertex j).app _ w) = (expSHom Δ[1] S).ev
      ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) w := rfl
  rw [key, const_app_zero]

theorem evS_toE (S : SSet.{u}) (s : S _⦋0⦌) :
    (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ s) = s := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ s) = S.map ψ s := ⟨_, rfl⟩
  have ψ_id : ψ = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hψ, ψ_id, Functor.map_id_apply]

/-- The leg at `k` of a cocone is an edge from `p(k)` to the apex. -/
theorem cocone_leg {B S : SSet.{u}} (d : B ⟶ S)
    (c : (coconeSpace d) _⦋0⦌) (b : B _⦋0⦌) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 0)
        ((expIhom B _).ev b (coconeLegs c)) = d.app _ b ∧
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 1)
        ((expIhom B _).ev b (coconeLegs c)) = coconeApex c := by
  have sq := pullback_cond_app _ _ c
  have diag : diagramVertex (d ≫ S.toEHomStdSimplexZero) =
      (expIhom B (SimplicialCategory.sHom Δ[0] S)).vert (d ≫ S.toEHomStdSimplexZero) := rfl
  constructor
  · have atZero : ((ihom B).map (S.evVertex 0)).app _ (coconeLegs c) =
        (const (diagramVertex (d ≫ S.toEHomStdSimplexZero))).app _ (coconeApex c) :=
      congrArg Prod.fst sq
    have key := congrArg (fun w => (expSHom Δ[0] S).ev pt ((expIhom B _).ev b w)) atZero
    dsimp only at key
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, diag,
      ExpData.ev_vert, comp_app_apply, evS_toE] at key
    exact key
  · have atOne : ((ihom B).map (S.evVertex 1)).app _ (coconeLegs c) =
        ((expIhom B (SimplicialCategory.sHom Δ[0] S)).Φ.symm
          (snd B S ≫ S.toEHomStdSimplexZero)).app _ (coconeApex c) :=
      congrArg Prod.snd sq
    have key := congrArg (fun w => (expSHom Δ[0] S).ev pt ((expIhom B _).ev b w)) atOne
    dsimp only at key
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at key
    exact key.trans (evS_toE S _)

/-- A function on vertices which is constant along edges takes the same value at every
vertex of a diagram and at the apex of any cocone under it. -/
theorem eq_coconeApex {B S : SSet.{u}} {d : B ⟶ S} {β : Sort*}
    (φ : S _⦋0⦌ → β) (hφ : ∀ r : S _⦋1⦌, φ (vtx r 0) = φ (vtx r 1))
    (c : (coconeSpace d) _⦋0⦌) (b : B _⦋0⦌) :
    φ (d.app _ b) = φ (coconeApex c) := by
  obtain ⟨src, tgt⟩ := cocone_leg d c b
  have key := hφ (((expSHom Δ[1] S).Φ (yonedaEquiv.symm
    ((expIhom B _).ev b (coconeLegs c)))).app _
      (pair (yonedaEquiv (𝟙 Δ[1])) (degEdge pt)))
  rw [← vtx_app, ← vtx_app] at key
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at key
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at key
  exact (congrArg φ src).symm.trans (key.trans (congrArg φ tgt))

end CoconeLeg

open CoconeLeg

/-- The discrete simplicial set `S` on two points (`ULift Bool`). -/
abbrev twoPoints : SSet.{u} :=
  (SimplicialObject.const (Type u)).obj (ULift.{u} Bool)

/-- `D^⊗ = Comm^⊗ × S → Comm^⊗`, with fibre `S` over every vertex. -/
abbrev twoProj :
    finPointedNerve.{u} ⊗ twoPoints.{u} ⟶ finPointedNerve.{u} :=
  fst _ _

/-- The `S`-coordinate of a vertex of a fibre of `Comm^⊗ × S → Comm^⊗`. -/
def twoCoord {a : finPointedNerve.{u} _⦋0⦌}
    (w : (fiber twoProj.{u} a) _⦋0⦌) : ULift.{u} Bool :=
  (pullback.fst twoProj (const a) ≫ snd finPointedNerve.{u} twoPoints.{u}).app _ w

/-- The vertex `(⟨1⟩, s)` of the fibre of `Comm^⊗ × S → Comm^⊗` over `⟨1⟩`. -/
def twoVertex (b : ULift.{u} Bool) :
    (fiber twoProj.{u} (finStarVertex 1)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift
    (lift (const (finStarVertex 1)) (const (X := Δ[0]) (Y := twoPoints.{u}) b))
    (𝟙 Δ[0]) (by simp))

theorem twoCoord_twoVertex (b : ULift.{u} Bool) :
    twoCoord (twoVertex b) = b := by
  unfold twoCoord twoVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst_assoc, lift_snd, ← yonedaEquiv_symm_zero,
    Equiv.apply_symm_apply]

/-- The `S`-coordinate is constant along every edge of a fibre (`S` is discrete). -/
theorem twoCoord_vtx {a : finPointedNerve.{u} _⦋0⦌}
    (r : (fiber twoProj.{u} a) _⦋1⦌) (j : Fin 2) :
    twoCoord (vtx r j) =
      (pullback.fst twoProj (const a) ≫ snd _ twoPoints.{u}).app _ r := by
  unfold twoCoord
  rw [vtx_app]
  rfl

/-- A functor induced by an edge of `Comm^⊗` between fibres of `Comm^⊗ × S → Comm^⊗`
keeps the `S`-coordinate. -/
theorem twoCoord_transport (r : finPointedNerve.{u} _⦋1⦌)
    {a b : finPointedNerve.{u} _⦋0⦌}
    {F : fiber twoProj.{u} a ⟶ fiber twoProj.{u} b}
    (hF : IsFibreTransport twoProj r F) (w : (fiber twoProj.{u} a) _⦋0⦌) :
    twoCoord (F.app _ w) = twoCoord w := by
  obtain ⟨C, h₀, h₁, -, -⟩ := hF
  have c₀ := congrArg (fun t => (t ≫ snd finPointedNerve.{u} twoPoints.{u}).app _ w) h₀
  have c₁ := congrArg (fun t => (t ≫ snd finPointedNerve.{u} twoPoints.{u}).app _ w) h₁
  simp only [Category.assoc, comp_app_apply] at c₀ c₁
  change (C ≫ snd _ _).app _ (pair w ((const _ : _ ⟶ Δ[1]).app _ w)) = _ at c₀ c₁
  rw [const_app_zero] at c₀ c₁
  -- the edge `{w} × Δ¹` of the cylinder, along which the `S`-coordinate of `C` cannot vary
  let ε := pair (degEdge w) (yonedaEquiv (𝟙 Δ[1]))
  have along (j : Fin 2) : (C ≫ snd _ _).app _ (pair w (stdSimplex.obj₀Equiv.symm j)) =
      (C ≫ snd _ _).app _ ε := by
    have hend : vtx ε j = pair w (stdSimplex.obj₀Equiv.symm j) := by
      rw [vtx_pair, vtx_yonedaEquiv, vtx_degEdge]
      rfl
    rw [← hend, vtx_app]
    rfl
  rw [twoCoord, twoCoord, comp_app_apply, comp_app_apply, ← c₀, ← c₁, along, along]

/-- Equivalent functors into a fibre of `Comm^⊗ × S` have the same `S`-coordinates, since
isomorphic objects of a discrete category are equal. -/
theorem twoCoord_eq_of_areEquivalentFunctors {A : SSet.{u}} {x : finPointedNerve.{u} _⦋0⦌}
    {F G : A ⟶ fiber twoProj.{u} x} (h : InfinityCat.AreEquivalentFunctors F G) (a : A _⦋0⦌) :
    twoCoord (F.app _ a) = twoCoord (G.app _ a) := by
  let k : twoPoints.{u} ⟶ nerve (Discrete (ULift.{u} Bool)) :=
    { app := fun _ => TypeCat.ofHom fun s => (Functor.const _).obj ⟨s⟩ }
  obtain ⟨e⟩ := (nonempty_hoIso_nerve_iff _ _).1 (nonempty_hoIso_map
    (pullback.fst twoProj (const x) ≫ snd _ _ ≫ k) (nonempty_hoIso_app_of_diagramVertex h a))
  exact Discrete.eq_of_hom e.hom

/-- A tensor product functor of the identity `⟨1⟩ → ⟨1⟩` of `Comm^⊗ × S` keeps the
`S`-coordinate. -/
theorem twoCoord_tensor {Td : (∏ᶜ fun _ : Fin 1 => fiber twoProj.{u} (finStarVertex 1)) ⟶
      fiber twoProj.{u} (finStarVertex 1)}
    (hTd : IsMultimorphismTensorFunctor (𝟙 _) twoProj (finStarVertex 1) (fun _ => finStarVertex 1)
      (fun _ => finStarEdge (FinPointed.proj 1 0)) (finStarEdge (FinPointed.fold 1)) Td)
    (d : (∏ᶜ fun _ : Fin 1 => fiber twoProj.{u} (finStarVertex 1)) _⦋0⦌) :
    twoCoord (Td.app _ d) =
      twoCoord ((Pi.π (fun _ : Fin 1 => fiber twoProj.{u} (finStarVertex 1)) 0).app _ d) := by
  obtain ⟨-, -, -, -, s, G', hs, ⟨-, hG'⟩, hF⟩ := hTd
  obtain ⟨T, hT₀, hsT⟩ := hs 0
  rw [twoCoord_eq_of_areEquivalentFunctors hF, comp_app_apply, twoCoord_transport _ hG',
    ← twoCoord_transport _ hT₀ (s.app _ _), ← comp_app_apply s T,
    twoCoord_eq_of_areEquivalentFunctors hsT]

/-- The comma `Tc ↓ c` of maps between points is a point. -/
def isTerminal_comma_unary
    (t : (∏ᶜ fun _ : Fin 1 => fiber (𝟙 finPointedNerve.{u})
      (finStarVertex 1)) ⟶ fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1))
    (w : (fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1)) _⦋0⦌) :
    IsTerminal (comma t (const (X := Δ[0]) w)) := by
  have hpt := isTerminal_fiber_id (finStarVertex.{u} 1)
  have hpow : IsTerminal
      (∏ᶜ fun _ : Fin 1 => fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1)) :=
    IsTerminal.ofUniqueHom (fun R => Pi.lift fun _ => hpt.from R)
      fun _ _ => Pi.hom_ext _ _ fun _ => hpt.hom_ext _ _
  exact isTerminal_pullback _ _ (isTerminal_sHom _ hpt)
    (isTerminal_tensor hpow stdSimplex.isTerminalObj₀)
    (isTerminal_tensor (isTerminal_sHom _ hpt) (isTerminal_sHom _ hpt))

/-- A map from a horn to the discrete `S` is constant. -/
theorem horn_twoPoints_eq_const {d : ℕ}
    (t : (Λ[d + 2, 0] : SSet.{u}) ⟶ twoPoints.{u}) :
    t = const (t.app _ (horn.const d 0 0 (op ⦋0⦌))) := by
  -- every vertex is joined to vertex `0` by an edge of the horn
  have joined (v : (Λ[d + 2, 0] : SSet.{u}) _⦋0⦌) :
      t.app _ v = t.app _ (horn.const d 0 0 (op ⦋0⦌)) := by
    let r := horn.edge.{u} (d + 2) 0 0 (stdSimplex.obj₀Equiv v.1) (Fin.zero_le _) (by
      rw [Finset.insert_idem]
      exact le_trans Finset.card_le_two (by omega))
    have ends (j : Fin 2) : t.app _ (vtx r j) = t.app _ r := by
      rw [vtx_app]
      rfl
    have src : vtx r 0 = horn.const d 0 0 (op ⦋0⦌) :=
      Subtype.ext <| stdSimplex.obj₀Equiv.injective rfl
    have tgt : vtx r 1 = v :=
      Subtype.ext <| stdSimplex.obj₀Equiv.injective rfl
    rw [← src, ← tgt, ends, ends]
  ext m z
  change t.app _ z = (const (t.app _ (horn.const d 0 0 (op ⦋0⦌)))).app _ z
  -- the value at a simplex is the value at its initial vertex
  have atStart : t.app _ z = t.app _ ((Λ[d + 2, 0] : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ m.unop 0).op z) := by
    rw [NatTrans.naturality_apply t]
    rfl
  rw [atStart, joined]
  rfl

/-- Every edge of `Comm^⊗ × S` is coCartesian over `Comm^⊗` (`S` is discrete). -/
theorem isCocartesianEdge_twoProj
    (r : (finPointedNerve.{u} ⊗ twoPoints.{u}) _⦋1⦌) :
    IsCocartesianEdge twoProj r := by
  intro d a b _ hsq
  refine ⟨⟨{ l := lift b (const ((a ≫ snd _ _).app _ (horn.const d 0 0 (op ⦋0⦌))))
             fac_left := ?_
             fac_right := lift_fst _ _ }⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]
    exact hsq.w.symm
  · rw [Category.assoc, lift_snd, comp_const]
    exact (horn_twoPoints_eq_const (a ≫ snd _ _)).symm

/-- The functor `(x, s) ↦ (y, s)` between fibres of `Comm^⊗ × S → Comm^⊗`. -/
def twoTransport (a b : finPointedNerve.{u} _⦋0⦌) :
    fiber twoProj.{u} a ⟶ fiber twoProj.{u} b :=
  pullback.lift
    (lift (const b) (pullback.fst twoProj (const a) ≫ snd _ twoPoints.{u}))
    (pullback.snd _ _) (by simp)

@[reassoc]
theorem twoTransport_fst (a b : finPointedNerve.{u} _⦋0⦌) :
    twoTransport a b ≫ pullback.fst twoProj (const b) =
      lift (const b) (pullback.fst twoProj (const a) ≫ snd _ twoPoints.{u}) :=
  pullback.lift_fst _ _ _

/-- The first coordinate of a fibre of `Comm^⊗ × S` is constant. -/
theorem fst_fiber_twoProj (a : finPointedNerve.{u} _⦋0⦌) :
    pullback.fst twoProj.{u} (const (X := Δ[0]) a) ≫ fst _ _ = const a := by
  have key := pullback.condition (f := twoProj.{u}) (g := const (X := Δ[0]) a)
  rw [comp_const] at key
  exact key

theorem twoTransport_self (a : finPointedNerve.{u} _⦋0⦌) :
    twoTransport a a = 𝟙 _ := by
  have hfst : twoTransport a a ≫ pullback.fst twoProj.{u} (const (X := Δ[0]) a) =
      pullback.fst twoProj.{u} (const (X := Δ[0]) a) := by
    rw [twoTransport_fst]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (lift_snd _ _)
    rw [lift_fst, fst_fiber_twoProj]
  refine pullback.hom_ext ?_ ?_
  · exact hfst.trans (Category.id_comp _).symm
  · exact pullback.lift_snd _ _ _

/-- `twoTransport x y` is induced by any edge `g : x → y` of `Comm^⊗`. -/
theorem isFibreTransport_twoTransport
    (r : finPointedNerve.{u} _⦋1⦌) {a b : finPointedNerve.{u} _⦋0⦌}
    (ha : finPointedNerve.δ 1 r = a) (hb : finPointedNerve.δ 0 r = b) :
    IsFibreTransport twoProj r (twoTransport a b) := by
  refine ⟨lift (snd _ _ ≫ yonedaEquiv.symm r)
    (fst _ _ ≫ pullback.fst _ _ ≫ snd _ _), ?_, ?_, lift_fst _ _,
    fun _ => isCocartesianEdge_twoProj _⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_snd_assoc, const_comp,
        yonedaEquiv_symm_app_zero, ha, fst_fiber_twoProj]
    · rw [Category.assoc, lift_snd]
      exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_snd_assoc, const_comp,
        yonedaEquiv_symm_app_one, hb, Category.assoc, twoTransport_fst_assoc, lift_fst]
    · rw [Category.assoc, lift_snd, lift_fst_assoc, Category.id_comp,
        Category.assoc, twoTransport_fst_assoc, lift_snd]

/-- In the unary case the tensor product functors of the identity `⟨1⟩ → ⟨1⟩` exist for
`Comm^⊗` and for `Comm^⊗ × S`, so the exclusion `not_isFunctionOperadFiberOperation_unary_const`
comes from the colimit clause alone. -/
theorem exists_tensorFunctors_unary :
    ∃ P : (∏ᶜ fun _ : Fin 1 => fiber (𝟙 finPointedNerve.{u})
        (finStarVertex 1)) ⟶ fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1),
    ∃ Q : (∏ᶜ fun _ : Fin 1 => fiber twoProj.{u}
        (finStarVertex 1)) ⟶ fiber twoProj.{u} (finStarVertex 1),
      IsMultimorphismTensorFunctor (𝟙 _) (𝟙 _) (finStarVertex 1)
        (fun _ => finStarVertex 1) (fun _ => finStarEdge (FinPointed.proj 1 0))
        (finStarEdge (FinPointed.fold 1)) P ∧
      IsMultimorphismTensorFunctor (𝟙 _) twoProj (finStarVertex 1)
        (fun _ => finStarVertex 1) (fun _ => finStarEdge (FinPointed.proj 1 0))
        (finStarEdge (FinPointed.fold 1)) Q := by
  have hfin := isTerminal_fiber_id (X := finPointedNerve.{u})
  -- both `ρ¹` and the fold map start and end at `⟨1⟩`
  have endsProj :
      finPointedNerve.{u}.δ 1 (finStarEdge (FinPointed.proj 1 0)) = finStarVertex 1 ∧
        finPointedNerve.{u}.δ 0 (finStarEdge (FinPointed.proj 1 0)) = finStarVertex 1 := by
    constructor <;> exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have endsFold :
      finPointedNerve.{u}.δ 1 (finStarEdge (FinPointed.fold 1)) = finStarVertex 1 ∧
        finPointedNerve.{u}.δ 0 (finStarEdge (FinPointed.fold 1)) = finStarVertex 1 := by
    constructor <;> exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have multi : IsMultimorphism (𝟙 finPointedNerve.{u})
      (finStarEdge (FinPointed.fold 1)) := by
    refine ⟨isActive_fold 1, ?_⟩
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have splitting (i : Fin 1) :
      IsInertOver (𝟙 finPointedNerve.{u})
          (finStarEdge (FinPointed.proj 1 0)) ∧
        finPointedNerve.{u}.δ 1 (finStarEdge (FinPointed.proj 1 0)) =
          finStarVertex 1 ∧
        finPointedNerve.{u}.δ 0 (finStarEdge (FinPointed.proj 1 0)) =
          finStarVertex 1 ∧
        finStarEdge (FinPointed.proj 1 0) = finStarEdge.{u} (FinPointed.proj 1 i) := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact ⟨⟨inert_proj 1 0, isCocartesianEdge_id _⟩, endsProj.1, endsProj.2, rfl⟩
  refine ⟨(hfin _).from _,
    Pi.π _ 0 ≫ twoTransport (finStarVertex 1) (finStarVertex 1), ?_, ?_⟩
  · exact ⟨rfl, splitting, endsFold.1, endsFold.2, (hfin _).from _, (hfin _).from _,
      fun i => ⟨(hfin _).from _, isFibreTransport_id _ endsProj.1 endsProj.2 _,
        areEquivalentFunctors_of_eq ((hfin _).hom_ext _ _)⟩,
      ⟨multi, isFibreTransport_id _ endsFold.1 endsFold.2 _⟩,
      areEquivalentFunctors_of_eq ((hfin _).hom_ext _ _)⟩
  · refine ⟨rfl, splitting, endsFold.1, endsFold.2, Pi.π _ 0, twoTransport _ _,
      fun i => ⟨twoTransport _ _,
        isFibreTransport_twoTransport _ endsProj.1 endsProj.2,
        areEquivalentFunctors_of_eq ?_⟩,
      ⟨multi, isFibreTransport_twoTransport _ endsFold.1 endsFold.2⟩,
      areEquivalentFunctors_of_eq rfl⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [twoTransport_self]
    exact Category.comp_id _

/-- The colimit clause pins `G`: in the unary case at `Comm^⊗` (`φ` the identity `⟨1⟩ → ⟨1⟩`,
split by `ρ¹ = id`), with `C^⊗ = Comm^⊗` and `D^⊗ = Comm^⊗ × S` (`S` discrete on two points, so
`D_⟨1⟩ ≅ S`), the functors `F₀` constant at `(⟨1⟩, a)` and `G` constant at `(⟨1⟩, b)`, `a ≠ b`, do
not satisfy the formula: the diagram over the one-object comma is `F₀(∗) = a`, and no cocone
under it has apex `b`. -/
theorem not_isFunctionOperadFiberOperation_unary_const
    {p q : ULift.{u} Bool} (hpq : p ≠ q) :
    ¬ IsFunctionOperadFiberOperation (n := 1) (𝟙 _) (𝟙 _) twoProj.{u}
      (finStarVertex 1) (fun _ => finStarVertex 1)
      (fun _ => finStarEdge (FinPointed.proj 1 0)) (finStarEdge (FinPointed.fold 1))
      (fun _ => const (twoVertex p)) (const (twoVertex q)) := by
  rintro ⟨P, Q, -, hQ, hcolim, -⟩
  have hone := isTerminal_fiber_id (finStarVertex.{u} 1)
  obtain ⟨c, -, hc⟩ := hcolim (yonedaEquiv (hone.from Δ[0]))
  -- the diagram at the object of the comma has the `S`-coordinate of the apex of `c`
  have same := eq_coconeApex twoCoord
    (fun r => (twoCoord_vtx r 0).trans (twoCoord_vtx r 1).symm) c
    (yonedaEquiv ((isTerminal_comma_unary P (yonedaEquiv (hone.from Δ[0]))).from Δ[0]))
  rw [hc, const_app_zero, twoCoord_twoVertex] at same
  apply hpq
  refine (twoCoord_twoVertex p).symm.trans (Eq.trans ?_ same)
  simp only [comp_app_apply]
  rw [twoCoord_tensor hQ, ← comp_app_apply _ (Pi.π _ 0), Limits.Pi.map_π, comp_app_apply,
    const_app_zero]

section DiscreteFibre

variable
  {x : finPointedNerve.{u} _⦋0⦌}

/-- Maps into a fibre of `Comm^⊗ × S → Comm^⊗` are determined by the `S`-coordinates of
their vertices. -/
theorem hom_ext_twoProj {A : SSet.{u}}
    {k l : A ⟶ fiber twoProj.{u} x}
    (hkl : ∀ a : A _⦋0⦌, twoCoord (k.app _ a) = twoCoord (l.app _ a)) :
    k = l := by
  -- since `S` is discrete, the value at a simplex is the value at its initial vertex
  have atStart (t : A ⟶ twoPoints.{u}) {m : SimplexCategoryᵒᵖ} (z : A.obj m) :
      t.app _ z = t.app _ (A.map (SimplexCategory.const ⦋0⦌ m.unop 0).op z) := by
    rw [NatTrans.naturality_apply]
    rfl
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc]
    rw [fst_fiber_twoProj, comp_const, comp_const]
  · ext m z
    refine (atStart ((k ≫ pullback.fst _ _) ≫ snd _ _) z).trans ?_
    exact (hkl _).trans (atStart ((l ≫ pullback.fst _ _) ≫ snd _ _) z).symm

/-- The `S`-coordinate of a map into a fibre of `Comm^⊗ × S` is constant along edges. -/
theorem twoCoord_edge {K : SSet.{u}}
    (k : K ⟶ fiber twoProj.{u} x) (r : K _⦋1⦌) :
    twoCoord (k.app _ (vtx r 0)) =
      twoCoord (k.app _ (vtx r 1)) := by
  rw [vtx_app, vtx_app]
  exact (twoCoord_vtx _ 0).trans (twoCoord_vtx _ 1).symm

/-- `hom_ext_twoProj` for maps into `Fun(K, -)`. -/
theorem hom_ext_twoProj₁ {L B : SSet.{u}}
    {s t : B ⟶ (ihom L).obj (fiber twoProj.{u} x)}
    (hst : ∀ l b, twoCoord ((expIhom L _).ev l (s.app _ b)) =
      twoCoord ((expIhom L _).ev l (t.app _ b))) :
    s = t := by
  apply (expIhom L _).Φ.injective
  refine hom_ext_twoProj fun w => ?_
  obtain ⟨l, b, rfl⟩ : ∃ (l : L _⦋0⦌) (b : B _⦋0⦌), w = pair l b := ⟨w.1, w.2, rfl⟩
  rw [ExpData.Φ_app, ExpData.Φ_app]
  exact hst l b

/-- `hom_ext_twoProj` for maps into `Fun(L, Fun(K, -))`. -/
theorem hom_ext_twoProj₂ {J L B : SSet.{u}}
    {s t : B ⟶ (ihom L).obj ((ihom J).obj (fiber twoProj.{u} x))}
    (hst : ∀ l j b, twoCoord ((expIhom J _).ev j ((expIhom L _).ev l (s.app _ b))) =
      twoCoord ((expIhom J _).ev j ((expIhom L _).ev l (t.app _ b)))) :
    s = t := by
  apply (expIhom L _).Φ.injective
  refine hom_ext_twoProj₁ fun j w => ?_
  obtain ⟨l, b, rfl⟩ : ∃ (l : L _⦋0⦌) (b : B _⦋0⦌), w = pair l b := ⟨w.1, w.2, rfl⟩
  rw [ExpData.Φ_app, ExpData.Φ_app]
  exact hst l j b

/-- The vertices of `Δ¹`. -/
theorem stdSimplex_one_vertex (w : (Δ[1] : SSet.{u}) _⦋0⦌) :
    w = stdSimplex.obj₀Equiv.symm 0 ∨
      w = stdSimplex.obj₀Equiv.symm 1 := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An arrow of `Fun(K, -)` into a fibre of `Comm^⊗ × S` keeps the `S`-coordinates. -/
theorem twoCoord_ev_arrow {J : SSet.{u}}
    (N : ((ihom Δ[1]).obj ((ihom J).obj (fiber twoProj.{u} x))) _⦋0⦌)
    (j : J _⦋0⦌) (w : (Δ[1] : SSet.{u}) _⦋0⦌) :
    twoCoord ((expIhom J _).ev j ((expIhom Δ[1] _).ev w N)) =
      twoCoord ((expIhom J _).ev j
        ((expIhom Δ[1] _).ev (stdSimplex.obj₀Equiv.symm 0) N)) := by
  obtain rfl | rfl := stdSimplex_one_vertex w
  · rfl
  · -- the edge `{j} × Δ¹` joins the two values of the uncurried `N`
    let G := (expIhom J _).Φ ((expIhom Δ[1] _).Φ (yonedaEquiv.symm N))
    have hG (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
        G.app _ (pair j (pair i pt)) = (expIhom J _).ev j ((expIhom Δ[1] _).ev i N) := by
      rw [ExpData.Φ_app, ExpData.Φ_app]
      rw [yonedaEquiv_symm_app_pt]
    have along := twoCoord_edge G
      (pair (degEdge j) (pair (yonedaEquiv (𝟙 Δ[1])) (degEdge pt)))
    rw [vtx_pair, vtx_pair, vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, vtx_degEdge,
      vtx_degEdge, vtx_yonedaEquiv, vtx_yonedaEquiv] at along
    rw [← hG, ← hG]
    exact along.symm

/-- The arrow of a vertex of a comma `p ↓ q` runs from `p` of its first to `q` of its
second component. -/
theorem comma_leg {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : (comma f g) _⦋0⦌) :
    (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm 0)
        ((comma.toArrow f g).app _ w) =
          f.app _ ((comma.toProd f g ≫ fst _ _).app _ w) ∧
      (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm 1)
        ((comma.toArrow f g).app _ w) =
          g.app _ ((comma.toProd f g ≫ snd _ _).app _ w) := by
  have sq := pullback_cond_app _ _ w
  constructor
  · have atZero : (Z.evVertex 0).app _ ((comma.toArrow f g).app _ w) =
        Z.toEHomStdSimplexZero.app _ (f.app _ ((comma.toProd f g ≫ fst _ _).app _ w)) :=
      congrArg Prod.fst sq
    have key := congrArg ((expSHom Δ[0] Z).ev pt) atZero
    rw [evS_evVertex, evS_toE] at key
    exact key
  · have atOne : (Z.evVertex 1).app _ ((comma.toArrow f g).app _ w) =
        Z.toEHomStdSimplexZero.app _ (g.app _ ((comma.toProd f g ≫ snd _ _).app _ w)) :=
      congrArg Prod.snd sq
    have key := congrArg ((expSHom Δ[0] Z).ev pt) atOne
    rw [evS_evVertex, evS_toE] at key
    exact key

/-- Evaluation of a curried map. -/
theorem ev_curry {L B R : SSet.{u}} (G : L ⊗ B ⟶ R)
    (l : L _⦋0⦌) (b : B _⦋0⦌) :
    (expIhom L R).ev l ((curry G).app _ b) =
      G.app _ (pair l b) :=
  (expIhom L R).ev_symm_app G l b

/-- Evaluation after restriction along `F`. -/
theorem ev_eHomWhiskerRight {X Y Z : SSet.{u}} (G : Y ⟶ X)
    (y : Y _⦋0⦌) (t : (SimplicialCategory.sHom X Z) _⦋0⦌) :
    (expSHom Y Z).ev y ((eHomWhiskerRight SSet G Z).app _ t) =
      (expSHom X Z).ev (G.app _ y) t :=
  rfl

section Discrete

variable {C D : SSet.{u}}
variable (F : D ⟶ C)
variable (Φ : D ⟶ fiber twoProj.{u} x)

/-- Into a fibre of `Comm^⊗ × S` (`S` discrete), along `F` with `C` a point and `D`
nonempty, `Ψ` is a left Kan extension of `Φ` with the identity unit when `Φ` and `Ψ` have one
`S`-coordinate: the comma `Φ ↓ F^*` is then a point. -/
theorem isLeftKanExtension_twoProj
    (ptC : IsTerminal C) (y₀ : D _⦋0⦌)
    (G : C ⟶ fiber twoProj.{u} x) (q : ULift.{u} Bool)
    (coordΦ : ∀ y, twoCoord (Φ.app _ y) = q)
    (coordG : ∀ z, twoCoord (G.app _ z) = q) :
    IsUniversalUnit F Φ G (snd Δ[1] D ≫ Φ) := by
  -- the arrow component of a point of the comma has `S`-coordinate `q` everywhere
  have arrowCoord {A : SSet.{u}}
      (f : A ⟶ comma
        (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ SimplicialCategory.sHom D _)
        (eHomWhiskerRight SSet F (fiber twoProj.{u} x)))
      (a : A _⦋0⦌) (i : (Δ[1] : SSet.{u}) _⦋0⦌) (y : D _⦋0⦌) :
      twoCoord ((expIhom D _).ev y
        ((expIhom Δ[1] _).ev i ((f ≫ comma.toArrow _ _).app _ a))) = q := by
    have source := (comma_leg (f.app _ a)).1
    refine (twoCoord_ev_arrow ((f ≫ comma.toArrow _ _).app _ a) y i).trans ?_
    refine (congrArg (fun v => twoCoord ((expIhom D _).ev y v)) source).trans ?_
    exact (congrArg twoCoord (ev_curry _ y _)).trans (coordΦ y)
  -- hence so does its component in `Fun(C, -)`, as `C` has the single vertex `F y₀`
  have targetCoord {A : SSet.{u}}
      (f : A ⟶ comma
        (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ SimplicialCategory.sHom D _)
        (eHomWhiskerRight SSet F (fiber twoProj.{u} x)))
      (a : A _⦋0⦌) (z : C _⦋0⦌) :
      twoCoord ((expIhom C _).ev z
        ((f ≫ pullback.snd _ _ ≫ snd _ _).app _ a)) = q := by
    rw [vertex_eq_of_isTerminal ptC z (F.app _ y₀)]
    change twoCoord ((expSHom D _).ev y₀
      ((eHomWhiskerRight SSet F _).app _
        ((comma.toProd _ _ ≫ snd _ _).app _ (f.app _ a)))) = q
    exact (congrArg (fun v => twoCoord ((expSHom D _).ev y₀ v))
      (comma_leg (f.app _ a)).2).symm.trans (arrowCoord f a _ y₀)
  have unique {A : SSet.{u}}
      (f f' : A ⟶ comma
        (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ SimplicialCategory.sHom D _)
        (eHomWhiskerRight SSet F (fiber twoProj.{u} x))) :
      f = f' := by
    refine pullback.hom_ext (hom_ext_twoProj₂ fun i y a =>
      (arrowCoord f a i y).trans (arrowCoord f' a i y).symm) ?_
    refine CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (hom_ext_twoProj₁ fun z a => ?_)
    exact (targetCoord f a z).trans (targetCoord f' a z).symm
  -- the point of the comma given by the identity unit
  let idUnit : Δ[0] ⟶ SimplicialCategory.sHom Δ[1] (SimplicialCategory.sHom D _) :=
    curry <| curry <|
      lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ snd Δ[1] D ≫ Φ
  have unitCoord (k : Fin 2) (o : (Δ[0] : SSet.{u}) _⦋0⦌) (y : D _⦋0⦌)
      (b : (Δ[0] : SSet.{u}) _⦋0⦌) :
      twoCoord ((expIhom D _).ev y ((expIhom Δ[0] _).ev o
        (((SimplicialCategory.sHom D _).evVertex k).app _ (idUnit.app _ b)))) = q := by
    rw [eq_pt o]
    refine (congrArg (fun v => twoCoord ((expIhom D _).ev y v)) (evS_evVertex _ k _)).trans ?_
    refine (congrArg (fun v => twoCoord ((expIhom D _).ev y v)) (ev_curry _ _ b)).trans ?_
    exact (congrArg twoCoord (ev_curry _ y _)).trans (coordΦ y)
  have constCoord (o : (Δ[0] : SSet.{u}) _⦋0⦌) (y : D _⦋0⦌)
      (v : (SimplicialCategory.sHom D _) _⦋0⦌) :
      twoCoord ((expIhom D _).ev y ((expIhom Δ[0] _).ev o
        ((SimplicialCategory.sHom D (fiber twoProj.{u} x)).toEHomStdSimplexZero.app _ v)))
        = twoCoord ((expIhom D _).ev y v) := by
    rw [eq_pt o]
    exact congrArg (fun v' => twoCoord ((expIhom D _).ev y v')) (evS_toE _ _)
  have square :
      idUnit ≫ lift ((SimplicialCategory.sHom D _).evVertex 0)
        ((SimplicialCategory.sHom D _).evVertex 1) =
      lift (𝟙 Δ[0]) (curry (fst C Δ[0] ≫ G)) ≫
        (((curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ SimplicialCategory.sHom D _)
            ≫ (SimplicialCategory.sHom D _).toEHomStdSimplexZero)
          ⊗ₘ (eHomWhiskerRight SSet F (fiber twoProj.{u} x)
            ≫ (SimplicialCategory.sHom D _).toEHomStdSimplexZero)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?source ?target
    · refine hom_ext_twoProj₂ fun o y b => (unitCoord 0 o y b).trans ?_
      exact ((constCoord o y _).trans
        ((congrArg twoCoord (ev_curry _ y _)).trans (coordΦ y))).symm
    · refine hom_ext_twoProj₂ fun o y b => (unitCoord 1 o y b).trans ?_
      refine Eq.symm ?_
      refine (constCoord o y ((eHomWhiskerRight SSet F _).app _
        ((curry (fst C Δ[0] ≫ G)).app _ b))).trans ?_
      exact (congrArg twoCoord (ev_eHomWhiskerRight F y _)).trans
        ((congrArg twoCoord (ev_curry _ (F.app _ y) b)).trans (coordG _))
  have terminal := IsTerminal.ofUniqueHom
    (fun A => stdSimplex.isTerminalObj₀.from A ≫ pullback.lift _ _ square)
    fun _ _ => unique _ _
  refine ⟨yonedaEquiv (pullback.lift _ _ square), ?_, ?_, isHomInitial_of_isTerminal terminal _⟩
  · exact (congrArg (fun g => g ≫ comma.toArrow _ _)
      (SSet.yonedaEquiv.symm_apply_apply _)).trans
        (pullback.lift_fst _ _ _)
  · exact (congrArg (fun g => g ≫ comma.toProd _ _ ≫ snd _ _)
      (SSet.yonedaEquiv.symm_apply_apply _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans <| lift_snd _ _)

/-- An arrow of a fibre of `Comm^⊗ × S` keeps the `S`-coordinate. -/
theorem twoCoord_ev_Δ1
    (A : ((ihom Δ[1]).obj (fiber twoProj.{u} x)) _⦋0⦌)
    (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    twoCoord ((expIhom Δ[1] _).ev i A) = twoCoord
      ((expIhom Δ[1] _).ev (stdSimplex.obj₀Equiv.symm 0) A) := by
  let H := (expIhom Δ[1] _).Φ (yonedaEquiv.symm A)
  have value (j : (Δ[1] : SSet.{u}) _⦋0⦌) :
      H.app _ (pair j pt) =
        (expIhom Δ[1] _).ev j A := by rw [ExpData.Φ_app, yonedaEquiv_symm_app_pt]
  obtain rfl | rfl := stdSimplex_one_vertex i
  · rfl
  · have ends := twoCoord_edge H (pair (yonedaEquiv (𝟙 Δ[1])) (degEdge pt))
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, vtx_yonedaEquiv, vtx_yonedaEquiv] at ends
    rw [← value, ← value]
    exact ends.symm

/-- A diagram on a nonempty `K` in a fibre of `Comm^⊗ × S` whose vertices have the
`S`-coordinate of `e` has a colimit cocone with apex `e`: the cocone space is a point. -/
theorem exists_isColimitCocone_twoProj
    {J : SSet.{u}} (j₀ : J _⦋0⦌)
    (dgm : J ⟶ fiber twoProj.{u} x)
    (v : (fiber twoProj.{u} x) _⦋0⦌)
    (hv : ∀ j, twoCoord (dgm.app _ j) = twoCoord v) :
    ∃ c : (coconeSpace dgm) _⦋0⦌,
      IsColimitCocone c ∧ coconeApex c = v := by
  -- legs and apex of any cocone have the `S`-coordinate of `v`
  have legCoord {A : SSet.{u}} (f : A ⟶ coconeSpace dgm) (a : A _⦋0⦌)
      (i : (Δ[1] : SSet.{u}) _⦋0⦌) (j : J _⦋0⦌) : twoCoord ((expIhom Δ[1] _).ev i
        ((expIhom J _).ev j ((f ≫ pullback.fst _ _).app _ a))) = twoCoord v := by
    refine (twoCoord_ev_Δ1 _ i).trans ?_
    exact (congrArg twoCoord (cocone_leg dgm (f.app _ a) j).1).trans (hv j)
  have apexCoord {A : SSet.{u}} (f : A ⟶ coconeSpace dgm) (a : A _⦋0⦌) :
      twoCoord ((f ≫ pullback.snd _ _).app _ a) = twoCoord v :=
    (eq_coconeApex twoCoord (fun r => (twoCoord_vtx r 0).trans (twoCoord_vtx r 1).symm)
      (f.app _ a) j₀).symm.trans (hv j₀)
  have unique {A : SSet.{u}} (f f' : A ⟶ coconeSpace dgm) : f = f' :=
    pullback.hom_ext
      (hom_ext_twoProj₂ fun j i a => (legCoord f a i j).trans (legCoord f' a i j).symm)
      (hom_ext_twoProj fun a => (apexCoord f a).trans (apexCoord f' a).symm)
  -- the cocone with all legs constant at `v`
  let constLegs :
      Δ[0] ⟶ (ihom J).obj (SimplicialCategory.sHom Δ[1] (fiber twoProj.{u} x)) :=
    curry (curry (const (X := Δ[1] ⊗ (J ⊗ Δ[0])) v))
  have endCoord (n : Fin 2) (j : J _⦋0⦌) (o b : (Δ[0] : SSet.{u}) _⦋0⦌) :
      twoCoord ((expIhom Δ[0] _).ev o ((expIhom J _).ev j
        (((ihom J).map ((fiber twoProj.{u} x).evVertex n)).app _ (constLegs.app _ b)))) =
        twoCoord v := by
    rw [eq_pt o]
    refine (congrArg (fun y => twoCoord ((expIhom Δ[0] _).ev pt y))
      (expIhom_ev_map ((fiber twoProj.{u} x).evVertex n) j (constLegs.app _ b))).trans ?_
    refine (congrArg twoCoord (evS_evVertex _ n _)).trans ?_
    refine (congrArg (fun y => twoCoord ((expIhom Δ[1] _).ev _ y)) (ev_curry _ j b)).trans ?_
    exact congrArg twoCoord <|
      (ev_curry _ _ _).trans (const_app_zero _ _)
  have square : constLegs ≫ lift ((ihom J).map ((fiber twoProj.{u} x).evVertex 0))
        ((ihom J).map ((fiber twoProj.{u} x).evVertex 1)) =
      const (X := Δ[0]) v ≫ lift
        (const (diagramVertex (dgm ≫ (fiber twoProj.{u} x).toEHomStdSimplexZero)))
        (curry (snd J _ ≫ (fiber twoProj.{u} x).toEHomStdSimplexZero)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?source ?target
    · refine hom_ext_twoProj₂ fun j o b => (endCoord 0 j o b).trans (Eq.symm ?_)
      change twoCoord ((expIhom Δ[0] _).ev o ((expIhom J _).ev j
        ((const (diagramVertex (dgm ≫ (fiber twoProj.{u} x).toEHomStdSimplexZero)) :
          (fiber twoProj.{u} x) ⟶ _).app _ ((const (X := Δ[0]) v).app _ b)))) = _
      rw [const_app_zero, eq_pt o]
      refine (congrArg (fun y => twoCoord ((expIhom Δ[0] _).ev pt y))
        ((expIhom J _).ev_vert (dgm ≫ (fiber twoProj.{u} x).toEHomStdSimplexZero) j)).trans ?_
      exact (congrArg twoCoord (evS_toE _ (dgm.app _ j))).trans (hv j)
    · refine hom_ext_twoProj₂ fun j o b => (endCoord 1 j o b).trans (Eq.symm ?_)
      change twoCoord ((expIhom Δ[0] _).ev o ((expIhom J _).ev j
        ((curry (snd J _ ≫ (fiber twoProj.{u} x).toEHomStdSimplexZero)).app _
          ((const (X := Δ[0]) v).app _ b)))) = _
      rw [eq_pt o]
      refine (congrArg (fun y => twoCoord ((expIhom Δ[0] _).ev pt y)) (ev_curry _ j _)).trans ?_
      exact congrArg twoCoord
        ((evS_toE _ ((const (X := Δ[0]) v).app _ b)).trans (const_app_zero v b))
  have terminal := IsTerminal.ofUniqueHom
    (fun A => stdSimplex.isTerminalObj₀.from A ≫ pullback.lift _ _ square)
    fun _ _ => unique _ _
  refine ⟨yonedaEquiv (pullback.lift _ _ square), isHomInitial_of_isTerminal terminal _, ?_⟩
  change (pullback.snd _ _ : coconeSpace dgm ⟶ _).app _
    (yonedaEquiv (pullback.lift _ _ square)) = v
  rw [← SSet.yonedaEquiv_comp]
  rw [pullback.lift_snd, yonedaEquiv_const]

end Discrete

/-- Every vertex of `⊗_φ^D ∘ ∏ F₀` (`F₀` constant at `(⟨1⟩, a)`) has `S`-coordinate `a`,
for any tensor product functor `⊗_φ^D` of the identity `⟨1⟩ → ⟨1⟩` of `Comm^⊗ × S`. -/
theorem twoCoord_tensor_const {b : ULift.{u} Bool}
    {T : (∏ᶜ fun _ : Fin 1 =>
        fiber twoProj.{u} (finStarVertex 1)) ⟶ fiber twoProj.{u} (finStarVertex 1)}
    (hT : IsMultimorphismTensorFunctor (𝟙 _) twoProj
      (finStarVertex 1) (fun _ => finStarVertex 1)
      (fun _ => finStarEdge (FinPointed.proj 1 0))
      (finStarEdge (FinPointed.fold 1)) T)
    (z : (∏ᶜ fun _ : Fin 1 =>
      fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1)) _⦋0⦌) :
    twoCoord ((Limits.Pi.map (fun _ => const (twoVertex b)) ≫ T).app _ z) = b := by
  simp only [comp_app_apply]
  -- `T` keeps the `S`-coordinate, so what remains is the only component of `∏ F₀`
  rw [twoCoord_tensor hT, ← comp_app_apply _ (Pi.π _ 0), Limits.Pi.map_π,
    comp_app_apply, const_app_zero, twoCoord_twoVertex]

/-- The Kan extension clause outside the terminal case: in the unary case at `Comm^⊗` (`φ` the
identity `⟨1⟩ → ⟨1⟩`, split by `ρ¹ = id`), with `C^⊗ = Comm^⊗` and `D^⊗ = Comm^⊗ × S` (`S`
discrete on two points, so `D_⟨1⟩ ≅ S` is not a point), `F₀` and `G` both constant at `(⟨1⟩, a)`
satisfy the formula: `G(∗)` is the apex of a colimit cocone and `G` is a left Kan extension of
`⊗_φ^D ∘ F₀` along `⊗_φ^C` with the identity unit (the comma `Φ ↓ ⊗_φ^{C*}` is a point). -/
theorem isFunctionOperadFiberOperation_unary_const
    (b : ULift.{u} Bool) :
    IsFunctionOperadFiberOperation (n := 1) (𝟙 _) (𝟙 _) twoProj.{u}
      (finStarVertex 1) (fun _ => finStarVertex 1)
      (fun _ => finStarEdge (FinPointed.proj 1 0)) (finStarEdge (FinPointed.fold 1))
      (fun _ => const (twoVertex b)) (const (twoVertex b)) := by
  have hpt := isTerminal_fiber_id (finStarVertex.{u} 1)
  have hprod : IsTerminal
      (∏ᶜ fun _ : Fin 1 => fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1)) :=
    IsTerminal.ofUniqueHom (fun A => Pi.lift fun _ => hpt.from A)
      fun _ _ => Pi.hom_ext _ _ fun _ => hpt.hom_ext _ _
  have coordG (c : (fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1)) _⦋0⦌) :
      twoCoord
        ((const (X := fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1)) (twoVertex b)).app _ c)
          = b := by rw [const_app_zero, twoCoord_twoVertex]
  obtain ⟨P, T, hP, hT⟩ := exists_tensorFunctors_unary.{u}
  refine ⟨P, T, hP, hT, fun c => ?_, _, isLeftKanExtension_twoProj P _ hpt
    (yonedaEquiv (hprod.from Δ[0])) _ b (twoCoord_tensor_const hT) coordG⟩
  refine exists_isColimitCocone_twoProj (yonedaEquiv
    ((isTerminal_comma_unary P c).from Δ[0])) _ _ fun w => ?_
  rw [coordG]
  exact twoCoord_tensor_const hT _

end DiscreteFibre

end ColimitClause

/-- `{⟨1⟩} ⟶ N(Fin∗)` (not an ∞-operad) has no norm along `𝟙 : N(Fin∗) ⟶ N(Fin∗)`. -/
theorem not_isNorm_point {R : SSet.{u}}
    (s : R ⟶ finPointedNerve.{u})
    (ev : pullback s (𝟙 finPointedNerve.{u}) ⟶ Δ[0]) :
    ¬ IsNorm (𝟙 _) (𝟙 _) (const (X := Δ[0]) (finStarVertex.{u} 1)) s ev := by
  intro norm
  refine not_isInfinityOperad_point.{u} ?_
  simpa only [Category.comp_id] using norm.operad.1

/-- At `O'' = O`, a norm gives an equivalence `Alg_{O/O}(Õ) ≃ Alg_{C/C}(C̃)`. -/
theorem IsNorm.exists_equivalence_sections
    {B K L R : SSet.{u}} {b : B ⟶ finPointedNerve.{u}}
    {k : K ⟶ B} {l : L ⟶ K} {s : R ⟶ B}
    {ev : pullback s k ⟶ L} (norm : IsNorm b k l s ev) :
    ∃ e : (edgePreservingFunctors (𝟙 B) s
          (IsInertOver b) (IsInertOver (s ≫ b)) : SSet.{u}) ⟶
        edgePreservingFunctors (pullback.snd (𝟙 B) k) l
          (IsInertOver (pullback.snd (𝟙 B) k ≫ k ≫ b)) (IsInertOver (l ≫ k ≫ b)),
      IsCategoricalEquivalence e := by
  obtain ⟨E, hE⟩ :=
    norm.universal B b (𝟙 B) norm.monoidal.operad ⟨Category.id_comp _, fun _ inert => inert⟩
  exact ⟨E, hE.2⟩

/-- `{⟨1⟩} ⟶ N(Fin∗)` (not a fibration of ∞-operads) gives no function ∞-operad. -/
theorem not_isFunctionOperad_point {R : SSet.{u}}
    (s : R ⟶ finPointedNerve.{u})
    (ev : pullback s (𝟙 finPointedNerve.{u}) ⟶ pullback (𝟙 finPointedNerve.{u})
      (const (X := Δ[0]) (finStarVertex.{u} 1))) :
    ¬ IsFunctionOperad (𝟙 _) (𝟙 _) (const (X := Δ[0]) (finStarVertex.{u} 1)) s ev := by
  intro hfun
  refine not_isInfinityOperad_point.{u} ?_
  simpa only [Category.comp_id] using hfun.1.2.1

section Norm

open MonoidalClosed

/-- An isomorphism of simplicial sets is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_iso {K L : SSet.{u}}
    (φ : K ≅ L) : IsCategoricalEquivalence φ.hom := by
  intro W
  let mapping : EnrichedCategory.Hom (V := SSet.{u}) W K ≅
      EnrichedCategory.Hom (V := SSet.{u}) W L :=
    ⟨eHomWhiskerLeft SSet W φ.hom, eHomWhiskerLeft SSet W φ.inv,
      by rw [← eHomWhiskerLeft_comp, φ.hom_inv_id, eHomWhiskerLeft_id],
      by rw [← eHomWhiskerLeft_comp, φ.inv_hom_id, eHomWhiskerLeft_id]⟩
  exact (Cat.equivOfIso (hoFunctor.mapIso mapping)).isEquivalence_functor

/-- An edge which is coCartesian over `f ≫ q`, `f` an isomorphism, is carried by `f` to a
`q`-coCartesian edge. -/
theorem isCocartesianEdge_of_iso {M N T : SSet.{u}}
    (φ : M ≅ N) (r : N ⟶ T) {i : M _⦋1⦌}
    (hi : IsCocartesianEdge (φ.hom ≫ r) i) :
    IsCocartesianEdge r (φ.hom.app _ i) := by
  intro k cone filler hcone square
  have moved : CommSq (cone ≫ φ.inv) Λ[k + 2, 0].ι (φ.hom ≫ r) filler := ⟨by
    rw [Category.assoc, φ.inv_hom_id_assoc]
    exact square.w⟩
  obtain ⟨⟨d⟩⟩ := hi k (cone ≫ φ.inv) filler (by
    change φ.inv.app _ (cone.app _ _) = i
    rw [hcone]
    exact Iso.hom_inv_id_app_apply _ _ _) moved
  exact ⟨⟨{ l := d.l ≫ φ.hom
            fac_left := by
              rw [← Category.assoc]
              exact φ.eq_comp_inv.1 d.fac_left
            fac_right := (Category.assoc _ _ _).trans d.fac_right }⟩⟩

/-- An isomorphism carries inert edges over `f ≫ q` to inert edges over `q`. -/
theorem isInertOver_of_iso {M N : SSet.{u}}
    (φ : M ≅ N) (r : N ⟶ finPointedNerve.{u}) {i : M _⦋1⦌}
    (hi : IsInertOver (φ.hom ≫ r) i) :
    IsInertOver r (φ.hom.app _ i) := by
  obtain ⟨below, above⟩ := hi
  exact ⟨below, isCocartesianEdge_of_iso φ r above⟩

variable {T E K L J : SSet.{u}}

/-- `homOfVertex` of a restricted functor. -/
theorem homOfVertex_pre (t : L ⟶ K)
    (z : ((ihom K).obj E) _⦋0⦌) :
    homOfVertex (((pre t).app E).app _ z) =
      t ≫ homOfVertex z := by
  unfold homOfVertex
  rw [← yonedaEquiv_symm_comp, uncurry_pre_app, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Restriction along `h` carries the vertex `fA` of `Fun(A, S)` to `h ≫ fA`. -/
theorem pre_app_vertex (t : L ⟶ K) (a : K ⟶ T) :
    ((pre t).app T).app _
        (yonedaEquiv (curry (fst K Δ[0] ≫ a))) =
      yonedaEquiv (curry (fst L Δ[0] ≫ t ≫ a)) := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, curry_pre_app]
  congr 1

/-- A map into `Fun_S(B, Q)` uncurries to a map over `S`. -/
theorem uncurry_fiber_comp {fB : L ⟶ T} {q : E ⟶ T}
    (ψ : J ⟶ relativeFunctorSpace fB q) :
    uncurry (ψ ≫ pullback.fst _ _) ≫ q =
      fst L J ≫ fB := by
  have named : curry (fst L Δ[0] ≫ fB) =
      const (yonedaEquiv (curry (fst L Δ[0] ≫ fB))) := by
    rw [← yonedaEquiv_symm_zero]
    exact (Equiv.symm_apply_apply _ _).symm
  have overPoint : ψ ≫ pullback.snd _ _ ≫
      const (X := Δ[0]) (yonedaEquiv (curry (fst L Δ[0] ≫ fB))) =
        stdSimplex.isTerminalObj₀.from J ≫
          curry (fst L Δ[0] ≫ fB) := by
    conv_rhs => rw [named]
    rfl
  rw [← uncurry_natural_right, Category.assoc]
  rw [pullback.condition, overPoint]
  rw [uncurry_natural_left, uncurry_curry]
  simp

/-- `Fun_S(A, Q) → Fun_S(B, Q)`, restriction along `h : B ⟶ A` over `S`. -/
def preFiber (r : E ⟶ T) {a : K ⟶ T} {b : L ⟶ T}
    (t : L ⟶ K) (ht : t ≫ a = b) :
    relativeFunctorSpace a r ⟶ relativeFunctorSpace b r :=
  pullback.lift
    (pullback.fst _ _ ≫ (pre t).app E)
    (pullback.snd _ _)
    (by
      rw [Category.assoc, pre_comm_ihom_map,
        ← Category.assoc, pullback.condition,
        Category.assoc, const_comp, pre_app_vertex, ht])

@[reassoc (attr := simp)]
theorem preFiber_fst (r : E ⟶ T) {a : K ⟶ T} {b : L ⟶ T}
    (t : L ⟶ K) (ht : t ≫ a = b) :
    preFiber r t ht ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pre t).app E :=
  pullback.lift_fst _ _ _

theorem toHom_preFiber (r : E ⟶ T) {a : K ⟶ T} {b : L ⟶ T}
    (t : L ⟶ K) (ht : t ≫ a = b)
    (z : (relativeFunctorSpace a r) _⦋0⦌) :
    relativeFunctorSpace.toHom ((preFiber r t ht).app _ z) =
      t ≫ relativeFunctorSpace.toHom z := by
  unfold relativeFunctorSpace.toHom
  rw [← homOfVertex_pre]
  have atVertex := congrArg
    (fun m : relativeFunctorSpace a r ⟶ (ihom L).obj E => homOfVertex (m.app _ z))
    (preFiber_fst r t ht)
  exact atVertex

theorem preFiber_comp (r : E ⟶ T)
    {a : K ⟶ T} {b : L ⟶ T} {c : J ⟶ T}
    (t : L ⟶ K) (ht : t ≫ a = b)
    (s : J ⟶ L) (hs : s ≫ b = c)
    (w : J ⟶ K) (hw : s ≫ t = w) (hwa : w ≫ a = c) :
    preFiber r t ht ≫ preFiber r s hs =
      preFiber r w hwa := by
  subst hw
  apply pullback.hom_ext
  · simp [pre_map]
  · exact IsTerminal.hom_ext stdSimplex.isTerminalObj₀ _ _

theorem preFiber_id (r : E ⟶ T) {a : K ⟶ T}
    (w : K ⟶ K) (hw : w = 𝟙 K) (hwa : w ≫ a = a) :
    preFiber r w hwa = 𝟙 _ := by
  subst hw
  apply pullback.hom_ext
  · simp
  · exact IsTerminal.hom_ext stdSimplex.isTerminalObj₀ _ _

/-- Restriction along `h : B ⟶ A` over `S`, on functors preserving marked edges. -/
def preAlg (r : E ⟶ T) {a : K ⟶ T} {b : L ⟶ T}
    (t : L ⟶ K) (ht : t ≫ a = b)
    {markK : K _⦋1⦌ → Prop} {markL : L _⦋1⦌ → Prop}
    {markE markE' : E _⦋1⦌ → Prop}
    (hmark : ∀ i, markL i → markK (t.app _ i))
    (hE : ∀ i, markE i → markE' i) :
    (edgePreservingFunctors a r markK markE : SSet.{u}) ⟶
      edgePreservingFunctors b r markL markE' :=
  Subcomplex.lift
    ((edgePreservingFunctors a r markK markE).ι ≫ preFiber r t ht)
    (by
      rintro d _ ⟨y, rfl⟩
      refine InfinityOperad.Aux.mem_largestWith_of_forall fun v i hi => ?_
      have preserved := InfinityOperad.Aux.of_mem_largestWith
        ((edgePreservingFunctors a r markK markE).map v.op y.2)
      change markE' (relativeFunctorSpace.toHom
        ((relativeFunctorSpace b r).map v.op ((preFiber r t ht).app _ y.1)) |>.app _ i)
      rw [← NatTrans.naturality_apply]
      rw [toHom_preFiber]
      exact hE _ (preserved _ (hmark i hi)))

@[reassoc (attr := simp)]
theorem preAlg_ι (r : E ⟶ T) {a : K ⟶ T} {b : L ⟶ T}
    (t : L ⟶ K) (ht : t ≫ a = b)
    {markK : K _⦋1⦌ → Prop} {markL : L _⦋1⦌ → Prop}
    {markE markE' : E _⦋1⦌ → Prop}
    (hmark : ∀ i, markL i → markK (t.app _ i))
    (hE : ∀ i, markE i → markE' i) :
    preAlg r t ht hmark hE ≫ (edgePreservingFunctors b r markL markE').ι =
      (edgePreservingFunctors a r markK markE).ι ≫ preFiber r t ht :=
  rfl

/-- `X ×_O O ≅ X`. -/
def pullbackIdIso {V W : SSet.{u}} (f : V ⟶ W) :
    pullback f (𝟙 W) ≅ V where
  hom := pullback.fst f (𝟙 W)
  inv := pullback.lift (𝟙 V) f (by simp)
  hom_inv_id := pullback.hom_ext
    (by
      rw [Category.assoc, pullback.lift_fst,
        Category.comp_id, Category.id_comp])
    (by
      rw [Category.assoc, pullback.lift_snd,
        Category.id_comp, pullback.condition, Category.comp_id])
  inv_hom_id := pullback.lift_fst (𝟙 V) f _

/-- Every edge is `𝟙`-coCartesian. -/
theorem isCocartesianEdge_id' {V : SSet.{u}} (i : V _⦋1⦌) :
    IsCocartesianEdge (𝟙 V) i :=
  isCocartesianEdge_id i

/-- The norm along an identity (HA Definition 2.2.6.1 at `p = 𝟙 : O^⊗ → O^⊗`): for a fibration
of ∞-operads `r : Õ^⊗ → O^⊗`, the projection `α : Õ^⊗ ×_O O^⊗ → Õ^⊗` exhibits `Õ^⊗` as a norm of
`Õ^⊗` along `𝟙`; `θ : Alg_{O''/O}(Õ) → Alg_{O'' ×_O O/O}(Õ)` is restriction along the
isomorphism `O'' ×_O O ≅ O''`. -/
theorem isNorm_id {W : SSet.{u}} {w : W ⟶ finPointedNerve.{u}}
    (hw : IsInfinityOperad w) (r : E ⟶ W)
    (hr : IsIsofibration r) (hrw : IsInfinityOperad (r ≫ w))
    (hin : ∀ i, IsInertOver (r ≫ w) i → IsInertOver w (r.app _ i)) :
    IsNorm w (𝟙 W) r r
      (pullback.fst r (𝟙 W)) where
  monoidal := ⟨hw,
    ⟨MorphismProperty.id_mem _ _, fun _ i hi => ⟨i, hi, rfl, isCocartesianEdge_id' i⟩⟩,
    by simpa only [Category.id_comp] using hw,
    fun i hi => by simpa only [NatTrans.id_app, id_apply, Category.id_comp] using hi⟩
  isofibration := ⟨hr, hr⟩
  operad := by
    refine ⟨?_, hrw⟩
    simpa only [Category.id_comp] using hrw
  inert := ⟨fun i hi => by
    simpa only [Category.id_comp] using hin i (by simpa only [Category.id_comp] using hi), hin⟩
  over := by
    rw [pullback.condition,
      Category.comp_id]
  universal V v f _ hf := by
    intro src tgt
    -- The isomorphism `V ×_W W ≅ V` lies over `W`, hence over `N(Fin∗)`.
    have homOver : (pullbackIdIso f).hom ≫ f = pullback.snd f (𝟙 W) := by
      have square : pullback.fst f (𝟙 W) ≫ f = pullback.snd f (𝟙 W) ≫ 𝟙 W :=
        pullback.condition
      exact square.trans (Category.comp_id _)
    have invOver : (pullbackIdIso f).inv ≫ pullback.snd f (𝟙 W) = f :=
      pullback.lift_snd _ _ _
    have structure_eq : pullback.snd f (𝟙 W) ≫ 𝟙 W ≫ w = (pullbackIdIso f).hom ≫ v := by
      rw [Category.id_comp, ← homOver, Category.assoc, hf.1]
    -- So it matches up the inert edges on both sides.
    have inertHom : ∀ i, IsInertOver (pullback.snd f (𝟙 W) ≫ 𝟙 W ≫ w) i →
        IsInertOver v ((pullbackIdIso f).hom.app _ i) := fun i hi =>
      isInertOver_of_iso (pullbackIdIso f) v (by rwa [structure_eq] at hi)
    have inertInv : ∀ i, IsInertOver v i →
        IsInertOver (pullback.snd f (𝟙 W) ≫ 𝟙 W ≫ w) ((pullbackIdIso f).inv.app _ i) :=
      fun i hi => by
        rw [structure_eq]
        refine isInertOver_of_iso (pullbackIdIso f).symm _ ?_
        simpa only [Iso.symm_hom, Iso.inv_hom_id_assoc] using hi
    have addId : ∀ i, IsInertOver (r ≫ w) i → IsInertOver (r ≫ 𝟙 W ≫ w) i := fun i hi => by
      rwa [Category.id_comp]
    have dropId : ∀ i, IsInertOver (r ≫ 𝟙 W ≫ w) i → IsInertOver (r ≫ w) i := fun i hi => by
      rwa [Category.id_comp] at hi
    let forth : (src : SSet.{u}) ⟶ tgt :=
      preAlg r (pullbackIdIso f).hom homOver inertHom addId
    let back : (tgt : SSet.{u}) ⟶ src :=
      preAlg r (pullbackIdIso f).inv invOver inertInv dropId
    have evForth :
        uncurry (forth ≫ tgt.ι ≫ pullback.fst ((ihom (pullback f (𝟙 W))).map r) _) =
          (pullback.fst f (𝟙 W) ▷ _) ≫
            (V ◁ (src.ι ≫ pullback.fst ((ihom V).map r) _)) ≫ (ihom.ev V).app E := by
      rw [preAlg_ι_assoc, preFiber_fst,
        ← Category.assoc, uncurry_pre_app, uncurry_eq]
      rfl
    refine ⟨forth,
      ⟨pullback.lift _ (fst _ _ ≫ pullback.snd f (𝟙 W)) ?_,
        pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
        by rw [evForth, pullback.lift_fst]⟩, ?_⟩
    · rw [← evForth, Category.comp_id,
        ← Category.assoc, uncurry_fiber_comp]
    · let algebras : (src : SSet.{u}) ≅ tgt :=
        { hom := forth
          inv := back
          hom_inv_id := by
            rw [← cancel_mono src.ι, Category.assoc, preAlg_ι, preAlg_ι_assoc,
              preFiber_comp _ _ _ _ _ (𝟙 _) (pullbackIdIso f).inv_hom_id (Category.id_comp _),
              preFiber_id _ _ rfl]
            refine (Category.comp_id _).trans ?_
            exact (Category.id_comp _).symm
          inv_hom_id := by
            rw [← cancel_mono tgt.ι, Category.assoc, preAlg_ι, preAlg_ι_assoc,
              preFiber_comp _ _ _ _ _ (𝟙 _) (pullbackIdIso f).hom_inv_id (Category.id_comp _),
              preFiber_id _ _ rfl]
            refine (Category.comp_id _).trans ?_
            exact (Category.id_comp _).symm }
      exact isCategoricalEquivalence_of_iso algebras

/-- The commutative ∞-operad `𝟙 : N(Fin∗) ⟶ N(Fin∗)` (HA Example 2.1.1.18). -/
theorem isInfinityOperad_comm :
    IsInfinityOperad (𝟙 finPointedNerve.{u}) := by
  refine ⟨MorphismProperty.id_mem _ _,
    fun _ i _ hi => ⟨i, hi, rfl, isCocartesianEdge_id' i⟩, ?_, ?_⟩
  · intro m y i _ _ d η₀ ζ ξ₀ ξ _ _ _ hξ₀ hζξ hfaces
    exact ⟨ξ₀, by simpa only [Category.comp_id] using hξ₀, by simp only [Category.comp_id],
      fun t => ⟨ξ t, by simpa only [Category.comp_id] using hζξ t,
        by simp only [Category.comp_id], hfaces t⟩⟩
  · intro m y hy
    refine ⟨finStarVertex m, fun t => finStarEdge (FinPointed.proj m t), rfl, fun t => ?_⟩
    exact ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
      Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) (hy t).symm,
      rfl, isCocartesianEdge_id' _⟩

/-- `Comm^⊗` is the norm of `Comm^⊗` along `𝟙 : Comm^⊗ → Comm^⊗` (HA Definition 2.2.6.1 at
`O^⊗ = C^⊗ = C̃^⊗ = Õ^⊗ = N(Fin∗)`, `α` the projection `N(Fin∗) ×_{N(Fin∗)} N(Fin∗) → N(Fin∗)`):
for every ∞-operad `O''^⊗`, `θ : Alg_{O''}(Comm) → Alg_{O'' ×_{Comm} Comm}(Comm)` is restriction
along `O'' ×_{Comm} Comm ≅ O''`, a categorical equivalence. -/
theorem isNorm_comm : IsNorm
    (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0})
    (𝟙 finPointedNerve.{0}) (𝟙 finPointedNerve.{0})
    (pullback.fst (𝟙 finPointedNerve.{0})
      (𝟙 finPointedNerve.{0})) :=
  isNorm_id isInfinityOperad_comm _
    ⟨MorphismProperty.id_mem _ _, fun _ i hi equiv => ⟨i, hi, rfl, equiv⟩⟩
    (by
      rw [Category.id_comp]
      exact isInfinityOperad_comm)
    (fun i hi => by simpa only [Category.id_comp, NatTrans.id_app, id_apply] using hi)

end Norm

section Iso

variable {P X : SSet.{u}}
variable (p : P ⟶ X) [IsIso p]

/-- Maps of simplicial sets commute with face maps. -/
theorem δ_app {V W : SSet.{u}} (φ : V ⟶ W) {m : ℕ}
    (j : Fin (m + 2)) (s : V _⦋m + 1⦌) :
    W.δ j (φ.app _ s) = φ.app _ (V.δ j s) :=
  (NatTrans.naturality_apply φ (SimplexCategory.δ j).op s).symm

/-- `p ∘ p⁻¹ = id` on simplices. -/
theorem app_inv_app {d : SimplexCategoryᵒᵖ} (s : X.obj d) :
    p.app d ((inv p).app d s) = s := by
  have fixed := congrArg (fun m : X ⟶ X => m.app d s) (IsIso.inv_hom_id p)
  exact fixed

/-- `p⁻¹ ∘ p = id` on simplices. -/
theorem inv_app_app {d : SimplexCategoryᵒᵖ} (s : P.obj d) :
    (inv p).app d (p.app d s) = s := by
  have fixed := congrArg (fun m : P ⟶ P => m.app d s) (IsIso.hom_inv_id p)
  exact fixed

/-- Every edge is coCartesian over an isomorphism. -/
theorem isCocartesianEdge_of_isIso (i : P _⦋1⦌) :
    IsCocartesianEdge p i := by
  intro _ _ filler _ square
  exact ⟨⟨{ l := filler ≫ inv p
            fac_left := by
              rw [← Category.assoc, ← square.w, Category.assoc, IsIso.hom_inv_id,
                Category.comp_id]
            fac_right := by
              rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- An isomorphism is an inner fibration. -/
theorem innerFibrations_of_isIso :
    innerFibrations p :=
  fun _ _ _ _ => inferInstance

/-- An isomorphism is an isofibration. -/
theorem isIsofibration_of_isIso :
    IsIsofibration p := by
  refine ⟨innerFibrations_of_isIso p, ?_⟩
  intro y s hs equiv
  refine ⟨(inv p).app _ s, ?_, app_inv_app p s, ?_⟩
  · rw [δ_app, hs, inv_app_app]
  · obtain ⟨witness⟩ := equiv
    exact ⟨(witness.map (inv p)).ofEq rfl⟩

/-- An isomorphism onto `N(Fin∗)` is an ∞-operad (a copy of `Comm^⊗`). -/
theorem isInfinityOperad_of_isIso
    (φ : P ⟶ finPointedNerve.{u}) [IsIso φ] :
    IsInfinityOperad φ := by
  refine ⟨innerFibrations_of_isIso φ, fun _ a _ ha => ⟨(inv φ).app _ a,
    by rw [δ_app, ha, inv_app_app], app_inv_app φ a, isCocartesianEdge_of_isIso φ _⟩, ?_, ?_⟩
  · intro m y a _ _ d η₀ ζ ξ₀ ξ _ _ _ hξ₀ hζξ hfaces
    exact ⟨ξ₀ ≫ inv φ,
      by rw [← Category.assoc, hξ₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id],
      by simp,
      fun t => ⟨ξ t ≫ inv φ,
        by rw [← Category.assoc, hζξ, Category.assoc, IsIso.hom_inv_id, Category.comp_id],
        by simp,
        by rw [← Category.assoc, hfaces]⟩⟩
  · intro m y hy
    refine ⟨(inv φ).app _ (finStarVertex m),
      fun t => (inv φ).app _ (finStarEdge (FinPointed.proj m t)), app_inv_app φ _,
      fun t => ⟨?_, ?_, app_inv_app φ _, isCocartesianEdge_of_isIso φ _⟩⟩
    · dsimp only
      rw [δ_app]
      refine congrArg _ ?_
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
    · dsimp only
      rw [δ_app]
      refine Eq.trans ?_ (inv_app_app φ (y t))
      rw [hy t]
      refine congrArg _ ?_
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

end Iso

/-- `Fun(Comm, Comm)^⊗ = Comm ×_Comm Comm`. -/
theorem isFunctionOperad_comm : IsFunctionOperad
    (𝟙 finPointedNerve.{u})
    (𝟙 _) (𝟙 _)
    (pullback.fst (𝟙 finPointedNerve.{u})
      (𝟙 finPointedNerve.{u}))
    (pullback.fst
      (pullback.fst (𝟙 finPointedNerve.{u})
        (𝟙 finPointedNerve.{u}))
      (𝟙 finPointedNerve.{u})) := by
  refine ⟨⟨isIsofibration_of_isIso _, ?_, fun a ha => ?_⟩, ?_⟩
  · simpa only [Category.id_comp] using isInfinityOperad_comm
  · simpa only [Category.id_comp, NatTrans.id_app, id_apply] using ha
  · exact isNorm_id isInfinityOperad_comm _
      (isIsofibration_of_isIso _) (isInfinityOperad_of_isIso _)
      fun _ ha => ⟨ha.1, isCocartesianEdge_id' _⟩

variable {O C E : SSet.{u}}
variable {pO : O ⟶ finPointedNerve.{u}}
variable {p : C ⟶ O} {qE : E ⟶ C}

/-- Two maps `K → Nm` over `O` classifying the same `F` are equal. -/
theorem RelativeNorm.hom_ext
    (R : RelativeNorm pO p qE)
    {S : SSet.{u}} {s : S ⟶ O}
    (G : normSpan pO p s ⟶ E)
    (hG : G ≫ qE = pullback.snd _ _ ≫ snd _ _)
    (a b : S ⟶ R.carrier)
    (ha : a ≫ R.proj = s) (hb : b ≫ R.proj = s)
    (ea : normSpanMap pO p a ha ≫ R.taut = G)
    (eb : normSpanMap pO p b hb ≫ R.taut = G) :
    a = b :=
  (R.universal S s G hG).unique ⟨ha, ea⟩ ⟨hb, eb⟩

/-- Every `F` over `C` is classified by a map `K → Nm` over `O`. -/
theorem RelativeNorm.exists_classifying
    (R : RelativeNorm pO p qE)
    {S : SSet.{u}} {s : S ⟶ O}
    (G : normSpan pO p s ⟶ E)
    (hG : G ≫ qE = pullback.snd _ _ ≫ snd _ _) :
    ∃ a : S ⟶ R.carrier, ∃ ha : a ≫ R.proj = s,
      normSpanMap pO p a ha ≫ R.taut = G :=
  (R.universal S s G hG).exists

/-- A vertex of `Nm_{C/O}(C̃)^⊗` carries edges with inert image in `C^⊗` to inert edges of
`C̃^⊗`. -/
theorem RelativeNorm.inert_of_mem_operad
    (R : RelativeNorm pO p qE) {x : R.carrier _⦋0⦌}
    (hx : x ∈ R.operad.obj (op ⦋0⦌))
    (a : (normSpan pO p (yonedaEquiv.symm x ≫ R.proj)) _⦋1⦌)
    (ha : IsInertOver (p ≫ pO)
      ((pullback.snd _ ((yonedaEquiv.symm x ≫ R.proj) ⊗ₘ p) ≫
        snd _ C).app _ a)) :
    IsInertOver (qE ≫ p ≫ pO)
      ((normSpanMap pO p (yonedaEquiv.symm x) rfl ≫ R.taut).app _ a) := by
  have preserved := InfinityOperad.Aux.of_mem_largestWith hx
  exact preserved a ha

/-- `normSpanMap` commutes with the projection to `C`. -/
theorem normSpanMap_snd_snd {S T : SSet.{u}}
    {s : S ⟶ O} {t : T ⟶ O}
    (j : S ⟶ T) (hj : j ≫ t = s) :
    normSpanMap pO p j hj ≫ pullback.snd _ _ ≫ snd _ _ =
      pullback.snd _ _ ≫ snd _ _ := by
  rw [normSpanMap, pullback.lift_snd_assoc]
  simp

/-- For `C̃ = C` (`qE = 𝟙`), `Nm_{C/O}(C) → O^⊗` is an isomorphism: the carrier is `O^⊗` over
`O^⊗`. -/
theorem RelativeNorm.isIso_proj
    (R : RelativeNorm pO p (𝟙 C)) :
    IsIso R.proj := by
  -- Over `C` there is only one functor to `C`, so every map to the carrier classifies it.
  have forced {S : SSet.{u}} (a : S ⟶ R.carrier) {s : S ⟶ O}
      (ha : a ≫ R.proj = s) :
      normSpanMap pO p a ha ≫ R.taut =
        pullback.snd _ _ ≫ snd _ _ := by
    rw [← Category.comp_id R.taut, R.taut_over,
      normSpanMap_snd_snd]
  obtain ⟨g, hg, -⟩ := RelativeNorm.exists_classifying R (s := 𝟙 O)
    (pullback.snd _ _ ≫ snd _ _) (Category.comp_id _)
  have back : (R.proj ≫ g) ≫ R.proj = R.proj := by
    rw [Category.assoc, hg, Category.comp_id]
  have retract : R.proj ≫ g = 𝟙 R.carrier :=
    RelativeNorm.hom_ext R (s := R.proj)
      (pullback.snd _ _ ≫ snd _ _) (Category.comp_id _)
      (R.proj ≫ g) (𝟙 R.carrier) back (Category.id_comp _)
      (forced _ back) (forced _ _)
  exact ⟨g, retract, hg⟩

/-- The vertices of `Nm_{C/O}(C̃)` over `X` are the functors
`{X} ×_{Fun({0},O)} Fun^in(Δ¹,O) ×_{Fun({1},O)} C → C̃` over `C`, each classified by exactly one. -/
theorem RelativeNorm.existsUnique_vertex
    (R : RelativeNorm pO p qE) (x : O _⦋0⦌)
    (G : normSpan pO p (yonedaEquiv.symm x) ⟶ E)
    (hG : G ≫ qE = pullback.snd _ _ ≫ snd _ _) :
    ∃! y : R.carrier _⦋0⦌,
      ∃ hy : yonedaEquiv.symm y ≫ R.proj = yonedaEquiv.symm x,
        normSpanMap pO p (yonedaEquiv.symm y) hy ≫ R.taut = G := by
  obtain ⟨a, ⟨ha, ea⟩, huniq⟩ := R.universal Δ[0] (yonedaEquiv.symm x) G hG
  refine ⟨yonedaEquiv a, ?_, ?_⟩
  · dsimp only
    rw [Equiv.symm_apply_apply]
    exact ⟨ha, ea⟩
  · rintro y ⟨hy, ey⟩
    rw [← huniq _ ⟨hy, ey⟩, Equiv.apply_symm_apply]

/-- For `C̃ = C` (`qE = 𝟙`), every vertex of `Nm_{C/O}(C)` carries edges with inert image to
inert edges, so `Nm_{C/O}(C)^⊗` is all of `Nm_{C/O}(C)`. -/
theorem RelativeNorm.operad_eq_top
    (R : RelativeNorm pO p (𝟙 C)) :
    R.operad = ⊤ := by
  refine top_le_iff.1 (le_sSup fun x _ a ha => ?_)
  have forced : normSpanMap pO p (yonedaEquiv.symm x) rfl ≫ R.taut =
      pullback.snd _ _ ≫ snd _ _ := by
    rw [← Category.comp_id R.taut, R.taut_over,
      normSpanMap_snd_snd]
  rw [forced, Category.id_comp]
  exact ha

/-- `Nm_{C/O}(C̃)^⊗` is a full simplicial subset: a simplex lies in it iff all its vertices do. -/
theorem RelativeNorm.mem_operad_iff
    (R : RelativeNorm pO p qE) {m : ℕ}
    (s : R.carrier _⦋m⦌) :
    s ∈ R.operad.obj (op ⦋m⦌) ↔ ∀ θ : ⦋0⦌ ⟶ ⦋m⦌,
      R.carrier.map θ.op s ∈ R.operad.obj (op ⦋0⦌) := by
  refine ⟨fun hs θ => ?_, fun hs => ?_⟩
  · exact R.operad.map θ.op hs
  · exact InfinityOperad.Aux.mem_largestWith_of_forall fun θ =>
      InfinityOperad.Aux.of_mem_largestWith (hs θ)

/-- A vertex `(F, X)` of `Alg_{O'/O''}(C)^⊗` carries inert edges of `O'^⊗` to inert edges. -/
theorem inert_of_mem_relativeAlgebraOperad
    {A B D : InfinityOperad.{u}}
    (m : A.toSSet ⊗ B.toSSet ⟶ D.toSSet)
    (r : C ⟶ D.toSSet) {x}
    (hx : x ∈ (relativeAlgebraInfinityOperad m r).obj (op ⦋0⦌))
    (a : B.toSSet _⦋1⦌) (ha : IsInertOver B.proj a) :
    IsInertOver (r ≫ D.proj)
      ((homOfVertex
        ((pullback.fst ((ihom B.toSSet).map r) _).app _ x)).app _ a) := by
  have preserved := InfinityOperad.Aux.of_mem_largestWith hx
  exact preserved a ha

/-- A vertex `(F, X)` with `F` inert-preserving lies in `Alg_{O'/O''}(C)^⊗`. -/
theorem mem_relativeAlgebraOperad
    {A B D : InfinityOperad.{u}}
    (m : A.toSSet ⊗ B.toSSet ⟶ D.toSSet)
    (r : C ⟶ D.toSSet)
    (x : (pullback ((ihom B.toSSet).map r)
      (curry ((β_ B.toSSet A.toSSet).hom ≫ m))) _⦋0⦌)
    (preserves : ∀ a, IsInertOver B.proj a →
      IsInertOver (r ≫ D.proj)
        ((homOfVertex
          ((pullback.fst ((ihom B.toSSet).map r) _).app _ x)).app _ a)) :
    x ∈ (relativeAlgebraInfinityOperad m r).obj (op ⦋0⦌) := by
  refine InfinityOperad.Aux.mem_largestWith_of_forall fun θ => ?_
  obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
  rw [op_id, Functor.map_id_apply]
  exact preserves

/-- A vertex of `Alg_{O'/O''}(C) = operadAlgebrasOver O''.proj g q` carries inert edges of `O'^⊗`
to inert edges of `C^⊗`. -/
theorem inert_of_mem_operadAlgebrasOver
    {B D : InfinityOperad.{u}}
    (t : B.toSSet ⟶ D.toSSet) (r : C ⟶ D.toSSet)
    {x : (relativeFunctorSpace t r) _⦋0⦌}
    (hx : x ∈ (operadAlgebrasOver D.proj t r).obj (op ⦋0⦌))
    (a : B.toSSet _⦋1⦌)
    (ha : IsInertOver (t ≫ D.proj) a) :
    IsInertOver (r ≫ D.proj)
      ((relativeFunctorSpace.toHom x).app _ a) := by
  have preserved := InfinityOperad.Aux.of_mem_largestWith hx
  exact preserved a ha

/-- A functor over `O''^⊗` carrying inert edges to inert edges is in
`Alg_{O'/O''}(C) = operadAlgebrasOver O''.proj g q`. -/
theorem mem_operadAlgebrasOver
    {B D : InfinityOperad.{u}}
    (t : B.toSSet ⟶ D.toSSet) (r : C ⟶ D.toSSet)
    (x : (relativeFunctorSpace t r) _⦋0⦌)
    (preserves : ∀ a, IsInertOver (t ≫ D.proj) a →
      IsInertOver (r ≫ D.proj)
        ((relativeFunctorSpace.toHom x).app _ a)) :
    x ∈ (operadAlgebrasOver D.proj t r).obj (op ⦋0⦌) := by
  refine InfinityOperad.Aux.mem_largestWith_of_forall fun θ => ?_
  obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
  rw [op_id, Functor.map_id_apply]
  exact preserves

/-- Agreement: `relativeAlgebraOperad` of `Monad.Module` (bifunctor `O' × O → O''`) is
`relativeAlgebraInfinityOperad` for the braided bifunctor. -/
theorem relativeAlgebraInfinityOperad_eq_relativeAlgebraOperad
    {A B D : InfinityOperad.{u}}
    (m : A.toSSet ⊗ B.toSSet ⟶ D.toSSet)
    (r : C ⟶ D.toSSet) :
    relativeAlgebraInfinityOperad m r = relativeAlgebraOperad
      ((β_ B.toSSet A.toSSet).hom ≫ m) r B.proj D.proj :=
  rfl

/-- `Alg_{M/O}(C) = Alg_{M/O}(C)` of HA Def 2.1.3.1 when `m` lies over `N(Fin∗)`. -/
theorem correspondenceOperadAlgebras_eq {S : SSet.{u}}
    (w : S ⟶ finPointedNerve.{u} ⊗ Δ[1])
    (t : S ⟶ O) (r : C ⟶ O)
    (ht : t ≫ pO = w ≫ fst _ _) :
    correspondenceOperadAlgebras w t pO r =
      operadAlgebrasOver pO t r := by
  rw [correspondenceOperadAlgebras, operadAlgebrasOver, ht]

/-- `f(X, -) : O'^⊗ → O''^⊗`. -/
abbrev restrictLeft {A B D : SSet.{u}}
    (m : A ⊗ B ⟶ D) (x : A _⦋0⦌) : B ⟶ D :=
  lift (const x) (𝟙 _) ≫ m

/-- `f(-, -)` curried at `X` is `f(X, -)`. -/
theorem curry_braid_app {A B D : SSet.{u}}
    (m : A ⊗ B ⟶ D) (x : A _⦋0⦌) :
    (curry ((β_ B A).hom ≫ m)).app _ x =
      yonedaEquiv (curry (fst B Δ[0] ≫ restrictLeft m x)) := by
  have swapped : B ◁ yonedaEquiv.symm x ≫ (β_ B A).hom =
      fst B Δ[0] ≫ lift (const x) (𝟙 B) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [yonedaEquiv_symm_zero]
  apply yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_comp,
    ← curry_natural_left, restrictLeft,
    ← Category.assoc, swapped, Category.assoc]

/-- The vertices of `largestWith X 0 R` are those satisfying `R`. -/
theorem mem_largestWith_zero_iff {S : SSet.{u}}
    {Q : S _⦋0⦌ → Prop} (s : S _⦋0⦌) :
    s ∈ (Subcomplex.largestWith S 0 Q).obj (op ⦋0⦌) ↔
      Q s := by
  refine ⟨fun hs => InfinityOperad.Aux.of_mem_largestWith hs, fun hs => ?_⟩
  refine InfinityOperad.Aux.mem_largestWith_of_forall fun θ => ?_
  obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
  rw [op_id, Functor.map_id_apply]
  exact hs

/-- The pullback square on vertices. -/
theorem pullback_app_condition {U V W : SSet.{u}}
    (a : U ⟶ W) (b : V ⟶ W)
    (z : (pullback a b) _⦋0⦌) :
    a.app _ ((pullback.fst a b).app _ z) =
      b.app _ ((pullback.snd a b).app _ z) := by
  have square := congrArg (fun c : pullback a b ⟶ W => c.app (op ⦋0⦌) z) pullback.condition
  exact square

/-- A vertex `(F, X)` of `Fun(O'^⊗, C^⊗) ×_{Fun(O'^⊗, O''^⊗)} O^⊗` as the vertex `F` of
`Fun_{O''^⊗}(O'^⊗, C^⊗)` over `f(X, -)`. -/
def fibreVertex {A B D : SSet.{u}}
    (m : A ⊗ B ⟶ D) (r : C ⟶ D)
    (z : (pullback ((ihom B).map r)
      (curry ((β_ B A).hom ≫ m))) _⦋0⦌)
    (x : A _⦋0⦌)
    (hz : (pullback.snd ((ihom B).map r)
      (curry ((β_ B A).hom ≫ m))).app _ z = x) :
    (relativeFunctorSpace (restrictLeft m x) r) _⦋0⦌ :=
  yonedaEquiv (pullback.lift
    (yonedaEquiv.symm
      ((pullback.fst ((ihom B).map r)
        (curry ((β_ B A).hom ≫ m))).app _ z))
    (𝟙 Δ[0]) (by
      rw [Category.id_comp, yonedaEquiv_symm_comp,
        pullback_app_condition, hz,
        curry_braid_app, yonedaEquiv_symm_zero]))

/-- `fibreVertex` names the functor `F`. -/
theorem toHom_fibreVertex {A B D : SSet.{u}}
    (m : A ⊗ B ⟶ D) (r : C ⟶ D)
    (z : (pullback ((ihom B).map r)
      (curry ((β_ B A).hom ≫ m))) _⦋0⦌)
    (x : A _⦋0⦌)
    (hz : (pullback.snd ((ihom B).map r)
      (curry ((β_ B A).hom ≫ m))).app _ z = x) :
    relativeFunctorSpace.toHom (fibreVertex m r z x hz) =
      homOfVertex ((pullback.fst ((ihom B).map r) _).app _ z) := by
  unfold fibreVertex relativeFunctorSpace.toHom
  rw [← yonedaEquiv_comp,
    pullback.lift_fst, Equiv.apply_symm_apply]

/-- Test (HA Remark 3.2.4.2, the fibre identification of HA Example 3.2.4.4 on objects): a
vertex `(F, X)` is in `Alg_{O'/O''}(C)^⊗` iff `F` is in `Alg_{O'/O''}(C)` for `f(X, -)`, when
`f(X, -)` is over `N(Fin∗)`. -/
theorem mem_relativeAlgebraInfinityOperad_iff
    {A B D : InfinityOperad.{u}}
    (m : A.toSSet ⊗ B.toSSet ⟶ D.toSSet)
    (r : C ⟶ D.toSSet)
    (z : (pullback ((ihom B.toSSet).map r)
      (curry ((β_ B.toSSet A.toSSet).hom ≫ m))) _⦋0⦌)
    (x : A.toSSet _⦋0⦌)
    (hz : (pullback.snd ((ihom B.toSSet).map r)
      (curry ((β_ B.toSSet A.toSSet).hom ≫ m))).app _ z = x)
    (hx : restrictLeft m x ≫ D.proj = B.proj) :
    z ∈ (relativeAlgebraInfinityOperad m r).obj (op ⦋0⦌) ↔
      fibreVertex m r z x hz ∈
        (operadAlgebrasOver D.proj (restrictLeft m x) r).obj (op ⦋0⦌) := by
  unfold relativeAlgebraInfinityOperad
  unfold operadAlgebrasOver edgePreservingFunctors
  rw [mem_largestWith_zero_iff,
    mem_largestWith_zero_iff,
    toHom_fibreVertex, hx]

/-- A vertex of `Alg_{M/O}(C)` carries inert edges of `M^⊗` (over `N(Fin∗)`) to inert edges. -/
theorem inert_of_mem_correspondenceOperadAlgebras {S : SSet.{u}}
    (w : S ⟶ finPointedNerve.{u} ⊗ Δ[1])
    (t : S ⟶ O) (r : C ⟶ O)
    {x : (relativeFunctorSpace t r) _⦋0⦌}
    (hx : x ∈ (correspondenceOperadAlgebras w t pO r).obj (op ⦋0⦌))
    (a : S _⦋1⦌)
    (ha : IsInertOver (w ≫ fst _ _) a) :
    IsInertOver (r ≫ pO)
      ((relativeFunctorSpace.toHom x).app _ a) := by
  have preserved := InfinityOperad.Aux.of_mem_largestWith hx
  exact preserved a ha

/-- A functor over `O^⊗` carrying inert edges of `M^⊗` to inert edges lies in `Alg_{M/O}(C)`. -/
theorem mem_correspondenceOperadAlgebras {S : SSet.{u}}
    (w : S ⟶ finPointedNerve.{u} ⊗ Δ[1])
    (t : S ⟶ O) (r : C ⟶ O)
    (x : (relativeFunctorSpace t r) _⦋0⦌)
    (preserves : ∀ a, IsInertOver (w ≫ fst _ _) a →
      IsInertOver (r ≫ pO)
        ((relativeFunctorSpace.toHom x).app _ a)) :
    x ∈ (correspondenceOperadAlgebras w t pO r).obj (op ⦋0⦌) := by
  refine InfinityOperad.Aux.mem_largestWith_of_forall fun θ => ?_
  obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
  rw [op_id, Functor.map_id_apply]
  exact preserves

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom {U V W : SSet.{u}}
    {a : U ⟶ W} {b : V ⟶ W}
    (k : U ⟶ V) (hk : k ≫ b = a) :
    (relativeFunctorSpace a b) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift
    (curry (fst U Δ[0] ≫ k))
    (𝟙 _) (by
      rw [Category.id_comp, ← curry_natural_right,
        Category.assoc, hk,
        ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _),
        Equiv.symm_apply_apply]))

/-- The functor named by `vertexOfHom F` is `F`. -/
theorem toHom_vertexOfHom {U V W : SSet.{u}}
    {a : U ⟶ W} {b : V ⟶ W}
    (k : U ⟶ V) (hk : k ≫ b = a) :
    relativeFunctorSpace.toHom (vertexOfHom k hk) = k := by
  unfold relativeFunctorSpace.toHom homOfVertex vertexOfHom
  rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst]
  rw [uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Positive instance: when `m : M^⊗ → O^⊗` lies over `N(Fin∗)`, the identity of `M^⊗` is an
object of `Alg_{M/O}(M)` (with `q = m`). -/
theorem id_mem_correspondenceOperadAlgebras {S : SSet.{u}}
    (w : S ⟶ finPointedNerve.{u} ⊗ Δ[1])
    (t : S ⟶ O)
    (ht : t ≫ pO = w ≫ fst _ _) :
    vertexOfHom (𝟙 S) (Category.id_comp t) ∈
      (correspondenceOperadAlgebras w t pO t).obj (op ⦋0⦌) := by
  apply mem_correspondenceOperadAlgebras
  intro a ha
  rw [toHom_vertexOfHom, ht]
  exact ha

/-- Degenerate case: if `M^⊗` has no edge inert over `N(Fin∗)` (for instance `M = ∅`), every
functor over `O^⊗` is a map of generalized ∞-operads, so `Alg_{M/O}(C)` is all of
`Fun_{O^⊗}(M^⊗, C^⊗)`. -/
theorem correspondenceOperadAlgebras_eq_top_of_no_inert {S : SSet.{u}}
    (w : S ⟶ finPointedNerve.{u} ⊗ Δ[1])
    (t : S ⟶ O) (r : C ⟶ O)
    (hS : ∀ a : S _⦋1⦌, ¬ IsInertOver (w ≫ fst _ _) a) :
    correspondenceOperadAlgebras w t pO r = ⊤ :=
  eq_top_iff.mpr <| le_sSup fun _ _ a ha => (hS a ha).elim

end FunctionOperadSanity
