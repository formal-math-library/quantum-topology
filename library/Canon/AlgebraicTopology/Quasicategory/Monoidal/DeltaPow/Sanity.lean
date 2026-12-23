import Canon.AlgebraicTopology.Quasicategory.Monoidal.DeltaPow
import Canon.CategoryTheory.Presentable.DGCategory.AlgebraObject

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  Opposite

namespace SSet.DeltaPowSanity

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- An isomorphism of simplicial sets is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsCategoricalEquivalence f := by
  intro A
  let e : sHom A X ≅ sHom A Y :=
    { hom := eHomWhiskerLeft SSet A f
      inv := eHomWhiskerLeft SSet A (inv f)
      hom_inv_id := by rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id]
      inv_hom_id := by rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id] }
  exact (Cat.equivOfIso (hoFunctor.mapIso e)).isEquivalence_functor

/-- A constant map sends every vertex to its value. -/
theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) : (const y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext i; fin_cases i; rfl]
  simp only [op_id, Functor.map_id_apply]

/-- The pullback of `𝟙 X` along a vertex `Δ[0] ⟶ X` is terminal. -/
noncomputable def isTerminalPullbackId {X : SSet.{u}} (g : Δ[0] ⟶ X) :
    IsTerminal (pullback (𝟙 X) g) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 X) g)).symm

/-- A map into `Δ[0]` followed by the vertex `x` is constant at `x`. -/
theorem comp_yonedaEquiv_symm_zero {Y X : SSet.{u}} (f : Y ⟶ Δ[0]) (x : X _⦋0⦌) :
    f ≫ yonedaEquiv.symm x = const x := by
  rw [SSet.yonedaEquiv_symm_zero, comp_const]

/-- The first projection of the pullback of `𝟙 X` along the vertex `x` is constant at `x`. -/
theorem pullback_fst_id {X : SSet.{u}} (x : X _⦋0⦌) :
    pullback.fst (𝟙 X) (yonedaEquiv.symm x) = const x := by
  have h := pullback.condition (f := 𝟙 X) (g := yonedaEquiv.symm x)
  rw [Category.comp_id] at h
  rw [h]
  exact comp_yonedaEquiv_symm_zero _ _

/-- The source of the inert edge `I → C_n` is `I`. -/
theorem inertEdge_vertex_zero {n : ℕ} (m : Fin n → ℕ) (i : ∀ k, Fin (m k)) :
    (yonedaEquiv.symm (nerveDeltaPowOp.inertEdge.{u} m i)).app _ (stdSimplex.obj₀Equiv.symm 0) =
      nerveDeltaPowOp.vertex m :=
  ComposableArrows.ext₀ rfl

/-- The target of the inert edge `I → C_n` is `C_n = ([1], …, [1])`. -/
theorem inertEdge_vertex_one {n : ℕ} (m : Fin n → ℕ) (i : ∀ k, Fin (m k)) :
    (yonedaEquiv.symm (nerveDeltaPowOp.inertEdge.{u} m i)).app _ (stdSimplex.obj₀Equiv.symm 1) =
      nerveDeltaPowOp.vertex (fun _ => 1) :=
  ComposableArrows.ext₀ rfl

/-- The transports of the identity of `N(Δ^{n,op})`: constant homotopies along the inert
edges. -/
noncomputable def segalTransportId (n : ℕ) (m : Fin n → ℕ) :
    DeltaPowSegalTransport (𝟙 (nerveDeltaPowOp.{u} n)) m where
  proj _ := (isTerminalPullbackId _).from _
  transport i := snd _ _ ≫ yonedaEquiv.symm (nerveDeltaPowOp.inertEdge m i)
  transport_over _ := Category.comp_id _
  transport_zero _ := by
    rw [pullback_fst_id, lift_snd_assoc, const_comp, inertEdge_vertex_zero]
  transport_one _ := by
    rw [pullback_fst_id, comp_const, lift_snd_assoc, const_comp, inertEdge_vertex_one]
  transport_cocartesian _ _ := isCocartesianEdge_id _

/-- The identity is a `Δⁿ`-monoidal functor. -/
theorem isDeltaPowMonoidalFunctor_id {n : ℕ} {E : SSet.{u}} (p : E ⟶ nerveDeltaPowOp.{u} n) :
    IsDeltaPowMonoidalFunctor p p (𝟙 E) :=
  ⟨by simp, fun _ _ h => h⟩

/-- `Δⁿ`-monoidal functors compose. -/
theorem isDeltaPowMonoidalFunctor_comp {n : ℕ} {E F G : SSet.{u}}
    {p : E ⟶ nerveDeltaPowOp.{u} n} {q : F ⟶ nerveDeltaPowOp.{u} n}
    {r : G ⟶ nerveDeltaPowOp.{u} n} {φ : E ⟶ F} {ψ : F ⟶ G}
    (hφ : IsDeltaPowMonoidalFunctor p q φ) (hψ : IsDeltaPowMonoidalFunctor q r ψ) :
    IsDeltaPowMonoidalFunctor p r (φ ≫ ψ) :=
  ⟨by rw [Category.assoc, hψ.1, hφ.1], fun e _ hce => hψ.2 _ trivial (hφ.2 e trivial hce)⟩

/-- Degenerate case: the identity of `N(Δ^{n,op})` is `Δⁿ`-monoidal, for every
`n`, including `n = 0`. -/
theorem isDeltaPowMonoidal_id (n : ℕ) : IsDeltaPowMonoidal (𝟙 (nerveDeltaPowOp.{u} n)) where
  cocartesianFibration :=
    ⟨innerFibrations.id_mem _, fun x g hx => ⟨g, by simpa using hx, rfl, isCocartesianEdge_id _⟩⟩
  segal m := ⟨segalTransportId n m, by
    have : IsIso (Pi.lift (segalTransportId.{u} n m).proj) :=
      ⟨⟨(isTerminalPullbackId _).from _, (isTerminalPullbackId _).hom_ext _ _,
        Pi.hom_ext _ _ fun _ => (isTerminalPullbackId _).hom_ext _ _⟩⟩
    exact isCategoricalEquivalence_of_isIso _⟩

/-- A `Δⁿ`-monoidal ∞-category is a coCartesian fibration. -/
theorem isCocartesianFibration_of_isDeltaPowMonoidal {n : ℕ} {E : SSet.{u}}
    {p : E ⟶ nerveDeltaPowOp.{u} n} (h : IsDeltaPowMonoidal p) : IsCocartesianFibration p :=
  h.cocartesianFibration

/-- The imported carrier is an inner fibration with coCartesian
lifts of every base edge from every vertex. -/
theorem isCocartesianFibration_iff {n : ℕ} {E : SSet.{u}} (p : E ⟶ nerveDeltaPowOp.{u} n) :
    IsCocartesianFibration p ↔ (innerFibrations p ∧
      ∀ (x : E _⦋0⦌) (g : (nerveDeltaPowOp.{u} n) _⦋1⦌), (nerveDeltaPowOp.{u} n).δ 1 g = p.app _ x →
        ∃ f : E _⦋1⦌, E.δ 1 f = x ∧ p.app _ f = g ∧ IsCocartesianEdge p f) :=
  Iff.rfl

/-- Non-instance: for `n ≥ 1`, the empty fibration is not `Δⁿ`-monoidal. At
`I = ([0], …, [0])` the set `|I|` is empty, so the product is terminal, and the equivalence gives
a vertex of the fibre. -/
theorem not_isDeltaPowMonoidal_of_isEmpty (n : ℕ) (hn : 1 ≤ n) (E : SSet.{u})
    (hE : ∀ k, IsEmpty (E.obj k)) (p : E ⟶ nerveDeltaPowOp.{u} n) : ¬ IsDeltaPowMonoidal p := by
  intro hp
  obtain ⟨T, hT⟩ := hp.segal (fun _ => 0)
  have := hT Δ[0]
  let x := hoFunctor.obj.equiv _ ((hoEHomMap Δ[0] (Pi.lift T.proj)).objPreimage
    ((hoFunctor.obj.equiv _).symm (yonedaEquiv (toUnit Δ[0] ≫
      eHomEquiv SSet (Pi.lift fun i => Fin.elim0 (i ⟨0, hn⟩))))))
  exact (hE _).false ((pullback.fst p _).app _ (yonedaEquiv ((eHomEquiv SSet).symm
    (stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm x))))

/-- Evaluation at the only factor, from the opposite of the one-fold product
`Fin 1 → SimplexCategory` to `Δᵒᵖ`, through `AsSmall`. -/
def evalZero : (AsSmall.{u} (Fin 1 → SimplexCategory))ᵒᵖ ⥤ AsSmall.{u} SimplexCategoryᵒᵖ where
  obj X := AsSmall.up.obj (op (AsSmall.down.obj X.unop 0))
  map f := AsSmall.up.map (AsSmall.down.map f.unop 0).op

/-- The constant tuple, from `Δᵒᵖ` to the opposite of the one-fold product
`Fin 1 → SimplexCategory`, through `AsSmall`. -/
def constTuple : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ (AsSmall.{u} (Fin 1 → SimplexCategory))ᵒᵖ where
  obj Y := op (AsSmall.up.obj (fun _ => (AsSmall.down.obj Y).unop))
  map g := (AsSmall.up.map (fun _ => (AsSmall.down.map g).unop)).op

/-- Evaluation and the constant tuple are inverse isomorphisms of categories. -/
theorem evalZero_comp_constTuple : evalZero.{u} ⋙ constTuple.{u} = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y f => ?_)
  · obtain ⟨⟨a⟩⟩ := X
    exact congrArg (fun b => op (AsSmall.up.obj b))
      (funext fun k => by rw [Subsingleton.elim k 0]; rfl)
  · obtain ⟨⟨a⟩⟩ := X
    obtain ⟨⟨b⟩⟩ := Y
    obtain ⟨⟨g⟩⟩ := f
    obtain ⟨a0, rfl⟩ : ∃ a0, a = fun _ => a0 := ⟨a 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
    obtain ⟨b0, rfl⟩ : ∃ b0, b = fun _ => b0 := ⟨b 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
    obtain ⟨g0, rfl⟩ : ∃ g0, g = fun _ => g0 := ⟨g 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- The constant tuple followed by evaluation is the identity. -/
theorem constTuple_comp_evalZero : constTuple.{u} ⋙ evalZero.{u} = 𝟭 _ :=
  rfl

/-- The comparison `N(Δ^{1,op}) ≅ N(Δᵒᵖ)` with the base of the `n = 1` carrier. -/
noncomputable def nerveDeltaPowOpOneIso : nerveDeltaPowOp.{u} 1 ≅ nerveSimplexCategoryOp.{u} where
  hom := nerveMap evalZero
  inv := nerveMap constTuple
  hom_inv_id := by
    change nerveMap (evalZero ⋙ constTuple) = nerveMap (𝟭 _)
    rw [evalZero_comp_constTuple]
  inv_hom_id := by
    change nerveMap (constTuple ⋙ evalZero) = nerveMap (𝟭 _)
    rw [constTuple_comp_evalZero]

/-- At `n = 1` the base is isomorphic to `N(Δᵒᵖ)` of the `n = 1` carrier. -/
theorem nonempty_nerveDeltaPowOp_one_iso :
    Nonempty (nerveDeltaPowOp.{u} 1 ≅ nerveSimplexCategoryOp.{u}) :=
  ⟨nerveDeltaPowOpOneIso⟩

/-- The comparison at `n = 1` sends the vertex `([3])` to the vertex `[3]` of `N(Δᵒᵖ)`. -/
theorem nerveDeltaPowOpOneIso_hom_vertex :
    nerveDeltaPowOpOneIso.{u}.hom.app _ (nerveDeltaPowOp.vertex (fun _ => 3)) =
      nerveSimplexCategoryOp.vertex 3 :=
  ComposableArrows.ext₀ rfl

/-- The functor predicate unfolds to the over-clause and preservation of all coCartesian
edges. -/
theorem isDeltaPowMonoidalFunctor_iff {n : ℕ} {E F : SSet.{u}} (p : E ⟶ nerveDeltaPowOp.{u} n)
    (q : F ⟶ nerveDeltaPowOp.{u} n) (φ : E ⟶ F) :
    IsDeltaPowMonoidalFunctor p q φ ↔
      (φ ≫ q = p ∧ ∀ e : E _⦋1⦌, IsCocartesianEdge p e → IsCocartesianEdge q (φ.app _ e)) :=
  ⟨fun h => ⟨h.1, fun e he => h.2 e trivial he⟩, fun h => ⟨h.1, fun e _ he => h.2 e he⟩⟩

/-- Inhabitant (degenerate fibration, concrete object `([2], [2])` with `|I|` of four
elements). -/
theorem nonempty_segalTransport_two :
    Nonempty (DeltaPowSegalTransport (𝟙 (nerveDeltaPowOp.{u} 2)) (fun _ => 2)) :=
  ⟨segalTransportId 2 (fun _ => 2)⟩

/-- The vertices `([0])` and `([1])` of `N(Δ^{1,op})` differ. -/
theorem vertex_zero_ne_vertex_one :
    nerveDeltaPowOp.vertex.{u} (n := 1) (fun _ => 0) ≠ nerveDeltaPowOp.vertex (fun _ => 1) := by
  intro h
  have h3 := congrArg
    (fun x : (nerveDeltaPowOp.{u} 1) _⦋0⦌ => (AsSmall.down.obj (x.obj 0).unop 0).len) h
  exact absurd (h3 : (0 : ℕ) = 1) zero_ne_one

/-- The inert edge of `I = ([2], [2])` at `i = (1, 0)` is `(δ 0, δ 2)`: in factor `0` it is
`0 ↦ 1, 1 ↦ 2`, in factor `1` it is `0 ↦ 0, 1 ↦ 1`. -/
theorem inertEdge_two_two :
    nerveDeltaPowOp.inertEdge.{u} (n := 2) (fun _ => 2) (![1, 0] : Fin 2 → Fin 2) =
      ComposableArrows.mk₁ (X₀ := op (AsSmall.up.obj (fun _ : Fin 2 => ⦋2⦌)))
        (X₁ := op (AsSmall.up.obj (fun _ : Fin 2 => ⦋1⦌)))
        (Quiver.Hom.op (AsSmall.up.map (![SimplexCategory.δ 0, SimplexCategory.δ 2] :
          (fun _ : Fin 2 => ⦋1⦌) ⟶ (fun _ : Fin 2 => (⦋2⦌ : SimplexCategory))))) := by
  have h : (fun k : Fin 2 => SimplexCategory.mkOfSucc ((![1, 0] : Fin 2 → Fin 2) k)) =
      ![SimplexCategory.δ 0, SimplexCategory.δ 2] := by
    funext k
    fin_cases k
    · exact SimplexCategory.mkOfSucc_one_eq_δ
    · exact SimplexCategory.mkOfSucc_zero_eq_δ
  exact congrArg (fun f : (fun _ : Fin 2 => ⦋1⦌) ⟶ (fun _ : Fin 2 => (⦋2⦌ : SimplexCategory)) =>
    ComposableArrows.mk₁ (X₀ := op (AsSmall.up.obj (fun _ : Fin 2 => ⦋2⦌)))
      (X₁ := op (AsSmall.up.obj (fun _ : Fin 2 => ⦋1⦌))) (Quiver.Hom.op (AsSmall.up.map f))) h

theorem not_isDeltaPowMonoidalFunctor_const :
    ¬ IsDeltaPowMonoidalFunctor (𝟙 (nerveDeltaPowOp.{u} 1)) (𝟙 _)
      (const (nerveDeltaPowOp.vertex (fun _ => 0))) := by
  intro h
  have h1 := h.1
  rw [Category.comp_id] at h1
  have h2 := congrArg
    (fun f : nerveDeltaPowOp.{u} 1 ⟶ nerveDeltaPowOp.{u} 1 =>
      f.app _ (nerveDeltaPowOp.vertex.{u} (n := 1) (fun _ => 1))) h1
  exact vertex_zero_ne_vertex_one ((const_app_zero _ _).symm.trans h2)

end SSet.DeltaPowSanity
