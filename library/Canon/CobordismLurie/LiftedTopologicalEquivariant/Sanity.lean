import Canon.CobordismLurie.LiftedTopologicalEquivariant
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Tests for the passage to singular complexes in a larger universe

The action is pointwise, the passage is composition on vertices, injective, and bijective out of
the group itself, and in the small universe both agree with the small notions.
-/

namespace CobordismLurie.LiftedTopologicalEquivariantSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

universe w

variable {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [MulAction G P] [ContinuousSMul G P] {Y : Type w} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y]

omit [MulAction G P] [ContinuousSMul G P] [TopologicalSpace P] in
/-- A constant simplex of the group moves a constant simplex to the translated point. -/
theorem action_const (n : SimplexCategoryᵒᵖ) (γ : G) (y : Y) :
    smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (ContinuousMap.yonedaPresheaf extSimplexTop Y)
        (ULift.up (ContinuousMap.const (ExtSimplex n.unop.len) γ) :
          (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj n)
        (ContinuousMap.const (ExtSimplex n.unop.len) y) =
      (ContinuousMap.const (ExtSimplex n.unop.len) (γ • y) :
        (ContinuousMap.yonedaPresheaf extSimplexTop Y).obj n) :=
  ContinuousMap.ext fun _ => rfl

/-- In the small universe the action is the action on singular complexes of small spaces. -/
theorem action_agrees {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (n : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj n)
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop Y).obj n) :
    smulApp (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (ContinuousMap.yonedaPresheaf extSimplexTop Y) (ULift.up g) σ =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop Y) g σ :=
  ContinuousMap.ext fun _ => rfl

/-- The translations of the line move its constant simplices. -/
theorem translation_moves (n : SimplexCategoryᵒᵖ) :
    smulApp (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop (Multiplicative ℝ)))
        (ContinuousMap.yonedaPresheaf extSimplexTop (Multiplicative ℝ))
        (ULift.up (ContinuousMap.const (ExtSimplex n.unop.len) (Multiplicative.ofAdd 1)) :
          (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop (Multiplicative ℝ))).obj n)
        (ContinuousMap.const (ExtSimplex n.unop.len) 1) ≠
      (ContinuousMap.const (ExtSimplex n.unop.len) 1 :
        (ContinuousMap.yonedaPresheaf extSimplexTop (Multiplicative ℝ)).obj n) := by
  rw [action_const]
  intro e
  have h := congrArg (fun φ : C(ExtSimplex n.unop.len, Multiplicative ℝ) =>
    φ (ExtSimplex.vertex 0)) e
  change Multiplicative.ofAdd (1 : ℝ) * 1 = 1 at h
  rw [mul_one] at h
  exact one_ne_zero (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm))

/-- On vertices the passage is composition with the map. -/
theorem vertex_composition (f : (topEquivariantHom (ULift.{w} G) (ULift.{w} P) Y).obj (op ⦋0⦌))
    (φ : C(P, Y)) (hφ : ∀ p t, f.1 (ULift.up p, t) = φ p) (c : SimplexCategoryᵒᵖ)
    (b : op ⦋0⦌ ⟶ c) (σ : C(ExtSimplex c.unop.len, P)) :
    ((liftedSingularEquivariantMap G P Y).app (op ⦋0⦌) f).1.app c b (ULift.up σ) =
      (φ.comp σ : (ContinuousMap.yonedaPresheaf extSimplexTop Y).obj c) :=
  ContinuousMap.ext fun t => hφ (σ t) _

/-- The member at the identity operator, at a constant simplex, is the family itself. -/
theorem value_const (n : SimplexCategoryᵒᵖ)
    (f : (topEquivariantHom (ULift.{w} G) (ULift.{w} P) Y).obj n) (p : P) :
    ((liftedSingularEquivariantMap G P Y).app n f).1.app n (𝟙 n)
        (ULift.up (ContinuousMap.const (ExtSimplex n.unop.len) p)) =
      (f.1.comp ((ContinuousMap.const (ExtSimplex n.unop.len) (ULift.up p)).prodMk
        (ContinuousMap.id _)) : (ContinuousMap.yonedaPresheaf extSimplexTop Y).obj n) :=
  ContinuousMap.ext fun t => congrArg (fun s => f.1 (ULift.up p, s))
    (congrArg (fun φ : C(ExtSimplex n.unop.len, ExtSimplex n.unop.len) => φ t)
      (extSimplexMap_id n.unop))

/-- It is injective in every dimension. -/
theorem lifted_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((liftedSingularEquivariantMap G P Y).app n) := by
  intro f f' e
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  obtain ⟨⟨p⟩, t⟩ := x
  have h := (value_const n f p).symm.trans
    ((congrArg (fun a => a.1.app n (𝟙 n) (ULift.up (ContinuousMap.const _ p))) e).trans
      (value_const n f' p))
  exact congrArg (fun ψ : C(ExtSimplex n.unop.len, Y) => ψ t) h

/-- Out of the group itself it is bijective in every dimension. -/
theorem lifted_regular_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((liftedSingularEquivariantMap G G Y).app n) := by
  refine ⟨lifted_injective n, fun a => ?_⟩
  let S := liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)
  let u : S.obj n := ULift.up (ContinuousMap.const (ExtSimplex n.unop.len) 1)
  let γ : C(ExtSimplex n.unop.len, Y) := a.1.app n (𝟙 n) u
  let f : (topEquivariantHom (ULift.{w} G) (ULift.{w} G) Y).obj n :=
    ⟨⟨fun x => x.1.down • γ x.2,
      (continuous_uliftDown.comp continuous_fst).smul (γ.continuous.comp continuous_snd)⟩,
      fun g h t => mul_smul g.down h.down (γ t)⟩
  refine ⟨f, Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))⟩
  ext σ
  let σ' : C(ExtSimplex c.unop.len, G) := ULift.down σ
  let uc : S.obj c := ULift.up (ContinuousMap.const (ExtSimplex c.unop.len) 1)
  have hu : a.1.app c b uc = (ContinuousMap.yonedaPresheaf extSimplexTop Y).map b
      (a.1.app n (𝟙 n) u) := by
    refine Eq.trans ?_ (congrArg (fun φ => φ u) (a.1.naturality b (𝟙 n)))
    exact congrArg (fun β => a.1.app c β uc) (Category.id_comp b).symm
  have hs : smulApp S S σ uc = σ :=
    congrArg ULift.up (ContinuousMap.ext fun t => mul_one (σ' t))
  have ha := (congrArg (a.1.app c b) hs.symm).trans ((a.2 c b σ uc).trans
    (congrArg (smulApp S (ContinuousMap.yonedaPresheaf extSimplexTop Y) σ) hu))
  refine Eq.trans ?_ ha.symm
  exact ContinuousMap.ext fun t => rfl

/-- It commutes with composition by a continuous equivariant map of targets: if `f'` is `f`
followed by `ψ`, so is each member of its image. -/
theorem lifted_postcompose {Y' : Type w} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] (ψ : C(Y, Y')) (n : SimplexCategoryᵒᵖ)
    (f : (topEquivariantHom (ULift.{w} G) (ULift.{w} P) Y).obj n)
    (f' : (topEquivariantHom (ULift.{w} G) (ULift.{w} P) Y').obj n)
    (hf : ∀ x, f'.1 x = ψ (f.1 x)) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
    (σ : C(ExtSimplex c.unop.len, P)) :
    ((liftedSingularEquivariantMap G P Y').app n f').1.app c b (ULift.up σ) =
      (ψ.comp (((liftedSingularEquivariantMap G P Y).app n f).1.app c b (ULift.up σ) :
        C(ExtSimplex c.unop.len, Y)) : (ContinuousMap.yonedaPresheaf extSimplexTop Y').obj c) :=
  ContinuousMap.ext fun _ => hf _

/-- In every universe some continuous equivariant map of the lifted line is the translation by
one: its passage sends the constant simplex at the origin to the constant simplex at one. -/
theorem translation_passage :
    haveI : ContinuousSMul (Multiplicative ℝ) (ULift.{w} (Multiplicative ℝ)) :=
      ⟨continuous_uliftUp.comp (continuous_fst.mul (continuous_uliftDown.comp continuous_snd))⟩
    ∃ f : (topEquivariantHom (ULift.{w} (Multiplicative ℝ)) (ULift.{w} (Multiplicative ℝ))
        (ULift.{w} (Multiplicative ℝ))).obj (op ⦋0⦌),
      (show C(ExtSimplex 0, ULift.{w} (Multiplicative ℝ)) from
        ((liftedSingularEquivariantMap (Multiplicative ℝ) (Multiplicative ℝ)
          (ULift.{w} (Multiplicative ℝ))).app (op ⦋0⦌) f).1.app (op ⦋0⦌) (𝟙 _)
          (ULift.up (ContinuousMap.const (ExtSimplex 0) 1))) (ExtSimplex.vertex 0) =
        ULift.up (Multiplicative.ofAdd 1) :=
  ⟨⟨⟨fun x => ULift.up (x.1.down * Multiplicative.ofAdd 1),
      continuous_uliftUp.comp ((continuous_uliftDown.comp continuous_fst).mul continuous_const)⟩,
    fun g p _ => congrArg ULift.up (mul_assoc g.down p.down _)⟩,
    congrArg ULift.up (one_mul _)⟩

/-- In the small universe the lifted source is the small simplicial set of continuous equivariant
maps. -/
theorem source_agrees {G P Y : Type} [Group G] [TopologicalSpace P] [TopologicalSpace Y]
    [MulAction G P] [MulAction G Y] :
    ∃ e : topEquivariantHom (ULift.{0} G) (ULift.{0} P) Y ≅ topEquivariantHom G P Y,
      ∀ (n : SimplexCategoryᵒᵖ) (f : (topEquivariantHom (ULift.{0} G) (ULift.{0} P) Y).obj n)
        (p : P) (t : ExtSimplex n.unop.len), (e.hom.app n f).1 (p, t) = f.1 (ULift.up p, t) :=
  ⟨NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun f => ⟨f.1.comp ((ContinuousMap.mk ULift.up continuous_uliftUp).prodMap
        (ContinuousMap.id _)), fun g p t => f.2 (ULift.up g) (ULift.up p) t⟩
      invFun := fun f => ⟨f.1.comp ((ContinuousMap.mk ULift.down continuous_uliftDown).prodMap
        (ContinuousMap.id _)), fun g p t => f.2 g.down p.down t⟩
      left_inv := fun f => Subtype.ext (ContinuousMap.ext fun _ => rfl)
      right_inv := fun f => Subtype.ext (ContinuousMap.ext fun _ => rfl) })
    (fun {n m} θ => by
      apply ConcreteCategory.hom_ext
      intro f
      exact Subtype.ext (ContinuousMap.ext fun x => rfl)),
    fun n f p t => rfl⟩

/-- In the small universe the passage has the values of the small one. -/
theorem passage_agrees {G P Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace P] [TopologicalSpace Y] [MulAction G P] [ContinuousSMul G P]
    [MulAction G Y] [ContinuousSMul G Y] (n : SimplexCategoryᵒᵖ)
    (f : (topEquivariantHom (ULift.{0} G) (ULift.{0} P) Y).obj n)
    (f' : (topEquivariantHom G P Y).obj n) (hf : ∀ p t, f.1 (ULift.up p, t) = f'.1 (p, t))
    (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c) :
    ((liftedSingularEquivariantMap G P Y).app n f).1.app c b (ULift.up σ) =
      ((singularEquivariantMap G P Y).app n f').1.app c b σ :=
  ContinuousMap.ext fun _ => hf _ _

end CobordismLurie.LiftedTopologicalEquivariantSanity
