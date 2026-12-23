/-
The vector of two balls with one arc each is not zero.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBallVector
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator
import Canon.DGGPR.Proofs.Operations.Union
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Example
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Two balls with one arc each

The disjoint union of two balls with one arc each, read from the empty surface, is two arc balls,
and its vector is the product of their vectors, hence not zero.

## Main definitions

* `DefectTQFT.ArcBall.pairFilling`: the filling of the sum of two arc spheres.

## Main results

* `DefectTQFT.ArcBall.exists_isArcBalls_pair`: two arc balls with a vector that is not zero.
* `DefectTQFT.ArcBall.isArcBalls_relabelOut`: arc balls read through an isomorphism of surfaces.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set Function RibbonGraphB DGGPR
open DefectTQFT.FRS

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

section Union

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- The vector of a disjoint union of fillings is the product of their vectors. -/
theorem fillingVector_relabelIn_union (hZ : IsGraphFunctor obj map μ ε) {S T : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty S}
    {N : DecoratedCobordism DecoratedSurface.empty T}
    {U : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty) (S.sum T)}
    (hU : M.IsDisjointUnion N U) :
    fillingVector map ε (U.relabelIn (SurfaceIso.emptySum DecoratedSurface.empty).symm) =
      (μ S T).hom.hom (fillingVector map ε M ⊗ₜ[k] fillingVector map ε N) := by
  let e := SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)
  obtain ⟨L, -, hL⟩ := DecoratedCobordism.exists_isMappingCylinder e
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing L (U.relabelIn e.symm)
  have hd := hL.gluing_left hX
  rw [DecoratedCobordism.relabelIn_relabelIn, e.trans_symm,
    DecoratedCobordism.relabelIn_refl] at hd
  have hP : map U = map L ≫ map (U.relabelIn e.symm) :=
    (hZ.map_congr _ _ hd).symm.trans (hZ.map_comp _ _ _ hX)
  have key : ((ε.hom ≫ map M) ⊗ₘ (ε.hom ≫ map N)) ≫ (μ S T).hom =
      (λ_ (𝟙_ (ModuleCat.{v} k))).hom ≫ ε.hom ≫ map (U.relabelIn e.symm) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom .. |>.symm, Category.assoc,
      hZ.μ_natural M N U hU, hP, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc]
    have h2 : (𝟙_ (ModuleCat.{v} k) ◁ ε.hom) ≫ (ε.hom ▷ obj DecoratedSurface.empty) ≫
        (μ DecoratedSurface.empty DecoratedSurface.empty).hom ≫ map L =
          (λ_ (𝟙_ (ModuleCat.{v} k))).hom ≫ ε.hom := by
      rw [← hZ.left_unitality _ L hL, leftUnitor_naturality]
    rw [reassoc_of% h2]
  have h := congrArg (fun r : 𝟙_ (ModuleCat.{v} k) ⊗ 𝟙_ (ModuleCat.{v} k) ⟶ _ =>
    r.hom ((1 : k) ⊗ₜ[k] (1 : k))) key
  refine Eq.trans ?_ h.symm
  simp [fillingVector, e]

/-- A product of two vectors that are not zero is not zero. -/
theorem tmul_ne_zero {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[k] y ≠ 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, f x ≠ 0 := by
    by_contra h
    exact hx ((Module.forall_dual_apply_eq_zero_iff k x).1 fun f => not_not.1 fun hf => h ⟨f, hf⟩)
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual k W, g y ≠ 0 := by
    by_contra h
    exact hy ((Module.forall_dual_apply_eq_zero_iff k y).1 fun g => not_not.1 fun hg => h ⟨g, hg⟩)
  intro h
  have h' := congrArg (TensorProduct.lid k k ∘ TensorProduct.map f g) h
  simp [hf, hg] at h'

end Union

/-! ### Balls of a disjoint union -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Arc balls read through an isomorphism of surfaces. -/
theorem isArcBalls_relabelOut {S T : DecoratedSurface C} {ι : Type}
    {coord : S.surface.carrier → ι × (ℝ × ℝ × ℝ)} {colour : ι → Bool → C}
    {coupon : ∀ i, colour i true ⟶ (colour i false)ᘁ}
    {B : DecoratedCobordism DecoratedSurface.empty S} (h : IsArcBalls coord colour coupon B)
    (g : SurfaceIso S T) :
    IsArcBalls (fun s => coord (g.toDiffeomorph.symm s)) colour coupon (B.relabelOut g) := by
  obtain ⟨hw, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨hw, Ψ, h1, h2, h3, h4, h5, fun s => h6 _, h7, h8⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A local diffeomorphism carries the points over a condition read in space onto those over the
condition in its range. -/
theorem map_readSet {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {j : X → Y} {f : Y → ℝ × ℝ × ℝ}
    (hj : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j)
    (hs : ∀ x, Surjective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x))
    (hf : MDifferentiable (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f)
    (P : (ℝ × ℝ × ℝ) → C → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop) :
    (BordismFigure.map j (({z | P (f (j z.1)) z.2.2.2
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (f ∘ j) z.1 z.2.1)
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (f ∘ j) z.1 z.2.2.1)}, ∅) :
          BordismFigure C X)).1 =
      {z | z.1 ∈ range j ∧ P (f z.1) z.2.2.2
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f z.1 z.2.1)
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f z.1 z.2.2.1)} := by
  have hd : ∀ x v, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (f ∘ j) x v =
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f (j x)
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x v) := fun x v =>
    mfderiv_comp_apply x (hf _) (hj x) v
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mem_range_self _, by simpa only [mem_ofPred_eq, hd] using hy⟩
  · obtain ⟨w, τ, n, c⟩ := z
    rintro ⟨⟨x, rfl⟩, hz⟩
    refine ⟨⟨x, surjInv (hs x) τ, surjInv (hs x) n, c⟩, ?_, ?_⟩
    · simpa only [mem_ofPred_eq, hd, surjInv_eq (hs x)] using hz
    · simp only [surjInv_eq (hs x)]

variable (M : CGP.UnitBall.Model) {colour : Fin 2 → Bool → C}
  (coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ)

/-- The ball with the arc of one of the two pairs of colours. -/
def pairBall (n : Fin 2) :
    DecoratedCobordism DecoratedSurface.empty (arcSphere ![colour n true, colour n false]) :=
  ⟨M.W, arcInBall M ![colour n true, colour n false] (coupon n), 0⟩

/-- The disjoint union of the two balls, from the empty surface. -/
def pairFilling : DecoratedCobordism DecoratedSurface.empty
    ((arcSphere ![colour 0 true, colour 0 false]).sum
      (arcSphere ![colour 1 true, colour 1 false])) :=
  (⟨M.W.sum M.W, (pairBall M coupon 0).graph.juxtapose (pairBall M coupon 1).graph
      (δ := 1 / 8) ⟨by norm_num, le_rfl⟩, 0⟩ :
    DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty)
      ((arcSphere ![colour 0 true, colour 0 false]).sum
        (arcSphere ![colour 1 true, colour 1 false]))).relabelIn
      (SurfaceIso.emptySum DecoratedSurface.empty).symm

/-- The coordinates of the two balls. -/
def pairPoint : M.W.carrier ⊕ M.W.carrier → Fin 2 × (ℝ × ℝ × ℝ) :=
  Sum.elim (fun x => (0, ballPoint M x)) fun x => (1, ballPoint M x)

/-- The coordinates of the two spheres. -/
def pairCoord : ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier →
    Fin 2 × (ℝ × ℝ × ℝ) :=
  Sum.elim (fun s => (0, ballPoint M (M.W.outEnd s))) fun s => (1, ballPoint M (M.W.outEnd s))

/-- The inclusions of the two balls are local diffeomorphisms. -/
theorem mdifferentiable_inl_surjective :
    (MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inl : M.W.carrier → M.W.carrier ⊕ M.W.carrier) ∧
      ∀ x, Surjective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inl : M.W.carrier → M.W.carrier ⊕ M.W.carrier) x)) ∧
    (MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inr : M.W.carrier → M.W.carrier ⊕ M.W.carrier) ∧
      ∀ x, Surjective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
        (Sum.inr : M.W.carrier → M.W.carrier ⊕ M.W.carrier) x)) := by
  refine ⟨⟨ContMDiff.inl.mdifferentiable (n := ∞) (by simp), fun x v => ⟨v, ?_⟩⟩,
    ContMDiff.inr.mdifferentiable (n := ∞) (by simp), fun x v => ⟨v, ?_⟩⟩
  · have h := Manifold.mfderiv_inl_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1))
      (M := M.W.carrier) (M' := M.W.carrier) id x
    rw [mfderiv_id] at h
    exact DFunLike.congr_fun h v
  · have h := Manifold.mfderiv_inr_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1))
      (M := M.W.carrier) (M' := M.W.carrier) id x
    rw [mfderiv_id] at h
    exact DFunLike.congr_fun h v

/-- **The two balls are two arc balls.** -/
theorem isArcBalls_pairFilling :
    IsArcBalls (pairCoord M) colour coupon (pairFilling M coupon) := by
  set f : M.W.carrier ⊕ M.W.carrier → ℝ × ℝ × ℝ := fun x => (pairPoint M x).2
  have hf : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f := by
    have : f = Sum.elim (ballPoint M) (ballPoint M) := by funext x; cases x <;> rfl
    rw [this]
    exact (contMDiff_ballPoint M).sumElim (contMDiff_ballPoint M)
  obtain ⟨⟨hl, hl'⟩, hr, hr'⟩ := mdifferentiable_inl_surjective M
  let P : Fin 2 → (ℝ × ℝ × ℝ) → C → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop := fun n p X τ ν =>
    ∃ b : Bool, ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ), ∃ x : ℝ,
      p = (0, 0, side b * r) ∧ X = colour n b ∧ τ = ((0 : ℝ), (0 : ℝ), -(a * side b)) ∧
        ν = ((0 : ℝ), d, x)
  have h1 : ∀ n, (pairBall M coupon n).graph.figure.1 = {z | P n (ballPoint M z.1) z.2.2.2
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) z.1 z.2.1)
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) z.1 z.2.2.1)} := fun n => by
    refine (ribbon_figure M (colour n) (coupon n)).trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨_, b, r, hr, a, ha, d, hd, x, hp, hX, hτ, hν⟩
      exact ⟨b, r, hr, a, ha, d, hd, x, congrArg Prod.snd hp, hX, hτ, hν⟩
    · rintro ⟨b, r, hr, a, ha, d, hd, x, hp, hX, hτ, hν⟩
      exact ⟨0, b, r, hr, a, ha, d, hd, x, Prod.ext rfl hp, hX, hτ, hν⟩
  have hfst : ∀ (x : M.W.carrier ⊕ M.W.carrier), (pairPoint M x).1 = 0 ↔ x ∈ range Sum.inl := by
    rintro (x | x) <;> simp [pairPoint]
  have hfst' : ∀ (x : M.W.carrier ⊕ M.W.carrier), (pairPoint M x).1 = 1 ↔ x ∈ range Sum.inr := by
    rintro (x | x) <;> simp [pairPoint]
  refine ⟨rfl, pairPoint M, ?_, ?_, ?_, hf, ?_, ?_, ?_, 1 / 16, by norm_num, ?_⟩
  · intro i
    fin_cases i
    · exact (congrArg IsOpen (Set.ext hfst)).mpr isOpen_range_inl
    · exact (congrArg IsOpen (Set.ext hfst')).mpr isOpen_range_inr
  · rintro (x | x) (y | y) h <;> simp [pairPoint] at h
    · exact congrArg Sum.inl (ballPoint_injective M h)
    · exact congrArg Sum.inr (ballPoint_injective M h)
  · ext ⟨i, p⟩
    have hb : range (fun x => ((0 : Fin 1), ballPoint M x)) = univ ×ˢ roundBall := range_arcPoint M
    constructor
    · rintro ⟨x | x, h⟩ <;>
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨trivial, (hb.subset (mem_range_self x)).2⟩
    · rintro ⟨-, hp⟩
      obtain ⟨x, hx⟩ := hb.superset (show ((0 : Fin 1), p) ∈ univ ×ˢ roundBall from ⟨trivial, hp⟩)
      obtain rfl := congrArg Prod.snd hx
      fin_cases i
      exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr x, rfl⟩]
  · exact (Manifold.Orientation.preserves_sum_iff _ _ _ f).2
      ⟨preserves_ballPoint M, preserves_ballPoint M⟩
  · rintro (s | s) <;> rfl
  · have hl1 := map_readSet hl hl' (hf.mdifferentiable (by simp)) (P 0)
    have hr1 := map_readSet hr hr' (hf.mdifferentiable (by simp)) (P 1)
    refine (CobordismGraph.figure_juxtapose_fst (δ := 1 / 8) (hδ := ⟨by norm_num, le_rfl⟩)
      (pairBall M coupon 0).graph (pairBall M coupon 1).graph).trans ?_
    simp only [BordismFigure.map, h1]
    refine (congrArg₂ (· ∪ ·) hl1 hr1).trans ?_
    ext z
    constructor
    · rintro (⟨hz, b, r, hb, a, ha, d, hd, x, hp, hX, hτ, hν⟩ |
        ⟨hz, b, r, hb, a, ha, d, hd, x, hp, hX, hτ, hν⟩)
      · exact ⟨0, b, r, hb, a, ha, d, hd, x, Prod.ext ((hfst _).2 hz) hp, hX, hτ, hν⟩
      · exact ⟨1, b, r, hb, a, ha, d, hd, x, Prod.ext ((hfst' _).2 hz) hp, hX, hτ, hν⟩
    · rintro ⟨i, b, r, hb, a, ha, d, hd, x, hp, hX, hτ, hν⟩
      have hi := congrArg Prod.fst hp
      fin_cases i
      · exact Or.inl ⟨(hfst _).1 hi, b, r, hb, a, ha, d, hd, x, congrArg Prod.snd hp, hX, hτ, hν⟩
      · exact Or.inr ⟨(hfst' _).1 hi, b, r, hb, a, ha, d, hd, x, congrArg Prod.snd hp, hX, hτ, hν⟩
  · refine (CobordismGraph.figure_juxtapose_snd (δ := 1 / 8) (hδ := ⟨by norm_num, le_rfl⟩)
      (pairBall M coupon 0).graph (pairBall M coupon 1).graph).trans ?_
    simp only [BordismFigure.map]
    rw [show (pairBall M coupon 0).graph.figure.2 = _ from
        coupon_figure M ![colour 0 true, colour 0 false] (coupon 0),
      show (pairBall M coupon 1).graph.figure.2 = _ from
        coupon_figure M ![colour 1 true, colour 1 false] (coupon 1)]
    ext ⟨w, A⟩
    constructor
    · rintro (⟨⟨w', _⟩, ⟨_, rfl, ρ, hρ, e1, e2⟩, h⟩ | ⟨⟨w', _⟩, ⟨_, rfl, ρ, hρ, e1, e2⟩, h⟩) <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact ⟨0, rfl, ρ, fun q => Prod.ext rfl (congrArg Prod.snd (hρ q) :), e1, e2⟩
      · exact ⟨1, rfl, ρ, fun q => Prod.ext rfl (congrArg Prod.snd (hρ q) :), e1, e2⟩
    · rintro ⟨i, rfl, ρ, hρ, e1, e2⟩
      fin_cases i
      · choose w' hw' using fun q => (hfst (w q)).1 (congrArg Prod.fst (hρ q) :)
        refine Or.inl ⟨(w', _), ⟨0, rfl, ρ, fun q => Prod.ext rfl ?_, e1, e2⟩,
          Prod.ext (funext hw') rfl⟩
        exact (congrArg (fun x => (pairPoint M x).2) (hw' q)).trans (congrArg Prod.snd (hρ q) :)
      · choose w' hw' using fun q => (hfst' (w q)).1 (congrArg Prod.fst (hρ q) :)
        refine Or.inr ⟨(w', _), ⟨0, rfl, ρ, fun q => Prod.ext rfl ?_, e1, e2⟩,
          Prod.ext (funext hw') rfl⟩
        exact (congrArg (fun x => (pairPoint M x).2) (hw' q)).trans (congrArg Prod.snd (hρ q) :)

end DefectTQFT.ArcBall

namespace DefectTQFT.ArcBall

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **Two arc balls of simple colours with a vector that is not zero.** -/
theorem exists_isArcBalls_pair (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) :
    ∃ M : CGP.UnitBall.Model, ∀ {colour : Fin 2 → Bool → C}
      (coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ) [∀ n, Simple (colour n true)]
      [∀ n, IsIso (coupon n)],
      IsArcBalls (pairCoord M) colour coupon (pairFilling M coupon) ∧
        fillingVector Z.map Z.unit (pairFilling M coupon) ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_fillingVector_arcInBall_ne_zero hθ hD Z
  refine ⟨M, fun {colour} coupon _ _ => ⟨isArcBalls_pairFilling M coupon, ?_⟩⟩
  have hne : ∀ n, fillingVector Z.map Z.unit (pairBall M coupon n) ≠ 0 := fun n =>
    hM (colour n) (asIso (coupon n))
  have hU : (pairBall M coupon 0).IsDisjointUnion (pairBall M coupon 1)
      ⟨M.W.sum M.W, (pairBall M coupon 0).graph.juxtapose (pairBall M coupon 1).graph
        (δ := 1 / 8) ⟨by norm_num, le_rfl⟩, 0⟩ :=
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
      CobordismGraph.figure_juxtapose_fst (hδ := ⟨by norm_num, le_rfl⟩) ..,
      CobordismGraph.figure_juxtapose_snd (hδ := ⟨by norm_num, le_rfl⟩) .., rfl⟩
  have h := fillingVector_relabelIn_union Z.isGraphTQFT.1 hU
  intro h0
  exact tmul_ne_zero (hne 0) (hne 1)
    ((Z.μ _ _).toLinearEquiv.map_eq_zero_iff.1 (h.symm.trans h0))

end DefectTQFT.ArcBall

end
