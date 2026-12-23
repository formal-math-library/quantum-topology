import Canon.Geometry.Manifold.Bordism.Embedded.Topology
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Circle

universe u

open CategoryTheory Set Bundle Manifold ClosedOrientedManifold MonoidalCategory
open scoped Manifold ContDiff

namespace Manifold.EmbeddedTopologySanity

section Classifying

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n} {W : Type u} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι₀ : Y₀ → W} {ι₁ : Y₁ → W}

/-- A point of `B(M, N)` meets the wall `W × {0}` exactly in `ι₀(M) × {0}`. Fails if the
embedding may touch the wall away from the incoming boundary.
Catalogue: qt-con-classifying-space-of-bordisms-b-m-n. -/
theorem range_inter_wall_zero (a : EmbeddedCobordism W ι₀ ι₁) :
    range a.2.1 ∩ {p | p.2 = 0} = range fun y => (ι₀ y, (0 : ℝ)) := by
  obtain ⟨B, e, -, -, -, hin, -, hx⟩ := a
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, h0⟩
    obtain ⟨y, rfl⟩ := (hx x).2.1 h0
    exact ⟨y, (hin y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨B.inclIn y, hin y⟩, rfl⟩

/-- Related embedded bordisms have the same image in `W × ℝ`. Fails if the relation forgets the
embedding (identifies all embeddings of diffeomorphic bordisms).
Catalogue: qt-con-classifying-space-of-bordisms-b-m-n. -/
theorem range_eq_of_rel {a b : EmbeddedCobordism W ι₀ ι₁} (h : EmbeddedCobordism.Rel W ι₀ ι₁ a b) :
    range a.2.1 = range b.2.1 := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ]
  exact φ.toDiffeomorph.surjective.range_comp _

/-- The image `[B, e] ↦ e(B) ⊆ W × ℝ` is well defined on `B(M, N)`: a point of `B(M, N)` is an
embedded submanifold. Fails if `B(M, N)` is a quotient by a coarser relation (e.g. bordism
class), whose points record invariants instead of the embedded manifold.
Catalogue: qt-con-classifying-space-of-bordisms-b-m-n. -/
theorem exists_range_lift (hW : ¬ FiniteDimensional ℝ W) :
    ∃ f : BordismClassifyingSpace W ι₀ ι₁ hW → Set (W × ℝ),
      ∀ a, f (Quot.mk _ a) = range a.2.1 :=
  ⟨Quot.lift (fun a => range a.2.1) fun _ _ h => range_eq_of_rel h, fun _ => rfl⟩

/-- Moving an embedded bordism by an ambient isotopy is a path in `B(M, N)`. Fails for the
discrete topology.
Catalogue: qt-con-classifying-space-of-bordisms-b-m-n. -/
theorem continuous_isotopy (hW : ¬ FiniteDimensional ℝ W) (B : Cobordism Y₀ Y₁)
    (e : B.W → W × ℝ) (Φ : SmoothMotion (W × ℝ))
    (h : ∀ s, IsEmbeddedCobordism W ι₀ ι₁ B (Φ.toFun s ∘ e)) :
    Continuous (X := ℝ) (Y := BordismClassifyingSpace W ι₀ ι₁ hW)
      fun s => Quot.mk _ ⟨B, _, h s⟩ :=
  continuous_iff_coinduced_le.2 (le_iSup_of_le (⟨⟨B, e, Φ⟩, h⟩ :
    {q : Σ B : Cobordism Y₀ Y₁, (B.W → W × ℝ) × SmoothMotion (W × ℝ) //
      ∀ s, IsEmbeddedCobordism W ι₀ ι₁ q.1 (q.2.2.toFun s ∘ q.2.1)}) le_rfl)

variable (hW : ¬ FiniteDimensional ℝ W)

/-- `toClass [B, e] = [B]`. Fails if `toClass` does not read the bordism off the point.
Catalogue: qt-con-classifying-space-of-bordisms-b-m-n. -/
theorem toClass_mk (a : EmbeddedCobordism W ι₀ ι₁) :
    BordismClassifyingSpace.toClass (ι₀ := ι₀) (ι₁ := ι₁) hW (Quot.mk _ a) = a.1.toClass :=
  rfl

/-- The bordism class is locally constant: `toClass` is continuous into the discrete topology.
Fails if plot curves may change the bordism.
Catalogue: qt-con-classifying-space-of-bordisms-b-m-n. -/
theorem continuous_toClass : letI : TopologicalSpace (CobordismClass Y₀ Y₁) := ⊥
    Continuous (BordismClassifyingSpace.toClass (ι₀ := ι₀) (ι₁ := ι₁) hW) :=
  letI : TopologicalSpace (CobordismClass Y₀ Y₁) := ⊥
  continuous_iSup_dom.2 fun q => continuous_coinduced_dom.2 <|
    (continuous_const (y := q.1.1.toClass)).congr fun _ => rfl

/-- `π₀` characterisation, half (a): points of `B(M, N)` joined by a path have the same class.
Fails for a topology in which a path can cross between bordism classes.
Catalogue: qt-con-classifying-space-of-bordisms-b-m-n. -/
theorem toClass_eq_of_joined {a b : BordismClassifyingSpace W ι₀ ι₁ hW} (h : Joined a b) :
    a.toClass hW = b.toClass hW := by
  let _ : TopologicalSpace (CobordismClass Y₀ Y₁) := ⊥
  have : DiscreteTopology (CobordismClass Y₀ Y₁) := ⟨rfl⟩
  obtain ⟨γ⟩ := h
  have := PreconnectedSpace.constant (f := BordismClassifyingSpace.toClass hW ∘ γ)
    inferInstance ((continuous_toClass hW).comp γ.continuous) (x := 0) (y := 1)
  rwa [Function.comp_apply, Function.comp_apply, γ.source, γ.target] at this

/-- Degenerate case `M = N = ∅`: an empty bordism with the empty embedding is a point of
`B(∅, ∅)` with that bordism's class. Fails if closed bordisms are excluded.
Catalogue: qt-con-classifying-space-of-bordisms-b-m-n. -/
theorem exists_toClass_eq_of_isEmpty [IsEmpty Y₀] [IsEmpty Y₁] (B : Cobordism Y₀ Y₁)
    [IsEmpty B.W] : ∃ b : BordismClassifyingSpace W ι₀ ι₁ hW, b.toClass hW = B.toClass := by
  have h : IsEmbeddedCobordism W ι₀ ι₁ B isEmptyElim :=
    ⟨fun x => isEmptyElim x,
      ⟨.of_subsingleton _, by rw [range_eq_empty]; exact isClosed_empty⟩,
      fun x => isEmptyElim x, fun y => isEmptyElim y, fun y => isEmptyElim y,
      fun x => isEmptyElim x⟩
  exact ⟨Quot.mk _ ⟨B, _, h⟩, rfl⟩

end Classifying

section Predicates

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} {W : Type u} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι₀ : Y₀ → W} {ι₁ : Y₁ → W} {ι₂ : Y₂ → W}

/-- An embedded cylinder contains all of `ι(Y) × [0, 1]`. Fails if `IsCylinder` only asks the
image to lie inside `ι(Y) × [0, 1]`.
Catalogue: qt-con-cob-t-n-regarded-informally-as-an-1-category. -/
theorem mem_range_of_isCylinder {a : EmbeddedCobordism W ι₀ ι₀} (h : a.IsCylinder) (y : Y₀)
    {t : ℝ} (ht : t ∈ Icc 0 1) : (ι₀ y, t) ∈ range a.2.1 := by
  rw [h]
  exact mk_mem_prod (mem_range_self y) ht

/-- A collared embedded bordism contains `ι₀(Y₀) × [0, ε)` for some `ε > 0`. Fails if `ε = 0` is
allowed (then every embedded bordism is collared).
Catalogue: qt-con-cob-t-n-regarded-informally-as-an-1-category. -/
theorem exists_pos_mem_range_of_isCollared {a : EmbeddedCobordism W ι₀ ι₁} (h : a.IsCollared) :
    ∃ ε > (0 : ℝ), ∀ y, ∀ t ∈ Ico 0 ε, (ι₀ y, t) ∈ range a.2.1 := by
  obtain ⟨ε, hε, h₀, -⟩ := h
  refine ⟨ε, hε, fun y t ht => ?_⟩
  have : (ι₀ y, t) ∈ range a.2.1 ∩ {p | p.2 < ε} := h₀ ▸ mk_mem_prod (mem_range_self y) ht
  exact this.1

/-- The image of the gluing is `a` squeezed into `W × [0, 1/2]` union `b` squeezed into
`W × [1/2, 1]`. Fails for the opposite composition order (`b` below `a`).
Catalogue: qt-con-cob-t-n-regarded-informally-as-an-1-category. -/
theorem range_of_isGluing {a : EmbeddedCobordism W ι₀ ι₁} {b : EmbeddedCobordism W ι₁ ι₂}
    {c : EmbeddedCobordism W ι₀ ι₂} (h : a.IsGluing b c) :
    range c.2.1 = (fun p : W × ℝ => (p.1, p.2 / 2)) '' range a.2.1 ∪
      (fun p : W × ℝ => (p.1, (p.2 + 1) / 2)) '' range b.2.1 := by
  obtain ⟨j₁, j₂, h₁, h₂, hu, -, -⟩ := h
  rw [← range_comp, ← range_comp, ← h₁, ← h₂, range_comp, range_comp, ← image_union, hu,
    image_univ]

end Predicates

section Skeleton

variable (C : OrientedBordismCategory.{u} 1) (c : StandardCircles.{u})

/-- Degenerate case: the object `0` of the chosen skeleton of `2Cob` is the empty 1-manifold.
Fails if the skeleton starts at one circle.
Catalogue: qt-con-the-chosen-skeleton-of-2cob. -/
theorem isEmpty_skeleton_zero : letI := C.toCategory
    IsEmpty ((TwoCobord.skeletonInclusion C c).obj (show TwoCobord C c from (0 : ℕ))) :=
  ⟨fun y => by
    have h : c.embed 0 y ∈ standardCircles 0 := (c.isStandardCircles 0).2.1 ▸ mem_range_self y
    simp only [standardCircles, Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.notMem_empty,
      Fin.isValue, iUnion_of_empty, iUnion_empty, mem_empty_iff_false] at h⟩

/-- The object `1` of the chosen skeleton of `2Cob` (a circle) is nonempty. Fails if the functor
is constant at `Σ_0 = ∅`.
Catalogue: qt-con-the-chosen-skeleton-of-2cob. -/
theorem nonempty_skeleton_one : letI := C.toCategory
    Nonempty ((TwoCobord.skeletonInclusion C c).obj (show TwoCobord C c from (1 : ℕ))) := by
  have hs : (standardCircles 1).Nonempty := by
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := EuclideanSpace.single (0 : Fin 2)
      (3 * (1 : ℕ) : ℝ)) (r := 1)).2 zero_le_one
    exact ⟨v, mem_iUnion₂.2 ⟨1, by simp only [Finset.Icc_self, Finset.mem_singleton], hv⟩⟩
  rw [← (c.isStandardCircles 1).2.1] at hs
  obtain ⟨_, y, -⟩ := hs
  exact ⟨y⟩

end Skeleton

section Isometries

variable {X : Type*} {n : ℕ} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- The projection `φ : X′ → X` is continuous. Fails if every curve is a plot.
Catalogue: qt-con-the-space-x-of-isometries-between-and-the-tautological-bundl. -/
theorem continuous_tautologicalIsometry_base [TopologicalSpace X]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (hW : ¬ FiniteDimensional ℝ W)
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] :
    Continuous (TautologicalIsometry.base : TautologicalIsometry n E W hW → X) :=
  continuous_iSup_dom.2 fun p => continuous_coinduced_dom.2 <|
    (FiberBundle.continuous_proj _ E).comp (p.2.1.comp
      ((continuous_id.prodMk continuous_const).subtype_mk fun s => (p.1 s).plane.zero_mem))

/-- For the trivial bundle `ζ = ℝⁿ` over a point, `(y, α) ↦ α v ∈ W` is continuous on `X′`.
Fails if plot curves may let the plane jump.
Catalogue: qt-con-the-space-x-of-isometries-between-and-the-tautological-bundl. -/
theorem continuous_iso_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (hW : ¬ FiniteDimensional ℝ W) (v : EuclideanSpace ℝ (Fin n)) :
    Continuous fun p : TautologicalIsometry n (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin n)))
      W hW => (p.iso v : W) :=
  continuous_iSup_dom.2 fun p => continuous_coinduced_dom.2 <|
    p.2.2.comp (f := fun s : ℝ =>
      (⟨(s, ⟨(), v⟩), rfl⟩ : {q : ℝ × TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin n))) // q.2.proj = (p.1 q.1).base}))
      ((continuous_id.prodMk continuous_const).subtype_mk _)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (hW : ¬ FiniteDimensional ℝ W)

/-- `α : ζ_x → y` preserves norms. Fails if `α` is only a linear isomorphism.
Catalogue: qt-con-the-space-x-of-isometries-between-and-the-tautological-bundl. -/
theorem norm_iso_apply (p : TautologicalIsometry n E W hW) (v : E p.base) :
    ‖(p.iso v : W)‖ = ‖v‖ :=
  p.iso.norm_map v

/-- Fibres `X′_y`, `X′_{y'}` over distinct planes are disjoint. Fails if `X′_y` is taken to be
the points whose plane lies in `y`.
Catalogue: qt-con-the-space-x-of-isometries-between-and-the-tautological-bundl. -/
theorem disjoint_fiber {y y' : Submodule ℝ W} (h : y ≠ y') :
    Disjoint (TautologicalIsometry.fiber (n := n) (E := E) hW y)
      (TautologicalIsometry.fiber hW y') :=
  Set.disjoint_left.2 fun _ hp hp' => h (hp.symm.trans hp')

/-- Degenerate case `n = 0` with zero fibres: `φ : X′ → X` is bijective (the only `0`-plane is
`⊥`, with one isometry onto it). Fails for planes of the wrong dimension.
Catalogue: qt-con-the-space-x-of-isometries-between-and-the-tautological-bundl. -/
theorem tautologicalIsometry_base_bijective [TopologicalSpace X]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)] [∀ x, Subsingleton (E x)] :
    Function.Bijective (TautologicalIsometry.base : TautologicalIsometry 0 E W hW → X) := by
  constructor
  · rintro ⟨x, y, hy, α⟩ ⟨x', y', hy', α'⟩ (rfl : x = x')
    have := α.symm.toLinearEquiv.toEquiv.subsingleton
    have := α'.symm.toLinearEquiv.toEquiv.subsingleton
    obtain rfl : y = ⊥ := Submodule.eq_bot_of_subsingleton
    obtain rfl : y' = ⊥ := Submodule.eq_bot_of_subsingleton
    obtain rfl : α = α' := LinearIsometryEquiv.ext fun _ => Subsingleton.elim _ _
    rfl
  · intro x
    refine ⟨⟨x, ⊥, finrank_bot ℝ W,
      { LinearEquiv.ofSubsingleton (E x) (⊥ : Submodule ℝ W) with
        norm_map' := fun v => ?_ }⟩, rfl⟩
    rw [Subsingleton.elim v 0, norm_zero]
    exact norm_eq_zero.2 (Subsingleton.elim _ _)

end Isometries

section Frames

variable {X : Type*} {n : ℕ} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- The fibre of `ζ_k` at a point of `X_k` has dimension `k` when `ζ` has rank `n`. Fails for
the fibre `im α` instead of `(im α)^⊥`, and for frames of `ℝ^k` instead of `ℝ^{n-k}`.
Catalogue: qt-con-the-spaces-x-k-and-bundles-k-from-a-vector-bundle-on-x. -/
theorem finrank_complement [∀ x, FiniteDimensional ℝ (E x)]
    (hE : ∀ x, Module.finrank ℝ (E x) = n) {k : ℕ} {hk : k ≤ n} (p : IsometricFrame n E k hk) :
    Module.finrank ℝ p.complement = k := by
  have h := (LinearMap.range p.frame.toLinearMap).finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj p.frame.injective, finrank_euclideanSpace_fin, hE] at h
  change Module.finrank ℝ (LinearMap.range p.frame.toLinearMap)ᗮ = k
  omega

/-- Degenerate case `X_n = X`: the projection `X_n → X` is bijective (the only frame of `ℝ⁰` is
zero). Fails for frames of `ℝ^k` instead of `ℝ^{n-k}`.
Catalogue: qt-con-the-spaces-x-k-and-bundles-k-from-a-vector-bundle-on-x. -/
theorem base_bijective_top : Function.Bijective
    (IsometricFrame.base : IsometricFrame n E n le_rfl → X) := by
  have : Subsingleton (EuclideanSpace ℝ (Fin (n - n))) := by rw [Nat.sub_self]; infer_instance
  constructor
  · rintro ⟨x, f⟩ ⟨y, g⟩ (rfl : x = y)
    congr 1
    ext v
    rw [Subsingleton.elim v 0, map_zero, map_zero]
  · intro x
    refine ⟨⟨x, { toLinearMap := 0, norm_map' := fun v => ?_ }⟩, rfl⟩
    simp only [Subsingleton.elim v 0, LinearMap.zero_apply, norm_zero]

variable [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  {k : ℕ} {hk : k ≤ n}

/-- The projection `X_k → X` is continuous. Fails if every curve is a plot of `X_k`.
Catalogue: qt-con-the-spaces-x-k-and-bundles-k-from-a-vector-bundle-on-x. -/
theorem continuous_isometricFrame_base [FiberBundle (EuclideanSpace ℝ (Fin n)) E] :
    Continuous (IsometricFrame.base : IsometricFrame n E k hk → X) :=
  continuous_iSup_dom.2 fun p => continuous_coinduced_dom.2 <|
    (FiberBundle.continuous_proj _ E).comp (p.2.comp
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin (n - k)))))))

omit [TopologicalSpace X] in
/-- The inclusion `ζ_k → ζ` is continuous. Fails if `ζ_k` is topologised through `X_k` alone.
Catalogue: qt-con-the-spaces-x-k-and-bundles-k-from-a-vector-bundle-on-x. -/
theorem continuous_complement_inclusion :
    Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin k))
        (fun p : IsometricFrame n E k hk => p.complement) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) v.proj.base (v.2 : E v.proj.base) :=
  continuous_snd.comp (continuous_induced_dom (f := fun v : TotalSpace (EuclideanSpace ℝ (Fin k))
      (fun p : IsometricFrame n E k hk => p.complement) =>
    (v.proj, TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) v.proj.base (v.2 : E v.proj.base))))

end Frames

section Thom

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)] in
/-- All of the circle bundle `T` is collapsed to one point of `V/T`. Fails for the fibrewise
collapse (each circle `T_x` to its own point).
Catalogue: qt-con-thom-class-setup-for-bundles-with-prescribed-relative-stiefe. -/
theorem thomSpace_mk_eq (a b : {v : TotalSpace (EuclideanSpace ℝ (Fin 2)) E // ‖v.2‖ ≤ 1})
    (ha : ‖a.1.2‖ = 1) (hb : ‖b.1.2‖ = 1) : (Quot.mk _ a : RankTwoThomSpace E) = Quot.mk _ b :=
  Quot.sound ⟨ha, hb⟩

variable [FiberBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- The fibre inclusion sends `[v] ∈ D_x/S_x` to `[(x, v)] ∈ V/T`. Fails for a constant map.
Catalogue: qt-con-thom-class-setup-for-bundles-with-prescribed-relative-stiefe. -/
theorem fiberThomMap_mk (x : X) (v : Metric.closedBall (0 : E x) 1) :
    fiberThomMap E x (Quot.mk _ v) =
      Quot.mk _ ⟨TotalSpace.mk' _ x v.1, mem_closedBall_zero_iff.mp v.2⟩ :=
  rfl

/-- Degenerate case: over an empty base every class is a Thom class. Fails if the condition asks
for nonvanishing on some fibre instead of every fibre.
Catalogue: qt-con-thom-class-setup-for-bundles-with-prescribed-relative-stiefe. -/
theorem isThomClass_of_isEmpty [IsEmpty X] (τ : Module.Dual (ZMod 2)
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (RankTwoThomSpace E)))) : IsThomClass E τ :=
  fun x => isEmptyElim x

/-- Non-instance: over a nonempty base the zero class is not a Thom class. Fails if the
nonvanishing condition is dropped or inverted.
Catalogue: qt-con-thom-class-setup-for-bundles-with-prescribed-relative-stiefe. -/
theorem ne_zero_of_isThomClass [Nonempty X] {τ : Module.Dual (ZMod 2)
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (RankTwoThomSpace E)))}
    (hτ : IsThomClass E τ) : τ ≠ 0 := by
  rintro rfl
  exact hτ (Classical.arbitrary X) (LinearMap.zero_comp _)

end Thom

noncomputable section Inhabitants

/-- `ℓ²(ℕ; ℝ)`, the model of `ℝ^∞` for the inhabitants below. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

/-- The standard unit vectors `e_i ∈ ℓ²`. -/
def l2Unit (i : ℕ) : L2 := lp.single 2 i (1 : ℝ)

/-- The `e_i` are orthonormal. -/
theorem orthonormal_l2Unit : Orthonormal ℝ l2Unit := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [l2Unit, lp.inner_single_left, lp.single_apply, Pi.single_apply, RCLike.inner_apply]

/-- `ℓ²` is infinite-dimensional: the hypothesis `hW` of `TautologicalIsometry` holds for it. -/
theorem not_finiteDimensional_L2 : ¬ FiniteDimensional ℝ L2 := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite l2Unit
    orthonormal_l2Unit.linearIndependent

/-- The linear map `ℝ² → ℓ²`, `v ↦ v₀ e₀ + v₁ e₁`. -/
def planeEmbedₗ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] L2 where
  toFun v := lp.single 2 0 (v 0) + lp.single 2 1 (v 1)
  map_add' v w := by
    simp only [PiLp.add_apply, lp.single_add]
    abel
  map_smul' c v := by
    simp only [PiLp.smul_apply, lp.single_smul, smul_add, RingHom.id_apply]

/-- `v ↦ v₀ e₀ + v₁ e₁` preserves inner products. -/
theorem inner_planeEmbedₗ (v w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (planeEmbedₗ v) (planeEmbedₗ w) = inner ℝ v w := by
  simp [planeEmbedₗ, inner_add_left, inner_add_right, lp.inner_single_left, lp.single_apply,
    RCLike.inner_apply, PiLp.inner_apply, Fin.sum_univ_two]

/-- The isometric embedding `ℝ² → ℓ²` onto the coordinate plane `⟨e₀, e₁⟩`. -/
def planeEmbed : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] L2 :=
  planeEmbedₗ.isometryOfInner inner_planeEmbedₗ

/-- The coordinate 2-plane `y = ⟨e₀, e₁⟩ ⊆ ℓ²`, a point of `BO(2) = Gr₂(ℝ^∞)`. -/
def coordPlane : Submodule ℝ L2 := LinearMap.range planeEmbed.toLinearMap

/-- `⟨e₀, e₁⟩` is a `2`-plane. -/
theorem finrank_coordPlane : Module.finrank ℝ coordPlane = 2 := by
  rw [coordPlane, LinearMap.finrank_range_of_inj planeEmbed.injective, finrank_euclideanSpace_fin]

/-- Lurie's `X′` for the trivial rank-2 Euclidean bundle `ζ = S¹ × ℝ²` over the circle and
`W = ℓ²`: the point `(x, y, α) = (1, ⟨e₀, e₁⟩, v ↦ v₀ e₀ + v₁ e₁)`, where `x = 1 ∈ S¹`,
`y ∈ BO(2)` is the coordinate plane and `α : ζ_1 = ℝ² ≃ y` is the isometry onto it (step (d) of
the reduction of Theorem 3.1.8 to the unoriented case, p. 60). Rank 2: the plane is a genuine
`2`-plane and `α` a genuine isometry, not the `n = 0` case of
`tautologicalIsometry_base_bijective`. -/
def circleTautologicalIsometry :
    TautologicalIsometry 2 (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 2))) L2
      not_finiteDimensional_L2 where
  base := 1
  plane := coordPlane
  finrank_plane := finrank_coordPlane
  iso := planeEmbed.equivRange

/-- The model sits over the base point `1 ∈ S¹`. -/
theorem circleTautologicalIsometry_base : circleTautologicalIsometry.base = 1 := rfl

/-- The isometry carries `e₀ ∈ ℝ²` to `e₀ ∈ ℓ²` (so `α` is the inclusion, not `0`). -/
theorem circleTautologicalIsometry_iso_single :
    (circleTautologicalIsometry.iso (EuclideanSpace.single 0 1) : L2) = l2Unit 0 := by
  change (planeEmbed (EuclideanSpace.single 0 1) : L2) = l2Unit 0
  simp [planeEmbed, planeEmbedₗ, l2Unit]

/-- The linear map `ℝ¹ → ℝ²`, `t ↦ t e_i`, onto the `i`-th coordinate axis. -/
def axisEmbedₗ (i : Fin 2) : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := v 0 • EuclideanSpace.single i (1 : ℝ)
  map_add' v w := by simp only [PiLp.add_apply, add_smul]
  map_smul' c v := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]

/-- `t ↦ t e_i` preserves inner products. -/
theorem inner_axisEmbedₗ (i : Fin 2) (v w : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ (axisEmbedₗ i v) (axisEmbedₗ i w) = inner ℝ v w := by
  simp [axisEmbedₗ, inner_smul_left, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply]

/-- The isometric embedding `ℝ¹ → ℝ²` onto the `i`-th coordinate axis. -/
def axisEmbed (i : Fin 2) : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (axisEmbedₗ i).isometryOfInner (inner_axisEmbedₗ i)

/-- Lurie's `X₁` (Example 3.3.12, `k = 1`) for the trivial rank-2 Euclidean bundle
`ζ = S¹ × ℝ²` over the circle: the point `(x, α) = (1, t ↦ t e₀)`, `α : ℝ^{2-1} → ζ_1 = ℝ²` the
isometric embedding onto the first axis; the fibre of `ζ₁` there is the line `ℝ e₁`
(`finrank_complement`). Rank 2 with `0 < k < n`, not the `k = n` case of `base_bijective_top`. -/
def circleAxisFrame :
    IsometricFrame 2 (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 2))) 1 one_le_two where
  base := 1
  frame := axisEmbed 0

/-- A second point of the same `X₁`: `(−1, t ↦ t e₁)`, over the antipodal base point with the
frame along the second axis (the complement is then `ℝ e₀`); `circleAxisFrame_ne` separates
the two models. -/
def circleAxisFrame' :
    IsometricFrame 2 (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 2))) 1 one_le_two where
  base := -1
  frame := axisEmbed 1

/-- The frame of `circleAxisFrame` sends `1 ∈ ℝ¹` to `e₀` (so `α` is not `0`). -/
theorem circleAxisFrame_frame_single :
    circleAxisFrame.frame (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = _
  simp

/-- The two points of `X₁` differ (already in their base points). -/
theorem circleAxisFrame_ne : circleAxisFrame ≠ circleAxisFrame' := by
  intro h
  have hb : ((circleAxisFrame.base : Circle) : ℂ).re = (circleAxisFrame'.base : ℂ).re := by rw [h]
  norm_num [circleAxisFrame, circleAxisFrame'] at hb

/-- `circleTautologicalIsometry` under a shorter name: the point `(1, ⟨e₀, e₁⟩, v ↦ v₀ e₀ + v₁ e₁)` of Lurie's `X′` for the trivial rank-2 bundle
over `S¹` and `W = ℓ²` (a genuine `2`-plane and a genuine isometry onto it).
Catalogue: qt-con-the-space-x-of-isometries-between-and-the-tautological-bundl. -/
def circleTautIso :
    TautologicalIsometry 2 (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 2))) L2
      not_finiteDimensional_L2 :=
  circleTautologicalIsometry

/-- `circleTautIso` is a rank-2 point, its plane has dimension `2`. -/
theorem finrank_circleTautIso_plane : Module.finrank ℝ circleTautIso.plane = 2 :=
  circleTautIso.finrank_plane

end Inhabitants

end Manifold.EmbeddedTopologySanity
