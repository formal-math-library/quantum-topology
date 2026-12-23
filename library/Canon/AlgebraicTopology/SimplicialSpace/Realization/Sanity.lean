import Canon.AlgebraicTopology.SimplicialSpace.Realization
import Canon.Models.PathLifting

universe u v

open CategoryTheory CategoryTheory.Limits Opposite Simplicial unitInterval

namespace SimplicialSpaceSanity

/-- `Δ⁰` is a point. Catches a simplex indexed by `n` coordinates instead of `n + 1`
(`Δ⁰` empty). Catalogue: ht-con-the-standard-cosimplicial-space. -/
theorem nonempty_unique_toTop_zero : Nonempty (Unique (SimplexCategory.toTop.{u}.obj ⦋0⦌)) :=
  ⟨inferInstance⟩

/-- `Δ¹` is homeomorphic to `[0, 1]`. Catches a simplex indexed by `n` coordinates instead
of `n + 1` (`Δ¹` a point). Catalogue: ht-con-the-standard-cosimplicial-space. -/
theorem nonempty_toTop₀_one_homeomorph : Nonempty (SimplexCategory.toTop₀.obj ⦋1⦌ ≃ₜ I) :=
  ⟨stdSimplexHomeomorphUnitInterval⟩

/-- The coface `δ₀ : Δ⁰ → Δ¹` picks out the vertex `e₁ = (0, 1)` (a `0` inserted in
coordinate `0`). Catches a coface convention with `δ₀` hitting `e₀`.
Catalogue: ht-con-the-standard-cosimplicial-space. -/
theorem toTop₀_map_δ_zero (t : SimplexCategory.toTop₀.obj ⦋0⦌) :
    SimplexCategory.toTop₀.map (SimplexCategory.δ 0) t =
      (stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) := by
  obtain rfl : t = (stdSimplex.vertex (S := ℝ) (0 : Fin 1) : stdSimplex ℝ (Fin 1)) :=
    Subsingleton.elim _ _
  exact (stdSimplex.map_vertex _ _).trans (congrArg _ (by decide))

/-- Codegeneracy: `σ₀ : Δ² → Δ¹` sends `(t₀, t₁, t₂)` to `(t₀ + t₁, t₂)` (coordinates `0` and `1`
added). Catches a codegeneracy that drops a coordinate or adds the wrong pair.
Catalogue: ht-con-the-standard-cosimplicial-space. -/
theorem toTop₀_map_σ_zero (t : stdSimplex ℝ (Fin 3)) :
    ⇑(show stdSimplex ℝ (Fin 2) from SimplexCategory.toTop₀.map (SimplexCategory.σ 0)
      (show SimplexCategory.toTop₀.obj ⦋2⦌ from t)) =
      ![t 0 + t 1, t 2] := by
  ext i
  change FunOnFinite.linearMap ℝ ℝ (SimplexCategory.σ (n := 1) 0) (t : Fin 3 → ℝ) i = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_three]
  have h₀ : SimplexCategory.σ (n := 1) 0 0 = 0 := rfl
  have h₁ : SimplexCategory.σ (n := 1) 0 1 = 0 := rfl
  have h₂ : SimplexCategory.σ (n := 1) 0 2 = 1 := rfl
  fin_cases i <;> simp [h₀, h₁, h₂]

variable (X : SimplicialObject TopCat.{u})

/-- The vertex `e₀ = (1, 0)` of `Δ¹`. -/
noncomputable def vertexZero : SimplexCategory.toTop.{u}.obj ⦋1⦌ :=
  ULift.up (stdSimplex.vertex (S := ℝ) (0 : Fin 2))

/-- Degenerate case `q = 0`: every point of `X₀ × Δ⁰` is non-degenerate, as the source decrees.
Catches an interior condition failing on `Δ⁰` and a degeneracy test that flags 0-simplices.
Catalogue: ht-def-non-degenerate-point-of-x-q-x-delta-q. -/
theorem isNondegeneratePoint_zero (x : X _⦋0⦌) (t : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
    X.IsNondegeneratePoint x t := by
  refine ⟨by simp [SSet.nonDegenerate], fun i ↦ ?_⟩
  exact lt_of_lt_of_eq one_pos
    (stdSimplex.eq_one_of_unique (show stdSimplex ℝ (Fin 1) from t.down) i).symm

/-- Non-instance: a vertex of `Δ¹` is not interior, so `(x, e₀)` is never non-degenerate.
Catches ⸢interior⸣ read as the topological interior of `Δ^q` in itself (everything).
Catalogue: ht-def-non-degenerate-point-of-x-q-x-delta-q. -/
theorem not_isNondegeneratePoint_vertexZero (x : X _⦋1⦌) :
    ¬ X.IsNondegeneratePoint x vertexZero := by
  rintro ⟨-, h⟩
  have := h 1
  simp [vertexZero] at this

/-- Non-instance: a degenerate simplex `s₀ x` gives no non-degenerate point, whatever `t` is.
Catches a definition that tests only the coordinate `t`.
Catalogue: ht-def-non-degenerate-point-of-x-q-x-delta-q. -/
theorem not_isNondegeneratePoint_σ (x : X _⦋0⦌) (t : SimplexCategory.toTop.{u}.obj ⦋1⦌) :
    ¬ X.IsNondegeneratePoint ((X.σ 0).hom x) t := by
  rintro ⟨h, -⟩
  refine h ?_
  rw [SSet.degenerate_eq_iUnion_range_σ]
  exact Set.mem_iUnion.2 ⟨0, x, rfl⟩

open Classical in
/-- Any subset `A` of a discrete space is an NDR-pair, with `u` the indicator of `Aᶜ` and `h` the
constant homotopy. -/
noncomputable def discreteNDR {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] (A : Set Y) :
    ContinuousMap.NDRPair A where
  u := ⟨fun y ↦ if y ∈ A then 0 else 1, continuous_of_discreteTopology⟩
  h := ⟨Prod.snd, continuous_snd⟩
  preimage_u_zero := by
    ext y
    by_cases hy : y ∈ A
    · simp [hy]
    · simp only [Set.mem_preimage, ContinuousMap.coe_mk, Set.mem_singleton_iff, hy, iff_false]
      exact fun h ↦ by simpa using congrArg Subtype.val h
  h_zero _ := rfl
  h_of_mem _ _ _ := rfl
  h_one_mem y hy := by
    by_contra h
    have h' : y ∉ A := h
    simp [h'] at hy

/-- Agreement: Mathlib's set of degenerate `(q + 1)`-simplices is May's `sX_q = ⋃_{j ≤ q} s_j X_q`.
Catches `sX_q` built from `s_0` alone or from the face maps.
Catalogue: ht-def-proper-simplicial-space. -/
theorem degenerateSubspace_eq (q : ℕ) :
    X.degenerateSubspace q = ⋃ j : Fin (q + 1), Set.range (X.σ j).hom := by
  rw [SimplicialObject.degenerateSubspace, SSet.degenerate_eq_iUnion_range_σ]
  rfl

/-- In a proper simplicial space each `sX_q` is closed (it is `u⁻¹(0)`). Catches a properness
condition that drops the function `u` (a bare deformation condition).
Catalogue: ht-def-proper-simplicial-space. -/
theorem isClosed_degenerateSubspace (hX : X.IsProper) (q : ℕ) :
    IsClosed (X.degenerateSubspace q) := by
  obtain ⟨R, -⟩ := hX q
  rw [← R.preimage_u_zero]
  exact isClosed_singleton.preimage R.u.continuous

/-- A simplicial space with discrete levels (a simplicial set) is strictly proper. Catches a
definition demanding more than the NDR conditions (CW structure, nonempty `A`, `u ≠ 0`).
Catalogue: ht-def-proper-simplicial-space. -/
theorem isStrictlyProper_of_discrete [∀ n : ℕ, DiscreteTopology (X _⦋n⦌)] :
    X.IsStrictlyProper :=
  ⟨fun _ ↦ ⟨discreteNDR _, fun _ _ hx ↦ hx⟩, fun _ _ ↦ ⟨discreteNDR _, fun _ _ hx ↦ hx⟩⟩

/-- A simplicial space with discrete levels (a simplicial set) is proper. Catches a properness
condition stronger than the NDR condition on pairs of discrete spaces.
Catalogue: ht-def-proper-simplicial-space. -/
theorem isProper_of_discrete [∀ n : ℕ, DiscreteTopology (X _⦋n⦌)] : X.IsProper :=
  (isStrictlyProper_of_discrete X).1

section Lifting

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]

/-- The lifting function `λ((b, x), f) = (f(·), x)` of the projection `B × F → B`. -/
def fstLift : ContinuousMap.LiftingFunction (⟨Prod.fst, continuous_fst⟩ : C(B × F, B)) where
  lift := ContinuousMap.curry ⟨fun p ↦ (p.1.1.2 p.2, p.1.1.1.2),
    (continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd)).prodMk (continuous_snd.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_fst)))⟩
  lift_zero ef := Prod.ext ef.2.symm rfl
  comp_lift _ := rfl

/-- Instance: the projection `B × F → B` has a homotopy-associative lifting function. Catches a
transport or composite convention that does not typecheck or compose (`gf` taken as `g` first).
Catalogue: ht-def-homotopy-associative-lifting-function-for-a-hurewicz-fibrati. -/
theorem exists_isHomotopyAssociative_fst :
    ∃ L : ContinuousMap.LiftingFunction (⟨Prod.fst, continuous_fst⟩ : C(B × F, B)),
      L.IsHomotopyAssociative := by
  let L := fstLift (B := B) (F := F)
  refine ⟨L, fun f g ↦ ?_⟩
  have : (L.transport g).comp (L.transport f) = L.transport (f.trans g) :=
    ContinuousMap.ext fun e ↦ Subtype.ext (Prod.ext (g.target.trans (f.trans g).target.symm) rfl)
  rw [this]

/-- Non-instance: the inclusion of `0` into `[0, 1]` has no lifting function (the path `id`
cannot be lifted). Catches a lifting function without the condition `p ∘ λ(e, f) = f`.
Catalogue: ht-def-homotopy-associative-lifting-function-for-a-hurewicz-fibrati. -/
theorem isEmpty_liftingFunction_const :
    IsEmpty (ContinuousMap.LiftingFunction (ContinuousMap.const Unit (0 : I))) := by
  refine ⟨fun L ↦ ?_⟩
  have h := DFunLike.congr_fun (L.comp_lift ⟨((), ContinuousMap.id I), rfl⟩) 1
  have h' : ((0 : I) : ℝ) = ((1 : I) : ℝ) := congrArg Subtype.val h
  norm_num at h'

/-- Degenerate case `p = id`: every lifting function of the identity of `B` is homotopy
associative (each fibre is a point, so the two maps of fibres agree). Catches an associativity
condition that the trivial fibration fails, e.g. one comparing `gf` with `fg`.
Catalogue: ht-def-homotopy-associative-lifting-function-for-a-hurewicz-fibrati. -/
theorem isHomotopyAssociative_id (L : ContinuousMap.LiftingFunction (ContinuousMap.id B)) :
    L.IsHomotopyAssociative := fun {_ _ b''} f g ↦ by
  have : Subsingleton (ContinuousMap.id B ⁻¹' {b''}) :=
    ⟨fun a b ↦ Subtype.ext ((show a.1 = b'' from a.2).trans (show b.1 = b'' from b.2).symm)⟩
  have : (L.transport g).comp (L.transport f) = L.transport (f.trans g) :=
    ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
  rw [this]

end Lifting

/-- A map out of a space with no points is continuous. -/
lemma continuous_of_empty {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (f : α → β)
    (h : α → Empty) : Continuous f := by
  have : IsEmpty α := ⟨fun a ↦ (h a).elim⟩
  exact continuous_of_discreteTopology

/-- The simplicial space empty in every degree. -/
def emptySpace : SimplicialObject TopCat.{0} := (SimplicialObject.const _).obj (TopCat.of Empty)

/-- The unique map out of `emptySpace`. -/
def fromEmpty (B : SimplicialObject TopCat.{0}) : emptySpace ⟶ B where
  app _ := TopCat.ofHom ⟨fun e ↦ Empty.elim e, continuous_of_empty _ fun e ↦ e⟩
  naturality _ _ _ := by ext e; exact Empty.elim e

/-- Degenerate case: the map from the empty simplicial space to any `B` is a simplicial Hurewicz
fibration. Catches a definition requiring surjectivity or nonempty fibres.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem isSimplicialHurewiczFibration_fromEmpty (B : SimplicialObject TopCat.{0}) :
    SimplicialObject.IsSimplicialHurewiczFibration (fromEmpty B) := by
  refine ⟨⟨fun i ↦ ⟨⟨fun ef ↦ Empty.elim ef.1.1, continuous_of_empty _ fun ef ↦ ef.1.1⟩,
    fun ef ↦ Empty.elim ef.1.1, fun ef ↦ Empty.elim ef.1.1⟩, fun _ e ↦ Empty.elim e⟩,
    fun _ _ ↦ ⟨⟨fun _ ↦ ⟨fun r ↦ Empty.elim r.2.1, continuous_of_empty _ fun r ↦ r.2.1⟩,
      fun _ _ _ e ↦ Empty.elim e.1⟩, fun _ e ↦ Empty.elim e.1⟩⟩

/-- A simplicial Hurewicz fibration is levelwise a Hurewicz fibration (each `p_i` has a lifting
function). Catches a definition keeping only the associativity homotopies.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem nonempty_liftingFunction {E B : SimplicialObject TopCat.{u}} (p : E ⟶ B)
    (hp : SimplicialObject.IsSimplicialHurewiczFibration p) (i : ℕ) :
    Nonempty (ContinuousMap.LiftingFunction (p.app (op ⦋i⦌)).hom) :=
  let ⟨L, _⟩ := hp; ⟨L.lift i⟩

/-- Non-instance: the constant simplicial map `{*} → [0, 1]` at `0` is not a simplicial Hurewicz
fibration. Catches a definition without the section condition `π_* λ_* = 1`.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem not_isSimplicialHurewiczFibration_const :
    ¬ SimplicialObject.IsSimplicialHurewiczFibration
      ((SimplicialObject.const TopCat.{0}).map (TopCat.ofHom (ContinuousMap.const Unit (0 : I)))) :=
  fun hp ↦ (nonempty_liftingFunction _ hp 0).elim isEmpty_liftingFunction_const.false

section Associativity

variable {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E']
  [TopologicalSpace B'] {p : C(E, B)} {p' : C(E', B')}

/-- The path `h` run up to time `s / 2`: the path `t ↦ h (t s / 2)`, continuous in `(h, s)`. -/
noncomputable def runTo (Y : Type*) [TopologicalSpace Y] : C(C(I, Y) × I, C(I, Y)) :=
  ContinuousMap.curry ⟨fun r ↦ r.1.1 (Set.projIcc 0 1 zero_le_one ((r.2 : ℝ) * r.1.2 / 2)),
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)))⟩

/-- The path `h` run from time `s² / 2` on: the path `t ↦ h (s² / 2 + t (1 - s² / 2))`, continuous
in `(h, s)`. -/
noncomputable def runFrom (Y : Type*) [TopologicalSpace Y] : C(C(I, Y) × I, C(I, Y)) :=
  ContinuousMap.curry ⟨fun r ↦ r.1.1 (Set.projIcc 0 1 zero_le_one
      ((r.1.2 : ℝ) * r.1.2 / 2 + r.2 * (1 - r.1.2 * r.1.2 / 2))),
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)))⟩

theorem runTo_apply {Y : Type*} [TopologicalSpace Y] (h : C(I, Y)) (s t : I) :
    runTo Y (h, s) t = h (Set.projIcc 0 1 zero_le_one ((t : ℝ) * s / 2)) := rfl

theorem runFrom_apply {Y : Type*} [TopologicalSpace Y] (h : C(I, Y)) (s t : I) :
    runFrom Y (h, s) t = h (Set.projIcc 0 1 zero_le_one
      ((s : ℝ) * s / 2 + t * (1 - s * s / 2))) := rfl

theorem runTo_zero {Y : Type*} [TopologicalSpace Y] (h : C(I, Y)) (s : I) :
    runTo Y (h, s) 0 = h 0 := by
  rw [runTo_apply, Set.Icc.coe_zero, zero_mul, zero_div, Set.projIcc_left]
  rfl

theorem runFrom_zero {Y : Type*} [TopologicalSpace Y] (h : C(I, Y)) (s : I) :
    runFrom Y (h, s) 0 = runTo Y (h, s) s := by
  rw [runFrom_apply, runTo_apply, Set.Icc.coe_zero, zero_mul, add_zero]

theorem runFrom_one {Y : Type*} [TopologicalSpace Y] (h : C(I, Y)) (s : I) :
    runFrom Y (h, s) 1 = h 1 := by
  rw [runFrom_apply, Set.Icc.coe_one, one_mul, add_sub_cancel, Set.projIcc_right]
  rfl

/-- For `p e = h 0`, the point `λ(λ(e, h|[0, s/2])(s), h|[s²/2, 1])(1)` over `h 1`, continuous in
`(s, e, h)`. -/
noncomputable def assocMap (L : ContinuousMap.LiftingFunction p) :
    C(I × {ef : E × C(I, B) // p ef.1 = ef.2 0}, E) where
  toFun r := L.lift ⟨(L.lift ⟨(r.2.1.1, runTo B (r.2.1.2, r.1)),
      r.2.2.trans (runTo_zero _ _).symm⟩ r.1, runFrom B (r.2.1.2, r.1)),
    (DFunLike.congr_fun (L.comp_lift _) r.1).trans (runFrom_zero _ _).symm⟩ 1
  continuous_toFun := by
    refine (continuous_eval_const 1).comp (L.lift.continuous.comp (Continuous.subtype_mk
      (Continuous.prodMk ?_ ?_) _))
    · refine continuous_eval.comp (Continuous.prodMk (L.lift.continuous.comp (Continuous.subtype_mk
        (Continuous.prodMk ?_ ?_) _)) continuous_fst)
      · fun_prop
      · exact (runTo B).continuous.comp (by fun_prop)
    · exact (runFrom B).continuous.comp (by fun_prop)

/-- `assocMap` lies over the end point `h 1`. -/
theorem map_assocMap (L : ContinuousMap.LiftingFunction p) (s : I)
    (ef : {ef : E × C(I, B) // p ef.1 = ef.2 0}) : p (assocMap L (s, ef)) = ef.1.2 1 :=
  (DFunLike.congr_fun (L.comp_lift _) 1).trans (runFrom_one _ _)

/-- At `s = 0`, `assocMap` is `λ(e, h)(1)`. -/
theorem assocMap_zero (L : ContinuousMap.LiftingFunction p)
    (ef : {ef : E × C(I, B) // p ef.1 = ef.2 0}) : assocMap L (0, ef) = L.lift ef 1 := by
  refine congrArg (fun r ↦ L.lift r 1) (Subtype.ext (Prod.ext (L.lift_zero _) ?_))
  ext t
  change ef.1.2 (Set.projIcc 0 1 zero_le_one _) = ef.1.2 t
  congr 1
  refine (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one) ?_).trans (Set.projIcc_val zero_le_one t)
  simp

/-- The first half of `f.trans g` is `f`. -/
theorem trans_firstHalf {b b' b'' : B} (f : Path b b') (g : Path b' b'') (t : I) :
    (f.trans g) (Set.projIcc 0 1 zero_le_one ((t : ℝ) / 2)) = f t := by
  have ht : (t : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  rw [Set.projIcc_of_mem _ ht, Path.trans_apply, dif_pos (show (t : ℝ) / 2 ≤ 1 / 2 by
    linarith [t.2.2])]
  exact congrArg f (Subtype.ext (mul_div_cancel₀ (t : ℝ) two_ne_zero))

/-- The second half of `f.trans g` is `g`. -/
theorem trans_secondHalf {b b' b'' : B} (f : Path b b') (g : Path b' b'') (t : I) :
    (f.trans g) (Set.projIcc 0 1 zero_le_one (1 / 2 + (t : ℝ) / 2)) = g t := by
  have ht : 1 / 2 + (t : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  rw [Set.projIcc_of_mem _ ht, Path.trans_apply]
  split_ifs with hs
  · have hs' : 1 / 2 + (t : ℝ) / 2 ≤ 1 / 2 := hs
    have ht0 : (t : ℝ) = 0 := le_antisymm (by linarith) t.2.1
    have hf : f ⟨2 * (1 / 2 + (t : ℝ) / 2), ⟨by linarith [t.2.1], by linarith⟩⟩ = f 1 :=
      congrArg f (Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) = 1; rw [ht0]; ring))
    exact hf.trans (f.target.trans (g.source.symm.trans (congrArg g (Subtype.ext ht0.symm))))
  · exact congrArg g (Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) - 1 = t; ring))

/-- At `s = 1` and `h = f.trans g`, `assocMap` is `λ(λ(e, f)(1), g)(1)`. -/
theorem assocMap_one (L : ContinuousMap.LiftingFunction p) {b b' b'' : B} (f : Path b b')
    (g : Path b' b'') (e : p ⁻¹' {b}) (h : p e.1 = (f.trans g).toContinuousMap 0) :
    assocMap L (1, ⟨(e.1, (f.trans g).toContinuousMap), h⟩) =
      (L.transport g (L.transport f e)).1 := by
  have h₁ : runTo B ((f.trans g).toContinuousMap, 1) = f.toContinuousMap :=
    ContinuousMap.ext fun t ↦ (congrArg (fun r : ℝ ↦ (f.trans g) (Set.projIcc 0 1 zero_le_one r))
      (by rw [Set.Icc.coe_one, mul_one])).trans (trans_firstHalf f g t)
  have h₂ : runFrom B ((f.trans g).toContinuousMap, 1) = g.toContinuousMap :=
    ContinuousMap.ext fun t ↦ (congrArg (fun r : ℝ ↦ (f.trans g) (Set.projIcc 0 1 zero_le_one r))
      (by rw [Set.Icc.coe_one]; ring)).trans (trans_secondHalf f g t)
  refine congrArg (fun r ↦ L.lift r 1) (Subtype.ext (Prod.ext ?_ h₂))
  exact congrArg (fun r ↦ L.lift r 1) (Subtype.ext (Prod.ext rfl h₁))

/-- Every lifting function is homotopy associative: `assocMap`, run backwards, is a homotopy from
`e ↦ λ(λ(e, f)(1), g)(1)` to `e ↦ λ(e, gf)(1)`.
Catalogue: ht-def-homotopy-associative-lifting-function-for-a-hurewicz-fibrati. -/
theorem isHomotopyAssociative (L : ContinuousMap.LiftingFunction p) : L.IsHomotopyAssociative := by
  intro b b' b'' f g
  have h0 (e : p ⁻¹' {b}) : p e.1 = (f.trans g).toContinuousMap 0 :=
    (show p e.1 = b from e.2).trans (f.trans g).source.symm
  refine ⟨⟨⟨fun r ↦ ⟨assocMap L (σ r.1, ⟨(r.2.1, (f.trans g).toContinuousMap), h0 r.2⟩),
    (map_assocMap L _ _).trans (f.trans g).target⟩, ?_⟩, fun e ↦ Subtype.ext ?_,
    fun e ↦ Subtype.ext ?_⟩⟩
  · exact ((assocMap L).continuous.comp ((continuous_symm.comp continuous_fst).prodMk
      (((continuous_subtype_val.comp continuous_snd).prodMk continuous_const).subtype_mk
        _))).subtype_mk _
  · exact (congrArg (fun s ↦ assocMap L (s, ⟨(e.1, (f.trans g).toContinuousMap), h0 e⟩))
      symm_zero).trans (assocMap_one L f g e (h0 e))
  · exact (congrArg (fun s ↦ assocMap L (s, ⟨(e.1, (f.trans g).toContinuousMap), h0 e⟩))
      symm_one).trans (assocMap_zero L _)

/-- `assocMap` is natural in maps that commute with the lifting functions. -/
theorem assocMap_natural (L : ContinuousMap.LiftingFunction p)
    (L' : ContinuousMap.LiftingFunction p') (φ : C(E, E')) (ψ : C(B, B'))
    (hL : ∀ (e : E) (f : C(I, B)) (h : p e = f 0) (h' : p' (φ e) = ψ (f 0)),
      L'.lift ⟨(φ e, ψ.comp f), h'⟩ = φ.comp (L.lift ⟨(e, f), h⟩))
    (s : I) (e : E) (f : C(I, B)) (h : p e = f 0) (h' : p' (φ e) = ψ (f 0)) :
    assocMap L' (s, ⟨(φ e, ψ.comp f), h'⟩) = φ (assocMap L (s, ⟨(e, f), h⟩)) := by
  have h₁ : p e = runTo B (f, s) 0 := h.trans (runTo_zero _ _).symm
  have h₂ : p (L.lift ⟨(e, runTo B (f, s)), h₁⟩ s) = runFrom B (f, s) 0 :=
    (DFunLike.congr_fun (L.comp_lift _) s).trans (runFrom_zero _ _).symm
  have h₁' : p' (φ e) = ψ (runTo B (f, s) 0) := h'.trans (congrArg ψ (runTo_zero _ _).symm)
  have k₁ := DFunLike.congr_fun (hL e (runTo B (f, s)) h₁ h₁') s
  have h₂' : p' (φ (L.lift ⟨(e, runTo B (f, s)), h₁⟩ s)) = ψ (runFrom B (f, s) 0) :=
    (congrArg p' k₁).symm.trans ((DFunLike.congr_fun (L'.comp_lift _) s).trans
      (congrArg ψ (runFrom_zero _ _).symm))
  have k₂ := DFunLike.congr_fun (hL _ (runFrom B (f, s)) h₂ h₂') 1
  have k₃ : assocMap L' (s, ⟨(φ e, ψ.comp f), h'⟩) = L'.lift
      ⟨(φ (L.lift ⟨(e, runTo B (f, s)), h₁⟩ s), ψ.comp (runFrom B (f, s))), h₂'⟩ 1 :=
    congrArg (fun r ↦ L'.lift r 1) (Subtype.ext (Prod.ext k₁ rfl))
  exact k₃.trans k₂

end Associativity

/-- Condition (i) of Definition 12.5 holds for every simplicial lifting function `λ_*`: the map
`H_γ(t, e)` lifts the path `γ(gf)` up to time `(1 - t)/2`, and from the point reached at time
`(1 - t)²/2` lifts the rest. -/
theorem exists_levelwiseFiberHomotopy {E B : SimplicialObject TopCat.{u}} {p : E ⟶ B}
    (L : SimplicialObject.SimplicialLiftingFunction p) {q : ℕ} {x y z : B _⦋q⦌} (f : Path x y)
    (g : Path y z) :
    ∃ H : SimplicialObject.LevelwiseFiberHomotopy p x z,
      ∀ {i : ℕ} (γ : ⦋i⦌ ⟶ ⦋q⦌) (e : (p.app (op ⦋i⦌)).hom ⁻¹' {(B.map γ.op).hom x}),
        H.Joins γ e
          ((L.lift i).transport (g.map (B.map γ.op).hom.continuous)
            ((L.lift i).transport (f.map (B.map γ.op).hom.continuous) e))
          ((L.lift i).transport ((f.trans g).map (B.map γ.op).hom.continuous) e) := by
  let w {i : ℕ} (γ : ⦋i⦌ ⟶ ⦋q⦌) : C(I, B _⦋i⦌) :=
    (B.map γ.op).hom.comp (f.trans g).toContinuousMap
  have h0 {i : ℕ} (γ : ⦋i⦌ ⟶ ⦋q⦌) (e : (p.app (op ⦋i⦌)).hom ⁻¹' {(B.map γ.op).hom x}) :
      (p.app (op ⦋i⦌)).hom e.1 = w γ 0 :=
    (show _ = (B.map γ.op).hom x from e.2).trans
      (congrArg (B.map γ.op).hom (f.trans g).source.symm)
  have h1 {i : ℕ} (γ : ⦋i⦌ ⟶ ⦋q⦌) : w γ 1 = (B.map γ.op).hom z :=
    congrArg (B.map γ.op).hom (f.trans g).target
  refine ⟨⟨fun {i} γ ↦ ⟨fun r ↦ ⟨assocMap (L.lift i) (σ r.1, ⟨(r.2.1, w γ), h0 γ r.2⟩),
    (map_assocMap _ _ _).trans (h1 γ)⟩, ?_⟩, ?_⟩, fun {i} γ e ↦ ⟨?_, ?_⟩⟩
  · refine ((assocMap (L.lift i)).continuous.comp ?_).subtype_mk _
    exact (continuous_symm.comp continuous_fst).prodMk
      (((continuous_subtype_val.comp continuous_snd).prodMk continuous_const).subtype_mk _)
  · intro m n θ γ t e he
    have hw : w (θ ≫ γ) = (B.map θ.op).hom.comp (w γ) := by
      ext t
      change (B.map (γ.op ≫ θ.op)).hom _ = (B.map θ.op).hom ((B.map γ.op).hom _)
      rw [B.map_comp]
      rfl
    have key := assocMap_natural (L.lift n) (L.lift m) (E.map θ.op).hom (B.map θ.op).hom
      (fun e f h h' ↦ L.naturality θ e f h h') (σ t) e.1 (w γ) (h0 γ e)
      ((congrArg (fun φ ↦ φ.hom e.1) (p.naturality θ.op)).trans
        (congrArg (B.map θ.op).hom (h0 γ e)))
    refine Eq.trans ?_ key
    exact congrArg (fun r ↦ assocMap (L.lift m) (σ t, r)) (Subtype.ext (Prod.ext rfl hw))
  · have hc := (B.map γ.op).hom.continuous
    have hw : w γ = ((f.map hc).trans (g.map hc)).toContinuousMap := by
      rw [← Path.map_trans]
      rfl
    refine Subtype.ext (Eq.trans ?_ (assocMap_one (L.lift i) (f.map hc) (g.map hc) e
      ((h0 γ e).trans (congrArg (fun w : C(I, B _⦋i⦌) ↦ w 0) hw))))
    exact congrArg (assocMap (L.lift i)) (Prod.ext symm_zero (Subtype.ext (Prod.ext rfl hw)))
  · refine Subtype.ext ((congrArg (fun s ↦ assocMap (L.lift i) (s, ⟨(e.1, w γ), h0 γ e⟩))
      symm_one).trans ?_)
    exact assocMap_zero (L.lift i) _

/-- A map of simplicial spaces is a simplicial Hurewicz fibration as soon as it has a simplicial
lifting function: the associativity condition comes for free, as it does for maps of spaces. Catches
a homotopy whose parameter is no point of `[0, 1]`, and one that does not see the operator `γ`.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem isSimplicialHurewiczFibration_iff {E B : SimplicialObject TopCat.{u}} (p : E ⟶ B) :
    SimplicialObject.IsSimplicialHurewiczFibration p ↔
      Nonempty (SimplicialObject.SimplicialLiftingFunction p) :=
  ⟨fun ⟨L, _⟩ ↦ ⟨L⟩, fun ⟨L⟩ ↦ ⟨L, fun f g ↦ exists_levelwiseFiberHomotopy L f g⟩⟩

/-- Instance: the identity of every simplicial space is a simplicial Hurewicz fibration, with
`λ(e, f) = f`. Catches a homotopy between the parts of `B` over the simplices `γx` and `γz`: where
`γx = γ'x` and `γz ≠ γ'z` there is none that takes `γx` to `γz`.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem isSimplicialHurewiczFibration_id (B : SimplicialObject TopCat.{u}) :
    SimplicialObject.IsSimplicialHurewiczFibration (𝟙 B) :=
  (isSimplicialHurewiczFibration_iff _).2 ⟨⟨fun _ ↦
    ⟨⟨fun ef ↦ ef.1.2, continuous_snd.comp continuous_subtype_val⟩, fun ef ↦ ef.2.symm,
      fun _ ↦ rfl⟩, fun _ _ _ _ _ ↦ rfl⟩⟩

/-- For a map `p : E → B` of spaces, the map of constant simplicial spaces is a simplicial Hurewicz
fibration exactly when `p` is a Hurewicz fibration (has a lifting function). Catches a homotopy
whose parameter is no point of `[0, 1]`, and an associativity condition asked with equality.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem isSimplicialHurewiczFibration_constMap_iff {E B : TopCat.{u}} (p : E ⟶ B) :
    SimplicialObject.IsSimplicialHurewiczFibration ((SimplicialObject.const TopCat.{u}).map p) ↔
      Nonempty (ContinuousMap.LiftingFunction p.hom) := by
  rw [isSimplicialHurewiczFibration_iff]
  exact ⟨fun ⟨L⟩ ↦ ⟨L.lift 0⟩, fun ⟨L⟩ ↦ ⟨⟨fun _ ↦ L, fun _ _ _ _ _ ↦ rfl⟩⟩⟩

/-- The map of constant simplicial spaces from `T` to a point. -/
def toPoint (T : TopCat.{0}) : (SimplicialObject.const TopCat.{0}).obj T ⟶
    (SimplicialObject.const TopCat.{0}).obj (TopCat.of Unit) :=
  (SimplicialObject.const TopCat.{0}).map (TopCat.ofHom (ContinuousMap.const T ()))

/-- Over a point, a simplicial homotopy between self-maps `u` and `v` of a constant simplicial space
`T` is a homotopy of maps of spaces. Catches a parameter in the simplices of `Δ[1]`, for which only
equal maps are homotopic here, and a parameter in `[0, 1]` without continuity, for which all are.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem exists_levelwiseFiberHomotopy_toPoint_iff {T : TopCat.{0}} (u v : C(T, T)) :
    (∃ H : SimplicialObject.LevelwiseFiberHomotopy (toPoint T) (q := 0) () (),
      ∀ {i : ℕ} (γ : ⦋i⦌ ⟶ ⦋0⦌) (e : T), H.Joins γ ⟨e, rfl⟩ ⟨u e, rfl⟩ ⟨v e, rfl⟩) ↔
        u.Homotopic v := by
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun ⟨F⟩ ↦ ?_⟩
  · refine ⟨⟨⟨fun r ↦ (H.app (𝟙 ⦋0⦌) (r.1, ⟨r.2, rfl⟩)).1, ?_⟩,
      fun e ↦ congrArg Subtype.val (hH (𝟙 _) e).1, fun e ↦ congrArg Subtype.val (hH (𝟙 _) e).2⟩⟩
    exact continuous_subtype_val.comp ((H.app (𝟙 ⦋0⦌)).continuous.comp
      (continuous_fst.prodMk (continuous_snd.subtype_mk _)))
  · exact ⟨⟨fun γ ↦ ⟨fun r ↦ ⟨F (r.1, r.2.1), rfl⟩,
      (F.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩, fun _ _ _ _ _ ↦ rfl⟩,
      fun _ e ↦ ⟨Subtype.ext (F.apply_zero _), Subtype.ext (F.apply_one _)⟩⟩

/-- A simplicial lifting function for a map `p` of constant simplicial spaces is one lifting
function for `p`, the same in every degree.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem simplicialLiftingFunction_constMap_lift_eq {E B : TopCat.{0}} (p : E ⟶ B)
    (L : SimplicialObject.SimplicialLiftingFunction ((SimplicialObject.const TopCat.{0}).map p))
    (i : ℕ) (e : E) (f : C(I, B)) (h : p e = f 0) :
    (L.lift i).lift ⟨(e, f), h⟩ = (L.lift 0).lift ⟨(e, f), h⟩ :=
  L.naturality (SimplexCategory.const ⦋i⦌ ⦋0⦌ 0) e f h h

/-- Over a point, a simplicial homotopy between self-maps of a constant simplicial space is the same
map `I × T → T` in every degree.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem levelwiseFiberHomotopy_toPoint_app_eq {T : TopCat.{0}}
    (H : SimplicialObject.LevelwiseFiberHomotopy (toPoint T) (q := 0) () ()) {i : ℕ}
    (γ : ⦋i⦌ ⟶ ⦋0⦌) (t : I) (e : T) :
    (H.app γ (t, ⟨e, rfl⟩)).1 = (H.app (𝟙 ⦋0⦌) (t, ⟨e, rfl⟩)).1 := by
  have h : ∀ γ' : ⦋i⦌ ⟶ ⦋0⦌, γ' = γ →
      (H.app γ' (t, ⟨e, rfl⟩)).1 = (H.app γ (t, ⟨e, rfl⟩)).1 := by
    rintro _ rfl
    rfl
  exact (h _ (Category.comp_id γ)).symm.trans (H.naturality γ (𝟙 ⦋0⦌) t ⟨e, rfl⟩ rfl)

/-- May's remark (iii) after Definition 12.5: for every simplicial lifting function `λ_*` and every
simplex `x`, `H_γ(t, e) = λ_i(e, c)(t)`, with `c` the constant path at `γx`, is a simplicial
homotopy from the identity of `p⁻¹(x_*)`.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem exists_levelwiseFiberHomotopy_self {E B : SimplicialObject TopCat.{u}} {p : E ⟶ B}
    (L : SimplicialObject.SimplicialLiftingFunction p) {q : ℕ} (x : B _⦋q⦌) :
    ∃ H : SimplicialObject.LevelwiseFiberHomotopy p x x,
      ∀ {i : ℕ} (γ : ⦋i⦌ ⟶ ⦋q⦌) (e : (p.app (op ⦋i⦌)).hom ⁻¹' {(B.map γ.op).hom x}),
        H.app γ (0, e) = e ∧
          ∀ t, (H.app γ (t, e)).1 =
            (L.lift i).lift ⟨(e.1, ContinuousMap.const I ((B.map γ.op).hom x)), e.2⟩ t := by
  refine ⟨⟨fun {i} γ ↦ ⟨fun r ↦ ⟨(L.lift i).lift
      ⟨(r.2.1, ContinuousMap.const I ((B.map γ.op).hom x)), r.2.2⟩ r.1,
      DFunLike.congr_fun ((L.lift i).comp_lift _) r.1⟩, ?_⟩, ?_⟩,
    fun {i} γ e ↦ ⟨Subtype.ext ((L.lift i).lift_zero _), fun _ ↦ rfl⟩⟩
  · exact (continuous_eval.comp (((L.lift i).lift.continuous.comp (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const) _)).prodMk
        continuous_fst)).subtype_mk _
  · intro m n θ γ t e he
    have key := DFunLike.congr_fun (L.naturality θ e.1
      (ContinuousMap.const I ((B.map γ.op).hom x)) e.2
      ((congrArg (fun φ ↦ φ.hom e.1) (p.naturality θ.op)).trans
        (congrArg (B.map θ.op).hom e.2))) t
    refine Eq.trans ?_ key
    refine congrArg (fun r ↦ (L.lift m).lift r t) (Subtype.ext (Prod.ext rfl
      (ContinuousMap.ext fun _ ↦ ?_)))
    change (B.map (γ.op ≫ θ.op)).hom x = (B.map θ.op).hom ((B.map γ.op).hom x)
    rw [B.map_comp]
    rfl

/-- May's remark (ii) after Definition 12.5: a path `t ↦ h t` of paths from `x` to `y` gives the
simplicial homotopy `H_γ(t, e) = λ_i(e, γ(h t))(1)` from `p⁻¹(x_*)` to `p⁻¹(y_*)`.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem exists_levelwiseFiberHomotopy_transport {E B : SimplicialObject TopCat.{u}}
    {p : E ⟶ B} (L : SimplicialObject.SimplicialLiftingFunction p) {q : ℕ} {x y : B _⦋q⦌}
    {f g : Path x y} (h : f.Homotopy g) :
    ∃ H : SimplicialObject.LevelwiseFiberHomotopy p x y,
      ∀ {i : ℕ} (γ : ⦋i⦌ ⟶ ⦋q⦌) (e : (p.app (op ⦋i⦌)).hom ⁻¹' {(B.map γ.op).hom x}) (t : I),
        H.app γ (t, e) =
          (L.lift i).transport ((h.eval t).map (B.map γ.op).hom.continuous) e := by
  let w {i : ℕ} (γ : ⦋i⦌ ⟶ ⦋q⦌) (t : I) : C(I, B _⦋i⦌) := (B.map γ.op).hom.comp (h.curry t)
  have hw {i : ℕ} (γ : ⦋i⦌ ⟶ ⦋q⦌) (e : (p.app (op ⦋i⦌)).hom ⁻¹' {(B.map γ.op).hom x}) (t : I) :
      (p.app (op ⦋i⦌)).hom e.1 = w γ t 0 :=
    (show _ = (B.map γ.op).hom x from e.2).trans (congrArg (B.map γ.op).hom (h.source t).symm)
  refine ⟨⟨fun {i} γ ↦ ⟨fun r ↦ (L.lift i).transport
    ((h.eval r.1).map (B.map γ.op).hom.continuous) r.2, ?_⟩, ?_⟩, fun _ _ _ ↦ rfl⟩
  · refine ((continuous_eval_const 1).comp ((L.lift i).lift.continuous.comp (Continuous.subtype_mk
      (f := fun r : I × ((p.app (op ⦋i⦌)).hom ⁻¹' {(B.map γ.op).hom x}) ↦ (r.2.1, w γ r.1))
      (Continuous.prodMk ?_ ?_) fun r ↦ hw γ r.2 r.1))).subtype_mk _
    · exact continuous_subtype_val.comp continuous_snd
    · exact (ContinuousMap.continuous_postcomp _).comp (h.curry.continuous.comp continuous_fst)
  · intro m n θ γ t e he
    have key := DFunLike.congr_fun (L.naturality θ e.1 (w γ t) (hw γ e t)
      ((congrArg (fun φ ↦ φ.hom e.1) (p.naturality θ.op)).trans
        (congrArg (B.map θ.op).hom (hw γ e t)))) 1
    refine Eq.trans ?_ key
    refine congrArg (fun r ↦ (L.lift m).lift r 1) (Subtype.ext (Prod.ext rfl ?_))
    refine ContinuousMap.ext fun s ↦ ?_
    change (B.map (γ.op ≫ θ.op)).hom _ = (B.map θ.op).hom ((B.map γ.op).hom _)
    rw [B.map_comp]
    rfl

/-- The lifting function `λ(e, f)(t) = e` of a map to a discrete space, whose paths are constant. -/
def constLift {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [DiscreteTopology B]
    (p : C(E, B)) : ContinuousMap.LiftingFunction p where
  lift := ⟨fun ef ↦ ContinuousMap.const I ef.1.1,
    ContinuousMap.continuous_const'.comp (continuous_fst.comp continuous_subtype_val)⟩
  lift_zero _ := rfl
  comp_lift ef := ContinuousMap.ext fun _ ↦
    ef.2.trans (PreconnectedSpace.constant inferInstance ef.1.2.continuous)

/-- Instance: every map to a simplicial set (a simplicial space with discrete levels) is a
simplicial Hurewicz fibration.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem isSimplicialHurewiczFibration_of_discrete {E B : SimplicialObject TopCat.{u}} (p : E ⟶ B)
    [∀ n : ℕ, DiscreteTopology (B _⦋n⦌)] : SimplicialObject.IsSimplicialHurewiczFibration p :=
  (isSimplicialHurewiczFibration_iff _).2 ⟨⟨fun _ ↦ constLift _, fun _ _ _ _ _ ↦ rfl⟩⟩

/-- The projection `const (B × F) ⟶ const B` of constant simplicial spaces. -/
def constFst (B F : TopCat.{u}) :
    (SimplicialObject.const TopCat.{u}).obj (TopCat.of (B × F)) ⟶
      (SimplicialObject.const TopCat.{u}).obj B :=
  (SimplicialObject.const TopCat.{u}).map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)

/-- Instance with nonempty fibres: the projection `const (B × F) ⟶ const B` is a simplicial
Hurewicz fibration, with `fstLift` in every degree. Catches a definition whose naturality or
endpoint conditions on `λ_*` and `H` accept no map with nonempty fibres.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem isSimplicialHurewiczFibration_constFst (B F : TopCat.{u}) :
    SimplicialObject.IsSimplicialHurewiczFibration (constFst B F) :=
  (isSimplicialHurewiczFibration_constMap_iff _).2 ⟨fstLift⟩

/-- The levelwise free path space `P_*X`, `(P_*X)_q = C(I, X_q)`. -/
noncomputable def pathSpace (X : SimplicialObject TopCat.{u}) : SimplicialObject TopCat.{u} where
  obj n := TopCat.of C(I, X.obj n)
  map θ := TopCat.ofHom ⟨fun g ↦ (X.map θ).hom.comp g, ContinuousMap.continuous_postcomp _⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- The endpoint evaluation `p_* : P_*X → X`, `p_q(e) = e(1)`. -/
noncomputable def pathEval (X : SimplicialObject TopCat.{u}) : pathSpace X ⟶ X where
  app _ := TopCat.ofHom ⟨fun e ↦ e 1, continuous_eval_const 1⟩
  naturality _ _ _ := rfl

section Bigraded

section Faces

variable {C : Type*} [Category C] [Preadditive C] (Y : SimplicialObject C)

/-- If all faces `X₁ → X₀` equal `f`, the differential `d₁ = f - f` vanishes. -/
lemma afm_d_one_zero (f : Y _⦋1⦌ ⟶ Y _⦋0⦌) (h : ∀ i, Y.δ i = f) :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d 1 0 = 0 := by
  change (AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d (0 + 1) 0 = 0
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_two, h]

/-- If all faces `X₂ → X₁` equal `f`, the differential `d₂ = f - f + f` is `f`. -/
lemma afm_d_two_one (f : Y _⦋2⦌ ⟶ Y _⦋1⦌) (h : ∀ i, Y.δ i = f) :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d 2 1 = f := by
  change (AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d (1 + 1) 1 = f
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_three, h]

/-- If all faces `X₃ → X₂` equal `f`, the differential `d₃ = f - f + f - f` vanishes. -/
lemma afm_d_three_two (f : Y _⦋3⦌ ⟶ Y _⦋2⦌) (h : ∀ i, Y.δ i = f) :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d 3 2 = 0 := by
  change (AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d (2 + 1) 2 = 0
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_four, h]

end Faces

variable (k : ℤ → TopCat.{u} ⥤ AddCommGrpCat.{v}) (q : ℤ) (T : TopCat.{u})

/-- The simplicial abelian group `k_q(X_•)` of the constant simplicial space at `T`. -/
abbrev constK : SimplicialObject AddCommGrpCat.{v} :=
  ((SimplicialObject.whiskering _ _).obj (k q)).obj ((SimplicialObject.const _).obj T)

/-- The chain complex `k_q(X_•)` of the constant simplicial space at `T`. -/
noncomputable abbrev constComplex : ChainComplex AddCommGrpCat.{v} ℕ :=
  AlgebraicTopology.AlternatingFaceMapComplex.obj (constK k q T)

/-- Every face map of `k_q(X_•)` for the constant simplicial space at `T` is the identity of
`k_q(T)`. -/
lemma constK_δ {n : ℕ} (i : Fin (n + 2)) : (constK k q T).δ i = 𝟙 ((k q).obj T) := by
  simp [SimplicialObject.δ]
  rfl

/-- For the constant simplicial space at `T`, the differential `d₂ = 1 - 1 + 1` of `k_q(X_•)` is
the identity of `k_q(T)`. -/
lemma constComplex_d_two_one : (constComplex k q T).d 2 1 = 𝟙 ((k q).obj T) :=
  afm_d_two_one _ _ (constK_δ k q T)

/-- For the constant simplicial space at `T`, the differential `d₃ = 1 - 1 + 1 - 1` of `k_q(X_•)`
vanishes. -/
lemma constComplex_d_three_two : (constComplex k q T).d 3 2 = 0 :=
  afm_d_three_two _ _ (constK_δ k q T)

/-- For the constant simplicial space at `T`, `H₁ k_q = 0` (`d₂ = 𝟙`, `d₁ = 0`). Catches
`H_p k_q := k_q(X_p)` (no homology taken), a zero differential, and a shift of degree by one.
Catalogue: ht-con-bigraded-homology-h-p-k-q-x-of-a-proper-simplicial-space-wit. -/
theorem isZero_bigradedHomology_const_one :
    IsZero ((SimplicialObject.bigradedHomology k 1 q).obj ((SimplicialObject.const _).obj T)) := by
  change IsZero ((constComplex k q T).homology 1)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
  have hg : ((constComplex k q T).sc' 2 1 0).g = 0 := afm_d_one_zero _ _ (constK_δ k q T)
  rw [ShortComplex.exact_iff_epi _ hg]
  change Epi ((constComplex k q T).d 2 1)
  rw [constComplex_d_two_one]
  exact ⟨fun g h w ↦ (Category.id_comp g).symm.trans (w.trans (Category.id_comp h))⟩

/-- For the constant simplicial space at `T`, `H₂ k_q = 0` (`d₃ = 0`, `d₂ = 𝟙`). Catches
`H_p k_q := k_q(X_p)` (no homology taken) and a zero differential.
Catalogue: ht-con-bigraded-homology-h-p-k-q-x-of-a-proper-simplicial-space-wit. -/
theorem isZero_bigradedHomology_const_two :
    IsZero ((SimplicialObject.bigradedHomology k 2 q).obj ((SimplicialObject.const _).obj T)) := by
  change IsZero ((constComplex k q T).homology 2)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 3 2 1 (by simp) (by simp)]
  rw [ShortComplex.exact_iff_mono _ (constComplex_d_three_two k q T)]
  change Mono ((constComplex k q T).d 2 1)
  rw [constComplex_d_two_one]
  exact ⟨fun g h w ↦ (Category.comp_id g).symm.trans (w.trans (Category.comp_id h))⟩

/-- For the constant simplicial space at `T`, `H₀ k_q ≅ k_q(T)` (`d₁ = 0`). Catches the zero
functor and any definition killing degree `0`, which the vanishing checks above do not exclude.
Catalogue: ht-con-bigraded-homology-h-p-k-q-x-of-a-proper-simplicial-space-wit. -/
theorem nonempty_bigradedHomology_const_zero_iso :
    Nonempty ((SimplicialObject.bigradedHomology k 0 q).obj ((SimplicialObject.const _).obj T) ≅
      (k q).obj T) := by
  change Nonempty ((constComplex k q T).homology 0 ≅ (constComplex k q T).X 0)
  exact ⟨((constComplex k q T).isoHomologyπ 1 0 (by simp)
    (afm_d_one_zero _ _ (constK_δ k q T))).symm ≪≫
      (constComplex k q T).iCyclesIso 0 0 (by simp) ((constComplex k q T).shape _ _ (by simp))⟩

end Bigraded

end SimplicialSpaceSanity

namespace SimplicialSpaceSanity

open Canon.Models.PathLifting

/-- Degenerate term: the simplicial lifting function of the map from the empty simplicial space to
`n ↦ I^{n+1}`; every lifting function in it is the empty map. -/
def simplicialLiftingFunction_fromEmpty :
    SimplicialObject.SimplicialLiftingFunction (fromEmpty cechI) :=
  ⟨fun _ ↦ ⟨⟨fun ef ↦ Empty.elim ef.1.1, continuous_of_empty _ fun ef ↦ ef.1.1⟩,
    fun ef ↦ Empty.elim ef.1.1, fun ef ↦ Empty.elim ef.1.1⟩, fun _ e ↦ Empty.elim e⟩

/-- The levelwise lifting function `pathLift` of the free path space fibration
`p : P_*X → X`, `p e = e 1`, for every simplicial space `X` (natural because `pathLift`
commutes with postcomposition). -/
noncomputable def pathSimplicialLiftingFunctionOf (X : SimplicialObject TopCat.{0}) :
    SimplicialObject.SimplicialLiftingFunction (pathEval X) where
  lift _ := pathLift _
  naturality _ e f h h' := pathLift_comp _ e f h h'

/-- In every degree, `λ(e, f)(1)` of `pathSimplicialLiftingFunctionOf X` is the standard product
`e.trans f` of paths, as for the lifting function that proves Lemma 12.6 of the source. -/
theorem pathSimplicialLiftingFunctionOf_lift_one (X : SimplicialObject TopCat.{0}) (i : ℕ)
    (e f : C(I, X _⦋i⦌)) (h : e 1 = f 0) (s : I) :
    (show C(I, X _⦋i⦌) from ((pathSimplicialLiftingFunctionOf X).lift i).lift ⟨(e, f), h⟩ 1) s =
      ((⟨e, rfl, rfl⟩ : Path (e 0) (e 1)).trans (⟨f, h.symm, rfl⟩ : Path (e 1) (f 1))) s :=
  pathLift_one e f h s

/-- Instance (Lemma 12.6 of the source, for free paths): the path space fibration `p_* : P_*X → X`,
`p e = e 1`, of every simplicial space is a simplicial Hurewicz fibration.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem isSimplicialHurewiczFibration_pathEval (X : SimplicialObject TopCat.{0}) :
    SimplicialObject.IsSimplicialHurewiczFibration (pathEval X) :=
  (isSimplicialHurewiczFibration_iff _).2 ⟨pathSimplicialLiftingFunctionOf X⟩

/-- `0 ≠ 1` in `[0, 1]`. -/
theorem unitInterval_zero_ne_one : (0 : I) ≠ 1 := fun h ↦ by
  have h' := congrArg Subtype.val h
  norm_num at h'

/-- Why the fibres `p⁻¹(x_*)` of Definition 12.5 are read as fibre products with `Δ[q]`: for the
`2`-simplices `x = (0, 1, 0)` and `z = (0, 1, 1)` of `n ↦ I^{n+1}`, which a path joins, no map from
the simplicial subspace generated by `x` to the one generated by `z` takes `γx` to `γz` for every
operator `γ`, as the vertices `0` and `2` of `x` agree and those of `z` do not.
Catalogue: ht-def-simplicial-hurewicz-fibration. -/
theorem not_exists_map_generatedSubset (x z : cechI _⦋2⦌) (hx : x = (![0, 1, 0] : Fin 3 → I))
    (hz : z = (![0, 1, 1] : Fin 3 → I)) :
    Joined x z ∧ ¬ ∃ h : ∀ i, SimplicialObject.generatedSubset x i →
      SimplicialObject.generatedSubset z i, ∀ (i : ℕ) (γ : ⦋i⦌ ⟶ ⦋2⦌),
        (h i ⟨(cechI.map γ.op).hom x, γ, rfl⟩).1 = (cechI.map γ.op).hom z := by
  subst hx hz
  refine ⟨⟨⟨⟨fun t ↦ (![0, 1, t] : Fin 3 → I), continuous_pi fun k ↦ ?_⟩, rfl, rfl⟩⟩, ?_⟩
  · fin_cases k
    exacts [continuous_const, continuous_const, continuous_id]
  · rintro ⟨h, hh⟩
    have h₀ := hh 0 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    have h₂ := hh 0 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
    exact unitInterval_zero_ne_one (congrFun (h₀.symm.trans h₂) 0)

/-- The faces `δ₀, δ₁ : I^2 → I^1` of `n ↦ I^{n+1}` differ: they forget different coordinates. -/
theorem cechI_δ_zero_ne_δ_one : cechI.δ (0 : Fin 2) ≠ cechI.δ 1 := fun h ↦ by
  have h' := congrArg (fun φ : cechI _⦋1⦌ ⟶ cechI _⦋0⦌ ↦ φ.hom (![0, 1] : Fin 2 → I) 0) h
  exact unitInterval_zero_ne_one h'.symm

/-- A second lifting function of the end point map `p e = e 1` of `C(I, Y)`: `λ(e, f)(t)` of
`pathLift` run at the speed `s ↦ min (1, s (1 + t))`. -/
noncomputable def pathLiftStretch (Y : Type*) [TopologicalSpace Y] :
    ContinuousMap.LiftingFunction (⟨fun e ↦ e 1, continuous_eval_const 1⟩ : C(C(I, Y), Y)) where
  lift := ((liftMap Y).comp ⟨fun x ↦ (x.1, Set.projIcc 0 1 zero_le_one ((x.2 : ℝ) * (1 + x.1.2))),
    continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp (by fun_prop))⟩).curry.curry
  lift_zero ef := by
    ext s
    have h : Set.projIcc (0 : ℝ) 1 zero_le_one ((s : ℝ) * (1 + ((0 : I) : ℝ))) = s := by
      rw [Set.Icc.coe_zero, add_zero, mul_one, Set.projIcc_val]
    change (pathLift Y).lift ef 0 (Set.projIcc 0 1 zero_le_one ((s : ℝ) * (1 + ((0 : I) : ℝ)))) = _
    rw [h, (pathLift Y).lift_zero ef]
  comp_lift ef := by
    ext t
    have h : Set.projIcc (0 : ℝ) 1 zero_le_one (((1 : I) : ℝ) * (1 + t)) = 1 := by
      rw [Set.Icc.coe_one, one_mul]
      exact Set.projIcc_of_right_le _ (by linarith [t.2.1])
    change (pathLift Y).lift ef t (Set.projIcc 0 1 zero_le_one (((1 : I) : ℝ) * (1 + t))) = _
    rw [h]
    exact DFunLike.congr_fun ((pathLift Y).comp_lift ef) t

/-- A levelwise family of lifting functions of the free path space fibration of `n ↦ I^{n+1}`:
`pathLift` in degree `0`, `pathLiftStretch` above. -/
noncomputable def pathLiftFamily :
    ∀ i : ℕ, ContinuousMap.LiftingFunction ((pathEval cechI).app (op ⦋i⦌)).hom := fun i ↦
  match i with
  | 0 => pathLift _
  | _ + 1 => pathLiftStretch _

/-- The family `pathLiftFamily` is not natural: along the vertex `0 : ⦋0⦌ ⟶ ⦋1⦌`, at the
constant path at `(0, 0)` and the path `t ↦ (t, t)`, the two sides differ at time `1`,
parameter `1/2`. So the naturality clause of a simplicial lifting function is not implied by its
lifting functions level by level. -/
theorem pathLiftFamily_not_natural :
    ¬ ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (e : (pathSpace cechI) _⦋n⦌) (f : C(I, cechI _⦋n⦌))
      (h : ((pathEval cechI).app (op ⦋n⦌)).hom e = f 0)
      (h' : ((pathEval cechI).app (op ⦋m⦌)).hom (((pathSpace cechI).map θ.op).hom e) =
        (cechI.map θ.op).hom (f 0)),
      (pathLiftFamily m).lift ⟨(((pathSpace cechI).map θ.op).hom e,
        (cechI.map θ.op).hom.comp f), h'⟩ =
        ((pathSpace cechI).map θ.op).hom.comp ((pathLiftFamily n).lift ⟨(e, f), h⟩) := by
  intro hn
  let f₁ : C(I, cechI _⦋1⦌) := (⟨fun t (_ : Fin 2) ↦ t, by fun_prop⟩ : C(I, Fin 2 → I))
  have h := hn (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (ContinuousMap.const I (fun _ ↦ 0)) f₁ rfl rfl
  have h' := congrArg (fun w : C(I, C(I, Fin 1 → I)) ↦
    ((w 1 ⟨1 / 2, by norm_num, by norm_num⟩ 0 : I) : ℝ)) h
  have hp : Set.projIcc (0 : ℝ) 1 zero_le_one ((1 / 2 : ℝ) * (1 + ((1 : I) : ℝ))) = 1 := by
    rw [Set.Icc.coe_one]
    exact Set.projIcc_of_right_le _ (by norm_num)
  change (concatFun (Y := Fin 1 → I) _ _ 1 ⟨1 / 2, by norm_num, by norm_num⟩ 0 : ℝ) =
    (concatFun (Y := Fin 2 → I) _ f₁ 1
      (Set.projIcc 0 1 zero_le_one ((1 / 2 : ℝ) * (1 + ((1 : I) : ℝ)))) 0 : ℝ) at h'
  rw [hp] at h'
  have h₁ : (1 / 2 : ℝ) * (1 + ((1 : I) : ℝ)) ≤ 1 := by norm_num
  have h₂ : ¬ (((1 : I) : ℝ) * (1 + ((1 : I) : ℝ)) ≤ 1) := by norm_num
  have h₃ : Set.projIcc (0 : ℝ) 1 zero_le_one (((1 : I) : ℝ) * (1 + ((1 : I) : ℝ)) - 1) = 1 :=
    Subtype.ext (by norm_num [Set.projIcc])
  simp only [concatFun, h₁, h₂, if_true, if_false, h₃] at h'
  change ((0 : I) : ℝ) = ((1 : I) : ℝ) at h'
  norm_num at h'

end SimplicialSpaceSanity
