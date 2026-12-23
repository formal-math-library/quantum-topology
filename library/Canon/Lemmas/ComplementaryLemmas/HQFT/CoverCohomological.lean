/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.PrimitiveTheory
import Canon.Lemmas.HQFT.Cover.Theory

/-!
# The theory of lifts is the cohomological theory of the zero cocycle

The cohomological theory of a finite covering and the zero cocycle has, for every lift of the
characteristic map of an X-manifold, a free summand of rank one.  So its modules are the free
modules on the lifts, and the isomorphism respects the X-homeomorphisms and the cobordisms.

## Main definitions and results

* `ComplementaryLemmas.coverIso`: the isomorphism, with `ComplementaryLemmas.coverIso_single`.
* `ComplementaryLemmas.coverIso_act`, `ComplementaryLemmas.coverIso_τ`: it respects the two theories.
* `ComplementaryLemmas.coverIso_symm_lof`: it identifies the basis of lifts with the generators.
-/

open CategoryTheory TopCat HQFT HQFT.Model
open scoped Manifold DirectSum

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ} {X : Type} [TopologicalSpace X] {x : X} (K : Type) [CommRing K]
  (Φ : FundamentalClasses.{0} n) {E : Type} [TopologicalSpace E] (T : FiniteCovering X x E)

/-- The two descriptions of the lifts of a map. -/
def liftsEquiv {Z : Type} [TopologicalSpace Z] (g : C(Z, X)) : Lifts T.p g ≃ T.Lifts g where
  toFun G := ⟨G.1, ContinuousMap.ext G.2⟩
  invFun G := ⟨G.1, DFunLike.congr_fun G.2⟩

/-- For the zero cocycle the module of an X-manifold is the ground ring. -/
def primitiveIso (M : XManifold.{0} X x n) : K ≃ₗ[K] primitiveSpace K Φ 0 M :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _
    (primitiveGen K Φ 0 (M := M) ⟨_, (Φ.nonempty M.toPointedClosedManifold).some_mem⟩))
    (primitiveGen_zero_bijective K Φ M _)

/-- The value of the isomorphism, for any choice of the fundamental cycle. -/
theorem primitiveIso_apply {M : XManifold.{0} X x n} (a : Φ.cycles M.toPointedClosedManifold)
    (r : K) : primitiveIso K Φ M r = r • primitiveGen K Φ 0 a :=
  congrArg (r • ·) (primitiveGen_eq_of_trivial K Φ M _ a)

/-- An X-homeomorphism sends multiples of the generator to multiples of the generator. -/
theorem act_smul_primitiveGen {M N : XManifold.{0} X x n} (f : M.XHomeomorph N)
    {a : Φ.cycles M.toPointedClosedManifold} {b : Φ.cycles N.toPointedClosedManifold} (r : K) :
    (primitiveCohomological K Φ 0).act f (r • primitiveGen K Φ 0 a) = r • primitiveGen K Φ 0 b := by
  have hb := (Φ.image_cycles _ _ f.toDiffeomorph f.isPreserving).subset
    (Set.mem_image_of_mem _ a.2)
  refine (map_smul _ r _).trans (congrArg (r • ·) ?_)
  exact (primitive_act_primitiveGen K Φ 0 f a hb).trans (primitiveGen_eq_of_trivial K Φ N _ _)

/-- A cobordism sends multiples of the generator to multiples of the generator. -/
theorem τ_smul_primitiveGen (W : XCobordism.{0} X x n) (b₀ : Φ.cycles W.base₀)
    (b₁ : Φ.cycles W.base₁) (r : K) :
    (primitiveCohomological K Φ 0).τ W (r • primitiveGen K Φ 0 (M := W.xBase₀) b₀) =
      r • primitiveGen K Φ 0 (M := W.xBase₁) b₁ := by
  obtain ⟨B, hB, hbd⟩ := Φ.exists_chains W.toCobordism b₀.1 b₀.2 b₁.1 b₁.2
  exact (map_smul _ r _).trans (congrArg (r • ·) (primitive_τ_of_trivial K Φ W b₀ b₁ B hB hbd))

open scoped Classical in
/-- A free module is a direct sum of lines. -/
def finsuppIso {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    (E : ∀ i, K ≃ₗ[K] A i) : (ι →₀ K) ≃ₗ[K] ⨁ i, A i :=
  finsuppLEquivDirectSum K K ι ≪≫ₗ DFinsupp.mapRange.linearEquiv E

open scoped Classical in
/-- A basis vector goes to the generator of a line. -/
theorem finsuppIso_single {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, Module K (A i)] (E : ∀ i, K ≃ₗ[K] A i) (i : ι) (r : K) :
    finsuppIso K E (Finsupp.single i r) = DirectSum.lof K ι A i (E i r) := by
  rw [finsuppIso, LinearEquiv.trans_apply, finsuppLEquivDirectSum_single]
  exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)

/-- The free module on the lifts is the module of the cohomological theory of the zero cocycle. -/
def coverIso (M : XManifold.{0} X x n) :
    CoverSpace T.p K M ≃ₗ[K] ⨁ g : T.Lifts M.charMap, primitiveSpace K Φ 0 (T.liftManifold M g) :=
  Finsupp.domLCongr (liftsEquiv T M.charMap) ≪≫ₗ
    finsuppIso K fun g => primitiveIso K Φ (T.liftManifold M g)

variable {K Φ T}

/-- The component of the isomorphism at a lift. -/
theorem component_coverIso {M : XManifold.{0} X x n} (a : Φ.cycles M.toPointedClosedManifold)
    (v : CoverSpace T.p K M) (g : T.Lifts M.charMap) :
    DirectSum.component K _ (fun g => primitiveSpace K Φ 0 (T.liftManifold M g)) g
        (coverIso K Φ T M v) =
      v ((liftsEquiv T M.charMap).symm g) • primitiveGen K Φ 0 (M := T.liftManifold M g) a :=
  primitiveIso_apply K Φ (M := T.liftManifold M g) a _

open scoped Classical in
/-- The isomorphism sends the basis vector of a lift to the generator of the summand of the lift. -/
theorem coverIso_single {M : XManifold.{0} X x n} (a : Φ.cycles M.toPointedClosedManifold)
    (G : Lifts T.p M.charMap) (r : K) :
    coverIso K Φ T M (Finsupp.single G r) =
      DirectSum.lof K _ (fun g => primitiveSpace K Φ 0 (T.liftManifold M g))
        (liftsEquiv T M.charMap G) (r • primitiveGen K Φ 0
          (M := T.liftManifold M (liftsEquiv T M.charMap G)) a) := by
  rw [coverIso, LinearEquiv.trans_apply, Finsupp.domLCongr_single, finsuppIso_single]
  exact congrArg _ (primitiveIso_apply K Φ
    (M := T.liftManifold M (liftsEquiv T M.charMap G)) a r)

/-- The isomorphism respects the X-homeomorphisms. -/
theorem coverIso_act {M N : XManifold.{0} X x n} (f : M.XHomeomorph N) (v : CoverSpace T.p K M) :
    coverIso K Φ T N (coverAct T.p K f v) =
      (T.transfer K (primitiveCohomological K Φ 0)).act f (coverIso K Φ T M v) := by
  refine DirectSum.ext_component K fun g => ?_
  obtain ⟨a, ha⟩ := Φ.nonempty M.toPointedClosedManifold
  obtain ⟨b, hb⟩ := Φ.nonempty N.toPointedClosedManifold
  refine (component_coverIso ⟨b, hb⟩ _ g).trans ?_
  refine Eq.trans ?_ (congrArg ((primitiveCohomological K Φ 0).act
    (M := T.liftManifold M ((T.liftsEquiv f).symm g)) (N := T.liftManifold N g)
      { f with charMap_comp := fun _ => rfl }) (component_coverIso ⟨a, ha⟩ v _).symm)
  refine Eq.trans ?_ (act_smul_primitiveGen K Φ (M := T.liftManifold M ((T.liftsEquiv f).symm g))
    (N := T.liftManifold N g) { f with charMap_comp := fun _ => rfl } (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    _).symm
  rfl

/-- The map of a cobordism, as a sum over all lifts on the cobordism. -/
theorem coverTau_eq_sum {p : C(E, X)} (W : XCobordism.{0} X x n) [Fintype (Lifts p W.charMap)]
    (v : CoverSpace p K W.xBase₀) :
    coverTau p K W v = ∑ G : Lifts p W.charMap, Finsupp.single G.res₁ (v G.res₀) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [map_add, hv, hw, Finset.sum_add_distrib]
  | single a r =>
    rw [coverTau_single, coverTauVec, finsum_eq_sum_of_fintype, Finset.smul_sum]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter fun G : Lifts p W.charMap => G.res₀ = a)
      (fun G => by simp) fun G => Finsupp.single G.res₁ r, Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases h : G.res₀ = a
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), Finsupp.single_zero]

/-- The isomorphism respects the cobordisms. -/
theorem coverIso_τ (W : XCobordism.{0} X x n) (v : CoverSpace T.p K W.xBase₀) :
    coverIso K Φ T W.xBase₁ (coverTau T.p K W v) =
      (T.transfer K (primitiveCohomological K Φ 0)).τ W (coverIso K Φ T W.xBase₀ v) := by
  classical
  have := finite_lifts_cobordism T.isCoveringMap (fun y => (T.finite_fiber y).to_subtype) W
  have : Finite (T.Lifts W.charMap) := .of_equiv _ (liftsEquiv T W.charMap)
  have := Fintype.ofFinite (Lifts T.p W.charMap)
  have := Fintype.ofFinite (T.Lifts W.charMap)
  obtain ⟨b₀, h₀⟩ := Φ.nonempty W.base₀
  obtain ⟨b₁, h₁⟩ := Φ.nonempty W.base₁
  rw [coverTau_eq_sum, map_sum, ← (liftsEquiv T W.charMap).symm.sum_comp]
  dsimp only [FiniteCovering.transfer]
  rw [finsum_eq_sum_of_fintype]
  erw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun G _ => ?_
  refine (coverIso_single ⟨b₁, h₁⟩ _ _).trans (Eq.symm ?_)
  refine (congrArg (fun w => DirectSum.lof K _ (fun g => primitiveSpace K Φ 0
    (T.liftManifold W.xBase₁ g)) (T.restrict₁ G) ((primitiveCohomological K Φ 0).τ
      (T.liftCobordism W G) w)) (component_coverIso ⟨b₀, h₀⟩ v (T.restrict₀ G))).trans ?_
  exact congrArg (DirectSum.lof K _ (fun g => primitiveSpace K Φ 0
    (T.liftManifold W.xBase₁ g)) (T.restrict₁ G))
      (τ_smul_primitiveGen K Φ (T.liftCobordism W G) ⟨b₀, h₀⟩ ⟨b₁, h₁⟩ _)

/-- The isomorphism respects the cobordisms, also after a rescaling by `1`. -/
theorem coverIso_rescale_τ (ρ : XCobordism.{0} X x n → ℤ) (W : XCobordism.{0} X x n)
    (v : CoverSpace T.p K W.xBase₀) :
    coverIso K Φ T W.xBase₁ (coverTau T.p K W v) =
      (Data.rescale 1 ρ (T.transfer K (primitiveCohomological K Φ 0))).τ W
        (coverIso K Φ T W.xBase₀ v) := by
  refine (coverIso_τ W v).trans ?_
  show _ = ((1 ^ ρ W : Kˣ) : K) • (T.transfer K (primitiveCohomological K Φ 0)).τ W _
  rw [one_zpow, Units.val_one, one_smul]

open scoped Classical in
/-- The generator of the summand of a lift comes from the basis vector of the lift. -/
theorem coverIso_symm_lof {M : XManifold.{0} X x n} (g : T.Lifts M.charMap)
    (a : Φ.cycles M.toPointedClosedManifold) :
    (coverIso K Φ T M).symm (DirectSum.lof K _
        (fun g => primitiveSpace K Φ 0 (T.liftManifold M g)) g
          (primitiveGen K Φ 0 (M := T.liftManifold M g) a)) =
      Finsupp.single ((liftsEquiv T M.charMap).symm g) 1 := by
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (coverIso_single a _ 1).symm)
  exact congrArg (DirectSum.lof K _ _ g) (one_smul K _).symm

end ComplementaryLemmas

end
