/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle
import Canon.KTheory.ThomClass.Sanity
import Canon.KTheory.TwistedPairing.TwistedMaps.Sanity
import Canon.Lemmas.KTheory.CompactThom.TwistedThom
import Canon.Lemmas.KTheory.CompactThom.UnitaryStates
import Canon.Lemmas.KTheory.PushForward.LineBundle
import Canon.Lemmas.KTheory.PushForward.Summand
import Canon.Lemmas.Topology.VectorBundleOfTrivialization
import Canon.Topology.VectorBundle.GVectorBundle
import Mathlib.FieldTheory.KrullTopology

/-!
# Tests for `K`-oriented vector bundles

* The vector bundles of constant rank are those of Mathlib with a continuous action that is linear
  on the fibres.  The rank is locally constant, but it may vary.  A complex `G`-vector bundle has
  an underlying real one.  The bundles over a compact space with an action of a finite group are
  direct summands of products.
* A Thom class is not zero, and its bundle has even rank.  The plane on which the Galois group of
  `ℂ` acts by complex conjugation has no spinors, so no Thom class over a point.
* Examples: two planes exchanged by complex conjugation, the tautological line bundle of complex
  projective space with the action of the unitary group, and product bundles.
* On a fibre the Thom homomorphism is that of the spinors of the fibre.  For product bundles it is
  an isomorphism.
-/

noncomputable section

open Bundle Matrix Module Topology
open scoped ComplexConjugate

namespace KTheory.KOrientedBundleTests

open CompactOperatorBundle EquivariantVectorBundle KOrientedBundle

/-! ### Vector bundles -/

section bundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- A trivialisation identifies the fibres near a point with `ℝⁿ`. -/
theorem bijective_trivialization (E : EquivariantVectorBundle G X) {F : Type*} [TopologicalSpace F]
    (e : Trivialization F (π ℝ E.Fibre)) {x : X} (hx : x ∈ e.baseSet) :
    Function.Bijective fun v : E.Fibre x => (e ⟨x, v⟩).2 := by
  refine ⟨fun v w h => TotalSpace.mk_injective (F := ℝ) x
    (e.injOn (e.mem_source.2 hx) (e.mem_source.2 hx)
      (Prod.ext ((e.coe_fst' hx).trans (e.coe_fst' (x := ⟨x, w⟩) hx).symm) h)), fun w => ?_⟩
  have h := e.proj_symm_apply' (x := w) hx
  exact ⟨E.vector _ h, (congrArg (fun z => (e z).2) (E.mk_vector _ h)).trans
    (congrArg Prod.snd (e.apply_symm_apply' hx))⟩

/-- The rank is the number `n`. -/
theorem finrank_eq (E : EquivariantVectorBundle G X) {n : ℕ}
    (e : Trivialization (Fin n → ℝ) (π ℝ E.Fibre)) {x : X} (hx : x ∈ e.baseSet)
    (he : IsLinearMap ℝ fun v : E.Fibre x => (e ⟨x, v⟩).2) : finrank ℝ (E.Fibre x) = n :=
  (LinearEquiv.ofBijective (he.mk' _) (bijective_trivialization E e hx)).finrank_eq.trans
    (finrank_fin_fun ℝ)

/-- The rank is locally constant. -/
theorem isLocallyConstant_finrank (E : EquivariantVectorBundle G X) :
    IsLocallyConstant fun x => finrank ℝ (E.Fibre x) :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => by
    obtain ⟨n, e, hx, he⟩ := E.exists_trivialization x
    exact ⟨_, e.open_baseSet, hx, fun y hy =>
      (finrank_eq E e hy (he y hy)).trans (finrank_eq E e hx (he x hx)).symm⟩

/-- **The standard notion.**  Fibres of dimension `n` form a vector bundle of rank `n` in the sense
of Mathlib, with the same total space. -/
theorem exists_vectorBundle (E : EquivariantVectorBundle G X) {n : ℕ}
    (hn : ∀ x, finrank ℝ (E.Fibre x) = n) :
    ∃ (_ : TopologicalSpace (TotalSpace (Fin n → ℝ) E.Fibre)) (_ : FiberBundle (Fin n → ℝ) E.Fibre),
      VectorBundle ℝ (Fin n → ℝ) E.Fibre ∧
        IsHomeomorph fun t : TotalSpace (Fin n → ℝ) E.Fibre => (⟨t.1, t.2⟩ : E.Total) := by
  let f : TotalSpace (Fin n → ℝ) E.Fibre ≃ E.Total :=
    ⟨fun t => ⟨t.1, t.2⟩, fun t => ⟨t.1, t.2⟩, fun _ => rfl, fun _ => rfl⟩
  let t : TopologicalSpace (TotalSpace (Fin n → ℝ) E.Fibre) := .induced f inferInstance
  let h := f.toHomeomorphOfIsInducing ⟨rfl⟩
  have hi (x : X) : IsInducing (TotalSpace.mk (F := Fin n → ℝ) (E := E.Fibre) x) :=
    (IsInducing.of_comp_iff h.isInducing).1 ⟨rfl⟩
  obtain ⟨fb, hfb⟩ := exists_vectorBundle_of_trivialization (𝕜 := ℝ) hi fun x => by
    obtain ⟨m, e, hx, he⟩ := E.exists_trivialization x
    obtain rfl : m = n := (finrank_eq E e hx (he x hx)).symm.trans (hn x)
    exact ⟨e.compHomeomorph h, hx, ⟨he⟩⟩
  exact ⟨t, fb, hfb, h.isHomeomorph⟩

/-- The bundle of a family of vector spaces whose total space carries the name of a model fibre. -/
def ofTotalSpace (F : Type*) {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [MulAction G (TotalSpace F E)]
    [ContinuousSMul G (TotalSpace F E)]
    (he : ∀ x, ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π F E)), x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, IsLinearMap ℝ fun v : E y => (e ⟨y, v⟩).2)
    (ha : ∀ (g : G) x, ∃ L : E x →ₗ[ℝ] E (g • x),
      ∀ v, g • (⟨x, v⟩ : TotalSpace F E) = ⟨g • x, L v⟩) : EquivariantVectorBundle G X :=
  let f : TotalSpace ℝ E ≃ TotalSpace F E :=
    ⟨fun t => ⟨t.1, t.2⟩, fun t => ⟨t.1, t.2⟩, fun _ => rfl, fun _ => rfl⟩
  letI : TopologicalSpace (TotalSpace ℝ E) := .induced f inferInstance
  letI : MulAction G (TotalSpace ℝ E) := f.mulAction G
  have hf : Continuous f := continuous_induced_dom
  { Fibre := E
    exists_trivialization := fun x => by
      obtain ⟨n, e, hx, he⟩ := he x
      exact ⟨n, e.compHomeomorph (f.toHomeomorphOfIsInducing ⟨rfl⟩), hx, he⟩
    continuousSMul := ⟨continuous_induced_rng.2 (continuous_fst.smul (hf.comp continuous_snd))⟩
    exists_linearMap_smul := fun g x =>
      (ha g x).imp fun _ h v => congrArg f.symm (h v) }

/-- **Conversely**, a vector bundle in the sense of Mathlib with a continuous action that is linear
on the fibres is an equivariant vector bundle, with the same fibres and total space. -/
def ofVectorBundle {n : ℕ} {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [FiberBundle (Fin n → ℝ) E]
    [VectorBundle ℝ (Fin n → ℝ) E]
    [MulAction G (TotalSpace (Fin n → ℝ) E)] [ContinuousSMul G (TotalSpace (Fin n → ℝ) E)]
    (ha : ∀ (g : G) x, ∃ L : E x →ₗ[ℝ] E (g • x),
      ∀ v, g • (⟨x, v⟩ : TotalSpace (Fin n → ℝ) E) = ⟨g • x, L v⟩) : EquivariantVectorBundle G X :=
  ofTotalSpace (Fin n → ℝ) (fun x => ⟨n, trivializationAt (Fin n → ℝ) E x,
    FiberBundle.mem_baseSet_trivializationAt' x, fun _ hy =>
      (trivializationAt (Fin n → ℝ) E x).linear ℝ hy⟩) ha

/-- **The underlying real bundle** of a complex `G`-vector bundle. -/
def ofComplex (E : GVectorBundle.{_, _, 0} G X) : EquivariantVectorBundle G X :=
  ofTotalSpace ℂ (E := E.Fiber) (fun x => by
    obtain ⟨n, e, hx, he⟩ := E.exists_trivialization x
    let c : (Fin n → ℂ) ≃L[ℝ] (Fin (finrank ℝ (Fin n → ℂ)) → ℝ) :=
      .ofFinrankEq (finrank_fin_fun ℝ).symm
    exact ⟨_, e.transFiberHomeomorph c.toHomeomorph, hx, fun y hy =>
      (c.toLinearMap ∘ₗ ((he y hy).mk' _).restrictScalars ℝ).isLinear⟩) fun g x =>
    (E.exists_linearMap_smul_mk g x).imp' (LinearMap.restrictScalars ℝ) fun _ h => h

/-- **Non-example.**  The rank is locally constant: a line over one end of an interval and the zero
space elsewhere do not form a vector bundle. -/
theorem not_jump [MulAction G unitInterval] [ContinuousSMul G unitInterval]
    (E : EquivariantVectorBundle G unitInterval) :
    ¬ (finrank ℝ (E.Fibre 0) = 1 ∧ ∀ x ≠ 0, finrank ℝ (E.Fibre x) = 0) := fun h => by
  have := (isLocallyConstant_finrank E).apply_eq_of_preconnectedSpace 0 1
  rw [h.1, h.2 1 one_ne_zero] at this
  exact one_ne_zero this

/-- **The rank may vary**: a line over one point and the zero space over another. -/
theorem exists_finrank_ne (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ∃ E : EquivariantVectorBundle G (WithTrivialAction G Bool),
      finrank ℝ (E.Fibre (.mk true)) = 1 ∧ finrank ℝ (E.Fibre (.mk false)) = 0 := by
  let E : TrivialSummand G (WithTrivialAction G Bool) :=
    { Ambient := ℝ
      rep := 1
      continuous_rep := continuous_const
      proj := fun x => if x.out then 1 else 0
      continuous_proj := continuous_of_discreteTopology (α := Bool)
      proj_mul_self := fun x => by split_ifs <;> simp
      proj_mul_rep := fun _ _ => (mul_one _).trans (one_mul _).symm }
  have h₁ : E.Fibre (.mk true) = ⊤ := top_unique fun _ _ => rfl
  have h₀ : E.Fibre (.mk false) = ⊥ := bot_unique fun v hv => (show (0 : ℝ) = v from hv).symm
  exact ⟨E.bundle, (congrArg (fun V : Submodule ℝ ℝ => finrank ℝ V) h₁).trans
    ((finrank_top ℝ ℝ).trans (finrank_self ℝ)),
      (congrArg (fun V : Submodule ℝ ℝ => finrank ℝ V) h₀).trans (finrank_bot ℝ ℝ)⟩

/-- The stabiliser of a point acts linearly on the fibre over it. -/
theorem exists_linearMap_stabilizer (E : EquivariantVectorBundle G X) {x : X}
    (k : MulAction.stabilizer G x) : ∃ L : E.Fibre x →ₗ[ℝ] E.Fibre x, ∀ v, L v = k • v := by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul k x
  have h : ∀ y (L : E.Fibre x →ₗ[ℝ] E.Fibre y), y = x →
      ∃ L' : E.Fibre x →ₗ[ℝ] E.Fibre x, ∀ v, (⟨x, L' v⟩ : E.Total) = ⟨y, L v⟩ := by
    rintro _ L rfl
    exact ⟨L, fun _ => rfl⟩
  exact (h _ L k.2).imp fun L' h v => TotalSpace.mk_injective (F := ℝ) x
    ((h v).trans ((hL v).symm.trans (E.mk_smul k v).symm))

end bundle

/-- **A bundle with an action of a finite group over a compact space** is a direct summand of the
product with a representation. -/
theorem exists_summand {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] (E : EquivariantVectorBundle G X) {n : ℕ}
    (hn : ∀ x, finrank ℝ (E.Fibre x) = n) :
    ∃ (F : TrivialSummand G X) (h : E.Total ≃ₜ F.bundle.Total),
      (∀ t, (h t).1 = t.1) ∧ (∀ (g : G) t, h (g • t) = g • h t) ∧
        ∀ x, IsLinearMap ℝ fun v : E.Fibre x => ((h ⟨x, v⟩).2.1 : F.Ambient) := by
  obtain ⟨_, _, _, hf⟩ := exists_vectorBundle E hn
  let f : TotalSpace (Fin n → ℝ) E.Fibre ≃ₜ E.Total := Equiv.toHomeomorphOfIsInducing
    ⟨fun t => ⟨t.1, t.2⟩, fun t => ⟨t.1, t.2⟩, fun _ => rfl, fun _ => rfl⟩ hf.isInducing
  let : MulAction G (TotalSpace (Fin n → ℝ) E.Fibre) := f.toEquiv.mulAction G
  have : ContinuousConstSMul G (TotalSpace (Fin n → ℝ) E.Fibre) :=
    ⟨fun g => f.symm.continuous.comp (f.continuous.const_smul g)⟩
  choose a ha using E.exists_linearMap_smul
  obtain ⟨F, h, h₁, h₂, h₃⟩ := TrivialSummand.exists_homeomorph (n := n) a fun g x v =>
    congrArg f.symm (ha g x v)
  exact ⟨F, f.symm.trans h, fun t => h₁ _, fun g t => h₂ g (f.symm t), h₃⟩

/-! ### Thom classes -/

/-- A Thom class is not zero. -/
theorem thomClass_ne_zero {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
    [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q) : S.thomClass ≠ 0 := fun h => by
  let σ := trivialTwisting G PUnit.{1} ℂ
  let τ := ThomClassTests.pointTwisting G
  have hu : τ.unitClass ∈ τ.twistedK := (equivariantK0.map_of _ _ _).trans
    (equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun i j => rfl))
  have h0 (x) : σ.thomHom (ThomClassTests.pointId G) S x = 0 := by
    change (σ.scalarPairing (ThomClassTests.pointId G)).exteriorProduct IsHomeomorph.id x
      S.compactThomClass = 0
    rw [show S.compactThomClass = 0 from Subtype.ext h, map_zero]
  have := congrArg Subtype.val ((σ.thomHom_bijective (ThomClassTests.pointId G) S).1
    ((h0 ⟨_, hu⟩).trans (h0 0).symm))
  have hr := rankAt_unitClass (τ := τ) (ThomClassTests.pointFrame G)
  rw [show τ.unitClass = 0 from this, map_zero] at hr
  exact zero_ne_one hr

section thomClass

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle G X)

/-- A bundle with a Thom class has even rank. -/
theorem even_finrank {u : E.totalK} (hu : E.IsThomClass u) (x : X) :
    Even (finrank ℝ (E.Fibre x)) := by
  obtain ⟨q, S, -⟩ := hu x
  exact ⟨S.m, S.finrank_eq.trans (two_mul S.m)⟩

/-- Zero is not a Thom class, except over the empty space. -/
theorem not_isThomClass_zero [Nonempty X] : ¬ E.IsThomClass 0 := fun h => by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨q, S, hS⟩ := h x
  exact thomClass_ne_zero S (congrArg Subtype.val (hS.symm.trans (map_zero _)))

end thomClass

/-- The Thom class of a `K`-oriented bundle is not zero. -/
theorem orientation_ne_zero {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] [Nonempty X] (N : KOrientedBundle G X) : N.thomClass ≠ 0 := fun h =>
  not_isThomClass_zero N.toEquivariantVectorBundle (h ▸ N.isThomClass)

/-- A diagonal unitary matrix cannot commute with one and anticommute with another invertible matrix
that vanish on the diagonal. -/
theorem false_of_anticommute {U A B : Matrix (Fin 2) (Fin 2) ℂ} (hU : U * star U = 1)
    (h01 : U 0 1 = 0) (hA : A 0 1 ≠ 0) (hB : B 0 1 ≠ 0) (hA' : A 1 1 = 0) (hB' : B 1 1 = 0)
    (hA₀ : A 0 0 = 0) (hB₀ : B 0 0 = 0) (hUA : U * A = A * U) (hUB : U * B = -B * U) : False := by
  have h₁ := congrFun (congrFun hUA 0) 1
  have h₂ := congrFun (congrFun hUB 0) 1
  have h₃ := congrFun (congrFun hU 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, hA', hB', hA₀, hB₀, zero_mul, mul_zero,
    add_zero, zero_add, Matrix.neg_apply, neg_zero] at h₁ h₂ h₃
  have h₄ : U 0 0 = U 1 1 := mul_right_cancel₀ hA (h₁.trans (mul_comm _ _))
  have h₅ : U 0 0 = -U 1 1 := mul_right_cancel₀ hB (h₂.trans (by ring))
  have h₆ : U 0 0 = 0 := by linear_combination (h₄ + h₅) / 2
  simp [h₆] at h₃

/-- **Non-example.**  A plane that an element of the group reflects has no spinors. -/
theorem isEmpty_spinorModule {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [MulAction G V] (hV : Module.finrank ℝ V = 2) {g : G}
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (hgv : g • v = v) (hgw : g • w = -w) (q : V → ℝ) :
    IsEmpty (SpinorModule G V q) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨m, -, hm, ρ, -, hu, e, he, c, -, ho, -, hsq, hc, -, -, hq⟩ := S
  obtain rfl : m = 1 := by omega
  have hne : ∀ v : V, v ≠ 0 → c v 0 1 ≠ 0 := fun v hv h => by
    have h₁ : (c v * c v) 0 0 = (q v : ℂ) := (congrFun (congrFun (hsq v) 0) 0).trans (by simp)
    have h₂ : (c v * c v) 0 0 = c v 0 0 * c v 0 0 + c v 0 1 * c v 1 0 :=
      Fin.sum_univ_two fun j : Fin 2 => c v 0 j * c v j 0
    rw [h₂, ho v 0 0 rfl, h, zero_mul, zero_mul, add_zero] at h₁
    exact (hq v hv).ne (Complex.ofReal_eq_zero.1 h₁.symm).symm
  refine false_of_anticommute (U := ρ g) (A := c v) (B := c w)
    (Matrix.mem_unitaryGroup_iff.1 (hu g)) (he g 0 1 fun h => hne v hv (ho v 0 1 h))
    (hne v hv) (hne w hw) (ho v 1 1 rfl) (ho w 1 1 rfl) (ho v 0 0 rfl) (ho w 0 0 rfl) ?_ ?_
  · rw [hc, hgv]
  · rw [hc, hgw, map_neg]

/-! ### Two planes exchanged by complex conjugation -/

/-- The Galois group of `ℂ`, of order two, acts continuously. -/
theorem continuousSMul_gal : ContinuousSMul Gal(ℂ/ℝ) ℂ :=
  ⟨continuous_prod_of_discrete_left.2 fun g => g.toLinearMap.continuous_of_finiteDimensional⟩

attribute [local instance] continuousSMul_gal

/-- The product of a space with `ℂ`, on which the Galois group acts by complex conjugation. -/
abbrev conjBundle (X : Type*) [TopologicalSpace X] [MulAction Gal(ℂ/ℝ) X]
    [ContinuousSMul Gal(ℂ/ℝ) X] : EquivariantVectorBundle Gal(ℂ/ℝ) X :=
  .product X (V := ℂ) inferInstance fun g => ⟨g.toLinearMap, fun _ => rfl⟩

/-- **Non-example.**  Complex conjugation reverses the orientation of `ℂ`, so over a point this
bundle has no Thom class. -/
theorem not_isThomClass_conjBundle (u : (conjBundle PUnit.{1}).totalK) :
    ¬ (conjBundle PUnit.{1}).IsThomClass u := fun h => by
  obtain ⟨q, S, -⟩ := h PUnit.unit
  exact (isEmpty_spinorModule (V := (conjBundle PUnit.{1}).Fibre PUnit.unit)
    Complex.finrank_real_complex (g := ⟨Complex.conjAe, rfl⟩) (one_ne_zero (α := ℂ))
    Complex.I_ne_zero ((smul_product _ _ _ _).trans (map_one Complex.conjAe))
    ((smul_product _ _ _ _).trans Complex.conj_I) q).false S

/-- The spinors of the plane with the trivial action. -/
def planeSpinors := ThomClassTests.circleSpinors.transport (W := WithTrivialAction Gal(ℂ/ℝ) ℂ) 1
  (ContinuousLinearEquiv.refl ℝ ℂ) fun g w => by
    have h1 : (1 : Gal(ℂ/ℝ) →ₜ* Circle) g = 1 := rfl
    rw [h1, one_smul]
    rfl

/-- The total space. -/
abbrev galHomeomorph : (conjBundle Gal(ℂ/ℝ)).Total ≃ₜ Gal(ℂ/ℝ) × ℂ :=
  productHomeomorph Gal(ℂ/ℝ) _ _

/-- The coordinate `g⁻¹ z` of the vector `z` over `g`. -/
def galCoordinate :
    EquivariantMap Gal(ℂ/ℝ) (conjBundle Gal(ℂ/ℝ)).Total (WithTrivialAction Gal(ℂ/ℝ) ℂ) :=
  ⟨⟨fun v => WithTrivialAction.mk ((galHomeomorph v).1⁻¹ • (galHomeomorph v).2),
    Continuous.smul (M := Gal(ℂ/ℝ)) (X := ℂ) galHomeomorph.continuous.fst.inv
      galHomeomorph.continuous.snd⟩,
    fun g v => by
      change ((g • v.1)⁻¹ • (g • (galHomeomorph v).2) : ℂ) = v.1⁻¹ • (galHomeomorph v).2
      rw [smul_smul, smul_eq_mul, _root_.mul_inv_rev, inv_mul_cancel_right]⟩

/-- It is proper. -/
theorem isProperMap_galCoordinate : IsProperMap galCoordinate.1 := by
  let e : Gal(ℂ/ℝ) × ℂ ≃ₜ Gal(ℂ/ℝ) × ℂ :=
    { toFun := fun v => (v.1, v.1⁻¹ • v.2)
      invFun := fun v => (v.1, v.1 • v.2)
      left_inv := fun v => Prod.ext rfl (smul_inv_smul v.1 v.2)
      right_inv := fun v => Prod.ext rfl (inv_smul_smul v.1 v.2)
      continuous_toFun := continuous_fst.prodMk (continuous_fst.inv.smul continuous_snd)
      continuous_invFun := continuous_fst.prodMk continuous_smul }
  exact isProperMap_snd_of_compactSpace.comp (e.isProperMap.comp galHomeomorph.isProperMap)

/-- The coordinates of a fibre. -/
def galFibre (g : Gal(ℂ/ℝ)) : (conjBundle Gal(ℂ/ℝ)).Fibre g ≃L[ℝ] WithTrivialAction Gal(ℂ/ℝ) ℂ :=
  (productFibre _ _ g).trans (g⁻¹).toLinearEquiv.toContinuousLinearEquiv

/-- **Example.**  Two planes exchanged by complex conjugation are a `K`-oriented bundle. -/
def galOriented : KOrientedBundle Gal(ℂ/ℝ) Gal(ℂ/ℝ) :=
  .ofCoordinate (conjBundle Gal(ℂ/ℝ)) planeSpinors galCoordinate isProperMap_galCoordinate galFibre
    fun _ _ => rfl

/-! ### The tautological line bundle -/

/-- The unit vectors of `ℂⁿ`. -/
abbrev UnitVector (n : ℕ) : Type :=
  {l : Fin n → ℂ // star l ⬝ᵥ l = 1}

/-- They form a compact space. -/
instance (n : ℕ) : CompactSpace (UnitVector n) := by
  have hc : IsClosed {l : Fin n → ℂ | star l ⬝ᵥ l = 1} :=
    isClosed_eq (continuous_star.dotProduct continuous_id) continuous_const
  refine isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : Fin n → ℂ) 1).of_isClosed_subset
    hc fun l (hl : star l ⬝ᵥ l = 1) => mem_closedBall_zero_iff.2 ?_)
  have h := LineFamily.norm_sq_le_linesNorm l
  rw [show linesNorm l = 1 from Complex.ofReal_injective
    ((LineFamily.ofReal_linesNorm l).trans (by simpa using hl))] at h
  exact (sq_le_one_iff₀ (norm_nonneg l)).1 h

/-- The complex projective space of the lines of `ℂⁿ`, given by the projections on them. -/
def Lines (n : ℕ) : Type :=
  Set.range fun l : UnitVector n => vecMulVec l.1 (star l.1)

namespace Lines

variable {n : ℕ}

instance : TopologicalSpace (Lines n) := instTopologicalSpaceSubtype

instance : T2Space (Lines n) := inferInstanceAs (T2Space (Subtype _))

instance : CompactSpace (Lines n) :=
  isCompact_iff_compactSpace.1 (isCompact_range
    (continuous_subtype_val.matrix_vecMulVec continuous_subtype_val.star))

instance : MulAction (unitaryGroup (Fin n) ℂ) (Lines n) where
  smul g p := ⟨g.1 * p.1 * star g.1, by
    obtain ⟨l, hl⟩ := p.2
    refine ⟨⟨g.1 *ᵥ l.1, ?_⟩, ?_⟩
    · rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, g.2.1, vecMul_one,
        l.2]
    · change vecMulVec (g.1 *ᵥ l.1) (star (g.1 *ᵥ l.1)) = _
      rw [← hl, mul_vecMulVec, vecMulVec_mul, star_mulVec, star_eq_conjTranspose]⟩
  one_smul p := Subtype.ext (by
    change (1 : Matrix (Fin n) (Fin n) ℂ) * p.1 * star 1 = p.1
    simp)
  mul_smul g h p := Subtype.ext (by
    change g.1 * h.1 * p.1 * star (g.1 * h.1) = g.1 * (h.1 * p.1 * star h.1) * star g.1
    simp only [star_mul, Matrix.mul_assoc])

instance : ContinuousSMul (unitaryGroup (Fin n) ℂ) (Lines n) :=
  ⟨(((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
    continuous_snd)).mul (continuous_subtype_val.comp continuous_fst).star).subtype_mk _⟩

end Lines

attribute [local instance] KTheory.CompactThom.compactSpace_unitaryGroup

/-- The lines of `ℂⁿ` form a family of lines. -/
theorem isLineFamily_lines (n : ℕ) : IsLineFamily (unitaryGroup (Fin n) ℂ).subtype
    (fun p : Lines n => p.1) where
  continuous_rep := continuous_subtype_val
  rep_mem_unitary g := g.2
  continuous_proj := continuous_subtype_val
  exists_unit p := by
    obtain ⟨l, hl⟩ := p.2
    exact ⟨l.1, l.2, hl.symm⟩
  rep_proj g p := by
    change g.1 * p.1 = g.1 * p.1 * star g.1 * g.1
    rw [Matrix.mul_assoc _ (star g.1), g.2.1, Matrix.mul_one]

/-- **Example.**  The tautological line bundle of complex projective space is `K`-oriented, with the
action of the unitary group. -/
def tautological (n : ℕ) : KOrientedBundle (unitaryGroup (Fin n) ℂ) (Lines n) :=
  (isLineFamily_lines n).oriented

/-! ### The Thom homomorphism -/

section fibre

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]

/-- A point as a map over the inclusion of its stabiliser. -/
def pointMap (x : X) : EquivariantMap (MulAction.stabilizer G x) PUnit.{1}
    (Along (stabilizerHom (G := G) x) X) :=
  ⟨⟨fun _ => Along.mk _ x, continuous_const⟩, fun g _ => g.2.symm⟩

omit [ContinuousSMul G X] in
/-- It is proper. -/
theorem isProperMap_pointMap (x : X) : IsProperMap (pointMap (G := G) x).1 :=
  (pointMap (G := G) x).1.continuous.isProperMap

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (σ : CompactOperatorBundle G X H P) (x : X)

/-- A twisting at a point, for the stabiliser. -/
abbrev atPoint := (σ.along (stabilizerHom x)).pullback (pointMap x)

/-- The stabiliser acts on the frames of this twisting. -/
instance : MulAction (MulAction.stabilizer G x)
    ((σ.along (stabilizerHom x)).PullbackFrames (pointMap x)) :=
  pullbackFramesAction _ _

variable [IsTopologicalGroup G] [CompactSpace G] [CompactSpace X] (N : KOrientedBundle G X) (a : ℕ)

/-- The inclusion of the product of a fibre with `ℝᵃ` in that of the total space. -/
def fibreInclusion (w : Suspended (MulAction.stabilizer G x) PUnit.{1} a × N.Fibre x) :
    Along (stabilizerHom (G := G) x) (Suspended G N.Total a) :=
  Along.mk _ ((N.fibreMap x w.2).out, WithTrivialAction.mk w.1.2.out)

/-- It is proper. -/
theorem isProperMap_fibreInclusion : IsProperMap (fibreInclusion x N a) := by
  let e : Suspended (MulAction.stabilizer G x) PUnit.{1} a × N.Fibre x ≃ₜ
      N.Fibre x × WithTrivialAction (MulAction.stabilizer G x) (EuclideanSpace ℝ (Fin a)) :=
    { toFun := fun w => (w.2, w.1.2)
      invFun := fun w => ((PUnit.unit, w.2), w.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.prodMk (continuous_snd.comp continuous_fst)
      continuous_invFun := (continuous_const.prodMk continuous_snd).prodMk continuous_fst }
  exact ((N.isProperMap_fibreMap x).prodMap isProperMap_id).comp e.isProperMap

/-- It is a map of the pull-backs of a twisting. -/
theorem isBundleMap_fibreInclusion :
    IsBundleMap ((atPoint σ x).pullback (compFst (V := N.Fibre x) (EquivariantMap.fst :
        EquivariantMap _ (Suspended (MulAction.stabilizer G x) PUnit.{1} a) PUnit.{1})))
      ((σ.pullback (N.toBase a)).along (stabilizerHom x)) (fibreInclusion x N a)
      (fun q => Along.mk _ ⟨((fibreInclusion x N a q.1.1).out, q.1.2.1.2.out), q.1.2.2⟩) where
  continuous_map := Continuous.subtype_mk (((isProperMap_fibreInclusion x N a).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))) _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext (Prod.ext (N.mk_smul g q.1.1.2) rfl) rfl)

/-- **The Thom homomorphism on a fibre** is that of its spinors: the restriction of the image of a
class `u` to the fibre over a point is the image of the restriction of `u` to the point. -/
theorem restrict_thomHom {q : N.Fibre x → ℝ}
    (S : SpinorModule (MulAction.stabilizer G x) (N.Fibre x) q)
    (hS : (N.isBundleMap_fibreMap x).twistedMap (N.isProperMap_fibreMap x) N.thomClass =
      S.compactThomClass)
    (u : σ.TwistedKDegree a) :
      (isBundleMap_fibreInclusion σ x N a).twistedMap (isProperMap_fibreInclusion x N a)
          (N.thomHom a σ u) =
        (atPoint σ x).thomHom EquivariantMap.fst S
          (σ.pullbackClass (stabilizerHom x) (pointMap x) a u) := by
  have h := (Pairing.exteriorProduct_eq_iff (σ.scalarPairing (V := N.Total)
    (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) IsHomeomorph.id u N.thomClass
      _).1 rfl
  have h₁ := ((σ.along (stabilizerHom x)).isBundleMap_pullback (pointMap x)).suspension
    (isProperMap_pointMap x).continuous a
  have h₀ := FurtherNotions.TwistedDegree.isBundleMap_comp (N.isBundleMap_graph a σ)
    (isBundleMap_fibreInclusion σ x N a)
  have hp := h.k0Map (μ' := (atPoint σ x).scalarPairing (V := N.Fibre x) (EquivariantMap.fst :
        EquivariantMap _ (Suspended (MulAction.stabilizer G x) PUnit.{1} a) PUnit.{1}))
    IsHomeomorph.id h₁ ((isProperMap_pointMap x).prodMap isProperMap_id) (N.isBundleMap_fibreMap x)
    (N.isProperMap_fibreMap x) h₀ ((N.isProperMap_graph a).comp (isProperMap_fibreInclusion x N a))
    rfl rfl fun _ _ => rfl
  have e := FurtherNotions.TwistedDegree.k0Map_k0Map (N.isBundleMap_graph a σ) (N.isProperMap_graph a)
    (isBundleMap_fibreInclusion σ x N a) (isProperMap_fibreInclusion x N a)
    ((σ.scalarPairing (V := N.Total) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)
      ).exteriorProduct IsHomeomorph.id u N.thomClass).1
  refine ((Pairing.exteriorProduct_eq_iff ((atPoint σ x).scalarPairing (V := N.Fibre x)
    (EquivariantMap.fst : EquivariantMap _ (Suspended (MulAction.stabilizer G x) PUnit.{1} a)
      PUnit.{1})) IsHomeomorph.id _ S.compactThomClass _).2 ?_).symm
  exact (congrArg₂ (Pairing.IsProduct _ _) (congrArg Subtype.val hS) e.symm).mp hp

/-- **The Thom homomorphism on a fibre** is that of spinors of the fibre. -/
theorem exists_restrict_thomHom : ∃ (q : N.Fibre x → ℝ)
    (S : SpinorModule (MulAction.stabilizer G x) (N.Fibre x) q), ∀ u : σ.TwistedKDegree a,
      (isBundleMap_fibreInclusion σ x N a).twistedMap (isProperMap_fibreInclusion x N a)
          (N.thomHom a σ u) =
        (atPoint σ x).thomHom EquivariantMap.fst S
          (σ.pullbackClass (stabilizerHom x) (pointMap x) a u) :=
  (N.isThomClass x).imp fun _ h => h.imp fun S hS => restrict_thomHom σ x N a S hS

end fibre

/-- The rank of the image of a class at a vector is the product of the rank of the class and of that
of the Thom class. -/
theorem rankAt_thomHom.{u, v} {G : Type u} {X P : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
    (σ : CompactOperatorBundle G X ℂ P) (N : KOrientedBundle G X) (a : ℕ)
    (u : σ.TwistedKDegree a) (p : σ.PullbackFrames (N.toBase a)) :
    (σ.pullback (N.toBase a)).rankAt p (N.thomHom a σ u).1 =
      (σ.suspension a).rankAt ⟨(((N.toBase a).1 p.1.1, p.1.1.2), p.1.2), p.2⟩ u.val *
        (trivialTwisting G N.Total ℂ).rankAt (p.1.1.1, Frame.one) N.thomClass.1 := by
  have h := (Pairing.exteriorProduct_eq_iff (σ.scalarPairing (V := N.Total) (EquivariantMap.fst :
    EquivariantMap G (Suspended G X a) X)) IsHomeomorph.id u N.thomClass _).1 rfl
  exact ((N.isBundleMap_graph a σ).rankAt_k0Map (N.isProperMap_graph a) _ p).trans
    (h.rankAt_eq ⟨(((N.toBase a).1 p.1.1, p.1.1.2), p.1.2), p.2⟩ (p.1.1.1, Frame.one))

section product

/-- Classes are pulled back bijectively along an isomorphism. -/
theorem bijective_twistedMap {G X Y H P Q : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
    {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H Q}
    {f : Y → Along (.id G) X} {F : Q → Along (.id G) P} {f' : X → Along (.id G) Y}
    {F' : P → Along (.id G) Q} (hF : IsBundleMap σ (τ.along (.id G)) f F) (hf : IsProperMap f)
    (hF' : IsBundleMap τ (σ.along (.id G)) f' F') (hf' : IsProperMap f')
    (h₁ : f ∘ f' = Along.mk _) (h₂ : F ∘ F' = Along.mk _) (h₃ : f' ∘ f = Along.mk _)
    (h₄ : F' ∘ F = Along.mk _) : Function.Bijective (hF.twistedMap hf) := by
  refine Function.bijective_iff_has_inverse.2 ⟨hF'.twistedMap hf', fun x => ?_, fun x => ?_⟩
  · have h : IsBundleMap τ (τ.along (ContinuousMonoidHom.id G)) (Along.mk _) (Along.mk _) :=
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    exact (hF.twistedMap_twistedMap hf hF' hf' h isProperMap_id h₁.symm h₂.symm x).trans
      (Subtype.ext (FurtherNotions.TwistedDegree.k0Map_id h x.1))
  · have h : IsBundleMap σ (σ.along (ContinuousMonoidHom.id G)) (Along.mk _) (Along.mk _) :=
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    exact (hF'.twistedMap_twistedMap hf' hF hf h isProperMap_id h₃.symm h₄.symm x).trans
      (Subtype.ext (FurtherNotions.TwistedDegree.k0Map_id h x.1))

variable {G V : Type} {X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
  [TopologicalSpace X] [MulAction G X] [T2Space X] [CompactSpace X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (σ : CompactOperatorBundle G X H P) (S : SpinorModule G V q)
  (a : ℕ)

/-- The total space of a product bundle. -/
def productEquiv : Suspended G X a × V ≃ₜ Suspended G (ofSpinors X S).Total a where
  toFun w := ((productHomeomorph X S.finiteDimensional S.exists_linearMap_smul).symm (w.1.1, w.2),
    w.1.2)
  invFun := (ofSpinors X S).coordinates a (productCoordinate S)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((productHomeomorph X S.finiteDimensional
    S.exists_linearMap_smul).symm.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      continuous_fst.snd
  continuous_invFun := ((ofSpinors X S).isProperMap_coordinates a (productCoordinate S)
    (isProperMap_productCoordinate S)).continuous

/-- It is a map of the pull-backs of a twisting. -/
theorem isBundleMap_productEquiv : IsBundleMap (σ.pullback (compFst (V := V)
    (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    ((σ.pullback ((ofSpinors X S).toBase a)).along (.id G)) (productEquiv S a)
    (fun q => Along.mk _ ⟨(productEquiv S a q.1.1, q.1.2), q.2⟩) where
  continuous_map := Continuous.subtype_mk (((productEquiv S a).continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)) _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- **The Thom isomorphism of a product bundle**. -/
theorem bijective_thomHom_ofSpinors : Function.Bijective ((ofSpinors X S).thomHom a σ) := by
  have h := bijective_twistedMap ((ofSpinors X S).isBundleMap_coordinates a (productCoordinate S) σ)
    ((ofSpinors X S).isProperMap_coordinates a (productCoordinate S)
      (isProperMap_productCoordinate S)) (isBundleMap_productEquiv σ S a)
    (productEquiv S a).isProperMap rfl rfl rfl rfl
  have hN : ⇑((ofSpinors X S).thomHom a σ) = _ :=
    funext ((ofSpinors X S).thomHom_eq a _ (isProperMap_productCoordinate S) σ S rfl)
  exact hN ▸ h.comp (σ.thomHom_bijective (EquivariantMap.fst :
    EquivariantMap G (Suspended G X a) X) S)

end product

end KTheory.KOrientedBundleTests

end
