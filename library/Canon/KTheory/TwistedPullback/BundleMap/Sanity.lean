/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback.BundleMap
import Canon.Lemmas.KTheory.BundleMapCharts
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.KTheory.Sections.Maps
import Mathlib.LinearAlgebra.Center

/-!
# Tests for `Canon.KTheory.TwistedPullback.BundleMap`

In charts a map of twistings multiplies the frames by a continuous function with values in the
projective unitary group, as a morphism of fibre bundles with structure group does.  So it maps the
fibres bijectively, identifies the algebras over a point and over its image, and over a
homeomorphism has an inverse.

Between trivial bundles the maps are the pairs of an equivariant map of the spaces and an invariant
function with values in the projective unitary group.  The right translation of the frames by a
unitary operator is no map of twistings unless the operator is a scalar.  Over a point the trivial
twisting has no map to that of the Pauli matrices.
-/

noncomputable section

namespace KTheory.BundleMapSanity

open CompactOperatorBundle

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The product of two elements of the projective unitary group, given as automorphisms
`T ↦ w⁻¹ T w` of the algebra of operators. -/
def mul (a ψ : Frame H) : Frame H :=
  ⟨fun T => ψ.1 (a.1 T), by
    obtain ⟨v, hv⟩ := a.2
    obtain ⟨w, hw⟩ := ψ.2
    refine ⟨v * w, fun T => ?_⟩
    change ψ.1 (a.1 T) = _
    rw [hw, hv]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]⟩

/-- Left multiplication commutes with the unitary group. -/
theorem mul_act (a ψ : Frame H) (u : unitary (H →L[ℂ] H)) : mul a (ψ.act u) = (mul a ψ).act u :=
  rfl

/-- The identity frame is a unit. -/
theorem mul_frame_one (a : Frame H) : mul a Frame.one = a :=
  rfl

/-- The product is continuous. -/
theorem continuous_mul {Y : Type*} [TopologicalSpace Y] {a ψ : Y → Frame H} (ha : Continuous a)
    (hψ : Continuous ψ) : Continuous fun y => mul (a y) (ψ y) :=
  Frame.continuous_iff_apply.2 fun K hK =>
    Frame.continuous_apply_comp (f := fun y => (a y).1 K) hψ ((Frame.continuous_apply hK).comp ha)
      fun y => (a y).isCompactOperator hK

/-- The unitary operator that multiplies a vector by `i` and fixes the vectors orthogonal to it. -/
def turn (e : H) : unitary (H →L[ℂ] H) :=
  ⟨1 + (Complex.I - 1) • (ℂ ∙ e).starProjection, by
    have h₁ : (ℂ ∙ e).starProjection * (ℂ ∙ e).starProjection = (ℂ ∙ e).starProjection :=
      (ℂ ∙ e).isIdempotentElem_starProjection
    have h₂ : star (ℂ ∙ e).starProjection = (ℂ ∙ e).starProjection := isSelfAdjoint_starProjection _
    have h₃ : star (Complex.I - 1) = -Complex.I - 1 := by simp
    rw [Unitary.mem_iff]
    simp only [star_add, star_one, star_smul, h₂, h₃, mul_add, add_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, h₁]
    constructor <;> linear_combination (norm := module) -Complex.I_mul_I • (ℂ ∙ e).starProjection⟩

theorem turn_apply (e x : H) :
    (turn e : H →L[ℂ] H) x = x + (Complex.I - 1) • (ℂ ∙ e).starProjection x :=
  rfl

omit [CompleteSpace H] in
/-- The value of the projection to a line is a multiple of the vector. -/
theorem exists_eq_smul (e x : H) : ∃ c : ℂ, (ℂ ∙ e).starProjection x = c • e :=
  (Submodule.mem_span_singleton.1 ((ℂ ∙ e).starProjection_apply_mem x)).imp fun _ h => h.symm

/-- The centre of the projective unitary group is trivial: a unitary operator that commutes with
every unitary operator up to scalars is a scalar. -/
theorem exists_eq_smul_one (u : unitary (H →L[ℂ] H)) (h : ∀ v : unitary (H →L[ℂ] H), ∃ z : ℂ,
      ((v * u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = z • (u * v : unitary (H →L[ℂ] H))) :
    ∃ z : ℂ, (u : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) := by
  have key : ∀ e : H, ∃ c : ℂ, (u : H →L[ℂ] H) e = c • e := fun e => by
    obtain ⟨z, hz⟩ := h (turn e)
    let T := (ℂ ∙ e).starProjection
    have hT x : T (T x) = T x :=
      congrArg (fun S : H →L[ℂ] H => S x) (ℂ ∙ e).isIdempotentElem_starProjection
    have hz' x : (u : H →L[ℂ] H) x + (Complex.I - 1) • T ((u : H →L[ℂ] H) x) =
        z • (u : H →L[ℂ] H) (x + (Complex.I - 1) • T x) :=
      congrArg (fun S : H →L[ℂ] H => S x) hz
    have hI : (Complex.I - 1) ≠ 0 := fun h => by simpa using congrArg Complex.im h
    have he : T e = e := (ℂ ∙ e).starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self e)
    have h₁ := hz' e
    rw [he] at h₁
    have h₁' : (u : H →L[ℂ] H) e + (Complex.I - 1) • T ((u : H →L[ℂ] H) e) =
        (z * Complex.I) • (u : H →L[ℂ] H) e := by
      rw [h₁, map_add, map_smul]
      module
    have h₂ : (1 - z) • T ((u : H →L[ℂ] H) e) = 0 := by
      have h₃ := congrArg T h₁'
      rw [map_add, map_smul, map_smul, hT] at h₃
      refine (smul_eq_zero_iff_right Complex.I_ne_zero).1 ?_
      linear_combination (norm := module) h₃
    rcases smul_eq_zero.1 h₂ with h₃ | h₃
    · obtain rfl : z = 1 := (sub_eq_zero.1 h₃).symm
      refine (exists_eq_smul e ((u : H →L[ℂ] H) e)).imp fun c hc => ?_
      rw [← hc, ← sub_eq_zero]
      refine (smul_eq_zero_iff_right hI).1 ?_
      linear_combination (norm := module) -h₁'
    · by_contra hne
      have hy : (u : H →L[ℂ] H) e ≠ 0 := fun hy => hne ⟨0, by rw [hy, zero_smul]⟩
      have hz₁ : z = -Complex.I := by
        rw [h₃, smul_zero, add_zero] at h₁'
        have h₄ : (1 - z * Complex.I) • (u : H →L[ℂ] H) e = 0 := by
          linear_combination (norm := module) h₁'
        linear_combination Complex.I * (smul_eq_zero_iff_left hy).1 h₄ + z * Complex.I_mul_I
      have h₅ := hz' ((u : H →L[ℂ] H) e)
      rw [h₃, smul_zero, add_zero, hz₁] at h₅
      have h₆ : T ((u : H →L[ℂ] H) ((u : H →L[ℂ] H) e)) = 0 := by
        have h₇ := congrArg T h₅
        rw [map_add, map_smul, map_smul, hT] at h₇
        refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero Complex.I_ne_zero)).1 ?_
        linear_combination (norm := module) h₇
      rw [h₆, smul_zero, add_zero] at h₅
      have h₈ : (u : H →L[ℂ] H) ((u : H →L[ℂ] H) e) = 0 := by
        refine (smul_eq_zero_iff_right (r := 1 + Complex.I) fun h => ?_).1 ?_
        · simpa using congrArg Complex.im h
        · linear_combination (norm := module) h₅
      refine hy ?_
      have h₉ := congrArg (fun S : H →L[ℂ] H => S ((u : H →L[ℂ] H) e))
        (Unitary.star_mul_self_of_mem u.2)
      exact h₉.symm.trans ((congrArg (fun x => (star (u : H →L[ℂ] H) : H →L[ℂ] H) x) h₈).trans
        (map_zero _))
  obtain ⟨a, ha⟩ := (u : H →L[ℂ] H).toLinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    fun e he => by
      obtain ⟨c, hc⟩ := key e
      have h := (LinearIndependent.pair_iff.1 he c (-1) (by
        change c • e + (-1 : ℂ) • (u : H →L[ℂ] H) e = 0
        rw [hc, neg_one_smul, add_neg_cancel])).2
      exact neg_ne_zero.2 one_ne_zero h
  exact ⟨a, ContinuousLinearMap.ext fun x => congrArg (fun S : H →ₗ[ℂ] H => S x) ha⟩

variable [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']

/-- A chart of the frames of `τ` over `U`. -/
def IsChart (τ : CompactOperatorBundle G X H P) (U : Set X)
    (φ : τ.proj ⁻¹' U ≃ₜ U × Frame H) : Prop :=
  (∀ p, ((φ p).1 : X) = τ.proj p.1) ∧
    ∀ (p : τ.proj ⁻¹' U) (u : unitary (H →L[ℂ] H)) (h : τ.act p.1 u ∈ τ.proj ⁻¹' U),
      (φ ⟨τ.act p.1 u, h⟩).2 = (φ p).2.act u

variable {τ' : CompactOperatorBundle G X' H P'} {τ : CompactOperatorBundle G X H P} {f : X' → X}
  {F : P' → P}

/-- The map of the spaces below a map of twistings is continuous. -/
theorem continuous_base (hb : IsBundleMap τ' τ f F) : Continuous f := by
  refine τ'.isOpenQuotientMap_proj.isQuotientMap.continuous_iff.2 ?_
  exact (τ.continuous_proj.comp hb.continuous_map).congr hb.proj_map

/-- It is equivariant. -/
theorem map_smul_base (hb : IsBundleMap τ' τ f F) (g : G) (x : X') : f (g • x) = g • f x := by
  obtain ⟨p, rfl⟩ := τ'.surjective_proj x
  rw [← τ'.proj_smul, ← hb.proj_map, hb.map_smul, τ.proj_smul, hb.proj_map]

/-- **The definition of the source.** In two charts the map is the left multiplication by a
continuous function with values in the projective unitary group. -/
theorem isBundleMap_iff_chart :
    IsBundleMap τ' τ f F ↔ Continuous f ∧ Continuous F ∧ (∀ p, τ.proj (F p) = f (τ'.proj p)) ∧
      (∀ (g : G) p, F (g • p) = g • F p) ∧
      ∀ U' φ' U φ, IsChart τ' U' φ' → IsChart τ U φ →
        ∃ a : ↥(U' ∩ f ⁻¹' U) → Frame H, Continuous a ∧
          ∀ p (h' : τ'.proj p ∈ U') (h : τ.proj (F p) ∈ U) (hx : τ'.proj p ∈ U' ∩ f ⁻¹' U),
            (φ ⟨F p, h⟩).2 = mul (a ⟨τ'.proj p, hx⟩) (φ' ⟨p, h'⟩).2 := by
  have h (a φ ψ : Frame H) : (∀ T, φ.1 T = ψ.1 (a.1 T)) ↔ φ = mul a ψ :=
    ⟨fun h => Subtype.ext (funext h), fun h T => congrArg (fun χ : Frame H => χ.1 T) h⟩
  simp only [isBundleMap_iff_forall_chart, IsChart, h]

/-- Over each point a map of twistings is a bijection of the frames. -/
theorem bijOn_fibre (hb : IsBundleMap τ' τ f F) (x : X') :
    Set.BijOn F (τ'.proj ⁻¹' {x}) (τ.proj ⁻¹' {f x}) := by
  refine ⟨fun p hp => (hb.proj_map p).trans (congrArg f hp), fun p hp q hq h => ?_, fun q hq => ?_⟩
  · obtain ⟨u, rfl⟩ := τ'.exists_act_eq p q (hp.trans hq.symm)
    rw [hb.map_act] at h
    exact ((τ'.act_eq_self_iff p u).2 ((τ.act_eq_self_iff (F p) u).1 h.symm)).symm
  · obtain ⟨p, rfl⟩ := τ'.surjective_proj x
    obtain ⟨u, hu⟩ := τ.exists_act_eq (F p) q ((hb.proj_map p).trans hq.symm)
    exact ⟨τ'.act p u, τ'.proj_act p u, (hb.map_act p u).trans hu⟩

/-- The fibre over `x` of the bundle of algebras: the functions `a` on the frames over `x` with
compact operators as values and with `a (p u) = u⁻¹ a(p) u`. -/
def fibre (τ : CompactOperatorBundle G X H P) (x : X) : Set (τ.proj ⁻¹' {x} → H →L[ℂ] H) :=
  {a | (∀ p, IsCompactOperator (a p)) ∧ ∀ (p q : τ.proj ⁻¹' {x}) (u : unitary (H →L[ℂ] H)),
    τ.act p.1 u = q.1 → a q = star (u : H →L[ℂ] H) * a p * u}

/-- A map of twistings identifies the algebra over the image of a point with that over the point. -/
theorem bijOn_comp_fibre (hb : IsBundleMap τ' τ f F) (x : X') :
    Set.BijOn (fun a p => a ⟨F p.1, (bijOn_fibre hb x).mapsTo p.2⟩) (fibre τ (f x))
      (fibre τ' x) := by
  have hF := bijOn_fibre hb x
  choose g hg hFg using fun q : τ.proj ⁻¹' {f x} => hF.surjOn q.2
  refine ⟨fun a ha => ⟨fun p => ha.1 _, fun p q u h => ha.2 _ _ u ?_⟩, fun a _ b _ h => ?_,
    fun b hb' => ⟨fun q => b ⟨g q, hg q⟩, ⟨fun q => hb'.1 _, fun p q u h => hb'.2 _ _ u ?_⟩, ?_⟩⟩
  · exact (hb.map_act p.1 u).symm.trans (congrArg F h)
  · funext q
    have h' := congrFun h ⟨g q, hg q⟩
    simpa only [hFg] using h'
  · refine hF.injOn ((τ'.proj_act _ u).trans (hg p)) (hg q) ?_
    rw [hb.map_act, hFg, h, hFg]
  · exact funext fun p => congrArg b (Subtype.ext (hF.injOn (hg _) p.2 (hFg _)))

/-- Over a homeomorphism a map of twistings has an inverse. -/
theorem exists_inverse (h : X' ≃ₜ X) (hb : IsBundleMap τ' τ h F) :
    ∃ e : P' ≃ₜ P, ⇑e = F ∧ IsBundleMap τ τ' h.symm e.symm := by
  have hF := hb.isOpenEmbedding h.isOpenEmbedding
  let e : P' ≃ₜ P := hF.isEmbedding.toHomeomorphOfSurjective (Set.range_eq_univ.1 (by
    rw [hb.range_eq, h.surjective.range_eq, Set.preimage_univ]))
  have he p : F (e.symm p) = p := e.apply_symm_apply p
  refine ⟨e, rfl, e.symm.continuous, fun p => ?_, fun p u => ?_, fun g p => ?_⟩
  · rw [← h.symm_apply_apply (τ'.proj _), ← hb.proj_map, he]
  · exact e.injective ((he _).trans ((congrArg (τ.act · u) (he p)).symm.trans
      (hb.map_act _ u).symm))
  · exact e.injective ((he _).trans ((congrArg (g • ·) (he p)).symm.trans (hb.map_smul g _).symm))

/-- The identity of the frames is a map over the identity of the space only. -/
theorem isBundleMap_id_iff (k : X → X) : IsBundleMap τ τ k id ↔ k = id := by
  refine ⟨fun hb => funext fun x => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := τ.surjective_proj x
    exact (hb.proj_map p).symm
  · rintro rfl
    exact ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Example. A map between trivial bundles is an equivariant map of the spaces with an invariant
function on the first one whose values are in the projective unitary group. -/
theorem isBundleMap_trivial_iff
    {F : (trivialProjectiveRep G H).Frames X' → (trivialProjectiveRep G H).Frames X} :
    IsBundleMap (trivialTwisting G X' H) (trivialTwisting G X H) f F ↔
      Continuous f ∧ (∀ (g : G) x, f (g • x) = g • f x) ∧
        ∃ a : X' → Frame H, Continuous a ∧ (∀ (g : G) x, a (g • x) = a x) ∧
          ∀ p, F p = (f p.1, mul (a p.1) p.2) := by
  constructor
  · intro hb
    let i (x : X') : (trivialProjectiveRep G H).Frames X' := (x, Frame.one)
    refine ⟨continuous_base hb, map_smul_base hb, fun x => (F (i x)).2, ?_, fun g x => ?_,
      fun p => ?_⟩
    · exact continuous_snd.comp (hb.continuous_map.comp (continuous_id.prodMk continuous_const))
    · have h := (congrArg F (smul_trivialTwisting g (i x))).symm.trans
        ((hb.map_smul g (i x)).trans (smul_trivialTwisting g (F (i x))))
      exact (congrArg Prod.snd h :)
    · obtain ⟨u, hu⟩ := Frame.exists_act_eq Frame.one p.2
      have h := (congrArg (fun ψ => F (p.1, ψ)) hu).symm.trans (hb.map_act (i p.1) u)
      refine h.trans (Prod.ext (hb.proj_map (i p.1)) ?_)
      exact congrArg (mul (F (i p.1)).2) hu
  · rintro ⟨hf, hfg, a, ha, hag, hF⟩
    refine ⟨?_, fun p => congrArg Prod.fst (hF p), fun p u => ?_, fun g p => ?_⟩
    · rw [funext hF]
      exact (hf.comp continuous_fst).prodMk (continuous_mul (ha.comp continuous_fst) continuous_snd)
    · rw [hF, hF]
      rfl
    · have h : (f (g • p.1), mul (a (g • p.1)) p.2) = (g • f p.1, mul (a p.1) p.2) :=
        Prod.ext (hfg g p.1) (congrArg (mul · p.2) (hag g p.1))
      exact (congrArg F (smul_trivialTwisting g p)).trans ((hF _).trans (h.trans
        ((smul_trivialTwisting g _).symm.trans (congrArg (g • ·) (hF p).symm))))

/-- Non-example. The right translation of the frames by a unitary operator is a map of twistings
only if the operator is a scalar. -/
theorem isBundleMap_act_iff [Nonempty P] (u : unitary (H →L[ℂ] H)) :
    IsBundleMap τ τ id (fun p => τ.act p u) ↔
      ∃ z : ℂ, (u : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) := by
  refine ⟨fun hb => exists_eq_smul_one u fun v => ?_, fun h => ?_⟩
  · obtain ⟨p⟩ := ‹Nonempty P›
    refine (τ.act_eq_act_iff p _ _).1 ?_
    rw [← τ.act_mul, ← τ.act_mul]
    exact hb.map_act p v
  · rw [show (fun p => τ.act p u) = id from funext fun p => (τ.act_eq_self_iff p u).2 h]
    exact (isBundleMap_id_iff id).2 rfl

/-- Non-example. Over a point the trivial twisting has no map to that of the Pauli matrices. -/
theorem not_isBundleMap_pauli (X : Type*) [TopologicalSpace X] [Unique X]
    [MulAction (ℤˣ × ℤˣ) X] [ContinuousSMul (ℤˣ × ℤˣ) X]
    (F : (trivialProjectiveRep (ℤˣ × ℤˣ) (EuclideanSpace ℂ (Fin 2))).Frames X →
      pauliProjectiveRep.Frames X) :
    ¬ IsBundleMap (trivialTwisting (ℤˣ × ℤˣ) X (EuclideanSpace ℂ (Fin 2))) (pauliTwisting X) id F :=
  fun hb => by
    let p : (trivialProjectiveRep (ℤˣ × ℤˣ) (EuclideanSpace ℂ (Fin 2))).Frames X :=
      (default, Frame.one)
    refine not_exists_smul_eq_pauliTwisting_act X (F p) ⟨1, fun g => ?_⟩
    rw [← hb.map_smul, MonoidHom.one_apply, (pauliTwisting X).act_one, smul_trivialTwisting]
    exact congrArg F (Prod.ext (Subsingleton.elim _ _) rfl)

end KTheory.BundleMapSanity

end
