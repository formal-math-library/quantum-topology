/-
Vectors of the vacuum circle of a finite net that are cyclic for two arcs.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCorner
import Canon.Lemmas.ConformalNet.Dual.CircleStandard
import Canon.Lemmas.ConformalNet.FiniteSummands
import Canon.Lemmas.ConformalNet.ProperlyInfinite
import Canon.Lemmas.VonNeumann.CyclicSeparatingVector
import Canon.Lemmas.VonNeumann.StandardForm.SeparableSpace

/-!
# Vectors cyclic for two arcs

The vacuum space of a conformal net is separable. The arcs of an irreducible net are scalar, and
then the space is a line, or properly infinite, and then the vectors cyclic for an arc form a
dense `Gδ` set. So some vector is cyclic for any two arcs; for a finite net one adds such vectors
of the summands.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.separableSpace`: the vacuum space is separable.
* `ConformalNet.Net.CircleRep.IsVacuum.exists_cyclic`: a vector cyclic for two given arcs.
-/

open Set TopologicalSpace VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net}

namespace CircleRep

variable {C : CircleRep A}

/-- The vacuum space of a conformal net is separable. -/
theorem IsVacuum.separableSpace (hC : C.IsVacuum) (hA : A.IsConformal) :
    SeparableSpace C.space := by
  obtain ⟨S, U, -, -⟩ := hC
  have := hA.separable upperHalf
  have := S.separableSpace
  exact U.surjective.denseRange.separableSpace U.continuous

/-- For an irreducible net some vector of the vacuum space is cyclic for two given arcs. -/
theorem IsVacuum.exists_cyclic_of_isIrreducible (hC : C.IsVacuum) (hA : A.IsConformal)
    (hirr : A.IsIrreducible) {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4) :
    ∃ Ω : C.space,
      Dense ((fun z : C.space →L[ℂ] C.space => z Ω) '' (C.algebra J hJ : Set _)) ∧
      Dense ((fun z : C.space →L[ℂ] C.space => z Ω) '' (C.algebra K hK : Set _)) := by
  have := hC.separableSpace hA
  rcases hA.forall_scalar_or_exists_two_isometries hirr upperHalf with
    h | ⟨s, hs, t, ht, h₁, h₂, h₃⟩
  · obtain ⟨S, U, -, -⟩ := hC
    have := hA.separable upperHalf
    obtain ⟨ξ, -, hξ⟩ := S.exists_isCyclicSeparating
    have key : ∀ {L : Interval} (hL : L.hi - L.lo < 4),
        Dense ((fun z : C.space →L[ℂ] C.space => z (U ξ)) '' (C.algebra L hL : Set _)) := by
      intro L hL
      refine (U.surjective.denseRange.dense_image U.continuous hξ.dense).mono ?_
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
      obtain ⟨c, hc⟩ := h x x.2
      refine ⟨c • 1, (C.algebra L hL).toStarSubalgebra.smul_mem (one_mem _) c, ?_⟩
      show c • U ξ = U (S.rep x ξ)
      rw [show x = c • (1 : (A.alg upperHalf).Elements) from Subtype.ext hc, _root_.map_smul,
        _root_.map_one]
      exact (map_smul U c ξ).symm
    exact ⟨U ξ, key hJ, key hK⟩
  · let φ : ∀ L : Interval, (A.alg upperHalf).Elements → (A.alg L).Elements :=
      fun L => A.map (Interval.affine upperHalf L)
    have key : ∀ {L : Interval} (hL : L.hi - L.lo < 4),
        Dense {v | Dense ((fun z : C.space →L[ℂ] C.space => z v) '' (C.algebra L hL : Set _))} :=
      fun {L} hL => by
      let a : (A.alg upperHalf).Elements := ⟨s, hs⟩
      let b : (A.alg upperHalf).Elements := ⟨t, ht⟩
      refine dense_setOf_cyclic _ (s := C.act L hL (φ L a)) (t := C.act L hL (φ L b))
        (C.act_mem_algebra L hL _) (C.act_mem_algebra L hL _) ?_ ?_ ?_
      · rw [← StarHomClass.map_star, ← A.map_star, ← _root_.map_mul,
          ← A.map_mul _ (Interval.isPreserving_affine upperHalf L),
          show star a * a = 1 from Subtype.ext h₁, A.map_one, _root_.map_one]
      · rw [← StarHomClass.map_star, ← A.map_star, ← _root_.map_mul,
          ← A.map_mul _ (Interval.isPreserving_affine upperHalf L),
          show star b * b = 1 from Subtype.ext h₂, A.map_one, _root_.map_one]
      · rw [← StarHomClass.map_star, ← A.map_star, ← _root_.map_mul,
          ← A.map_mul _ (Interval.isPreserving_affine upperHalf L),
          show star a * b = 0 from Subtype.ext h₃, _root_.map_zero, _root_.map_zero]
    exact ((key hJ).inter_of_Gδ (C.algebra J hJ).isGδ_setOf_cyclic
      (C.algebra K hK).isGδ_setOf_cyclic (key hK)).nonempty

/-- A vector whose parts are cyclic for an arc in the summands is cyclic for the arc. -/
theorem dense_of_corners {n : ℕ} {P : Fin n → CentralFamily A} {L : Interval}
    (hL : L.hi - L.lo < 4) {ω : ∀ i, fixedSpace (C.projAct (P i))} {Ψ : C.space}
    (hω : ∀ i, Dense ((fun z : (C.corner (P i)).space →L[ℂ] (C.corner (P i)).space => z (ω i)) ''
      ((C.corner (P i)).algebra L hL : Set _)))
    (hΨ : ∀ i, C.projAct (P i) Ψ = ω i) (hsum : ∀ v, ∑ i, C.projAct (P i) v = v) :
    Dense ((fun z : C.space →L[ℂ] C.space => z Ψ) '' (C.algebra L hL : Set _)) := by
  let F : (A.alg L).Elements →ₗ[ℂ] C.space :=
    { toFun := fun x => C.act L hL x Ψ
      map_add' := fun x y => by rw [_root_.map_add, add_apply]
      map_smul' := fun c x => by rw [_root_.map_smul, smul_apply, RingHom.id_apply] }
  intro v
  have hv : v ∈ (LinearMap.range F).topologicalClosure := by
    rw [← hsum v]
    refine Submodule.sum_mem _ fun i _ => ?_
    suffices h : ∀ w : fixedSpace (C.projAct (P i)),
        (w : C.space) ∈ (LinearMap.range F).topologicalClosure from
      h ⟨C.projAct (P i) v, (mem_fixedSpace _).2 (by
        rw [← mul_apply_eq_comp, (C.isStarProjection_projAct (P i)).isIdempotentElem.eq])⟩
    refine fun w => (hω i).induction
      (P := fun w : fixedSpace (C.projAct (P i)) =>
        (w : C.space) ∈ (LinearMap.range F).topologicalClosure) ?_
      ((Submodule.isClosed_topologicalClosure _).preimage continuous_subtype_val) w
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hz
    obtain ⟨x, rfl⟩ := (P i).projection_surjective L y
    refine Submodule.le_topologicalClosure _ ⟨x * (P i).proj L, ?_⟩
    show C.act L hL (x * (P i).proj L) Ψ =
      C.act L hL ((P i).extend L ((P i).projection L x)) (ω i).1
    rw [C.act_extend_projection (P i) hL, _root_.map_mul, C.act_proj (P i) hL, mul_apply_eq_comp,
      hΨ]
  refine closure_mono ?_ hv
  rintro _ ⟨x, rfl⟩
  exact ⟨_, C.act_mem_algebra L hL x, rfl⟩

/-- **For a finite conformal net some vector of the vacuum space is cyclic for two given arcs.** -/
theorem IsVacuum.exists_cyclic (hC : C.IsVacuum) (hA : A.IsConformal) (hf : A.IsFinite)
    {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4) :
    ∃ Ω : C.space,
      Dense ((fun z : C.space →L[ℂ] C.space => z Ω) '' (C.algebra J hJ : Set _)) ∧
      Dense ((fun z : C.space →L[ℂ] C.space => z Ω) '' (C.algebra K hK : Set _)) := by
  obtain ⟨n, P, hμ, ho, hone⟩ := hf.exists_centralFamily
  choose Ω hΩJ hΩK using fun i => (hC.corner (P i)).exists_cyclic_of_isIrreducible
    ((P i).isConformal_summand hA) (hμ i).2 hJ hK
  have hp : ∀ i j, i ≠ j → ∀ v, C.projAct (P i) (C.projAct (P j) v) = 0 := fun i j hij v => by
    rw [← mul_apply_eq_comp, projAct, projAct, ← _root_.map_mul, ho i j hij, _root_.map_zero,
      zero_apply]
  have hsum : ∀ v, ∑ i, C.projAct (P i) v = v := fun v => by
    rw [← sum_apply]
    show (∑ i, C.act upperHalf upperHalf_length ((P i).proj upperHalf)) v = v
    rw [← map_sum, hone, _root_.map_one, one_apply_eq_self]
  let ω : ∀ i, fixedSpace (C.projAct (P i)) := Ω
  have hΩ : ∀ i, C.projAct (P i) (∑ k, (ω k : C.space)) = ω i := fun i => by
    rw [map_sum, Finset.sum_eq_single i (fun k _ hki => ?_) fun h => absurd (Finset.mem_univ i) h]
    · exact (mem_fixedSpace _).1 (ω i).2
    · rw [← (mem_fixedSpace _).1 (ω k).2]
      exact hp i k hki.symm _
  exact ⟨∑ k, (ω k : C.space), dense_of_corners hJ hΩJ hΩ hsum,
    dense_of_corners hK hΩK hΩ hsum⟩

end CircleRep

end Net

end ConformalNet
