/-
The reduced skein algebra of a marked surface of the second model as an Ore factor.
-/
import Canon.Lemmas.Algebra.OreFactorTops
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra.Reduced.Proofs

/-!
# The reduced skein algebra with a boundary is an Ore factor

The trace of an ear free triangulation sends the normal links of the colourings without a chain
to elements with distinct top flat exponents in a quantum torus.  So the reduced skein algebra
over `R` is free, and over a field it embeds into the quantum torus.

## Main statements

* `Skein.MarkedBridge.isOreFactor_reducedSkeinAlgebra`.
-/

noncomputable section

open Metric
open Canon Canon.Skein Canon.MarkedSurface

universe u

namespace Skein.MarkedBridge

open Canon.TriangleGluing

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K] [Algebra R K]

/-- The reduced skein algebra of a triangulated surface is an Ore factor. -/
theorem isOreFactor_of_triangulation {S : Canon.MarkedSurface} [ConnectedSpace S.carrier]
    (hS : S.BoundaryMarked) (hSp : S.IsPuncturedBordered) (T : IdealTriangulation S)
    (hG : T.gluing.HasNoEar) (hRK : Function.Injective (algebraMap R K)) (A : Rˣ) :
    Algebra.IsOreFactor R K (S.ReducedSkeinAlgebra R A) := by
  classical
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R K (A⁻¹ : Rˣ)) two_pos
  have hz0 : z ≠ 0 := fun h =>
    ((A⁻¹).isUnit.map (algebraMap R K)).ne_zero (by rw [← hz, h, zero_pow two_ne_zero])
  let ω : Kˣ := Units.mk0 z hz0
  have hω : ω ^ (-2 : ℤ) = Units.map (algebraMap R K : R →* K) A := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv,
      ← map_inv]
    exact Units.ext hz
  obtain ⟨g, hg⟩ := QuantumTrace.exists_isQuantumTrace (R := K) (ω := ω) T
  obtain ⟨f, hf⟩ := hg.exists_hasTraceTops
    (fun _ hP U h hh γ => IdealTriangulation.exists_value_eq_smul_monomial_endEdge hP U h hh γ)
    hG (algebraMap R K) hω
  let e := BasedQuantumTorus.basis ω T.gluing.skewAdjacency
  have hback : ∀ α h, HasReturningArc α → f (MarkedSkeinAlgebra.mk R A α h) = 0 :=
    fun α h hα => hf.eq_zero α h (hα.stated_mk_eq_zero h)
  have hsp := exists_mem_span_normal T (algebraMap R K) f hf.map_smul hback
  have hnn : ∀ a y, e.repr (f a) y ≠ 0 → T.gluing.IsFirstNonneg y := by
    intro a
    obtain ⟨a', ha', hfa, -⟩ := hsp a
    rw [← hfa]
    clear hfa
    induction ha' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, h, c, hp, hn, rfl⟩ := hx
      exact hf.isFirstNonneg α h c hp hn
    | zero => simp
    | add x x' _ _ hx hx' =>
      intro y hy
      rw [map_add, map_add, Finsupp.add_apply] at hy
      rcases ne_or_eq (e.repr (f x) y) 0 with h | h
      exacts [hx y h, hx' y (by rwa [h, zero_add] at hy)]
    | smul r x _ hx =>
      intro y hy
      rw [hf.map_smul, map_smul, Finsupp.smul_apply] at hy
      exact hx y (right_ne_zero_of_smul hy)
  -- the flat part of the trace on the reduced algebra
  let g₀ : S.MarkedSkeinAlgebra R A →+* T.gluing.ChekhovFockAlgebra ω :=
    { toFun := fun a => flatPart T.gluing ω (f a)
      map_zero' := by simp
      map_add' := fun a a' => by simp
      map_one' := by simp [flatPart_one]
      map_mul' := fun a a' => by rw [map_mul, flatPart_mul _ _ (hnn a) (hnn a')] }
  have hg₀ : ∀ ⦃a a'⦄, S.reducedRelation R A a a' → g₀ a = g₀ a' := by
    rintro a a' ⟨α, h, hα, rfl, rfl⟩
    rw [map_zero]
    refine e.repr.injective ?_
    rw [show g₀ (MarkedSkeinAlgebra.mk R A α h) =
      flatPart T.gluing ω (f (MarkedSkeinAlgebra.mk R A α h)) from rfl, repr_flatPart, map_zero]
    refine Finsupp.ext fun y => ?_
    rw [Finsupp.filter_apply, Finsupp.zero_apply, ite_eq_right_iff]
    exact fun hy => by_contra fun hne => not_isFlat_of_hasBoundaryParallelArc (h := h) hG f
      hf.map_smul hback hf.not_isFlat hα hne hy
  let Ψ : S.ReducedSkeinAlgebra R A →+* T.gluing.ChekhovFockAlgebra ω := RingQuot.lift ⟨g₀, hg₀⟩
  have hq : ∀ a, Ψ (S.toReducedSkeinAlgebra R A a) = flatPart T.gluing ω (f a) := fun a => by
    change RingQuot.lift ⟨g₀, hg₀⟩ ((RingQuot.mkAlgHom R (S.reducedRelation R A) :
      S.MarkedSkeinAlgebra R A →+* _) a) = _
    rw [RingQuot.mkAlgHom_coe]
    exact RingQuot.lift_mkRingHom_apply g₀ hg₀ a
  have hΨ : ∀ (r : R) a, Ψ (r • a) = algebraMap R K r • Ψ a := fun r a => by
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (S.reducedRelation R A) a
    change Ψ (r • S.toReducedSkeinAlgebra R A a) = _ • Ψ (S.toReducedSkeinAlgebra R A a)
    rw [← map_smul, hq, hq, hf.map_smul, flatPart_smul]
  -- one normal link for each colouring without chain
  let ι := {c // c ∈ T.gluing.reducedColourings}
  have hex : ∀ c : ι, ∃ α, S.IsLink α ∧ α.toTangle.IsPositivelyOrdered ∧
      T.IsNormalWithColour α.toTangle c.1 := fun c => T.exists_isLink_isNormalWithColour c.1 c.2.1
  choose α hα hord hnorm using hex
  let b : ι → S.ReducedSkeinAlgebra R A := fun c =>
    S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A (α c) (hα c))
  let H : ι → Fin T.numFaces × Fin 3 → ℕ := fun c => (exists_isHug hG c.2.1 c.2.2).choose
  have hH : ∀ c : ι, T.gluing.IsHug c.1 (H c) := fun c =>
    (exists_isHug hG c.2.1 c.2.2).choose_spec
  have hspan : Submodule.span R (Set.range b) = ⊤ := by
    refine top_le_iff.1 fun a _ => ?_
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (S.reducedRelation R A) a
    change S.toReducedSkeinAlgebra R A a ∈ _
    obtain ⟨a', ha', -, hqa⟩ := hsp a
    rw [← hqa]
    clear hqa
    induction ha' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, h, c, hp, hn, rfl⟩ := hx
      by_cases hch : T.gluing.HasBoundaryChain c
      · rw [toReduced_mk_eq_zero_of_hasBoundaryChain h hn hS hp hch]
        exact zero_mem _
      · refine Submodule.subset_span ⟨⟨c, hn.isCornerData, hch⟩, ?_⟩
        exact congrArg (S.toReducedSkeinAlgebra R A)
          (mk_eq_of_isNormalWithColour hSp _ h (hord _) hp (hnorm _) hn)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  have hmul : ∀ y y', e y * e y' =
      ((ω ^ (y ⬝ᵥ T.gluing.skewAdjacency.mulVec y') : Kˣ) : K) • e (y + y') := fun y y' => by
    simp only [e, BasedQuantumTorus.basis_apply, BasedQuantumTorus.monomial_mul_monomial]
  refine Algebra.IsOreFactor.of_repr_top hRK
    (S.reducedSkeinAlgebra_finiteType_and_ore_proved hS R A).1 e _ hmul (fun _ _ => Units.ne_zero _)
    (AddMonoidHom.id _) Function.injective_id Ψ hΨ b hspan
    (fun c => T.gluing.signedExponent c.1 (H c))
    (fun c c' he => Subtype.ext ((hH c).eq_of_signedExponent_eq hG (hH c') c.2.1 c'.2.1 he))
    (fun c => ?_) fun c y hy => ?_
  · rw [hq, repr_flatPart,
      Finsupp.filter_apply_pos _ _ fun k hk => (hH c).corner_signedExponent hG c.2.1 hk]
    exact (hf.signedTop _ _ c.1 (H c) (hord c) (hnorm c) (hH c)).1
  · rw [hq, repr_flatPart, Finsupp.filter_apply] at hy
    obtain ⟨hflat, hne⟩ := ite_ne_right_iff.1 hy
    exact (hf.signedTop _ _ c.1 (H c) (hord c) (hnorm c) (hH c)).2 y hne hflat

/-- **The reduced skein algebra of a connected surface with boundary is an Ore factor.** -/
theorem isOreFactor_reducedSkeinAlgebra (S : Canon.MarkedSurface) [ConnectedSpace S.carrier]
    (hS : S.BoundaryMarked) (hb : S.boundary.Nonempty) (hRK : Function.Injective (algebraMap R K))
    (A : Rˣ) : Algebra.IsOreFactor R K (S.ReducedSkeinAlgebra R A) := by
  obtain ⟨S', hc, hS', hS'b, incl, proj, hproj⟩ :=
    S.exists_punctured_bordered_retraction hS (.inr hb) R A
  refine Algebra.IsOreFactor.retract ?_ incl proj hproj
  rcases hS'.exists_hasNoEar_or_disc hS'b with ⟨T, hG⟩ | hd
  · exact isOreFactor_of_triangulation hS'b hS' T hG hRK A
  · exact Algebra.IsOreFactor.base.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId R _)
      (bijective_algebraMap_reducedSkeinAlgebra_of_disc R A hd hS'b))

end Skein.MarkedBridge
