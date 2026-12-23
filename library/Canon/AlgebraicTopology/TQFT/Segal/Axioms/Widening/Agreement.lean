import Canon.AlgebraicTopology.TQFT.Segal.Axioms
import Mathlib.Analysis.InnerProductSpace.Trace


open Set Manifold
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

universe u w

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace SegalTraceAgreement


section Trace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem sum_coord_eq_trace {κ : Type*} [Fintype κ] (b : Module.Basis κ ℂ V) (f : V →ₗ[ℂ] V) :
    ∑ i, b.coord i (f (b i)) = LinearMap.trace ℂ V f := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b f, Matrix.trace]
  simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply]

theorem coord_eq_inner {ι : Type*} [Fintype ι] (v : HilbertBasis ι ℂ V) (i : ι) (x : V) :
    v.toOrthonormalBasis.toBasis.coord i x = ⟪v i, x⟫_ℂ := by
  rw [Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, HilbertBasis.coe_toOrthonormalBasis]

theorem sum_coord_eq_trace_eq_sum_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis κ ℂ V) (v : HilbertBasis ι ℂ V) (f : V →ₗ[ℂ] V) :
    ∑ i, b.coord i (f (b i)) = LinearMap.trace ℂ V f ∧
      LinearMap.trace ℂ V f = ∑ i, ⟪v i, f (v i)⟫_ℂ := by
  refine ⟨sum_coord_eq_trace b f, ?_⟩
  rw [LinearMap.trace_eq_sum_inner f v.toOrthonormalBasis, HilbertBasis.coe_toOrthonormalBasis]

theorem finite_of_hilbertBasis [FiniteDimensional ℂ V] {ι : Type*} (v : HilbertBasis ι ℂ V) :
    Finite ι :=
  v.orthonormal.linearIndependent.finite_of_isNoetherian

end Trace

section TraceUniverse

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem forall_hasSum_inner_iff (f : V →L[ℂ] V) (z : ℂ) :
    (∀ {ι : Type w} (v : HilbertBasis ι ℂ V), HasSum (fun i => ⟪v i, f (v i)⟫_ℂ) z) ↔
      z = LinearMap.trace ℂ V f.toLinearMap := by
  have := FiniteDimensional.complete ℂ V
  constructor
  · intro h
    let b := (stdOrthonormalBasis ℂ V).reindex Equiv.ulift.symm
    refine (h b.toHilbertBasis).unique ?_
    rw [LinearMap.trace_eq_sum_inner _ b, OrthonormalBasis.coe_toHilbertBasis]
    exact hasSum_fintype _
  · rintro rfl ι v
    have := finite_of_hilbertBasis v
    let _ := Fintype.ofFinite ι
    rw [LinearMap.trace_eq_sum_inner _ v.toOrthonormalBasis, HilbertBasis.coe_toOrthonormalBasis]
    exact hasSum_fintype _

theorem forall_eq_sum_coord_iff (f : V →ₗ[ℂ] V) (z : ℂ) :
    (∀ {κ : Type w} [Fintype κ] (b : Module.Basis κ ℂ V), z = ∑ i, b.coord i (f (b i))) ↔
      z = LinearMap.trace ℂ V f := by
  constructor
  · intro h
    rw [h ((Module.finBasis ℂ V).reindex Equiv.ulift.symm), sum_coord_eq_trace]
  · rintro rfl κ _ b
    rw [sum_coord_eq_trace]

end TraceUniverse


variable {d : ℕ} {B : BordismStructure.{u} d}

def PrintedTraceAxiom (A : SegalAmplitudes.{u, w} B) (R : B.bulk.Restriction) : Prop :=
  ∀ {X Y : ClosedStarManifold B.slice} (hY : IsEmpty Y.carrier) (M : StarCobordism B X X)
    (M' : StarCobordism B Y Y), M.IsSelfGluing R M' → ∀ {κ : Type w} [Fintype κ]
    (b : Module.Basis κ ℂ (A.hilbertSpace X)),
    A.partitionFunction hY M' = ∑ i, b.coord i (A.amplitude M (b i))

theorem sum_coord_amplitude_eq_trace_eq_sum_inner (A : SegalAmplitudes.{u, w} B)
    {X : ClosedStarManifold B.slice} (M : StarCobordism B X X) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (b : Module.Basis κ ℂ (A.hilbertSpace X))
    (v : HilbertBasis ι ℂ (A.hilbertSpace X)) :
    ∑ i, b.coord i (A.amplitude M (b i)) = LinearMap.trace ℂ _ (A.amplitude M).toLinearMap ∧
      LinearMap.trace ℂ _ (A.amplitude M).toLinearMap = ∑ i, ⟪v i, A.amplitude M (v i)⟫_ℂ :=
  sum_coord_eq_trace_eq_sum_inner b v (A.amplitude M).toLinearMap

theorem traceAxiom_conclusion_iff (A : SegalAmplitudes.{u, w} B)
    {X Y : ClosedStarManifold B.slice} (hY : IsEmpty Y.carrier) (M : StarCobordism B X X)
    (M' : StarCobordism B Y Y) [FiniteDimensional ℂ (A.hilbertSpace X)] :
    (∀ {ι : Type w} (v : HilbertBasis ι ℂ (A.hilbertSpace X)),
      HasSum (fun i => ⟪v i, A.amplitude M (v i)⟫_ℂ) (A.partitionFunction hY M')) ↔
      A.partitionFunction hY M' = LinearMap.trace ℂ _ (A.amplitude M).toLinearMap :=
  forall_hasSum_inner_iff _ _

theorem traceAxiom_conclusion_iff_printed (A : SegalAmplitudes.{u, w} B)
    {X Y : ClosedStarManifold B.slice} (hY : IsEmpty Y.carrier) (M : StarCobordism B X X)
    (M' : StarCobordism B Y Y) [FiniteDimensional ℂ (A.hilbertSpace X)] :
    (∀ {ι : Type w} (v : HilbertBasis ι ℂ (A.hilbertSpace X)),
      HasSum (fun i => ⟪v i, A.amplitude M (v i)⟫_ℂ) (A.partitionFunction hY M')) ↔
      ∀ {κ : Type w} [Fintype κ] (b : Module.Basis κ ℂ (A.hilbertSpace X)),
        A.partitionFunction hY M' = ∑ i, b.coord i (A.amplitude M (b i)) :=
  (traceAxiom_conclusion_iff A hY M M').trans
    (forall_eq_sum_coord_iff (A.amplitude M).toLinearMap _).symm

theorem traceAxiom_iff_forall_eq_trace (A : SegalAmplitudes.{u, w} B) (R : B.bulk.Restriction)
    [∀ X, FiniteDimensional ℂ (A.hilbertSpace X)] :
    A.TraceAxiom R ↔ ∀ {X Y : ClosedStarManifold B.slice} (hY : IsEmpty Y.carrier)
      (M : StarCobordism B X X) (M' : StarCobordism B Y Y), M.IsSelfGluing R M' →
        A.partitionFunction hY M' = LinearMap.trace ℂ _ (A.amplitude M).toLinearMap :=
  ⟨fun h _ _ hY M M' hg => (traceAxiom_conclusion_iff A hY M M').1 (h hY M M' hg),
    fun h _ _ hY M M' hg => (traceAxiom_conclusion_iff A hY M M').2 (h hY M M' hg)⟩

theorem traceAxiom_iff_printedTraceAxiom (A : SegalAmplitudes.{u, w} B)
    (R : B.bulk.Restriction) [∀ X, FiniteDimensional ℂ (A.hilbertSpace X)] :
    A.TraceAxiom R ↔ PrintedTraceAxiom A R :=
  ⟨fun h _ _ hY M M' hg => (traceAxiom_conclusion_iff_printed A hY M M').1 (h hY M M' hg),
    fun h _ _ hY M M' hg => (traceAxiom_conclusion_iff_printed A hY M M').2 (h hY M M' hg)⟩


def SelfGluingRel {X : ClosedStarManifold B.slice} (M : StarCobordism B X X) (x x' : M.W) :
    Prop :=
  ∃ y, x = M.inclIn y ∧ x' = M.inclOut y

abbrev GluedSpace {X : ClosedStarManifold B.slice} (M : StarCobordism B X X) : Type u :=
  Quot (SelfGluingRel M)

theorem eqvGen_selfGluingRel_iff {X : ClosedStarManifold B.slice} (M : StarCobordism B X X)
    (x x' : M.W) :
    Relation.EqvGen (SelfGluingRel M) x x' ↔
      x = x' ∨ SelfGluingRel M x x' ∨ SelfGluingRel M x' x := by
  have hin := M.isSmoothEmbedding_inclIn.isEmbedding.injective
  have hout := M.isSmoothEmbedding_inclOut.isEmbedding.injective
  have hdis : ∀ y y', M.inclIn y ≠ M.inclOut y' := fun y y' h =>
    Set.disjoint_left.1 M.disjoint_range ⟨y, rfl⟩ ⟨y', h.symm⟩
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Or.inr (Or.inl hab)
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨y, ha, hb⟩ | ⟨y, hb, ha⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨y', hb', hc⟩ | ⟨y', hc, hb'⟩
        · exact Or.inr (Or.inl ⟨y, ha, hb⟩)
        · exact absurd (hb.symm.trans hb') (hdis y' y).symm
        · obtain rfl := hout (hb.symm.trans hb')
          exact Or.inl (ha.trans hc.symm)
      · rcases ih2 with rfl | ⟨y', hb', hc⟩ | ⟨y', hc, hb'⟩
        · exact Or.inr (Or.inr ⟨y, hb, ha⟩)
        · obtain rfl := hin (hb.symm.trans hb')
          exact Or.inl (ha.trans hc.symm)
        · exact absurd (hb.symm.trans hb') (hdis y y')
  · rintro (rfl | h | h)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)

theorem identification_iff_eqvGen {X : ClosedStarManifold B.slice} {Z : Type*}
    (M : StarCobordism B X X) (j : M.W → Z) (hj : j ∘ M.inclIn = j ∘ M.inclOut) :
    (∀ x x', j x = j x' → x = x' ∨
      ∃ y, (x = M.inclIn y ∧ x' = M.inclOut y) ∨ (x = M.inclOut y ∧ x' = M.inclIn y)) ↔
      ∀ x x', j x = j x' ↔ Relation.EqvGen (SelfGluingRel M) x x' := by
  constructor
  · intro h x x'
    refine ⟨fun hx => (eqvGen_selfGluingRel_iff M x x').2 ?_, fun hx => ?_⟩
    · rcases h x x' hx with rfl | ⟨y, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨y, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨y, h2, h1⟩)
    · rcases (eqvGen_selfGluingRel_iff M x x').1 hx with rfl | ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
      · rfl
      · exact congrFun hj y
      · exact (congrFun hj y).symm
  · intro h x x' hx
    rcases (eqvGen_selfGluingRel_iff M x x').1 ((h x x').1 hx) with
      rfl | ⟨y, h1, h2⟩ | ⟨y, h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, Or.inl ⟨h1, h2⟩⟩
    · exact Or.inr ⟨y, Or.inr ⟨h2, h1⟩⟩

theorem exists_isQuotientMap_of_isSelfGluing {R : B.bulk.Restriction}
    {X Y : ClosedStarManifold B.slice} {M : StarCobordism B X X} {M' : StarCobordism B Y Y}
    (h : M.IsSelfGluing R M') :
    ∃ j : M.W → M'.W, ContMDiff (𝓑 d) (𝓑 d) ∞ j ∧
      (∀ x, Function.Injective (mfderiv (𝓑 d) (𝓑 d) j x)) ∧ R.Restricts M.str M'.str j ∧
      Topology.IsQuotientMap j ∧
      ∀ x x', j x = j x' ↔ Relation.EqvGen (SelfGluingRel M) x x' := by
  obtain ⟨j, hs, hd, hR, hsurj, hcomp, hid⟩ := h
  exact ⟨j, hs, hd, hR, .of_surjective_continuous hsurj hs.continuous,
    (identification_iff_eqvGen M j hcomp).1 hid⟩

theorem isSelfGluing_iff_exists_homeomorph (R : B.bulk.Restriction)
    {X Y : ClosedStarManifold B.slice} (M : StarCobordism B X X) (M' : StarCobordism B Y Y) :
    M.IsSelfGluing R M' ↔ ∃ j : M.W → M'.W, ContMDiff (𝓑 d) (𝓑 d) ∞ j ∧
      (∀ x, Function.Injective (mfderiv (𝓑 d) (𝓑 d) j x)) ∧ R.Restricts M.str M'.str j ∧
      ∃ e : GluedSpace M ≃ₜ M'.W, ∀ x, e (Quot.mk _ x) = j x := by
  constructor
  · rintro ⟨j, hs, hd, hR, hsurj, hcomp, hid⟩
    have hker := (identification_iff_eqvGen M j hcomp).1 hid
    let f : GluedSpace M → M'.W := Quot.lift j fun a b ⟨y, ha, hb⟩ => by
      rw [ha, hb]
      exact congrFun hcomp y
    have hf : Function.Bijective f := by
      refine ⟨fun p q hpq => ?_, fun z => ?_⟩
      · induction p using Quot.ind
        induction q using Quot.ind
        exact Quot.eqvGen_sound ((hker _ _).1 hpq)
      · obtain ⟨x, rfl⟩ := hsurj z
        exact ⟨Quot.mk _ x, rfl⟩
    have hfc : Continuous (Equiv.ofBijective f hf) := continuous_quot_lift _ hs.continuous
    exact ⟨j, hs, hd, hR, hfc.homeoOfEquivCompactToT2, fun _ => rfl⟩
  · rintro ⟨j, hs, hd, hR, e, he⟩
    have hcomp : j ∘ M.inclIn = j ∘ M.inclOut := funext fun y => by
      simp only [Function.comp_apply, ← he]
      exact congrArg e (Quot.sound ⟨y, rfl, rfl⟩)
    refine ⟨j, hs, hd, hR, fun z => ?_, hcomp, (identification_iff_eqvGen M j hcomp).2 ?_⟩
    · obtain ⟨p, rfl⟩ := e.surjective z
      induction p using Quot.ind with
      | mk x => exact ⟨x, (he x).symm⟩
    · intro x x'
      rw [← he, ← he]
      exact ⟨fun hx => Quot.eqvGen_exact (e.injective hx),
        fun hx => congrArg e (Quot.eqvGen_sound hx)⟩

end SegalTraceAgreement
