/-
Tests of Banach Lie groups.
-/
import Canon.FurtherTheory.BanachLieGroup
import Canon.FurtherTheory.BanachLoopGroup
import Canon.Lemmas.FurtherTheory.BanachLieGroup.SmoothChart
import Canon.Lemmas.Gauge.MaurerCartanSmooth
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Manifold.TranslationAtOne
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units

/-!
# Tests of Banach Lie groups

The units of a Banach algebra `A`, such as the general linear group of a Banach space, are a Banach
Lie group with the Lie algebra `A`, whose bracket is the commutator, and the maps of a circle to a
compact Lie group are one.  So is the additive group of a Banach space in every smooth chart.  Every
Banach Lie group is a Hausdorff space and a Baire space without small subgroups, its product has the
sum as derivative at the unit, and its left Maurer–Cartan form is smooth.  So an infinite torus is
none.  Only discrete groups are modelled on the zero space, and no countable group on another.
-/

namespace FurtherTheory.BanachLieGroupSanity

open Function Topology
open scoped Manifold ContDiff

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

instance (L : BanachLieGroup V) : Group L.carrier := L.group

instance (L : BanachLieGroup V) : TopologicalSpace L.carrier := L.topologicalSpace

instance (L : BanachLieGroup V) : ChartedSpace V L.carrier := L.chartedSpace

instance (L : BanachLieGroup V) : LieGroup 𝓘(ℝ, V) ∞ L.carrier := L.lieGroup

/-- Every Banach Lie group is Hausdorff. -/
theorem t2Space (L : BanachLieGroup V) : T2Space L.carrier := by
  have : IsTopologicalGroup L.carrier := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
  have : T1Space L.carrier := ChartedSpace.t1Space V L.carrier
  infer_instance

/-- Every Banach Lie group is a Baire space. -/
theorem baireSpace (L : BanachLieGroup V) : BaireSpace L.carrier := by
  refine ⟨fun f ho hd => dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_⟩
  let φ := chartAt V x
  have : BaireSpace φ.target := φ.open_target.baireSpace
  have : BaireSpace φ.source := φ.toHomeomorphSourceTarget.symm.baireSpace
  have h := dense_iInter_of_isOpen_nat (fun n => (ho n).preimage continuous_subtype_val)
    fun n => (hd n).preimage φ.open_source.isOpenMap_subtype_val
  obtain ⟨y, hy, hf⟩ := h.inter_open_nonempty _ (hU.preimage continuous_subtype_val)
    ⟨⟨x, mem_chart_source V x⟩, hx⟩
  exact ⟨y, hy, Set.mem_iInter.2 fun n => Set.mem_iInter.1 hf n⟩

/-- Only discrete groups are modelled on the zero space. -/
theorem discreteTopology [Subsingleton V] (L : BanachLieGroup V) : DiscreteTopology L.carrier :=
  ChartedSpace.discreteTopology V L.carrier

/-- No countable group is modelled on another space. -/
theorem uncountable [Nontrivial V] (L : BanachLieGroup V) : Uncountable L.carrier := by
  refine not_countable_iff.1 fun _ => ?_
  let φ := chartAt V (1 : L.carrier)
  have h : (φ.target : Set V).Countable := φ.image_source_eq_target ▸ (Set.to_countable _).image φ
  obtain ⟨y, hy, hy'⟩ := (h.dense_compl ℝ).inter_open_nonempty _ φ.open_target
    ⟨φ 1, mem_chart_target V 1⟩
  exact hy' hy

/-- The product has the sum as derivative at the unit. -/
theorem mfderiv_mul (L : BanachLieGroup V) (X Y : GroupLieAlgebra 𝓘(ℝ, V) L.carrier) :
    (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) (fun p : L.carrier × L.carrier => p.1 * p.2) (1, 1)
      (X, Y) : V) = X + Y := by
  have h := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (E := V) (E' := V)
    (v := (X, Y)) ((contMDiff_mul (G := L.carrier) 𝓘(ℝ, V) ∞ (1, 1)).mdifferentiableAt (by simp))
  exact h.trans (congrArg₂ (fun a b : V => a + b) (mfderiv_mul_one_apply X)
    (mfderiv_one_mul_apply Y))

/-- The left Maurer–Cartan form, which translates a tangent vector to the unit, is smooth. -/
theorem contMDiff_maurerCartan (L : BanachLieGroup V) :
    ContMDiff 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞ fun w : TangentBundle 𝓘(ℝ, V) L.carrier =>
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun h => w.1⁻¹ * h) w.1 w.2 : V) :=
  LieGroup.contMDiff_maurerCartan 𝓘(ℝ, V)

/-- Some neighbourhood of the unit contains no subgroup but the trivial one. -/
theorem exists_nhds_one_forall_subgroup_eq_bot (L : BanachLieGroup V) :
    ∃ U ∈ 𝓝 (1 : L.carrier), ∀ K : Subgroup L.carrier, (K : Set L.carrier) ⊆ U → K = ⊥ :=
  LieGroup.exists_nhds_one_forall_subgroup_eq_bot V L.carrier

/-- **An infinite torus is not a Banach Lie group**, for no charts. -/
theorem isEmpty_pi_circle (L : BanachLieGroup V) : IsEmpty (L.carrier ≃ₜ* (ℕ → Circle)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨U, hU, h⟩ := exists_nhds_one_forall_subgroup_eq_bot L
  have hV : e.symm ⁻¹' U ∈ 𝓝 (1 : ℕ → Circle) :=
    (map_continuous e.symm).continuousAt.preimage_mem_nhds ((map_one e.symm).symm ▸ hU)
  rw [nhds_pi] at hV
  obtain ⟨I, hI, t, ht, hsub⟩ := Filter.mem_pi.1 hV
  obtain ⟨i, hi⟩ := hI.exists_notMem
  -- the factor with number `i` is a small subgroup
  let f : Circle →* L.carrier :=
    (e.symm : (ℕ → Circle) →* L.carrier).comp (MonoidHom.mulSingle (fun _ => Circle) i)
  have hf : f.range = ⊥ := h _ (by
    rintro _ ⟨z, rfl⟩
    refine hsub fun j hj => ?_
    have hji : j ≠ i := fun hji => hi (hji ▸ hj)
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hji]
    exact mem_of_mem_nhds (ht j))
  have h1 : f (Circle.exp Real.pi) = 1 := Subgroup.mem_bot.1 (hf ▸ ⟨_, rfl⟩)
  have h2 := congrFun (e.symm.injective (h1.trans (map_one e.symm).symm)) i
  rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] at h2
  have h3 := congrArg (fun z : Circle => (z : ℂ)) h2
  norm_num [Circle.coe_exp] at h3

/-- **The additive group** of a Banach space is a Banach Lie group in every chart that is smooth in
both directions; the chart need not be analytic. -/
theorem exists_chartAt_eq (φ : V ≃ₜ V) (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ.symm) :
    ∃ (L : BanachLieGroup V) (e : L.carrier ≃* Multiplicative V),
      ∀ g h : L.carrier, chartAt V g h = φ (e h).toAdd := by
  let ψ : Multiplicative V ≃ₜ V := φ
  let _ : ChartedSpace V (Multiplicative V) :=
    ψ.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have : LieGroup 𝓘(ℝ, V) ∞ (Multiplicative V) := lieGroup_singleton ψ hφ hφ'
  exact ⟨{ carrier := Multiplicative V }, MulEquiv.refl _, fun _ _ => rfl⟩

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

variable (A) in
/-- **The units of a Banach algebra**, for example the general linear group of a Banach space. -/
def units : BanachLieGroup A where
  carrier := Aˣ

/-- For the algebra of functions on a compact space the units are the maps to the nonzero complex
numbers. -/
theorem exists_val_eq_iff {X : Type} [TopologicalSpace X] [CompactSpace X] (f : C(X, ℂ)) :
    (∃ u : (units C(X, ℂ)).carrier, Units.val u = f) ↔ ∀ x, f x ≠ 0 :=
  ContinuousMap.isUnit_iff_forall_ne_zero f

/-- The derivative of the inclusion of the units in the algebra. -/
def unitsDeriv (X : GroupLieAlgebra 𝓘(ℝ, A) (units A).carrier) : A :=
  mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A) (Units.val : Aˣ → A) 1 X

/-- The Lie algebra of the units is the algebra, and its bracket is the commutator. -/
theorem unitsDeriv_lie : Bijective (unitsDeriv (A := A)) ∧
    ∀ X Y : GroupLieAlgebra 𝓘(ℝ, A) (units A).carrier,
      unitsDeriv ⁅X, Y⁆ = unitsDeriv X * unitsDeriv Y - unitsDeriv Y * unitsDeriv X := by
  have h : unitsDeriv (A := A) = @id A :=
    funext (DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ, A)) (x := (1 : Aˣ))))
  rw [h]
  exact ⟨bijective_id, Units.lie_eq_mul_sub_mul⟩

/-- **The maps of a circle to a compact Lie group** `G` of class `H^s`, `s > 1/2`, are a Banach Lie
group modelled on the functions of this class with values in the Lie algebra of `G`. -/
theorem exists_loops {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
    [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] :
    ∃ (L : BanachLieGroup (LieGroup.LoopAlgebra E s)) (e : L.carrier ≃* LieGroup.SobolevLoop E G s),
      ∀ x, ContMDiff 𝓘(ℝ, LieGroup.LoopAlgebra E s) 𝓘(ℝ, E) ∞ fun γ => e γ x :=
  ⟨BanachLoopGroup E G s, MulEquiv.refl _, LieGroup.SobolevLoop.contMDiff_evalHom⟩

end

end FurtherTheory.BanachLieGroupSanity
