/-
Tests of ergodic actions on measure classes and of mapping classes acting on representations.
-/
import Canon.Lemmas.Goldman.Ergodicity.MappingClass
import Canon.FurtherTheorems.PickrellXia.Ergodic
import Canon.FurtherTheorems.PickrellXia.Sanity
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for ergodic actions on measure classes

For a countable group and a measure that it keeps, ergodic actions are those of Mathlib.  On a
countable set, where only the empty set is null, they are the transitive ones.  A dense cyclic group
acts ergodically on a compact group; the trivial group does not on the line, and neither does a
group that does not keep the measure class.

The action of pointed mapping classes on representations induces the action of mapping classes on
the classes of representations.
-/

noncomputable section

open Set MeasureTheory
open scoped Manifold Pointwise

namespace FurtherTheorems.PickrellXia.ErgodicSanity

section Ergodic

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]

/-- **Mathlib's ergodic actions**: for a countable group that keeps a `σ`-finite measure, the action
is ergodic on the class of the measure exactly when it is ergodic for the measure. -/
theorem isErgodicOn_univ_iff_ergodicSMul [Countable Γ] [MeasurableConstSMul Γ X] (μ : Measure X)
    [SigmaFinite μ] [SMulInvariantMeasure Γ X μ] :
    IsErgodicOn Γ (fun A => μ A = 0) univ ↔ ErgodicSMul Γ X μ := by
  refine ⟨fun h => ⟨fun {s} hs hinv => ?_⟩, fun h => ⟨⟨μ, inferInstance, fun _ => Iff.rfl⟩, .univ,
    fun g A => by rw [measure_smul], fun g => smul_set_univ, fun A _ hA hinv => ?_⟩⟩
  · let t : Set X := ⋂ g : Γ, g • s
    have hts : t =ᵐ[μ] s := by
      have h1 : t =ᵐ[μ] ⋂ _ : Γ, s := Filter.EventuallyEq.countable_iInter fun g => by
        simpa only [preimage_smul, inv_inv] using hinv g⁻¹
      rwa [iInter_const] at h1
    have ht : ∀ g : Γ, g • t = t := fun g => by
      rw [smul_set_iInter]
      simp only [smul_smul]
      exact (Equiv.mulLeft g).surjective.iInter_comp fun k => k • s
    refine Filter.EventuallyConst.congr ?_ hts
    obtain h0 | h0 := h.null_or_null_diff (subset_univ t)
      (MeasurableSet.iInter fun g => hs.const_smul g) ht
    · exact Filter.eventuallyConst_set'.2 (.inl (ae_eq_empty.2 h0))
    · exact Filter.eventuallyConst_set'.2 (.inr (ae_eq_univ.2 (by rwa [compl_eq_univ_sdiff])))
  · obtain h0 | h0 := Filter.eventuallyConst_set'.1
      (aeconst_of_forall_smul_ae_eq (μ := μ) Γ hA.nullMeasurableSet fun g => .of_eq (hinv g))
    · exact .inl (ae_eq_empty.1 h0)
    · exact .inr (by rw [← compl_eq_univ_sdiff]; exact ae_eq_univ.1 h0)

/-- **On a countable set** where only the empty set is null, a group acts ergodically on `C` exactly
when it keeps `C` and acts transitively on it. -/
theorem isErgodicOn_discrete_iff [Countable X] [DiscreteMeasurableSpace X] {C : Set X} :
    IsErgodicOn Γ (fun A : Set X => A = ∅) C ↔
      (∀ g : Γ, g • C = C) ∧ ∀ x ∈ C, ∀ y ∈ C, ∃ g : Γ, g • x = y := by
  refine ⟨fun h => ⟨h.smul_eq, fun x hx y hy => ?_⟩, fun ⟨hC, h⟩ => ⟨⟨Measure.count, inferInstance,
    fun A => Measure.count_eq_zero_iff.symm⟩, .of_discrete, fun g A => smul_set_eq_empty, hC,
    fun A hAC _ hinv => ?_⟩⟩
  · have hsub : MulAction.orbit Γ x ⊆ C := by
      rintro _ ⟨g, rfl⟩
      exact h.smul_eq g ▸ smul_mem_smul_set hx
    obtain h0 | h0 := h.null_or_null_diff hsub .of_discrete fun g => MulAction.smul_orbit g x
    · exact absurd h0 (MulAction.nonempty_orbit x).ne_empty
    · by_contra hy'
      exact (h0 ▸ ⟨hy, hy'⟩ : y ∈ (∅ : Set X)).elim
  · obtain hA | ⟨x, hx⟩ := A.eq_empty_or_nonempty
    · exact .inl hA
    · refine .inr (sdiff_eq_empty.2 fun y hy => ?_)
      obtain ⟨g, rfl⟩ := h x (hAC hx) y hy
      exact hinv g ▸ smul_mem_smul_set hx

/-- **A dense cyclic group** of translations acts ergodically on a compact group, for example the
powers of a rotation of infinite order on the circle. -/
theorem isErgodicOn_zpowers {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K] {k : K}
    (hk : DenseRange fun n : ℤ => k ^ n) (μ : Measure K) [IsFiniteMeasure μ] [μ.InnerRegular]
    [μ.IsMulLeftInvariant] : IsErgodicOn (Subgroup.zpowers k) (fun A => μ A = 0) univ := by
  refine ⟨⟨μ, inferInstance, fun _ => Iff.rfl⟩, .univ, fun g A => ?_, fun g => smul_set_univ,
    fun A _ hA hinv => ?_⟩
  · change μ ((g : K) • A) = 0 ↔ μ A = 0
    rw [measure_smul]
  · have h := ergodic_smul_of_denseRange_zpow hk μ
    have h1 : (k • ·) ⁻¹' A = A := by
      have := hinv (⟨k, Subgroup.mem_zpowers k⟩⁻¹ : Subgroup.zpowers k)
      rw [preimage_smul]
      exact this
    exact (h.measure_self_or_compl_eq_zero hA h1).imp_right fun h0 => by
      rwa [← compl_eq_univ_sdiff]

/-- **The trivial group** does not act ergodically on the line: the half-lines are not null. -/
theorem not_isErgodicOn_bot :
    ¬ IsErgodicOn (⊥ : Subgroup (Equiv.Perm ℝ)) (fun A : Set ℝ => volume A = 0) univ := fun h => by
  obtain h0 | h0 := h.null_or_null_diff (subset_univ (Iio 0)) measurableSet_Iio fun g => by
    rw [Subsingleton.elim g 1, one_smul]
  · simp at h0
  · rw [← compl_eq_univ_sdiff, compl_Iio, Real.volume_Ici] at h0
    exact ENNReal.top_ne_zero h0

/-- **The measure class is kept**: if only the second of two points counts, the group that exchanges
them does not act ergodically. -/
theorem not_isErgodicOn_perm_bool :
    ¬ IsErgodicOn (Equiv.Perm Bool) (fun A : Set Bool => true ∉ A) univ := fun h => by
  have h1 := (h.null_smul_iff (Equiv.swap true false) {false}).2 (by simp)
  exact h1 ⟨false, rfl, Equiv.swap_apply_right true false⟩

/-- The null sets are closed under countable unions. -/
theorem null_iUnion {N : Set X → Prop} {C : Set X} (h : IsErgodicOn Γ N C) {ι : Type*} [Countable ι]
    {A : ι → Set X} (hA : ∀ i, N (A i)) : N (⋃ i, A i) := by
  obtain ⟨μ, -, hμ⟩ := h.exists_measure
  exact (hμ _).2 (measure_iUnion_null fun i => (hμ _).1 (hA i))

end Ergodic

section Representations

open CharacterVariety (HomConj outAction)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S) (x : S) {G : Type*} [Group G]

attribute [local instance] representationAction

/-- A class `f` takes the value of a representation at `f y` to its value at `y`. -/
theorem smul_apply (f : Surface.HomeoMod o {x}) (φ : FundamentalGroup.Concat S x →* G)
    (y : FundamentalGroup.Concat S x) : (f • φ) (fundamentalGroupAction o x f y) = φ y := by
  change φ (fundamentalGroupAction o x f⁻¹ _) = _
  rw [map_inv]
  exact congrArg φ ((fundamentalGroupAction o x f).symm_apply_apply y)

/-- The class of a homeomorphism `f` takes the value of a representation at the class of `f ∘ a` to
its value at the class of `a`. -/
theorem mk_smul_apply (f : Surface.homeoGroup o {x}) (φ : FundamentalGroup.Concat S x →* G)
    (a : Path x x) :
    (Surface.HomeoMod.mk f • φ) (.mk ((a.map (f : S ≃ₜ S).continuous).cast (apply_eq_self f.2).symm
      (apply_eq_self f.2).symm)) = φ (.mk a) := by
  rw [← loopAut_mk (f : S ≃ₜ S) (apply_eq_self f.2) a]
  exact smul_apply o x (Surface.HomeoMod.mk f) φ _

/-- **A value**: the shear `(a, b) ↦ (a b, b)` of the torus takes a representation `φ` of `ℤ²` to
the one with the value `φ (m - n, n)` at `(m, n)`. -/
theorem smul_torus (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (f : Surface.homeoGroup o {((1, 1) : Circle × Circle)})
    (hf : ∀ a b : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (a, b) = (a * b, b))
    (φ : FundamentalGroup.Concat (Circle × Circle) (1, 1) →* G) (m n : Multiplicative ℤ) :
    (Surface.HomeoMod.mk f • φ) (.op ((FundamentalGroup.torusEquiv 1 1).symm (m, n))) =
      φ (.op ((FundamentalGroup.torusEquiv 1 1).symm (m / n, n))) := by
  rw [← smul_apply o (1, 1) (Surface.HomeoMod.mk f) φ]
  refine congrArg (Surface.HomeoMod.mk f • φ) (MulOpposite.unop_injective
    ((FundamentalGroup.torusEquiv 1 1).injective ?_))
  rw [Sanity.torusEquiv_fundamentalGroupAction o f 1 1 0 1 fun a b => by simp [hf]]
  simp

/-- **The action descends to the classes of representations**, where mapping classes act through
their outer automorphisms. -/
theorem homConj_mk_smul [PathConnectedSpace S] (f : Surface.HomeoMod o {x})
    (φ : FundamentalGroup.Concat S x →* G) :
    HomConj.mk (f • φ) =
      outAction (Surface.HomeoMod.outerAction o x (Surface.HomeoMod.forget o {x} f))
        (HomConj.mk φ) := by
  rw [Sanity.outerAction_forget, Goldman.outAction_mk, ← map_inv]
  rfl

/-- **Pushes of the base point** act by conjugation with a value of the representation. -/
theorem smul_eq_of_isPush {γ : FundamentalGroup S x} {f : Surface.HomeoMod o {x}}
    (h : Surface.HomeoMod.IsPush o x γ f) (φ : FundamentalGroup.Concat S x →* G) :
    f • φ = (MulAut.conj (φ (MulOpposite.op γ))).toMonoidHom.comp φ := by
  refine MonoidHom.ext fun y => ?_
  change φ (fundamentalGroupAction o x f⁻¹ y) = _
  rw [map_inv, Sanity.fundamentalGroupAction_of_isPush o x h, ← map_inv, inv_inv]
  simp [MulAut.conj_apply]

end Representations

end FurtherTheorems.PickrellXia.ErgodicSanity

end
