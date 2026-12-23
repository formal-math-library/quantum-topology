import Canon.Geometry.Manifold.Analytic.Subanalytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Skyscraper

universe u

open scoped Manifold Topology ContDiff
open TopologicalSpace CategoryTheory Limits Opposite Set Filter
open ZeroObject

noncomputable section

section Subanalytic

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- A proper map stays proper when its codomain is replaced by `univ`.
Catalogue: rt-def-subanalytic-set. -/
theorem isProperMap_codRestrict_univ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsProperMap f) (h : ∀ x, f x ∈ (univ : Set Y)) :
    IsProperMap (univ.codRestrict f h) :=
  (Homeomorph.Set.univ Y).symm.isProperMap.comp hf

/-- A proper analytic image in an open `W` is closed in `W`, i.e. it is `W ∩ C` for a
closed `C`. Catalogue: rt-def-subanalytic-set. -/
theorem exists_isClosed_of_isProperAnalyticImageIn {W S : Set M}
    (h : IsProperAnalyticImageIn I W S) : ∃ C, IsClosed C ∧ S = W ∩ C := by
  obtain ⟨F, G, N, _, _, _, _, J, _, _, _, _, _, f, hf, -, hp, rfl⟩ := h
  obtain ⟨C, hC, hpre⟩ := isClosed_induced_iff.1 hp.isClosed_range
  refine ⟨C, hC, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    have : (⟨f n, hf n⟩ : W) ∈ range (W.codRestrict f hf) := ⟨n, rfl⟩
    rw [← hpre] at this
    exact ⟨hf n, this⟩
  · rintro ⟨hxW, hxC⟩
    have : (⟨x, hxW⟩ : W) ∈ Subtype.val ⁻¹' C := hxC
    rw [hpre] at this
    obtain ⟨n, hn⟩ := this
    exact ⟨n, congrArg Subtype.val hn⟩

/-- The whole manifold is subanalytic (`N = M` with the identity, and the empty open submanifold
for the subtracted image). Catches a definition asking for maps from manifolds of lower dimension,
or with no room for an empty subtracted term. Catalogue: rt-def-subanalytic-set. -/
theorem isSubanalytic_univ [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ω M] : IsSubanalytic I (univ : Set M) := by
  intro p
  have : IsEmpty (⊥ : Opens M) := ⟨fun n => n.2⟩
  refine ⟨univ, isOpen_univ, trivial, 1, fun _ => univ, fun _ => ∅, fun _ => ?_, fun _ => ?_,
    by ext; simp⟩
  · exact ⟨E, H, M, inferInstance, inferInstance, inferInstance, inferInstance, I, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, id, fun _ => trivial,
      contMDiff_id, isProperMap_codRestrict_univ isProperMap_id _, range_id⟩
  · exact ⟨E, H, (⊥ : Opens M), inferInstance, inferInstance, inferInstance, inferInstance, I,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Subtype.val,
      fun _ => trivial, contMDiff_subtype_val,
      (continuous_subtype_val.codRestrict _).isProperMap, by simp⟩

/-- `x ↦ -x²` is a proper map `ℝ → ℝ`. Catalogue: rt-def-subanalytic-set. -/
theorem isProperMap_neg_sq : IsProperMap (fun x : ℝ => -x ^ 2) := by
  have e : (fun x : ℝ => -x ^ 2) = fun x => -‖x‖ ^ 2 := funext fun x => by
    rw [Real.norm_eq_abs, sq_abs]
  refine isProperMap_iff_tendsto_cocompact.2 ⟨by fun_prop, ?_⟩
  have h₁ : Tendsto (fun x : ℝ => ‖x‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  have h₂ : Tendsto (fun x : ℝ => ‖x‖ ^ 2) (cocompact ℝ) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp h₁
  have h₃ : Tendsto (fun x : ℝ => -‖x‖ ^ 2) (cocompact ℝ) atBot := tendsto_neg_atTop_atBot.comp h₂
  rw [e]
  exact h₃.mono_right atBot_le_cocompact

/-- The open half-line `(0, ∞) = ℝ ∖ {-x² : x ∈ ℝ}` is subanalytic in `ℝ`: the simplest test
case of the definition of subanalytic sets. It is not closed near `0`, so it is not a finite
union of proper images (which are closed); this guards against a definition that omits the set
differences.
Catalogue: rt-def-subanalytic-set. -/
theorem isSubanalytic_Ioi : IsSubanalytic 𝓘(ℝ, ℝ) (Ioi (0 : ℝ)) := by
  intro p
  refine ⟨univ, isOpen_univ, trivial, 1, fun _ => univ, fun _ => Iic 0, fun _ => ?_, fun _ => ?_,
    ?_⟩
  · exact ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, id,
      fun _ => trivial, contMDiff_id, isProperMap_codRestrict_univ isProperMap_id _, range_id⟩
  · refine ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => -x ^ 2, fun _ => trivial,
      contMDiff_iff_contDiff.2 ((contDiff_id.pow 2).neg),
      isProperMap_codRestrict_univ isProperMap_neg_sq _, ?_⟩
    ext y
    refine ⟨?_, fun hy => ⟨√(-y), ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact neg_nonpos.2 (sq_nonneg x)
    · change -√(-y) ^ 2 = y
      rw [Real.sq_sqrt (neg_nonneg.2 hy), neg_neg]
  · ext x
    simp

/-- `ℚ ⊆ ℝ` is not subanalytic. Near `0` it would be a finite union of sets `C ∩ O` (`C` closed,
`O` open, `C` a proper image); by Baire one of them has closure with interior meeting `W`, which
forces an open interval inside `ℚ`. Catches a definition without properness (then every countable
set is an image of a `0`-dimensional manifold) or one asking subanalyticity at one point only.
Catalogue: rt-def-subanalytic-set. -/
theorem not_isSubanalytic_range_ratCast :
    ¬ IsSubanalytic 𝓘(ℝ, ℝ) (range ((↑) : ℚ → ℝ)) := by
  intro h
  obtain ⟨W, hWo, h0W, r, A, B, hA, hB, hZ⟩ := h 0
  choose C hC hAC using fun j => exists_isClosed_of_isProperAnalyticImageIn _ (hA j)
  choose D hD hBD using fun j => exists_isClosed_of_isProperAnalyticImageIn _ (hB j)
  have hL : ∀ j, A j \ B j = C j ∩ (W ∩ (D j)ᶜ) := by
    intro j
    rw [hAC j, hBD j]
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  let f : Option (Fin r) → Set ℝ := fun o => o.elim Wᶜ fun j => closure (C j ∩ (W ∩ (D j)ᶜ))
  have hf : ∀ o, IsClosed (f o) := by
    rintro (_ | j)
    exacts [hWo.isClosed_compl, isClosed_closure]
  have hcov : ⋃ o, f o = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ W
    · have hcl := Rat.denseRange_cast.open_subset_closure_inter hWo hx
      rw [inter_comm, hZ, closure_iUnion_of_finite] at hcl
      obtain ⟨j, hj⟩ := mem_iUnion.1 hcl
      rw [hL] at hj
      exact mem_iUnion.2 ⟨some j, hj⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨x, hxW, hx⟩ :=
    (dense_iUnion_interior_of_closed hf hcov).inter_open_nonempty W hWo ⟨0, h0W⟩
  obtain ⟨o, hxo⟩ := mem_iUnion.1 hx
  rcases o with _ | j
  · exact (interior_subset hxo : x ∈ Wᶜ) hxW
  · change x ∈ interior (closure (C j ∩ (W ∩ (D j)ᶜ))) at hxo
    have hO : IsOpen (W ∩ (D j)ᶜ) := hWo.inter (hD j).isOpen_compl
    obtain ⟨y, hy⟩ := mem_closure_iff.1 (closure_mono inter_subset_right (interior_subset hxo))
      _ isOpen_interior hxo
    obtain ⟨z, hz, hzirr⟩ :=
      dense_irrational.inter_open_nonempty _ (isOpen_interior.inter hO) ⟨y, hy⟩
    have hzC : z ∈ C j := closure_minimal inter_subset_left (hC j) (interior_subset hz.1)
    have hzZ : z ∈ range ((↑) : ℚ → ℝ) ∩ W := by
      rw [hZ]
      exact mem_iUnion.2 ⟨j, by rw [hL]; exact ⟨hzC, hz.2⟩⟩
    exact hzirr hzZ.1

end Subanalytic

section Orientation

/-- On the model space `ℝ` (preferred chart the identity) the orientation cocycle is `1`.
Catalogue: rt-def-orientation-sheaf. -/
theorem orientationSign_real (x y : ℝ) : orientationSign 𝓘(ℝ, ℝ) ℝ x y = 1 := by
  have hd : fderivWithin ℝ (extChartAt 𝓘(ℝ, ℝ) x ∘ (extChartAt 𝓘(ℝ, ℝ) y).symm)
      (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) y y) = ContinuousLinearMap.id ℝ ℝ := by
    rw [show (extChartAt 𝓘(ℝ, ℝ) x ∘ (extChartAt 𝓘(ℝ, ℝ) y).symm) = id from rfl,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id]
  rw [orientationSign, tangentCoordChange_def, hd]
  simp [ContinuousLinearMap.det]

/-- `Γ(U; ω_M) ≅ ℤ` for `U = M = ℝ` (connected, orientable): evaluation at `0` is a bijection
from the global sections of `ω_ℝ` to `ℤ`. Catches a sheaf of all (not locally constant) functions
(not injective) and a cocycle with the wrong sign `-1` (only the zero section).
Catalogue: rt-def-orientation-sheaf. -/
theorem orientationSections_real_eval_bijective :
    Function.Bijective
      (fun s : orientationSections 𝓘(ℝ, ℝ) ℤ (⊤ : Opens ℝ) => s.1 ⟨0, trivial⟩) := by
  have hconst : ∀ s : orientationSections 𝓘(ℝ, ℝ) ℤ (⊤ : Opens ℝ), ∀ y : (⊤ : Opens ℝ),
      s.1 y = s.1 ⟨0, trivial⟩ := by
    intro s y
    have hs : IsLocallyConstant (fun z : ℝ => s.1 ⟨z, trivial⟩) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z
      exact (s.2 ⟨z, trivial⟩).mono fun w h => by simpa [orientationSign_real] using h trivial
    exact hs.apply_eq_of_preconnectedSpace y.1 0
  refine ⟨fun s t hst => Subtype.ext (funext fun y => (hconst s y).trans
    (hst.trans (hconst t y).symm)), fun c => ⟨⟨fun _ => c, ?_⟩, rfl⟩⟩
  intro x
  exact Eventually.of_forall fun y _ => by simp [orientationSign_real]

/-- `ℝ` with the atlas `{t ↦ t, t ↦ -t}`, the preferred chart at `x` being `t ↦ σ(x) t`,
`σ(x) = 1` for `x ≥ 0` and `-1` for `x < 0`. Catalogue: rt-def-orientation-sheaf. -/
def FlipReal : Type := ℝ

/-- The topology of `FlipReal` is that of `ℝ`. Catalogue: rt-def-orientation-sheaf. -/
instance : TopologicalSpace FlipReal := inferInstanceAs (TopologicalSpace ℝ)

/-- The sign `σ(x) ∈ {1, -1}` of the preferred chart of `FlipReal` at `x`.
Catalogue: rt-def-orientation-sheaf. -/
def flipSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- `σ(x)` as an integer. Catalogue: rt-def-orientation-sheaf. -/
def flipInt (x : ℝ) : ℤ := if 0 ≤ x then 1 else -1

/-- `σ(x) ≠ 0`. Catalogue: rt-def-orientation-sheaf. -/
theorem flipSign_ne_zero (x : ℝ) : flipSign x ≠ 0 := by
  unfold flipSign
  split_ifs <;> norm_num

/-- The chart `t ↦ σ(x) t` of `FlipReal`. Catalogue: rt-def-orientation-sheaf. -/
def flipChart (x : ℝ) : OpenPartialHomeomorph FlipReal ℝ :=
  (Homeomorph.mulLeft₀ (flipSign x) (flipSign_ne_zero x)).toOpenPartialHomeomorph

/-- The charted-space structure of `FlipReal`. Catalogue: rt-def-orientation-sheaf. -/
instance : ChartedSpace ℝ FlipReal where
  atlas := range flipChart
  chartAt x := flipChart x
  mem_chart_source _ := trivial
  chart_mem_atlas x := ⟨x, rfl⟩

/-- `FlipReal` is a `C¹` manifold (chart changes are `t ↦ ±t`).
Catalogue: rt-def-orientation-sheaf. -/
instance : IsManifold 𝓘(ℝ, ℝ) 1 FlipReal :=
  isManifold_of_contDiffOn _ _ _ (by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have e : (𝓘(ℝ, ℝ) ∘ ((flipChart a).symm ≫ₕ flipChart b) ∘ 𝓘(ℝ, ℝ).symm) =
        fun t => flipSign b * ((flipSign a)⁻¹ * t) := rfl
    rw [e]
    exact (contDiff_const.mul (contDiff_const.mul contDiff_id)).contDiffOn)

/-- The orientation cocycle of `FlipReal` is `σ(x) σ(y)`.
Catalogue: rt-def-orientation-sheaf. -/
theorem orientationSign_flipReal (x y : FlipReal) :
    orientationSign 𝓘(ℝ, ℝ) FlipReal x y = flipInt x * flipInt y := by
  have hd : fderivWithin ℝ (extChartAt 𝓘(ℝ, ℝ) x ∘ (extChartAt 𝓘(ℝ, ℝ) y).symm)
      (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) y y) =
        (flipSign x * (flipSign y)⁻¹) • ContinuousLinearMap.id ℝ ℝ := by
    rw [show (extChartAt 𝓘(ℝ, ℝ) x ∘ (extChartAt 𝓘(ℝ, ℝ) y).symm) =
        fun t : ℝ => flipSign x * ((flipSign y)⁻¹ * id t) from rfl,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, ← smul_smul]
    exact (((hasFDerivAt_id _).const_mul _).const_mul _).fderiv
  rw [orientationSign, tangentCoordChange_def, hd]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one,
    mul_one, flipSign, flipInt]
  split_ifs <;> norm_num

/-- On `FlipReal` the function equal to `1` on `[0, ∞)` and `-1` on `(-∞, 0)`, read in the
preferred charts, is a global section of `ω`: it is the constant section in the coordinate `t`,
written in the chart `t ↦ -t` on the negative side. Catches an orientation sheaf without the sign
of the Jacobian (the constant sheaf `ℤ`), under which this function is not locally constant at `0`.
Catalogue: rt-def-orientation-sheaf. -/
theorem flipInt_mem_orientationSections :
    (fun x : (⊤ : Opens FlipReal) => flipInt x.1) ∈
      orientationSections 𝓘(ℝ, ℝ) ℤ (⊤ : Opens FlipReal) := by
  intro x
  refine Eventually.of_forall fun y _ => ?_
  simp only [orientationSign_flipReal, flipInt, smul_eq_mul]
  split_ifs <;> norm_num

end Orientation

section Constructible

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {k : Type u} [Field k]

/-- The zero sheaf on a real analytic manifold is weakly R-constructible (one stratum, `M`): a
basic test case of the definition. It guards against a definition that no sheaf on a nonempty
manifold could satisfy.
Catalogue: rt-def-weakly-r-constructible-sheaf. -/
theorem isWeaklyRConstructible_of_isZero [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ω M] (F : (TopCat.of M).Sheaf (ModuleCat.{u} k)) (hF : IsZero F) :
    F.IsWeaklyRConstructible I := by
  refine ⟨PUnit, fun _ => univ, locallyFinite_of_finite _, fun _ => isSubanalytic_univ I,
    iUnion_const _, fun _ => ?_⟩
  have hZ := Functor.map_isZero (TopCat.Sheaf.pullback (ModuleCat.{u} k)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (univ : Set M) ⟶ TopCat.of M)) hF
  have hZ' := Functor.map_isZero (sheafToPresheaf _ _) hZ
  intro y
  refine ⟨⊤, _root_.trivial, ?_⟩
  have hC : IsZero ((constantSheaf (Opens.grothendieckTopology (⊤ : Opens (TopCat.of
      (univ : Set M)))) (ModuleCat.{u} k)).obj 0) :=
    Functor.map_isZero (presheafToSheaf _ _) (Functor.isZero _ fun _ ↦ isZero_zero _)
  have hR : IsZero ((⊤ : Opens (TopCat.of (univ : Set M))).sheafRestrict.obj
      ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of (univ : Set M) ⟶ TopCat.of M)).obj F)) :=
    IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) _
      (Functor.isZero _ fun _ ↦ hZ'.obj _)
  exact Sheaf.isConstant_of_iso _ (hR.iso hC)

/-- The inverse image of a constant sheaf is constant (both functors are left adjoint to
global sections). Catalogue: rt-def-weakly-r-constructible-sheaf. -/
def constantSheafPullbackIso {X Y : TopCat.{u}} (f : X ⟶ Y) :
    constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k) ⋙
        TopCat.Sheaf.pullback (ModuleCat.{u} k) f ≅
      constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) :=
  ((constantSheafAdj _ _ isTerminalTop).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f)).leftAdjointUniq
    ((constantSheafAdj _ _ isTerminalTop).ofNatIsoRight (Iso.refl _))

/-- The continuous map `f⁻¹ U → U` induced by `f : X → Y`.
Catalogue: rt-def-weakly-r-constructible-sheaf. -/
def restrictPreimageHom {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) :
    TopCat.of ((Opens.map f).obj U) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨f x.1, x.2⟩, by fun_prop⟩

/-- The restriction to `f⁻¹ U` of an inverse image along `f` is the inverse image of the
restriction to `U` (the right adjoints, pushforwards along `f⁻¹ U → X → Y` and
`f⁻¹ U → U → Y`, agree). Catalogue: rt-def-weakly-r-constructible-sheaf. -/
def sheafRestrictPullbackIso {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) :
    TopCat.Sheaf.pullback (ModuleCat.{u} k) f ⋙ ((Opens.map f).obj U).sheafRestrict ≅
      U.sheafRestrict ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k) (restrictPreimageHom f U) :=
  Functor.isoWhiskerLeft _
      (((Opens.map f).obj U).isOpenEmbedding.sheafPullbackIso (ModuleCat.{u} k)).symm ≪≫
    ((TopCat.Sheaf.pullbackPushforwardAdjunction _ f).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction _
        ((Opens.map f).obj U).inclusion')).leftAdjointUniq
      (((TopCat.Sheaf.pullbackPushforwardAdjunction _ U.inclusion').comp
        (TopCat.Sheaf.pullbackPushforwardAdjunction _ (restrictPreimageHom f U))).ofNatIsoRight
          (Iso.refl _)) ≪≫
    Functor.isoWhiskerRight (U.isOpenEmbedding.sheafPullbackIso (ModuleCat.{u} k)) _

/-- The inverse image of a locally constant sheaf along a continuous map is locally
constant. Catalogue: rt-def-weakly-r-constructible-sheaf. -/
theorem isLocallyConstant_pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    {F : Y.Sheaf (ModuleCat.{u} k)} (hF : F.IsLocallyConstant) :
    ((TopCat.Sheaf.pullback (ModuleCat.{u} k) f).obj F).IsLocallyConstant := by
  intro x
  obtain ⟨U, hxU, ⟨A, ⟨e⟩⟩⟩ := hF (f x)
  exact ⟨(Opens.map f).obj U, hxU, Sheaf.isConstant_of_iso _
    ((sheafRestrictPullbackIso f U).app F ≪≫
      (TopCat.Sheaf.pullback _ (restrictPreimageHom f U)).mapIso e.symm ≪≫
        (constantSheafPullbackIso (restrictPreimageHom f U)).app A)⟩

/-- A locally constant sheaf on a real analytic manifold is weakly R-constructible
(one stratum, `M`). Catches a definition whose strata condition is stronger than local constancy
on a subanalytic cover (e.g. constancy on each stratum, or strata required to be points), under
which a non-constant local system would fail. Catalogue: rt-def-weakly-r-constructible-sheaf. -/
theorem isWeaklyRConstructible_of_isLocallyConstant [I.Boundaryless] [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I ω M] {F : (TopCat.of M).Sheaf (ModuleCat.{u} k)}
    (hF : F.IsLocallyConstant) : F.IsWeaklyRConstructible I :=
  ⟨PUnit, fun _ => univ, locallyFinite_of_finite _, fun _ => isSubanalytic_univ I,
    iUnion_const _, fun _ => isLocallyConstant_pullback _ hF⟩

/-- A weakly R-constructible sheaf is, through every point, locally constant on some subanalytic
set containing it. Catches a definition dropping the covering condition or the subanalyticity of
the strata. Catalogue: rt-def-weakly-r-constructible-sheaf. -/
theorem IsWeaklyRConstructible.exists_subanalytic {F : (TopCat.of M).Sheaf (ModuleCat.{u} k)}
    (hF : F.IsWeaklyRConstructible I) (x : M) :
    ∃ Z : Set M, x ∈ Z ∧ IsSubanalytic I Z ∧ ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Z ⟶ TopCat.of M)).obj
        F).IsLocallyConstant := by
  obtain ⟨J, S, -, hS, hcov, hloc⟩ := hF
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ▸ mem_univ x : x ∈ ⋃ j, S j)
  exact ⟨S j, hj, hS j, hloc j⟩

/-- The zero sheaf is R-constructible (its stalks are zero).
Catalogue: rt-def-r-constructible-sheaf. -/
theorem isRConstructible_of_isZero [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ω M] (F : (TopCat.of M).Sheaf (ModuleCat.{u} k)) (hF : IsZero F) :
    F.IsRConstructible I := by
  refine ⟨isWeaklyRConstructible_of_isZero I F hF, fun x => ?_⟩
  have hz : IsZero ((TopCat.Sheaf.forget (ModuleCat.{u} k) (TopCat.of M) ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) (x : TopCat.of M)).obj F) :=
    Functor.map_isZero _ hF
  have : Subsingleton (F.presheaf.stalk x) := ModuleCat.subsingleton_of_isZero hz
  infer_instance

/-- A local system (a locally constant sheaf with finite-dimensional stalks) on a real
analytic manifold is R-constructible; compactness of `M` is not needed. Catches a definition whose
stalk condition is stronger than finite-dimensionality, or whose strata condition is stronger than
local constancy. Catalogue: rt-def-r-constructible-sheaf. -/
theorem isRConstructible_of_localSystem [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ω M] (L : TopCat.LocalSystem k (TopCat.of M)) : L.sheaf.IsRConstructible I :=
  ⟨isWeaklyRConstructible_of_isLocallyConstant I L.isLocallyConstant, L.finiteDimensional_stalk⟩

/-- A skyscraper sheaf whose value is infinite-dimensional is not R-constructible: its stalk at the
support point is the value. (It is weakly R-constructible when points are subanalytic, so this
separates the two notions.) Catches an R-constructible sheaf without finite-dimensional stalks.
Catalogue: rt-def-r-constructible-sheaf. -/
theorem not_isRConstructible_skyscraper (p₀ : M)
    [∀ U : Opens (TopCat.of M), Decidable (p₀ ∈ U)] (A : ModuleCat.{u} k)
    (hA : ¬ FiniteDimensional k A) :
    ¬ (skyscraperSheaf (X := TopCat.of M) p₀ A).IsRConstructible I := by
  rintro ⟨-, hfin⟩
  have := hfin p₀
  let e : (skyscraperSheaf (X := TopCat.of M) p₀ A).presheaf.stalk p₀ ≃ₗ[k] A :=
    (skyscraperPresheafStalkOfSpecializes (X := TopCat.of M) p₀ A specializes_rfl).toLinearEquiv
  exact hA (Module.Finite.equiv e)

end Constructible

section OrientationIcc

/-- On the interval `[0, 1]` (Mathlib's manifold with boundary) the preferred charts at `0` and at
`1` differ by `t ↦ 1 - t`, so the orientation cocycle from `1` to `0` is `-1`. Catches a cocycle
that forgets the sign of the Jacobian, as `sign |det|` does (it gives `1`), and the constant
cocycle `1`. Catalogue: rt-def-orientation-sheaf. -/
theorem orientationSign_Icc :
    orientationSign (𝓡∂ 1) (Icc (0 : ℝ) 1) ⟨0, left_mem_Icc.2 zero_le_one⟩
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = -1 := by
  have hchx : chartAt (EuclideanHalfSpace 1)
      (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) = IccLeftChart 0 1 :=
    Icc_chartedSpaceChartAt_of_le_top (show (0 : ℝ) < 1 from zero_lt_one)
  have hchy : chartAt (EuclideanHalfSpace 1)
      (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) = IccRightChart 0 1 :=
    Icc_chartedSpaceChartAt_of_top_le (le_refl (1 : ℝ))
  have hy0 : extChartAt (𝓡∂ 1) (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by
    rw [extChartAt, hchy, OpenPartialHomeomorph.extend_coe]
    ext i
    simp [IccRightChart_apply]
  have hL : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => WithLp.toLp 2 (fun _ => (1 : ℝ)) - w)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 :=
    (hasFDerivAt_id _).const_sub _
  have hd : fderivWithin ℝ (extChartAt (𝓡∂ 1) (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∘
      (extChartAt (𝓡∂ 1) (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)).symm)
      (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)
        ⟨1, right_mem_Icc.2 zero_le_one⟩) = -ContinuousLinearMap.id ℝ _ := by
    rw [hy0]
    have hnhds : {w : EuclideanSpace ℝ (Fin 1) | w 0 < 1} ∈ nhds 0 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    have heq : ∀ w ∈ range (𝓡∂ 1) ∩ {w : EuclideanSpace ℝ (Fin 1) | w 0 < 1},
        (extChartAt (𝓡∂ 1) (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∘
          (extChartAt (𝓡∂ 1) (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)).symm) w =
        WithLp.toLp 2 (fun _ => (1 : ℝ)) - w := by
      rintro w ⟨hw, hw1⟩
      rw [range_modelWithCornersEuclideanHalfSpace] at hw
      simp only [mem_ofPred_eq] at hw hw1
      rw [extChartAt, extChartAt, hchx, hchy, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm]
      ext i
      rw [Subsingleton.elim i 0]
      simp [IccLeftChart_apply, IccRightChart_symm_apply,
        modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hw,
        max_eq_left (sub_nonneg.2 hw1.le)]
    refine (hL.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_).fderivWithin
      ((𝓡∂ 1).uniqueDiffOn _ ⟨⟨0, le_refl _⟩, rfl⟩)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds] with w hw hw1
      exact heq w ⟨hw, hw1⟩
    · exact heq 0 ⟨⟨⟨0, le_refl _⟩, rfl⟩, by simp⟩
  have hdet : LinearMap.det (-LinearMap.id :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = -1 := by
    rw [← neg_one_smul ℝ LinearMap.id, LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace_fin]
    norm_num
  rw [orientationSign, tangentCoordChange_def, hd]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg,
    ContinuousLinearMap.coe_id]
  rw [hdet]
  norm_num

end OrientationIcc

section InfiniteDimensional

/-- In an infinite-dimensional normed space, the image of a proper real analytic map from a
(finite-dimensional) manifold into an open set has empty interior: a point of the interior would
get a compact neighbourhood, the image of a compact neighbourhood of its fibre, and by Riesz's
theorem the space would be finite-dimensional. Catalogue: rt-def-subanalytic-set. -/
theorem interior_eq_empty_of_isProperAnalyticImageIn {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E) {W S : Set E} (hW : IsOpen W)
    (h : IsProperAnalyticImageIn 𝓘(ℝ, E) W S) : interior S = ∅ := by
  obtain ⟨F, G, N, _, _, _, _, J, _, _, _, _, _, f, hf, hfa, hp, rfl⟩ := h
  have : LocallyCompactSpace G := J.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  refine eq_empty_iff_forall_notMem.2 fun c hc => hE ?_
  have hcW : c ∈ W := by obtain ⟨n, hn⟩ := interior_subset hc; exact hn ▸ hf n
  obtain ⟨K, hK, hsub⟩ :=
    exists_compact_superset (hp.isCompact_preimage (isCompact_singleton (x := ⟨c, hcW⟩)))
  have hC : IsClosed (W.codRestrict f hf '' (interior K)ᶜ) :=
    hp.isClosedMap _ isOpen_interior.isClosed_compl
  have hV : IsOpen (Subtype.val '' (W.codRestrict f hf '' (interior K)ᶜ)ᶜ) :=
    hW.isOpenMap_subtype_val _ hC.isOpen_compl
  have hcV : c ∈ Subtype.val '' (W.codRestrict f hf '' (interior K)ᶜ)ᶜ := by
    refine ⟨⟨c, hcW⟩, fun ⟨n, hn, hnc⟩ => hn (hsub ?_), rfl⟩
    exact hnc
  have hmem : f '' K ∈ 𝓝 c := by
    refine mem_of_superset (inter_mem (hV.mem_nhds hcV) (isOpen_interior.mem_nhds hc)) ?_
    rintro y ⟨⟨z, hz, rfl⟩, hy⟩
    obtain ⟨n, hn⟩ := interior_subset hy
    refine ⟨n, ?_, hn⟩
    by_contra hnK
    exact hz ⟨n, fun h => hnK (interior_subset h), Subtype.ext hn⟩
  have := (hK.image hfa.continuous).locallyCompactSpace_of_mem_nhds_of_addGroup hmem
  exact FiniteDimensional.of_locallyCompactSpace ℝ

/-- No sheaf on an infinite-dimensional Banach space (a degenerate real analytic manifold, modelled
on itself) is weakly R-constructible: near `0` finitely many subanalytic strata would cover an open
set, so finitely many proper analytic images (closed, with empty interior) would, against Baire.
Catches a definition without the covering condition `⋃ M_j = M` (the empty family then
stratifies every sheaf) and one without local finiteness (the points then stratify every
sheaf). Catalogue: rt-def-weakly-r-constructible-sheaf. -/
theorem not_isWeaklyRConstructible_of_not_finiteDimensional {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hE : ¬ FiniteDimensional ℝ E) {k : Type} [Field k]
    (F : (TopCat.of E).Sheaf (ModuleCat.{0} k)) : ¬ F.IsWeaklyRConstructible 𝓘(ℝ, E) := by
  rintro ⟨J, S, hlf, hS, hcov, -⟩
  obtain ⟨V, hV, hfin⟩ := hlf 0
  obtain ⟨V', hV'V, hV'o, h0V'⟩ := mem_nhds_iff.1 hV
  choose W hWo h0W r A B hA hB hZ using fun j => hS j 0
  choose C hC hAC using fun j i => exists_isClosed_of_isProperAnalyticImageIn _ (hA j i)
  have := hfin.to_subtype
  let O := V' ∩ ⋂ j ∈ {j | (S j ∩ V).Nonempty}, W j
  have hOo : IsOpen O := hV'o.inter (hfin.isOpen_biInter fun j _ => hWo j)
  have h0O : (0 : E) ∈ O := ⟨h0V', mem_iInter₂.2 fun j _ => h0W j⟩
  let g : Option (Σ j : {j | (S j ∩ V).Nonempty}, Fin (r j)) → Set E :=
    fun o => o.elim Oᶜ fun p => C p.1 p.2
  have hg : ∀ o, IsClosed (g o) := by
    rintro (_ | p)
    exacts [hOo.isClosed_compl, hC _ _]
  have hcov' : ⋃ o, g o = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ O
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ▸ mem_univ y : y ∈ ⋃ j, S j)
      have hjV : j ∈ {j | (S j ∩ V).Nonempty} := ⟨y, hj, hV'V hy.1⟩
      have hyZ : y ∈ S j ∩ W j := ⟨hj, mem_iInter₂.1 hy.2 j hjV⟩
      rw [hZ j] at hyZ
      obtain ⟨i, hi, -⟩ := mem_iUnion.1 hyZ
      rw [hAC j i] at hi
      exact mem_iUnion.2 ⟨some ⟨⟨j, hjV⟩, i⟩, hi.2⟩
    · exact mem_iUnion.2 ⟨none, hy⟩
  obtain ⟨y, hyO, hy⟩ :=
    (dense_iUnion_interior_of_closed hg hcov').inter_open_nonempty O hOo ⟨0, h0O⟩
  obtain ⟨_ | ⟨⟨j, hj⟩, i⟩, hyo⟩ := mem_iUnion.1 hy
  · exact interior_subset hyo hyO
  · have hint := interior_eq_empty_of_isProperAnalyticImageIn hE (hWo j) (hA j i)
    rw [hAC j i, interior_inter, (hWo j).interior_eq] at hint
    exact (eq_empty_iff_forall_notMem.1 hint) y ⟨mem_iInter₂.1 hyO.2 j hj, hyo⟩

end InfiniteDimensional
