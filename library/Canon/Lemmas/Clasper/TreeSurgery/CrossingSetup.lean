/-
The data of a crossing of curves by two isotopies, and a small translation which makes it generic.
-/
import Canon.Lemmas.Clasper.TreeSurgery.CurveOps
import Canon.Lemmas.Clasper.TreeSurgery.GenericTranslation
import Canon.Lemmas.Clasper.TreeSurgery.LocalCrossing
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# The setting of a crossing

An isotopy `k`, read through an embedding `Θ` of an open set of `ℝ × ℂ`, moves the part of a
curve system outside a closed set `U`, and an isotopy `g` moves the part inside.  Where the two
parts can meet there is an open set `P` with coordinates.  A small translation there, made the
identity outside `P`, puts the inside part in general position: every meeting at any time is then
transverse.

## Main results

* `Clasper.TreeSurgery.CrossingData`, `CrossingData.IsAdmissible`: the setting.
* `Clasper.TreeSurgery.CrossingData.exists_translation`: the translation.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.TreeSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ}

/-- The setting of a crossing: an isotopy read through an embedding, a closed set with an
isotopy inside, the forbidden and avoided sets, the place of the meetings, and pushes which take
any meeting out of a given set. -/
structure CrossingData (o : Manifold.Orientation I M) where
  /-- The embedding. -/
  chart : ℝ × ℂ → M
  /-- Its domain. -/
  Q : Set (ℝ × ℂ)
  isOpen_Q : IsOpen Q
  contMDiffOn_chart : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ chart Q
  injOn_chart : InjOn chart Q
  chart_spec : ∀ q ∈ Q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex).PreservesAt o chart q ∧ chart q ∈ I.interior M
  /-- The isotopy outside, in coordinates. -/
  k : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)
  /-- The isotopy outside. -/
  kM : SupportedIsotopy I M
  support_k : k.support ⊆ Q
  support_kM : kM.support = chart '' k.support
  kM_chart : ∀ t, ∀ q ∈ Q, kM.toFun t (chart q) = chart (k.toFun t q)
  /-- The closed set of the inside part. -/
  U : Set M
  isClosed_U : IsClosed U
  /-- The isotopy inside. -/
  g : SupportedIsotopy I M
  support_g : g.support ⊆ interior U
  /-- The points that the curves avoid. -/
  Forb : Set M
  /-- The points that the isotopies avoid. -/
  Av : Set M
  isClosed_Av : IsClosed Av
  Av_subset : Av ⊆ Forb
  /-- The place of the meetings. -/
  P : Set M
  isOpen_P : IsOpen P
  isCompact_closure_P : IsCompact (closure P)
  closure_P_subset : closure P ⊆ chart '' Q ∩ interior U
  disjoint_P : Disjoint (closure P) Av
  disjoint_kM : Disjoint kM.support Av
  disjoint_g : Disjoint g.support Av
  mem_P : ∀ p ∈ U, p ∉ Forb → g.toFun 1 p ∈ kM.support → g.toFun 1 p ∈ P
  /-- A closed set which contains all that moves. -/
  R : Set M
  isClosed_R : IsClosed R
  U_subset : U ⊆ R
  kM_subset : kM.support ⊆ R
  /-- The set which the meetings are to be pushed out of. -/
  R' : Set M
  push : ∀ q ∈ P, ∃ β ∈ 𝓝 q, IsClosed β ∧ ∃ ψ : SupportedIsotopy I M, Disjoint ψ.support Av ∧
    Disjoint (ψ.toFun 1 '' β) R' ∧ MapsTo (ψ.toFun 1) Rᶜ R'ᶜ

namespace CrossingData

variable {o : Manifold.Orientation I M} (d : CrossingData o)

/-- The coordinates inverse to the embedding. -/
def coords : M → ℝ × ℂ := invFunOn d.chart d.Q

/-- The coordinates of a point of the image. -/
theorem coords_chart {q : ℝ × ℂ} (hq : q ∈ d.Q) : d.coords (d.chart q) = q :=
  d.injOn_chart.leftInvOn_invFunOn hq

/-- The point with given coordinates. -/
theorem chart_coords {p : M} (hp : p ∈ d.chart '' d.Q) : d.chart (d.coords p) = p := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [d.coords_chart hq]

/-- The coordinates of a point of the image lie in the domain. -/
theorem coords_mem {p : M} (hp : p ∈ d.chart '' d.Q) : d.coords p ∈ d.Q := by
  obtain ⟨q, hq, rfl⟩ := hp
  rwa [d.coords_chart hq]

/-- The embedding has bijective differentials. -/
theorem bijective_mfderiv {q : ℝ × ℂ} (hq : q ∈ d.Q) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart q) := by
  obtain ⟨e, he, -⟩ := (d.chart_spec q hq).1
  exact funext he ▸ e.bijective

section Smooth

variable [CompleteSpace E] [IsManifold I ∞ M]

/-- The image of the embedding is open. -/
theorem isOpen_image {O : Set (ℝ × ℂ)} (hO : IsOpen O) (hOQ : O ⊆ d.Q) :
    IsOpen (d.chart '' O) :=
  (SupportedIsotopy.isOpen_image_of_bijective_mfderiv hO
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (d.contMDiffOn_chart.mono hOQ)
    fun _ h => d.bijective_mfderiv (hOQ h)).1

/-- The coordinates are smooth on the image. -/
theorem contMDiffAt_coords {p : M} (hp : p ∈ d.chart '' d.Q) :
    ContMDiffAt I 𝓘(ℝ, ℝ × ℂ) ∞ d.coords p := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact SupportedIsotopy.contMDiffAt_invFunOn d.isOpen_Q
    (fun _ _ => BoundarylessManifold.isInteriorPoint) d.contMDiffOn_chart d.injOn_chart
    (fun _ h => d.bijective_mfderiv h) hq

end Smooth

/-- The outside isotopy keeps the image of the embedding. -/
theorem k_mem {t : ℝ} {q : ℝ × ℂ} (hq : q ∈ d.Q) : d.k.toFun t q ∈ d.Q := by
  by_cases h : q ∈ d.k.support
  · exact d.support_k (d.k.mapsTo_support t h)
  · rwa [d.k.fixed t q h]

/-- A point of the outside support is a point of the image, with coordinates in the support. -/
theorem coords_mem_support {p : M} (hp : p ∈ d.kM.support) :
    p ∈ d.chart '' d.Q ∧ d.coords p ∈ d.k.support := by
  obtain ⟨q, hq, rfl⟩ := d.support_kM ▸ hp
  exact ⟨mem_image_of_mem _ (d.support_k hq), by rwa [d.coords_chart (d.support_k hq)]⟩

/-- The outside isotopy in coordinates. -/
theorem coords_kM {p : M} (hp : p ∈ d.chart '' d.Q) (t : ℝ) :
    d.coords (d.kM.toFun t p) = d.k.toFun t (d.coords p) := by
  conv_lhs => rw [← d.chart_coords hp]
  rw [d.kM_chart t _ (d.coords_mem hp), d.coords_chart (d.k_mem (d.coords_mem hp))]

/-- An allowed point of the frontier of the inside set is moved by neither isotopy. -/
theorem frontier_notMem {p : M} (hp : p ∈ frontier d.U) (hF : p ∉ d.Forb) :
    p ∉ d.kM.support ∧ p ∉ d.g.support := by
  have hg : p ∉ d.g.support := fun h => hp.2 (d.support_g h)
  refine ⟨fun h => ?_, hg⟩
  have h1 := d.mem_P p (d.isClosed_U.frontier_subset hp) hF (by rwa [d.g.fixed 1 p hg])
  rw [d.g.fixed 1 p hg] at h1
  exact hp.2 (d.closure_P_subset (subset_closure h1)).2

/-- A curve system to be crossed: smooth, proper, allowed, embedded where something moves, and
with no meeting at the end. -/
structure IsAdmissible (S : CurveParam a c → M) : Prop where
  arc : ∀ i : Fin a, ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => S (Sum.inl (i, t))
  circle : ∀ j : Fin c, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => S (Sum.inr (j, s))
  same : ∀ x y, SameParam x y → S x = S y
  proper : IsProper I S
  notMem : ∀ x, S x ∉ d.Forb
  sameParam_of_eq : ∀ x y, S x ∈ d.R → S x = S y → SameParam x y
  free : ∀ x y, S x ∉ d.U → S y ∈ d.U → d.kM.toFun 1 (S x) ≠ d.g.toFun 1 (S y)

/-- The parameters of the outside part that moves. -/
def outParams (S : CurveParam a c → M) : Set (CurveParam a c) :=
  fundamentalParams a c ∩ S ⁻¹' (d.kM.support ∩ closure d.Uᶜ)

/-- The parameters of the inside part. -/
def inParams (S : CurveParam a c → M) : Set (CurveParam a c) :=
  fundamentalParams a c ∩ S ⁻¹' d.U

/-- The parameters of the inside part which `B` moves to where the moving points can land. -/
def landParams (B : SupportedIsotopy I M) (S : CurveParam a c → M) : Set (CurveParam a c) :=
  d.inParams S ∩ (fun y => B.toFun 1 (S y)) ⁻¹' (d.kM.support ∪ closure d.P)

/-- The curve in coordinates, along its component, of the image under a map of a parameter of a
curve system. -/
def curveAt (f : M → M) (S : CurveParam a c → M) (x : CurveParam a c) (t : ℝ) : ℝ × ℂ :=
  d.coords (f (S (component (componentOf x) t)))

variable {d} {S : CurveParam a c → M}

/-- An admissible curve system is continuous. -/
theorem IsAdmissible.continuous (hS : d.IsAdmissible S) : Continuous S :=
  continuous_curveParam (fun i => (hS.arc i).continuous) fun j => (hS.circle j).continuous

/-- The moving outside part lies outside. -/
theorem IsAdmissible.notMem_U (hS : d.IsAdmissible S) {x : CurveParam a c}
    (hx : x ∈ d.outParams S) : S x ∉ d.U := fun h =>
  (d.frontier_notMem ⟨subset_closure h, by
    rw [← mem_compl_iff, ← closure_compl]; exact hx.2.2⟩ (hS.notMem x)).1 hx.2.1

/-- An outside parameter with image in the support has a representative in the moving part. -/
theorem IsAdmissible.exists_outParam (hS : d.IsAdmissible S) {x : CurveParam a c}
    (hU : S x ∉ d.U) (hK : S x ∈ d.kM.support) : ∃ z ∈ d.outParams S, SameParam x z := by
  obtain ⟨z, hz, hxz⟩ := exists_fundamentalParam x
  refine ⟨z, ⟨hz, ?_⟩, hxz⟩
  show S z ∈ d.kM.support ∩ closure d.Uᶜ
  rw [← hS.same x z hxz]
  exact ⟨hK, subset_closure hU⟩

/-- An inside parameter has a representative in the inside part. -/
theorem IsAdmissible.exists_inParam (hS : d.IsAdmissible S) {y : CurveParam a c}
    (hy : S y ∈ d.U) : ∃ z ∈ d.inParams S, SameParam y z := by
  obtain ⟨z, hz, hyz⟩ := exists_fundamentalParam y
  exact ⟨z, ⟨hz, by show S z ∈ d.U; rwa [← hS.same y z hyz]⟩, hyz⟩

variable [T2Space M]

/-- The moving outside part is compact. -/
theorem IsAdmissible.isCompact_outParams (hS : d.IsAdmissible S) :
    IsCompact (d.outParams S) :=
  isCompact_fundamentalParams.inter_right
    ((d.kM.isCompact_support.isClosed.inter isClosed_closure).preimage hS.continuous)

omit [T2Space M] in
/-- The inside part is compact. -/
theorem IsAdmissible.isCompact_inParams (hS : d.IsAdmissible S) : IsCompact (d.inParams S) :=
  isCompact_fundamentalParams.inter_right (d.isClosed_U.preimage hS.continuous)

/-- The landing part is compact. -/
theorem IsAdmissible.isCompact_landParams (hS : d.IsAdmissible S) (B : SupportedIsotopy I M) :
    IsCompact (d.landParams B S) :=
  hS.isCompact_inParams.inter_right ((d.kM.isCompact_support.isClosed.union isClosed_closure
    ).preimage ((B.contMDiff 1).continuous.comp hS.continuous))

omit [T2Space M] in
/-- The coordinates of the moving outside part are continuous. -/
theorem IsAdmissible.continuousOn_out [CompleteSpace E] [IsManifold I ∞ M]
    (hS : d.IsAdmissible S) : ContinuousOn (d.coords ∘ S) (d.outParams S) := fun _ hx =>
  ((d.contMDiffAt_coords (d.coords_mem_support hx.2.1).1).continuousAt.comp
    hS.continuous.continuousAt).continuousWithinAt

omit [T2Space M] in
/-- The coordinates of the landing part are continuous. -/
theorem IsAdmissible.continuousOn_land [CompleteSpace E] [IsManifold I ∞ M]
    (hS : d.IsAdmissible S) (B : SupportedIsotopy I M) :
    ContinuousOn (fun y => d.coords (B.toFun 1 (S y))) (d.landParams B S) := by
  intro y hy
  have hp : B.toFun 1 (S y) ∈ d.chart '' d.Q :=
    hy.2.elim (fun h => (d.coords_mem_support h).1) fun h => (d.closure_P_subset h).1
  exact (ContinuousAt.comp (g := d.coords) (f := fun y => B.toFun 1 (S y))
    (d.contMDiffAt_coords hp).continuousAt
    ((B.contMDiff 1).continuous.comp hS.continuous).continuousAt).continuousWithinAt

omit [T2Space M] in
/-- A compact set disjoint from a closed one stays so after all small translations. -/
theorem eventually_add_notMem {C B : Set (ℝ × ℂ)} (hC : IsCompact C) (hB : IsClosed B)
    (h : Disjoint C B) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℂ), ∀ q ∈ C, ∀ r ∈ Icc (0 : ℝ) 1, q + r • z ∉ B := by
  have key := (hC.prod (isCompact_Icc (a := (0 : ℝ))
      (b := 1))).eventually_forall_of_forall_eventually
    (P := fun z p => p.1 + p.2 • z ∉ B) (x₀ := (0 : ℝ × ℂ)) fun p hp => by
      have hc : Continuous fun w : (ℝ × ℂ) × ((ℝ × ℂ) × ℝ) => w.2.1 + w.2.2 • w.1 := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (hB.isOpen_compl.mem_nhds (by
        simpa using disjoint_left.1 h hp.1))
  filter_upwards [key] with z hz q hq r hr
  exact hz (q, r) ⟨hq, hr⟩

variable [CompleteSpace E] [IsManifold I ∞ M]

/-- **The generic translation.**  An isotopy supported inside moves the inside part to a position
in which every meeting with the moving outside part is transverse, and in which both ends differ
from the given ones by isotopies avoiding the avoided set. -/
theorem exists_translation (hS : d.IsAdmissible S) :
    ∃ B : SupportedIsotopy I M, B.support ⊆ interior d.U ∧ Disjoint B.support d.Av ∧
      (∀ y ∈ d.inParams S, B.toFun 1 (S y) ∈ d.kM.support → B.toFun 1 (S y) ∈ d.P) ∧
      (∀ v₀ : ℝ, ∀ x ∈ d.outParams S, ∀ y ∈ d.landParams B S,
        d.kM.toFun v₀ (S x) = B.toFun 1 (S y) →
        LinearIndependent ℝ ![fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (S x)) (1, 0),
          fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (S x)) (0, deriv (d.curveAt id S x) (coord x)),
          deriv (d.curveAt (B.toFun 1) S y) (coord y)]) ∧
      (∃ ψ : SupportedIsotopy I M, Disjoint ψ.support d.Av ∧
        ∀ p, ψ.toFun 1 (d.g.toFun 1 p) = B.toFun 1 p) ∧
      ∃ ψ : SupportedIsotopy I M, Disjoint ψ.support d.Av ∧ ψ.support ⊆ d.R ∧
        (∀ x, S x ∈ d.U → ψ.toFun 1 (d.g.toFun 1 (S x)) = B.toFun 1 (S x)) ∧
        ∀ x, S x ∉ d.U → ψ.toFun 1 (d.kM.toFun 1 (S x)) = d.kM.toFun 1 (S x) := by
  classical
  have hgc : Continuous (d.g.toFun 1) := (d.g.contMDiff 1).continuous
  have hPQ : d.P ⊆ d.chart '' d.Q := fun p hp => (d.closure_P_subset (subset_closure hp)).1
  have hθc : ∀ {s : Set M}, IsCompact s → s ⊆ d.chart '' d.Q → IsCompact (d.coords '' s) :=
    fun hs hsub => hs.image_of_continuousOn fun p hp =>
      (d.contMDiffAt_coords (hsub hp)).continuousAt.continuousWithinAt
  set Pc : Set (ℝ × ℂ) := d.Q ∩ d.chart ⁻¹' d.P
  have hPc : IsOpen Pc := d.contMDiffOn_chart.continuousOn.isOpen_inter_preimage d.isOpen_Q
      d.isOpen_P
  -- the possible landing places and the cut-off
  set C₁ := d.g.toFun 1 '' (S '' d.inParams S) ∩ d.kM.support
  have hgS : IsCompact (d.g.toFun 1 '' (S '' d.inParams S)) :=
    (hS.isCompact_inParams.image hS.continuous).image hgc
  have hC₁P : C₁ ⊆ d.P := by
    rintro _ ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, hK⟩
    exact d.mem_P _ hy.2 (hS.notMem y) hK
  have hC₁c : IsCompact (d.coords '' C₁) :=
    hθc (hgS.inter_right d.kM.isCompact_support.isClosed) (hC₁P.trans hPQ)
  have hC₁Pc : d.coords '' C₁ ⊆ Pc := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨d.coords_mem (hPQ (hC₁P hp)), by
      rw [mem_preimage, d.chart_coords (hPQ (hC₁P hp))]; exact hC₁P hp⟩
  obtain ⟨L, hL, hC₁L, hLP⟩ := exists_compact_between hC₁c hPc hC₁Pc
  obtain ⟨L', hL', hLL', hL'P⟩ := exists_compact_between hL hPc hLP
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ × ℂ)
    (isOpen_interior (s := L')).isClosed_compl hL.isClosed (disjoint_compl_left_iff_subset.2 hLL')
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  have hχout : ∀ q ∉ L', χ q = 0 := fun q hq => hχ0 fun h => hq (interior_subset h)
  have hL'Q : L' ⊆ d.Q := fun q hq => (hL'P hq).1
  have hL'im : IsCompact (d.chart '' L') :=
    hL'.image_of_continuousOn (d.contMDiffOn_chart.continuousOn.mono hL'Q)
  -- the two compact sets that must not be hit
  set C₂ := d.coords '' (d.g.toFun 1 '' (S '' d.inParams S) ∩ d.chart '' L') \ interior L
  have hA₁ : IsCompact (d.coords '' (d.g.toFun 1 '' (S '' d.inParams S) ∩ d.chart '' L')) :=
    hθc (hgS.inter_right hL'im.isClosed) (inter_subset_right.trans (image_mono hL'Q))
  have hC₂ : IsCompact C₂ := hA₁.diff isOpen_interior
  have hC₂K : Disjoint C₂ d.k.support := by
    rw [disjoint_left]
    rintro q ⟨⟨p, ⟨hp, hpL⟩, rfl⟩, hqL⟩ hqK
    refine hqL (hC₁L ⟨p, ⟨hp, ?_⟩, rfl⟩)
    rw [d.support_kM, ← d.chart_coords (image_mono hL'Q hpL)]
    exact mem_image_of_mem _ hqK
  set B₁ := d.k.toFun 1 '' (d.coords '' (S '' d.outParams S))
  have hB₁ : IsCompact B₁ := by
    refine (hθc (hS.isCompact_outParams.image hS.continuous) ?_).image
      (d.k.contMDiff 1).continuous
    rintro _ ⟨x, hx, rfl⟩
    exact (d.coords_mem_support hx.2.1).1
  have hAB : Disjoint (d.coords '' (d.g.toFun 1 '' (S '' d.inParams S) ∩ d.chart '' L')) B₁ := by
    rw [disjoint_left]
    rintro _ ⟨p, ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, hpL⟩, rfl⟩ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, he⟩
    have hxQ := (d.coords_mem_support hx.2.1).1
    refine hS.free x y (hS.notMem_U hx) hy.2 ?_
    rw [← d.chart_coords (image_mono hL'Q hpL), ← he, ← d.chart_coords hxQ,
      d.kM_chart 1 _ (d.coords_mem hxQ), d.chart_coords hxQ]
  -- the regular value
  set Ω : (Fin a ⊕ Fin c) × (Fin a ⊕ Fin c) → Set (ℝ × ℂ) := fun ij =>
    {p | p.2.re ∈ componentDomain ij.1 ∧ S (component ij.1 p.2.re) ∈ d.chart '' d.Q ∧
      p.2.im ∈ componentDomain ij.2 ∧
        d.g.toFun 1 (S (component ij.2 p.2.im)) ∈ d.chart '' d.Q}
  have hQim := d.isOpen_image d.isOpen_Q Subset.rfl
  have hcomp : ∀ i : Fin a ⊕ Fin c, Continuous fun t => S (component i t) := fun i =>
    hS.continuous.comp (continuous_component i)
  have hre : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun p : ℝ × ℂ => p.2.im := Complex.continuous_im.comp continuous_snd
  have hΩ : ∀ ij, IsOpen (Ω ij) := fun ij =>
    ((isOpen_componentDomain _).preimage hre).inter ((hQim.preimage ((hcomp _).comp hre)).inter
      (((isOpen_componentDomain _).preimage him).inter
        (hQim.preimage (hgc.comp ((hcomp _).comp him)))))
  have hsm : ∀ (f : M → M), ContMDiff I I ∞ f → ∀ (i : Fin a ⊕ Fin c) (t : ℝ),
      t ∈ componentDomain i → f (S (component i t)) ∈ d.chart '' d.Q →
      ContDiffAt ℝ ∞ (fun t => d.coords (f (S (component i t)))) t := by
    intro f hf i t ht hQ'
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (S ∘ component i) t :=
      (contMDiffOn_component hS.arc hS.circle i).contMDiffAt
        ((isOpen_componentDomain i).mem_nhds ht)
    exact ((d.contMDiffAt_coords hQ').comp t ((hf _).comp t h1)).contDiffAt
  set Φ : (Fin a ⊕ Fin c) × (Fin a ⊕ Fin c) → ℝ × ℂ → ℝ × ℂ := fun ij p =>
    d.k.toFun p.1 (d.coords (S (component ij.1 p.2.re))) -
      d.coords (d.g.toFun 1 (S (component ij.2 p.2.im)))
  have hΦ : ∀ ij, ContDiffOn ℝ ∞ (Φ ij) (Ω ij) := by
    rintro ⟨i, j⟩ p ⟨h1, h2, h3, h4⟩
    have hre' : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => p.2.re) p :=
      (Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt
    have him' : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => p.2.im) p :=
      (Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt
    have e1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => d.coords (S (component i p.2.re))) p :=
      ContDiffAt.comp p (g := fun t => d.coords (S (component i t)))
        (hsm id contMDiff_id i _ h1 h2) hre'
    have e2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => d.coords (d.g.toFun 1 (S (component j p.2.im)))) p :=
      ContDiffAt.comp p (g := fun t => d.coords (d.g.toFun 1 (S (component j t))))
        (hsm _ (d.g.contMDiff 1) j _ h3 h4) him'
    exact (((contDiff_uncurry d.k).contDiffAt.comp p (contDiffAt_fst.prodMk e1)).sub
      e2).contDiffWithinAt
  -- the smallness conditions
  obtain ⟨Cχ, hCχ⟩ := (hχs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).continuous_fderiv one_ne_zero
    |>.bounded_above_of_compact_support
      ((HasCompactSupport.intro hL' hχout).fderiv ℝ)
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hsmall : ∀ᶠ z : ℝ × ℂ in 𝓝 0, Cχ * ‖z‖ ≤ 1 / 2 := by
    have hc : Continuous fun z : ℝ × ℂ => Cχ * ‖z‖ := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).eventually (ge_mem_nhds (by norm_num))
  obtain ⟨z, hreg, hz, hzK, hzB⟩ := ((frequently_regularValue hΩ hΦ).and_eventually
    (hsmall.and ((eventually_add_notMem hC₂ d.k.isCompact_support.isClosed hC₂K).and
      (eventually_add_notMem hA₁ hB₁.isClosed hAB)))).exists
  -- the translation
  obtain ⟨T, hTs, hT⟩ := SupportedIsotopy.exists_ofDisplacement
    (g := fun p : ℝ × (ℝ × ℂ) => (Real.smoothTransition p.1 * χ p.2) • z)
    (((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hχs.comp contDiff_snd)).smul
      contDiff_const) hL' (fun q => by simp [Real.smoothTransition.zero_of_nonpos le_rfl])
    (fun t q hq => by simp [hχout q hq]) fun t q => by
      have hd : DifferentiableAt ℝ χ q := hχs.differentiable (by simp) q
      have hder : HasFDerivAt (fun p => (Real.smoothTransition t * χ p) • z)
          ((Real.smoothTransition t • fderiv ℝ χ q).smulRight z) q :=
        (hd.hasFDerivAt.const_mul _).smul_const _
      rw [hder.fderiv, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg t)]
      calc Real.smoothTransition t * ‖fderiv ℝ χ q‖ * ‖z‖ ≤ 1 * Cχ * ‖z‖ := by
            gcongr
            · exact Real.smoothTransition.le_one t
            · exact hCχ q
        _ ≤ 1 / 2 := by rwa [one_mul]
  obtain ⟨TM, hTMs, hTM, -⟩ := T.exists_push d.isOpen_Q
    (fun _ _ => BoundarylessManifold.isInteriorPoint) d.contMDiffOn_chart d.injOn_chart
    (fun _ h => d.bijective_mfderiv h) (hTs ▸ hL'Q)
  have hT₁ : ∀ q, T.toFun 1 q = q + χ q • z := fun q => by
    rw [hT, Real.smoothTransition.one_of_one_le le_rfl, one_mul]
  have hTMP : TM.support ⊆ d.P := by
    rw [hTMs, hTs]; rintro _ ⟨q, hq, rfl⟩; exact (hL'P hq).2
  have hTMU : TM.support ⊆ interior d.U := fun p hp =>
    (d.closure_P_subset (subset_closure (hTMP hp))).2
  have hTMAv : Disjoint TM.support d.Av :=
    d.disjoint_P.mono_left (hTMP.trans subset_closure)
  set B := d.g.trans TM
  -- where the translated inside part lands
  have hland : ∀ y ∈ d.inParams S, B.toFun 1 (S y) ∈ d.kM.support →
      ∃ q ∈ interior L, d.g.toFun 1 (S y) = d.chart q ∧ B.toFun 1 (S y) = d.chart (q + z) ∧
        q + z ∈ Pc := by
    intro y hy hK
    simp only [B, SupportedIsotopy.trans_toFun] at hK ⊢
    set p := d.g.toFun 1 (S y)
    by_cases hp : p ∈ d.chart '' L'
    · obtain ⟨q, hq, hqe⟩ := hp
      have hqQ := hL'Q hq
      rw [← hqe, hTM 1 q hqQ, hT₁] at hK ⊢
      have hTq : q + χ q • z ∈ Pc := by
        rw [← hT₁]
        exact hL'P (hTs ▸ T.mapsTo_support 1 (hTs.symm ▸ hq))
      obtain ⟨-, hqK⟩ := d.coords_mem_support hK
      rw [d.coords_chart hTq.1] at hqK
      by_cases hqL : q ∈ interior L
      · rw [hχ1 (interior_subset hqL), Pi.one_apply, one_smul] at hTq ⊢
        exact ⟨q, hqL, rfl, rfl, hTq⟩
      · refine absurd hqK (hzK q ⟨⟨p, ⟨⟨S y, mem_image_of_mem _ hy, rfl⟩, ⟨q, hq, hqe⟩⟩, ?_⟩, hqL⟩
          (χ q) (hχI q))
        rw [← hqe, d.coords_chart hqQ]
    · exfalso
      rw [TM.fixed 1 p (by rwa [hTMs, hTs])] at hK
      refine hp ⟨d.coords p, interior_subset (hLL' (interior_subset (hC₁L ?_))),
        d.chart_coords (d.coords_mem_support hK).1⟩
      exact ⟨p, ⟨⟨S y, mem_image_of_mem _ hy, rfl⟩, hK⟩, rfl⟩
  refine ⟨B, ?_, ?_, ?_, ?_, ⟨TM, hTMAv, fun p => rfl⟩, ?_⟩
  · exact union_subset d.support_g hTMU
  · exact d.disjoint_g.union_left hTMAv
  · intro y hy hK
    obtain ⟨q, -, -, e, hqP⟩ := hland y hy hK
    rw [e]; exact hqP.2
  · intro v₀ x hx y hy he
    have hxQ := (d.coords_mem_support hx.2.1).1
    have hK : B.toFun 1 (S y) ∈ d.kM.support := he ▸ d.kM.mapsTo_support v₀ hx.2.1
    obtain ⟨q, hqL, hgy, hBy, hqP⟩ := hland y hy.1 hK
    have hqQ : q ∈ d.Q := hLP (interior_subset hqL) |>.1
    have hgQ : d.g.toFun 1 (S y) ∈ d.chart '' d.Q := ⟨q, hqQ, hgy.symm⟩
    have hxi : S x ∈ I.interior M := by
      obtain ⟨q', hq', e⟩ := hxQ; exact e ▸ (d.chart_spec q' hq').2
    have hyi : S y ∈ I.interior M := by
      rw [← ModelWithCorners.compl_boundary]
      intro hb
      rw [d.g.fixed_of_mem_boundary 1 hb] at hgy
      exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M)).le_bot
        ⟨hgy ▸ (d.chart_spec q hqQ).2, hb⟩
    set i := componentOf x
    set j := componentOf y
    have hti := coord_mem_componentDomain hS.proper hxi
    have htj := coord_mem_componentDomain hS.proper hyi
    set af : ℝ → ℝ × ℂ := fun t => d.coords (S (component i t))
    set bf : ℝ → ℝ × ℂ := fun t => d.coords (d.g.toFun 1 (S (component j t))) + z
    have haf : ContDiffAt ℝ ∞ af (coord x) :=
      hsm id contMDiff_id i _ hti (by simpa [i, component_componentOf] using hxQ)
    have hbf : ContDiffAt ℝ ∞ bf (coord y) :=
      (hsm _ (d.g.contMDiff 1) j _ htj (by simpa [j, component_componentOf] using hgQ)).add
        contDiffAt_const
    have hax : af (coord x) = d.coords (S x) := by simp only [af, i, component_componentOf]
    have hevb : ∀ᶠ w in 𝓝 y, componentOf w = j ∧
        d.coords (B.toFun 1 (S w)) = bf (coord w) := by
      have hopen : IsOpen (d.chart '' interior L) :=
        d.isOpen_image isOpen_interior ((interior_subset.trans hLP).trans inter_subset_left)
      have hnear : ∀ᶠ w in 𝓝 y, d.g.toFun 1 (S w) ∈ d.chart '' interior L :=
        (hgc.comp hS.continuous).continuousAt.preimage_mem_nhds
          (hopen.mem_nhds ⟨q, hqL, hgy.symm⟩)
      refine (hnear.and (eventually_componentOf y)).mono ?_
      rintro w ⟨⟨q', hq', hw⟩, hwj⟩
      have hq'L := interior_subset hq'
      have e1 : B.toFun 1 (S w) = d.chart (q' + z) := by
        simp only [B, SupportedIsotopy.trans_toFun]
        rw [← hw, hTM 1 q' (hLP hq'L).1, hT₁, hχ1 hq'L, Pi.one_apply, one_smul]
      have e2 : q' + z ∈ d.Q := by
        have h := hL'P (hTs ▸ T.mapsTo_support 1
          (hTs.symm ▸ interior_subset (hLL' hq'L) : q' ∈ T.support))
        rw [hT₁, hχ1 hq'L, Pi.one_apply, one_smul] at h
        exact h.1
      refine ⟨hwj, ?_⟩
      simp only [bf, j, ← hwj, component_componentOf]
      rw [e1, d.coords_chart e2, ← hw, d.coords_chart (hLP hq'L).1]
    have hbeq : d.curveAt (B.toFun 1) S y =ᶠ[𝓝 (coord y)] bf := by
      have hc : Tendsto (component j) (𝓝 (coord y)) (𝓝 y) :=
        (continuous_component j).tendsto' _ _ (component_componentOf y)
      filter_upwards [hc.eventually hevb, (isOpen_componentDomain j).mem_nhds htj] with t ht htd
      rw [curveAt, ht.2, coord_component htd]
    rw [hbeq.deriv_eq, show d.curveAt id S x = af from rfl]
    set p₀ : ℝ × ℂ := (v₀, ⟨coord x, coord y⟩)
    have hp₀ : p₀ ∈ Ω (i, j) := ⟨hti, by simpa [p₀, i, component_componentOf] using hxQ, htj,
      by simpa [p₀, j, component_componentOf] using hgQ⟩
    have hval : Φ (i, j) p₀ = z := by
      simp only [Φ, p₀, i, j, component_componentOf]
      rw [← d.coords_kM hxQ, he, hBy, d.coords_chart hqP.1, hgy, d.coords_chart hqQ,
        add_sub_cancel_left]
    have hbij := hreg (i, j) p₀ hp₀ hval
    have hlin : ∀ w : ℝ × ℂ, fderiv ℝ (Φ (i, j)) p₀ w =
        w.1 • fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (S x)) (1, 0) +
          w.2.re • fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (S x)) (0, deriv af (coord x)) -
            w.2.im • deriv bf (coord y) := by
      intro w
      have hd : DifferentiableAt ℝ (Φ (i, j)) p₀ :=
        ((hΦ (i, j)).differentiableOn (by simp)).differentiableAt ((hΩ (i, j)).mem_nhds hp₀)
      have hl : HasDerivAt (fun s : ℝ => Φ (i, j) (p₀ + s • w)) (fderiv ℝ (Φ (i, j)) p₀ w) 0 :=
        hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p₀) (by simp)
      refine hl.unique ?_
      have h1 : HasDerivAt (fun s : ℝ => v₀ + s * w.1) w.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add v₀
      have h2 : HasDerivAt (fun s : ℝ => af (coord x + s * w.2.re))
          (w.2.re • deriv af (coord x)) 0 :=
        HasDerivAt.scomp_of_eq (h := fun s : ℝ => coord x + s * w.2.re) 0
          (haf.differentiableAt (by simp)).hasDerivAt
          (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.re).const_add (coord x)) (by simp)
      have h3 : HasDerivAt (fun s : ℝ => bf (coord y + s * w.2.im))
          (w.2.im • deriv bf (coord y)) 0 :=
        HasDerivAt.scomp_of_eq (h := fun s : ℝ => coord y + s * w.2.im) 0
          (hbf.differentiableAt (by simp)).hasDerivAt
          (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.im).const_add (coord y)) (by simp)
      have h4 : HasDerivAt (fun s : ℝ => d.k.toFun (v₀ + s * w.1) (af (coord x + s * w.2.re)))
          (fderiv ℝ (uncurry d.k.toFun) (v₀, af (coord x))
            (w.1, w.2.re • deriv af (coord x))) 0 :=
        ((contDiff_uncurry d.k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
          (h1.prodMk h2) (by simp)
      rw [hax] at h4
      have e : fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (S x))
          (w.1, w.2.re • deriv af (coord x)) =
          w.1 • fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (S x)) (1, 0) +
            w.2.re • fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (S x))
              (0, deriv af (coord x)) := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        simp
      rw [e] at h4
      refine ((h4.sub h3).add_const z).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp [Φ, af, bf, p₀, sub_add_eq_add_sub]
    rw [Fintype.linearIndependent_iff]
    intro g' hg'
    have h0 : fderiv ℝ (Φ (i, j)) p₀ (g' 0, (⟨g' 1, -g' 2⟩ : ℂ)) =
        fderiv ℝ (Φ (i, j)) p₀ 0 := by
      rw [map_zero, hlin]
      refine Eq.trans ?_ hg'
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul, sub_neg_eq_add]
    have hw := hbij.1 h0
    simp only [Prod.mk_eq_zero, Complex.ext_iff, Complex.zero_re, Complex.zero_im,
      neg_eq_zero] at hw
    intro l
    fin_cases l
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2
  · obtain ⟨φ, hφV, hφB, hφfix, hφ⟩ := SupportedIsotopy.exists_carry
      (κ := fun t q => T.toFun t q) (κ' := fun t q => T.invFun t q)
      (contDiff_uncurry T) (contDiff_uncurry_inv T) T.left_inv T.right_inv zero_le_one hA₁
      hB₁.isClosed hPc (fun t _ q hq => by
        rw [hT]
        exact hzB q hq _ ⟨mul_nonneg (Real.smoothTransition.nonneg t) (hχI q).1,
          mul_le_one₀ (Real.smoothTransition.le_one t) (hχI q).1 (hχI q).2⟩)
      (fun t _ q hq => by
        obtain ⟨p, ⟨-, q', hq', e⟩, rfl⟩ := hq
        rw [← e, d.coords_chart (hL'Q hq')]
        exact hL'P (hTs ▸ T.mapsTo_support t (hTs.symm ▸ hq')))
    obtain ⟨φM, hφMs, hφM, -⟩ := φ.exists_push d.isOpen_Q
      (fun _ _ => BoundarylessManifold.isInteriorPoint) d.contMDiffOn_chart d.injOn_chart
      (fun _ h => d.bijective_mfderiv h) (hφV.trans inter_subset_left)
    have hφP : φM.support ⊆ d.P := by
      rw [hφMs]; rintro _ ⟨q, hq, rfl⟩; exact (hφV hq).2
    refine ⟨φM, d.disjoint_P.mono_left (hφP.trans subset_closure),
      fun p hp => d.U_subset (interior_subset
        (d.closure_P_subset (subset_closure (hφP hp))).2), fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := hS.exists_inParam hx
      rw [hS.same x y hxy]
      simp only [B, SupportedIsotopy.trans_toFun]
      set p := d.g.toFun 1 (S y)
      by_cases hp : p ∈ d.chart '' L'
      · obtain ⟨q, hq, hqe⟩ := hp
        rw [← hqe, hφM 1 q (hL'Q hq), hTM 1 q (hL'Q hq)]
        have h := hφ q ⟨p, ⟨⟨S y, mem_image_of_mem _ hy, rfl⟩, ⟨q, hq, hqe⟩⟩, by
          rw [← hqe, d.coords_chart (hL'Q hq)]⟩
        rw [T.map_zero] at h
        rw [h]
      · rw [TM.fixed 1 p (by rwa [hTMs, hTs])]
        by_cases hpQ : p ∈ d.chart '' d.Q
        · obtain ⟨q, hq, hqe⟩ := hpQ
          rw [← hqe, hφM 1 q hq]
          congr 1
          refine hφfix 1 q fun t _ => T.fixed t q ?_
          rw [hTs]
          exact fun h => hp ⟨q, h, hqe⟩
        · refine φM.fixed 1 p fun h => hpQ ?_
          rw [hφMs] at h
          exact image_mono (hφV.trans inter_subset_left) h
    · by_cases hK : S x ∈ d.kM.support
      · obtain ⟨x', hx', hxx⟩ := hS.exists_outParam hx hK
        rw [hS.same x x' hxx]
        have hQ' := (d.coords_mem_support hx'.2.1).1
        conv_lhs => rw [← d.chart_coords hQ', d.kM_chart 1 _ (d.coords_mem hQ')]
        rw [hφM 1 _ (d.k_mem (d.coords_mem hQ')),
          hφB 1 _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hx'))),
          ← d.kM_chart 1 _ (d.coords_mem hQ'), d.chart_coords hQ']
      · rw [d.kM.fixed 1 _ hK]
        refine φM.fixed 1 _ fun h => hx (interior_subset
          (d.closure_P_subset (subset_closure (hφP h))).2)

end CrossingData

end Clasper.TreeSurgery
