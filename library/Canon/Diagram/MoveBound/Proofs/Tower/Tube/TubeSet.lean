/-
The set of a tube and the map between two tubes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Model
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.PrismCells
import Canon.Models.InvarianceOfDomain.Final
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tubes as sets

An embedded tube is compact, and its points with weights adding to less than one form an open set
of space whose closure is the tube.  Two tubes over the same edges are carried into each other by
the map that keeps edge and parameters; it has eighty-one affine pieces for every edge.

## Main definitions

* `LowDimensionalTopology.Tower.Tube.IsEmbeddedTube`: the parameters are unique.
* `LowDimensionalTopology.Tower.Tube.tubeSet`, `LowDimensionalTopology.Tower.Tube.openTube`.
* `LowDimensionalTopology.Tower.Tube.tubeMap`: the map between two tubes that keeps the parameters.

## Main results

* `LowDimensionalTopology.Tower.Tube.isOpen_openTube`, `LowDimensionalTopology.Tower.Tube.hasPiecesOn_tubeMap`.
-/

open Set Filter Reidemeister
open scoped Topology

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {ι : Type*} {next : ι → ι} {v v' : ι → EuclideanSpace ℝ (Fin 3)}
  {o o' : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}

/-- The parameters of a tube are unique, its upper ends being counted with the next edge. -/
def IsEmbeddedTube (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3))
    (o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : Prop :=
  ∀ a b, ∀ p ∈ PrismParam, ∀ q ∈ PrismParam, p.1 < 1 → q.1 < 1 →
    tubePoint next v o ε a p = tubePoint next v o ε b q → a = b ∧ p = q

/-- The tube. -/
def tubeSet (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3))
    (o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ a, tubePoint next v o ε a '' PrismParam

/-- The points of the tube off its sides. -/
def openTube (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3))
    (o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ a, tubePoint next v o ε a '' {p | p ∈ PrismParam ∧ p.2 0 + p.2 1 + p.2 2 < 1}

/-- The open tube lies in the tube. -/
theorem openTube_subset_tubeSet : openTube next v o ε ⊆ tubeSet next v o ε :=
  iUnion_mono fun _ => image_mono fun _ hp => hp.1

/-- A point of a prism is also given by a height below one. -/
theorem exists_lt_one (next : ι → ι) (a : ι) {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ PrismParam) :
    ∃ b q, q ∈ PrismParam ∧ q.1 < 1 ∧ q.2 = p.2 ∧
      ∀ (v : ι → EuclideanSpace ℝ (Fin 3)) (o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ),
        tubePoint next v o ε a p = tubePoint next v o ε b q := by
  rcases hp.1.2.lt_or_eq with h | h
  · exact ⟨a, p, hp, h, rfl, fun _ _ _ => rfl⟩
  · refine ⟨next a, (0, p.2), ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩, zero_lt_one, rfl, fun v o ε => ?_⟩
    rw [← tubePoint_one next v o ε a hp.2, ← h]

/-- The parameters of a prism form a compact set. -/
theorem isCompact_prismParam : IsCompact PrismParam := by
  refine (isCompact_Icc (a := ((0, 0) : ℝ × (Fin 3 → ℝ))) (b := (1, 1))).of_isClosed_subset ?_
    fun p ⟨hs, hw, hsum, _⟩ => ?_
  · refine (isClosed_Icc.prod ?_)
    have h : weightSet = (⋂ a, {w : Fin 3 → ℝ | 0 ≤ w a}) ∩
        ({w | w 0 + w 1 + w 2 ≤ 1} ∩ ⋃ a, {w | w a = 0}) := by
      ext w
      simp [weightSet]
    rw [h]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_iUnion_of_finite fun a => isClosed_eq (continuous_apply a) continuous_const))
  · refine ⟨⟨hs.1, hw⟩, hs.2, fun a => ?_⟩
    have := hw 0
    have := hw 1
    have := hw 2
    fin_cases a <;> simp <;> linarith

/-- Prisms depend continuously on the parameters. -/
theorem continuous_tubePoint (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3))
    (o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (a : ι) :
    Continuous (tubePoint next v o ε a) := by
  have hr : ∀ i, Continuous fun p : ℝ × (Fin 3 → ℝ) => shareRest p i := fun i => by
    fin_cases i <;> simp [shareRest] <;> fun_prop
  unfold tubePoint prismPoint upperShare
  fun_prop

/-- The tube is compact. -/
theorem isCompact_tubeSet [Finite ι] : IsCompact (tubeSet next v o ε) :=
  isCompact_iUnion fun a => isCompact_prismParam.image (continuous_tubePoint next v o ε a)

/-- The open tube is dense in the tube. -/
theorem tubeSet_subset_closure : tubeSet next v o ε ⊆ closure (openTube next v o ε) := by
  intro x hx
  obtain ⟨a, p, ⟨hs, hw, hsum, i, hi⟩, rfl⟩ := mem_iUnion.1 hx
  set f : ℝ → ℝ × (Fin 3 → ℝ) := fun t => (p.1, t • p.2)
  have hf : ∀ t ∈ Ico (0 : ℝ) 1, tubePoint next v o ε a (f t) ∈ openTube next v o ε := fun t ht =>
    mem_iUnion.2 ⟨a, f t, ⟨⟨hs, fun j => mul_nonneg ht.1 (hw j),
      by simp [f]; nlinarith [hw 0, hw 1, hw 2, ht.1, ht.2], i, by simp [f, hi]⟩,
      by simp [f]; nlinarith [hw 0, hw 1, hw 2, ht.1, ht.2]⟩, rfl⟩
  have hc : Continuous fun t => tubePoint next v o ε a (f t) :=
    (continuous_tubePoint next v o ε a).comp (by fun_prop)
  have h := image_closure_subset_closure_image hc (s := Ico (0 : ℝ) 1)
    ⟨1, by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩, rfl⟩
  have h' := closure_mono (show (fun t => tubePoint next v o ε a (f t)) '' Ico 0 1 ⊆
    openTube next v o ε from image_subset_iff.2 hf) h
  simpa [f] using h'

/-- A point of the open tube has weights adding to less than one, however it is given. -/
theorem mem_openTube_iff (htube : IsEmbeddedTube next v o ε) {a : ι} {p : ℝ × (Fin 3 → ℝ)}
    (hp : p ∈ PrismParam) :
    tubePoint next v o ε a p ∈ openTube next v o ε ↔ p.2 0 + p.2 1 + p.2 2 < 1 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨a, p, ⟨hp, h⟩, rfl⟩⟩
  obtain ⟨b, q, ⟨hq, hsum⟩, he⟩ := mem_iUnion.1 h
  obtain ⟨a', p', hp', hp1, hpw, hpe⟩ := exists_lt_one next a hp
  obtain ⟨b', q', hq', hq1, hqw, hqe⟩ := exists_lt_one next b hq
  rw [hpe v o ε, hqe v o ε] at he
  obtain ⟨-, rfl⟩ := htube b' a' q' hq' p' hp' hq1 hp1 he
  rwa [← hpw, hqw]

/-- One prism of an embedded tube is injectively parametrised. -/
theorem IsEmbeddedTube.injOn (htube : IsEmbeddedTube next v o ε) (hfix : ∀ a, next a ≠ a) (a : ι) :
    InjOn (tubePoint next v o ε a) PrismParam := by
  have hstep : ∀ p ∈ PrismParam, p.1 = 1 → ((0 : ℝ), p.2) ∈ PrismParam ∧
      tubePoint next v o ε a p = tubePoint next v o ε (next a) (0, p.2) := fun p hp h => by
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, hp.2⟩, ?_⟩
    rw [← tubePoint_one next v o ε a hp.2, ← h]
  intro p hp q hq he
  rcases hp.1.2.lt_or_eq with hp1 | hp1 <;> rcases hq.1.2.lt_or_eq with hq1 | hq1
  · exact (htube a a p hp q hq hp1 hq1 he).2
  · obtain ⟨hq', e⟩ := hstep q hq hq1
    exact absurd (htube a _ p hp _ hq' hp1 zero_lt_one (he.trans e)).1.symm (hfix a)
  · obtain ⟨hp', e⟩ := hstep p hp hp1
    exact absurd (htube _ a _ hp' q hq zero_lt_one hq1 (e.symm.trans he)).1 (hfix a)
  · obtain ⟨hp', ep⟩ := hstep p hp hp1
    obtain ⟨hq', eq'⟩ := hstep q hq hq1
    have h := (htube _ _ _ hp' _ hq' zero_lt_one zero_lt_one (ep.symm.trans (he.trans eq'))).2
    exact Prod.ext (hp1.trans hq1.symm) (Prod.mk.inj h).2

/-- The weights of a point of the plane in the reference triangle. -/
def planeWeights (z : ℝ × ℝ) : Fin 3 → ℝ :=
  let t := max (-z.1 / 2) (max (-z.2 / 2) (z.2 / 2))
  ![z.1 + 2 * t, z.2 / 2 + t, -z.2 / 2 + t]

/-- These are weights as long as they do not add to more than one. -/
theorem planeWeights_mem {z : ℝ × ℝ}
    (h : planeWeights z 0 + planeWeights z 1 + planeWeights z 2 ≤ 1) :
    planeWeights z ∈ weightSet := by
  set t := max (-z.1 / 2) (max (-z.2 / 2) (z.2 / 2)) with ht
  have h1 : -z.1 / 2 ≤ t := le_max_left _ _
  have h2 : -z.2 / 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : z.2 / 2 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun a => ?_, h, ?_⟩
  · fin_cases a <;> simp [planeWeights, ← ht] <;> linarith
  · rcases max_cases (-z.1 / 2) (max (-z.2 / 2) (z.2 / 2)) with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨0, by simp [planeWeights, e]; ring⟩
    · rcases max_cases (-z.2 / 2) (z.2 / 2) with ⟨e', -⟩ | ⟨e', -⟩
      · exact ⟨1, by simp [planeWeights, ← ht]; linarith [ht.trans (e.trans e')]⟩
      · exact ⟨2, by simp [planeWeights, ← ht]; linarith [ht.trans (e.trans e')]⟩

/-- The point of given weights has these weights. -/
theorem planeWeights_point {w : Fin 3 → ℝ} (hw : w ∈ weightSet) :
    planeWeights (w 0 - w 1 - w 2, w 1 - w 2) = w := by
  obtain ⟨h, -, a, ha⟩ := hw
  have := h 0
  have := h 1
  have := h 2
  funext b
  fin_cases b <;> fin_cases a <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at ha <;>
    simp [planeWeights] <;> grind

/-- **The open tube is open.** -/
theorem isOpen_openTube [Finite ι] (hnext : Function.Injective next) (hfix : ∀ a, next a ≠ a)
    (htube : IsEmbeddedTube next v o ε) : IsOpen (openTube next v o ε) := by
  classical
  set U : Set (ℝ × ℝ × ℝ) := {y | y.1 ∈ Ioo (-1 : ℝ) 1 ∧
    planeWeights y.2 0 + planeWeights y.2 1 + planeWeights y.2 2 < 1}
  have hwc : ∀ i, Continuous fun y : ℝ × ℝ × ℝ => planeWeights y.2 i := fun i => by
    fin_cases i <;> simp [planeWeights] <;> fun_prop
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt (((hwc 0).add (hwc 1)).add (hwc 2)) continuous_const)
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨a, p, ⟨hp, hsum⟩, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨c, q, hq, hq1, hqw, hqe⟩ := exists_lt_one next a hp
  rw [hqe v o ε]
  obtain ⟨c₀, hc₀⟩ := Finite.injective_iff_surjective.1 hnext c
  let F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y =>
    if y.1 ≤ 0 then tubePoint next v o ε c₀ (y.1 + 1, planeWeights y.2)
    else tubePoint next v o ε c (y.1, planeWeights y.2)
  have hpar : ∀ y ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, (s, planeWeights y.2) ∈ PrismParam := fun y hy s hs =>
    ⟨hs, planeWeights_mem hy.2.le⟩
  -- every point is given with a height below one
  have hrep : ∀ y ∈ U, ∃ b s, s ∈ Ico (0 : ℝ) 1 ∧
      F y = tubePoint next v o ε b (s, planeWeights y.2) ∧
      ((y.1 < 0 ∧ b = c₀ ∧ s = y.1 + 1) ∨ (0 ≤ y.1 ∧ b = c ∧ s = y.1)) := by
    intro y hy
    obtain ⟨⟨h1, h2⟩, -⟩ := id hy
    rcases lt_trichotomy y.1 0 with h | h | h
    · exact ⟨c₀, y.1 + 1, ⟨by linarith, by linarith⟩, if_pos h.le, .inl ⟨h, rfl, rfl⟩⟩
    · refine ⟨c, y.1, ⟨h.ge, h2⟩, ?_, .inr ⟨h.ge, rfl, rfl⟩⟩
      simp only [F, h, le_refl, if_true, zero_add]
      rw [tubePoint_one _ _ _ _ _ (planeWeights_mem hy.2.le), hc₀]
    · exact ⟨c, y.1, ⟨h.le, h2⟩, if_neg (not_le.2 h), .inr ⟨h.le, rfl, rfl⟩⟩
  refine ⟨F '' U, ?_, InvarianceOfDomain.isOpen_image_of_injOn (by simp) hU ?_ ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨b, s, hs, he, -⟩ := hrep y hy
    exact mem_iUnion.2 ⟨b, _, ⟨hpar y hy s (Ico_subset_Icc_self hs), hy.2⟩, he.symm⟩
  · intro y hy
    have hg : ∀ b, ∀ g : ℝ × ℝ × ℝ → ℝ, Continuous g → Continuous fun y : ℝ × ℝ × ℝ =>
        tubePoint next v o ε b (g y, planeWeights y.2) := fun b g hg =>
      (continuous_tubePoint next v o ε b).comp (hg.prodMk (continuous_pi hwc))
    refine ContinuousOn.if (fun y hy => ?_) (hg c₀ _ (by fun_prop)).continuousOn
      (hg c _ (by fun_prop)).continuousOn y hy
    have h0 : y.1 = 0 :=
      frontier_le_subset_eq continuous_fst (continuous_const (y := (0 : ℝ))) hy.2
    simp only [h0, zero_add]
    rw [tubePoint_one _ _ _ _ _ (planeWeights_mem hy.1.2.le), hc₀]
  · intro y hy y' hy' hyy
    obtain ⟨b, s, hs, he, hcase⟩ := hrep y hy
    obtain ⟨b', s', hs', he', hcase'⟩ := hrep y' hy'
    rw [he, he'] at hyy
    obtain ⟨rfl, he⟩ := htube b b' _ (hpar y hy s (Ico_subset_Icc_self hs)) _
      (hpar y' hy' s' (Ico_subset_Icc_self hs')) hs.2 hs'.2 hyy
    obtain ⟨rfl, hw⟩ := Prod.mk.inj he
    have hz : y.2 = y'.2 := by
      have h0 := congrFun hw 0
      have h1 := congrFun hw 1
      have h2 := congrFun hw 2
      simp [planeWeights] at h0 h1 h2
      exact Prod.ext (by linarith) (by linarith)
    refine Prod.ext ?_ hz
    have hne : c₀ ≠ c := fun h => hfix c₀ (hc₀.trans h.symm)
    rcases hcase with ⟨-, hb, hs⟩ | ⟨-, hb, hs⟩ <;>
      rcases hcase' with ⟨-, hb', hs'⟩ | ⟨-, hb', hs'⟩
    · linarith
    · exact absurd (hb.symm.trans hb') hne
    · exact absurd (hb'.symm.trans hb) hne
    · linarith
  · refine ⟨(q.1, (q.2 0 - q.2 1 - q.2 2, q.2 1 - q.2 2)), ⟨⟨by linarith [hq.1.1], hq1⟩, ?_⟩, ?_⟩
    · show planeWeights _ 0 + planeWeights _ 1 + planeWeights _ 2 < 1
      rw [planeWeights_point hq.2, hqw]
      exact hsum
    · simp only [F, planeWeights_point hq.2]
      rcases hq.1.1.lt_or_eq with h | h
      · rw [if_neg (not_le.2 h)]
      · rw [if_pos h.ge, ← h, zero_add, tubePoint_one _ _ _ _ _ hq.2, hc₀,
          show q = (0, q.2) from Prod.ext h.symm rfl]

open Classical in
/-- The map between two tubes that keeps the parameters. -/
def tubeMap (next : ι → ι) (v v' : ι → EuclideanSpace ℝ (Fin 3))
    (o o' : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if h : ∃ a p, p ∈ PrismParam ∧ p.1 < 1 ∧ tubePoint next v o ε a p = x then
    tubePoint next v' o' ε h.choose h.choose_spec.choose
  else x

/-- The map keeps the parameters. -/
theorem tubeMap_tubePoint (htube : IsEmbeddedTube next v o ε) (a : ι) {p : ℝ × (Fin 3 → ℝ)}
    (hp : p ∈ PrismParam) :
    tubeMap next v v' o o' ε (tubePoint next v o ε a p) = tubePoint next v' o' ε a p := by
  obtain ⟨b, q, hq, hq1, -, hqe⟩ := exists_lt_one next a hp
  have h : ∃ a' p', p' ∈ PrismParam ∧ p'.1 < 1 ∧
      tubePoint next v o ε a' p' = tubePoint next v o ε a p := ⟨b, q, hq, hq1, (hqe v o ε).symm⟩
  rw [tubeMap, dif_pos h, hqe v' o' ε]
  obtain ⟨hp', hp1, he⟩ := h.choose_spec.choose_spec
  obtain ⟨e₁, e₂⟩ := htube _ b _ hp' q hq hp1 hq1 (he.trans (hqe v o ε))
  exact congrArg₂ (tubePoint next v' o' ε) e₁ e₂

/-- The map is continuous on the tube. -/
theorem continuousOn_tubeMap [Finite ι] (htube : IsEmbeddedTube next v o ε) :
    ContinuousOn (tubeMap next v v' o o' ε) (tubeSet next v o ε) := by
  refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
    (fun a => (isCompact_prismParam.image (continuous_tubePoint next v o ε a)).isClosed)
    fun a => continuousOn_iff_isClosed.2 fun C hC => ⟨tubePoint next v o ε a ''
      (PrismParam ∩ tubePoint next v' o' ε a ⁻¹' C),
      ((isCompact_prismParam.inter_right (hC.preimage (continuous_tubePoint next v' o' ε a))).image
        (continuous_tubePoint next v o ε a)).isClosed, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    rw [tubeMap_tubePoint htube a hp] at hx
    exact ⟨⟨p, ⟨hp, hx⟩, rfl⟩, p, hp, rfl⟩
  · rintro ⟨⟨p, ⟨hp, hC⟩, rfl⟩, hx⟩
    exact ⟨by rwa [tubeMap_tubePoint htube a hp], hx⟩

/-- **The map between tubes has boundedly many pieces.** -/
theorem hasPiecesOn_tubeMap [Fintype ι] (htube : IsEmbeddedTube next v o ε)
    (hinj : ∀ a, InjOn (tubePoint next v o ε a) PrismParam) :
    HasPiecesOn (Fintype.card ι * 81) (tubeMap next v v' o o' ε) (tubeSet next v o ε) := by
  have h : ∀ a, HasPiecesOn 81 (tubeMap next v v' o o' ε)
      (tubePoint next v o ε a '' PrismParam) := fun a =>
    hasPiecesOn_of_prismPoint (hinj a) fun p hp => tubeMap_tubePoint htube a hp
  choose T hT using h
  refine ⟨fun i => T ((Fintype.equivFin ι).symm (finProdFinEquiv.symm i).1)
    (finProdFinEquiv.symm i).2, fun x hx => ?_⟩
  obtain ⟨a, hxa⟩ := mem_iUnion.1 hx
  obtain ⟨l, hl⟩ := hT a x hxa
  exact ⟨finProdFinEquiv (Fintype.equivFin ι a, l), by simpa using hl⟩

end LowDimensionalTopology.Tower.Tube
