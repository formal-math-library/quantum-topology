import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.SumFamily
import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameWalls
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedContinuity
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetWalls

/-!
# The walls of offsets are regular

As the action on the frames is free, the representative of a class depends continuously on the
class and the frame, and near each of its points the double of the stratum next to the deepest one
is a continuous retract of the space of points.  So the walls of offsets are continuous in the
point, the frame and the vector, and locally given by a continuous family of smooth maps.

## Main results

* `CobordismSingularities.Collar.continuous_of_continuous_classMk`: representatives at frames.
* `CobordismSingularities.Collar.IsOffsetData.isRegularWalls_offsetWalls`: regularity.
-/

open Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (placePoint fold)
open CobordismSingularities.Structured.Excision (ConfigShape IsRegularWalls IsLinkData boxComb
  boxCombₗ)
open HigherBord (extendZero extendZero_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- **The representative at a point.** For a free action a continuous family of classes has, at a
continuous family of points of the space of frames, continuous representatives. -/
theorem continuous_of_continuous_classMk {n k : ℕ} {X : SingularityShape n (k + 1)} {P : Type}
    [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] [T2Space P]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
    (hfree : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (f : P), g • f = f → g = 1)
    {Y : Type*} [TopologicalSpace Y] {v : Y → Excision.ConfigValue X} {u : Y → P}
    (hu : Continuous u) (h : Continuous fun y ↦ classMk (v y) (u y)) : Continuous v := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ fun W hW ↦ ?_
  have hrot : ∀ᶠ p : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ × Excision.ConfigValue X in
      𝓝 (1, v y₀), pointRotate p.1 p.2 ∈ W :=
    (continuous_pointRotate (X := X)).continuousAt.eventually
      (show W ∈ 𝓝 (pointRotate 1 (v y₀)) by rwa [pointRotate_one])
  rw [nhds_prod_eq, eventually_prod_iff] at hrot
  obtain ⟨pG, hG, pV, hV, hGV⟩ := hrot
  obtain ⟨G, hGsub, hGo, hG1⟩ := eventually_nhds_iff.1 hG
  obtain ⟨V, hVsub, hVo, hVm⟩ := eventually_nhds_iff.1 hV
  have hcpt : IsCompact (Gᶜ : Set (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) :=
    have := Matrix.compactSpace_orthogonalGroup (n - (k + 1))
    hGo.isClosed_compl.isCompact
  have hev : ∀ᶠ z : P × P in 𝓝 (u y₀, u y₀), ∀ g ∈ Gᶜ, g • z.1 ≠ z.2 := by
    refine hcpt.eventually_forall_of_forall_eventually fun g hg ↦ ?_
    have hopen : IsOpen {q : (P × P) × Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ |
        q.2 • q.1.1 ≠ q.1.2} :=
      isOpen_ne_fun (continuous_snd.smul (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst)
    exact hopen.mem_nhds (show g • u y₀ ≠ u y₀ from fun e ↦ hg (hfree g _ e ▸ hG1))
  rw [nhds_prod_eq] at hev
  obtain ⟨p₁, hp₁, p₂, hp₂, hpp⟩ := eventually_prod_iff.1 hev
  obtain ⟨U, hUsub, hUo, hUm⟩ := eventually_nhds_iff.1 (hp₁.and hp₂)
  have : ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P := inferInstance
  have hopen : IsOpen ((fun x : Excision.ConfigValue X × P ↦ classMk x.1 x.2) '' (V ×ˢ U)) :=
    isOpenQuotientMap_classMk.isOpenMap _ (hVo.prod hUo)
  refine mem_map.2 ?_
  filter_upwards [(hopen.preimage h).mem_nhds
      (show y₀ ∈ _ from ⟨(v y₀, u y₀), ⟨hVm, hUm⟩, rfl⟩),
    (hUo.preimage hu).mem_nhds (show u y₀ ∈ U from hUm)] with y hy hyU
  obtain ⟨⟨v', u'⟩, ⟨hv', hu'⟩, he⟩ := hy
  obtain ⟨g, hg, hgu⟩ := classMk_eq_classMk_iff.1 he
  show v y ∈ W
  rw [← hg]
  refine hGV (hGsub g ?_) (hVsub v' hv')
  by_contra hgG
  exact hpp (hUsub u' hu').1 (hUsub (u y) hyU).2 g hgG hgu

variable {n k m M N r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
  {hM : k ≤ M} {hr : k ≤ r}

/-- The point of the double from which a point of the collar is moved. -/
def backPoint (k : ℕ) {n l : ℕ} (z : Point n l) : Point n l :=
  ((collarBack k z.1.1, z.1.2), z.2)

/-- Reading back is continuous. -/
theorem continuous_backPoint (k : ℕ) {n l : ℕ} :
    Continuous (backPoint k : Point n l → Point n l) := by
  refine ((Continuous.prodMk ?_ (by fun_prop))).prodMk continuous_snd
  exact (continuous_push (bulkCoord_injective k)).comp
    (continuous_pi fun p ↦ (continuous_apply (wallCoord k p)).comp
      (continuous_fst.comp continuous_fst))

/-- **A local retraction onto the double.** Near each of its points the double of the stratum of
a part next to the deepest one is, among the points whose placed points lie in the family, a
continuous retract. -/
theorem IsClassConfig.exists_retraction (hk : k < n) (hσ : IsClassConfig σ) {β : Fin m}
    {x₀ : Point n a.len} (hx₀ : x₀ ∈ classDouble σ β k) :
    ∃ (U : Set (Point n a.len)) (ρ : Point n a.len → Point n a.len),
      IsOpen U ∧ x₀ ∈ U ∧ ContinuousOn ρ U ∧ MapsTo ρ U (doubleOn σ univ) ∧
        ∀ x ∈ U, x ∈ doubleOn σ univ → ρ x = x := by
  obtain ⟨N₁, hN₁, hfam⟩ := ((hσ β).isBordismFamilyOfDim_classDouble hk.le).exists_chart
  let q : Point n a.len → ((Fin N₁ → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex a.len :=
    fun x ↦ (projLinear n N₁ x.1, x.2)
  have hq : ∀ x ∈ classDouble σ β k, inclPoint N₁ (q x) = x :=
    fun x hx ↦ inclPoint_projLinear (hN₁ x hx)
  have hqc : Continuous q :=
    ((projLinear n N₁).continuous.comp continuous_fst).prodMk continuous_snd
  obtain ⟨Φ, L, hsrc, -, hfst, -, -, hmem⟩ := hfam (q x₀)
    (show inclPoint N₁ (q x₀) ∈ classDouble σ β k by rw [hq _ hx₀]; exact hx₀)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective L.subtype L.ker_subtype
  let π : ((Fin N₁ → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin N₁ → ℝ) × (Fin n → ℝ) :=
    (L.subtype.comp p).toContinuousLinearMap
  have hπL : ∀ v, π v ∈ L := fun v ↦ (p v).2
  have hπ : ∀ v ∈ L, π v = v := fun v hv ↦
    congrArg Subtype.val (LinearMap.congr_fun hp ⟨v, hv⟩)
  have hΦ : ∀ y ∈ Φ.source, Φ y = ((Φ y).1, y.2) := fun y hy ↦ Prod.ext rfl (hfst y hy)
  let W : Set (((Fin N₁ → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex a.len) :=
    Φ.source ∩ (fun y ↦ (π (Φ y).1, y.2)) ⁻¹' Φ.target
  have hflat : ContinuousOn (fun y ↦ (π (Φ y).1, y.2)) Φ.source :=
    ((π.continuous.comp continuous_fst).comp_continuousOn Φ.continuousOn).prodMk
      continuous_snd.continuousOn
  have hWo : IsOpen W := hflat.isOpen_inter_preimage Φ.open_source Φ.open_target
  have hfix : ∀ y ∈ Φ.source, inclPoint N₁ y ∈ classDouble σ β k →
      y ∈ W ∧ Φ.symm (π (Φ y).1, y.2) = y := fun y hy hyS ↦ by
    have he : (π (Φ y).1, y.2) = Φ y := by rw [hπ _ ((hmem y hy).1 hyS), ← hΦ y hy]
    exact ⟨⟨hy, by rw [mem_preimage, he]; exact Φ.map_source hy⟩, by rw [he, Φ.left_inv hy]⟩
  have hpart : ∀ᶠ y in 𝓝 (placePoint k x₀),
      y ∈ σ.family.total → y ∈ σ.family.part β := by
    filter_upwards [((σ.family.isOpenPullback_part β) _ hx₀).2] with y hy ht
    simp only [Canon.TopologicalSimplex.map_id] at hy
    exact hy.2 ht
  obtain ⟨O, hO, hOo, hx₀O⟩ := eventually_nhds_iff.1 hpart
  refine ⟨q ⁻¹' W ∩ placePoint k ⁻¹' O,
    fun x ↦ inclPoint N₁ (Φ.symm (π (Φ (q x)).1, (q x).2)),
    (hWo.preimage hqc).inter (hOo.preimage (Excision.continuous_placePoint k)),
    ⟨(hfix _ hsrc (by rw [hq _ hx₀]; exact hx₀)).1, hx₀O⟩, ?_, fun x ⟨⟨hxs, hxt⟩, _⟩ ↦ ?_,
    fun x ⟨⟨hxs, _⟩, hxO⟩ hxd ↦ ?_⟩
  · exact (continuous_inclPoint N₁).comp_continuousOn
      (Φ.symm.continuousOn.comp (hflat.comp hqc.continuousOn fun x hx ↦ hx.1.1)
        fun x hx ↦ hx.1.2)
  · refine ⟨trivial, β, ?_⟩
    show Φ.symm (π (Φ (q x)).1, (q x).2) ∈ inclPoint N₁ ⁻¹' classDouble σ β k
    rw [hmem _ (Φ.map_target hxt), Φ.right_inv hxt]
    exact hπL _
  · obtain ⟨-, β', hβ'⟩ := hxd
    have hxβ : x ∈ classDouble σ β k := hO _ hxO (σ.family.mem_total_of_mem_part hβ')
    show inclPoint N₁ _ = x
    rw [(hfix _ hxs (by rw [hq _ hxβ]; exact hxβ)).2, hq _ hxβ]

namespace IsOffsetData

variable [T2Space (X.Frame (Fin.last k).succ)]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (X.Frame (Fin.last k).succ)]

/-- **The walls of offsets are regular.** -/
theorem isRegularWalls_offsetWalls (hk : k < n) (hX : IsLinkData X) (hσ : IsClassConfig σ)
    (hι : IsOffsetData σ univ ι h hM hr) (j : ℕ) :
    IsRegularWalls
      {w : ((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
          ((ℕ → ℝ) × (ℕ → ℝ)) |
        ∃ β c, ∃ z ∈ identifiedReps σ (offsetWalls σ ι h) β c,
          z.1 = w.1.1.1 ∧ z.2.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ z.2.walls j} := by
  classical
  set S := {w : ((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ)) |
    ∃ β c, ∃ z ∈ identifiedReps σ (offsetWalls σ ι h) β c,
      z.1 = w.1.1.1 ∧ z.2.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ z.2.walls j} with hSdef
  let Y : Set (Point n a.len × X.Frame (Fin.last k).succ) :=
    {p | ∃ β v, (p.1, (v, p.2)) ∈ liftStrata σ β ∧ Excision.codim v = k}
  have key : ∀ w ∈ S, ∃ (β : Fin m) (v : Excision.ConfigValue (pointShape n k))
      (hj : j < k + 1) (e U : Fin M → ℝ),
      (backPoint k w.1.1.1, (v, w.1.1.2)) ∈ liftStrata σ β ∧ Excision.codim v = k ∧
        w.1.2.1 = extendZero M e ∧ w.1.2.2.1 = extendZero M U ∧
        e ∈ pointLink σ ⟨j, hj⟩ M (backPoint k w.1.1.1) ∧
        w.2 = offsetValue ι h ⟨j, hj⟩ (backPoint k w.1.1.1) v.2 e U w.1.2.2.2 := by
    rintro w ⟨β, c, z, hz, h₁, h₂, hw⟩
    obtain ⟨hzm, hzw⟩ := mem_identifiedReps_iff.1 hz
    obtain ⟨x, v, hS, hc, hx⟩ := (hσ β).exists_lift_of_movedLift hk hzm
    have hback : backPoint k w.1.1.1 = x := by
      rw [← h₁, hx]
      exact Prod.ext (Prod.ext
        (collarBack_collarMove ((hσ β).isPointSupported hk hS).1) rfl) rfl
    rw [hzw, hx] at hw
    dsimp only at hS hw
    rw [h₂] at hS hw
    rw [mem_offsetWalls_iff hk hX hσ hι hS hc] at hw
    obtain ⟨hj, e, U, ⟨rep, hrep, hspan⟩, he, hU, hval⟩ := hw
    obtain ⟨hmem, -⟩ := wall_data hk hX hσ hι hS hc hrep hspan hU
    rw [hback]
    exact ⟨β, v, hj, e, U, hS, hc, he, hU, hmem, hval⟩
  by_cases hj : j < k + 1
  swap
  · refine ⟨⟨fun _ ↦ 0, continuousOn_const, fun w hw ↦ ?_⟩, fun w hw ↦ ?_⟩ <;>
      exact absurd (key w hw).choose_spec.choose_spec.choose hj
  set jf : Fin (k + 1) := ⟨j, hj⟩
  -- the representative over a point and a frame
  choose βc vc hvc hvk using fun p : Y ↦ p.2
  have hfree : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
      (f : X.Frame (Fin.last k).succ), g • f = f → g = 1 :=
    hX.eq_one_of_smul_eq (Fin.last k).succ
  have hvcont : Continuous vc := by
    have hsmul : ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
        (X.Frame (Fin.last k).succ) :=
      ‹ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
        (X.Frame (Fin.last k).succ)›
    refine continuous_of_continuous_classMk hfree (u := fun p : Y ↦ p.1.2)
      (continuous_snd.comp continuous_subtype_val) ?_
    choose hw hval using fun p : Y ↦
      (hσ (βc p)).exists_place_of_mem_liftStrata hk.le (hvc p) (hvk p)
    refine Continuous.congr ?_ hval
    exact (σ.str : TangentField
      (classType (pointShape n k) (X.Frame (Fin.last k).succ))
      σ.family.total).continuous_value.comp
        (((Excision.continuous_placePoint k).comp
          (continuous_fst.comp continuous_subtype_val)).subtype_mk
          fun p ↦ σ.family.mem_total_of_mem_part (hw p))
  have hveq : ∀ (p : Y) (β : Fin m) (v : Excision.ConfigValue (pointShape n k)),
      (p.1.1, (v, p.1.2)) ∈ liftStrata σ β → Excision.codim v = k → vc p = v := fun p β v hv hc ↦ by
    obtain ⟨-, g, hg, hgu⟩ := hσ.exists_pointRotate_eq hk.le (hvc p) hv (hvk p) hc
    rw [hfree g _ hgu] at hg
    exact (pointRotate_one _).symm.trans hg
  refine ⟨?_, fun w₀ hw₀ ↦ ?_⟩
  · let arg : (Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) →
        Point n a.len × (Fin M → ℝ) := fun x ↦ (backPoint k x.1.1, fun p ↦ x.2.1 p)
    let g : (Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) →
        (ℕ → ℝ) × (ℕ → ℝ) := fun x ↦
      if hx : (backPoint k x.1.1, x.1.2) ∈ Y then
        offsetValue ι h jf (arg x).1 (vc ⟨_, hx⟩).2 (arg x).2 (fun p ↦ x.2.2.1 p) x.2.2.2
      else 0
    have hdom : ∀ w ∈ S, (backPoint k w.1.1.1, w.1.1.2) ∈ Y ∧
        (arg w.1).1 ∈ doubleOn σ univ ∧ (arg w.1).2 ∈ pointLink σ jf M (arg w.1).1 := by
      intro w hw
      obtain ⟨β, v, _, e, U, hS, hc, he, -, hmem, -⟩ := key w hw
      refine ⟨⟨β, v, hS, hc⟩, ((hσ β).mem_doubleOn hk hS hc).1, ?_⟩
      show (fun p : Fin M ↦ w.1.2.1 p) ∈ _
      rw [show (fun p : Fin M ↦ w.1.2.1 p) = e from funext fun p ↦ by
        rw [he]
        exact dif_pos p.isLt]
      exact hmem
    refine ⟨g, ?_, fun w hw ↦ ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      let D := Prod.fst '' S
      have hy : ∀ x : D, (backPoint k x.1.1.1, x.1.1.2) ∈ Y ∧
          (arg x.1).1 ∈ doubleOn σ univ ∧ (arg x.1).2 ∈ pointLink σ jf M (arg x.1).1 := by
        rintro ⟨_, w, hw, rfl⟩
        exact hdom w hw
      show Continuous (fun x : D ↦ g x.1)
      refine Continuous.congr (f := fun x : D ↦ offsetValue ι h jf (arg x.1).1
        (vc ⟨_, (hy x).1⟩).2 (arg x.1).2 (fun p ↦ x.1.2.2.1 p) x.1.2.2.2) ?_
        fun x ↦ by simp only [g, dif_pos (hy x).1]
      have hfst : Continuous fun x : D ↦ x.1.1 := continuous_fst.comp continuous_subtype_val
      have hsnd : Continuous fun x : D ↦ x.1.2 := continuous_snd.comp continuous_subtype_val
      have harg : Continuous fun x : D ↦ arg x.1 :=
        ((continuous_backPoint k).comp (continuous_fst.comp hfst)).prodMk
          (continuous_pi fun p ↦ (continuous_apply _).comp (continuous_fst.comp hsnd))
      have hU : Continuous fun x : D ↦ fun p : Fin M ↦ x.1.2.2.1 p :=
        continuous_pi fun p ↦ (continuous_apply _).comp
          (continuous_fst.comp (continuous_snd.comp hsnd))
      have hder : ∀ q : ℕ, Continuous fun x : D ↦
          iteratedFDeriv ℝ q (ι jf (arg x.1).1) (arg x.1).2 := fun q ↦
        ((hι.smooth jf).2 q).comp_continuous harg fun x ↦ ⟨(hy x).2.1, trivial⟩
      have hval : Continuous fun x : D ↦ ι jf (arg x.1).1 (arg x.1).2 := by
        simpa [Function.comp_def] using
          (continuous_eval_const (F := (Fin M → ℝ) [×0]→L[ℝ] (Fin r → ℝ))
            (0 : Fin 0 → Fin M → ℝ)).comp (hder 0)
      have hfd : Continuous fun x : D ↦
          fderiv ℝ (ι jf (arg x.1).1) (arg x.1).2 (fun p : Fin M ↦ x.1.2.2.1 p) := by
        have := continuous_eval.comp₂ (hder 1)
          (continuous_pi fun _ : Fin 1 ↦ hU)
        simpa [iteratedFDeriv_one_apply] using this
      have hbox : Continuous fun x : D ↦
          projLinear n N (boxComb (k + 1) (vc ⟨_, (hy x).1⟩).2 x.1.2.2.2) :=
        (projLinear n N).continuous.comp ((continuous_boxComb (c := k + 1)).comp
          (((continuous_snd.comp hvcont).comp
            (((continuous_backPoint k).comp (continuous_fst.comp hfst)).prodMk
              (continuous_snd.comp hfst) |>.subtype_mk fun x ↦ (hy x).1)).prodMk
            (continuous_snd.comp (continuous_snd.comp hsnd))))
      have hlift : Continuous fun x : D ↦
          h jf ((arg x.1).1, ι jf (arg x.1).1 (arg x.1).2)
            (projLinear n N (boxComb (k + 1) (vc ⟨_, (hy x).1⟩).2 x.1.2.2.2)) :=
        ((hι.continuous_lift jf).comp_continuous
          ((continuous_fst.comp harg).prodMk hval)
          fun x ↦ ⟨(hy x).2.1, _, (hy x).2.2, rfl⟩).clm_apply hbox
      exact ((linkLift k r).continuous_of_finiteDimensional.comp hval).prodMk
        ((linkLift k r).continuous_of_finiteDimensional.comp (hfd.add hlift))
    · obtain ⟨β, v, _, e, U, hS, hc, he, hU, -, hval⟩ := key w hw
      have hp : (backPoint k w.1.1.1, w.1.1.2) ∈ Y := ⟨β, v, hS, hc⟩
      simp only [g, dif_pos hp, hveq ⟨_, hp⟩ β v hS hc]
      rw [hval]
      congr 1
      · funext p
        show e p = w.1.2.1 p
        rw [he]
        simp [extendZero]
      · funext p
        show U p = w.1.2.2.1 p
        rw [hU]
        simp [extendZero]
  · obtain ⟨β₀, v₀, -, -, -, hS₀, hc₀, -⟩ := key w₀ hw₀
    obtain ⟨W, ρ, hWo, hmem₀, hρc, hρmaps, hρfix⟩ := hσ.exists_retraction hk
      ((hσ β₀).mem_classDouble_of_mem_liftStrata hk.le hS₀ hc₀).1
    let R := (Finset.range r).sup fun p ↦ linkCoord (k + 1) k p + 1
    have hR : ∀ p < r, linkCoord (k + 1) k p < R := fun p hp ↦
      Nat.lt_of_succ_le (Finset.le_sup (f := fun p ↦ linkCoord (k + 1) k p + 1)
        (Finset.mem_range.2 hp))
    let L := Extend.linkEmbFin r R (k + 1) k
    have hL : ∀ y, extendZero R (L y) = linkLift k r y := fun y ↦
      Extend.extendZero_linkEmbFin k.le_succ hR y
    have hmaps : MapsTo (fun z ↦ ρ (backPoint k z)) (backPoint k ⁻¹' W) (doubleOn σ univ) :=
      fun z hz ↦ hρmaps hz
    refine ⟨backPoint k ⁻¹' W, hWo.preimage (continuous_backPoint k), hmem₀, M, R,
      fun z e ↦ L (ι jf (ρ (backPoint k z)) e),
      ⟨fun z hz ↦ L.contDiff.comp ((hι.smooth jf).1 _ (hmaps hz)), fun q ↦ ?_⟩,
      fun w hw hwW h0 ↦ ?_⟩
    · refine ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin q ↦ Fin M → ℝ) (Fin r → ℝ) (Fin R → ℝ) L).continuous.comp_continuousOn
          (((hι.smooth jf).2 q).comp
            (((hρc.comp (continuous_backPoint k).continuousOn fun _ hx ↦ hx).comp
              continuous_fst.continuousOn fun _ hx ↦ hx.1).prodMk continuous_snd.continuousOn)
            fun x hx ↦ ⟨hmaps hx.1, trivial⟩)).congr fun x hx ↦ ?_
      exact L.iteratedFDeriv_comp_left ((hι.smooth jf).1 _ (hmaps hx.1)).contDiffAt
        (mod_cast le_top)
    · obtain ⟨β, v, _, e, U, hS, hc, he, hU, -, hval⟩ := key w hw
      have hx := ((hσ β).mem_doubleOn hk hS hc).1
      have hfix : ρ (backPoint k w.1.1.1) = backPoint k w.1.1.1 := hρfix _ hwW hx
      refine ⟨e, U, he, hU, hval.trans ?_⟩
      have hd := ((hι.smooth jf).1 _ hx).differentiable (by simp) e
      simp only [hfix]
      rw [show (fun e' ↦ L (ι jf (backPoint k w.1.1.1) e')) = L ∘ ι jf (backPoint k w.1.1.1)
        from rfl, fderiv_comp e L.differentiableAt hd, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.comp_apply, hL, hL, h0]
      simp only [offsetValue]
      rw [show boxComb (k + 1) v.2 (0 : Fin n → ℝ) = 0 from map_zero (boxCombₗ (k + 1) v.2),
        map_zero, map_zero, add_zero]

end IsOffsetData

end CobordismSingularities.Collar
