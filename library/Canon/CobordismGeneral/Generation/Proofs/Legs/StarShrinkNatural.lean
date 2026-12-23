import Canon.CobordismGeneral.Generation.Proofs.Analysis.InclDeriv
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarChange
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarShrink
import Canon.CobordismGeneral.Generation.Proofs.Star.Chart

/-!
# The blow-up of a star family does not depend on the chart

In each member a change of coordinates between two charts of a star family, blown up across the
axis, takes the points of the blown-up patch of one chart to those of the other, keeping the times,
the pushed frames and the labels.  So the two charts give the same families at every stage.

## Main results

* `CobordismGeneral.Generation.inclLinear_blowPosition_congr`.
* `CobordismGeneral.Generation.IsMemberChange.inclLinear_blowParam`.
* `CobordismGeneral.Generation.labelled_blowPatches_eq`.
* `CobordismGeneral.Generation.BirthChart.exists_isMemberChange`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.DimensionOne (shiftCoords keepCoords oddCoords)
open CobordismLow.Patches (padCoords padCoords_apply_of_lt padCoords_apply_of_le)
open CobordismGeneral.Sites (evenCoords inclLinear_fst)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j N N' : ℕ} {p : Fin (j + 2)}

/-- The blown positions in `ℝ^∞`, read from the difference and the point of the axis there. -/
theorem inclLinear_blowPosition_fst (l : ℝ) (D : (Fin N → ℝ) × Coord (j + 2)) (a : Fin N → ℝ)
    (t : Coord (j + 2)) (i : ℕ) :
    (inclLinear (j + 2) (blowCoords j N) (blowPosition l D a, t)).1 i =
      (1 - l) * ((inclLinear (j + 2) N D).1 i + (1 - l) * (inclLinear (j + 2) N (a, t)).1 i) +
        l * (if i % 2 = 1 then (inclLinear (j + 2) N D).1 (i / 2) +
          (1 - l) * (inclLinear (j + 2) N (a, t)).1 (i / 2) else 0) +
        l * (if h : i % 2 = 0 ∧ i / 2 < j + 2 then lowerPart j D.2 ⟨i / 2, h.2⟩ else 0) := by
  obtain ⟨D₁, D₂⟩ := D
  simp only [inclLinear_fst]
  by_cases hi : i < blowCoords j N
  · rw [dif_pos hi]
    have hs : padCoords (2 * N + 3) (blowCoords j N) (shiftCoords N l (D₁ + (1 - l) • a)) ⟨i, hi⟩ =
        (1 - l) * ((if h : i < N then D₁ ⟨i, h⟩ else 0) +
            (1 - l) * (if h : i < N then a ⟨i, h⟩ else 0)) +
          l * (if i % 2 = 1 then (if h : i / 2 < N then D₁ ⟨i / 2, h⟩ else 0) +
            (1 - l) * (if h : i / 2 < N then a ⟨i / 2, h⟩ else 0) else 0) := by
      by_cases h : i < 2 * N + 3
      · rw [padCoords_apply_of_lt _ _ h]
        by_cases h₁ : i < N <;> by_cases h₂ : i % 2 = 1 <;> by_cases h₃ : i / 2 < N <;>
          simp [shiftCoords, keepCoords, oddCoords, h₁, h₂, h₃]
      · rw [padCoords_apply_of_le _ _ (show 2 * N + 3 ≤ _ from not_lt.1 h)]
        simp [show ¬i < N by omega, show ¬i / 2 < N by omega]
    have he : evenCoords (j + 1) (blowCoords j N) (lowerPart j D₂) ⟨i, hi⟩ =
        if h : i % 2 = 0 ∧ i / 2 < j + 2 then lowerPart j D₂ ⟨i / 2, h.2⟩ else 0 := by
      simp only [evenCoords, ContinuousLinearMap.coe_pi']
      split_ifs <;> rfl
    simp only [blowPosition, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs, he]
  · have hi' : 2 * N + 3 + 2 * (j + 2) ≤ i := not_lt.1 hi
    rw [dif_neg hi]
    simp [show ¬i < N by omega, show ¬i / 2 < N by omega, show ¬i / 2 < j + 2 by omega]

/-- **The blown positions do not see the number of coordinates.** -/
theorem inclLinear_blowPosition_congr {D : (Fin N → ℝ) × Coord (j + 2)}
    {D' : (Fin N' → ℝ) × Coord (j + 2)} {a : Fin N → ℝ} {a' : Fin N' → ℝ}
    {t : Coord (j + 2)}
    (hD : inclLinear (j + 2) N' D' = inclLinear (j + 2) N D)
    (ha : ∀ i, (inclLinear (j + 2) N' (a', t)).1 i = (inclLinear (j + 2) N (a, t)).1 i) (l : ℝ) :
    inclLinear (j + 2) (blowCoords j N') (blowPosition l D' a', t) =
      inclLinear (j + 2) (blowCoords j N) (blowPosition l D a, t) := by
  have h₂ : D'.2 = D.2 := congrArg Prod.snd hD
  refine Prod.ext (funext fun i ↦ ?_) rfl
  rw [inclLinear_blowPosition_fst, inclLinear_blowPosition_fst, hD, ha, ha, h₂]

namespace IsMemberChange

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {k : Fin (j + 2) → ℕ}
  {B : MovingGrid P k} {φ : Coord (j + 2) × P → (Fin N → ℝ) × Coord (j + 2)}
  {φ' : Coord (j + 2) × P → (Fin N' → ℝ) × Coord (j + 2)}
  {dom dom' : Set (Coord (j + 2) × P)} {F F' : Coord (j + 2) × P → ℝ}
  (h : IsAxisPatch p B dom (fun q ↦ (φ q).2) F) (h' : IsAxisPatch p B dom' (fun q ↦ (φ' q).2) F')
  (hφ : IsSmoothAlongFibres φ dom) (hφ' : IsSmoothAlongFibres φ' dom')
include h h'

/-- **The blown change keeps the scaled times**, also at scale zero. -/
theorem scaledTimes_blownChange {s : P} {ψ : Coord (j + 2) → Coord (j + 2)}
    (hψ : IsMemberChange p φ φ' dom dom' s ψ) {u : Coord (j + 2)} {r : ℝ} (c : ℝ)
    (hu : (u, s, r) ∈ blowDom p dom) :
    scaledTimes p (fun q ↦ (φ' q).2) F' (blownChange p ψ (u, s, r), s, r, c) =
      scaledTimes p (fun q ↦ (φ q).2) F (u, s, r, c) := by
  have hdom := h.isOpen
  have hne : ∀ t, t ≠ 0 → (u, s, t) ∈ blowDom p dom →
      scaledTimes p (fun q ↦ (φ' q).2) F' (blownChange p ψ (u, s, t), s, t, c) =
        scaledTimes p (fun q ↦ (φ q).2) F (u, s, t, c) := fun t ht hut ↦ by
    have hS := hψ.axisScale_blownChange hdom hut
    have hp := hψ.blownChange_self hdom hut
    have hu' := hψ.blownChange_mem hdom hut
    have hT : (φ' (ψ (axisScale p t u), s)).2 = (φ (axisScale p t u, s)).2 :=
      congrArg Prod.snd (hψ.point_eq _ hut.2)
    have hA : (φ' (Pi.single p (u p), s)).2 = (φ (Pi.single p (u p), s)).2 := by
      have e := congrArg Prod.snd (hψ.point_eq _ hut.1)
      rw [hψ.apply_single _ hut.1] at e
      exact e
    funext i
    rcases eq_or_ne i (Fin.last (j + 1)) with rfl | hi
    · have hFA : F' (Pi.single p (u p), s) = F (Pi.single p (u p), s) := by
        rw [← h'.last _ (hψ.apply_single _ hut.1 ▸ hψ.mapsTo _ hut.1), ← h.last _ hut.1]
        exact congrFun hA _
      have hFS : F' (ψ (axisScale p t u), s) = F (axisScale p t u, s) := by
        rw [← h'.last _ (hψ.mapsTo _ hut.2), ← h.last _ hut.2]
        exact congrFun hT _
      rw [IsAxisPatch.scaledTimes_last, IsAxisPatch.scaledTimes_last]
      simp only [hp, hFA]
      have e₁ := sq_mul_axisZoom p h'.smooth_func h'.isAxisFunction (blownChange p ψ (u, s, t)) s t
      have e₂ := sq_mul_axisZoom p h.smooth_func h.isAxisFunction u s t
      rw [hS, hp, hFS, hFA] at e₁
      rw [mul_left_cancel₀ (pow_ne_zero 2 ht) (e₁.trans e₂.symm)]
    · by_cases hr : (i : ℕ) < j ∧ j ≤ (i : ℕ) + p
      · rw [h'.scaledTimes_row hu' hr.1 hr.2, h.scaledTimes_row hut hr.1 hr.2]
        simp only [hp]
        have e₁ := h'.row _ hu'.2 (by simpa [hp] using hu'.1) i hr.1 hr.2
        have e₂ := h.row _ hut.2 (by simpa using hut.1) i hr.1 hr.2
        simp only [hS, axisScale_self] at e₁ e₂
        rw [hT, e₂, hp, hA, add_left_inj] at e₁
        rw [← hS, rowPart_axisScale, rowPart_axisScale, Pi.smul_apply, Pi.smul_apply] at e₁
        rw [hA, smul_right_injective ℝ ht e₁.symm]
      · rw [IsAxisPatch.scaledTimes_of_ne hi, IsAxisPatch.scaledTimes_of_ne hi,
          rowPart_of_not p hr, rowPart_of_not p hr]
        simp only [hS, hT]
  rcases eq_or_ne r 0 with rfl | hr
  · have hO := h.isOpen_scaledDom
    have hl : Continuous fun t : ℝ ↦ (u, s, t, c) := by fun_prop
    refine ((ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (f := fun t ↦ scaledTimes p (fun q ↦ (φ' q).2) F' (blownChange p ψ (u, s, t), s, t, c))
      (g := fun t ↦ scaledTimes p (fun q ↦ (φ q).2) F (u, s, t, c)) ?_ ?_).1
      (eventually_nhdsWithin_iff.2 (eventually_of_mem ((hO.preimage hl).mem_nhds hu)
        fun t hut ht ↦ hne t ht hut))).eq_of_nhds
    · exact (h'.isSmoothAlongFibres_scaledTimes.continuousOn.continuousAt
        (h'.isOpen_scaledDom.mem_nhds (hψ.blownChange_mem hdom hu))).comp
          (f := fun t ↦ (blownChange p ψ (u, s, t), s, t, c))
          ((hψ.continuousAt_blownChange hdom hu).prodMk (by fun_prop))
    · exact (h.isSmoothAlongFibres_scaledTimes.continuousOn.continuousAt
        (hO.mem_nhds hu)).comp (f := fun t ↦ (u, s, t, c)) hl.continuousAt
  · exact hne r hr hu

include hφ hφ'
variable {S : BlowStage P Q} {z : Coord (j + 2) × Q} {ψ : Coord (j + 2) → Coord (j + 2)}
  (hψ : IsMemberChange p φ φ' dom dom' (S.base z.2) ψ)
include hψ

/-- **The blown change keeps the points of the stages.** -/
theorem inclLinear_blowParam (hz : S.lift z ∈ scaledDom p dom) :
    inclLinear (j + 2) (blowCoords j N') (blowParam p φ' F' S
        (blownChange p ψ (z.1, S.base z.2, S.scale z.2), z.2)) =
      inclLinear (j + 2) (blowCoords j N) (blowParam p φ F S z) := by
  have hu : (z.1, S.base z.2, S.scale z.2) ∈ blowDom p dom := hz
  unfold blowParam BlowStage.lift
  simp only
  rw [scaledTimes_blownChange h h' hψ _ hu, hψ.blownChange_self h.isOpen hu]
  refine inclLinear_blowPosition_congr (hψ.inclLinear_axisBlow h.isOpen hφ hφ' hu) (fun i ↦ ?_) _
  have e := hψ.point_eq _ hu.1
  rw [hψ.apply_single _ hu.1] at e
  rw [inclLinear_fst, inclLinear_fst]
  exact ((inclLinear_fst _ _ i).symm.trans
    (congrArg (fun e : Ambient (j + 2) ↦ e.1 i) e)).trans (inclLinear_fst _ _ i)

/-- The derivatives of the stages agree along the blown change. -/
theorem inclLinear_fibreDeriv_blowParam (hz : S.lift z ∈ scaledDom p dom) (v : Coord (j + 2)) :
    inclLinear (j + 2) (blowCoords j N') (fibreDeriv (blowParam p φ' F' S)
        (blownChange p ψ (z.1, S.base z.2, S.scale z.2), z.2)
        (fibreDeriv (blownChange p ψ) (z.1, S.base z.2, S.scale z.2) v)) =
      inclLinear (j + 2) (blowCoords j N) (fibreDeriv (blowParam p φ F S) z v) := by
  obtain ⟨u, w⟩ := z
  have hu : (u, S.base w, S.scale w) ∈ blowDom p dom := hz
  have h₁ : HasFDerivAt
      (fun e ↦ blowParam p φ' F' S (blownChange p ψ (e, S.base w, S.scale w), w))
      ((fibreDeriv (blowParam p φ' F' S) (blownChange p ψ (u, S.base w, S.scale w), w)).comp
        (fibreDeriv (blownChange p ψ) (u, S.base w, S.scale w))) u :=
    HasFDerivAt.comp (g := fun e ↦ blowParam p φ' F' S (e, w)) u
      ((isSmoothAlongFibres_blowParam h' hφ').hasFDerivAt
        (q := (blownChange p ψ (u, S.base w, S.scale w), w)) (hψ.blownChange_mem h.isOpen hu))
      ((hψ.isSmoothAlongFibres_blownChange h.isOpen).hasFDerivAt
        (q := (u, S.base w, S.scale w)) (mem_blowDom_slice hu))
  exact inclLinear_congr_of_hasFDerivAt h₁
    ((isSmoothAlongFibres_blowParam h hφ).hasFDerivAt (q := (u, w)) hz)
    (eventually_of_mem (((isOpen_blowDom p h.isOpen).preimage
      (Continuous.prodMk_left (S.base w, S.scale w))).mem_nhds hu) fun e he ↦
        inclLinear_blowParam h h' hφ hφ' (z := (e, w)) hψ he) v

end IsMemberChange

section Labelled

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] [T2Space Q] {m : ℕ}
  {k : Fin (j + 2) → ℕ} {B D : MovingGrid P k} {colour colour' : Fin m → Set (Coord (j + 2) × P)}
  {S : BlowStage P Q}
  {φ : Coord (j + 2) × P → (Fin N → ℝ) × Coord (j + 2)}
  {φ' : Coord (j + 2) × P → (Fin N' → ℝ) × Coord (j + 2)}
  {dom dom' : Set (Coord (j + 2) × P)} {F F' : Coord (j + 2) × P → ℝ}
  {K K' L L' : Coord (j + 2) × P → Fin (j + 2) → Coord (j + 2)}

omit [T2Space Q] in
/-- A change of coordinates of a member carries the blown-up patch of a colour into the other's. -/
theorem blownChange_mem_blowPatches_dom
    (h : IsAxisPatch p B dom (fun q ↦ (φ q).2) F)
    (h' : IsAxisPatch p B dom' (fun q ↦ (φ' q).2) F')
    {frame frame' : Coord (j + 2) × Q → Fin (j + 2) → Coord (j + 2)}
    {β : Fin m} {u : Coord (j + 2)} {w : Q} {ψ : Coord (j + 2) → Coord (j + 2)}
    (hψ : IsMemberChange p φ φ' dom dom' (S.base w) ψ)
    (hcolour : ∀ v, (v, S.base w) ∈ dom →
      (v, S.base w) ∈ colour β → (ψ v, S.base w) ∈ colour' β)
    (hu : (u, w) ∈ (blowPatches p φ F S D dom colour frame).dom β) :
    (blownChange p ψ (u, S.base w, S.scale w), w) ∈
      (blowPatches p φ' F' S D dom' colour' frame').dom β := by
  obtain ⟨⟨hub, hspan⟩, hcol⟩ := hu
  change (u, S.base w, S.scale w) ∈ blowDom p dom at hub
  refine ⟨⟨hψ.blownChange_mem h.isOpen hub, ?_⟩, ?_⟩
  · change scaledTimes p (fun q ↦ (φ' q).2) F'
      (blownChange p ψ (u, S.base w, S.scale w), S.base w, S.scale w, S.factor w) ∈ _
    rw [IsMemberChange.scaledTimes_blownChange h h' hψ _ hub]
    exact hspan
  · change (axisScale p (S.scale w) (blownChange p ψ (u, S.base w, S.scale w)), S.base w) ∈
      colour' β
    rw [hψ.axisScale_blownChange h.isOpen hub]
    exact hcolour _ hub.2 hcol

/-- **The blown-up family does not depend on the chart**: patches with changes of coordinates both
ways in every member, whose frames are pushed to the same vectors and whose labels agree at
common points, give the same labelled families at every stage. -/
theorem labelled_blowPatches_eq
    (h : IsAxisPatch p B dom (fun q ↦ (φ q).2) F)
    (h' : IsAxisPatch p B dom' (fun q ↦ (φ' q).2) F')
    (hφ : IsSmoothAlongFibres φ dom) (hφ' : IsSmoothAlongFibres φ' dom')
    (hinj : ∀ q ∈ dom, Injective (fibreDeriv φ q))
    (hinj' : ∀ q ∈ dom', Injective (fibreDeriv φ' q))
    (hch : ∀ s, ∃ ψ, IsMemberChange p φ φ' dom dom' s ψ)
    (hch' : ∀ s, ∃ ψ, IsMemberChange p φ' φ dom' dom s ψ)
    (hK : ContinuousOn K dom) (hK' : ContinuousOn K' dom')
    (hKK : ∀ v v' s, (v, s) ∈ dom → (v', s) ∈ dom' →
      inclLinear (j + 2) N' (φ' (v', s)) = inclLinear (j + 2) N (φ (v, s)) → ∀ i,
        inclLinear (j + 2) N' (fibreDeriv φ' (v', s) (K' (v', s) i)) =
          inclLinear (j + 2) N (fibreDeriv φ (v, s) (K (v, s) i)))
    (hLL : ∀ v v' s, (v, s) ∈ dom → (v', s) ∈ dom' →
      inclLinear (j + 2) N' (φ' (v', s)) = inclLinear (j + 2) N (φ (v, s)) →
        L' (v', s) = L (v, s))
    (hcolour : ∀ v v' s, (v, s) ∈ dom → (v', s) ∈ dom' →
      inclLinear (j + 2) N' (φ' (v', s)) = inclLinear (j + 2) N (φ (v, s)) →
        ∀ β, (v', s) ∈ colour' β ↔ (v, s) ∈ colour β)
    {frame frame' : Coord (j + 2) × Q → Fin (j + 2) → Coord (j + 2)}
    (hframe : ∀ z, frame z =
      blowFrame p (Fin.last j).castSucc φ K (z.1, S.base z.2, S.scale z.2))
    (hframe' : ∀ z, frame' z =
      blowFrame p (Fin.last j).castSucc φ' K' (z.1, S.base z.2, S.scale z.2))
    (hA : (blowPatches p φ F S D dom colour frame).IsPlaced (D.comap S.base))
    (hA' : (blowPatches p φ' F' S D dom' colour' frame').IsPlaced (D.comap S.base))
    {tag tag' : Fin m → Coord (j + 2) × Q → Fin (j + 2) → Coord (j + 2)}
    (ha : ∀ i, ContinuousOn (tag i) ((blowPatches p φ F S D dom colour frame).dom i))
    (ha' : ∀ i, ContinuousOn (tag' i) ((blowPatches p φ' F' S D dom' colour' frame').dom i))
    (htag : ∀ i z, tag i z = L (axisScale p (S.scale z.2) z.1, S.base z.2))
    (htag' : ∀ i z, tag' i z = L' (axisScale p (S.scale z.2) z.1, S.base z.2))
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, Q)) :
    Sites.labelled hA ha g = Sites.labelled hA' ha' g := by
  set A := blowPatches p φ F S D dom colour frame
  set A' := blowPatches p φ' F' S D dom' colour' frame'
  have hX : ∀ q ∈ dom, (φ q).2 (Fin.last j).castSucc = q.1 p := h.pen
  have hX' : ∀ q ∈ dom', (φ' q).2 (Fin.last j).castSucc = q.1 p := h'.pen
  -- a point of one patch is one of the other, with the same times, colour, frame and label
  have hmove : ∀ (β : Fin m) (u : Coord (j + 2)) (w : Q), (u, w) ∈ A.dom β →
      ∃ u', (u', w) ∈ A'.dom β ∧ A'.point β (u', w) = A.point β (u, w) ∧
        (∀ i, inclLinear (j + 2) (blowCoords j N') (A'.deriv β (u', w) (A'.frame β (u', w) i)) =
          inclLinear (j + 2) (blowCoords j N) (A.deriv β (u, w) (A.frame β (u, w) i))) ∧
        tag' β (u', w) = tag β (u, w) := fun β u w hu ↦ by
    obtain ⟨ψ, hψ⟩ := hch (S.base w)
    have hub : (u, S.base w, S.scale w) ∈ blowDom p dom := hu.1.1
    have hS := hψ.axisScale_blownChange h.isOpen hub
    refine ⟨blownChange p ψ (u, S.base w, S.scale w),
      blownChange_mem_blowPatches_dom h h' hψ (fun v hv hc ↦
        (hcolour _ _ _ hv (hψ.mapsTo v hv) (hψ.point_eq v hv) β).2 hc) hu,
      IsMemberChange.inclLinear_blowParam h h' hφ hφ' (z := (u, w)) hψ hub, fun i ↦ ?_, ?_⟩
    · change inclLinear (j + 2) _ (fibreDeriv (blowParam p φ' F' S) _ (frame' _ i)) =
        inclLinear (j + 2) _ (fibreDeriv (blowParam p φ F S) _ (frame _ i))
      rw [hframe, hframe', ← hψ.fibreDeriv_blownChange_blowFrame h.isOpen hφ hφ' h'.isOpen hX hX'
        hinj hinj' hK hK' (fun v i hv ↦ ?_) hub i]
      · exact IsMemberChange.inclLinear_fibreDeriv_blowParam h h' hφ hφ' (z := (u, w)) hψ hub _
      · refine hinj' _ (hψ.mapsTo v hv)
          ((LeftInverse.injective projLinear_inclLinear) ?_)
        rw [hψ.inclLinear_fibreDeriv h.isOpen hφ hφ' hv]
        exact (hKK v _ _ hv (hψ.mapsTo v hv) (hψ.point_eq v hv) i).symm
    · rw [htag, htag']
      simp only [hS]
      exact hLL _ _ _ hub.2 (hψ.mapsTo _ hub.2) (hψ.point_eq _ hub.2)
  refine Sites.eq_labelled hA' ha' g rfl (fun β' ↦ Set.ext fun x ↦ ?_) fun i' u' x hu' he' ↦ ?_
  · change x ∈ A.piece g (fun i ↦ A.label i = β') ↔ _
    refine (A.mem_piece_iff g _ x).trans (Iff.trans ?_ (A'.mem_piece_iff g _ x).symm)
    constructor
    · rintro ⟨i, u, hi, hu, he⟩
      obtain ⟨u', hu', hp, -, -⟩ := hmove i u _ hu
      exact ⟨i, u', hi, hu', hp.trans he⟩
    · rintro ⟨i, u', hi, hu', he⟩
      obtain ⟨ψ, hψ⟩ := hch' (S.base (g x.2))
      exact ⟨i, blownChange p ψ (u', S.base (g x.2), S.scale (g x.2)), hi,
        blownChange_mem_blowPatches_dom h' h hψ (fun v hv hc ↦
          (hcolour _ _ _ (hψ.mapsTo v hv) hv (hψ.point_eq v hv).symm i).1 hc) hu',
        (IsMemberChange.inclLinear_blowParam h' h hφ' hφ (z := (u', g x.2)) hψ hu'.1.1).trans he⟩
  · obtain ⟨i, u, hu, he⟩ := (hA.mem_total_family_iff g x).1 x.2
    obtain ⟨u'', hu'', hp, hf, ht⟩ := hmove i u _ hu
    obtain ⟨rfl, rfl⟩ := hA'.inj hu'' hu'
      ((LeftInverse.injective projLinear_inclLinear) (hp.trans (he.trans he'.symm)))
    refine (Sites.value_labelled hA ha g x hu he).trans (Prod.ext (funext fun i ↦ (hf i).symm) ?_)
    exact ht.symm

end Labelled

/-- **Two charts of a star family differ by changes of coordinates in every member.** -/
theorem BirthChart.exists_isMemberChange {m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory}
    {Q : CriticalData (j + 2) → Prop}
    {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a} (C C' : BirthChart p Q σ)
    (s : Canon.TopologicalSimplex a.len) :
    ∃ ψ, IsMemberChange p C.map C'.map C.dom C'.dom s ψ :=
  Generation.exists_isMemberChange p (Fin.last j).castSucc C.isPatch C'.isPatch C.time_axis
    C'.time_axis
    (fun t X hX ↦ ⟨(C.fold_congr C' (s := t) hX).1, by
      have e := (C.fold_congr C' (s := t) hX).2.1
      simp only [BirthChart.axisPoint, inclPoint_eq] at e
      exact e⟩) s

end CobordismGeneral.Generation
