import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Form
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Coordinates
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.FoldWindow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The forms of births are properties of parts

Alignment of a patch with its fold is read on the frame and the label in the coordinates of the
patch, so it is an open condition on the coordinates, and every open set of coordinates is the
patch of an open part.  A fold in a window extends to the parameters nearby and is unchanged at
the parameter, so around a compact set of points of an aligned one it stays aligned: the forms of
births pass from windows to neighbourhoods.

## Main results

* `CobordismLow.Sites.IsPatchOf.exists_isPatchOf_subset`: open sets of coordinates give parts.
* `CobordismLow.Sites.IsAligned.eventually`: alignment is open.
* `CobordismLow.Sites.isAlignedPatch_iff`: alignment read in the coordinates.
* `CobordismLow.Sites.IsBirthForm.window`, `isPartProperty_isBirthForm`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

/-- An open set of coordinates of a patch parametrises an open part of the family. -/
theorem IsPatchOf.exists_isPatchOf_subset {F : FieldType 2} {m N : ℕ} {k : Fin 2 → ℕ}
    {a : SimplexCategory} {σ : StructuredFamily (fieldStructure F) m k a}
    {W : Set (Point 2 a.len)} {dom D : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf σ.family.total W dom φ) (hD : D ⊆ dom) (hDo : IsOpen D) :
    ∃ W' : Set (Point 2 a.len), IsOpen W' ∧ IsPatchOf σ.family.total W' D φ := by
  obtain ⟨N', hN', hfam⟩ := σ.family.isBordismFamily_total.exists_chart
  let L := (projLinear 2 N').comp (inclLinear 2 N)
  have hmem : ∀ q ∈ dom, inclPoint N' (L (φ q), q.2) = inclPoint N (φ q, q.2) ∧
      inclPoint N (φ q, q.2) ∈ σ.family.total := fun q hq ↦ by
    have hp := (h.mem_inter hq).2
    refine ⟨?_, hp⟩
    have e := inclPoint_projLinear (hN' _ hp)
    simp only [inclPoint_eq] at e ⊢
    exact e
  have hψ : IsSmoothAlongFibres (fun q ↦ L (φ q)) D := (h.smooth.mono hD).comp_left L
  obtain ⟨W', hW', hWp⟩ := exists_isPatchOf_of_immersion hN' hfam hDo hψ
    (fun q hq q' hq' he ↦ by
      obtain ⟨he₁, he₂⟩ : L (φ q) = L (φ q') ∧ q.2 = q'.2 := Prod.ext_iff.1 he
      have e₁ : inclPoint N (φ q, q.2) = inclPoint N (φ q', q'.2) := by
        rw [← (hmem q (hD hq)).1, ← (hmem q' (hD hq')).1, he₁, he₂]
      rw [inclPoint_eq, inclPoint_eq] at e₁
      exact h.injOn (hD hq) (hD hq') (Prod.ext (Function.LeftInverse.injective
        projLinear_inclLinear (Prod.ext_iff.1 e₁).1) he₂))
    (fun q hq u v huv ↦ by
      refine h.injective_fibreDeriv q (hD hq) ?_
      let M := (projLinear 2 N).comp (inclLinear 2 N')
      have hev : (fun e ↦ M (L (φ (e, q.2)))) =ᶠ[𝓝 q.1] fun e ↦ φ (e, q.2) :=
        eventually_of_mem ((hDo.preimage (Continuous.prodMk_left q.2)).mem_nhds hq) fun e he ↦ by
          have := congrArg Prod.fst (hmem (e, q.2) (hD he)).1
          simp only [inclPoint_eq] at this
          show projLinear 2 N (inclLinear 2 N' (L (φ (e, q.2)))) = _
          rw [this, projLinear_inclLinear]
      have hd := ((M.hasFDerivAt.comp q.1 (hψ.hasFDerivAt hq)).congr_of_eventuallyEq
        hev.symm).unique (h.smooth.hasFDerivAt (hD hq))
      exact (DFunLike.congr_fun hd u).symm.trans ((congrArg M huv).trans
        (DFunLike.congr_fun hd v)))
    (fun q hq ↦ by rw [(hmem q (hD hq)).1]; exact (hmem q (hD hq)).2)
  refine ⟨W', hW', hDo, h.smooth.mono hD, h.injOn.mono hD,
    fun q hq ↦ h.injective_fibreDeriv q (hD hq), ?_⟩
  rw [← hWp.image_eq]
  exact image_congr fun q hq ↦ ((hmem q (hD hq)).1).symm

/-- The derivatives along the fibres of critical values are continuous. -/
theorem continuous_iteratedDeriv_slice {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    {μ : ℝ × P → ℝ} (hμ : IsSmoothAlongFibres μ univ) (n : ℕ) {f : Z → ℝ} {g : Z → P}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z ↦ iteratedDeriv n (fun x ↦ μ (x, g z)) (f z) := by
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  exact (continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℝ) _).comp
    ((continuousOn_univ.1 (hμ.2 n)).comp (hf.prodMk hg))

/-- Alignment is an open condition on the curvature, the frame and the label. -/
theorem IsAligned.eventually {Z : Type*} [TopologicalSpace Z] {z : Z} {ε : ℝ} {c : Z → ℝ}
    {M : Z → Fin 2 → Fin 2 → ℝ} {a : Z → ℝ × ℝ} (h : IsAligned ε (c z) (M z) (a z))
    (hc : ContinuousAt c z) (hM : ContinuousAt M z) (ha : ContinuousAt a z) :
    ∀ᶠ w in 𝓝 z, IsAligned ε (c w) (M w) (a w) := by
  obtain ⟨hd, h⟩ := h
  have hm : ∀ i j, ContinuousAt (fun w ↦ M w i j) z := fun i j ↦
    (continuousAt_pi.1 (continuousAt_pi.1 hM i) j)
  have hdet : ContinuousAt (fun w ↦ frameDet (M w)) z :=
    ((hm 0 0).mul (hm 1 1)).sub ((hm 0 1).mul (hm 1 0))
  have hX : ContinuousAt (fun w ↦ labelX (M w) (a w)) z :=
    ((ha.fst.mul (hm 1 1)).sub (ha.snd.mul (hm 0 1))).div hdet hd
  have hY : ContinuousAt (fun w ↦ labelY (M w) (a w)) z :=
    ((ha.snd.mul (hm 0 0)).sub (ha.fst.mul (hm 1 0))).div hdet hd
  rcases h with ⟨hε, h₁, h₂⟩ | ⟨hε, h₁, h₂, h₃, h₄⟩
  · filter_upwards [hdet.eventually_ne hd, hX.eventually_const_lt h₁,
      (hc.neg.mul (hY.pow 2)).eventually_lt ((hX.pow 2).const_mul 2) h₂] with w w₁ w₂ w₃
    exact ⟨w₁, Or.inl ⟨hε, w₂, w₃⟩⟩
  · filter_upwards [hdet.eventually_ne hd, (hm 1 1).eventually_ne h₁,
      (hc.mul ((hm 1 0).pow 2)).eventually_lt (((hm 1 1).pow 2).const_mul 2) h₂,
      ha.snd.eventually_ne h₃,
      (hX.add (hY.mul ((hc.mul (hm 1 0)).div ((hm 1 1).const_mul 2)
        (mul_ne_zero two_ne_zero h₁)))).eventually_const_lt h₄] with w w₁ w₂ w₃ w₄ w₅
    exact ⟨w₁, Or.inr ⟨hε, w₂, w₃, w₄, w₅⟩⟩

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a} {N : ℕ}
  {W : Set (Point 2 a.len)} {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {μ : ℝ × Canon.TopologicalSimplex a.len → ℝ}

/-- The frame and the label of a point of a patch are aligned exactly when those read in the
coordinates are. -/
theorem exists_frame_aligned_iff (h : IsPatchOf σ.family.total W dom φ)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) {c : ℝ}
    (hp : inclPoint N (φ q, q.2) ∈ σ.family.total) :
    (∃ M : Fin 2 → Fin 2 → ℝ,
        (∀ j, (value σ ⟨_, hp⟩).1 j = inclLinear 2 N (fibreDeriv φ q (M j))) ∧
          IsAligned ε c M (value σ ⟨_, hp⟩).2) ↔
      IsAligned ε c (coordinateFrame σ φ q) (coordinateTag σ φ 0 q) := by
  have ha : coordinateTag σ φ 0 q = (value σ ⟨_, hp⟩).2 :=
    congrArg Prod.snd (h.coordinateValue_eq hq)
  refine ⟨fun ⟨M, hM, hA⟩ ↦ ?_, fun hA ↦
    ⟨_, fun j ↦ (h.fibreDeriv_frame hq j).symm, ha ▸ hA⟩⟩
  rw [ha, show coordinateFrame σ φ q = M from funext fun j ↦ h.injective_fibreDeriv q hq
    (Function.LeftInverse.injective projLinear_inclLinear
      ((h.fibreDeriv_frame hq j).trans (hM j)))]
  exact hA

/-- A patch is aligned when it is in the coordinates at each of them. -/
theorem isAlignedPatch_iff (h : IsPatchOf σ.family.total W dom φ) :
    IsAlignedPatch ε σ dom φ μ ↔ ∀ q ∈ dom,
      IsAligned ε (iteratedDeriv 2 (fun x ↦ μ (x, q.2)) (q.1 0)) (coordinateFrame σ φ q)
        (coordinateTag σ φ 0 q) :=
  ⟨fun hA q hq ↦ (exists_frame_aligned_iff h hq _).1 (hA q hq (h.mem_inter hq).2),
    fun hA q hq hp ↦ (exists_frame_aligned_iff h hq hp).2 (hA q hq)⟩

/-- The aligned coordinates of a patch form an open set. -/
theorem IsPatchOf.isOpen_setOf_aligned (h : IsPatchOf σ.family.total W dom φ)
    (hμ : IsSmoothAlongFibres μ univ) (ε : ℝ) :
    IsOpen {q ∈ dom | IsAligned ε (iteratedDeriv 2 (fun x ↦ μ (x, q.2)) (q.1 0))
      (coordinateFrame σ φ q) (coordinateTag σ φ 0 q)} := by
  have hc := continuous_iteratedDeriv_slice hμ 2
    (f := fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦ q.1 0)
    ((continuous_apply 0).comp continuous_fst) (g := Prod.snd) continuous_snd
  refine isOpen_iff_mem_nhds.2 fun q ⟨hq, hA⟩ ↦ ?_
  exact (h.isOpen.eventually_mem hq).and (hA.eventually hc.continuousAt
    (h.continuousOn_frame.continuousAt (h.isOpen.mem_nhds hq))
    ((h.continuousOn_coordinateTag 0).continuousAt (h.isOpen.mem_nhds hq)))

/-- **The window property.** A compact set of points of a window in an open part with the form of
a birth has an open neighbourhood with that form in the family. -/
theorem IsBirthForm.window (hε : ε = 1 ∨ ε = -1) {x : Canon.TopologicalSimplex a.len}
    {c : Tower.Scale 0} {j m' : ℕ} {k' : Fin 2 → ℕ}
    {ρ : StructuredFamily (fieldStructure labelType) m' k' (SimplexCategory.mk 0)}
    (hw : Tower.IsWindowAt σ x c j ρ) {V : Set (Point 2 0)} (h : IsBirthForm ε ρ V)
    {K : Set (Point 2 a.len)} (hK : IsCompact K)
    (hKV : ∀ z ∈ K, z.2 = x ∧ ((z.1, (stdSimplex.vertex 0 : Canon.TopologicalSimplex 0)) :
      Point 2 0) ∈ V ∩ ρ.family.total) :
    ∃ W', IsOpen W' ∧ K ⊆ W' ∧ IsBirthForm ε σ W' := by
  obtain ⟨N₀, dom₀, φ₀, μ₀, hφ₀, hμ₀, hR, ht₀, hal⟩ := h
  set pt : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  obtain ⟨N, W₁, dom, φ, μ, C, -, -, hφ, hμ, hμr, ht, hμx, hpos, -, hCdom, hKC⟩ :=
    IsPatchOf.exists_fold_window (r := 3) (κ := 1) hε hw pt hφ₀ hμ₀
      (fun X ↦ by simpa using hR pt X) ht₀ hK hKV
  obtain ⟨W', hW', hWp⟩ :=
    hφ.exists_isPatchOf_subset (fun _ hq ↦ hq.1) (hφ.isOpen_setOf_aligned hμ ε)
  refine ⟨W', hW', fun z hz ↦ ?_, N, _, φ, μ, hWp, hμ, fun s X ↦ by simpa using hμr s X,
    fun q hq ↦ ht q hq.1, (isAlignedPatch_iff hWp).2 fun q hq ↦ hq.2⟩
  obtain ⟨e, he, rfl⟩ := hKC z hz
  have hdom := hCdom e he
  obtain ⟨hdom₀, hpe⟩ := hpos e hdom
  have hρ := (hφ₀.mem_inter hdom₀).2
  obtain ⟨M, hM, hA⟩ := hal (e, pt) hdom₀ hρ
  have hv : value ρ ⟨_, hρ⟩ = value σ ⟨inclPoint N (φ (e, x), x), (hφ.mem_inter hdom).2⟩ :=
    (hw.value_eq _ hρ).trans (congrArg (value σ) (Subtype.ext (by
      simp only [inclPoint_eq, hpe])))
  -- the derivatives of the two patches agree after projection
  let L := (projLinear 2 N).comp (inclLinear 2 N₀)
  have hev : (fun e ↦ φ (e, x)) =ᶠ[𝓝 e] fun e ↦ L (φ₀ (e, pt)) :=
    eventually_of_mem ((hφ.isOpen.preimage (Continuous.prodMk_left x)).mem_nhds hdom)
      fun e' he' ↦ by
        show φ (e', x) = projLinear 2 N (inclLinear 2 N₀ (φ₀ (e', pt)))
        rw [← (hpos e' he').2, projLinear_inclLinear]
  have hd : fibreDeriv φ (e, x) = L.comp (fibreDeriv φ₀ (e, pt)) :=
    (hφ.smooth.hasFDerivAt hdom).unique
      ((L.hasFDerivAt.comp e (hφ₀.smooth.hasFDerivAt hdom₀)).congr_of_eventuallyEq hev)
  have hframe : coordinateFrame σ φ (e, x) = M := funext fun j ↦
    hφ.injective_fibreDeriv _ hdom (by
      have e₁ := congrArg (projLinear 2 N) ((hφ.fibreDeriv_frame hdom j).trans
        ((congrArg (fun v ↦ v.1 j) hv).symm.trans (hM j)))
      rw [projLinear_inclLinear] at e₁
      rw [e₁, hd]
      rfl)
  have hmem : ((e, x) : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) ∈
      {q ∈ dom | IsAligned ε (iteratedDeriv 2 (fun x ↦ μ (x, q.2)) (q.1 0))
        (coordinateFrame σ φ q) (coordinateTag σ φ 0 q)} := by
    refine ⟨hdom, ?_⟩
    rw [hframe, show coordinateTag σ φ 0 (e, x) = (value ρ ⟨_, hρ⟩).2 from
      (congrArg Prod.snd (hφ.coordinateValue_eq hdom)).trans (congrArg Prod.snd hv).symm,
      show (fun X ↦ μ (X, ((e, x) : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len).2)) =
        fun X ↦ μ₀ (X, pt) from funext hμx]
    exact hA
  exact (hWp.mem_inter hmem).1

/-- The forms of births are properties of parts. -/
theorem isPartProperty_isBirthForm (hε : ε = 1 ∨ ε = -1) :
    Tower.IsPartProperty (IsBirthForm ε) where
  piece hτ _ h := IsBirthForm.piece h hτ
  window hw _ _ h _ hK hKW := IsBirthForm.window hε hw h hK hKW

/-- The form of a birth passes to smaller open sets. -/
theorem IsBirthForm.mono {W' : Set (Point 2 a.len)} (h : IsBirthForm ε σ W) (hW' : IsOpen W')
    (hle : W' ⊆ W) : IsBirthForm ε σ W' :=
  h.restrict hW' (inter_subset_left.trans hle)

end CobordismLow.Sites
