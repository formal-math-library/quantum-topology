import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseCentre
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Directions
import Canon.Lemmas.CobordismGeneral.Sites.SaddleBox
import Canon.Lemmas.CobordismGeneral.Sites.SaddleRegions

/-!
# The member of a Morse form about its centre

In a member with a Morse form the signed last time is a saddle function of the times of the rows
and the other coordinates, and its fold points are least along the latter.  By the cuts near the
ends of the untimed directions, the fold above a level of the window and, over rows above the
level, the member below a height are connected and contain the centre.  Nothing here depends on
the choice of the form.

## Main definitions

* `CobordismGeneral.Generation.MorseCoords`: coordinates of a member from a form.

## Main results

* `CobordismGeneral.Generation.IsMorseForm.exists_morseCoords`: they exist, continuously.
* `CobordismGeneral.Generation.MorseCoords.signedLast_le_centre`.
* `CobordismGeneral.Generation.MorseCoords.isPreconnected_foldAbove`, `isPreconnected_below`.
-/

open Set Filter Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

section

variable {n m : ℕ} {k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory} {D : FieldType (n + 1)}
  (σ : StructuredFamily (fieldStructure D) m k₀ a) (s : Canon.TopologicalSimplex a.len)

/-- Coordinates of the member at a parameter from a Morse form: rows, the other coordinates and
the signed last time, a saddle function of these. -/
structure MorseCoords (k : ℕ) (c : Ambient (n + 1)) where
  /-- The point with given coordinates. -/
  point : (Fin (rowCount n k) → ℝ) × (Fin (n + 1 - rowCount n k) → ℝ) → Ambient (n + 1)
  /-- The signed last time. -/
  height : (Fin (rowCount n k) → ℝ) × (Fin (n + 1 - rowCount n k) → ℝ) → ℝ
  /-- The coordinates of the points of the member. -/
  dom : Set ((Fin (rowCount n k) → ℝ) × (Fin (n + 1 - rowCount n k) → ℝ))
  /-- The coordinates of the centre. -/
  centre : (Fin (rowCount n k) → ℝ) × (Fin (n + 1 - rowCount n k) → ℝ)
  /-- The point moves continuously. -/
  continuousOn_point : ContinuousOn point dom
  /-- The member consists of the points of the coordinates. -/
  image_eq : point '' dom = fibre σ.family.total s
  /-- The centre is at the given point. -/
  point_centre : point centre = c
  /-- The rows are the times of the timed directions. -/
  time_row : ∀ u ∈ dom, ∀ i, (point u).2 (rowAxis n k i) = u.1 i
  /-- The height is the signed last time. -/
  time_last : ∀ u ∈ dom, signedLast n k (point u).2 = height u
  /-- Fold points are least along the other coordinates. -/
  fold_iff : ∀ u ∈ dom, IsFoldPoint σ s k (point u) ↔ ∀ q, height u ≤ height (u.1, q)
  /-- The member in the box. -/
  boxMember : BoxMember height (fun u j ↦ (point u).2 (untimedDir n k j)) dom
    (fun i ↦ (σ.family.intervals (rowAxis n k i)).lo 0 s)
    (fun i ↦ (σ.family.intervals (rowAxis n k i)).hi (Fin.last _) s)
    (fun j ↦ (σ.family.intervals (untimedDir n k j)).lo 0 s)
    (fun j ↦ (σ.family.intervals (untimedDir n k j)).hi (Fin.last _) s)
    (fun j ↦ {x | ¬ Sites.IsBetween (σ.family.intervals (untimedDir n k j)) x s})
    (lowerLevel σ s k) (upperLevel σ s k) centre
  /-- Along the rows the height is greatest at the centre. -/
  le_centre : ∀ p, height (p, centre.2) ≤ height centre

end

section Coordinates

variable {n m k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory} {D : FieldType (n + 1)}
  {σ : StructuredFamily (fieldStructure D) m k₀ a}

variable {N : ℕ} {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
  {F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ} {s : Canon.TopologicalSimplex a.len}

/-- In split coordinates of a form the times of the rows are the first coordinates and the signed
last time is the signed function of the form. -/
theorem times_splitCoords_symm
    (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q ∧
      ∀ (h : k ≤ n) (i : Fin k), (φ q).2 (rowDir i) = q.1 (i.castLE (h.trans n.le_succ)))
    {u : (Fin (rowCount n k) → ℝ) × (Fin (n + 1 - rowCount n k) → ℝ)}
    (hu : ((splitCoords (rowCount_le n k)).symm u, s) ∈ dom) :
    (∀ i, (φ ((splitCoords (rowCount_le n k)).symm u, s)).2 (rowAxis n k i) = u.1 i) ∧
      signedLast n k (φ ((splitCoords (rowCount_le n k)).symm u, s)).2 =
        kernelSign n k * F ((splitCoords (rowCount_le n k)).symm u, s) := by
  refine ⟨fun i ↦ ?_, by rw [signedLast, (ht _ hu).1]⟩
  have hk : k ≤ n := by
    by_contra hk
    exact absurd i.isLt (by simp [rowCount, morseStart, hk])
  have hr : rowCount n k = k := by simp only [rowCount, morseStart, if_pos hk]; omega
  have h := (ht _ hu).2 hk (Fin.cast hr i)
  rw [show (rowDir (Fin.cast hr i) : Fin (n + 1)) = rowAxis n k i from Fin.ext (by
    have := i.isLt
    simp only [val_rowDir, rowAxis, morseStart, if_pos hk, Fin.val_cast]
    omega)] at h
  rw [h, show (Fin.cast hr i).castLE (hk.trans n.le_succ) = Fin.castLE (rowCount_le n k) i from
    Fin.ext rfl,
    ← splitCoords_fst (rowCount_le n k) ((splitCoords (rowCount_le n k)).symm u, s).1 i]
  simp

/-- The derivatives of those times. -/
theorem fibreDeriv_times_splitCoords_symm (hφ : IsPatchOf σ.family.total univ dom φ)
    (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q ∧
      ∀ (h : k ≤ n) (i : Fin k), (φ q).2 (rowDir i) = q.1 (i.castLE (h.trans n.le_succ)))
    (hG : Differentiable ℝ
      fun u ↦ kernelSign n k * F ((splitCoords (rowCount_le n k)).symm u, s))
    {u : (Fin (rowCount n k) → ℝ) × (Fin (n + 1 - rowCount n k) → ℝ)}
    (hu : ((splitCoords (rowCount_le n k)).symm u, s) ∈ dom) :
    (∀ v i, (fibreDeriv φ ((splitCoords (rowCount_le n k)).symm u, s)
        ((splitCoords (rowCount_le n k)).symm v)).2 (rowAxis n k i) = v.1 i) ∧
      ∀ v, signedLast n k (fibreDeriv φ ((splitCoords (rowCount_le n k)).symm u, s)
          ((splitCoords (rowCount_le n k)).symm v)).2 =
        fderiv ℝ (fun u ↦ kernelSign n k * F ((splitCoords (rowCount_le n k)).symm u, s)) u v := by
  set sp := splitCoords (rowCount_le n k)
  set ι : (Fin (rowCount n k) → ℝ) × (Fin (n + 1 - rowCount n k) → ℝ) →
      Coord (n + 1) × Canon.TopologicalSimplex a.len := fun u ↦ (sp.symm u, s)
  have hι : Continuous ι := sp.symm.continuous.prodMk continuous_const
  have hd : HasFDerivAt (fun v ↦ (φ (ι v)).2) (((ContinuousLinearMap.snd ℝ _ _).comp
      (fibreDeriv φ (ι u))).comp sp.symm.toContinuousLinearMap) u :=
    HasFDerivAt.comp (g := fun x ↦ (φ (x, s)).2) u
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).hasFDerivAt.comp (sp.symm u)
        (hφ.smooth.hasFDerivAt (q := (sp.symm u, s)) hu))
      sp.symm.hasFDerivAt
  have hev : ∀ᶠ v in 𝓝 u, ι v ∈ dom := (hφ.isOpen.preimage hι).mem_nhds hu
  refine ⟨fun v i ↦ ?_, fun v ↦ ?_⟩
  · have h₁ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
      (rowAxis n k i)).hasFDerivAt.comp u hd
    have h₂ := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (rowCount n k) ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ (Fin (n + 1 - rowCount n k) → ℝ))).hasFDerivAt (x := u)
    exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq
      (hev.mono fun v hv ↦ (times_splitCoords_symm ht hv).1 i))) v
  · have h₁ := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
      (Fin.last n)).hasFDerivAt.comp u hd).const_mul (kernelSign n k)
    exact DFunLike.congr_fun
      (h₁.unique ((hG u).hasFDerivAt.congr_of_eventuallyEq
        (hev.mono fun v hv ↦ (times_splitCoords_symm ht hv).2))) v

/-- A point of the member is the point of some coordinates. -/
theorem exists_mem_dom_eq (hφ : IsPatchOf σ.family.total univ dom φ) {e : Ambient (n + 1)}
    (he : (e, s) ∈ σ.family.total) :
    ∃ x, (x, s) ∈ dom ∧ inclLinear (n + 1) N (φ (x, s)) = e := by
  obtain ⟨⟨x, s'⟩, hq, hqe⟩ : (e, s) ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [hφ.image_eq]
    exact ⟨trivial, he⟩
  simp only [inclPoint_eq, Prod.mk.injEq] at hqe
  obtain ⟨he', rfl⟩ := hqe
  exact ⟨x, hq, he'⟩

/-- In split coordinates of a form the fold points are least along the other coordinates. -/
theorem isFoldPoint_splitCoords_iff (hφ : IsPatchOf σ.family.total univ dom φ)
    (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q ∧
      ∀ (h : k ≤ n) (i : Fin k), (φ q).2 (rowDir i) = q.1 (i.castLE (h.trans n.le_succ)))
    (hG : IsSaddleFun (fun u ↦ kernelSign n k * F ((splitCoords (rowCount_le n k)).symm u, s))
      univ univ)
    {u : (Fin (rowCount n k) → ℝ) × (Fin (n + 1 - rowCount n k) → ℝ)}
    (hu : ((splitCoords (rowCount_le n k)).symm u, s) ∈ dom) :
    IsFoldPoint σ s k (inclLinear (n + 1) N (φ ((splitCoords (rowCount_le n k)).symm u, s))) ↔
      ∀ q, kernelSign n k * F ((splitCoords (rowCount_le n k)).symm u, s) ≤
        kernelSign n k * F ((splitCoords (rowCount_le n k)).symm (u.1, q), s) := by
  set sp := splitCoords (rowCount_le n k)
  set G := fun u ↦ kernelSign n k * F (sp.symm u, s)
  have hGd : ∀ u, HasFDerivAt G (fderiv ℝ G u) u := fun u ↦
    hG.hasFDerivAt (mk_mem_prod trivial trivial)
  have hd := fibreDeriv_times_splitCoords_symm hφ ht (fun v ↦ (hGd v).differentiableAt) hu
  have hmin : (∀ q, G u ≤ G (u.1, q)) ↔ ∀ w, fderiv ℝ G u (0, w) = 0 := by
    refine ⟨fun h w ↦ ?_, fun h q ↦ hG.le_of_partial_snd (mk_mem_prod trivial trivial) h trivial⟩
    have hd := (show HasFDerivAt G (fderiv ℝ G u) (u.1, u.2) from hGd u).comp u.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) u.1 u.2)
    have hloc : IsLocalMin (fun q ↦ G (u.1, q)) u.2 := Eventually.of_forall h
    simpa using DFunLike.congr_fun (hloc.hasFDerivAt_eq_zero hd) w
  rw [hmin]
  have hsnd : ∀ v, (inclLinear (n + 1) N v).2 = v.2 := fun v ↦ by simp [inclLinear]
  have hmem : inclPoint N (φ (sp.symm u, s), s) ∈ univ ∩ σ.family.total :=
    hφ.mem_inter (q := (sp.symm u, s)) hu
  have htan := hφ.verticalTangent_eq (q := (sp.symm u, s)) hu
  rw [inclPoint_eq] at hmem htan
  exact isFoldPoint_iff_of_range hmem.2
    ((inclLinear (n + 1) N).comp ((fibreDeriv φ (sp.symm u, s)).comp
      sp.symm.toContinuousLinearMap)).toLinearMap (htan.trans (by
      rw [← LinearMap.range_comp]
      exact (LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.2 sp.symm.surjective)).symm))
    (fderiv ℝ G u).toLinearMap
    (fun v i ↦ (congrArg (fun x ↦ x (rowAxis n k i)) (hsnd _)).trans (hd.1 v i))
    fun v ↦ (congrArg (signedLast n k) (hsnd _)).trans (hd.2 v)

/-- In split coordinates of a form the signed last time has no local minimum along the rows and
the untimed times from a cut on. -/
theorem not_localMin_splitCoords_at_cut (hφ : IsPatchOf σ.family.total univ dom φ)
    (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q ∧
      ∀ (h : k ≤ n) (i : Fin k), (φ q).2 (rowDir i) = q.1 (i.castLE (h.trans n.le_succ)))
    {u : (Fin (rowCount n k) → ℝ) × (Fin (n + 1 - rowCount n k) → ℝ)}
    (hu : ((splitCoords (rowCount_le n k)).symm u, s) ∈ dom) (j : Fin (morseStart n k))
    (hj : ¬ Sites.IsBetween (σ.family.intervals (untimedDir n k j)) ((inclLinear (n + 1) N
      (φ ((splitCoords (rowCount_le n k)).symm u, s))).2 (untimedDir n k j)) s)
    (hev : ∀ᶠ v in 𝓝 u, v.1 = u.1 → (∀ j', j ≤ j' →
      (inclLinear (n + 1) N (φ ((splitCoords (rowCount_le n k)).symm v, s))).2
          (untimedDir n k j') =
        (inclLinear (n + 1) N (φ ((splitCoords (rowCount_le n k)).symm u, s))).2
          (untimedDir n k j')) →
      kernelSign n k * F ((splitCoords (rowCount_le n k)).symm u, s) ≤
        kernelSign n k * F ((splitCoords (rowCount_le n k)).symm v, s)) : False := by
  have hsnd : ∀ v, (inclLinear (n + 1) N v).2 = v.2 := fun v ↦ by simp [inclLinear]
  refine not_localMin_at_cut hφ hu j (by simpa [hsnd] using hj) ?_
  set sp := splitCoords (rowCount_le n k)
  have hopen : IsOpen {y | (y, s) ∈ dom} := hφ.isOpen.preimage (Continuous.prodMk_left s)
  rw [← sp.apply_symm_apply u] at hev
  filter_upwards [sp.continuous.continuousAt.eventually hev, hopen.mem_nhds hu]
    with y hy (hy' : (y, s) ∈ dom) h₁ h₂
  have hy'' : (sp.symm (sp y), s) ∈ dom := by rwa [sp.symm_apply_apply]
  have htu := times_splitCoords_symm ht hu
  have hty := times_splitCoords_symm ht hy''
  simp only [sp.apply_symm_apply] at hy
  rw [sp.symm_apply_apply] at hy hty
  rw [htu.2, hty.2]
  refine hy (funext fun i ↦ ?_) fun j' hj' ↦ ?_
  · rw [← hty.1 i, ← htu.1 i]
    exact h₁ i
  · simpa [hsnd] using h₂ j' hj'

/-- In split coordinates of a form the signed last time is critical at the centre. -/
theorem fderiv_splitCoords_eq_zero_of_isCentre (hφ : IsPatchOf σ.family.total univ dom φ)
    (hF : IsSmoothAlongFibres F univ) (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q)
    {x : Coord (n + 1)} (hx : (x, s) ∈ dom) (hc : IsCentre σ (inclLinear (n + 1) N (φ (x, s))) s) :
    fderiv ℝ (fun u ↦ kernelSign n k * F ((splitCoords (rowCount_le n k)).symm u, s))
      (splitCoords (rowCount_le n k) x) = 0 := by
  set sp := splitCoords (rowCount_le n k)
  have h₀ : fibreDeriv F (x, s) = 0 := (isCentre_inclLinear_iff hφ hF ht hx).1 hc
  have hd := ((h₀ ▸ hF.hasFDerivAt (q := (x, s)) trivial).const_mul (kernelSign n k))
  rw [← sp.symm_apply_apply x] at hd
  simpa [Function.comp_def] using (hd.comp (sp x) sp.symm.hasFDerivAt).fderiv

/-- The coordinates at one parameter from the data of a Morse form. -/
theorem exists_morseCoords_at
    (hφ : IsPatchOf σ.family.total univ dom φ) (hF : IsSmoothAlongFibres F univ)
    (hB : ∀ q, fibreDeriv (fibreDeriv F) q ∈ morseForms k)
    (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q ∧
      ∀ (h : k ≤ n) (i : Fin k), (φ q).2 (rowDir i) = q.1 (i.castLE (h.trans n.le_succ)))
    {c : Ambient (n + 1)} (hc : IsCentre σ c s) :
    ∃ C : MorseCoords σ s k c,
      (∀ u, C.height u = kernelSign n k * F ((splitCoords (rowCount_le n k)).symm u, s)) ∧
        ∀ u, u ∈ C.dom ↔ ((splitCoords (rowCount_le n k)).symm u, s) ∈ dom := by
  set sp := splitCoords (rowCount_le n k)
  set ι : (Fin (rowCount n k) → ℝ) × (Fin (n + 1 - rowCount n k) → ℝ) →
      Coord (n + 1) × Canon.TopologicalSimplex a.len := fun u ↦ (sp.symm u, s)
  have hι : Continuous ι := sp.symm.continuous.prodMk continuous_const
  set point := fun u ↦ inclLinear (n + 1) N (φ (ι u))
  set f : Coord (n + 1) → ℝ := fun x ↦ kernelSign n k * F (x, s)
  set G := f ∘ sp.symm
  have hfs : ContDiff ℝ ∞ fun x ↦ F (x, s) :=
    contDiff_iff_contDiffAt.2 fun x ↦ hF.1 (x, s) trivial
  have hsaddle : IsCoordSaddle f (rowCount n k) :=
    isCoordSaddle_kernelSign_mul hfs fun x ↦ hB (x, s)
  have hG := hsaddle.isSaddleFun (rowCount_le n k)
  have hconvex : ∀ p, StrictConvexOn ℝ univ fun q ↦ G (p, q) := fun p ↦
    strictConvexOn_of_tangent
      (fun q ↦ (fderiv ℝ G (p, q)).toLinearMap.comp (LinearMap.inr ℝ _ _))
      fun x y hne ↦ hG.lt_snd trivial trivial trivial hne
  -- times and their derivatives
  have htime : ∀ u, ι u ∈ dom →
      (∀ i, (φ (ι u)).2 (rowAxis n k i) = u.1 i) ∧ signedLast n k (φ (ι u)).2 = G u :=
    fun u hu ↦ times_splitCoords_symm ht hu
  have hopen : IsOpen (ι ⁻¹' dom) := hφ.isOpen.preimage hι
  have hmem : ∀ u, ι u ∈ dom → (point u, s) ∈ σ.family.total := fun u hu ↦ by
    have h : inclPoint N (φ (ι u), s) ∈ univ ∩ σ.family.total := hφ.mem_inter (q := ι u) hu
    rw [inclPoint_eq] at h
    exact h.2
  have hsnd : ∀ v, (inclLinear (n + 1) N v).2 = v.2 := fun v ↦ by simp [inclLinear]
  -- the centre
  obtain ⟨x, hx, hxc⟩ := exists_mem_dom_eq hφ hc.1
  have hcu : ι (sp x) = (x, s) := Prod.ext (sp.symm_apply_apply x) rfl
  have hcd : ι (sp x) ∈ dom := hcu.symm ▸ hx
  have hpc : point (sp x) = c := by simp only [point, hcu, hxc]
  have hcrit : fderiv ℝ G (sp x) = 0 :=
    fderiv_splitCoords_eq_zero_of_isCentre hφ hF (fun q hq ↦ (ht q hq).1) hx (hxc.symm ▸ hc)
  refine ⟨⟨point, G, ι ⁻¹' dom, sp x, ?_, ?_, hpc, fun u hu i ↦ ?_, fun u hu ↦ ?_,
    fun u hu ↦ isFoldPoint_splitCoords_iff hφ ht hG hu, ?_, fun p ↦ ?_⟩, fun _ ↦ rfl,
    fun _ ↦ Iff.rfl⟩
  · exact (inclLinear (n + 1) N).continuous.comp_continuousOn
      (hφ.smooth.continuousOn.comp hι.continuousOn fun _ h ↦ h)
  · refine Set.Subset.antisymm (image_subset_iff.2 fun u hu ↦ hmem u hu) fun e he ↦ ?_
    obtain ⟨y, hy, he'⟩ := exists_mem_dom_eq hφ he
    exact ⟨sp y, by simpa [ι] using hy, by simpa [point, ι] using he'⟩
  · rw [hsnd]
    exact (htime u hu).1 i
  · rw [hsnd]
    exact (htime u hu).2
  · refine
      { continuous := (hsaddle.contDiff.continuous).comp sp.symm.continuous
        strictConvex := hconvex
        concave := fun q ↦ hG.concaveOn_fst (q := q) trivial
        isOpen := hopen
        mem_box := fun u hu ↦ ?_
        isCompact_inter := fun P T V hP hT hV hPb hTb hVb ↦ ?_
        centre_mem := hcd
        centre_min := fun q ↦ hG.le_of_partial_snd (mk_mem_prod trivial trivial)
          (fun w ↦ (DFunLike.congr_fun hcrit (0, w) :)) trivial
        untimed_left := fun j ↦ mem_of_superset (Icc_mem_nhdsGT
          ((σ.family.intervals (untimedDir n k j)).lo_lt_hi 0 s)) fun x hx hb ↦ hb 0 hx
        untimed_right := fun j ↦ mem_of_superset (Icc_mem_nhdsLT
          ((σ.family.intervals (untimedDir n k j)).lo_lt_hi (Fin.last _) s)) fun x hx hb ↦
            hb (Fin.last _) hx
        untimed_regular := fun u hu j hj hev ↦ ?_ }
    · have h : ∀ d, (φ (ι u)).2 d ∈ Ioo _ _ := hφ.mem_box (q := ι u) hu
      exact ⟨fun i ↦ (htime u hu).1 i ▸ h _, fun j ↦ by rw [hsnd]; exact h _,
        (htime u hu).2 ▸ signedLast_mem_window σ s (h _)⟩
    · convert (isCompact_patch_over (k := k) (s := s) hφ hP hT hV hPb hTb hVb).image
        sp.continuous using 1
      ext u
      rw [show sp '' _ = sp.symm ⁻¹' _ from sp.toEquiv.image_eq_preimage_symm _]
      refine and_congr_right fun hu ↦ ?_
      rw [show G u = _ from (htime u hu).2.symm,
        show u.1 = fun i ↦ (φ (ι u)).2 (rowAxis n k i) from funext fun i ↦ ((htime u hu).1 i).symm]
      simp only [point, hsnd]
      rfl
    · exact not_localMin_splitCoords_at_cut hφ ht hu j hj hev
  · rcases eq_or_ne p (sp x).1 with rfl | hne
    · exact le_rfl
    · have := hG.lt_fst (p := (sp x).1) (q := (sp x).2) trivial trivial trivial hne
      rw [show ((sp x).1, (sp x).2) = sp x from rfl, hcrit, zero_apply, add_zero] at this
      exact this.le

/-- **Coordinates of the members with a Morse form about their centres**, continuously in the
parameter. -/
theorem IsMorseForm.exists_morseCoords (hform : IsMorseForm k σ.family.total univ)
    {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)} (hc : ∀ s, IsCentre σ (c s) s) :
    ∃ C : ∀ s, MorseCoords σ s k (c s),
      Continuous (fun z : Canon.TopologicalSimplex a.len × _ ↦ (C z.1).height z.2) ∧
      IsOpen {z : Canon.TopologicalSimplex a.len × _ | z.2 ∈ (C z.1).dom} := by
  obtain ⟨N, dom, φ, F, hφ, hF, hB, ht⟩ := hform
  set sp := splitCoords (rowCount_le n k)
  have main : ∀ s, ∃ C : MorseCoords σ s k (c s),
      (∀ u, C.height u = kernelSign n k * F (sp.symm u, s)) ∧
        ∀ u, u ∈ C.dom ↔ (sp.symm u, s) ∈ dom := fun s ↦ by
    exact exists_morseCoords_at hφ hF hB ht (hc s)
  choose C hheight hdom using main
  refine ⟨C, ?_, ?_⟩
  · simp only [hheight]
    refine continuous_const.mul ((continuousOn_univ.1 hF.continuousOn).comp ?_)
    exact (sp.symm.continuous.comp continuous_snd).prodMk continuous_fst
  · simp only [hdom]
    exact hφ.isOpen.preimage ((sp.symm.continuous.comp continuous_snd).prodMk continuous_fst)

variable {c : Ambient (n + 1)} (C : MorseCoords σ s k c)
include C

/-- **Fold points are at most as high as the centre.** -/
theorem MorseCoords.signedLast_le_centre {e : Ambient (n + 1)} (he : IsFoldPoint σ s k e) :
    signedLast n k e.2 ≤ signedLast n k c.2 := by
  obtain ⟨u, hu, rfl⟩ := C.image_eq.symm.subset he.1
  rw [show c.2 = (C.point C.centre).2 by rw [C.point_centre], C.time_last u hu,
    C.time_last _ C.boxMember.centre_mem]
  exact ((C.fold_iff u hu).1 he C.centre.2).trans (C.le_centre u.1)

/-- **The fold above a level is connected.** -/
theorem MorseCoords.isPreconnected_foldAbove {a' : ℝ} (ha : lowerLevel σ s k < a')
    (hc : a' ≤ signedLast n k c.2) :
    IsPreconnected {e | IsFoldPoint σ s k e ∧ a' ≤ signedLast n k e.2} := by
  have hc' : a' ≤ C.height C.centre := by
    rwa [← C.time_last _ C.boxMember.centre_mem, C.point_centre]
  have h := (C.boxMember.isPreconnected_fold C.le_centre ha hc').image C.point
    (C.continuousOn_point.mono fun u hu ↦ hu.1)
  convert h using 1
  ext e
  constructor
  · rintro ⟨he, hea⟩
    obtain ⟨u, hu, rfl⟩ := C.image_eq.symm.subset he.1
    exact ⟨u, ⟨hu, (C.fold_iff u hu).1 he, C.time_last u hu ▸ hea⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hm, hua⟩, rfl⟩
    exact ⟨(C.fold_iff u hu).2 hm, (C.time_last u hu).symm ▸ hua⟩

/-- **Over rows above the level the member below a height is connected.** -/
theorem MorseCoords.isPreconnected_below {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hA : AllowsRows σ s k c.2 r) {b' : ℝ} (hb : b' < upperLevel σ s k)
    (hc : signedLast n k c.2 ≤ b') :
    IsPreconnected
      {e | (e, s) ∈ σ.family.total ∧ e.2 ∈ zoomedRows σ s k c.2 r ∧ signedLast n k e.2 ≤ b'} := by
  have hcd := C.boxMember.centre_mem
  have hrow : ∀ i, C.centre.1 i = c.2 (rowAxis n k i) := fun i ↦ by
    rw [← C.time_row _ hcd i, C.point_centre]
  set R : Set (Fin (rowCount n k) → ℝ) := univ.pi fun i ↦
    Icc (C.centre.1 i + r * ((σ.family.intervals (rowAxis n k i)).lo 0 s - C.centre.1 i))
      (C.centre.1 i + r * ((σ.family.intervals (rowAxis n k i)).hi (Fin.last _) s - C.centre.1 i))
  have hmemR : ∀ u ∈ C.dom, u.1 ∈ R ↔ (C.point u).2 ∈ zoomedRows σ s k c.2 r := fun u hu ↦ by
    refine ⟨fun h d hd hd' ↦ ?_, fun h i _ ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := exists_rowAxis hd hd'.ne
      simpa [C.time_row u hu i, ← hrow] using h i trivial
    · have := h _ (rowAxis_mem i).1 (rowAxis_mem i).2
      simpa [C.time_row u hu i, ← hrow] using this
  have hRbox : ∀ p ∈ R, ∀ i, p i ∈ Ioo ((σ.family.intervals (rowAxis n k i)).lo 0 s)
      ((σ.family.intervals (rowAxis n k i)).hi (Fin.last _) s) := fun p hp i ↦ by
    obtain ⟨h₁, h₂⟩ := (C.boxMember.mem_box _ hcd).1 i
    obtain ⟨h₃, h₄⟩ := hp i trivial
    constructor
    · nlinarith [hr.1, hr.2]
    · nlinarith [hr.1, hr.2]
  have hRa : ∀ p ∈ R, ∃ a' > lowerLevel σ s k, ∀ q, a' ≤ C.height (p, q) := fun p hp ↦ by
    obtain ⟨e, he, hea, het⟩ := hA (fun d ↦ if h : foldDir n k ≤ d ∧ d ≠ Fin.last n
      then p (exists_rowAxis h.1 h.2).choose else 0) fun d hd hd' ↦ by
        beta_reduce
        rw [dif_pos ⟨hd, hd'.ne⟩]
        obtain ⟨i, hi⟩ : ∃ i, (exists_rowAxis hd hd'.ne).choose = i := ⟨_, rfl⟩
        rw [hi]
        have hd₂ : rowAxis n k i = d := hi ▸ (exists_rowAxis hd hd'.ne).choose_spec
        subst hd₂
        simpa [← hrow] using hp i trivial
    obtain ⟨u, hu, rfl⟩ := C.image_eq.symm.subset he.1
    have hp' : u.1 = p := funext fun i ↦ by
      rw [← C.time_row u hu i, het _ (rowAxis_mem i).1 (rowAxis_mem i).2,
        dif_pos ⟨(rowAxis_mem i).1, (rowAxis_mem i).2.ne⟩]
      refine congrArg p ?_
      have hspec := (exists_rowAxis (rowAxis_mem i).1 (rowAxis_mem i).2.ne).choose_spec
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hspec))
    subst hp'
    exact ⟨C.height u, C.time_last u hu ▸ hea, (C.fold_iff u hu).1 he⟩
  have hcR : C.centre.1 ∈ R := fun i _ ↦ by
    obtain ⟨h₁, h₂⟩ := (C.boxMember.mem_box _ hcd).1 i
    exact ⟨by nlinarith [hr.1], by nlinarith [hr.1]⟩
  have hc' : C.height C.centre ≤ b' := by rwa [← C.time_last _ hcd, C.point_centre]
  have h := (C.boxMember.isPreconnected_below C.le_centre (convex_pi fun _ _ ↦ convex_Icc _ _) hcR
    hRbox hRa hb hc').image C.point (C.continuousOn_point.mono fun u hu ↦ hu.1)
  convert h using 1
  ext e
  constructor
  · rintro ⟨he, het, heb⟩
    obtain ⟨u, hu, rfl⟩ := C.image_eq.symm.subset he
    exact ⟨u, ⟨hu, (hmemR u hu).2 het, C.time_last u hu ▸ heb⟩, rfl⟩
  · rintro ⟨u, ⟨hu, huR, hub⟩, rfl⟩
    exact ⟨C.image_eq.subset (mem_image_of_mem _ hu), (hmemR u hu).1 huR,
      (C.time_last u hu).symm ▸ hub⟩

end Coordinates

end CobordismGeneral.Generation
