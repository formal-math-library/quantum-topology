import Canon.CobordismGeneral.Generation.Proofs.Models.FramingCoordinates
import Canon.CobordismGeneral.Generation.Proofs.Models.MorseCritical

/-!
# Families of Morse data are in the step of their index

Over a simplex the coordinates adapted to the framing change to coordinates in which the timed
rows of Morse data are the first ones and the form is negative on these and positive on the others.
Hence the family of Morse data has the Morse form on everything and is a new family of the step,
in the slot of its centre, which reads as its framing.

## Main results

* `CobordismGeneral.Generation.exists_morseCoords`: coordinates for a family of Morse shapes.
* `QuadraticData.IsMorseData.isMorseForm`: the Morse form.
* `QuadraticData.IsMorseData.mem_morseStepSub`, `mem_newPart`, `mem_slotPart`,
  `readAt_of_isNewPoint`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open Matrix
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CobordismLow
open CobordismGeneral.Sites (IsPatchOf)
open Opens (fieldBord)
open Local (Index Sub boundary part vertexMap)

variable {n c : ℕ}

/-- **Coordinates for a family of Morse shapes**: the timed rows are the first ones, and the form
is negative on these and positive on the others. -/
theorem exists_morseCoords {l : ℕ} {B : C(Canon.TopologicalSimplex l, FramingSpace c (n + 1))}
    {T : C(Canon.TopologicalSimplex l, Coord (n + 1) →L[ℝ] Coord n)}
    {H : C(Canon.TopologicalSimplex l, Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ)}
    (h : ∀ s, IsMorseShape (B s) (T s) (H s)) :
    ∃ A : C(Canon.TopologicalSimplex l, Coord (n + 1) →L[ℝ] Coord (n + 1)), ∀ s, Injective (A s) ∧
      (∀ (hc : c ≤ n) (i : Fin c) (x : Coord (n + 1)),
        T s (A s x) ⟨n + i - c, by omega⟩ = x (i.castLE (hc.trans n.le_succ))) ∧
      (H s + (H s).flip).bilinearComp (A s) (A s) ∈ morseForms c := by
  rcases le_or_gt c n with hc | hc
  swap
  · refine ⟨ContinuousMap.const _ (.id ℝ _), fun s ↦
      ⟨injective_id, fun hc' ↦ absurd hc' hc.not_ge, fun v hv hz ↦ ?_, fun v hv hz ↦ ?_⟩⟩
    · have hP := frameProjection_eq_self (B s).2 (by have := (B s).le; omega) v
      have := (h s).neg_of_mem hP hv
      simp
      linarith
    · exact absurd (funext fun i ↦ hz i (by omega)) hv
  obtain ⟨M, hM, hMB⟩ := exists_framing_coordinates B (hc.trans n.le_succ)
  let L : Canon.TopologicalSimplex l → Coord (n + 1) →L[ℝ] Coord (n + 1) := fun s ↦
    LinearMap.toContinuousLinearMap
    { toFun := fun w i ↦ if hi : (i : ℕ) < c then T s (M s w) ⟨n + i - c, by omega⟩ else w i
      map_add' := fun u w ↦ funext fun i ↦ by by_cases hi : (i : ℕ) < c <;> simp [hi]
      map_smul' := fun r u ↦ funext fun i ↦ by by_cases hi : (i : ℕ) < c <;> simp [hi] }
  have hL : ∀ s w i, L s w i =
      if hi : (i : ℕ) < c then T s (M s w) ⟨n + i - c, by omega⟩ else w i := fun _ _ _ ↦ rfl
  have hrows : ∀ s w, (∀ i : Fin (n + 1), (i : ℕ) < c → L s w i = 0) →
      ∀ j : Fin n, morseStart n c ≤ j → T s (M s w) j = 0 := fun s w hw j hj ↦ by
    rw [morseStart, if_pos hc] at hj
    have e := hw ⟨j + c - n, by omega⟩ (by simp only; omega)
    rw [hL, dif_pos (by simp only; omega)] at e
    rwa [show (⟨n + (j + c - n) - c, by omega⟩ : Fin n) = j from Fin.ext (by simp only; omega)] at e
  have hspan : ∀ s w, (∀ i : Fin (n + 1), c ≤ (i : ℕ) → L s w i = 0) →
      frameProjection (B s).1 (M s w) = M s w := fun s w hw ↦
    (hMB s).2.2.2 w fun i hi ↦ by
      have e := hw i hi
      rwa [hL, dif_neg hi.not_gt] at e
  have hinj : ∀ s, Injective (L s) := fun s ↦ (injective_iff_map_eq_zero _).2 fun w hw ↦ by
    by_contra h0
    have h1 : M s w ≠ 0 := fun e ↦ h0 ((hMB s).1.1 (e.trans (map_zero _).symm))
    have hn := (h s).neg_of_mem (hspan s w fun i _ ↦ by simp [hw]) h1
    exact ((h s).slope hc _ h1 hn.le).ne'
      ((h s).pairing_eq_zero (hrows s w fun i _ ↦ by simp [hw]))
  have hunit : ∀ s, IsUnit (L s) := fun s ↦ ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj s, LinearMap.injective_iff_surjective (f := (L s).toLinearMap).1 (hinj s)⟩
  have hLc : Continuous L := continuous_clm_apply.2 fun u ↦ continuous_pi fun i ↦ by
    simp only [hL]
    split_ifs
    · exact (continuous_apply _).comp (T.continuous.clm_apply (hM.clm_apply continuous_const))
    · exact continuous_const
  let A : Canon.TopologicalSimplex l → Coord (n + 1) →L[ℝ] Coord (n + 1) := fun s ↦
    (M s).comp (Ring.inverse (L s))
  have hinv : Continuous fun s ↦ Ring.inverse (L s) := continuous_iff_continuousAt.2 fun s ↦ by
    obtain ⟨w, hw⟩ := hunit s
    exact ContinuousAt.comp (hw ▸ NormedRing.inverse_continuousAt w) hLc.continuousAt
  refine ⟨⟨A, hM.clm_comp hinv⟩, fun s ↦ ?_⟩
  have hLA : ∀ x, L s ((Ring.inverse (L s) : Coord (n + 1) →L[ℝ] Coord (n + 1)) x) = x := fun x ↦
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hunit s)) x
  have hinjA : Injective (A s) :=
    (hMB s).1.1.comp (LeftInverse.injective (g := ⇑(L s)) hLA)
  refine ⟨hinjA, fun hc' i x ↦ ?_, fun w hw hz ↦ ?_, fun w hw hz ↦ ?_⟩
  · have e := congrFun (hLA x) (i.castLE (hc'.trans n.le_succ))
    rwa [hL, dif_pos (by simp)] at e
  · have hn := (h s).neg_of_mem (a := A s w) (hspan s _ fun i hi ↦ by simpa [hLA] using hz i hi)
      fun e ↦ hw (hinjA (e.trans (map_zero (A s)).symm))
    simp only [ContinuousMap.coe_mk, ContinuousLinearMap.bilinearComp_apply, _root_.add_apply,
      ContinuousLinearMap.flip_apply]
    linarith
  · have hp := (h s).kernel_definite (u := A s w)
      (hrows s _ fun i hi ↦ by simpa [hLA] using hz i hi)
      fun e ↦ hw (hinjA (e.trans (map_zero (A s)).symm))
    rw [kernelSign, if_pos hc, one_mul] at hp
    simp only [ContinuousMap.coe_mk, ContinuousLinearMap.bilinearComp_apply, _root_.add_apply,
      ContinuousLinearMap.flip_apply]
    linarith

namespace QuadraticData.IsMorseData

section Form

variable {m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {k : Fin (n + 1) → ℕ}
  {X : QuadraticData n P k} {B : C(P, FramingSpace c (n + 1))}
  {θ : ∀ r, Fin (k r + 1) →o Fin 2} (h : X.IsMorseData B θ) (β : Fin m) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

include h in
/-- **A family of Morse data has the Morse form** on everything. -/
theorem isMorseForm : IsMorseForm c (h.admissible.family β g).family.total univ := by
  obtain ⟨A, hA⟩ := exists_morseCoords (B := B.comp g) (T := X.rows.comp g) (H := X.form.comp g)
    fun s ↦ h.shape (g s)
  have hc1 : c ≤ n + 1 := (B (g (stdSimplex.vertex 0))).le
  let x₀ : Canon.TopologicalSimplex a.len → Coord (n + 1) := fun s i ↦
    if hi : (i : ℕ) < c then X.centre (g s) (rowDir (⟨i, hi⟩ : Fin c)) else 0
  have hx₀ : Continuous x₀ := continuous_pi fun i ↦ by
    by_cases hi : (i : ℕ) < c
    · simpa [x₀, hi, Function.comp_def] using
        (continuous_apply (rowDir (⟨i, hi⟩ : Fin c))).comp (X.centre.continuous.comp g.continuous)
    · simpa [x₀, hi] using continuous_const
  let ξ : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1) := fun q ↦
    A q.2 (q.1 - x₀ q.2)
  have hξ : IsSmoothAlongFibres ξ univ := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : Coord (n + 1) × Coord (n + 1) × (Coord (n + 1) →L[ℝ] Coord (n + 1)) ↦
      z.2.2 (z.1 - z.2.1))
    (contDiff_snd.snd.clm_apply (contDiff_fst.sub contDiff_snd.fst))
    (hx₀.prodMk A.continuous) univ
  have hξd : ∀ q : Coord (n + 1) × Canon.TopologicalSimplex a.len,
      HasFDerivAt (fun x ↦ ξ (x, q.2)) (A q.2) q.1 := fun q ↦
    (((A q.2).hasFDerivAt).comp q.1 ((hasFDerivAt_id q.1).sub_const (x₀ q.2))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  let dom₀ : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len) :=
    {q | (q.1, g q.2) ∈ (X.patches β).dom (0 : Fin 1)}
  let dom := (fun q ↦ (ξ q, q.2)) ⁻¹' dom₀
  have hpatch : IsPatchOf (h.admissible.family β g).family.total univ dom₀
      fun q ↦ (X.patches β).param (0 : Fin 1) (q.1, g q.2) :=
    Sites.isPatchOf_labelled (h.admissible.isPlaced β)
      (IsAdmissible.continuousOn_tag (X := X) β) g (0 : Fin 1) fun j ↦ Subsingleton.elim j _
  have hbij : BijOn (fun q ↦ (ξ q, q.2)) dom dom₀ := by
    refine ⟨fun q hq ↦ hq, fun q _ q' _ e ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      obtain ⟨x, s⟩ := q
      obtain ⟨y, s'⟩ := q'
      obtain rfl : s = s' := e₂
      exact Prod.ext (sub_left_inj.1 ((hA s).1 e₁)) rfl
    · obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective (f := (A q.2).toLinearMap).1
        (hA q.2).1 q.1
      have e : (ξ (x + x₀ q.2, q.2), q.2) = q := Prod.ext (by simpa [ξ] using hx) rfl
      exact ⟨(x + x₀ q.2, q.2), by simpa [dom, e] using hq, e⟩
  let F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ := fun q ↦
    X.centre (g q.2) (Fin.last n) + X.form (g q.2) (ξ q) (ξ q)
  have hF : IsSmoothAlongFibres F univ := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : Coord (n + 1) × ℝ × Coord (n + 1) × (Coord (n + 1) →L[ℝ] Coord (n + 1)) ×
        (Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) ↦
      z.2.1 + z.2.2.2.2 (z.2.2.2.1 (z.1 - z.2.2.1)) (z.2.2.2.1 (z.1 - z.2.2.1)))
    (by
      have hu : ContDiff ℝ ∞ fun z : Coord (n + 1) × ℝ × Coord (n + 1) ×
          (Coord (n + 1) →L[ℝ] Coord (n + 1)) × (Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) ↦
          z.2.2.2.1 (z.1 - z.2.2.1) :=
        contDiff_snd.snd.snd.fst.clm_apply (contDiff_fst.sub contDiff_snd.snd.fst)
      exact contDiff_snd.fst.add ((contDiff_snd.snd.snd.snd.clm_apply hu).clm_apply hu))
    (φ := fun s ↦ (X.centre (g s) (Fin.last n), x₀ s, A s, X.form (g s))) (by fun_prop) univ
  let K := fun s ↦ (X.form (g s) + (X.form (g s)).flip).bilinearComp (A s) (A s)
  have hF₁ : fibreDeriv F = fun q ↦ K q.2 (q.1 - x₀ q.2) := funext fun q ↦ by
    have hd := ((((X.form (g q.2)).hasFDerivAt.comp q.1 (hξd q)).clm_apply (hξd q)).const_add
      (X.centre (g q.2) (Fin.last n)))
    exact (hd.congr_fderiv (g' := K q.2 (q.1 - x₀ q.2))
      (ContinuousLinearMap.ext fun v ↦ by simp [K, ξ]; ring)).fderiv
  have hF₂ : ∀ q, fibreDeriv (fibreDeriv F) q = K q.2 := fun q ↦ by
    rw [hF₁]
    exact (((K q.2).hasFDerivAt.comp q.1 ((hasFDerivAt_id q.1).sub_const (x₀ q.2))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)).fderiv
  refine ⟨_, dom, fun q ↦ (X.patches β).param (0 : Fin 1) (ξ q, g q.2), F,
    hpatch.comp ?_ (hξ.mono (subset_univ _)) hbij (fun q _ ↦ ?_), hF,
    fun q ↦ (hF₂ q).symm ▸ (hA q.2).2.2, fun q _ ↦ ⟨X.times_last (ξ q, g q.2), fun hc i ↦ ?_⟩⟩
  · exact hpatch.isOpen.preimage
      ((continuousOn_univ.1 hξ.continuousOn).prodMk continuous_snd)
  · rw [show fibreDeriv ξ q = A q.2 from (hξd q).fderiv]
    exact (hA q.2).1
  · change X.times (ξ q, g q.2) (rowDir i) = _
    have e : (rowDir i : Fin (n + 1)) = Fin.castSucc ⟨n + i - c, by omega⟩ :=
      Fin.ext (by simp [val_rowDir])
    rw [e, times_castSucc, ← e]
    have hrow := (hA q.2).2.1 hc i (q.1 - x₀ q.2)
    simp only [ContinuousMap.comp_apply] at hrow
    rw [show ξ q = A q.2 (q.1 - x₀ q.2) from rfl, hrow]
    simp [x₀]

end Form

section Slot

variable {k : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {d : Index (n + 1)}
  {X : QuadraticData n P fun r ↦ (d.2.unop r).len} {B : C(P, FramingSpace k (n + 1))}
  {t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d}
  (h : X.IsMorseData B fun r ↦ vertexMap t.1 r) {L : SimplexCategoryᵒᵖ}
  (g : C(Canon.TopologicalSimplex L.unop.len, P))

/-- The family of Morse data as a bordism at the index, with the label of a slot. -/
abbrev member : ((fieldBord (labelType (n + 1))).obj d).obj L :=
  h.admissible.family (offLabel t) g

variable {hG : Tower.IsPartProperty
  (stepPart (IsMorseStepData k : CriticalData (n + 1) → Prop) (CriticalData.IsInFiltration k)
    (morseFormPart n k))}

/-- **Families of Morse data are in the step.** -/
theorem mem_morseStepSub : (morseStepSub hG).Mem (h.member g) :=
  (mem_singleSub_siteParts_iff hG fun σ W hW hσ ↦ morseFormPart_univ σ W hW hσ).2
    ⟨fun p _ ↦ h.hasCriticalPointsIn_isMorseStepData (offLabel t) g p,
      Or.inr (h.isMorseForm (offLabel t) g)⟩

variable (hstep : IsCentredStep
  (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k)) (morseStepSub hG))

/-- They are new families. -/
theorem mem_newPart :
    h.member g ∈ (Sub.newPart (W := morseStepSub hG) hstep.mem_of_simplicial d).obj L :=
  ⟨h.mem_morseStepSub g,
    h.not_hasCriticalPointsIn_isInFiltration (offLabel t) g le_rfl⟩

/-- **They are the new families of their slot.** -/
theorem mem_slotPart :
    (⟨h.member g, h.mem_newPart g hstep⟩ :
        (Sub.newPart (W := morseStepSub hG) hstep.mem_of_simplicial d : SSet.{0}).obj L) ∈
      (Sub.slotPart hstep.mem_of_simplicial (slotMap (hstep.isSiteMarking d)) t).obj L := by
  let s : Canon.TopologicalSimplex L.unop.len := stdSimplex.vertex 0
  refine (hstep.mem_slotPart_iff t _).2
    ⟨⟨(X.centrePoint (g s), s), h.admissible.centrePoint_mem (offLabel t) g s⟩,
      ⟨h.admissible.centrePoint_mem (offLabel t) g s,
        h.not_isCriticalIn_centre (offLabel t) g le_rfl s⟩,
      (slotAt_eq_iff t _ _).2 ⟨h.admissible.centre_mem_part (offLabel t) g s, fun r ↦ ?_⟩⟩
  exact h.admissible.slot_centrePoint g s r

/-- **They read as their framings** at their new points. -/
theorem readAt_of_isNewPoint (p : (Generation.family (h.member g)).total)
    (hp : IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration k)) L (h.member g) p.1) :
    readAt (fun J ↦ J.framingRows k)
      (h.member g : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p =
        (B (g p.1.2)).1 :=
  h.readAt_centre (offLabel t) g p
    ((h.not_isCriticalIn_iff (offLabel t) g le_rfl p).1 hp.2)

end Slot

end QuadraticData.IsMorseData

end CobordismGeneral.Generation
