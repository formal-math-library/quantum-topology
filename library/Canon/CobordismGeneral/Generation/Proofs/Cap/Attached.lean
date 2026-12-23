import Canon.CobordismGeneral.Generation.Proofs.Cap.ConvexMember
import Canon.CobordismGeneral.Generation.Proofs.Cap.CornerPath
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseSlot
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MinimumAttached

/-!
# The cap is attached to the bordisms without critical points

At the end of the path lowering the corner of a pair of indices zero and one the last time is
convex, so the cube there is a minimum, which the step of minima attaches.  As the boundary of the
cube stays without critical points along the path, every cap starting at the corner is attached
along its boundary, and reaches the bordisms of index at most zero up to a local map.

## Main definitions

* `CobordismGeneral.Generation.cornerEnd`: the cube at the end of the path.

## Main results

* `CobordismGeneral.Generation.exists_attached_cornerEnd`: the minimum is attached.
* `CobordismGeneral.Generation.exists_attached_cubeCorner`: the cap is attached.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat Matrix
open CobordismLow
open CobordismLow.Local (Index Sub IsLocal boundary part corep insertParam)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (exists_convexProfile intervalReading pairProfile
  quarter_lt_of_pairProfile_add_sq_lt cornerLo cornerHi cornerGrid singReading)
open scoped ContDiff unitInterval Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable (j : ℕ)

/-- The parameters of the minimum, read as the end of the path. -/
def endReading : DimensionOne.SimplexReading (framingSimplices 0 (j + 2)) I where
  read _ _ := ContinuousMap.const _ 1
  read_map _ _ _ _ := rfl

/-- The cube at the end of the path. -/
def cornerEnd :
    corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (framingSimplices 0 (j + 2)) ⟶
      fieldBord (labelType (j + 2)) :=
  profileMap (framingLabel (cornerFraming j)) (𝟙 _) (fun x ↦ isProfileModel_corner x) (endReading j)

/-- **The path ends at the end cube.** -/
theorem insertParam_cornerEnd (t : (framingSimplices 0 (j + 2)) _⦋0⦌) :
    insertParam (corep (Index.mk 1 (cubeIndex (j + 2)))) t ≫ cornerEnd j =
      insertParam (corep (Index.mk 1 (cubeIndex (j + 2))))
        ((SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ cornerPath j := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine congrArg (fun g : C(Canon.TopologicalSimplex l.unop.len, I) ↦
    (isProfileModel_corner z).family (framingLabel (cornerFraming j)).continuous.continuousOn g)
    (ContinuousMap.ext fun x ↦ ?_)
  change (1 : I) = intervalReading.read ((Δ[1] : SSet.{0}).map
    (SimplexCategory.const l.unop ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm 1)) x
  rw [intervalReading.read_map]
  exact (Subtype.ext ((edgeParam_const (L := op ⦋0⦌) 1 _).trans (by simp))).symm

variable {j}

/-- The times of the end over the whole cube. -/
theorem cornerEnd_span {t : Coord (j + 2)} :
    t ∈ (faceGrid (cornerCubeGrid j) (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).span 1 ↔
      ∀ r, t r ∈ Ioo ((cornerCubeGrid j).lo r 0 1) ((cornerCubeGrid j).hi r (Fin.last _) 1) :=
  Iff.rfl

/-- The whole cube has a colour. -/
theorem isSome_colour_id :
    (colour (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).isSome :=
  (isSome_colour_iff _).2 (by
    rw [Local.face, Local.mem_labels]
    exact Fin.succ_ne_zero (0 : Fin 1))

/-- **The end cube is convex.** The last time agrees over the box with a function whose second
derivatives are positive. -/
theorem exists_convex_cornerEnd :
    ∃ G : Coord (j + 2) × I → ℝ, IsSmoothAlongFibres G univ ∧
      (∀ q, fibreDeriv (fibreDeriv G) q ∈ morseForms 0) ∧
      ∀ u, profileTimes (timedRows (cornerFraming j)) (foldProfile j cornerProfile)
          (modelForm (cornerFraming j) 0) (u, (1 : I)) ∈
            (faceGrid (cornerCubeGrid j) (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).span 1 →
        profileLast (timedRows (cornerFraming j)) (foldProfile j cornerProfile)
          (modelForm (cornerFraming j) 0) (u, (1 : I)) = G (u, 1) := by
  obtain ⟨G, hG, hG₂, hGeq⟩ := exists_convexProfile
  have hs : IsSmoothAlongFibres (fun q : ℝ × I ↦ G q.1) univ := IsSmoothAlongFibres.of_contDiff hG
  refine ⟨profileLast (timedRows (cornerFraming j)) (foldProfile j fun q : ℝ × I ↦ G q.1)
    (modelForm (cornerFraming j) 0), ?_,
    fibreDeriv_fibreDeriv_mem_morseForms_zero (cornerFraming j) hs fun X _ ↦ hG₂ X,
    fun u hu ↦ ?_⟩
  · have h := (isSmoothAlongFibres_profileTimes (L := timedRows (cornerFraming j))
      (B := modelForm (cornerFraming j) 0) (isSmoothAlongFibres_foldProfile hs)).comp_contDiff
      (g := fun z : (Fin (j + 2 + 1) → ℝ) × Coord (j + 2) ↦ z.2 (Fin.last (j + 1)))
      ((contDiff_apply ℝ ℝ _).comp contDiff_snd) isOpen_univ
    simp only [profileTimes_last] at h
    exact h
  · have h0 := (cornerEnd_span.1 hu (Fin.last j).castSucc).1
    have h1 := (cornerEnd_span.1 hu (Fin.last (j + 1))).2
    rw [cornerCubeGrid_lo_castSucc_last] at h0
    rw [cornerCubeGrid_hi_last, profileTimes_last] at h1
    simp only [profileTimes_castSucc, timedRows_apply] at h0
    simp only [profileLast, foldProfile, cornerProfile, timedRows_apply, modelForm_apply] at h1 ⊢
    have hnn := modelBilin_zero_nonneg (cornerFraming j 1) u
    refine congrArg (· + modelBilin 0 (cornerFraming j 1).1 u u) (hGeq _ ?_).symm
    refine quarter_lt_of_pairProfile_add_sq_lt (Y := 0) ?_ ?_
    · change cornerLo ((1 : I) : ℝ) 0 0 < _ at h0
      simpa [cornerLo] using h0
    · change _ < cornerHi ((1 : I) : ℝ) 1 1 at h1
      norm_num [cornerHi, -modelBilin_apply] at h1 ⊢
      linarith

/-- **The end cube has a minimum.** -/
theorem exists_minimum_cornerEnd (l : SimplexCategoryᵒᵖ)
    (u : (framingSimplices 0 (j + 2)).obj l) (s : Canon.TopologicalSimplex l.unop.len) :
    ∃ (p : (cellFamily (cornerEnd j) u).family.total)
      (c : Coord (j + 2) → Bordism.Ambient (j + 2)), p.1.2 = s ∧
      IsFrameChart (fibre (cellFamily (cornerEnd j) u).family.total p.1.2) p.1.1
        (value (cellFamily (cornerEnd j) u) p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (j + 1))) 0 = 0 := by
  set B := cornerFraming j
  let u₀ : Coord (j + 2) := Pi.single 0 1
  have hrow : (B 1).1 (0 : Fin 1) = u₀ := by simp [B, u₀, cornerFraming, Values.coordinateTuple]
  have hfix : frameProjection (B 1).1 u₀ = u₀ := hrow ▸ frameProjection_framing (B 1).2 0
  have hform : ∀ v, modelBilin 0 (B 1).1 u₀ v = 0 := fun v ↦ by
    rw [modelBilin_apply, hfix, sub_self, zero_dotProduct]
    simp
  have hone : (B 1).1 (0 : Fin 1) ⬝ᵥ u₀ = 1 := by
    rw [cornerFraming_dotProduct]
    simp [u₀]
  have htime : ∀ r : Fin (j + 2), profileTimes (timedRows B) (foldProfile j cornerProfile)
      (modelForm B 0) (u₀, (1 : I)) r ∈ Ioo ((cornerCubeGrid j).lo r 0 1)
        ((cornerCubeGrid j).hi r (Fin.last _) 1) := fun r ↦ by
    cases r using Fin.lastCases with
    | last =>
      rw [cornerCubeGrid_lo_last, cornerCubeGrid_hi_last, profileTimes_last]
      simp only [foldProfile, cornerProfile, timedRows_apply, modelForm_apply, hform,
        timedRow_apply_row (B 1).1 u₀ (i := (0 : Fin 1))
          (show ((Fin.last j : Fin (j + 1)) : ℕ) + 1 = j + 1 + ((0 : Fin 1) : ℕ) by simp)]
      change _ ∈ Ioo (cornerLo ((1 : I) : ℝ) 1 0) (cornerHi ((1 : I) : ℝ) 1 1)
      rw [hone]
      norm_num [cornerLo, cornerHi, pairProfile]
    | cast r =>
      cases r using Fin.lastCases with
      | last =>
        rw [cornerCubeGrid_lo_castSucc_last, cornerCubeGrid_hi_castSucc_last,
          profileTimes_castSucc, timedRows_apply, timedRow_apply_row _ u₀ (i := (0 : Fin 1))
            (show ((Fin.last j : Fin (j + 1)) : ℕ) + 1 = j + 1 + ((0 : Fin 1) : ℕ) by simp)]
        change _ ∈ Ioo (cornerLo ((1 : I) : ℝ) 0 0) (cornerHi ((1 : I) : ℝ) 0 1)
        rw [hone]
        norm_num [cornerLo, cornerHi]
      | cast r =>
        rw [profileTimes_castSucc, timedRows_apply, timedRow_apply_untimed _ _
          (show ((r.castSucc : Fin (j + 1)) : ℕ) + 1 < j + 1 by simp),
          cornerCubeGrid_lo_castSucc, cornerCubeGrid_hi_castSucc]
        change (0 : ℝ) ∈ Ioo ((![-9, 8] : Fin 2 → ℝ) 0) ((![-8, 9] : Fin 2 → ℝ) 1)
        norm_num
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 (isSome_colour_id (j := j))
  have i : Fin (colour (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).toList.length :=
    ⟨0, by rw [hβ]; exact Nat.one_pos⟩
  obtain ⟨p, c, hp, -, hc, hcrit⟩ := (isProfileModel_corner
      (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).exists_criticalChart
    (fun _ ↦ (framingLabel B).continuous.continuousOn) ((endReading j).read u) i s
    (u := u₀) htime fun v ↦ by
      change profileDeriv (timedRows B) (foldProfile j cornerProfile) (modelForm B (1 - 1))
        (u₀, (1 : I)) v (Fin.last (j + 1)) = 0
      rw [foldModel_deriv_last isSmoothAlongFibres_cornerProfile B le_rfl, hform, mul_zero,
        add_zero]
      have e : deriv (fun x ↦ cornerProfile (x, (1 : I))) 1 = 0 := by
        rw [show (fun x ↦ cornerProfile (x, (1 : I))) = pairProfile 0 from rfl,
          (Sites.hasDerivAt_pairProfile 0 1).deriv]
        norm_num
      rw [show (B 1).1 ⟨1 - 1, by omega⟩ ⬝ᵥ u₀ = 1 from hone]
      rw [e, mul_zero]
  exact ⟨p, c, hp, hc, hcrit⟩

variable
  (hslot : ∀ (d : Index (j + 2))
    (t : Sub.OffPart (part (boundary 1 (cubeIndex (j + 2)))) d),
    Canon.IsWeakEquivalence
      ((Sub.slotPart (isCentredStep_morseStep (n := j + 1) (Nat.zero_le _)).mem_of_simplicial
        (slotMap ((isCentredStep_morseStep (n := j + 1) (Nat.zero_le _)).isSiteMarking d)) t).ι ≫
          morseReading (morseStepSub_le_beforeBirths _)
            (isCentredStep_morseStep (n := j + 1) (Nat.zero_le _)) d))

/-- The data of the middle of the step of minima are those of index at most zero. -/
theorem isInFiltration_one_iff {n : ℕ} {J : CriticalData n} :
    CriticalData.IsInFiltration 1 J ↔ J.IsBeforeBirths 0 := by
  rw [J.isInFiltration_succ]
  exact or_congr Iff.rfl ⟨fun ⟨_, h, _⟩ ↦ absurd h (Nat.not_lt_zero _),
    fun ⟨_, h, _⟩ ↦ absurd h (Nat.not_lt_zero _)⟩

include hslot in
/-- **The minimum at the end of the path is attached.** -/
theorem exists_attached_cornerEnd
    (Φ : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (framingSimplices 0 (j + 2)) ⟶
      (filtration (j + 1) 1).toDiagram)
    (hΦ : Φ ≫ (filtration (j + 1) 1).ι = cornerEnd j) :
    ∃ (P : Local.Diagram (j + 2))
      (w₀ : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⋙
        tensorRight (framingSimplices 0 (j + 2)) ⟶ (filtration (j + 1) 0).toDiagram)
      (a : (filtration (j + 1) 0).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (framingSimplices 0 (j + 2)) ⟶ P)
      (e : P ⟶ (filtration (j + 1) 1).toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (j + 2)))).ι
          (tensorRight (framingSimplices 0 (j + 2)))) a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE (monotone_filtration zero_le_one) ∧ c ≫ e = Φ := by
  have key : ∀ (U : Sub (fieldBord (labelType (j + 2)))) (hU : filtration (j + 1) 0 ≤ U)
      (_ : U = criticalSub fun J ↦ J.IsBeforeBirths 0)
      (Φ : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (framingSimplices 0 (j + 2)) ⟶
        U.toDiagram), Φ ≫ U.ι = cornerEnd j →
      ∃ (P : Local.Diagram (j + 2))
        (w₀ : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⋙
          tensorRight (framingSimplices 0 (j + 2)) ⟶ (filtration (j + 1) 0).toDiagram)
        (a : (filtration (j + 1) 0).toDiagram ⟶ P)
        (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
          tensorRight (framingSimplices 0 (j + 2)) ⟶ P)
        (e : P ⟶ U.toDiagram),
        IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (j + 2)))).ι
            (tensorRight (framingSimplices 0 (j + 2)))) a c ∧
          IsLocal e ∧ a ≫ e = Sub.homOfLE hU ∧ c ≫ e = Φ := by
    rintro U hU rfl Φ hΦ
    obtain ⟨G, hG, hB, hGeq⟩ := exists_convex_cornerEnd (j := j)
    have h := isProfileModel_corner (𝟙 (Index.mk 1 (cubeIndex (j + 2))))
    have hta := fun s ↦ (framingLabel (cornerFraming j)).continuous.continuousOn (s := s)
    refine exists_attached_morse (Nat.zero_le _) (singReading _) Φ (fun l u ↦ ?_) (fun l u ↦ ?_)
      (fun l u s ↦ ?_) ?_ hslot
    · rw [hΦ]
      exact h.morseFormPart_zero (hta _) ((endReading j).read u) G hG hB
        (fun v _ hv ↦ hGeq v hv) isSome_colour_id
    · rw [hΦ]
      exact fun q c hc hcrit ↦ isMorseStepData_zero (h.hasCriticalPointsIn_isMorse_zero (hta _)
        ((endReading j).read u) G hB (fun v _ hv ↦ hGeq v hv) q c hc hcrit)
    · simp only
      rw [hΦ]
      obtain ⟨p, c, hp, hc, hcrit⟩ := exists_minimum_cornerEnd l u s
      exact ⟨p, c, hp, hc, hcrit, h.hasCriticalPointsIn_isMorse_zero (hta _)
        ((endReading j).read u) G hB (fun v _ hv ↦ hGeq v hv) p c hc hcrit,
        funext fun i ↦ i.elim0⟩
    · rw [Sites.readingMap_singReading]
      exact Canon.IsWeakEquivalence.id _
  refine key _ (monotone_filtration zero_le_one) ?_ Φ hΦ
  exact congrArg criticalSub (funext fun J ↦ propext isInFiltration_one_iff)

include hslot in
/-- **The cap is attached.** A cap of index at most zero starting at the corner, whose boundary has
no critical points, is attached along its boundary. -/
theorem exists_attached_cubeCorner
    {capBoundary : (part (cubeCornerBoundary j)).toDiagram ⟶ (filtration (j + 1) 0).toDiagram}
    {cap : (part (cubeCorner j)).toDiagram ⟶ (filtration (j + 1) 1).toDiagram}
    (hcap : capBoundary ≫ Sub.homOfLE (monotone_filtration zero_le_one) =
      Sub.homOfLE (Local.part_mono (cubeCornerBoundary_le j)) ≫ cap)
    (hstart : ∀ c : corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram,
      c ≫ (part (cubeCorner j)).ι = cornerCube j →
        insertParam (corep (Index.mk 1 (cubeIndex (j + 2))))
          ((SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ cornerPath j =
            c ≫ cap ≫ (filtration (j + 1) 1).ι) :
    ∃ (P : Local.Diagram (j + 2)) (a : (filtration (j + 1) 0).toDiagram ⟶ P)
      (c : (part (cubeCorner j)).toDiagram ⟶ P) (e : P ⟶ (filtration (j + 1) 1).toDiagram),
      IsPushout capBoundary (Sub.homOfLE (Local.part_mono (cubeCornerBoundary_le j))) a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE (monotone_filtration zero_le_one) ∧ c ≫ e = cap := by
  obtain ⟨w, k, -, hk, sq⟩ := exists_isPushout_cubeCorner j
  let F₀ := filtration (j + 1) 0
  let F₁ := filtration (j + 1) 1
  let Δ₁ : SSet.{0} := Δ[1]
  let t₀ : Δ₁ _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let t₁ : Δ₁ _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  let ιB := (part (boundary 1 (cubeIndex (j + 2)))).ι
  let x : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight Δ₁ ⟶ F₁.toDiagram :=
    Sub.lift (cornerPath j) _ fun y ↦ cornerPath_mem_filtration y
  let v : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⋙ tensorRight Δ₁ ⟶ F₀.toDiagram :=
    Sub.lift (Functor.whiskerRight ιB (tensorRight Δ₁) ≫ cornerPath j) _
      fun y ↦ cornerPath_mem_filtration_zero _ y.1.2
  have hv : v ≫ Sub.homOfLE (monotone_filtration zero_le_one) =
      Functor.whiskerRight ιB (tensorRight Δ₁) ≫ x :=
    (cancel_mono F₁.ι).1 rfl
  let pt : (framingSimplices 0 (j + 2)) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm
    ⟨Fin.elim0, linearIndependent_empty_type⟩
  have : ∀ l, Subsingleton ((framingSimplices 0 (j + 2)).obj l) := fun l ↦
    ((TopCat.of (FramingSpace 0 (j + 2))).toSSetObjEquiv l).subsingleton
  have := Local.isIso_insertParam_of_subsingleton
    (part (boundary 1 (cubeIndex (j + 2)))).toDiagram pt
  have := Local.isIso_insertParam_of_subsingleton (corep (Index.mk 1 (cubeIndex (j + 2)))) pt
  let Φ := inv (insertParam (corep (Index.mk 1 (cubeIndex (j + 2)))) pt) ≫ insertParam _ t₁ ≫ x
  obtain ⟨P, w₀, a, c, e, hP, he, hae, hce⟩ := exists_attached_cornerEnd hslot Φ (by
    rw [Category.assoc, Category.assoc, IsIso.inv_comp_eq]
    exact (insertParam_cornerEnd j pt).symm)
  have h₁ : ∃ (P : Local.Diagram (j + 2)) (a : F₀.toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ P) (e : P ⟶ F₁.toDiagram),
      IsPushout (insertParam _ t₁ ≫ v) ιB a c ∧ IsLocal e ∧
        a ≫ e = Sub.homOfLE (monotone_filtration zero_le_one) ∧
          c ≫ e = insertParam _ t₁ ≫ x := by
    refine ⟨P, a, insertParam _ pt ≫ c, e, ?_, he, hae, ?_⟩
    · have sq' : IsPushout (insertParam (part (boundary 1 (cubeIndex (j + 2)))).toDiagram pt) ιB
          (Functor.whiskerRight ιB (tensorRight (framingSimplices 0 (j + 2))))
          (insertParam (corep (Index.mk 1 (cubeIndex (j + 2)))) pt) :=
        IsPushout.of_horiz_isIso ⟨(Local.insertParam_naturality ιB pt).symm⟩
      have ev : insertParam (part (boundary 1 (cubeIndex (j + 2)))).toDiagram t₁ ≫ v =
          insertParam (part (boundary 1 (cubeIndex (j + 2)))).toDiagram pt ≫ w₀ := by
        refine (cancel_mono (Sub.homOfLE
          (monotone_filtration (n := j + 1) zero_le_one))).1 ?_
        rw [Category.assoc, Category.assoc, hv, ← hae, ← Category.assoc w₀, hP.w, Category.assoc,
          hce]
        simp only [Φ, ← Category.assoc, ← Local.insertParam_naturality]
        simp [ιB]
      rw [ev]
      exact sq'.paste_horiz hP
    · rw [Category.assoc, hce, IsIso.hom_inv_id_assoc]
  obtain ⟨Q, a', c', e', hQ, he', hae', hce'⟩ := Local.exists_attached_of_path v x hv t₁ t₀ h₁
  have hcap₀ : insertParam (corep (Index.mk 1 (cubeIndex (j + 2)))) t₀ ≫ x = k ≫ cap := by
    refine (cancel_mono F₁.ι).1 ?_
    rw [Category.assoc, Category.assoc]
    exact hstart k hk
  refine Local.exists_attached_of_isPushout sq hcap ⟨Q, a', c', e', ?_, he', hae',
    hce'.trans hcap₀⟩
  have e₀ : w ≫ capBoundary = insertParam _ t₀ ≫ v :=
    (cancel_mono (Sub.homOfLE (monotone_filtration (n := j + 1) zero_le_one))).1 (by
      rw [Category.assoc, hcap, ← Category.assoc, sq.w, Category.assoc, ← hcap₀, Category.assoc,
        hv, ← Category.assoc, ← Category.assoc, Local.insertParam_naturality])
  rw [e₀]
  exact hQ

end CobordismGeneral.Generation
