/-
Identities in normal form for vertical composition.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.AxisNodes
import Canon.Lemmas.DefectTQFT.Gray.Engine.SqueezeBox
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereNormal
import Canon.Lemmas.DefectTQFT.Gray.Drawing.HeightSwitch

/-!
# Identities in normal form

The ball of an identity is in normal form in the product picture of the whole cube, and the
identity on a sphere in the cube less one squeezed box, with the switch at its middle height.

## Main results

* `DefectTQFT.isNormal_of_idBall`, `DefectTQFT.isNormal_id_squeezeBox`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b} {X Y : StepSequence G f g} {η δ : ℝ}

/-- A switch between two sequences shows their sphere. -/
theorem eqOn_heightSwitch (hX : X.HasMargin glyph η) (hY : Y.HasMargin glyph η) (hη₀ : 0 ≤ η)
    (hη : η ≤ 1 / 2) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1) :
    EqOn (heightSwitch s (productMark glyph X) (productMark glyph Y)) (sphereMark glyph X Y)
      cubeBoundary := fun _ hp =>
  sphereMark_eq_heightSwitch hη₀ hη hX hY hp rfl rfl (fun h => h.trans_le hs₀)
    fun h => hs₁.trans_eq h.symm

/-- A switch between equal pictures does not show. -/
theorem heightSwitch_self {α : Type*} (s : ℝ) (μ : (Fin 3 → ℝ) → α) : heightSwitch s μ μ = μ :=
  funext fun _ => ite_self _

/-- A ball of an identity is in normal form in the product picture of the cube. -/
theorem isNormal_of_idBall
    (hglyph : glyph.IsLineOrTurn)
    {M : DefectObj D} {V : DefectBordism (DefectObj.empty D) M}
    {ψ : M.complex.PictureIso cubeBoundary (sphereMark glyph X X) fun q => [cubeOutward q]}
    (hV : V.IsBall (productMark glyph X) ![1, 1, 1] ψ) (hX : X.HasMargin glyph η)
    (hη : η ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ : 2 * δ ≤ η)
    (ρ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    IsNormal V.toHom δ (fun x => (ψ.toHomeomorph x).1) (piercedCube ∅) (productMark glyph X) ρ := by
  have hone : (![1, 1, 1] : Fin 3 → ℝ) = 1 := funext fun i => by fin_cases i <;> rfl
  obtain ⟨e, e', he, hstr, hpic⟩ := hV.exists_isPictured (fun i => by simp [hone])
    (isTame_productMark glyph hglyph X _) ρ
  simp only [hone, Pi.one_apply, one_mul] at hpic hstr
  have hbox : boxWithHoles (1 : Fin 3 → ℝ) [] = piercedCube ∅ := by
    simp [boxWithHoles, piercedCube_empty]
  rw [hbox] at hpic
  have hd : EqOn (productMark glyph X) (sphereMark glyph X X) cubeBoundary := by
    have := eqOn_heightSwitch hX hX (by linarith : 0 ≤ η) (by linarith) (le_refl (0 : ℝ)) one_pos
    rwa [heightSwitch_self] at this
  have hmem : ∀ q, q ∈ piercedCube (∅ : Set (Fin 3 → ℝ)) → ∀ i, q i ∈ Icc (0 : ℝ) 1 :=
    fun q hq => hq.1
  refine V.isNormal_of_push hpic (T := Homeomorph.refl _) (KeepsMarks.refl fun _ _ => rfl)
    (image_id _) he (fun x => rfl) hδ₀ (by linarith) hmem (fun q hq _ => ⟨hq, notMem_empty q⟩)
    ((X.isRegularPicture glyph hglyph).mono (subset_univ _)).isBent
    (isSphereDiagram_of_eqOn glyph hglyph (hX.isFlat hδ) hd) (fun p hp => ?_)
    (fun x => mem_cubeBoundary_iff_mem_cubeFrontier.1 (ψ.toHomeomorph x).2) fun x => ?_
  · have hp' := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
    exact (hstr p hp').trans (congrArg Mark.stratum (hd hp')).symm
  · have := x.2.2.2.1
    simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this

/-- The identity on a sphere is in normal form around one squeezed box. -/
theorem isNormal_id_squeezeBox
    (hglyph : glyph.IsLineOrTurn)
    {S : DefectObj D}
      (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q])
    (hX : X.HasMargin glyph η) (hY : Y.HasMargin glyph η) (hη : η ≤ 1 / 4) {k a₁ b₁ : ℝ}
    (hk : k ∈ Ioo (0 : ℝ) 1) (hab : a₁ < b₁) (hδ₀ : 0 < δ) (hδ : 2 * δ ≤ η * (1 - k))
    (hδa : 2 * δ ≤ a₁) (hδb : 2 * δ ≤ 1 - b₁) :
    IsNormal (𝟙 S) δ (fun x => (ψ.toHomeomorph x).1) (piercedCube (openBox η k a₁ b₁))
      (heightSwitch ((a₁ + b₁) / 2) (productMark glyph X) (productMark glyph Y))
      fun x => squeezeBox η k a₁ b₁ (ψ.toHomeomorph x).1 := by
  obtain ⟨hk₀, hk₁⟩ := hk
  have hη₀ : 0 < η := by nlinarith
  have hη2 : η ≤ 1 / 2 := by linarith
  have hηk : η * (1 - k) < η := by nlinarith
  have hηk₀ : 0 < η * (1 - k) := mul_pos hη₀ (by linarith)
  set δ' := η / 4 with hδ'
  set s := (a₁ + b₁) / 2 with hs
  set μ₀ := heightSwitch (1 / 2) (productMark glyph X) (productMark glyph Y) with hμ₀
  set ν := heightSwitch s (productMark glyph X) (productMark glyph Y) with hν
  have hb₀ := eqOn_heightSwitch hX hY hη₀.le hη2 (s := 1 / 2) (by norm_num) (by norm_num)
  have hb := eqOn_heightSwitch hX hY hη₀.le hη2 (s := s) (by linarith) (by linarith)
  have hprod : ∀ (Z : StepSequence G f g) (U : Set (Fin 3 → ℝ)),
      IsRegularPicture (productMark glyph Z) U := fun Z U =>
    (Z.isRegularPicture glyph hglyph).mono (subset_univ _)
  have hflat : ∀ {d t : ℝ}, 2 * d ≤ η → 2 * d ≤ t → t < 1 - 2 * d →
      IsFlat d (heightSwitch t (productMark glyph X) (productMark glyph Y)) :=
    fun h h₁ h₂ => (hX.isFlat h).heightSwitch (hY.isFlat h) h₁ h₂
  have hshell : IsClosed {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ'} := by
    refine IsClosed.inter ?_ (isClosed_le isPiecewiseAffine_cubeDepth.continuous continuous_const)
    show IsClosed {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  have hmargin : ∀ q : Fin 3 → ℝ, cubeDepth q ≤ 2 * δ' → q 2 = 1 / 2 →
      q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 := fun q hq e => by
    by_contra hn
    simp only [not_or, not_le] at hn
    have : η / 2 < cubeDepth q := lt_min (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by linarith))
    linarith
  have hn := isNormal_id ψ (isTame_sphereMark glyph hglyph X Y)
    (isRegularPicture_sphereMark glyph hglyph X Y).steady (δ := δ') (μ := μ₀) (by linarith)
    (by linarith) (hflat (by linarith) (by linarith) (by linarith))
    (isSphereDiagram_of_eqOn glyph hglyph (hflat (by linarith) (by linarith) (by linarith)) hb₀)
    hb₀ ((hprod X _).heightSwitch hshell (hprod Y _)
      (fun q hq e => productMark_eq_of_margin hη₀.le hη2 hX hY (hmargin q hq.2 e))
      fun q hq e => productMark_ne_crease_of_margin hη₀.le hη2 hX (hmargin q hq.2 e)).isBent
  obtain ⟨W, hW, hpic⟩ := hn.pictured
  -- the axis map from the shell
  obtain ⟨gx, gxa, gxm, gxs, gxn, gxseg⟩ := exists_axisThrough 5
    (fun | 0 => 0 | 1 => η / 2 | 2 => η | 3 => 1 - η | 4 => 1 - η / 2 | _ => 1)
    (fun | 0 => 0 | 1 => η * (1 - k) | 2 => η | 3 => 1 - η | 4 => 1 - η * (1 - k) | _ => 1)
    (fun j hj => by interval_cases j <;> simp <;> linarith)
    (fun j hj => by interval_cases j <;> simp <;> linarith)
  obtain ⟨gz, gza, gzm, gzs, gzn, gzseg⟩ := exists_axisThrough 5
    (fun | 0 => 0 | 1 => η / 2 | 2 => η | 3 => 1 - η | 4 => 1 - η / 2 | _ => 1)
    (fun
      | 0 => 0 | 1 => a₁ | 2 => a₁ + (b₁ - a₁) * η | 3 => a₁ + (b₁ - a₁) * (1 - η) | 4 => b₁
      | _ => 1)
    (fun j hj => by interval_cases j <;> simp <;> linarith)
    (fun j hj => by interval_cases j <;> simp <;> nlinarith)
  have hx0 : gx 0 = 0 := by simpa using gxn 0 (by norm_num)
  have hx5 : gx 1 = 1 := by simpa using gxn 5 le_rfl
  have hz0 : gz 0 = 0 := by simpa using gzn 0 (by norm_num)
  have hz5 : gz 1 = 1 := by simpa using gzn 5 le_rfl
  have hxmid : ∀ x ∈ Icc η (1 - η), gx x = x := fun x hx => by
    have h := gxseg 2 (by norm_num) x (by simpa using hx)
    simp only [div_self (by linarith : (1 - η - η) ≠ 0)] at h
    rw [h]
    ring
  have hzmid : ∀ x ∈ Icc η (1 - η), gz x = a₁ + (b₁ - a₁) * x := fun x hx => by
    have h := gzseg 2 (by norm_num) x (by simpa using hx)
    have hslope : (a₁ + (b₁ - a₁) * (1 - η) - (a₁ + (b₁ - a₁) * η)) / (1 - η - η) = b₁ - a₁ := by
      rw [div_eq_iff (by linarith)]
      ring
    simp only [hslope] at h
    rw [h]
    ring
  have hxmc : ∀ x, marginClamp η (gx x) = marginClamp η x := fun x => by
    have h₁ : gx η = η := hxmid η ⟨le_rfl, by linarith⟩
    have h₂ : gx (1 - η) = 1 - η := hxmid _ ⟨by linarith, le_rfl⟩
    simp only [marginClamp]
    rcases le_total x η with h | h
    · have := (gxm.monotone h).trans_eq h₁
      grind
    rcases le_total (1 - η) x with h' | h'
    · have := h₂.symm.trans_le (gxm.monotone h')
      grind
    · rw [hxmid x ⟨h, h'⟩]
  have hshellx : ∀ u ∈ Icc (0 : ℝ) 1, gx (shellCoord (η / 2) u) = marginSqueeze η k u := by
    intro u hu
    rcases le_total u η with h | h
    · have hv : shellCoord (η / 2) u = η / 2 + u / 2 := by simp only [shellCoord]; grind
      have hh := gxseg 1 (by norm_num) (η / 2 + u / 2)
        (by simp only; constructor <;> linarith [hu.1])
      simp only [show η - η * (1 - k) = k * η by ring, show η - η / 2 = η / 2 by ring] at hh
      rw [hv, hh, marginSqueeze, marginClamp, min_eq_right (by linarith), max_eq_left h]
      field_simp
      ring
    rcases le_total (1 - η) u with h' | h'
    · have hv : shellCoord (η / 2) u = (1 + u) / 2 - η / 2 := by simp only [shellCoord]; grind
      have hh := gxseg 3 (by norm_num) ((1 + u) / 2 - η / 2)
        (by simp only; constructor <;> linarith [hu.2])
      simp only [show 1 - η * (1 - k) - (1 - η) = k * η by ring,
        show 1 - η / 2 - (1 - η) = η / 2 by ring] at hh
      rw [hv, hh, marginSqueeze, marginClamp, min_eq_left h', max_eq_right (by linarith)]
      field_simp
      ring
    · rw [shellCoord_of_mem ⟨by linarith, by linarith⟩, hxmid u ⟨h, h'⟩,
        marginSqueeze_of_mem ⟨h, h'⟩]
  have hshellz : ∀ u ∈ Icc (0 : ℝ) 1, gz (shellCoord (η / 2) u) = a₁ + (b₁ - a₁) * u := by
    intro u hu
    rcases le_total u η with h | h
    · have hv : shellCoord (η / 2) u = η / 2 + u / 2 := by simp only [shellCoord]; grind
      have hh := gzseg 1 (by norm_num) (η / 2 + u / 2)
        (by simp only; constructor <;> linarith [hu.1])
      simp only [show a₁ + (b₁ - a₁) * η - a₁ = (b₁ - a₁) * η by ring,
        show η - η / 2 = η / 2 by ring] at hh
      rw [hv, hh]
      field_simp
      ring
    rcases le_total (1 - η) u with h' | h'
    · have hv : shellCoord (η / 2) u = (1 + u) / 2 - η / 2 := by simp only [shellCoord]; grind
      have hh := gzseg 3 (by norm_num) ((1 + u) / 2 - η / 2)
        (by simp only; constructor <;> linarith [hu.2])
      simp only [show b₁ - (a₁ + (b₁ - a₁) * (1 - η)) = (b₁ - a₁) * η by ring,
        show 1 - η / 2 - (1 - η) = η / 2 by ring] at hh
      rw [hv, hh]
      field_simp
      ring
    · rw [shellCoord_of_mem ⟨by linarith, by linarith⟩, hzmid u ⟨h, h'⟩]
  set gs : Fin 3 → ℝ → ℝ := ![gx, gx, gz] with hgs
  have gm : ∀ i, StrictMono (gs i) := fun i => by fin_cases i <;> simpa [hgs]
  obtain ⟨R, hR, hR', hRg⟩ := exists_axisMap (g := gs)
    (fun i => by fin_cases i <;> simpa [hgs]) gm (fun i => by fin_cases i <;> simpa [hgs])
  have hbox : IsAxisBox R := ⟨hR, hR', gs, gm, hRg⟩
  have R0 : R 0 = 0 := funext fun i => by fin_cases i <;> simp [hRg, hgs, hx0, hz0]
  have R1 : R 1 = 1 := funext fun i => by fin_cases i <;> simp [hRg, hgs, hx5, hz5]
  obtain ⟨hc, hc'⟩ := hbox.isCubeMap R0 R1
  have hhole : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) →
      R (shellMap (η / 2) (q, 0)) = squeezeBox η k a₁ b₁ q := fun q hq => by
    funext i
    rw [hRg, show shellMap (η / 2) (q, 0) i = shellCoord (shellPush (η / 2) 0) (q i) from rfl,
      shellPush_of_mem ⟨le_rfl, zero_le_one⟩, sub_zero, mul_one]
    fin_cases i <;> simp [hgs, squeezeBox]
    exacts [hshellx _ (hq 0), hshellx _ (hq 1), hshellz _ (hq 2)]
  have hmark : ∀ q, (∀ i, q i ∈ Icc (0 : ℝ) 1) → ν (R q) = μ₀ q := fun q _ => by
    have hhalf : gz (1 / 2) = s := (hzmid _ ⟨by linarith, by linarith⟩).trans (by rw [hs]; ring)
    have hiff : R q 2 ≤ s ↔ q 2 ≤ 1 / 2 := by
      rw [show R q 2 = gz (q 2) by simp [hRg, hgs], ← hhalf]
      exact gzm.le_iff_le
    have e₀ : marginClamp η (R q 0) = marginClamp η (q 0) := by simp [hRg, hgs, hxmc]
    have e₁ : marginClamp η (R q 1) = marginClamp η (q 1) := by simp [hRg, hgs, hxmc]
    by_cases h : q 2 ≤ 1 / 2
    · rw [hν, hμ₀, heightSwitch_of_le h, heightSwitch_of_le (hiff.2 h)]
      exact productMark_congr hX e₀ e₁
    · rw [hν, hμ₀, heightSwitch_of_lt (not_le.1 h),
        heightSwitch_of_lt (not_le.1 fun h' => h (hiff.1 h'))]
      exact productMark_congr hY e₀ e₁
  have hδ'2 : (2 : ℝ) * δ' = η / 2 := by rw [hδ']; ring
  have hmem : ∀ q, R q ∈ piercedCube (openBox η k a₁ b₁) ↔
      (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ' := fun q => by
    have hcube : (∀ i, R q i ∈ Icc (0 : ℝ) 1) ↔ ∀ i, q i ∈ Icc (0 : ℝ) 1 := by
      refine ⟨fun h i => ?_, fun h i => ⟨(hc.mapsTo ⟨fun j => (h j).1, fun j => (h j).2⟩).1 i,
        (hc.mapsTo ⟨fun j => (h j).1, fun j => (h j).2⟩).2 i⟩⟩
      have := hc'.mapsTo (x := R q) ⟨fun j => (h j).1, fun j => (h j).2⟩
      rw [R.symm_apply_apply] at this
      exact ⟨this.1 i, this.2 i⟩
    simp only [piercedCube, Set.mem_sdiff, mem_ofPred_eq, hcube, hδ'2]
    refine and_congr_right fun hq => ⟨fun hn => ?_, ?_⟩
    · by_contra hd
      have hin : ∀ i, η / 2 < q i ∧ q i < 1 - η / 2 := fun i => by
        have h := (not_le.1 hd).trans_le (cubeDepth_le q i)
        simp only [endDist, lt_min_iff] at h
        exact ⟨h.1, by linarith [h.2]⟩
      have hsm := strictMono_shellCoord (η / 2)
      have hs0 := shellCoord_zero (c := η / 2) (by linarith)
      have hs1 := shellCoord_one (c := η / 2) (by linarith) (by linarith)
      choose u hu using fun i => surjective_shellCoord (η / 2) (q i)
      have hu' : ∀ i, u i ∈ Ioo (0 : ℝ) 1 := fun i =>
        ⟨hsm.lt_iff_lt.1 (by rw [hu, hs0]; exact (hin i).1),
          hsm.lt_iff_lt.1 (by rw [hu, hs1]; exact (hin i).2)⟩
      refine hn ⟨u, hu', ?_⟩
      rw [← hhole u fun i => ⟨(hu' i).1.le, (hu' i).2.le⟩]
      refine congrArg R (funext fun i => ?_)
      rw [show shellMap (η / 2) (u, 0) i = shellCoord (shellPush (η / 2) 0) (u i) from rfl,
        shellPush_of_mem ⟨le_rfl, zero_le_one⟩, sub_zero, mul_one, hu]
    · rintro hd ⟨u, hu, he⟩
      rw [← hhole u fun i => ⟨(hu i).1.le, (hu i).2.le⟩] at he
      rw [← R.injective he] at hd
      have hsm := strictMono_shellCoord (η / 2)
      have hin : ∀ i, η / 2 < endDist (shellMap (η / 2) (u, 0) i) := fun i => by
        simp only [shellMap, shellPush_of_mem (left_mem_Icc.2 zero_le_one), sub_zero, mul_one]
        have h0 := hsm (hu i).1
        have h1 := hsm (hu i).2
        rw [shellCoord_zero (by linarith)] at h0
        rw [shellCoord_one (by linarith) (by linarith)] at h1
        exact lt_min h0 (by linarith)
      exact hd.not_gt (lt_min (lt_min (hin 0) (hin 1)) (hin 2))
  have hplace : (fun x => R (shellMap (2 * δ') ((ψ.toHomeomorph x).1, 0))) =
      fun x => squeezeBox η k a₁ b₁ (ψ.toHomeomorph x).1 := funext fun x => by
    rw [hδ'2]
    exact hhole _ (ψ.toHomeomorph x).2.1
  rw [← hW, ← hplace]
  refine W.isNormal_of_push hpic (T := R)
    (keepsMarks_axisMap hR hR' hRg gm fun v hv => hmark v hv.1) (Set.ext fun q => ?_)
    (IsSphereSymmetry.of_cubeMap hR hR' hc hc' fun k q _ q' _ hl j hj => by rw [hRg, hRg, hl j hj])
    (fun x => rfl) hδ₀ (by linarith) (fun q hq => hq.1)
    (fun q hq hqd => ⟨hq, notMem_openBox_of_depth hη₀.le hη2 hk₀ hab hδ hδa hδb hqd⟩)
    ((hprod X _).heightSwitch (isClosed_piercedCube (isOpen_openBox hη2 hk₀ hab)) (hprod Y _)
      (fun q hq e => productMark_eq_of_margin hη₀.le hη2 hX hY
        (margin_of_notMem_openBox hη₀.le (e ▸ ⟨by linarith, by linarith⟩) hq.2))
      fun q hq e => productMark_ne_crease_of_margin hη₀.le hη2 hX
        (margin_of_notMem_openBox hη₀.le (e ▸ ⟨by linarith, by linarith⟩) hq.2)).isBent
    (isSphereDiagram_of_eqOn glyph hglyph (hflat (by linarith) (by linarith) (by linarith)) hb)
    (fun p hp => ?_) (fun x => mem_cubeBoundary_iff_mem_cubeFrontier.1 (ψ.toHomeomorph x).2)
    fun x => ?_
  · exact ⟨fun ⟨r, hr, e⟩ => e ▸ (hmem r).2 hr, fun hq =>
      ⟨R.symm q, (hmem _).1 ((R.apply_symm_apply q).symm ▸ hq), R.apply_symm_apply q⟩⟩
  · have hp' := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
    rw [hmark p hp'.1, hμ₀, hb₀ hp']
    exact congrArg Mark.stratum (hb hp').symm
  · rw [hδ'2, hhole _ (ψ.toHomeomorph x).2.1]
    exact squeezeBox_deep hη₀.le hη2 hk₀ hk₁.le (by linarith) hab.le (by linarith)
      (ψ.toHomeomorph x).2.1 hδ hδa hδb

end DefectTQFT

end
