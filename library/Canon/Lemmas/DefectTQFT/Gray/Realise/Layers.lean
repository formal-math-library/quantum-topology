/-
Layers of cylinders along the ends of balls.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Stretch
import Canon.Lemmas.DefectTQFT.Gray.Engine.ShellCube
import Canon.Lemmas.DefectTQFT.Gray.Engine.KeepsMarks
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereNormal
import Canon.Lemmas.DefectTQFT.Gray.Realise.BallFrames
import Canon.Lemmas.DefectTQFT.Gray.Realise.Collar

/-!
# Layers along the ends of balls

A layer between two nested images of the cube shows a sphere when every cylinder on an object
with a chart on that sphere is pictured in it. Pushing the cube into itself along a collar frame
gives such layers inside the box of a ball, one inside the other; stretching the inner cube of a
hole, where the picture is a cell of a sphere, gives them around the hole. An object is joined to
a subdivision of it in each layer.

## Main definitions and results

* `DefectTQFT.IsCylinderLayer`.
* `DefectTQFT.exists_outerLayers`, `DefectTQFT.exists_holeLayers`.
* `DefectTQFT.IsCylinderLayer.exists_collar`, `DefectTQFT.IsCylinderLayer.exists_collar_out`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

/-- The interior of a box. -/
theorem mem_interior_box {a b q : Fin 3 → ℝ} :
    q ∈ interior (Icc a b) ↔ ∀ i, q i ∈ Ioo (a i) (b i) := by
  simp [← pi_univ_Icc, interior_pi_set finite_univ]

/-- The boundary of the cube is its frontier. -/
theorem cubeBoundary_eq_diff :
    cubeBoundary = Icc (0 : Fin 3 → ℝ) 1 \ interior (Icc 0 1) := by
  ext q
  simp only [Set.mem_sdiff, mem_interior_box, Pi.zero_apply, Pi.one_apply, mem_Ioo]
  refine ⟨fun ⟨hq, i, hi⟩ => ⟨⟨fun j => (hq j).1, fun j => (hq j).2⟩, fun h => ?_⟩,
    fun ⟨hq, hi⟩ => ⟨fun j => ⟨hq.1 j, hq.2 j⟩, by_contra fun hn => hi fun j => ?_⟩⟩
  · rcases hi with hi | hi <;> linarith [(h i).1, (h i).2]
  · simp only [not_exists, not_or] at hn
    exact ⟨(hq.1 j).lt_of_ne' (hn j).1, (hq.2 j).lt_of_ne (hn j).2⟩

variable {δ : ℝ}

/-- The push of the cube into itself, with the same formula on all of space. -/
theorem exists_cubePush (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) :
    ∃ S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsPiecewiseAffine S ∧ IsPiecewiseAffine S.symm ∧
      (∀ q i, S q i = shellCoord δ (q i)) ∧ (∀ q i, S.symm q i = stretchCoord δ (q i)) ∧
      S '' Icc 0 1 ⊆ interior (Icc 0 1) ∧
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} =
        Icc 0 1 \ S '' interior (Icc 0 1) := by
  obtain ⟨σ, hσ, hσq⟩ := exists_stretch h1
  have hS : ∀ q i, σ.symm q i = shellCoord δ (q i) := fun q i => by
    have : σ (fun j => shellCoord δ (q j)) = q :=
      funext fun j => by rw [hσq, stretchCoord_shellCoord h1]
    conv_lhs => rw [← this, σ.symm_apply_apply]
  obtain ⟨hcube, hfill⟩ := shellCoord_cube h0 h1 hS
  refine ⟨σ.symm, hσ.isPiecewiseAffine_symm, hσ.isPiecewiseAffine, hS, hσq, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_interior_box]
    intro i
    have h := (hcube q fun j => ⟨hq.1 j, hq.2 j⟩).2.1.trans (cubeDepth_le _ i)
    simp only [endDist, le_min_iff] at h
    exact ⟨h0.trans_le h.1, by simp; linarith [h.2]⟩
  · ext q
    constructor
    · refine fun ⟨hq, hd⟩ => ⟨⟨fun i => (hq i).1, fun i => (hq i).2⟩, ?_⟩
      rintro ⟨v, hv, rfl⟩
      have hv' := interior_subset hv
      have hb := (hcube v fun j => ⟨hv'.1 j, hv'.2 j⟩).2.2.2 hd
      rw [cubeBoundary_eq_diff] at hb
      exact hb.2 hv
    · rintro ⟨hq, hn⟩
      rcases hfill.symm.subset (fun i => ⟨hq.1 i, hq.2 i⟩ : q ∈ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1})
        with ⟨v, hv, rfl⟩ | h
      · have hb : v ∈ cubeBoundary := by
          rw [cubeBoundary_eq_diff]
          exact ⟨⟨fun i => (hv i).1, fun i => (hv i).2⟩, fun h => hn (mem_image_of_mem _ h)⟩
        refine ⟨(hcube v hv).1, (hcube v hv).2.2.1.trans (le_of_eq ?_)⟩
        rw [(mem_cubeBoundary_iff.1 ⟨⟨fun i => (hv i).1, fun i => (hv i).2⟩, hb.2⟩).2, add_zero]
      · exact h

variable {D : DefectData.{u} 3} {μ ν ν₀ : (Fin 3 → ℝ) → Mark D.Label}
  {A B C : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {N N' : DefectObj D}

/-- Between the images of the cube under `A` and, around them, under `B` every cylinder on an
object with a chart on the sphere `ν₀` is pictured, its levels on the two boundaries. -/
structure IsCylinderLayer (ν₀ μ : (Fin 3 → ℝ) → Mark D.Label)
    (A B : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) : Prop where
  nested : A '' Icc 0 1 ⊆ interior (B '' Icc 0 1)
  isPiecewiseAffine_inner : IsPiecewiseAffine A.symm
  isPiecewiseAffine_outer : IsPiecewiseAffine B.symm
  volume : IsVolume (B '' Icc 0 1 \ interior (A '' Icc 0 1)) (markLabel μ)
    (markVolume μ fun _ => [])
  isPictured : ∀ {N : DefectObj D}
    (φ : N.complex.PictureIso cubeBoundary ν₀ fun q => [cubeOutward q]),
    (Prebordism.cylinder N).IsPictured (B '' Icc 0 1 \ interior (A '' Icc 0 1)) μ
      (fun x => A (φ.toHomeomorph x).1) fun x => B (φ.toHomeomorph x).1

/-- A map that keeps the marks of a shell of a sphere carries it to a layer. -/
theorem isCylinderLayer_of_keepsMarks (hν₀ : IsTame cubeBoundary ν₀ (fun q => [cubeOutward q]) 1)
    (hsteady : IsSteady cubeBoundary ν₀) (h0 : 0 < δ) (h1 : δ ≤ 1 / 4)
    {S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hS : IsPiecewiseAffine S.symm)
    (hSq : ∀ q i, S q i = shellCoord δ (q i))
    (hnest : S '' Icc 0 1 ⊆ interior (Icc 0 1))
    (hshell : {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} =
      Icc 0 1 \ S '' interior (Icc 0 1))
    (hflat : ∀ p ∈ cubeBoundary, ∀ s ∈ Icc (0 : ℝ) 1, ν (shellMap δ (p, s)) = ν₀ p)
    (hν : IsVolume {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} (markLabel ν)
      (markVolume ν fun _ => []))
    (hA : ∀ q, A q = B (S q))
    (hB : KeepsMarks B {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} ν μ)
    (hvol : IsVolume (B '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ}) (markLabel μ)
      (markVolume μ fun _ => [])) : IsCylinderLayer ν₀ μ A B := by
  have eA : A '' Icc 0 1 = B '' (S '' Icc 0 1) := by simp [← image_comp, hA]
  have hY : B '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} =
      B '' Icc 0 1 \ interior (A '' Icc 0 1) := by
    rw [hshell, eA, ← B.image_interior, ← S.image_interior, image_sdiff B.injective]
  exact
    { nested := by rw [eA, ← B.image_interior]; exact image_mono hnest
      isPiecewiseAffine_inner := by
        have e : A = S.trans B := Homeomorph.ext hA
        subst e
        exact hS.comp hB.isPiecewiseAffine_symm
      isPiecewiseAffine_outer := hB.isPiecewiseAffine_symm
      volume := hY ▸ hvol
      isPictured := fun {N} φ => by
        refine ((Prebordism.isPictured_cylinder_shell φ hν₀ hsteady h0 h1 hflat hν).push hB hY
          (hY ▸ hvol)).congr_places (fun x => ?_) fun x => congrArg B (shellMap_one
            (φ.toHomeomorph x).2.1)
        rw [hA]
        refine congrArg B (funext fun i => ?_)
        rw [hSq, shellMap, shellPush_of_mem (left_mem_Icc.2 zero_le_one), sub_zero, mul_one] }

/-- The object is joined in a layer to a subdivision of it at the inner boundary. -/
theorem IsCylinderLayer.exists_collar (h : IsCylinderLayer ν₀ μ A B) {gE : ℕ → ℕ → ℝ}
    (e : N'.complex.Space ≃ N.complex.Space) (he : ∀ x, (e x).1 = evalAt N'.complex gE x)
    (ψ : N.complex.PictureIso cubeBoundary ν₀ fun q => [cubeOutward q])
    (φ : N'.complex.PictureIso cubeBoundary ν₀ fun q => [cubeOutward q])
    (heq : ∀ x, (ψ.toHomeomorph (e x)).1 = (φ.toHomeomorph x).1) :
    ∃ W : DefectBordism N' N,
      W.toPrebordism.IsPictured (B '' Icc 0 1 \ interior (A '' Icc 0 1)) μ
        (fun x => A (φ.toHomeomorph x).1) fun x => B (ψ.toHomeomorph x).1 :=
  DefectTQFT.exists_collar e he h.volume (h.isPictured ψ) (h.isPictured φ)
    fun x => (congrArg A (heq x)).symm

/-- The object is joined in a layer to a subdivision of it at the outer boundary. -/
theorem IsCylinderLayer.exists_collar_out (h : IsCylinderLayer ν₀ μ A B) {gE : ℕ → ℕ → ℝ}
    (e : N'.complex.Space ≃ N.complex.Space) (he : ∀ x, (e x).1 = evalAt N'.complex gE x)
    (ψ : N.complex.PictureIso cubeBoundary ν₀ fun q => [cubeOutward q])
    (φ : N'.complex.PictureIso cubeBoundary ν₀ fun q => [cubeOutward q])
    (heq : ∀ x, (ψ.toHomeomorph (e x)).1 = (φ.toHomeomorph x).1) :
    ∃ W : DefectBordism N N',
      W.toPrebordism.IsPictured (B '' Icc 0 1 \ interior (A '' Icc 0 1)) μ
        (fun x => A (ψ.toHomeomorph x).1) fun x => B (φ.toHomeomorph x).1 :=
  DefectTQFT.exists_collar_out e he h.volume (h.isPictured ψ) (h.isPictured φ)
    fun x => (congrArg B (heq x)).symm

/-- Along a collar frame the box contains three layers, one inside the other, around any compact
set in its interior. -/
theorem exists_outerLayers (hν₀ : IsTame cubeBoundary ν₀ (fun q => [cubeOutward q]) 1)
    (hsteady : IsSteady cubeBoundary ν₀) {size : Fin 3 → ℝ}
    {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hF : IsCollarFrame ν₀ size μ F δ ν)
    {X K : Set (Fin 3 → ℝ)} (hvol : IsVolume X (markLabel μ) (markVolume μ fun _ => []))
    (hK : IsCompact K) (hKint : K ⊆ interior (Icc 0 size)) (hX : Icc 0 size \ K ⊆ X) :
    ∃ Q : ℕ → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), Q 0 = F ∧
      (∀ n, IsCylinderLayer ν₀ μ (Q (n + 1)) (Q n)) ∧
      ∀ n, K ⊆ interior (Q n '' Icc 0 1) := by
  have hδ := hF.pos
  have hδ₁ := hF.le
  -- a margin that avoids the compact set
  obtain ⟨ε, hε, hKε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p, F p ∈ K → ∀ i, p i ∈ Ioo ε (1 - ε) := by
    have hsub : F.symm '' K ⊆ interior (Icc 0 1) := by
      rintro _ ⟨r, hr, rfl⟩
      have h := hKint hr
      rw [← hF.image_cube, ← F.image_interior] at h
      obtain ⟨p, hp, rfl⟩ := h
      rwa [F.symm_apply_apply]
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun p hp => absurd hp (notMem_empty _)⟩
    obtain ⟨p, hp, hmin⟩ := (hK.image F.symm.continuous).exists_isMinOn (hne.image _)
      isPiecewiseAffine_cubeDepth.continuous.continuousOn
    have hp' := hsub hp
    rw [mem_interior_box] at hp'
    have hpos : 0 < cubeDepth p := by
      have h : ∀ i, 0 < endDist (p i) := fun i => lt_min (hp' i).1
        (sub_pos.2 (hp' i).2)
      exact lt_min (lt_min (h 0) (h 1)) (h 2)
    refine ⟨cubeDepth p / 2, half_pos hpos, fun q hq i => ?_⟩
    have h : cubeDepth p ≤ cubeDepth q := hmin ⟨F q, hq, F.symm_apply_apply q⟩
    have h₁ := h.trans ((cubeDepth_le q i).trans (min_le_left _ _))
    have h₂ := h.trans ((cubeDepth_le q i).trans (min_le_right _ _))
    constructor <;> linarith
  set d := min δ (ε / 4)
  have hd0 : 0 < d := lt_min hδ (by linarith)
  have hdδ : d ≤ δ := min_le_left _ _
  have hd4 : d ≤ 1 / 4 := hdδ.trans (by linarith)
  obtain ⟨S, hS, hS', hSq, -, hnest, hshell⟩ := exists_cubePush hd0 hd4
  set M := {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * d}
  have hMF : M ⊆ {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ} :=
    fun q hq => ⟨hq.1, hq.2.trans (by linarith)⟩
  have hMX : F '' M ⊆ X := by
    rintro _ ⟨q, hq, rfl⟩
    refine hX ⟨hF.image_cube ▸ mem_image_of_mem F ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩,
      fun h => ?_⟩
    have hd : 2 * d < cubeDepth q := by
      have := min_le_right δ (ε / 4)
      refine (show 2 * d < ε by linarith).trans_le (le_cubeDepth fun i => le_min
        (hKε q h i).1.le ?_)
      linarith [(hKε q h i).2]
    exact absurd hq.2 (not_le.2 hd)
  have hSM : MapsTo S M M := fun q hq => by
    obtain ⟨i, b, hi⟩ := exists_cubeDepth_eq q
    have h := hi ▸ hq.2
    refine ⟨((shellCoord_cube hd0 hd4 hSq).1 q hq.1).1, (cubeDepth_le _ i).trans ?_⟩
    have hmono := (strictMono_shellCoord d).monotone
    rw [hSq]
    cases b
    · exact (min_le_left _ _).trans ((hmono (by simpa using h)).trans_eq
        (shellCoord_of_mem ⟨le_rfl, by linarith⟩))
    · have := (shellCoord_of_mem ⟨by linarith, le_rfl⟩).symm.trans_le
        (hmono (show 1 - 2 * d ≤ q i by simp at h; linarith))
      exact (min_le_right _ _).trans (by linarith)
  let Q : ℕ → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := fun n => Nat.rec F (fun _ G => S.trans G) n
  have hflat : IsFlat d ν := hF.flat.mono hd0.le hdδ (by linarith)
  have hinv : ∀ n, KeepsMarks (Q n) M ν μ ∧ Q n '' M ⊆ F '' M := by
    intro n
    induction n with
    | zero => exact ⟨hF.keeps.mono hMF, subset_rfl⟩
    | succ n ih =>
      have hk : KeepsMarks S M ν ν := keepsMarks_axisMap hS hS' hSq
        (fun _ => strictMono_shellCoord d) fun v hv => by
          rw [show S v = fun i => shellCoord d (v i) from funext (hSq v)]
          exact hflat.apply_shellCoord hd0.le le_rfl hd4 hv.1
      have hsub : Q (n + 1) '' M ⊆ F '' M := by
        rintro _ ⟨q, hq, rfl⟩
        exact ih.2 (mem_image_of_mem _ (hSM hq))
      exact ⟨hk.trans ih.1 hSM (hF.volume.mono hMF) (hvol.mono (hsub.trans hMX)), hsub⟩
  have hdeep : ∀ n p, (∀ i, p i ∈ Ioo (2 * d) (1 - 2 * d)) → Q n p = F p := by
    intro n p hp
    induction n with
    | zero => rfl
    | succ n ih =>
      show Q n (S p) = F p
      rw [show S p = p from funext fun i => by
        rw [hSq, shellCoord_of_mem ⟨(hp i).1.le, (hp i).2.le⟩]]
      exact ih
  refine ⟨Q, rfl, fun n => ?_, fun n r hr => ?_⟩
  · have hsh : {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} ⊆ M :=
      fun q hq => ⟨hq.1, hq.2.trans (by linarith)⟩
    exact isCylinderLayer_of_keepsMarks hν₀ hsteady hd0 hd4 hS' hSq hnest hshell
      (fun p hp s _ => (hflat.shellMap_eq hd0.le hd4 hp.1 s).trans (hF.eqOn hp))
      (hF.volume.mono (hsh.trans hMF)) (fun q => rfl) ((hinv n).1.mono hsh)
      (hvol.mono ((image_mono hsh).trans ((hinv n).2.trans hMX)))
  · obtain ⟨p, hp, rfl⟩ : ∃ p, (∀ i, p i ∈ Ioo (2 * d) (1 - 2 * d)) ∧ F p = r := by
      refine ⟨F.symm r, fun i => ?_, F.apply_symm_apply r⟩
      have h := hKε (F.symm r) (by rwa [F.apply_symm_apply]) i
      have := min_le_right δ (ε / 4)
      constructor <;> linarith [h.1, h.2]
    rw [← (Q n).image_interior]
    refine ⟨p, ?_, hdeep n p hp⟩
    rw [mem_interior_box]
    exact fun i => ⟨(mul_pos two_pos hd0).trans (hp i).1, (hp i).2.trans (by simpa using hd0)⟩

variable {A' : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A'.data.D3}, SurfaceWord A'.data c d → SurfaceWord A'.data c d → Type u}
  {glyph : Glyph A' G} {f g : SurfaceWord A'.data a b}

/-- Around a hole that shows a sphere in its unit cubes there are three layers, one inside the
other, within the unit cube of the hole. -/
theorem exists_holeLayers (hglyph : glyph.IsLineOrTurn) (U U' : StepSequence G f g)
    {o : Fin 3 → ℝ} {X : Set (Fin 3 → ℝ)}
    (hμo : ∀ p ∈ Icc (fun _ => -1 / 2) (fun _ => 3 / 2 : Fin 3 → ℝ), (∃ i, p i ≤ 0 ∨ 1 ≤ p i) →
      μ (holePlace o p) = sphereCell glyph U U' p)
    (hμ : IsBentPicture μ X)
    (hX : ∀ r, (∀ i, r i - o i ∈ Ioo (0 : ℝ) 1) → (∃ i, r i - o i ≤ 1 / 4 ∨ 3 / 4 ≤ r i - o i) →
      r ∈ X) :
    ∃ R : ℕ → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), (∀ q, R 0 q = holePlace o q) ∧
      (∀ n < 3, IsCylinderLayer (sphereMark glyph U U') μ (R n) (R (n + 1))) ∧
      R 3 '' Icc 0 1 ⊆ {r | ∀ i, r i - o i ∈ Ioo (0 : ℝ) 1} := by
  obtain ⟨δ₀, hδ₀, hδ₈, hmargin⟩ := exists_sphereMargin glyph U U'
  set c := min δ₀ (1 / 32)
  have hc0 : 0 < c := lt_min hδ₀ (by norm_num)
  have hc32 : c ≤ 1 / 32 := min_le_right _ _
  have hc4 : c ≤ 1 / 4 := by linarith
  obtain ⟨S, hS, hS', hSq, hσq, hnest, hshell⟩ := exists_cubePush hc0 hc4
  obtain ⟨H, hH, hH', hHq⟩ := exists_axisMap (g := fun i x => o i + 1 / 4 + x / 2)
    (fun i => (IsPiecewiseAffine.const (o i + 1 / 4)).add
      (IsPiecewiseAffine.id.mul_const (2⁻¹ : ℝ) |> fun h => by simpa [div_eq_mul_inv] using h))
    (fun i x y h => by simp only; linarith)
    fun i y => ⟨2 * (y - o i - 1 / 4), by ring⟩
  let R : ℕ → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := fun n => Nat.rec H (fun _ G => S.symm.trans G) n
  have hR : ∀ n, IsPiecewiseAffine (R n) ∧ IsPiecewiseAffine (R n).symm ∧
      ∀ q i, R n q i = o i + 1 / 4 + (stretchCoord c)^[n] (q i) / 2 := by
    intro n
    induction n with
    | zero => exact ⟨hH, hH', fun q i => hHq q i⟩
    | succ n ih =>
      refine ⟨ih.1.comp hS', hS.comp ih.2.1, fun q i => ?_⟩
      show R n (S.symm q) i = _
      rw [ih.2.2, hσq, Function.iterate_succ_apply]
  have hmono : ∀ n, StrictMono (stretchCoord c)^[n] := fun n =>
    (strictMono_stretchCoord c).iterate n
  -- three stretches stay inside the unit cube of the hole
  have hbound : ∀ n ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1,
      (stretchCoord c)^[n] x ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := by
    intro n hn x hx
    have h0 : -(14 * c) ≤ (stretchCoord c)^[n] 0 := by
      interval_cases n <;>
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, stretchCoord] <;>
        grind
    have h1 : (stretchCoord c)^[n] 1 ≤ 1 + 14 * c := by
      interval_cases n <;>
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, stretchCoord] <;>
        grind
    have := (hmono n).monotone hx.1
    have := (hmono n).monotone hx.2
    constructor <;> linarith
  have hout : ∀ n (x : ℝ), (x ≤ c → (stretchCoord c)^[n + 1] x ≤ 0) ∧
      (1 - c ≤ x → 1 ≤ (stretchCoord c)^[n + 1] x) := by
    intro n x
    induction n with
    | zero => exact ⟨stretchCoord_of_le, le_stretchCoord hc4⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply' _ (n + 1)]
      exact ⟨fun h => stretchCoord_nonpos hc0.le (ih.1 h),
        fun h => le_stretchCoord hc4 (le_trans (by linarith) (ih.2 h))⟩
  have hclamp : ∀ n (x : ℝ),
      max (2 * c) (min (1 - 2 * c) (max 0 (min 1 ((stretchCoord c)^[n] x)))) =
        max (2 * c) (min (1 - 2 * c) (max 0 (min 1 x))) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', max_min_stretchCoord hc4 le_rfl (by linarith), ih]
  refine ⟨R, fun q => funext fun i => hHq q i, fun n hn => ?_, ?_⟩
  · set T := R (n + 1)
    obtain ⟨hT, hT', hTq⟩ := hR (n + 1)
    set sh := {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ c}
    have hq : ∀ q ∈ sh, ∃ i, (stretchCoord c)^[n + 1] (q i) ≤ 0 ∨
        1 ≤ (stretchCoord c)^[n + 1] (q i) := fun q hq => by
      have hn' : ¬∀ i, c < endDist (q i) := fun h =>
        absurd hq.2 (not_le.2 (lt_min (lt_min (h 0) (h 1)) (h 2)))
      obtain ⟨i, hi⟩ := not_forall.1 hn'
      refine ⟨i, (min_le_iff.1 (not_lt.1 hi)).imp (hout n _).1 fun h => (hout n _).2 ?_⟩
      linarith
    have hsub : MapsTo T sh X := fun q hqs => by
      refine hX _ (fun i => ?_) ((hq q hqs).imp fun i hi => ?_)
      · rw [hTq]
        have := hbound (n + 1) hn (q i) (hqs.1 i)
        constructor <;> linarith [this.1, this.2]
      · rw [hTq]
        exact hi.imp (fun h => by linarith) fun h => by linarith
    have hgm : ∀ i, StrictMono fun x => o i + 1 / 4 + (stretchCoord c)^[n + 1] x / 2 :=
      fun i x y h => by linarith [hmono (n + 1) h]
    have htame := (hμ.comp_triangular (IsTriangular.of_axisBox
      ⟨hT, hT', fun i x => o i + 1 / 4 + (stretchCoord c)^[n + 1] x / 2,
        hgm, hTq⟩) (mapsTo_preimage _ _)
      subset_rfl).isTame
    refine isCylinderLayer_of_keepsMarks (ν := fun q => μ (T q))
      (isTame_sphereMark glyph hglyph U U') (isRegularPicture_sphereMark glyph hglyph U U').steady
      hc0 hc4 hS' hSq hnest hshell (fun p hp s hs => ?_) (htame.isVolume.mono hsub)
      (fun q => by
        show R n q = R n (S.symm (S q))
        rw [S.symm_apply_apply])
      (keepsMarks_axisMap hT hT' (g := fun i x => o i + 1 / 4 + (stretchCoord c)^[n + 1] x / 2)
        hTq hgm fun _ _ => rfl)
      (hμ.isTame.isVolume.mono hsub.image_subset)
    -- the picture at a stretched point of the shell
    set e := shellPush c s
    have he := shellPush_mem hc0.le s
    set y : Fin 3 → ℝ := fun i => (stretchCoord c)^[n + 1] (shellCoord e (p i))
    have hTy : T (shellMap c (p, s)) = holePlace o y := funext fun i => hTq _ i
    have hin : ∀ i, shellCoord e (p i) ∈ Icc (0 : ℝ) 1 := fun i => by
      have h := shellCoord_mem he.1 (he.2.trans hc4) (hp.1 i)
      exact ⟨he.1.trans h.1, h.2.trans (by linarith [he.1])⟩
    obtain ⟨i, hi⟩ := hp.2
    have hy : (p i = 0 → y i ≤ 0) ∧ (p i = 1 → 1 ≤ y i) := by
      refine ⟨fun h => (hout n _).1 ?_, fun h => (hout n _).2 ?_⟩
      · rw [h, shellCoord_zero he.1]; exact he.2
      · rw [h, shellCoord_one he.1 (he.2.trans hc4)]; linarith [he.2]
    show μ (T (shellMap c (p, s))) = _
    rw [hTy, hμo y ⟨fun j => (hbound (n + 1) hn _ (hin j)).1.le,
      fun j => (hbound (n + 1) hn _ (hin j)).2.le⟩ ⟨i, hi.imp hy.1 hy.2⟩, sphereCell]
    have hflat : flatPoint c (cubeClamp y) = flatPoint c p := funext fun j => by
      simp only [flatPoint, cubeClamp, y, hclamp]
      rw [min_eq_right (hin j).2, max_eq_right (hin j).1, flatPoint_shellCoord he.2 hc4]
    have hp' : p ∈ Icc (0 : Fin 3 → ℝ) 1 := ⟨fun j => (hp.1 j).1, fun j => (hp.1 j).2⟩
    rcases hi with hi | hi
    · exact hmargin c (min_le_left _ _) (i, false) _ ⟨cubeClamp_mem _,
        cubeClamp_apply_of_le_zero (hy.1 hi)⟩ _ ⟨hp', hi⟩ hflat
    · exact hmargin c (min_le_left _ _) (i, true) _ ⟨cubeClamp_mem _,
        cubeClamp_apply_of_one_le (hy.2 hi)⟩ _ ⟨hp', hi⟩ hflat
  · rintro _ ⟨q, hq, rfl⟩ i
    rw [(hR 3).2.2]
    have := hbound 3 le_rfl (q i) ⟨hq.1 i, hq.2 i⟩
    constructor <;> linarith [this.1, this.2]

end DefectTQFT

end
