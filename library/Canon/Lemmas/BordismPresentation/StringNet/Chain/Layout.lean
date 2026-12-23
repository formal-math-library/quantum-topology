import Canon.Lemmas.BordismPresentation.StringNet.Chain.ConeMap
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Numbering

/-!
# Layouts of decompositions on polygons

A layout gives for every face of a combinatorial map a chart of the plane and a polygon there,
each side of the face in the same number of straight parts. It determines a cell decomposition
for every choice of first sides, and every decomposition has a layout on its squares.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

section Composition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A piecewise-linear map after a map into its domain that is a selection of affine maps. -/
theorem isPLMap_comp_selection {P : Set V} {Q : Set ℂ} {g : ℂ → S}
    (hg : PL.IsPLMap 𝓘(ℝ, ℂ) (Q.domRestrict g)) {f : V → ℂ} (hf : ContinuousOn f P)
    (hmaps : MapsTo f P Q) (A : Finset (V →ᵃ[ℝ] ℂ)) (hsel : ∀ v ∈ P, ∃ a ∈ A, f v = a v) :
    PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict fun v => g (f v)) := by
  have hc : Continuous fun p : P => (⟨f p, hmaps p.2⟩ : Q) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
  refine ⟨hg.1.comp hc, fun e he p hp => ?_⟩
  exact PL.IsAffineSelectionAt.comp (κ := (Subtype.val : Q → ℂ))
    (f' := fun p : P => (⟨f p, hmaps p.2⟩ : Q))
    (g := fun y : Q => (𝓘(ℝ, ℂ)) (e (g y))) (hg.2 e he ⟨f p, hmaps p.2⟩ hp)
    ⟨univ, univ_mem, A, fun y _ => hsel y y.2⟩ hc.continuousAt

/-- A piecewise-linear map stays one on a smaller domain. -/
theorem isPLMap_mono {P Q : Set ℂ} {g : ℂ → S} (hg : PL.IsPLMap 𝓘(ℝ, ℂ) (Q.domRestrict g))
    (h : P ⊆ Q) : PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict g) :=
  isPLMap_comp_selection (f := id) hg continuousOn_id h {AffineMap.id ℝ ℂ}
    fun _ _ => ⟨_, Finset.mem_singleton_self _, rfl⟩

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Positive maps compose. -/
theorem isPositiveAt_comp {g : ℂ → S} {f : ℂ → ℂ} {z : ℂ} (hg : σ.IsPositiveAt g (f z))
    (hf : ContinuousAt f z) (hfs : PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) f z) :
    σ.IsPositiveAt (fun w => g (f w)) z := by
  classical
  intro e he hz
  obtain ⟨u, hu, A, hA, hAu⟩ := hg e he hz
  obtain ⟨v, hv, B, hB, hBv⟩ := hfs
  refine ⟨v ∩ f ⁻¹' u, inter_mem hv (hf hu), Finset.image₂ (fun a b => a.comp b) A B, ?_, ?_⟩
  · simp only [Finset.mem_image₂]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have h1 := hA a ha
    have h2 := hB b hb
    simp only [Units.val_one, Int.cast_one, one_mul] at h1 h2 ⊢
    have e : (a.comp b).linear = a.linear ∘ₗ b.linear := rfl
    rw [e, LinearMap.det_comp]
    exact mul_pos h1 h2
  · intro y hy
    obtain ⟨b, hb, e1⟩ := hBv y hy.1
    obtain ⟨a, ha, e2⟩ := hAu (f y) hy.2
    refine ⟨a.comp b, Finset.mem_image₂_of_mem ha hb, ?_⟩
    simp only [id_eq, Function.comp_apply, AffineMap.coe_comp] at e1 e2 ⊢
    rw [e2, e1]

end Composition

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {q : ℕ}

/-- A side in its `q` straight parts, with the time from `0` to `1`. -/
noncomputable def sideCurve (M : CombinatorialMapB D V E F) (pos : D × Fin q → ℂ) (d : D)
    (t : ℝ) : ℂ :=
  if h : 0 < q then
    sidePoint (nextPart (nextDart M)) pos
      (d, ⟨min ⌊t * q⌋₊ (q - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h one_pos)⟩)
      (t * q - (min ⌊t * q⌋₊ (q - 1) : ℕ))
  else 0

/-- A part of a side is straight. -/
theorem sideCurve_part (pos : D × Fin q → ℂ) (d : D) (r : Fin q) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sideCurve M pos d (((r.1 : ℝ) + u) / q) =
      sidePoint (nextPart (nextDart M)) pos (d, r) u := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  rw [sideCurve, dif_pos r.pos]
  simp only [div_mul_cancel₀ _ hq]
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · have hf : ⌊((r.1 : ℝ) + 1)⌋₊ = r.1 + 1 := by exact_mod_cast Nat.floor_natCast (r.1 + 1)
    by_cases hr : r.1 + 1 < q
    · have : min ⌊((r.1 : ℝ) + 1)⌋₊ (q - 1) = r.1 + 1 := by rw [hf]; omega
      simp only [this]
      push_cast
      rw [sub_self, sidePoint_zero, sidePoint_one, nextPart, dif_pos hr]
    · have : min ⌊((r.1 : ℝ) + 1)⌋₊ (q - 1) = r.1 := by rw [hf]; have := r.2; omega
      simp only [this, add_sub_cancel_left]
  · have hf : ⌊((r.1 : ℝ) + u)⌋₊ = r.1 := by
      rw [Nat.floor_eq_iff (by linarith [hu.1, (Nat.cast_nonneg r.1 : (0 : ℝ) ≤ r.1)])]
      constructor <;> linarith [hu.1]
    have : min ⌊((r.1 : ℝ) + u)⌋₊ (q - 1) = r.1 := by rw [hf]; have := r.2; omega
    simp only [this, add_sub_cancel_left]

/-- The closed polygon of the face `f`. -/
abbrev facePolygon (M : CombinatorialMapB D V E F) (pos : D × Fin q → ℂ) (f : F) : Set ℂ :=
  polygon (faceParts M q f) (nextPart (nextDart M)) pos

/-- The open polygon of the face `f`. -/
abbrev openFacePolygon (M : CombinatorialMapB D V E F) (pos : D × Fin q → ℂ) (f : F) : Set ℂ :=
  openPolygon (faceParts M q f) (nextPart (nextDart M)) pos

/-- A layout of the map `M` on the surface: for every face a chart and a polygon in it, each side
in `q` straight parts, such that the open polygons, the insides of the sides and the vertices
make a decomposition of the surface. -/
structure Layout (σ : SurfaceOrientation S) (M : CombinatorialMapB D V E F) (q : ℕ) where
  chart : F → ℂ → S
  pos : D × Fin q → ℂ
  parts_pos : 0 < q
  isPolygon : ∀ f, IsPolygon (faceParts M q f) (nextPart (nextDart M)) pos
  isPLMap : ∀ f, PL.IsPLMap 𝓘(ℝ, ℂ) ((facePolygon M pos f).domRestrict (chart f))
  positive : ∀ f, ∀ z ∈ openFacePolygon M pos f, σ.IsPositiveAt (chart f) z
  seam : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, chart (M.face (M.flip d)) (sideCurve M pos (M.flip d) t) =
    chart (M.face d) (sideCurve M pos d (1 - t))
  vert_eq : ∀ d d', chart (M.face d) (sideCurve M pos d 0) =
    chart (M.face d') (sideCurve M pos d' 0) → M.vert d = M.vert d'
  eq_of_open : ∀ f f', ∀ z ∈ openFacePolygon M pos f, ∀ z' ∈ facePolygon M pos f',
    chart f z = chart f' z' → f' = f ∧ z' = z
  eq_of_side : ∀ d f', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z' ∈ facePolygon M pos f',
    chart (M.face d) (sideCurve M pos d t) = chart f' z' →
      f' = M.face d ∧ z' = sideCurve M pos d t ∨
        f' = M.face (M.flip d) ∧ z' = sideCurve M pos (M.flip d) (1 - t)
  cover : ∀ x, ∃ f, ∃ z ∈ facePolygon M pos f, chart f z = x

namespace Layout

variable (L : Layout σ M q)

/-- The path along a dart. -/
noncomputable def path (d : D) (t : ℝ) : S :=
  L.chart (M.face d) (sideCurve M L.pos d t)

theorem path_flip (d : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    L.path (M.flip d) t = L.path d (1 - t) :=
  L.seam d t ht

include L in
theorem sideCurve_part (d : D) (r : Fin q) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sideCurve M L.pos d (((r.1 : ℝ) + u) / q) =
      sidePoint (nextPart (nextDart M)) L.pos (d, r) u :=
  StringNets.sideCurve_part L.pos d r hu

theorem sideCurve_zero (d : D) : sideCurve M L.pos d 0 = L.pos (d, ⟨0, L.parts_pos⟩) := by
  have := L.sideCurve_part d ⟨0, L.parts_pos⟩ (u := 0) ⟨le_rfl, zero_le_one⟩
  simpa using this

theorem sideCurve_one (d : D) :
    sideCurve M L.pos d 1 = sideCurve M L.pos (nextDart M d) 0 := by
  have hq := L.parts_pos
  have h := L.sideCurve_part d ⟨q - 1, by omega⟩ (u := 1) ⟨zero_le_one, le_rfl⟩
  have e : (((⟨q - 1, by omega⟩ : Fin q).1 : ℝ) + 1) / q = 1 := by
    have : ((q - 1 : ℕ) : ℝ) + 1 = q := by exact_mod_cast (show q - 1 + 1 = q by omega)
    rw [this, div_self]
    exact_mod_cast hq.ne'
  rw [e, sidePoint_one, nextPart, dif_neg (by simp; omega)] at h
  rw [h, L.sideCurve_zero]

theorem sideCurve_mem (d : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sideCurve M L.pos d t ∈ facePolygon M L.pos (M.face d) := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [L.sideCurve_one, L.sideCurve_zero]
    exact (L.isPolygon _).pos_mem (mem_faceParts.2 (face_nextDart M d))
  obtain ⟨r, u, hu, rfl⟩ := exists_part_time L.parts_pos ⟨ht.1, ht1⟩
  rw [L.sideCurve_part d r (Ico_subset_Icc_self hu)]
  exact (L.isPolygon _).sidePoint_mem (i := (d, r)) (mem_faceParts.2 rfl) (Ico_subset_Icc_self hu)

theorem sideCurve_notMem (d : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sideCurve M L.pos d t ∉ openFacePolygon M L.pos (M.face d) := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [L.sideCurve_one, L.sideCurve_zero,
      ← sidePoint_zero (next := nextPart (nextDart M)) (pos := L.pos)
        (i := (nextDart M d, ⟨0, L.parts_pos⟩))]
    exact IsPolygon.sidePoint_notMem
      ((mem_faceParts (M := M) (q := q) (a := (nextDart M d, ⟨0, L.parts_pos⟩))).2
        (face_nextDart M d)) 0
  obtain ⟨r, u, hu, rfl⟩ := exists_part_time L.parts_pos ⟨ht.1, ht1⟩
  rw [L.sideCurve_part d r (Ico_subset_Icc_self hu)]
  exact IsPolygon.sidePoint_notMem ((mem_faceParts (M := M) (a := (d, r))).2 rfl) u

/-- The sides of a face without their ends do not meet. -/
theorem sideCurve_inj {d d' : D} (hf : M.face d = M.face d') {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) (e : sideCurve M L.pos d t = sideCurve M L.pos d' t') :
    d = d' ∧ t = t' := by
  obtain ⟨r, u, hu, rfl⟩ := exists_part_time L.parts_pos ht
  obtain ⟨r', u', hu', rfl⟩ := exists_part_time L.parts_pos ht'
  rw [L.sideCurve_part d r (Ico_subset_Icc_self hu),
    L.sideCurve_part d' r' (Ico_subset_Icc_self hu')] at e
  obtain ⟨e1, rfl⟩ := (L.isPolygon (M.face d)).sidePoint_inj (mem_faceParts.2 rfl)
    (mem_faceParts.2 hf.symm) hu hu' e
  simp only [Prod.mk.injEq] at e1
  exact ⟨e1.1, by rw [e1.2]⟩

/-- A boundary point of a polygon is on one side. -/
theorem exists_sideCurve {f : F} {z : ℂ} (hz : z ∈ facePolygon M L.pos f)
    (hzo : z ∉ openFacePolygon M L.pos f) :
    ∃ d, M.face d = f ∧ ∃ t ∈ Ico (0 : ℝ) 1, z = sideCurve M L.pos d t := by
  simp only [openFacePolygon, openPolygon, mem_ofPred_eq, not_forall, not_lt] at hzo
  obtain ⟨i, hi, h0⟩ := hzo
  obtain ⟨⟨d, r⟩, hd, u, hu, rfl⟩ :=
    (L.isPolygon f).exists_sidePoint hz hi (le_antisymm h0 (hz i hi))
  refine ⟨d, mem_faceParts.1 hd, _, ⟨(side_time_mem r (Ico_subset_Icc_self hu)).1, ?_⟩,
    (L.sideCurve_part d r (Ico_subset_Icc_self hu)).symm⟩
  rw [div_lt_one (by exact_mod_cast L.parts_pos)]
  have : (r.1 : ℝ) + 1 ≤ q := by exact_mod_cast r.2
  linarith [hu.2]

theorem injOn (f : F) : InjOn (L.chart f) (openFacePolygon M L.pos f) :=
  fun z hz _ hz' e => ((L.eq_of_open f f z hz _ (openPolygon_subset hz') e).2).symm

/-- The start of a dart depends only on its vertex. -/
theorem path_zero_eq {d d' : D} (h : M.vert d = M.vert d') : L.path d 0 = L.path d' 0 := by
  have hstep : ∀ x, L.path (nextDart M x) 0 = L.path (M.flip x) 0 := fun x => by
    rw [L.path_flip x ⟨le_rfl, zero_le_one⟩, sub_zero]
    simp only [path, face_nextDart, ← L.sideCurve_one]
  have hrot : ∀ y, L.path (M.rot y) 0 = L.path y 0 := fun y => by
    have h1 := hstep (M.flip (M.rot y))
    have e : nextDart M (M.flip (M.rot y)) = y := by
      rw [nextDart, Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_eq_iff_eq]
    rw [e, M.flip_flip] at h1
    exact h1.symm
  obtain ⟨n, rfl⟩ := ((M.vert_eq_iff d d').1 h).exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hrot]
    exact ih (by
      rw [M.vert_eq_iff]
      exact ⟨n, by rw [zpow_natCast]⟩)

/-- A path is piecewise linear. -/
theorem isPLPath_path (d : D) : IsPLPath (L.path d) := by
  classical
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast L.parts_pos.ne'
  let a : Fin q → ℝ →ᵃ[ℝ] ℂ := fun r =>
    (AffineMap.lineMap (L.pos (d, r)) (L.pos (nextPart (nextDart M) (d, r)))).comp
      ((q : ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (r.1 : ℝ))
  have ha : ∀ (r : Fin q) (x : ℝ), x ∈ Icc ((r.1 : ℝ) / q) (((r.1 : ℝ) + 1) / q) →
      sideCurve M L.pos d x = a r x := by
    intro r x hx
    have hq0 : (0 : ℝ) < q := by exact_mod_cast L.parts_pos
    have h1 := (div_le_iff₀ hq0).1 hx.1
    have h2 := (le_div_iff₀ hq0).1 hx.2
    have := L.sideCurve_part d r (u := x * q - r.1) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel, mul_div_cancel_right₀ _ hq] at this
    rw [this]
    simp [a, sidePoint, mul_comm]
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, ∃ r : Fin q,
      x ∈ Icc ((r.1 : ℝ) / q) (((r.1 : ℝ) + 1) / q) := by
    intro x hx
    have hq1 := L.parts_pos
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · refine ⟨⟨q - 1, by omega⟩, ?_⟩
      have h1 : ((q - 1 : ℕ) : ℝ) + 1 = q := by exact_mod_cast (show q - 1 + 1 = q by omega)
      simp only [mem_Icc, h1, div_self hq, le_refl, and_true]
      exact (div_le_one (by exact_mod_cast hq1)).2 (by exact_mod_cast Nat.sub_le q 1)
    · obtain ⟨r, u, hu, rfl⟩ := exists_part_time hq1 ⟨hx.1, hx1⟩
      exact ⟨r, by gcongr; linarith [hu.1], by gcongr; linarith [hu.2]⟩
  have hcont : ContinuousOn (sideCurve M L.pos d) (Icc 0 1) := by
    refine ((locallyFinite_of_finite fun r : Fin q =>
        Icc ((r.1 : ℝ) / q) (((r.1 : ℝ) + 1) / q)).continuousOn_iUnion
      (fun r => isClosed_Icc) fun r => ?_).mono fun x hx => mem_iUnion.2 (hmem x hx)
    exact (a r).continuous_of_finiteDimensional.continuousOn.congr (ha r)
  refine isPLMap_comp_selection (L.isPLMap _) hcont (fun x hx => L.sideCurve_mem d hx)
    (Finset.univ.image a) fun x hx => ?_
  obtain ⟨r, hr⟩ := hmem x hx
  exact ⟨a r, Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩, ha r x hr⟩

/-- Every choice of first sides makes the layout a cell decomposition. -/
theorem exists_decomposition (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ Δ : CellDecomposition σ M base, ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, Δ.arc d t = L.path d t := by
  classical
  -- the square of a face, its sides in `4 q` parts, and its cone map to the polygon
  let n : F → ℕ := fun f => (_root_.StringNet.walk M (base.1 f)).length
  let k₀ : D → ℕ := fun d => (_root_.StringNet.walk M (base.1 (M.face d))).idxOf d
  have hn : ∀ f, 0 < n f := fun f => length_walk_pos (base := base) f
  have hk₀ : ∀ f, IsNumbering {d | M.face d = f} (nextDart M) k₀ (n f) :=
    isNumbering_walk M base
  let k : F → (D × Fin q) × Fin 4 → ℕ := fun f a => 4 * (q * k₀ a.1.1 + a.1.2.1) + a.2.1
  have hk : ∀ f, IsNumbering (faceParts M q f ×ˢ (univ : Set (Fin 4)))
      (nextPart (nextPart (nextDart M))) (k f) (4 * (q * n f)) := fun f =>
    ((hk₀ f).subdivide L.parts_pos).subdivide (by norm_num)
  have hM : ∀ f, 0 < q * n f := fun f => Nat.mul_pos L.parts_pos (hn f)
  have hsq : ∀ f, IsPolygon (faceParts M q f ×ˢ (univ : Set (Fin 4)))
      (nextPart (nextPart (nextDart M))) (rimMark (k f) (4 * (q * n f))) := fun f =>
    (hk f).isPolygon ((L.isPolygon f).finite.prod finite_univ) (hM f)
  have hP : ∀ f, IsPolygon (faceParts M q f ×ˢ (univ : Set (Fin 4)))
      (nextPart (nextPart (nextDart M))) (partPoint (nextPart (nextDart M)) L.pos) := fun f =>
    (L.isPolygon f).subdivide (by norm_num)
  choose c hc using fun f => (hsq f).openPolygon_nonempty
  choose c' hc' using fun f => (hP f).openPolygon_nonempty
  let K : F → ℂ → ℂ := fun f => coneMap (faceParts M q f ×ˢ (univ : Set (Fin 4)))
    (nextPart (nextPart (nextDart M))) (rimMark (k f) (4 * (q * n f))) (c f)
    (partPoint (nextPart (nextDart M)) L.pos) (c' f)
  have h4 : 0 < 4 := by norm_num
  have hKmem : ∀ f z, (K f z ∈ facePolygon M L.pos f ↔ z ∈ unitSquare) ∧
      (K f z ∈ openFacePolygon M L.pos f ↔ z ∈ openUnitSquare) := fun f z => by
    have h := (hsq f).coneMap_mem_iff (hc f) (hc' f) (hP f) z
    rwa [IsPolygon.polygon_subdivide h4, IsPolygon.openPolygon_subdivide h4,
      ((hk f).polygon_eq (hM f)).1, ((hk f).polygon_eq (hM f)).2] at h
  have hKinj : ∀ f, Function.Injective (K f) := fun f =>
    Function.LeftInverse.injective fun z => (hsq f).coneMap_coneMap (hc f) (hc' f) (hP f) z
  -- the rim goes along the sides
  have hrim : ∀ f, ∀ j : Fin (n f), ∀ u ∈ Icc (0 : ℝ) 1,
      K f (rim ((j.1 + u) / n f)) =
        sideCurve M L.pos ((_root_.StringNet.walk M (base.1 f)).get j) u := by
    intro f j u hu
    set x := (_root_.StringNet.walk M (base.1 f)).get j with hx
    have hxf : M.face x = f := face_side (base := base) f j
    have hj : k₀ x = j.1 := by
      simp only [k₀, hxf]
      exact (_root_.StringNet.nodup_walk M _).idxOf_getElem j.1 j.2
    obtain ⟨r, v, hv, rfl⟩ : ∃ (r : Fin q), ∃ v ∈ Icc (0 : ℝ) 1, u = ((r.1 : ℝ) + v) / q := by
      rcases eq_or_lt_of_le hu.2 with rfl | h1
      · refine ⟨⟨q - 1, Nat.sub_lt L.parts_pos one_pos⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        have h2 : ((q - 1 : ℕ) : ℝ) + 1 = q := by
          exact_mod_cast Nat.sub_add_cancel L.parts_pos
        rw [h2, div_self]; exact_mod_cast L.parts_pos.ne'
      · obtain ⟨r, v, hv, e⟩ := exists_part_time L.parts_pos ⟨hu.1, h1⟩
        exact ⟨r, v, Ico_subset_Icc_self hv, e⟩
    obtain ⟨w, y, hy, rfl⟩ : ∃ (w : Fin 4), ∃ y ∈ Icc (0 : ℝ) 1,
        v = ((w.1 : ℝ) + y) / (4 : ℕ) := by
      rcases eq_or_lt_of_le hv.2 with rfl | h1
      · exact ⟨⟨3, by norm_num⟩, 1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
      · obtain ⟨r, v, hv, e⟩ := exists_part_time h4 ⟨hv.1, h1⟩
        exact ⟨r, v, Ico_subset_Icc_self hv, e⟩
    have hmem : ((x, r), w) ∈ faceParts M q f ×ˢ (univ : Set (Fin 4)) :=
      ⟨mem_faceParts.2 hxf, trivial⟩
    have e : ((j.1 : ℝ) + ((r.1 : ℝ) + ((w.1 : ℝ) + y) / (4 : ℕ)) / q) / n f =
        ((k f ((x, r), w) : ℝ) + y) / (4 * (q * n f) : ℕ) := by
      have : (q : ℝ) ≠ 0 := by exact_mod_cast L.parts_pos.ne'
      have : (n f : ℝ) ≠ 0 := by exact_mod_cast (hn f).ne'
      simp only [k, hj]
      push_cast
      field_simp
      ring
    rw [e, ← (hk f).sidePoint_rimMark hmem hy, L.sideCurve_part x r hv]
    simp only [K]
    rw [(hsq f).coneMap_sidePoint (hc f) hmem hy, sidePoint_nextPart]
  have hFfin : Finite F := Finite.of_surjective _ M.face_surjective
  let point : V → S := fun v => L.path (Function.surjInv M.vert_surjective v) 0
  have hpoint : ∀ d, point (M.vert d) = L.path d 0 := fun d =>
    L.path_zero_eq (Function.surjInv_eq M.vert_surjective _)
  have hskel : ∀ f z, z ∈ openUnitSquare → ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
      L.chart f (K f z) ≠ L.path d t := fun f z hz d t ht e => by
    obtain ⟨rfl, e2⟩ := L.eq_of_open f _ _ ((hKmem f z).2.2 hz) _ (L.sideCurve_mem d ht) e
    exact L.sideCurve_notMem d ht (e2 ▸ (hKmem (M.face d) z).2.2 hz)
  have hside : ∀ d d', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1, L.path d t = L.path d' u →
      (d' = d ∧ u = t) ∨ (d' = M.flip d ∧ u = 1 - t) := fun d d' t ht u hu e => by
    rcases L.eq_of_side d _ t ht _ (L.sideCurve_mem d' (Ico_subset_Icc_self hu)) e with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl (L.sideCurve_inj h1 hu (Ioo_subset_Ico_self ht) h2)
    · exact .inr (L.sideCurve_inj h1 hu ⟨by linarith [ht.2], by linarith [ht.1]⟩ h2)
  refine ⟨{
    point := point
    arc := L.path
    cell := fun f z => L.chart f (K f z)
    point_injective := fun v v' e => by
      rw [← Function.surjInv_eq M.vert_surjective v, ← Function.surjInv_eq M.vert_surjective v']
      exact L.vert_eq _ _ e
    isPLPath := L.isPLPath_path
    arc_flip := fun d t ht => L.path_flip d ht
    arc_zero := fun d => (hpoint d).symm
    arc_injOn := fun d t ht u hu e => by
      rcases hside d d t ht u (Ioo_subset_Ico_self hu) e with ⟨-, h⟩ | ⟨h, -⟩
      · exact h.symm
      · exact absurd h.symm (M.flip_ne d)
    arc_notMem := fun d t ht ⟨v, hv⟩ => by
      rcases hside d _ t ht 0 ⟨le_rfl, one_pos⟩ hv.symm with ⟨-, h⟩ | ⟨-, h⟩ <;>
        linarith [ht.1, ht.2]
    arc_disjoint := fun d d' hne t ht u hu e => by
      rcases hside d d' t ht u (Ioo_subset_Ico_self hu) e with ⟨h, -⟩ | ⟨h, -⟩
      · exact hne (by rw [h])
      · exact hne ((M.edge_eq_iff d d').2 (.inr h))
    isPLMap_cell := fun f => isPLMap_comp_selection (L.isPLMap f)
      ((hsq f).continuous_coneMap (hc f)).continuousOn (fun z hz => (hKmem f z).1.2 hz)
      ((hsq f).finite.toFinset.image _) fun z _ => by
        obtain ⟨i, hi, e⟩ := (hsq f).exists_coneMap_eq (hc f) z
        exact ⟨_, Finset.mem_image.2 ⟨i, (hsq f).finite.mem_toFinset.2 hi, rfl⟩, e⟩
    cell_injOn := fun f z hz z' hz' e =>
      hKinj f (L.injOn f ((hKmem f z).2.2 hz) ((hKmem f z').2.2 hz') e)
    cell_positive := fun f z hz => isPositiveAt_comp (L.positive f _ ((hKmem f z).2.2 hz))
      ((hsq f).continuous_coneMap (hc f)).continuousAt
      ((hsq f).isSignedAffineSelectionAt_coneMap (hc f) (hc' f) z)
    cell_rim := fun f j u hu => by
      show L.chart f (K f _) = _
      rw [hrim f j u hu, path, face_side (base := base) f j]
    cell_notMem := fun f z hz h => by
      rcases h with ⟨v, hv⟩ | h
      · exact hskel f z hz _ 0 ⟨le_rfl, zero_le_one⟩ hv.symm
      · obtain ⟨d, t, ht, hv⟩ := mem_iUnion.1 h
        exact hskel f z hz d t ht hv.symm
    cell_disjoint := fun f f' hne z hz z' hz' e => hne
      (L.eq_of_open f f' _ ((hKmem f z).2.2 hz) _
        (openPolygon_subset ((hKmem f' z').2.2 hz')) e).1.symm
    cover := fun x => by
      obtain ⟨f, w, hw, rfl⟩ := L.cover x
      by_cases hwo : w ∈ openFacePolygon M L.pos f
      · refine .inr (mem_iUnion.2 ⟨f, ?_⟩)
        have hKK : K f (coneMap (faceParts M q f ×ˢ (univ : Set (Fin 4)))
            (nextPart (nextPart (nextDart M))) (partPoint (nextPart (nextDart M)) L.pos) (c' f)
            (rimMark (k f) (4 * (q * n f))) (c f) w) = w :=
          (hP f).coneMap_coneMap (hc' f) (hc f) (hsq f) w
        exact ⟨_, (hKmem f _).2.1 (hKK.symm ▸ hwo), congrArg (L.chart f) hKK⟩
      · obtain ⟨d, hd, t, ht, rfl⟩ := L.exists_sideCurve hw hwo
        exact .inl (.inr (mem_iUnion.2 ⟨d, t, Ico_subset_Icc_self ht, by rw [path, hd]⟩)) },
    fun d t _ => rfl⟩

end Layout

/-- The squares of a cell decomposition are a layout with four parts to a side. -/
theorem exists_layout_of_decomposition {base : {b : F → D // ∀ f, M.face (b f) = f}}
    (Δ : CellDecomposition σ M base) :
    ∃ L : Layout σ M 4, ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, L.path d t = Δ.arc d t := by
  classical
  let n : F → ℕ := fun f => (_root_.StringNet.walk M (base.1 f)).length
  let k₀ : D → ℕ := fun d => (_root_.StringNet.walk M (base.1 (M.face d))).idxOf d
  have hn : ∀ f, 0 < n f := fun f => length_walk_pos (base := base) f
  have hside : ∀ f (j : Fin (n f)), k₀ ((_root_.StringNet.walk M (base.1 f)).get j) = j.1 := by
    intro f j
    simp only [k₀, face_side (base := base) f j]
    exact (_root_.StringNet.nodup_walk M _).idxOf_getElem j.1 j.2
  have hk₀ : ∀ f, IsNumbering {d | M.face d = f} (nextDart M) k₀ (n f) :=
    isNumbering_walk M base
  let pos : D × Fin 4 → ℂ := fun a =>
    rim ((((4 * k₀ a.1 + a.2.1 : ℕ)) : ℝ) / (4 * n (M.face a.1) : ℕ))
  have hk : ∀ f, IsNumbering (faceParts M 4 f) (nextPart (nextDart M))
      (fun a : D × Fin 4 => 4 * k₀ a.1 + a.2.1) (4 * n f) := fun f =>
    (hk₀ f).subdivide (by norm_num)
  have hpos : ∀ f, EqOn pos (rimMark (fun a : D × Fin 4 => 4 * k₀ a.1 + a.2.1) (4 * n f))
      (faceParts M 4 f) := fun f a ha => by
    simp only [pos, rimMark, mem_faceParts.1 ha]
  have hcongr : ∀ f (i : D × Fin 4), i ∈ faceParts M 4 f → ∀ z,
      sideHeight (nextPart (nextDart M)) pos i z = sideHeight (nextPart (nextDart M))
        (rimMark (fun a : D × Fin 4 => 4 * k₀ a.1 + a.2.1) (4 * n f)) i z := fun f i hi z => by
    simp only [sideHeight, hpos f hi, hpos f ((hk f).mapsTo hi)]
  have hP : ∀ f, IsPolygon (faceParts M 4 f) (nextPart (nextDart M)) pos := fun f => by
    have hfin : (faceParts M 4 f).Finite := Set.toFinite _
    have h := (hk f).isPolygon hfin (hn f)
    exact ⟨hfin, h.nonempty, h.mapsTo, h.injOn_next, (hpos f).injOn_iff.2 h.injOn,
      fun i hi j hj => by rw [hcongr f i hi, hpos f hj]; exact h.weak i hi j hj,
      fun i hi => by
        obtain ⟨j, hj, hlt⟩ := h.strict i hi
        exact ⟨j, hj, by rwa [hcongr f i hi, hpos f hj]⟩⟩
  have hsq : ∀ f, facePolygon M pos f = unitSquare ∧
      openFacePolygon M pos f = openUnitSquare := fun f => by
    obtain ⟨h1, h2⟩ := (hk f).polygon_eq (hn f)
    refine ⟨?_, ?_⟩
    · rw [← h1]; ext z
      exact forall₂_congr fun i hi => by rw [hcongr f i hi]
    · rw [← h2]; ext z
      exact forall₂_congr fun i hi => by rw [hcongr f i hi]
  -- the sides are the sides of the squares
  have hcurve : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, sideCurve M pos d t =
      rim (((k₀ d : ℝ) + t) / n (M.face d)) := by
    intro d t ht
    have key : ∀ (r : Fin 4), ∀ u ∈ Icc (0 : ℝ) 1,
        sidePoint (nextPart (nextDart M)) pos (d, r) u =
          rim (((k₀ d : ℝ) + ((r.1 : ℝ) + u) / 4) / n (M.face d)) := by
      intro r u hu
      have hm : (d, r) ∈ faceParts M 4 (M.face d) := mem_faceParts.2 rfl
      have e : sidePoint (nextPart (nextDart M)) pos (d, r) u =
          sidePoint (nextPart (nextDart M))
            (rimMark (fun a : D × Fin 4 => 4 * k₀ a.1 + a.2.1) (4 * n (M.face d))) (d, r) u := by
        simp only [sidePoint, hpos _ hm, hpos _ ((hk _).mapsTo hm)]
      rw [e, (hk _).sidePoint_rimMark hm hu]
      congr 1
      have : (n (M.face d) : ℝ) ≠ 0 := by exact_mod_cast (hn _).ne'
      push_cast
      field_simp
      ring
    rw [sideCurve, dif_pos (by norm_num)]
    have h0 : (0 : ℝ) ≤ t * (4 : ℕ) := mul_nonneg ht.1 (by norm_num)
    have hfl := Nat.floor_le h0
    have hfl' := Nat.lt_floor_add_one (t * (4 : ℕ))
    set m := min ⌊t * (4 : ℕ)⌋₊ (4 - 1) with hm
    have hm1 : (m : ℝ) ≤ t * (4 : ℕ) :=
      le_trans (by exact_mod_cast min_le_left _ _) hfl
    have hm2 : t * (4 : ℕ) ≤ (m : ℝ) + 1 := by
      rcases min_cases ⌊t * (4 : ℕ)⌋₊ (4 - 1) with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [hm, h1]; exact hfl'.le
      · rw [hm, h1]; push_cast; linarith [ht.2]
    rw [key _ _ ⟨by linarith, by linarith⟩]
    congr 2
    push_cast
    ring
  have hmemt : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
      Δ.cell (M.face d) (sideCurve M pos d t) = Δ.arc d t := by
    intro d t ht
    obtain ⟨j, hj⟩ := exists_side (base := base) d
    have hjd : k₀ d = j.1 := by
      have := hside (M.face d) j
      rwa [hj] at this
    rw [hcurve d t ht, hjd, Δ.cell_rim _ j t ht, hj]
  refine ⟨⟨Δ.cell, pos, by norm_num, hP, fun f => ?_, fun f z hz => ?_, fun d t ht => ?_,
    fun d d' e => ?_, fun f f' z hz z' hz' e => ?_, fun d f' t ht z' hz' e => ?_, fun x => ?_⟩,
    fun d t ht => hmemt d t ht⟩
  · rw [(hsq f).1]; exact Δ.isPLMap_cell f
  · exact Δ.cell_positive f z ((hsq f).2 ▸ hz)
  · rw [hmemt _ t ht, hmemt d (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      Δ.arc_flip d t ht]
  · rw [hmemt d 0 ⟨le_rfl, zero_le_one⟩, hmemt d' 0 ⟨le_rfl, zero_le_one⟩, Δ.arc_zero,
      Δ.arc_zero] at e
    exact Δ.point_injective e
  · rw [(hsq f).2] at hz
    rw [(hsq f').1] at hz'
    by_cases hz'' : z' ∈ openUnitSquare
    · by_cases hf : f' = f
      · subst hf; exact ⟨rfl, (Δ.cell_injOn _ hz hz'' e).symm⟩
      · exact absurd e.symm (Δ.cell_disjoint f' f hf z' hz'' z hz)
    · obtain ⟨x, hx, rfl⟩ := exists_rim_eq ⟨hz', hz''⟩
      obtain ⟨j, u, hu, rfl⟩ := exists_part_time (hn f') hx
      rw [Δ.cell_rim f' j u (Ico_subset_Icc_self hu)] at e
      exact absurd (.inr (mem_iUnion.2 ⟨_, u, Ico_subset_Icc_self hu, e.symm⟩))
        (Δ.cell_notMem f z hz)
  · rw [(hsq f').1] at hz'
    rw [hmemt d t (Ioo_subset_Icc_self ht)] at e
    obtain ⟨j, u, rfl, h⟩ := eq_side_of_cell_eq_arc Δ hz' ht e.symm
    rcases h with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · refine .inl ⟨by rw [← hd, face_side], ?_⟩
      have := hside f' j
      rw [hd] at this
      rw [hcurve d _ (Ioo_subset_Icc_self ht), this, ← hd, face_side]
    · refine .inr ⟨by rw [← hd, face_side], ?_⟩
      have := hside f' j
      rw [hd] at this
      rw [hcurve (M.flip d) _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, this, ← hd, face_side]
  · obtain ⟨f, z, hz, rfl⟩ := exists_cell_eq Δ x
    exact ⟨f, z, (hsq f).1.symm ▸ hz, rfl⟩

end BordismPresentation.StringNets
