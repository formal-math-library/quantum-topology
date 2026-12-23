import Canon.Lemmas.BordismPresentation.StringNet.Chain.Regular

/-!
# Straight layouts cut by lines

A regular straight layout is cut by vertices and straight edges until finitely many lines, given
for each of its faces, cross none of the pieces; the pieces keep the charts of their faces.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

section Lines

/-- An affine function with the zeros `p ≠ p'` is the height over their line, up to a factor. -/
theorem exists_height_eq_mul {φ : ℂ →ᵃ[ℝ] ℝ} {p p' : ℂ} (hp : φ p = 0) (hp' : φ p' = 0)
    (hne : p ≠ p') (hφ : ∃ z, φ z ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z, cross (p' - p) (z - p) = c * φ z := by
  have key : ∀ z, φ z = φ.linear (z - p) := fun z => by
    have := φ.linearMap_vsub z p
    simp only [vsub_eq_sub, hp, sub_zero] at this
    exact this.symm
  set v := p' - p with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 hne.symm
  have hN := Complex.normSq_pos.2 hv0
  have hLv : φ.linear v = 0 := by rw [hv, ← key, hp']
  have hdec : ∀ w : ℂ, Complex.normSq v • w =
      (v.re * w.re + v.im * w.im) • v + cross v w • (Complex.I * v) := fun w => by
    apply Complex.ext <;> simp [cross, Complex.normSq_apply] <;> ring
  have hLw : ∀ w, Complex.normSq v * φ.linear w = cross v w * φ.linear (Complex.I * v) :=
    fun w => by
    have := congrArg φ.linear (hdec w)
    rw [map_add, map_smul, map_smul, map_smul, hLv, smul_zero, zero_add] at this
    exact this
  have hn : φ.linear (Complex.I * v) ≠ 0 := fun e => by
    obtain ⟨z, hz⟩ := hφ
    refine hz ?_
    have := hLw (z - p)
    rw [e, mul_zero] at this
    rw [key]
    exact (mul_eq_zero.1 this).resolve_left hN.ne'
  refine ⟨Complex.normSq v / φ.linear (Complex.I * v), div_ne_zero hN.ne' hn, fun z => ?_⟩
  rw [key, div_mul_eq_mul_div, hLw, mul_div_cancel_right₀ _ hn]

/-- The affine function does not change sign on the set. -/
def IsOneSided (φ : ℂ →ᵃ[ℝ] ℝ) (P : Set ℂ) : Prop :=
  (∀ z ∈ P, 0 ≤ φ z) ∨ ∀ z ∈ P, φ z ≤ 0

theorem IsOneSided.mono {φ : ℂ →ᵃ[ℝ] ℝ} {P Q : Set ℂ} (h : IsOneSided φ Q) (hPQ : P ⊆ Q) :
    IsOneSided φ P :=
  h.imp (fun h z hz => h z (hPQ hz)) fun h z hz => h z (hPQ hz)

theorem convex_affine_le (φ : ℂ →ᵃ[ℝ] ℝ) : Convex ℝ {z | φ z ≤ 0} :=
  (convex_Iic (0 : ℝ)).affine_preimage φ

theorem convex_affine_ge (φ : ℂ →ᵃ[ℝ] ℝ) : Convex ℝ {z | 0 ≤ φ z} :=
  (convex_Ici (0 : ℝ)).affine_preimage φ

end Lines

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

theorem nextPart_one (d : D) : nextPart (nextDart M) (d, (0 : Fin 1)) = (nextDart M d, 0) := by
  simp [nextPart]

/-- The faces of a straight layout have at least three sides. -/
theorem Layout.nextDart_nextDart_ne_self (L : Layout σ M 1) (d : D) :
    nextDart M (nextDart M d) ≠ d := fun e => by
  have hK : MapsTo (nextDart M) {d, nextDart M d} {d, nextDart M d} := by
    rintro z (rfl | rfl)
    · exact .inr rfl
    · exact .inl e
  obtain ⟨⟨b, r⟩, hb, hpos⟩ := (L.isPolygon (M.face d)).strict (d, 0) (mem_faceParts.2 rfl)
  obtain rfl := Subsingleton.elim r 0
  rcases mem_of_mapsTo_nextDart hK (.inl rfl) (mem_faceParts.1 hb) with rfl | rfl
  · simp at hpos
  · rw [← nextPart_one] at hpos
    simp at hpos

namespace Layout

variable (L : Layout σ M 1)

/-- The start of a straight side. -/
theorem sideCurve_zero_one (d : D) : sideCurve M L.pos d 0 = L.pos (d, 0) :=
  L.sideCurve_zero d

/-- A straight side is the segment to the next corner. -/
theorem sideCurve_eq_lineMap (d : D) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sideCurve M L.pos d u =
      AffineMap.lineMap (L.pos (d, 0)) (L.pos (nextDart M d, 0)) u := by
  have := L.sideCurve_part d 0 hu
  rw [sidePoint, nextPart_one] at this
  simpa using this

/-- The sides lie on the given lines. -/
def SidesOn {G : Type*} (π : F → G) (Λ : G → Finset (ℂ →ᵃ[ℝ] ℝ)) : Prop :=
  ∀ d, ∃ φ ∈ Λ (π (M.face d)), (∃ z, φ z ≠ 0) ∧ φ (L.pos (d, 0)) = 0 ∧
    φ (L.pos (nextDart M d, 0)) = 0

/-- A line crosses a piece between two corners. -/
theorem exists_corners_of_not_isOneSided {f : F} {φ : ℂ →ᵃ[ℝ] ℝ}
    (h : ¬IsOneSided φ (facePolygon M L.pos f)) :
    (∃ d, M.face d = f ∧ φ (L.pos (d, 0)) < 0) ∧ ∃ d, M.face d = f ∧ 0 < φ (L.pos (d, 0)) := by
  simp only [IsOneSided, not_or] at h
  refine ⟨by_contra fun hno => h.1 ((L.isPolygon f).polygon_subset_of_convex
      (convex_affine_ge φ) ?_), by_contra fun hno => h.2 ((L.isPolygon f).polygon_subset_of_convex
      (convex_affine_le φ) ?_)⟩ <;>
    · push Not at hno
      rintro ⟨d, r⟩ hd
      obtain rfl := Subsingleton.elim r 0
      exact hno d (mem_faceParts.1 hd)

/-- A piece refines a face: the same chart on a smaller polygon. -/
def Refines {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    (L' : Layout σ M' 1) (τ : F' → F) : Prop :=
  ∀ g, L'.chart g = L.chart (τ g) ∧ facePolygon M' L'.pos g ⊆ facePolygon M L.pos (τ g) ∧
    openFacePolygon M' L'.pos g ⊆ openFacePolygon M L.pos (τ g)

/-- Vertices put where a line crosses the sides of a piece leave no side crossed. -/
theorem exists_uncrossed {G : Type*} (L : Layout σ M 1) (π : F → G)
    (Λ : G → Finset (ℂ →ᵃ[ℝ] ℝ)) (hinj : ∀ f, InjOn M.vert {d | M.face d = f})
    (hs : L.SidesOn π Λ) (X : Drawing.{s, t} σ) (hX : L.IsJoinedTo X) (g : F)
    (φ : ℂ →ᵃ[ℝ] ℝ) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (L' : Layout σ M' 1) (e : F ≃ F'), (∀ f, L'.chart (e f) = L.chart f ∧
        facePolygon M' L'.pos (e f) = facePolygon M L.pos f ∧
        openFacePolygon M' L'.pos (e f) = openFacePolygon M L.pos f) ∧
      (∀ f, InjOn M'.vert {d | M'.face d = f}) ∧ L'.SidesOn (fun f => π (e.symm f)) Λ ∧
      L'.IsJoinedTo X ∧ ∀ d, M'.face d = e g →
        0 ≤ φ (L'.pos (d, 0)) * φ (L'.pos (nextDart M' d, 0)) := by
  classical
  induction hn : {d | M.face d = g ∧
      φ (L.pos (d, 0)) * φ (L.pos (nextDart M d, 0)) < 0}.ncard using Nat.strong_induction_on
    generalizing D V E F with
  | _ n ih =>
    by_cases hgood : ∀ d, M.face d = g → 0 ≤ φ (L.pos (d, 0)) * φ (L.pos (nextDart M d, 0))
    · exact ⟨D, V, E, F, inferInstance, M, L, Equiv.refl F, fun f => ⟨rfl, rfl, rfl⟩, hinj,
        hs, hX, hgood⟩
    push Not at hgood
    obtain ⟨b, hbg, hb⟩ := hgood
    set x := φ (L.pos (b, 0)) with hx
    set y := φ (L.pos (nextDart M b, 0)) with hy
    have hxy : x - y ≠ 0 := fun e => by
      rw [sub_eq_zero.1 e] at hb
      exact absurd hb (not_lt.2 (mul_self_nonneg y))
    have hu : x / (x - y) ∈ Ioo (0 : ℝ) 1 := by
      rcases mul_neg_iff.1 hb with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
      · exact ⟨div_pos hx0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
      · exact ⟨div_pos_of_neg_of_neg hx0 (by linarith),
          (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
    obtain ⟨V₂, E₂, F₂, M₂, h, L₂, hflip, hnew, hpath, hl, hf₀, ht₀, hface⟩ :=
      L.exists_insertVertex b hu one_pos (fit_straight hu)
    obtain ⟨-, -, -, hnexta, hnextf, hnextt⟩ := insertVertex_steps h hflip
    have hfa : ∀ a, M₂.face (Sum.inl a) = h.faceEquiv (M.face a) := fun a =>
      (h.faceEquiv_face a).symm
    have hff : M₂.face (Sum.inr false) = h.faceEquiv (M.face b) := by
      have := face_nextDart M₂ (Sum.inl b)
      rw [hnexta, if_pos rfl, hfa] at this
      exact this
    have hft : M₂.face (Sum.inr true) = h.faceEquiv (M.face (M.flip b)) := by
      have := face_nextDart M₂ (Sum.inl (M.flip b))
      rw [hnexta, if_neg (M.flip_ne b), if_pos rfl, hfa] at this
      exact this
    have hpl : ∀ a, L₂.pos (Sum.inl a, 0) = L.pos (a, 0) := fun a => by
      rw [← L₂.sideCurve_zero_one, hl, L.sideCurve_zero_one]
    have hpf : L₂.pos (Sum.inr false, 0) =
        AffineMap.lineMap (L.pos (b, 0)) (L.pos (nextDart M b, 0)) (x / (x - y)) := by
      rw [← L₂.sideCurve_zero_one, hf₀, L.sideCurve_eq_lineMap b (Ioo_subset_Icc_self hu)]
    have hpt : L₂.pos (Sum.inr true, 0) = AffineMap.lineMap (L.pos (M.flip b, 0))
        (L.pos (nextDart M (M.flip b), 0)) (1 - x / (x - y)) := by
      rw [← L₂.sideCurve_zero_one, ht₀,
        L.sideCurve_eq_lineMap _ ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    -- where an affine function vanishes at the ends of the old sides
    have hzero : ∀ (ψ : ℂ →ᵃ[ℝ] ℝ) (p p' : ℂ) (w : ℝ), ψ p = 0 → ψ p' = 0 →
        ψ (AffineMap.lineMap p p' w) = 0 := fun ψ p p' w h0 h1 => by
      rw [ψ.apply_lineMap, h0, h1]; simp
    have hs₂ : L₂.SidesOn (fun f => π (h.faceEquiv.symm f)) Λ := by
      rintro (a | (_ | _))
      · obtain ⟨ψ, hψ, hne, h0, h1⟩ := hs a
        refine ⟨ψ, by simpa [hfa] using hψ, hne, by rw [hpl]; exact h0, ?_⟩
        rw [hnexta]
        split_ifs with e1 e2
        · subst e1; rw [hpf]; exact hzero ψ _ _ _ h0 h1
        · subst e2; rw [hpt]; exact hzero ψ _ _ _ h0 h1
        · rw [hpl]; exact h1
      · obtain ⟨ψ, hψ, hne, h0, h1⟩ := hs b
        exact ⟨ψ, by simpa [hff] using hψ, hne, by rw [hpf]; exact hzero ψ _ _ _ h0 h1,
          by rw [hnextf, hpl]; exact h1⟩
      · obtain ⟨ψ, hψ, hne, h0, h1⟩ := hs (M.flip b)
        exact ⟨ψ, by simpa [hft] using hψ, hne, by rw [hpt]; exact hzero ψ _ _ _ h0 h1,
          by rw [hnextt, hpl]; exact h1⟩
    have hfne := (isRegular_of_injOn hinj L.nextDart_nextDart_ne_self b).2
    have hinj₂ := injOn_vert_insertVertex h hflip hfne hinj
    have hmid : φ (L₂.pos (Sum.inr false, 0)) = 0 := by
      rw [hpf, φ.apply_lineMap, ← hx, ← hy, AffineMap.lineMap_apply_module, smul_eq_mul,
        smul_eq_mul]
      field_simp
      ring
    have hlt : {d | M₂.face d = h.faceEquiv g ∧
        φ (L₂.pos (d, 0)) * φ (L₂.pos (nextDart M₂ d, 0)) < 0}.ncard < n := by
      rw [← hn]
      refine lt_of_le_of_lt (b := (Sum.inl '' ({d | M.face d = g ∧
        φ (L.pos (d, 0)) * φ (L.pos (nextDart M d, 0)) < 0} \ {b}) : Set (D ⊕ Bool)).ncard)
        (Set.ncard_le_ncard ?_) ((Set.ncard_image_le (Set.toFinite _)).trans_lt
          (Set.ncard_sdiff_singleton_lt_of_mem
            (show b ∈ {d | M.face d = g ∧ _} from ⟨hbg, hb⟩)))
      rintro (a | (_ | _)) ⟨hz, hz'⟩
      · rw [hfa, h.faceEquiv.apply_eq_iff_eq] at hz
        rw [hnexta] at hz'
        split_ifs at hz' with e1 e2
        · rw [hmid, mul_zero] at hz'; exact absurd hz' (lt_irrefl 0)
        · exact absurd (by rw [hbg, ← e2, hz]) hfne
        · rw [hpl, hpl] at hz'
          exact ⟨a, ⟨⟨hz, hz'⟩, e1⟩, rfl⟩
      · rw [hmid, zero_mul] at hz'; exact absurd hz' (lt_irrefl 0)
      · rw [hft, h.faceEquiv.apply_eq_iff_eq] at hz
        exact absurd (by rw [hbg, hz]) hfne
    obtain ⟨D', V', E', F', hfin, M', L', e, he, hinj', hs', hX', hgood⟩ :=
      ih _ hlt L₂ (fun f => π (h.faceEquiv.symm f)) hinj₂ hs₂ (hX.insertVertex h hpath)
        (h.faceEquiv g) rfl
    exact ⟨D', V', E', F', hfin, M', L', h.faceEquiv.trans e, fun f =>
      ⟨(he _).1.trans (hface f).1, (he _).2.1.trans (hface f).2.1,
        (he _).2.2.trans (hface f).2.2⟩, hinj', hs', hX', hgood⟩

open Classical in
/-- A regular straight layout can be cut until the lines given for its faces cross no piece. -/
theorem exists_cut [T2Space S] {G : Type*} (L : Layout σ M 1) (π : F → G)
    (Λ : G → Finset (ℂ →ᵃ[ℝ] ℝ)) (hinj : ∀ f, InjOn M.vert {d | M.face d = f})
    (hs : L.SidesOn π Λ) (X : Drawing.{s, t} σ) (hX : L.IsJoinedTo X) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (L' : Layout σ M' 1) (τ : F' → F), L.Refines L' τ ∧
      (∀ f, InjOn M'.vert {d | M'.face d = f}) ∧ L'.SidesOn (fun f => π (τ f)) Λ ∧
      (∀ f, ∀ φ ∈ Λ (π (τ f)), IsOneSided φ (facePolygon M' L'.pos f)) ∧ L'.IsJoinedTo X := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Fintype F := Fintype.ofFinite F
  -- two pieces with a crossing line less weigh less than one
  induction hn : ∑ f : F, (3 ^ ((Λ (π f)).filter fun φ =>
      ¬IsOneSided φ (facePolygon M L.pos f)).card - 1) using Nat.strong_induction_on
    generalizing D V E F with
  | _ n ih =>
    by_cases hgood : ∀ f, ∀ φ ∈ Λ (π f), IsOneSided φ (facePolygon M L.pos f)
    · exact ⟨D, V, E, F, inferInstance, M, L, id, fun f => ⟨rfl, Subset.rfl, Subset.rfl⟩, hinj,
        hs, hgood, hX⟩
    push Not at hgood
    obtain ⟨g, φ, hφ, hcross⟩ := hgood
    obtain ⟨D₁, V₁, E₁, F₁, hfin₁, M₁, L₁, e, he, hinj₁, hs₁, hX₁, hgood₁⟩ :=
      L.exists_uncrossed π Λ hinj hs X hX g φ
    rw [← (he g).2.1] at hcross
    obtain ⟨⟨dn, hdn, hneg⟩, dp, hdp, hposv⟩ := L₁.exists_corners_of_not_isOneSided hcross
    -- the first corner on the line after corners on either side
    have hzero : ∀ c : ℝ, c = 1 ∨ c = -1 → ∀ d₀, M₁.face d₀ = e g →
        0 < c * φ (L₁.pos (d₀, 0)) → ∃ d, M₁.face d = e g ∧ 0 < c * φ (L₁.pos (d, 0)) ∧
          φ (L₁.pos (nextDart M₁ d, 0)) = 0 := by
      intro c hc d₀ hd₀ h0
      by_contra hno
      push Not at hno
      let K : Set D₁ := {d | M₁.face d = e g ∧ 0 < c * φ (L₁.pos (d, 0))}
      have hK : MapsTo (nextDart M₁) K K := fun d hd => by
        refine ⟨(face_nextDart M₁ d).trans hd.1, ?_⟩
        have h1 := hgood₁ d hd.1
        have h2 := hno d hd.1 hd.2
        have h3 := hd.2
        rcases hc with rfl | rfl
        · rcases lt_or_gt_of_ne h2 with h4 | h4
          · nlinarith
          · linarith
        · rcases lt_or_gt_of_ne h2 with h4 | h4
          · linarith
          · nlinarith
      rcases hc with rfl | rfl
      · have := (mem_of_mapsTo_nextDart hK ⟨hd₀, h0⟩ (hdn.trans hd₀.symm)).2
        linarith
      · have := (mem_of_mapsTo_nextDart hK ⟨hd₀, h0⟩ (hdp.trans hd₀.symm)).2
        linarith
    obtain ⟨dp', hdp', hp0, hpz⟩ := hzero 1 (.inl rfl) dp hdp (by linarith)
    obtain ⟨dn', hdn', hn0, hnz⟩ := hzero (-1) (.inr rfl) dn hdn (by linarith)
    set a := nextDart M₁ dp' with hadef
    set b := nextDart M₁ dn' with hbdef
    have hab : a ≠ b := fun e1 => by
      have : dp' = dn' := (M₁.rot⁻¹ * M₁.flip).injective e1
      subst this
      linarith
    have hag : M₁.face a = e g := (face_nextDart M₁ _).trans hdp'
    have hbg : M₁.face b = e g := (face_nextDart M₁ _).trans hdn'
    have hpab : L₁.pos (a, 0) ≠ L₁.pos (b, 0) := fun e1 => hab (congrArg Prod.fst
      ((L₁.isPolygon (e g)).injOn (mem_faceParts.2 hag) (mem_faceParts.2 hbg) e1))
    obtain ⟨c, hc, hheight⟩ := exists_height_eq_mul hpz hnz hpab ⟨_, hneg.ne⟩
    have hdiag : IsDiagonal (faceParts M₁ 1 (e g)) L₁.pos (a, 0) (b, 0) := by
      rcases lt_or_gt_of_ne hc with hc | hc
      · exact ⟨⟨(dn, 0), mem_faceParts.2 hdn, by rw [hheight]; exact mul_pos_of_neg_of_neg hc hneg⟩,
          (dp, 0), mem_faceParts.2 hdp, by rw [hheight]; exact mul_neg_of_neg_of_pos hc hposv⟩
      · exact ⟨⟨(dp, 0), mem_faceParts.2 hdp, by rw [hheight]; exact mul_pos hc hposv⟩,
          (dn, 0), mem_faceParts.2 hdn, by rw [hheight]; exact mul_neg_of_pos_of_neg hc hneg⟩
    obtain ⟨V₂, E₂, F₂, M₂, h, hflip, hnext, hnext'⟩ := M₁.exists_isEdgeErasure_inl
      (hag.trans hbg.symm) fun e1 => hab (hinj₁ _ hag hbg e1)
    replace hnext : nextDart M₂ (Sum.inr false) = Sum.inl b := hnext
    replace hnext' : nextDart M₂ (Sum.inr true) = Sum.inl a := hnext'
    have hsc : startCorner h L₁.parts_pos = (a, 0) := Prod.ext (Sum.inl_injective (by
      rw [ι_startCorner h L₁.parts_pos, hflip]; exact hnext')) rfl
    have hec : endCorner h L₁.parts_pos = (b, 0) := Prod.ext (Sum.inl_injective (by
      rw [ι_endCorner h L₁.parts_pos]; exact hnext)) rfl
    have hfm : h.faceMap (M₂.face (Sum.inr false)) = e g := by
      rw [← face_startCorner h L₁.parts_pos, hsc, hag]
    have hd' : IsDiagonal (faceParts M₁ 1 (h.faceMap (M₂.face (Sum.inr false)))) L₁.pos
        (startCorner h L₁.parts_pos) (endCorner h L₁.parts_pos) := by
      rw [hfm, hsc, hec]; exact hdiag
    obtain ⟨L₂, hpos₂, hchart₂, hpath₂⟩ := L₁.exists_split h hd'
    obtain ⟨-, hl, hlo⟩ := splitPos_isPolygon_left (h := h) L₁.isPolygon hd'
    obtain ⟨-, hr, hro⟩ := splitPos_isPolygon_right (h := h) L₁.isPolygon hd'
    rw [← hpos₂] at hl hlo hr hro
    have hfm' : h.faceMap (M₂.face (M₂.flip (Sum.inr false))) = e g := by
      rw [← hfm, h.faceMap_eq_iff]; exact .inr ⟨.inr rfl, .inl rfl⟩
    have href : L₁.Refines L₂ h.faceMap := fun f => by
      refine ⟨hchart₂ f, ?_⟩
      by_cases hf : f = M₂.face (Sum.inr false)
      · subst hf; rw [hl, hlo]; exact ⟨inter_subset_left, inter_subset_left⟩
      by_cases hf' : f = M₂.face (M₂.flip (Sum.inr false))
      · subst hf'; rw [hr, hro, hfm, hfm']; exact ⟨inter_subset_left, inter_subset_left⟩
      obtain ⟨-, e1, e2⟩ := splitPos_isPolygon_of_ne (h := h) (hq := L₁.parts_pos) L₁.isPolygon
        hf hf'
      rw [hpos₂, e1, e2]
      exact ⟨Subset.rfl, Subset.rfl⟩
    let π₂ : F₂ → G := fun f => π (e.symm (h.faceMap f))
    have hstart : ∀ y, ∃ x, M₂.vert (Sum.inl x) = M₂.vert y ∧
        L₂.pos (y, 0) = L₁.pos (x, 0) ∧ h.faceMap (M₂.face y) = M₁.face x := fun y => by
      obtain ⟨x, h1, h2, h3⟩ := exists_startDart h (hq := L₁.parts_pos) (pos := L₁.pos) y
      refine ⟨x, h1, ?_, h3⟩
      rw [← L₂.sideCurve_zero_one, hpos₂, h2, L₁.sideCurve_zero_one]
    have hinj₂ : ∀ f, InjOn M₂.vert {d | M₂.face d = f} := by
      intro f y (hy : _ = f) y' (hy' : _ = f) e1
      obtain ⟨x, h1, h2, h3⟩ := hstart y
      obtain ⟨x', h1', h2', h3'⟩ := hstart y'
      rw [hy] at h3
      rw [hy'] at h3'
      obtain rfl : x = x' := hinj₁ _ rfl (h3'.symm.trans h3)
        ((h.vert_eq_iff x x').2 (h1.trans (e1.trans h1'.symm)))
      exact congrArg Prod.fst ((L₂.isPolygon f).injOn
        ((mem_faceParts (a := (y, (0 : Fin 1)))).2 hy) (mem_faceParts.2 hy') (h2.trans h2'.symm))
    have hs₂ : L₂.SidesOn π₂ Λ := by
      have hnew : ∀ d : D₁ ⊕ Bool, (d = Sum.inr false ∨ d = M₂.flip (Sum.inr false)) →
          φ (L₂.pos (d, 0)) = 0 ∧ φ (L₂.pos (nextDart M₂ d, 0)) = 0 := by
        have h0 : φ (L₂.pos (Sum.inr false, 0)) = 0 := by
          rw [← L₂.sideCurve_zero_one, hpos₂, sideCurve_splitPos_left ⟨le_rfl, zero_le_one⟩,
            AffineMap.lineMap_apply_zero, hsc]
          exact hpz
        have h1 : φ (L₂.pos (M₂.flip (Sum.inr false), 0)) = 0 := by
          rw [← L₂.sideCurve_zero_one, hpos₂, sideCurve_splitPos_right ⟨le_rfl, zero_le_one⟩,
            AffineMap.lineMap_apply_zero, hec]
          exact hnz
        have hι : ∀ x, L₂.pos (Sum.inl x, 0) = L₁.pos (x, 0) := fun x => by
          rw [hpos₂]; exact splitPos_ι x 0
        rintro d (rfl | rfl)
        · exact ⟨h0, by rw [hnext, hι]; exact hnz⟩
        · exact ⟨h1, by rw [hflip, hnext', hι]; exact hpz⟩
      intro y
      rcases y with x | (_ | _)
      · obtain ⟨ψ, hψ, hne, h0, h1⟩ := hs₁ x
        refine ⟨ψ, by simpa [π₂, h.faceMap_face] using hψ, hne, ?_, ?_⟩
        · rw [hpos₂, splitPos_ι]; exact h0
        · have := splitPos_nextPart (h := h) (hq := L₁.parts_pos) (pos' := L₁.pos) x 0
          rw [nextPart_one, nextPart_one] at this
          rw [hpos₂, this]; exact h1
      · refine ⟨φ, by simpa [π₂, hfm] using hφ, ⟨_, hneg.ne⟩, hnew _ (.inl rfl)⟩
      · refine ⟨φ, ?_, ⟨_, hneg.ne⟩, hnew _ (.inr hflip.symm)⟩
        rw [← hflip]; simpa [π₂, hfm'] using hφ
    have hX₂ : L₂.IsJoinedTo X := by
      obtain ⟨o, base, hX⟩ := hX₁
      let o₂ := extendOrientation h hflip o
      let b' : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f} :=
        ⟨_, _root_.StringNet.face_mergedFirstSide h (base' := base.1) base.2⟩
      exact ⟨_, _, ((hX.trans (L₁.isFree hinj₁ L₁.nextDart_nextDart_ne_self o base
        (_root_.StringNet.restrictOrientation h o₂) b')).trans (isJoined_eraseEdge (L := L₂)
          (L' := L₁) h o₂ b' (if_pos rfl) fun x t _ => (hpath₂ x t).symm).symm)⟩
    have : Finite F₂ := Finite.of_surjective _ M₂.face_surjective
    have : Fintype F₂ := Fintype.ofFinite F₂
    have : Fintype F₁ := Fintype.ofEquiv F e
    -- the line crosses neither half, and no other line starts to cross
    have hlt : ∑ f : F₂, (3 ^ ((Λ (π₂ f)).filter fun ψ =>
        ¬IsOneSided ψ (facePolygon M₂ L₂.pos f)).card - 1) < n := by
      rw [← hn]
      let w : F₁ → ℕ := fun f => 3 ^ ((Λ (π (e.symm f))).filter fun ψ =>
        ¬IsOneSided ψ (facePolygon M₁ L₁.pos f)).card - 1
      have hw : ∑ f : F, (3 ^ ((Λ (π f)).filter fun ψ =>
          ¬IsOneSided ψ (facePolygon M L.pos f)).card - 1) = ∑ f : F₁, w f := by
        rw [← Equiv.sum_comp e w]
        simp only [w, Equiv.symm_apply_apply, (he _).2.1]
      rw [hw, ← Finset.sum_fiberwise Finset.univ h.faceMap]
      have hsub : ∀ f, ((Λ (π₂ f)).filter fun ψ => ¬IsOneSided ψ (facePolygon M₂ L₂.pos f)) ⊆
          (Λ (π (e.symm (h.faceMap f)))).filter fun ψ =>
            ¬IsOneSided ψ (facePolygon M₁ L₁.pos (h.faceMap f)) :=
        fun f ψ hψ => by
          simp only [Finset.mem_filter] at hψ ⊢
          exact ⟨hψ.1, fun h1 => hψ.2 (h1.mono (href f).2.1)⟩
      have hhalf : ∀ f, f = M₂.face (Sum.inr false) ∨ f = M₂.face (M₂.flip (Sum.inr false)) →
          IsOneSided φ (facePolygon M₂ L₂.pos f) := by
        have hval : ∀ z, chordHeight L₁.pos (startCorner h L₁.parts_pos)
            (endCorner h L₁.parts_pos) z = c * φ z := fun z => by
          rw [hsc, hec]; exact hheight z
        rintro f (rfl | rfl)
        · rw [hl]
          rcases lt_or_gt_of_ne hc with hc | hc
          · exact .inr fun z hz => nonpos_of_mul_nonneg_right (hval z ▸ hz.2) hc
          · exact .inl fun z hz => nonneg_of_mul_nonneg_right (hval z ▸ hz.2) hc
        · rw [hr]
          rcases lt_or_gt_of_ne hc with hc | hc
          · exact .inl fun z hz => nonneg_of_mul_nonpos_right (hval z ▸ hz.2) hc
          · exact .inr fun z hz => nonpos_of_mul_nonpos_right (hval z ▸ hz.2) hc
      have hpair : (Finset.univ.filter fun f => h.faceMap f = e g) =
          {M₂.face (Sum.inr false), M₂.face (M₂.flip (Sum.inr false))} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hf => ?_, ?_⟩
        · rcases (h.faceMap_eq_iff _ _).1 (hf.trans hfm.symm) with e1 | ⟨e1, -⟩
          · exact .inl e1
          · exact e1
        · rintro (rfl | rfl)
          · exact hfm
          · exact hfm'
      have hg : ∑ f ∈ Finset.univ.filter (fun f => h.faceMap f = e g),
          (3 ^ ((Λ (π₂ f)).filter fun ψ => ¬IsOneSided ψ (facePolygon M₂ L₂.pos f)).card - 1) <
            w (e g) := by
        have hmem : φ ∈ (Λ (π (e.symm (e g)))).filter fun ψ =>
            ¬IsOneSided ψ (facePolygon M₁ L₁.pos (e g)) := by
          simp only [Finset.mem_filter, Equiv.symm_apply_apply]; exact ⟨hφ, hcross⟩
        have hcard := Finset.card_erase_of_mem hmem
        have hcard' := Finset.card_pos.2 ⟨φ, hmem⟩
        have hside : ∀ f, f = M₂.face (Sum.inr false) ∨ f = M₂.face (M₂.flip (Sum.inr false)) →
            ((Λ (π₂ f)).filter fun ψ => ¬IsOneSided ψ (facePolygon M₂ L₂.pos f)).card + 1 ≤
              ((Λ (π (e.symm (e g)))).filter fun ψ =>
                ¬IsOneSided ψ (facePolygon M₁ L₁.pos (e g))).card := by
          intro f hf
          have hfe : h.faceMap f = e g := by
            rcases hf with rfl | rfl
            · exact hfm
            · exact hfm'
          refine le_trans (Nat.add_le_add_right (Finset.card_le_card ?_) 1)
            (by rw [hcard]; omega)
          intro ψ hψ
          refine Finset.mem_erase.2 ⟨fun e1 => ?_, hfe ▸ hsub f hψ⟩
          subst e1
          exact (Finset.mem_filter.1 hψ).2 (hhalf f hf)
        rw [hpair, Finset.sum_pair h.face_ne]
        have h1 := Nat.pow_le_pow_right (n := 3) (by norm_num) (hside _ (.inl rfl))
        have h2 := Nat.pow_le_pow_right (n := 3) (by norm_num) (hside _ (.inr rfl))
        rw [pow_succ] at h1 h2
        simp only [w] at *
        have h3 := Nat.one_le_pow ((Λ (π₂ (M₂.face (Sum.inr false)))).filter fun ψ =>
          ¬IsOneSided ψ (facePolygon M₂ L₂.pos (M₂.face (Sum.inr false)))).card 3 (by norm_num)
        have h4 := Nat.one_le_pow ((Λ (π₂ (M₂.face (M₂.flip (Sum.inr false))))).filter fun ψ =>
          ¬IsOneSided ψ (facePolygon M₂ L₂.pos (M₂.face (M₂.flip (Sum.inr false))))).card 3
            (by norm_num)
        omega
      refine Finset.sum_lt_sum (fun f₁ _ => ?_) ⟨e g, Finset.mem_univ _, hg⟩
      by_cases hf₁ : f₁ = e g
      · subst hf₁; exact hg.le
      · have hone : (Finset.univ.filter fun f => h.faceMap f = f₁).card ≤ 1 := by
          refine Finset.card_le_one.2 fun x hx x' hx' => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
          rcases (h.faceMap_eq_iff x x').1 (hx.trans hx'.symm) with e1 | ⟨e1 | e1, -⟩
          · exact e1
          · exact absurd (hx.symm.trans (e1 ▸ hfm)) hf₁
          · exact absurd (hx.symm.trans (e1 ▸ hfm')) hf₁
        refine (Finset.sum_le_card_nsmul _ _ (w f₁) fun x hx => ?_).trans
          ((nsmul_le_nsmul_left (Nat.zero_le _) hone).trans (one_nsmul _).le)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        subst hx
        exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num)
          (Finset.card_le_card (hsub x))) 1
    obtain ⟨D', V', E', F', hfin, M', L', τ, hrefs, hinj', hs', hone, hX'⟩ :=
      ih _ hlt L₂ π₂ hinj₂ hs₂ hX₂ inferInstance inferInstance rfl
    refine ⟨D', V', E', F', hfin, M', L', fun f => e.symm (h.faceMap (τ f)), fun f => ?_,
      hinj', hs', hone, hX'⟩
    obtain ⟨c1, p1, o1⟩ := hrefs f
    obtain ⟨c2, p2, o2⟩ := href (τ f)
    obtain ⟨c3, p3, o3⟩ := he (e.symm (h.faceMap (τ f)))
    rw [Equiv.apply_symm_apply] at c3 p3 o3
    exact ⟨(c1.trans c2).trans c3, (p1.trans p2).trans p3.subset, (o1.trans o2).trans o3.subset⟩

end Layout

end BordismPresentation.StringNets
