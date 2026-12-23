import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimLine
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Value.Cut

/-!
# Rectangles in the square and their cuts

Closed rectangles in the square are pieces, and their affine charts make discs of them.  At a cut
through the midpoint of its two ends the order of the legs is read off from the sides on which
they are and from the turns between those on one side.

## Main definitions and results

* `BordismPresentation.StringNets.boxMap`: the affine chart of a rectangle.
* `BordismPresentation.StringNets.exists_boxChart`: discs in affine charts.
* `BordismPresentation.StringNets.hasValue_comp_affine_iff`: values in affine charts.
* `BordismPresentation.StringNets.isCutLegs_of_midpoint`: the order of the legs at a cut.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

section Boxes

variable {a₁ a₂ b₁ b₂ : ℝ} {z : ℂ}

/-- A closed rectangle in the square is a piece. -/
theorem isPiece_box (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (hb₁ : 0 ≤ b₁) (hb₂ : b₂ ≤ 1) :
    IsPiece (Icc a₁ a₂ ×ℂ Icc b₁ b₂) :=
  ⟨(isCompact_Icc.reProdIm isCompact_Icc).isClosed,
    ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm),
    fun _ hz => ⟨Icc_subset_Icc ha₁ ha₂ hz.1, Icc_subset_Icc hb₁ hb₂ hz.2⟩⟩

/-- The interior of a closed rectangle. -/
theorem interior_box : interior (Icc a₁ a₂ ×ℂ Icc b₁ b₂) = Ioo a₁ a₂ ×ℂ Ioo b₁ b₂ := by
  rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]

/-- The rim of a closed rectangle is its frontier. -/
theorem mem_frontier_box (hre : z.re ∈ Icc a₁ a₂) (him : z.im ∈ Icc b₁ b₂)
    (h : z.re = a₁ ∨ z.re = a₂ ∨ z.im = b₁ ∨ z.im = b₂) :
    z ∈ frontier (Icc a₁ a₂ ×ℂ Icc b₁ b₂) := by
  refine ⟨subset_closure ⟨hre, him⟩, fun hi => ?_⟩
  rw [interior_box] at hi
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi
  rcases h with e | e | e | e <;> linarith

/-- The affine chart of a closed rectangle. -/
noncomputable def boxMap (a₁ a₂ b₁ b₂ : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
  (((a₂ - a₁) • Complex.reLm).smulRight (1 : ℂ) +
      ((b₂ - b₁) • Complex.imLm).smulRight Complex.I).toAffineMap +
    AffineMap.const ℝ ℂ ⟨a₁, b₁⟩

theorem boxMap_apply (a₁ a₂ b₁ b₂ : ℝ) (z : ℂ) :
    boxMap a₁ a₂ b₁ b₂ z = ⟨a₁ + (a₂ - a₁) * z.re, b₁ + (b₂ - b₁) * z.im⟩ := by
  apply Complex.ext <;> simp [boxMap, add_comm]

theorem det_boxMap (a₁ a₂ b₁ b₂ : ℝ) :
    LinearMap.det (boxMap a₁ a₂ b₁ b₂).linear = (a₂ - a₁) * (b₂ - b₁) := by
  rw [det_eq_cross]
  simp [boxMap, cross]

/-- The chart of a rectangle maps the square onto it. -/
theorem image_boxMap (ha : a₁ < a₂) (hb : b₁ < b₂) :
    boxMap a₁ a₂ b₁ b₂ '' unitSquare = Icc a₁ a₂ ×ℂ Icc b₁ b₂ := by
  have ha' := sub_pos.2 ha
  have hb' := sub_pos.2 hb
  ext z
  constructor
  · rintro ⟨w, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    rw [boxMap_apply]
    exact ⟨⟨by simp; positivity, by simp; nlinarith⟩, by simp; positivity, by simp; nlinarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨(z.re - a₁) / (a₂ - a₁), (z.im - b₁) / (b₂ - b₁)⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) ha'.le
    · exact (div_le_one ha').2 (by linarith)
    · exact div_nonneg (by linarith) hb'.le
    · exact (div_le_one hb').2 (by linarith)
    · rw [boxMap_apply]
      apply Complex.ext <;> simp [mul_div_cancel₀ _ ha'.ne', mul_div_cancel₀ _ hb'.ne']

end Boxes

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}

/-- The image of a piece is closed. -/
theorem isClosed_image_piece [T2Space S] (hd : IsEmbeddedDisc σ U g) {Q : Set ℂ} (hQ : IsPiece Q) :
    IsClosed (g '' Q) :=
  (hQ.isCompact.image_of_continuousOn ((continuousOn_disc hd).mono hQ.subset)).isClosed

/-- **A rectangle off the centre is a disc off the points met in the centre alone.** -/
theorem exists_boxChart (hd : IsEmbeddedDisc σ univ g) {P : Set S}
    (hP : g '' unitSquare ∩ P ⊆ {g squareCentre}) {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (hb₁ : 0 ≤ b₁) (hb₂ : b₂ ≤ 1)
    (hc : squareCentre ∉ Icc a₁ a₂ ×ℂ Icc b₁ b₂) :
    ∃ E : ℂ ≃ᵃ[ℝ] ℂ, 0 < LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ) ∧
      (∀ z, E z = ⟨a₁ + (a₂ - a₁) * z.re, b₁ + (b₂ - b₁) * z.im⟩) ∧
      E '' unitSquare = Icc a₁ a₂ ×ℂ Icc b₁ b₂ ∧ IsEmbeddedDisc σ Pᶜ (g ∘ E) := by
  have hdet : 0 < LinearMap.det (boxMap a₁ a₂ b₁ b₂).linear := by
    rw [det_boxMap]
    exact mul_pos (sub_pos.2 ha) (sub_pos.2 hb)
  obtain ⟨E, hE, hEdet⟩ := exists_affineEquiv _ hdet
  have hEB : (E : ℂ → ℂ) = boxMap a₁ a₂ b₁ b₂ := by
    rw [← hE]
    rfl
  have hsub := (isPiece_box ha₁ ha₂ hb₁ hb₂).subset
  have hmaps : MapsTo (boxMap a₁ a₂ b₁ b₂) unitSquare unitSquare :=
    mapsTo_iff_image_subset.2 ((image_boxMap ha hb).trans_subset hsub)
  have hd' := isEmbeddedDisc_comp_affine hd _ hdet hmaps
  refine ⟨E, hEdet, fun z => by rw [hEB, boxMap_apply], by rw [hEB, image_boxMap ha hb],
    hEB ▸ ⟨hd'.isPLMap, hd'.injOn, fun z hz hzP => hc ?_, hd'.positive⟩⟩
  have := mem_image_of_mem (boxMap a₁ a₂ b₁ b₂) hz
  rw [image_boxMap ha hb] at this
  exact hd.injOn (hsub this) (interior_subset squareCentre_mem_interior)
    (hP ⟨mem_image_of_mem g (hmaps hz), hzP⟩) ▸ this

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- **A value in an affine chart is one in the image piece**, on the legs there. -/
theorem hasValue_comp_affine_iff {G : GraphData C S} (E : ℂ ≃ᵃ[ℝ] ℂ)
    (hE : 0 < LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ)) {Q : Set ℂ} {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} :
    HasValue G (g ∘ E) Q (L.map (moveLeg E.symm))
        (c ≫ castLine (map_colour_moveLeg E.symm L).symm) ↔ HasValue G g (E '' Q) L c := by
  refine ⟨fun hv => ?_, hasValue_of_image_affine E hE⟩
  have h := hasValue_congr (hasValue_image_affine E hE hv) (L' := L)
    (by rw [List.map_map]; exact List.map_id'' (fun x => by simp [moveLeg]) L)
    c rfl ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _))
  exact (show c ≫ castLine (rfl : L.map Leg.colour = _) = c from Category.comp_id c) ▸ h

end Values

section Cuts

variable {C : Type u}
  {Q : Set ℂ} {n : ℂ} {b : ℝ} {V X W : List (Leg C)}

/-- **The order of the legs at a cut through the midpoint of its ends.** -/
theorem isCutLegs_of_midpoint (hn : n ≠ 0) {s t : ℂ}
    (hm : (1 / 2 : ℂ) * (s + t) ∈ interior Q)
    (hs : s ∈ frontier Q) (ht : t ∈ frontier Q) (hsb : (conj n * s).re = b)
    (htb : (conj n * t).re = b) (hts : (conj n * t).im < (conj n * s).im)
    (hX : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b)
    (hoff : ∀ x ∈ V ++ W, (conj n * x.point).re ≠ b)
    (hasc : X.Pairwise fun x y => (conj n * x.point).im < (conj n * y.point).im)
    (hV : ∀ x ∈ V.map Leg.point, 0 < cross (s - t) (x - t))
    (hW : ∀ x ∈ W.map Leg.point, cross (s - t) (x - t) < 0)
    (hV' : (V.map Leg.point).Pairwise fun x y =>
      0 < cross (x - (1 / 2 : ℂ) * (s + t)) (y - (1 / 2 : ℂ) * (s + t)))
    (hW' : (W.map Leg.point).Pairwise fun x y =>
      0 < cross (x - (1 / 2 : ℂ) * (s + t)) (y - (1 / 2 : ℂ) * (s + t))) :
    IsCutLegs Q n b V X W := by
  set m : ℂ := (1 / 2 : ℂ) * (s + t) with hmdef
  refine ⟨hn, hX, hoff, hasc, m, hm, s, hs, t, ht, hsb, htb, hts, ?_⟩
  set u : ℂ := s - m with hu
  have hu0 : u ≠ 0 := fun e => hs.2 (by rwa [sub_eq_zero.1 e])
  have hsq : 0 < u.re * u.re + u.im * u.im := by
    simpa [Complex.normSq_apply] using Complex.normSq_pos.2 hu0
  have him : ∀ x : ℂ, (-((x - m) / u)).im * (u.re * u.re + u.im * u.im) =
      -(cross (s - t) (x - t) / 2) := fun x => by
    have h2 : cross (s - t) (x - t) / 2 = cross u (x - m) := by
      simp [hu, hmdef, cross]; ring
    rw [h2, Complex.neg_im, Complex.div_im, Complex.normSq_apply]
    simp only [cross]
    obtain ⟨N, hN⟩ : ∃ N, u.re * u.re + u.im * u.im = N := ⟨_, rfl⟩
    rw [hN] at hsq ⊢
    field_simp [hsq.ne']
  have hcr : ∀ x y : ℂ, cross (-((x - m) / u)) (-((y - m) / u)) =
      cross (x - m) (y - m) / (u.re * u.re + u.im * u.im) := fun x y => by
    simp only [cross, Complex.neg_re, Complex.neg_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
    obtain ⟨N, hN⟩ : ∃ N, u.re * u.re + u.im * u.im = N := ⟨_, rfl⟩
    rw [hN] at hsq ⊢
    field_simp [hsq.ne']
    rw [← hN]
    ring
  have key : -((t - m) / u) = ((1 : ℝ) : ℂ) := by
    rw [show t - m = -u by rw [hu, hmdef]; ring, neg_div, neg_neg, div_self hu0,
      Complex.ofReal_one]
  have hVi : ∀ x ∈ V.map Leg.point, (-((x - m) / u)).im < 0 := fun x hx => by
    have := him x
    nlinarith [hV x hx]
  have hWi : ∀ x ∈ W.map Leg.point, 0 < (-((x - m) / u)).im := fun x hx => by
    have := him x
    nlinarith [hW x hx]
  have ht0 : Complex.arg (-((t - m) / u)) = 0 := by
    rw [key, Complex.arg_ofReal_of_nonneg zero_le_one]
  have hpos : ∀ x ∈ W.map Leg.point, 0 < Complex.arg (-((x - m) / u)) := fun x hx =>
    (Complex.arg_nonneg_iff.2 (hWi x hx).le).lt_of_ne fun e =>
      (hWi x hx).ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  rw [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons, ht0]
  refine ⟨List.pairwise_map.2 (hV'.imp_of_mem fun {x y} hx hy h => ?_),
    ⟨List.forall_mem_map.2 hpos, List.pairwise_map.2 (hW'.imp_of_mem fun {x y} hx hy h => ?_)⟩,
    List.forall_mem_map.2 fun x hx y hy => ?_⟩
  · exact (arg_lt_arg_iff_cross (.inr ⟨hVi x hx, hVi y hy⟩)).2 (hcr x y ▸ div_pos h hsq)
  · exact (arg_lt_arg_iff_cross (.inl ⟨hWi x hx, hWi y hy⟩)).2 (hcr x y ▸ div_pos h hsq)
  · have hx' := Complex.arg_neg_iff.2 (hVi x hx)
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx'
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      exact hx'.trans (hpos w hw)

end Cuts

end BordismPresentation.StringNets
