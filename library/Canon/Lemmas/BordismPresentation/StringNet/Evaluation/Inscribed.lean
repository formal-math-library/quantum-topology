import Canon.Lemmas.BordismPresentation.StringNet.Chain.ConeMap
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reparam
import Canon.Lemmas.BordismPresentation.StringNet.Normal.RimChange

/-!
# Polygons inscribed in a convex piece

Finitely many frontier points of a convex piece of the plane, some given ones among them, are the
corners of a polygon, and a positive piecewise-linear homeomorphism of the plane carries the square
to this polygon. It can be chosen to carry the centre to a given inner point, rays to rays and the
vertical line through the centre to a given line.

## Main definitions

* `BordismPresentation.StringNets.IsPositivePL`: positive piecewise-linear homeomorphisms.

## Main results

* `BordismPresentation.StringNets.exists_inscribed`: the coordinates of an inscribed polygon.
-/

namespace BordismPresentation.StringNets

open Set Topology
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate Manifold

/-- A homeomorphism of the plane that at each point equals one of finitely many affine maps of
positive determinant. -/
def IsPositivePL (F : ℂ ≃ₜ ℂ) : Prop :=
  ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧ ∀ x, ∃ a ∈ A, F x = a x

namespace IsPositivePL

variable {F G : ℂ ≃ₜ ℂ}

theorem trans (hF : IsPositivePL F) (hG : IsPositivePL G) : IsPositivePL (F.trans G) := by
  classical
  obtain ⟨A, hA, hFA⟩ := hF
  obtain ⟨B, hB, hGB⟩ := hG
  refine ⟨Finset.image₂ (fun b a => b.comp a) B A, fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc
    rw [AffineMap.comp_linear, LinearMap.det_comp]
    exact mul_pos (hB b hb) (hA a ha)
  · obtain ⟨a, ha, ea⟩ := hFA x
    obtain ⟨b, hb, eb⟩ := hGB (F x)
    exact ⟨_, Finset.mem_image₂_of_mem hb ha, eb.trans (congrArg b ea)⟩

theorem symm (hF : IsPositivePL F) : IsPositivePL F.symm := by
  classical
  obtain ⟨A, hA, hFA⟩ := hF
  choose! b hbz hb using fun a (ha : a ∈ A) => exists_affine_inverse (hA a ha)
  refine ⟨A.image b, fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    exact hb a ha
  · obtain ⟨a, ha, ea⟩ := hFA (F.symm x)
    refine ⟨b a, Finset.mem_image_of_mem b ha, ?_⟩
    rw [F.apply_symm_apply] at ea
    exact (hbz a ha _).symm.trans (congrArg (b a) ea.symm)

theorem of_affine (A : ℂ ≃ᵃ[ℝ] ℂ) (hA : 0 < LinearMap.det (A.linear : ℂ →ₗ[ℝ] ℂ)) :
    IsPositivePL (AffineEquiv.toContinuousAffineEquiv A).toHomeomorph :=
  ⟨{(A : ℂ →ᵃ[ℝ] ℂ)}, by simpa using hA, fun x => ⟨A, by simp, rfl⟩⟩

theorem selection (hF : IsPositivePL F) (w : ℂ) :
    PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) F w :=
  let ⟨A, hA, h⟩ := hF
  ⟨univ, Filter.univ_mem, A, by simpa using hA, fun y _ => h y⟩

end IsPositivePL

variable {ι : Type*} {s : Set ι} {next : ι → ι} {pos pos' : ι → ℂ} {o c n : ℂ} {Q : Set ℂ}

/-- Two steps from an inner point towards points of a convex set, together less than the whole way,
end inside. -/
theorem add_smul_mem_interior (hQ : Convex ℝ Q) (hc : c ∈ interior Q) {p q : ℂ}
    (hp : p ∈ closure Q) (hq : q ∈ closure Q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) : c + a • (p - c) + b • (q - c) ∈ interior Q := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    simpa using hc
  have := hQ.combo_interior_closure_mem_interior hc
    (hQ.closure hp hq (div_nonneg ha h.le) (div_nonneg hb h.le)
      (by rw [← add_div, div_self h.ne'])) (sub_pos.2 hab) h.le (by ring)
  convert this using 1
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
  module

/-- **A polygon spread radially onto the frontier of a convex set** is a polygon again. -/
theorem IsPolygon.of_frontier (h : IsPolygon s next pos) (ho : o ∈ openPolygon s next pos)
    (hQ : Convex ℝ Q) (hc : c ∈ interior Q) {l : ℂ →ₗ[ℝ] ℂ} (hl : 0 < LinearMap.det l)
    (hpos : ∀ i ∈ s, pos' i ∈ frontier Q ∧ ∃ r : ℝ, 0 < r ∧ pos' i = c + r • l (pos i - o)) :
    IsPolygon s next pos' ∧ c ∈ openPolygon s next pos' := by
  choose! hfr r hr hpos using hpos
  have hsub : ∀ i ∈ s, pos' i - c = r i • l (pos i - o) := fun i hi => by rw [hpos i hi]; abel
  have hopen : ∀ i ∈ s, 0 < sideHeight next pos' i c := fun i hi => by
    rw [← cross_sector, hsub i hi, hsub _ (h.mapsTo hi), cross_smul_left, cross_smul_right,
      cross_map, cross_sector]
    have := ho i hi
    have := hr i hi
    have := hr _ (h.mapsTo hi)
    positivity
  have hheight : ∀ i, ∀ a b : ℝ,
      sideHeight next pos' i (c + a • (pos' i - c) + b • (pos' (next i) - c)) =
        (1 - a - b) * sideHeight next pos' i c := by
    intro i a b
    simp only [sideHeight, cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hinj : Function.Injective l :=
    ((l.equivOfDetNeZero hl.ne').injective : _)
  refine ⟨⟨h.finite, h.nonempty, h.mapsTo, h.injOn_next, fun i hi j hj e => ?_, fun i hi j hj => ?_,
    fun i hi => ?_⟩, hopen⟩
  · refine (h.ray_unique ho hi hj (left_mem_Ico.2 one_pos) (left_mem_Ico.2 one_pos) (hr i hi)
      (hr j hj) ?_).1
    rw [sidePoint_zero, sidePoint_zero]
    refine hinj ?_
    rw [map_smul, map_smul, ← hsub i hi, ← hsub j hj, e]
  · by_contra! hlt
    have hi' := h.mapsTo hi
    obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, pos j = o + a • (pos i - o) + b • (pos (next i) - o) :=
      ⟨_, _, (eq_add_sector (ho i hi).ne' _).trans (sectorMap_apply i _)⟩
    have e : pos' j = c + (r j * a / r i) • (pos' i - c) +
        (r j * b / r (next i)) • (pos' (next i) - c) := by
      rw [hpos j hj, hab, hsub i hi, hsub _ hi', smul_smul, smul_smul,
        div_mul_cancel₀ _ (hr i hi).ne', div_mul_cancel₀ _ (hr _ hi').ne']
      simp only [add_sub_cancel_left, add_assoc, map_add, map_smul, smul_add, smul_smul]
    set α := r j * a / r i
    set β := r j * b / r (next i)
    have hsum : 1 < α + β := by
      have h1 := hlt
      rw [e, hheight] at h1
      by_contra! h2
      exact (mul_nonneg (by linarith) (hopen i hi).le).not_gt h1
    -- a corner inside the triangle of the two others would be an inner point
    have hin : ∀ {x y z : ℂ} {u w : ℝ}, w < 0 → 1 < u + w → x ∈ frontier Q → y ∈ frontier Q →
        y = c + u • (z - c) + w • (x - c) → z ∈ interior Q := by
      intro x y z u w hw huw hx hy e
      have hu : 0 < u := by linarith
      have := add_smul_mem_interior hQ hc hy.1 hx.1 (a := 1 / u) (b := -w / u)
        (one_div_pos.2 hu).le (div_nonneg (by linarith) hu.le)
        (by rw [← add_div, div_lt_one hu]; linarith)
      convert this using 1
      rw [e]
      match_scalars <;> field_simp <;> ring
    rcases lt_or_ge a 0 with ha | ha
    · exact (hfr _ hi').2 (hin (u := β) (w := α)
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hr j hj) ha) (hr i hi))
        (by rwa [add_comm]) (hfr i hi) (hfr j hj) (by rw [e]; abel))
    rcases lt_or_ge b 0 with hb | hb
    · exact (hfr _ hi).2 (hin (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hr j hj) hb)
        (hr _ hi')) hsum (hfr _ hi') (hfr j hj) e)
    -- no corner lies in the sector but its two
    obtain rfl | rfl : j = i ∨ j = next i := by
      rcases ha.eq_or_lt with rfl | ha
      · exact .inr (h.ray_unique ho hj hi' (left_mem_Ico.2 one_pos) (left_mem_Ico.2 one_pos)
          (l := 1) (m := b) one_pos (hb.lt_of_ne' fun hb => by simp [α, β, hb] at hsum; linarith)
          (by rw [sidePoint_zero, sidePoint_zero, hab]; module)).1
      · have h0 : 0 < a + b := by linarith
        exact .inl (h.ray_unique ho hj hi (left_mem_Ico.2 one_pos)
          (u := b / (a + b)) ⟨div_nonneg hb h0.le, (div_lt_one h0).2 (by linarith)⟩
          (l := 1) (m := a + b) one_pos h0
          (by
            rw [sidePoint_zero, sidePoint_eq, hab]
            match_scalars <;> field_simp <;> ring)).1
    · simp [sideHeight_pos] at hlt
    · simp [sideHeight_pos_next] at hlt
  · by_contra! hall
    have hneg : ∀ j ∈ s, cross (pos' (next i) - pos' i) (l (pos j - o)) < 0 := fun j hj => by
      have h1 := hall j hj
      have h2 := hopen i hi
      have h3 : cross (pos' (next i) - pos' i) (pos' j - c) =
          sideHeight next pos' i (pos' j) - sideHeight next pos' i c := by
        simp only [sideHeight, cross, Complex.sub_re, Complex.sub_im]; ring
      rw [hsub j hj, cross_smul_right] at h3
      by_contra! h4
      nlinarith [mul_nonneg (hr j hj).le h4]
    obtain ⟨k, hk, hz⟩ := h.exists_inSector ho (o - (pos i - o))
    obtain ⟨a, b, ha, hb, e⟩ := (inSector_iff ho hk).1 hz
    have e' : -(l (pos i - o)) = a • l (pos k - o) + b • l (pos (next k) - o) := by
      rw [← map_neg, ← map_smul, ← map_smul, ← map_add]
      congr 1
      linear_combination e
    have h1 := congrArg (cross (pos' (next i) - pos' i)) e'
    rw [cross_add_right, cross_smul_right, cross_smul_right, ← neg_one_smul ℝ,
      cross_smul_right] at h1
    nlinarith [hneg i hi, mul_nonneg ha (neg_nonneg.2 (hneg k hk).le),
      mul_nonneg hb (neg_nonneg.2 (hneg _ (h.mapsTo hk)).le)]

/-- A polygon is the convex hull of its corners. -/
theorem IsPolygon.polygon_eq_convexHull (h : IsPolygon s next pos) :
    polygon s next pos = convexHull ℝ (pos '' s) := by
  refine subset_antisymm (h.polygon_subset_of_convex (convex_convexHull ℝ _) fun i hi =>
    subset_convexHull ℝ _ (mem_image_of_mem pos hi)) (convexHull_min ?_ ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact h.pos_mem hi
  · intro x hx y hy a b ha hb hab i hi
    rw [← eq_sub_iff_add_eq] at hab
    rw [hab, ← AffineMap.lineMap_apply_module, sideHeight_lineMap, ← hab]
    exact add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))

/-- Every ray from an inner point meets the frontier of a piece. -/
theorem exists_smul_mem_frontier (hQ : IsPiece Q) (hc : c ∈ interior Q) {d : ℂ} (hd : d ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ c + r • d ∈ frontier Q := by
  obtain ⟨s, hs, -, -, hsb, -, -, hlt⟩ :=
    exists_lineEnds hQ (n := -Complex.I * d) (mul_ne_zero (by simp) hd) hc rfl
  obtain ⟨r, hr⟩ := exists_eq_smul_of_cross_eq_zero (u := d) (v := s - c) hd (by
    simp [cross] at hsb ⊢; linarith)
  refine ⟨r, ?_, by rwa [← hr, add_sub_cancel]⟩
  obtain rfl : s = c + r • d := by rw [← hr, add_sub_cancel]
  have := Complex.normSq_pos.2 hd
  simp [Complex.normSq_apply] at hlt this
  nlinarith

/-- The times of a finite set in their cyclic order. -/
theorem exists_nextTime {T : Set ℝ} (hT : T.Finite) (hTI : T ⊆ Ico 0 1) (h0 : (0 : ℝ) ∈ T) :
    ∃ next u : ℝ → ℝ, MapsTo next T T ∧ InjOn next T ∧ ∀ x ∈ T, x < u x ∧ u x ≤ 1 ∧
      rim (next x) = rim (u x) ∧ ∀ y ∈ T, x < y → u x ≤ y := by
  classical
  have hstep : ∀ x ∈ T, ∃ u, x < u ∧ u ≤ 1 ∧ (u ∈ T ∨ u = 1) ∧ ∀ y ∈ T, x < y → u ≤ y := by
    intro x hx
    by_cases h : {y | y ∈ T ∧ x < y}.Nonempty
    · obtain ⟨u, hu, hmin⟩ := Set.exists_min_image _ id (hT.subset fun y hy => hy.1) h
      exact ⟨u, hu.2, (hTI hu.1).2.le, .inl hu.1, fun y hy hxy => hmin y ⟨hy, hxy⟩⟩
    · exact ⟨1, (hTI hx).2, le_rfl, .inr rfl, fun y hy hxy => absurd ⟨y, hy, hxy⟩ h⟩
  choose! u hxu hu1 hu hmin using hstep
  refine ⟨fun x => if u x = 1 then 0 else u x, u, fun x hx => ?_, fun x hx y hy e => ?_,
    fun x hx => ⟨hxu x hx, hu1 x hx, ?_, hmin x hx⟩⟩
  · dsimp only
    split_ifs with h
    exacts [h0, (hu x hx).resolve_right h]
  · have key : ∀ x ∈ T, ∀ y ∈ T, x < y →
        (if u x = 1 then 0 else u x) ≠ if u y = 1 then 0 else u y := fun x hx y hy hxy => by
      have h1 := hmin x hx y hy hxy
      have h2 := hxu y hy
      have h3 := (hTI hy).2
      have h4 := hxu x hx
      have h5 := (hTI hx).1
      rw [if_neg (by linarith)]
      split_ifs <;> linarith
    rcases lt_trichotomy x y with h | h | h
    exacts [absurd e (key x hx y hy h), h, absurd e.symm (key y hy x hx h)]
  · dsimp only
    split_ifs with h
    · rw [h]; norm_num [rim]
    · rfl

/-- **Coordinates of an inscribed polygon.** Finitely many frontier points of a piece, certain ones
among them, are the corners of the image of the square under a positive piecewise-linear
homeomorphism that carries the centre to a given inner point, rays from it to rays, and the two
sides of the vertical line through it to those of a given line. -/
theorem exists_inscribed (hQ : IsPiece Q) (hc : c ∈ interior Q) (hn : n ≠ 0) :
    ∃ R ⊆ frontier Q, R.Finite ∧ ∀ F ⊆ frontier Q, F.Finite → R ⊆ F →
      ∃ B : ℂ ≃ₜ ℂ, IsPositivePL B ∧ B '' unitSquare = convexHull ℝ F ∧
        (∀ r : ℝ, 0 ≤ r → ∀ z,
          B (squareCentre + r • (z - squareCentre)) = c + r • (B z - c)) ∧
        (∀ z, (z.re ≤ 1 / 2 ↔ (conj n * B z).re ≤ (conj n * c).re) ∧
          (1 / 2 ≤ z.re ↔ (conj n * c).re ≤ (conj n * B z).re)) ∧
        (conj n * B ⟨1 / 2, 0⟩).im < (conj n * c).im ∧
        (conj n * c).im < (conj n * B ⟨1 / 2, 1⟩).im := by
  classical
  have hcen : squareCentre ∈ interior unitSquare := squareCentre_mem_interior
  have hne : ∀ t ∈ Ico (0 : ℝ) 1, n * (rim t - squareCentre) ≠ 0 := fun t ht =>
    mul_ne_zero hn (sub_ne_zero.2 fun e => (rim_mem_frontier (Ico_subset_Icc_self ht)).2 (e ▸ hcen))
  choose! r hr hfr using fun t (ht : t ∈ Ico (0 : ℝ) 1) => exists_smul_mem_frontier hQ hc (hne t ht)
  set P : ℝ → ℂ := fun t => c + r t • (n * (rim t - squareCentre)) with hP
  have hsub : ∀ t, P t - c = r t • (n * (rim t - squareCentre)) := fun t => add_sub_cancel_left _ _
  have hinj : InjOn P (Ico 0 1) := fun s hs t ht e => by
    refine rim_injOn hs ht (eq_of_sameRay isPiece_unitSquare.convex hcen
      (rim_mem_frontier (Ico_subset_Icc_self hs)) (rim_mem_frontier (Ico_subset_Icc_self ht)) ?_)
    have h := congrArg (· - c) e
    simp only [hsub] at h
    rw [← mul_smul_comm, ← mul_smul_comm, mul_right_inj' hn] at h
    exact .inr (.inr ⟨r s, r t, hr s hs, hr t ht, h⟩)
  have hsurj : ∀ f ∈ frontier Q, ∃ t ∈ Ico (0 : ℝ) 1, P t = f := fun f hf => by
    have hfc : f - c ≠ 0 := sub_ne_zero.2 fun e => hf.2 (e ▸ hc)
    obtain ⟨q, hq, hqf⟩ := exists_smul_mem_frontier isPiece_unitSquare hcen
      (div_ne_zero hfc hn)
    obtain ⟨t, ht, e⟩ := exists_rim_eq (frontier_unitSquare_subset hqf)
    refine ⟨t, ht, eq_of_sameRay hQ.convex hc (hfr t ht) hf ?_⟩
    rw [hsub, e, add_sub_cancel_left, mul_smul_comm, mul_div_cancel₀ _ hn, smul_smul]
    exact SameRay.sameRay_nonneg_smul_left _ (mul_pos (hr t ht) hq).le
  set M : Set ℝ := {0, 1 / 8, 1 / 4, 1 / 2, 5 / 8, 3 / 4} with hM
  have hMI : M ⊆ Ico 0 1 := by
    rintro t (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  refine ⟨P '' M, image_subset_iff.2 fun t ht => hfr t (hMI ht), (Set.toFinite M).image P,
    fun F hF hFfin hR => ?_⟩
  set T : Set ℝ := Ico 0 1 ∩ P ⁻¹' F with hT
  have hTI : T ⊆ Ico 0 1 := inter_subset_left
  have hTfin : T.Finite := Set.Finite.of_finite_image
    (hFfin.subset (image_subset_iff.2 inter_subset_right)) (hinj.mono hTI)
  have hmark : M ⊆ T := fun t ht => ⟨hMI ht, hR (mem_image_of_mem P ht)⟩
  have hPT : P '' T = F := subset_antisymm (image_subset_iff.2 inter_subset_right) fun f hf =>
    let ⟨t, ht, e⟩ := hsurj f (hF hf)
    ⟨t, ⟨ht, by rwa [mem_preimage, e]⟩, e⟩
  obtain ⟨next, u, hmaps, hnext, hu⟩ := exists_nextTime hTfin hTI (hmark (by simp [hM]))
  have hquarter : ∀ m : Fin 4, (m.1 : ℝ) / 4 ∈ T := fun m => hmark (by
    fin_cases m <;> norm_num [hM])
  obtain ⟨hpol, hpolc, hpolo⟩ := isPolygon_of_rim (pos := rim) hTfin hmaps hnext
    (rim_injOn.mono hTI) (fun x hx => by
      obtain ⟨m, hm⟩ := exists_quarter (hTI hx)
      obtain ⟨hxu, hu1, hru, hmin⟩ := hu x hx
      refine ⟨m, x, u x, hm.1, hxu, ?_, rfl, hru⟩
      by_cases h : m.1 + 1 < 4
      · exact hmin _ (by simpa using hquarter ⟨m.1 + 1, h⟩) hm.2
      · have : (m.1 : ℝ) + 1 = 4 := by exact_mod_cast (show m.1 + 1 = 4 by omega)
        rw [this]; linarith) fun m => ⟨_, hquarter m, rfl⟩
  have ho : squareCentre ∈ openPolygon T next rim := by
    rwa [hpolo, ← interior_unitSquare]
  obtain ⟨hpol', hc'⟩ := hpol.of_frontier (l := LinearMap.mulLeft ℝ n) (pos' := P) ho hQ.convex hc
    (by rw [det_eq_cross]; simpa [cross, Complex.normSq_apply] using Complex.normSq_pos.2 hn)
    fun t ht => ⟨hfr t (hTI ht), r t, hr t (hTI ht), rfl⟩
  set κ := coneMap T next rim squareCentre P c with hκ
  have hinv' := hpol'.coneMap_coneMap hc' ho hpol
  let B : ℂ ≃ₜ ℂ := ⟨⟨κ, _, hpol.coneMap_coneMap ho hc' hpol', hinv'⟩,
    hpol.continuous_coneMap ho, hpol'.continuous_coneMap hc'⟩
  have hsec : ∀ z, ∃ x ∈ T, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      z = squareCentre + a • (rim x - squareCentre) + b • (rim (next x) - squareCentre) := fun z =>
    let ⟨x, hx, h⟩ := hpol.exists_inSector ho z
    ⟨x, hx, (IsPolygon.inSector_iff ho hx).1 h⟩
  have hval : ∀ x ∈ T, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      κ (squareCentre + a • (rim x - squareCentre) + b • (rim (next x) - squareCentre)) =
        c + a • (P x - c) + b • (P (next x) - c) := fun x hx a b ha hb =>
    hpol.coneMap_combination ho hx ha hb
  have hnn := Complex.normSq_pos.2 hn
  have hline : ∀ t, conj n * (P t - c) = (r t * Complex.normSq n) • (rim t - squareCentre) :=
    fun t => by
      rw [hsub, mul_smul_comm, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, mul_smul,
        Complex.real_smul (x := Complex.normSq n)]
  have hend : ∀ t ∈ T, κ (rim t) = P t := fun t ht => by
    simpa using hval t ht 1 0 zero_le_one le_rfl
  refine ⟨B, ⟨hTfin.toFinset.image (sectorMap next rim squareCentre P c), fun a ha => ?_,
    fun z => ?_⟩, ?_, fun q hq z => ?_, fun z => ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    exact IsPolygon.det_sectorMap_pos ho hc' (hTfin.mem_toFinset.1 hx)
  · obtain ⟨x, hx, e⟩ := hpol.exists_coneMap_eq (pos' := P) (c' := c) ho z
    exact ⟨_, Finset.mem_image_of_mem _ (hTfin.mem_toFinset.2 hx), e⟩
  · rw [← hPT, ← hpol'.polygon_eq_convexHull, ← hpolc]
    ext w
    have h := (hpol.coneMap_mem_iff ho hc' hpol' (coneMap T next P c rim squareCentre w)).1
    rw [hinv'] at h
    refine ⟨?_, fun hw => ⟨_, h.1 hw, hinv' w⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact (hpol.coneMap_mem_iff ho hc' hpol' z).1.2 hz
  · obtain ⟨x, hx, a, b, ha, hb, rfl⟩ := hsec z
    have e := hval x hx (q * a) (q * b) (mul_nonneg hq ha) (mul_nonneg hq hb)
    change κ _ = c + q • (κ _ - c)
    rw [hval x hx a b ha hb, add_assoc, add_sub_cancel_left, smul_add, smul_smul, smul_smul,
      ← add_assoc, e]
    module
  · obtain ⟨x, hx, a, b, ha, hb, rfl⟩ := hsec z
    obtain ⟨hxu, -, hru, hmin⟩ := hu x hx
    have hright : ∀ t : ℝ, 1 / 8 ≤ t → t ≤ 5 / 8 → 0 ≤ (rim t - squareCentre).re := fun t h h' => by
      simp only [rim]; split_ifs <;> simp <;> linarith
    have hleft : ∀ t : ℝ, t ≤ 1 / 8 ∨ 5 / 8 ≤ t → (rim t - squareCentre).re ≤ 0 := fun t h => by
      simp only [rim]; split_ifs <;> simp <;> rcases h with h | h <;> linarith
    have hside : (0 ≤ (rim x - squareCentre).re ∧ 0 ≤ (rim (next x) - squareCentre).re) ∨
        ((rim x - squareCentre).re ≤ 0 ∧ (rim (next x) - squareCentre).re ≤ 0) := by
      rw [hru]
      rcases lt_or_ge x (1 / 8) with h | h
      · exact .inr ⟨hleft x (.inl h.le), hleft _ (.inl (hmin _ (hmark (by simp [hM])) h))⟩
      rcases lt_or_ge x (5 / 8) with h' | h'
      · exact .inl ⟨hright x h h'.le,
          hright _ (h.trans hxu.le) (hmin _ (hmark (by simp [hM])) h')⟩
      · exact .inr ⟨hleft x (.inr h'), hleft _ (.inr (h'.trans hxu.le))⟩
    change (_ ↔ (conj n * κ _).re ≤ _) ∧ (_ ↔ _ ≤ (conj n * κ _).re)
    have h1 := congrArg Complex.re (hline x)
    have h2 := congrArg Complex.re (hline (next x))
    have hρ := mul_pos (hr x (hTI hx)) hnn
    have hρ' := mul_pos (hr _ (hTI (hmaps hx))) hnn
    rw [Complex.smul_re, smul_eq_mul] at h1 h2
    have e : (conj n * (c + a • (P x - c) + b • (P (next x) - c))).re = (conj n * c).re +
        a * (conj n * (P x - c)).re + b * (conj n * (P (next x) - c)).re := by
      simp only [mul_add, mul_smul_comm, Complex.add_re, Complex.smul_re, smul_eq_mul]
    rw [hval x hx a b ha hb, e, h1, h2, Complex.add_re, Complex.add_re, Complex.smul_re,
      Complex.smul_re, smul_eq_mul, smul_eq_mul]
    have hsign : ∀ {p q : ℝ}, (0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ q ≤ 0) →
        (p + q ≤ 0 ↔ r x * Complex.normSq n * p + r (next x) * Complex.normSq n * q ≤ 0) ∧
        (0 ≤ p + q ↔ 0 ≤ r x * Complex.normSq n * p + r (next x) * Complex.normSq n * q) := by
      have hpos : ∀ {p q ρ ρ' : ℝ}, 0 < ρ → 0 < ρ' → 0 ≤ p → 0 ≤ q →
          (p + q ≤ 0 ↔ ρ * p + ρ' * q ≤ 0) := fun {p q ρ ρ'} hρ hρ' hp hq => by
        constructor <;> intro h
        · rw [show p = 0 by linarith, show q = 0 by linarith]; simp
        · have := mul_nonneg hρ.le hp
          have := mul_nonneg hρ'.le hq
          exact add_nonpos (le_of_mul_le_mul_left (by linarith) hρ)
            (le_of_mul_le_mul_left (by linarith) hρ')
      rintro p q (⟨hp, hq⟩ | ⟨hp, hq⟩)
      · exact ⟨hpos hρ hρ' hp hq, iff_of_true (add_nonneg hp hq)
          (add_nonneg (mul_nonneg hρ.le hp) (mul_nonneg hρ'.le hq))⟩
      · refine ⟨iff_of_true (add_nonpos hp hq) (add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hρ.le hp) (mul_nonpos_of_nonneg_of_nonpos hρ'.le hq)), ?_⟩
        have := hpos hρ hρ' (neg_nonneg.2 hp) (neg_nonneg.2 hq)
        constructor <;> intro h
        · linarith [this.1 (by linarith)]
        · linarith [this.2 (by linarith)]
    have h := hsign (p := a * (rim x - squareCentre).re) (q := b * (rim (next x) - squareCentre).re)
      (hside.imp (fun h => ⟨mul_nonneg ha h.1, mul_nonneg hb h.2⟩) fun h =>
        ⟨mul_nonpos_of_nonneg_of_nonpos ha h.1, mul_nonpos_of_nonneg_of_nonpos hb h.2⟩)
    constructor
    · rw [show (squareCentre.re : ℝ) = 1 / 2 from rfl, add_assoc, add_le_iff_nonpos_right, h.1,
        add_assoc, add_le_iff_nonpos_right]
      ring_nf
    · rw [show (squareCentre.re : ℝ) = 1 / 2 from rfl, add_assoc, le_add_iff_nonneg_right, h.2,
        add_assoc, le_add_iff_nonneg_right]
      ring_nf
  · have h := congrArg Complex.im (hline (1 / 8))
    have := mul_pos (hr (1 / 8) (by norm_num)) hnn
    rw [mul_sub, Complex.sub_im, Complex.smul_im, Complex.sub_im (rim _),
      show rim (1 / 8) = ⟨1 / 2, 0⟩ by norm_num [rim], smul_eq_mul] at h
    change (conj n * κ _).im < _
    rw [show (⟨1 / 2, 0⟩ : ℂ) = rim (1 / 8) by norm_num [rim], hend _ (hmark (by simp [hM]))]
    dsimp only at h
    linarith
  · have h := congrArg Complex.im (hline (5 / 8))
    have := mul_pos (hr (5 / 8) (by norm_num)) hnn
    rw [mul_sub, Complex.sub_im, Complex.smul_im, Complex.sub_im (rim _),
      show rim (5 / 8) = ⟨1 / 2, 1⟩ by norm_num [rim], smul_eq_mul] at h
    change _ < (conj n * κ _).im
    rw [show (⟨1 / 2, 1⟩ : ℂ) = rim (5 / 8) by norm_num [rim], hend _ (hmark (by simp [hM]))]
    dsimp only at h
    linarith

end BordismPresentation.StringNets
