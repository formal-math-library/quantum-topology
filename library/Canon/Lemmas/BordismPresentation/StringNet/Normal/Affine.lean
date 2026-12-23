import Canon.BordismPresentation.StringNet.Value
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Twist
import Canon.Lemmas.BordismPresentation.StringNet.Value.Marks
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Values in affine coordinates

An affine change of coordinates of positive determinant in a disc carries the values in the pieces
to the values in their images.

## Main results

* `BordismPresentation.StringNets.arg_shear_lt_arg_shear`: shears keep the order of arguments.
* `BordismPresentation.StringNets.isStar_image_affine`: the transport of stars.
* `BordismPresentation.StringNets.hasValue_image_affine`: the transport of values.
* `BordismPresentation.StringNets.exists_affineEquiv`: maps of positive determinant are
  invertible.
* `BordismPresentation.StringNets.isEmbeddedDisc_comp_affine`: discs in affine coordinates.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate Manifold

universe s v u

/-- A shear with positive factor keeps the order of arguments. -/
theorem arg_shear_lt_arg_shear {p q : ℝ} (hq : 0 < q) {x y : ℂ} (h : x.arg < y.arg) :
    Complex.arg ⟨x.re + p * x.im, q * x.im⟩ < Complex.arg ⟨y.re + p * y.im, q * y.im⟩ := by
  set T : ℂ → ℂ := fun z => ⟨z.re + p * z.im, q * z.im⟩ with hT
  change (T x).arg < (T y).arg
  have neg : ∀ z : ℂ, (T z).arg < 0 ↔ z.arg < 0 := fun z => by
    rw [Complex.arg_neg_iff, Complex.arg_neg_iff]
    exact mul_neg_iff.trans ⟨fun h => h.elim (fun h => h.2) fun h => absurd h.1 hq.not_gt,
      fun h => .inl ⟨hq, h⟩⟩
  have cr : ∀ {z w : ℂ}, (0 < z.im ∧ 0 < w.im) ∨ (z.im < 0 ∧ w.im < 0) → z.arg < w.arg →
      (T z).arg < (T w).arg := fun {z w} hs hlt => by
    have hs' : (0 < (T z).im ∧ 0 < (T w).im) ∨ ((T z).im < 0 ∧ (T w).im < 0) := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨mul_pos hq h1, mul_pos hq h2⟩
      · exact .inr ⟨mul_neg_of_pos_of_neg hq h1, mul_neg_of_pos_of_neg hq h2⟩
    rw [arg_lt_arg_iff_cross hs']
    have := (arg_lt_arg_iff_cross hs).1 hlt
    have e : cross (T z) (T w) = q * cross z w := by simp [T, cross]; ring
    rw [e]
    positivity
  by_cases hy : y.im < 0
  · have hx : x.im < 0 := Complex.arg_neg_iff.1 (h.trans (Complex.arg_neg_iff.2 hy))
    exact cr (.inr ⟨hx, hy⟩) h
  by_cases hx : x.im < 0
  · exact ((neg x).2 (Complex.arg_neg_iff.2 hx)).trans_le (Complex.arg_nonneg_iff.2
      (mul_nonneg hq.le (not_lt.1 hy)))
  rcases (not_lt.1 hy).lt_or_eq with hy' | hy'
  · rcases (not_lt.1 hx).lt_or_eq with hx' | hx'
    · exact cr (.inl ⟨hx', hy'⟩) h
    · have hTx : T x = x := Complex.ext (by simp [T, ← hx']) (by simp [T, ← hx'])
      have hxr : 0 ≤ x.re := by
        by_contra hc
        rw [Complex.arg_eq_pi_iff.2 ⟨not_le.1 hc, hx'.symm⟩] at h
        exact (Complex.arg_le_pi y).not_gt h
      rw [hTx, Complex.arg_eq_zero_iff.2 ⟨hxr, hx'.symm⟩]
      exact (Complex.arg_nonneg_iff.2 (mul_nonneg hq.le hy'.le)).lt_of_ne' fun e =>
        (mul_pos hq hy').ne' (Complex.arg_eq_zero_iff.1 e).2
  · have hTy : T y = y := Complex.ext (by simp [T, ← hy']) (by simp [T, ← hy'])
    have hy0 : 0 < y.arg := (Complex.arg_nonneg_iff.2 (not_lt.1 hx)).trans_lt h
    have hyr : y.re < 0 := by
      by_contra hc
      exact hy0.ne' (Complex.arg_eq_zero_iff.2 ⟨not_lt.1 hc, hy'.symm⟩)
    rw [hTy, Complex.arg_eq_pi_iff.2 ⟨hyr, hy'.symm⟩]
    refine (Complex.arg_le_pi _).lt_of_ne fun e => ?_
    obtain ⟨h1, h2⟩ := Complex.arg_eq_pi_iff.1 e
    have hxi : x.im = 0 := (mul_eq_zero.1 h2).resolve_left hq.ne'
    have : x.re < 0 := by simpa [T, hxi] using h1
    rw [Complex.arg_eq_pi_iff.2 ⟨this, hxi⟩] at h
    exact (Complex.arg_le_pi y).not_gt h

/-- A linear map multiplies the cross product by its determinant. -/
theorem cross_map (l : ℂ →ₗ[ℝ] ℂ) (u v : ℂ) :
    cross (l u) (l v) = LinearMap.det l * cross u v := by
  have hu : ∀ u : ℂ, l u = u.re • l 1 + u.im • l Complex.I := fun u => by
    conv_lhs => rw [show u = u.re • (1 : ℂ) + u.im • Complex.I by
      apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [det_eq_cross, hu u, hu v]
  simp only [cross, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- An affine map of positive determinant is invertible. -/
theorem exists_affineEquiv (A : ℂ →ᵃ[ℝ] ℂ) (hA : 0 < LinearMap.det A.linear) :
    ∃ B : ℂ ≃ᵃ[ℝ] ℂ, (B : ℂ →ᵃ[ℝ] ℂ) = A ∧ 0 < LinearMap.det (B.linear : ℂ →ₗ[ℝ] ℂ) := by
  have hl : Function.Bijective A.linear :=
    ((A.linear.equivOfDetNeZero hA.ne').bijective : _)
  exact ⟨AffineEquiv.ofBijective ((AffineMap.linear_bijective_iff A).1 hl), rfl, hA⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A leg moved by a map of the plane. -/
abbrev moveLeg (A : ℂ → ℂ) (x : Leg C) : Leg C :=
  ⟨A x.point, x.colour⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem map_colour_moveLeg (A : ℂ → ℂ) (L : List (Leg C)) :
    (L.map (moveLeg A)).map Leg.colour = L.map Leg.colour := by
  simp [Function.comp_def]

variable [PivotalCategoryB C] {S : Type s}

/-- Rotating a transported value. -/
theorem rotateLine_castLine (a : C × Bool) {L L' : List (C × Bool)} (e : L = L')
    (c : 𝟙_ C ⟶ lineObj (a :: L)) (c' : 𝟙_ C ⟶ lineObj (a :: L'))
    (hc : c' = c ≫ castLine (congrArg (a :: ·) e)) :
    rotateLine a L' c' = rotateLine a L c ≫ castLine (congrArg (· ++ [a]) e) := by
  subst e hc
  simp [castLine]

/-- Composing transported values. -/
theorem glueLines_castLine {U U' X X' W W' : List (C × Bool)} (eU : U = U') (eX : X = X')
    (eW : W = W') (f : 𝟙_ C ⟶ lineObj (U ++ X)) (g : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W))
    (f' : 𝟙_ C ⟶ lineObj (U' ++ X')) (g' : 𝟙_ C ⟶ lineObj (oppositeLine X' ++ W'))
    (hf : f' = f ≫ castLine (by rw [eU, eX])) (hg : g' = g ≫ castLine (by rw [eX, eW])) :
    glueLines U' X' W' f' g' = glueLines U X W f g ≫ castLine (by rw [eU, eW]) := by
  subst eU eX eW hf hg
  simp [castLine]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- An affine bijection carries segments to segments, frontiers to frontiers and interiors to
interiors. -/
theorem affineEquiv_frontier (A : ℂ ≃ᵃ[ℝ] ℂ) (Q : Set ℂ) :
    frontier (A '' Q) = A '' frontier Q ∧ interior (A '' Q) = A '' interior Q := by
  exact ⟨((AffineEquiv.toContinuousAffineEquiv A).toHomeomorph.image_frontier Q).symm,
    ((AffineEquiv.toContinuousAffineEquiv A).toHomeomorph.image_interior Q).symm⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
theorem affineEquiv_combination (A : ℂ ≃ᵃ[ℝ] ℂ) (t : ℝ) (p q : ℂ) :
    ((1 - t : ℝ) : ℂ) * A p + (t : ℂ) * A q = A (((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q) := by
  rw [← Complex.real_smul, ← Complex.real_smul, ← Complex.real_smul, ← Complex.real_smul,
    ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
  exact ((A : ℂ →ᵃ[ℝ] ℂ).apply_lineMap p q t).symm

omit [PivotalCategoryB C] in
/-- **A star in affine coordinates is one in the image piece.** -/
theorem isStar_image_affine {G : GraphData C S} {h : ℂ → S} (A : ℂ ≃ᵃ[ℝ] ℂ) {Q : Set ℂ}
    {v : Fin G.numVertices} {m : ℂ} {q : List ℂ} (hs : G.IsStar (h ∘ A) Q v m q) :
    G.IsStar h (A '' Q) v (A m) (q.map A) := by
  obtain ⟨hm, hq, hl, hvm, hlegs, huniq, hedge⟩ := hs
  refine ⟨(affineEquiv_frontier A Q).2 ▸ mem_image_of_mem A hm, fun z hz => ?_, by simpa using hl,
    hvm, fun i a z hi hz => ?_, fun w hw => huniq w (by rwa [image_comp]), fun e t ht he => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact (affineEquiv_frontier A Q).1 ▸ mem_image_of_mem A (hq w hw)
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨ψ, h0, hm, hc, hI, hon⟩ := hlegs i a w hi hw
    exact ⟨ψ, h0, hm, hc, hI, fun t ht => by rw [affineEquiv_combination]; exact hon t ht⟩
  · obtain ⟨w, hw, hwe⟩ := hedge e t ht (by rwa [image_comp])
    rw [image_comp] at hwe
    exact ⟨A w, List.mem_map_of_mem hw, image_segment ℝ (A : ℂ →ᵃ[ℝ] ℂ) m w ▸ hwe⟩

/-- **A value in affine coordinates is one in the image piece.** -/
theorem hasValue_image_affine {G : GraphData C S} {h : ℂ → S} (A : ℂ ≃ᵃ[ℝ] ℂ)
    (hA : 0 < LinearMap.det (A.linear : ℂ →ₗ[ℝ] ℂ)) {Q : Set ℂ} {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G (h ∘ A) Q L c) :
    HasValue G h (A '' Q) (L.map (moveLeg A))
      (c ≫ castLine (map_colour_moveLeg A L).symm) := by
  have hseg : ∀ p q : ℂ, A '' segment ℝ p q = segment ℝ (A p) (A q) := fun p q =>
    image_segment ℝ (A : ℂ →ᵃ[ℝ] ℂ) p q
  have hcast : ∀ {L L' : List (Leg C)} {x : 𝟙_ C ⟶ legsObj L} (e : L = L')
      (e₁ : L.map Leg.colour = L'.map Leg.colour) {Q : Set ℂ},
      HasValue G h Q L x → HasValue G h Q L' (x ≫ castLine e₁) := by
    intro L L' x e e₁ Q hx
    subst e
    simpa [castLine] using hx
  induction hv with
  | empty hd =>
    exact hcast rfl _ (HasValue.empty (G := G) (h := h) (by rwa [← image_comp]))
  | @vertex Q L v m he hs =>
    have hs' := isStar_image_affine A hs
    rw [List.map_map, show A ∘ Leg.point = Leg.point ∘ moveLeg A from rfl, ← List.map_map] at hs'
    have := HasValue.vertex (h := h) v (A m) (he.trans (map_colour_moveLeg A L).symm) hs'
    simpa [castLine] using this
  | @strand Q e p m q φ χ hm hp hq hj h1 h2 h3 h4 h5 h6 hon hsub hdis =>
    have := HasValue.strand (G := G) (h := h) (Q := A '' Q) e (A p) (A m) (A q) φ χ
      ((affineEquiv_frontier A Q).2 ▸ mem_image_of_mem A hm)
      ((affineEquiv_frontier A Q).1 ▸ mem_image_of_mem A hp)
      ((affineEquiv_frontier A Q).1 ▸ mem_image_of_mem A hq) hj h1 h2 h3 h4 h5 h6
      (fun t ht => by rw [affineEquiv_combination, affineEquiv_combination]; exact hon t ht)
      (by rw [← hseg, ← hseg, ← image_union, ← image_comp, ← image_comp]; exact hsub)
      (by rwa [← image_comp])
    exact hcast rfl _ this
  | @rotate Q a L c _ ih =>
    have := hcast (L' := (a :: L).map (moveLeg A)) rfl rfl ih
    have h' := HasValue.rotate (a := moveLeg A a) (L := L.map (moveLeg A)) this
    refine Eq.mp ?_ (hcast (L' := (L ++ [a]).map (moveLeg A)) (by simp) (by simp) h')
    congr 1
    rw [rotateLine_castLine a.colour (L := L.map Leg.colour)
      (L' := (L.map (moveLeg A)).map Leg.colour) (map_colour_moveLeg A L).symm c _
      (by simp only [castLine, eqToHom_trans, Category.assoc])]
    simp [castLine]
  | @cut Q n b U X W L₁ L₂ c₁ c₂ e₁ e₂ hn hX hUW hord hex hv₁ hv₂ ih₁ ih₂ =>
    set l : ℂ →ₗ[ℝ] ℂ := (A.linear : ℂ →ₗ[ℝ] ℂ) with hl
    set d := LinearMap.det l with hd'
    set w := l (Complex.I * n) with hw
    have hAz : ∀ z, A z = l z + A 0 := fun z => by
      simpa [hl] using A.map_vadd 0 z
    have hw0 : w ≠ 0 := fun e => mul_ne_zero Complex.I_ne_zero hn
      (A.linear.injective (e.trans (map_zero l).symm))
    -- the side and the height in the new coordinates
    set n' : ℂ := -Complex.I * w with hn'
    set b' : ℝ := d * b + (conj n' * A 0).re with hb'
    have hre : ∀ z, (conj n' * A z).re = d * (conj n * z).re + (conj n' * A 0).re := by
      intro z
      have h1 : (conj n' * l z).re = -cross w (l z) := by
        simp [n', cross]
      rw [hAz, mul_add, Complex.add_re, h1, hw, cross_map]
      simp [cross]
      ring
    have himw : ∀ z z' : ℂ, (conj n * z).re = (conj n * z').re →
        (conj n * z).im < (conj n * z').im → (conj n' * A z).im < (conj n' * A z').im := by
      intro z z' h1 h2
      set r := ((conj n * z').im - (conj n * z).im) / Complex.normSq n with hr
      have hns := Complex.normSq_pos.2 hn
      have hz' : z' = z + r • (Complex.I * n) := by
        refine mul_left_cancel₀ (show conj n ≠ 0 by simpa using hn) ?_
        rw [mul_add, Complex.real_smul, mul_left_comm (conj n) (r : ℂ),
          mul_left_comm (conj n) Complex.I, ← Complex.normSq_eq_conj_mul_self]
        apply Complex.ext
        · simp [h1]
        · simp [hr]
          field_simp
          ring
      have hr0 : 0 < r := div_pos (by linarith) hns
      have e : conj n' * A z' = conj n' * A z + ((r * Complex.normSq w : ℝ) : ℂ) * Complex.I := by
        rw [hAz z', hAz z, hz', map_add, map_smul, ← hw, Complex.real_smul, Complex.ofReal_mul,
          Complex.normSq_eq_conj_mul_self]
        simp [n']
        ring
      rw [e]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
      have := mul_pos hr0 (Complex.normSq_pos.2 hw0)
      linarith
    have hside : ∀ z, (conj n * z).re ≤ b ↔ (conj n' * A z).re ≤ b' := fun z => by
      rw [hre, hb']
      constructor <;> intro h
      · nlinarith
      · by_contra hc
        nlinarith [not_le.1 hc]
    have hside' : ∀ z, b ≤ (conj n * z).re ↔ b' ≤ (conj n' * A z).re := fun z => by
      rw [hre, hb']
      constructor <;> intro h
      · nlinarith
      · by_contra hc
        nlinarith [not_le.1 hc]
    have hline : ∀ z, (conj n * z).re = b ↔ (conj n' * A z).re = b' := fun z => by
      rw [le_antisymm_iff, le_antisymm_iff, hside, hside']
    have hQ₁ : A '' (Q ∩ {z | (conj n * z).re ≤ b}) = A '' Q ∩ {z | (conj n' * z).re ≤ b'} := by
      rw [image_inter A.injective]
      ext z
      constructor
      · rintro ⟨h1, w, hw, rfl⟩
        exact ⟨h1, (hside w).1 hw⟩
      · rintro ⟨⟨w, hw, rfl⟩, h2⟩
        exact ⟨mem_image_of_mem A hw, w, (hside w).2 h2, rfl⟩
    have hQ₂ : A '' (Q ∩ {z | b ≤ (conj n * z).re}) = A '' Q ∩ {z | b' ≤ (conj n' * z).re} := by
      rw [image_inter A.injective]
      ext z
      constructor
      · rintro ⟨h1, w, hw, rfl⟩
        exact ⟨h1, (hside' w).1 hw⟩
      · rintro ⟨⟨w, hw, rfl⟩, h2⟩
        exact ⟨mem_image_of_mem A hw, w, (hside' w).2 h2, rfl⟩
    rw [hQ₁] at ih₁
    rw [hQ₂] at ih₂
    obtain ⟨m, hm, s, hs, t, ht, hsb, htb, hts, hkeys⟩ := hex
    have h' := HasValue.cut (G := G) (h := h) (Q := A '' Q) n' b'
      (U := U.map (moveLeg A)) (X := X.map (moveLeg A)) (W := W.map (moveLeg A))
      (by rw [e₁, List.map_append]) (by rw [e₂]; simp [Function.comp_def, List.map_reverse])
      (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hw0)
      (List.forall_mem_map.2 fun x hx =>
        ⟨(affineEquiv_frontier A Q).2 ▸ mem_image_of_mem A (hX x hx).1,
          (hline _).1 (hX x hx).2⟩)
      (by
        rw [← List.map_append]
        exact List.forall_mem_map.2 fun x hx e => hUW x hx ((hline _).2 e))
      (List.pairwise_map.2 (hord.imp_of_mem fun {x y} hx hy h =>
        himw _ _ ((hX x hx).2.trans (hX y hy).2.symm) h))
      ⟨A m, (affineEquiv_frontier A Q).2 ▸ mem_image_of_mem A hm,
        A s, (affineEquiv_frontier A Q).1 ▸ mem_image_of_mem A hs,
        A t, (affineEquiv_frontier A Q).1 ▸ mem_image_of_mem A ht, (hline s).1 hsb, (hline t).1 htb,
        himw t s (htb.trans hsb.symm) hts, by
        have hmap : (U.map (moveLeg A)).map Leg.point ++
            A t :: (W.map (moveLeg A)).map Leg.point =
            (U.map Leg.point ++ t :: W.map Leg.point).map A := by
          simp [Function.comp_def]
        rw [hmap, List.map_map, List.pairwise_map]
        refine (List.pairwise_map.1 hkeys).imp fun {x y} hxy => ?_
        have hsm : s - m ≠ 0 := sub_ne_zero.2 fun e => hs.2 (e ▸ hm)
        set p := (conj (l (s - m)) * l (Complex.I * (s - m))).re / Complex.normSq (l (s - m))
        set q := (conj (l (s - m)) * l (Complex.I * (s - m))).im / Complex.normSq (l (s - m))
        have hls : l (s - m) ≠ 0 := fun e => hsm (A.linear.injective (e.trans (map_zero l).symm))
        have hq : 0 < q := by
          refine div_pos ?_ (Complex.normSq_pos.2 hls)
          rw [← cross_eq_im]
          rw [cross_map]
          refine mul_pos hA ?_
          have := Complex.normSq_pos.2 hsm
          simp only [cross, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.normSq_apply] at this ⊢
          linarith
        have key : ∀ z, -((A z - A m) / (A s - A m)) =
            ⟨(-((z - m) / (s - m))).re + p * (-((z - m) / (s - m))).im,
              q * (-((z - m) / (s - m))).im⟩ := by
          intro z
          set x := -((z - m) / (s - m))
          have hz : z - m = -(x.re • (s - m) + x.im • (Complex.I * (s - m))) := by
            rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul,
              Complex.re_add_im, ← neg_mul, neg_neg, div_mul_cancel₀ _ hsm]
          have hpq : l (Complex.I * (s - m)) = ((⟨p, q⟩ : ℂ)) * l (s - m) := by
            have hpq' : (⟨p, q⟩ : ℂ) = conj (l (s - m)) * l (Complex.I * (s - m)) /
                (Complex.normSq (l (s - m)) : ℂ) := by
              apply Complex.ext
              · rw [Complex.div_ofReal_re]
              · rw [Complex.div_ofReal_im]
            rw [hpq', Complex.normSq_eq_conj_mul_self]
            have : conj (l (s - m)) ≠ 0 := fun e => hls (star_eq_zero.1 e)
            field_simp
          have hsub : ∀ u v, A u - A v = l (u - v) := fun u v => by
            rw [hAz u, hAz v, map_sub]; ring
          rw [hsub, hsub, hz, map_neg, neg_div, neg_neg, map_add, map_smul, map_smul, hpq]
          rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul,
              mul_div_cancel_right₀ _ hls]
          apply Complex.ext <;> simp <;> ring
        simp only [Function.comp_apply, key]
        exact arg_shear_lt_arg_shear hq hxy⟩
      ih₁ ih₂
    refine Eq.mp ?_ (hcast (L' := (U ++ W).map (moveLeg A)) (by simp) (by simp) h')
    congr 1
    rw [glueLines_castLine (U := U.map Leg.colour) (X := X.map Leg.colour)
      (W := W.map Leg.colour) (map_colour_moveLeg A U).symm (map_colour_moveLeg A X).symm
      (map_colour_moveLeg A W).symm (c₁ ≫ castLine (by simp [e₁]))
      (c₂ ≫ castLine (by simp [e₂, Function.comp_def])) _ _
      (by simp [castLine]) (by simp [castLine])]
    simp [castLine]

/-- **A value in an image piece is one in affine coordinates.** -/
theorem hasValue_of_image_affine {G : GraphData C S} {h : ℂ → S} (A : ℂ ≃ᵃ[ℝ] ℂ)
    (hA : 0 < LinearMap.det (A.linear : ℂ →ₗ[ℝ] ℂ)) {Q : Set ℂ} {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G h (A '' Q) L c) :
    HasValue G (h ∘ A) Q (L.map (moveLeg A.symm))
      (c ≫ castLine (map_colour_moveLeg A.symm L).symm) := by
  have hA' : 0 < LinearMap.det (A.symm.linear : ℂ →ₗ[ℝ] ℂ) := by
    rw [show (A.symm.linear : ℂ →ₗ[ℝ] ℂ) = (A.linear.symm : ℂ →ₗ[ℝ] ℂ) from rfl,
      LinearEquiv.det_coe_symm]
    exact inv_pos.2 hA
  have h' : (h ∘ A) ∘ A.symm = h := by
    funext z
    simp
  have := hasValue_image_affine (h := h ∘ A) A.symm hA' (L := L) (c := c) (by rwa [h'])
  rwa [← image_comp, show (A.symm : ℂ → ℂ) ∘ A = id from funext fun z => by simp, image_id] at this

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}

/-- **A disc in an affine chart of positive determinant of a part of the square.** -/
theorem isEmbeddedDisc_comp_affine (hd : IsEmbeddedDisc σ U g) (B : ℂ →ᵃ[ℝ] ℂ)
    (hB : 0 < LinearMap.det B.linear) (hsub : MapsTo B unitSquare unitSquare) :
    IsEmbeddedDisc σ U (g ∘ B) := by
  obtain ⟨E, hE, hEdet⟩ := exists_affineEquiv B hB
  have hEB : (E : ℂ → ℂ) = B := by
    rw [← hE]
    rfl
  refine isEmbeddedDisc_comp hd B.continuous_of_finiteDimensional (hEB ▸ E.injective) hsub
    (fun w hw => ?_) fun w => ⟨univ, Filter.univ_mem, {B}, fun b hb => ?_, fun y _ =>
      ⟨B, Finset.mem_singleton_self _, rfl⟩⟩
  · rw [← interior_unitSquare] at hw ⊢
    refine interior_mono hsub.image_subset ?_
    rw [← hEB, (affineEquiv_frontier E unitSquare).2]
    exact mem_image_of_mem _ hw
  · rw [Finset.mem_singleton.1 hb]
    simpa using hB

end BordismPresentation.StringNets
