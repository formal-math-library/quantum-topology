/-
Diffeomorphisms of a bicoloured interval act on a defect by inner automorphisms.
-/
import Canon.ConformalNet.Defect
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.SpatialTensor.Oriented

/-!
# Inner covariance of defects

A diffeomorphism of a bicoloured interval that is the identity near the ends is the identity near
the colour change too, so it moves a white piece and a black piece. By inner covariance of the two
nets each piece is moved by a unitary, and by strong additivity and locality the product of the two
unitaries implements the diffeomorphism on the defect.

## Main results

* `ConformalNet.BicolouredNet.IsDefect.innerCovariance`: inner covariance of a defect.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- An oriented homomorphism that preserves the order of products is a normal homomorphism. -/
private def IsOrientedHom.toNormalStarAlgHom {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {f : M.Elements →ₗ[ℂ] N.Elements} (hf : IsOrientedHom p f) (hp : p) :
    NormalStarAlgHom M.alg N.alg :=
  ⟨{ toFun := f
     map_one' := hf.map_one
     map_mul' := hf.map_mul hp
     map_zero' := f.map_zero
     map_add' := f.map_add
     commutes' := fun c => by
       have h := f.map_smul c 1
       rw [hf.map_one] at h
       rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
       exact h
     map_star' := hf.map_star }, hf.normal⟩

/-- A unitary conjugation is carried by an oriented homomorphism to a unitary conjugation, by the
image of the unitary or of its adjoint. -/
theorem IsOrientedHom.exists_conj {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ) {u : M.Elements}
    (hu : u ∈ unitary M.Elements) :
    ∃ w : M.Elements, φ w ∈ unitary N.Elements ∧
      ∀ x, φ (u * x * star u) = φ w * φ x * star (φ w) := by
  obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 hu
  by_cases hp : p
  · refine ⟨u, Unitary.mem_iff.2 ⟨?_, ?_⟩, fun x => ?_⟩
    · rw [← hφ.map_star, ← hφ.map_mul hp, h₁, hφ.map_one]
    · rw [← hφ.map_star, ← hφ.map_mul hp, h₂, hφ.map_one]
    · rw [hφ.map_mul hp, hφ.map_mul hp, hφ.map_star]
  · refine ⟨star u, Unitary.mem_iff.2 ⟨?_, ?_⟩, fun x => ?_⟩
    · rw [← hφ.map_star, star_star, ← hφ.map_mul_rev hp, h₁, hφ.map_one]
    · rw [← hφ.map_star, star_star, ← hφ.map_mul_rev hp, h₂, hφ.map_one]
    · rw [hφ.map_mul_rev hp, hφ.map_mul_rev hp, ← hφ.map_star, star_star, mul_assoc]

/-- An element that intertwines two normal homomorphisms on the images of two oriented homomorphisms
intertwines them on the algebra that these images generate. -/
theorem mul_eq_mul_of_generated {M₁ M₂ M N : VonNeumannAlgCat.{0}} {p₁ p₂ : Prop}
    {f₁ : M₁.Elements →ₗ[ℂ] M.Elements} {f₂ : M₂.Elements →ₗ[ℂ] M.Elements}
    (h₁ : IsOrientedHom p₁ f₁) (h₂ : IsOrientedHom p₂ f₂)
    (hgen : M.alg.IsGeneratedBy (range (fun x => (f₁ x).1) ∪ range fun y => (f₂ y).1))
    (φ ψ : NormalStarAlgHom M.alg N.alg) (T : N.Elements)
    (hT₁ : ∀ x, T * φ (f₁ x) = ψ (f₁ x) * T) (hT₂ : ∀ y, T * φ (f₂ y) = ψ (f₂ y) * T)
    (z : M.Elements) : T * φ z = ψ z * T := by
  refine Subtype.ext (IsNormalMap.comp_eq_comp_of_generators (hgen.2 (subset_generated _)) φ.rep
    ψ.rep φ.isNormalMap_rep ψ.isNormalMap_rep T.1 ?_ z)
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · exact ⟨f₁ x, rfl, congrArg Subtype.val (hT₁ x),
      h₁.map_star x ▸ congrArg Subtype.val (hT₁ (star x))⟩
  · exact ⟨f₂ y, rfl, congrArg Subtype.val (hT₂ y),
      h₂.map_star y ▸ congrArg Subtype.val (hT₂ (star y))⟩

namespace BicolouredNet

variable {A B : Net} {I : BiInterval} {f : BiInterval.Emb I I} {δ m : ℝ}

/-- A diffeomorphism that is the identity near the left end and near the colour change moves the
white piece between them by a unitary. -/
theorem exists_white_unitary (D : BicolouredNet A B) (hA : A.SatisfiesAxioms)
    (hf : f.toEmb.range = I.toInterval.carrier) (hδ : 0 < δ)
    (hnear : ∀ x : I.toInterval.carrier, |(x : ℝ)| < δ → (f.toFun x : ℝ) = x)
    (hend : ∀ x : I.toInterval.carrier, (x : ℝ) < I.lo + δ → (f.toFun x : ℝ) = x)
    (hδm : -δ < m) (hm : m < 0) (h : I.lo < m) :
    ∃ w : (A.alg (I.toInterval.initial h)).Elements,
      D.white (I.initialWhite h hm) w ∈ unitary (D.alg I).Elements ∧
      ∀ a, D.map f (D.white (I.initialWhite h hm) a) =
        D.white (I.initialWhite h hm) w * D.white (I.initialWhite h hm) a *
          star (D.white (I.initialWhite h hm) w) := by
  let K : Interval := I.toInterval.initial h
  let ι : BiInterval.WhiteEmb K I := I.initialWhite h hm
  let mI : I.toInterval.carrier := ⟨m, h.le, hm.le.trans I.hi_pos.le⟩
  have hfm : (f.toFun mI : ℝ) = m := hnear mI (abs_lt.2 ⟨hδm, hm.trans hδ⟩)
  let φ : Interval.Emb K K := (f.compWhite ι).toEmb.corestrict K (by
    rintro _ ⟨x, rfl⟩
    exact ⟨(f.toFun _).2.1, (Subtype.coe_le_coe.2
      (f.strictMono.monotone (show ι.toFun x ≤ mI from x.2.2))).trans_eq hfm⟩)
  have hφ : φ.range = K.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (φ x).2) fun y hy => ?_
    obtain ⟨x, hx⟩ : y ∈ f.toEmb.range := hf ▸ ⟨hy.1, hy.2.trans mI.2.2⟩
    have hxm : x ≤ mI := f.strictMono.le_iff_le.1 (Subtype.coe_le_coe.1 (by
      rw [hfm]
      exact hx.trans_le hy.2))
    exact ⟨⟨x, x.2.1, hxm⟩, hx⟩
  obtain ⟨u, hu, hux⟩ := hA.innerCovariance φ hφ ⟨min δ (m + δ), lt_min hδ (by linarith),
    fun x hx => Subtype.ext (by
      rcases hx with hx | hx
      · exact hend (ι.toFun x) (hx.trans_le (add_le_add le_rfl (min_le_left _ _)))
      · refine hnear (ι.toFun x) (abs_lt.2 ⟨?_, (ι.neg x).trans hδ⟩)
        show -δ < (x : ℝ)
        have h₂ := min_le_right δ (m + δ)
        have hx' : m - min δ (m + δ) < x := hx
        linarith)⟩
  obtain ⟨w, hw, hwx⟩ := (D.white_oriented ι).exists_conj hu
  exact ⟨w, hw, fun a => by rw [← hwx, ← hux, ← D.white_comp, ← D.map_white]; rfl⟩

/-- A diffeomorphism that is the identity near the colour change and near the right end moves the
black piece between them by a unitary. -/
theorem exists_black_unitary (D : BicolouredNet A B) (hB : B.SatisfiesAxioms)
    (hf : f.toEmb.range = I.toInterval.carrier) (hδ : 0 < δ)
    (hnear : ∀ x : I.toInterval.carrier, |(x : ℝ)| < δ → (f.toFun x : ℝ) = x)
    (hend : ∀ x : I.toInterval.carrier, I.hi - δ < (x : ℝ) → (f.toFun x : ℝ) = x)
    (hmδ : m < δ) (hm : 0 < m) (h : m < I.hi) :
    ∃ w : (B.alg (I.toInterval.final h)).Elements,
      D.black (I.finalBlack hm h) w ∈ unitary (D.alg I).Elements ∧
      ∀ a, D.map f (D.black (I.finalBlack hm h) a) =
        D.black (I.finalBlack hm h) w * D.black (I.finalBlack hm h) a *
          star (D.black (I.finalBlack hm h) w) := by
  let K : Interval := I.toInterval.final h
  let ι : BiInterval.BlackEmb K I := I.finalBlack hm h
  let mI : I.toInterval.carrier := ⟨m, I.lo_neg.le.trans hm.le, h.le⟩
  have hfm : (f.toFun mI : ℝ) = m := hnear mI (abs_lt.2 ⟨(neg_lt_zero.2 hδ).trans hm, hmδ⟩)
  let φ : Interval.Emb K K := (f.compBlack ι).toEmb.corestrict K (by
    rintro _ ⟨x, rfl⟩
    exact ⟨hfm.ge.trans (Subtype.coe_le_coe.2
      (f.strictMono.monotone (show mI ≤ ι.toFun x from x.2.1))), (f.toFun _).2.2⟩)
  have hφ : φ.range = K.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (φ x).2) fun y hy => ?_
    obtain ⟨x, hx⟩ : y ∈ f.toEmb.range := hf ▸ ⟨mI.2.1.trans hy.1, hy.2⟩
    have hxm : mI ≤ x := f.strictMono.le_iff_le.1 (Subtype.coe_le_coe.1 (by
      rw [hfm]
      exact hy.1.trans_eq hx.symm))
    exact ⟨⟨x, hxm, x.2.2⟩, hx⟩
  obtain ⟨u, hu, hux⟩ := hB.innerCovariance φ hφ ⟨min δ (δ - m), lt_min hδ (by linarith),
    fun x hx => Subtype.ext (by
      rcases hx with hx | hx
      · refine hnear (ι.toFun x) (abs_lt.2 ⟨(neg_lt_zero.2 hδ).trans (ι.pos x), ?_⟩)
        show (x : ℝ) < δ
        have h₂ := min_le_right δ (δ - m)
        have hx' : (x : ℝ) < m + min δ (δ - m) := hx
        linarith
      · exact hend (ι.toFun x) ((sub_le_sub_left (min_le_left _ _) _).trans_lt hx))⟩
  obtain ⟨w, hw, hwx⟩ := (D.black_oriented ι).exists_conj hu
  exact ⟨w, hw, fun a => by rw [← hwx, ← hux, ← D.black_comp, ← D.map_black]; rfl⟩

/-- **Inner covariance of defects.** Between nets that satisfy the axioms, a diffeomorphism of a
bicoloured interval that is the identity near the ends acts on a defect by an inner
automorphism. -/
theorem IsDefect.innerCovariance {D : BicolouredNet A B} (hD : D.IsDefect)
    (hA : A.SatisfiesAxioms) (hB : B.SatisfiesAxioms)
    (hf : f.toEmb.range = I.toInterval.carrier)
    (h : ∃ ε > (0 : ℝ), ∀ x : I.toInterval.carrier,
      (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → f.toFun x = x) :
    ∃ u ∈ unitary (D.alg I).Elements, ∀ x, D.map f x = u * x * star u := by
  obtain ⟨ε, hε, hend⟩ := h
  obtain ⟨ε', hε', hnear⟩ := f.eq_self_near
  set δ : ℝ := min (min ε ε') (min (-I.lo) I.hi) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hε hε') (lt_min (neg_pos.2 I.lo_neg) I.hi_pos)
  have h₁ : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : δ ≤ -I.lo := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ I.hi := (min_le_right _ _).trans (min_le_right _ _)
  have hnear' : ∀ x : I.toInterval.carrier, |(x : ℝ)| < δ → (f.toFun x : ℝ) = x :=
    fun x hx => hnear x (hx.trans_le h₂)
  have hlo : I.lo < -(δ / 2) := by linarith
  have hhi : δ / 2 < I.hi := by linarith
  have hneg : -(δ / 2) < 0 := by linarith
  have hpos : 0 < δ / 2 := half_pos hδ
  obtain ⟨v, hv, hvx⟩ := exists_white_unitary D hA hf hδ hnear'
    (fun x hx => congrArg Subtype.val (hend x (Or.inl (by linarith)))) (by linarith) hneg hlo
  obtain ⟨w, hw, hwx⟩ := exists_black_unitary D hB hf hδ hnear'
    (fun x hx => congrArg Subtype.val (hend x (Or.inr (by linarith)))) (by linarith) hpos hhi
  set ι := I.initialWhite hlo hneg
  set κ := I.finalBlack hpos hhi
  have hvw : ∀ a b, D.white ι a * D.black κ b = D.black κ b * D.white ι a :=
    hD.locality_white_black ι κ
  set V := D.white ι v
  set W := D.black κ w
  have hV : star V * V = 1 := Unitary.star_mul_self_of_mem hv
  have hW : star W * W = 1 := Unitary.star_mul_self_of_mem hw
  -- the middle piece, and the black piece continued by it
  let M : BiInterval := ⟨⟨-(δ / 2), δ / 2, hneg.trans hpos⟩, hneg, hpos, I.positive⟩
  let Q : BiInterval := ⟨⟨-(δ / 2), I.hi, hneg.trans I.hi_pos⟩, hneg, I.hi_pos, I.positive⟩
  let ιM : BiInterval.Emb M I := BiInterval.Emb.incl hlo.le hhi.le
  let ιQ : BiInterval.Emb Q I := BiInterval.Emb.incl hlo.le (le_refl I.hi)
  let ιMQ : BiInterval.Emb M Q := BiInterval.Emb.incl (le_refl _) hhi.le
  have hdisj : ∀ a b c : ℝ, Disjoint (interior (Icc a b)) (interior (Icc b c)) := fun a b c => by
    rw [interior_Icc, interior_Icc]
    exact disjoint_left.2 fun t h h' => lt_asymm h.2 h'.1
  have hfM : f.comp ιM = ιM := BiInterval.Emb.ext (funext fun t => Subtype.ext
    (hnear' (ιM.toFun t) (abs_lt.2 ⟨by
      show -δ < (t : ℝ)
      linarith [show -(δ / 2) ≤ (t : ℝ) from t.2.1], by
      show (t : ℝ) < δ
      linarith [show (t : ℝ) ≤ δ / 2 from t.2.2]⟩)))
  have hrM : ιM.toEmb.range = Icc (-(δ / 2)) (δ / 2) :=
    Interval.Emb.range_incl (I := M.toInterval) (J := I.toInterval) hlo.le hhi.le
  have hrι : ι.toEmb.range = Icc I.lo (-(δ / 2)) := Interval.Emb.range_incl
    (I := I.toInterval.initial hlo) (J := I.toInterval) (le_refl I.lo) (hneg.le.trans I.hi_pos.le)
  have hrκ : κ.toEmb.range = Icc (δ / 2) I.hi := Interval.Emb.range_incl
    (I := I.toInterval.final hhi) (J := I.toInterval) (I.lo_neg.le.trans hpos.le) (le_refl I.hi)
  have hMV : ∀ z, D.map ιM z * V = V * D.map ιM z := fun z => hD.locality_white ιM ι (by
    rw [hrM, hrι]
    exact (hdisj _ _ _).symm) z v
  have hMW : ∀ z, D.map ιM z * W = W * D.map ιM z := fun z => hD.locality_black ιM κ (by
    rw [hrM, hrκ]
    exact hdisj _ _ _) z w
  have middle : ∀ z, V * W * D.map ιM z = D.map f (D.map ιM z) * (V * W) := fun z => by
    rw [← D.map_comp, hfM, mul_assoc, ← hMW, ← mul_assoc, ← hMV, mul_assoc]
  have white : ∀ a, V * W * D.white ι a = D.map f (D.white ι a) * (V * W) := fun a => by
    rw [hvx, mul_assoc V W, ← hvw, mul_assoc _ (star V), ← mul_assoc (star V), hV, one_mul,
      mul_assoc]
  have black : ∀ b, V * W * D.black κ b = D.map f (D.black κ b) * (V * W) := fun b => by
    rw [hwx, hvw v w, mul_assoc _ (star W), ← mul_assoc (star W), hW, one_mul, mul_assoc W,
      hvw v b, mul_assoc]
  have right : ∀ y, V * W * D.map ιQ y = D.map f (D.map ιQ y) * (V * W) := fun y => by
    rw [← D.map_comp]
    refine mul_eq_mul_of_generated (M := D.alg Q) (D.map_oriented ιMQ)
      (D.black_oriented (Q.finalBlack hpos hhi))
      (hD.additivity_black ιMQ (Q.finalBlack hpos hhi) ?_)
      ((D.map_oriented ιQ).toNormalStarAlgHom rfl)
      ((D.map_oriented (f.comp ιQ)).toNormalStarAlgHom rfl) (V * W) (fun z => ?_) (fun b => ?_) y
    · refine Eq.trans (congrArg₂ (· ∪ ·)
        (Interval.Emb.range_incl (I := M.toInterval) (J := Q.toInterval) (le_refl _) hhi.le)
        (Interval.Emb.range_incl (I := Q.toInterval.final hhi) (J := Q.toInterval)
          (hneg.trans hpos).le (le_refl I.hi))) ?_
      exact Icc_union_Icc_eq_Icc (hneg.trans hpos).le hhi.le
    · show V * W * D.map ιQ (D.map ιMQ z) = D.map (f.comp ιQ) (D.map ιMQ z) * (V * W)
      rw [D.map_comp, ← D.map_comp ιQ]
      exact middle z
    · show V * W * D.map ιQ (D.black _ b) = D.map (f.comp ιQ) (D.black _ b) * (V * W)
      rw [D.map_comp, ← D.map_black ιQ]
      exact black b
  refine ⟨V * W, mul_mem hv hw, fun x => ?_⟩
  have key : V * W * x = D.map f x * (V * W) := by
    refine mul_eq_mul_of_generated (D.map_oriented ιQ) (D.white_oriented ι)
      (hD.additivity_white ιQ ι ?_) (NormalStarAlgHom.id (D.alg I).alg)
      ((D.map_oriented f).toNormalStarAlgHom rfl) (V * W) right white x
    refine Eq.trans (congrArg₂ (· ∪ ·) (Interval.Emb.range_incl (I := Q.toInterval)
      (J := I.toInterval) hlo.le (le_refl I.hi)) hrι) ((union_comm _ _).trans ?_)
    exact Icc_union_Icc_eq_Icc hlo.le (hneg.le.trans I.hi_pos.le)
  rw [key, mul_assoc, Unitary.mul_star_self_of_mem (mul_mem hv hw), mul_one]

end BicolouredNet

end ConformalNet
