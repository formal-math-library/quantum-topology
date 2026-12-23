/-
The cylinder on a labelled complex as an annulus in the cone.
-/
import Canon.Lemmas.DefectTQFT.Bord.BallEmbedding
import Canon.Lemmas.FurtherTheory.PointDefects.StarComplement

/-!
# The cylinder as an annulus

The part of the ball on a labelled complex outside a smaller ball around its centre is the cylinder
on the complex: the vertices of the cylinder are placed on the rays through those of the complex, so
that up to positive factors their places are the vertices of the product with an interval.

## Main result

* `DefectTQFT.StratifiedComplex.exists_annulus`
-/

open Set Topology Filter FurtherTheory.PointDefects DefectTQFT.Prebordism

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

/-- An embedding that is linear on simplices has a piecewise linear inverse. -/
theorem isAffineSelectionAt_evalAt {n c : ℕ} {L : Fin (n + 1) → Type u} {V : Type*}
    [AddCommGroup V] [Module ℝ V] {P : StratifiedComplex L c} {g : ℕ → V}
    (hg : Function.Injective (evalAt P g)) (x : P.Space) :
    PL.IsAffineSelectionAt (evalAt P g) Subtype.val x := by
  classical
  choose a ha using fun t : P.faces => exists_affine_inverse hg t.2
  let b (t : Finset ℕ) : V →ᵃ[ℝ] (ℕ → ℝ) := if h : t ∈ P.faces then a ⟨t, h⟩ else 0
  refine ⟨univ, univ_mem, P.vertexFinset.powerset.image b, fun y _ => ⟨b (P.support y.1),
    Finset.mem_image_of_mem _ (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩⟩
  rw [show b (P.support y.1) = a ⟨_, y.2.2.2.1⟩ from dif_pos _, ha _ y subset_rfl]

variable {n : ℕ} {D : DefectData.{u} n} {S : StratifiedComplex D.Label 1} {r : ℝ}

/-- The inverse of the distance from the apex of a vertex of the cylinder. -/
def annulusWeight (r : ℝ) (q : ℕ) : ℝ := (1 - r⁻¹) * (prismPlace 0 1 q).2 + r⁻¹

/-- The place of a vertex of the cylinder in the cone. -/
def annulusPlace (r : ℝ) (q : ℕ) : ℕ → ℝ := (annulusWeight r q)⁻¹ • (prismPlace 0 1 q).1

theorem annulusWeight_three_mul (v : ℕ) : annulusWeight r (3 * v) = r⁻¹ := by
  simp [annulusWeight, prismPlace]

theorem annulusWeight_three_mul_add (v : ℕ) : annulusWeight r (3 * v + 2) = 1 := by
  simp [annulusWeight, prismPlace]

section

variable (h0 : 0 < r) (h1 : r < 1)
include h0 h1

theorem annulusWeight_pos (q : ℕ) : 0 < annulusWeight r q := by
  have h2 : ((q % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : q % 3 ≤ 2)
  have h3 := (one_lt_inv₀ h0).2 h1
  simp only [annulusWeight, prismPlace]
  nlinarith

/-- The place of a point of the cylinder in terms of the point of the product with other weights. -/
theorem evalAt_annulusPlace {x y : (prism S).Space} {t : ℝ}
    (h : ∀ q, x.1 q = t * (annulusWeight r q * y.1 q)) :
    evalAt _ (annulusPlace r) x = t • (evalAt _ (prismPlace 0 1) y).1 ∧
      t * ((1 - r⁻¹) * (evalAt _ (prismPlace 0 1) y).2 + r⁻¹) = 1 := by
  constructor
  · rw [evalAt_eq_of_weights h (f := annulusPlace r) (f' := fun q => (prismPlace 0 1 q).1)
      fun q _ => smul_inv_smul₀ (annulusWeight_pos h0 h1 q).ne' _]
    simp [evalAt, Prod.fst_sum]
  · have h2 := evalAt_eq_of_weights h (f := fun _ => (1 : ℝ)) (f' := annulusWeight r)
      fun q _ => mul_one _
    have h3 : evalAt (prism S) (fun _ => (1 : ℝ)) x = 1 := by
      simpa [evalAt] using x.2.2.2.2
    have h4 : evalAt (prism S) (annulusWeight r) y =
        (1 - r⁻¹) * (evalAt _ (prismPlace 0 1) y).2 + r⁻¹ := by
      have h5 := y.2.2.2.2
      simp only [evalAt, annulusWeight, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, h5, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [h3, h4] at h2
    exact h2.symm

/-- The points of the cylinder lie on the rays through the points of the complex, at distances
between `r` and `1` from the apex. -/
theorem exists_annulus_coordinates (x : (prism S).Space) :
    ∃ (y : (prism S).Space) (z : S.Space) (s t : ℝ), t ∈ Icc r 1 ∧
      evalAt _ (prismPlace 0 1) y = (z.1, s) ∧ evalAt _ (annulusPlace r) x = t • z.1 ∧
      t * ((1 - r⁻¹) * s + r⁻¹) = 1 ∧ ∀ q, x.1 q = t * (annulusWeight r q * y.1 q) := by
  obtain ⟨y, T, hT, hy⟩ := exists_reweight (κ := fun q => (annulusWeight r q)⁻¹)
    (fun q _ => inv_pos.2 (annulusWeight_pos h0 h1 q)) x
  have hx : ∀ q, x.1 q = T⁻¹ * (annulusWeight r q * y.1 q) := fun q => by
    have := (annulusWeight_pos h0 h1 q).ne'
    rw [hy]
    field_simp
  obtain ⟨h2, h3⟩ := evalAt_annulusPlace h0 h1 hx
  obtain ⟨hz, hs⟩ := (isProduct_prism (M := S) zero_lt_one).range_eq.subset (mem_range_self y)
  refine ⟨y, ⟨_, hz⟩, _, T⁻¹, ?_, rfl, h2, h3, hx⟩
  have h4 := (one_lt_inv₀ h0).2 h1
  set s := (evalAt (prism S) (prismPlace 0 1) y).2
  have h5 : 1 ≤ (1 - r⁻¹) * s + r⁻¹ := by nlinarith [hs.2]
  have h6 : (1 - r⁻¹) * s + r⁻¹ ≤ r⁻¹ := by nlinarith [hs.1]
  rw [eq_inv_of_mul_eq_one_left h3]
  exact ⟨by simpa using inv_anti₀ (by linarith) h6, inv_le_one_of_one_le₀ h5⟩

theorem exists_evalAt_annulusPlace_eq (z : S.Space) {t : ℝ} (ht : t ∈ Icc r 1) :
    ∃ x, evalAt (prism S) (annulusPlace r) x = t • z.1 := by
  have ht0 := h0.trans_le ht.1
  have h2 := sub_pos.2 ((one_lt_inv₀ h0).2 h1)
  have h3 := inv_anti₀ h0 ht.1
  have h4 := (one_le_inv₀ ht0).2 ht.2
  obtain ⟨y, hy⟩ := exists_evalAt_prism_eq (M := S) zero_lt_one
    (y := (z.1, (r⁻¹ - t⁻¹) / (r⁻¹ - 1))) z.2
    ⟨div_nonneg (by linarith) h2.le, (div_le_one h2).2 (by linarith)⟩
  obtain ⟨x, t', -, hx⟩ := exists_reweight (fun q _ => annulusWeight_pos h0 h1 q) y
  obtain ⟨h5, h6⟩ := evalAt_annulusPlace h0 h1 hx
  refine ⟨x, h5.trans ?_⟩
  rw [hy] at h6 ⊢
  have h7 : (1 - r⁻¹) * ((r⁻¹ - t⁻¹) / (r⁻¹ - 1)) + r⁻¹ = t⁻¹ := by
    rw [← neg_sub r⁻¹ 1, neg_mul, mul_div_cancel₀ _ h2.ne', neg_sub, sub_add_cancel]
  rw [h7] at h6
  rw [eq_of_mul_inv_eq_one h6]

omit h0 h1 in
theorem sum_smul_apply (z : S.Space) (t : ℝ) : ∑ v ∈ S.vertexFinset, (t • z.1) v = t := by
  simp [← Finset.mul_sum, z.2.2.2.2]

theorem evalAt_annulusPlace_injective :
    Function.Injective (evalAt (prism S) (annulusPlace r)) := by
  intro x x' he
  obtain ⟨y, z, s, t, ht, hy, hj, hst, hx⟩ := exists_annulus_coordinates h0 h1 x
  obtain ⟨y', z', s', t', -, hy', hj', hst', hx'⟩ := exists_annulus_coordinates h0 h1 x'
  rw [hj, hj'] at he
  obtain rfl : t = t' := by rw [← sum_smul_apply z t, he, sum_smul_apply]
  have ht0 := (h0.trans_le ht.1).ne'
  have h2 := (sub_neg.2 ((one_lt_inv₀ h0).2 h1)).ne
  obtain rfl : s = s' := mul_left_cancel₀ h2
    (add_right_cancel (mul_left_cancel₀ ht0 (hst.trans hst'.symm)))
  have h3 : y = y' := (isProduct_prism (M := S) zero_lt_one).injective
    (by rw [hy, hy', smul_right_injective _ ht0 he])
  exact Subtype.ext (funext fun q => by rw [hx, hx', h3])

omit h0 h1 in
/-- Factors of the points come out of a determinant in the product with a line. -/
theorem prodDet_inv_smul {k : ℕ} {u : Finset ℕ} (hu : u.card = k) {κ : Fin (k + 1) → ℝ}
    (hκ : ∀ a, κ a ≠ 0) (y : Fin (k + 1) → ℕ → ℝ) :
    prodDet u hu (fun a => ((κ a)⁻¹ • y a, 1)) =
      (∏ a, (κ a)⁻¹) * prodDet u hu fun a => (y a, κ a) := by
  rw [prodDet, prodDet, ← Matrix.det_mul_column]
  congr 1
  ext a b
  refine Fin.lastCases ?_ (fun l => ?_) b
  · simp [hκ a]
  · simp

/-- The determinant of the places of a top simplex of the cylinder. -/
theorem frameDet_annulusPlace {s u : Finset ℕ} {k : ℕ} (hs : s.card = k + 1) (hu : u.card = k)
    (huS : u ⊆ S.vertexFinset) (hsu : ∀ q ∈ s, q / 3 ∈ u)
    (ht : (insert S.nextVertex u).card = k + 1) :
    frameDet (insert S.nextVertex u) ht (fun j =>
        Function.update (annulusPlace r (s.orderEmbOfFin hs j)) S.nextVertex 1) =
      (∏ j, (annulusWeight r (s.orderEmbOfFin hs j))⁻¹) *
        ((1 - r⁻¹) * (productFrame (prismPlace 0 1) s hs u hu).det) := by
  rw [frameDet_insert hu (fun w hw => lt_nextVertex (huS hw)) ht fun j =>
    (annulusPlace r (s.orderEmbOfFin hs j), 1)]
  refine (prodDet_inv_smul hu (fun j => (annulusWeight_pos h0 h1 _).ne') _).trans ?_
  congr 1
  refine prodDet_of_height hu (t := fun j => (prismPlace 0 1 (s.orderEmbOfFin hs j)).2)
    (fun j => ?_) fun j => rfl
  simp [prismPlace, Pi.single_apply, hsu _ (s.orderEmbOfFin_mem hs j)]

end

/-- **The annulus.**  The cylinder on a labelled complex is the part of the ball on this complex
outside the open ball of the radius `r`. -/
theorem exists_annulus (S : StratifiedComplex D.Label 1) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ j : (prism S).Space → S.cone (Iic 1),
      (prism S).coordinates.IsStratifiedEmbedding (S.coneCoordinates _) j ∧
      range j = {y | y.1 ∈ S.cone (Iio r)}ᶜ ∧
      (∀ (x : S.Space) (z : (prism S).Space),
        z.1 = markPoint (3 * ·) S.vertexFinset x.1 → (j z).1 = r • x.1) ∧
      ∀ (x : S.Space) (z : (prism S).Space),
        z.1 = markPoint (3 * · + 2) S.vertexFinset x.1 → (j z).1 = x.1 := by
  have hmem (x : (prism S).Space) : evalAt _ (annulusPlace r) x ∈ S.cone (Iic 1) := by
    obtain ⟨-, z, -, t, ht, -, hj, -⟩ := exists_annulus_coordinates h0 h1 x
    exact ⟨z, t, ht.2, h0.le.trans ht.1, hj.symm⟩
  let j (x : (prism S).Space) : S.cone (Iic 1) := ⟨_, hmem x⟩
  have hjc : Continuous j := (continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const).subtype_mk _
  have hji : Function.Injective j := fun x y h =>
    evalAt_annulusPlace_injective h0 h1 (congrArg Subtype.val h)
  have hval (x : (prism S).Space) : (S.coneCoordinates _).val (j x) =
      evalAt _ (fun q => Function.update (annulusPlace r q) S.nextVertex 1) x := by
    have h2 := x.2.2.2.2
    funext v
    change Function.update (evalAt _ (annulusPlace r) x) S.nextVertex 1 v = _
    by_cases hv : v = S.nextVertex
    · subst hv
      simp [evalAt, h2]
    · simp [evalAt, hv]
  have hpl : Function.Injective
      (evalAt (prism S) fun q => Function.update (annulusPlace r q) S.nextVertex 1) :=
    fun x y h => hji ((S.coneCoordinates _).isEmbedding.injective (by rw [hval, hval, h]))
  have hend {f : ℕ → ℕ} {w a : ℝ} (hf : ∀ v ∈ S.vertices, f v ∈ (prism S).vertices ∧
      prismPlace 0 1 (f v) = (Pi.single v 1, a)) (hw : ∀ v, annulusWeight r (f v) = w) (x : S.Space)
      (z : (prism S).Space) (hz : z.1 = markPoint f S.vertexFinset x.1) : (j z).1 = w⁻¹ • x.1 := by
    refine (evalAt_eq_of_markPoint (fun v hv => mem_vertexFinset.2 (hf v (mem_vertexFinset.1 hv)).1)
      hz _).trans (Eq.trans ?_ (congrArg (w⁻¹ • ·) (evalAt_single x)))
    rw [evalAt, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [annulusPlace, hw, (hf v (mem_vertexFinset.1 hv)).2, smul_comm]
  refine ⟨j, ⟨(hjc.isClosedEmbedding hji).isEmbedding, Coordinates.keepsAt_of_linear hval
    (fun x => ?_) fun k s t hs ht x σ hxs hxt hσ hk _ => ?_, fun x => ?_⟩, ?_, fun x z hz => ?_,
    fun x z hz => ?_⟩
  · obtain ⟨y, z, s, t, ht, hy, hj, -, hx⟩ := exists_annulus_coordinates h0 h1 x
    have ht0 := h0.trans_le ht.1
    refine Eq.trans ?_ ((labelAt_eq_of_weights (fun q _ => annulusWeight_pos h0 h1 q) ht0 hx).trans
      ((isProduct_prism (M := S) zero_lt_one).labelAt_eq y z (by rw [hy]))).symm
    change S.label (S.support (evalAt _ (annulusPlace r) x)) = S.label (S.support z.1)
    rw [hj]
    congr 1
    ext v
    simp [mem_support, ht0.ne']
  · obtain rfl : k = σ.1 + 1 := by omega
    have hsT : (prism S).IsTop s := ⟨σ, by rwa [← support_eq_of_iff x hxs], by omega⟩
    obtain ⟨u, hu, hsu, hpos⟩ := (isProduct_prism (M := S) zero_lt_one).frame_pos s σ.1 hs hsT
    have hsu' : ∀ q ∈ s, q / 3 ∈ u := fun q hq => by
      by_contra h
      simpa [prismPlace] using hsu q hq _ h
    have htu : t ⊆ insert S.nextVertex u := fun v hv => by
      rw [Finset.mem_insert, or_iff_not_imp_left]
      intro hvN
      by_contra hvu
      refine (hxt v).2 hv ?_
      rw [hval, evalAt, Finset.sum_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : q ∈ s
      · simp [hvN, annulusPlace, hsu q hq v hvu]
      · have h2 : x.1 q = 0 := not_not.1 fun h => hq ((hxs q).1 h)
        simp [h2]
    obtain rfl : t = insert S.nextVertex u := Finset.eq_of_subset_of_card_le htu
      ((Finset.card_insert_le _ _).trans (by omega))
    have hNu : S.nextVertex ∉ u := fun h => by
      rw [Finset.insert_eq_of_mem h] at ht
      omega
    have huS : u ⊆ S.vertexFinset := fun v hv => by
      by_contra h
      refine (hxt v).2 (Finset.mem_insert_of_mem hv) ((S.coneCoordinates _).val_eq_zero _ v ?_)
      exact fun h' => (Finset.mem_insert.1 h').elim (fun h' => hNu (h' ▸ hv)) h
    have h2 : 0 < ∏ j, (annulusWeight r (s.orderEmbOfFin hs j))⁻¹ :=
      Finset.prod_pos fun j _ => inv_pos.2 (annulusWeight_pos h0 h1 _)
    have h3 := mul_pos (mul_pos h2 (sub_pos.2 ((one_lt_inv₀ h0).2 h1))) hpos
    rw [frameDet_annulusPlace h0 h1 hs hu huS hsu' ht]
    change 0 < _ * (((-S.orient ((insert S.nextVertex u).erase S.nextVertex) : ℤˣ) : ℤ) : ℝ) * _
    rw [Finset.erase_insert hNu]
    refine lt_of_lt_of_eq h3 ?_
    change _ = (((prism S).orient s : ℤ) : ℝ) * _ * _
    push_cast
    ring
  · rw [show (S.coneCoordinates _).val ∘ j = _ from funext hval]
    exact isAffineSelectionAt_evalAt hpl x
  · ext y
    constructor
    · rintro ⟨x, rfl⟩ ⟨z', t', ht', -, he⟩
      obtain ⟨-, z, -, t, ht, -, hj, -⟩ := exists_annulus_coordinates h0 h1 x
      have h2 : t' • z'.1 = t • z.1 := he.trans hj
      have h3 : t' = t := by rw [← sum_smul_apply z' t', h2, sum_smul_apply]
      exact (h3 ▸ ht').not_ge ht.1
    · intro hy
      obtain ⟨z, t, ht, ht0, he⟩ := y.2
      obtain ⟨x, hx⟩ := exists_evalAt_annulusPlace_eq h0 h1 z (t := t)
        ⟨not_lt.1 fun h => hy ⟨z, t, h, ht0, he⟩, ht⟩
      exact ⟨x, Subtype.ext (hx.trans he)⟩
  · simpa using hend (isProduct_prism zero_lt_one).left_apply annulusWeight_three_mul x z hz
  · simpa using hend (isProduct_prism zero_lt_one).right_apply annulusWeight_three_mul_add x z hz

end DefectTQFT.StratifiedComplex
