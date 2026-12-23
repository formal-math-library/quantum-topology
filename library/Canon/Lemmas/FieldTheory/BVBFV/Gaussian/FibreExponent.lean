/-
The exponent of the fibre integral of an exponential of a quadratic functional.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.MasterPair
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Value
import Canon.Lemmas.FieldTheory.BVBFV.State.DerivativeIdentity
import Canon.Lemmas.LinearAlgebra.GradedInverse

/-!
# The exponent of a fibre integral

The fibre integral of `T eˢ` for a quadratic `S` is a multiple of the exponential of the
restriction of `S` plus `iħ/2 ∑ q⁻¹ K K`, the `K` being the derivatives of `S` along the basis of
the Lagrangian.  On two entries this is the bilinear extension of `S` to the points shifted along
the Lagrangian so as to be critical there, so the exponent again solves the master equation.

## Main results

* `BVBFV.IsPushforward.apply_exp_fibreExponent`: the fibre integral with this exponent.
* `BVBFV.IsSolution.fibreExponent`: the exponent solves the master equation.
-/

open scoped Manifold ContDiff
open Module Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- Degrees of one parity give the same signs. -/
theorem koszulSign_congr_parity {R : Type*} [CommRing R] {c d d' : ℤ} (h : Even (d - d')) :
    koszulSign R c d = koszulSign R c d' := by
  rw [show d = d' + (d - d') by ring, koszulSign_add_right, koszulSign_of_even c h, mul_one]

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]

section algebra

variable {B : GradedSpace.{0}}

/-- A point of the fibre with no coordinate on the Lagrangian, in the big space. -/
def fibrePoint (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) :
    ((GradedSpace.ofDegrees V₀).prod B).Point → ((GradedSpace.ofDegrees V).prod B).Point
  | ⟨Sum.inl g, v⟩ => ⟨Sum.inl g, Φ g.down v⟩
  | ⟨Sum.inr i, a⟩ => ⟨Sum.inr i, a⟩

/-- The inclusion keeps degrees. -/
theorem degree_fibrePoint (Φ : ∀ g, V₀ g →ₗ[ℝ] V g)
    (x : ((GradedSpace.ofDegrees V₀).prod B).Point) :
    ((GradedSpace.ofDegrees V).prod B).degree (fibrePoint Φ x).1 =
      ((GradedSpace.ofDegrees V₀).prod B).degree x.1 := by
  obtain ⟨i | i, v⟩ := x <;> rfl

/-- The restriction of a formal functional to the image is a formal functional. -/
theorem comp_fibrePoint_mem (Φ : ∀ g, V₀ g →ₗ[ℝ] V g)
    {F : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hF : F ∈ formalFunctionals _ ℂ) :
    (fun l : List ((GradedSpace.ofDegrees V₀).prod B).Point => F (l.map (fibrePoint Φ))) ∈
      formalFunctionals _ ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [List.map_append, List.map_cons]
    rcases i with g | i
    · change V₀ g.down at v v'
      exact (congrArg (fun w : V g.down => F (pre.map (fibrePoint Φ) ++
        ⟨Sum.inl g, w⟩ :: post.map (fibrePoint Φ))) (map_add (Φ g.down) v v')).trans
        (hF.1 _ _ (Sum.inl g) _ _)
    · exact hF.1 _ _ (Sum.inr i) v v'
  · simp only [List.map_append, List.map_cons]
    rcases i with g | i
    · change V₀ g.down at v
      exact (congrArg (fun w : V g.down => F (pre.map (fibrePoint Φ) ++
        ⟨Sum.inl g, w⟩ :: post.map (fibrePoint Φ))) (map_smul (Φ g.down) c v)).trans
        (hF.2.1 _ _ (Sum.inl g) c _)
    · exact hF.2.1 _ _ (Sum.inr i) c v
  · simp only [List.map_append, List.map_cons]
    rw [hF.2.2, degree_fibrePoint, degree_fibrePoint]

/-- The derivative along a residual vector, restricted to the image. -/
def sourceFunctional (S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ)
    (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) {g : ℤ} (v : V g) :
    List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ :=
  fun k => S (leftPoint B v :: k.map (fibrePoint Φ))

/-- The exponent of the fibre integral: the restriction of `S` and the exchange of two entries
through the inverse of the matrix `q`. -/
def fibreExponent {m : ℕ} (S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ)
    (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (e : Fin m → Σ g, V g) (q : Matrix (Fin m) (Fin m) ℝ) (ħ : ℝ) :
    List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ :=
  (fun l => S (l.map (fibrePoint Φ))) + (Complex.I * ħ / 2) • ∑ r, ∑ s, (q⁻¹ s r : ℂ) •
    mul (sourceFunctional S Φ (e r).2) (sourceFunctional S Φ (e s).2)

/-- The coefficients along the Lagrangian of the shifted point over `x`. -/
def liftCoeff {m : ℕ} (S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ)
    (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (e : Fin m → Σ g, V g) (q : Matrix (Fin m) (Fin m) ℝ) (ħ : ℝ)
    (x : ((GradedSpace.ofDegrees V₀).prod B).Point) (r : Fin m) : ℂ :=
  Complex.I * ħ * ∑ s, (q⁻¹ r s : ℂ) * S [leftPoint B (e s).2, fibrePoint Φ x]

variable {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {m : ℕ} {e : Fin m → Σ g, V g} {q : Matrix (Fin m) (Fin m) ℝ} {ħ : ℝ}
  (hS : S ∈ formalFunctionals _ ℂ) (h2 : ∀ l, l.length ≠ 2 → S l = 0) (hdeg : HasDegree 0 S)
  (hħ : ħ ≠ 0) (hdet : q.det ≠ 0)
  (hqS : ∀ r s, S [leftPoint B (e r).2, leftPoint B (e s).2] = Complex.I / ħ * (q r s : ℂ))

include hS hħ hqS in
/-- The matrix on the Lagrangian is graded symmetric. -/
theorem fibreMatrix_symm (r s : Fin m) : q r s = koszulSign ℝ (e r).1 (e s).1 * q s r := by
  have h : S [leftPoint B (e r).2, leftPoint B (e s).2] =
      koszulSign ℂ (e r).1 (e s).1 * S [leftPoint B (e s).2, leftPoint B (e r).2] :=
    hS.2.2 [] [] _ _
  rw [hqS, hqS, show koszulSign ℂ (e r).1 (e s).1 = ((koszulSign ℝ (e r).1 (e s).1 : ℝ) : ℂ) by
    simp [koszulSign], mul_left_comm, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective
    (mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)) h)

include hdeg hħ hqS in
/-- The matrix on the Lagrangian keeps parity. -/
theorem fibreMatrix_even (r s : Fin m) (h : q r s ≠ 0) : Even ((e r).1 + (e s).1) := by
  by_contra hodd
  have h0 := hqS r s
  rw [apply_pair_of_hasDegree hdeg _ _ fun h' => hodd (by simp [h'])] at h0
  exact h (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h0.symm).resolve_left
    (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ))))

include hdeg in
/-- The degree of a source. -/
theorem hasDegree_sourceFunctional {g : ℤ} (v : V g) :
    HasDegree (-g) (sourceFunctional S Φ v) := fun l hl => hdeg _ fun h => hl (by
  rw [listDegree_cons, listDegree_map (fibrePoint Φ) (degree_fibrePoint Φ)] at h
  change g + _ = 0 at h
  omega)

include hdeg in
/-- A source is non-zero at a field only in the opposite degree. -/
theorem degree_eq_of_source_ne_zero {g : ℤ} {v : V g}
    {x : ((GradedSpace.ofDegrees V₀).prod B).Point}
    (h : S [leftPoint B v, fibrePoint Φ x] ≠ 0) :
    ((GradedSpace.ofDegrees V₀).prod B).degree x.1 = -g := by
  by_contra hne
  refine h (hdeg _ fun h0 => hne ?_)
  change g + (((GradedSpace.ofDegrees V).prod B).degree (fibrePoint Φ x).1 + 0) = 0 at h0
  rw [degree_fibrePoint] at h0
  omega

include hS in
/-- The sources are formal functionals. -/
theorem sourceFunctional_mem {g : ℤ} (v : V g) :
    sourceFunctional S Φ v ∈ formalFunctionals _ ℂ :=
  comp_fibrePoint_mem Φ (insertion_mem hS (leftPoint B v))

include h2 in
/-- The sources are linear. -/
theorem sourceFunctional_of_length {g : ℤ} (v : V g)
    (l : List ((GradedSpace.ofDegrees V₀).prod B).Point)
    (hl : l.length ≠ 1) : sourceFunctional S Φ v l = 0 :=
  h2 _ (by simpa using hl)

include hS in
/-- The exponent is a formal functional. -/
theorem fibreExponent_mem : fibreExponent S Φ e q ħ ∈ formalFunctionals _ ℂ :=
  Submodule.add_mem _ (comp_fibrePoint_mem Φ hS) (Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
      (mul_mem (sourceFunctional_mem hS _) (sourceFunctional_mem hS _))))

include h2 in
/-- The exponent is supported on pairs. -/
theorem fibreExponent_of_length (l : List ((GradedSpace.ofDegrees V₀).prod B).Point)
    (hl : l.length ≠ 2) : fibreExponent S Φ e q ħ l = 0 := by
  simp only [fibreExponent, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    h2 (l.map (fibrePoint Φ)) (by simpa using hl),
    mul_eq_zero_of_length (sourceFunctional_of_length h2 _) (sourceFunctional_of_length h2 _) l hl,
    smul_zero, Finset.sum_const_zero, add_zero]

include hdeg hħ hdet hqS in
/-- The exponent has degree zero. -/
theorem hasDegree_fibreExponent : HasDegree 0 (fibreExponent S Φ e q ħ) := by
  intro l hl
  have hmap : S (l.map (fibrePoint Φ)) = 0 := hdeg _ (by
    rwa [listDegree_map (fibrePoint Φ) (degree_fibrePoint Φ)])
  simp only [fibreExponent, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hmap, zero_add,
    smul_eq_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_)
  by_cases hrs : q⁻¹ s r = 0
  · simp [hrs]
  refine mul_eq_zero_of_right _
    ((hasDegree_sourceFunctional hdeg _).mul (hasDegree_sourceFunctional hdeg _) l fun h => ?_)
  have := degree_add_eq_zero_of_inv_ne_zero hdet
    (fun a c hac => by
      by_contra hne
      have h0 := hqS a c
      rw [apply_pair_of_hasDegree hdeg _ _ hne] at h0
      exact hac (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h0.symm).resolve_left
        (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ))))) hrs
  exact hl (by omega)

include hS h2 hdeg hħ hdet hqS in
/-- **The exponent on two entries**, the shift on the first. -/
theorem fibreExponent_pair (x y : ((GradedSpace.ofDegrees V₀).prod B).Point) :
    fibreExponent S Φ e q ħ [x, y] = S [fibrePoint Φ x, fibrePoint Φ y] +
      ∑ r, liftCoeff S Φ e q ħ x r * S [leftPoint B (e r).2, fibrePoint Φ y] := by
  set dx := ((GradedSpace.ofDegrees V₀).prod B).degree x.1
  set dy := ((GradedSpace.ofDegrees V₀).prod B).degree y.1
  set A : Fin m → ℂ := fun r => S [leftPoint B (e r).2, fibrePoint Φ x] with hA
  set A' : Fin m → ℂ := fun r => S [leftPoint B (e r).2, fibrePoint Φ y] with hA'
  have hm : ∀ r s, mul (sourceFunctional S Φ (e r).2) (sourceFunctional S Φ (e s).2) [x, y] =
      A r * A' s + koszulSign ℂ dx dy * (A' r * A s) := fun r s => by
    have h0 := fun t : Fin m => sourceFunctional_of_length (Φ := Φ) h2 (e t).2 [] (by simp)
    have h3 := fun t : Fin m => sourceFunctional_of_length (Φ := Φ) h2 (e t).2 [x, y] (by simp)
    simp only [mul_cons, mul_nil, insertion, twist, GradedSpace.listDegree, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, h0, h3, mul_zero]
    simp [sourceFunctional, hA, hA', dx, dy, mul_assoc]
  have hsw : ∀ r s, (q⁻¹ r s : ℂ) * (koszulSign ℂ dx dy * (A' s * A r)) =
      (q⁻¹ s r : ℂ) * (A r * A' s) := fun r s => by
    by_cases hr : A r = 0
    · simp [hr]
    by_cases hs : A' s = 0
    · simp [hs]
    rw [inv_apply_symm (deg := fun t => (e t).1) hdet
      (fun a c => fibreMatrix_even hdeg hħ hqS a c)
      (fun a c => fibreMatrix_symm hS hħ hqS a c) r s,
      show dx = -(e r).1 from degree_eq_of_source_ne_zero hdeg hr,
      show dy = -(e s).1 from degree_eq_of_source_ne_zero hdeg hs, Complex.ofReal_mul]
    simp only [koszulSign, neg_mul, mul_neg, Int.negOnePow_neg]
    push_cast
    ring
  have hsum : ∑ r, ∑ s, (q⁻¹ s r : ℂ) * (A r * A' s + koszulSign ℂ dx dy * (A' r * A s)) =
      2 * ∑ r, ∑ s, (q⁻¹ r s : ℂ) * (A s * A' r) := by
    simp only [mul_add, Finset.sum_add_distrib, two_mul]
    refine congrArg₂ (· + ·) Finset.sum_comm ?_
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hsw s r
  simp only [fibreExponent, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hm,
    List.map_cons, List.map_nil]
  rw [hsum]
  simp only [liftCoeff, hA, hA', Finset.mul_sum, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring)

include hS h2 hdeg hħ hdet hqS in
/-- **The exponent on two entries**, the shift on the second. -/
theorem fibreExponent_pair' (x y : ((GradedSpace.ofDegrees V₀).prod B).Point) :
    fibreExponent S Φ e q ħ [x, y] = S [fibrePoint Φ x, fibrePoint Φ y] +
      ∑ r, liftCoeff S Φ e q ħ y r * S [fibrePoint Φ x, leftPoint B (e r).2] := by
  rw [fibreExponent_pair hS h2 hdeg hħ hdet hqS]
  simp only [liftCoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_)
  have hx : S [fibrePoint Φ x, leftPoint B (e r).2] = koszulSign ℂ
      (((GradedSpace.ofDegrees V₀).prod B).degree x.1) (e r).1 *
        S [leftPoint B (e r).2, fibrePoint Φ x] := by
    rw [show S [fibrePoint Φ x, leftPoint B (e r).2] = _ from hS.2.2 [] [] _ _, degree_fibrePoint]
    rfl
  rw [hx]
  by_cases hr : S [leftPoint B (e r).2, fibrePoint Φ x] = 0
  · simp [hr]
  by_cases hq : q⁻¹ r s = 0
  · rw [inv_apply_symm (deg := fun t => (e t).1) hdet
      (fun a c => fibreMatrix_even hdeg hħ hqS a c)
      (fun a c => fibreMatrix_symm hS hħ hqS a c) r s, hq]
    simp
  have hpar := even_of_inv_apply_ne_zero (deg := fun t => (e t).1) hdet
    (fun a c => fibreMatrix_even hdeg hħ hqS a c) hq
  rw [inv_apply_symm (deg := fun t => (e t).1) hdet
      (fun a c => fibreMatrix_even hdeg hħ hqS a c)
      (fun a c => fibreMatrix_symm hS hħ hqS a c) r s,
    degree_eq_of_source_ne_zero hdeg hr,
    show koszulSign ℝ (e r).1 (e s).1 = koszulSign ℝ (e r).1 (e r).1 from
      koszulSign_congr_parity (by
        obtain ⟨k, hk⟩ := hpar
        exact ⟨k - (e r).1, by omega⟩)]
  simp only [koszulSign, neg_mul, Int.negOnePow_neg, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

include hħ hdet in
/-- The shifted points are critical along the Lagrangian. -/
theorem sum_mul_liftCoeff (x : ((GradedSpace.ofDegrees V₀).prod B).Point) (t : Fin m) :
    ∑ r, Complex.I / ħ * (q t r : ℂ) * liftCoeff S Φ e q ħ x r =
      -S [leftPoint B (e t).2, fibrePoint Φ x] := by
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have hc : Complex.I / ħ * (Complex.I * ħ) = -1 := by
    field_simp
    exact Complex.I_sq
  have h1 : ∀ s, ∑ r, (q t r : ℂ) * (q⁻¹ r s : ℂ) = if t = s then 1 else 0 := fun s => by
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv q (Ne.isUnit hdet)) t) s
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp only [liftCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ s, ∑ r, Complex.I / ħ * (q t r : ℂ) *
        (Complex.I * ħ * ((q⁻¹ r s : ℂ) * S [leftPoint B (e s).2, fibrePoint Φ x]))
      = ∑ s, (Complex.I / ħ * (Complex.I * ħ)) * ((∑ r, (q t r : ℂ) * (q⁻¹ r s : ℂ)) *
          S [leftPoint B (e s).2, fibrePoint Φ x]) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by simp [h1, hc]

end algebra

section value

variable {B : GradedSpace.{0}} {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Q : ∀ g h, V g → V h → ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}

/-- The restriction to a fibre on parameters. -/
theorem comap_fibreInclusion_map {m : ℕ} (e : Fin m → Σ g, V g)
    (F : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ)
    (l : List ((GradedSpace.ofDegrees V₀).prod B).Point) :
    comap (fibreInclusion Φ e) F (l.map (parameterPoint (fun r => (e r).1) _)) =
      F (l.map (fibrePoint Φ)) := by
  induction l generalizing F with
  | nil => exact comap_nil ..
  | cons x l ih =>
    obtain ⟨g | i, v⟩ := x
    · exact (comap_fibreInclusion_inl Φ e F g v _).trans (ih _)
    · exact (comap_fibreInclusion_inr Φ e F i v _).trans (ih _)

/-- The quadratic function of the lines vanishes on lists with a parameter. -/
theorem lineQuadratic_param {m : ℕ} {deg : Fin m → ℤ} (q : Matrix (Fin m) (Fin m) ℝ) (c : ℂ)
    {W : GradedSpace.{0}} (pre : List (W.prod (lineSpace deg)).Point) (x : W.Point)
    (post : List (W.prod (lineSpace deg)).Point) :
    lineQuadratic deg q c W (pre ++ parameterPoint deg W x :: post) = 0 := by
  match pre, post with
  | [], [] | _ :: _ :: _, _ | [_], _ :: _ | [], _ :: _ :: _ =>
    exact lineQuadratic_of_length_ne c _ (by simp; try omega)
  | [⟨Sum.inl _, _⟩], [] | [⟨Sum.inr _, _⟩], [] => rfl
  | [], [⟨Sum.inl _, _⟩] | [], [⟨Sum.inr _, _⟩] => rfl

/-- **The fibre integral of `T eˢ` with the exponent in closed form.** -/
theorem IsPushforward.apply_exp_fibreExponent {Ψ : GradedBasis V →
      List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}
    (hħ : ħ ≠ 0) (hS : S ∈ formalFunctionals _ ℂ) (hdeg : HasDegree 0 S)
    (h2 : ∀ l, l.length ≠ 2 → S l = 0)
    (hQS : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ))
    (hnd : ∀ g, ∀ x ∈ L g, (∀ h, ∀ w ∈ L h, Q g h x w = 0) → x = 0)
    (T : GradedBasis V → ℂ) (hΨT : ∀ v, Ψ v = T v • exp S)
    (h : IsPushforward b Φ L Q ħ Ψ Ψ₀) {m : ℕ} {u : GradedBasis V₀}
    {e f : Fin m → Σ g, V g} {v : GradedBasis V} (had : IsAdapted b Φ L u e f v) :
    Ψ₀ u = (gaussianNormalisation (fun r => (e r).1)
        (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ * T v) •
      exp (fibreExponent S Φ e (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ) := by
  rw [h.apply_exp hħ hS hdeg h2 hQS hnd T hΨT had]
  refine congrArg _ (congrArg exp (funext fun l => ?_))
  set q : Matrix (Fin m) (Fin m) ℝ := fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2
  have hqS : ∀ r s, S [leftPoint B (e r).2, leftPoint B (e s).2] = Complex.I / ħ * (q r s : ℂ) :=
    fun r s => hQS _ _ _ (had.mem r) _ (had.mem s)
  have hdet : q.det ≠ 0 :=
    had.det_ne_zero hħ hS hdeg hQS hnd fun _ _ => rfl
  set f₀ := comap (fibreInclusion Φ e) S - lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _
  set p := parameterPoint (fun r => (e r).1) ((GradedSpace.ofDegrees V₀).prod B)
  have hline : ∀ r (k : List ((GradedSpace.ofDegrees V₀).prod B).Point),
      f₀ (linePoint _ _ r :: k.map p) = sourceFunctional S Φ (e r).2 k := fun r k => by
    have hcomap : comap (fibreInclusion Φ e) S (linePoint _ _ r :: k.map p) =
        sourceFunctional S Φ (e r).2 k := by
      rw [comap_fibreInclusion_line, one_smul, comap_fibreInclusion_map]
      rfl
    rcases k with _ | ⟨x, k⟩
    · simp only [f₀, Pi.sub_apply, hcomap]
      rw [lineQuadratic_of_length_ne _ _ (by simp), sub_zero]
    · simp only [f₀, Pi.sub_apply, List.map_cons]
      rw [show linePoint (fun r => (e r).1) _ r :: p x :: k.map p = [linePoint _ _ r] ++ p x ::
        k.map p from rfl, lineQuadratic_param, sub_zero]
      exact hcomap
  show f₀ (l.map p) + (Complex.I * ħ / 2) * sourceSquare q f₀ (l.map p) = _
  rw [sourceSquare_map]
  simp only [fibreExponent, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine congrArg₂ (· + ·) ?_ (congrArg _ (Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => ?_))
  · simp only [f₀, Pi.sub_apply]
    rcases l with _ | ⟨x, l⟩
    · rw [lineQuadratic_of_length_ne _ _ (by simp), sub_zero]
      exact comap_fibreInclusion_map e S []
    · rw [show lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _ ((x :: l).map p) = 0 from
        lineQuadratic_param q _ [] x (l.map p), sub_zero]
      exact comap_fibreInclusion_map e S (x :: l)
  · rw [funext fun k => hline r k, funext fun k => hline s k,
      twist_of_hasDegree (hasDegree_sourceFunctional hdeg (e r).2), smul_mul', Pi.smul_apply,
      smul_eq_mul, ← mul_assoc]
    congr 1
    rw [inv_apply_symm (deg := fun t => (e t).1) hdet
        (fun a c => fibreMatrix_even hdeg hħ hqS a c)
        (fun a c => fibreMatrix_symm hS hħ hqS a c) r s, Complex.ofReal_mul, mul_comm]
    simp [koszulSign, Int.negOnePow_neg, mul_comm]

end value

variable {n : ℕ} {P : PolarisedManifold n} {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
  {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L : ∀ g, Submodule ℝ (V g)} {ħ : ℝ} {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g}
  {v : GradedBasis V} {q : Matrix (Fin m) (Fin m) ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- The vector field of the boundary fields commutes with the inclusion. -/
theorem boundaryDerivative_apply_fibrePoint (Φ : ∀ g, V₀ g →ₗ[ℝ] V g)
    (x : ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point) :
    (boundaryDerivative P).apply (fibrePoint Φ x) =
      ((boundaryDerivative P).apply x).map (fibrePoint Φ) := by
  obtain ⟨g | i | i, v⟩ := x <;> rfl

/-- The restriction to the image keeps the kernels. -/
theorem HasKernels.comp_fibrePoint
    {F : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hF : HasKernels F) (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) :
    HasKernels (fun l : List ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point =>
      F (l.map (fibrePoint Φ))) := by
  intro r k i
  convert hF (r.map fun x => (⟨x.1, Φ x.1.down x.2⟩ : (GradedSpace.ofDegrees V).Point)) k i using 1
  funext β
  simp only [boundaryValue, residualList, List.map_append, List.map_map, List.map_ofFn]
  rfl

/-- **The exponent of the fibre integral solves the master equation.** -/
theorem IsSolution.fibreExponent (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g))) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S) (had : IsAdapted b Φ L u e f v) (hdet : q.det ≠ 0)
    (hqS : ∀ r s, S [leftPoint (boundaryFields P) (e r).2, leftPoint (boundaryFields P) (e s).2] =
      Complex.I / ħ * (q r s : ℂ)) :
    IsSolution b₀ ħ (BVBFV.fibreExponent S Φ e q ħ) := by
  classical
  refine ⟨fibreExponent_mem h.mem, fibreExponent_of_length h.length,
    hasDegree_fibreExponent h.degree hħ hdet hqS, ?_, ?_⟩
  · refine (h.kernels.comp_fibrePoint Φ).add (HasKernels.smul ?_ _)
    refine Finset.sum_induction _ HasKernels (fun _ _ => HasKernels.add) hasKernels_zero fun r _ =>
      Finset.sum_induction _ HasKernels (fun _ _ => HasKernels.add) hasKernels_zero fun s _ =>
        HasKernels.smul ?_ _
    exact ((h.kernels.insertion (⟨⟨(e r).1⟩, (e r).2⟩ :
      (GradedSpace.ofDegrees V).Point)).comp_fibrePoint Φ).mul
      ((h.kernels.insertion (⟨⟨(e s).1⟩, (e s).2⟩ :
        (GradedSpace.ofDegrees V).Point)).comp_fibrePoint Φ)
  rw [quantumOperator_exp_eq_zero_iff hb₀ (fibreExponent_mem h.mem)
    (fibreExponent_of_length h.length) (hasDegree_fibreExponent h.degree hħ hdet hqS)]
  have hE := (quantumOperator_exp_eq_zero_iff hb h.mem h.length h.degree).1 h.master
  set S' := BVBFV.fibreExponent S Φ e q ħ with hS'
  intro x y
  -- the shifted points
  let a : ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point → Option (Fin m) → ℂ :=
    fun x j => j.elim 1 fun r => liftCoeff S Φ e q ħ x r
  let pt : ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point → Option (Fin m) →
      ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point :=
    fun x j => j.elim (fibrePoint Φ x) fun r => leftPoint (boundaryFields P) (e r).2
  let F : ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point → ∀ g, V g →ₗ[ℝ] ℂ :=
    fun x g => ∑ j, a x j • entryLeft h.mem (pt x j) g
  have hF : ∀ x, (fun g (z : V g) => F x g z) =
      fun g z => ∑ j, a x j * S [leftPoint (boundaryFields P) z, pt x j] := fun x => by
    funext g z
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  have hFe : ∀ x t, F x (e t).1 (e t).2 = 0 := fun x t => by
    rw [show F x (e t).1 (e t).2 = _ from congrFun (congrFun (hF x) _) _, Fintype.sum_option]
    simp only [a, pt, Option.elim, one_mul, hqS]
    rw [← neg_neg (S [leftPoint (boundaryFields P) (e t).2, fibrePoint Φ x]),
      ← sum_mul_liftCoeff hħ hdet x t, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => by ring
  have hres : ∀ x g (z : V₀ g), S' [leftPoint (boundaryFields P) z, x] = F x g (Φ g z) :=
    fun x g z => by
    rw [hS', fibreExponent_pair' h.mem h.length h.degree hħ hdet hqS,
      show F x g (Φ g z) = _ from congrFun (congrFun (hF x) _) _, Fintype.sum_option]
    simp only [a, pt, Option.elim, one_mul]
    rfl
  have hpair : derivativePairing b₀ (fun _ z => S' [leftPoint (boundaryFields P) z, x])
      (fun _ z => S' [leftPoint (boundaryFields P) z, y]) = ∑ j, a x j * ∑ k, a y k *
        derivativePairing b (fun _ z => S [leftPoint (boundaryFields P) z, pt x j])
          (fun _ z => S [leftPoint (boundaryFields P) z, pt y k]) := by
    simp only [hres]
    rw [derivativePairing_comp hb hb₀ hΦ hL had (F x) (F y) (hFe x) (hFe y), hF, hF,
      derivativePairing_sum_left hb]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    rw [derivativePairing_comm, derivativePairing_sum_left hb]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (derivativePairing_comm _ _)
  have hlift : ∀ (x : ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point) r,
      liftCoeff S Φ e q ħ x r * koszulSign ℂ (-1) (e r).1 =
        liftCoeff S Φ e q ħ x r *
          koszulSign ℂ (-1) (((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).degree x.1) :=
      fun x r => by
    simp only [liftCoeff, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hq : q⁻¹ r s = 0
    · simp [hq]
    by_cases hs : S [leftPoint (boundaryFields P) (e s).2, fibrePoint Φ x] = 0
    · simp [hs]
    refine congrArg _ (koszulSign_congr_parity ?_)
    rw [degree_eq_of_source_ne_zero h.degree hs, sub_neg_eq_add]
    exact even_of_inv_apply_ne_zero (deg := fun t => (e t).1) hdet
      (fun a c => fibreMatrix_even h.degree hħ hqS a c) hq
  have hD : derivation (boundaryDerivative P) S' [x, y] = ∑ j, a x j * ∑ k, a y k *
      derivation (boundaryDerivative P) S [pt x j, pt y k] := by
    simp only [Fintype.sum_option, a, pt, Option.elim, one_mul, derivation_pair,
      boundaryDerivative_apply_fibrePoint, degree_fibrePoint, List.map_map, Function.comp_def]
    have hnil : ∀ r,
        (boundaryDerivative (V := V) P).apply (leftPoint (boundaryFields P) (e r).2) = [] :=
      fun r => rfl
    have hdeg : ∀ r, ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree
        (leftPoint (boundaryFields P) (e r).2).1 = (e r).1 :=
      fun r => rfl
    simp only [hnil, hdeg, List.map_nil, List.sum_nil, zero_add, mul_zero, add_zero,
      Finset.sum_const_zero]
    rw [show ∀ l : List ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point,
        (l.map fun z => S' [z, y]).sum = (l.map fun z => S [fibrePoint Φ z, fibrePoint Φ y]).sum +
          ∑ r, liftCoeff S Φ e q ħ y r *
            (l.map fun z => S [fibrePoint Φ z, leftPoint (boundaryFields P) (e r).2]).sum from
          fun l => by
        induction l with
        | nil => simp
        | cons z l ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
          rw [hS', fibreExponent_pair' h.mem h.length h.degree hħ hdet hqS]
          ring,
      show ∀ l : List ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point,
        (l.map fun z => S' [x, z]).sum = (l.map fun z => S [fibrePoint Φ x, fibrePoint Φ z]).sum +
          ∑ r, liftCoeff S Φ e q ħ x r *
            (l.map fun z => S [leftPoint (boundaryFields P) (e r).2, fibrePoint Φ z]).sum from
          fun l => by
        induction l with
        | nil => simp
        | cons z l ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
          rw [hS', fibreExponent_pair h.mem h.length h.degree hħ hdet hqS]
          ring]
    simp only [← mul_assoc, hlift, mul_add, Finset.mul_sum]
    simp only [mul_assoc, mul_left_comm (koszulSign ℂ (-1) _)]
    ring
  simp only [quadraticMasterPair, hpair, hD, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  have := hE (pt x j) (pt y k)
  simp only [quadraticMasterPair] at this
  linear_combination (a x j * a y k) * this

end BVBFV
