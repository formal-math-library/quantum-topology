/-
Changes of the coordinates of the lines in the Gaussian integral.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Exponential
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Bases

/-!
# Changes of the coordinates of the lines

A matrix `A` which preserves degrees substitutes coordinates on lines.  It carries the quadratic
function of `q` to that of `Aᵀ q A`, the restriction of a functional to one adapted family to
that to the other, and Wick contractions to Wick contractions.

## Main results

* `BVBFV.comap_lineChange_lineQuadratic`
* `BVBFV.comap_lineChange_fibreInclusion`
* `BVBFV.contraction_iterate_comap`
-/

open Module Matrix

noncomputable section

namespace BVBFV

variable {m m' : ℕ} {W : GradedSpace.{0}}

/-- The lines of one degree. -/
theorem degree_of_mem_filter {deg : Fin m → ℤ} {d : ℤ} {t : Fin m}
    (h : t ∈ (Finset.univ.filter fun t => deg t = d).toList) : deg t = d :=
  (Finset.mem_filter.1 (Finset.mem_toList.1 h)).2

/-- The substitution `t ↦ A t` of the coordinates on lines, the parameters being kept. -/
def lineChange (W : GradedSpace.{0}) (deg : Fin m → ℤ) (deg' : Fin m' → ℤ)
    (A : Matrix (Fin m) (Fin m') ℝ) :
    GradedMap (W.prod (lineSpace deg')) (W.prod (lineSpace deg)) 0 where
  components
    | Sum.inl i => [⟨Sum.inl i, LinearMap.id (R := ℝ) (M := W.space i)⟩]
    | Sum.inr r => ((Finset.univ : Finset (Fin m)).filter fun t => deg t = (lineSpace deg').degree r).toList.map fun t =>
        ⟨Sum.inr t, (A t r • LinearMap.id : ℝ →ₗ[ℝ] ℝ)⟩
  degree_eq
    | Sum.inl _, _, hc => by obtain rfl := List.mem_singleton.1 hc; exact (add_zero _).symm
    | Sum.inr r, _, hc => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
      exact (degree_of_mem_filter ht).trans (add_zero _).symm

variable {deg : Fin m → ℤ} {deg' : Fin m' → ℤ} {A : Matrix (Fin m) (Fin m') ℝ}
  {R : Type*} [CommRing R]

/-- The substitution keeps a parameter. -/
theorem comap_lineChange_param (f : List (W.prod (lineSpace deg)).Point → R) (x : W.Point)
    (l : List (W.prod (lineSpace deg')).Point) :
    comap (lineChange W deg deg' A) f (⟨Sum.inl x.1, x.2⟩ :: l) =
      comap (lineChange W deg deg' A) (insertion ⟨Sum.inl x.1, x.2⟩ f) l := by
  rw [comap_cons]
  show (List.map (fun y => comap (lineChange W deg deg' A) (insertion y f) l)
    [⟨Sum.inl x.1, x.2⟩]).sum = _
  simp

/-- On parameters the substitution is the identity. -/
theorem comap_lineChange_map_param (f : List (W.prod (lineSpace deg)).Point → R)
    (l : List W.Point) :
    comap (lineChange W deg deg' A) f (l.map fun x => ⟨Sum.inl x.1, x.2⟩) =
      f (l.map fun x => ⟨Sum.inl x.1, x.2⟩) := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons]
    rw [comap_lineChange_param, ih]
    rfl

/-- The substitution on the coordinate of a line, as a sum. -/
theorem comap_lineChange_line (f : List (W.prod (lineSpace deg)).Point → R) (r : Fin m') (x : ℝ)
    (l : List (W.prod (lineSpace deg')).Point) :
    comap (lineChange W deg deg' A) f (⟨Sum.inr r, x⟩ :: l) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin m => deg t = deg' r),
        comap (lineChange W deg deg' A) (insertion ⟨Sum.inr t, (A t r * x : ℝ)⟩ f) l :=
  ((comap_cons ..).trans (congrArg List.sum
    ((List.map_map ..).trans (List.map_map ..)))).trans (Finset.sum_map_toList _ _)

/-- A formal functional on a multiple of the unit of a line. -/
theorem insertion_line_smul {f : List (W.prod (lineSpace deg)).Point → ℂ}
    (hf : f ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ) (t : Fin m) (x : ℝ) :
    insertion ⟨Sum.inr t, x⟩ f = (x : ℂ) • insertion (linePoint deg W t) f :=
  funext fun k => (congrArg (fun y : ℝ => f (⟨Sum.inr t, y⟩ :: k)) (mul_one x).symm).trans
    ((hf.2.1 [] k (Sum.inr t) x (1 : ℝ)).trans Complex.real_smul)

/-- The substitution of a formal functional on the coordinate of a line. -/
theorem comap_lineChange_line_of_mem {f : List (W.prod (lineSpace deg)).Point → ℂ}
    (hf : f ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ)
    (hA : ∀ t r, A t r ≠ 0 → deg t = deg' r) (r : Fin m') (x : ℝ)
    (l : List (W.prod (lineSpace deg')).Point) :
    comap (lineChange W deg deg' A) f (⟨Sum.inr r, x⟩ :: l) =
      (x : ℂ) * ∑ t, (A t r : ℂ) *
        comap (lineChange W deg deg' A) (insertion (linePoint deg W t) f) l := by
  refine (comap_lineChange_line f r x l).trans ?_
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
    (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_)
  · refine ((congrArg (comap (lineChange W deg deg' A) · l) (insertion_line_smul hf t _)).trans
      (congrFun (comap_smul ..) l)).trans ?_
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  · simp [show A t r = 0 from by_contra fun h => ht (by simp [hA t r h])]

/-- The coefficients of the quadratic function in new coordinates. -/
theorem sum_filter_quadratic {q : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t r, A t r ≠ 0 → deg t = deg' r) (c : ℂ) (r s : Fin m') (x y : ℝ) :
    ∑ t ∈ Finset.univ.filter (fun t => deg t = deg' r),
        ∑ t' ∈ Finset.univ.filter (fun t' => deg t' = deg' s),
          c * ((A t r * x * (A t' s * y) * q t t' : ℝ) : ℂ) =
      c * ((x * y * (Aᵀ * q * A) r s : ℝ) : ℂ) := by
  simp only [← Finset.mul_sum]
  norm_cast
  congr 1
  norm_cast
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  rw [Finset.sum_filter_of_ne fun t _ h => hA t r fun h0 => h (by simp [h0])]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_filter_of_ne fun t' _ h => hA t' s fun h0 => h (by simp [h0])]
  exact Finset.sum_congr rfl fun t' _ => by ring

/-- **The quadratic function in new coordinates.** -/
theorem comap_lineChange_lineQuadratic {q : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t r, A t r ≠ 0 → deg t = deg' r) (c : ℂ) :
    comap (lineChange W deg deg' A) (lineQuadratic deg q c W) =
      lineQuadratic deg' (Aᵀ * q * A) c W := by
  funext l
  by_cases hl : l.length = 2
  swap
  · rw [comap_of_length_ne _ (lineQuadratic_of_length_ne c) l hl,
      lineQuadratic_of_length_ne c l hl]
  obtain ⟨⟨i | r, x⟩, ⟨j | s, y⟩, rfl⟩ := List.length_eq_two.1 hl
  · exact (comap_lineChange_param _ ⟨i, x⟩ _).trans
      ((comap_lineChange_param _ ⟨j, y⟩ _).trans ((comap_nil ..).trans rfl))
  · exact (comap_lineChange_param _ ⟨i, x⟩ _).trans ((comap_lineChange_line ..).trans
      (Finset.sum_eq_zero fun t _ => (comap_nil ..).trans rfl))
  · exact (comap_lineChange_line ..).trans (Finset.sum_eq_zero fun t _ =>
      (comap_lineChange_param _ ⟨j, y⟩ _).trans ((comap_nil ..).trans rfl))
  · refine (comap_lineChange_line ..).trans ((Finset.sum_congr rfl fun t _ =>
      (comap_lineChange_line ..).trans (Finset.sum_congr rfl fun t' _ => comap_nil ..)).trans ?_)
    exact sum_filter_quadratic hA c r s x y

/-! ### Contractions -/

/-- A contraction of a formal functional is a formal functional. -/
theorem contraction_mem {q : Matrix (Fin m) (Fin m) ℝ}
    {f : List (W.prod (lineSpace deg)).Point → ℂ}
    (hf : f ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ) :
    contraction deg q W f ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ := by
  rw [contraction_eq_sum]
  exact Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (insertion_mem (insertion_mem hf _) _)

/-- A substitution passes a finite sum. -/
theorem comap_finset_sum {W' : GradedSpace.{0}} (M : GradedMap W' W 0) {ι : Type*} (s : Finset ι)
    (p : ι → List W.Point → R) : comap M (∑ i ∈ s, p i) = ∑ i ∈ s, comap M (p i) :=
  map_sum (AddMonoidHom.mk' (comap M) (comap_add M)) p s

/-- **A contraction in new coordinates.** -/
theorem contraction_comap {q : Matrix (Fin m) (Fin m) ℝ} {q' : Matrix (Fin m') (Fin m') ℝ}
    (hA : ∀ t r, A t r ≠ 0 → deg t = deg' r) (hq : A * q'⁻¹ * Aᵀ = q⁻¹)
    {f : List (W.prod (lineSpace deg)).Point → ℂ}
    (hf : f ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ) :
    contraction deg' q' W (comap (lineChange W deg deg' A) f) =
      comap (lineChange W deg deg' A) (contraction deg q W f) := by
  funext l
  have hexp : ∀ t s, (q⁻¹ t s : ℂ) = ∑ r, ∑ r', (A t r : ℂ) * (q'⁻¹ r r' : ℂ) * (A s r' : ℂ) :=
    fun t s => by
      rw [← hq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      push_cast
      exact Finset.sum_comm
  rw [contraction_eq_sum (q := q)]
  simp only [comap_finset_sum, comap_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hexp,
    Finset.sum_mul]
  show ∑ r, ∑ r', (q'⁻¹ r r' : ℂ) * comap (lineChange W deg deg' A) f
    (⟨Sum.inr r, (1 : ℝ)⟩ :: ⟨Sum.inr r', (1 : ℝ)⟩ :: l) = _
  simp only [comap_lineChange_line_of_mem hf hA,
    fun t => comap_lineChange_line_of_mem (insertion_mem hf (linePoint deg W t)) hA,
    Complex.ofReal_one, one_mul, Finset.mul_sum]
  rw [eq_comm, Finset.sum_congr rfl fun t _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl fun t _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **All contractions in new coordinates**, with a scalar. -/
theorem contraction_iterate_comap {q : Matrix (Fin m) (Fin m) ℝ}
    {q' : Matrix (Fin m') (Fin m') ℝ}
    (hA : ∀ t r, A t r ≠ 0 → deg t = deg' r) (hq : A * q'⁻¹ * Aᵀ = q⁻¹) (c : ℂ)
    {f : List (W.prod (lineSpace deg)).Point → ℂ}
    (hf : f ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ) (k : ℕ) :
    (contraction deg' q' W)^[k] (c • comap (lineChange W deg deg' A) f) =
      c • comap (lineChange W deg deg' A) ((contraction deg q W)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have hs : contraction deg' q' W (c • comap (lineChange W deg deg' A) f) =
        c • comap (lineChange W deg deg' A) (contraction deg q W f) := by
      rw [← contraction_comap hA hq hf]
      funext l
      simp only [contraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hs, ih (contraction_mem hf)]

/-! ### Restrictions to adapted families -/

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}

/-- The restriction to a fibre on a residual vector. -/
theorem comap_fibreInclusion_inl (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (e : Fin m → Σ g, V g)
    (F : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ) (g : ULift ℤ) (x : V₀ g.down)
    (l : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point) :
    comap (fibreInclusion (B := B) Φ e) F (⟨Sum.inl (Sum.inl g), x⟩ :: l) =
      comap (fibreInclusion (B := B) Φ e) (insertion ⟨Sum.inl g, Φ g.down x⟩ F) l := by
  rw [comap_cons]
  show (List.map (fun y => comap (fibreInclusion (B := B) Φ e) (insertion y F) l)
    [⟨Sum.inl g, Φ g.down x⟩]).sum = _
  simp

/-- The restriction to a fibre on a parameter. -/
theorem comap_fibreInclusion_inr (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (e : Fin m → Σ g, V g)
    (F : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ) (i : B.Index) (x : B.space i)
    (l : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point) :
    comap (fibreInclusion (B := B) Φ e) F (⟨Sum.inl (Sum.inr i), x⟩ :: l) =
      comap (fibreInclusion (B := B) Φ e) (insertion ⟨Sum.inr i, x⟩ F) l := by
  rw [comap_cons]
  show (List.map (fun y => comap (fibreInclusion (B := B) Φ e) (insertion y F) l)
    [⟨Sum.inr i, x⟩]).sum = _
  simp

/-- The restriction to a fibre on the coordinate of a line. -/
theorem comap_fibreInclusion_line (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (e : Fin m → Σ g, V g)
    (F : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ) (r : Fin m) (x : ℝ)
    (l : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point) :
    comap (fibreInclusion (B := B) Φ e) F (⟨Sum.inr r, x⟩ :: l) =
      comap (fibreInclusion (B := B) Φ e) (insertion (leftPoint B (x • (e r).2)) F) l := by
  rw [comap_cons]
  show (List.map (fun y => comap (fibreInclusion (B := B) Φ e) (insertion y F) l)
    [leftPoint B (x • (e r).2)]).sum = _
  simp

/-- **The restriction to another adapted family.** -/
theorem comap_lineChange_fibreInclusion {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {u u' : GradedBasis V₀}
    {e f : Fin m → Σ g, V g} {e' f' : Fin m' → Σ g, V g} {v v' : GradedBasis V}
    (h : IsAdapted b Φ L u e f v) (h' : IsAdapted b Φ L u' e' f' v')
    (hdeg : ∀ g h, g + h ≠ -1 → b g h = 0)
    {F : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    (hF : F ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) ℂ) :
    comap (lineChange _ (fun r => (e r).1) (fun r => (e' r).1)
        (Matrix.of fun t r => b (e' r).1 (f t).1 (e' r).2 (f t).2))
        (comap (fibreInclusion (B := B) Φ e) F) =
      comap (fibreInclusion (B := B) Φ e') F := by
  funext l
  induction l generalizing F with
  | nil => simp
  | cons p l ih =>
    obtain ⟨i, x⟩ := p
    rcases i with (g | i) | r
    · refine (comap_lineChange_param _ (⟨Sum.inl g, x⟩ :
        ((GradedSpace.ofDegrees V₀).prod B).Point) _).trans (Eq.trans ?_
        ((ih (insertion_mem hF _)).trans (comap_fibreInclusion_inl Φ e' F g x l).symm))
      exact congrArg (comap _ · l) (funext fun k => comap_fibreInclusion_inl Φ e F g x k)
    · refine (comap_lineChange_param _ (⟨Sum.inr i, x⟩ :
        ((GradedSpace.ofDegrees V₀).prod B).Point) _).trans (Eq.trans ?_
        ((ih (insertion_mem hF _)).trans (comap_fibreInclusion_inr Φ e' F i x l).symm))
      exact congrArg (comap _ · l) (funext fun k => comap_fibreInclusion_inr Φ e F i x k)
    · refine (comap_lineChange_line_of_mem (comap_mem _ hF)
        (fun t r hne => h.degree_change hdeg hne) r x l).trans
        (Eq.trans ?_ (comap_fibreInclusion_line Φ e' F r x l).symm)
      let G : ∀ k, V k →ₗ[ℝ] ℂ := fun k =>
        { toFun := fun y => comap (fibreInclusion (B := B) Φ e') (insertion (leftPoint B y) F) l
          map_add' := fun y y' => by
            rw [show insertion (leftPoint B (y + y')) F =
              insertion (leftPoint B y) F + insertion (leftPoint B y') F from
              funext fun p => hF.1 [] p (Sum.inl ⟨_⟩) y y', comap_add]
            rfl
          map_smul' := fun c y => by
            rw [show insertion (leftPoint B (c • y)) F =
              (algebraMap ℝ ℂ c) • insertion (leftPoint B y) F from
              funext fun p => (hF.2.1 [] p (Sum.inl ⟨_⟩) c y).trans (Algebra.smul_def c _), comap_smul]
            exact (Algebra.smul_def c _).symm }
      show _ = G _ ((show ℝ from x) • (e' r).2)
      rw [map_smul, h.linear_expansion G (h'.mem r), Complex.real_smul]
      refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
      rw [Complex.real_smul]
      refine congrArg _ ?_
      show _ = comap (fibreInclusion (B := B) Φ e') (insertion (leftPoint B (e t).2) F) l
      rw [← ih (insertion_mem hF _)]
      congr 1
      funext k
      exact (comap_fibreInclusion_line Φ e F t 1 k).trans (by rw [one_smul])

end BVBFV
