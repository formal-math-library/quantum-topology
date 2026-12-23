import Canon.Lemmas.AdditionalLemmas.PlanePullback.PlanePath

/-!
# The component of a pullback

The pullback of a structured bordism along a function of the plane that goes forward through its
intervals is in the component of the bordism.

## Main definitions

* `AdditionalLemmas.IsForward`: the functions that go forward.

## Main results

* `AdditionalLemmas.IsForward.mk_eq_mk`: the component of the pullback.
-/

open Set Function HigherBord Bundle AdditionalLemmas.PBordSegal CategoryTheory Simplicial Opposite
open scoped ContDiff

namespace AdditionalLemmas

section Scale

variable {k : ℕ}

/-- The images of intervals under the affine map `x ↦ ρ x + ν`. -/
def scaleInt (A : IntSimplex k 0) {ρ : ℝ} (hρ : 0 < ρ) (ν : ℝ) : IntSimplex k 0 where
  a c s := ρ * A.a c s + ν
  b c s := ρ * A.b c s + ν
  smooth_a c := ((ExtSimplex.isSmooth_const _).mul (A.smooth_a c)).add (ExtSimplex.isSmooth_const _)
  smooth_b c := ((ExtSimplex.isSmooth_const _).mul (A.smooth_b c)).add (ExtSimplex.isSmooth_const _)
  lt c s := by gcongr; exact A.lt c s
  a_mono c c' h s := by gcongr; exact A.a_mono c c' h s
  b_mono c c' h s := by gcongr; exact A.b_mono c c' h s

/-- The common parts of the intervals of two tuples. -/
def meetInt (I J : IntSimplex k 0)
    (h : ∀ c, max (I.a c pt) (J.a c pt) < min (I.b c pt) (J.b c pt)) : IntSimplex k 0 where
  a c _ := max (I.a c pt) (J.a c pt)
  b c _ := min (I.b c pt) (J.b c pt)
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt c _ := h c
  a_mono c c' h _ := max_le_max (I.a_mono c c' h pt) (J.a_mono c c' h pt)
  b_mono c c' h _ := min_le_min (I.b_mono c c' h pt) (J.b_mono c c' h pt)

/-- The hulls of the intervals of two tuples. -/
def hullInt (I J : IntSimplex k 0) : IntSimplex k 0 where
  a c _ := min (I.a c pt) (J.a c pt)
  b c _ := max (I.b c pt) (J.b c pt)
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt c _ := ((min_le_left _ _).trans_lt (I.lt c pt)).trans_le (le_max_left _ _)
  a_mono c c' h _ := min_le_min (I.a_mono c c' h pt) (J.a_mono c c' h pt)
  b_mono c c' h _ := max_le_max (I.b_mono c c' h pt) (J.b_mono c c' h pt)

/-- The affine change of the coordinate, on the scaled intervals. -/
theorem le_sub_div_iff {ρ ν α x : ℝ} (hρ : 0 < ρ) : α ≤ (x - ν) / ρ ↔ ρ * α + ν ≤ x := by
  rw [le_div_iff₀ hρ, le_sub_iff_add_le, mul_comm]

theorem sub_div_le_iff {ρ ν α x : ℝ} (hρ : 0 < ρ) : (x - ν) / ρ ≤ α ↔ x ≤ ρ * α + ν := by
  rw [div_le_iff₀ hρ, sub_le_iff_le_add, mul_comm]

/-- Two pairs of ordered intervals overlap after an affine change of the coordinate. -/
theorem exists_scaleInt (hk : k = 1) (I A : IntSimplex k 0) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (ν : ℝ) (I' : IntSimplex k 0),
      (∀ c, Icc (I'.a c pt) (I'.b c pt) ⊆ Icc (I.a c pt) (I.b c pt)) ∧
      ∀ c, Icc (I'.a c pt) (I'.b c pt) ⊆
        Icc ((scaleInt A hρ ν).a c pt) ((scaleInt A hρ ν).b c pt) := by
  subst hk
  let x : IntSimplex 1 0 → Fin 2 → ℝ := fun I c => dividingPoint I (c + 1) 3 c pt
  have hx : ∀ I, x I 0 < x I 1 := fun I =>
    dividingPoint_lt I (by decide) (by decide) (by decide) pt
  have hmem : ∀ I c, x I c ∈ Ioo (I.a c pt) (I.b c pt) := fun I c =>
    dividingPoint_mem I (Nat.succ_pos _) (by omega) c pt
  let ρ : ℝ := (x I 1 - x I 0) / (x A 1 - x A 0)
  have hρ : 0 < ρ := div_pos (sub_pos.2 (hx I)) (sub_pos.2 (hx A))
  have hρx : ∀ c, x I c = ρ * x A c + (x I 0 - ρ * x A 0) := fun c => by
    have h : ρ * (x A 1 - x A 0) = x I 1 - x I 0 := div_mul_cancel₀ _ (sub_pos.2 (hx A)).ne'
    fin_cases c
    · simp
    · change x I 1 = ρ * x A 1 + _
      linarith
  refine ⟨ρ, hρ, x I 0 - ρ * x A 0, meetInt I (scaleInt A hρ _) fun c => ?_,
    fun c => Icc_subset_Icc (le_max_left _ _) (min_le_left _ _),
    fun c => Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)⟩
  have h := hmem I c
  have h₁ : (scaleInt A hρ (x I 0 - ρ * x A 0)).a c pt < x I c :=
    (add_lt_add_left (mul_lt_mul_of_pos_left (hmem A c).1 hρ) _).trans_eq (hρx c).symm
  have h₂ : x I c < (scaleInt A hρ (x I 0 - ρ * x A 0)).b c pt :=
    (hρx c).trans_lt (add_lt_add_left (mul_lt_mul_of_pos_left (hmem A c).2 hρ) _)
  exact max_lt (lt_min (h.1.trans h.2) (h.1.trans h₂)) (lt_min (h₁.trans h.2) (h₁.trans h₂))

end Scale

variable {n d : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {f v : ((PBordStr F E n d).obj K) _⦋0⦌} {p q : Fin d}
  {ε : (ℕ → ℝ) × (Fin d → ℝ) → (ℕ → ℝ) × (Fin d → ℝ)}

/-- The pullback along the identity is the bordism itself. -/
theorem isPlaneVertex_self {k : Fin d → ℕ} (f : StableStrSimplex F E n d k 0) :
    IsPlaneVertex p q ε f f (f.1.1 p) (f.1.1 q) (fun x _ => x) (fun y => y) fun _ _ => 0 where
  fst := rfl
  snd := rfl
  others _ _ _ := rfl
  graph := by
    have h₁ : planeMap (l := 0) p q (fun x _ _ => x) (fun y _ => y) = fun t _ => t :=
      funext fun t => funext fun s => by simp [planeMap]
    have h₂ : planeForm (l := 0) p q (fun _ _ _ => 0) = fun _ _ => 0 :=
      funext fun t => funext fun s => by simp [planeForm]
    have h₃ : ∀ z : GraphInf F E d 0, shear (fun t _ => t) (fun _ _ => 0) ε z = z := fun z =>
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
        (by simp [shear])) rfl
    refine Set.ext fun z => ?_
    rw [planeGraph, h₁, h₂, Set.mem_ofPred_eq, h₃, iff_and_self]
    intro hz
    obtain ⟨r, σ, hI, hS⟩ := f.2
    rw [← hS] at hz
    obtain ⟨x, rfl⟩ := hz
    rw [← hI]
    exact σ.subset_box _ x.2.1

/-- **The last step**: the pullback along an affine change of the first coordinate, with a constant
second one, is in the component of the bordism. -/
theorem mk_eq_mk_of_scale (hpq : (q : ℕ) = p + 1) (hq : (K.unop q).len = 0) (hε : IsField f q ε)
    {ρ ν c : ℝ} (hρ : 0 < ρ)
    (hc : c ∈ Ioo ((f.1.1 q).a 0 pt) ((f.1.1 q).b (Fin.last _) pt))
    (hv : IsPlaneVertex p q ε f v (scaleInt (f.1.1 p) hρ ν) (f.1.1 q) (fun x _ => (x - ν) / ρ)
      (fun _ => c) fun _ _ => (0, 1)) : SSet.π₀.mk v = SSet.π₀.mk f := by
  let A : IntSimplex (K.unop p).len 0 := f.1.1 p
  let B : IntSimplex (K.unop q).len 0 := f.1.1 q
  let G : ℝ → ℝ → ExtSimplex 1 → ℝ := fun x _ s =>
    (x - (1 - weight s) * ν) / ((1 - weight s) * ρ + weight s)
  have hρ' : ∀ s : ℝ, 0 < (1 - Real.smoothTransition s) * ρ + Real.smoothTransition s := fun s => by
    have h₀ := Real.smoothTransition.nonneg s
    have h₁ := Real.smoothTransition.le_one s
    rcases h₀.eq_or_lt with h | h
    · simpa [← h] using hρ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h₁) hρ.le) h
  -- the change of the coordinate, on the ends of the intervals
  have hle : ∀ (α x : ℝ) s, (1 - weight s) * (ρ * α + ν) + weight s * α ≤ x ↔ α ≤ G x 0 s :=
    fun α x s => by
      refine Iff.trans ?_ (le_div_iff₀ (hρ' (s.1 1))).symm
      constructor <;> intro h <;> unfold weight at * <;> linarith
  have hge : ∀ (α x : ℝ) s, x ≤ (1 - weight s) * (ρ * α + ν) + weight s * α ↔ G x 0 s ≤ α :=
    fun α x s => by
      refine Iff.trans ?_ (div_le_iff₀ (hρ' (s.1 1))).symm
      constructor <;> intro h <;> unfold weight at * <;> linarith
  have hG : ∀ x y s, HasDerivAt (G · y s) (1 / ((1 - weight s) * ρ + weight s)) x := fun x y s =>
    ((hasDerivAt_id x).sub_const _).div_const _
  have h : IsPlanePull A B (pathInt (scaleInt A hρ ν) A) (still B 1) G
      (fun y s => (1 - weight s) * c + weight s * y) fun _ _ s => (0, 1 - weight s) := by
    refine ⟨⟨fun e => (e.1 - (1 - Real.smoothTransition (e.2.2 1)) * ν) /
      ((1 - Real.smoothTransition (e.2.2 1)) * ρ + Real.smoothTransition (e.2.2 1)), ?_,
      fun _ _ _ => rfl⟩, ⟨fun e => (1 - Real.smoothTransition (e.2 1)) * c +
        Real.smoothTransition (e.2 1) * e.1, ?_, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have hs : ContDiff ℝ ∞ fun e : ℝ × ℝ × (Fin 2 → ℝ) => Real.smoothTransition (e.2.2 1) :=
        Real.smoothTransition.contDiff.comp (by fun_prop)
      exact (contDiff_fst.sub ((contDiff_const.sub hs).mul contDiff_const)).div
        (((contDiff_const.sub hs).mul contDiff_const).add hs) fun e => (hρ' _).ne'
    · have hs : ContDiff ℝ ∞ fun e : ℝ × (Fin 2 → ℝ) => Real.smoothTransition (e.2 1) :=
        Real.smoothTransition.contDiff.comp (by fun_prop)
      exact ((contDiff_const.sub hs).mul contDiff_const).add (hs.mul contDiff_fst)
    · have := continuous_weight
      fun_prop
    · intro s z hz
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hz
      rw [pathInt_a] at h₁
      rw [pathInt_b] at h₂
      rw [still_a, still_b] at h₃
      refine ⟨⟨lt_of_not_ge fun h => h₁.not_ge ((hge _ _ _).2 h),
        lt_of_not_ge fun h => h₂.not_ge ((hle _ _ _).2 h)⟩, ?_⟩
      exact convex_Ioo _ _ hc h₃ (sub_nonneg.2 (weight_mem s).2) (weight_mem s).1
        (sub_add_cancel _ _)
    · intro s z hz hz'
      obtain ⟨i, h₁, h₂⟩ := mem_iUnion.1 hz'
      rw [pathInt_a] at h₁
      rw [pathInt_b] at h₂
      exact mem_iUnion.2 ⟨i, (hle _ _ _).1 h₁, (hge _ _ _).1 h₂⟩
    · intro s z _
      rw [(hG z.1 z.2 s).deriv]
      exact .inr (.inl (one_div_pos.2 (hρ' _)).ne')
    · intro s z _ u v e h₁ h₂
      have hH : HasDerivAt (fun y => (1 - weight s) * c + weight s * y) (weight s * 1) z.2 :=
        ((hasDerivAt_id _).const_mul _).const_add _
      rw [hH.deriv] at h₂
      obtain rfl : v = 0 := by linarith
      rw [(hG z.1 z.2 s).deriv] at h₁
      simpa [(hρ' (s.1 1)).ne', weight] using h₁
  have h := h.exists_vertex (v := v) hpq hq hε
  simp only [spatial_pathInt_zero, spatial_pathInt_one, spatial_still, G, weight_zero, weight_one,
    sub_self, zero_mul, zero_add, sub_zero, one_mul, add_zero, div_one] at h
  obtain ⟨w, hw, hvw⟩ := h hv
  rw [hvw, show w = f from hw.eq (isPlaneVertex_self _)]

/-- The function `G` of the plane goes forward through the intervals `A`: it is in the `c`-th of
them over the `c`-th interval of `I`, it does not fall in the direction `x` and rises wherever it is
not in one of them, and in the direction `y` it moves against `κ`. -/
structure IsForward {k k' : ℕ} (A I : IntSimplex k 0) (J : IntSimplex k' 0) (G : ℝ → ℝ → ℝ)
    (κ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ fun z : ℝ × ℝ => G z.1 z.2
  box : ∀ z ∈ planarBox I J pt, G z.1 z.2 ∈ Ioo (A.a 0 pt) (A.b (Fin.last _) pt)
  cut : ∀ z ∈ planarBox I J pt, ∀ c, z.1 ∈ Icc (I.a c pt) (I.b c pt) →
    G z.1 z.2 ∈ Icc (A.a c pt) (A.b c pt)
  nonneg : ∀ z ∈ planarBox I J pt, 0 ≤ deriv (G · z.2) z.1
  move : ∀ z ∈ planarBox I J pt, G z.1 z.2 ∈ cuts A pt ∨ deriv (G · z.2) z.1 ≠ 0
  turn : ∀ z ∈ planarBox I J pt, deriv (G z.1 ·) z.2 * κ < 0

/-- **The component of a pullback**: the pullback along a function that goes forward is in the
component of the bordism. -/
theorem IsForward.mk_eq_mk (hpq : (q : ℕ) = p + 1) (hp : (K.unop p).len = 1)
    (hq : (K.unop q).len = 0) (hε : IsField f q ε) {I : IntSimplex (K.unop p).len 0}
    {J : IntSimplex (K.unop q).len 0} {G : ℝ → ℝ → ℝ} {κ c : ℝ} (h : IsForward (f.1.1 p) I J G κ)
    (hc : c ∈ Ioo ((f.1.1 q).a 0 pt) ((f.1.1 q).b (Fin.last _) pt))
    (hv : IsPlaneVertex p q ε f v I J G (fun _ => c) fun _ _ => (κ, 0)) :
    SSet.π₀.mk v = SSet.π₀.mk f := by
  let A : IntSimplex (K.unop p).len 0 := f.1.1 p
  let B : IntSimplex (K.unop q).len 0 := f.1.1 q
  obtain ⟨ρ, hρ, ν, I', hI, hI'⟩ := exists_scaleInt hp I A
  -- the first intervals shrink
  have h₁ : IsPlanePull A B I J (fun x y _ => G x y) (fun _ _ => c) fun _ _ _ => (κ, 0) := by
    refine isPlanePull_const ⟨fun e => G e.1 e.2.1, ?_, fun _ _ _ => rfl⟩ continuous_const
      (fun s z hz => ?_) (fun s z hz hz' => ?_) (fun s z hz => ?_) fun s z hz => ?_
    · exact h.smooth.comp (contDiff_fst.prodMk contDiff_snd.fst)
    · exact ⟨h.box z (Subsingleton.elim s pt ▸ hz), hc⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
      rw [Subsingleton.elim s pt] at hz hi
      exact mem_iUnion.2 ⟨i, h.cut z hz i hi⟩
    · exact h.move z (Subsingleton.elim s pt ▸ hz)
    · have := h.turn z (Subsingleton.elim s pt ▸ hz)
      simp only [mul_zero, zero_sub]
      exact neg_ne_zero.2 this.ne
  obtain ⟨w₁, hw₁, e₁⟩ := exists_intervals hpq hq hε h₁ (fun _ => subset_rfl) hI
    (fun _ => subset_rfl) (fun _ => subset_rfl) hv
  -- the function becomes affine
  have h₂ : IsPlanePull A B (still I' 1) (still J 1)
      (fun x y s => (1 - weight s) * G x y + weight s * ((x - ν) / ρ)) (fun _ _ => c)
      fun _ _ s => ((1 - weight s) * κ, weight s) := by
    have hI₀ := fun c => (Icc_subset_Icc_iff (I'.lt c pt).le).1 (hI c)
    have hI₁ := fun c => (Icc_subset_Icc_iff (I'.lt c pt).le).1 (hI' c)
    have hbox : ∀ s, ∀ z ∈ planarBox (still I' 1) (still J 1) s, z ∈ planarBox I J pt ∧
        (z.1 - ν) / ρ ∈ Ioo (A.a 0 pt) (A.b (Fin.last _) pt) := fun s z hz => by
      obtain ⟨hz₁, hz₂⟩ := hz
      rw [still_a, still_b] at hz₁ hz₂
      exact ⟨⟨⟨(hI₀ 0).1.trans_lt hz₁.1, hz₁.2.trans_le (hI₀ _).2⟩, hz₂⟩,
        lt_of_not_ge fun h => ((hI₁ 0).1.trans_lt hz₁.1).not_ge ((sub_div_le_iff hρ).1 h),
        lt_of_not_ge fun h => (hz₁.2.trans_le (hI₁ _).2).not_ge ((le_sub_div_iff hρ).1 h)⟩
    have hG₁ : ∀ x y s, HasDerivAt (fun x => (1 - weight s) * G x y + weight s * ((x - ν) / ρ))
        ((1 - weight s) * deriv (G · y) x + weight s * (1 / ρ)) x := fun x y s =>
      ((((h.smooth.comp (f := fun x => (x, y)) (by fun_prop)).differentiable (by simp)
        x).hasDerivAt).const_mul _).add ((((hasDerivAt_id x).sub_const _).div_const _).const_mul _)
    have hG₂ : ∀ x y s, HasDerivAt (fun y => (1 - weight s) * G x y + weight s * ((x - ν) / ρ))
        ((1 - weight s) * deriv (G x ·) y) y := fun x y s =>
      ((((h.smooth.comp (f := fun y => (x, y)) (by fun_prop)).differentiable (by simp)
        y).hasDerivAt).const_mul _).add_const _
    refine isPlanePull_const ⟨fun e => (1 - Real.smoothTransition (e.2.2 1)) * G e.1 e.2.1 +
      Real.smoothTransition (e.2.2 1) * ((e.1 - ν) / ρ), ?_, fun _ _ _ => rfl⟩ ?_
      (fun s z hz => ?_) (fun s z hz hz' => ?_) (fun s z hz => ?_) fun s z hz => ?_
    · have hs : ContDiff ℝ ∞ fun e : ℝ × ℝ × (Fin 2 → ℝ) => Real.smoothTransition (e.2.2 1) :=
        Real.smoothTransition.contDiff.comp (by fun_prop)
      exact ((contDiff_const.sub hs).mul (h.smooth.comp (contDiff_fst.prodMk
        contDiff_snd.fst))).add (hs.mul ((contDiff_fst.sub contDiff_const).div_const _))
    · have := continuous_weight
      fun_prop
    · exact ⟨convex_Ioo _ _ (h.box z (hbox s z hz).1) (hbox s z hz).2
        (sub_nonneg.2 (weight_mem s).2) (weight_mem s).1 (sub_add_cancel _ _), hc⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
      rw [still_a, still_b] at hi
      exact mem_iUnion.2 ⟨i, convex_Icc _ _ (h.cut z (hbox s z hz).1 i (hI i hi))
        ⟨(le_sub_div_iff hρ).2 (hI' i hi).1, (sub_div_le_iff hρ).2 (hI' i hi).2⟩
        (sub_nonneg.2 (weight_mem s).2) (weight_mem s).1 (sub_add_cancel _ _)⟩
    · rcases (weight_mem s).1.eq_or_lt with hs | hs
      · rw [(hG₁ z.1 z.2 s).deriv, ← hs]
        simpa using h.move z (hbox s z hz).1
      · rw [(hG₁ z.1 z.2 s).deriv]
        exact .inr (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (weight_mem s).2)
          (h.nonneg z (hbox s z hz).1)) (by positivity)).ne'
    · rw [(hG₁ z.1 z.2 s).deriv, (hG₂ z.1 z.2 s).deriv]
      have h₁ := h.nonneg z (hbox s z hz).1
      have h₂ := h.turn z (hbox s z hz).1
      have h₃ := sub_nonneg.2 (weight_mem s).2
      refine ne_of_gt ?_
      rcases (weight_mem s).1.eq_or_lt with hs | hs
      · rw [← hs]
        linarith
      · have h₄ : 0 < weight s * (1 / ρ) * weight s := by positivity
        nlinarith [mul_nonneg (mul_nonneg h₃ h₁) hs.le,
          mul_nonneg (mul_nonneg h₃ h₃) (neg_pos.2 h₂).le]
  have h₂ := h₂.exists_vertex (v := w₁) hpq hq hε
  simp only [spatial_still, weight_zero, weight_one, sub_self, zero_mul, zero_add, sub_zero,
    one_mul, add_zero] at h₂
  obtain ⟨w₂, hw₂, e₂⟩ := h₂ hw₁
  -- the intervals move to those of the bordism
  have h₃ : ∃ Ĵ : IntSimplex (K.unop q).len 0,
      (∀ c, Icc (J.a c pt) (J.b c pt) ⊆ Icc (Ĵ.a c pt) (Ĵ.b c pt)) ∧
      (∀ c, Icc (B.a c pt) (B.b c pt) ⊆ Icc (Ĵ.a c pt) (Ĵ.b c pt)) ∧
      IsPlanePull A B (scaleInt A hρ ν) Ĵ (fun x _ _ => (x - ν) / ρ) (fun _ _ => c)
        fun _ _ _ => (0, 1) := by
    have hd : ∀ x, HasDerivAt (fun x => (x - ν) / ρ) (1 / ρ) x := fun x =>
      ((hasDerivAt_id x).sub_const _).div_const _
    refine ⟨hullInt J B, fun c => Icc_subset_Icc (min_le_left _ _) (le_max_left _ _),
      fun c => Icc_subset_Icc (min_le_right _ _) (le_max_right _ _),
      isPlanePull_const ⟨fun e => (e.1 - ν) / ρ, by fun_prop, fun _ _ _ => rfl⟩ continuous_const
        (fun s z hz => ?_) (fun s z hz hz' => ?_) (fun s z _ => .inr ?_) fun s z _ => ?_⟩
    · obtain rfl : s = pt := Subsingleton.elim _ _
      exact ⟨⟨lt_of_not_ge fun h => hz.1.1.not_ge ((sub_div_le_iff hρ).1 h),
        lt_of_not_ge fun h => hz.1.2.not_ge ((le_sub_div_iff hρ).1 h)⟩, hc⟩
    · obtain rfl : s = pt := Subsingleton.elim _ _
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
      exact mem_iUnion.2 ⟨i, (le_sub_div_iff hρ).2 hi.1, (sub_div_le_iff hρ).2 hi.2⟩
    · rw [(hd _).deriv]
      positivity
    · rw [(hd _).deriv]
      simpa using hρ.ne'
  obtain ⟨Ĵ, hJ, hB, h₃⟩ := h₃
  obtain ⟨w₃, hw₃, e₃⟩ := exists_intervals hpq hq hε h₃ hI' (fun _ => subset_rfl) hJ hB hw₂
  exact e₁.trans (e₂.trans (e₃.trans (mk_eq_mk_of_scale hpq hq hε hρ hc hw₃)))

end AdditionalLemmas
