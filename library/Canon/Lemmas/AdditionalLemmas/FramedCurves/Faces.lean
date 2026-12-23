import Canon.Lemmas.AdditionalLemmas.FramedCurves.Zigzag

/-!
# The pieces of a zigzag

At a place where a zigzag does not lie over the selected intervals it falls into two pieces. Over
the middle interval stand four points, and the pieces of the profile and of its mirror image end in
unions of them.

## Main definitions and results

* `AdditionalLemmas.FramedCurves.IsProfile.pieces`: the two pieces on the sides of a place.
* `AdditionalLemmas.FramedCurves.IsProfile.pieces_gamma`: together they are the whole curve.
* `AdditionalLemmas.FramedCurves.points`: the four points over the middle interval.
* `AdditionalLemmas.FramedCurves.IsProfile.points_gamma`: the ends of the pieces are unions of them.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.FramedCurves

variable {r : ℕ} {ι : Type*} [Finite ι] {p : ι → Fin r → ℝ} {f : ι → ℝ} {φ : ℝ → ℝ}

/-- The two sides of a place. -/
def sides (c : ℝ) : Fin 2 → Set ℝ := ![Iio c, Ioi c]

theorem pairwise_sides (c : ℝ) : Pairwise (Function.onFun Disjoint (sides c)) := by
  refine (pairwise_disjoint_on (sides c)).2 fun i j hij => disjoint_left.2 fun x h1 h2 => ?_
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact lt_asymm (show x < c from h1) h2

/-- At the place `c` the curve does not lie over the selected intervals. -/
def IsOutside (φ : ℝ → ℝ) {k : ℕ} (g : Fin (k + 1) →o Fin 3) (c : ℝ) : Prop :=
  leftEnd (g 0) < φ c → rightEnd (g (Fin.last k)) ≤ φ c

theorem IsProfile.isCut_sides (hφ : IsProfile φ) {k : ℕ} {g : Fin (k + 1) →o Fin 3} {c : ℝ}
    (hc : IsOutside φ g c) (i : Fin 2) :
    IsCut ((cuts 0).reindex g) (fun q => φ q.1) (sides c i) := by
  fin_cases i
  · refine hφ.isCut g isOpen_Iio fun x hx h1 h2 => ?_
    have hx : x ≤ c := closure_minimal Iio_subset_Iic_self isClosed_Iic hx
    exact hx.lt_of_ne fun h => (hc (h ▸ h1)).not_gt (h ▸ h2)
  · refine hφ.isCut g isOpen_Ioi fun x hx h1 h2 => ?_
    have hx : c ≤ x := closure_minimal Ioi_subset_Ici_self isClosed_Ici hx
    exact hx.lt_of_ne' fun h => (hc (h ▸ h1)).not_gt (h ▸ h2)

/-- The two pieces on the sides of a place. -/
def IsProfile.pieces (hφ : IsProfile φ) {k : ℕ} {g : Fin (k + 1) →o Fin 3} {c : ℝ}
    (hc : IsOutside φ g c) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    StableStrTuple (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 2
      (fun _ => k) 0 :=
  tuple (hφ.isCut_sides hc) (pairwise_sides c) hp hf

/-- The whole curve. -/
def IsProfile.whole (hφ : IsProfile φ) {k : ℕ} (g : Fin (k + 1) →o Fin 3)
    (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    StableStrTuple (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 1
      (fun _ => k) 0 :=
  single (hφ.isCut g isOpen_univ fun _ _ _ _ => trivial) hp hf

/-- The two pieces together are the whole curve. -/
theorem IsProfile.pieces_gamma (hφ : IsProfile φ) {k : ℕ} {g : Fin (k + 1) →o Fin 3} {c : ℝ}
    (hc : IsOutside φ g c) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0)
    {e : Fin (2 + 1) → Fin (1 + 1)} (he : ∀ i : Fin 2, e i.succ = 1) :
    (hφ.pieces hc hp hf).gamma e = hφ.whole g hp hf := by
  refine tuple_gamma_eq (hV' := fun _ => hφ.isCut g isOpen_univ fun _ _ _ _ => trivial)
    (hd' := Subsingleton.pairwise) e (fun β j hβ x hx s hs => ⟨trivial, .of_forall fun _ => rfl⟩)
    fun j x _ s hs => ⟨?_, .of_forall fun _ => rfl⟩
  obtain rfl := Fin.fin_one_eq_zero j
  refine mem_iUnion.2 ?_
  rcases lt_trichotomy x c with h | rfl | h
  · exact ⟨0, mem_iUnion.2 ⟨he 0, h⟩⟩
  · exact absurd (hs 0).2 (hc (hs 0).1).not_gt
  · exact ⟨1, mem_iUnion.2 ⟨he 1, h⟩⟩

theorem IsOutside.comp {k k' : ℕ} {g : Fin (k + 1) →o Fin 3} {c : ℝ} (hc : IsOutside φ g c)
    (e : Fin (k' + 1) →o Fin (k + 1)) : IsOutside φ (g.comp e) c := fun h =>
  ((cuts 0).b_mono _ _ (g.monotone (Fin.le_last _)) (ExtSimplex.vertex 0)).trans
    (hc (((cuts 0).a_mono _ _ (g.monotone (Fin.zero_le _)) (ExtSimplex.vertex 0)).trans_lt h))

/-- The pieces over fewer intervals. -/
theorem IsProfile.pieces_reindex (hφ : IsProfile φ) {k k' : ℕ} {g : Fin (k + 1) →o Fin 3} {c : ℝ}
    (hc : IsOutside φ g c) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0)
    (e : Fin (k' + 1) →o Fin (k + 1)) :
    (hφ.pieces hc hp hf).reindex (fun _ => e) = hφ.pieces (hc.comp e) hp hf :=
  tuple_reindex e

/-! ### The four places -/

/-- The places of the four points over the middle interval. -/
def places : Fin 4 → Set ℝ := ![Iio (-2), Ioo (-2) 0, Ioo 0 2, Ioi 2]

/-- Selects the middle interval. -/
def centre : Fin 1 →o Fin 3 := OrderHom.const _ 1

theorem middle_mem {x : ℝ} (h1 : -1 / 2 < middle x) (h2 : middle x < 1 / 2) :
    x ≠ -2 ∧ x ≠ 0 ∧ x ≠ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [middle_of_le (by norm_num), profile_of_ge le_rfl] at h2
    norm_num at h2
  · rw [middle_of_le (by norm_num), profile_of_ge (by norm_num)] at h1
    norm_num at h1
  · rw [middle_of_le le_rfl, profile_of_ge (by norm_num)] at h2
    norm_num at h2

theorem isCut_places (β : Fin 4) :
    IsCut ((cuts 0).reindex centre) (fun q => middle q.1) (places β) := by
  fin_cases β
  · refine isProfile_middle.isCut centre isOpen_Iio fun x hx h1 h2 => ?_
    have hx : x ≤ -2 := closure_minimal Iio_subset_Iic_self isClosed_Iic hx
    exact hx.lt_of_ne (middle_mem h1 h2).1
  · refine isProfile_middle.isCut centre isOpen_Ioo fun x hx h1 h2 => ?_
    have hx : x ∈ Icc (-2 : ℝ) 0 := closure_minimal Ioo_subset_Icc_self isClosed_Icc hx
    exact ⟨hx.1.lt_of_ne' (middle_mem h1 h2).1, hx.2.lt_of_ne (middle_mem h1 h2).2.1⟩
  · refine isProfile_middle.isCut centre isOpen_Ioo fun x hx h1 h2 => ?_
    have hx : x ∈ Icc (0 : ℝ) 2 := closure_minimal Ioo_subset_Icc_self isClosed_Icc hx
    exact ⟨hx.1.lt_of_ne' (middle_mem h1 h2).2.1, hx.2.lt_of_ne (middle_mem h1 h2).2.2⟩
  · refine isProfile_middle.isCut centre isOpen_Ioi fun x hx h1 h2 => ?_
    have hx : 2 ≤ x := closure_minimal Ioi_subset_Ici_self isClosed_Ici hx
    exact hx.lt_of_ne' (middle_mem h1 h2).2.2

theorem pairwise_places : Pairwise (Function.onFun Disjoint places) := by
  refine (pairwise_disjoint_on places).2 fun i j hij => disjoint_left.2 fun x h1 h2 => ?_
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | (simp only [places, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mem_Iio,
        mem_Ioo, mem_Ioi] at h1 h2
       linarith)

/-- The four points over the middle interval. -/
def points (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    StableStrTuple (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 4
      (fun _ => 0) 0 :=
  tuple isCut_places pairwise_places hp hf

/-- The points of a zigzag over the middle interval are unions of the four points. -/
theorem IsProfile.points_gamma (hφ : IsProfile φ) {g : Fin 1 →o Fin 3} (hg : g = centre) {c : ℝ}
    (hc : IsOutside φ g c) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) {T : Set ℝ}
    (hT : ∀ x ∈ T, middle =ᶠ[𝓝 x] φ) (hm : ∀ x, -1 / 2 < φ x → φ x < 1 / 2 → x ∈ T)
    {e : Fin (4 + 1) → Fin (2 + 1)}
    (h1 : ∀ β i, e (Fin.succ β) = Fin.succ i → places β ⊆ T ∩ sides c i)
    (h2 : ∀ i, ∀ x ∈ T ∩ sides c i, x ≠ -2 → x ≠ 0 → x ≠ 2 → ∃ β, e (Fin.succ β) = Fin.succ i ∧
      x ∈ places β) : (points hp hf).gamma e = hφ.pieces hc hp hf := by
  subst hg
  refine tuple_gamma_eq (hV' := hφ.isCut_sides hc) (hd' := pairwise_sides c) e
    (fun β i hβ x hx s _ => ⟨(h1 β i hβ hx).2, hT x (h1 β i hβ hx).1⟩) fun i x hx s hs => ?_
  have h0 : -1 / 2 < φ x ∧ φ x < 1 / 2 := hs 0
  have hx' := hm x h0.1 h0.2
  rw [← (hT x hx').self_of_nhds] at h0
  obtain ⟨h3, h4, h5⟩ := middle_mem h0.1 h0.2
  obtain ⟨β, hβ, h6⟩ := h2 i x ⟨hx', hx⟩ h3 h4 h5
  exact ⟨mem_iUnion₂.2 ⟨β, hβ, h6⟩, (hT x hx').symm⟩

theorem profile_lt {x : ℝ} (h : profile x < 1 / 2) : x < 2 := by
  by_contra! h2
  rw [profile_of_ge (by linarith)] at h
  nlinarith

/-- Which of the four places lie on which side. -/
theorem exists_place {u : Fin 4 → Fin 3} {e : Fin (4 + 1) → Fin (2 + 1)}
    (he : ∀ β : Fin 4, e (Fin.succ β) = u β) {x : ℝ} {i : Fin 2} (h1 : x ≠ -2) (h2 : x ≠ 0)
    (h3 : x ≠ 2) (h : (x < -2 → u 0 = i.succ) ∧ (-2 < x → x < 0 → u 1 = i.succ) ∧
      (0 < x → x < 2 → u 2 = i.succ) ∧ (2 < x → u 3 = i.succ)) :
    ∃ β, e (Fin.succ β) = Fin.succ i ∧ x ∈ places β := by
  rcases lt_or_gt_of_ne h1 with h1 | h1
  · exact ⟨0, (he 0).trans (h.1 h1), h1⟩
  rcases lt_or_gt_of_ne h2 with h2 | h2
  · exact ⟨1, (he 1).trans (h.2.1 h1 h2), h1, h2⟩
  rcases lt_or_gt_of_ne h3 with h3 | h3
  · exact ⟨2, (he 2).trans (h.2.2.1 h2 h3), h2, h3⟩
  · exact ⟨3, (he 3).trans (h.2.2.2 h3), h3⟩

/-- The target of the lower half of the zigzag. -/
theorem points_gamma_lower {g : Fin 1 →o Fin 3} (hg : g = centre) (hc : IsOutside profile g (-2))
    (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) {e : Fin (4 + 1) → Fin (2 + 1)}
    (he : ∀ β : Fin 4, e (Fin.succ β) = ![1, 2, 2, 0] β) :
    (points hp hf).gamma e = isProfile_profile.pieces hc hp hf := by
  refine isProfile_profile.points_gamma hg hc hp hf (T := Iio 2)
    (fun x hx => middle_eventuallyEq_of_lt hx) (fun x _ h => profile_lt h) (fun β i h x hx => ?_)
    fun i x hx h3 h4 h5 => exists_place he h3 h4 h5 ?_
  · rw [he] at h
    constructor <;> fin_cases β <;> fin_cases i <;> simp [places, sides] at h hx ⊢ <;> linarith
  · refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;> fin_cases i <;>
      simp [sides] at hx ⊢ <;> linarith

/-- The source of the upper half of the zigzag. -/
theorem points_gamma_upper {g : Fin 1 →o Fin 3} (hg : g = centre) (hc : IsOutside profile g 0)
    (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) {e : Fin (4 + 1) → Fin (2 + 1)}
    (he : ∀ β : Fin 4, e (Fin.succ β) = ![1, 1, 2, 0] β) :
    (points hp hf).gamma e = isProfile_profile.pieces hc hp hf := by
  refine isProfile_profile.points_gamma hg hc hp hf (T := Iio 2)
    (fun x hx => middle_eventuallyEq_of_lt hx) (fun x _ h => profile_lt h) (fun β i h x hx => ?_)
    fun i x hx h3 h4 h5 => exists_place he h3 h4 h5 ?_
  · rw [he] at h
    constructor <;> fin_cases β <;> fin_cases i <;> simp [places, sides] at h hx ⊢ <;> linarith
  · refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;> fin_cases i <;>
      simp [sides] at hx ⊢ <;> linarith

/-- The target of the lower half of the mirror image. -/
theorem points_gamma_lower_neg {g : Fin 1 →o Fin 3} (hg : g = centre)
    (hc : IsOutside (fun x => profile (-x)) g 2) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0)
    {e : Fin (4 + 1) → Fin (2 + 1)} (he : ∀ β : Fin 4, e (Fin.succ β) = ![0, 1, 1, 2] β) :
    (points hp hf).gamma e = isProfile_profile.comp_neg.pieces hc hp hf := by
  refine isProfile_profile.comp_neg.points_gamma hg hc hp hf (T := Ioi (-2))
    (fun x hx => middle_eventuallyEq_of_gt hx) (fun x _ h => neg_lt.1 (profile_lt h))
    (fun β i h x hx => ?_) fun i x hx h3 h4 h5 => exists_place he h3 h4 h5 ?_
  · rw [he] at h
    constructor <;> fin_cases β <;> fin_cases i <;> simp [places, sides] at h hx ⊢ <;> linarith
  · refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;> fin_cases i <;>
      simp [sides] at hx ⊢ <;> linarith

/-- The source of the upper half of the mirror image. -/
theorem points_gamma_upper_neg {g : Fin 1 →o Fin 3} (hg : g = centre)
    (hc : IsOutside (fun x => profile (-x)) g 0) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0)
    {e : Fin (4 + 1) → Fin (2 + 1)} (he : ∀ β : Fin 4, e (Fin.succ β) = ![0, 1, 2, 2] β) :
    (points hp hf).gamma e = isProfile_profile.comp_neg.pieces hc hp hf := by
  refine isProfile_profile.comp_neg.points_gamma hg hc hp hf (T := Ioi (-2))
    (fun x hx => middle_eventuallyEq_of_gt hx) (fun x _ h => neg_lt.1 (profile_lt h))
    (fun β i h x hx => ?_) fun i x hx h3 h4 h5 => exists_place he h3 h4 h5 ?_
  · rw [he] at h
    constructor <;> fin_cases β <;> fin_cases i <;> simp [places, sides] at h hx ⊢ <;> linarith
  · refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;> fin_cases i <;>
      simp [sides] at hx ⊢ <;> linarith

end AdditionalLemmas.FramedCurves
