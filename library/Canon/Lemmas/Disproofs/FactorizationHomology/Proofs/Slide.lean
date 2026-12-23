import Canon.HomologyTheories.Proofs.Descent.DiscLike
import Canon.Lemmas.FactorizationHomology.CollarSlide
import Mathlib.Topology.UnitInterval

/-!
# Isotopies along the collar of a collar-gluing

The part of a manifold below a level of a collar-gluing is pushed, by an isotopy of embeddings in
itself, below any lower level.

## Main result

* `Disproofs.exists_isotopy_of_isCollarGluing`: the isotopy.
-/

open Set Topology FactorizationHomology unitInterval

namespace Disproofs

section Slide

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {f : C(M, ℝ)}

/-- Let `f` be a collar-gluing and `N` a subset that contains the points below a level `t` and
none on this level.  Then there is an isotopy of `N` in itself that ends in the points that lie
below a given lower level `a` or above the level `t`. -/
theorem exists_isotopy_of_isCollarGluing (hf : IsCollarGluing n f) {a t : ℝ} (ha : -1 < a)
    (hat : a ≤ t) (ht : t ≤ 1) {N : Set M} (hN : ∀ x ∈ N, f x ≠ t) (hN' : ∀ x, f x < t → x ∈ N) :
    ∃ H : C(N × I, N), (∀ s, Function.Injective fun x => H (x, s)) ∧ (∀ x, H (x, 0) = x) ∧
      ∀ x, f (H (x, 1)) < a ∨ t < f (H (x, 1)) := by
  classical
  obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_prod_Ioo
  -- the functions that push the heights down
  obtain ⟨c, hc, hca⟩ : ∃ c, -1 < c ∧ c < a := ⟨(a - 1) / 2, by linarith, by linarith⟩
  have htc : 0 < t - c := by linarith
  let l : ℝ := (a - c) / (t - c)
  have hl0 : 0 < l := div_pos (by linarith) htc
  have hl1 : l ≤ 1 := (div_le_one htc).2 (by linarith)
  let k : I → ℝ := fun s => 1 - s * (1 - l)
  have hk0 : ∀ s, 0 < k s := fun s => by
    have h1 := s.2.1
    have h2 := s.2.2
    simp only [k]
    nlinarith
  have hk1 : ∀ s, k s ≤ 1 := fun s => by
    have h1 := s.2.1
    simp only [k]
    nlinarith
  let ρ : I → ℝ → ℝ := fun s y => min y (c + k s * (y - c))
  let τ : I → ℝ → ℝ := fun s y => max y (c + (k s)⁻¹ * (y - c))
  have hρlow : ∀ s y, y ≤ c → ρ s y = y := fun s y hy =>
    min_eq_left (by nlinarith [hk0 s, hk1 s])
  have hρhigh : ∀ s y, c ≤ y → ρ s y = c + k s * (y - c) := fun s y hy =>
    min_eq_right (by nlinarith [hk0 s, hk1 s])
  have hτρ : ∀ s y, τ s (ρ s y) = y := fun s y => by
    have hk := (hk0 s).ne'
    have hk' : 1 ≤ (k s)⁻¹ := (one_le_inv₀ (hk0 s)).2 (hk1 s)
    rcases le_total y c with hy | hy
    · rw [hρlow s y hy]
      exact max_eq_left (by nlinarith)
    · rw [hρhigh s y hy]
      have h : (k s)⁻¹ * (c + k s * (y - c) - c) = y - c := by
        field_simp
        ring
      change max _ (c + (k s)⁻¹ * (c + k s * (y - c) - c)) = y
      rw [h, add_sub_cancel]
      exact max_eq_right (by nlinarith [hk0 s, hk1 s])
  have hρt : ∀ s y, y < t → ρ s y < t := fun s y hy => (min_le_left _ _).trans_lt hy
  have hρ1 : ∀ s y, -1 < y → -1 < ρ s y := fun s y hy => by
    rcases le_total y c with h | h
    · rwa [hρlow s y h]
    · rw [hρhigh s y h]
      nlinarith [hk0 s]
  have hρa : ∀ y, y < t → ρ 1 y < a := fun y hy => by
    rcases le_total y c with h | h
    · rw [hρlow 1 y h]
      linarith
    · rw [hρhigh 1 y h]
      have h1 : k 1 = l := by simp [k]
      have h2 : l * (t - c) = a - c := div_mul_cancel₀ _ htc.ne'
      rw [h1]
      nlinarith
  have hρmem : ∀ s y, y ∈ Ioo (-1 : ℝ) 1 → y < t → ρ s y ∈ Ioo (-1 : ℝ) 1 := fun s y hy hy' =>
    ⟨hρ1 s y hy.1, (hρt s y hy').trans_le ht⟩
  -- the isotopy of the whole manifold, continuous off the level `t`
  let K : M × I → M := fun p => if f p.1 < t then collarSlide φ (ρ p.2) p.1 else p.1
  have hKlow : ∀ x s, f x ≤ c → K (x, s) = x := fun x s hx => by
    change (if f x < t then _ else _) = _
    split_ifs
    · exact collarSlide_of_apply_eq _ hφ (hρlow s _ hx)
    · rfl
  have hKhigh : ∀ x s, t ≤ f x → K (x, s) = x := fun x s hx => if_neg (not_lt.2 hx)
  have hKf : ∀ x s, f x ∈ Ioo (-1 : ℝ) 1 → f x < t → f (K (x, s)) = ρ s (f x) :=
    fun x s hx hx' => (congrArg f (if_pos hx')).trans
      (apply_collarSlide _ hφ hx (hρmem s _ hx hx'))
  have hKt : ∀ x s, f x < t → f (K (x, s)) < t := fun x s hx => by
    rcases lt_or_ge (-1) (f x) with h | h
    · rw [hKf x s ⟨h, hx.trans_le ht⟩ hx]
      exact hρt s _ hx
    · rwa [hKlow x s (by linarith)]
  have hback : ∀ x s, f x < t → collarSlide φ (τ s) (K (x, s)) = x := fun x s hx => by
    rcases lt_or_ge (-1) (f x) with h | h
    · have hx' : f x ∈ Ioo (-1 : ℝ) 1 := ⟨h, hx.trans_le ht⟩
      rw [show K (x, s) = collarSlide φ (ρ s) x from if_pos hx]
      exact collarSlide_collarSlide _ hφ hx' (hρmem s _ hx' hx) (hτρ s _)
    · rw [hKlow x s (by linarith)]
      exact collarSlide_of_notMem φ _ fun h' => not_lt.2 h h'.1
  have hKinj : ∀ s, Function.Injective fun x => K (x, s) := by
    intro s x x' h
    change K (x, s) = K (x', s) at h
    rcases lt_or_ge (f x) t with hx | hx <;> rcases lt_or_ge (f x') t with hx' | hx'
    · rw [← hback x s hx, h, hback x' s hx']
    · have := hKt x s hx
      rw [h, hKhigh x' s hx'] at this
      exact absurd this (not_lt.2 hx')
    · have := hKt x' s hx'
      rw [← h, hKhigh x s hx] at this
      exact absurd this (not_lt.2 hx)
    · rwa [hKhigh x s hx, hKhigh x' s hx'] at h
  have hfc : Continuous fun p : M × I => f p.1 := f.continuous.comp continuous_fst
  have hKc : ContinuousOn K {p | f p.1 ≠ t} := by
    have h₁ : ContinuousOn K {p | f p.1 ∈ Ioo (-1 : ℝ) 1 ∧ f p.1 < t} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h : {p : M × I | f p.1 ∈ Ioo (-1 : ℝ) 1 ∧ f p.1 < t}.domRestrict K = fun p =>
          ((φ.symm ((φ ⟨p.1.1, p.2.1⟩).1, ⟨ρ p.1.2 (f p.1.1), hρmem _ _ p.2.1 p.2.2⟩) :
            f ⁻¹' Ioo (-1 : ℝ) 1) : M) :=
        funext fun p => (if_pos p.2.2).trans (collarSlide_of_mem φ _ p.2.1 (hρmem _ _ p.2.1 p.2.2))
      rw [h]
      refine continuous_subtype_val.comp (φ.symm.continuous.comp (Continuous.prodMk ?_ ?_))
      · exact continuous_fst.comp (φ.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
      · refine Continuous.subtype_mk ?_ _
        have h := hfc.comp (continuous_subtype_val
          (p := fun p : M × I => f p.1 ∈ Ioo (-1 : ℝ) 1 ∧ f p.1 < t))
        simp only [ρ, k]
        fun_prop
    have h₂ : ContinuousOn K {p | f p.1 < c} :=
      continuousOn_fst.congr fun p hp => hKlow p.1 p.2 (le_of_lt hp)
    have h₃ : ContinuousOn K {p | t < f p.1} :=
      continuousOn_fst.congr fun p hp => hKhigh p.1 p.2 (le_of_lt hp)
    have o₁ : IsOpen {p : M × I | f p.1 ∈ Ioo (-1 : ℝ) 1 ∧ f p.1 < t} :=
      (isOpen_Ioo.preimage hfc).inter (isOpen_Iio.preimage hfc)
    have o₂ : IsOpen {p : M × I | f p.1 < c} := isOpen_Iio.preimage hfc
    have o₃ : IsOpen {p : M × I | t < f p.1} := isOpen_Ioi.preimage hfc
    refine ((h₁.union_of_isOpen h₂ o₁ o₂).union_of_isOpen h₃ (o₁.union o₂) o₃).mono fun p hp => ?_
    rcases lt_or_gt_of_ne (show f p.1 ≠ t from hp) with h | h
    · rcases lt_or_ge (f p.1) c with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inl (Or.inl ⟨⟨hc.trans_le h', h.trans_le ht⟩, h⟩)
    · exact Or.inr h
  have hKN : ∀ x ∈ N, ∀ s, K (x, s) ∈ N := fun x hx s => by
    rcases lt_or_ge (f x) t with h | h
    · exact hN' _ (hKt x s h)
    · rwa [hKhigh x s h]
  refine ⟨⟨fun p => ⟨K (p.1, p.2), hKN _ p.1.2 _⟩, Continuous.subtype_mk
    (hKc.comp_continuous (by fun_prop) fun p => hN _ p.1.2) _⟩, fun s x x' h => Subtype.ext
    (hKinj s (congrArg Subtype.val h)), fun x => Subtype.ext ?_, fun x => ?_⟩
  · change (if f x < t then _ else _) = _
    split_ifs
    · exact collarSlide_of_apply_eq _ hφ (by simp [ρ, k])
    · rfl
  · change f (K (x, 1)) < a ∨ t < f (K (x, 1))
    rcases lt_or_gt_of_ne (hN x x.2) with h | h
    · rcases lt_or_ge (-1) (f x) with h' | h'
      · rw [hKf x 1 ⟨h', h.trans_le ht⟩ h]
        exact Or.inl (hρa _ h)
      · rw [hKlow x 1 (by linarith)]
        exact Or.inl (by linarith)
    · rw [hKhigh x 1 h.le]
      exact Or.inr h

end Slide

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
