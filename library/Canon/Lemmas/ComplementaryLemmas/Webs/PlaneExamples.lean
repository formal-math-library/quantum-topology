/-
Two graphs with crossings in the plane: a theta graph without crossings and a single crossing.
-/
import Canon.Skein.Web.Diagram
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Two graphs with crossings in the plane

* `ComplementaryLemmas.thetaWeb`: two trivalent vertices joined by a double edge and two single ones, with
  arbitrary over and under marks at the ends of the edges. There is no crossing, so the marks mean
  nothing.
* `ComplementaryLemmas.crossWeb`: a single edge crossing a double one.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

open LabeledManifoldGraph ManifoldGraph

/-- The plane has no boundary. -/
theorem boundary_plane : 𝓘(ℝ, ℂ).boundary ℂ = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- In the plane the velocity of a curve on `[0, 1]`, up to the ends, is its derivative. -/
theorem mfderivWithin_Icc_apply_one {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : HasDerivAt γ γ' t) :
    (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (Icc 0 1) t (1 : ℝ) : ℂ) = γ' := by
  rw [mfderivWithin_eq_fderivWithin,
    h.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ γ'

/-- A curve in the plane whose derivative does not vanish is immersed. -/
theorem mfderivWithin_Icc_ne_zero {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : HasDerivAt γ γ' t) (h' : γ' ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (Icc 0 1) t ≠ 0 := fun h0 => by
  have h1 := mfderivWithin_Icc_apply_one ht h
  rw [h0] at h1
  exact h' h1.symm

/-- The number of elements with a property is that of a list of them without repetition. -/
theorem natCard_eq_length {α : Type*} [Fintype α] [DecidableEq α] {P : α → Prop} {l : List α}
    (hl : l.Nodup) (h : ∀ p, p ∈ l ↔ P p) : Nat.card {p // P p} = l.length := by
  rw [← Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← List.toFinset_card_of_nodup hl]
  congr 1
  ext
  simp

/-- The edges of the theta graph, from `-1` to `1`: the segment and a parabola on either side. -/
def thetaEdge (k : Fin 3) (s : ℝ) : ℂ :=
  ⟨2 * s - 1, ((k : ℕ) - 1) * (s * (1 - s))⟩

theorem hasDerivAt_thetaEdge (k : Fin 3) (s : ℝ) :
    HasDerivAt (thetaEdge k) ⟨2, ((k : ℕ) - 1) * (1 - 2 * s)⟩ s := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ => ((k : ℕ) - 1 : ℝ) * (s * (1 - s)))
      (((k : ℕ) - 1) * (1 - 2 * s)) s := by
    refine (((hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1)).const_mul
      ((k : ℕ) - 1 : ℝ)).congr_deriv ?_
    simp only [id_eq]
    ring
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt s (h1.prodMk h2)

theorem contDiff_thetaEdge (k : Fin 3) : ContDiff ℝ ∞ (thetaEdge k) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (g := Complex.equivRealProdCLM.symm)
    (f := fun s : ℝ => (2 * s - 1, ((k : ℕ) - 1 : ℝ) * (s * (1 - s)))) (by fun_prop)

/-- The theta graph in the plane, with over and under marks `o`: two trivalent vertices, a double
edge and two single ones. -/
def thetaWeb (o : Fin 3 × Bool → Bool) : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : ℕ → ℕ) where
  V := {-1, 1}
  finite_V := toFinite _
  nE := 3
  nC := 0
  edge := thetaEdge
  loop := Fin.elim0
  contMDiffOn_edge k := (contDiff_thetaEdge k).contMDiff.contMDiffOn
  mfderivWithin_edge_ne_zero k t ht := mfderivWithin_Icc_ne_zero ht (hasDerivAt_thetaEdge k t)
    fun h => two_ne_zero (congrArg Complex.re h)
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem k b := by cases b <;> simp [thetaEdge, Complex.ext_iff]; norm_num
  cell_notMem := by
    rintro (k | j) s hs
    · rw [boundary_plane, union_empty]
      rintro (h | h) <;> have h := congrArg Complex.re h <;>
        simp [thetaEdge] at h <;> obtain ⟨h0, h1⟩ := hs <;> linarith
    · exact j.elim0
  cell_inj := by
    rintro (k | j) (k' | j') s s' hs hs' h
    · have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp only [Sum.elim_inl, thetaEdge] at hr hi
      obtain rfl : s = s' := by linarith
      have hp : s * (1 - s) ≠ 0 := (mul_pos hs.1 (sub_pos.2 hs.2)).ne'
      have hk : ((k : ℕ) : ℝ) = (k' : ℕ) := by linarith [mul_right_cancel₀ hp hi]
      exact ⟨by rw [Fin.ext (Nat.cast_injective hk)], rfl⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rcases hv with rfl | rfl
    · rw [natCard_eq_length (l := [(0, false), (1, false), (2, false)]) (by simp) ?_]
      · simp
      · rintro ⟨k, b⟩
        fin_cases k <;> cases b <;> simp [thetaEdge, Complex.ext_iff]
    · rw [natCard_eq_length (l := [(0, true), (1, true), (2, true)]) (by simp) ?_]
      · simp
      · rintro ⟨k, b⟩
        fin_cases k <;> cases b <;> simp [thetaEdge, Complex.ext_iff] <;> norm_num
  valence_ext v _ hv := by simp [boundary_plane] at hv
  label c _ := if c = .inl 1 then 2 else 1
  involutive _ := rfl
  label_not _ _ := rfl
  X := ∅
  X_subset := empty_subset _
  over := o
  card_strand _ hx := hx.elim
  opposite _ _ _ hp := hp.elim
  transverse _ _ hp := hp.elim

/-- The directions of the four edges at the crossing, in counterclockwise order. -/
def crossDir : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem norm_crossDir (k : Fin 4) : ‖crossDir k‖ = 1 := by
  fin_cases k <;> simp [crossDir]

theorem crossDir_ne_zero (k : Fin 4) : crossDir k ≠ 0 := fun h => by
  simpa [h] using norm_crossDir k

theorem crossDir_injective : Function.Injective crossDir := by
  intro k k' h
  fin_cases k <;> fin_cases k' <;> simp [crossDir, Complex.ext_iff] at h ⊢ <;> norm_num at h

theorem hasDerivAt_crossEdge (c : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) * c) c t := by
  simpa using ((hasDerivAt_id t).ofReal_comp).mul_const c

/-- An edge of the cross leaves its centre in its direction. -/
theorem outwardTangent_crossEdge (k : Fin 4) :
    (outwardTangent 𝓘(ℝ, ℂ) (fun s : ℝ => (s : ℂ) * crossDir k) false : ℂ) = crossDir k := by
  simp only [outwardTangent, Bool.false_eq_true, if_false, one_smul]
  exact mfderivWithin_Icc_apply_one ⟨le_rfl, zero_le_one⟩ (hasDerivAt_crossEdge _ _)

/-- Which edges of the cross are double: those in the directions `i` and `-i`. -/
def crossDouble (k : Fin 4) : Bool := decide (k = 1 ∨ k = 3)

/-- An end of an edge of the cross lies at the centre exactly if it is the end at parameter `0`. -/
theorem crossEdge_eq_zero_iff (p : Fin 4 × Bool) :
    ((if p.2 then 1 else 0 : ℝ) : ℂ) * crossDir p.1 = 0 ↔ p.2 = false := by
  obtain ⟨k, b⟩ := p
  cases b <;> simp [crossDir_ne_zero]

/-- A single edge along the real axis and a double edge along the imaginary axis cross at `0`. The
single edge is the upper one if `o` is `true`. -/
def crossWeb (o : Bool) : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : ℕ → ℕ) where
  V := insert 0 (range crossDir)
  finite_V := (finite_range _).insert _
  nE := 4
  nC := 0
  edge k s := (s : ℂ) * crossDir k
  loop := Fin.elim0
  contMDiffOn_edge _ := (Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff.contMDiffOn
  mfderivWithin_edge_ne_zero k t ht :=
    mfderivWithin_Icc_ne_zero ht (hasDerivAt_crossEdge _ t) (crossDir_ne_zero k)
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem k b := by cases b <;> simp
  cell_notMem := by
    rintro (k | j) s hs
    · obtain ⟨h0, h1⟩ := hs
      rw [boundary_plane, union_empty]
      rintro (h | ⟨k', h⟩)
      · exact (mul_ne_zero (Complex.ofReal_ne_zero.2 h0.ne') (crossDir_ne_zero k)) h
      · have := congrArg norm h
        simp only [Sum.elim_inl, norm_mul, norm_crossDir, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h0] at this
        linarith
    · exact j.elim0
  cell_inj := by
    rintro (k | j) (k' | j') s s' hs hs' h
    · have hn := congrArg norm h
      simp only [Sum.elim_inl, norm_mul, norm_crossDir, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs.1, abs_of_pos hs'.1, mul_one] at hn
      subst hn
      exact ⟨congrArg _ (crossDir_injective
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.1.ne') h)), rfl⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rcases hv with rfl | ⟨k, rfl⟩
    · rw [natCard_eq_length (l := [(0, false), (1, false), (2, false), (3, false)]) (by simp)
        fun p => ?_]
      · simp
      · rw [crossEdge_eq_zero_iff]
        obtain ⟨k, b⟩ := p
        fin_cases k <;> cases b <;> simp
    · rw [natCard_eq_length (l := [(k, true)]) (by simp) fun p => ?_]
      · simp
      · obtain ⟨k', b⟩ := p
        cases b
        · simp [(crossDir_ne_zero k).symm]
        · simp [crossDir_injective.eq_iff]
  valence_ext v _ hv := by simp [boundary_plane] at hv
  label c _ := c.elim (fun k => if crossDouble k then 2 else 1) Fin.elim0
  involutive _ := rfl
  label_not _ _ := rfl
  X := {0}
  X_subset := by
    rintro _ rfl
    exact ⟨mem_insert _ _, by simp [boundary_plane]⟩
  over p := o ^^ crossDouble p.1
  card_strand := by
    rintro _ rfl b
    simp only [crossEdge_eq_zero_iff]
    by_cases h : o = b
    · rw [natCard_eq_length (l := [(0, false), (2, false)]) (by simp) fun p => ?_]
      · simp
      · obtain ⟨k, c⟩ := p
        subst h
        fin_cases k <;> cases c <;> simp [crossDouble]
    · rw [natCard_eq_length (l := [(1, false), (3, false)]) (by simp) fun p => ?_]
      · simp
      · obtain ⟨k, c⟩ := p
        obtain rfl : b = !o := by cases o <;> cases b <;> simp_all
        fin_cases k <;> cases c <;> simp [crossDouble]
  opposite p q hpq hp hq hpq' := by
    obtain ⟨k, b⟩ := p
    obtain ⟨k', b'⟩ := q
    rw [mem_singleton_iff] at hp
    rw [hp] at hq
    obtain rfl : b = false := (crossEdge_eq_zero_iff _).1 hp
    obtain rfl : b' = false := (crossEdge_eq_zero_iff _).1 hq
    have hd : crossDouble k' = crossDouble k := by simpa using hpq'
    refine ⟨⟨-1, by norm_num, ?_⟩, by simp [hd]⟩
    erw [outwardTangent_crossEdge, outwardTangent_crossEdge]
    fin_cases k <;> fin_cases k' <;> simp [crossDouble, crossDir] at hd hpq ⊢
  transverse p q hp hq hpq := by
    obtain ⟨k, b⟩ := p
    obtain ⟨k', b'⟩ := q
    rw [mem_singleton_iff] at hp
    rw [hp] at hq
    obtain rfl : b = false := (crossEdge_eq_zero_iff _).1 hp
    obtain rfl : b' = false := (crossEdge_eq_zero_iff _).1 hq
    have hd : crossDouble k' ≠ crossDouble k := by simpa using hpq
    erw [outwardTangent_crossEdge, outwardTangent_crossEdge]
    rw [LinearIndependent.pair_iff]
    intro s t h
    fin_cases k <;> fin_cases k' <;> simp [crossDouble, crossDir, Complex.ext_iff] at hd h ⊢ <;>
      simp [h]

end ComplementaryLemmas
