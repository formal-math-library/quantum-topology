import Canon.CobordismProgram.InfiniteLoop
import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.StableGluing.Proofs.Excision
import Canon.Lemmas.StableHomotopy.LevelwiseEquivalence

/-!
# The parts of the Madsen–Tillmann spectrum over subsets of the base

The part of a Thom space over a subset `T` of the base is made of the base point and of the
vectors over the points of `T`.  Vectors can be stretched radially to the sphere inside a part.

## Main definitions

* `CobordismProgram.MadsenTillmann.part θ T n`: the part of the `n`-th Thom space over `T`.
* `CobordismProgram.MadsenTillmann.stretch`: radial stretching.
* `CobordismProgram.MadsenTillmann.partSpectrum θ j T`: the parts, shifted by `j`.
-/

open CategoryTheory Set SequentialSpectrum Topology
open scoped unitInterval

noncomputable section

namespace CobordismProgram.MadsenTillmann

open StableGluing

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The part of the Thom space over a subset of the base: the base point and the vectors over the
subset. -/
def part (T : Set X) (n : ℕ) : Set (ThomSpace θ n) :=
  {z | Quot.lift (Sum.elim (fun p => p.1.1 ∈ T ∨ ‖p.1.2‖ = 1) fun _ => True)
    (by rintro _ _ ⟨p, rfl, rfl, hp⟩; exact propext ⟨fun _ => trivial, fun _ => Or.inr hp⟩) z}

/-- The length of a vector, one at the base point. -/
def radius (n : ℕ) : ThomSpace θ n → ℝ :=
  Quot.lift (Sum.elim (fun p => ‖p.1.2‖) fun _ => 1)
    (by rintro _ _ ⟨p, rfl, rfl, hp⟩; exact hp)

/-- The length is continuous. -/
theorem continuous_radius (n : ℕ) : Continuous (radius θ n) :=
  continuous_quot_lift _ (continuous_sum_dom.2
    ⟨continuous_norm.comp (continuous_snd.comp continuous_subtype_val), continuous_const⟩)

/-- The base point is in every part. -/
theorem base_mem_part (T : Set X) (n : ℕ) : ThomSpace.base θ n ∈ part θ T n := trivial

/-- The structure map keeps the parts. -/
theorem structFun_mem_part {T : Set X} {n : ℕ} (t : I) {z : ThomSpace θ n} (hz : z ∈ part θ T n) :
    structFun θ (t, z) ∈ part θ T (n + 1) := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · exact hz.imp id fun h => norm_raise θ t (.inl h)
  · trivial

/-- Parts over smaller sets are smaller. -/
theorem part_mono {S T : Set X} (h : S ⊆ T) (n : ℕ) : part θ S n ⊆ part θ T n := fun z hz => by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · exact Or.imp (fun hx => h hx) id (show p.1.1 ∈ S ∨ _ from hz)
  · trivial

/-- The part over an intersection is the intersection of the parts. -/
theorem part_inter (S T : Set X) (n : ℕ) : part θ (S ∩ T) n = part θ S n ∩ part θ T n := by
  ext z
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · exact and_or_right
  · exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩

/-- The part over the whole base is the whole Thom space. -/
theorem part_univ (n : ℕ) : part θ univ n = univ :=
  eq_univ_of_forall fun z => by
    obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
    · exact Or.inl trivial
    · trivial

/-- The factor that stretches a vector by `l`, cut off at length one. -/
def stretchFactor (l r : ℝ) : ℝ :=
  l / max 1 (l * r)

/-- Stretching is continuous. -/
theorem continuous_stretchFactor : Continuous fun p : ℝ × ℝ => stretchFactor p.1 p.2 :=
  continuous_fst.div (continuous_const.max (continuous_fst.mul continuous_snd))
    fun p => (zero_lt_one.trans_le (le_max_left 1 (p.1 * p.2))).ne'

/-- A stretched length is at most one. -/
theorem stretchFactor_mul_le (l r : ℝ) : stretchFactor l r * r ≤ 1 := by
  rw [stretchFactor, div_mul_eq_mul_div, div_le_one (zero_lt_one.trans_le (le_max_left _ _))]
  exact le_max_right _ _

/-- A long vector is stretched to length one. -/
theorem stretchFactor_mul_eq {l r : ℝ} (h : 1 ≤ l * r) : stretchFactor l r * r = 1 := by
  rw [stretchFactor, div_mul_eq_mul_div, max_eq_right h, div_self (by linarith)]

/-- Stretching by one changes nothing. -/
theorem stretchFactor_one {r : ℝ} (h : r ≤ 1) : stretchFactor 1 r = 1 := by
  rw [stretchFactor, one_mul, max_eq_left h, div_one]

/-- The point of the disc bundle stretched by a factor at least one. -/
def stretchDisc {n : ℕ} (l : {l : ℝ // 1 ≤ l}) (p : Disc θ n) : Disc θ n :=
  ⟨(p.1.1, stretchFactor l ‖p.1.2‖ • p.1.2), p.2.1, fun w hw => by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, p.2.2.1 w hw, mul_zero],
    by
    have h0 : 0 ≤ stretchFactor l ‖p.1.2‖ := div_nonneg (zero_le_one.trans l.2)
      (zero_le_one.trans (le_max_left _ _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact stretchFactor_mul_le _ _⟩

/-- The length of a stretched vector. -/
theorem norm_stretchDisc {n : ℕ} (l : {l : ℝ // 1 ≤ l}) (p : Disc θ n) :
    ‖(stretchDisc θ l p).1.2‖ = stretchFactor l ‖p.1.2‖ * ‖p.1.2‖ := by
  show ‖stretchFactor l ‖p.1.2‖ • p.1.2‖ = _
  rw [norm_smul, Real.norm_eq_abs]
  exact congrArg (· * _) (abs_of_nonneg (div_nonneg (zero_le_one.trans l.2)
    (zero_le_one.trans (le_max_left _ _))))

/-- Stretching a vector of length one leaves it of length one. -/
theorem norm_stretchDisc_eq_one {n : ℕ} (l : {l : ℝ // 1 ≤ l}) {p : Disc θ n}
    (h : 1 ≤ l.1 * ‖p.1.2‖) : ‖(stretchDisc θ l p).1.2‖ = 1 := by
  rw [norm_stretchDisc, stretchFactor_mul_eq h]

/-- The Thom space stretched radially. -/
def stretch {n : ℕ} (q : {l : ℝ // 1 ≤ l} × ThomSpace θ n) : ThomSpace θ n :=
  Quot.lift (Sum.elim (fun p => ThomSpace.mk θ (stretchDisc θ q.1 p)) fun _ => ThomSpace.base θ n)
    (by
      rintro _ _ ⟨p, rfl, rfl, hp⟩
      exact ThomSpace.mk_eq_base θ
        (norm_stretchDisc_eq_one θ q.1 (by rw [hp, mul_one]; exact q.1.2))) q.2

/-- Stretching is continuous. -/
theorem continuous_stretch {n : ℕ} :
    Continuous (stretch θ : {l : ℝ // 1 ≤ l} × ThomSpace θ n → ThomSpace θ n) := by
  have : LocallyCompactSpace {l : ℝ // 1 ≤ l} := isClosed_Ici.locallyCompactSpace
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have hd : Continuous fun q : {l : ℝ // 1 ≤ l} × Disc θ n => stretchDisc θ q.1 q.2 :=
    Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_stretchFactor.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_norm.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_snd))))).smul
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))) _
  have h : Continuous (Sum.elim
      (fun q : {l : ℝ // 1 ≤ l} × Disc θ n => ThomSpace.mk θ (stretchDisc θ q.1 q.2))
      (fun _ : {l : ℝ // 1 ≤ l} × Unit => ThomSpace.base θ n) ∘ Homeomorph.prodSumDistrib) :=
    ((continuous_quot_mk.comp (continuous_inl.comp hd)).sumElim continuous_const).comp
      (Homeomorph.continuous _)
  refine h.congr ?_
  rintro ⟨t, p | u⟩ <;> rfl

/-- Stretching keeps the parts. -/
theorem stretch_mem_part {T : Set X} {n : ℕ} (l : {l : ℝ // 1 ≤ l}) {z : ThomSpace θ n}
    (hz : z ∈ part θ T n) : stretch θ (l, z) ∈ part θ T n := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · exact hz.imp id fun h => norm_stretchDisc_eq_one θ l (by rw [h, mul_one]; exact l.2)
  · trivial

/-- Stretching by one changes nothing. -/
theorem stretch_one {n : ℕ} (z : ThomSpace θ n) : stretch θ (⟨1, le_rfl⟩, z) = z := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · refine congrArg (ThomSpace.mk θ) (Subtype.ext (Prod.ext rfl ?_))
    show stretchFactor 1 ‖p.1.2‖ • p.1.2 = p.1.2
    rw [stretchFactor_one p.2.2.2, one_smul]
  · rfl

variable (j : ℕ)

/-- The parts over a subset, as a spectrum shifted by `j`. -/
abbrev partSpectrum (T : Set X) : SequentialSpectrum.{0} :=
  restrict (spectrumShift (madsenTillmann θ) j) (fun k => part θ T (j + k))
    (fun _ => base_mem_part θ T _) fun _ t _ h => structFun_mem_part θ t h

/-- The point of the Thom space of a point of a part. -/
abbrev partVal (S : Set X) (k : ℕ) : C((partSpectrum θ j S).space k, ThomSpace θ (j + k)) :=
  Hom.app (restrictInclusion (Y := spectrumShift (madsenTillmann θ) j)
    (R := fun k => part θ S (j + k))) k

/-- The inclusion between parts. -/
abbrev partMono {S S' : Set X} (h : S ⊆ S') : partSpectrum θ j S ⟶ partSpectrum θ j S' :=
  restrictMono fun k => part_mono θ h (j + k)

end CobordismProgram.MadsenTillmann
