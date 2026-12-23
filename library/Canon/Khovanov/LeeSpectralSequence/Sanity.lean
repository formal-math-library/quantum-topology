/-
Tests for the Lee spectral sequence.
-/
import Canon.Khovanov.LeeSpectralSequence
import Canon.Khovanov.Lee.Sanity
import Canon.Khovanov.LeePhi.Sanity
import Canon.Khovanov.Rasmussen.Sanity
import Canon.Lemmas.Homology.PiecesTotal
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.LeePageHomology
import Canon.Lemmas.FurtherTheory.KnightMovePages
import Canon.Lemmas.FurtherTheory.LeeKnotLimit
import Canon.Lemmas.FurtherTheory.LeeLimitRasmussen
import Canon.Lemmas.Knot.KnightMoveScan.Homology

/-!
# Tests for the Lee spectral sequence

* the page `0` with its differential is Khovanov's complex and the first page is rational
  Khovanov homology, bidegree by bidegree, for every oriented diagram; the first differential is
  induced by `Φ`;
* on every page the class of a cycle goes to zero exactly when its image under Lee's differential
  is a boundary of that page; on the negative kink the differential of the page `0` takes `x` to
  `x ⊗ x` with coefficient `1`, and on the positive kink it is not zero;
* on the left-handed trefoil the first differential from the bidegree `(-3, -9)` is not zero, and
  the second page vanishes in this bidegree;
* the differential of every page squares to zero, its homology is the next page, and the late pages
  are the graded pieces of the homology of Lee's complex;
* the left-handed trefoil, an alternating knot, degenerates after the first page: every
  differential from the second page on is zero;
* on the diagram with 38 crossings of the counterexample to the Knight Move Conjecture the second
  page is four lines, the second differential maps that at `(1, 1)` onto that at `(2, 9)`, and
  the later pages are the lines at `(0, ± 1)`, so that Rasmussen's invariant is `0`;
* on a diagram without crossings every differential is zero, and on the circle every page has the
  two lines of the bidegrees `(0, s ± 1)`, `s` being Rasmussen's invariant, and nothing else;
* when the sequence of a knot degenerates after the first page, Khovanov homology has a
  knight-move decomposition.
-/

namespace KhovanovB

namespace LeeSpectralSequenceSanity

open Diagram Diagram.Example FilteredComplex

section General

variable {D : PD} (o : D.Orientation)

/-- The part of a chain in the degree `b` of the bracket. -/
def degreePart (b : ℤ) : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) where
  toFun f x := if x.qDegree = b then f x else 0
  map_add' f g := by funext x; by_cases h : x.qDegree = b <;> simp [h]
  map_smul' r f := by funext x; by_cases h : x.qDegree = b <;> simp [h]

theorem degreePart_apply (b : ℤ) (f : EnhancedState D → ℚ) (x : EnhancedState D) :
    degreePart b f x = if x.qDegree = b then f x else 0 := rfl

/-- The number of negative crossings. -/
def nNeg : ℤ := ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)

/-- The number of positive crossings. -/
def nPos : ℤ := ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ)

/-- The filtration in one degree, by supports. -/
theorem mem_qFiltrationDegree (i p : ℤ) (f : EnhancedState D → ℚ) :
    f ∈ qFiltrationDegree D o i p ↔
      ∀ x, f x ≠ 0 → x.height = i + nNeg o ∧ p - nPos o + 2 * nNeg o ≤ x.qDegree := by
  have hh : f ∈ homologicalGrading ℚ D o i ↔ ∀ x, f x ≠ 0 → x.homologicalDegree o = i := by
    unfold homologicalGrading
    rw [ModuleComplex.span_basisFun_image_eq_supportedOn ℚ _ i, ModuleComplex.mem_supportedOn]
    exact forall_congr' fun x => not_imp_comm
  rw [qFiltrationDegree, Submodule.mem_inf, mem_qFiltration_iff, hh]
  unfold EnhancedState.homologicalDegree EnhancedState.height nNeg nPos
  constructor
  · rintro ⟨h1, h2⟩ x hx
    have := h1 x hx
    have := h2 x hx
    omega
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> have := h x hx <;> omega

/-- A chain of a bidegree lies in the filtration step of that degree. -/
theorem mem_qFiltrationDegree_of_mem_bracketPiece {i a b p : ℤ} (ha : a = i + nNeg o)
    (hp : p - nPos o + 2 * nNeg o ≤ b) {f : EnhancedState D → ℚ}
    (hf : f ∈ bracketPiece ℚ D a b) : f ∈ qFiltrationDegree D o i p := by
  rw [mem_qFiltrationDegree]
  intro x hx
  obtain ⟨h1, h2⟩ := hf x hx
  exact ⟨by omega, by omega⟩

/-- The Khovanov differential commutes with taking the part of one degree. -/
theorem differential_degreePart (b : ℤ) (f : EnhancedState D → ℚ) :
    differential ℚ D (degreePart b f) = degreePart b (differential ℚ D f) := by
  have key : ∀ x y : EnhancedState D, differential ℚ D (Pi.single x 1) y ≠ 0 →
      y.qDegree = x.qDegree := fun x y h =>
    (differential_mem_bracketPiece ℚ D.isPlanar
      (LeePhiSanity.single_mem_bracketPiece D x) y h).2
  funext y
  rw [degreePart_apply, differential_apply, differential_apply]
  by_cases hy : y.qDegree = b
  · rw [if_pos hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.qDegree = b
    · rw [degreePart_apply, if_pos hx]
    · rw [degreePart_apply, if_neg hx, zero_mul]
      by_contra h0
      have hne : differential ℚ D (Pi.single x 1) y ≠ 0 := by
        rw [LeePhiSanity.differential_single]
        intro hi
        exact h0 (by rw [hi, mul_zero])
      exact hx ((key x y hne).symm.trans hy)
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x.qDegree = b
    · by_contra h0
      have hne : differential ℚ D (Pi.single x 1) y ≠ 0 := by
        rw [LeePhiSanity.differential_single]
        intro hi
        exact h0 (by rw [hi, mul_zero])
      exact hy ((key x y hne).trans hx)
    · rw [degreePart_apply, if_neg hx, zero_mul]

/-- In a degree less than four above the support, Lee's differential is Khovanov's. -/
theorem degreePart_leeDifferential {b c : ℤ} (hb : b < c + 4) {f : EnhancedState D → ℚ}
    (hf : ∀ x, f x ≠ 0 → c ≤ x.qDegree) :
    degreePart b (leeDifferential D f) = differential ℚ D (degreePart b f) := by
  rw [differential_degreePart, LeePhiSanity.leeDifferential_eq_differential_add_leePhi,
    LinearMap.add_apply, map_add, add_eq_left]
  funext y
  rw [degreePart_apply]
  split_ifs with hy
  · rw [LeePhiSanity.leePhi_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_contra h0
    have hfx : f x ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hinc : cubeIncidence phiMulCoeff phiComulCoeff D x y ≠ 0 :=
      fun h => h0 (by rw [h, Int.cast_zero, mul_zero])
    have := (LeePhiSanity.height_qDegree_of_phi_ne_zero D hinc).2
    have := hf x hfx
    omega
  · rfl

/-- Lee's differential takes a chain of a bidegree to the sum of its images under the two maps,
both in degrees at least that of the chain. -/
theorem leeDifferential_mem_of_piece {i a b p : ℤ} (ha : a + 1 = i + nNeg o)
    (hp : p - nPos o + 2 * nNeg o ≤ b) {f : EnhancedState D → ℚ}
    (hf : f ∈ bracketPiece ℚ D a b) : leeDifferential D f ∈ qFiltrationDegree D o i p := by
  rw [LeePhiSanity.leeDifferential_eq_differential_add_leePhi, LinearMap.add_apply]
  refine Submodule.add_mem _ ?_ ?_
  · exact mem_qFiltrationDegree_of_mem_bracketPiece o ha hp
      (differential_mem_bracketPiece ℚ D.isPlanar hf)
  · exact mem_qFiltrationDegree_of_mem_bracketPiece o ha (by omega)
      (LeePhiSanity.leePhi_mem_bracketPiece D hf)

/-- The class in Khovanov homology of an element of `Z_4^j`: the part of degree `j`. -/
noncomputable def toHomology (i j : ℤ) :
    ↥(cycles (leeDifferential D) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
        (4 * ((1 : ℕ) : ℤ)) j) →ₗ[ℚ]
      bracketHomology ℚ D (i + nNeg o) (j - nPos o + 2 * nNeg o) :=
  (Submodule.mkQ _).comp <| (((degreePart (j - nPos o + 2 * nNeg o)).domRestrict _).codRestrict
    (LinearMap.ker (differential ℚ D) ⊓
      bracketPiece ℚ D (i + nNeg o) (j - nPos o + 2 * nNeg o)) (by
    rintro ⟨x, hx, hdx⟩
    have hx' := (mem_qFiltrationDegree o i j x).1 hx
    have hdx' := (mem_qFiltrationDegree o (i + 1) _ _).1 (Submodule.mem_comap.1 hdx)
    refine ⟨?_, fun y hy => ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      show differential ℚ D (degreePart _ x) = 0
      rw [← degreePart_leeDifferential (c := j - nPos o + 2 * nNeg o) (by omega)
        fun y hy => (hx' y hy).2]
      funext y
      rw [degreePart_apply]
      split_ifs with hq
      · by_contra hne
        have := (hdx' y hne).2
        push_cast at this
        omega
      · rfl
    · change degreePart _ x y ≠ 0 at hy
      rw [degreePart_apply] at hy
      split_ifs at hy with hq
      · exact ⟨(hx' y hy).1, hq⟩
      · exact absurd rfl hy))

/-- The kernel of `toHomology` is what the first page divides by. -/
theorem ker_toHomology (i j : ℤ) :
    LinearMap.ker (toHomology o i j) =
      (boundaries (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o (i - 1))
        (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
        (4 * ((1 : ℕ) : ℤ)) j).submoduleOf
      (cycles (leeDifferential D) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
        (4 * ((1 : ℕ) : ℤ)) j) := by
  ext ⟨x, hx, hdx⟩
  have hx' := (mem_qFiltrationDegree o i j x).1 hx
  rw [LinearMap.mem_ker]
  change Submodule.Quotient.mk _ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
  show (∃ w ∈ bracketPiece ℚ D (i + nNeg o - 1) (j - nPos o + 2 * nNeg o),
      differential ℚ D w = degreePart (j - nPos o + 2 * nNeg o) x) ↔
    x ∈ boundaries _ _ _ _ _ _ _
  constructor
  · rintro ⟨w, hw, hwx⟩
    refine Submodule.mem_sup.2 ⟨x - leeDifferential D w, ?_, leeDifferential D w, ?_, by abel⟩
    · have h1 : leeDifferential D w ∈ qFiltrationDegree D o i j :=
        leeDifferential_mem_of_piece o (by omega) le_rfl hw
      have hd : leeDifferential D (x - leeDifferential D w) = leeDifferential D x := by
        rw [map_sub, ← LinearMap.comp_apply (leeDifferential D) (leeDifferential D),
          leeDifferential_comp_leeDifferential, LinearMap.zero_apply, sub_zero]
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, mem_qFiltrationDegree]
        intro y hy
        obtain ⟨hh, hq⟩ := (mem_qFiltrationDegree o i j _).1 (Submodule.sub_mem _ hx h1) y hy
        refine ⟨hh, ?_⟩
        by_contra hlt
        have hb : y.qDegree = j - nPos o + 2 * nNeg o := by omega
        refine hy ?_
        have e : degreePart (j - nPos o + 2 * nNeg o) (x - leeDifferential D w) = 0 := by
          rw [map_sub, degreePart_leeDifferential (c := j - nPos o + 2 * nNeg o) (by omega)
            fun z hz => (hw z hz).2.ge, sub_eq_zero]
          have hwb : degreePart (j - nPos o + 2 * nNeg o) w = w := by
            funext z
            rw [degreePart_apply]
            by_cases hz : w z = 0
            · simp [hz]
            · rw [if_pos (hw z hz).2]
          rw [hwb, hwx]
        have := congrFun e y
        rwa [degreePart_apply, if_pos hb] at this
      · rw [SetLike.mem_coe, Submodule.mem_comap, hd,
          show j + 1 + (4 * ((1 : ℕ) : ℤ) - 1) = j + 4 * ((1 : ℕ) : ℤ) by ring]
        exact hdx
    · refine Submodule.mem_map_of_mem ⟨?_, ?_⟩
      · exact mem_qFiltrationDegree_of_mem_bracketPiece o (by omega) (by push_cast; omega) hw
      · exact leeDifferential_mem_of_piece o (by omega) (by push_cast; omega) hw
  · intro hb
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨w, ⟨hw, hdw⟩, rfl⟩ := hv
    have hw' := (mem_qFiltrationDegree o (i - 1) _ w).1 hw
    refine ⟨degreePart (j - nPos o + 2 * nNeg o) w, fun y hy => ?_, ?_⟩
    · rw [degreePart_apply] at hy
      split_ifs at hy with hq
      · exact ⟨by have := (hw' y hy).1; omega, hq⟩
      · exact absurd rfl hy
    · have h0 : degreePart (j - nPos o + 2 * nNeg o) u = 0 := by
        funext y
        rw [degreePart_apply]
        split_ifs with hq
        · by_contra hne
          have := ((mem_qFiltrationDegree o i _ u).1 hu.1 y hne).2
          omega
        · rfl
      rw [map_add, h0, zero_add]
      refine (degreePart_leeDifferential
        (c := j - nPos o + 2 * nNeg o - 3) (by omega) fun y hy => ?_).symm
      have := (hw' y hy).2
      push_cast at this
      omega

/-- The first page is Khovanov homology with rational coefficients: `E_1^{i,j}` is the part of
bidegree `(i, j)` of the homology of the diagram. -/
theorem leePage_one_equiv_homology (D : PD) (o : D.Orientation) (i j : ℤ) :
    Nonempty (leePage D o 1 i j ≃ₗ[ℚ] homology ℚ D o i j) := by
  refine ⟨LinearEquiv.trans (Submodule.quotEquivOfEq _ _ (ker_toHomology o i j).symm)
    (LinearMap.quotKerEquivOfSurjective _ fun h => ?_)⟩
  obtain ⟨⟨z, hzk, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ h
  have hd : leeDifferential D z = leePhi D z := by
    rw [LeePhiSanity.leeDifferential_eq_differential_add_leePhi, LinearMap.add_apply,
      LinearMap.mem_ker.1 hzk, zero_add]
  refine ⟨⟨z, mem_qFiltrationDegree_of_mem_bracketPiece o rfl le_rfl hz, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_comap, hd]
    exact mem_qFiltrationDegree_of_mem_bracketPiece o (a := i + nNeg o + 1) (by ring)
      (by push_cast; omega) (LeePhiSanity.leePhi_mem_bracketPiece D hz)
  · refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    funext y
    show degreePart _ z y = z y
    rw [degreePart_apply]
    by_cases hy : z y = 0
    · simp [hy]
    · rw [if_pos (hz y hy).2]

/-- The part of degree `j` of a chain of `F^j`, as an element of the Khovanov chains of the
bidegree. -/
noncomputable def toPiece (i j : ℤ) :
    ↥(cycles (leeDifferential D) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
        (4 * ((0 : ℕ) : ℤ)) j) →ₗ[ℚ]
      ↥(bracketPiece ℚ D (i + nNeg o) (j - nPos o + 2 * nNeg o)) :=
  ((degreePart (j - nPos o + 2 * nNeg o)).domRestrict _).codRestrict _ (by
    rintro ⟨x, hx, -⟩
    refine fun y hy => ?_
    have hx' := (mem_qFiltrationDegree o i j x).1 hx
    change degreePart _ x y ≠ 0 at hy
    rw [degreePart_apply] at hy
    split_ifs at hy with hq
    · exact ⟨(hx' y hy).1, hq⟩
    · exact absurd rfl hy)

/-- The kernel of `toPiece` is what the page `0` divides by. -/
theorem ker_toPiece (i j : ℤ) :
    LinearMap.ker (toPiece o i j) =
      (boundaries (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o (i - 1))
        (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
        (4 * ((0 : ℕ) : ℤ)) j).submoduleOf
      (cycles (leeDifferential D) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
        (4 * ((0 : ℕ) : ℤ)) j) := by
  ext ⟨x, hx, hdx⟩
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change degreePart (j - nPos o + 2 * nNeg o) x = 0 ↔ x ∈ boundaries _ _ _ _ _ _ _
  constructor
  · intro h
    refine Submodule.mem_sup_left ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, mem_qFiltrationDegree]
      intro y hy
      obtain ⟨h1, h2⟩ := (mem_qFiltrationDegree o i j x).1 hx y hy
      refine ⟨h1, ?_⟩
      by_contra hlt
      have hq : y.qDegree = j - nPos o + 2 * nNeg o := by omega
      have := congrFun h y
      rw [degreePart_apply, if_pos hq] at this
      exact hy this
    · rw [SetLike.mem_coe, Submodule.mem_comap,
        show j + 1 + (4 * ((0 : ℕ) : ℤ) - 1) = j + 4 * ((0 : ℕ) : ℤ) by ring]
      exact hdx
  · intro h
    obtain ⟨u, hu, v, ⟨w, ⟨hw, -⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    have hu' := (mem_qFiltrationDegree o i (j + 1) u).1 hu.1
    have hw' := (mem_qFiltrationDegree o (i - 1) _ w).1 hw
    have hu0 : degreePart (j - nPos o + 2 * nNeg o) u = 0 := by
      funext y
      rw [degreePart_apply]
      split_ifs with hq
      · by_contra hne
        have := (hu' y hne).2
        omega
      · rfl
    have hw0 : degreePart (j - nPos o + 2 * nNeg o) w = 0 := by
      funext y
      rw [degreePart_apply]
      split_ifs with hq
      · by_contra hne
        have := (hw' y hne).2
        push_cast at this
        omega
      · rfl
    rw [map_add, hu0, zero_add, degreePart_leeDifferential (c := j - nPos o + 2 * nNeg o + 1)
      (by omega) fun y hy => by
        have := (hw' y hy).2
        push_cast at this
        omega, hw0, map_zero]

/-- The page `0` with its differential is Khovanov's complex of the diagram, bidegree by
bidegree, signs included. -/
theorem leePage_zero_equiv_khovanovComplex (D : PD) (o : D.Orientation) :
    ∃ e : ∀ i j : ℤ, leePage D o 0 i j ≃ₗ[ℚ]
        ↥(bracketPiece ℚ D (i + nNeg o) (j - nPos o + 2 * nNeg o)),
      ∀ (i j : ℤ) (x : leePage D o 0 i j),
        (e (i + 1) (j + 4 * ((0 : ℕ) : ℤ)) (leePageDifferential D o 0 i j x) :
          EnhancedState D → ℚ) = differential ℚ D (e i j x) := by
  have hsurj : ∀ i j, Function.Surjective (toPiece o i j) := by
    intro i j z
    refine ⟨⟨z, mem_qFiltrationDegree_of_mem_bracketPiece o rfl le_rfl z.2,
      leeDifferential_mem_of_piece o (by ring) (by push_cast; omega) z.2⟩, Subtype.ext ?_⟩
    funext y
    show degreePart _ z.1 y = z.1 y
    rw [degreePart_apply]
    by_cases hy : z.1 y = 0
    · simp [hy]
    · rw [if_pos (z.2 y hy).2]
  refine ⟨fun i j => LinearEquiv.trans (Submodule.quotEquivOfEq _ _ (ker_toPiece o i j).symm)
    (LinearMap.quotKerEquivOfSurjective _ (hsurj i j)), fun i j x => ?_⟩
  obtain ⟨⟨z, hz, hdz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  show degreePart (j + 4 * ((0 : ℕ) : ℤ) - nPos o + 2 * nNeg o) (leeDifferential D z) =
    differential ℚ D (degreePart (j - nPos o + 2 * nNeg o) z)
  rw [show j + 4 * ((0 : ℕ) : ℤ) - nPos o + 2 * nNeg o = j - nPos o + 2 * nNeg o by
    push_cast; ring]
  exact degreePart_leeDifferential (by omega) fun y hy =>
    ((mem_qFiltrationDegree o i j z).1 hz y hy).2

/-- The first differential is induced by Lee's map `Φ`: the class of a Khovanov cycle of the
bidegree `(i, j)` goes to the class of its image under `Φ`. -/
theorem leePageDifferential_one_mk_eq_leePhi (i j : ℤ) (z : EnhancedState D → ℚ)
    (hz : z ∈ cycles (leeDifferential D) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
      (4 * ((1 : ℕ) : ℤ)) j)
    (hΦ : leePhi D z ∈ cycles (leeDifferential D) (qFiltrationDegree D o (i + 1))
      (qFiltrationDegree D o (i + 1 + 1)) (4 * ((1 : ℕ) : ℤ)) (j + 4 * ((1 : ℕ) : ℤ)))
    (hd : differential ℚ D z = 0) :
    leePageDifferential D o 1 i j (Submodule.Quotient.mk ⟨z, hz⟩) =
      Submodule.Quotient.mk ⟨leePhi D z, hΦ⟩ := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  show leeDifferential D z = leePhi D z
  rw [LeePhiSanity.leeDifferential_eq_differential_add_leePhi, LinearMap.add_apply, hd, zero_add]

/-- Where Lee's differential is zero, every differential of the sequence is zero. -/
theorem leePageDifferential_eq_zero_of_leeDifferential (h : leeDifferential D = 0) (k : ℕ)
    (i j : ℤ) : leePageDifferential D o k i j = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  show Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  show leeDifferential D z.1 ∈ boundaries _ _ _ _ _ _ _
  rw [LinearMap.congr_fun h _, LinearMap.zero_apply]
  exact Submodule.zero_mem _

/-- On every page the class of a cycle goes to zero exactly when Lee's differential takes the
cycle to a boundary of that page. -/
theorem leePageDifferential_mk_eq_zero_iff (k : ℕ) (i j : ℤ)
    (z : ↥(cycles (leeDifferential D) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
      (4 * k : ℤ) j)) :
    leePageDifferential D o k i j (Submodule.Quotient.mk z) = 0 ↔
      leeDifferential D z ∈ boundaries (leeDifferential D) (leeDifferential D)
        (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
        (qFiltrationDegree D o (i + 1 + 1)) (4 * k) (j + 4 * k) := by
  have e : i + 1 - 1 = i := add_sub_cancel_right i 1
  show Submodule.Quotient.mk _ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  show leeDifferential D z ∈ boundaries _ _ _ _ _ _ _ ↔ _
  rw [e]

/-- A cycle whose part of its own degree is not reached makes a page nonzero. -/
theorem nontrivial_leePage_of_leeDifferential (h : leeDifferential D = 0) (k : ℕ) {i j : ℤ}
    (x : EnhancedState D) (hh : x.height = i + nNeg o)
    (hq : x.qDegree = j - nPos o + 2 * nNeg o) : Nontrivial (leePage D o k i j) := by
  have hm : (Pi.single x 1 : EnhancedState D → ℚ) ∈ qFiltrationDegree D o i j :=
    mem_qFiltrationDegree_of_mem_bracketPiece o hh (by rw [hq])
      (LeePhiSanity.single_mem_bracketPiece D x)
  refine ⟨⟨Submodule.Quotient.mk ⟨Pi.single x 1, hm, by simp [h]⟩, 0, fun h0 => ?_⟩⟩
  replace h0 := (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨u, hu, v, ⟨w, -, hwv⟩, huv⟩ := Submodule.mem_sup.1 h0
  rw [h, LinearMap.zero_apply] at hwv
  subst hwv
  rw [add_zero] at huv
  change u = (Pi.single x 1 : EnhancedState D → ℚ) at huv
  have := ((mem_qFiltrationDegree o i _ u).1 hu.1 x (by simp [huv])).2
  omega

/-- A bidegree without generators is zero on every page, whatever Lee's differential is. -/
theorem subsingleton_leePage_of_forall_qDegree_ne (k : ℕ) {i j : ℤ}
    (hx : ∀ x : EnhancedState D,
      x.height = i + nNeg o → x.qDegree ≠ j - nPos o + 2 * nNeg o) :
    Subsingleton (leePage D o k i j) := by
  unfold leePage
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
  rintro f ⟨hf, hdf⟩
  have hf' := (mem_qFiltrationDegree o i j f).1 hf
  refine Submodule.mem_sup_left ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, mem_qFiltrationDegree]
    intro x hne
    obtain ⟨h1, h2⟩ := hf' x hne
    exact ⟨h1, by have := hx x h1; omega⟩
  · rw [SetLike.mem_coe, Submodule.mem_comap,
      show j + 1 + (4 * (k : ℤ) - 1) = j + 4 * k by ring]
    exact hdf

/-- A differential is zero when one of its two bidegrees has no generators. -/
theorem leePageDifferential_eq_zero_of_forall (k : ℕ) {i j : ℤ}
    (hxy : ∀ x y : EnhancedState D, x.height = i + nNeg o → x.qDegree = j - nPos o + 2 * nNeg o →
      y.height = i + 1 + nNeg o → y.qDegree ≠ j + 4 * k - nPos o + 2 * nNeg o) :
    leePageDifferential D o k i j = 0 := by
  refine LinearMap.ext fun a => ?_
  by_cases h : ∃ x : EnhancedState D,
      x.height = i + nNeg o ∧ x.qDegree = j - nPos o + 2 * nNeg o
  · obtain ⟨x, h1, h2⟩ := h
    have := subsingleton_leePage_of_forall_qDegree_ne o k (i := i + 1) (j := j + 4 * k)
      fun y hy => hxy x y h1 h2 hy
    exact this.elim _ _
  · have := subsingleton_leePage_of_forall_qDegree_ne o k (i := i) (j := j)
      fun x h1 h2 => h ⟨x, h1, h2⟩
    rw [this.elim a 0, map_zero, LinearMap.zero_apply]

/-- The differential of every page squares to zero. -/
theorem leePageDifferential_comp_eq_zero (k : ℕ) (i j : ℤ) :
    leePageDifferential D o k (i + 1) (j + 4 * k) ∘ₗ leePageDifferential D o k i j = 0 :=
  leePageDifferential_comp o k i j

/-- The page `E_{k+1}` is the homology of the differential `d_k` of the page `E_k`. -/
theorem leePage_succ_equiv_homology (k : ℕ) (i j : ℤ) :
    Nonempty ((↥(LinearMap.ker (leePageDifferential D o k (i + 1) (j + 4 * k))) ⧸
        (LinearMap.range (leePageDifferential D o k i j)).submoduleOf _) ≃ₗ[ℚ]
      leePage D o (k + 1) (i + 1) (j + 4 * k)) :=
  nonempty_homology_leePageDifferential_equiv o k i j

/-- The page of index `4k + 1` of the filtration by single steps of the quantum degree is its
page of index `4 (k + 1)`, which is the page `E_{k+1}`. -/
theorem leePage_succ_equiv_page (k : ℕ) (i j : ℤ) :
    Nonempty (page (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o (i - 1))
        (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1)) (4 * (k : ℤ) + 1) j ≃ₗ[ℚ]
      leePage D o (k + 1) i j) :=
  nonempty_page_equiv_add_three o (i - 1) i (i + 1) k j

/-- Convergence. The late pages are the graded pieces of the homology of Lee's complex for the
quantum filtration. -/
theorem leePage_eventually_grHomology (i : ℤ) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ j, Nonempty (leePage D o k i j ≃ₗ[ℚ]
      grHomology (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o i) j) :=
  exists_forall_nonempty_leePage_equiv_grHomology o i

end General

/-! ### The unknot without crossings -/

/-- On the circle every differential vanishes, and every page has the lines at `(0, 1)` and
`(0, -1)`. -/
theorem leePage_circle (k : ℕ) :
    (∀ i j, leePageDifferential (LinkPoly.HomflyExample.loops 1)
        (LinkPoly.HomflyExample.loopsO 1) k i j = 0) ∧
      Nontrivial (leePage (LinkPoly.HomflyExample.loops 1)
        (LinkPoly.HomflyExample.loopsO 1) k 0 1) ∧
      Nontrivial (leePage (LinkPoly.HomflyExample.loops 1)
        (LinkPoly.HomflyExample.loopsO 1) k 0 (-1)) := by
  have h := LeeSanity.leeDifferential_unlink 1
  exact ⟨fun i j => leePageDifferential_eq_zero_of_leeDifferential _ h k i j,
    nontrivial_leePage_of_leeDifferential _ h k
      ⟨fun _ => false, fun _ => false⟩ (by decide +kernel) (by decide +kernel),
    nontrivial_leePage_of_leeDifferential _ h k
      ⟨fun _ => false, fun _ => true⟩ (by decide +kernel) (by decide +kernel)⟩

/-- Value. Every page of the circle, the limit included, is `ℚ` in the bidegrees `(0, s ± 1)`
(`leePage_circle`) and zero in all others, `s` being Rasmussen's invariant. -/
theorem leePage_circle_eq_zero (k : ℕ) (i j : ℤ)
    (hi : i ≠ 0 ∨
      (j ≠ rasmussenS (LinkPoly.HomflyExample.loops 1) (LinkPoly.HomflyExample.loopsO 1) + 1 ∧
        j ≠ rasmussenS (LinkPoly.HomflyExample.loops 1) (LinkPoly.HomflyExample.loopsO 1) - 1)) :
    Subsingleton (leePage (LinkPoly.HomflyExample.loops 1)
      (LinkPoly.HomflyExample.loopsO 1) k i j) := by
  refine subsingleton_leePage_of_forall_qDegree_ne _ k
    fun x hh hq => ?_
  have hx : x.height = 0 ∧ (x.qDegree = 1 ∨ x.qDegree = -1) := by
    clear hh hq hi
    revert x
    decide +kernel
  have hc : nNeg (LinkPoly.HomflyExample.loopsO 1) = 0 ∧
      nPos (LinkPoly.HomflyExample.loopsO 1) = 0 := by decide +kernel
  rw [RasmussenSanity.rasmussenS_unknot] at hi
  change x.height = i + nNeg (LinkPoly.HomflyExample.loopsO 1) at hh
  change x.qDegree = j - nPos (D := LinkPoly.HomflyExample.loops 1)
    (LinkPoly.HomflyExample.loopsO 1)
    + 2 * nNeg (LinkPoly.HomflyExample.loopsO 1) at hq
  omega

/-- Non-example. The generator `v₊` of the circle lies in the step `0` of the filtration, but not
among the chains of homological degree `1` of that step. -/
theorem single_notMem_qFiltrationDegree :
    (Pi.single ⟨fun _ => false, fun _ => false⟩ 1 :
        EnhancedState (LinkPoly.HomflyExample.loops 1) → ℚ) ∉
      qFiltrationDegree (LinkPoly.HomflyExample.loops 1) (LinkPoly.HomflyExample.loopsO 1) 1 0 := by
  intro h
  have h1 := ((mem_qFiltrationDegree _ 1 0 _).1 h ⟨fun _ => false, fun _ => false⟩ (by simp)).1
  revert h1
  decide +kernel

/-! ### The left-handed trefoil -/

/-- The three crossings are negative. -/
theorem trefoil_counts :
    nNeg trefoilLeftOrientation = 3 ∧ nPos trefoilLeftOrientation = 0 := by
  decide +kernel

/-- The cycle of bidegree `(-3, -9)`. -/
def triple : EnhancedState trefoilLeft → ℚ := Pi.single ⟨fun _ => false, fun _ => true⟩ 1

theorem triple_mem :
    triple ∈ cycles (leeDifferential trefoilLeft)
      (qFiltrationDegree trefoilLeft trefoilLeftOrientation (-3))
      (qFiltrationDegree trefoilLeft trefoilLeftOrientation (-3 + 1))
      (4 * ((1 : ℕ) : ℤ)) (-9) := by
  obtain ⟨hn, hp⟩ := trefoil_counts
  obtain ⟨-, hk, hz⟩ := LeePhiSanity.x_x_x_mem
  refine ⟨mem_qFiltrationDegree_of_mem_bracketPiece _ (by omega) (by omega) hz, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_comap,
    LeePhiSanity.leeDifferential_eq_differential_add_leePhi, LinearMap.add_apply]
  show differential ℚ _ triple + _ ∈ _
  rw [show differential ℚ trefoilLeft triple = 0 from LinearMap.mem_ker.1 hk, zero_add]
  exact mem_qFiltrationDegree_of_mem_bracketPiece _ (by omega) (by push_cast; omega)
    (LeePhiSanity.leePhi_mem_bracketPiece trefoilLeft hz)

/-- The image under `Φ` of the cycle is not a Khovanov boundary, not even after a multiple and
modulo higher degrees. -/
theorem leePhi_triple_notMem :
    leePhi trefoilLeft triple ∉
      (bracketPiece ℚ trefoilLeft 0 1).map (differential ℚ trefoilLeft) :=
  LeePhiSanity.leePhi_trefoilLeft_x_x_x_mem_not_mem.2

/-- Value. The first differential of the left-handed trefoil out of the bidegree `(-3, -9)` is not
zero: it reaches the bidegree `(-2, -5)`. -/
theorem leePageDifferential_trefoilLeft_ne_zero :
    leePageDifferential trefoilLeft trefoilLeftOrientation 1 (-3) (-9) ≠ 0 := by
  obtain ⟨hn, hp⟩ := trefoil_counts
  obtain ⟨-, hk, hz⟩ := LeePhiSanity.x_x_x_mem
  intro h0
  have h1 := LinearMap.congr_fun h0 (Submodule.Quotient.mk ⟨triple, triple_mem⟩)
  change Submodule.Quotient.mk _ = 0 at h1
  rw [Submodule.Quotient.mk_eq_zero] at h1
  change leeDifferential trefoilLeft triple ∈ boundaries _ _ _ _ _ _ _ at h1
  obtain ⟨u, hu, v, ⟨w, ⟨hw, -⟩, rfl⟩, huv⟩ := Submodule.mem_sup.1 h1
  have hd : leeDifferential trefoilLeft triple = leePhi trefoilLeft triple := by
    rw [LeePhiSanity.leeDifferential_eq_differential_add_leePhi, LinearMap.add_apply,
      show differential ℚ trefoilLeft triple = 0 from LinearMap.mem_ker.1 hk, zero_add]
  have hw' := (mem_qFiltrationDegree _ _ _ w).1 hw
  have hu' := (mem_qFiltrationDegree _ _ _ u).1 hu.1
  refine leePhi_triple_notMem ⟨degreePart 1 w, fun y hy => ?_, ?_⟩
  · rw [degreePart_apply] at hy
    split_ifs at hy with hq
    · have := (hw' y hy).1
      exact ⟨by omega, hq⟩
    · exact absurd rfl hy
  · have h2 : degreePart 1 (leePhi trefoilLeft triple) = leePhi trefoilLeft triple := by
      funext y
      rw [degreePart_apply]
      by_cases hy : leePhi trefoilLeft triple y = 0
      · simp [hy]
      · rw [if_pos (LeePhiSanity.leePhi_trefoilLeft_x_x_x_mem_not_mem.1.2 y hy).2]
    have h3 : degreePart 1 u = 0 := by
      funext y
      rw [degreePart_apply]
      split_ifs with hq
      · by_contra hne
        have := (hu' y hne).2
        push_cast at this
        omega
      · rfl
    rw [← h2, ← hd, ← huv, map_add, h3, zero_add]
    refine (degreePart_leeDifferential (c := -2) (by norm_num) fun y hy => ?_).symm
    have := (hw' y hy).2
    push_cast at this
    omega

/-- Value. The differential of the page `0` is Khovanov's: out of the bidegree `(0, 3)` of the
positive kink it takes the labelling of the two circles by `1` to their merge. -/
theorem leePageDifferential_zero_kink_ne_zero :
    leePageDifferential LinkPoly.HomflyExample.kinkPos LinkPoly.HomflyExample.kinkPosO 0 0 3 ≠
      0 := by
  obtain ⟨hn, hp⟩ : nNeg LinkPoly.HomflyExample.kinkPosO = 0 ∧
      nPos LinkPoly.HomflyExample.kinkPosO = 1 := by decide +kernel
  let s : EnhancedState LinkPoly.HomflyExample.kinkPos := ⟨fun _ => false, fun _ => false⟩
  have hs : s.height = 0 ∧ s.qDegree = 2 := by decide +kernel
  obtain ⟨y, hy, hyq⟩ : ∃ y, incidence LinkPoly.HomflyExample.kinkPos s y ≠ 0 ∧ y.qDegree = 2 := by
    decide +kernel
  have hm : (Pi.single s 1 : EnhancedState LinkPoly.HomflyExample.kinkPos → ℚ) ∈
      cycles (leeDifferential LinkPoly.HomflyExample.kinkPos)
        (qFiltrationDegree _ LinkPoly.HomflyExample.kinkPosO 0)
        (qFiltrationDegree _ LinkPoly.HomflyExample.kinkPosO (0 + 1))
        (4 * ((0 : ℕ) : ℤ)) 3 := by
    refine ⟨mem_qFiltrationDegree_of_mem_bracketPiece _ (by omega) (by omega)
      (LeePhiSanity.single_mem_bracketPiece _ s), ?_⟩
    exact leeDifferential_mem_of_piece _ (by omega) (by push_cast; omega)
      (LeePhiSanity.single_mem_bracketPiece _ s)
  intro h0
  have h1 := (leePageDifferential_mk_eq_zero_iff _ 0 0 3 ⟨_, hm⟩).1
    (LinearMap.congr_fun h0 _)
  obtain ⟨u, hu, v, ⟨w, ⟨hw, -⟩, rfl⟩, huv⟩ := Submodule.mem_sup.1 h1
  have hw' := (mem_qFiltrationDegree _ _ _ w).1 hw
  have hu' := (mem_qFiltrationDegree _ _ _ u).1 hu.1
  have hu3 : degreePart 2 u = 0 := by
    funext x
    rw [degreePart_apply]
    split_ifs with hq
    · by_contra hne
      have := (hu' x hne).2
      push_cast at this
      omega
    · rfl
  have hw3 : degreePart 2 w = 0 := by
    funext x
    rw [degreePart_apply]
    split_ifs with hq
    · by_contra hne
      have := (hw' x hne).2
      push_cast at this
      omega
    · rfl
  have h2 := congrArg (degreePart 2) huv
  rw [map_add, hu3, zero_add, degreePart_leeDifferential (c := 3) (by norm_num) fun x hx => by
      have := (hw' x hx).2
      push_cast at this
      omega, hw3, map_zero,
    degreePart_leeDifferential (c := 2) (by norm_num) fun x hx => by
      by_cases hxs : x = s
      · rw [hxs, hs.2]
      · exact absurd (Pi.single_eq_of_ne hxs _) hx,
    differential_degreePart] at h2
  have h3 := congrFun h2.symm y
  rw [degreePart_apply, if_pos hyq, LeePhiSanity.differential_single, Pi.zero_apply] at h3
  exact hy (by exact_mod_cast h3)

/-- Value. The page `0` of the positive kink has a class in the bidegree `(0, 3)`, that of `1 ⊗ 1`,
which is not a class of Khovanov homology. -/
theorem nontrivial_leePage_zero_kink :
    Nontrivial (leePage LinkPoly.HomflyExample.kinkPos LinkPoly.HomflyExample.kinkPosO 0 0 3) := by
  obtain ⟨e, -⟩ := leePage_zero_equiv_khovanovComplex LinkPoly.HomflyExample.kinkPos
    LinkPoly.HomflyExample.kinkPosO
  obtain ⟨hn, hp⟩ : nNeg LinkPoly.HomflyExample.kinkPosO = 0 ∧
      nPos LinkPoly.HomflyExample.kinkPosO = 1 := by decide +kernel
  let s : EnhancedState LinkPoly.HomflyExample.kinkPos := ⟨fun _ => false, fun _ => false⟩
  have hs : s.height = 0 ∧ s.qDegree = 2 := by decide +kernel
  have hm : (Pi.single s 1 : EnhancedState LinkPoly.HomflyExample.kinkPos → ℚ) ∈
      bracketPiece ℚ LinkPoly.HomflyExample.kinkPos (0 + nNeg LinkPoly.HomflyExample.kinkPosO)
        (3 - nPos LinkPoly.HomflyExample.kinkPosO + 2 * nNeg LinkPoly.HomflyExample.kinkPosO) := by
    have h := LeePhiSanity.single_mem_bracketPiece LinkPoly.HomflyExample.kinkPos s
    rw [hs.1, hs.2] at h
    rwa [hn, hp]
  refine ⟨(e 0 3).symm ⟨_, hm⟩, 0, fun h0 => ?_⟩
  have h1 := congrArg (e 0 3) h0
  rw [LinearEquiv.apply_symm_apply, map_zero, Subtype.ext_iff] at h1
  have h2 := congrFun h1 s
  simp at h2

/-- The generator `x` of the circle of the negative kink. -/
def kinkNegX : EnhancedState LinkPoly.HomflyExample.kinkNeg := ⟨fun _ => false, fun _ => true⟩

/-- The labelling of the two circles of the negative kink by `x`. -/
def kinkNegXX : EnhancedState LinkPoly.HomflyExample.kinkNeg := ⟨fun _ => true, fun _ => true⟩

/-- Lee's differential of the negative kink on `x`, in degree `-2`. -/
theorem leeIncidence_kinkNeg : ∀ y : EnhancedState LinkPoly.HomflyExample.kinkNeg,
    (y.qDegree = kinkNegX.qDegree →
      leeIncidence LinkPoly.HomflyExample.kinkNeg kinkNegX y = if y = kinkNegXX then 1 else 0) ∧
    (leeIncidence LinkPoly.HomflyExample.kinkNeg kinkNegX y ≠ 0 →
      y.height = kinkNegX.height + 1 ∧ kinkNegX.qDegree ≤ y.qDegree) := by
  decide +kernel

/-- Value, with its sign. The differential of the page `0` of the negative kink takes the class of
`x` in the bidegree `(-1, -3)` to the class of `x ⊗ x`, with coefficient `1`: it is the split
`x ↦ x ⊗ x`, with no sign from the shift of the homological degree. -/
theorem leePageDifferential_zero_kinkNeg_eq :
    ∀ (hx : Pi.single kinkNegX 1 ∈ cycles (leeDifferential LinkPoly.HomflyExample.kinkNeg)
        (qFiltrationDegree _ LinkPoly.HomflyExample.kinkNegO (-1))
        (qFiltrationDegree _ LinkPoly.HomflyExample.kinkNegO (-1 + 1)) (4 * ((0 : ℕ) : ℤ)) (-3))
      (hxx : Pi.single kinkNegXX 1 ∈ cycles (leeDifferential LinkPoly.HomflyExample.kinkNeg)
        (qFiltrationDegree _ LinkPoly.HomflyExample.kinkNegO (-1 + 1))
        (qFiltrationDegree _ LinkPoly.HomflyExample.kinkNegO (-1 + 1 + 1)) (4 * ((0 : ℕ) : ℤ))
        (-3 + 4 * ((0 : ℕ) : ℤ))),
      leePageDifferential LinkPoly.HomflyExample.kinkNeg LinkPoly.HomflyExample.kinkNegO 0 (-1)
          (-3) (Submodule.Quotient.mk ⟨Pi.single kinkNegX 1, hx⟩) =
        Submodule.Quotient.mk ⟨Pi.single kinkNegXX 1, hxx⟩ := by
  intro hx hxx
  obtain ⟨hn, hp⟩ : nNeg LinkPoly.HomflyExample.kinkNegO = 1 ∧
      nPos LinkPoly.HomflyExample.kinkNegO = 0 := by decide +kernel
  have hX : kinkNegX.height = 0 ∧ kinkNegX.qDegree = -1 ∧ kinkNegXX.height = 1 ∧
      kinkNegXX.qDegree = -1 := by decide +kernel
  refine (Submodule.Quotient.eq _).2 ?_
  show leeDifferential _ (Pi.single kinkNegX 1) - Pi.single kinkNegXX 1 ∈ boundaries _ _ _ _ _ _ _
  have hmem : ∀ y : EnhancedState LinkPoly.HomflyExample.kinkNeg,
      (leeDifferential LinkPoly.HomflyExample.kinkNeg (Pi.single kinkNegX 1) -
        (Pi.single kinkNegXX 1 : EnhancedState LinkPoly.HomflyExample.kinkNeg → ℚ)) y ≠ 0 →
      y.height = 1 ∧ 0 ≤ y.qDegree := by
    intro y hy
    obtain ⟨h1, h2⟩ := leeIncidence_kinkNeg y
    rw [Pi.sub_apply, leeDifferential_apply, Finset.sum_eq_single kinkNegX
      (fun z _ hz => by simp [hz]) (by simp), Pi.single_eq_same, one_mul] at hy
    by_cases he : y = kinkNegXX
    · subst he
      rw [h1 (hX.2.2.2.trans hX.2.1.symm), if_pos rfl] at hy
      simp at hy
    · rw [Pi.single_eq_of_ne he, sub_zero] at hy
      obtain ⟨h3, h4⟩ := h2 (by exact_mod_cast hy)
      refine ⟨by omega, ?_⟩
      by_contra hlt
      refine hy ?_
      rw [h1 (by omega), if_neg he, Int.cast_zero]
  refine Submodule.mem_sup_left ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, mem_qFiltrationDegree]
    intro y hy
    obtain ⟨h1, h2⟩ := hmem y hy
    exact ⟨by omega, by push_cast; omega⟩
  · rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, ← LinearMap.comp_apply,
      leeDifferential_comp_leeDifferential, LinearMap.zero_apply, zero_sub]
    refine Submodule.neg_mem _ ?_
    exact leeDifferential_mem_of_piece _ (by omega) (by push_cast; omega)
      (LeePhiSanity.single_mem_bracketPiece _ kinkNegXX)

/-- The two classes of the value are defined, and that of `x ⊗ x` is not zero. -/
theorem leePage_zero_kinkNeg_class_ne_zero :
    Pi.single kinkNegX 1 ∈ cycles (leeDifferential LinkPoly.HomflyExample.kinkNeg)
        (qFiltrationDegree _ LinkPoly.HomflyExample.kinkNegO (-1))
        (qFiltrationDegree _ LinkPoly.HomflyExample.kinkNegO (-1 + 1)) (4 * ((0 : ℕ) : ℤ)) (-3) ∧
    ∃ hxx : Pi.single kinkNegXX 1 ∈ cycles (leeDifferential LinkPoly.HomflyExample.kinkNeg)
        (qFiltrationDegree _ LinkPoly.HomflyExample.kinkNegO (-1 + 1))
        (qFiltrationDegree _ LinkPoly.HomflyExample.kinkNegO (-1 + 1 + 1)) (4 * ((0 : ℕ) : ℤ))
        (-3 + 4 * ((0 : ℕ) : ℤ)),
      (Submodule.Quotient.mk ⟨Pi.single kinkNegXX 1, hxx⟩ :
        leePage LinkPoly.HomflyExample.kinkNeg LinkPoly.HomflyExample.kinkNegO 0 (-1 + 1)
          (-3 + 4 * ((0 : ℕ) : ℤ))) ≠ 0 := by
  obtain ⟨hn, hp⟩ : nNeg LinkPoly.HomflyExample.kinkNegO = 1 ∧
      nPos LinkPoly.HomflyExample.kinkNegO = 0 := by decide +kernel
  obtain ⟨h0, h1, h2, h3⟩ : kinkNegX.height = 0 ∧ kinkNegX.qDegree = -1 ∧
      kinkNegXX.height = 1 ∧ kinkNegXX.qDegree = -1 := by decide +kernel
  refine ⟨⟨mem_qFiltrationDegree_of_mem_bracketPiece _ (by omega) (by omega)
      (LeePhiSanity.single_mem_bracketPiece _ _), leeDifferential_mem_of_piece _ (by omega)
      (by push_cast; omega) (LeePhiSanity.single_mem_bracketPiece _ _)⟩,
    ⟨mem_qFiltrationDegree_of_mem_bracketPiece _ (by omega) (by push_cast; omega)
      (LeePhiSanity.single_mem_bracketPiece _ _), leeDifferential_mem_of_piece _ (by omega)
      (by push_cast; omega) (LeePhiSanity.single_mem_bracketPiece _ _)⟩, fun hc => ?_⟩
  have hmem := (Submodule.Quotient.mk_eq_zero _).1 hc
  obtain ⟨u, hu, v, ⟨w, ⟨hw, -⟩, rfl⟩, huv⟩ := Submodule.mem_sup.1 hmem
  change u + leeDifferential _ w = (Pi.single kinkNegXX 1 :
    EnhancedState LinkPoly.HomflyExample.kinkNeg → ℚ) at huv
  have hu' := (mem_qFiltrationDegree _ _ _ u).1 hu.1
  have hw' := (mem_qFiltrationDegree _ _ _ w).1 hw
  have e := congrFun (congrArg (degreePart (-1)) huv) kinkNegXX
  rw [map_add, degreePart_leeDifferential (c := 0) (by norm_num) fun y hy => by
      have := (hw' y hy).2
      push_cast at this
      omega] at e
  have hu0 : degreePart (-1) u = 0 := by
    funext y
    rw [degreePart_apply]
    split_ifs with hq
    · by_contra hne
      have := (hu' y hne).2
      push_cast at this
      omega
    · rfl
  have hw0 : degreePart (-1) w = 0 := by
    funext y
    rw [degreePart_apply]
    split_ifs with hq
    · by_contra hne
      have := (hw' y hne).2
      push_cast at this
      omega
    · rfl
  rw [hu0, hw0, map_zero, add_zero, degreePart_apply, if_pos h3, Pi.single_eq_same,
    Pi.zero_apply] at e
  exact zero_ne_one e

/-- The only generators of height `0` and degree at most `-3` is the labelling of the three circles
by `x`, and there is none of smaller degree. -/
theorem triple_unique : ∀ y : EnhancedState trefoilLeft, y.height = 0 → y.qDegree < -1 →
    y = ⟨fun _ => false, fun _ => true⟩ := by
  decide +kernel

/-- Value. The second page of the left-handed trefoil vanishes in the bidegree `(-3, -9)`: the
line of the first page is cancelled by the first differential. -/
theorem leePage_two_trefoilLeft_eq_zero :
    Subsingleton (leePage trefoilLeft trefoilLeftOrientation 2 (-3) (-9)) := by
  obtain ⟨hn, hp⟩ := trefoil_counts
  obtain ⟨-, hk, hz⟩ := LeePhiSanity.x_x_x_mem
  unfold leePage
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
  rintro x ⟨hx, hdx⟩
  have hx' := (mem_qFiltrationDegree _ _ _ x).1 hx
  have hdx' := (mem_qFiltrationDegree _ _ _ _).1 (Submodule.mem_comap.1 hdx)
  let s : EnhancedState trefoilLeft := ⟨fun _ => false, fun _ => true⟩
  have hsplit : ∀ y, x y ≠ 0 → y ≠ s → -1 ≤ y.qDegree := by
    intro y hy hne
    by_contra hlt
    have := (hx' y hy).1
    exact hne (triple_unique y (by omega) (by omega))
  by_cases hc : x s = 0
  · refine Submodule.mem_sup_left ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, mem_qFiltrationDegree]
      intro y hy
      refine ⟨(hx' y hy).1, ?_⟩
      have := hsplit y hy (by rintro rfl; exact hy hc)
      omega
    · have e : (-9 : ℤ) + 1 + (4 * ((2 : ℕ) : ℤ) - 1) = -9 + 4 * ((2 : ℕ) : ℤ) := by ring
      rw [SetLike.mem_coe, Submodule.mem_comap, e]
      exact hdx
  · exfalso
    -- the part of degree `1` of the differential would make `Φ` of the cycle a boundary
    have h0 : degreePart 1 (leeDifferential trefoilLeft x) = 0 := by
      funext y
      rw [degreePart_apply]
      split_ifs with hq
      · by_contra hne
        have := (hdx' y hne).2
        push_cast at this
        omega
      · rfl
    let r : EnhancedState trefoilLeft → ℚ := x - x s • triple
    have hr : ∀ y, r y ≠ 0 → -1 ≤ y.qDegree ∧ y.height = 0 := by
      intro y hy
      have hne : y ≠ s := by
        rintro rfl
        exact hy (by simp [r, triple, s])
      have hxy : x y ≠ 0 := by simpa [r, triple, s, hne] using hy
      exact ⟨hsplit y hxy hne, by have := (hx' y hxy).1; omega⟩
    have hxr : x = x s • triple + r := by simp [r]
    have hdt : degreePart 1 (leeDifferential trefoilLeft triple) = leePhi trefoilLeft triple := by
      rw [LeePhiSanity.leeDifferential_eq_differential_add_leePhi, LinearMap.add_apply,
        show differential ℚ trefoilLeft triple = 0 from LinearMap.mem_ker.1 hk, zero_add]
      funext y
      rw [degreePart_apply]
      by_cases hy : leePhi trefoilLeft triple y = 0
      · simp [hy]
      · rw [if_pos (LeePhiSanity.leePhi_trefoilLeft_x_x_x_mem_not_mem.1.2 y hy).2]
    rw [hxr, map_add, map_smul, map_add, map_smul, hdt,
      degreePart_leeDifferential (c := -1) (by norm_num) fun y hy => (hr y hy).1] at h0
    refine leePhi_triple_notMem ⟨-(x s)⁻¹ • degreePart 1 r, Submodule.smul_mem _ _ ?_, ?_⟩
    · intro y hy
      rw [degreePart_apply] at hy
      split_ifs at hy with hq
      · exact ⟨(hr y hy).2, hq⟩
      · exact absurd rfl hy
    · rw [map_smul, eq_neg_of_add_eq_zero_right h0]
      rw [neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- On the trefoil, generators in adjacent heights differ by less than eight in degree. -/
theorem trefoilLeft_qDegree_lt : ∀ x y : EnhancedState trefoilLeft,
    y.height = x.height + 1 → y.qDegree < x.qDegree + 8 := by
  decide +kernel

/-- Value. The sequence of the left-handed trefoil, an alternating knot, degenerates after the
first page: in every bidegree every differential `d_k` with `2 ≤ k` is zero. -/
theorem leePageDifferential_trefoilLeft_eq_zero (k : ℕ) (hk : 2 ≤ k) (i j : ℤ) :
    leePageDifferential trefoilLeft trefoilLeftOrientation k i j = 0 := by
  refine leePageDifferential_eq_zero_of_forall _ k fun x y h1 h2 h3 h4 => ?_
  have := trefoilLeft_qDegree_lt x y (by omega)
  have : (2 : ℤ) ≤ k := by exact_mod_cast hk
  omega

/-! ### The counterexample to the Knight Move Conjecture -/

/-- Value. On the diagram with 38 crossings the second differential, of bidegree `(1, 8)`, out of
the bidegree `(1, 1)` is not zero. -/
theorem leePageDifferential_two_knightMoveDiagram_ne_zero
    (o : Knot.knightMoveDiagram.Orientation) :
    leePageDifferential Knot.knightMoveDiagram o 2 1 1 ≠ 0 :=
  Knot.leePageDifferential_knightMoveDiagram_ne_zero o

/-- Value. The second page of the knot `K` of the source is four lines, in the bidegrees
`(0, -1)`, `(0, 1)`, `(1, 1)` and `(2, 9)`, and nothing else. -/
theorem leePage_two_knightMoveDiagram (o : Knot.knightMoveDiagram.Orientation) :
    (∀ i j : ℤ, (i, j) ∈ [((0 : ℤ), (-1 : ℤ)), (0, 1), (1, 1), (2, 9)] →
      Module.finrank ℚ (leePage Knot.knightMoveDiagram o 2 i j) = 1) ∧
    ∀ i j : ℤ, (i, j) ∉ [((0 : ℤ), (-1 : ℤ)), (0, 1), (1, 1), (2, 9)] →
      Subsingleton (leePage Knot.knightMoveDiagram o 2 i j) :=
  ⟨fun _ _ h => FurtherTheory.KnightMove.finrank_leePage_two o h,
    fun _ _ h => FurtherTheory.KnightMove.subsingleton_leePage_two o h⟩

/-- Value. The second differential of `K` maps the line at `(1, 1)` onto the line at `(2, 9)`. -/
theorem leePageDifferential_two_knightMoveDiagram_bijective
    (o : Knot.knightMoveDiagram.Orientation) :
    Function.Bijective (leePageDifferential Knot.knightMoveDiagram o 2 1 1) :=
  FurtherTheory.KnightMove.bijective_leePageDifferential_two o

/-- Value. The lines at `(1, 1)` and `(2, 9)` cancel: from the third page on `K` has one line in
each of the bidegrees `(0, -1)` and `(0, 1)` and nothing else, so the sequence ends there. -/
theorem leePage_limit_knightMoveDiagram (o : Knot.knightMoveDiagram.Orientation) (k : ℕ)
    (hk : 3 ≤ k) :
    (∀ i j : ℤ, (i, j) ∈ [((0 : ℤ), (-1 : ℤ)), (0, 1)] →
      Module.finrank ℚ (leePage Knot.knightMoveDiagram o k i j) = 1) ∧
    ∀ i j : ℤ, (i, j) ∉ [((0 : ℤ), (-1 : ℤ)), (0, 1)] →
      Subsingleton (leePage Knot.knightMoveDiagram o k i j) :=
  ⟨(FurtherTheory.KnightMove.leePage_of_three_le o hk).2,
    (FurtherTheory.KnightMove.leePage_of_three_le o hk).1⟩

/-- Value. The differentials of `K` from the third page on are zero. -/
theorem leePageDifferential_knightMoveDiagram_eq_zero (o : Knot.knightMoveDiagram.Orientation)
    (k : ℕ) (hk : 3 ≤ k) (i j : ℤ) :
    leePageDifferential Knot.knightMoveDiagram o k i j = 0 := by
  obtain ⟨-, h⟩ := leePage_limit_knightMoveDiagram o k hk
  by_cases hi : i = 0
  · have := h (i + 1) (j + 4 * k) (by simp; omega)
    exact LinearMap.ext fun x => this.elim _ _
  · have := h i j (by simp; omega)
    exact LinearMap.ext fun x => by rw [this.elim x 0, map_zero, LinearMap.zero_apply]

/-- Value. The entry of `K` in the bidegree `(1, 1)` of the first page is not empty and its two
possible partners for the first differential, at `(0, -3)` and `(2, 5)`, are empty. -/
theorem leePage_one_knightMoveDiagram (o : Knot.knightMoveDiagram.Orientation) :
    Nontrivial (leePage Knot.knightMoveDiagram o 1 1 1) ∧
      Subsingleton (leePage Knot.knightMoveDiagram o 1 0 (-3)) ∧
      Subsingleton (leePage Knot.knightMoveDiagram o 1 2 5) := by
  obtain ⟨e⟩ := leePage_one_equiv_homology Knot.knightMoveDiagram o 1 1
  obtain ⟨e₀⟩ := leePage_one_equiv_homology Knot.knightMoveDiagram o 0 (-3)
  obtain ⟨e₂⟩ := leePage_one_equiv_homology Knot.knightMoveDiagram o 2 5
  obtain ⟨h₀, h₂⟩ := Knot.subsingleton_homology_knightMoveDiagram o
  have := Knot.nontrivial_homology_knightMoveDiagram o
  exact ⟨e.toEquiv.nontrivial, e₀.toEquiv.subsingleton, e₂.toEquiv.subsingleton⟩

/-- Value of the source. Rasmussen's invariant of `K` is `0`: the two surviving lines are at
`(0, s ± 1)`. -/
theorem rasmussenS_knightMoveDiagram (o : Knot.knightMoveDiagram.Orientation) :
    rasmussenS Knot.knightMoveDiagram o = 0 := by
  refine FurtherTheory.rasmussenS_eq_zero_of_leePage (k₀ := 3)
    (fun k hk i j hj => (leePage_limit_knightMoveDiagram o k hk).2 i j ?_) fun k hk => ?_
  · simp
    omega
  · exact Module.nontrivial_of_finrank_eq_succ (n := 0)
      ((leePage_limit_knightMoveDiagram o k hk).1 0 1 (by decide))

/-- Property of the source. The sequence of every knot diagram converges to two lines in
homological degree `0`, in the quantum degrees `s - 1` and `s + 1` of Rasmussen's invariant. -/
theorem leePage_limit_knot {D : Diagram.PD} (o : D.Orientation) (h : D.numComponentsB = 1) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ i j : ℤ,
      ((i = 0 ∧ (j = rasmussenS D o - 1 ∨ j = rasmussenS D o + 1)) →
        Module.finrank ℚ (leePage D o k i j) = 1) ∧
      (¬ (i = 0 ∧ (j = rasmussenS D o - 1 ∨ j = rasmussenS D o + 1)) →
        Subsingleton (leePage D o k i j)) :=
  FurtherTheory.exists_forall_leePage_of_numComponentsB_eq_one o h

/-- Property of the source. If the sequence of a knot diagram degenerates after the first page,
rational Khovanov homology has a knight-move decomposition: one line in each of the bidegrees
`(0, s ± 1)`, and pairs of lines at distance `(1, 4)` that the first differential joins. -/
theorem finrank_homology_of_degenerate {D : Diagram.PD} (o : D.Orientation)
    (h : D.numComponentsB = 1) (hd : ∀ k, 2 ≤ k → ∀ i j, leePageDifferential D o k i j = 0)
    (i j : ℤ) :
    Module.finrank ℚ (homology ℚ D o (i + 1) (j + 4)) =
      (if i + 1 = 0 ∧ (j + 4 = rasmussenS D o - 1 ∨ j + 4 = rasmussenS D o + 1) then 1 else 0) +
        Module.finrank ℚ (LinearMap.range (leePageDifferential D o 1 i j)) +
        Module.finrank ℚ (LinearMap.range (leePageDifferential D o 1 (i + 1) (j + 4))) := by
  have hfin : ∀ k i j, FiniteDimensional ℚ (leePage D o k i j) := fun k i j => by
    have : FiniteDimensional ℚ (EnhancedState D → ℚ) := inferInstance
    exact Module.Finite.quotient ℚ _
  have hstep : ∀ k, 2 ≤ k → ∀ i j, Module.finrank ℚ (leePage D o (k + 1) i j) =
      Module.finrank ℚ (leePage D o k i j) := by
    intro k hk i j
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by ring⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 4 * (k : ℤ) := ⟨j - 4 * k, by ring⟩
    obtain ⟨e⟩ := leePage_succ_equiv_homology o k i j
    rw [← e.finrank_eq]
    refine ((Submodule.quotEquivOfEqBot _ ?_).trans
      (LinearEquiv.ofTop _ (LinearMap.ker_eq_top.2 (hd k hk _ _)))).finrank_eq
    rw [LinearMap.range_eq_bot.2 (hd k hk i j), Submodule.submoduleOf, Submodule.comap_bot,
      Submodule.ker_subtype]
  obtain ⟨k₀, hk₀⟩ := leePage_limit_knot o h
  have htwo : ∀ i j, Module.finrank ℚ (leePage D o 2 i j) =
      if i = 0 ∧ (j = rasmussenS D o - 1 ∨ j = rasmussenS D o + 1) then 1 else 0 := by
    intro i j
    have hle : ∀ k, 2 ≤ k → Module.finrank ℚ (leePage D o k i j) =
        Module.finrank ℚ (leePage D o 2 i j) := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih => rw [hstep k hk i j, ih]
    rw [← hle (max 2 k₀) (le_max_left _ _)]
    obtain ⟨h1, h2⟩ := hk₀ (max 2 k₀) (le_max_right _ _) i j
    split_ifs with hc
    · exact h1 hc
    · have := h2 hc
      exact Module.finrank_zero_of_subsingleton
  rw [show j + 4 = j + 4 * ((1 : ℕ) : ℤ) by norm_num]
  obtain ⟨e⟩ := leePage_one_equiv_homology D o (i + 1) (j + 4 * ((1 : ℕ) : ℤ))
  obtain ⟨e'⟩ := leePage_succ_equiv_homology o 1 i j
  have := hfin 1 (i + 1) (j + 4 * ((1 : ℕ) : ℤ))
  have hle : LinearMap.range (leePageDifferential D o 1 i j) ≤
      LinearMap.ker (leePageDifferential D o 1 (i + 1) (j + 4 * ((1 : ℕ) : ℤ))) :=
    LinearMap.range_le_ker_iff.2 (leePageDifferential_comp_eq_zero o 1 i j)
  have hq := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (leePageDifferential D o 1 i j)).submoduleOf
      (LinearMap.ker (leePageDifferential D o 1 (i + 1) (j + 4 * ((1 : ℕ) : ℤ)))))
  have hk := LinearMap.finrank_range_add_finrank_ker
    (leePageDifferential D o 1 (i + 1) (j + 4 * ((1 : ℕ) : ℤ)))
  have hsub := (Submodule.submoduleOfEquivOfLe hle).finrank_eq
  have he' := e'.finrank_eq
  have h2 := htwo (i + 1) (j + 4 * ((1 : ℕ) : ℤ))
  rw [← e.finrank_eq]
  change _ = Module.finrank ℚ (leePage D o 2 _ _) at he'
  change Module.finrank ℚ (leePage D o 2 _ _) = _ at h2
  omega

end LeeSpectralSequenceSanity

end KhovanovB
