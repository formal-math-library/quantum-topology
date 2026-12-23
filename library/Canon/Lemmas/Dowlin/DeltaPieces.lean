/-
The δ-graded pieces of the reduced Khovanov complex and their homology.
-/
import Canon.Lemmas.Dowlin.DeltaGrading
import Canon.Lemmas.Dowlin.Reduction
import Canon.Lemmas.Homology.DegreeRefine

/-!
# The `δ`-graded reduced Khovanov complex

The differential of the reduced Khovanov complex lowers `qDegree - 2 height` by two.  The homology
at the chains on which this is `c` has the dimension of the sum of the reduced Khovanov homology
groups with `q - 2 h = c + n₊ - 1`, for the number `n₊` of positive crossings.

## Main declarations

* `KhovanovB.deltaPiece`: the chains of one value of `qDegree - 2 height`.
* `KhovanovB.finrank_deltaPiece_homology`: their homology.
-/

open scoped DirectSum

namespace KhovanovB

open Diagram

variable {D : PD} (p : D.Edge)

/-- The chains supported on the reduced states with `qDegree - 2 height` equal to `c`. -/
def deltaPiece (D : PD) (p : D.Edge) (c : ℤ) : Submodule ℚ (ReducedState D p → ℚ) where
  carrier := {f | ∀ x, f x ≠ 0 → x.1.qDegree - 2 * x.1.height = c}
  add_mem' {f g} hf hg x hx := by
    by_cases h : f x = 0
    · exact hg x (by simpa [h] using hx)
    · exact hf x h
  zero_mem' x hx := absurd rfl hx
  smul_mem' r f hf x hx := hf x fun h => hx (by simp [h])

/-- Membership in `deltaPiece`. -/
theorem mem_deltaPiece {c : ℤ} {f : ReducedState D p → ℚ} :
    f ∈ deltaPiece D p c ↔ ∀ x, f x ≠ 0 → x.1.qDegree - 2 * x.1.height = c :=
  Iff.rfl

/-- A reduced incidence raises the height by one and keeps the degree. -/
theorem height_qDegree_of_reducedDifferential_ne_zero {f : ReducedState D p → ℚ}
    {y : ReducedState D p} (hy : reducedDifferential ℚ D p f y ≠ 0) :
    ∃ x, f x ≠ 0 ∧ y.1.height = x.1.height + 1 ∧ y.1.qDegree = x.1.qDegree := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ x, f x * (reducedIncidence D p x y : ℚ) ≠ 0 from hy)
  obtain ⟨h3, h4⟩ := incidence_ne_zero D.isPlanar (x := x.1) (y := y.1) fun h =>
    right_ne_zero_of_mul hx (by rw [show reducedIncidence D p x y = 0 from h, Int.cast_zero])
  exact ⟨x, left_ne_zero_of_mul hx, h3, h4⟩

/-- The reduced differential lowers `qDegree - 2 height` by two. -/
theorem reducedDifferential_mem_deltaPiece {c c' : ℤ} (h : c' + 2 = c)
    {f : ReducedState D p → ℚ} (hf : f ∈ deltaPiece D p c) :
    reducedDifferential ℚ D p f ∈ deltaPiece D p c' := fun y hy => by
  obtain ⟨x, hx, h3, h4⟩ := height_qDegree_of_reducedDifferential_ne_zero p hy
  have := hf x hx
  omega

/-- **The homology of a `δ`-graded piece** has the dimension of the sum of the reduced Khovanov
homology groups of the corresponding value of `q - 2 h`. -/
theorem finrank_deltaPiece_homology (o : D.Orientation) (c : ℤ) :
    Module.finrank ℚ (↥(LinearMap.ker (reducedDifferential ℚ D p) ⊓ deltaPiece D p c) ⧸
        ((deltaPiece D p (c + 2)).map (reducedDifferential ℚ D p)).comap
          (LinearMap.ker (reducedDifferential ℚ D p) ⊓ deltaPiece D p c).subtype) =
      Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 =
          c + (Finset.univ.filter fun e : Fin D.numCrossings => D.sign o e = 1).card - 1},
        reducedHomology ℚ D o p hq.1.1 hq.1.2) := by
  classical
  set np : ℤ :=
    ((Finset.univ.filter fun e : Fin D.numCrossings => D.sign o e = 1).card : ℤ) with hnp
  set nm : ℤ :=
    ((Finset.univ.filter fun e : Fin D.numCrossings => D.sign o e = -1).card : ℤ) with hnm
  let hh : ReducedState D p → ℤ := fun x => if x.1.qDegree - 2 * x.1.height = c then 0
    else if x.1.qDegree - 2 * x.1.height = c + 2 then -1 else 1
  let A : ℤ → Submodule ℚ (ReducedState D p → ℚ) := fun i =>
    Finsupp.supported ℚ ℚ {x | hh x = i} |>.map
      (Finsupp.linearEquivFunOnFinite ℚ ℚ (ReducedState D p)).toLinearMap
  let B : ℤ → Submodule ℚ (ReducedState D p → ℚ) := fun j =>
    Finsupp.supported ℚ ℚ {x | x.1.qDegree - 1 = j} |>.map
      (Finsupp.linearEquivFunOnFinite ℚ ℚ (ReducedState D p)).toLinearMap
  have hmem : ∀ (deg : ReducedState D p → ℤ) i f,
      f ∈ (Finsupp.supported ℚ ℚ {x | deg x = i}).map
        (Finsupp.linearEquivFunOnFinite ℚ ℚ (ReducedState D p)).toLinearMap ↔
        ∀ x, f x ≠ 0 → deg x = i := fun deg i f => by
    rw [Submodule.mem_map_equiv, Finsupp.mem_supported']
    exact forall_congr' fun x => not_imp_comm.trans Iff.rfl
  have hA : ∀ i f, f ∈ A i ↔ ∀ x, f x ≠ 0 → hh x = i := hmem hh
  have hB : ∀ j f, f ∈ B j ↔ ∀ x, f x ≠ 0 → x.1.qDegree - 1 = j := hmem _
  have hd : ∀ j, ∀ f ∈ B j, reducedDifferential ℚ D p f ∈ B j := fun j f hf =>
    (hB j _).2 fun y hy => by
      obtain ⟨x, hx, -, h4⟩ := height_qDegree_of_reducedDifferential_ne_zero p hy
      rw [h4]
      exact (hB j f).1 hf x hx
  have hA0 : A 0 = deltaPiece D p c := Submodule.ext fun f => (hA 0 f).trans <|
    forall₂_congr fun x _ => by simp only [hh]; split_ifs with h1 h2 <;> simp [h1]
  have hA1 : A (0 - 1) = deltaPiece D p (c + 2) := Submodule.ext fun f => (hA _ f).trans <|
    forall₂_congr fun x _ => by simp only [hh]; split_ifs with h1 h2 <;> simp [h1] <;> omega
  let e := DegreeTotal.refineEquiv hA hB hd 0
  have hfin := Module.Finite.equiv e.symm
  obtain ⟨eK⟩ := KnotFloer.nonempty_directSum_fibre_equiv
    (fun hq : ℤ × ℤ => reducedHomology ℚ D o p hq.1 hq.2)
    (fun δ hq => hq.2 - 2 * hq.1 = δ) (fun hq => hq.2 - 2 * hq.1) fun _ _ => Iff.rfl
  have := KnotFloer.finite_directSum_reducedHomology o p
  have := Module.Finite.equiv eK
  have := SyntheticSpectralSequence.finite_summand ℚ (fun δ : ℤ =>
    ⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ}, reducedHomology ℚ D o p hq.1.1 hq.1.2)
  have : Module.Finite ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = c + np - 1},
      reducedHomology ℚ D o p hq.1.1 hq.1.2) := this _
  rw [← (DegreeTotal.subquotientCongr (reducedDifferential ℚ D p) hA0 hA1).finrank_eq,
    ← e.finrank_eq, KnotFloer.finrank_directSum_eq_finsum]
  refine (@KnotFloer.finrank_directSum_eq_finsum ℤ (fun j =>
    ↥(LinearMap.ker (reducedDifferential ℚ D p) ⊓ (A 0 ⊓ B j)) ⧸
      ((A (0 - 1) ⊓ B j).map (reducedDifferential ℚ D p)).comap
        (LinearMap.ker (reducedDifferential ℚ D p) ⊓ (A 0 ⊓ B j)).subtype)
    (fun _ => inferInstance) (fun _ => inferInstance) hfin).trans ?_
  -- the degree `j` of a summand of the fibre
  let τ : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = c + np - 1} → ℤ := fun hq => hq.1.2 - np + 2 * nm
  have hτ : Function.Injective τ := fun x y h => by
    have h' : x.1.2 - np + 2 * nm = y.1.2 - np + 2 * nm := h
    have := x.2
    have := y.2
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  let F : ℤ → ℕ := fun j => Module.finrank ℚ
    (↥(LinearMap.ker (reducedDifferential ℚ D p) ⊓ (A 0 ⊓ B j)) ⧸
      ((A (0 - 1) ⊓ B j).map (reducedDifferential ℚ D p)).comap
        (LinearMap.ker (reducedDifferential ℚ D p) ⊓ (A 0 ⊓ B j)).subtype)
  change ∑ᶠ j, F j = _
  rw [finsum_congr (g := fun hq => F (τ hq)) fun hq => ?_, ← finsum_mem_range (f := F) hτ,
    finsum_mem_def]
  · refine finsum_congr fun j => ?_
    by_cases hj : j ∈ Set.range τ
    · rw [Set.indicator_of_mem hj]
    · rw [Set.indicator_of_notMem hj]
      have hbot : A 0 ⊓ B j = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf => funext fun x => by
        by_contra hx
        have h1 : x.1.qDegree - 2 * x.1.height = c := (hA0.le hf.1) x hx
        have h2 := (hB j f).1 hf.2 x hx
        exact hj ⟨⟨(x.1.height - nm, j + np - 2 * nm), by dsimp only; omega⟩, by simp [τ]; ring⟩
      have : Subsingleton ↥(LinearMap.ker (reducedDifferential ℚ D p) ⊓ (A 0 ⊓ B j)) := by
        rw [hbot, inf_bot_eq]
        infer_instance
      exact (Module.finrank_zero_of_subsingleton (R := ℚ)).trans rfl
  · have hq2 := hq.2
    refine ((DegreeTotal.subquotientCongr (reducedDifferential ℚ D p) ?_ ?_).finrank_eq).symm
    · refine Submodule.ext fun f => ?_
      rw [Submodule.mem_inf, hA0, hB, mem_deltaPiece, ← forall_and]
      refine forall_congr' fun x => imp_and.symm.trans (imp_congr_right fun _ => ?_)
      show _ ↔ x.1.height = hq.1.1 + nm ∧ x.1.qDegree - 1 = hq.1.2 - np + 2 * nm
      simp only [τ]
      constructor <;> intro h <;> omega
    · refine Submodule.ext fun f => ?_
      rw [Submodule.mem_inf, hA1, hB, mem_deltaPiece, ← forall_and]
      refine forall_congr' fun x => imp_and.symm.trans (imp_congr_right fun _ => ?_)
      show _ ↔ x.1.height = hq.1.1 + nm - 1 ∧ x.1.qDegree - 1 = hq.1.2 - np + 2 * nm
      simp only [τ]
      constructor <;> intro h <;> omega

end KhovanovB
