/-
Linear combinations of dots do not vanish on rational Khovanov homology.
-/
import Canon.Bridge.Proofs.LevineZemke.PointOperator
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Knot
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.MarkedFlip
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Operators
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie
import Canon.Other.Proofs.Lemmas.LinkHomology.Rationalisation

/-!
# Linear combinations of dots do not vanish on homology

On Lee's complex a dot becomes the exchange of the labels on its circle, which is a sign on the
chain of each surviving coloured state, and its part of lowest quantum degree is the dot itself.
If a linear combination of dots killed rational Khovanov homology, the same combination of
exchanges would raise the filtration of Lee homology by two, and so a high power of it would
vanish there; but it is a number on the class of each surviving state.  The colours of the
components are free, so for one dot on each component some of these numbers are not zero unless
all the coefficients are.

## Main results

* `Canon.LinkHomology.exists_dotSum_notMem_range`: a rational cycle whose image is no boundary,
  if the combination is not zero at some surviving state.
* `Canon.LinkHomology.exists_smul_signedDotSum_notMem_range`: for the signed dots at the chosen
  points of the components, an integral cycle no multiple of whose image is a boundary.
-/

noncomputable section

open Finset

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {D : LinkDiagram}

/-- Along an edge of the cube that keeps the quantum degree the coefficients of Lee and of
Khovanov agree. -/
theorem edgeCoeff_lee_eq (hD : D.IsPlanar) {a : Fin D.numCrossings}
    {g g' : KhovanovGenerator D.toUnorientedDiagram} (ha : a ∉ g.state)
    (hg : g'.state = insert a g.state)
    (hdeg : (∑ C, (g'.label C).degree) + 1 = ∑ C, (g.label C).degree) :
    edgeCoeff (0 : ℚ) 1 a g g' = edgeCoeff 0 0 a g g' := by
  classical
  obtain ⟨B, l⟩ := g
  obtain ⟨B', l'⟩ := g'
  subst hg
  by_cases hagree : AgreeAwayFrom a ⟨B, l⟩ ⟨insert a B, l'⟩
  swap
  · unfold edgeCoeff
    rw [if_neg hagree, if_neg hagree]
  have hmul : ∀ u v w : KhovanovLabel, w.degree + 1 = u.degree + v.degree →
      frobeniusMul (0 : ℚ) 1 u v w = frobeniusMul 0 0 u v w := fun u v w h => by
    cases u <;> cases v <;> cases w <;> simp [KhovanovLabel.degree] at h <;> simp [frobeniusMul]
  have hcomul : ∀ u v w : KhovanovLabel, v.degree + w.degree + 1 = u.degree →
      frobeniusComul (0 : ℚ) 1 u v w = frobeniusComul 0 0 u v w := fun u v w h => by
    cases u <;> cases v <;> cases w <;> simp [KhovanovLabel.degree] at h <;> simp [frobeniusComul]
  have hrel : ∀ (S : Finset (Fin D.numCrossings)) x y,
      D.circleSetoid S x y ↔ D.circleOf S x = D.circleOf S y := fun _ _ _ => Iff.rfl
  have hw : ∀ x, ¬ D.circleSetoid B x (.inl (a, 0)) → ¬ D.circleSetoid B x (.inl (a, 2)) →
      (l (D.circleOf B x)).degree = (l' (D.circleOf (insert a B) x)).degree := by
    rintro (x | i) h0 h2
    · exact congrArg _ (hagree.1 x h0 h2)
    · exact congrArg _ (hagree.2 i)
  dsimp only at hdeg
  rcases hD.isSaddle ha with hm | hm
  · have h0 : D.circleThrough B (a, 0) ≠ D.circleThrough B (a, 2) := hm.not_rel
    have hsum := hm.sum_classes (D.circleOf_surjective B) (D.circleOf_surjective (insert a B))
      (hrel B) (hrel _) (fun C => (l C).degree) (fun C => (l' C).degree) hw
    simp only [circleOf, Sum.elim_inl] at hsum
    unfold edgeCoeff
    rw [if_pos hagree, if_pos hagree, if_pos h0, if_pos h0]
    exact hmul _ _ _ (by linarith)
  · have h0 : D.circleThrough B (a, 0) = D.circleThrough B (a, 2) := hm.rel
    have h1 : D.circleThrough (insert a B) (a, 0) ≠ D.circleThrough (insert a B) (a, 2) :=
      hm.not_rel
    have hsum := hm.sum_classes (D.circleOf_surjective (insert a B)) (D.circleOf_surjective B)
      (hrel _) (hrel B) (fun C => (l' C).degree) (fun C => (l C).degree) (fun x hx0 hx2 =>
        (hw x (fun h => (hm.rel_left_iff.1 h).elim hx0 hx2)
          (fun h => (hm.rel_left_iff.1
            ((D.circleSetoid B).trans h ((D.circleSetoid B).symm hm.rel))).elim hx0 hx2)).symm)
    simp only [circleOf, Sum.elim_inl] at hsum
    unfold edgeCoeff
    rw [if_pos hagree, if_pos hagree, if_neg (not_not.2 h0), if_neg (not_not.2 h0), if_pos h1,
      if_pos h1]
    exact hcomul _ _ _ (by linarith)

/-- An entry of the differential between generators of one quantum degree is the same for Lee
and for Khovanov. -/
theorem differentialCoeff_lee_eq (hD : D.IsPlanar)
    {g g' : KhovanovGenerator D.toUnorientedDiagram} (hdeg : g'.quantumDegree = g.quantumDegree) :
    differentialCoeff (0 : ℚ) 1 g g' = differentialCoeff 0 0 g g' := by
  refine sum_congr rfl fun a _ => ?_
  split_ifs with h
  · refine congrArg (_ * ·) (edgeCoeff_lee_eq hD h.1 h.2 ?_)
    simp only [quantumDegree, bracketDegree, h.2, card_insert_of_notMem h.1] at hdeg
    push_cast at hdeg
    linarith
  · rfl

/-- The generators of quantum degree `j`, `j + 4`, `j + 8` and so on span a subcomplex. -/
def stairChains (D : LinkDiagram) (j : ℤ) :
    Submodule ℚ (KhovanovGenerator D.toUnorientedDiagram → ℚ) :=
  supportedChains ℚ D.toUnorientedDiagram fun g => ∃ t : ℕ, g.quantumDegree = j + 4 * t

/-- The part of quantum degree `j` of a chain. -/
def degreePart (D : LinkDiagram) (j : ℤ) (v : KhovanovGenerator D.toUnorientedDiagram → ℚ) :
    KhovanovGenerator D.toUnorientedDiagram → ℚ :=
  fun g => if g.quantumDegree = j then v g else 0

/-- Khovanov's differential goes over the part of one quantum degree. -/
theorem khovanovDifferential_degreePart (hD : D.IsPlanar) (j : ℤ)
    (v : KhovanovGenerator D.toUnorientedDiagram → ℚ) :
    khovanovDifferential ℚ D (degreePart D j v) =
      degreePart D j (khovanovDifferential ℚ D v) := by
  funext g'
  simp only [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, degreePart]
  rw [show (if g'.quantumDegree = j then ∑ g, differentialCoeff (0 : ℚ) 0 g g' * v g else 0) =
      ∑ g, if g'.quantumDegree = j then differentialCoeff (0 : ℚ) 0 g g' * v g else 0 by
    split_ifs <;> simp]
  refine sum_congr rfl fun g _ => ?_
  by_cases hne : differentialCoeff (0 : ℚ) 0 g g' = 0
  · simp [hne]
  · have hq : g'.quantumDegree = g.quantumDegree := by
      simp only [quantumDegree, (degree_of_differentialCoeff_ne_zero hD hne).2]
    simp only [hq, mul_ite, mul_zero]

/-- Lee's differential keeps each stair. -/
theorem leeDifferential_mem_stairChains (hD : D.IsPlanar) {j : ℤ}
    {v : KhovanovGenerator D.toUnorientedDiagram → ℚ} (hv : v ∈ stairChains D j) :
    leeDifferential D v ∈ stairChains D j := by
  intro g' hg'
  rw [leeDifferential_apply]
  refine sum_eq_zero fun g _ => ?_
  by_cases hg : ∃ t : ℕ, g.quantumDegree = j + 4 * t
  swap
  · exact mul_eq_zero_of_left (hv g hg) _
  refine mul_eq_zero_of_right _ ?_
  by_contra hne
  obtain ⟨-, h⟩ := lee_degree_of_differentialCoeff_ne_zero hD hne
  obtain ⟨t, ht⟩ := hg
  simp only [quantumDegree] at ht hg'
  rcases h with h | h
  · exact hg' ⟨t, by omega⟩
  · exact hg' ⟨t + 1, by push_cast; omega⟩

/-- The lowest part of Lee's differential is Khovanov's differential. -/
theorem degreePart_leeDifferential (hD : D.IsPlanar) {j : ℤ}
    {v : KhovanovGenerator D.toUnorientedDiagram → ℚ} (hv : v ∈ stairChains D j) :
    degreePart D j (leeDifferential D v) = khovanovDifferential ℚ D (degreePart D j v) := by
  funext g'
  simp only [degreePart, khovanovDifferential, leeDifferential, bracketDifferential,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  split_ifs with hj
  · refine sum_congr rfl fun g _ => ?_
    by_cases hg : g.quantumDegree = j
    · rw [if_pos hg, differentialCoeff_lee_eq hD (hj.trans hg.symm)]
    rw [if_neg hg, mul_zero]
    by_cases h0 : v g = 0
    · rw [h0, mul_zero]
    refine mul_eq_zero_of_left ?_ _
    by_contra hne
    obtain ⟨-, h⟩ := lee_degree_of_differentialCoeff_ne_zero hD hne
    obtain ⟨t, ht⟩ : ∃ t : ℕ, g.quantumDegree = j + 4 * t := by_contra fun hn => h0 (hv g hn)
    simp only [quantumDegree] at ht hj hg
    omega
  · refine (sum_eq_zero fun g _ => ?_).symm
    by_cases hg : g.quantumDegree = j
    swap
    · rw [if_neg hg, mul_zero]
    refine mul_eq_zero_of_left ?_ _
    by_contra hne
    simp only [quantumDegree, (degree_of_differentialCoeff_ne_zero hD hne).2] at hj hg
    exact hj hg

/-- A chain of a stair with nothing in its lowest degree lies in the next one. -/
theorem mem_stairChains_add_four {j : ℤ} {v : KhovanovGenerator D.toUnorientedDiagram → ℚ}
    (hv : v ∈ stairChains D j) (h0 : degreePart D j v = 0) : v ∈ stairChains D (j + 4) := by
  intro g hg
  by_cases hj : g.quantumDegree = j
  · have := congrFun h0 g
    simpa [degreePart, hj] using this
  · refine hv g fun ⟨t, ht⟩ => hg ?_
    obtain _ | t := t
    · exact absurd (by simpa using ht) hj
    · exact ⟨t, by push_cast at ht; omega⟩

/-- Exchanging the label on a circle changes the quantum degree by two. -/
theorem quantumDegree_flipAt (p : MarkedPoint D.toUnorientedDiagram)
    (g : KhovanovGenerator D.toUnorientedDiagram) :
    (flipAt p g).quantumDegree =
      g.quantumDegree + if g.label (markedCircle p g.state) = .x then 2 else -2 := by
  classical
  obtain ⟨B, l⟩ := g
  show (⟨B, Function.update l (markedCircle p B) (exchangeLabel (l (markedCircle p B)))⟩ :
      KhovanovGenerator D.toUnorientedDiagram).quantumDegree = _
  simp only [quantumDegree, bracketDegree,
    Function.apply_update (fun _ => KhovanovLabel.degree) l (markedCircle p B)]
  rw [sum_update_of_mem (mem_univ _),
    ← add_sum_erase univ (fun C => (l C).degree) (mem_univ (markedCircle p B)), sdiff_singleton_eq_erase,
    exchangeLabel_degree]
  have key : ∀ u : KhovanovLabel, -u.degree = u.degree + if u = .x then 2 else -2 := fun u => by
    cases u <;> simp [KhovanovLabel.degree]
  linarith [key (l (markedCircle p B))]

/-- The exchange of labels carries a stair to the one two degrees lower. -/
theorem markedMul_mem_stairChains (p : MarkedPoint D.toUnorientedDiagram) {j : ℤ}
    {v : KhovanovGenerator D.toUnorientedDiagram → ℚ} (hv : v ∈ stairChains D j) :
    markedMul D p v ∈ stairChains D (j - 2) := by
  intro g hg
  rw [markedMul_eq]
  refine hv _ fun ⟨t, ht⟩ => hg ?_
  rw [quantumDegree_flipAt] at ht
  split_ifs at ht
  · exact ⟨t, by omega⟩
  · exact ⟨t + 1, by push_cast; omega⟩

/-- The lowest part of the exchange of labels is the dot. -/
theorem degreePart_markedMul (p : MarkedPoint D.toUnorientedDiagram) {j : ℤ}
    {v : KhovanovGenerator D.toUnorientedDiagram → ℚ} (hv : v ∈ stairChains D j) :
    degreePart D (j - 2) (markedMul D p v) = pointDot ℚ D p (degreePart D j v) := by
  funext g
  obtain ⟨B, l⟩ := g
  have hq := quantumDegree_flipAt p ⟨B, l⟩
  dsimp only at hq
  rw [pointDot_apply, degreePart, degreePart, markedMul_eq, Function.comp_apply]
  by_cases hx : l (markedCircle p B) = .x
  · have hflip : flipAt p (⟨B, l⟩ : KhovanovGenerator D.toUnorientedDiagram) =
        ⟨B, Function.update l (markedCircle p B) .one⟩ := by
      show (⟨B, Function.update l _ (exchangeLabel (l (markedCircle p B)))⟩ :
        KhovanovGenerator D.toUnorientedDiagram) = _
      rw [hx]
      rfl
    rw [if_pos hx, hflip] at hq
    rw [if_pos hx, hflip]
    split_ifs <;> first | rfl | omega
  · rw [if_neg hx] at hq
    rw [if_neg hx]
    split_ifs with hj
    · exact hv _ fun ⟨t, ht⟩ => by omega
    · rfl

variable {ι : Type*} [Fintype ι]

/-- A linear combination of exchanges of labels, on Lee's complex. -/
def flipSum (D : LinkDiagram) (a : ι → ℚ) (p : ι → MarkedPoint D.toUnorientedDiagram) :
    Module.End ℚ (KhovanovGenerator D.toUnorientedDiagram → ℚ) :=
  ∑ j, a j • markedMul D (p j)

/-- Lee's differential commutes with a combination of exchanges. -/
theorem leeDifferential_flipSum (hD : D.IsPlanar) (a : ι → ℚ)
    (p : ι → MarkedPoint D.toUnorientedDiagram)
    (v : KhovanovGenerator D.toUnorientedDiagram → ℚ) :
    leeDifferential D (flipSum D a p v) = flipSum D a p (leeDifferential D v) := by
  simp only [flipSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    leeDifferential_markedMul hD]

/-- If a combination of dots kills Khovanov homology, the same combination of exchanges carries
a cycle of a stair, up to a boundary, to one of the stair two degrees higher. -/
theorem exists_flipSum_sub_mem_stairChains (hD : D.IsPlanar) {a : ι → ℚ}
    {p : ι → MarkedPoint D.toUnorientedDiagram}
    (hvan : ∀ z, khovanovDifferential ℚ D z = 0 →
      (∑ j, a j • pointDot ℚ D (p j)) z ∈ LinearMap.range (khovanovDifferential ℚ D))
    {j : ℤ} {v : KhovanovGenerator D.toUnorientedDiagram → ℚ} (hv : v ∈ stairChains D j)
    (hdv : leeDifferential D v = 0) :
    ∃ w, flipSum D a p v - leeDifferential D w ∈ stairChains D (j + 2) := by
  obtain ⟨u, hu⟩ := hvan (degreePart D j v) (by
    rw [← degreePart_leeDifferential hD hv, hdv]
    funext g
    simp [degreePart])
  have hM : flipSum D a p v ∈ stairChains D (j - 2) := by
    rw [flipSum, LinearMap.sum_apply]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (markedMul_mem_stairChains (p i) hv)
  have htop : degreePart D (j - 2) (flipSum D a p v) =
      (∑ j, a j • pointDot ℚ D (p j)) (degreePart D j v) := by
    funext g
    simp only [flipSum, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      ← degreePart_markedMul _ hv, degreePart]
    split_ifs
    · simp
    · simp
  set w := degreePart D (j - 2) u
  have hw : w ∈ stairChains D (j - 2) := fun g hg =>
    if_neg fun h => hg ⟨0, by simpa using h⟩
  have hidem : ∀ k x, degreePart D k (degreePart D k x) = degreePart D k x := fun k x => by
    funext g
    simp only [degreePart]
    split_ifs <;> rfl
  refine ⟨w, ?_⟩
  have h4 := mem_stairChains_add_four (sub_mem hM (leeDifferential_mem_stairChains hD hw)) ?_
  · rwa [show j - 2 + 4 = j + 2 by ring] at h4
  have hdw : degreePart D (j - 2) (leeDifferential D w) =
      degreePart D (j - 2) (flipSum D a p v) := by
    rw [degreePart_leeDifferential hD hw, hidem, khovanovDifferential_degreePart hD, hu, htop.symm,
      hidem]
  funext g
  have h := congrFun hdw g
  simp only [degreePart] at h ⊢
  split_ifs with hg
  · rw [if_pos hg, if_pos hg] at h
    simp [h]
  · rfl

/-- If a combination of dots kills Khovanov homology, a high power of the same combination of
exchanges kills Lee homology. -/
theorem exists_flipSum_pow_mem_range (hD : D.IsPlanar) {a : ι → ℚ}
    {p : ι → MarkedPoint D.toUnorientedDiagram}
    (hvan : ∀ z, khovanovDifferential ℚ D z = 0 →
      (∑ j, a j • pointDot ℚ D (p j)) z ∈ LinearMap.range (khovanovDifferential ℚ D)) :
    ∃ m : ℕ, ∀ v, leeDifferential D v = 0 →
      (flipSum D a p ^ m) v ∈ LinearMap.range (leeDifferential D) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ g : KhovanovGenerator D.toUnorientedDiagram,
      |g.quantumDegree| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun g : KhovanovGenerator D.toUnorientedDiagram =>
      |g.quantumDegree|).bddAbove
    exact ⟨B, fun g => hB ⟨g, rfl⟩⟩
  have hstep : ∀ (n : ℕ) (j : ℤ) v, v ∈ stairChains D j → leeDifferential D v = 0 →
      ∃ v', v' ∈ stairChains D (j + 2 * n) ∧ leeDifferential D v' = 0 ∧
        (flipSum D a p ^ n) v - v' ∈ LinearMap.range (leeDifferential D) := by
    intro n
    induction n with
    | zero => exact fun j v hv hdv => ⟨v, by simpa using hv, hdv, by simp⟩
    | succ n ih =>
      intro j v hv hdv
      obtain ⟨v', hv', hdv', hsub⟩ := ih j v hv hdv
      obtain ⟨w, hw⟩ := exists_flipSum_sub_mem_stairChains hD hvan hv' hdv'
      have hsq : ∀ x, leeDifferential D (leeDifferential D x) = 0 := fun x => by
        rw [leeDifferential_apply, leeDifferential_apply, Matrix.vecMul_vecMul,
          hD.leeGeneratorMatrix_mul_self, Matrix.vecMul_zero]
      refine ⟨_, by rwa [show j + 2 * ((n + 1 : ℕ) : ℤ) = j + 2 * n + 2 by push_cast; ring],
        by rw [map_sub, leeDifferential_flipSum hD, hdv', map_zero, hsq, sub_zero], ?_⟩
      obtain ⟨y, hy⟩ := hsub
      refine ⟨flipSum D a p y + w, ?_⟩
      rw [map_add, leeDifferential_flipSum hD, hy, map_sub, pow_succ', Module.End.mul_apply]
      abel
  refine ⟨(2 * B + 4).toNat, fun v hdv => ?_⟩
  have hv : v = ∑ c ∈ Finset.range 4, residuePart D (-B - c) v := by
    funext g
    rw [Finset.sum_apply]
    simp only [residuePart_apply]
    rw [sum_eq_single ((-B - g.quantumDegree) % 4).toNat
      (fun c hc hne => if_neg fun h => hne (by rw [Finset.mem_range] at hc; omega))
      (fun h => absurd (Finset.mem_range.2 (by omega)) h), if_pos (by omega)]
  rw [hv, map_sum]
  refine sum_mem fun c hc => ?_
  have hc4 := Finset.mem_range.1 hc
  obtain ⟨v', hv', -, y, hy⟩ := hstep (2 * B + 4).toNat (-B - c) (residuePart D (-B - c) v)
    (fun g hg => by
      rw [residuePart_apply]
      refine if_neg fun h => hg ⟨((g.quantumDegree - (-B - c)) / 4).toNat, ?_⟩
      have := abs_le.1 (hB g)
      omega)
    (by rw [leeDifferential_residuePart hD, hdv, map_zero])
  have h0 : v' = 0 := funext fun g => hv' g fun ⟨t, ht⟩ => by
    have := abs_le.1 (hB g)
    omega
  rw [h0, sub_zero] at hy
  exact ⟨y, hy⟩

/-- **A combination of dots that is not zero at some surviving state does not kill rational
Khovanov homology.** -/
theorem exists_dotSum_notMem_range (hD : D.IsPlanar) (a : ι → ℚ)
    (p : ι → MarkedPoint D.toUnorientedDiagram)
    (hi : ∃ i : D.SurvivingState, ∑ j, a j * markedSign (p j) i.1 ≠ 0) :
    ∃ z, khovanovDifferential ℚ D z = 0 ∧
      (∑ j, a j • pointDot ℚ D (p j)) z ∉ LinearMap.range (khovanovDifferential ℚ D) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm⟩ := exists_flipSum_pow_mem_range hD hcon
  obtain ⟨i, hi⟩ := hi
  set c := ∑ j, a j * markedSign (p j) i.1
  have heig : ∀ j, markedMul D (p j) (stateCycle hD i).1 =
      markedSign (p j) i.1 • (stateCycle hD i).1 := fun j => by
    rw [coe_stateCycle]
    funext g
    have h := congrFun (congrFun
      (leeBasisMatrix_mul_markedMulMatrix (D := D.toUnorientedDiagram) (p j)) i.1) g
    rw [Matrix.mul_apply, Matrix.diagonal_mul] at h
    exact h
  have hM : flipSum D a p (stateCycle hD i).1 = c • (stateCycle hD i).1 := by
    simp only [flipSum, LinearMap.sum_apply, LinearMap.smul_apply, heig, smul_smul, c, sum_smul]
  have hpow : ∀ n : ℕ, (flipSum D a p ^ n) (stateCycle hD i).1 = c ^ n • (stateCycle hD i).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hM, smul_smul, pow_succ]
  have hr := hm _ (LinearMap.mem_ker.1 (stateCycle hD i).2)
  rw [hpow] at hr
  obtain ⟨y, hy⟩ := hr
  have h0 : leeClass D (stateCycle hD i) = 0 :=
    (Submodule.Quotient.mk_eq_zero (leeBoundaries D)).2
      ⟨(c ^ m)⁻¹ • y, by
        rw [map_smul, hy, inv_smul_smul₀ (pow_ne_zero m hi)]
        rfl⟩
  rw [← planarSurvivorEquiv_single, LinearEquiv.map_eq_zero_iff] at h0
  simpa using congrFun h0 i

/-! ### The components of a drawn link -/

/-- An edge joins slots of one component. -/
theorem pointComponent_edge (X : DrawnDiagram) (x : Fin X.diagram.numCrossings × Fin 4) :
    pointComponent X (.inl (X.diagram.edge x)) = pointComponent X (.inl x) := by
  have key : ∀ c b, pointComponent X (.inl (X.diagram.edge (c, X.diagram.outSlot c b))) =
      pointComponent X (.inl (c, X.diagram.outSlot c b)) := fun c b => by
    obtain ⟨c', b', he, hcomp, -⟩ := X.drawing.next c b
    rw [he]
    show (X.drawing.strand (c', LinkDiagram.isUpper (c', X.diagram.inSlot c' b'))).1 =
      (X.drawing.strand (c, LinkDiagram.isUpper (c, X.diagram.outSlot c b))).1
    rw [LinkDiagram.isUpper_inSlot, LinkDiagram.isUpper_outSlot]
    exact hcomp
  cases hx : X.diagram.isOutgoing x
  · have hy : X.diagram.isOutgoing (X.diagram.edge x) = true := by
      rw [X.diagram.isOutgoing_edge, hx]; rfl
    obtain ⟨a, b, ha⟩ : ∃ a b, X.diagram.edge x = (a, X.diagram.outSlot a b) :=
      ⟨_, _, LinkDiagram.eq_outSlot_of_isOutgoing hy⟩
    have h := key a b
    rw [← ha, X.diagram.edge_edge] at h
    exact h.symm
  · rw [LinkDiagram.eq_outSlot_of_isOutgoing hx]
    exact key _ _

/-- Opposite slots lie on one component. -/
theorem pointComponent_opposite (X : DrawnDiagram) (x : Fin X.diagram.numCrossings × Fin 4) :
    pointComponent X (.inl (X.diagram.opposite x)) = pointComponent X (.inl x) := by
  obtain ⟨c, s⟩ := x
  show (X.drawing.strand (c, LinkDiagram.isUpper (c, s + 2))).1 =
    (X.drawing.strand (c, LinkDiagram.isUpper (c, s))).1
  fin_cases s <;> rfl

/-- Some surviving state is not killed by a combination of one point on each component. -/
theorem exists_sum_markedSign_ne_zero (X : DrawnDiagram)
    {a : Fin X.link.numComponents → ℚ} (ha : a ≠ 0) :
    ∃ i : X.diagram.SurvivingState, ∑ j, a j * markedSign (componentPoint X j) i.1 ≠ 0 := by
  classical
  obtain ⟨col₀, hcol₀, -⟩ := LinkDiagram.exists_orientedColouring X.drawing.isPlanar
  let col : (Fin X.link.numComponents → Bool) →
      Fin X.diagram.numCrossings × Fin 4 → Bool :=
    fun f x => xor (f (pointComponent X (.inl x))) (col₀ x)
  have hcol : ∀ f, X.diagram.IsAlternatingColouring (col f) := fun f =>
    ⟨fun x => by simp only [col, pointComponent_edge, hcol₀.1 x],
      fun x => by simp only [col, pointComponent_opposite, hcol₀.2 x, Bool.xor_not]⟩
  let st : (Fin X.link.numComponents → Bool) → X.diagram.SurvivingState := fun f =>
    survivingStateEquiv.symm (⟨col f, hcol f⟩, fun k => f (pointComponent X (.inr k)))
  let base : MarkedPoint X.diagram.toUnorientedDiagram → Bool := Sum.elim col₀ fun _ => false
  have hsign : ∀ f j, markedSign (componentPoint X j) (st f).1 =
      colourSign (xor (f j) (base (componentPoint X j))) := by
    intro f j
    have hk : survivingStateEquiv (st f) =
        (⟨col f, hcol f⟩, fun k => f (pointComponent X (.inr k))) :=
      survivingStateEquiv.apply_symm_apply _
    have h1 : (st f).1.key.1 = col f := congrArg (fun q => q.1.1) hk
    have h2 : (st f).1.key.2 = fun k => f (pointComponent X (.inr k)) :=
      congrArg (fun q => q.2) hk
    have hq : ∀ q, markedSign q (st f).1 = colourSign (xor (f (pointComponent X q)) (base q)) := by
      intro q
      rw [markedSign, h1, h2]
      rcases q with x | k
      · rfl
      · simp [base]
    rw [hq, pointComponent_componentPoint]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 ha
  by_contra hcon
  push Not at hcon
  have h1 := hcon (st fun _ => false)
  have h2 := hcon (st (Function.update (fun _ => false) j₀ true))
  simp only [hsign] at h1 h2
  have hd := congrArg₂ (· - ·) h1 h2
  rw [← sum_sub_distrib, sub_zero, sum_eq_single j₀ (fun j _ hj => by
    rw [Function.update_of_ne hj, sub_self]) (fun h => absurd (mem_univ j₀) h),
    Function.update_self, ← mul_sub, mul_eq_zero] at hd
  refine hd.elim hj₀ fun h => ?_
  cases hb : base (componentPoint X j₀) <;> rw [hb] at h <;> norm_num [colourSign] at h

/-- The dots of an integral chain, read with rational numbers. -/
theorem castChain_pointDot (p : MarkedPoint D.toUnorientedDiagram)
    (v : KhovanovGenerator D.toUnorientedDiagram → ℤ) :
    castChain D (pointDot ℤ D p v) = pointDot ℚ D p (castChain D v) := by
  funext g
  obtain ⟨B, l⟩ := g
  rw [castChain_apply, pointDot_apply, pointDot_apply]
  split_ifs <;> simp [castChain_apply]

/-- **A combination, with coefficients not all zero, of the signed dots at the components does
not kill Khovanov homology, even up to torsion.** -/
theorem exists_smul_signedDotSum_notMem_range (X : DrawnDiagram)
    {c : Fin X.link.numComponents → ℤ} (hc : c ≠ 0) :
    ∃ z, khovanovDifferential ℤ X.diagram z = 0 ∧ ∀ n : ℤ, n ≠ 0 →
      n • (∑ j, c j • signedDot ℤ X (componentPoint X j)) z ∉
        LinearMap.range (khovanovDifferential ℤ X.diagram) := by
  classical
  set e : Fin X.link.numComponents → ℤ :=
    fun j => if windingColour X (componentPoint X j) then -1 else 1
  have ha : (fun j => ((c j * e j : ℤ) : ℚ)) ≠ 0 := fun h => hc (funext fun j => by
    have := congrFun h j
    simp only [Pi.zero_apply, Int.cast_eq_zero, mul_eq_zero] at this
    refine this.resolve_right ?_
    simp only [e]
    split_ifs <;> decide)
  obtain ⟨z, hz, hne⟩ := exists_dotSum_notMem_range X.drawing.isPlanar _ _
    (exists_sum_markedSign_ne_zero X ha)
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  choose v hv using hN
  have hvz : castChain X.diagram v = (N : ℤ) • z := funext fun g => by
    rw [castChain_apply, ← eq_intCast (algebraMap ℤ ℚ), hv, Pi.smul_apply]
  refine ⟨v, castChain_injective ?_, fun n hn ⟨w, hw⟩ => hne ?_⟩
  · rw [map_zero, ← khovanovDifferential_castChain, hvz, map_zsmul, hz, smul_zero]
  have hcast := congrArg (castChain X.diagram) hw
  rw [← khovanovDifferential_castChain, map_zsmul] at hcast
  have hL : castChain X.diagram ((∑ j, c j • signedDot ℤ X (componentPoint X j)) v) =
      (N : ℤ) • (∑ j, ((c j * e j : ℤ) : ℚ) • pointDot ℚ X.diagram (componentPoint X j)) z := by
    rw [← map_zsmul, ← hvz]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, signedDot,
      castChain_pointDot, smul_smul, Int.cast_smul_eq_zsmul, e]
  rw [hL, smul_smul, ← Int.cast_smul_eq_zsmul ℚ] at hcast
  have hn' : ((n * N : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.2 (mul_ne_zero hn (nonZeroDivisors.coe_ne_zero N))
  exact ⟨((n * N : ℤ) : ℚ)⁻¹ • castChain X.diagram w, by
    rw [map_smul, hcast, inv_smul_smul₀ hn']⟩

end Canon.LinkHomology

end
