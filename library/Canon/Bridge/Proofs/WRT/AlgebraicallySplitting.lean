/-
Making a framed link with nonzero determinant algebraically split by adding framed unknots.
-/
import Canon.Bridge.Proofs.Kirby.MatrixCongruence
import Canon.Bridge.Proofs.LinearAlgebra.StableDiagonal
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.OddColourValue
import Canon.Other.Proofs.Lemmas.Knot.KnotFramingNumber
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateColoredJones
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.LinkingMatrix
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AlgebraicallySplit
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Matrix
import Canon.Other.Proofs.Lemmas.NumberTheory.TernaryGaussSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BandSlideInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.EvenBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.SplitUnion

/-!
# Rational homology spheres and algebraically split links

Split unknots with chosen framings add a diagonal block to the linking matrix; slides and
reversals realise every congruence. As a symmetric matrix with nonzero determinant is stably
diagonal, an invariant that is multiplicative under split union and unchanged by Kirby moves,
such as the `SO(3)` value over that of the sphere, has on such a link, times its values on enough
framed unknots, a value of an algebraically split link with nonzero framings.

## Main definitions and results

* `Canon.SpatialFramedLink.framedUnknot`
* `Canon.SpatialFramedLink.exists_split_framedUnknots`
* `Canon.SpatialFramedLink.exists_algebraicallySplit`
* `Canon.SpatialFramedLink.isSO3RTValue_prod_of_multiplicative`
* `Canon.LinkDiagram.RepresentsFramed.so3RTValue_eq_eta_mul_oddColourValue`
* `Canon.SpatialFramedLink.exists_algebraicallySplit_oddColourValue`
* `Canon.SpatialFramedLink.exists_algebraicallySplit_oddColourValue_of_four_mul`
-/

noncomputable section

open Matrix

namespace Canon.SpatialFramedLink

/-- An unknot with framing number `k`. -/
def framedUnknot (k : ℤ) : SpatialFramedLink :=
  (exists_toLink_eq_framingNumber (Link.unlink 1) k).choose

/-- The curves of a framed unknot are the round unlink. -/
theorem framedUnknot_toLink (k : ℤ) : (framedUnknot k).toLink = Link.unlink 1 :=
  (exists_toLink_eq_framingNumber (Link.unlink 1) k).choose_spec.1

/-- A framed unknot has one component. -/
theorem numComponents_framedUnknot (k : ℤ) : (framedUnknot k).numComponents = 1 :=
  congrArg Link.numComponents (framedUnknot_toLink k)

/-- The only entry of the linking matrix of a framed unknot is its framing. -/
theorem linkingMatrix_framedUnknot (k : ℤ) (i j : Fin (framedUnknot k).numComponents) :
    (framedUnknot k).linkingMatrix i j = k := by
  have : Subsingleton (Fin (framedUnknot k).numComponents) := by
    rw [numComponents_framedUnknot]; infer_instance
  rw [Subsingleton.elim j i]
  exact (dif_pos rfl).trans
    ((exists_toLink_eq_framingNumber (Link.unlink 1) k).choose_spec.2 i)

/-- A split framed unknot adds one diagonal entry. -/
theorem exists_isSplitUnion_framedUnknot (L : SpatialFramedLink) (k : ℤ) :
    ∃ (B : SpatialFramedLink) (g : Fin L.numComponents ⊕ Unit ≃ Fin B.numComponents),
      L.IsSplitUnion (framedUnknot k) B ∧
        B.linkingMatrix.submatrix g g =
          fromBlocks L.linkingMatrix 0 0 (diagonal fun _ => k) := by
  obtain ⟨B, hB⟩ := L.exists_isSplitUnion (framedUnknot k)
  obtain ⟨A', U', h, ⟨eA, hA⟩, ⟨eU, hU⟩, hneg, hpos, ⟨eB, hBj⟩⟩ := id hB
  let u : Unit ≃ Fin U'.numComponents :=
    ((finCongr (numComponents_framedUnknot k)).trans finOneEquiv).symm.trans eU
  refine ⟨B, ((eA.sumCongr u).trans (joinEquiv h)).trans eB.symm, hB, ?_⟩
  ext a b
  have h1 := hBj.linkingMatrix_eq (eB.symm (joinEquiv h (eA.sumCongr u a)))
    (eB.symm (joinEquiv h (eA.sumCongr u b)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  have h2 := congrFun (congrFun (linkingMatrix_join h hneg hpos) (eA.sumCongr u a))
    (eA.sumCongr u b)
  rw [submatrix_apply] at h2
  rw [submatrix_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    ← h1, h2]
  rcases a with a | a <;> rcases b with b | b
  · simp [hA.linkingMatrix_eq]
  · simp
  · simp
  · simp [u, hU.linkingMatrix_eq, linkingMatrix_framedUnknot]

/-- Split framed unknots add any diagonal block, and multiply every value that is multiplicative
under split union by their values. -/
theorem exists_split_framedUnknots (L : SpatialFramedLink) :
    ∀ (n : ℕ) (d : Fin n → ℤ),
      ∃ (B : SpatialFramedLink) (f : Fin L.numComponents ⊕ Fin n ≃ Fin B.numComponents),
        B.linkingMatrix.submatrix f f = fromBlocks L.linkingMatrix 0 0 (diagonal d) ∧
        ∀ (α : Type) [CommMonoid α] (V : SpatialFramedLink → α → Prop),
          (∀ A U C x y, A.IsSplitUnion U C → V A x → V U y → V C (x * y)) →
            ∀ (x : α) (y : Fin n → α), V L x → (∀ i, V (framedUnknot (d i)) (y i)) →
              V B (x * ∏ i, y i) := by
  intro n
  induction n with
  | zero =>
    refine fun d => ⟨L, Equiv.sumEmpty _ _, ?_, fun α _ V _ x y hx _ => by simpa using hx⟩
    ext (a | a) (b | b) <;> first | exact a.elim0 | exact b.elim0 | simp
  | succ n ih =>
    intro d
    obtain ⟨B, f, hf, hv⟩ := ih fun i => d i.succ
    obtain ⟨C, g, hC, hg⟩ := B.exists_isSplitUnion_framedUnknot (d 0)
    refine ⟨C, ((Equiv.refl _).sumCongr ((finSuccEquiv n).trans
      (Equiv.optionEquivSumPUnit.{0} (Fin n)))).trans ((Equiv.sumAssoc _ _ _).symm.trans
        ((f.sumCongr (Equiv.refl _)).trans g)), ?_, fun α _ V hV x y hx hy => ?_⟩
    · have hgab : ∀ a b, C.linkingMatrix (g a) (g b) =
          fromBlocks B.linkingMatrix 0 0 (diagonal fun _ => d 0) a b :=
        fun a b => congrFun (congrFun hg a) b
      have hfa : ∀ a b, B.linkingMatrix (f a) (f b) =
          fromBlocks L.linkingMatrix 0 0 (diagonal fun i => d i.succ) a b :=
        fun a b => congrFun (congrFun hf a) b
      ext (a | a) (b | b)
      · simp [hgab, hfa]
      · induction b using Fin.cases <;> simp [hgab, hfa]
      · induction a using Fin.cases <;> simp [hgab, hfa]
      · induction a using Fin.cases <;> induction b using Fin.cases <;>
          simp [hgab, hfa, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
            Fin.succ_inj]
    · have h := hV _ _ _ _ _ hC (hv α V hV x _ hx fun i => hy i.succ) (hy 0)
      rw [mul_assoc, mul_comm (∏ i : Fin n, y i.succ)] at h
      rwa [Fin.prod_univ_succ]

/-- A framed link whose linking matrix has nonzero determinant has, with split unknots of nonzero
framings `e i`, the values of an algebraically split link with nonzero framings, for every value
that is multiplicative under split union and unchanged by Kirby equivalence. -/
theorem exists_algebraicallySplit (L : SpatialFramedLink) (h0 : L.linkingMatrix.det ≠ 0) :
    ∃ (n : ℕ) (e : Fin n → ℤ) (L' : SpatialFramedLink) (g : Fin L'.numComponents → ℤ),
      (∀ i, e i ≠ 0) ∧ (∀ i, g i ≠ 0) ∧ L'.linkingMatrix = diagonal g ∧
        (∏ i, g i).natAbs = L.linkingMatrix.det.natAbs * (∏ i, e i).natAbs ∧
        ∀ (α : Type) [CommMonoid α] (V : SpatialFramedLink → α → Prop),
          (∀ A U C x y, A.IsSplitUnion U C → V A x → V U y → V C (x * y)) →
            (∀ A C x, A.IsKirbyEquivalent C → V A x → V C x) →
              ∀ (x : α) (y : Fin n → α), V L x → (∀ i, V (framedUnknot (e i)) (y i)) →
                V L' (x * ∏ i, y i) := by
  obtain ⟨n, e, g, P, he, hg, hP, hPg⟩ :=
    StableDiagonal.exists_stable_diagonal_of_det_ne_zero L.isSymm_linkingMatrix h0
  obtain ⟨B, f, hf, hv⟩ := L.exists_split_framedUnknots n e
  obtain ⟨L', q, hBL', hq⟩ := hPg ▸ realisesMatrix_congruence
    (X := fromBlocks L.linkingMatrix 0 0 (diagonal e)) ⟨B, f, .refl _, hf⟩ P hP
  refine ⟨n, e, L', g ∘ q.symm, he, fun i => hg _, ?_, ?_, fun α _ V hV hK x y hx hy => ?_⟩
  · ext a b
    have := congrFun (congrFun hq (q.symm a)) (q.symm b)
    simpa [diagonal_apply, q.symm.injective.eq_iff] using this
  · have h := congrArg (fun X : Matrix _ _ ℤ => X.det.natAbs) hPg
    simp only [det_mul, det_transpose, det_fromBlocks_zero₂₁, det_diagonal, Int.natAbs_mul,
      Int.isUnit_iff_natAbs_eq.1 hP, one_mul, mul_one] at h
    rw [show ∏ i, (g ∘ q.symm) i = ∏ i, g i from Equiv.prod_comp q.symm g]
    exact h.symm
  · exact hK _ _ _ hBL' (hv α V hV x y hx hy)

/-- Values multiplicative under split union and Kirby invariant include the `SO(3)` value over
that of the sphere: if all such values of `L'` are those of `L` times those of the unknots, then
so is that one. -/
theorem isSO3RTValue_prod_of_multiplicative {L L' : SpatialFramedLink} {n : ℕ} {e : Fin n → ℤ}
    (h : ∀ (α : Type) [CommMonoid α] (V : SpatialFramedLink → α → Prop),
      (∀ A U C x y, A.IsSplitUnion U C → V A x → V U y → V C (x * y)) →
        (∀ A C x, A.IsKirbyEquivalent C → V A x → V C x) →
          ∀ (x : α) (y : Fin n → α), V L x → (∀ i, V (framedUnknot (e i)) (y i)) →
            V L' (x * ∏ i, y i))
    (r : ℕ) (a : ℂˣ) (x : ℂ) (y : Fin n → ℂ) (hr : 3 ≤ r) (ho : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) (hx : L.IsSO3RTValue r a x)
    (hy : ∀ i, (framedUnknot (e i)).IsSO3RTValue r a (y i)) :
    L'.IsSO3RTValue r a (x * ∏ i, y i / LinkDiagram.so3Eta r a) := by
  have hη := LinkDiagram.so3Eta_ne_zero_of_odd hr ho ha
  have h' := h ℂ (fun F v => F.IsSO3RTValue r a (LinkDiagram.so3Eta r a * v))
    (fun A U C v w hC hv hw => by
      refine (congrArg (C.IsSO3RTValue r a) ?_).mp (hC.isSO3RTValue hr ho ha hv hw)
      field_simp)
    (fun A C v hAC hv => (hAC.hasSameSO3RTValues r hr ho a ha _).1 hv)
    (x / LinkDiagram.so3Eta r a) (fun i => y i / LinkDiagram.so3Eta r a)
    (by rwa [mul_div_cancel₀ _ hη]) fun i => by rw [mul_div_cancel₀ _ hη]; exact hy i
  rwa [← mul_assoc, mul_div_cancel₀ _ hη] at h'

end Canon.SpatialFramedLink

namespace Canon.LinkDiagram.RepresentsFramed

variable {D : LinkDiagram} {F : SpatialFramedLink}

/-- With nonzero linking determinant the symmetric `SO(3)` value is `η` times the surgery ratio in
the colours of odd dimension. -/
theorem so3RTValue_eq_eta_mul_oddColourValue (hD : D.RepresentsFramed F)
    (h0 : F.linkingMatrix.det ≠ 0) {r : ℕ} {a : ℂˣ} (hr : 3 ≤ r) (ho : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    D.so3RTValue r a = so3Eta r a * D.oddColourValue r a := by
  have hn : D.numComponents = D.positiveIndex + D.negativeIndex := by
    obtain ⟨κ, -⟩ := hD.exists_componentEquiv
    rw [← UnorientedDiagram.card_component_eq_numComponents, hD.indices_eq_inertia.1,
      hD.indices_eq_inertia.2, (IntegralForm.sign_det F.isSymm_linkingMatrix h0).1]
    exact Fintype.card_congr κ
  have h := so3Eta_sq_mul_curls hr ho ha
  have hη := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h)
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h)
  have hb' := right_ne_zero_of_mul (right_ne_zero_of_mul_eq_one h)
  rw [so3RTValue, oddColourValue, hn, neg_sub, zpow_sub₀ (mul_ne_zero hη hb), zpow_natCast,
    zpow_natCast]
  set b := bracketEval a (curl.evenKirbyBracket r)
  set b' := bracketEval a (curl.mirror.evenKirbyBracket r)
  have hq : (so3Eta r a * b) ^ D.negativeIndex * so3Eta r a ^ D.negativeIndex *
      b' ^ D.negativeIndex = 1 := by
    rw [← mul_pow, ← mul_pow, mul_assoc, h, one_pow]
  field_simp
  linear_combination (so3Eta r a) ^ (1 + D.positiveIndex) * b ^ D.positiveIndex *
    bracketEval a (D.evenKirbyBracket r) * hq

end Canon.LinkDiagram.RepresentsFramed

namespace Canon.SpatialFramedLink

/-- With diagrams of the link, of the unknots and of the algebraically split link, the surgery
ratio of the last is the product of the others, at every odd level `r ≥ 3` and every primitive
`2 r`-th root of unity. -/
theorem oddColourValue_eq_mul_prod {F L : SpatialFramedLink} {n : ℕ} {e : Fin n → ℤ}
    {g : Fin L.numComponents → ℤ} (h0 : F.linkingMatrix.det ≠ 0) (he : ∀ i, e i ≠ 0)
    (hg : ∀ i, g i ≠ 0) (hL : L.linkingMatrix = diagonal g)
    (hv : ∀ (r : ℕ) (a : ℂˣ) (x : ℂ) (y : Fin n → ℂ), 3 ≤ r → Odd r →
      IsPrimitiveRoot (a : ℂ) (2 * r) → F.IsSO3RTValue r a x →
      (∀ i, (framedUnknot (e i)).IsSO3RTValue r a (y i)) →
        L.IsSO3RTValue r a (x * ∏ i, y i / LinkDiagram.so3Eta r a))
    {r : ℕ} {a : ℂˣ} {D E : LinkDiagram} {U : Fin n → LinkDiagram} (hr : 3 ≤ r) (ho : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) (hD : D.RepresentsFramed F) (hE : E.RepresentsFramed L)
    (hU : ∀ i, (U i).RepresentsFramed (framedUnknot (e i))) :
    E.oddColourValue r a = D.oddColourValue r a * ∏ i, (U i).oddColourValue r a := by
  have hη := LinkDiagram.so3Eta_ne_zero_of_odd hr ho ha
  have hL0 : L.linkingMatrix.det ≠ 0 := by
    rw [hL, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hg i
  have hU0 : ∀ i, (framedUnknot (e i)).linkingMatrix.det ≠ 0 := fun i => by
    have : Unique (Fin (framedUnknot (e i)).numComponents) :=
      ((finCongr (numComponents_framedUnknot _)).trans finOneEquiv).unique
    rw [det_unique, linkingMatrix_framedUnknot]
    exact he i
  have h := (hE.isSO3RTValue_iff _).1
    (hv r a _ _ hr ho ha ⟨D, hD, rfl⟩ fun i => ⟨U i, hU i, rfl⟩)
  rw [hE.so3RTValue_eq_eta_mul_oddColourValue hL0 hr ho ha,
    hD.so3RTValue_eq_eta_mul_oddColourValue h0 hr ho ha,
    Finset.prod_congr rfl fun i _ => show (U i).so3RTValue r a / LinkDiagram.so3Eta r a =
      (U i).oddColourValue r a by
        rw [(hU i).so3RTValue_eq_eta_mul_oddColourValue (hU0 i) hr ho ha,
          mul_div_cancel_left₀ _ hη],
    mul_assoc] at h
  exact (mul_left_cancel₀ hη h).symm

/-- A framed link with nonzero linking determinant and framed unknots have, together, the surgery
ratios of an algebraically split link with nonzero framings. -/
theorem exists_algebraicallySplit_oddColourValue (F : SpatialFramedLink)
    (h0 : F.linkingMatrix.det ≠ 0) :
    ∃ (n : ℕ) (e : Fin n → ℤ) (L : SpatialFramedLink) (g : Fin L.numComponents → ℤ),
      (∀ i, e i ≠ 0) ∧ (∀ i, g i ≠ 0) ∧ L.linkingMatrix = diagonal g ∧
        (∏ i, g i).natAbs = F.linkingMatrix.det.natAbs * (∏ i, e i).natAbs ∧
        ∀ (r : ℕ) (a : ℂˣ) (D E : LinkDiagram) (U : Fin n → LinkDiagram), 3 ≤ r → Odd r →
          IsPrimitiveRoot (a : ℂ) (2 * r) → D.RepresentsFramed F → E.RepresentsFramed L →
          (∀ i, (U i).RepresentsFramed (framedUnknot (e i))) →
            E.oddColourValue r a = D.oddColourValue r a * ∏ i, (U i).oddColourValue r a := by
  obtain ⟨n, e, L, g, he, hg, hL, hdet, hv⟩ := F.exists_algebraicallySplit h0
  exact ⟨n, e, L, g, he, hg, hL, hdet, fun r a D E U hr ho ha hD hE hU =>
    oddColourValue_eq_mul_prod h0 he hg hL (isSO3RTValue_prod_of_multiplicative hv) hr ho ha hD hE
      hU⟩

end Canon.SpatialFramedLink

namespace Canon.LinkDiagram

/-- The surgery ratio in the colours of odd dimension depends only on the fourth power of the
variable. -/
theorem oddColourValue_congr (D : LinkDiagram) (r : ℕ) {a b : ℂˣ} (hab : a ^ 4 = b ^ 4) :
    D.oddColourValue r a = D.oddColourValue r b := by
  simp only [oddColourValue, bracketEval_evenKirbyBracket_congr _ r hab]

/-- Beside a primitive `4 r`-th root of unity, `r` odd, there is a primitive `2 r`-th one with the
same fourth power. -/
theorem exists_primitiveRoot_two_mul {r : ℕ} (ho : Odd r) {z : ℂˣ}
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) :
    ∃ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * r) ∧ a ^ 4 = z ^ 4 := by
  obtain ⟨t, rfl⟩ := ho
  -- the exponent `2 * l` is `1` modulo `r`, with `l` prime to `2 * r`
  obtain ⟨l, i, hl, hlo⟩ : ∃ l i : ℕ, 2 * l = 1 + i * (2 * t + 1) ∧ l % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · exact ⟨t + 1, 1, by ring, by omega⟩
    · exact ⟨3 * t + 2, 3, by ring, by omega⟩
  have hcop : l.Coprime (2 * (2 * t + 1)) := by
    refine Nat.Coprime.mul_right (Nat.coprime_two_right.2 (Nat.odd_iff.2 hlo)) ?_
    refine Nat.coprime_of_dvd' fun d _ h₁ h₂ => ?_
    exact (Nat.dvd_add_left (Dvd.dvd.mul_left h₂ i)).1 (hl ▸ Dvd.dvd.mul_left h₁ 2)
  refine ⟨(z ^ 2) ^ l, ?_, ?_⟩
  · have h2 : IsPrimitiveRoot ((z : ℂ) ^ 2) (2 * (2 * t + 1)) := hz.pow (by omega) (by ring)
    simpa using h2.pow_of_coprime l hcop
  · have hz4 : z ^ (4 * (2 * t + 1)) = 1 := Units.ext (by simpa using hz.pow_eq_one)
    rw [← pow_mul, ← pow_mul, ← mul_assoc, hl,
      show (1 + i * (2 * t + 1)) * 4 = 4 + 4 * (2 * t + 1) * i by
      ring, pow_add, pow_mul z (4 * (2 * t + 1)) i, hz4, one_pow, mul_one]

end Canon.LinkDiagram

namespace Canon.SpatialFramedLink

/-- The same products of surgery ratios at every primitive `4 r`-th root of unity, `r` odd. -/
theorem exists_algebraicallySplit_oddColourValue_of_four_mul (F : SpatialFramedLink)
    (h0 : F.linkingMatrix.det ≠ 0) :
    ∃ (n : ℕ) (e : Fin n → ℤ) (L : SpatialFramedLink) (g : Fin L.numComponents → ℤ),
      (∀ i, e i ≠ 0) ∧ (∀ i, g i ≠ 0) ∧ L.linkingMatrix = diagonal g ∧
        (∏ i, g i).natAbs = F.linkingMatrix.det.natAbs * (∏ i, e i).natAbs ∧
        ∀ (r : ℕ) (z : ℂˣ) (D E : LinkDiagram) (U : Fin n → LinkDiagram), 3 ≤ r → Odd r →
          IsPrimitiveRoot (z : ℂ) (4 * r) → D.RepresentsFramed F → E.RepresentsFramed L →
          (∀ i, (U i).RepresentsFramed (framedUnknot (e i))) →
            E.oddColourValue r z = D.oddColourValue r z * ∏ i, (U i).oddColourValue r z := by
  obtain ⟨n, e, L, g, he, hg, hL, hdet, hv⟩ := F.exists_algebraicallySplit_oddColourValue h0
  refine ⟨n, e, L, g, he, hg, hL, hdet, fun r z D E U hr ho hz hD hE hU => ?_⟩
  obtain ⟨a, ha, haz⟩ := LinkDiagram.exists_primitiveRoot_two_mul ho hz
  simp only [← LinkDiagram.oddColourValue_congr _ r haz]
  exact hv r a D E U hr ho ha hD hE hU

end Canon.SpatialFramedLink

end
