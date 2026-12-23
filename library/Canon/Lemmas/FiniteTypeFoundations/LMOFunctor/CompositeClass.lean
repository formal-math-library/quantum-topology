import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeDiagram
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StackPresents

/-!
# The normalised value of a composite of classes

Values of two composable classes are read on diagrams of their presentations. If a diagram of the
upper one, a row of clasps and a diagram of the lower one stack to a diagram of a presentation of
the composite, the composite has as normalised value the composition of the two values. It is
enough to stack straight presentations, as values are unique and straight presentations exist.

## Main results

* `FiniteTypeFoundations.isLMOValue_comp`.
-/

noncomputable section

namespace FiniteTypeFoundations

open CompositeKernel Jacobi Matrix StrandChord

variable {g f h : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- A value of a class is computed from a straight presentation of one of its representatives,
if straight presentations exist and values are unique. -/
theorem exists_straight_value (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    (hlink : ReadsLinking Φ)
    (hpres : ∀ {g f : ℕ} (T : BottomTopTangle g f), T.toCobordism.IsHomologyCube →
      ∃ T' : BottomTopTangle g f, T'.toCobordism = T.toCobordism ∧
        (∀ M, T.Presents M → T'.Presents M) ∧
        ∃ (k : ℕ) (S : FramedTangleB (g + f) k) (Lk : Matrix (Fin k) (Fin k) ℤ),
          IsStraightPresentation S T' (fun _ => 1) ∧ IsCircleLinkingMatrix S Lk ∧ Lk.IsSymm ∧
            Lk.det ≠ 0)
    (hdiag : ∀ {g f k : ℕ} (T : BottomTopTangle g f) (S : FramedTangleB (g + f) k),
      IsSurgeryOn S T → ∀ w v : NonAssocWord Unit, w.length = g → v.length = f →
        ∃ D : QTangleDecomposition (ArcIndex g f ⊕ Fin k),
          D.Presents (presentationComponents g f k) S ∧ D.top = bulletWord w ∧
            D.bottom = bulletWord v)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    {w v : NonAssocWord Unit} (hw : w.length = g) (hv : v.length = f)
    (c : LagrangianClass g f) {z : TsA ℚ g f} (hz : IsLMOValue Φ w v c.1 z) :
    ∃ (M : Cobordism g f) (u : TsA ℚ g f) (t : TsA ℚ g g),
      Quot.mk _ M = c.1 ∧ M.IsLagrangian ∧
      (∃ T : BottomTopTangle g f, T.Presents M ∧ T.toCobordism.IsHomologyCube ∧
        ∃ (k : ℕ) (S : FramedTangleB (g + f) k) (Lk : Matrix (Fin k) (Fin k) ℤ)
          (D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)),
          IsStraightPresentation S T (fun _ => 1) ∧ IsCircleLinkingMatrix S Lk ∧
            D.Presents (presentationComponents g f k) S ∧ D.top = bulletWord w ∧
            D.bottom = bulletWord v ∧ IsSurgeryValue Φ D Lk u.1) ∧
      t.1 = tGenus Φ g ∧ z = TsA.comp u t := by
  obtain ⟨M, hMc, hM⟩ := c.2
  obtain ⟨T, hc, hT⟩ := hM.exists_presents_isHomologyCube
  obtain ⟨T', hTT', hT', k, S, Lk, hS, hLk, hsymm, hdetZ⟩ := hpres T hc
  obtain ⟨D, hD, htop, hbot⟩ := hdiag T' S hS.isSurgeryPresentation w v hw hv
  have hdet : (Lk.map ((↑) : ℤ → ℚ)).det ≠ 0 := by
    rw [show Lk.map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Lk from rfl, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdetZ
  have hc' : T'.toCobordism.IsHomologyCube := hTT' ▸ hc
  obtain ⟨u, hu⟩ := exists_value_presentation hΦ hlink hM hc' (hT' M hT)
    hS.isSurgeryPresentation hLk hsymm hD hdet
  let t : TsA ℚ g g := ⟨_, TKernel.tGenus_mem_topSubstantial
    (TKernel.isGaussianAlong_claspSeries hA hΦ) g⟩
  refine ⟨M, u, t, hMc, hM, ⟨T', hT' M hT, hc', k, S, Lk, D, hS, hLk, hD, htop, hbot, hu⟩, rfl,
    huniq hw hv c _ _ hz ⟨⟨hA, hΦ, hw, hv, c.2⟩, M, u, t, hMc, ⟨T', hT' M hT, hc', k, S, Lk, D,
      ⟨hc', hS.isSurgeryPresentation⟩, hLk, hD, htop, hbot, hu⟩, rfl, rfl⟩⟩

/-- **The normalised values compose.** The class `c` lies on top of `d`. -/
theorem isLMOValue_comp (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) (hlink : ReadsLinking Φ)
    (hpres : ∀ {g f : ℕ} (T : BottomTopTangle g f), T.toCobordism.IsHomologyCube →
      ∃ T' : BottomTopTangle g f, T'.toCobordism = T.toCobordism ∧
        (∀ M, T.Presents M → T'.Presents M) ∧
        ∃ (k : ℕ) (S : FramedTangleB (g + f) k) (Lk : Matrix (Fin k) (Fin k) ℤ),
          IsStraightPresentation S T' (fun _ => 1) ∧ IsCircleLinkingMatrix S Lk ∧ Lk.IsSymm ∧
            Lk.det ≠ 0)
    (hdiag : ∀ {g f k : ℕ} (T : BottomTopTangle g f) (S : FramedTangleB (g + f) k),
      IsSurgeryOn S T → ∀ w v : NonAssocWord Unit, w.length = g → v.length = f →
        ∃ D : QTangleDecomposition (ArcIndex g f ⊕ Fin k),
          D.Presents (presentationComponents g f k) S ∧ D.top = bulletWord w ∧
            D.bottom = bulletWord v)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    (hstack : StackPresents) {w x v : NonAssocWord Unit} (hw : w.length = h) (hx : x.length = g)
    (hv : v.length = f)
    (c : LagrangianClass h g) (d : LagrangianClass g f) {y : TsA ℚ h g} {z : TsA ℚ g f}
    (hy : IsLMOValue Φ w x c.1 y) (hz : IsLMOValue Φ x v d.1 z) :
    IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y) := by
  obtain ⟨N, uN, th, hNc, hNlag', ⟨TN, hTN, hcN, l, SN, LkN, DN, hstrN, hLkN, hDN, hwN, hxN,
    hvalN⟩, hth, rfl⟩ := exists_straight_value hA hΦ hlink hpres hdiag huniq hw hx c hy
  obtain ⟨M, uM, t, hMd, hMlag', ⟨TM, hTM, hcM, k, SM, LkM, DM, hstrM, hLkM, hDM, hxM, hvM,
    hvalM⟩, ht, rfl⟩ := exists_straight_value hA hΦ hlink hpres hdiag huniq hx hv d hz
  have hSN := hstrN.isSurgeryPresentation
  have hSM := hstrM.isSurgeryPresentation
  have hdM := hvalM.1
  have hdN := hvalN.1
  have hsymm : ∀ {j : ℕ} {Lk : Matrix (Fin j) (Fin j) ℤ}, (Lk.map ((↑) : ℤ → ℚ)).IsSymm →
      Lk.IsSymm := fun h => IsSymm.ext fun i j => by simpa using h.apply i j
  have hLM : LkM.IsSymm := by obtain ⟨-, G, -, hG, -⟩ := hvalM; exact hsymm hG.1
  have hLN : LkN.IsSymm := by obtain ⟨-, G, -, hG, -⟩ := hvalN; exact hsymm hG.1
  obtain ⟨U, C, hU, h1, htop⟩ :=
    exists_linkingBlocks hlink hMlag' hcM hTM hSM hLkM hDM hdM
  obtain ⟨U', C', hU', h1', htop'⟩ :=
    exists_linkingBlocks hlink hNlag' hcN hTN hSN hLkN hDN hdN
  have hZM := DM.isComulSquare_withNu hΦ.component_zero hΦ.comul_component
    fun y => DM.numMinima y + if Sum.isRight y then 1 else 0
  have hZN := DN.isComulSquare_withNu hΦ.component_zero hΦ.comul_component
    fun y => DN.numMinima y + if Sum.isRight y then 1 else 0
  have hUM : U.submatrix Sum.inl Sum.inl - (Cᵀ.submatrix id Sum.inl)ᵀ *
      (LkM.map ((↑) : ℤ → ℚ))⁻¹ * Cᵀ.submatrix id Sum.inl = 0 := by
    ext i j
    simpa [Matrix.mul_apply] using htop i j
  let iM : TsA ℚ g f :=
    ⟨_, gaussianIntegralAlong_mem_topSubstantial hZM hU hLM DM.closed h1 htop⟩
  let iN : TsA ℚ h g :=
    ⟨_, gaussianIntegralAlong_mem_topSubstantial hZN hU' hLN DN.closed h1' htop'⟩
  have huM : uM.1 = JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ LkM) * iM.1 :=
    IsSurgeryValue.eq (closed_of_presents hDM) hvalM ⟨hdM, _,
      isSymmetrizedLift_canonicalLift _ _, isGaussianAlong_link hZM hU hLM DM.closed h1, rfl⟩
  have huN : uN.1 = JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ LkN) * iN.1 :=
    IsSurgeryValue.eq (closed_of_presents hDN) hvalN ⟨hdN, _,
      isSymmetrizedLift_canonicalLift _ _, isGaussianAlong_link hZN hU' hLN DN.closed h1', rfl⟩
  obtain ⟨DT, hrow, -, -, -, GT, hGT, hT⟩ := exists_claspDiagram Φ x hx
  obtain ⟨P, TP, n, S, Lk, D, m, D₂, cs, cs₂, e, hP, hcP, hTP, hS, hLk, hD, hs, hs₂, hpieces⟩ :=
    hstack M N TM TN SM SN LkM LkN DM DN DT x hTM hstrM hLkM hDM hTN hstrN
      hLkN hDN hx hrow hxM hxN
  obtain ⟨UP, CP, -, hP1, -⟩ := hlink TP S Lk D hS hLk hD
  have hval : IsSurgeryValue Φ D Lk (TsA.comp (TsA.comp uM t) uN).1 :=
    isSurgeryValue_composite (TKernel.isGaussianAlong_claspSeries hA hΦ) hs hs₂ e hpieces
      (isSymmetrizedLift_canonicalLift _ _) hGT (isSymmetrizedLift_canonicalLift _ _) hT
      (isGaussianAlong_lowerColours hZM hU hLM DM.closed h1)
      (isGaussianAlong_upperColours hZN hU' hLN DN.closed h1') hdM hdN hUM hΦ.component_zero
      (fun a b => (hP1 (Sum.inr a) (Sum.inr b)).trans (by simp))
      (u := iM) (u' := uM) t (v := iN) (v' := uN) ht rfl rfl huM huN
  refine ⟨⟨hA, hΦ, hw, hv, (LagrangianClass.comp c d).2⟩, P, TsA.comp (TsA.comp uM t) uN, th, ?_, ⟨TP, hTP, hcP hMlag' hNlag', n, S, Lk, D,
    ⟨hcP hMlag' hNlag', hS⟩,
    hLk, hD,
    hs.top.trans hwN, (hs.bottom.trans hs₂.bottom).trans hvM, hval⟩, hth,
    (TsA.comp_assoc (TsA.comp uM t) uN th).symm⟩
  rw [hP, hNc, hMd]
  rfl

end FiniteTypeFoundations

end
