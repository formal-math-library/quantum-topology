/-
Invariance of Lescop's formula under isotopy and Fenn–Rourke moves.
-/
import Canon.Kirby.FennRourke
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Kirby.TwistLinking
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Lescop.BlowDownInertia
import Canon.Lemmas.Lescop.FormulaInvariance
import Canon.Lescop.Invariant

/-!
# Invariance of Lescop's formula

Given that every link of the sphere has exactly one coefficient `ζ` and that reversing components
keeps it, the value of the formula exists, is unique and is kept by isotopy of framed links,
which may renumber and reverse components.  Given also the identity of the surgery sums under a
blow-down, `(-1)^(b₋) F` is kept by Fenn–Rourke moves, hence along a chain of them.

## Main results

* `Lescop.existsUnique_isFormulaValue`.
* `Lescop.ofFormulaValue_eq_of_fennRourkeEquivalent`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Diagram

namespace Lescop

variable {m n : ℕ}

/-- The sphere of dimension three. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- `ζ` depends on the isotopy class only. -/
theorem IsZeta.of_isotopicB {L L' : Knot.Link (𝓡 3) S3 n} {z : ℚ} (h : IsZeta L z)
    (hL : L.IsotopicB L') : IsZeta L' z := by
  obtain ⟨D, o, hD, hz⟩ := h
  exact ⟨D, o, hD.of_isotopic hL, hz⟩

/-- `ζ` does not depend on the numbering of the components of a sublink. -/
theorem IsZeta.sublink_of_range {L : Knot.Link (𝓡 3) S3 n} {a b : ℕ} {f : Fin a ↪ Fin n}
    {g : Fin b ↪ Fin n} {z : ℚ} (h : IsZeta (L.sublink f) z) (hfg : Set.range g = Set.range f) :
    IsZeta (L.sublink g) z := by
  obtain rfl : a = b := by
    simpa using (Nat.card_range_of_injective f.injective).symm.trans
      ((congrArg (fun s : Set (Fin n) => Nat.card s) hfg.symm).trans
        (Nat.card_range_of_injective g.injective))
  choose σ hσ using fun i => hfg.le ⟨i, rfl⟩
  have hinj : Function.Injective σ := fun i j hij => g.injective (by rw [← hσ i, ← hσ j, hij])
  let π : Equiv.Perm (Fin a) := Equiv.ofBijective σ hinj.bijective_of_finite
  obtain ⟨D, o, ⟨L₀, hiso, hD⟩, hz⟩ := h
  refine ⟨D, o, ⟨L₀.reindex π, ?_, hD.reindex π⟩, hz⟩
  have e : (L.sublink f).sublink π.toEmbedding = L.sublink g :=
    Knot.Link.ext fun i t => by
      show L (f (σ i)) t = L (g i) t
      rw [hσ i]
  rw [← e]
  exact hiso.sublink π.toEmbedding

/-- The value of the formula, written with the abstract sum. -/
theorem isFormulaValue_iff_formulaSum (L : Knot.IntFramedLink (𝓡 3) S3 n) (x : ℚ) :
    IsFormulaValue L x ↔ ∃ ζ : Finset (Fin n) → ℚ,
      (∀ J : Finset (Fin n), J.Nonempty →
        IsZeta (L.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ J)) ∧
      x = formulaSum (L.toLink.linkingMatrix L.framing) ζ +
        ((L.toLink.linkingMatrix L.framing).det : ℚ) *
          (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8 := by
  refine exists_congr fun ζ => and_congr_right fun _ => ?_
  have e : ∀ J : Finset (Fin n), figureEightLinking ((L.toLink.linkingMatrix L.framing).submatrix
      (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) =
        figureEightOn (L.toLink.linkingMatrix L.framing) J := fun J =>
    (figureEightOn_eq_figureEightLinking _ J (J.orderIsoOfFin rfl).toEquiv).symm
  simp only [formulaSum, e]

section Zeta

variable (hZ : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) S3 n), 0 < n → ∃! z, IsZeta L z)
include hZ

/-- **The formula has exactly one value on every framed link.** -/
theorem existsUnique_isFormulaValue (L : Knot.IntFramedLink (𝓡 3) S3 n) :
    ∃! x, IsFormulaValue L x := by
  classical
  have h : ∀ J : Finset (Fin n), ∃ z : ℚ,
      J.Nonempty → IsZeta (L.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding) z := fun J => by
    by_cases hJ : J.Nonempty
    · exact ⟨_, fun _ => (hZ _ _ (Finset.card_pos.2 hJ)).exists.choose_spec⟩
    · exact ⟨0, fun h => absurd h hJ⟩
  choose ζ hζ using h
  refine ⟨_, (isFormulaValue_iff_formulaSum L _).2 ⟨ζ, hζ, rfl⟩, fun y hy => ?_⟩
  obtain ⟨ζ', hζ', rfl⟩ := (isFormulaValue_iff_formulaSum L y).1 hy
  refine congrArg (· + _) (Finset.sum_congr rfl fun J hJ => ?_)
  have hne := (Finset.mem_filter.1 hJ).2
  rw [(hZ _ _ (Finset.card_pos.2 hne)).unique (hζ' J hne) (hζ J hne)]

variable (hrev : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) S3 n) (ε : Fin n → Bool) (z : ℚ),
  IsZeta L z → IsZeta (L.reorient ε) z)
include hrev

omit hZ in
/-- **Isotopy of framed links keeps the value of the formula.** -/
theorem IsFormulaValue.of_isotopicB {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} {x : ℚ} (hx : IsFormulaValue L x) (h : L.IsotopicB L') :
    IsFormulaValue L' x := by
  obtain ⟨ζ, hζ, rfl⟩ := (isFormulaValue_iff_formulaSum L x).1 hx
  refine (isFormulaValue_iff_formulaSum L' _).2 ?_
  have hneg := h.negInertia_linkingMatrix_eq
  have hpos := h.posInertia_linkingMatrix_eq
  have hdet := h.det_linkingMatrix_eq
  obtain ⟨e, ε, hiso, hf⟩ := h
  let d : Fin n → ℤ := fun a => bif ε a then -1 else 1
  have hdd : ∀ a, d a * d a = 1 := fun a => by cases ha : ε a <;> simp [d, ha]
  have hM : ∀ a b, L'.toLink.linkingMatrix L'.framing a b =
      d a * L.toLink.linkingMatrix L.framing (e a) (e b) * d b := fun a b => by
    by_cases hab : a = b
    · subst hab
      rw [Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self, hf,
        mul_right_comm, hdd, one_mul]
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hab,
        Knot.Link.linkingMatrix_apply_of_ne _ _ (fun h => hab (e.injective h)),
        ← hiso.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_reorient,
        Knot.Link.sphereLinkingNumber_sublink]
      simp only [d, Equiv.coe_toEmbedding]
      ring
  refine ⟨fun J => ζ (J.map e.toEmbedding), fun J hJ => ?_, ?_⟩
  · refine IsZeta.of_isotopicB ?_ (hiso.sublink (J.orderEmbOfFin rfl).toEmbedding)
    have hK : (L.toLink.sublink e.toEmbedding).sublink (J.orderEmbOfFin rfl).toEmbedding =
        L.toLink.sublink ((J.orderEmbOfFin rfl).toEmbedding.trans e.toEmbedding) :=
      Knot.Link.ext fun _ _ => rfl
    have hR : ((L.toLink.sublink e.toEmbedding).reorient ε).sublink
        (J.orderEmbOfFin rfl).toEmbedding =
          ((L.toLink.sublink e.toEmbedding).sublink (J.orderEmbOfFin rfl).toEmbedding).reorient
            (ε ∘ J.orderEmbOfFin rfl) := Knot.Link.ext fun _ _ => rfl
    rw [hR, hK]
    refine hrev _ _ _ _ ((hζ _ (hJ.map)).sublink_of_range ?_)
    simp only [Function.Embedding.coe_trans, Set.range_comp, RelEmbedding.coe_toEmbedding,
      Finset.range_orderEmbOfFin, Finset.coe_map]
  · rw [formulaSum_conj e d hdd hM (ζ := ζ) fun J _ => rfl, hdet, Matrix.signature,
      Matrix.signature, hpos, hneg]

end Zeta

/-- A blow-down lowers the linking matrix by the rule of Fenn and Rourke. -/
theorem exists_blowDown_linkingMatrix {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} (h : Kirby.IsFennRourkeBlowDown L L') :
    ∃ (k : Fin m) (f : Fin n ↪ Fin m), Set.range f = {k}ᶜ ∧
      (L.framing k = 1 ∨ L.framing k = -1) ∧
      ∀ a b, L'.toLink.linkingMatrix L'.framing a b =
        L.toLink.linkingMatrix L.framing (f a) (f b) - L.framing k *
          L.toLink.linkingMatrix L.framing (f a) k * L.toLink.linkingMatrix L.framing k (f b) := by
  obtain ⟨k, f, ψ, hf, hε, hψ, hk, hL'⟩ := h
  exact ⟨k, f, hf, hε,
    Kirby.linkingMatrix_apply_of_fullTwist L.toLink L'.toLink L.framing L'.framing k f ψ
      (fun i => hf.le ⟨i, rfl⟩) hψ hk (fun i => (hL' i).1) fun i => (hL' i).2⟩

/-- **`(-1)^(b₋) F` under a blow-down**, from the identity of the surgery sums. -/
theorem ofFormulaValue_eq_of_blowDown {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} {k : Fin m} {f : Fin n ↪ Fin m}
    (hf : Set.range f = {k}ᶜ) (hε : L.framing k = 1 ∨ L.framing k = -1)
    (hM : ∀ a b, L'.toLink.linkingMatrix L'.framing a b =
      L.toLink.linkingMatrix L.framing (f a) (f b) - L.framing k *
        L.toLink.linkingMatrix L.framing (f a) k * L.toLink.linkingMatrix L.framing k (f b))
    {ζ : Finset (Fin m) → ℚ} {ζ' : Finset (Fin n) → ℚ}
    (hh : formulaSum (L.toLink.linkingMatrix L.framing) ζ +
          ((L'.toLink.linkingMatrix L'.framing).det : ℚ) / 8 =
        L.framing k * formulaSum (L'.toLink.linkingMatrix L'.framing) ζ') :
    IsLescopInvariant.ofFormulaValue L (formulaSum (L.toLink.linkingMatrix L.framing) ζ +
        ((L.toLink.linkingMatrix L.framing).det : ℚ) *
          (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8) =
      IsLescopInvariant.ofFormulaValue L' (formulaSum (L'.toLink.linkingMatrix L'.framing) ζ' +
        ((L'.toLink.linkingMatrix L'.framing).det : ℚ) *
          (((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8) := by
  have hs := Knot.Link.linkingMatrix_isSymm L.toLink L.framing
  have hs' := Knot.Link.linkingMatrix_isSymm L'.toLink L'.framing
  have hkk := Knot.Link.linkingMatrix_apply_self L.toLink L.framing k
  unfold IsLescopInvariant.ofFormulaValue
  rw [neg_one_pow_negInertia_of_blowDown hs hs' hf hε hkk hM,
    signature_of_blowDown hs hs' hf hε hkk hM, det_of_blowDown hs hf hε hkk hM]
  rcases hε with e | e <;> rw [e] at hh ⊢ <;>
    simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_neg] at hh ⊢
  · linear_combination
      ((-1 : ℚ) ^ ((L'.toLink.linkingMatrix L'.framing).map
        (Int.cast : ℤ → ℝ)).negInertia) * hh
  · linear_combination
      (-(-1 : ℚ) ^ ((L'.toLink.linkingMatrix L'.framing).map
        (Int.cast : ℤ → ℝ)).negInertia) * hh

/-- **`(-1)^(b₋) F` under a blow-down**, from the identity on the surgered component and the
others: `σ` numbers them, `e` and `l` are the linking data of the others. -/
theorem ofFormulaValue_eq_of_consMatrix
    (hZ : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) S3 n), 0 < n → ∃! z, IsZeta L z)
    {L : Knot.IntFramedLink (𝓡 3) S3 m} {L' : Knot.IntFramedLink (𝓡 3) S3 n} {k : Fin m}
    {f : Fin n ↪ Fin m} (hf : Set.range f = {k}ᶜ) (hε : L.framing k = 1 ∨ L.framing k = -1)
    (hM : ∀ a b, L'.toLink.linkingMatrix L'.framing a b =
      L.toLink.linkingMatrix L.framing (f a) (f b) - L.framing k *
        L.toLink.linkingMatrix L.framing (f a) k * L.toLink.linkingMatrix L.framing k (f b))
    {σ : Option (Fin n) ≃ Fin m} (hk : σ none = k) (hσ : ∀ a, σ (some a) = f a)
    {e : Matrix (Fin n) (Fin n) ℤ} {l : Fin n → ℤ}
    (he : ∀ a b, e a b = L.toLink.linkingMatrix L.framing (f a) (f b))
    (hl : ∀ a, l a = L.toLink.linkingMatrix L.framing k (f a))
    {ζ : Finset (Option (Fin n)) → ℚ} {ζ' : Finset (Fin n) → ℚ}
    (hζ : ∀ J : Finset (Option (Fin n)), J.Nonempty → IsZeta (L.toLink.sublink
      ((J.map σ.toEmbedding).orderEmbOfFin rfl).toEmbedding) (ζ J))
    (hζ' : ∀ J : Finset (Fin n), J.Nonempty →
      IsZeta (L'.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ' J))
    (hid : formulaSum (consMatrix e l (L.framing k)) ζ +
        ((blowDownMatrix e l (L.framing k)).det : ℚ) / 8 =
      L.framing k * formulaSum (blowDownMatrix e l (L.framing k)) ζ')
    {x x' : ℚ} (hx : IsFormulaValue L x) (hx' : IsFormulaValue L' x') :
    IsLescopInvariant.ofFormulaValue L x = IsLescopInvariant.ofFormulaValue L' x' := by
  have hsym := fun a b => (Knot.Link.linkingMatrix_isSymm L.toLink L.framing).apply a b
  have hE' : blowDownMatrix e l (L.framing k) = L'.toLink.linkingMatrix L'.framing :=
    Matrix.ext fun a b => by rw [hM, blowDownMatrix, he, hl, hl, hsym k (f a)]
  let ζ₀ : Finset (Fin m) → ℚ := fun J => ζ (J.map σ.symm.toEmbedding)
  have hcons : formulaSum (consMatrix e l (L.framing k)) ζ =
      formulaSum (L.toLink.linkingMatrix L.framing) ζ₀ := by
    refine formulaSum_conj σ (fun _ => 1) (fun _ => one_mul 1) (fun a b => ?_) fun J _ => ?_
    · rw [one_mul, mul_one]
      rcases a with _ | a <;> rcases b with _ | b <;>
        simp only [hk, hσ, consMatrix, he, hl, Knot.Link.linkingMatrix_apply_self]
      exact (hsym _ _).symm
    · simp [ζ₀, Finset.map_map]
  have hv := existsUnique_isFormulaValue hZ L
  have hv' := existsUnique_isFormulaValue hZ L'
  rw [hE', hcons] at hid
  rw [hv.unique hx ((isFormulaValue_iff_formulaSum L _).2 ⟨ζ₀, fun J hJ => ?_, rfl⟩),
    hv'.unique hx' ((isFormulaValue_iff_formulaSum L' _).2 ⟨ζ', hζ', rfl⟩)]
  · exact ofFormulaValue_eq_of_blowDown hf hε hM hid
  · refine (hζ _ hJ.map).sublink_of_range ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
    simp [Finset.map_map]

/-- **`(-1)^(b₋) F` along isotopies and Fenn–Rourke moves.**  The hypotheses are the existence
and uniqueness of `ζ`, its invariance under reversal and the invariance under one blow-down. -/
theorem ofFormulaValue_eq_of_fennRourkeEquivalent
    (hZ : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) S3 n), 0 < n → ∃! z, IsZeta L z)
    (hrev : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) S3 n) (ε : Fin n → Bool) (z : ℚ),
      IsZeta L z → IsZeta (L.reorient ε) z)
    (hB : ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) S3 m) (L' : Knot.IntFramedLink (𝓡 3) S3 n)
      (x x' : ℚ), Kirby.IsFennRourkeBlowDown L L' → IsFormulaValue L x → IsFormulaValue L' x' →
      IsLescopInvariant.ofFormulaValue L x = IsLescopInvariant.ofFormulaValue L' x')
    {L : Knot.IntFramedLink (𝓡 3) S3 m} {L' : Knot.IntFramedLink (𝓡 3) S3 n} {x x' : ℚ}
    (h : Kirby.FennRourkeEquivalent L L') (hx : IsFormulaValue L x) (hx' : IsFormulaValue L' x') :
    IsLescopInvariant.ofFormulaValue L x = IsLescopInvariant.ofFormulaValue L' x' := by
  suffices H : ∀ b : Σ k, Knot.IntFramedLink (𝓡 3) S3 k,
      Relation.ReflTransGen (fun a b : Σ k, Knot.IntFramedLink (𝓡 3) S3 k =>
        a.2.IsotopicB b.2 ∨ Kirby.IsFennRourkeMove a.2 b.2) ⟨m, L⟩ b →
      ∀ y, IsFormulaValue b.2 y →
        IsLescopInvariant.ofFormulaValue L x = IsLescopInvariant.ofFormulaValue b.2 y from
    H _ h x' hx'
  intro b hb
  induction hb with
  | refl => exact fun y hy => by rw [(existsUnique_isFormulaValue hZ L).unique hy hx]
  | @tail b c _ hbc ih =>
    intro y hy
    obtain ⟨z, hz⟩ := (existsUnique_isFormulaValue hZ b.2).exists
    refine (ih z hz).trans ?_
    rcases hbc with hi | hd | hu
    · rw [(existsUnique_isFormulaValue hZ c.2).unique hy (hz.of_isotopicB hrev hi)]
      exact congrArg (fun k : ℕ => (-1 : ℚ) ^ k * z) hi.negInertia_linkingMatrix_eq.symm
    · exact hB _ _ _ _ _ _ hd hz hy
    · exact (hB _ _ _ _ _ _ hu hy hz).symm

end Lescop
