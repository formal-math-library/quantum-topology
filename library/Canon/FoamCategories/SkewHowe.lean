/-
The skew Howe functor from the idempotented quantum group of `gl_m` to `sl_n` webs.
-/
import Canon.Lemmas.WebCategory.CKM.Webs
import Canon.QuantumGroup.GlDatum
import Canon.QuantumGroup.Idempotented

/-!
# Quantum skew Howe duality on webs

A weight `λ : Fin m → ℤ` of `gl_m` is `n`-bounded when all its entries lie between `0` and `n`.
Such a weight is read as an object of the spider of `SL_n` webs: the upward strands labelled by
its entries, those labelled `0` or `n` being erased.  The generators `E_i 1_λ` and `F_i 1_λ` go to
ladders with one rung of label `1` between the uprights `i` and `i + 1`, their divided powers
`E_i^(r) 1_λ` and `F_i^(r) 1_λ` to ladders with one rung of label `r`.  These values define the
functor; that there is exactly one functor with them is proved.

* `FoamCat.IsBounded n lam`: the weight is `n`-bounded.
* `FoamCat.weightObj n lam`: the object of the spider.
* `FoamCat.ladderPower n r e i lam mu h`: the ladder with one rung of label `r`.
* `FoamCat.ladderRung n e i lam mu h`: the ladder of one generator.
* `FoamCat.GlUdotHom`: the morphism spaces of `U̇_q(gl_m)`.
* `FoamCat.SkewHoweFunctor n m`: a linear functor with these values.
-/

open CategoryTheory Skein Skein.CKM PresentedBicategory

namespace FoamCat

variable {m : ℕ}

/-- A weight of `gl_m` is `n`-bounded when each of its entries is at least `0` and at most `n`.

See more: ckm-webs-quantum-skew p.18
See more: ckm-webs-quantum-skew p.4 -/
def IsBounded (n : ℕ) (lam : Fin m → ℤ) : Prop :=
  ∀ a, 0 ≤ lam a ∧ lam a ≤ (n : ℤ)

instance (n : ℕ) : DecidablePred (IsBounded (m := m) n) :=
  fun lam => inferInstanceAs (Decidable (∀ a, 0 ≤ lam a ∧ lam a ≤ (n : ℤ)))

variable (n : ℕ)

/-- The upward strands of a list of labels, with the strands labelled `0` or `n` erased. -/
def labelWord (l : List ℕ) : List (signature n).Colour :=
  (l.map (strand n)).flatten

/-- The word of a concatenation of labels is the concatenation of the words. -/
theorem labelWord_append (u v : List ℕ) :
    labelWord n (u ++ v) = labelWord n u ++ labelWord n v := by
  simp [labelWord]

/-- The entries of a weight as labels, a negative entry read as `0`. -/
def labels (lam : Fin m → ℤ) : List ℕ :=
  List.ofFn fun a => (lam a).toNat

/-- The object of the spider of `SL_n` webs over `ℚ(q)` of a weight of `gl_m`: the upward strands
labelled by the entries of the weight, left to right, with labels `0` and `n` erased.

Defined for every weight, negative entries read as `0`; a functor of skew Howe duality sends the
morphisms at a weight that is not `n`-bounded to zero, so only `n`-bounded weights matter. -/
def weightObj (lam : Fin m → ℤ) : Spider n QuantumGroup.Udot.indeterminate :=
  ⟨labelWord n (labels lam)⟩

/-- The labels of a weight, cut around the uprights `i` and `i + 1`. -/
theorem labels_eq_cut (lam : Fin m → ℤ) {a b : Fin m} (hab : (b : ℕ) = a + 1) :
    labels lam = (labels lam).take a ++
      [(lam a).toNat, (lam b).toNat] ++ (labels lam).drop (b + 1) := by
  have hl : (labels lam).length = m := by simp [labels]
  have ha := a.isLt
  have hb := b.isLt
  conv_lhs => rw [← List.take_append_drop a (labels lam),
    List.drop_eq_getElem_cons (show (a : ℕ) < (labels lam).length by omega),
    List.drop_eq_getElem_cons (show (a : ℕ) + 1 < (labels lam).length by omega)]
  simp [labels, List.append_assoc, ← hab]

/-- The left one of the two uprights of the node `i`. -/
def leftUpright (i : Fin (m - 1)) : Fin m := ⟨i, by have := i.isLt; omega⟩

/-- The right one of the two uprights of the node `i`. -/
def rightUpright (i : Fin (m - 1)) : Fin m := ⟨i + 1, by have := i.isLt; omega⟩

/-- The combination of webs of a divided power of a generator at a weight: the rung of label `r`
between the uprights `i` and `i + 1`, to the left for `E`, to the right for `F`, and straight
strands elsewhere. -/
noncomputable def rungDiagram (r : ℕ) (e : ℤˣ) (i : Fin (m - 1)) (lam : Fin m → ℤ) :
    (signature n).Diagram (RatFunc ℚ) :=
  whisk (RatFunc ℚ) (labelWord n ((labels lam).take i))
    (labelWord n ((labels lam).drop (i + 2)))
    (if e = 1 then rungE (RatFunc ℚ) r (lam (leftUpright i)).toNat (lam (rightUpright i)).toNat
      else rungF (RatFunc ℚ) r (lam (leftUpright i)).toNat (lam (rightUpright i)).toNat)

/-- Between `n`-bounded weights the rung joins the objects of the two weights. -/
theorem rungDiagram_mem (r : ℕ) (e : ℤˣ) (i : Fin (m - 1)) {lam mu : Fin m → ℤ}
    (h : lam + ((r : ℤ) * (e : ℤ)) • (QuantumGroup.ReductiveDatum.gl m).root i = mu)
    (hl : IsBounded n lam) (hm : IsBounded n mu) :
    rungDiagram n r e i lam ∈
      PlanarWebSignature.webSpan (RatFunc ℚ) (weightObj n lam).word (weightObj n mu).word := by
  have hb : (rightUpright i : ℕ) = leftUpright i + 1 := rfl
  have val : ∀ a, mu a = lam a + ((r : ℤ) * (e : ℤ)) * ((if a = leftUpright i then 1 else 0) -
      if a = rightUpright i then 1 else 0) := fun a => by
    rw [← h]
    simp only [QuantumGroup.ReductiveDatum.gl, Pi.single_apply, leftUpright, rightUpright,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    split_ifs <;> simp_all [Fin.ext_iff]
  have hne : leftUpright i ≠ rightUpright i := fun he => by
    simp [leftUpright, rightUpright, Fin.ext_iff] at he
  have hlb := val (leftUpright i)
  have hrb := val (rightUpright i)
  simp only [if_pos, if_neg hne, if_neg hne.symm] at hlb hrb
  have ht : (labels mu).take i = (labels lam).take i := by
    apply List.ext_getElem
    · simp [labels]
    · intro j h₁ h₂
      simp only [labels, List.length_take, List.length_ofFn] at h₁
      simp [labels, val, leftUpright, rightUpright, Fin.ext_iff,
        show j ≠ (i : ℕ) by omega, show j ≠ (i : ℕ) + 1 by omega]
  have hd : (labels mu).drop (i + 2) = (labels lam).drop (i + 2) := by
    apply List.ext_getElem
    · simp [labels]
    · intro j h₁ h₂
      simp [labels, val, leftUpright, rightUpright, Fin.ext_iff,
        show (i : ℕ) + 2 + j ≠ i by omega, show (i : ℕ) + 2 + j ≠ i + 1 by omega]
  unfold rungDiagram
  apply whisk_mem (x := strand n (lam (leftUpright i)).toNat ++
      strand n (lam (rightUpright i)).toNat)
    (y := strand n (mu (leftUpright i)).toNat ++ strand n (mu (rightUpright i)).toNat)
  · have := hl (leftUpright i); have := hl (rightUpright i)
    have := hm (leftUpright i); have := hm (rightUpright i)
    rcases Int.units_eq_one_or e with rfl | rfl
    · rw [if_pos rfl]
      push_cast at hlb hrb
      exact rungE_mem (by omega) (by omega)
    · rw [if_neg (by decide)]
      push_cast at hlb hrb
      exact rungF_mem (by omega) (by omega)
  · simp only [weightObj]
    conv_rhs => rw [labels_eq_cut lam hb]
    simp [labelWord, leftUpright, rightUpright, List.append_assoc]
  · simp only [weightObj]
    conv_rhs => rw [labels_eq_cut mu hb]
    simp [labelWord, leftUpright, rightUpright, List.append_assoc, ← ht, ← hd]

/-- The ladder with one rung of label `r` read as a web in the spider of `SL_n` webs: if both ends
are `n`-bounded, the web with one rung of label `r` between the uprights `i` and `i + 1`, moving
`r` units from `i + 1` to `i` for `e = 1` and from `i` to `i + 1` for `e = -1`, with vertical
strands elsewhere and the labels `0`, `n` deleted; otherwise zero.

See more: ckm-webs-quantum-skew p.24
See more: ckm-webs-quantum-skew p.23
See more: ckm-webs-quantum-skew p.25
Convention: the functor that reads ladders as webs, followed into `Sp(SL_n)`, on one rung of label `r`, as such rungs generate all ladders (p.23); the rung is named by the `E_i^(r)` or `F_i^(r)` that p.23 attaches to it; zero when an end is not `n`-bounded, as no ladder has such an end. -/
noncomputable def ladderPower (r : ℕ) (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : lam + ((r : ℤ) * (e : ℤ)) • (QuantumGroup.ReductiveDatum.gl m).root i = mu) :
    weightObj n lam ⟶ weightObj n mu :=
  if hb : IsBounded n lam ∧ IsBounded n mu then
    PlanarWebCategory.homMk (rungDiagram n r e i lam) (rungDiagram_mem n r e i h hb.1 hb.2)
  else 0

/-- The ladder of the generator `E_i 1_λ` (`e = 1`) or `F_i 1_λ` (`e = -1`) in the spider of
`SL_n` webs: if both ends are `n`-bounded, the web with one rung of label `1` between the uprights
`i` and `i + 1`, moving one unit from `i + 1` to `i` for `E` and from `i` to `i + 1` for `F`, with
vertical strands elsewhere; otherwise zero.

See more: queffelec-rose-athfraksl-n-foam p.29
See more: ckm-webs-quantum-skew p.25 -/
noncomputable def ladderRung (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : lam + (e : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = mu) :
    weightObj n lam ⟶ weightObj n mu :=
  ladderPower n 1 e i lam mu (by simpa using h)

/-- The space `1_μ U̇_q(gl_m) 1_λ` of the idempotented quantum group of `gl_m` over `ℚ(q)`.

See more: ckm-webs-quantum-skew p.17
Convention: the ground field is `ℚ(q)` in place of `ℂ(q)`: the defining relations have coefficients in `ℚ(q)`, the `ℂ(q)`-form being the same presentation with scalars extended; the weight spaces of `QuantumGroup.Udot.Hom` for the roots and coroots of `gl_m`. -/
abbrev GlUdotHom (lam mu : Fin m → ℤ) : Type _ :=
  QuantumGroup.Udot.Hom (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).root
    (QuantumGroup.ReductiveDatum.gl m).coroot lam mu

/-- The divided power `E_i^(r) 1_λ` (`e = 1`) or `F_i^(r) 1_λ` (`e = -1`) of `U̇_q(gl_m)`. -/
noncomputable def glPower (r : ℕ) (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : lam + ((r : ℤ) * (e : ℤ)) • (QuantumGroup.ReductiveDatum.gl m).root i = mu) :
    GlUdotHom lam mu :=
  QuantumGroup.UdotOver.divWord (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).root
    _ (RatFunc ℚ) QuantumGroup.Udot.indeterminate
    [(e, i, r)] lam mu (by simpa [QuantumGroup.Udot.wtDiv] using h)

/-- The generator `E_i 1_λ` (`e = 1`) or `F_i 1_λ` (`e = -1`) of `U̇_q(gl_m)`. -/
noncomputable def glGen (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : lam + (e : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = mu) : GlUdotHom lam mu :=
  glPower 1 e i lam mu (by simpa using h)

/-- The functor of quantum skew Howe duality from `U̇_q(gl_m)` to the spider of `SL_n` webs,
defined by its values: a family of `ℚ(q)`-linear maps of the morphism spaces that respects
identities and composition, takes `1_λ` to the vertical strands, each generator `E_i 1_λ`,
`F_i 1_λ` to its ladder with one rung of label `1` and each divided power `E_i^(r) 1_λ`,
`F_i^(r) 1_λ` to that with one rung of label `r`, all morphisms with an end at a weight that is not
`n`-bounded going to zero.

See more: queffelec-rose-athfraksl-n-foam p.29
See more: queffelec-rose-athfraksl-n-foam p.30
See more: ckm-webs-quantum-skew p.25
Convention: the source's functor, given by these values as on p.29, is the one element of this type: that it exists and is unique is a theorem (proved), no part of the definition; for `gl_m`, so all sums `N` at once; over `ℚ(q)`; divided powers follow from `E_i`, `F_i`; zero objects are zero maps. -/
structure SkewHoweFunctor (n m : ℕ) where
  /-- The map on the morphisms from `λ` to `μ`. -/
  map : ∀ lam mu : Fin m → ℤ,
    GlUdotHom lam mu →ₗ[RatFunc ℚ] (weightObj n lam ⟶ weightObj n mu)
  /-- Everything at a weight that is not `n`-bounded goes to zero. -/
  map_of_not_bounded : ∀ lam mu, ¬ (IsBounded n lam ∧ IsBounded n mu) → map lam mu = 0
  /-- The idempotent of an `n`-bounded weight goes to the vertical strands. -/
  map_one : ∀ lam, IsBounded n lam → map lam lam
    (QuantumGroup.UdotOver.one (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).root
      _ (RatFunc ℚ) QuantumGroup.Udot.indeterminate lam)
      = 𝟙 _
  /-- The product goes to the composite. -/
  map_comp : ∀ lam mu nu (x : GlUdotHom mu nu) (y : GlUdotHom lam mu),
    map lam nu (QuantumGroup.UdotOver.comp (QuantumGroup.glCartan m)
      (QuantumGroup.ReductiveDatum.gl m).root _
      (RatFunc ℚ) QuantumGroup.Udot.indeterminate lam mu nu x y) = map lam mu y ≫ map mu nu x
  /-- Each divided power goes to the ladder with one rung of its exponent as label. -/
  map_power : ∀ r e i lam mu h, map lam mu (glPower r e i lam mu h) = ladderPower n r e i lam mu h

/-- Each generator goes to its ladder. -/
theorem SkewHoweFunctor.map_gen {n : ℕ} (S : SkewHoweFunctor n m) (e : ℤˣ) (i : Fin (m - 1))
    (lam mu : Fin m → ℤ) (h : lam + (e : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = mu) :
    S.map lam mu (glGen e i lam mu h) = ladderRung n e i lam mu h :=
  S.map_power 1 e i lam mu _

end FoamCat
