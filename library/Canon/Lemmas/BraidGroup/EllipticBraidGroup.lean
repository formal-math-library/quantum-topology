/-
The elliptic braid group is the fundamental group of the configurations of points of the torus.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Presentation
import Canon.Lemmas.FundamentalGroup.GreatCircle

/-!
# The braid group of the torus

The elliptic braid group, given by generators and relations, is the fundamental group of the space
of unordered configurations of points of the torus.

## Main results

* `EllipticBraid.TorusBraidGroup.nonempty_mulEquiv_fundamentalGroup`: the isomorphism, at every
  configuration.
* `EllipticBraid.TorusBraidGroup.exists_mulEquiv_loops`: the loops that correspond to the
  generators.
-/

open EllipticBraid unitInterval

namespace PuncturedTorusBraid

variable {n : ℕ}

/-- The configurations of the surface without puncture are those of the torus. -/
def closedHomeomorph (n : ℕ) : UnorderedConfigurationSpace (Fin n) (PuncturedTorus False) ≃ₜ
    UnorderedConfigurationSpace (Fin n) (UnitAddCircle × UnitAddCircle) where
  toFun := UnorderedConfigurationSpace.map Subtype.val Subtype.val_injective
  invFun := UnorderedConfigurationSpace.map (fun p => ⟨p, False.elim⟩)
    fun _ _ h => congrArg Subtype.val h
  left_inv S := by
    obtain ⟨w, rfl⟩ := UnorderedConfigurationSpace.mk_surjective S
    rfl
  right_inv S := by
    obtain ⟨w, rfl⟩ := UnorderedConfigurationSpace.mk_surjective S
    rfl
  continuous_toFun := UnorderedConfigurationSpace.continuous_map continuous_subtype_val _
  continuous_invFun :=
    UnorderedConfigurationSpace.continuous_map (continuous_id.subtype_mk _) _

/-- The coordinates of the base points, numbered from the last one. -/
theorem basePoints_rev (k : Fin n) :
    basePoints n k.rev = ((k + 1 : ℝ) / (n + 1), 1 - (k + 1 : ℝ) / (n + 1)) := by
  have hk : ((k.rev : ℕ) : ℝ) = n - (k + 1) := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [basePoints, EllipticBraid.step, hk]
  refine Prod.ext ?_ ?_ <;> field_simp <;> ring

/-- A standard loop of the closed torus is traced by its points, numbered from the last one. -/
theorem exists_path_rev (f : I → Fin n → ℝ × ℝ) (hc : Continuous f)
    (h : ∀ t, IsAdmissible (f t)) (p : Equiv.Perm (Fin n)) (h₀ : f 0 = basePoints n)
    (h₁ : ∀ i, torusPoint (f 1 i) = torusPoint (basePoints n (p i))) (F : I → Fin n → ℂ)
    (hF : ∀ t k, f t k.rev = ((F t k).re, (F t k).im)) :
    ∃ γ, FundamentalGroup.mulEquivOfHomotopyEquiv (closedHomeomorph n).toHomotopyEquiv
        (EllipticBraid.basepoint False n) (loopOfFamily False f hc h p h₀ h₁) =
          FundamentalGroup.fromPath (.mk γ) ∧
      ∀ t, ∃ hi, γ t = .mk ⟨fun k => ((F t k).re, (F t k).im), hi⟩ := by
  have e : ∀ t, (fun k : Fin n => (((F t k).re : UnitAddCircle), ((F t k).im : UnitAddCircle))) =
      (fun i => torusPoint (f t i)) ∘ Fin.revPerm := fun t => funext fun k => by
    simp [torusPoint, hF]
  refine ⟨Path.map _ (closedHomeomorph n).continuous, rfl, fun t =>
    ⟨(e t).symm ▸ (h t).2.comp Fin.revPerm.injective, ?_⟩⟩
  exact UnorderedConfigurationSpace.mk_eq_mk_iff.2 ⟨Fin.revPerm, e t⟩

/-- The exchange of two neighbouring base points is the half turn about their midpoint. -/
theorem exchangePoints_rev {b : Fin n → ℂ}
    (hb : ∀ k, b k = ⟨(k + 1) / (n + 1), 1 - (k + 1) / (n + 1)⟩) (i : Fin (n - 1)) {p q : Fin n}
    (hp : (p : ℕ) = i) (hq : (q : ℕ) = i + 1) (t : ℝ) (k : Fin n) {z : ℂ}
    (hz : z = if k = p ∨ k = q then
      (b p + b q) / 2 + Complex.exp (Real.pi * t * Complex.I) * (b k - (b p + b q) / 2) else b k) :
    exchangePoints n i.rev t k.rev = (z.re, z.im) := by
  have hi : ((i.rev : ℕ) : ℝ) = n - (i + 2) := by
    rw [Fin.val_rev, Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hkrev : (k.rev : ℕ) = n - (k + 1) := Fin.val_rev k
  have hirev : (i.rev : ℕ) = n - 1 - (i + 1) := Fin.val_rev i
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hp' : ((p : ℕ) : ℝ) = i := by rw [hp]
  have hq' : ((q : ℕ) : ℝ) = i + 1 := by rw [hq]; push_cast; ring
  have hpq : (b p + b q) / 2 =
      ⟨(2 * i + 3) / (2 * (n + 1)), 1 - (2 * i + 3) / (2 * (n + 1))⟩ := by
    rw [hb, hb, hp', hq']
    apply Complex.ext <;> simp <;> field_simp <;> ring
  have hw (w : ℂ) : (Complex.exp (Real.pi * t * Complex.I) * w).re =
      Real.cos (Real.pi * t) * w.re - Real.sin (Real.pi * t) * w.im ∧
      (Complex.exp (Real.pi * t * Complex.I) * w).im =
        Real.cos (Real.pi * t) * w.im + Real.sin (Real.pi * t) * w.re := by
    rw [← Complex.ofReal_mul, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  rw [exchangePoints, basePoints_rev, hz]
  by_cases h1 : (k.rev : ℕ) = i.rev
  · obtain rfl : k = q := Fin.ext (by omega)
    rw [if_pos h1, if_pos (Or.inr rfl), Complex.add_re, Complex.add_im, (hw _).1, (hw _).2, hpq, hi,
      hb, hq']
    simp only [turn, EllipticBraid.step, Complex.sub_re, Complex.sub_im]
    refine Prod.ext ?_ ?_ <;> field_simp <;> ring
  · by_cases h2 : (k.rev : ℕ) = i.rev + 1
    · obtain rfl : k = p := Fin.ext (by omega)
      rw [if_neg h1, if_pos h2, if_pos (Or.inl rfl), Complex.add_re, Complex.add_im, (hw _).1,
        (hw _).2, hpq, hi, hb, hp']
      simp only [turn, EllipticBraid.step, Complex.sub_re, Complex.sub_im]
      refine Prod.ext ?_ ?_ <;> field_simp <;> ring
    · rw [if_neg h1, if_neg h2, if_neg (by rintro (rfl | rfl) <;> omega), hb]

/-- On no strands both groups are trivial. -/
theorem nonempty_mulEquiv_zero
    (S : UnorderedConfigurationSpace (Fin 0) (UnitAddCircle × UnitAddCircle)) :
    Nonempty (TorusBraidGroup 0 ≃* FundamentalGroup
      (UnorderedConfigurationSpace (Fin 0) (UnitAddCircle × UnitAddCircle)) S) := by
  have : Nonempty (UnorderedConfigurationSpace (Fin 0) (UnitAddCircle × UnitAddCircle)) := ⟨S⟩
  have : Subsingleton (UnorderedConfigurationSpace (Fin 0) (UnitAddCircle × UnitAddCircle)) :=
    ⟨Quot.ind fun _ => Quot.ind fun _ => congrArg _ (Subtype.ext (Subsingleton.elim _ _))⟩
  have : Subsingleton (TorusBraidGroup 0) := subsingleton_of_forall_eq 1 fun a =>
    PresentedGroup.generated_by _ ⊥ (fun g => g.elim Fin.elim0 (Sum.elim Fin.elim0 Fin.elim0)) a
  let : Unique (TorusBraidGroup 0) := uniqueOfSubsingleton 1
  let : Unique (FundamentalGroup
      (UnorderedConfigurationSpace (Fin 0) (UnitAddCircle × UnitAddCircle)) S) :=
    uniqueOfSubsingleton 1
  exact ⟨MulEquiv.ofUnique⟩

end PuncturedTorusBraid

open PuncturedTorusBraid

namespace EllipticBraid.TorusBraidGroup

/-- **The elliptic braid group is the braid group of the torus.** It is the fundamental group of
the space of unordered configurations of `n` points of the torus, at every configuration. -/
theorem nonempty_mulEquiv_fundamentalGroup (n : ℕ)
    (S : UnorderedConfigurationSpace (Fin n) (UnitAddCircle × UnitAddCircle)) :
    Nonempty (TorusBraidGroup n ≃* FundamentalGroup
      (UnorderedConfigurationSpace (Fin n) (UnitAddCircle × UnitAddCircle)) S) := by
  obtain _ | m := n
  · exact nonempty_mulEquiv_zero S
  obtain ⟨S, rfl⟩ := (closedHomeomorph (m + 1)).surjective S
  obtain ⟨p⟩ := standardPath S
  exact ⟨(exists_torusBraidGroup_mulEquiv m).choose.trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).trans
      (FundamentalGroup.mulEquivOfHomotopyEquiv (closedHomeomorph (m + 1)).toHomotopyEquiv S))⟩

/-- **The generators of the elliptic braid group as loops.** Let the points `b k` lie on a diagonal
of the unit square, whose sides are glued to a torus. There is an isomorphism from the elliptic
braid group to the fundamental group of the configurations of `n` points of the torus such that
`X j` and `Y j` take the point `b j` once around the torus, horizontally and vertically, and `T i`
turns the points `b i` and `b (i + 1)` about their midpoint by a half turn. -/
theorem exists_mulEquiv_loops (n : ℕ) (b : Fin n → ℂ)
    (hb : ∀ k, b k = ⟨(k + 1) / (n + 1), 1 - (k + 1) / (n + 1)⟩) :
    ∃ (S : UnorderedConfigurationSpace (Fin n) (UnitAddCircle × UnitAddCircle))
      (e : TorusBraidGroup n ≃* FundamentalGroup
        (UnorderedConfigurationSpace (Fin n) (UnitAddCircle × UnitAddCircle)) S),
      ∀ (g : TorusBraidGroup n) (f : I → Fin n → ℂ),
        ((∃ j, g = X j ∧ ∀ t k, f t k = b k + if k = j then (t : ℂ) else 0) ∨
          (∃ j, g = Y j ∧ ∀ t k, f t k = b k + if k = j then t * Complex.I else 0) ∨
          ∃ (i : Fin (n - 1)) (p q : Fin n), (p : ℕ) = i ∧ (q : ℕ) = i + 1 ∧ g = T i ∧
            ∀ t k, f t k = if k = p ∨ k = q then
              (b p + b q) / 2 + Complex.exp (Real.pi * t * Complex.I) * (b k - (b p + b q) / 2)
                else b k) →
        ∃ γ : Path S S, e g = .fromPath (.mk γ) ∧
          ∀ t, ∃ h, γ t = .mk ⟨fun k => ((f t k).re, (f t k).im), h⟩ := by
  obtain _ | m := n
  · refine ⟨.mk ⟨Fin.elim0, fun i => i.elim0⟩, (nonempty_mulEquiv_zero _).some, ?_⟩
    rintro _ _ (⟨j, -⟩ | ⟨j, -⟩ | ⟨j, -⟩) <;> exact j.elim0
  obtain ⟨e, hT, hXY⟩ := exists_torusBraidGroup_mulEquiv m
  refine ⟨_, e.trans
    (FundamentalGroup.mulEquivOfHomotopyEquiv (closedHomeomorph (m + 1)).toHomotopyEquiv
      (EllipticBraid.basepoint False (m + 1))), ?_⟩
  rintro g f (⟨j, rfl, hf⟩ | ⟨j, rfl, hf⟩ | ⟨i, p, q, hp, hq, rfl, hf⟩)
  · rw [MulEquiv.trans_apply, (hXY j).1]
    refine exists_path_rev _ _ _ _ _ _ f fun t k => ?_
    rw [translatePoints, basePoints_rev, hf, hb]
    simp only [Fin.rev_inj]
    split_ifs <;> simp
  · rw [MulEquiv.trans_apply, (hXY j).2]
    refine exists_path_rev _ _ _ _ _ _ f fun t k => ?_
    rw [translatePoints, basePoints_rev, hf, hb]
    simp only [Fin.rev_inj]
    split_ifs <;> simp
  · rw [MulEquiv.trans_apply, hT]
    exact exists_path_rev _ _ _ _ _ _ f fun t k =>
      exchangePoints_rev hb i hp hq t k (hf t k)

end EllipticBraid.TorusBraidGroup
