import Canon.AlgebraicTopology.Spectrum.Symmetric.Shift
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.SphereUnit

/-!
# Semistable symmetric spectra and injections

A symmetric spectrum of spaces is semistable if and only if the injections of the natural numbers
fix all its naive homotopy classes.

## Main results

* `ComplementaryLemmas.isSemistable_iff_injectionRep`
-/

open CategoryTheory OnePoint SymmetricSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas

namespace LoopRep

variable {X : SymmetricSpectrum.{u}} {k : ℤ}

/-- A based map to a level of the shift `sh X`, as one to the next level of `X`. -/
def unshift (q : LoopRep (X.shift 1) (k + 1)) : LoopRep X k where
  level := 1 + q.level
  dim := q.dim
  dim_eq := by have := q.dim_eq; push_cast; omega
  loop := q.loop

/-- Suspension of a based map to the shift. -/
theorem stab_unshift (q : LoopRep (X.shift 1) (k + 1)) (m : ℕ) :
    q.unshift.stab m = (q.stab m).unshift := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun p => p.stab 1) ih

/-- A based map to the shift is determined by the one to the next level. -/
theorem unshift_injective : Function.Injective (unshift (X := X) (k := k)) := by
  rintro ⟨n, d, hd, p⟩ ⟨n', d', hd', p'⟩ h
  obtain rfl : n = n' := Nat.add_left_cancel (congrArg level h)
  obtain rfl : d = d' := congrArg dim h
  obtain rfl : p = p' := eq_of_heq (LoopRep.mk.inj h).2.2
  rfl

/-- Every based map to a level above the first comes from one to the shift. -/
theorem exists_unshift_eq (p : LoopRep X k) (n : ℕ) (h : p.level = 1 + n) :
    ∃ q : LoopRep (X.shift 1) (k + 1), q.unshift = p := by
  obtain ⟨a, d, hd, l⟩ := p
  obtain rfl : a = 1 + n := h
  exact ⟨⟨n, d, by push_cast at hd; omega, l⟩, rfl⟩

/-- **The naive homotopy groups of the shift** are those of the spectrum in the next degree. -/
theorem cls_unshift_eq_iff (p q : LoopRep (X.shift 1) (k + 1)) :
    p.unshift.cls = q.unshift.cls ↔ p.cls = q.cls := by
  refine ⟨fun h => ?_, eq_of_cls_eq (fun q => q.unshift.cls) (fun q => cls_stab q.unshift 1) ?_⟩
  · obtain ⟨m, m', h⟩ := exists_homotopic_of_cls_eq h
    rw [stab_unshift, stab_unshift] at h
    obtain ⟨r, hr, e⟩ := h
    have e' : (p.stab m).withLoop r = q.stab m' := unshift_injective e
    rw [← cls_stab p m, ← cls_stab q m', ← e']
    exact cls_eq_of_homotopic ⟨r, hr, rfl⟩
  · rintro p _ ⟨r, hr, rfl⟩
    exact cls_eq_of_homotopic ⟨r, hr, rfl⟩

/-- Based maps to equal levels. -/
theorem mk_eq_of_levelCast {a b d : ℕ} (h : a = b) (ha : (d : ℤ) = k + a) (hb : (d : ℤ) = k + b)
    (p : GenLoop (Fin d) (X.X a) (X.base a)) (q : GenLoop (Fin d) (X.X b) (X.base b))
    (e : ∀ t, q t = X.levelCast h (p t)) : (⟨b, d, hb, q⟩ : LoopRep X k) = ⟨a, d, ha, p⟩ := by
  subst h
  obtain rfl : q = p := GenLoop.ext _ _ e
  rfl

end LoopRep

variable {X : SymmetricSpectrum.{u}} {k : ℤ}

/-- The successor function, as an element of the injection monoid. -/
def successor : InjectionMonoid := ⟨Nat.succ, Nat.succ_injective⟩

/-- The class of a based map at an equal level. -/
theorem exists_cast_mk {a b d : ℕ} (h : a = b) (p : GenLoop (Fin d) (X.X a) (X.base a))
    (e : HomotopyGroup (Fin d) (X.X a) (X.base a) = HomotopyGroup (Fin d) (X.X b) (X.base b)) :
    ∃ q : GenLoop (Fin d) (X.X b) (X.base b), cast e ⟦p⟧ = ⟦q⟧ ∧
      ∀ t, q t = X.levelCast h (p t) := by
  subst h
  exact ⟨p, rfl, fun _ => rfl⟩

/-- **The map `λ_X : S¹ ∧ X → sh X` on classes** is the action of the successor function, up to
sign. -/
theorem exists_suspensionToShiftClass (p : LoopRep X k) :
    ∃ q : GenLoop (Fin (p.dim + 1)) ((X.shift 1).X p.level) ((X.shift 1).base p.level),
      X.suspensionToShiftClass p.dim p.level ⟦p.loop⟧ = ⟦q⟧ ∧
      ∀ h, injectionRep X k successor p.cls =
        ((Equiv.Perm.sign (Equiv.Perm.blockShuffle p.level 1) : ℤˣ) : ℤ) •
          (LoopRep.unshift ⟨p.level, p.dim + 1, h, q⟩).cls := by
  have hc {a b : ℕ} (h : a = b) (h' : b = a) (y : X.X a) :
      X.levelCast h' (X.levelCast h y) = y := by
    subst h
    rfl
  obtain ⟨q, hq, e⟩ := exists_cast_mk (X := X) (Nat.add_comm p.level 1)
    ((p.stab 1).perm (Equiv.Perm.blockShuffle p.level 1)).loop
    (congrArg (fun j => HomotopyGroup (Fin (p.dim + 1)) (X.X j) (X.base j)) (Nat.add_comm _ 1))
  refine ⟨q, Eq.trans ?_ hq, fun h => ?_⟩
  · refine congrArg (cast _) (congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => ?_))
    exact hc _ _ _
  · rw [injectionRep_cls successor p 1 (Equiv.Perm.blockShuffle p.level 1) fun j => ?_]
    · exact congrArg (fun q : LoopRep X k => _ • q.cls)
        (LoopRep.mk_eq_of_levelCast (Nat.add_comm p.level 1) _ _ _ q e).symm
    · simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finAddFlip_apply_castAdd,
        finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      exact Nat.add_comm 1 _

/-- **A criterion for semistability**: injections fix all naive homotopy classes. -/
theorem isSemistable_of_injectionRep (h : ∀ k f (x : X.naiveHomotopyGroup k),
    injectionRep X k f x = x) : X.IsSemistable := by
  -- the class of `λ_X` on a based map in the stable range
  have key {k : ℤ} (p : LoopRep X k) (hp : (-k).toNat + 2 ≤ p.level) :
      ∃ q : LoopRep (X.shift 1) (k + 1), (∀ hd he, (X.shift 1).naiveClass (k + 1)
        (d := p.dim + 1) (e := p.level) hd he (X.suspensionToShiftClass p.dim p.level ⟦p.loop⟧) =
          q.cls) ∧ p.cls = ((Equiv.Perm.sign (Equiv.Perm.blockShuffle p.level 1) : ℤˣ) : ℤ) •
            q.unshift.cls := by
    obtain ⟨q, hq, e⟩ := exists_suspensionToShiftClass p
    refine ⟨⟨p.level, p.dim + 1, by have := p.dim_eq; push_cast; omega, q⟩, fun hd he => ?_,
      (h k successor p.cls).symm.trans (e _)⟩
    rw [hq]
    exact (LoopRep.cls_eq ⟨p.level, p.dim + 1, hd, q⟩ he).symm
  refine fun k => ⟨fun d e hd he x hx => ?_, fun y => ?_⟩
  · obtain ⟨l, rfl⟩ := Quotient.exists_rep x
    let p : LoopRep X k := ⟨e, d, hd, l⟩
    obtain ⟨q, hq, hp⟩ := key p he
    -- a constant map
    let c : LoopRep (X.shift 1) (k + 1) := ⟨e, d + 1, by push_cast; omega, GenLoop.const⟩
    have hc : q.unshift.cls = 0 := ((LoopRep.cls_unshift_eq_iff q c).2 (((hq _ _).symm.trans
      hx).trans (c.cls_eq_zero (Nat.succ_pos d) fun _ => rfl).symm)).trans
        (c.unshift.cls_eq_zero (Nat.succ_pos d) fun _ => rfl)
    rw [hc, smul_zero] at hp
    exact (p.cls_eq he).symm.trans hp
  · obtain ⟨q₀, -, -, rfl⟩ := LoopRep.exists_cls_eq y
    obtain ⟨p₀, -, h₀, hx₀⟩ := LoopRep.exists_cls_eq q₀.unshift.cls
    obtain ⟨p₁, -, -, hx₁⟩ := LoopRep.exists_cls_eq (-q₀.unshift.cls)
    obtain ⟨r, hr⟩ := LoopRep.exists_withLoop_eq (p₀.stab p₁.level) (p₁.stab p₀.level)
      (add_comm _ _)
    have hl : (-k).toNat + 2 ≤ (p₀.stab p₁.level).level := h₀.trans (Nat.le_add_right _ _)
    rcases Int.units_eq_one_or
      (Equiv.Perm.sign (Equiv.Perm.blockShuffle (p₀.stab p₁.level).level 1)) with s | s
    · obtain ⟨q, hq, hp⟩ := key (p₀.stab p₁.level) hl
      rw [s, Units.val_one, one_smul, LoopRep.cls_stab, hx₀, LoopRep.cls_unshift_eq_iff] at hp
      exact ⟨_, _, (p₀.stab p₁.level).dim_eq, hl, _, hp.trans (hq _ _).symm⟩
    · obtain ⟨q, hq, hp⟩ := key ((p₀.stab p₁.level).withLoop r) hl
      have hr' := (congrArg LoopRep.cls hr).trans ((LoopRep.cls_stab _ _).trans hx₁)
      have hp' : -q₀.unshift.cls = -q.unshift.cls := hr'.symm.trans (hp.trans
        ((congrArg (fun e : ℤˣ => (e : ℤ) • q.unshift.cls) s).trans (neg_one_smul ℤ _)))
      exact ⟨_, _, (p₀.stab p₁.level).dim_eq, hl, _,
        ((LoopRep.cls_unshift_eq_iff _ _).1 (neg_injective hp')).trans (hq _ _).symm⟩

/-- The successor function acts surjectively on the naive homotopy groups of a semistable
spectrum. -/
theorem surjective_successor (h : X.IsSemistable) (k : ℤ) :
    Function.Surjective (injectionRep X k successor) := fun z => by
  obtain ⟨p, -, -, rfl⟩ := LoopRep.exists_cls_eq z
  obtain ⟨q₀, h₀⟩ := (p.stab 1).exists_unshift_eq p.level (Nat.add_comm _ _)
  obtain ⟨d, e, hd, he, x, hx⟩ := (h k).2 q₀.cls
  obtain ⟨l, rfl⟩ := Quotient.exists_rep x
  obtain ⟨q, hq, hs⟩ := exists_suspensionToShiftClass (⟨e, d, hd, l⟩ : LoopRep X k)
  have hd' : ((d + 1 : ℕ) : ℤ) = k + 1 + e := by push_cast; omega
  have hc : q₀.cls = (⟨e, d + 1, hd', q⟩ : LoopRep (X.shift 1) (k + 1)).cls :=
    (hx.trans (congrArg _ hq)).trans (LoopRep.cls_eq ⟨e, d + 1, hd', q⟩ (by dsimp; omega)).symm
  rw [← LoopRep.cls_unshift_eq_iff, h₀, LoopRep.cls_stab] at hc
  refine ⟨((Equiv.Perm.sign (Equiv.Perm.blockShuffle e 1) : ℤˣ) : ℤ) •
    (⟨e, d, hd, l⟩ : LoopRep X k).cls, ?_⟩
  rw [_root_.map_smul, hs hd', ← hc, smul_smul, ← Units.val_mul]
  exact (congrArg (fun s : ℤˣ => (s : ℤ) • p.cls) (Int.units_mul_self _)).trans (one_smul ℤ _)

/-- **Injections fix the naive homotopy classes** of a semistable spectrum. -/
theorem injectionRep_of_isSemistable (h : X.IsSemistable) (k : ℤ) (f : InjectionMonoid)
    (x : X.naiveHomotopyGroup k) : injectionRep X k f x = x := by
  obtain ⟨p, -, -, rfl⟩ := LoopRep.exists_cls_eq x
  -- the class of `p` comes from another one under a power of the successor function
  have hpow (n : ℕ) : Function.Surjective (injectionRep X k (successor ^ n)) := by
    rw [map_pow, Module.End.coe_pow]
    exact (surjective_successor h k).iterate n
  obtain ⟨y, hy⟩ := hpow p.level p.cls
  obtain ⟨q, -, -, rfl⟩ := LoopRep.exists_cls_eq y
  have hsucc (n i : ℕ) : (successor ^ n).1 i = n + i := by
    induction n generalizing i with
    | zero => exact (Nat.zero_add i).symm
    | succ n ih =>
      rw [pow_succ]
      exact (ih (i + 1)).trans (by omega)
  -- an injection with large values takes this other class to the class of `p`
  have key (e : InjectionMonoid) (he : ∀ i < q.level, p.level ≤ e.1 i) :
      injectionRep X k e q.cls = p.cls := by
    obtain ⟨g, hg⟩ := exists_injectionMonoid (n := p.level + q.level)
      (fun j => if (j : ℕ) < p.level then (j : ℕ) else e.1 (j - p.level)) fun i j hij => by
        have hi := he (i - p.level)
        have hj := he (j - p.level)
        dsimp only at hij
        split_ifs at hij with h₁ h₂ h₂
        · exact Fin.ext hij
        · omega
        · omega
        · have := e.2 hij
          omega
    have h₁ : injectionRep X k g p.cls = p.cls :=
      (injectionRep_congr p (f' := 1) fun j =>
        (hg ⟨j, j.2.trans_le (Nat.le_add_right _ _)⟩).trans (if_pos j.2)).trans
          (LinearMap.congr_fun (map_one (injectionRep X k)) _)
    have h₂ : injectionRep X k e q.cls = injectionRep X k (g * successor ^ p.level) q.cls :=
      injectionRep_congr q fun j => by
        refine Eq.trans ?_ (congrArg g.1 (hsucc p.level j)).symm
        refine Eq.trans ?_ (hg ⟨p.level + j, Nat.add_lt_add_left j.2 _⟩).symm
        rw [if_neg (by dsimp; omega), Nat.add_sub_cancel_left]
    rw [h₂, map_mul, Module.End.mul_apply, hy, h₁]
  obtain ⟨B, hB⟩ := ((Set.finite_lt_nat p.level).preimage f.2.injOn).bddAbove
  have h₁ := key (successor ^ (p.level + B + 1)) fun i _ => by rw [hsucc]; omega
  have h₂ := key (f * successor ^ (p.level + B + 1)) fun i _ => by
    change p.level ≤ f.1 ((successor ^ (p.level + B + 1)).1 i)
    rw [hsucc]
    by_contra hc
    have := hB (show p.level + B + 1 + i ∈ f.1 ⁻¹' {j | j < p.level} from not_le.1 hc)
    omega
  rwa [map_mul, Module.End.mul_apply, h₁] at h₂

/-- **Semistable spectra** are those whose naive homotopy classes are fixed by all injections. -/
theorem isSemistable_iff_injectionRep : X.IsSemistable ↔
    ∀ k f (x : X.naiveHomotopyGroup k), injectionRep X k f x = x :=
  ⟨injectionRep_of_isSemistable, isSemistable_of_injectionRep⟩

end ComplementaryLemmas
