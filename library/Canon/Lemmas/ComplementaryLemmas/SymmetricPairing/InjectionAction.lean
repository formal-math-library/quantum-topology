import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.NaiveClass
import Mathlib.RepresentationTheory.Basic

/-!
# The injection monoid acts on the naive homotopy groups

For a symmetric spectrum of spaces `X` the monoid of injective self-maps of the natural numbers acts
on `π̂_k X`: an injection `f` takes the class of a loop `p` at level `n` to the class of `g_* p`,
times the sign of `g`, for any permutation `g` of the places of a higher level that agrees with `f`
on the first `n` places.

## Main results

* `ComplementaryLemmas.injectionRep`: the action.
* `ComplementaryLemmas.injectionRep_cls`: its value on the class of a loop.
-/

universe u

open CategoryTheory OnePoint SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas

namespace LoopRep

variable {X : SymmetricSpectrum.{u}} {k : ℤ}

/-- Two loops at the same level are related by a change of loop. -/
theorem exists_withLoop_eq (p q : LoopRep X k) (h : p.level = q.level) :
    ∃ r, p.withLoop r = q := by
  obtain ⟨n, d, hd, p⟩ := p
  obtain ⟨n', d', hd', q⟩ := q
  obtain rfl : n = n' := h
  obtain rfl : d = d' := by omega
  exact ⟨q, rfl⟩

/-- Two classes are those of loops at one level. -/
theorem exists_cls_eq_pair (x y : X.naiveHomotopyGroup k) :
    ∃ (p : LoopRep X k) (r : _), 2 ≤ p.dim ∧ p.cls = x ∧ (p.withLoop r).cls = y := by
  obtain ⟨p, hp, -, rfl⟩ := exists_cls_eq x
  obtain ⟨q, -, -, rfl⟩ := exists_cls_eq y
  obtain ⟨r, hr⟩ := exists_withLoop_eq (p.stab q.level) (q.stab p.level) (add_comm _ _)
  exact ⟨p.stab q.level, r, hp.trans (Nat.le_add_right _ _), cls_stab _ _,
    (congrArg cls hr).trans (cls_stab _ _)⟩

/-- Suspension after a permutation of the level. -/
theorem perm_stab (p : LoopRep X k) (g : Equiv.Perm (Fin p.level)) (m : ℕ) :
    (p.perm g).stab m = (p.stab m).perm (Equiv.Perm.blockSum p.level m (g, 1)) := by
  refine congrArg (fun q => (p.stab m).withLoop q) (GenLoop.ext _ _ fun t => ?_)
  refine Eq.trans ?_ (SymmetricProducts.act_stabLoops X p.loop g 1 t).symm
  rw [Prod.mk_one_one, map_one]
  rfl

/-- Permutations of the level compose. -/
theorem perm_perm (p : LoopRep X k) (g h : Equiv.Perm (Fin p.level)) :
    (p.perm h).perm g = p.perm (g * h) := by
  refine congrArg (fun q => p.withLoop q) (GenLoop.ext _ _ fun t => ?_)
  change X.act _ g (X.act _ h (p.loop t)) = X.act _ (g * h) (p.loop t)
  rw [map_mul]
  rfl

/-- The identity permutation changes nothing. -/
theorem perm_one (p : LoopRep X k) : p.perm 1 = p := by
  refine congrArg (fun q => p.withLoop q) (GenLoop.ext _ p.loop fun t => ?_)
  change X.act _ 1 (p.loop t) = _
  rw [map_one]
  rfl

/-- A permutation that fixes the first `n` places multiplies the class of a suspension from level
`n` by its sign, also after another permutation. -/
theorem cls_perm_perm (p : LoopRep X k) (m : ℕ) (g h : Equiv.Perm (Fin (p.level + m)))
    (hh : ∀ j : Fin p.level, h (Fin.castAdd m j) = Fin.castAdd m j) :
    ((p.stab m).perm (g * h)).cls =
      ((Equiv.Perm.sign h : ℤˣ) : ℤ) • ((p.stab m).perm g).cls := by
  obtain ⟨r, rfl⟩ := SymmetricProducts.exists_eq_blockSum 1 h hh
  have hs : Equiv.Perm.sign (Equiv.Perm.blockSum p.level m (1, r)) =
      Equiv.Perm.sign (Equiv.Perm.blockSum p.dim m (1, r)).symm := by
    rw [Equiv.Perm.sign_symm, SymmetricProducts.sign_blockSum, SymmetricProducts.sign_blockSum,
      Equiv.Perm.sign_one, Equiv.Perm.sign_one]
  rw [hs]
  refine cls_comp_perm ((p.stab m).perm g) (Equiv.Perm.blockSum p.dim m (1, r)).symm _ fun t => ?_
  have e₁ : SymmetricProducts.actLoop X 1 p.loop = p.loop := GenLoop.ext _ _ fun t => by
    change X.act _ 1 (p.loop t) = _
    rw [map_one]
    rfl
  have e₂ := SymmetricProducts.act_stabLoops X p.loop 1 r t
  rw [e₁] at e₂
  exact (congrArg (fun e : X.X (p.level + m) ≃ₜ X.X (p.level + m) => e (stabLoops p.loop m t))
    (map_mul (X.act (p.level + m)) g _)).trans (congrArg (X.act _ g) e₂)

/-- The permutation `g` of the places of a level agrees with the injection `f` on the first `n`
places. -/
def Agrees (f : InjectionMonoid) (n : ℕ) {l : ℕ} (g : Equiv.Perm (Fin l)) : Prop :=
  ∀ j : Fin l, (j : ℕ) < n → (g j : ℕ) = f.1 j

/-- Every injection agrees with a permutation of the places of a high level. -/
theorem exists_agrees (f : InjectionMonoid) (n : ℕ) :
    ∃ (m : ℕ) (g : Equiv.Perm (Fin (n + m))), Agrees f n g := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ j < n, f.1 j < n + m :=
    ⟨∑ j ∈ Finset.range n, (f.1 j + 1), fun j hj => by
      have h : f.1 j + 1 ≤ ∑ j ∈ Finset.range n, (f.1 j + 1) := Finset.single_le_sum
        (f := fun j => f.1 j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
      omega⟩
  let e : {j : Fin (n + m) // (j : ℕ) < n} ↪ Fin (n + m) :=
    ⟨fun j => ⟨f.1 j.1, hm _ j.2⟩, fun i j h => Subtype.ext (Fin.ext (f.2 (Fin.mk.inj_iff.1 h)))⟩
  exact ⟨m, (Equiv.ofInjective e e.injective).extendSubtype, fun j hj => congrArg Fin.val
    (Equiv.extendSubtype_apply_of_mem (Equiv.ofInjective e e.injective) j hj)⟩

/-- Further places change nothing in the agreement with an injection. -/
theorem Agrees.blockSum {f : InjectionMonoid} {n l : ℕ} {g : Equiv.Perm (Fin l)}
    (hg : Agrees f n g) (hn : n ≤ l) (a : ℕ) :
    Agrees f n (Equiv.Perm.blockSum l a (g, 1)) := fun j hj => by
  rw [FoundationalLemmas.SymmetricRing.blockSum_val, dif_pos (hj.trans_le hn)]
  exact hg _ hj

/-- Suspension and a permutation of the level, with its sign. -/
theorem smul_cls_perm_stab (P : LoopRep X k) (g : Equiv.Perm (Fin P.level)) (a : ℕ) :
    ((Equiv.Perm.sign (Equiv.Perm.blockSum P.level a (g, 1)) : ℤˣ) : ℤ) •
        ((P.stab a).perm (Equiv.Perm.blockSum P.level a (g, 1))).cls =
      ((Equiv.Perm.sign g : ℤˣ) : ℤ) • (P.perm g).cls := by
  rw [← perm_stab, cls_stab, SymmetricProducts.sign_blockSum, Equiv.Perm.sign_one, mul_one]

/-- Two permutations of one level that agree with an injection give the same class. -/
theorem smul_cls_perm_eq_of_eq {f : InjectionMonoid} (p : LoopRep X k) {P P' : LoopRep X k} {m : ℕ}
    (hP : p.stab m = P) (hP' : P = P') (g : Equiv.Perm (Fin P.level))
    (g' : Equiv.Perm (Fin P'.level)) (hg : Agrees f p.level g) (hg' : Agrees f p.level g') :
    ((Equiv.Perm.sign g : ℤˣ) : ℤ) • (P.perm g).cls =
      ((Equiv.Perm.sign g' : ℤˣ) : ℤ) • (P'.perm g').cls := by
  subst hP' hP
  change Equiv.Perm (Fin (p.level + m)) at g g'
  have h := cls_perm_perm p m g (g⁻¹ * g') fun j => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    exact Fin.ext ((hg' _ j.isLt).trans (hg _ j.isLt).symm)
  rw [mul_inv_cancel_left] at h
  have hs : Equiv.Perm.sign g' * Equiv.Perm.sign (g⁻¹ * g') = Equiv.Perm.sign g := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_left_comm, Int.units_mul_self, mul_one]
  refine Eq.trans ?_ (congrArg (((Equiv.Perm.sign g' : ℤˣ) : ℤ) • ·) h).symm
  exact (congrArg (fun s : ℤˣ => (s : ℤ) • ((p.stab m).perm g).cls) hs.symm).trans
    (mul_smul ((Equiv.Perm.sign g' : ℤˣ) : ℤ) _ _)

/-- The class that an injection gives does not depend on the permutation that agrees with it. -/
theorem smul_cls_perm_eq {f : InjectionMonoid} (p : LoopRep X k) {P P' : LoopRep X k} {m m' : ℕ}
    (hP : p.stab m = P) (hP' : p.stab m' = P') (g : Equiv.Perm (Fin P.level))
    (g' : Equiv.Perm (Fin P'.level)) (hg : Agrees f p.level g) (hg' : Agrees f p.level g') :
    ((Equiv.Perm.sign g : ℤˣ) : ℤ) • (P.perm g).cls =
      ((Equiv.Perm.sign g' : ℤˣ) : ℤ) • (P'.perm g').cls := by
  rw [← smul_cls_perm_stab P g m', ← smul_cls_perm_stab P' g' m]
  refine smul_cls_perm_eq_of_eq p (P := P.stab m') (P' := P'.stab m) (m := m + m') ?_ ?_ _ _
    (hg.blockSum (hP ▸ Nat.le_add_right _ _) m') (hg'.blockSum (hP' ▸ Nat.le_add_right _ _) m)
  · rw [← hP, stab_stab]
  · rw [← hP, ← hP', stab_stab, stab_stab, add_comm]

/-- The class that an injection gives on a representative. -/
def injectionValue (f : InjectionMonoid) (p : LoopRep X k) : X.naiveHomotopyGroup k :=
  ((Equiv.Perm.sign (exists_agrees f p.level).choose_spec.choose : ℤˣ) : ℤ) •
    ((p.stab (exists_agrees f p.level).choose).perm
      (exists_agrees f p.level).choose_spec.choose).cls

/-- The class that an injection gives, by any permutation that agrees with it. -/
theorem injectionValue_eq {f : InjectionMonoid} (p : LoopRep X k) {P : LoopRep X k} {m : ℕ}
    (hP : p.stab m = P) (g : Equiv.Perm (Fin P.level)) (hg : Agrees f p.level g) :
    injectionValue f p = ((Equiv.Perm.sign g : ℤˣ) : ℤ) • (P.perm g).cls :=
  smul_cls_perm_eq p rfl hP _ _ (exists_agrees f p.level).choose_spec.choose_spec hg

/-- Permutations of the level respect homotopy. -/
theorem perm_homotopic {p q : LoopRep X k} (h : p.Homotopic q) (g : Equiv.Perm (Fin p.level)) :
    ∃ g' : Equiv.Perm (Fin q.level), g ≍ g' ∧ (p.perm g).Homotopic (q.perm g') := by
  obtain ⟨r, ⟨H⟩, rfl⟩ := h
  exact ⟨g, HEq.rfl, _, ⟨H.compContinuousMap _⟩, rfl⟩

/-- Suspension respects homotopy. -/
theorem stab_homotopic {p q : LoopRep X k} (h : p.Homotopic q) (m : ℕ) :
    (p.stab m).Homotopic (q.stab m) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨stabLoops r m, stabLoops_homotopic hr m, rfl⟩

/-- The class that an injection gives depends on the class of the representative alone. -/
theorem injectionValue_congr (f : InjectionMonoid) {p q : LoopRep X k} (h : p.cls = q.cls) :
    injectionValue f p = injectionValue f q := by
  refine eq_of_cls_eq (injectionValue f) (fun p => ?_) (fun p q h => ?_) h
  · obtain ⟨m, g, hg⟩ := exists_agrees f (p.stab 1).level
    rw [injectionValue_eq (p.stab 1) rfl g hg]
    exact (injectionValue_eq p (m := 1 + m) (stab_stab p 1 m).symm g fun j hj =>
      hg j (hj.trans (Nat.lt_succ_self _))).symm
  · obtain ⟨m, g, hg⟩ := exists_agrees f p.level
    obtain ⟨r, hr, rfl⟩ := h
    rw [injectionValue_eq p rfl g hg, injectionValue_eq (p.withLoop r) (m := m) rfl g hg]
    obtain ⟨g', hg', h'⟩ := perm_homotopic (stab_homotopic ⟨r, hr, rfl⟩ m) g
    obtain rfl := eq_of_heq hg'
    exact congrArg (_ • ·) (cls_eq_of_homotopic h')

/-- The map that an injection induces. -/
def injectionFun (f : InjectionMonoid) (x : X.naiveHomotopyGroup k) : X.naiveHomotopyGroup k :=
  injectionValue f (exists_cls_eq x).choose

/-- The induced map on the class of a loop, by any permutation that agrees with the injection. -/
theorem injectionFun_eq {f : InjectionMonoid} (p : LoopRep X k) {P : LoopRep X k} {m : ℕ}
    (hP : p.stab m = P) (g : Equiv.Perm (Fin P.level)) (hg : Agrees f p.level g) :
    injectionFun f p.cls = ((Equiv.Perm.sign g : ℤˣ) : ℤ) • (P.perm g).cls :=
  (injectionValue_congr f (exists_cls_eq p.cls).choose_spec.2.2).trans (injectionValue_eq p hP g hg)

/-- The induced map on the class of a loop, by a permutation of a given level. -/
theorem injectionFun_cls {f : InjectionMonoid} (p : LoopRep X k) {m : ℕ}
    (g : Equiv.Perm (Fin (p.level + m))) (hg : Agrees f p.level g) :
    injectionFun f p.cls = ((Equiv.Perm.sign g : ℤˣ) : ℤ) • ((p.stab m).perm g).cls :=
  injectionFun_eq p rfl g hg

/-- A permutation of the level acts on both parts of a concatenation. -/
theorem perm_transAt (p : LoopRep X k) (q : GenLoop (Fin p.dim) (X.X p.level) (X.base p.level))
    (i : Fin p.dim) (g : Equiv.Perm (Fin p.level)) :
    (p.withLoop (GenLoop.transAt i p.loop q)).perm g =
      (p.perm g).withLoop (GenLoop.transAt i (p.perm g).loop ((p.withLoop q).perm g).loop) := by
  refine congrArg (fun q => p.withLoop q) (GenLoop.ext _ _ fun t => ?_)
  change X.act _ g (GenLoop.transAt i p.loop q t) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h
  · exact (if_pos h).symm
  · exact (if_neg h).symm

/-- The induced map is additive. -/
theorem injectionFun_add (f : InjectionMonoid) (x y : X.naiveHomotopyGroup k) :
    injectionFun f (x + y) = injectionFun f x + injectionFun f y := by
  obtain ⟨p, r, hp, rfl, rfl⟩ := exists_cls_eq_pair x y
  obtain ⟨m, g, hg⟩ := exists_agrees f p.level
  let i : Fin p.dim := ⟨0, by omega⟩
  rw [← cls_transAt p r i, injectionFun_cls p g hg, injectionFun_cls (p.withLoop r) g hg,
    injectionFun_cls (p.withLoop (GenLoop.transAt i p.loop r)) g hg, ← smul_add]
  refine congrArg (_ • ·) ((congrArg (fun q => (LoopRep.perm ((p.stab m).withLoop q) g).cls)
    (stabLoops_transAt p.loop r i m)).trans ?_)
  exact (congrArg cls (perm_transAt (p.stab m) (stabLoops r m) (Fin.castAdd m i) g)).trans
    (cls_transAt _ _ _)

/-- The induced map respects multiples. -/
theorem injectionFun_zsmul (f : InjectionMonoid) (a : ℤ) (x : X.naiveHomotopyGroup k) :
    injectionFun f (a • x) = a • injectionFun f x :=
  map_zsmul (AddMonoidHom.mk' _ (injectionFun_add f)) a x

/-- The identity induces the identity. -/
theorem injectionFun_one (x : X.naiveHomotopyGroup k) : injectionFun 1 x = x := by
  obtain ⟨p, -, -, rfl⟩ := exists_cls_eq x
  rw [injectionFun_eq p (P := p) (m := 0) rfl 1 fun _ _ => rfl, Equiv.Perm.sign_one, Units.val_one,
    one_smul, perm_one]

/-- A composite induces the composite. -/
theorem injectionFun_mul (f g : InjectionMonoid) (x : X.naiveHomotopyGroup k) :
    injectionFun (f * g) x = injectionFun f (injectionFun g x) := by
  obtain ⟨p, -, -, rfl⟩ := exists_cls_eq x
  obtain ⟨m, P, c, hP, hc⟩ : ∃ (m : ℕ) (P : LoopRep X k) (c : Equiv.Perm (Fin P.level)),
      p.stab m = P ∧ Agrees g p.level c :=
    let ⟨m, c, hc⟩ := exists_agrees g p.level
    ⟨m, p.stab m, c, rfl, hc⟩
  have hm : p.level ≤ P.level := hP ▸ Nat.le_add_right _ _
  obtain ⟨l, d, hd⟩ := exists_agrees f P.level
  have h : Agrees (f * g) p.level (d * Equiv.Perm.blockSum P.level l (c, 1)) := fun j hj => by
    refine (hd _ ?_).trans (congrArg f.1 (hc.blockSum hm l j hj))
    rw [FoundationalLemmas.SymmetricRing.blockSum_val, dif_pos (hj.trans_le hm)]
    exact (c _).isLt
  rw [injectionFun_eq p hP c hc, injectionFun_zsmul,
    injectionFun_eq (P.perm c) (P := (P.stab l).perm _) (perm_stab P c l) d hd]
  refine (injectionFun_eq p (P := P.stab l) (m := m + l) (by rw [← hP, stab_stab]) _ h).trans ?_
  have e := congrArg cls (perm_perm (P.stab l) d (Equiv.Perm.blockSum P.level l (c, 1)))
  have hs : Equiv.Perm.sign (d * Equiv.Perm.blockSum P.level l (c, 1)) =
      Equiv.Perm.sign c * Equiv.Perm.sign d := by
    rw [Equiv.Perm.sign_mul, SymmetricProducts.sign_blockSum, Equiv.Perm.sign_one, mul_one,
      mul_comm]
  exact (congrArg (_ • ·) e.symm).trans ((congrArg (fun s : ℤˣ => (s : ℤ) • _) hs).trans
    (mul_smul ((Equiv.Perm.sign c : ℤˣ) : ℤ) _ _))

end LoopRep

/-- **The action of the injection monoid** on the naive homotopy groups. -/
def injectionRep (X : SymmetricSpectrum.{u}) (k : ℤ) :
    Representation ℤ InjectionMonoid (X.naiveHomotopyGroup k) where
  toFun f := (AddMonoidHom.mk' _ (LoopRep.injectionFun_add f)).toIntLinearMap
  map_one' := LinearMap.ext LoopRep.injectionFun_one
  map_mul' f g := LinearMap.ext (LoopRep.injectionFun_mul f g)

/-- **An injection on the class of a loop** `p` at level `n`: the class of `g_* p`, times the sign
of `g`, for any permutation `g` of the places of a higher level that agrees with the injection on
the first `n` places. -/
theorem injectionRep_cls {X : SymmetricSpectrum.{u}} {k : ℤ} (f : InjectionMonoid) (p : LoopRep X k)
    (m : ℕ) (g : Equiv.Perm (Fin (p.level + m)))
    (hg : ∀ j : Fin p.level, (g (Fin.castAdd m j) : ℕ) = f.1 j) :
    injectionRep X k f p.cls = ((Equiv.Perm.sign g : ℤˣ) : ℤ) • ((p.stab m).perm g).cls :=
  LoopRep.injectionFun_cls p g fun j hj => hg ⟨j, hj⟩

end ComplementaryLemmas
