import Canon.Lemmas.ComplementaryLemmas.SymmetricProducts.Iterate
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Naive homotopy classes and their representatives

The class in `π̂_k X` of a loop `S^{k+n} → X_n` in a symmetric spectrum of spaces does not change
under suspension; every class is that of a loop, and two loops of the same class become homotopic
after suspensions.

## Main results

* `ComplementaryLemmas.LoopRep.cls_stab`: a loop and its suspensions have the same class.
* `ComplementaryLemmas.LoopRep.exists_cls_eq`: every class is that of a loop.
* `ComplementaryLemmas.LoopRep.exists_homotopic_of_cls_eq`, `ComplementaryLemmas.LoopRep.eq_of_cls_eq`: loops of
  the same class become homotopic after suspensions.
* `ComplementaryLemmas.LoopRep.cls_transAt`: the class of a concatenation is the sum of the classes.
* `ComplementaryLemmas.LoopRep.cls_comp_perm`: permuting the coordinates of the cube multiplies the class
  by the sign.
-/

universe u

open CategoryTheory Limits OnePoint SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas

namespace LoopRep

variable {X : SymmetricSpectrum.{u}} {k : ℤ}

/-- Colimit inclusions agree at equal indices on heterogeneously equal elements. -/
theorem colimit_ι_heq (F : ℕ ⥤ AddCommGrpCat.{u}) {n m : ℕ} (h : n = m) (a : F.obj n)
    (b : F.obj m) (hab : HEq a b) : colimit.ι F n a = colimit.ι F m b := by
  subst h
  rw [eq_of_heq hab]

/-- The class of an element at the standard level is the inclusion into the colimit. -/
theorem naiveClass_eq (X : SymmetricSpectrum.{u}) (k : ℤ) (j : ℕ)
    (hd : ((k.toNat + j + 2 : ℕ) : ℤ) = k + ((-k).toNat + j + 2 : ℕ))
    (he : (-k).toNat + 2 ≤ (-k).toNat + j + 2)
    (x : HomotopyGroup (Fin (k.toNat + j + 2)) (X.X ((-k).toNat + j + 2)) (X.base _)) :
    X.naiveClass k hd he x = colimit.ι (X.naiveLevels k) j (Additive.ofMul x) := by
  unfold SymmetricSpectrum.naiveClass
  exact colimit_ι_heq _ (by omega) _ _ (cast_heq _ x)

/-- The maps of the sequence `π_{k+n}(X_n)` are the suspensions. -/
theorem naiveLevels_map_succ (X : SymmetricSpectrum.{u}) (k : ℤ) (j : ℕ)
    (p : GenLoop (Fin (k.toNat + j + 2)) (X.X ((-k).toNat + j + 2)) (X.base _)) :
    (X.naiveLevels k).map (homOfLE (Nat.le_succ j)) (Additive.ofMul ⟦p⟧) =
      (Additive.ofMul ⟦stabLoop p⟧ : (X.naiveLevels k).obj (j + 1)) := by
  unfold SymmetricSpectrum.naiveLevels SymmetricSpectrum.naiveLevelsOf
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

/-- The class of a loop in the stable range. -/
def stableCls (p : LoopRep X k) (h : (-k).toNat + 2 ≤ p.level) : X.naiveHomotopyGroup k :=
  X.naiveClass k p.dim_eq h ⟦p.loop⟧

theorem stableCls_congr {p q : LoopRep X k} (e : p = q) (h : (-k).toNat + 2 ≤ p.level)
    (h' : (-k).toNat + 2 ≤ q.level) : p.stableCls h = q.stableCls h' := by
  subst e
  rfl

theorem stableCls_stab_one (p : LoopRep X k) (h : (-k).toNat + 2 ≤ p.level)
    (h' : (-k).toNat + 2 ≤ (p.stab 1).level) : (p.stab 1).stableCls h' = p.stableCls h := by
  obtain ⟨e, d, hd, p⟩ := p
  obtain ⟨j, rfl⟩ : ∃ j, e = (-k).toNat + j + 2 := ⟨e - ((-k).toNat + 2), by dsimp at h; omega⟩
  obtain rfl : d = k.toNat + j + 2 := by omega
  refine (naiveClass_eq X k (j + 1) _ _ _).trans (Eq.trans ?_ (naiveClass_eq X k j _ _ _).symm)
  rw [← colimit.w (X.naiveLevels k) (homOfLE (Nat.le_succ j))]
  exact congrArg (colimit.ι (X.naiveLevels k) (j + 1)) (naiveLevels_map_succ X k j p).symm

theorem stab_stab (p : LoopRep X k) (m n : ℕ) : (p.stab m).stab n = p.stab (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun q => q.stab 1) ih

theorem stableCls_stab (p : LoopRep X k) (m : ℕ) (h : (-k).toNat + 2 ≤ p.level)
    (h' : (-k).toNat + 2 ≤ (p.stab m).level) : (p.stab m).stableCls h' = p.stableCls h := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (stableCls_stab_one (p.stab m) (h.trans (Nat.le_add_right _ _)) h').trans (ih _)

/-- **A loop and its suspensions have the same class.** -/
theorem cls_stab (p : LoopRep X k) (m : ℕ) : (p.stab m).cls = p.cls :=
  (stableCls_congr (by rw [stab_stab, stab_stab, add_comm]) _
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ m))).trans
      (stableCls_stab (p.stab ((-k).toNat + 2)) m (Nat.le_add_left _ _) _)

/-- In the stable range the class of a loop is that of the loop at its own level. -/
theorem cls_eq (p : LoopRep X k) (h : (-k).toNat + 2 ≤ p.level) : p.cls = p.stableCls h :=
  stableCls_stab p _ h _

/-- **Every class is that of a loop**, of dimension at least two and at an arbitrarily high
level. -/
theorem exists_cls_eq (x : X.naiveHomotopyGroup k) :
    ∃ p : LoopRep X k, 2 ≤ p.dim ∧ (-k).toNat + 2 ≤ p.level ∧ p.cls = x := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep (X.naiveLevels k) x
  obtain ⟨p, hp⟩ := Quotient.exists_rep (Additive.toMul y)
  refine ⟨⟨(-k).toNat + j + 2, k.toNat + j + 2, by omega, p⟩, by dsimp; omega, by dsimp; omega, ?_⟩
  refine (cls_eq _ (by dsimp; omega)).trans ((naiveClass_eq X k j _ _ _).trans ?_)
  exact congrArg (fun z => colimit.ι (X.naiveLevels k) j (Additive.ofMul z)) hp

/-- Two representatives of the same level and dimension are homotopic as loops. -/
def Homotopic (p q : LoopRep X k) : Prop :=
  ∃ r : GenLoop (Fin p.dim) (X.X p.level) (X.base p.level),
    GenLoop.Homotopic p.loop r ∧ { p with loop := r } = q

theorem stabLoop_homotopic {d n : ℕ} {p q : GenLoop (Fin d) (X.X n) (X.base n)}
    (h : GenLoop.Homotopic p q) : GenLoop.Homotopic (stabLoop p) (stabLoop q) :=
  Quotient.exact (congrArg (stabilization X.base X.σ X.kcont_σ X.σ_base X.σ_infty d n)
    (Quotient.sound h : (⟦p⟧ : HomotopyGroup (Fin d) (X.X n) (X.base n)) = ⟦q⟧))

theorem stabLoops_homotopic {d n : ℕ} {p q : GenLoop (Fin d) (X.X n) (X.base n)}
    (h : GenLoop.Homotopic p q) (m : ℕ) : GenLoop.Homotopic (stabLoops p m) (stabLoops q m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact stabLoop_homotopic ih

/-- Homotopic loops have the same class. -/
theorem cls_eq_of_homotopic {p q : LoopRep X k} (h : p.Homotopic q) : p.cls = q.cls := by
  obtain ⟨r, hr, rfl⟩ := h
  exact congrArg (X.naiveClass k _ _) (Quotient.sound (stabLoops_homotopic hr _))

/-- The suspensions of a loop in the sequence `π_{k+n}(X_n)`. -/
def levelLoops (X : SymmetricSpectrum.{u}) (k : ℤ) {i : ℕ}
    (p : GenLoop (Fin (k.toNat + i + 2)) (X.X ((-k).toNat + i + 2)) (X.base _)) :
    ∀ m, GenLoop (Fin (k.toNat + (i + m) + 2)) (X.X ((-k).toNat + (i + m) + 2)) (X.base _)
  | 0 => p
  | m + 1 => stabLoop (levelLoops X k p m)

/-- A representative at the standard level. -/
def ofLevel (X : SymmetricSpectrum.{u}) (k : ℤ) {i : ℕ}
    (p : GenLoop (Fin (k.toNat + i + 2)) (X.X ((-k).toNat + i + 2)) (X.base _)) : LoopRep X k :=
  ⟨_, _, by omega, p⟩

theorem ofLevel_stab {i : ℕ}
    (p : GenLoop (Fin (k.toNat + i + 2)) (X.X ((-k).toNat + i + 2)) (X.base _)) (m : ℕ) :
    (ofLevel X k p).stab m = ofLevel X k (levelLoops X k p m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun q => q.stab 1) ih

theorem naiveLevels_map {i : ℕ}
    (p : GenLoop (Fin (k.toNat + i + 2)) (X.X ((-k).toNat + i + 2)) (X.base _)) (m : ℕ)
    (f : i ⟶ i + m) :
    (X.naiveLevels k).map f (Additive.ofMul ⟦p⟧) =
      (Additive.ofMul ⟦levelLoops X k p m⟧ : (X.naiveLevels k).obj (i + m)) := by
  induction m with
  | zero =>
    obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_id]
    rfl
  | succ m ih =>
    obtain rfl : f = homOfLE (Nat.le_add_right i m) ≫ homOfLE (Nat.le_succ (i + m)) :=
      Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_comp]
    exact (congrArg ((X.naiveLevels k).map (homOfLE (Nat.le_succ (i + m))))
      (ih (homOfLE (Nat.le_add_right i m)))).trans (naiveLevels_map_succ X k (i + m) _)

/-- A representative in the stable range stands at a standard level. -/
theorem exists_eq_ofLevel (p : LoopRep X k) (j : ℕ) (h : p.level = (-k).toNat + j + 2) :
    ∃ q, p = ofLevel X k (i := j) q := by
  obtain ⟨e, d, hd, p⟩ := p
  obtain rfl : e = (-k).toNat + j + 2 := h
  obtain rfl : d = k.toNat + j + 2 := by omega
  exact ⟨p, rfl⟩

/-- **Loops of the same class become homotopic after suspensions.** -/
theorem exists_homotopic_of_cls_eq {p q : LoopRep X k} (h : p.cls = q.cls) :
    ∃ m m', (p.stab m).Homotopic (q.stab m') := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  obtain ⟨p', hp⟩ := exists_eq_ofLevel (p.stab ((-k).toNat + q.level + 2)) (p.level + q.level)
    (by change p.level + _ = _; omega)
  obtain ⟨q', hq⟩ := exists_eq_ofLevel (q.stab ((-k).toNat + p.level + 2)) (p.level + q.level)
    (by change q.level + _ = _; omega)
  have key (r : GenLoop (Fin (k.toNat + (p.level + q.level) + 2))
      (X.X ((-k).toNat + (p.level + q.level) + 2)) (X.base _)) :
      (ofLevel X k r).cls = colimit.ι (X.naiveLevels k) _ (Additive.ofMul ⟦r⟧) :=
    (cls_eq (ofLevel X k r) (by change _ ≤ (-k).toNat + (p.level + q.level) + 2; omega)).trans
      (naiveClass_eq X k _ _ _ _)
  have h' := ((key p').symm.trans ((congrArg cls hp).symm.trans ((cls_stab p _).trans
    (h.trans ((cls_stab q _).symm.trans (congrArg cls hq)))))).trans (key q')
  obtain ⟨n, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq _ _ _ h'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  obtain rfl : f = g := Subsingleton.elim _ _
  rw [naiveLevels_map, naiveLevels_map] at hfg
  refine ⟨(-k).toNat + q.level + 2 + m, (-k).toNat + p.level + 2 + m, ?_⟩
  rw [← stab_stab p _ m, ← stab_stab q _ m, hp, hq, ofLevel_stab, ofLevel_stab]
  exact ⟨_, Quotient.exact hfg, rfl⟩

/-- A function of representatives that respects suspension and homotopy depends on the class
alone. -/
theorem eq_of_cls_eq {A : Type*} (f : LoopRep X k → A) (hs : ∀ p, f (p.stab 1) = f p)
    (hh : ∀ p q, p.Homotopic q → f p = f q) {p q : LoopRep X k} (h : p.cls = q.cls) :
    f p = f q := by
  have hs' (p : LoopRep X k) (m : ℕ) : f (p.stab m) = f p := by
    induction m with
    | zero => rfl
    | succ m ih => exact (hs (p.stab m)).trans ih
  obtain ⟨m, m', hm⟩ := exists_homotopic_of_cls_eq h
  rw [← hs' p m, ← hs' q m', hh _ _ hm]

/-- Another loop of the same level and dimension. -/
abbrev withLoop (p : LoopRep X k) (q : GenLoop (Fin p.dim) (X.X p.level) (X.base p.level)) :
    LoopRep X k :=
  { p with loop := q }

theorem stabLoop_transAt {d n : ℕ} (p q : GenLoop (Fin d) (X.X n) (X.base n)) (i : Fin d) :
    stabLoop (GenLoop.transAt i p q) =
      GenLoop.transAt i.castSucc (stabLoop p) (stabLoop q) := by
  refine GenLoop.ext _ _ fun t => ?_
  have h1 (v : unitInterval) : Fin.init (Function.update t i.castSucc v) =
      Function.update (Fin.init t) i v :=
    Fin.init_update_castSucc ..
  have h2 (v : unitInterval) : Function.update t i.castSucc v (Fin.last d) = t (Fin.last d) :=
    Function.update_of_ne (Fin.castSucc_lt_last i).ne' ..
  change X.σ n (GenLoop.transAt i p q (Fin.init t)) (circleCoord.1 (t (Fin.last d))) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy, Fin.init]
  split_ifs with h
  · change _ = X.σ n (p (Fin.init (Function.update t i.castSucc _))) (circleCoord.1
      (Function.update t i.castSucc _ (Fin.last d)))
    rw [h1, h2]
    exact congrArg (fun w => X.σ n w (circleCoord.1 (t (Fin.last d)))) (if_pos h)
  · change _ = X.σ n (q (Fin.init (Function.update t i.castSucc _))) (circleCoord.1
      (Function.update t i.castSucc _ (Fin.last d)))
    rw [h1, h2]
    exact congrArg (fun w => X.σ n w (circleCoord.1 (t (Fin.last d)))) (if_neg h)

theorem stabLoops_transAt {d n : ℕ} (p q : GenLoop (Fin d) (X.X n) (X.base n)) (i : Fin d)
    (m : ℕ) : stabLoops (GenLoop.transAt i p q) m =
      GenLoop.transAt (Fin.castAdd m i) (stabLoops p m) (stabLoops q m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact (congrArg stabLoop ih).trans (stabLoop_transAt _ _ _)

/-- The class is a homomorphism on each group of the stable range. -/
theorem naiveClass_zpow {d n : ℕ} (hd : ((d + 2 : ℕ) : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    (x : HomotopyGroup (Fin (d + 2)) (X.X n) (X.base n)) (a : ℤ) :
    X.naiveClass k hd hn (x ^ a) = a • X.naiveClass k hd hn x := by
  obtain ⟨j, rfl⟩ : ∃ j, n = (-k).toNat + j + 2 := ⟨n - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + j := by omega
  refine (naiveClass_eq X k j _ _ _).trans
    (Eq.trans ?_ (congrArg (a • ·) (naiveClass_eq X k j _ _ x)).symm)
  exact map_zsmul (colimit.ι (X.naiveLevels k) j).hom a (Additive.ofMul x)

theorem naiveClass_transAt {d n : ℕ} (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n) (i : Fin d)
    (p q : GenLoop (Fin d) (X.X n) (X.base n)) :
    X.naiveClass k hd hn ⟦GenLoop.transAt i p q⟧ =
      X.naiveClass k hd hn ⟦p⟧ + X.naiveClass k hd hn ⟦q⟧ := by
  obtain ⟨j, rfl⟩ : ∃ j, n = (-k).toNat + j + 2 := ⟨n - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + j + 2 := by omega
  let a : (X.naiveLevels k).obj j := Additive.ofMul ⟦p⟧
  let b : (X.naiveLevels k).obj j := Additive.ofMul ⟦q⟧
  refine (naiveClass_eq X k j _ _ _).trans (Eq.trans ?_
    (congrArg₂ (· + ·) (naiveClass_eq X k j _ _ ⟦p⟧) (naiveClass_eq X k j _ _ ⟦q⟧)).symm)
  refine (congrArg (colimit.ι (X.naiveLevels k) j) (a₂ := b + a) ?_).trans
    ((map_add (colimit.ι (X.naiveLevels k) j).hom b a).trans (add_comm _ _))
  exact congrArg Additive.ofMul (HomotopyGroup.mul_spec (i := i) (p := q) (q := p)).symm

/-- **The class of a concatenation**, in any coordinate, is the sum of the classes. -/
theorem cls_transAt (p : LoopRep X k) (q : GenLoop (Fin p.dim) (X.X p.level) (X.base p.level))
    (i : Fin p.dim) :
    (p.withLoop (GenLoop.transAt i p.loop q)).cls = p.cls + (p.withLoop q).cls :=
  (congrArg (fun l => X.naiveClass k _ _ ⟦l⟧) (stabLoops_transAt p.loop q i _)).trans
    (naiveClass_transAt _ _ _ _ _)

/-- **Permuting the coordinates of the cube** multiplies the class by the sign. -/
theorem cls_comp_perm (p : LoopRep X k) (s : Equiv.Perm (Fin p.dim))
    (q : GenLoop (Fin p.dim) (X.X p.level) (X.base p.level)) (h : ∀ t, q t = p.loop (t ∘ s)) :
    (p.withLoop q).cls = ((Equiv.Perm.sign s : ℤˣ) : ℤ) • p.cls := by
  have hs : Equiv.Perm.sign s =
      Equiv.Perm.sign (Equiv.Perm.blockSum p.dim ((-k).toNat + 2) (s, 1)) := by
    rw [SymmetricProducts.sign_blockSum, Equiv.Perm.sign_one, mul_one]
  rw [hs]
  refine Eq.trans (congrArg (X.naiveClass k _ _) (SymmetricProducts.mk_comp_perm
    (d := p.dim + (-k).toNat) (Equiv.Perm.blockSum p.dim ((-k).toNat + 2) (s, 1))
      (stabLoops p.loop ((-k).toNat + 2)) (stabLoops q ((-k).toNat + 2)) fun t => ?_))
        (naiveClass_zpow _ _ _ _)
  rw [SymmetricProducts.stabLoops_apply, SymmetricProducts.stabLoops_apply, h]
  simp [Equiv.Perm.blockSum, Function.comp_def]

end LoopRep

end ComplementaryLemmas
