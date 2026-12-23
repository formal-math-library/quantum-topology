import Canon.FoamCategories.Kirby.KirbyColour
import Canon.FoamCategories.Kirby.DottedTemperleyLieb.Sanity
import Canon.Lemmas.FoamCategories.Kirby.DottedTLVanishing
import Canon.Lemmas.FoamCategories.Kirby.IdempotentSequence
import Canon.Lemmas.FoamCategories.Kirby.KirbyColourNonzero
import Canon.Lemmas.FoamCategories.Kirby.PolGraded
import Canon.Lemmas.FoamCategories.Kirby.PolSymmetrised
import Canon.Lemmas.FoamCategories.Kirby.SymmetricPowers
import Canon.Lemmas.FoamCategories.Kirby.SymmetrizerAbsorption
import Canon.Lemmas.FoamCategories.Kirby.SymmetrizerIntertwine
import Canon.Lemmas.FoamCategories.Kirby.SymmetrizerRecursion
import Canon.Lemmas.PrTensor.IndObjects

/-!
# Tests for the Kirby colour

* The symmetriser is a nonzero idempotent killing turnbacks; on two strands it is
  `1 - turnback / 2`, and on one strand the identity.
* In the polynomial representation `Symⁿ` has one dimension in each of the degrees `0, …, n`,
  with coefficients equal up to sign; in particular `Sym²` is a proper summand of `c²`.
* A cup without a dot is killed by the symmetriser, with a dot it is not: the maps of the
  directed system are of degree `2`, injective on the symmetric powers, and no composite of
  them is zero.
* The colour `ω_m` depends only on the parity of `m`, colours of different parity have no nonzero
  maps between them, and both parities are nonzero summands of the Kirby colour.
* In the polynomial representation no term reaches above the degree `0`, which the transition
  maps keep.
* Shifted powers sit fully faithfully among the colours, every colour is a filtered colimit
  of retracts of their finite sums, such a retract is itself the colimit of a sequence of sums,
  and there is a map between any two colours.
* The symmetriser is the average of the one action by crossings, absorbs that of fewer strands,
  obeys the recursion and turns a dot into minus the dot on the neighbouring strand; the empty
  configuration maps to `ω_0` in degree zero in more than one way.
* The colours have countable direct sums.
* Every map from a compact object to `ω_m` factors through a term of the directed system.
* Each half stands in the Kirby colour once: for `m ≤ 1` the maps to it from `q^m cᵐ` are the
  multiples of a single one.
-/

noncomputable section

namespace FoamCat.KirbyColour.Sanity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

variable (k : Type) [Field k] [CharZero k]

/-- The symmetriser on at most one strand is the identity. -/
theorem dottedSymmetrizer_le_one (t : ℤ) :
    dottedSymmetrizer k t 0 = 1 ∧ dottedSymmetrizer k t 1 = 1 :=
  ⟨rfl, ((ShiftedDottedTL.tlTwo_turnback t).eq_symmetrizer k (fun i => i.elim0)
    (fun i => i.elim0) (by simp)).symm⟩

/-- On two strands the symmetriser is `1` minus half the turnback. -/
theorem dottedSymmetrizer_two (t : ℤ) :
    dottedSymmetrizer k t 2 =
      1 - (2⁻¹ : k) • ShiftedDottedTL.turnback t (0 : Fin 1) := by
  set e := ShiftedDottedTL.turnback (k := k) t (n := 1)
  have he : Kirby.TLTwo e := ShiftedDottedTL.tlTwo_turnback t
  refine (he.eq_symmetrizer k (fun i => ?_) (fun _ => -((2⁻¹ : k) • 1)) ?_).symm
  · rw [Subsingleton.elim i 0, sub_mul, one_mul, smul_mul_assoc, he.sq, two_mul, smul_add,
      ← add_smul, show (2⁻¹ + 2⁻¹ : k) = 1 by norm_num, one_smul, sub_self]
  · simp [sub_eq_add_neg]

/-- **The symmetriser is the average of the symmetric group**, whichever homomorphism extends the
crossings `1 - turnback` of neighbours: there is only one. -/
theorem dottedSymmetrizer_eq_average (t : ℤ) {n : ℕ}
    (ψ : Equiv.Perm (Fin (n + 1)) →* End (ShiftedDottedTL.obj k t (n + 1)))
    (hψ : ∀ i : Fin n, ψ (Equiv.swap i.castSucc i.succ) =
      1 - ShiftedDottedTL.turnback t i) :
    dottedSymmetrizer k t (n + 1) = ((n + 1).factorial : k)⁻¹ • ∑ w, ψ w := by
  rw [(ShiftedDottedTL.tlTwo_turnback t).permHom_unique ψ hψ]
  rfl

/-- On one more strand the symmetriser absorbs that of the strands before. -/
theorem dottedSymmetrizer_absorbs (t : ℤ) (n : ℕ) :
    dottedSymmetrizer k t (n + 2) *
        (ShiftedDottedTL.tlTwo_turnback (k := k) (n := n + 1) t).castSucc.symmetrizer k =
      dottedSymmetrizer k t (n + 2) :=
  (ShiftedDottedTL.tlTwo_turnback t).symmetrizer_mul_symmetrizer_castSucc k

/-- The symmetriser is idempotent and kills every turnback from either side. -/
theorem dottedSymmetrizer_kills (t : ℤ) {n : ℕ} (i : Fin n) :
    IsIdempotentElem (dottedSymmetrizer k t (n + 1)) ∧
      dottedSymmetrizer k t (n + 1) * ShiftedDottedTL.turnback t i = 0 ∧
      ShiftedDottedTL.turnback t i * dottedSymmetrizer k t (n + 1) = 0 :=
  ⟨isIdempotentElem_dottedSymmetrizer k t _, Kirby.TLTwo.symmetrizer_mul_e k _ i,
    Kirby.TLTwo.e_mul_symmetrizer k _ i⟩

/-- **The recursion**: the symmetriser of `n + 2` strands is that of the first `n + 1` beside one
strand, less `(n + 1)/(n + 2)` times the same with the last turnback between two copies of it. -/
theorem dottedSymmetrizer_recursion (t : ℤ) (n : ℕ) :
    let Q := (ShiftedDottedTL.tlTwo_turnback (k := k) (n := n + 1) t).castSucc.symmetrizer k
    dottedSymmetrizer k t (n + 2) =
      Q - ((n + 1 : k) / (n + 2)) • (Q * ShiftedDottedTL.turnback t (Fin.last n) * Q) :=
  Kirby.TLTwo.symmetrizer_recursion k _

/-- **Dots between symmetrisers change sign from a strand to its neighbour.** -/
theorem dottedSymmetrizer_dot (t : ℤ) {n : ℕ} (i : Fin n) :
    let P : End (DottedTL.obj k (n + 1)) := (dottedSymmetrizer k t (n + 1)).1
    let x : Fin (n + 1) → End (DottedTL.obj k (n + 1)) := fun j => DottedTL.dot j
    P * x i.castSucc * P = -(P * x i.succ * P) := by
  intro P x
  obtain ⟨-, h1, h2⟩ := dottedSymmetrizer_kills k t i
  have h1' : P * DottedTL.turnback i = 0 := congrArg (ShiftedDottedTL.endVal t (n + 1)) h1
  have h2' : DottedTL.turnback i * P = 0 := congrArg (ShiftedDottedTL.endVal t (n + 1)) h2
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← add_mul, ← mul_add, show x i.castSucc + x i.succ =
    DottedTL.turnback i * x i.castSucc + x i.castSucc * DottedTL.turnback i from
    (DottedTL.dottedTLTwo k n).neck i, mul_add, add_mul, ← mul_assoc P, h1', zero_mul, zero_mul,
    mul_assoc P, mul_assoc (x i.castSucc), h2', mul_zero, mul_zero, add_zero]

/-- The symmetriser is not zero. -/
theorem dottedSymmetrizer_ne_zero (t : ℤ) (n : ℕ) : dottedSymmetrizer k t n ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ := (DottedTL.flat_bijective (k := k) n).2
    fun s => if Kirby.Pol.weight s = 0 then 1 else 0
  have h1 : DottedTL.count n 0 f = 1 := by
    change Kirby.Pol.signedCount k 0 _ = _
    rw [hf, Kirby.Pol.signedCount_unit]
  rw [← count_dottedSymmetrizer t n 0 f, h] at h1
  change DottedTL.count n 0 ((DottedTL.pol k).map 0 f) = 1 at h1
  rw [Functor.map_zero] at h1
  exact zero_ne_one ((map_zero _).symm.trans h1)

/-- The identity of a symmetric power is the symmetriser. -/
theorem symPower_id (t : ℤ) (n : ℕ) :
    (𝟙 (symPower k t n) : symPower k t n ⟶ symPower k t n).f =
      (Mat_.embedding _).map (dottedSymmetrizer k t n) :=
  rfl

/-- The first symmetric powers are the tensor powers, cut out by the identity. -/
theorem symPower_le_one (t : ℤ) (n : ℕ) (hn : n ≤ 1) :
    (symPower k t n).p = 𝟙 (symPower k t n).X := by
  have h : dottedSymmetrizer k t n = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
    exacts [(dottedSymmetrizer_le_one k t).1, (dottedSymmetrizer_le_one k t).2]
  exact (congrArg (Mat_.embedding _).map h).trans ((Mat_.embedding _).map_id _)

/-- `Sym²` is a proper summand of `c²`: its projection is not the identity. -/
theorem symPower_two (t : ℤ) : (symPower k t 2).p ≠ 𝟙 (symPower k t 2).X := by
  intro h
  have hs : dottedSymmetrizer k t 2 = 1 :=
    (Mat_.embedding _).map_injective (h.trans ((Mat_.embedding _).map_id _).symm)
  rw [dottedSymmetrizer_two, sub_eq_self, smul_eq_zero] at hs
  exact (DottedTL.Sanity.turnback_ne k).1
    (congrArg Subtype.val (hs.resolve_left (by norm_num)))

/-- A vector of the polynomial representation is in the image of `Symⁿ⁺¹` when all turnbacks
kill it, and the other way round. -/
theorem pol_symmetrizer_eq_iff (t : ℤ) (n : ℕ) (f : (DottedTL.pol k).obj (DottedTL.obj k (n + 1))) :
    (DottedTL.pol k).map (dottedSymmetrizer k t (n + 1)).1 f = f ↔
      ∀ i : Fin n, Kirby.Pol.turn k i.castSucc i.succ (DottedTL.flat (n + 1) f) = 0 := by
  have hkill : ∀ i : Fin n, (DottedTL.pol k).map (DottedTL.turnback i)
      ((DottedTL.pol k).map (dottedSymmetrizer k t (n + 1)).1 f) = 0 := by
    intro i
    have h := congrArg (DottedTL.pol k).map
      (congrArg Subtype.val ((dottedSymmetrizer_kills k t i).2.2))
    have h' := ConcreteCategory.congr_hom h f
    exact (ConcreteCategory.congr_hom ((DottedTL.pol k).map_comp _ _) f).symm.trans
      (h'.trans (ConcreteCategory.congr_hom ((DottedTL.pol k).map_zero _ _) f))
  constructor
  · intro h i
    rw [← DottedTL.flat_turn, ← h, hkill i]
    exact map_zero _
  · intro h
    refine (DottedTL.flat_bijective (n + 1)).1 (sub_eq_zero.1 ?_)
    refine Kirby.Pol.eq_zero_of_signedCount (fun i => ?_) fun r => ?_
    · rw [map_sub, h i, sub_zero, ← DottedTL.flat_turn, hkill i]
      exact map_zero _
    · rw [map_sub, sub_eq_zero]
      exact count_dottedSymmetrizer t (n + 1) r f

/-- In the polynomial representation the image of `Symⁿ` has one dimension in each degree from
`0` to `n` and nothing else: the signed counts in these degrees determine a vector of the image,
each takes every value on it, and the whole dimension is `n + 1`. -/
theorem symPower_pol (t : ℤ) (n : ℕ) :
    let P := (DottedTL.pol k).map ((symPower k t n).p PUnit.unit PUnit.unit).1
    (∀ f, P f = f → (∀ r ≤ n, DottedTL.count n r f = 0) → f = 0) ∧
      (∀ r ≤ n, ∀ c : k, ∃ f, P f = f ∧ DottedTL.count n r f = c ∧
        ∀ r', r' ≠ r → DottedTL.count n r' f = 0) ∧
      Module.finrank k (LinearMap.range P.hom) = n + 1 :=
  ⟨fun _ hf => eq_zero_of_count t hf, fun _ hr => exists_symmetrised t hr, finrank_symmetrised t n⟩

/-- The coefficients of a vector of `Symⁿ` depend on the degree alone up to the signs of the
monomials, which are those of `1 - cup ∘ cap`. -/
theorem symPower_signs (t : ℤ) (n : ℕ) {f : (DottedTL.pol k).obj (DottedTL.obj k n)}
    (hf : (DottedTL.pol k).map ((symPower k t n).p PUnit.unit PUnit.unit).1 f = f)
    {x y : Fin n → Bool} (h : Kirby.Pol.weight x = Kirby.Pol.weight y) :
    Kirby.Pol.sign k y * DottedTL.flat n f y = Kirby.Pol.sign k x * DottedTL.flat n f x :=
  sign_mul_symmetrised t n hf h

/-- The map `U` loses no vector of the polynomial representation of `Symⁿ`. -/
theorem symPowerStep_injective {t s : ℤ} (n : ℕ) (h : t - s = 2)
    {f : (DottedTL.pol k).obj (DottedTL.obj k n)}
    (hf : (DottedTL.pol k).map ((symPower k t n).p PUnit.unit PUnit.unit).1 f = f)
    (hU : (DottedTL.pol k).map ((symPowerStep (k := k) n h).f PUnit.unit PUnit.unit).1 f = 0) :
    f = 0 :=
  eq_zero_of_map_symPowerStep n h hf hU

/-- A cup without its dot is killed by the symmetriser. -/
theorem cup_dottedSymmetrizer (t : ℤ) (n : ℕ) :
    ShiftedDottedTL.gen (k := k) (t := t) (s := t) (m := n + 2) .cup n 0 rfl rfl (sub_self t).symm ≫
      dottedSymmetrizer k t (n + 2) = 0 := by
  refine (ShiftedDottedTL.tlTwo_turnback t).comp_symmetrizer_eq_zero k _ (Fin.last n) ?_
  apply Subtype.ext
  show (DottedTL.gen (k := k) (n := n) (m := n + 2) .cup n 0 rfl rfl : _ ⟶ _) ≫
    DottedTL.turnback (Fin.last n) = _ + _
  have hcap : n + DottedTLGen.cap.dom + 0 = n + 1 + 1 := rfl
  have hcup : n + DottedTLGen.cup.cod + 0 = n + 1 + 1 := rfl
  have h1 : DottedTL.turnback (k := k) (Fin.last n) =
      DottedTL.gen (m := n) .cap n 0 hcap rfl ≫ DottedTL.gen .cup n 0 rfl hcup := by
    have hm : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    simp only [DottedTL.turnback]
    generalize_proofs p1 p2 p3 p4
    revert p1 p2 p3 p4
    rw [hm, Fin.val_last, Nat.sub_self]
    intros
    rfl
  have h2 : DottedTL.gen (k := k) (n := n) (m := n + 1 + 1) .cup n 0 rfl hcup ≫
      DottedTL.gen (m := n) .cap n 0 hcap rfl = (2 : k) • 𝟙 (DottedTL.obj k n) :=
    DottedTL.cup_cap_self rfl rfl _ _ _ _
  rw [h1]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ DottedTL.gen (k := k) .cup n 0 rfl hcup) h2).trans ?_
  refine (Linear.smul_comp _ _ _ (2 : k) _ _).trans ?_
  exact (congrArg ((2 : k) • ·) (Category.id_comp _)).trans (two_smul k _)

/-- The map `U` is the dotted cup between the symmetrisers, and the first symmetriser is
absorbed when `n ≤ 1`. -/
theorem symPowerStep_le_one {t s : ℤ} {n : ℕ} (hn : n ≤ 1) (h : t - s = 2) :
    (symPowerStep (k := k) n h).f =
      (Mat_.embedding _).map (ShiftedDottedTL.dottedCup n h ≫ dottedSymmetrizer k s (n + 2)) := by
  have h1 : dottedSymmetrizer k t n = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
    exacts [(dottedSymmetrizer_le_one k t).1, (dottedSymmetrizer_le_one k t).2]
  change (Mat_.embedding _).map (_ ≫ _) = _
  rw [h1, End.one_def, Category.id_comp]

/-- **A shift does not change the symmetriser**: `q^t Symⁿ` is cut out by the idempotent of
`Symⁿ`. -/
theorem dottedSymmetrizer_shift (t : ℤ) : ∀ n,
    (dottedSymmetrizer k t n).1 = (dottedSymmetrizer k 0 n).1
  | 0 => rfl
  | n + 1 => by
    let G : ShiftedDottedTL k ⥤ _ :=
      { obj := fun X => X.1, map := fun f => f.1, map_id := fun _ => rfl,
        map_comp := fun _ _ => rfl }
    have : G.Additive := ⟨fun {_ _ _ _} => rfl⟩
    exact (Kirby.TLTwo.map_symmetrizer k G (ShiftedDottedTL.tlTwo_turnback t)).trans
      (Kirby.TLTwo.map_symmetrizer k G (ShiftedDottedTL.tlTwo_turnback (0 : ℤ))).symm

/-- The terms of the system start with `q^(-m) Symᵐ`, two strands and a shift by `-2` more at
each step, and its maps are the `U`. -/
theorem kirbySystem_spec (m i : ℕ) :
    (kirbySystem k m).obj i = symPower k (-((m + 2 * i : ℕ) : ℤ)) (m + 2 * i) ∧
      (kirbySystem k m).map (homOfLE i.le_succ) =
        symPowerStep (m + 2 * i) (by push_cast; ring) :=
  ⟨rfl, Functor.ofSequence_map_homOfLE_succ
    (X := fun i : ℕ => symPower k (-((m + 2 * i : ℕ) : ℤ)) (m + 2 * i)) _ i⟩

/-- No composite of maps of the system is zero, so the colour is not assembled from zero maps. -/
theorem system_map_ne_zero (m : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (kirbySystem k m).map (homOfLE hab) ≠ 0 :=
  kirbySystem_map_ne_zero_of_le m hab

/-- A map of the system is not zero. -/
theorem step_ne_zero (m : ℕ) : (kirbySystem k m).map (homOfLE (Nat.zero_le 1)) ≠ 0 :=
  kirbySystem_map_ne_zero m 1 _

/-- The `i`-th term of `ω_m` receives no nonzero map from `q^t cʲ` with `t + m` odd. -/
theorem stage_hom_eq_zero (t : ℤ) (j m i : ℕ) (h : Odd (t + m))
    (f : (toKaroubi _).obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k t j)) ⟶
      (kirbySystem k m).obj i) : f = 0 := by
  refine Karoubi.hom_ext _ _ ?_
  funext a b
  obtain ⟨u, hu⟩ := h
  exact ShiftedDottedTL.eq_zero_of_degree (s := -((m + 2 * i : ℕ) : ℤ)) (m := m + 2 * i)
    (.inl ⟨u + i, by push_cast; linarith⟩) (f.f a b)

/-- The maps `U` commute with a change in the way the number of strands is written. -/
theorem symPowerStep_congr {a a' : ℕ} (ha : a = a') {t s t' s' : ℤ} (ht : t = t') (hs : s = s')
    (h : t - s = 2) (h' : t' - s' = 2) :
    symPowerStep (k := k) a h ≫ eqToHom (by rw [ha, hs]) =
      eqToHom (by rw [ha, ht]) ≫ symPowerStep a' h' := by
  subst ha ht hs
  simp

/-- **The terms stay in degrees at most zero**: a map from the empty configuration in a positive
degree to a term of the system is zero in the polynomial representation. -/
theorem stage_pol_eq_zero (m i : ℕ) {t : ℤ} (ht : 0 < t)
    (f : (toKaroubi _).obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k t 0)) ⟶
      (kirbySystem k m).obj i) (F : (DottedTL.pol k).obj (DottedTL.obj k 0)) :
    DottedTL.flat (m + 2 * i) ((DottedTL.pol k).map (f.f PUnit.unit PUnit.unit).1 F) = 0 := by
  funext y
  by_contra h
  have hw := ShiftedDottedTL.weight_of_flat_ne_zero (k := k) (t := t)
    (s := -((m + 2 * i : ℕ) : ℤ)) (n := 0) (m := m + 2 * i) (f.f PUnit.unit PUnit.unit) F 0
    (fun x _ => by simp [Kirby.Pol.weight]) y h
  have hy : Kirby.Pol.weight y ≤ m + 2 * i :=
    (Finset.sum_le_sum fun j _ => show (if y j then 1 else 0) ≤ 1 by split <;> omega).trans_eq
      (by simp)
  omega

/-- The colour depends on the parity of `m` alone. -/
theorem kirbyColourPart_add_two (m : ℕ) :
    Nonempty (kirbyColourPart k (m + 2) ≅ kirbyColourPart k m) := by
  let succ : ℕ ⥤ ℕ := Monotone.functor (fun a b (h : a ≤ b) => Nat.succ_le_succ h)
  have : succ.Final := (Monotone.final_functor_iff _).2 fun i => ⟨i, i.le_succ⟩
  have hobj : ∀ i, (kirbySystem k (m + 2)).obj i = (succ ⋙ kirbySystem k m).obj i := fun i => by
    change symPower k _ _ = symPower k (-((m + 2 * (i + 1) : ℕ) : ℤ)) (m + 2 * (i + 1))
    rw [show m + 2 + 2 * i = m + 2 * (i + 1) by ring]
  let T : kirbySystem k (m + 2) ⟶ succ ⋙ kirbySystem k m :=
    NatTrans.ofSequence (fun i => eqToHom (hobj i)) fun i => by
      rw [(kirbySystem_spec k (m + 2) i).2]
      refine Eq.trans ?_ (congrArg (eqToHom (hobj i) ≫ ·) (kirbySystem_spec k m (i + 1)).2.symm)
      refine symPowerStep_congr k (a' := m + 2 * (i + 1)) (t' := -((m + 2 * (i + 1) : ℕ) : ℤ))
        (s' := -((m + 2 * (i + 1 + 1) : ℕ) : ℤ)) (by ring) ?_ ?_ _ _ <;> push_cast <;> ring
  let e : kirbySystem k (m + 2) ≅ succ ⋙ kirbySystem k m :=
    NatIso.ofComponents (fun i => eqToIso (hobj i)) fun f => T.naturality f
  exact ⟨HasColimit.isoOfNatIso (Functor.isoWhiskerRight e Ind.yoneda ≪≫
    Functor.associator _ _ _) ≪≫ Functor.Final.colimitIso succ (kirbySystem k m ⋙ Ind.yoneda)⟩

omit [CharZero k] in
/-- **Shifted powers are colours, with all their maps and no others.** -/
theorem annularColour_powers (X Y : ShiftedDottedTL k) : Function.Bijective
    (fun f : X ⟶ Y => (Ind.yoneda.map ((toKaroubi (AnnularBarNatan k)).map
      ((Mat_.embedding _).map f)) : (_ : AnnularColour k) ⟶ _)) := by
  have h : Function.Bijective fun f : X ⟶ Y => ((Mat_.embedding _).map f :
      ((Mat_.embedding _).obj X : AnnularBarNatan k) ⟶ (Mat_.embedding _).obj Y) :=
    ⟨fun f g e => congrFun₂ e PUnit.unit PUnit.unit,
      fun g => ⟨g PUnit.unit PUnit.unit, funext fun i => funext fun j => by cases i; cases j; rfl⟩⟩
  exact ((Ind.yoneda.fullyFaithful).map_bijective _ _).comp
    (((Functor.FullyFaithful.ofFullyFaithful (toKaroubi _)).map_bijective _ _).comp h)

/-- **The colours have countable direct sums**, which formal sums and their retracts lack. -/
theorem annularColour_hasCoproducts (K : Type) [CommRing K] :
    HasColimitsOfShape (Discrete ℕ) (AnnularColour K) :=
  inferInstance

omit [CharZero k] in
/-- **Retracts add no colours**: a retract of a formal sum is the colimit of the sequence of the
formal sum with the idempotent as every map, so that every colour is built by filtered colimits
from the formal sums alone. -/
theorem annularColour_retract (P : Karoubi (AnnularBarNatan k)) :
    ∃ c : Cocone (Functor.ofSequence
        (X := fun _ : ℕ => (toKaroubi (AnnularBarNatan k)).obj P.X)
        (fun _ => (toKaroubi _).map P.p) ⋙ Ind.yoneda),
      Nonempty (IsColimit c) ∧ c.pt = Ind.yoneda.obj P :=
  exists_isColimit_idempotent_sequence Ind.yoneda _ (Karoubi.decompId_i P)
    (Karoubi.decompId_p P) (Karoubi.decompId P).symm (Karoubi.decomp_p P).symm

omit [CharZero k] in
/-- The colours have a zero object: the empty sum. -/
theorem annularColour_hasZeroObject : HasZeroObject (AnnularColour k) := by
  let Z : Karoubi (AnnularBarNatan k) := (toKaroubi _).obj ⟨PEmpty, PEmpty.elim⟩
  have hZ : IsZero Z := by
    refine (IsZero.iff_id_eq_zero Z).2 (Karoubi.hom_ext _ _ ?_)
    funext x
    exact x.elim
  have hI := IsInitial.isInitialObj Ind.yoneda _ hZ.isInitial
  have hT := IsTerminal.isTerminalObj Ind.yoneda _ hZ.isTerminal
  exact ⟨_, ⟨fun Y => ⟨⟨⟨hI.to Y⟩, fun f => hI.hom_ext _ _⟩⟩,
    fun Y => ⟨⟨⟨hT.from Y⟩, fun f => hT.hom_ext _ _⟩⟩⟩⟩

omit [CharZero k] in
/-- The colours have zero maps: there is a map between any two. -/
theorem annularColour_hom_nonempty (A B : AnnularColour k) : Nonempty (A ⟶ B) := by
  obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := PrTensorLemmas.exists_isColimit_indYoneda A
  obtain ⟨J', _, _, F', c', -, ⟨e'⟩⟩ := PrTensorLemmas.exists_isColimit_indYoneda B
  let Z : Karoubi (AnnularBarNatan k) := (toKaroubi _).obj ⟨PEmpty, PEmpty.elim⟩
  obtain ⟨j'⟩ := IsFiltered.nonempty (C := J')
  exact ⟨e.inv ≫ hc.desc
    { pt := Ind.yoneda.obj Z
      ι :=
        { app := fun j => Ind.yoneda.map (0 : F.obj j ⟶ Z)
          naturality := fun _ _ f => by
            dsimp only [Functor.comp_map, Functor.const_obj_map]
            erw [Category.comp_id, ← Functor.map_comp, comp_zero] } } ≫
    Ind.yoneda.map (0 : Z ⟶ F'.obj j') ≫ c'.ι.app j' ≫ e'.hom⟩

/-- **Every colour is a filtered colimit of retracts of formal sums of shifted powers**, and
filtered colimits of colours are colours. -/
theorem annularColour_presented (A : AnnularColour k) : HasFilteredColimits (AnnularColour k) ∧
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ Karoubi (AnnularBarNatan k))
      (c : Cocone (F ⋙ Ind.yoneda)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ A) ∧
      ∀ j, ∃ (i : F.obj j ⟶ (toKaroubi _).obj (F.obj j).X)
        (p : (toKaroubi _).obj (F.obj j).X ⟶ F.obj j), i ≫ p = 𝟙 _ := by
  obtain ⟨J, _, _, F, c, hc, hA⟩ := PrTensorLemmas.exists_isColimit_indYoneda A
  refine ⟨inferInstance, J, ‹_›, ‹_›, F, c, hc, hA, ?_⟩
  intro j
  exact ⟨Karoubi.decompId_i (F.obj j), Karoubi.decompId_p (F.obj j),
    (Karoubi.decompId (F.obj j)).symm⟩

/-- Every map to `ω_m` from a retract of a sum of shifted tensor powers factors through a
symmetric power. -/
theorem exists_factor (m : ℕ) (X : Karoubi (AnnularBarNatan k))
    (u : Ind.yoneda.obj X ⟶ kirbyColourPart k m) :
    ∃ i, ∃ g : X ⟶ (kirbySystem k m).obj i,
      Ind.yoneda.map g ≫ colimit.ι (kirbySystem k m ⋙ Ind.yoneda) i = u := by
  have := PrTensorLemmas.isFinitelyPresentable_indYoneda_obj X
  obtain ⟨i, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (colimit.isColimit (kirbySystem k m ⋙ Ind.yoneda)) u
  exact ⟨i, Ind.yoneda.preimage p, by rw [Functor.map_preimage]; exact hp⟩

/-- A shifted symmetric power of the other parity has at most one map to a colour. -/
theorem hom_stage_eq (m n i : ℕ) (h : m % 2 ≠ n % 2)
    (f g : Ind.yoneda.obj ((kirbySystem k m).obj i) ⟶ kirbyColourPart k n) : f = g := by
  obtain ⟨a, p, hp⟩ := exists_factor k n _ f
  obtain ⟨b, q, hq⟩ := exists_factor k n _ g
  have zero : ∀ {c : ℕ} (r : (kirbySystem k m).obj i ⟶ (kirbySystem k n).obj c), r = 0 := by
    intro c r
    refine Karoubi.hom_ext _ _ ?_
    funext a b
    exact ShiftedDottedTL.eq_zero_of_parity (t := -((m + 2 * i : ℕ) : ℤ))
      (s := -((n + 2 * c : ℕ) : ℤ))
      (n := m + 2 * i) (m := n + 2 * c) (by omega) (r.f a b)
  have key : ∀ {c : ℕ} (r : (kirbySystem k m).obj i ⟶ (kirbySystem k n).obj c) (hc : c ≤ a + b),
      Ind.yoneda.map r ≫ colimit.ι (kirbySystem k n ⋙ Ind.yoneda) c =
        Ind.yoneda.map (0 : (kirbySystem k m).obj i ⟶ (kirbySystem k n).obj (a + b)) ≫
          colimit.ι (kirbySystem k n ⋙ Ind.yoneda) (a + b) := fun {c} r hc => by
    rw [← colimit.w (kirbySystem k n ⋙ Ind.yoneda) (homOfLE hc), ← Category.assoc,
      Functor.comp_map, ← Ind.yoneda.map_comp, zero (r ≫ _)]
  exact hp.symm.trans ((key p (Nat.le_add_right a b)).trans
    ((key q (Nat.le_add_left b a)).symm.trans hq))

/-- Colours of different parities have at most one map between them. -/
theorem hom_kirbyColourPart_eq (m n : ℕ) (h : m % 2 ≠ n % 2)
    (f g : kirbyColourPart k m ⟶ kirbyColourPart k n) : f = g :=
  colimit.hom_ext fun i => hom_stage_eq k m n i h _ _

/-- The two parities give different colours. -/
theorem kirbyColourPart_parities : ¬ Nonempty (kirbyColourPart k 0 ≅ kirbyColourPart k 1) := by
  rintro ⟨e⟩
  obtain ⟨u, v, huv⟩ := exists_ne_kirbyColourPart k 0
  exact huv ((cancel_mono e.hom).1 (hom_stage_eq k 0 1 0 (by omega) _ _))

/-- **Degree zero of the colour**: the empty configuration has two different maps to `ω_0` in
degree zero. -/
theorem kirbyColourPart_degree_zero : ∃ u v : Ind.yoneda.obj ((toKaroubi _).obj
    ((Mat_.embedding _).obj (ShiftedDottedTL.obj k 0 0))) ⟶ kirbyColourPart k 0, u ≠ v := by
  obtain ⟨u, v, huv⟩ := exists_ne_kirbyColourPart k 0
  let e : (toKaroubi _).obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k 0 0)) ≅
      (kirbySystem k 0).obj 0 :=
    { hom := { f := ((kirbySystem k 0).obj 0).p
               comm := (Category.id_comp _).trans ((kirbySystem k 0).obj 0).idem }
      inv := { f := ((kirbySystem k 0).obj 0).p
               comm := (congrArg (((kirbySystem k 0).obj 0).p ≫ ·) (Category.comp_id _)).trans
                 ((kirbySystem k 0).obj 0).idem }
      hom_inv_id := Karoubi.hom_ext _ _
        (((kirbySystem k 0).obj 0).idem.trans (symPower_le_one k _ 0 zero_le_one))
      inv_hom_id := Karoubi.hom_ext _ _ ((kirbySystem k 0).obj 0).idem }
  exact ⟨(Ind.yoneda.mapIso e).hom ≫ u, (Ind.yoneda.mapIso e).hom ≫ v,
    fun h => huv ((cancel_epi _).1 h)⟩

/-- **The parity of the colour**: a map from a shifted tensor power `q^t cʲ` to `ω_m` with `t + m`
odd comes from a term of the system, and only as zero. -/
theorem kirbyColourPart_odd {t : ℤ} {j m : ℕ} (h : Odd (t + m))
    (u : Ind.yoneda.obj ((toKaroubi _).obj ((Mat_.embedding _).obj
      (ShiftedDottedTL.obj k t j))) ⟶ kirbyColourPart k m) :
    (∃ i g, Ind.yoneda.map g ≫ colimit.ι (kirbySystem k m ⋙ Ind.yoneda) i = u) ∧
      ∀ i g, Ind.yoneda.map g ≫ colimit.ι (kirbySystem k m ⋙ Ind.yoneda) i = u → g = 0 :=
  ⟨exists_factor k m _ u, fun i g _ => stage_hom_eq_zero k t j m i h g⟩

/-- **The colour lies in degrees at most zero**: in a positive degree a map of the empty
configuration to `ω_m` comes from terms of the system, and only by maps that are zero in the
polynomial representation. -/
theorem kirbyColourPart_positive {t : ℤ} (m : ℕ) (ht : 0 < t)
    (u : Ind.yoneda.obj ((toKaroubi _).obj ((Mat_.embedding _).obj
      (ShiftedDottedTL.obj k t 0))) ⟶ kirbyColourPart k m) :
    (∃ i g, Ind.yoneda.map g ≫ colimit.ι (kirbySystem k m ⋙ Ind.yoneda) i = u) ∧
      ∀ i g, Ind.yoneda.map g ≫ colimit.ι (kirbySystem k m ⋙ Ind.yoneda) i = u →
        ∀ F, DottedTL.flat (m + 2 * i)
          ((DottedTL.pol k).map (g.f PUnit.unit PUnit.unit).1 F) = 0 :=
  ⟨exists_factor k m _ u, fun i g _ => stage_pol_eq_zero k m i ht g⟩

/-- Consecutive colours differ. -/
theorem kirbyColourPart_succ (m : ℕ) :
    ¬ Nonempty (kirbyColourPart k m ≅ kirbyColourPart k (m + 1)) :=
  not_nonempty_iso_kirbyColourPart k (by omega)

/-- There is a map between any two colours. -/
theorem nonempty_hom (m n : ℕ) : Nonempty (kirbyColourPart k m ⟶ kirbyColourPart k n) :=
  ⟨colimit.desc (kirbySystem k m ⋙ Ind.yoneda)
    { pt := kirbyColourPart k n
      ι :=
        { app := fun j => Ind.yoneda.map (0 : (kirbySystem k m).obj j ⟶ (kirbySystem k n).obj 0) ≫
            colimit.ι (kirbySystem k n ⋙ Ind.yoneda) 0
          naturality := fun _ _ f => by
            dsimp only [Functor.comp_map, Functor.const_obj_map]
            erw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, comp_zero] } }⟩

/-- Both parities are retracts of the Kirby colour. -/
theorem kirbyColour_retract (m : ℕ) (hm : m ≤ 1) :
    ∃ (i : kirbyColourPart k m ⟶ kirbyColour k) (p : kirbyColour k ⟶ kirbyColourPart k m),
      i ≫ p = 𝟙 _ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · exact ⟨coprod.inl, coprod.desc (𝟙 _) (nonempty_hom k 1 0).some, coprod.inl_desc _ _⟩
  · exact ⟨coprod.inr, coprod.desc (nonempty_hom k 0 1).some (𝟙 _), coprod.inr_desc _ _⟩

/-- The Kirby colour has different maps to a half of either parity. -/
theorem exists_ne_hom_part (m : ℕ) (hm : m ≤ 1) :
    ∃ u v : kirbyColour k ⟶ kirbyColourPart k m, u ≠ v := by
  obtain ⟨i, p, hp⟩ := kirbyColour_retract k m hm
  obtain ⟨u, v, huv⟩ := exists_ne_kirbyColourPart k m
  by_contra! h
  obtain ⟨z⟩ := nonempty_hom k (m + 1) m
  refine huv ?_
  have key : ∀ x : kirbyColourPart k m ⟶ kirbyColourPart k m, x = 𝟙 _ := fun x => by
    rw [← hp, h p (p ≫ x), ← Category.assoc, hp, Category.id_comp]
  obtain ⟨w⟩ := nonempty_hom k m (m + 1)
  rw [← Category.comp_id u, ← Category.comp_id v, ← key (w ≫ z), ← Category.assoc, ← Category.assoc,
    hom_stage_eq k m (m + 1) 0 (by omega) (u ≫ w) (v ≫ w)]

/-- The Kirby colour is not zero. -/
theorem kirbyColour_ne_zero : ¬ IsZero (kirbyColour k) ∧ ∀ m, ¬ IsZero (kirbyColourPart k m) :=
  ⟨not_isZero_kirbyColour k, not_isZero_kirbyColourPart k⟩

/-- Maps from `q^m cᵐ` to the shifted `cᵐ⁺²ⁱ` of the system are the multiples of any one that is
not zero. -/
theorem hom_line (m i : ℕ)
    (f g : ShiftedDottedTL.obj k m m ⟶
      ShiftedDottedTL.obj k (-((m + 2 * i : ℕ) : ℤ)) (m + 2 * i)) (hg : g ≠ 0) :
    ∃ c : k, f = c • g := by
  have := DottedTL.Sanity.representation_faithful k
  let E := LinearEquiv.ofBijective _ (DottedTL.flat_bijective (k := k) m)
  let e : (DottedTL.pol k).obj (DottedTL.obj k m) := E.symm (Pi.single (fun _ => false) 1)
  let a (h : ShiftedDottedTL.obj k m m ⟶
      ShiftedDottedTL.obj k (-((m + 2 * i : ℕ) : ℤ)) (m + 2 * i)) : k :=
    DottedTL.flat (m + 2 * i) ((DottedTL.pol k).map h.1 e) fun _ => true
  have weight_le {n : ℕ} (y : Fin n → Bool) :
      Kirby.Pol.weight y ≤ n ∧ (Kirby.Pol.weight y = n → y = fun _ => true) ∧
        (Kirby.Pol.weight y = 0 → y = fun _ => false) := by
    have h : Kirby.Pol.weight y = (Finset.univ.filter fun j => y j = true).card := by
      rw [Finset.card_filter]
      rfl
    refine ⟨h.trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)), fun hy => ?_,
      fun hy => ?_⟩
    · have := Finset.filter_eq_self.1 ((Finset.card_eq_iff_eq_univ _).1
        ((h.symm.trans hy).trans (Fintype.card_fin n).symm))
      exact funext fun j => this j (Finset.mem_univ j)
    · have := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (h.symm.trans hy))
      exact funext fun j => Bool.eq_false_iff.2 (this (Finset.mem_univ j))
  have key : ∀ h, a h = 0 → h = 0 := by
    intro h h0
    refine Subtype.ext ((DottedTL.pol k).map_injective ?_)
    have hz : ((DottedTL.pol k).map h.1).hom ∘ₗ E.symm.toLinearMap = 0 := by
      refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
      refine (DottedTL.flat_bijective (k := k) _).1
        (Eq.trans (funext fun y => ?_) (map_zero _).symm)
      by_contra hne
      have hw := ShiftedDottedTL.weight_of_flat_ne_zero h (E.symm (Pi.single x 1))
        (2 * (Kirby.Pol.weight x : ℤ) - m) (fun x' hx' => ?_) y hne
      · have hy := (weight_le y).1
        obtain rfl := (weight_le x).2.2 (by omega)
        obtain rfl := (weight_le y).2.1 (by omega)
        exact hne h0
      · rw [show DottedTL.flat m (E.symm (Pi.single x 1)) = Pi.single x 1 from
          E.apply_symm_apply _] at hx'
        rw [show x' = x by by_contra hx; exact hx' (Pi.single_eq_of_ne hx 1)]
    refine ModuleCat.hom_ext (LinearMap.ext fun F => ?_)
    rw [← E.symm_apply_apply F]
    exact (LinearMap.congr_fun hz (E F)).trans
      (ConcreteCategory.congr_hom ((DottedTL.pol k).map_zero _ _) _).symm
  refine ⟨a f / a g, sub_eq_zero.1 (key _ ?_)⟩
  have hlin : a (f - (a f / a g) • g) = a f - (a f / a g) * a g := by
    change DottedTL.flat _ ((DottedTL.pol k).map (f.1 - (a f / a g) • g.1) e) _ = _
    rw [Functor.map_sub, Functor.map_smul]
    change DottedTL.flat _ ((DottedTL.pol k).map f.1 e - (a f / a g) • (DottedTL.pol k).map g.1 e) _
      = _
    rw [map_sub, map_smul]
    rfl
  rw [hlin, div_mul_cancel₀ _ fun h => hg (key g h), sub_self]

/-- The maps of the system lose no map from a shifted power. -/
theorem comp_system_ne_zero {m : ℕ} (j : ℕ) {X : ShiftedDottedTL k}
    {d : (toKaroubi _).obj ((Mat_.embedding _).obj X) ⟶ (kirbySystem k m).obj 0} (hd : d ≠ 0) :
    d ≫ (kirbySystem k m).map (homOfLE (Nat.zero_le j)) ≠ 0 := by
  intro h
  have := DottedTL.Sanity.representation_faithful k
  let δ : X ⟶ ShiftedDottedTL.obj k (-((m + 2 * 0 : ℕ) : ℤ)) (m + 2 * 0) :=
    d.f PUnit.unit PUnit.unit
  have hp : δ ≫ dottedSymmetrizer k _ _ = δ :=
    (Mat_.embedding _).map_injective (((Mat_.embedding _).map_comp _ _).trans (Karoubi.comp_p d))
  have hs : δ ≫ ((kirbySystem k m).map (homOfLE (Nat.zero_le j))).f PUnit.unit PUnit.unit = 0 :=
    (Mat_.embedding _).map_injective (((Mat_.embedding _).map_comp _ _).trans
      ((congrArg Karoubi.Hom.f h).trans ((Mat_.embedding _).map_zero _ _).symm))
  refine hd (Karoubi.hom_ext _ _ (funext fun _ => funext fun _ => Subtype.ext
    ((DottedTL.pol k).map_injective (ModuleCat.hom_ext (LinearMap.ext fun F => ?_)))))
  refine (kirbySystem_map_injective m (Nat.zero_le j) (f := (DottedTL.pol k).map δ.1 F) ?_ ?_).trans
    (ConcreteCategory.congr_hom ((DottedTL.pol k).map_zero _ _) _).symm
  · exact (ConcreteCategory.congr_hom ((DottedTL.pol k).map_comp _ _) F).symm.trans
      (congrArg (fun x : X ⟶ _ => (DottedTL.pol k).map x.1 F) hp)
  · exact (ConcreteCategory.congr_hom ((DottedTL.pol k).map_comp _ _) F).symm.trans
      ((congrArg (fun x : X ⟶ _ => (DottedTL.pol k).map x.1 F) hs).trans
        (ConcreteCategory.congr_hom ((DottedTL.pol k).map_zero _ _) F))

/-- **The line of `ω_m`**: from `q^m cᵐ` to `ω_m` go the multiples of one map, each by a single
scalar, for `m ≤ 1`. -/
theorem kirbyColourPart_line (m : ℕ) (hm : m ≤ 1) :
    ∃ u : Ind.yoneda.obj ((toKaroubi _).obj ((Mat_.embedding _).obj
        (ShiftedDottedTL.obj k m m))) ⟶ kirbyColourPart k m,
      ∀ v, ∃! c : k, Ind.yoneda.map ((toKaroubi _).map ((Mat_.embedding _).map
        (c • 𝟙 (ShiftedDottedTL.obj k m m)))) ≫ u = v := by
  let X : Karoubi (AnnularBarNatan k) :=
    (toKaroubi _).obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k m m))
  let S := kirbySystem k m
  let sc (c : k) : X ⟶ X :=
    (toKaroubi _).map ((Mat_.embedding _).map (c • 𝟙 (ShiftedDottedTL.obj k m m)))
  obtain ⟨d, hd⟩ : ∃ d : X ⟶ S.obj 0, d ≠ 0 := by
    have hS : (S.obj 0).p = 𝟙 _ := symPower_le_one k _ _ hm
    suffices h : ∃ δ : ShiftedDottedTL.obj k m m ⟶
        ShiftedDottedTL.obj k (-((m + 2 * 0 : ℕ) : ℤ)) (m + 2 * 0), δ ≠ 0 by
      obtain ⟨δ, hδ⟩ := h
      refine ⟨⟨(Mat_.embedding _).map δ, ?_⟩, fun h => hδ ?_⟩
      · rw [hS]
        exact (Category.id_comp _).trans (Category.comp_id _)
      · exact (Mat_.embedding _).map_injective
          ((congrArg Karoubi.Hom.f h).trans ((Mat_.embedding _).map_zero _ _).symm)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
    · exact ⟨𝟙 _, fun h => DottedTL.Sanity.id_ne_zero k (congrArg Subtype.val h)⟩
    · exact ⟨ShiftedDottedTL.gen .dot 0 0 rfl rfl rfl,
        fun h => DottedTL.Sanity.dot_ne_zero k (congrArg Subtype.val h)⟩
  have hX := PrTensorLemmas.isFinitelyPresentable_indYoneda_obj X
  have hsc (c : k) {i : ℕ} (w : X ⟶ S.obj i) :
      (sc c ≫ w).f = (Mat_.embedding _).map (c • w.f PUnit.unit PUnit.unit) := by
    have hw : w.f = (Mat_.embedding _).map (w.f PUnit.unit PUnit.unit) := rfl
    rw [Karoubi.comp_f, hw]
    refine ((Mat_.embedding _).map_comp _ _).symm.trans (congrArg _ ?_)
    exact (Linear.smul_comp _ _ _ c _ _).trans (congrArg (c • ·) (Category.id_comp _))
  let w (i : ℕ) : X ⟶ S.obj i := d ≫ S.map (homOfLE (Nat.zero_le i))
  have hw (i : ℕ) : (w i).f PUnit.unit PUnit.unit ≠ 0 := fun h =>
    comp_system_ne_zero k i hd (Karoubi.hom_ext _ _ (funext fun _ => funext fun _ => h))
  let ι₀ (i : ℕ) : Ind.yoneda.obj (S.obj i) ⟶ kirbyColourPart k m := colimit.ι (S ⋙ Ind.yoneda) i
  have hι (i : ℕ) : Ind.yoneda.map (w i) ≫ ι₀ i = Ind.yoneda.map d ≫ ι₀ 0 := by
    rw [Functor.map_comp, Category.assoc]
    exact congrArg _ (colimit.w (S ⋙ Ind.yoneda) (homOfLE (Nat.zero_le i)))
  refine ⟨Ind.yoneda.map d ≫ ι₀ 0, fun v => ?_⟩
  obtain ⟨i, g, rfl⟩ := exists_factor k m X v
  obtain ⟨c, hc⟩ := hom_line k m i (g.f PUnit.unit PUnit.unit) _ (hw i)
  obtain rfl : sc c ≫ w i = g := Karoubi.hom_ext _ _ ((hsc c _).trans (congrArg _ hc.symm))
  have hu (c : k) : Ind.yoneda.map (sc c) ≫ Ind.yoneda.map d ≫ ι₀ 0 =
      Ind.yoneda.map (sc c ≫ w i) ≫ ι₀ i :=
    (congrArg (Ind.yoneda.map (sc c) ≫ ·) (hι i).symm).trans (Functor.map_comp_assoc _ _ _ _).symm
  refine ⟨c, hu c, fun c' hc' => ?_⟩
  obtain ⟨j, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (colimit.isColimit (S ⋙ Ind.yoneda)) _ _ ((hu c').symm.trans hc')
  obtain rfl : u = v := Subsingleton.elim _ _
  have hwj (c : k) : (sc c ≫ w i) ≫ S.map u = sc c ≫ w j := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp]
    rfl
  rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp] at huv
  have h := congrArg Karoubi.Hom.f (Ind.yoneda.map_injective huv)
  rw [hwj, hwj, hsc, hsc] at h
  have h := (Mat_.embedding _).map_injective h
  by_contra hcc
  exact hw j ((smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 h))).resolve_left
    (sub_ne_zero.2 hcc))

/-- A map from a retract of a sum of shifted powers to the Kirby colour factors through one half
when its part in the other is zero. -/
theorem exists_factor_kirbyColour (X : Karoubi (AnnularBarNatan k))
    (v : Ind.yoneda.obj X ⟶ kirbyColour k) :
    ∃ (i : ℕ) (g : X ⟶ (kirbySystem k 0).obj i) (h : X ⟶ (kirbySystem k 1).obj i),
      (h = 0 → ∃ v' : _ ⟶ kirbyColourPart k 0, v' ≫ coprod.inl = v) ∧
        (g = 0 → ∃ v' : _ ⟶ kirbyColourPart k 1, v' ≫ coprod.inr = v) := by
  have := PrTensorLemmas.isFinitelyPresentable_indYoneda_obj X
  have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := ℕ ⥤ Karoubi (AnnularBarNatan k))
  let S := kirbySystem k 0
  let T := kirbySystem k 1
  let φ : kirbyColour k ⟶ (Ind.lim ℕ).obj (S ⊞ T) :=
    coprod.desc ((Ind.lim ℕ).map biprod.inl) ((Ind.lim ℕ).map biprod.inr)
  have hφ : IsIso φ := by
    have hc : IsColimit (BinaryCofan.mk ((Ind.lim ℕ).map (biprod.inl : S ⟶ S ⊞ T))
        ((Ind.lim ℕ).map (biprod.inr : T ⟶ S ⊞ T))) :=
      mapIsColimitOfPreservesOfIsColimit _ _ _ (BinaryBiproduct.isColimit S T)
    have : φ = ((coprodIsCoprod _ _).coconePointUniqueUpToIso hc).hom :=
      coprod.hom_ext ((coprod.inl_desc _ _).trans
        ((coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom hc ⟨.left⟩).symm)
        ((coprod.inr_desc _ _).trans
        ((coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom hc ⟨.right⟩).symm)
    exact this ▸ Iso.isIso_hom _
  obtain ⟨i, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (colimit.isColimit ((S ⊞ T) ⋙ Ind.yoneda)) (v ≫ φ)
  obtain ⟨q, rfl⟩ := Ind.yoneda.map_surjective p
  have key {R : ℕ ⥤ Karoubi (AnnularBarNatan k)} (r : R ⟶ S ⊞ T)
      (c : (Ind.lim ℕ).obj R ⟶ kirbyColour k) (hc : c ≫ φ = (Ind.lim ℕ).map r) (g : X ⟶ R.obj i)
      (hg : g ≫ r.app i = q) : ∃ v', v' ≫ c = v := by
    let ι₀ : Ind.yoneda.obj (R.obj i) ⟶ (Ind.lim ℕ).obj R := colimit.ι (R ⋙ Ind.yoneda) i
    have hι : ι₀ ≫ (Ind.lim ℕ).map r =
        Ind.yoneda.map (r.app i) ≫ colimit.ι ((S ⊞ T) ⋙ Ind.yoneda) i := ι_colimMap _ _
    refine ⟨Ind.yoneda.map g ≫ ι₀, (cancel_mono φ).1 (Eq.trans ?_ hp)⟩
    rw [Category.assoc, Category.assoc, hc, hι]
    exact (Functor.map_comp_assoc _ _ _ _).symm.trans (congrArg (fun t => Ind.yoneda.map t ≫ _) hg)
  have hq := congrArg (fun t => q ≫ NatTrans.app t i) (biprod.total (X := S) (Y := T))
  simp only [NatTrans.app_add, NatTrans.comp_app, Preadditive.comp_add, NatTrans.id_app,
    Category.comp_id] at hq
  rw [← Category.assoc, ← Category.assoc] at hq
  refine ⟨i, q ≫ (biprod.fst : S ⊞ T ⟶ S).app i, q ≫ (biprod.snd : S ⊞ T ⟶ T).app i,
    fun h => key biprod.inl _ (coprod.inl_desc _ _) (q ≫ (biprod.fst : S ⊞ T ⟶ S).app i) ?_,
    fun h => key biprod.inr _ (coprod.inr_desc _ _) (q ≫ (biprod.snd : S ⊞ T ⟶ T).app i) ?_⟩
  · rwa [h, zero_comp, add_zero] at hq
  · rwa [h, zero_comp, zero_add] at hq

/-- **Each half stands in the Kirby colour once**: for `m ≤ 1` there go from `q^m cᵐ` to the Kirby
colour the multiples of one map, each by a single scalar. -/
theorem kirbyColour_line (m : ℕ) (hm : m ≤ 1) :
    ∃ u : Ind.yoneda.obj ((toKaroubi _).obj ((Mat_.embedding _).obj
        (ShiftedDottedTL.obj k m m))) ⟶ kirbyColour k,
      ∀ v, ∃! c : k, Ind.yoneda.map ((toKaroubi _).map ((Mat_.embedding _).map
        (c • 𝟙 (ShiftedDottedTL.obj k m m)))) ≫ u = v := by
  obtain ⟨u, hu⟩ := kirbyColourPart_line k m hm
  suffices h : ∃ (a : kirbyColourPart k m ⟶ kirbyColour k)
      (p : kirbyColour k ⟶ kirbyColourPart k m),
      a ≫ p = 𝟙 _ ∧ ∀ v : Ind.yoneda.obj ((toKaroubi _).obj ((Mat_.embedding _).obj
        (ShiftedDottedTL.obj k m m))) ⟶ kirbyColour k, ∃ v', v' ≫ a = v by
    obtain ⟨a, p, hap, ha⟩ := h
    refine ⟨u ≫ a, fun v => ?_⟩
    obtain ⟨v', rfl⟩ := ha v
    obtain ⟨c, hc, hc'⟩ := hu v'
    refine ⟨c, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) hc), fun c' h => hc' c' ?_⟩
    have h := congrArg (· ≫ p) h
    simpa only [Category.assoc, hap, Category.comp_id] using h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · refine ⟨coprod.inl, coprod.desc (𝟙 _) (nonempty_hom k 1 0).some, coprod.inl_desc _ _,
      fun v => ?_⟩
    obtain ⟨i, g, h, h0, -⟩ := exists_factor_kirbyColour k _ v
    exact h0 (stage_hom_eq_zero k _ _ 1 i (by simp) h)
  · refine ⟨coprod.inr, coprod.desc (nonempty_hom k 0 1).some (𝟙 _), coprod.inr_desc _ _,
      fun v => ?_⟩
    obtain ⟨i, g, h, -, h0⟩ := exists_factor_kirbyColour k _ v
    exact h0 (stage_hom_eq_zero k _ _ 0 i (by simp) g)

end FoamCat.KirbyColour.Sanity

end
