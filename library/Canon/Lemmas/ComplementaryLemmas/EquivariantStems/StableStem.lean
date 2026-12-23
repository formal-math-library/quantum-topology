import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Loops
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# The ordinary stable stems

The stable stems `πˢ_l = colim π_{l+m}(Sᵐ)` are the groups of homotopy classes of stable maps of
degree `l` without a condition of equivariance.
-/

open CategoryTheory Limits Topology OnePoint Set SymmetricSpectrum FurtherTheory.StableConjugation
open scoped unitInterval

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {l : ℤ} {j : ℕ}

/-- The class in the stable stem of a loop. -/
noncomputable def loopClass (l : ℤ) (j : ℕ)
    (p : GenLoop (Fin (l.toNat + j + 2)) (sphere ((-l).toNat + j + 2)) ∞) : stableStem l :=
  colimit.ι (stableStemLevels l) j (Additive.ofMul ⟦p⟧)

theorem exists_loopClass (x : stableStem l) : ∃ j p, loopClass l j p = x := by
  obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep (stableStemLevels l) x
  obtain ⟨p, hp⟩ := Quotient.exists_rep (Additive.toMul y)
  exact ⟨j, p, congrArg (fun z => colimit.ι (stableStemLevels l) j (Additive.ofMul z)) hp⟩

lemma stableStemLevels_map_succ (l : ℤ) (j : ℕ)
    (p : GenLoop (Fin (l.toNat + j + 2)) (sphere ((-l).toNat + j + 2)) ∞) :
    (stableStemLevels l).map (homOfLE (Nat.le_succ j))
      (Additive.ofMul (⟦p⟧ : HomotopyGroup _ _ _) : (stableStemLevels l).obj j) =
        (Additive.ofMul (⟦stabilizeLoop p⟧ : HomotopyGroup _ _ _)) := by
  unfold stableStemLevels SymmetricSpectrum.naiveLevelsOf
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

theorem loopClass_stabilizeLoop
    (p : GenLoop (Fin (l.toNat + j + 2)) (sphere ((-l).toNat + j + 2)) ∞) :
    loopClass l (j + 1) (stabilizeLoop p) = loopClass l j p := by
  refine (congrArg (colimit.ι (stableStemLevels l) (j + 1))
    (stableStemLevels_map_succ l j p).symm).trans ?_
  exact colimit.w_apply (stableStemLevels l) (homOfLE (Nat.le_succ j)) _

lemma htp_of_homotopic {d e : ℕ} {k : ℤ} (hk : ((d + 1 : ℕ) : ℤ) = e + k)
    {p q : GenLoop (Fin (d + 1)) (sphere e) ∞} (h : GenLoop.Homotopic p q) :
    Stem.ofLoop hk p = Stem.ofLoop hk q := by
  obtain ⟨H⟩ := h
  let P (t : I) : GenLoop (Fin (d + 1)) (sphere e) ∞ :=
    ⟨H.toHomotopy.curry t, fun u hu => (H.eq_fst t hu).trans (p.2 u hu)⟩
  refine Stem.mk_eq_iff.2 ⟨fun t => stableLoop (P t), isStable_stableLoop hk H.continuous, ?_, ?_⟩
  · exact congrArg stableLoop (GenLoop.ext _ _ H.apply_zero)
  · exact congrArg stableLoop (GenLoop.ext _ _ H.apply_one)

/-- The homomorphism from the stable stem `πˢ_l` to the classes of stable maps of degree `l`. -/
noncomputable def toStem (l : ℤ) : stableStem l →+ Stem false (l, 0) :=
  (colimit.desc (stableStemLevels l) {
    pt := AddCommGrpCat.of (Stem false (l, 0))
    ι := NatTrans.ofSequence (fun j => AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x =>
        Quotient.lift (Stem.ofLoop (d := l.toNat + j + 1) (e := (-l).toNat + j + 2) (k := l)
          (by omega)) (fun _ _ => htp_of_homotopic _) (Additive.toMul x)) (by
          rintro ⟨p⟩ ⟨q⟩
          exact (congrArg (Quotient.lift _ _) (HomotopyGroup.mul_spec (i := 0))).trans
            ((Stem.ofLoop_transAt _ q p).trans (add_comm _ _)))))
      fun j => by
        ext x
        obtain ⟨p, hp⟩ := Quotient.exists_rep (Additive.toMul x)
        obtain rfl : x = Additive.ofMul ⟦p⟧ := congrArg Additive.ofMul hp.symm
        refine (congrArg _ (stableStemLevels_map_succ l j _)).trans ?_
        exact Stem.mk_congr (stableLoop_stabilizeLoop p) }).hom

theorem toStem_loopClass (p : GenLoop (Fin (l.toNat + j + 2)) (sphere ((-l).toNat + j + 2)) ∞) :
    toStem l (loopClass l j p) = Stem.ofLoop (d := l.toNat + j + 1) (by omega) p :=
  colimit.ι_desc_apply _ _ _

lemma IsLevel.mul_shift_lead {p n : ℕ} {F : BasedMap Coordinates Coordinates}
    (h : IsLevel (p, 0) (n, 0) F) (K : BasedMap Coordinates Coordinates) :
    F * shift (lead p) K = shift (lead n) K * F := by
  rw [shift_lead, shift_lead, h]

lemma continuous_lower_cube {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T] {d e : ℕ}
    {H : T → BasedMap Coordinates Coordinates} (hH : IsFamily H)
    (h : ∀ t, IsLevel (d + 1, 0) (e, 0) (H t)) : Continuous fun q : T × (Fin (d + 1) → I) =>
      (lower (lead (d + 1)) (lead e) (H q.1)).extend (cubeToSphere d q.2) := by
  have h1 : Continuous fun q : T × sphere (d + 1) =>
      (lower (lead (d + 1)) (lead e) (H q.1)).extend q.2 :=
    isFamily_lower hH fun t => (h t).mul_shift_lead
  exact h1.comp (continuous_fst.prodMk ((cubeToSphere d).continuous.comp continuous_snd))

/-- The loop of a stable map that acts on the coordinates of the cube only. -/
noncomputable def toLoop (d e : ℕ) {F : BasedMap Coordinates Coordinates}
    (hF : IsFamily fun _ : Unit => F) (h : IsLevel (d + 1, 0) (e, 0) F) :
    GenLoop (Fin (d + 1)) (sphere e) ∞ :=
  ⟨⟨fun u => (lower (lead (d + 1)) (lead e) F).extend (cubeToSphere d u),
    (continuous_lower_cube hF fun _ => h).comp
      (continuous_const (y := ()) |>.prodMk continuous_id)⟩, fun u hu => by
        change BasedMap.extend _ _ = _
        rw [(cubeToSphere_eq_infty_iff d u).2 hu, extend_infty]⟩

lemma stableLoop_toLoop {d e : ℕ} {F : BasedMap Coordinates Coordinates}
    (hF : IsFamily fun _ : Unit => F) (h : IsLevel (d + 1, 0) (e, 0) F) :
    stableLoop (toLoop d e hF h) = F := by
  refine Eq.trans (congrArg (act (lead (d + 1)) (lead e)) ?_) (act_lower h.mul_shift_lead)
  refine BasedMap.ext fun a => ?_
  obtain ⟨u, hu⟩ := (isQuotientMap_cubeToSphere d).surjective (a : sphere (d + 1))
  have h1 := extend_ofLoop (toLoop d e hF h) u
  change _ = BasedMap.extend _ _ at h1
  rwa [hu, extend_coe, extend_coe] at h1

/-- Loops are homotopic if their stable maps are homotopic through maps that act on the coordinates
of the cube only. -/
lemma homotopic_of_isFamily {d e : ℕ} (p q : GenLoop (Fin (d + 1)) (sphere e) ∞)
    {H : I → BasedMap Coordinates Coordinates} (hH : IsFamily H)
    (h : ∀ t, IsLevel (d + 1, 0) (e, 0) (H t)) (h0 : H 0 = stableLoop p) (h1 : H 1 = stableLoop q) :
    GenLoop.Homotopic p q := by
  have key (p : GenLoop (Fin (d + 1)) (sphere e) ∞) (u : Fin (d + 1) → I) :
      (lower (lead (d + 1)) (lead e) (stableLoop p)).extend (cubeToSphere d u) = p u := by
    rw [stableLoop, lower_act, extend_ofLoop]
  let K : C(I × (Fin (d + 1) → I), sphere e) := ⟨_, continuous_lower_cube hH h⟩
  have hK (t : I) (u : Fin (d + 1) → I) : K (t, u) =
      (lower (lead (d + 1)) (lead e) (H t)).extend (cubeToSphere d u) := rfl
  exact ⟨{
    toContinuousMap := K
    map_zero_left := fun u => (hK 0 u).trans (by rw [h0]; exact key p u)
    map_one_left := fun u => (hK 1 u).trans (by rw [h1]; exact key q u)
    prop' := fun t u hu => ((hK t u).trans (by
      rw [(cubeToSphere_eq_infty_iff d u).2 hu, extend_infty])).trans (p.2 u hu).symm }⟩

lemma stableLoop_const {d e : ℕ} :
    stableLoop (GenLoop.const : GenLoop (Fin (d + 1)) (sphere e) ∞) = 0 :=
  ext_along (lead (d + 1)) fun a x => act_infty (c := lead (d + 1)) (c' := lead e)
    (k := ofLoop GenLoop.const) (a := a) rfl x

lemma loopClass_const : loopClass l j GenLoop.const = 0 :=
  map_zero (colimit.ι (stableStemLevels l) j).hom

/-- If the stable map of a loop is null-homotopic through maps that act on `r` more coordinates with
trivial action, then the class of the loop vanishes. -/
lemma loopClass_eq_zero (r : ℕ) {j : ℕ}
    (p : GenLoop (Fin (l.toNat + j + 2)) (sphere ((-l).toNat + j + 2)) ∞)
    {H : I → BasedMap Coordinates Coordinates} (hH : IsFamily H)
    (h : ∀ t, IsLevel (l.toNat + j + 2 + r, 0) ((-l).toNat + j + 2 + r, 0) (H t))
    (h0 : H 0 = stableLoop (d := l.toNat + j + 1) p) (h1 : H 1 = 0) : loopClass l j p = 0 := by
  induction r generalizing j with
  | zero =>
    have hp : GenLoop.Homotopic p GenLoop.const :=
      homotopic_of_isFamily (d := l.toNat + j + 1) p GenLoop.const hH h h0
        (h1.trans stableLoop_const.symm)
    refine Eq.trans ?_ (loopClass_const (l := l) (j := j))
    exact congrArg (fun z => colimit.ι (stableStemLevels l) j (Additive.ofMul z))
      (Quotient.sound hp)
  | succ r ih =>
    have e : stableLoop (d := l.toNat + (j + 1) + 1) (stabilizeLoop p) =
        stableLoop (d := l.toNat + j + 1) p := stableLoop_stabilizeLoop (d := l.toNat + j + 1) p
    rw [← loopClass_stabilizeLoop]
    refine ih (j := j + 1) (stabilizeLoop p) (fun t => ?_) (h0.trans e.symm)
    have e₁ : l.toNat + j + 2 + (r + 1) = l.toNat + (j + 1) + 2 + r := by omega
    have e₂ : (-l).toNat + j + 2 + (r + 1) = (-l).toNat + (j + 1) + 2 + r := by omega
    exact e₁ ▸ e₂ ▸ h t

theorem toStem_injective (l : ℤ) : Function.Injective (toStem l) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨j, p, rfl⟩ := exists_loopClass x
  rw [toStem_loopClass] at hx
  obtain ⟨r, H, hH, h, h0, h1⟩ := (isLevel_stableLoop (d := l.toNat + j + 1) p).exists_homotopy
    (a := l) (by omega) (isLevel_zero _ _) (Stem.mk_eq_iff.1 hx)
  exact loopClass_eq_zero r p hH.family h h0 h1

namespace Stem

lemma twist_of_even {k d : ℤ × ℤ} (h : Even (k.1 + k.2)) (x : Stem false d) : twist k x = x := by
  rw [twist_false (l := 0) (by simpa using h), twist_zero]

lemma twist_of_odd {k d : ℤ × ℤ} (h : Odd (k.1 + k.2)) (x : Stem false d) : twist k x = -x := by
  rw [twist_false (l := (k.1 + k.2, 0)) ⟨k.1 + k.2, by ring⟩]
  induction x using Stem.ind with | h F hF => ?_
  have e : signs (k.1 + k.2, 0) = reflect false := by
    rw [signs, sgn_of_even (b := true) (n := ((k.1 + k.2, 0) : ℤ × ℤ).2) ⟨0, rfl⟩, mul_one]
    exact if_neg (Int.not_even_iff_odd.2 h)
  exact mk_congr (congrArg (F * ·) e)

end Stem

/-- Up to sign every class is that of a map that only acts on coordinates with trivial action. -/
lemma exists_isLevel {F : BasedMap Coordinates Coordinates} (hF : IsStableMap false (l, 0) F) :
    ∃ (j : ℕ) (k : ℤ × ℤ) (G : BasedMap Coordinates Coordinates) (hG : IsStableMap false (l, 0) G),
      IsLevel (l.toNat + j + 2, 0) ((-l).toNat + j + 2, 0) G ∧
        Stem.mk G hG = Stem.twist k (Stem.mk F hF) := by
  obtain ⟨⟨P, q⟩, ⟨N, q'⟩, ⟨hP, hq⟩, hL⟩ := hF.level
  obtain rfl : q = q' := by simpa using hq
  simp only at hP
  let s := (-l).toNat + 2
  let m : (BasedMap Coordinates Coordinates)ˣ := move ^ q
  have hm : IsStableMap false (-(q : ℤ), q) (m : BasedMap Coordinates Coordinates) := by
    have := isStable_move_zpow q
    rwa [zpow_natCast] at this
  have hm' : IsStableMap false ((q : ℤ), -(q : ℤ))
      ((m⁻¹ : (BasedMap Coordinates Coordinates)ˣ) : BasedMap Coordinates Coordinates) := by
    have := isStable_move_zpow (-q)
    rwa [zpow_neg, zpow_natCast, neg_neg] at this
  have h1 : IsStableMap false (-(q : ℤ), q) (tail (N + s, 0) m) := hm.tail _
  have h2 : IsStableMap false ((q : ℤ), -(q : ℤ))
    (tail (P + s, 0) (m⁻¹ : (BasedMap Coordinates Coordinates)ˣ)) := hm'.tail _
  have e1 : ((-(q : ℤ), (q : ℤ)) : ℤ × ℤ) + (l, 0) = (l - q, (q : ℤ)) := by ext <;> simp; ring
  have e2 : ((l - q, (q : ℤ)) : ℤ × ℤ) + ((q : ℤ), -(q : ℤ)) = (l, 0) := by ext <;> simp
  have e4 : ((-(q : ℤ), (q : ℤ)) : ℤ × ℤ) + ((q : ℤ), -(q : ℤ)) = 0 := by ext <;> simp
  have h3 : Stem.mk _ h1 = Stem.twist _ (Stem.mk _ hm) :=
    Stem.mk_eq_iff.2 (htp_tail hm (N + s, 0))
  have h4 : Stem.mk _ h2 = Stem.twist _ (Stem.mk _ hm') :=
    Stem.mk_eq_iff.2 (htp_tail hm' (P + s, 0))
  have h5 : Stem.comp e4 (Stem.mk _ hm) (Stem.mk _ hm') = Stem.one false rfl :=
    Stem.mk_congr (Units.mul_inv m)
  obtain ⟨k, h6⟩ : ∃ k, Stem.comp e2 (Stem.comp e1 (Stem.mk _ h1) (Stem.mk F hF)) (Stem.mk _ h2) =
      Stem.twist k (Stem.mk F hF) := by
    refine ⟨?_, ?_⟩
    rotate_left
    rw [h3, h4, Stem.comp_twist_left, Stem.comp_twist_left, Stem.comp_twist_right,
      Stem.comp_comm e1, Stem.comp_twist_left, Stem.comp_assoc _ _ e4 (add_zero _), h5,
      Stem.comp_one, Stem.cast_rfl, Stem.twist_twist, Stem.twist_twist]
  have h7 := isLevel_tail (isLevel_move_pow q) (N + s, 0)
  have h8 := isLevel_tail (isLevel_move_pow q).inv (P + s, 0)
  have h9 := (hL ()).add (s, 0)
  simp only [Prod.mk_add_mk, zero_add, add_zero] at h7 h8 h9
  have e5 : P + s + q = l.toNat + (N + q) + 2 := by omega
  have e6 : N + s + q = (-l).toNat + (N + q) + 2 := by omega
  exact ⟨N + q, k, _, (h1.mul e1 hF).mul e2 h2, e5 ▸ e6 ▸ (h7.mul h9).mul h8, h6⟩

theorem toStem_surjective (l : ℤ) : Function.Surjective (toStem l) := by
  intro x
  induction x using Stem.ind with | h F hF => ?_
  obtain ⟨j, k, G, hG, h, e⟩ := exists_isLevel hF
  have h1 : toStem l (loopClass l j (toLoop (l.toNat + j + 1) _ hG.family h)) = Stem.mk G hG :=
    (toStem_loopClass _).trans (Stem.mk_congr (stableLoop_toLoop hG.family h))
  rcases Int.even_or_odd (k.1 + k.2) with h2 | h2
  · exact ⟨_, h1.trans (e.trans (Stem.twist_of_even h2 _))⟩
  · exact ⟨-loopClass l j (toLoop (l.toNat + j + 1) _ hG.family h), by
      rw [map_neg, h1, e, Stem.twist_of_odd h2, neg_neg]⟩

/-- The stable stem `πˢ_l` is the group of classes of stable maps of degree `l`. -/
noncomputable def stemEquiv (l : ℤ) : stableStem l ≃+ Stem false (l, 0) :=
  AddEquiv.ofBijective (toStem l) ⟨toStem_injective l, toStem_surjective l⟩

end ComplementaryLemmas.EquivariantStems
