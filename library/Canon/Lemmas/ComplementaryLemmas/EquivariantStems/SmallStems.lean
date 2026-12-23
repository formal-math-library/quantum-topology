import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.StableStem
import Canon.Lemmas.HomotopyGroup.BasedMapCube
import Canon.Lemmas.StableHomotopy.SuspensionTowerConnectivity

/-!
# Stems of small degree

The stable stems of negative degree vanish, and the stem of degree zero is infinite cyclic.
Therefore an equivariant class of degree `σ` whose geometric fixed points vanish is trivial without
the action.
-/

open CategoryTheory Limits Topology OnePoint Set SymmetricSpectrum FurtherTheory.StableConjugation
open scoped unitInterval

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {l : ℤ}

/-- The collapse of the cube, as a loop. -/
noncomputable def collapse (d : ℕ) : GenLoop (Fin (d + 1)) (sphere (d + 1)) ∞ :=
  ⟨cubeToSphere d, fun u => (cubeToSphere_eq_infty_iff d u).2⟩

lemma isCollapse_collapse (d : ℕ) : GenLoop.IsCollapse (collapse d) :=
  ⟨(isQuotientMap_cubeToSphere d).surjective, fun _ _ h => (eq_or_mem_boundary h).symm⟩

theorem subsingleton_stableStem (hl : l < 0) : Subsingleton (stableStem l) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨j, p, rfl⟩ := exists_loopClass x
  have h : Subsingleton (HomotopyGroup (Fin (l.toNat + j + 2)) (sphere ((-l).toNat + j + 2)) ∞) :=
    HomotopyGroup.subsingleton_of_collapse (by omega) (by omega) (collapse ((-l).toNat + j + 1))
      (isCollapse_collapse _).surjective (isCollapse_collapse _).mem_boundary_or_eq
  rw [← loopClass_const (l := l) (j := j)]
  exact congrArg (fun z => colimit.ι (stableStemLevels l) j (Additive.ofMul z))
    (h.elim ⟦p⟧ ⟦GenLoop.const⟧)

lemma homotopyGroup_eq_one (d : ℕ) {n : ℤ} (hn : n ≠ 0)
    (x : HomotopyGroup (Fin (d + 1)) (sphere (d + 1)) ∞) (h : x ^ n = 1) : x = 1 := by
  obtain ⟨m, rfl⟩ := (isCollapse_collapse d).bijective_zpow.surjective x
  have h1 := (isCollapse_collapse d).bijective_zpow.injective
    (a₁ := m * n) (a₂ := 0) (by simpa only [zpow_mul, zpow_zero] using h)
  obtain rfl : m = 0 := (mul_eq_zero.1 h1).resolve_right hn
  exact zpow_zero _

/-- The stem of degree zero is torsion-free. -/
theorem eq_zero_of_zsmul {n : ℤ} (hn : n ≠ 0) (x : stableStem 0) (h : n • x = 0) : x = 0 := by
  obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep (stableStemLevels 0) x
  have h1 : colimit.ι (stableStemLevels 0) j (n • y) = colimit.ι (stableStemLevels 0) j 0 :=
    (map_zsmul (colimit.ι (stableStemLevels 0) j).hom n y).trans
      (h.trans (map_zero (colimit.ι (stableStemLevels 0) j).hom).symm)
  obtain ⟨k, f, g, h2⟩ := (Concrete.colimit_rep_eq_iff_exists _ _ _).1 h1
  have h3 : n • (stableStemLevels 0).map f y = 0 :=
    (map_zsmul ((stableStemLevels 0).map f).hom n y).symm.trans
      (h2.trans (map_zero ((stableStemLevels 0).map g).hom))
  have h4 : (stableStemLevels 0).map f y = 0 :=
    congrArg Additive.ofMul (homotopyGroup_eq_one ((0 : ℤ).toNat + k + 1) hn
      (Additive.toMul ((stableStemLevels 0).map f y)) (congrArg Additive.toMul h3))
  refine (colimit.w_apply (stableStemLevels 0) f y).symm.trans ?_
  exact (congrArg (colimit.ι (stableStemLevels 0) k) h4).trans
    (map_zero (colimit.ι (stableStemLevels 0) k).hom)

namespace Stem

variable {g : Bool} {d e f : ℤ × ℤ} {F : BasedMap Coordinates Coordinates}

lemma mk_zero (h : IsStableMap g d 0) : mk 0 h = 0 := rfl

lemma zero_comp (h : d + e = f) (y : Stem g e) : comp h 0 y = 0 :=
  (AddMonoidHom.mk' (comp h · y) fun a b => add_comp h a b y).map_zero

lemma comp_zero (h : d + e = f) (x : Stem g d) : comp h x 0 = 0 :=
  (AddMonoidHom.mk' (comp h x) fun a b => comp_add h x a b).map_zero

/-- Classes of negative degree vanish without the action. -/
theorem subsingleton_of_neg (h : d.1 + d.2 < 0) : Subsingleton (Stem false d) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have := subsingleton_stableStem h
  have h0 : Subsingleton (Stem false (d.1 + d.2, 0)) := (stemEquiv _).symm.subsingleton
  have hm := isStable_move_zpow (-d.2)
  have hm' := isStable_move_zpow d.2
  rw [neg_neg] at hm
  have e1 : d + (d.2, -d.2) = (d.1 + d.2, 0) := by ext <;> simp
  have e2 : ((d.1 + d.2, 0) : ℤ × ℤ) + (-d.2, d.2) = d := by ext <;> simp
  have e3 : ((d.2, -d.2) : ℤ × ℤ) + (-d.2, d.2) = 0 := by ext <;> simp
  have h1 : comp e2 (comp e1 x (mk _ hm)) (mk _ hm') = x := by
    rw [comp_assoc _ _ e3 (add_zero d)]
    have : comp e3 (mk _ hm) (mk _ hm') = one false rfl :=
      mk_congr (by rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero]; rfl)
    rw [this, comp_one, cast_rfl]
  rw [← h1, h0.elim (comp e1 x (mk _ hm)) 0, zero_comp]

theorem eq_zero_of_zsmul {n : ℤ} (hn : n ≠ 0) (x : Stem false (0, 0)) (h : n • x = 0) :
    x = 0 := by
  obtain ⟨x, rfl⟩ := (stemEquiv 0).surjective x
  rw [← map_zsmul, map_eq_zero_iff _ (stemEquiv 0).injective] at h
  rw [EquivariantStems.eq_zero_of_zsmul hn x h, map_zero]

lemma transfer_zero : transfer (0 : Stem false d) = 0 :=
  mk_congr ((congrArg₂ BasedMap.union (BasedMap.zero_comp signPinch₁)
    ((congrArg (BasedMap.comp · signPinch₂) flip_mul_zero_mul).trans
      (BasedMap.zero_comp signPinch₂))).trans (union_zero 0))

lemma forget_euler : (euler : Stem true (0, -1)).forget = 0 := mk_eq_iff.2 htp_euler

/-- A transfer in degree `-n σ` vanishes if it is trivial without the action. -/
lemma eq_zero_of_forget_transfer {n : ℕ} (z : Stem false (0, -n))
    (h : (transfer z).forget = 0) : z = 0 := by
  cases n with
  | zero =>
    rw [forget_transfer, twist_of_even (by simp)] at h
    exact eq_zero_of_zsmul two_ne_zero z ((two_zsmul z).trans h)
  | succ n => exact (subsingleton_of_neg (by simp; omega)).elim _ _

lemma eq_zero_of_comp_euler {n : ℕ} (h : (0, -(n : ℤ)) + (0, -1) = e) (x : Stem true (0, -n))
    (hx : comp h x euler = 0) (h' : x.forget = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := exists_transfer h x hx
  rw [eq_zero_of_forget_transfer z h', transfer_zero]

lemma htp_zero_of_mul_pow {n q : ℕ} (hF : IsStableMap true (0, -n) F) (h : Htp false (0, -n) F 0)
    (hq : Htp true (0, -(n + q : ℕ)) (F * place true 0 ^ q) 0) : Htp true (0, -n) F 0 := by
  induction q with
  | zero => simpa using hq
  | succ q ih =>
    have h1 : IsStableMap true (0, -(n + q : ℕ)) (F * place true 0 ^ q) :=
      hF.mul (by ext <;> simp; ring) (isStable_euler_pow q)
    refine ih (mk_eq_iff.1 (eq_zero_of_comp_euler (e := (0, -(n + (q + 1) : ℕ)))
      (by ext <;> simp; ring) (mk _ h1) (mk_eq_iff.2 ?_) (mk_eq_iff.2 ?_)))
    · simpa only [pow_succ, mul_assoc] using hq
    · have := h.mul (f := (0, -(n + q : ℕ))) (by ext <;> simp; ring) (isStable_euler_pow q).refl
      exact (BasedMap.zero_comp (place true 0 ^ q)) ▸ this

/-- A class of degree `σ` whose geometric fixed points vanish is trivial without the action. -/
theorem forget_eq_zero (x : Stem true (0, 1)) (h : x.fixed = 0) : x.forget = 0 := by
  induction x using Stem.ind with | h F hF => ?_
  have h1 : IsStableMap true (0, -(0 : ℕ)) (F * place true 0) :=
    hF.mul (by ext <;> simp) isStable_euler
  have h2 : Htp true (0, -(0 : ℕ)) (F * place true 0) 0 := by
    obtain ⟨q, hq⟩ := exists_htp_mul_pow hF (mk_eq_iff.1 h)
    cases q with
    | zero =>
      rw [pow_zero, mul_one] at hq
      exact hq.mul (by ext <;> simp) isStable_euler.refl
    | succ q =>
      refine htp_zero_of_mul_pow (q := q) h1 (hF.forget.refl.mul (by ext <;> simp) htp_euler) ?_
      rw [mul_assoc, ← pow_succ']
      convert hq using 2
      simp
  obtain ⟨z, hz⟩ := exists_transfer (by ext <;> simp) (mk F hF) (mk_eq_iff.2 h2)
  rw [← hz, forget_transfer, twist_of_odd (by simp), add_neg_cancel]

/-- Classes of degree `σ` with the same geometric fixed points agree without the action. -/
theorem forget_congr {x y : Stem true (0, 1)} (h : x.fixed = y.fixed) : x.forget = y.forget := by
  have h1 := map_sub (AddMonoidHom.mk' (fixed (d := (0, 1))) fixed_add) x y
  have h2 := map_sub (AddMonoidHom.mk' (forget (d := (0, 1))) forget_add) x y
  exact sub_eq_zero.1 (h2.symm.trans (forget_eq_zero (x - y) (h1.trans (sub_eq_zero.2 h))))

lemma fixed_euler_pow (n : ℕ) : EquivariantStems.fixed (place true 0 ^ n) = 1 := by
  induction n with
  | zero => exact EquivariantStems.fixed_one
  | succ n ih =>
    rw [pow_succ, fixed_mul (isStable_euler.equivariant rfl ()), ih, EquivariantStems.fixed_euler,
      one_mul]

/-- If a class of degree `σ` has the geometric fixed points of a class of degree `k σ` with `k > 1`,
then it is trivial without the action. -/
theorem forget_eq_zero_of_fixed {k : ℤ} (hk : 1 < k) {x : Stem true (0, k)} {y : Stem true (0, 1)}
    (h : x.fixed = y.fixed) : y.forget = 0 := by
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  induction x using Stem.ind with | h F hF => ?_
  have h1 : IsStableMap true (0, 1) (F * place true 0 ^ (n + 1)) :=
    hF.mul (by ext <;> simp; ring) (isStable_euler_pow (n + 1))
  have h2 : (mk _ h1).fixed = y.fixed := by
    rw [← h]
    refine mk_congr ?_
    change EquivariantStems.fixed (F * place true 0 ^ (n + 1)) = _
    rw [fixed_mul ((isStable_euler_pow (n + 1)).equivariant rfl ()), fixed_euler_pow, mul_one]
  rw [← forget_congr h2]
  refine mk_eq_iff.2 ?_
  have h3 : IsStableMap false (0, 2) (F * place true 0 ^ n) :=
    hF.forget.mul (by ext <;> simp) (isStable_euler_pow n)
  have := h3.refl.mul (f := (0, 1)) (by ext <;> simp) htp_euler
  rwa [mul_assoc, ← pow_succ] at this

/-- If the degree in `σ` is odd, then twice the underlying class of an equivariant class
vanishes. -/
theorem forget_add_forget (hd : Odd d.2) (x : Stem true d) : x.forget + x.forget = 0 := by
  induction x using Stem.ind with | h F hF => ?_
  have h1 : twist (0, d.2) (mk F hF.forget) = mk F hF.forget := by
    have h2 := htp_conj hF.forget
    rw [hF.equivariant rfl (), mul_assoc, flip_mul_flip, mul_one] at h2
    have e : signs (0, d.2) = sgn true d.2 := by simp [signs, sgn_of_even]
    refine mk_eq_iff.2 ?_
    rw [e]
    exact h2.symm
  rw [twist_of_odd (by simpa using hd)] at h1
  exact neg_eq_iff_add_eq_zero.1 h1

end Stem

end ComplementaryLemmas.EquivariantStems
