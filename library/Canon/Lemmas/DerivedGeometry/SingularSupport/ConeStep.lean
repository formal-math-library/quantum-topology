import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.DGModule.Cone
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy

/-!
# The cone of a cycle of endomorphisms

For a cycle `f` of degree `l` on a semifree module `F` the cone `K` has the generators of `F`
and a copy of them raised by `l + 1`.  The inclusion `i` and the projection `p` of degree
`-(l + 1)` split it as graded modules, and the section of `p` has differential `i f`.  So `i f`
and `f p` bound, classes out of `K` that vanish on `F` factor through `p`, and classes out of `F`
killed by `p` are multiples of `f`, and classes out of `F` that `f` kills extend to `K`.

* `DerivedGeometry.DGModule.IsConeSplitting`: the identities, with their consequences.
* `DerivedGeometry.SemifreeModule.exists_coneStep`: the cone, with finiteness and bounds.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

open Twist DGModule

namespace DGModule

variable {M N K W : DGModule A} {l : ℤ}

/-- A splitting of `K` as graded modules into `N` and a shift of `M`, where the section of the
projection has differential the inclusion after `f`. -/
structure IsConeSplitting (f : homCycles M N l) (i : homCycles N K 0)
    (q : K.carrier →+ N.carrier) (t : M.carrier →+ K.carrier) (p : K.carrier →+ M.carrier) :
    Prop where
  q_mem : q ∈ gradedHom K N 0
  t_mem : t ∈ gradedHom M K (l + 1)
  p_mem : p ∈ gradedHom K M (-(l + 1))
  q_i : ∀ x, q (i.1 x) = x
  p_i : ∀ x, p (i.1 x) = 0
  p_t : ∀ x, p (t x) = x
  sum : ∀ x, i.1 (q x) + t (p x) = x
  homD_t : homD M K (l + 1) t = i.1.comp f.1

namespace IsConeSplitting

variable {f : homCycles M N l} {i : homCycles N K 0} {q : K.carrier →+ N.carrier}
  {t : M.carrier →+ K.carrier} {p : K.carrier →+ M.carrier} (h : IsConeSplitting f i q t p)
include h

theorem q_t (x : M.carrier) : q (t x) = 0 := by
  have e := congrArg q (h.sum (t x))
  rw [map_add, h.q_i, h.p_t, add_eq_right] at e
  exact e

theorem d_t (x : M.carrier) :
    K.d (t x) = i.1 (f.1 x) + ((l + 1).negOnePow : ℤ) • t (M.d x) :=
  sub_eq_iff_eq_add.1 (DFunLike.congr_fun h.homD_t x)

theorem d_eq (x : K.carrier) :
    K.d x = i.1 (N.d (q x) + f.1 (p x)) + ((l + 1).negOnePow : ℤ) • t (M.d (p x)) := by
  conv_lhs => rw [← h.sum x, map_add, ← homCycles_zero_d i, h.d_t]
  rw [map_add, add_assoc]

theorem p_mem_homCycles : p ∈ homCycles K M (-(l + 1)) :=
  ⟨h.p_mem, AddMonoidHom.ext fun x => by
    rw [homD_apply, AddMonoidHom.zero_apply, h.d_eq, map_add, h.p_i, map_zsmul, h.p_t, zero_add,
      smul_smul, Int.negOnePow_neg, Int.units_coe_mul_self, one_smul, sub_self]⟩

theorem homD_q : homD K N 0 q = -f.1.comp p := AddMonoidHom.ext fun x => by
  rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul, h.d_eq x, map_add, h.q_i,
    map_zsmul, h.q_t, smul_zero, add_zero, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply]
  abel

/-- The projection, as a cycle. -/
abbrev proj : homCycles K M (-(l + 1)) := ⟨p, h.p_mem_homCycles⟩

theorem incl_comp : homComp (add_zero l) (homClass i) (homClass f) = 0 := by
  rw [homComp_homClass, homClass_eq_zero_iff]
  exact ⟨t, h.t_mem, h.homD_t⟩

theorem comp_proj {m : ℤ} (hm : -(l + 1) + l = m) :
    homComp hm (homClass f) (homClass h.proj) = 0 := by
  obtain rfl : m = -1 := by omega
  rw [homComp_homClass, homClass_eq_zero_iff]
  refine ⟨-q, (show (0 : ℤ) = -1 + 1 by omega) ▸ neg_mem h.q_mem, ?_⟩
  show homD K N (-1 + 1) (-q) = f.1.comp p
  rw [show (-1 : ℤ) + 1 = 0 from rfl, map_neg, h.homD_q, neg_neg]

/-- A class out of the cone that vanishes on `N` factors through the projection. -/
theorem exists_comp_proj {n m : ℤ} (hm : -(l + 1) + m = n) (y : homHomology K W n)
    (hy : homComp (zero_add n) y (homClass i) = 0) :
    ∃ a : homHomology M W m, homComp hm a (homClass h.proj) = y := by
  obtain rfl : m = n + (l + 1) := by omega
  induction y using QuotientAddGroup.induction_on with
  | H y =>
    obtain ⟨g, hg, hgd⟩ := (homClass_eq_zero_iff _).1 hy
    have hgd' : ∀ x, W.d (g x) = y.1 (i.1 x) + ((n + 1).negOnePow : ℤ) • g (N.d x) := fun x =>
      sub_eq_iff_eq_add.1 (DFunLike.congr_fun hgd x)
    let a : M.carrier →+ W.carrier := y.1.comp t + ((n + 1).negOnePow : ℤ) • g.comp f.1
    have ha : a ∈ gradedHom M W (n + (l + 1)) := add_mem
      ((add_comm (l + 1) n) ▸ comp_mem_gradedHom y.2.1 h.t_mem)
      (zsmul_mem ((show l + (n + 1) = n + (l + 1) by omega) ▸ comp_mem_gradedHom hg f.2.1) _)
    have hgq : g.comp q ∈ gradedHom K W (n + 1) := by
      simpa using comp_mem_gradedHom hg h.q_mem
    have hd : homD K W (n + 1) (g.comp q) = y.1 - a.comp p := AddMonoidHom.ext fun x => by
      have e := congrArg y.1 (h.sum x)
      simp only [homD_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, a,
        AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hgd', h.d_eq x, map_add, h.q_i,
        map_zsmul, h.q_t, map_zero, smul_zero, add_zero, smul_add] at e ⊢
      rw [← e]
      abel
    have hb : a.comp p ∈ homCycles K W n := by
      rw [show a.comp p = y.1 - homD K W (n + 1) (g.comp q) by rw [hd]; abel]
      exact sub_mem y.2 (homBoundaries_le_homCycles n ⟨_, hgq, rfl⟩)
    have hac : homD M W (n + (l + 1)) a = 0 := AddMonoidHom.ext fun x => by
      have e : homD K W n (a.comp p) (t x) = 0 := DFunLike.congr_fun hb.2 (t x)
      rw [homD_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h.p_t, h.d_t, map_add,
        map_zsmul, h.p_i, h.p_t, zero_add, map_zsmul, smul_smul] at e
      rw [homD_apply, AddMonoidHom.zero_apply, Int.negOnePow_add, Units.val_mul]
      exact e
    refine ⟨homClass ⟨a, ha, hac⟩, ?_⟩
    rw [homComp_homClass]
    refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨-g.comp q, neg_mem hgq, ?_⟩
    show homD K W (n + 1) (-g.comp q) = a.comp p - y.1
    rw [map_neg, hd, neg_sub]

/-- A class out of `M` killed by the projection is a multiple of `f`. -/
theorem exists_comp_of_comp_proj {n m j : ℤ} (hm : -(l + 1) + m = n) (hj : l + j = m)
    (y : homHomology M W m) (hy : homComp hm y (homClass h.proj) = 0) :
    ∃ a : homHomology N W j, homComp hj a (homClass f) = y := by
  obtain rfl : m = n + (l + 1) := by omega
  obtain rfl : j = n + 1 := by omega
  induction y using QuotientAddGroup.induction_on with
  | H y =>
    obtain ⟨g, hg, hgd⟩ := (homClass_eq_zero_iff _).1 hy
    have hgd' : ∀ x, W.d (g x) = y.1 (p x) + ((n + 1).negOnePow : ℤ) • g (K.d x) := fun x =>
      sub_eq_iff_eq_add.1 (DFunLike.congr_fun hgd x)
    let b : N.carrier →+ W.carrier := g.comp i.1
    have hb : b ∈ homCycles N W (n + 1) :=
      ⟨by simpa using comp_mem_gradedHom hg i.2.1, AddMonoidHom.ext fun x => by
        rw [homD_apply, AddMonoidHom.zero_apply, AddMonoidHom.comp_apply, hgd', h.p_i, map_zero,
          zero_add, ← homCycles_zero_d, AddMonoidHom.comp_apply, sub_self]⟩
    let c : homHomology N W (n + 1) := homClass ⟨b, hb⟩
    refine ⟨-((n + 1).negOnePow : ℤ) • c, ?_⟩
    rw [map_zsmul, AddMonoidHom.zsmul_apply, homComp_homClass, ← QuotientAddGroup.mk_zsmul]
    have hgt : g.comp t ∈ gradedHom M W (n + (l + 1) + 1) :=
      (show l + 1 + (n + 1) = n + (l + 1) + 1 by omega) ▸ comp_mem_gradedHom hg h.t_mem
    refine QuotientAddGroup.eq_iff_sub_mem.2
      ⟨-g.comp t, neg_mem hgt, AddMonoidHom.ext fun x => ?_⟩
    show homD M W (n + (l + 1) + 1) (-g.comp t) x =
      -((n + 1).negOnePow : ℤ) • g (i.1 (f.1 x)) - y.1 x
    rw [show n + (l + 1) + 1 = (n + 1) + (l + 1) by omega]
    simp only [map_neg, AddMonoidHom.neg_apply, homD_apply, AddMonoidHom.comp_apply, hgd', h.p_t,
      h.d_t, map_add, map_zsmul, Int.negOnePow_add, Units.val_mul, smul_add, smul_smul, neg_smul]
    abel

/-- A class out of `N` killed by `f` extends to the cone. -/
theorem exists_comp_incl {n m : ℤ} (hm : l + n = m) (y : homHomology N W n)
    (hy : homComp hm y (homClass f) = 0) :
    ∃ a : homHomology K W n, homComp (zero_add n) a (homClass i) = y := by
  subst hm
  induction y using QuotientAddGroup.induction_on with
  | H y =>
    obtain ⟨g, hg, hgd⟩ := (homClass_eq_zero_iff _).1 hy
    have hgd' : ∀ x, W.d (g x) =
        y.1 (f.1 x) + ((l + n + 1).negOnePow : ℤ) • g (M.d x) := fun x =>
      sub_eq_iff_eq_add.1 (DFunLike.congr_fun hgd x)
    have hyd : ∀ x, W.d (y.1 x) = (n.negOnePow : ℤ) • y.1 (N.d x) := fun x =>
      sub_eq_zero.1 (DFunLike.congr_fun (show homD N W n y.1 = 0 from y.2.2) x)
    let a : K.carrier →+ W.carrier := y.1.comp q + (n.negOnePow : ℤ) • g.comp p
    have ha : a ∈ gradedHom K W n := add_mem (by simpa using comp_mem_gradedHom y.2.1 h.q_mem)
      (zsmul_mem ((show -(l + 1) + (l + n + 1) = n by omega) ▸ comp_mem_gradedHom hg h.p_mem) _)
    have hac : homD K W n a = 0 := AddMonoidHom.ext fun x => by
      simp only [homD_apply, AddMonoidHom.zero_apply, a, AddMonoidHom.add_apply,
        AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, map_add, map_zsmul, hyd, hgd', h.d_eq x,
        h.q_i, h.p_i, h.p_t, h.q_t, map_zero, smul_zero, add_zero, zero_add, smul_add, smul_smul]
      rw [show l + n + 1 = n + (l + 1) by omega, Int.negOnePow_add, Units.val_mul]
      abel_nf
    refine ⟨homClass ⟨a, ha, hac⟩, ?_⟩
    rw [homComp_homClass]
    refine congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))
    show y.1 (q (i.1 x)) + (n.negOnePow : ℤ) • g (p (i.1 x)) = y.1 x
    rw [h.q_i, h.p_i, map_zero, smul_zero, add_zero]

/-- The homology of the cone vanishes where that of both pieces does. -/
theorem homologyVanishes {n : ℤ} (hM : M.HomologyVanishes (n + -(l + 1)))
    (hN : N.HomologyVanishes n) : K.HomologyVanishes n := by
  intro z hz
  have hzd : K.d z = 0 := hz.2
  obtain ⟨b, hb, hdb⟩ := hM (show p z ∈ M.cycles (n + -(l + 1)) from
    ⟨h.p_mem.1 hz.1, by
      have e := congrArg p (h.d_eq z)
      rw [hzd, map_zero, map_add, h.p_i, map_zsmul, h.p_t, zero_add] at e
      have e' := congrArg (((l + 1).negOnePow : ℤ) • ·) e
      rw [smul_zero, smul_smul, Int.units_coe_mul_self, one_smul] at e'
      exact e'.symm⟩)
  let s : ℤ := ((l + 1).negOnePow : ℤ)
  let z' := z - K.d (s • t b)
  have htb : s • t b ∈ K.deg (n + 1) := zsmul_mem
    ((show n + -(l + 1) + 1 + (l + 1) = n + 1 by omega) ▸ h.t_mem.1 hb) _
  have hz' : i.1 (q z') = z' := by
    have e : p z' = 0 := by
      rw [map_sub, map_zsmul, h.d_t, hdb, map_zsmul, map_add, h.p_i, map_zsmul, h.p_t, zero_add,
        smul_smul, Int.units_coe_mul_self, one_smul, sub_self]
    conv_rhs => rw [← h.sum z', e, map_zero, add_zero]
  have hz'mem : z' ∈ K.deg n := sub_mem hz.1 (by simpa using K.d_mem htb)
  obtain ⟨c, hc, hdc⟩ := hN (show q z' ∈ N.cycles n from
    ⟨by simpa using h.q_mem.1 hz'mem, by
      refine Function.LeftInverse.injective h.q_i ?_
      show i.1 (N.d (q z')) = i.1 0
      rw [homCycles_zero_d, hz', map_sub, hzd, K.d_d, sub_zero, map_zero]⟩)
  refine ⟨i.1 c + s • t b, add_mem (by simpa using i.2.1.1 hc) htb, ?_⟩
  rw [map_add, ← homCycles_zero_d, hdc, hz', sub_add_cancel]

end IsConeSplitting

end DGModule

namespace SemifreeModule

variable {F : SemifreeModule A} {V : DGModule A}

/-- A map of degree `n` on a combination of generators. -/
theorem extendDeg_eq_linearCombination (n : ℤ) (v : F.basis → V.carrier)
    (x : F.basis →₀ A.carrier) :
    F.extendDeg n v x = Finsupp.linearCombination A.carrier v (F.suspend n x) := by
  induction x using Finsupp.induction_linear with
  | zero => exact (map_zero (F.extendDeg n v)).trans (by simp)
  | add x y hx hy =>
    exact (map_add (F.extendDeg n v) x y).trans ((congrArg₂ (· + ·) hx hy).trans (by simp))
  | single j c => rw [extendDeg_single, suspend_single, Finsupp.linearCombination_single]

/-- **The cone of a cycle of endomorphisms.** -/
theorem exists_coneStep {l : ℤ} (f : homCycles F.toDGModule F.toDGModule l) :
    ∃ (K : SemifreeModule A) (i : homCycles F.toDGModule K.toDGModule 0)
      (p : homCycles K.toDGModule F.toDGModule (-(l + 1))),
      ((∀ d, {j | F.degree j = d}.Finite) → ∀ d, {j | K.degree j = d}.Finite) ∧
      (∀ a, (∀ j, a ≤ F.degree j) → ∀ j, min a (a + (l + 1)) ≤ K.degree j) ∧
      (∀ c, (∀ n, c < n → F.toDGModule.HomologyVanishes n) →
        ∀ n, max c (c + (l + 1)) < n → K.toDGModule.HomologyVanishes n) ∧
      homComp (add_zero l) (homClass i) (homClass f) = 0 ∧
      (∀ {m : ℤ} (hm : -(l + 1) + l = m), homComp hm (homClass f) (homClass p) = 0) ∧
      (∀ (W : DGModule A) {n m : ℤ} (hm : -(l + 1) + m = n) (y : homHomology K.toDGModule W n),
        homComp (zero_add n) y (homClass i) = 0 → ∃ a, homComp hm a (homClass p) = y) ∧
      (∀ (W : DGModule A) {n m j : ℤ} (hm : -(l + 1) + m = n) (hj : l + j = m)
        (y : homHomology F.toDGModule W m),
        homComp hm y (homClass p) = 0 → ∃ a, homComp hj a (homClass f) = y) ∧
      (∀ (W : DGModule A) {n m : ℤ} (hm : l + n = m) (y : homHomology F.toDGModule W n),
        homComp hm y (homClass f) = 0 →
          ∃ a : homHomology K.toDGModule W n, homComp (zero_add n) a (homClass i) = y) ∧
      ∃ f₀ : (F.shift l).toDGModule ⟶ F.toDGModule, K = cone f₀ := by
  let v : F.basis → F.toDGModule.carrier := fun j => f.1 (F.gen j).val
  have hf : ∀ x : F.basis →₀ A.carrier,
      f.1 x = Finsupp.linearCombination A.carrier v (F.suspend l x) := fun x => by
    refine Eq.trans ?_ (extendDeg_eq_linearCombination l v x)
    exact apply_congr f.2.1 (extendDeg_mem l fun j => f.2.1.1 (F.gen_mem j)) x
      fun j _ => (extendDeg_gen l v j).symm
  let f₀ : (F.shift l).toDGModule ⟶ F.toDGModule := (F.shift l).lift v
    (fun j => f.2.1.1 (F.gen_mem j)) fun (j : F.basis) => by
      have e : homD F.toDGModule F.toDGModule l f.1 (F.gen j).val = 0 :=
        DFunLike.congr_fun f.2.2 _
      rw [homD_apply, sub_eq_zero, F.d_gen] at e
      refine e.trans ?_
      show _ = Finsupp.linearCombination A.carrier v
        ((l.negOnePow : ℤ) • F.suspend l (F.differential j))
      rw [map_zsmul, ← hf]
  let K := cone f₀
  let e₁ : F.basis → K.basis := Sum.inl
  let e₂ : F.basis → K.basis := Sum.inr
  let i : homCycles F.toDGModule K.toDGModule 0 := toHomCycle (coneIncl f₀)
  let t : F.toDGModule.carrier →+ K.toDGModule.carrier :=
    F.extendDeg (l + 1) fun j => (K.gen (e₂ j)).val
  let q : K.toDGModule.carrier →+ F.toDGModule.carrier :=
    K.extendDeg 0 (Sum.elim (fun j => (F.gen j).val) fun _ => 0)
  let p : K.toDGModule.carrier →+ F.toDGModule.carrier :=
    K.extendDeg (-(l + 1)) (Sum.elim (fun _ => 0) fun j => (F.gen j).val)
  have hdeg : ∀ j : F.basis, K.degree (e₂ j) = F.degree j + (l + 1) := fun j =>
    show F.degree j + l + 1 = _ by omega
  have ht : t ∈ gradedHom F.toDGModule K.toDGModule (l + 1) :=
    extendDeg_mem _ fun j => hdeg j ▸ K.gen_mem (e₂ j)
  have hq : q ∈ gradedHom K.toDGModule F.toDGModule 0 := extendDeg_mem _ (by
    rintro (j | j)
    · exact (add_zero (F.degree j)).symm ▸ F.gen_mem j
    · exact zero_mem _)
  have hp : p ∈ gradedHom K.toDGModule F.toDGModule (-(l + 1)) := extendDeg_mem _ (by
    rintro (j | j)
    · exact zero_mem _
    · exact (show F.degree (j : F.basis) = K.degree (e₂ j) + -(l + 1) by
        have := hdeg j; omega) ▸ F.gen_mem j)
  have hid : ∀ M : DGModule A, AddMonoidHom.id M.carrier ∈ gradedHom M M 0 := fun M =>
    ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩
  have hi : ∀ j, i.1 (F.gen j).val = (K.gen (e₁ j)).val := fun j => by
    show (coneIncl f₀).toLinearMap (F.gen j).val = _
    exact mapBasis_gen (M := F) (M' := cone f₀) _ _ _ j
  have htg : ∀ j, t (F.gen j).val = (K.gen (e₂ j)).val := fun j => extendDeg_gen _ _ j
  have hqg : ∀ j, q (K.gen j).val = Sum.elim (fun j => (F.gen j).val) (fun _ => 0) j :=
    fun j => extendDeg_gen (F := K) _ _ j
  have hpg : ∀ j, p (K.gen j).val = Sum.elim (fun _ => 0) (fun j => (F.gen j).val) j :=
    fun j => extendDeg_gen (F := K) _ _ j
  have hsplit : IsConeSplitting f i q t p :=
    { q_mem := hq
      t_mem := ht
      p_mem := hp
      q_i := fun x => apply_congr (f := q.comp i.1) (comp_mem_gradedHom hq i.2.1)
        (hid _) x fun j _ => (congrArg q (hi j)).trans (hqg (e₁ j))
      p_i := fun x => apply_congr (f := p.comp i.1) (g := 0) (comp_mem_gradedHom hp i.2.1)
        (zero_mem _) x fun j _ => (congrArg p (hi j)).trans (hpg (e₁ j))
      p_t := fun x => apply_congr (f := p.comp t)
        ((show l + 1 + -(l + 1) = 0 by omega) ▸ comp_mem_gradedHom hp ht) (hid _) x
        fun j _ => (congrArg p (htg j)).trans (hpg (e₂ j))
      sum := fun x => apply_congr (f := i.1.comp q + t.comp p)
        (add_mem (comp_mem_gradedHom i.2.1 hq)
          (by simpa using comp_mem_gradedHom ht hp)) (hid _) x
        fun j _ => by
          rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hqg, hpg]
          rcases j with j | j
          · exact (congrArg₂ (· + ·) (hi j) (map_zero t)).trans (add_zero _)
          · exact (congrArg₂ (· + ·) (map_zero i.1) (htg j)).trans (zero_add _)
      homD_t := by
        refine AddMonoidHom.ext fun x => apply_congr
          ((show l + 1 - 1 = l by omega) ▸ homD_mem _ _ ht)
          (by simpa using comp_mem_gradedHom i.2.1 f.2.1) x fun j _ => ?_
        rw [homD_apply, htg, F.d_gen, AddMonoidHom.comp_apply]
        have hti : ∀ y : F.basis →₀ A.carrier,
            t y = Finsupp.mapDomain e₂ (F.suspend (l + 1) y) := fun y => by
          refine (extendDeg_eq_linearCombination _ _ y).trans ?_
          rw [Finsupp.linearCombination_apply, Finsupp.mapDomain]
          exact Finsupp.sum_congr fun j _ => (Finsupp.smul_single _ _ _).trans
            (congrArg (Finsupp.single (e₂ j)) (mul_one _))
        have hd₂ : K.differential (e₂ j) = Finsupp.mapDomain e₁ (f.1 (F.gen j).val) -
            (l.negOnePow : ℤ) •
              Finsupp.mapDomain e₂ (F.suspend (l + 1) (F.differential j)) := by
          refine congrArg₂ (fun a b : K.basis →₀ A.carrier => a - b)
            (congrArg (Finsupp.mapDomain e₁) ((F.shift l).lift_gen v _ _ j)) ?_
          refine (map_zsmul (coneShift (N := F) (M := F.shift l)) _ _).trans (congrArg _ ?_)
          refine congrArg (Finsupp.mapDomain e₂) (Finsupp.ext fun r => ?_)
          show Twist.twist A (twistPow A l (F.differential j r)) =
            twistPow A (l + 1) (F.differential j r)
          rw [twist_eq_twistPow, twistPow_twistPow, add_comm]
        have hcancel : ∀ a b : K.basis →₀ A.carrier,
            a - (l.negOnePow : ℤ) • b - ((l + 1).negOnePow : ℤ) • b = a := fun a b => by
          rw [Int.negOnePow_succ, Units.val_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
        rw [K.d_gen, hd₂, hti]
        exact (hcancel _ _).trans
          (mapBasis_apply (M := F) (M' := cone f₀) Sum.inl (fun _ => rfl) (fun _ => rfl) _).symm }
  refine ⟨K, i, hsplit.proj, fun hfin d => ?_, fun a ha => ?_, fun c hc n hn => ?_,
    hsplit.incl_comp, hsplit.comp_proj, fun W _ _ hm y hy => hsplit.exists_comp_proj hm y hy,
    fun W _ _ _ hm hj y hy => hsplit.exists_comp_of_comp_proj hm hj y hy,
    fun W _ _ hm y hy => hsplit.exists_comp_incl hm y hy, f₀, rfl⟩
  · refine (((hfin d).image e₁).union ((hfin (d - (l + 1))).image e₂)).subset ?_
    rintro (j | j) (hj : _ = d)
    · exact Or.inl ⟨j, hj, rfl⟩
    · refine Or.inr ⟨j, ?_, rfl⟩
      have := (hdeg j).symm.trans hj
      show F.degree j = d - (l + 1)
      omega
  · rintro (j | j)
    · exact (min_le_left _ _).trans (ha j)
    · exact (min_le_right _ _).trans ((hdeg j).symm ▸ add_le_add_left (ha j) _)
  · have := lt_of_le_of_lt (le_max_left _ _) hn
    have := lt_of_le_of_lt (le_max_right _ _) hn
    exact hsplit.homologyVanishes (hc _ (by omega)) (hc _ (by omega))

end SemifreeModule

end DerivedGeometry
