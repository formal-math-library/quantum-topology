import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.FixedHomotopy
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.SphereMaps
import Mathlib.Algebra.GradedMonoid

/-!
# Stable `C₂`-maps and equivariant stems

The monoid of the homogeneous elements of the `C₂`-equivariant stable stems is the monoid of the
homogeneous elements of the graded ring `Stem true`.
-/

open Topology OnePoint Set CategoryTheory

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {g : Bool} {d e f : ℤ × ℤ}

lemma Stem.sigma_eq (h : d = e) {x : Stem g d} {y : Stem g e} (h' : cast h x = y) :
    (⟨d, x⟩ : GradedMonoid (Stem g)) = ⟨e, y⟩ := by
  subst h
  rw [← h', cast_rfl]

instance : GradedMonoid.GOne (Stem g) := ⟨Stem.one g rfl⟩

instance : GradedMonoid.GMul (Stem g) := ⟨fun x y => Stem.comp rfl x y⟩

/-- The homogeneous stable stems form a graded monoid under composition. -/
instance : GradedMonoid.GMonoid (Stem g) where
  one_mul x := Stem.sigma_eq (zero_add x.1)
    (show Stem.cast _ (Stem.comp rfl (Stem.one g rfl) x.2) = x.2 by simp)
  mul_one x := Stem.sigma_eq (add_zero x.1)
    (show Stem.cast _ (Stem.comp rfl x.2 (Stem.one g rfl)) = x.2 by simp)
  mul_assoc x y z := Stem.sigma_eq (add_assoc x.1 y.1 z.1)
    (show Stem.cast _ (Stem.comp rfl (Stem.comp rfl x.2 y.2) z.2) =
      Stem.comp rfl x.2 (Stem.comp rfl y.2 z.2) by rw [Stem.cast_comp, Stem.comp_assoc])

/-- A stable `C₂`-map as a based map of all coordinates. -/
def finiteValues (x : C2StableMap) : BasedMap Coordinates Coordinates := ⟨fun e => x.1.2 e⟩

lemma finiteValues_eq {x : C2StableMap} {p q m n : ℕ} {f : SignSphere p q → SignSphere m n}
    (h : SignSphere.stabilize f = x.1) : finiteValues x = sphereMap f :=
  BasedMap.ext fun e => ((congrFun (congrArg Prod.snd h) e).symm.trans
    (congrFun (extend_sphereMap f).symm e))

lemma isStable_finiteValues (x : C2StableMap) :
    IsStableMap true (Multiplicative.toAdd x.1.1) (finiteValues x) := by
  obtain ⟨_, f, rfl⟩ := x
  rw [finiteValues_eq rfl]
  exact isStable_sphereMap (f.map.continuous.comp continuous_snd) (fun _ => f.isEquivariant.1)
    (fun _ => f.isEquivariant.2) ⟨(add_sub_cancel _ _).symm, (add_sub_cancel _ _).symm⟩

lemma extend_finiteValues (x : C2StableMap) (z : SignSphere.Total) :
    (finiteValues x).extend z = x.1.2 z := by
  obtain ⟨_, f, rfl⟩ := x
  rw [finiteValues_eq rfl, extend_sphereMap]
  rfl

lemma finiteValues_mul (x y : C2StableMap) :
    finiteValues (x * y) = finiteValues x * finiteValues y :=
  BasedMap.ext fun e => (extend_finiteValues x (y.1.2 e)).symm

lemma Stem.sigma_mk_eq_iff {F G : BasedMap Coordinates Coordinates} {hF : IsStableMap g d F}
    {hG : IsStableMap g e G} :
    (⟨d, mk F hF⟩ : GradedMonoid (Stem g)) = ⟨e, mk G hG⟩ ↔ d = e ∧ Htp g d F G := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact ⟨rfl, mk_eq_iff.1 (eq_of_heq h)⟩
  · rintro ⟨rfl, h⟩
    exact congrArg (Sigma.mk d) (mk_eq_iff.2 h)

lemma Stem.sigma_mk_congr {F G : BasedMap Coordinates Coordinates} {hF : IsStableMap g d F}
    {hG : IsStableMap g e G} (h : d = e) (h' : F = G) :
    (⟨d, mk F hF⟩ : GradedMonoid (Stem g)) = ⟨e, mk G hG⟩ := by
  subst h h'; rfl

/-- The class of a stable `C₂`-map. -/
def ofStableMap : C2StableMap →* GradedMonoid (Stem true) where
  toFun x := ⟨_, Stem.mk (finiteValues x) (isStable_finiteValues x)⟩
  map_one' := rfl
  map_mul' x y := congrArg (Sigma.mk _) (Stem.mk_congr (finiteValues_mul x y))

/-- Stable `C₂`-maps are homotopic if and only if they have the same class. -/
theorem ofStableMap_eq_iff {x y : C2StableMap} :
    ofStableMap x = ofStableMap y ↔ C2StableMap.homotopic x y := by
  refine Stem.sigma_mk_eq_iff.trans ⟨?_, ?_⟩
  · rintro ⟨hd, H, hH, h0, h1⟩
    obtain ⟨P, N, h, hP⟩ := hH.level
    have hc := continuous_toSphere hH.family hP
    let K : C(unitInterval × SignSphere P.1 P.2, SignSphere N.1 N.2) := ⟨_, hc⟩
    have key (t : unitInterval) (z : C2StableMap) (hz : Multiplicative.toAdd x.1.1 =
        Multiplicative.toAdd z.1.1) (ht : H t = finiteValues z) :
        SignSphere.stabilize (K.curry t) = z.1 := by
      refine Prod.ext (Multiplicative.toAdd.injective (Eq.trans (Prod.ext ?_ ?_) hz)) ?_
      · exact sub_eq_of_eq_add' h.1
      · exact sub_eq_of_eq_add' h.2
      · refine (extend_sphereMap _).symm.trans ?_
        change (sphereMap (toSphere P.1 P.2 N.1 N.2 (H t))).extend = _
        rw [sphereMap_toSphere (hP t), ht]
        exact funext (extend_finiteValues z)
    exact ⟨P.1, P.2, N.1, N.2, K.curry 0, K.curry 1, ⟨{
      toContinuousMap := K
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := fun t => ⟨rfl, toSphere_flip (hP t) (hH.equivariant rfl t)⟩ }⟩,
      key 0 x rfl h0, key 1 y hd h1⟩
  · rintro ⟨p, q, m, n, f, g, ⟨H⟩, hf, hg⟩
    have hx : (((p : ℤ) - m, (q : ℤ) - n) : ℤ × ℤ) = Multiplicative.toAdd x.1.1 :=
      congrArg (fun z => Multiplicative.toAdd z.1) hf
    have hy : (((p : ℤ) - m, (q : ℤ) - n) : ℤ × ℤ) = Multiplicative.toAdd y.1.1 :=
      congrArg (fun z => Multiplicative.toAdd z.1) hg
    refine ⟨hx.symm.trans hy, fun t => sphereMap fun z => H (t, z), ?_, ?_, ?_⟩
    · refine isStable_sphereMap H.continuous (fun t => (H.prop t).1) (fun t => (H.prop t).2) ?_
      rw [← hx]
      exact ⟨(add_sub_cancel _ _).symm, (add_sub_cancel _ _).symm⟩
    · rw [finiteValues_eq hf]
      exact congrArg sphereMap (funext H.apply_zero)
    · rw [finiteValues_eq hg]
      exact congrArg sphereMap (funext H.apply_one)

/-- Every class of a given degree is the class of a based `C₂`-map of representation spheres of
arbitrarily large dimensions. -/
theorem exists_c2SphereMap (x : Stem true d) (r : ℕ × ℕ) : ∃ f : C2SphereMap,
    (r.1 ≤ f.p ∧ r.2 ≤ f.q) ∧ (r.1 ≤ f.m ∧ r.2 ≤ f.n) ∧
      ofStableMap ⟨SignSphere.stabilize f.map, f, rfl⟩ = ⟨d, x⟩ := by
  induction x using Stem.ind with | h F hF => ?_
  obtain ⟨P, N, h, hP⟩ := hF.level
  have hL := (hP ()).add r
  let f : C2SphereMap := ⟨P.1 + r.1, P.2 + r.2, N.1 + r.1, N.2 + r.2,
    ⟨_, (continuous_toSphere hF.family fun _ => hL).comp
      (continuous_const (y := ()) |>.prodMk continuous_id)⟩,
    rfl, toSphere_flip hL (hF.equivariant rfl ())⟩
  have hf : sphereMap f.map = F := sphereMap_toSphere hL
  refine ⟨f, by simp [f], by simp [f], Stem.sigma_mk_congr (Prod.ext ?_ ?_)
    ((finiteValues_eq rfl).trans hf)⟩
  · change ((P.1 + r.1 : ℕ) : ℤ) - (N.1 + r.1 : ℕ) = d.1
    omega
  · change ((P.2 + r.2 : ℕ) : ℤ) - (N.2 + r.2 : ℕ) = d.2
    omega

/-- The monoid of the homogeneous elements of `π_★^{C₂}(S⁰)` is the graded monoid of the equivariant
stable stems. -/
noncomputable def stemMulEquiv : C2Stem ≃* GradedMonoid (Stem true) :=
  MulEquiv.ofBijective (Con.lift C2StableMap.homotopic ofStableMap
    fun _ _ h => ofStableMap_eq_iff.2 h) ⟨by
      rintro ⟨x⟩ ⟨y⟩ h
      exact (Con.eq _).2 (ofStableMap_eq_iff.1 h), by
      rintro ⟨d, x⟩
      obtain ⟨f, -, -, h⟩ := exists_c2SphereMap x 0
      exact ⟨f.toStem, h⟩⟩

lemma isStable_data (f : C2SphereMap) :
    IsStableMap true ((f.p : ℤ) - f.m, (f.q : ℤ) - f.n) (sphereMap f.map) :=
  isStable_sphereMap (f.map.continuous.comp continuous_snd) (fun _ => f.isEquivariant.1)
    (fun _ => f.isEquivariant.2) ⟨(add_sub_cancel _ _).symm, (add_sub_cancel _ _).symm⟩

theorem stemMulEquiv_toStem (f : C2SphereMap) :
    stemMulEquiv f.toStem = ⟨_, Stem.mk (sphereMap f.map) (isStable_data f)⟩ :=
  Stem.sigma_mk_congr rfl (finiteValues_eq rfl)

lemma sphereMap_eulerClass : sphereMap C2SphereMap.eulerClass.map = place true 0 := by
  refine ext_along (front 0 0) fun a e => ?_
  obtain rfl : a = 0 := Subsingleton.elim _ _
  refine (act_coe (b := (0 : (Fin 0 → ℝ) × (Fin 1 → ℝ))) rfl e).trans ?_
  refine congrArg OnePoint.some (Prod.ext rfl (funext fun i => ?_))
  cases i with
  | zero => rfl
  | succ i =>
    change (if h : i + 1 < 1 then (0 : ℝ) else e.2 (i + 1 - 1)) = if h : i < 0 then 0 else e.2 i
    rw [dif_neg (by omega), dif_neg (by omega), Nat.add_sub_cancel]

/-- The Euler class of `C₂`-maps is the Euler class of the equivariant stable stems. -/
theorem stemMulEquiv_eulerClass_pow (n : ℕ) : stemMulEquiv (C2SphereMap.eulerClass.toStem ^ n) =
    ⟨(0, -n), Stem.mk (place true 0 ^ n) (isStable_euler_pow n)⟩ := by
  induction n with
  | zero => exact (map_one stemMulEquiv).trans (Stem.sigma_mk_congr rfl rfl)
  | succ n ih =>
    rw [pow_succ, map_mul, ih, stemMulEquiv_toStem]
    refine Stem.sigma_mk_congr (Prod.ext ?_ ?_) ?_
    · rfl
    · change -(n : ℤ) + (0 - 1) = -((n + 1 : ℕ) : ℤ)
      omega
    · rw [pow_succ]
      exact congrArg (place true 0 ^ n * ·) sphereMap_eulerClass

end ComplementaryLemmas.EquivariantStems
