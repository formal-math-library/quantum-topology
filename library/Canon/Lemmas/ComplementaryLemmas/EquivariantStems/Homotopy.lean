import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Stable
import Mathlib.Topology.Order.ProjIcc

/-!
# Homotopies of stable maps

Continuous families of stable maps, with or without the condition that they commute with the
involution, and the operations on them: composition, suspension and the sum by the pinch map.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']

lemma flip_eq_shiftTriv : flip = shiftTriv flip :=
  ext_along trivDir fun x e => (shift_coe (c := trivDir) (G := flip) (e := e) rfl x).symm

lemma flip_eq_sign : flip = first signDir (ofFun fun s => -s) * shiftSign flip := by
  refine ext_along signDir fun x e => ?_
  change _ = (first signDir (ofFun fun s => -s) * shift signDir flip) (signDir (x, e))
  rw [first_mul_shift]
  refine Eq.trans ?_ (along_coe (c := signDir) (k := ofFun fun s => -s) (x := x) (e := e)
    (G := flip) rfl rfl).symm
  refine congrArg OnePoint.some (Prod.ext rfl (funext fun n => ?_))
  cases n <;> rfl

lemma flip_mul_flip : flip * flip = 1 := BasedMap.ext fun e =>
  congrArg OnePoint.some (Prod.ext rfl (neg_neg e.2))

lemma flip_first (k : BasedMap ℝ ℝ) : flip * first trivDir k = first trivDir k * flip := by
  rw [flip_eq_shiftTriv]
  exact (first_comm_shift trivDir flip k).symm

lemma flip_shiftTriv {G : BasedMap Coordinates Coordinates} (h : flip * G = G * flip) :
    flip * shiftTriv G = shiftTriv G * flip := by
  rw [flip_eq_shiftTriv, ← map_mul, h, map_mul]

lemma flip_shiftSign {G : BasedMap Coordinates Coordinates} (h : flip * G = G * flip) :
    flip * shiftSign G = shiftSign G * flip := by
  rw [flip_eq_sign, mul_assoc, ← map_mul, h, map_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  exact first_comm_shift signDir G _

lemma flip_tail {G : BasedMap Coordinates Coordinates} (h : flip * G = G * flip) (P : ℕ × ℕ) :
    flip * tail P G = tail P G * flip := by
  obtain ⟨p, q⟩ := P
  induction p with
  | zero =>
    induction q with
    | zero => change flip * tail 0 G = tail 0 G * flip; rw [tail_zero, h]
    | succ q ih =>
      have e : ((0, q + 1) : ℕ × ℕ) = (0, 1) + (0, q) := by ext <;> simp [add_comm]
      rw [e, tail_add, tail_sign]
      exact flip_shiftSign ih
  | succ p ih =>
    have e : ((p + 1, q) : ℕ × ℕ) = (1, 0) + (p, q) := by ext <;> simp [add_comm]
    rw [e, tail_add, tail_triv]
    exact flip_shiftTriv ih

/-- A continuous family of stable maps of degree `d.1 + d.2 σ`; the maps commute with the
involution if `g` is true. -/
structure IsStable (g : Bool) (d : ℤ × ℤ) (H : T → BasedMap Coordinates Coordinates) : Prop where
  family : IsFamily H
  level : ∃ P N : ℕ × ℕ, ((P.1 : ℤ) = N.1 + d.1 ∧ (P.2 : ℤ) = N.2 + d.2) ∧ ∀ t, IsLevel P N (H t)
  equivariant : g = true → ∀ t, flip * H t = H t * flip

variable {g : Bool} {d e f : ℤ × ℤ} {H K : T → BasedMap Coordinates Coordinates}

lemma IsStable.mul (h : d + e = f) (hH : IsStable g d H) (hK : IsStable g e K) :
    IsStable g f fun t => H t * K t where
  family := hH.family.comp hK.family
  level := by
    obtain ⟨P, N, ⟨h1, h2⟩, hP⟩ := hH.level
    obtain ⟨Q, M, ⟨h3, h4⟩, hQ⟩ := hK.level
    refine ⟨Q + P, N + M, ?_, fun t => ?_⟩
    · subst h
      simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
      constructor <;> linarith
    · refine ((hP t).add M).mul ?_
      rw [add_comm P M]
      exact (hQ t).add P
  equivariant hg t := by
    rw [← mul_assoc, hH.equivariant hg, mul_assoc, hK.equivariant hg, mul_assoc]

lemma isStable_one : IsStable g 0 fun _ : T => 1 where
  family := isFamily_one
  level := ⟨0, 0, ⟨rfl, rfl⟩, fun _ => isLevel_one 0⟩
  equivariant _ _ := by rw [one_mul, mul_one]

lemma isStable_zero : IsStable g d fun _ : T => 0 where
  family := isFamily_const (F := (0 : BasedMap Coordinates Coordinates))
    (continuous_const.congr fun z => (extend_zero z).symm)
  level := ⟨(d.1.toNat, d.2.toNat), ((-d.1).toNat, (-d.2).toNat), ⟨by simp; omega, by simp; omega⟩,
    fun _ => isLevel_zero _ _⟩
  equivariant _ _ := by
    change BasedMap.comp _ 0 = (0 : BasedMap Coordinates Coordinates).comp _
    rw [zero_comp, comp_zero]

lemma IsStable.reparam (hH : IsStable g d H) {u : T' → T} (hu : Continuous u) :
    IsStable g d fun t => H (u t) where
  family := hH.family.reparam hu
  level := by
    obtain ⟨P, N, h, hP⟩ := hH.level
    exact ⟨P, N, h, fun t => hP _⟩
  equivariant hg t := hH.equivariant hg _

lemma IsStable.tail [T2Space T] [CompactSpace T] (hH : IsStable g d H) (Q : ℕ × ℕ) :
    IsStable g d fun t => tail Q (H t) where
  family := by
    obtain ⟨p, q⟩ := Q
    induction p with
    | zero =>
      induction q with
      | zero => exact (funext fun t => tail_zero (H t) :
          (fun t => EquivariantStems.tail (0, 0) (H t)) = H) ▸ hH.family
      | succ q ih =>
        have e : ((0, q + 1) : ℕ × ℕ) = (0, 1) + (0, q) := by ext <;> simp [add_comm]
        simp only [e, tail_add, tail_sign]
        exact ih.shift signDir
    | succ p ih =>
      have e : ((p + 1, q) : ℕ × ℕ) = (1, 0) + (p, q) := by ext <;> simp [add_comm]
      simp only [e, tail_add, tail_triv]
      exact ih.shift trivDir
  level := by
    obtain ⟨P, N, ⟨h1, h2⟩, hP⟩ := hH.level
    refine ⟨Q + P, Q + N, ?_, fun t K => ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
      constructor <;> linarith
    · rw [tail_add, tail_add, ← map_mul, hP, map_mul]
  equivariant hg t := flip_tail (hH.equivariant hg t) Q

lemma IsStable.commonLevel (hH : IsStable g d H) (hK : IsStable g d K) :
    ∃ P N : ℕ × ℕ, ((P.1 : ℤ) = N.1 + d.1 ∧ (P.2 : ℤ) = N.2 + d.2) ∧
      ∀ t, IsLevel P N (H t) ∧ IsLevel P N (K t) := by
  obtain ⟨P, N, ⟨h1, h2⟩, hP⟩ := hH.level
  obtain ⟨Q, M, ⟨h3, h4⟩, hQ⟩ := hK.level
  have e : N + Q = M + P := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]; omega
    · simp only [Prod.snd_add]; omega
  refine ⟨P + Q, N + Q, ?_, fun t => ⟨(hP t).add Q, ?_⟩⟩
  · simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
    constructor <;> linarith
  · rw [add_comm P, e]
    exact (hQ t).add P

lemma union_mul (F G K : BasedMap Coordinates Coordinates) :
    F.union G * K = (F * K).union (G * K) := union_comp F G K

lemma mul_union {F G : BasedMap Coordinates Coordinates} (h : Disj F G)
    (K : BasedMap Coordinates Coordinates) : K * F.union G = (K * F).union (K * G) :=
  comp_union h K

lemma IsStable.union [T2Space T] [CompactSpace T] (hH : IsStable g d H) (hK : IsStable g d K)
    (h : ∀ t, Disj (H t) (K t)) : IsStable g d fun t => (H t).union (K t) where
  family := hH.family.union hK.family h
  level := by
    obtain ⟨P, N, hd, hP⟩ := hH.commonLevel hK
    refine ⟨P, N, hd, fun t K => ?_⟩
    rw [union_mul, (hP t).1, (hP t).2, mul_union (h t)]
  equivariant hg t := by
    rw [union_mul, ← hH.equivariant hg, ← hK.equivariant hg, mul_union (h t)]

/-- A family of based maps of the line acts on the first coordinate with trivial action. -/
lemma isStable_first [T2Space T] [CompactSpace T] {k : T → BasedMap ℝ ℝ} (hk : IsFamily k) :
    IsStable g 0 fun t => first trivDir (k t) where
  family := hk.first trivDir
  level := ⟨(1, 0), (1, 0), ⟨rfl, rfl⟩, fun t K => by
    rw [tail_triv]
    exact first_comm_shift trivDir K (k t)⟩
  equivariant _ t := flip_first (k t)

/-- Two stable maps of degree `d` are homotopic through stable maps of degree `d`. -/
def Htp (g : Bool) (d : ℤ × ℤ) (F G : BasedMap Coordinates Coordinates) : Prop :=
  ∃ H : unitInterval → BasedMap Coordinates Coordinates, IsStable g d H ∧ H 0 = F ∧ H 1 = G

lemma Htp.symm {F G : BasedMap Coordinates Coordinates} (h : Htp g d F G) : Htp g d G F := by
  obtain ⟨H, hH, h0, h1⟩ := h
  exact ⟨fun t => H (unitInterval.symm t), hH.reparam unitInterval.continuous_symm,
    by simpa using h1, by simpa using h0⟩

lemma Htp.trans {F G K : BasedMap Coordinates Coordinates} (h : Htp g d F G) (h' : Htp g d G K) :
    Htp g d F K := by
  obtain ⟨H, hH, h0, h1⟩ := h
  obtain ⟨H', hH', h0', h1'⟩ := h'
  have z1 : (0 : ℝ) ≤ 1 := zero_le_one
  let u : unitInterval → unitInterval := fun t => projIcc 0 1 z1 (2 * t)
  let v : unitInterval → unitInterval := fun t => projIcc 0 1 z1 (2 * t - 1)
  have hu : Continuous u := continuous_projIcc.comp (by fun_prop)
  have hv : Continuous v := continuous_projIcc.comp (by fun_prop)
  have k1 := hH.reparam hu
  have k2 := hH'.reparam hv
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then H (u t) else H' (v t), ⟨?_, ?_, fun hg t => ?_⟩, ?_, ?_⟩
  · have : Continuous fun p : unitInterval × OnePoint Coordinates =>
        if (p.1 : ℝ) ≤ 1 / 2 then (H (u p.1)).extend p.2 else (H' (v p.1)).extend p.2 := by
      refine Continuous.if_le k1.family k2.family (by fun_prop) continuous_const fun p hp => ?_
      have e1 : u p.1 = 1 := by simp [u, hp]
      have e2 : v p.1 = 0 := by simp [v, hp]
      rw [e1, e2, h1, h0']
    refine this.congr fun p => ?_
    change _ = (if (p.1 : ℝ) ≤ 1 / 2 then H (u p.1) else H' (v p.1)).extend p.2
    split_ifs <;> rfl
  · obtain ⟨P, N, hd, hP⟩ := k1.commonLevel k2
    refine ⟨P, N, hd, fun t => ?_⟩
    split_ifs
    exacts [(hP t).1, (hP t).2]
  · split_ifs
    exacts [hH.equivariant hg _, hH'.equivariant hg _]
  · simp [u, h0]
  · norm_num [v, h1']

end ComplementaryLemmas.EquivariantStems
