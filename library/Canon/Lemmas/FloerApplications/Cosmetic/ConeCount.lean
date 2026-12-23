/-
The killed count of the cone of a class of a surgery of opposite slope, degree by degree.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.HatPieces

/-!
# The hat homology of a cone, degree by degree

Suppose that `v̂ₜ` vanishes exactly for `t < 0`, `ĥₜ` exactly for `0 < t`, and `v̂₀ = ĥ₀`.  The
classes of degree `x` of the hat homology of a cone are then the reduced classes of degree
`x - coneShift n` at each label `n` and one class more at the bottom of the tower: in degree `0`
when the labels grow, and one less than the shift of the label one when they decrease.

This is the degree formula that replaces the surgery formula for immersed curves in Hanselman's
argument; it is read from the hat cone of Ozsváth and Szabó.

## Main results

* `FarFloer.Cosmetic.killedCount_increasing`, `FarFloer.Cosmetic.killedCount_decreasing`.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis Module

namespace FarFloer.Cosmetic

open KnotFloer KnotFloer.SurgeryFormula KnotFloer.PlusCone KnotFloer.HatCone

variable {G : Type*} {C : KnotComplex G} (hcol : HasSphereColumn C) {hC : HasFlipEquivalence C}
  {s : ℤ → ℤ} {x : ℤ}

variable (hC s x) in
/-- The killed cycles of degree `x` of a cone. -/
abbrev coneCycles : Submodule (ZMod 2) (ConeBasis C s →₀ ZMod 2) :=
  killedCycles (coneU C s) (coneDifferential C hC s 1) (coneGrading C s 1) x

variable (hC s x) in
/-- The hat homology of degree `x` of a cone. -/
abbrev coneClasses : Type _ :=
  killedClasses (coneU C s) (coneDifferential C hC s 1) (coneGrading C s 1) x

/-- The killed count of a cone counts its hat homology. -/
theorem killedCount_cone :
    killedCount (coneHomologyDegree C hC s 1) x = Nat.card (coneClasses hC s x) := by
  refine killedCount_homologyPiece ?_ x
  rw [← shiftGrading_coneShift C s 1 zero_le_one]
  exact isPlusComplex_cone hC fun n => coneShift_succ (s := s) (n := n)

variable (hC s x) in
/-- The class at the label `n` of a killed cycle of a cone. -/
def classAt (n : ℤ) : coneCycles hC s x →ₗ[ZMod 2] hatSpace C (s n) :=
  homologyMk _ ∘ₗ
    (((readA C s n ∘ₗ (coneCycles hC s x).subtype).codRestrict (LinearMap.ker (aTower C (s n)).U)
      fun z => (killed_readA (hC := hC) (mem_killedCycles.1 z.2).2.1
        (mem_killedCycles.1 z.2).2.2 n).1).codRestrict
      (LinearMap.ker (killedPart (aTower C (s n)).commute))
      fun z => Subtype.ext (killed_readA (hC := hC) (mem_killedCycles.1 z.2).2.1
        (mem_killedCycles.1 z.2).2.2 n).2)

/-- It is the class of the component at that label. -/
theorem classAt_apply (n : ℤ) (z : coneCycles hC s x) :
    ∃ hU hd, classAt hC s x n z = hatClass (readA C s n z.1) hU hd :=
  have h := killed_readA (hC := hC) (mem_killedCycles.1 z.2).2.1 (mem_killedCycles.1 z.2).2.2 n
  ⟨h.1, h.2, rfl⟩

/-- It has the degree of the component. -/
theorem classAt_mem_hatPiece (n : ℤ) (z : coneCycles hC s x) :
    classAt hC s x n z ∈ hatPiece C (s n) (x - coneShift s 1 n) := by
  obtain ⟨hU, hd, e⟩ := classAt_apply n z
  exact mem_hatPiece.2 ⟨_, readA_mem_deg n (mem_killedCycles.1 z.2).1, hU, hd, e.symm⟩

/-- The values at two neighbouring labels cancel. -/
theorem vHat_add_hHat_classAt (m : ℤ) (z : coneCycles hC s x) :
    vHat hcol (s (m + 1)) (classAt hC s x (m + 1) z) +
      hHat hcol hC (s m) (classAt hC s x m z) = 0 := by
  obtain ⟨hU, hd, e⟩ := classAt_apply (m + 1) z
  obtain ⟨hU', hd', e'⟩ := classAt_apply m z
  rw [e, e', vHat_hatClass, hHat_hatClass]
  exact value_add_value hcol (mem_killedCycles.1 z.2).2.2 m

/-- The classes of a boundary vanish. -/
theorem classAt_eq_zero_of_mem {z : coneCycles hC s x} (h : z.1 ∈ killedBoundaries hC s) (n : ℤ) :
    classAt hC s x n z = 0 := by
  obtain ⟨hU, hd, e⟩ := classAt_apply n z
  obtain ⟨u, hu, hdu⟩ := h
  rw [e]
  refine hatClass_eq_zero.2 ⟨readA C s n u, ?_, ?_⟩
  · rw [← readA_U, show coneU C s u = 0 from hu, map_zero]
  · rw [← readA_differential (hC := hC), hdu]

variable (hC s x) in
/-- The classes at the labels of a finite set. -/
def classMap (I : Finset ℤ) :
    coneClasses hC s x →ₗ[ZMod 2] ((n : I) → (hatSpace C (s n) : Type _)) :=
  Submodule.liftQ _ (LinearMap.pi fun n : I => classAt hC s x n)
    fun _ hz => LinearMap.mem_ker.2 (funext fun n => classAt_eq_zero_of_mem hz n)

/-- Its components. -/
theorem classMap_mk (I : Finset ℤ) (z : coneCycles hC s x) (n : I) :
    classMap hC s x I (Submodule.Quotient.mk z) n = classAt hC s x n z :=
  rfl

/-- **Cycles with given classes.**  Classes of the right degrees at finitely many labels, whose
values at neighbouring labels cancel, are those of a killed cycle of the cone. -/
theorem exists_coneCycle_of_classes (S : Finset ℤ) (a : ∀ n, hatSpace C (s n))
    (ha : ∀ n, a n ∈ hatPiece C (s n) (x - coneShift s 1 n)) (hS : ∀ n ∉ S, a n = 0)
    (hval : ∀ m, vHat hcol (s (m + 1)) (a (m + 1)) + hHat hcol hC (s m) (a m) = 0) :
    ∃ z : coneCycles hC s x, ∀ n, classAt hC s x n z = a n := by
  classical
  choose y₀ hy₀ hU₀ hd₀ hya₀ using fun n => mem_hatPiece.1 (ha n)
  let y : ∀ n, (aComplex C (s n)).Chain := fun n => if n ∈ S then y₀ n else 0
  have hy : ∀ n, y n ∈ (aTower C (s n)).deg (x - coneShift s 1 n) := fun n => by
    simp only [y]; split_ifs
    exacts [hy₀ n, zero_mem _]
  have hyU : ∀ n, (aTower C (s n)).U (y n) = 0 := fun n => by
    simp only [y]; split_ifs
    exacts [hU₀ n, map_zero _]
  have hyd : ∀ n, (aTower C (s n)).d (y n) = 0 := fun n => by
    simp only [y]; split_ifs
    exacts [hd₀ n, map_zero _]
  have hya : ∀ n, hatClass (y n) (hyU n) (hyd n) = a n := fun n => by
    by_cases hn : n ∈ S
    · rw [← hya₀ n]; simp only [y, if_pos hn]
    · rw [hS n hn]
      exact hatClass_eq_zero.2 ⟨0, map_zero _, by rw [map_zero]; simp only [y, if_neg hn]⟩
  set u := ∑ n ∈ S, coneInclA C s n (y n) with hu
  have huA : ∀ n, readA C s n u = y n := fun n => by
    rw [hu, map_sum]
    by_cases hn : n ∈ S
    · rw [Finset.sum_eq_single_of_mem n hn fun m _ hm => readA_inclA_ne hm _, readA_inclA]
    · rw [Finset.sum_eq_zero fun m hm => readA_inclA_ne (ne_of_mem_of_not_mem hm hn) _]
      simp only [y, if_neg hn]
  have hudeg : u ∈ coneDeg C s x :=
    sum_mem fun n _ => inclA_mem_deg n (hy n) (by ring)
  have huU : coneU C s u = 0 := by
    rw [hu, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [coneU_inclA, show (aComplex C (s n)).U (y n) = 0 from hyU n, map_zero]
  set e := coneDifferential C hC s 1 u with he
  have hedeg : e ∈ coneDeg C s (x - 1) := by
    have h := apply_mem_supported (isHomogeneous_coneDifferential hC s) hudeg
    rwa [← sub_eq_add_neg] at h
  have hed : coneDifferential C hC s 1 e = 0 := coneDifferential_coneDifferential C hC s 1 u
  have heU : coneU C s e = 0 := by
    rw [he, ← Module.End.mul_apply, (commute_coneU_coneDifferential C hC s 1).eq,
      Module.End.mul_apply, huU, map_zero]
  have heA : ∀ n, readA C s n e = 0 := fun n => by rw [he, readA_differential, huA, hyd]
  have hw : ∀ m, ∃ w ∈ (columnTower C).deg (x + 1 - coneShift s 1 m),
      (columnTower C).U w = 0 ∧ (columnTower C).d w = readB C s m e := by
    intro m
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hwU : (columnTower C).U (readB C s (m + 1) e) = 0 := by rw [← readB_U, heU, map_zero]
    have hwd : (columnTower C).d (readB C s (m + 1) e) = 0 := by
      have h := readB_differential hC m e
      rw [hed, map_zero, heA, heA, map_zero, map_zero, add_zero, add_zero] at h
      exact h.symm
    obtain ⟨w, hwu, hwe⟩ := exists_killed_eq hcol hwU hwd
    have h0 : columnValue hcol (readB C s (m + 1) e) = 0 := by
      rw [he, readB_differential, huA, huA, map_add, map_add, columnValue_d, zero_add,
        ← vHat_hatClass hcol _ (hyU _) (hyd _), ← hHat_hatClass hcol hC _ (hyU _) (hyd _),
        hya, hya]
      exact hval m
    rw [h0, zero_smul, zero_add] at hwe
    refine ⟨w.filter ((columnTower C).gr · = x + 1 - coneShift s 1 (m + 1)),
      filter_mem_degree w _, ?_, ?_⟩
    · rw [← filter_apply (columnTower C).U_hom, hwu, Finsupp.filter_zero]
    · rw [← filter_apply (columnTower C).d_hom, ← hwe]
      refine filter_eq_of_mem_supported ?_
      have h := readB_mem_deg (m + 1) hedeg
      rwa [show x - 1 + 1 - coneShift s 1 (m + 1) = x + 1 - coneShift s 1 (m + 1) + -1 by ring]
        at h
  choose w hwdeg hwU hwd using hw
  obtain ⟨T, -, hT⟩ := exists_labels e
  set v := ∑ m ∈ T, coneInclB C s m (w m) with hv
  have hev : coneDifferential C hC s 1 v = e := by
    rw [hv, map_sum]
    conv_rhs => rw [hT]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coneDifferential_inclB, heA, map_zero, zero_add]
    exact congrArg _ (hwd m)
  have hmem : u - v ∈ coneCycles hC s x := mem_killedCycles.2
    ⟨sub_mem hudeg (sum_mem fun m _ => inclB_mem_deg m (hwdeg m) (by ring)),
      by
        rw [map_sub, huU, zero_sub, neg_eq_zero, hv, map_sum]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [coneU_inclB, show (bComplex C).U (w m) = 0 from hwU m, map_zero],
      by rw [map_sub, hev, sub_self]⟩
  refine ⟨⟨u - v, hmem⟩, fun n => ?_⟩
  obtain ⟨h₁, h₂, hcls⟩ := classAt_apply n ⟨u - v, hmem⟩
  rw [hcls, ← hya n]
  congr 1
  rw [map_sub, huA, hv, map_sum, Finset.sum_eq_zero fun m _ => readA_inclB m n _, sub_zero]

/-- **Cycles without classes.**  A killed cycle whose classes vanish lies in every space that
holds the boundaries and the bottom classes of its degree. -/
theorem mem_of_classAt_eq_zero (z : coneCycles hC s x) (hz : ∀ n, classAt hC s x n z = 0)
    (S : Submodule (ZMod 2) (ConeBasis C s →₀ ZMod 2)) (hle : killedBoundaries hC s ≤ S)
    (hbot : ∀ m, coneShift s 1 m = x + 1 → coneInclB C s m hcol.choose ∈ S) : z.1 ∈ S := by
  classical
  obtain ⟨hdeg, hU, hd⟩ := mem_killedCycles.1 z.2
  have hy : ∀ n, ∃ y ∈ (aTower C (s n)).deg (x - coneShift s 1 n + 1),
      (aTower C (s n)).U y = 0 ∧ (aTower C (s n)).d y = readA C s n z.1 := fun n => by
    obtain ⟨hU', hd', e⟩ := classAt_apply n z
    obtain ⟨y, hyU, hyd⟩ := hatClass_eq_zero.1 (e.symm.trans (hz n))
    refine ⟨y.filter ((aTower C (s n)).gr · = x - coneShift s 1 n + 1), filter_mem_degree y _,
      ?_, ?_⟩
    · rw [← filter_apply (aTower C (s n)).U_hom, hyU, Finsupp.filter_zero]
    · rw [← filter_apply (aTower C (s n)).d_hom, hyd, add_neg_cancel_right]
      exact filter_eq_of_mem_supported (readA_mem_deg n hdeg)
  choose y hydeg hyU hyd using hy
  obtain ⟨T, hT, -⟩ := exists_labels z.1
  set u := ∑ n ∈ T, coneInclA C s n (y n) with hu
  have huU : coneU C s u = 0 := by
    rw [hu, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [coneU_inclA, show (aComplex C (s n)).U (y n) = 0 from hyU n, map_zero]
  have hudeg : u ∈ coneDeg C s (x + 1) := sum_mem fun n _ => inclA_mem_deg n (hydeg n) (by ring)
  set z' := z.1 - coneDifferential C hC s 1 u with hz'
  have hz'deg : z' ∈ coneDeg C s x := by
    have h := apply_mem_supported (isHomogeneous_coneDifferential hC s) hudeg
    rw [add_neg_cancel_right] at h
    exact sub_mem hdeg h
  have hz'U : coneU C s z' = 0 := by
    rw [hz', map_sub, hU, ← Module.End.mul_apply, (commute_coneU_coneDifferential C hC s 1).eq,
      Module.End.mul_apply, huU, map_zero, sub_zero]
  have hz'd : coneDifferential C hC s 1 z' = 0 := by
    rw [hz', map_sub, hd, coneDifferential_coneDifferential, sub_zero]
  have hz'A : ∀ n, readA C s n z' = 0 := fun n => by
    rw [hz', map_sub, readA_differential, hu, map_sum]
    by_cases hn : n ∈ T
    · rw [Finset.sum_eq_single_of_mem n hn fun m _ hm => readA_inclA_ne hm _, readA_inclA, hyd,
        sub_self]
    · rw [Finset.sum_eq_zero fun m hm => readA_inclA_ne (ne_of_mem_of_not_mem hm hn) _, map_zero,
        sub_zero, (hT n hn).1]
  have hz'S : z' ∈ S := by
    obtain ⟨T', -, hz''⟩ := exists_labels z'
    rw [hz'']
    refine sum_mem fun n _ => ?_
    rw [hz'A, map_zero, zero_add]
    have hwU : (columnTower C).U (readB C s n z') = 0 := by rw [← readB_U, hz'U, map_zero]
    have hwd : (columnTower C).d (readB C s n z') = 0 := by
      have h := readB_differential hC (n - 1) z'
      rw [hz'd, map_zero, hz'A, hz'A, map_zero, map_zero, add_zero, add_zero, sub_add_cancel] at h
      exact h.symm
    have h := hle (inclB_sub_mem hcol (hC := hC) (s := s) n hwU hwd)
    by_cases hv : columnValue hcol (readB C s n z') = 0
    · rwa [hv, zero_smul, sub_zero] at h
    · have hdeg' : x + 1 - coneShift s 1 n = 0 := by_contra fun hne =>
        hv (columnValue_eq_zero_of_deg hcol (readB_mem_deg n hz'deg) hwU hwd hne)
      have h' := add_mem h
        (Submodule.smul_mem _ (columnValue hcol (readB C s n z')) (hbot n (by omega)))
      rwa [sub_add_cancel] at h'
  have h := add_mem hz'S (hle (⟨u, huU, rfl⟩ : coneDifferential C hC s 1 u ∈ killedBoundaries hC s))
  rwa [hz', sub_add_cancel] at h

variable (hC s x) in
/-- The families of reduced classes at the labels of a finite set. -/
def redFamilies (I : Finset ℤ) : Submodule (ZMod 2) ((n : I) → (hatSpace C (s n) : Type _)) :=
  Submodule.pi Set.univ fun n : I => redPiece hcol hC (s n) (x - coneShift s 1 n)

/-- Their number. -/
theorem natCard_redFamilies (I : Finset ℤ) :
    Nat.card (redFamilies hcol hC s x I) =
      2 ^ ∑ n ∈ I, redDim hcol hC (s n) (x - coneShift s 1 n) := by
  let e : redFamilies hcol hC s x I ≃
      ((n : I) → redPiece hcol hC (s n) (x - coneShift s 1 n)) :=
    { toFun := fun a n => ⟨a.1 n, (Submodule.mem_pi.1 a.2) n (Set.mem_univ n)⟩
      invFun := fun a => ⟨fun n => (a n).1, Submodule.mem_pi.2 fun n _ => (a n).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_coe_sort I]
  exact Finset.prod_congr rfl fun n _ => natCard_redPiece hcol hC

/-- A family of reduced classes comes from a killed cycle whose classes are all reduced. -/
theorem exists_coneCycle_of_mem_redFamilies {I : Finset ℤ}
    {a : (n : I) → (hatSpace C (s n) : Type _)} (ha : a ∈ redFamilies hcol hC s x I) :
    ∃ z : coneCycles hC s x, (∀ n : I, classAt hC s x n z = a n) ∧
      ∀ n, classAt hC s x n z ∈ redPiece hcol hC (s n) (x - coneShift s 1 n) := by
  classical
  rw [redFamilies, Submodule.mem_pi] at ha
  let b : ∀ n, hatSpace C (s n) := fun n => if h : n ∈ I then a ⟨n, h⟩ else 0
  have hb : ∀ n, b n ∈ redPiece hcol hC (s n) (x - coneShift s 1 n) := fun n => by
    simp only [b]
    split_ifs with h
    exacts [ha ⟨n, h⟩ (Set.mem_univ _), zero_mem _]
  obtain ⟨z, hz⟩ := exists_coneCycle_of_classes hcol I b (fun n => (hb n).1)
    (fun n hn => by simp only [b, dif_neg hn]) fun m => by
      rw [LinearMap.mem_ker.1 (hb (m + 1)).2.1, LinearMap.mem_ker.1 (hb m).2.2, add_zero]
  exact ⟨z, fun n => by rw [hz]; simp only [b, dif_pos n.2], fun n => hz n ▸ hb n⟩

section Count

variable (hv : ∀ t, vHat hcol t = 0 ↔ t < 0) (hh : ∀ t, hHat hcol hC t = 0 ↔ 0 < t)
  (h0 : vHat hcol 0 = hHat hcol hC 0)
include hv hh h0

/-- Where `v̂` vanishes and the label is not negative, or `ĥ` and the label is not positive, the
other functional vanishes too. -/
theorem vHat_eq_hHat_of_eq_zero {t : ℤ} (a : hatSpace C t) :
    (0 ≤ t → vHat hcol t a = 0 → hHat hcol hC t a = 0) ∧
      (t ≤ 0 → hHat hcol hC t a = 0 → vHat hcol t a = 0) := by
  constructor <;> intro ht h
  · rcases ht.eq_or_lt with rfl | ht
    · rwa [← h0]
    · rw [(hh t).2 ht, LinearMap.zero_apply]
  · rcases ht.eq_or_lt with rfl | ht
    · rwa [h0]
    · rw [(hv t).2 ht, LinearMap.zero_apply]

/-- **Labels that grow.**  The killed count in degree `x` is `2` to the sum of the reduced
dimensions, and one more in degree zero. -/
theorem killedCount_increasing (hs : ∀ n, s n < 0 ↔ n < 0) (hmono : Monotone s)
    (hpos : ∃ n, 0 < s n) (I : Finset ℤ) (hI : ∀ n ∉ I, ∀ k, redDim hcol hC (s n) k = 0) :
    killedCount (coneHomologyDegree C hC s 1) x =
      2 ^ ((if x = 0 then 1 else 0) + ∑ n ∈ I, redDim hcol hC (s n) (x - coneShift s 1 n)) := by
  classical
  rw [killedCount_cone]
  have hsh0 : coneShift s 1 0 = 0 := by simp [coneShift]
  have hnn : ∀ n, 0 ≤ n → 0 ≤ s n := fun n hn => not_lt.1 fun h => by have := (hs n).1 h; omega
  -- the value of the tower
  let c : coneClasses hC s x →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ _ (vHat hcol (s 0) ∘ₗ classAt hC s x 0) fun z hz => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, classAt_eq_zero_of_mem hz, map_zero]
  have hc : ∀ z, c (Submodule.Quotient.mk z) = vHat hcol (s 0) (classAt hC s x 0 z) := fun _ => rfl
  have hred : ∀ z, c (Submodule.Quotient.mk z) = 0 →
      ∀ n, classAt hC s x n z ∈ redPiece hcol hC (s n) (x - coneShift s 1 n) := by
    intro z hz
    rw [hc] at hz
    have hup : ∀ n, 0 ≤ n → vHat hcol (s n) (classAt hC s x n z) = 0 := fun n hn => by
      induction n, hn using Int.leInduction with
      | base => exact hz
      | succ k hk ih =>
        have h := vHat_add_hHat_classAt hcol k z
        rwa [(vHat_eq_hHat_of_eq_zero hcol hv hh h0 _).1 (hnn k hk) ih, add_zero] at h
    intro n
    refine ⟨classAt_mem_hatPiece n z, ?_⟩
    rcases le_or_gt 0 n with hn | hn
    · exact ⟨hup n hn, (vHat_eq_hHat_of_eq_zero hcol hv hh h0 _).1 (hnn n hn) (hup n hn)⟩
    · have hlt := (hs n).2 hn
      refine ⟨LinearMap.mem_ker.2 (by rw [(hv _).2 hlt, LinearMap.zero_apply]), ?_⟩
      have h := vHat_add_hHat_classAt hcol n z
      have hv0 : vHat hcol (s (n + 1)) (classAt hC s x (n + 1) z) = 0 := by
        rcases lt_or_ge (n + 1) 0 with h' | h'
        · rw [(hv _).2 ((hs _).2 h'), LinearMap.zero_apply]
        · exact hup _ h'
      rwa [hv0, zero_add] at h
  -- every bottom class bounds
  have hbottom : ∀ m, coneInclB C s m hcol.choose ∈ killedBoundaries hC s := by
    intro m
    have hneg : ∀ n, n < 0 → coneInclB C s (n + 1) hcol.choose ∈ killedBoundaries hC s :=
      fun n hn => bottom_mem_of_vHat_eq_zero hcol
        (fun h => absurd ((hh _).1 h) (by have := (hs n).2 hn; omega)) ((hv _).2 ((hs n).2 hn))
    rcases le_or_gt m 0 with hm | hm
    · simpa using hneg (m - 1) (by omega)
    have h0m : (0 : ℤ) ≤ m := hm.le
    clear hm
    induction m, h0m using Int.leInduction with
    | base => simpa using hneg (-1) (by norm_num)
    | succ k hk ih =>
      rcases lt_or_ge 0 (s (k + 1)) with h | h
      · exact bottom_mem_of_hHat_eq_zero hcol (fun e => absurd ((hv _).1 e) (by omega))
          ((hh _).2 h)
      · have h2 : s k ≤ s (k + 1) := hmono (by omega)
        have h3 := hnn k hk
        refine bottom_succ_mem_of_eq hcol (fun e => absurd ((hv _).1 e) (by omega)) ?_ ih
        rw [show s k = 0 by omega]
        exact h0
  -- the kernel of the value is the families of reduced classes
  let Ψ := (classMap hC s x I).domRestrict (LinearMap.ker c)
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun ⟨q, hq⟩ hΨ => Subtype.ext ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    refine mem_of_classAt_eq_zero hcol z (fun n => ?_) _ le_rfl fun m _ => hbottom m
    by_cases hn : n ∈ I
    · exact congrFun hΨ ⟨n, hn⟩
    · exact (Submodule.mem_bot (ZMod 2)).1
        ((redDim_eq_zero_iff hcol hC).1 (hI n hn _) ▸ hred z hq n)
  have hrange : LinearMap.range Ψ = redFamilies hcol hC s x I := by
    refine le_antisymm ?_ fun a ha => ?_
    · rintro _ ⟨⟨q, hq⟩, rfl⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact Submodule.mem_pi.2 fun n _ => hred z hq n
    · obtain ⟨z, hz, hzred⟩ := exists_coneCycle_of_mem_redFamilies hcol ha
      exact ⟨⟨Submodule.Quotient.mk z, LinearMap.mem_ker.2 ((hc z).trans
        (LinearMap.mem_ker.1 (hzred 0).2.1))⟩, funext fun n => hz n⟩
  have hker : Nat.card (LinearMap.ker c) = Nat.card (redFamilies hcol hC s x I) :=
    Nat.card_congr ((LinearEquiv.ofInjective Ψ hinj).trans (LinearEquiv.ofEq _ _ hrange)).toEquiv
  -- the values
  have hcard : Nat.card (LinearMap.range c) = 2 ^ (if x = 0 then 1 else 0) := by
    split_ifs with hx
    · obtain ⟨n₁, hn₁⟩ := hpos
      obtain ⟨N, hN, hmin⟩ := Int.exists_least_of_bdd (P := fun n => 0 < s n)
        ⟨0, fun n hn => not_lt.1 fun h => by have := (hs n).2 h; omega⟩ ⟨n₁, hn₁⟩
      have hN0 : 0 ≤ N := not_lt.1 fun h => by have := (hs N).2 h; omega
      have hzero : ∀ n, 0 ≤ n → n < N → s n = 0 := fun n h1 h2 => by
        have := hnn n h1
        by_contra hne
        have := hmin n (by omega)
        omega
      have hsh : ∀ n, 0 ≤ n → n ≤ N → coneShift s 1 n = 0 := fun n hn => by
        induction n, hn using Int.leInduction with
        | base => exact fun _ => hsh0
        | succ k hk ih =>
          intro hk1
          rw [coneShift_succ, ih (by omega), hzero k hk (by omega)]
          rfl
      choose a ha hav using fun n (hn : 0 ≤ n) => exists_mem_hatPiece_vHat_eq_one hcol
        (t := s n) (fun e => absurd ((hv _).1 e) (not_lt.2 (hnn n hn)))
      obtain ⟨a', ha', hav'⟩ := exists_mem_hatPiece_hHat_eq_one hcol hC (t := s (-1))
        (fun e => absurd ((hh _).1 e) (by have := (hs (-1)).2 (by norm_num); omega))
      have hsm1 : coneShift s 1 (-1) = -(2 * s (-1)) := by
        have h := coneShift_succ (s := s) (n := -1)
        rw [show (-1 : ℤ) + 1 = 0 by norm_num, hsh0] at h
        omega
      let b : ∀ n, hatSpace C (s n) := fun n =>
        if h : 0 ≤ n ∧ n ≤ N then a n h.1 else if h' : n = -1 then h' ▸ a' else 0
      have hb : ∀ n, 0 ≤ n → n ≤ N → vHat hcol (s n) (b n) = 1 ∧
          b n ∈ hatPiece C (s n) 0 := fun n h1 h2 => by
        simp only [b, dif_pos (⟨h1, h2⟩ : 0 ≤ n ∧ n ≤ N)]
        exact ⟨hav n h1, ha n h1⟩
      have hb1 : b (-1) = a' := by
        simp only [b, dif_neg (show ¬ ((0 : ℤ) ≤ -1 ∧ -1 ≤ N) by omega), dif_pos]
      have hbz : ∀ n, n < -1 ∨ N < n → b n = 0 := fun n hn => by
        simp only [b, dif_neg (show ¬ (0 ≤ n ∧ n ≤ N) by omega),
          dif_neg (show ¬ n = -1 by omega)]
      obtain ⟨z, hz⟩ := exists_coneCycle_of_classes hcol (x := x) (hC := hC)
        (Finset.Icc (-1) N) b (fun n => by
          by_cases hn : 0 ≤ n ∧ n ≤ N
          · rw [hx, hsh n hn.1 hn.2, sub_zero]; exact (hb n hn.1 hn.2).2
          by_cases hn' : n = -1
          · subst hn'; rw [hb1, hx, hsm1, zero_sub, neg_neg]; exact ha'
          · rw [hbz n (by omega)]; exact zero_mem _)
        (fun n hn => hbz n (by rw [Finset.mem_Icc] at hn; omega))
        fun m => by
          rcases lt_trichotomy m (-1) with hm | rfl | hm
          · rw [hbz m (Or.inl hm), map_zero, add_zero]
            rw [(hv _).2 ((hs _).2 (by omega)), LinearMap.zero_apply]
          · rw [(hb (-1 + 1) (by omega) (by omega)).1, hb1, hav']
            rfl
          · rcases lt_trichotomy m N with hmN | rfl | hmN
            · rw [(hb (m + 1) (by omega) (by omega)).1]
              have h1 := (hb m (by omega) (by omega)).1
              have hh1 : hHat hcol hC (s m) (b m) = 1 := by
                have e : ∀ t, t = (0 : ℤ) → vHat hcol t = hHat hcol hC t := by
                  rintro t rfl; exact h0
                rw [← e _ (hzero m (by omega) hmN)]
                exact h1
              rw [hh1]
              rfl
            · rw [hbz (m + 1) (Or.inr (by omega)), map_zero, zero_add, (hh _).2 hN,
                LinearMap.zero_apply]
            · rw [hbz (m + 1) (Or.inr (by omega)), hbz m (Or.inr hmN), map_zero, map_zero,
                add_zero]
      have hsurj : Function.Surjective c := fun r =>
        ⟨r • Submodule.Quotient.mk z, by
          rw [map_smul, hc, hz, (hb 0 le_rfl hN0).1, smul_eq_mul, mul_one]⟩
      rw [LinearMap.range_eq_top.2 hsurj, pow_one]
      exact (Nat.card_congr Submodule.topEquiv.toEquiv).trans (Nat.card_zmod 2)
    · have hzero : c = 0 := LinearMap.ext fun q => by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [hc, LinearMap.zero_apply]
        exact vHat_eq_zero_of_mem_hatPiece hcol (classAt_mem_hatPiece 0 z) (by omega)
      rw [hzero, LinearMap.range_zero, pow_zero]
      exact Nat.card_unique
  rw [(LinearMap.ker c).card_eq_card_quotient_mul_card,
    Nat.card_congr c.quotKerEquivRange.toEquiv, hker, hcard, natCard_redFamilies, pow_add,
    mul_comm]

/-- **Labels that decrease.**  The killed count in degree `x` is `2` to the sum of the reduced
dimensions, and one more in the degree one less than the shift of the label one. -/
theorem killedCount_decreasing (hs : ∀ n, s n < 0 ↔ 1 ≤ n) (hanti : Antitone s)
    (I : Finset ℤ) (hI : ∀ n ∉ I, ∀ k, redDim hcol hC (s n) k = 0) :
    killedCount (coneHomologyDegree C hC s 1) x =
      2 ^ ((if x = coneShift s 1 1 - 1 then 1 else 0) +
        ∑ n ∈ I, redDim hcol hC (s n) (x - coneShift s 1 n)) := by
  classical
  rw [killedCount_cone]
  have hsh0 : coneShift s 1 0 = 0 := by simp [coneShift]
  have hsh1 : coneShift s 1 1 = 2 * s 0 := by
    have h := coneShift_succ (s := s) (n := 0)
    rwa [zero_add, hsh0, zero_add] at h
  have hnn : ∀ n ≤ 0, 0 ≤ s n := fun n hn => not_lt.1 fun h => by have := (hs n).1 h; omega
  -- values that cancel at the labels up to zero vanish there
  have hdown : ∀ (f g : ℤ → ZMod 2) (L : ℤ), (∀ n < L, g n = 0) →
      (∀ n ≤ 0, f n = 0 → g n = 0) → (∀ m < 0, f (m + 1) + g m = 0) → ∀ n ≤ 0, g n = 0 := by
    intro f g L hL hfg hcancel n hn
    rcases lt_or_ge n L with h | h
    · exact hL n h
    induction n, h using Int.leInduction with
    | base =>
      refine hfg L hn ?_
      have h := hcancel (L - 1) (by omega)
      rwa [sub_add_cancel, hL (L - 1) (by omega), add_zero] at h
    | succ k _ ih =>
      refine hfg _ hn ?_
      have h := hcancel k (by omega)
      rwa [ih (by omega), add_zero] at h
  have hred : ∀ z : coneCycles hC s x, ∀ n,
      classAt hC s x n z ∈ redPiece hcol hC (s n) (x - coneShift s 1 n) := by
    intro z
    obtain ⟨S, hS, -⟩ := exists_labels z.1
    have hout : ∀ n ∉ S, classAt hC s x n z = 0 := fun n hn => by
      obtain ⟨hU, hd, e⟩ := classAt_apply n z
      rw [e]
      exact hatClass_eq_zero.2 ⟨0, map_zero _, by rw [map_zero, (hS n hn).1]⟩
    obtain ⟨L, hL⟩ := S.bddBelow
    have hg : ∀ n ≤ 0, hHat hcol hC (s n) (classAt hC s x n z) = 0 :=
      hdown (fun n => vHat hcol (s n) (classAt hC s x n z))
        (fun n => hHat hcol hC (s n) (classAt hC s x n z)) L
        (fun n hn => by rw [hout n fun hmem => absurd (hL hmem) (not_le.2 hn), map_zero])
        (fun n hn => (vHat_eq_hHat_of_eq_zero hcol hv hh h0 _).1 (hnn n hn))
        fun m _ => vHat_add_hHat_classAt hcol m z
    intro n
    refine ⟨classAt_mem_hatPiece n z, ?_⟩
    rcases le_or_gt n 0 with hn | hn
    · refine ⟨?_, hg n hn⟩
      have h := vHat_add_hHat_classAt hcol (n - 1) z
      rw [hg (n - 1) (by omega), add_zero] at h
      rwa [sub_add_cancel] at h
    · refine ⟨LinearMap.mem_ker.2 (by rw [(hv _).2 ((hs n).2 hn), LinearMap.zero_apply]), ?_⟩
      have h := vHat_add_hHat_classAt hcol n z
      rwa [(hv _).2 ((hs _).2 (by omega)), LinearMap.zero_apply, zero_add] at h
  -- every bottom class of the degree of the last one is homologous to it or bounds
  set e₁ := coneInclB C s 1 hcol.choose with he₁
  have hbottom : ∀ m, coneInclB C s m hcol.choose ∈ killedBoundaries hC s ∨
      (coneInclB C s m hcol.choose - e₁ ∈ killedBoundaries hC s ∧
        coneShift s 1 m = coneShift s 1 1) := by
    have hdown' : ∀ m ≤ 1, coneInclB C s m hcol.choose ∈ killedBoundaries hC s ∨
        (coneInclB C s m hcol.choose - e₁ ∈ killedBoundaries hC s ∧
          coneShift s 1 m = coneShift s 1 1 ∧ ∀ n, m ≤ n → n ≤ 0 → s n = 0) := by
      intro m hm
      induction m, hm using Int.leInductionDown with
      | base => exact Or.inr ⟨by rw [he₁, sub_self]; exact zero_mem _, rfl, fun n h1 h2 => by omega⟩
      | pred m hm ih =>
        rcases lt_or_eq_of_le (hnn (m - 1) (by omega)) with h | h
        · exact Or.inl (bottom_mem_of_hHat_eq_zero hcol
            (fun e => absurd ((hv _).1 e) (by omega)) ((hh _).2 h))
        have hzero : ∀ n, m - 1 ≤ n → n ≤ 0 → s n = 0 := fun n h1 h2 => by
          have := hanti h1
          have := hnn n h2
          omega
        obtain ⟨x₁, hU, hd, hx₁⟩ := exists_hatClass_eq_one (φ := vHat hcol (s (m - 1)))
          (fun e => absurd ((hv _).1 e) (by omega))
        have h2 := value_mem hcol (hC := hC) (m - 1) (hatClass x₁ hU hd)
        have e : ∀ t, t = (0 : ℤ) → vHat hcol t = hHat hcol hC t := by rintro t rfl; exact h0
        rw [← e _ h.symm, hx₁, one_smul, one_smul, sub_add_cancel] at h2
        have hshm : coneShift s 1 m = coneShift s 1 (m - 1) := by
          have h4 := coneShift_succ (s := s) (n := m - 1)
          rw [sub_add_cancel, ← h] at h4
          omega
        rcases ih with h3 | ⟨h3, h4, -⟩
        · exact Or.inl (by simpa using sub_mem h2 h3)
        · refine Or.inr ⟨?_, hshm.symm.trans h4, hzero⟩
          have := sub_mem h2 h3
          rwa [show coneInclB C s (m - 1) hcol.choose + coneInclB C s m hcol.choose -
              (coneInclB C s m hcol.choose - e₁) =
            coneInclB C s (m - 1) hcol.choose + e₁ by abel,
            ← ZModModule.sub_eq_add] at this
    intro m
    rcases le_or_gt m 1 with hm | hm
    · exact (hdown' m hm).imp_right fun h => ⟨h.1, h.2.1⟩
    · have hlt : s (m - 1) < 0 := (hs _).2 (by omega)
      have h := bottom_mem_of_vHat_eq_zero hcol (n := m - 1) (hC := hC)
        (fun e => absurd ((hh _).1 e) (by omega)) ((hv _).2 hlt)
      exact Or.inl (by simpa using h)
  have hne : e₁ ∉ killedBoundaries hC s := by
    rintro ⟨u, hu, hdu⟩
    replace hu : coneU C s u = 0 := hu
    have hcyc : ∀ n, (aTower C (s n)).d (readA C s n u) = 0 := fun n => by
      rw [← readA_differential (hC := hC), hdu, he₁, readA_inclB]
    have hUn : ∀ n, (aTower C (s n)).U (readA C s n u) = 0 := fun n => by
      rw [← readA_U, hu, map_zero]
    have hval : ∀ m, vHat hcol (s (m + 1)) (hatClass _ (hUn (m + 1)) (hcyc (m + 1))) +
        hHat hcol hC (s m) (hatClass _ (hUn m) (hcyc m)) =
        columnValue hcol (readB C s (m + 1) e₁) := fun m => by
      rw [vHat_hatClass, hHat_hatClass, ← hdu, readB_differential, map_add, map_add,
        columnValue_d, zero_add]
    have hval0 : ∀ m, m ≠ 0 → columnValue hcol (readB C s (m + 1) e₁) = 0 := fun m hm => by
      rw [he₁, readB_inclB_ne (by omega), map_zero]
    obtain ⟨S, hS, -⟩ := exists_labels u
    obtain ⟨L, hL⟩ := S.bddBelow
    have hg : ∀ n ≤ 0, hHat hcol hC (s n) (hatClass _ (hUn n) (hcyc n)) = 0 :=
      hdown (fun n => vHat hcol (s n) (hatClass _ (hUn n) (hcyc n)))
        (fun n => hHat hcol hC (s n) (hatClass _ (hUn n) (hcyc n))) L
        (fun n hn => by
          rw [hHat_hatClass, (hS n fun hmem => absurd (hL hmem) (not_le.2 hn)).1, map_zero,
            map_zero])
        (fun n hn => (vHat_eq_hHat_of_eq_zero hcol hv hh h0 _).1 (hnn n hn))
        fun m hm => (hval m).trans (hval0 m hm.ne)
    have h := hval 0
    rw [hg 0 le_rfl, add_zero, (hv _).2 ((hs _).2 (by omega)), LinearMap.zero_apply, he₁,
      zero_add, readB_inclB, columnValue_choose] at h
    exact zero_ne_one h
  -- the classes
  set Φ := classMap hC s x I with hΦ
  have hrange : LinearMap.range Φ = redFamilies hcol hC s x I := by
    refine le_antisymm ?_ fun a ha => ?_
    · rintro _ ⟨q, rfl⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact Submodule.mem_pi.2 fun n _ => hred z n
    · obtain ⟨z, hz, -⟩ := exists_coneCycle_of_mem_redFamilies hcol ha
      exact ⟨Submodule.Quotient.mk z, funext fun n => hz n⟩
  have hclass : ∀ z : coneCycles hC s x, Φ (Submodule.Quotient.mk z) = 0 →
      ∀ n, classAt hC s x n z = 0 := fun z hz n => by
    by_cases hn : n ∈ I
    · exact congrFun hz ⟨n, hn⟩
    · exact (Submodule.mem_bot (ZMod 2)).1
        ((redDim_eq_zero_iff hcol hC).1 (hI n hn _) ▸ hred z n)
  have hcard : Nat.card (LinearMap.ker Φ) =
      2 ^ (if x = coneShift s 1 1 - 1 then 1 else 0) := by
    split_ifs with hx
    · have hmem : e₁ ∈ coneCycles hC s x := mem_killedCycles.2
        ⟨inclB_mem_deg 1 hcol.choose_spec.mem_deg (by omega),
          by rw [he₁, coneU_inclB, show (bComplex C).U hcol.choose = 0 from hcol.choose_spec.U_eq,
            map_zero],
          by rw [he₁, coneDifferential_inclB,
            show (bComplex C).differential hcol.choose = 0 from hcol.choose_spec.d_eq, map_zero]⟩
      set q₁ : coneClasses hC s x := Submodule.Quotient.mk ⟨e₁, hmem⟩ with hq₁
      have hq₁ne : q₁ ≠ 0 := fun e => hne <| by
        have h := (Submodule.Quotient.mk_eq_zero _ (x := (⟨e₁, hmem⟩ : coneCycles hC s x))).1 e
        exact h
      have hspan : LinearMap.ker Φ = Submodule.span (ZMod 2) {q₁} := by
        refine le_antisymm (fun q hq => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
        · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          have h := mem_of_classAt_eq_zero hcol z (hclass z (LinearMap.mem_ker.1 hq))
            (killedBoundaries hC s ⊔ Submodule.span (ZMod 2) {e₁}) le_sup_left fun m _ => by
              rcases hbottom m with h | ⟨h, -⟩
              · exact Submodule.mem_sup_left h
              · exact sub_add_cancel (coneInclB C s m hcol.choose) e₁ ▸ add_mem
                  (Submodule.mem_sup_left h)
                  (Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₁))
          obtain ⟨b, hb, e', he', hbe⟩ := Submodule.mem_sup.1 h
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 he'
          refine Submodule.mem_span_singleton.2 ⟨r, ?_⟩
          rw [hq₁, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          show r • e₁ - z.1 ∈ killedBoundaries hC s
          rw [← hbe, sub_add_cancel_right]
          exact neg_mem hb
        · refine LinearMap.mem_ker.2 (funext fun n => ?_)
          obtain ⟨hU, hd, e⟩ := classAt_apply (x := x) (n : ℤ) (⟨e₁, hmem⟩ : coneCycles hC s x)
          rw [hq₁, hΦ, classMap_mk, e]
          exact hatClass_eq_zero.2 ⟨0, map_zero _, by rw [map_zero]; exact (readA_inclB 1 _ _).symm⟩
      rw [hspan, pow_one, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
        finrank_span_singleton hq₁ne, pow_one]
    · have hbot : LinearMap.ker Φ = ⊥ := (Submodule.eq_bot_iff _).2 fun q hq => by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        refine mem_of_classAt_eq_zero hcol z (hclass z (LinearMap.mem_ker.1 hq)) _ le_rfl
          fun m hm => ?_
        rcases hbottom m with h | ⟨-, h⟩
        · exact h
        · omega
      rw [hbot, pow_zero]
      exact Nat.card_unique
  rw [(LinearMap.ker Φ).card_eq_card_quotient_mul_card,
    Nat.card_congr Φ.quotKerEquivRange.toEquiv, hrange, hcard, natCard_redFamilies, pow_add]

end Count

end FarFloer.Cosmetic

end
