/-
The braids that move nothing on a sphere.
-/
import Canon.Lemmas.Braid.FullTwistAction
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetryMul
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.Lift

/-!
# Braids that move nothing on a sphere

On a sphere with punctures the point at infinity can be moved around while the punctures stay.  Seen
from this point the punctures then move like a braid.  It acts on the loops on the sphere like
conjugation by one of them.

## Main definitions

* `DefectTQFT.RTDefect.IsPush δ e`: the braid `δ` moves nothing on the sphere, but it turns the
  puncture `i` by `e i`.

## Main results

* `DefectTQFT.RTDefect.isPush_inv_mul`, `DefectTQFT.RTDefect.exists_isPush_inv_mul`: two braids that
  act in the same way on a sphere.
* `DefectTQFT.RTDefect.IsPush.induction`: these braids are made up of full twists of the strands on
  both sides of a circle.
-/

open Braid Garside Published3.closedBraidLongitude

noncomputable section

namespace DefectTQFT.RTDefect

variable {n : ℕ}

/-- The braid `δ` **moves nothing on the sphere**: on the loops on the sphere it acts like
conjugation by one of them, and the puncture `i` turns `e i` times. -/
def IsPush (δ : BraidGroup n) (e : Fin n → ℤ) : Prop :=
  BraidGroup.toPerm n δ = 1 ∧ ∃ v : FreeGroup (Fin n), ∀ i,
    (v * FreeGroup.of i ^ e i)⁻¹ * strand δ i ∈
      Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod}

/-- The classes of loops on the sphere. -/
abbrev sphereLoop (n : ℕ) : FreeGroup (Fin n) →*
    FreeGroup (Fin n) ⧸ Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod} :=
  QuotientGroup.mk' _

theorem isPush_iff {δ : BraidGroup n} {e : Fin n → ℤ} :
    IsPush δ e ↔ BraidGroup.toPerm n δ = 1 ∧
      ∃ v, ∀ i, sphereLoop n (strand δ i) = sphereLoop n (v * FreeGroup.of i ^ e i) := by
  simp only [IsPush, sphereLoop, QuotientGroup.coe_mk', eq_comm (b := QuotientGroup.mk (_ * _)),
    QuotientGroup.eq]

/-- Braids act on the loops on the sphere. -/
theorem sphereLoop_artinRepresentation (β : BraidGroup n) {x y : FreeGroup (Fin n)}
    (h : sphereLoop n x = sphereLoop n y) :
    sphereLoop n (artinRepresentation n β x) = sphereLoop n (artinRepresentation n β y) := by
  rw [sphereLoop, QuotientGroup.coe_mk', QuotientGroup.eq] at h ⊢
  simpa using artinRepresentation_mem_normalClosure β h

theorem artinRepresentation_of_strand (β : BraidGroup n) (i : Fin n) :
    artinRepresentation n β (FreeGroup.of i) =
      strand β i * FreeGroup.of (BraidGroup.toPerm n β i) * (strand β i)⁻¹ :=
  (existsUnique_isStrandLongitude β i).choose_spec.1.1

/-- The action on the loops on the sphere. -/
theorem sphereLoop_artinRepresentation_eq {δ : BraidGroup n} {e : Fin n → ℤ} {v : FreeGroup (Fin n)}
    (hδ : BraidGroup.toPerm n δ = 1)
    (h : ∀ i, sphereLoop n (strand δ i) = sphereLoop n (v * FreeGroup.of i ^ e i))
    (x : FreeGroup (Fin n)) :
    sphereLoop n (artinRepresentation n δ x) = sphereLoop n (v * x * v⁻¹) := by
  refine DFunLike.congr_fun (f := (sphereLoop n).comp (artinRepresentation n δ).toMonoidHom)
    (g := (sphereLoop n).comp (MulAut.conj v).toMonoidHom) (FreeGroup.ext_hom _ _ fun i => ?_) x
  change sphereLoop n (artinRepresentation n δ _) = sphereLoop n (v * _ * v⁻¹)
  rw [artinRepresentation_of_strand, hδ, map_mul, map_mul, map_inv, h, Equiv.Perm.one_apply]
  simp only [← map_mul, ← map_inv]
  congr 1
  group

theorem isPush_one : IsPush (1 : BraidGroup n) 0 :=
  ⟨map_one _, 1, fun i => by simp [strand_one]⟩

theorem strand_inv (β : BraidGroup n) (i : Fin n) :
    strand β⁻¹ (BraidGroup.toPerm n β i) = (artinRepresentation n β⁻¹ (strand β i))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← strand_mul, inv_mul_cancel, strand_one]

theorem IsPush.mul {δ δ' : BraidGroup n} {e e' : Fin n → ℤ} (h : IsPush δ e) (h' : IsPush δ' e') :
    IsPush (δ * δ') (e + e') := by
  obtain ⟨hδ, v, hv⟩ := isPush_iff.1 h
  obtain ⟨hδ', v', hv'⟩ := isPush_iff.1 h'
  refine isPush_iff.2 ⟨by rw [map_mul, hδ, hδ', one_mul], v * v', fun i => ?_⟩
  rw [strand_mul, map_mul, hδ', Equiv.Perm.one_apply, hv,
    sphereLoop_artinRepresentation δ (hv' i), sphereLoop_artinRepresentation_eq hδ hv, ← map_mul]
  congr 1
  rw [Pi.add_apply, add_comm, zpow_add]
  group

theorem IsPush.inv {δ : BraidGroup n} {e : Fin n → ℤ} (h : IsPush δ e) : IsPush δ⁻¹ (-e) := by
  obtain ⟨hδ, v, hv⟩ := isPush_iff.1 h
  refine isPush_iff.2 ⟨by rw [map_inv, hδ, inv_one], v⁻¹, fun i => ?_⟩
  have hi := strand_inv δ i
  have h₁ := sphereLoop_artinRepresentation_eq hδ hv (artinRepresentation n δ⁻¹ (strand δ i))
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, hv] at h₁
  rw [hδ, Equiv.Perm.one_apply] at hi
  rw [hi]
  simp only [map_mul, map_inv] at h₁ ⊢
  rw [mul_assoc, mul_right_inj, eq_mul_inv_iff_mul_eq] at h₁
  rw [← h₁]
  simp

/-- Braids whose strands keep their places carry these braids to such. -/
theorem IsPush.conj {δ γ : BraidGroup n} {e : Fin n → ℤ} (h : IsPush δ e)
    (hγ : BraidGroup.toPerm n γ = 1) : IsPush (γ * δ * γ⁻¹) e := by
  obtain ⟨hδ, v, hv⟩ := isPush_iff.1 h
  refine isPush_iff.2 ⟨by rw [map_mul, map_mul, hδ, hγ, map_inv, hγ]; simp,
    artinRepresentation n γ v, fun i => ?_⟩
  have hi := strand_inv γ i
  rw [hγ, Equiv.Perm.one_apply] at hi
  have hp : BraidGroup.toPerm n (δ * γ⁻¹) i = i := by rw [map_mul, hδ, map_inv, hγ]; simp
  rw [mul_assoc, strand_mul, hp, strand_mul, map_inv (BraidGroup.toPerm n), hγ, inv_one,
    Equiv.Perm.one_apply, hi, map_mul,
    sphereLoop_artinRepresentation γ (y := v * (artinRepresentation n γ⁻¹ (strand γ i))⁻¹ *
      FreeGroup.of i ^ e i), ← map_mul]
  · congr 1
    have hx : artinRepresentation n γ (artinRepresentation n γ⁻¹ (strand γ i)) = strand γ i := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [map_mul, map_mul, map_inv, hx, map_zpow, artinRepresentation_of_strand, hγ,
      Equiv.Perm.one_apply, ← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply]
    group
  · rw [map_mul, hv, sphereLoop_artinRepresentation_eq hδ hv, ← map_mul]
    congr 1
    group

/-- Two braids that act in the same way on a sphere, up to turns of the punctures. -/
theorem isPush_inv_mul {β β' : BraidGroup n} {e : Fin n → ℤ} {v : FreeGroup (Fin n)}
    (hβ : BraidGroup.toPerm n β = BraidGroup.toPerm n β')
    (h : ∀ i, (v * strand β' i * FreeGroup.of (BraidGroup.toPerm n β i) ^ e i)⁻¹ * strand β i ∈
      Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod}) :
    IsPush (β'⁻¹ * β) e := by
  refine isPush_iff.2 ⟨by rw [map_mul, map_inv, hβ, inv_mul_cancel], artinRepresentation n β'⁻¹ v,
    fun i => ?_⟩
  have hi := sphereLoop_artinRepresentation β'⁻¹ (QuotientGroup.eq.2 (h i)).symm
  have hx : artinRepresentation n β'⁻¹ (artinRepresentation n β' (FreeGroup.of i)) =
      FreeGroup.of i := by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  rw [strand_mul, map_mul, hi, hβ, strand_inv, ← map_mul]
  congr 1
  rw [← map_inv, ← map_mul, ← hx, ← map_zpow, ← map_mul, artinRepresentation_of_strand,
    ← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply]
  congr 1
  group

theorem exponent_ascRun (j : Fin n) (a k : ℕ) : exponent j (ascRun (letter n) a k) =
    Multiplicative.ofAdd (if a ≤ j ∧ j < a + k then 1 else 0) := by
  induction k with
  | zero => rw [if_neg (by omega)]; exact map_one _
  | succ k ih =>
    have hl : exponent j (letter n (a + k)) =
        Multiplicative.ofAdd (if a + k = j then 1 else 0) := by
      rw [letter]
      split_ifs with h₁ h₂ h₂
      · obtain rfl : (⟨a + k, h₁⟩ : Fin n) = j := Fin.ext h₂
        simp [exponent]
      · simp [exponent, Fin.ext_iff, h₂]
      · omega
      · exact map_one _
    rw [ascRun_succ, map_mul, ih, hl, ← ofAdd_add]
    congr 1
    split_ifs <;> omega

theorem ascRun_letter (n : ℕ) :
    ascRun (letter n) 0 n = ((List.finRange n).map FreeGroup.of).prod := by
  have h (k : ℕ) : ascRun (letter n) 0 k = ((List.range k).map (letter n)).prod := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ascRun_succ, ih, List.range_succ, List.map_append, List.prod_append]; simp
  rw [h, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 2
  exact funext letter_val

theorem strand_fullTwist {a k : ℕ} (h : a + k < n) (i : Fin n) :
    strand (fullTwist (BraidGroup.σNat n) a k) i =
      if a ≤ i ∧ i ≤ a + k then ascRun (letter n) a (k + 1) * (FreeGroup.of i)⁻¹ else 1 := by
  obtain ⟨h₁, h₂⟩ := artinRepresentation_fullTwist h
  refine strand_eq ?_
  rw [IsStrandLongitude, toPerm_fullTwist h, Equiv.Perm.one_apply, ← letter_val]
  split_ifs with hi
  · rw [h₁ i hi.1 hi.2]
    refine ⟨by group, ?_⟩
    rw [map_mul, exponent_ascRun, if_pos (by omega), letter_val, map_inv]
    simp [exponent]
  · exact ⟨by rw [h₂ i (by omega)]; simp, map_one _⟩

/-- The strands from `s` on make a full twist and the other ones make one back. -/
theorem isPush_twist {s : ℕ} (hs : s < n) :
    IsPush ((fullTwist (BraidGroup.σNat n) 0 (s - 1))⁻¹ *
      fullTwist (BraidGroup.σNat n) s (n - 1 - s)) fun i => if i < s then 1 else -1 := by
  have h₁ : s + (n - 1 - s) < n := by omega
  have h₂ : 0 + (s - 1) < n := by omega
  refine isPush_inv_mul (v := ascRun (letter n) s (n - s))
    (by rw [toPerm_fullTwist h₁, toPerm_fullTwist h₂]) fun i => ?_
  rw [toPerm_fullTwist h₁, Equiv.Perm.one_apply, strand_fullTwist h₁, strand_fullTwist h₂]
  by_cases hi : i < s
  · have hw : ascRun (letter n) 0 s * ascRun (letter n) s (n - s) ∈
        Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod} := by
      have h := ascRun_add (letter n) 0 s (n - s)
      rw [Nat.add_sub_cancel' hs.le, ascRun_letter, Nat.zero_add] at h
      exact Subgroup.subset_normalClosure h.symm
    rw [if_pos (by omega), if_pos hi, if_neg (by omega), Nat.sub_add_cancel (by omega)]
    convert Subgroup.normalClosure_normal.conj_mem _ (inv_mem hw) (ascRun (letter n) 0 s)⁻¹ using 1
    group
  · have h₃ : (if 0 ≤ i.val ∧ i ≤ 0 + (s - 1) then
        ascRun (letter n) 0 (s - 1 + 1) * (FreeGroup.of i)⁻¹ else 1) = 1 := by
      split_ifs
      · obtain rfl : s = 0 := by omega
        rw [← letter_val, show i.val = 0 by omega]
        simp [ascRun_succ]
      · rfl
    rw [h₃, if_neg hi, if_pos (by omega), show n - 1 - s + 1 = n - s by omega]
    simp

/-- The last strand goes once around the strand `k`. -/
theorem pureGen_eq_jucysMurphy (s : ℕ → BraidGroup n) (k d : ℕ) :
    Combing.pureGen s k d = jucysMurphy s k (d + 1) * (jucysMurphy s (k + 1) d)⁻¹ := by
  have h (d : ℕ) : Combing.descProd s (k + 1) d = descRun s (k + 1) d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Combing.descProd_succ, ih, descRun_succ]
  rw [Combing.pureGen_eq, h, jucysMurphy, jucysMurphy, descRun_succ', ascRun_succ']
  group

/-- Up to full twists of the strands on both sides of a circle the last strand is straight. -/
theorem exists_mul_inclSucc {m : ℕ} {K : Subgroup (BraidGroup (m + 1))}
    (conj : ∀ γ κ, BraidGroup.toPerm _ γ = 1 → κ ∈ K → γ * κ * γ⁻¹ ∈ K)
    (twist : ∀ s < m + 1, (fullTwist (BraidGroup.σNat (m + 1)) 0 (s - 1))⁻¹ *
      fullTwist (BraidGroup.σNat (m + 1)) s (m - s) ∈ K)
    {γ : BraidGroup (m + 1)} (hγ : BraidGroup.toPerm _ γ = 1) :
    ∃ κ ∈ K, ∃ δ : BraidGroup m, BraidGroup.toPerm m δ = 1 ∧ κ * BraidGroup.inclSucc m δ = γ := by
  let H : Subgroup (BraidGroup (m + 1)) :=
    { carrier := {γ | ∃ κ ∈ K, ∃ δ : BraidGroup m, BraidGroup.toPerm m δ = 1 ∧
        κ * BraidGroup.inclSucc m δ = γ}
      one_mem' := ⟨1, K.one_mem, 1, map_one _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨κ, hκ, δ, hδ, rfl⟩ ⟨κ', hκ', δ', hδ', rfl⟩
        refine ⟨_, K.mul_mem hκ (conj (BraidGroup.inclSucc m δ) _ ?_ hκ'), δ * δ',
          by simp [hδ, hδ'], by simp [mul_assoc]⟩
        exact PureBraidGroup.mem_iff.1
          ((Combing.inclSucc_mem_pure_iff δ).2 (PureBraidGroup.mem_iff.2 hδ))
      inv_mem' := by
        rintro _ ⟨κ, hκ, δ, hδ, rfl⟩
        refine ⟨_, conj (BraidGroup.inclSucc m δ⁻¹) _ ?_ (K.inv_mem hκ), δ⁻¹, by simp [hδ],
          by simp⟩
        exact PureBraidGroup.mem_iff.1
          ((Combing.inclSucc_mem_pure_iff δ⁻¹).2 (PureBraidGroup.mem_iff.2 (by simp [hδ]))) }
  have hT (a k : ℕ) (h : a + k < m) : fullTwist (BraidGroup.σNat (m + 1)) a k ∈ H :=
    ⟨1, K.one_mem, _, toPerm_fullTwist h, by rw [inclSucc_fullTwist h, one_mul]⟩
  have hT' (s : ℕ) (h : s ≤ m) : fullTwist (BraidGroup.σNat (m + 1)) s (m - s) ∈ H := by
    have h₁ : fullTwist (BraidGroup.σNat (m + 1)) 0 (s - 1) ∈ H := by
      rcases s with _ | s
      · rw [Nat.zero_sub, fullTwist_zero]
        exact H.one_mem
      · exact hT _ _ (by omega)
    have h₂ := H.mul_mem h₁ (show _ ∈ H from ⟨_, twist s (by omega), 1, map_one _, mul_one _⟩)
    rwa [mul_inv_cancel_left] at h₂
  have hy (s : ℕ) (h : s ≤ m) : jucysMurphy (BraidGroup.σNat (m + 1)) s (m - s) ∈ H := by
    obtain rfl | h := h.eq_or_lt
    · rw [Nat.sub_self]
      exact H.one_mem
    · have h₁ := hT' s h.le
      rw [show m - s = m - s - 1 + 1 by omega] at h₁ ⊢
      rw [(artinFamily_σNat (m + 1)).fullTwist_succ (by omega)] at h₁
      exact (H.mul_mem_cancel_left (hT _ _ (by omega))).1 h₁
  have hw (w : FreeGroup (Fin m)) : Combing.freeToBraid m w ∈ H := by
    induction w using FreeGroup.induction_on with
    | C1 => exact (map_one (Combing.freeToBraid m)).symm ▸ H.one_mem
    | of k =>
      have h₁ := H.mul_mem (hy k k.isLt.le) (H.inv_mem (hy (k + 1) k.isLt))
      rw [show m - k = m - (k + 1) + 1 by omega, ← pureGen_eq_jucysMurphy] at h₁
      exact (Combing.freeToBraid_of m k).symm ▸ h₁
    | inv_of k h => exact (map_inv (Combing.freeToBraid m) _).symm ▸ H.inv_mem h
    | mul x y hx hy => exact (map_mul (Combing.freeToBraid m) x y).symm ▸ H.mul_mem hx hy
  obtain ⟨x, rfl⟩ := Combing.exists_stabHom_eq (g := γ) (by rw [hγ, Equiv.Perm.one_apply])
  rw [Combing.stabHom_apply, map_mul, Combing.toPerm_freeToBraid, one_mul] at hγ
  obtain ⟨κ, hκ, δ, hδ, h⟩ := H.mul_mem (hw x.left) (show _ ∈ H from ⟨1, K.one_mem, x.right,
    PureBraidGroup.mem_iff.1 ((Combing.inclSucc_mem_pure_iff _).1 (PureBraidGroup.mem_iff.2 hγ)),
    one_mul _⟩)
  exact ⟨κ, hκ, δ, hδ, h.trans (Combing.stabHom_apply m x).symm⟩

theorem strand_inclSucc (β : BraidGroup n) (i : Fin n) :
    strand (BraidGroup.inclSucc n β) i.castSucc = FreeGroup.map Fin.castSucc (strand β i) := by
  refine strand_eq ?_
  rw [IsStrandLongitude, Combing.toPerm_inclSucc_castSucc, ← FreeGroup.map.of,
    artinRepresentation_inclSucc, artinRepresentation_of_strand]
  refine ⟨by simp, ?_⟩
  refine (DFunLike.congr_fun (f := (exponent _).comp (FreeGroup.map Fin.castSucc))
    (g := exponent _) (FreeGroup.ext_hom _ _ fun j => ?_) _).trans
      (existsUnique_isStrandLongitude β i).choose_spec.1.2
  simp [exponent, Pi.mulSingle_apply]

theorem strand_inclSucc_last (β : BraidGroup n) :
    strand (BraidGroup.inclSucc n β) (Fin.last n) = 1 :=
  strand_eq ⟨by rw [artinRepresentation_inclSucc_last, Combing.toPerm_inclSucc_last]; simp,
    map_one _⟩

/-- The loops on a sphere as words in the loops around all punctures but the last one. -/
def sphereWord (n : ℕ) : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Fin.lastCases (ascRun (letter n) 0 n)⁻¹ FreeGroup.of)

theorem sphereWord_last : sphereWord n (FreeGroup.of (Fin.last n)) = (ascRun (letter n) 0 n)⁻¹ := by
  simp [sphereWord]

theorem sphereWord_map (x : FreeGroup (Fin n)) : sphereWord n (FreeGroup.map Fin.castSucc x) = x :=
  DFunLike.congr_fun (f := (sphereWord n).comp (FreeGroup.map Fin.castSucc)) (g := .id _)
    (FreeGroup.ext_hom _ _ fun i => by simp [sphereWord]) x

theorem sphereWord_eq_iff {x y : FreeGroup (Fin (n + 1))} :
    sphereWord n x = sphereWord n y ↔ sphereLoop (n + 1) x = sphereLoop (n + 1) y := by
  have hl : letter (n + 1) n = FreeGroup.of (Fin.last n) := letter_val (Fin.last n)
  have hw : FreeGroup.map Fin.castSucc (ascRun (letter n) 0 n) = ascRun (letter (n + 1)) 0 n := by
    rw [map_ascRun]
    refine ascRun_congr fun i _ hi => ?_
    rw [← Fin.val_mk (show i < n by omega), letter_val, FreeGroup.map.of, ← letter_val]
    rfl
  constructor
  · intro h
    have e (x) : sphereLoop (n + 1) (FreeGroup.map Fin.castSucc (sphereWord n x)) =
        sphereLoop (n + 1) x := by
      refine DFunLike.congr_fun (f := (sphereLoop _).comp ((FreeGroup.map Fin.castSucc).comp
        (sphereWord n))) (FreeGroup.ext_hom _ _ (Fin.lastCases ?_ fun i => ?_)) x
      · change sphereLoop _ (FreeGroup.map _ (sphereWord n _)) = _
        rw [sphereWord_last, map_inv, hw, sphereLoop, QuotientGroup.coe_mk', QuotientGroup.eq,
          inv_inv, ← hl]
        refine Subgroup.subset_normalClosure ?_
        rw [← ascRun_letter, ascRun_succ, Nat.zero_add]
        rfl
      · change sphereLoop _ (FreeGroup.map _ (sphereWord n _)) = _
        rw [← FreeGroup.map.of, sphereWord_map]
    rw [← e x, h, e]
  · intro h
    have hN : Subgroup.normalClosure {((List.finRange (n + 1)).map FreeGroup.of).prod} ≤
        (sphereWord n).ker := by
      refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 ?_))
      rw [← ascRun_letter, ascRun_succ, map_mul, ← hw, sphereWord_map, Nat.zero_add, hl,
        sphereWord_last, mul_inv_cancel]
    have := MonoidHom.mem_ker.1 (hN (QuotientGroup.eq.1 h))
    rwa [map_mul, map_inv, inv_mul_eq_one] at this

/-- A loop around a puncture determines how it is reached, up to loops around this puncture. -/
theorem exists_zpow_of_conj {j : Fin n} {a b : FreeGroup (Fin n)}
    (h : sphereLoop n (a * FreeGroup.of j * a⁻¹) = sphereLoop n (b * FreeGroup.of j * b⁻¹)) :
    ∃ k : ℤ, sphereLoop n a = sphereLoop n (b * FreeGroup.of j ^ k) := by
  obtain _ | n := n
  · exact j.elim0
  have key (i : Fin n) {a b : FreeGroup (Fin (n + 1))}
      (h : sphereLoop _ (a * FreeGroup.of i.castSucc * a⁻¹) =
        sphereLoop _ (b * FreeGroup.of i.castSucc * b⁻¹)) :
      ∃ k : ℤ, sphereLoop _ a = sphereLoop _ (b * FreeGroup.of i.castSucc ^ k) := by
    rw [← sphereWord_eq_iff, ← FreeGroup.map.of, map_mul, map_mul, map_inv, sphereWord_map, map_mul,
      map_mul, map_inv, sphereWord_map] at h
    obtain ⟨k, hk⟩ := FreeGroup.exists_eq_mul_zpow_of_conj_eq h
    refine ⟨k, sphereWord_eq_iff.1 ?_⟩
    rw [hk, map_mul, map_zpow, ← FreeGroup.map.of, sphereWord_map]
  induction j using Fin.lastCases with
  | cast i => exact key i h
  | last =>
    obtain _ | n := n
    · exact ⟨0, sphereWord_eq_iff.1 (Subsingleton.elim _ _)⟩
    · have hσ := artinRepresentation_σNat_right (n := n + 2) (i := n) (by omega)
      rw [show letter _ (n + 1) = FreeGroup.of (Fin.last (n + 1)) from
          letter_val (Fin.last (n + 1)),
        show letter _ n = FreeGroup.of (Fin.last n).castSucc from
          letter_val (Fin.last n).castSucc] at hσ
      have h₁ := sphereLoop_artinRepresentation (BraidGroup.σNat (n + 2) n) h
      simp only [map_mul (artinRepresentation _ _), map_inv (artinRepresentation _ _), hσ] at h₁
      obtain ⟨k, hk⟩ := key (Fin.last n) h₁
      refine ⟨k, ?_⟩
      rw [← hσ, ← map_zpow, ← map_mul (artinRepresentation _ _)] at hk
      simpa only [map_inv (artinRepresentation _), MulAut.inv_apply_self] using
        sphereLoop_artinRepresentation (BraidGroup.σNat (n + 2) n)⁻¹ hk

/-- Two braids that act in the same way on a sphere, if the turns are only known at the punctures in
the set `s`. -/
theorem exists_isPush_inv_mul {β β' : BraidGroup n} {e : Fin n → ℤ} {v : FreeGroup (Fin n)}
    (hβ : BraidGroup.toPerm n β = BraidGroup.toPerm n β') {s : Set (Fin n)}
    (h : ∀ i ∈ s, (v * strand β' i * FreeGroup.of (BraidGroup.toPerm n β i) ^ e i)⁻¹ * strand β i ∈
      Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod})
    (h' : ∀ i ∉ s, (v * artinRepresentation n β' (FreeGroup.of i) * v⁻¹)⁻¹ *
      artinRepresentation n β (FreeGroup.of i) ∈
        Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod}) :
    ∃ e', (∀ i ∈ s, e' i = e i) ∧ IsPush (β'⁻¹ * β) e' := by
  classical
  have h₁ (i) : ∃ k : ℤ, (i ∈ s → k = e i) ∧
      (v * strand β' i * FreeGroup.of (BraidGroup.toPerm n β i) ^ k)⁻¹ * strand β i ∈
        Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod} := by
    by_cases hi : i ∈ s
    · exact ⟨e i, fun _ => rfl, h i hi⟩
    · have h₂ := h' i hi
      rw [artinRepresentation_of_strand, artinRepresentation_of_strand, ← hβ] at h₂
      obtain ⟨k, hk⟩ := exists_zpow_of_conj (a := strand β i) (b := v * strand β' i)
        (j := BraidGroup.toPerm n β i)
        ((QuotientGroup.eq.2 h₂).symm.trans (congrArg (sphereLoop n) (by group)))
      exact ⟨k, fun h => (hi h).elim, QuotientGroup.eq.1 hk.symm⟩
  choose e' he' h₂ using h₁
  exact ⟨e', he', isPush_inv_mul hβ h₂⟩

/-- If the last strand is straight, then the other ones make full twists. -/
theorem IsPush.eq_zpow {β : BraidGroup n} {e : Fin (n + 1) → ℤ}
    (h : IsPush (BraidGroup.inclSucc n β) e) (hβ : BraidGroup.toPerm n β = 1) :
    β = fullTwist (BraidGroup.σNat n) 0 (n - 1) ^ e (Fin.last n) ∧
      ∀ i, e (Fin.castSucc i) = -e (Fin.last n) := by
  obtain ⟨-, v, hv⟩ := isPush_iff.1 h
  have hv' (i : Fin (n + 1)) := sphereWord_eq_iff.2 (hv i)
  simp only [map_mul, map_zpow] at hv'
  have h₀ := hv' (Fin.last n)
  rw [strand_inclSucc_last, map_one, sphereWord_last, inv_zpow, eq_mul_inv_iff_mul_eq,
    one_mul] at h₀
  have hs (i : Fin n) : strand β i =
      ascRun (letter n) 0 n ^ e (Fin.last n) * FreeGroup.of i ^ e i.castSucc := by
    have := hv' i.castSucc
    rwa [strand_inclSucc, sphereWord_map, ← h₀, ← FreeGroup.map.of, sphereWord_map] at this
  refine ⟨FloerTheory.AbsoluteGrading.artinRepresentation_eq_iff.1 fun y => ?_, fun i => ?_⟩
  · have hT : artinRepresentation n (fullTwist (BraidGroup.σNat n) 0 (n - 1)) =
        MulAut.conj (ascRun (letter n) 0 n) := by
      refine MulEquiv.ext fun x => DFunLike.congr_fun (f := MulEquiv.toMonoidHom _)
        (g := MulEquiv.toMonoidHom _) (FreeGroup.ext_hom _ _ fun i => ?_) x
      have hi := i.isLt
      have h := (artinRepresentation_fullTwist (show 0 + (n - 1) < n by omega)).1 i
        (Nat.zero_le _) (by omega)
      rw [letter_val, Nat.sub_add_cancel (by omega)] at h
      exact h
    rw [map_zpow, hT, ← map_zpow]
    refine DFunLike.congr_fun (f := (artinRepresentation n β).toMonoidHom)
      (g := (MulAut.conj _).toMonoidHom) (FreeGroup.ext_hom _ _ fun i => ?_) y
    change artinRepresentation n β _ = _ * _ * _⁻¹
    rw [artinRepresentation_of_strand, hβ, hs, Equiv.Perm.one_apply]
    group
  · have := (existsUnique_isStrandLongitude β i).choose_spec.1.2
    change exponent _ (strand β i) = 1 at this
    rw [hs, hβ, Equiv.Perm.one_apply, map_mul, map_zpow, exponent_ascRun, if_pos (by omega),
      map_zpow] at this
    have h₁ : Multiplicative.ofAdd (e (Fin.last n) + e i.castSucc) = 1 := by
      rw [← this]
      simp [exponent, ← ofAdd_zsmul]
    have h₂ : e (Fin.last n) + e i.castSucc = 0 := h₁
    omega

/-- These braids are made up of full twists of the strands on both sides of a circle. -/
theorem IsPush.induction {P : BraidGroup n → (Fin n → ℤ) → Prop} (one : P 1 0)
    (mul : ∀ δ δ' e e', P δ e → P δ' e' → P (δ * δ') (e + e'))
    (inv : ∀ δ e, P δ e → P δ⁻¹ (-e))
    (conj : ∀ γ δ e, BraidGroup.toPerm n γ = 1 → P δ e → P (γ * δ * γ⁻¹) e)
    (twist : ∀ s < n, P ((fullTwist (BraidGroup.σNat n) 0 (s - 1))⁻¹ *
      fullTwist (BraidGroup.σNat n) s (n - 1 - s)) fun i => if i < s then 1 else -1)
    {δ : BraidGroup n} {e : Fin n → ℤ} (h : IsPush δ e) : P δ e := by
  match n with
  | 0 =>
    obtain rfl : δ = 1 := FloerTheory.AbsoluteGrading.artinRepresentation_eq_iff.1
      fun _ => Subsingleton.elim _ _
    rwa [Subsingleton.elim e 0]
  | m + 1 =>
    let K : Subgroup (BraidGroup (m + 1)) :=
      { carrier := {δ | ∃ e, IsPush δ e ∧ P δ e}
        one_mem' := ⟨0, isPush_one, one⟩
        mul_mem' := by
          rintro _ _ ⟨e, h, p⟩ ⟨e', h', p'⟩
          exact ⟨_, h.mul h', mul _ _ _ _ p p'⟩
        inv_mem' := by
          rintro _ ⟨e, h, p⟩
          exact ⟨_, h.inv, inv _ _ p⟩ }
    obtain ⟨κ, ⟨e₁, h₁, p₁⟩, γ, hγ, rfl⟩ := exists_mul_inclSucc (K := K)
      (fun γ κ hγ ⟨e, h, p⟩ => ⟨e, h.conj hγ, conj γ κ e hγ p⟩)
      (fun s hs => ⟨_, isPush_twist hs, twist s hs⟩) h.1
    have h₂ : IsPush (BraidGroup.inclSucc m γ) (-e₁ + e) := by simpa using h₁.inv.mul h
    suffices hp : P (BraidGroup.inclSucc m γ) (-e₁ + e) by simpa using mul _ _ _ _ p₁ hp
    generalize -e₁ + e = e₂ at h₂ ⊢
    obtain ⟨h₃, h₄⟩ := h₂.eq_zpow hγ
    have hz (δ : BraidGroup (m + 1)) (e : Fin (m + 1) → ℤ) (p : P δ e) (z : ℤ) :
        P (δ ^ z) (z • e) := by
      induction z with
      | zero => simpa using one
      | succ z ih =>
        rw [zpow_add_one, add_smul, one_smul]
        exact mul _ _ _ _ ih p
      | pred z ih =>
        rw [zpow_sub_one, sub_smul, one_smul, sub_eq_add_neg]
        exact mul _ _ _ _ ih (inv _ _ p)
    convert hz _ _ (twist m m.lt_succ_self) (-e₂ (Fin.last m)) using 1
    · rw [Nat.add_sub_cancel, Nat.sub_self, fullTwist_zero, mul_one, inv_zpow, zpow_neg, inv_inv,
        h₃, map_zpow]
      rcases m with _ | m
      · simp
      · rw [inclSucc_fullTwist (by omega)]
    · refine funext (Fin.lastCases ?_ fun i => ?_)
      · simp
      · simp [h₄]

end DefectTQFT.RTDefect

end
