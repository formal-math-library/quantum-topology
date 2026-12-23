/-
The homology of a hook degree by degree, and its part killed by both functionals.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.KilledCount
import Canon.Lemmas.KnotFloer.HatCone.ConeDegrees

/-!
# The pieces of the hat space of a label

The hat space of a label `t` is graded by the degree of `A⁺ₜ`.  The functional `v̂ₜ` sees only the
degree zero and `ĥₜ` only the degree `2 t`.  The common kernel of the two is therefore the sum of
its pieces, whose dimensions are `redDim`.

## Main definitions

* `FarFloer.Cosmetic.hatPiece`, `FarFloer.Cosmetic.redPiece`, `FarFloer.Cosmetic.redDim`.

## Main results

* `FarFloer.Cosmetic.exists_mem_hatPiece_vHat_eq_one`,
  `FarFloer.Cosmetic.exists_mem_hatPiece_hHat_eq_one`: where the functionals take the value one.
* `FarFloer.Cosmetic.exists_finset_sum_redDim`: the pieces fill the common kernel.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis Module

namespace FarFloer.Cosmetic

open KnotFloer KnotFloer.SurgeryFormula KnotFloer.PlusCone KnotFloer.HatCone

variable {G : Type*} {C : KnotComplex G}

variable (C) in
/-- The classes of degree `k` of the hook of `t`. -/
def hatPiece (t k : ℤ) : Submodule (ZMod 2) (hatSpace C t) :=
  (((aTower C t).deg k).comap ((LinearMap.ker (aTower C t).U).subtype ∘ₗ
    (LinearMap.ker (killedPart (aTower C t).commute)).subtype)).map (homologyMk _)

/-- A class has degree `k` when a killed cycle of that degree represents it. -/
theorem mem_hatPiece {t k : ℤ} {a : hatSpace C t} :
    a ∈ hatPiece C t k ↔ ∃ y ∈ (aTower C t).deg k, ∃ hU hd, hatClass y hU hd = a := by
  constructor
  · rintro ⟨⟨⟨y, hU⟩, hd⟩, hy, rfl⟩
    exact ⟨y, hy, hU, congrArg Subtype.val hd, rfl⟩
  · rintro ⟨y, hy, hU, hd, rfl⟩
    exact ⟨⟨⟨y, hU⟩, Subtype.ext hd⟩, hy, rfl⟩

/-- The part of one degree of a killed cycle is one. -/
theorem killed_filter {t k : ℤ} {y : (aComplex C t).Chain} (hU : (aTower C t).U y = 0)
    (hd : (aTower C t).d y = 0) :
    (aTower C t).U (y.filter ((aTower C t).gr · = k)) = 0 ∧
      (aTower C t).d (y.filter ((aTower C t).gr · = k)) = 0 := by
  classical
  exact ⟨by rw [← filter_apply (aTower C t).U_hom, hU, Finsupp.filter_zero],
    by rw [← filter_apply (aTower C t).d_hom, hd, Finsupp.filter_zero]⟩

/-- The class of a finite sum. -/
theorem hatClass_finsetSum {t : ℤ} {ι : Type*} (S : Finset ι) (y : ι → (aComplex C t).Chain)
    (hU : ∀ i, (aTower C t).U (y i) = 0) (hd : ∀ i, (aTower C t).d (y i) = 0) :
    ∑ i ∈ S, hatClass (y i) (hU i) (hd i) =
      hatClass (∑ i ∈ S, y i) (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hU i)
        (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hd i) := by
  let z : ι → LinearMap.ker (killedPart (aTower C t).commute) :=
    fun i => ⟨⟨y i, hU i⟩, Subtype.ext (hd i)⟩
  exact (map_sum (homologyMk _) z S).symm.trans
    (congrArg (homologyMk _) (Subtype.ext (Subtype.ext (by simp [z]))))

section Functional

variable (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C) {t k : ℤ}

/-- `v̂` sees only the degree zero. -/
theorem vHat_eq_zero_of_mem_hatPiece {a : hatSpace C t} (ha : a ∈ hatPiece C t k) (hk : k ≠ 0) :
    vHat hcol t a = 0 := by
  obtain ⟨y, hy, hU, hd, rfl⟩ := mem_hatPiece.1 ha
  rw [vHat_hatClass]
  refine columnValue_eq_zero_of_deg hcol
    (by simpa using apply_mem_supported isChainMap_vertical.hom hy) ?_ ?_ hk
  · rw [← isChainMap_vertical.map_U, hU, map_zero]
  · rw [← isChainMap_vertical.map_d, hd, map_zero]

/-- `ĥ` sees only the degree `2 t`. -/
theorem hHat_eq_zero_of_mem_hatPiece {a : hatSpace C t} (ha : a ∈ hatPiece C t k)
    (hk : k ≠ 2 * t) : hHat hcol hC t a = 0 := by
  obtain ⟨y, hy, hU, hd, rfl⟩ := mem_hatPiece.1 ha
  rw [hHat_hatClass]
  refine columnValue_eq_zero_of_deg hcol (e := k + -(2 * t))
    (apply_mem_supported (isChainMap_horizontal hC).hom hy) ?_ ?_ (by omega)
  · rw [← (isChainMap_horizontal hC).map_U, hU, map_zero]
  · rw [← (isChainMap_horizontal hC).map_d, hd, map_zero]

/-- A functional that sees only the degree `j` takes on a class the value of its part there. -/
theorem apply_hatClass_eq {φ : hatSpace C t →ₗ[ZMod 2] ZMod 2} {j : ℤ}
    (hφ : ∀ k, k ≠ j → ∀ a ∈ hatPiece C t k, φ a = 0) {y : (aComplex C t).Chain}
    (hU : (aTower C t).U y = 0) (hd : (aTower C t).d y = 0) :
    φ (hatClass y hU hd) = φ (hatClass (y.filter ((aTower C t).gr · = j))
      (killed_filter hU hd).1 (killed_filter hU hd).2) := by
  classical
  let K := insert j (y.support.image (aTower C t).gr)
  let f := fun i => y.filter ((aTower C t).gr · = i)
  have hsum : ∑ i ∈ K, f i = y := by
    rw [← Finset.sum_subset (Finset.subset_insert j _) (fun i _ hi => ?_)]
    · exact sum_filter_degree y
    · exact (filter_eq_zero_iff _ _).2 fun b hb => by_contra fun hne =>
        hi (Finset.mem_image.2 ⟨b, mem_support_iff.2 hne, hb⟩)
  have hval := congrArg φ (hatClass_finsetSum K f (fun _ => (killed_filter hU hd).1)
    fun _ => (killed_filter hU hd).2)
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_insert_self j _) fun i _ hi =>
    hφ i hi _ (mem_hatPiece.2 ⟨f i, filter_mem_degree y i, _, _, rfl⟩)] at hval
  simp only [hsum] at hval
  exact hval.symm

/-- Where `v̂` is not zero it is one on a class of degree zero. -/
theorem exists_mem_hatPiece_vHat_eq_one (h : vHat hcol t ≠ 0) :
    ∃ a ∈ hatPiece C t 0, vHat hcol t a = 1 := by
  obtain ⟨y, hU, hd, hy⟩ := exists_hatClass_eq_one h
  rw [apply_hatClass_eq (fun k hk a ha => vHat_eq_zero_of_mem_hatPiece hcol ha hk) hU hd] at hy
  exact ⟨_, mem_hatPiece.2 ⟨_, filter_mem_degree y 0, _, _, rfl⟩, hy⟩

/-- Where `ĥ` is not zero it is one on a class of degree `2 t`. -/
theorem exists_mem_hatPiece_hHat_eq_one (h : hHat hcol hC t ≠ 0) :
    ∃ a ∈ hatPiece C t (2 * t), hHat hcol hC t a = 1 := by
  obtain ⟨y, hU, hd, hy⟩ := exists_hatClass_eq_one h
  rw [apply_hatClass_eq (fun k hk a ha => hHat_eq_zero_of_mem_hatPiece hcol hC ha hk) hU hd] at hy
  exact ⟨_, mem_hatPiece.2 ⟨_, filter_mem_degree y _, _, _, rfl⟩, hy⟩

variable (t k) in
/-- The classes of degree `k` of the hook of `t` on which both functionals vanish. -/
def redPiece : Submodule (ZMod 2) (hatSpace C t) :=
  hatPiece C t k ⊓ (LinearMap.ker (vHat hcol t) ⊓ LinearMap.ker (hHat hcol hC t))

variable (t k) in
/-- The dimension of the piece of degree `k` of the common kernel of the two functionals. -/
def redDim : ℕ :=
  finrank (ZMod 2) (redPiece hcol hC t k)

/-- A piece has `2 ^ redDim` elements. -/
theorem natCard_redPiece : Nat.card (redPiece hcol hC t k) = 2 ^ redDim hcol hC t k :=
  Module.natCard_eq_pow_finrank.trans (by rw [Nat.card_zmod]; rfl)

/-- A piece is zero exactly when its dimension is. -/
theorem redDim_eq_zero_iff : redDim hcol hC t k = 0 ↔ redPiece hcol hC t k = ⊥ :=
  Submodule.finrank_eq_zero

/-- The classes outside finitely many degrees vanish. -/
theorem exists_finset_hatPiece_eq_bot (t : ℤ) :
    ∃ K : Finset ℤ, ∀ k ∉ K, hatPiece C t k = ⊥ := by
  have := C.finite_generator
  refine ⟨(Set.finite_range fun g => C.maslov g + 2 * -max 0 (C.alexander g - t)).toFinset,
    fun k hk => (Submodule.eq_bot_iff _).2 fun a ha => ?_⟩
  obtain ⟨y, hy, hU, hd, rfl⟩ := mem_hatPiece.1 ha
  refine hatClass_eq_zero.2 ⟨0, map_zero _, ?_⟩
  rw [map_zero]
  refine (Finsupp.ext fun p => by_contra fun hp => hk ?_).symm
  rw [Set.Finite.mem_toFinset]
  refine ⟨p.1.1, ?_⟩
  have h2 : infinityGrading C.maslov p.1 = k := hy (mem_support_iff.2 hp)
  simp only [infinityGrading, eq_neg_max_of_killed hU hp] at h2
  exact h2

/-- **The pieces fill the common kernel of the two functionals.** -/
theorem exists_finset_sum_redDim (t : ℤ) :
    ∃ K : Finset ℤ, (∀ k ∉ K, redDim hcol hC t k = 0) ∧ ∑ k ∈ K, redDim hcol hC t k =
      finrank (ZMod 2) ↥(LinearMap.ker (vHat hcol t) ⊓ LinearMap.ker (hHat hcol hC t)) := by
  classical
  obtain ⟨K, hK⟩ := exists_finset_hatPiece_eq_bot (C := C) t
  refine ⟨K, fun k hk => (redDim_eq_zero_iff hcol hC).2 ?_, ?_⟩
  · rw [redPiece, hK k hk, bot_inf_eq]
  let L : ((k : K) → redPiece hcol hC t k) →ₗ[ZMod 2]
      ↥(LinearMap.ker (vHat hcol t) ⊓ LinearMap.ker (hHat hcol hC t)) :=
    LinearMap.codRestrict _ (∑ k : K, (redPiece hcol hC t k).subtype ∘ₗ LinearMap.proj k)
      fun a => by
      rw [LinearMap.sum_apply]
      exact sum_mem fun k _ => (a k).2.2
  have hL : ∀ a, (L a).1 = ∑ k : K, (a k).1 := fun a => by
    simp [L, LinearMap.sum_apply]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun a ha => funext fun j => Subtype.ext ?_
    choose y hy hU hd hya using fun k : K => mem_hatPiece.1 (a k).2.1
    have h0 : hatClass (∑ k : K, y k) (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hU i)
        (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hd i) = 0 := by
      rw [← hatClass_finsetSum _ y hU hd, Finset.sum_congr rfl fun k _ => hya k, ← hL, ha]
      rfl
    obtain ⟨u, hu, hdu⟩ := hatClass_eq_zero.1 h0
    rw [← hya j]
    refine hatClass_eq_zero.2 ⟨u.filter ((aTower C t).gr · = (j : ℤ) + 1), ?_, ?_⟩
    · rw [← filter_apply (aTower C t).U_hom, hu, Finsupp.filter_zero]
    · rw [← filter_apply (aTower C t).d_hom, hdu, add_neg_cancel_right, filter_sum,
        Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => ?_]
      · exact filter_eq_of_mem_supported (hy j)
      · refine (filter_eq_zero_iff _ _).2 fun b hb => by_contra fun hne => hi (Subtype.ext ?_)
        exact (show (aTower C t).gr b = i from hy i (mem_support_iff.2 hne)).symm.trans hb
  have hsurj : Function.Surjective L := by
    rintro ⟨a, hav, hah⟩
    obtain ⟨x, hU, hd, rfl⟩ := exists_hatClass_eq a
    let f := fun i => x.filter ((aTower C t).gr · = i)
    let c := fun i => hatClass (f i) (killed_filter (k := i) hU hd).1
      (killed_filter (k := i) hU hd).2
    have hc : ∀ i, c i ∈ hatPiece C t i :=
      fun i => mem_hatPiece.2 ⟨f i, filter_mem_degree x i, _, _, rfl⟩
    have hcv : ∀ i, vHat hcol t (c i) = 0 := fun i => by
      rcases eq_or_ne i 0 with rfl | h
      · exact (apply_hatClass_eq (fun k hk a ha => vHat_eq_zero_of_mem_hatPiece hcol ha hk)
          hU hd).symm.trans hav
      · exact vHat_eq_zero_of_mem_hatPiece hcol (hc i) h
    have hch : ∀ i, hHat hcol hC t (c i) = 0 := fun i => by
      rcases eq_or_ne i (2 * t) with rfl | h
      · exact (apply_hatClass_eq (fun k hk a ha => hHat_eq_zero_of_mem_hatPiece hcol hC ha hk)
          hU hd).symm.trans hah
      · exact hHat_eq_zero_of_mem_hatPiece hcol hC (hc i) h
    refine ⟨fun k => ⟨c k, hc k, hcv k, hch k⟩, Subtype.ext ((hL _).trans ?_)⟩
    show ∑ k : K, c k = _
    rw [Finset.sum_coe_sort K c]
    calc ∑ i ∈ K, c i = ∑ i ∈ K ∪ x.support.image (aTower C t).gr, c i :=
          Finset.sum_subset Finset.subset_union_left fun i _ hi =>
            (Submodule.mem_bot (ZMod 2)).1 (hK i hi ▸ hc i)
      _ = ∑ i ∈ x.support.image (aTower C t).gr, c i :=
          (Finset.sum_subset Finset.subset_union_right fun i _ hi =>
            hatClass_eq_zero.2 ⟨0, map_zero _, by
              rw [map_zero]
              exact ((filter_eq_zero_iff _ _).2 fun b hb => by_contra fun hne =>
                hi (Finset.mem_image.2 ⟨b, mem_support_iff.2 hne, hb⟩)).symm⟩).symm
      _ = _ := by
          rw [hatClass_finsetSum]
          congr 1
          exact sum_filter_degree x
  rw [← (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_coe_sort K fun k => finrank (ZMod 2) (redPiece hcol hC t k)]
  rfl

end Functional

end FarFloer.Cosmetic

end
