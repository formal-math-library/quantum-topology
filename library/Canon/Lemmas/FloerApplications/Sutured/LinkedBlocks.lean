/-
Integral homologies that agree block by block with those of given lifts of one complex modulo two.
-/
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismModTwo
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Archimedean
import Mathlib.Tactic.LinearCombination

/-!
# Mixed lifts of a complex modulo two

Integral matrices on a finite set which have no entries between different fibres of a function,
square to zero and reduce to one matrix modulo two form a family of lifts.  If each block of a
lift is, up to signs of the basis, that of some lift whose homology is a group all of whose
subgroups are trivial or infinite cyclic, and at least one lift has that homology, then so has
the given lift: each block of such homology is determined by the homology modulo two.

## Main definitions

* `FarFloer.IsBlockedLift`: the lifts.

## Main results

* `FarFloer.IsBlockedLift.nonempty_homology_equiv`: a mixed lift has the common homology.
-/

open scoped DirectSum

noncomputable section

namespace FarFloer

/-- A change of the signs of the basis does not change the homology of a matrix. -/
theorem nonempty_equiv_cyclesModBoundaries_of_signs {G : Type*} [Finite G] (n n' : G → G → ℤ)
    (f : G → ℤˣ) (h : ∀ x y, n' x y = f x * f y * n x y) :
    Nonempty (CyclesModBoundaries
        (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (n x y)) ≃ₗ[ℤ]
      CyclesModBoundaries
        (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (n' x y))) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hf : ∀ x, (f x : ℤ) * f x = 1 := fun x => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  let φ : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun x => Finsupp.single x (f x : ℤ)
  have hφ : ∀ v z, φ v z = v z * f z := fun v z => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, Finsupp.add_apply, hv, hw, add_mul]
    | single x a => rcases eq_or_ne x z with rfl | hxz <;> simp [φ, *]
  have hφφ : ∀ v, φ (φ v) = v := fun v => Finsupp.ext fun z => by
    rw [hφ, hφ, mul_assoc, hf, mul_one]
  have hcomm : ∀ (a b : G → G → ℤ), (∀ x y, b x y = f x * f y * a x y) → ∀ v,
      φ (Finsupp.linearCombination ℤ (fun x => ∑ᶠ y, Finsupp.single y (a x y)) v) =
        Finsupp.linearCombination ℤ (fun x => ∑ᶠ y, Finsupp.single y (b x y)) (φ v) :=
    fun a b hab v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | single x c =>
        have hx : φ (Finsupp.single x c) = Finsupp.single x (c * f x) := by
          ext z
          rcases eq_or_ne x z with rfl | hxz <;> simp [*]
        ext z
        rw [hx, hφ]
        simp only [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
          finsum_single_apply, hab]
        linear_combination -(c * f z * a x z) * hf x
  have hn : ∀ x y, n x y = f x * f y * n' x y := fun x y => by
    rw [h]
    linear_combination -(n x y * (f y * f y)) * hf x - n x y * hf y
  refine ⟨LinearEquiv.ofLinearMap (cyclesMap φ (hcomm n n' h)) (cyclesMap φ (hcomm n' n hn))
    ?_ ?_⟩ <;>
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hφφ v))

/-- A group that embeds in one whose subgroups are trivial or infinite cyclic is itself trivial
or infinite cyclic. -/
theorem subsingleton_or_equiv_int_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : ∀ S : AddSubgroup A, Subsingleton S ∨ Nonempty (S ≃+ ℤ)) (f : B →+ A)
    (hf : Function.Injective f) : Subsingleton B ∨ Nonempty (B ≃+ ℤ) := by
  rcases hA f.range with h | ⟨⟨e⟩⟩
  · exact .inl ((AddMonoidHom.ofInjective hf).toEquiv.subsingleton_congr.2 h)
  · exact .inr ⟨(AddMonoidHom.ofInjective hf).trans e⟩

/-- Every subgroup of a trivial group or of the integers is trivial or infinite cyclic. -/
theorem subsingleton_or_equiv_int_of_addSubgroup {A : Type*} [AddCommGroup A]
    (hA : Subsingleton A ∨ Nonempty (A ≃+ ℤ)) (S : AddSubgroup A) :
    Subsingleton S ∨ Nonempty (S ≃+ ℤ) := by
  rcases hA with h | ⟨⟨e⟩⟩
  · exact .inl inferInstance
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic (S.map e.toAddMonoidHom)
  let i := S.equivMapOfInjective e.toAddMonoidHom e.injective
  rcases eq_or_ne a 0 with rfl | h0
  · refine .inl ⟨fun x y => i.injective (Subtype.ext ?_)⟩
    have : ∀ z : ↥(S.map e.toAddMonoidHom), (z : ℤ) = 0 := fun z => by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 (le_of_eq ha z.2)
      simpa using hk.symm
    rw [this, this]
  · have hmem : ∀ k : ℤ, k • a ∈ S.map e.toAddMonoidHom := fun k => by
      rw [ha]
      exact AddSubgroup.mem_closure_singleton.2 ⟨k, rfl⟩
    let m : ℤ →+ ↥(S.map e.toAddMonoidHom) :=
      AddMonoidHom.mk' (fun k => ⟨k • a, hmem k⟩) fun k l => Subtype.ext (add_zsmul a k l)
    refine .inr ⟨i.trans (AddEquiv.ofBijective m ⟨fun k l hkl => ?_, fun z => ?_⟩).symm⟩
    · exact mul_right_cancel₀ h0 (show k * a = l * a from congrArg Subtype.val hkl)
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 (le_of_eq ha z.2)
      exact ⟨k, Subtype.ext hk⟩

variable {G ι : Type*} [Finite G]

/-- An integral matrix without entries between different fibres of `c` that squares to zero and
reduces to `m` modulo two. -/
structure IsBlockedLift (c : G → ι) (m : G → G → ZMod 2) (n : G → G → ℤ) : Prop where
  /-- No entries between different fibres. -/
  eq_zero : ∀ x y, c x ≠ c y → n x y = 0
  /-- The reduction. -/
  cast_eq : ∀ x y, (n x y : ZMod 2) = m x y
  /-- The square is zero. -/
  sq_eq_zero : ∀ v, Finsupp.linearCombination ℤ (fun x => ∑ᶠ y, Finsupp.single y (n x y))
    (Finsupp.linearCombination ℤ (fun x => ∑ᶠ y, Finsupp.single y (n x y)) v) = 0

variable {c : G → ι} {m : G → G → ZMod 2} {n n' : G → G → ℤ}

/-- A block squares to zero. -/
theorem IsBlockedLift.block_sq_eq_zero (h : IsBlockedLift c m n) (s : ι)
    (v : {x // c x = s} →₀ ℤ) :
    Finsupp.linearCombination ℤ (fun x : {x // c x = s} =>
        ∑ᶠ y : {x // c x = s}, Finsupp.single y (n x y))
      (Finsupp.linearCombination ℤ (fun x : {x // c x = s} =>
        ∑ᶠ y : {x // c x = s}, Finsupp.single y (n x y)) v) = 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, add_zero]
  | single x a =>
    ext z
    have h1 := DFunLike.congr_fun (h.sq_eq_zero (Finsupp.single (x : G) a)) (z : G)
    simp only [Finsupp.linearCombination_single, map_smul, Finsupp.smul_apply, smul_eq_mul,
      finsum_eq_sum_of_fintype, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
    rw [← h1]
    congr 1
    rw [← Finset.sum_subtype (Finset.univ.filter fun y => c y = s) (by simp)
      fun y => n x y * n y z]
    exact Finset.sum_filter_of_ne fun y _ hy => by
      by_contra hc
      exact hy (by rw [h.eq_zero _ _ fun e => hc (e.symm.trans x.2), zero_mul])

/-- An infinite cyclic block has two classes modulo two. -/
theorem natCard_modTwo_of_equiv_int {G : Type*} {δ : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)}
    {ε : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} (hd : ∀ v, δ (δ v) = 0)
    (hr : ∀ v, Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) (δ v) =
      ε (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) v))
    (e : CyclesModBoundaries δ ≃+ ℤ) : Nat.card (CyclesModBoundaries ε) = 2 := by
  refine (natCard_cyclesModBoundaries_modTwo hd hr).trans ?_
  refine Eq.trans ?_
    (show (AddSubgroup.zmultiples (2 : ℤ)).index * 1 = 2 by simp [Int.index_zmultiples])
  congr 1
  · refine (AddSubgroup.index_map_equiv _ e).symm.trans ?_
    congr 1
    ext x
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, Int.mem_zmultiples_iff]
    refine ⟨?_, fun ⟨k, hk⟩ => ⟨2 • e.symm k, ⟨e.symm k, rfl⟩, by simp [hk]⟩⟩
    rintro ⟨-, ⟨y, rfl⟩, rfl⟩
    exact ⟨e y, by simp [two_mul, two_nsmul]⟩
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨0, smul_zero 2⟩, fun x => Subtype.ext (e.injective ?_)⟩
    have := congrArg e x.2
    rw [map_nsmul, map_zero, two_nsmul] at this
    rw [map_zero]
    omega

/-- **Blocks with trivial or infinite cyclic homology are determined modulo two.** -/
theorem IsBlockedLift.nonempty_block_equiv (h : IsBlockedLift c m n) (h' : IsBlockedLift c m n')
    (s : ι)
    (hn : Subsingleton (CyclesModBoundaries (Finsupp.linearCombination ℤ
          fun x : {x // c x = s} => ∑ᶠ y : {x // c x = s}, Finsupp.single y (n x y))) ∨
      Nonempty (CyclesModBoundaries (Finsupp.linearCombination ℤ
          fun x : {x // c x = s} => ∑ᶠ y : {x // c x = s}, Finsupp.single y (n x y)) ≃+ ℤ))
    (hn' : Subsingleton (CyclesModBoundaries (Finsupp.linearCombination ℤ
          fun x : {x // c x = s} => ∑ᶠ y : {x // c x = s}, Finsupp.single y (n' x y))) ∨
      Nonempty (CyclesModBoundaries (Finsupp.linearCombination ℤ
          fun x : {x // c x = s} => ∑ᶠ y : {x // c x = s}, Finsupp.single y (n' x y)) ≃+ ℤ)) :
    Nonempty (CyclesModBoundaries (Finsupp.linearCombination ℤ
        fun x : {x // c x = s} => ∑ᶠ y : {x // c x = s}, Finsupp.single y (n x y)) ≃+
      CyclesModBoundaries (Finsupp.linearCombination ℤ
        fun x : {x // c x = s} => ∑ᶠ y : {x // c x = s}, Finsupp.single y (n' x y))) := by
  classical
  let ε := Finsupp.linearCombination (ZMod 2) fun x : {x // c x = s} =>
    ∑ᶠ y : {x // c x = s}, Finsupp.single y (m x y)
  have key : ∀ {k : G → G → ℤ}, IsBlockedLift c m k →
      (Subsingleton (CyclesModBoundaries (Finsupp.linearCombination ℤ fun x : {x // c x = s} =>
          ∑ᶠ y : {x // c x = s}, Finsupp.single y (k x y))) →
        Nat.card (CyclesModBoundaries ε) = 1) ∧
      ((CyclesModBoundaries (Finsupp.linearCombination ℤ fun x : {x // c x = s} =>
          ∑ᶠ y : {x // c x = s}, Finsupp.single y (k x y)) ≃+ ℤ) →
        Nat.card (CyclesModBoundaries ε) = 2) := fun {k} hk => by
    have : Fintype {x // c x = s} := Fintype.ofFinite _
    refine ⟨fun hs => ?_, natCard_modTwo_of_equiv_int (hk.block_sq_eq_zero s) fun v => ?_⟩
    · have : Subsingleton (CyclesModBoundaries ε) :=
        subsingleton_cyclesModBoundaries_modTwo _ _ (fun x y => hk.cast_eq x.1 y.1)
          (hk.block_sq_eq_zero s) hs
      exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨0⟩⟩
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x a =>
      ext z
      simp [ε, Finsupp.linearCombination_single, finsum_single_apply, ← hk.cast_eq]
  rcases hn with hn | ⟨⟨e⟩⟩ <;> rcases hn' with hn' | ⟨⟨e'⟩⟩
  · exact ⟨AddEquiv.ofBijective (0 : CyclesModBoundaries _ →+ CyclesModBoundaries _)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  · exact absurd ((key h).1 hn) (by rw [(key h').2 e']; decide)
  · exact absurd ((key h').1 hn') (by rw [(key h).2 e]; decide)
  · exact ⟨e.trans e'.symm⟩

/-- **A mixed lift has the common homology** when all subgroups of that group are trivial or
infinite cyclic, some lift has it, and each block of the mixed lift is, up to signs of the
basis, that of a lift which has it. -/
theorem IsBlockedLift.nonempty_homology_equiv {A : Type*} [AddCommGroup A]
    (hA : Subsingleton A ∨ Nonempty (A ≃+ ℤ)) (h : IsBlockedLift c m n)
    (hlift : ∃ n₀, IsBlockedLift c m n₀ ∧ Nonempty (CyclesModBoundaries
      (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (n₀ x y)) ≃+ A))
    (hblock : ∀ x, ∃ n₁, IsBlockedLift c m n₁ ∧
      (∃ f : G → ℤˣ, ∀ y z, c y = c x → c z = c x → n₁ y z = f y * f z * n y z) ∧
      Nonempty (CyclesModBoundaries
        (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (n₁ x y)) ≃+ A)) :
    Nonempty (CyclesModBoundaries
      (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (n x y)) ≃+ A) := by
  classical
  obtain ⟨n₀, h₀, ⟨a₀⟩⟩ := hlift
  let H : (G → G → ℤ) → ι → Type _ := fun k s => CyclesModBoundaries
    (Finsupp.linearCombination ℤ fun x : {x // c x = s} =>
      ∑ᶠ y : {x // c x = s}, Finsupp.single y (k x y))
  have hsplit : ∀ {k}, IsBlockedLift c m k → Nonempty (CyclesModBoundaries
      (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (k x y)) ≃+ ⨁ s, H k s) :=
    fun {k} hk => (nonempty_equiv_directSum_of_fibres c k (fun s => {x // c x = s})
      (fun s => Equiv.refl _) hk.eq_zero).map fun e => e.toAddEquiv
  have hcyclic : ∀ {k} (_ : IsBlockedLift c m k), Nonempty (CyclesModBoundaries
      (Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (k x y)) ≃+ A) →
      ∀ s, Subsingleton (H k s) ∨ Nonempty (H k s ≃+ ℤ) := fun {k} hk ⟨a⟩ s => by
    obtain ⟨e⟩ := hsplit hk
    refine subsingleton_or_equiv_int_of_injective (subsingleton_or_equiv_int_of_addSubgroup hA)
      ((e.symm.trans a).toAddMonoidHom.comp (DirectSum.of (H k) s)) ?_
    exact (e.symm.trans a).injective.comp (DFinsupp.single_injective (i := s))
  have hmain : ∀ s, Nonempty (H n s ≃+ H n₀ s) := fun s => by
    refine h.nonempty_block_equiv h₀ s ?_ (hcyclic h₀ ⟨a₀⟩ s)
    by_cases hs : ∃ x, c x = s
    · obtain ⟨x, rfl⟩ := hs
      obtain ⟨n₁, h₁, ⟨f, hf⟩, ha₁⟩ := hblock x
      obtain ⟨e⟩ := nonempty_equiv_cyclesModBoundaries_of_signs
        (fun y z : {y // c y = c x} => n y z) (fun y z => n₁ y z) (fun y => f y)
        fun y z => hf y z y.2 z.2
      exact (hcyclic h₁ ha₁ (c x)).imp (fun hs => e.toEquiv.subsingleton_congr.2 hs)
        fun ⟨g⟩ => ⟨e.toAddEquiv.trans g⟩
    · have : IsEmpty {x // c x = s} := ⟨fun x => hs ⟨x.1, x.2⟩⟩
      left
      infer_instance
  obtain ⟨e⟩ := hsplit h
  obtain ⟨e₀⟩ := hsplit h₀
  exact ⟨e.trans ((DFinsupp.mapRange.addEquiv fun s => (hmain s).some).trans (e₀.symm.trans a₀))⟩

end FarFloer
