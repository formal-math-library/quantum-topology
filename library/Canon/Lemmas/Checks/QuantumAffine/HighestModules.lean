/-
Highest ℓ-weight modules as quotients of the universal ones, and their simple quotients.
-/
import Canon.Lemmas.QuantumAffine.WeightBound

/-!
# Highest ℓ-weight modules

For numbers `Φ = (Φ^±_{i,r})` the source forms the quotient `M(Φ)` of the quantum affine algebra by
the left ideal of the `x^+_{i,r}`, the `φ^±_{i,r} - Φ^±_{i,r}` and the `c^{±1/2} - 1`. The highest
ℓ-weight vectors of ℓ-weight `Φ` are the nonzero images of its generator.

For a Cartan datum of finite type and `q` not a root of unity, a highest ℓ-weight module has one
highest ℓ-weight and one maximal submodule, and the simple modules of type 1 with a highest ℓ-weight
vector of ℓ-weight `Φ` are isomorphic to the simple quotient of `M(Φ)`.

## Main definitions

* `Checks.QuantumAffine.HighestModule`: the module `M(Φ)`.

## Main results

* `Checks.QuantumAffine.isHighestLWeightVectorOf_iff`: highest ℓ-weight vectors.
* `Checks.QuantumAffine.isHighestLWeight_iff`: highest ℓ-weight modules.
* `Checks.QuantumAffine.eq_of_isHighestLWeightVectorOf`: the highest ℓ-weight is unique.
* `Checks.QuantumAffine.existsUnique_isCoatom`: the maximal submodule is unique.
* `Checks.QuantumAffine.existsUnique_simple_quotient`: the simple quotient of `M(Φ)`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace Checks.QuantumAffine

section Universal

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The left ideal of the `x^+_{i,r}`, the `φ^±_{i,r} - Φ^±_{i,r}` and the `c^{±1/2} - 1`. -/
def highestIdeal (Φ : ℤˣ → I → ℤ → ℂ) : Submodule (QuantumAffine C q) (QuantumAffine C q) :=
  Submodule.span _ (Set.range (fun y : I × ℤ => x C q 1 y.1 y.2) ∪
    Set.range (fun y : ℤˣ × I × ℤ => phi C q y.1 y.2.1 y.2.2 -
      algebraMap ℂ _ (Φ y.1 y.2.1 y.2.2)) ∪ Set.range fun s : ℤˣ => cHalf C q s - 1)

/-- The universal module `M(Φ)`. -/
abbrev HighestModule (Φ : ℤˣ → I → ℤ → ℂ) : Type _ :=
  QuantumAffine C q ⧸ highestIdeal C q Φ

variable {C q} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] {Φ : ℤˣ → I → ℤ → ℂ} {v : V}

/-- **Highest ℓ-weight vectors** of ℓ-weight `Φ` are the nonzero images of the generator of
`M(Φ)`. -/
theorem isHighestLWeightVectorOf_iff : IsHighestLWeightVectorOf C q V Φ v ↔
    v ≠ 0 ∧ ∃ f : HighestModule C q Φ →ₗ[QuantumAffine C q] V, f (Submodule.Quotient.mk 1) = v := by
  refine and_congr_right fun _ => ⟨fun ⟨hc, hx, hΦ⟩ => ?_, ?_⟩
  · refine ⟨Submodule.liftQ _ (LinearMap.toSpanSingleton _ V v) (Submodule.span_le.2 ?_),
      one_smul _ v⟩
    rintro _ ((⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨s, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
        algebraMap_smul, one_smul, sub_eq_zero]
    · exact hx _ _
    · exact hΦ _ _ _
    · rcases Int.units_eq_one_or s with rfl | rfl
      · exact hc
      · have h := mk_eq_of_rel (C := C) (q := q) (u := freeC (-1) * freeC (- -1)) (v := 1)
          (.inl ⟨-1, rfl, rfl⟩)
        rw [neg_neg, map_mul, map_one] at h
        conv_lhs => rw [← hc, ← mul_smul, show cHalf C q (-1) * cHalf C q 1 = 1 from h, one_smul]
  · rintro ⟨f, rfl⟩
    have h {a b : QuantumAffine C q} (hab : a - b ∈ highestIdeal C q Φ) :
        a • f (Submodule.Quotient.mk 1) = b • f (Submodule.Quotient.mk 1) := by
      rw [← map_smul, ← map_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, (Submodule.Quotient.eq _).2 hab]
    refine ⟨?_, fun i r => ?_, fun s i n => ?_⟩
    · rw [h (b := 1) (Submodule.subset_span (.inr ⟨1, rfl⟩)), one_smul]
    · rw [h (b := 0) (Submodule.subset_span (.inl (.inl ⟨(i, r), (sub_zero _).symm⟩))), zero_smul]
    · rw [h (Submodule.subset_span (.inl (.inr ⟨(s, i, n), rfl⟩))), algebraMap_smul]

/-- **Highest ℓ-weight modules** are the nonzero quotients of type 1 of the modules `M(Φ)`. -/
theorem isHighestLWeight_iff : IsHighestLWeight C q V ↔ IsTypeOne C q V ∧ Nontrivial V ∧
    ∃ (Φ : ℤˣ → I → ℤ → ℂ) (f : HighestModule C q Φ →ₗ[QuantumAffine C q] V),
      Function.Surjective f := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨Φ, v, hv, hs⟩
    obtain ⟨h0, f, rfl⟩ := isHighestLWeightVectorOf_iff.1 hv
    refine ⟨⟨_, 0, h0⟩, Φ, f, LinearMap.range_eq_top.1 (top_le_iff.1 ?_)⟩
    rw [← hs, Submodule.span_singleton_le_iff_mem]
    exact LinearMap.mem_range_self f _
  · rintro ⟨_, Φ, f, hf⟩
    have hs : Submodule.span (QuantumAffine C q) {f (Submodule.Quotient.mk 1)} = ⊤ := by
      refine eq_top_iff.2 fun w _ => ?_
      obtain ⟨u, rfl⟩ := hf w
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
      rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    refine ⟨Φ, _, isHighestLWeightVectorOf_iff.2 ⟨fun h0 => ?_, f, rfl⟩, hs⟩
    rw [h0, Submodule.span_zero_singleton] at hs
    exact bot_ne_top hs

end Universal

section FiniteType

/-- The element `c^{1/2}` is central. -/
theorem commute_cHalf {I : Type*} {C : CartanDatum I} {q : ℂˣ} (a : QuantumAffine C q) :
    Commute (cHalf C q 1) a := by
  obtain ⟨u, rfl⟩ := mk_surjective a
  induction u using FreeAlgebra.induction with
  | grade0 c => exact (AlgHom.commutes (mk C q) c) ▸ (Algebra.commutes c _).symm
  | grade1 g =>
    have h := mk_eq_of_rel (C := C) (q := q) (.inr <| .inl ⟨g, rfl, rfl⟩)
    rwa [map_mul, map_mul] at h
  | mul a b ha hb => exact map_mul (mk C q) a b ▸ ha.mul_right hb
  | add a b ha hb => exact map_add (mk C q) a b ▸ ha.add_right hb

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
  {Φ Ψ : ℤˣ → I → ℤ → ℂ} {v w : V} {μ : I → ℤ}

/-- The Cartan modes act on a highest ℓ-weight vector by numbers. -/
theorem exists_cartan_eq (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0)
    (hv : IsHighestLWeightVectorOf C q V Φ v) : ∃ p : CartanIndex I → ℂ,
      (∀ i, p (.inl (i, 0)) = Φ 1 i 0) ∧ ∀ y, (loopAction C q V hc hq).cartan y v = p y • v := by
  refine ⟨Sum.elim (fun y => Φ 1 y.1 ((1 : ℤˣ) * y.2)) fun y => Φ (-1) y.1 ((-1 : ℤˣ) * y.2),
    fun i => by simp, ?_⟩
  rintro (⟨i, n⟩ | ⟨i, n⟩) <;> exact hv.2.2.2 _ _ _

/-- In a module of type 1 a highest ℓ-weight vector is a weight vector. -/
theorem exists_mem_weightSpace (hq : ¬ IsOfFinOrder q) (h1 : IsTypeOne C q V)
    (hv : IsHighestLWeightVectorOf C q V Φ v) : ∃ μ, v ∈ weightSpace C q V μ := by
  have hq' := qPow_sub_inv_ne_zero (C := C) hq
  obtain ⟨p, hpΦ, hp⟩ := exists_cartan_eq h1.1 hq' hv
  choose μ hμ using exists_zpow_of_lSpace_ne_bot h1 hq'
    (LoopAction.lSpace_ne_bot_of_eigenvector hv.1 hp)
  exact ⟨μ, fun i => by rw [← phi_zero, hv.2.2.2, ← hpΦ, hμ, Units.val_zpow_eq_zpow_val]⟩

variable [Fintype I]

/-- A module generated by a highest ℓ-weight vector is spanned by this vector and vectors of lower
weights. -/
theorem top_le_span_sup (hq : ¬ IsOfFinOrder q) (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hv : IsHighestLWeightVectorOf C q V Φ v) (hμ : v ∈ weightSpace C q V μ)
    (hs : Submodule.span (QuantumAffine C q) {v} = ⊤) :
    (⊤ : Submodule ℂ V) ≤ Submodule.span ℂ {v} ⊔
      ⨆ (β : I → ℤ) (_ : 0 ≤ β ∧ β ≠ 0), weightSpace C q V (μ - C.toWeight β) := by
  have hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V hc hq'
  obtain ⟨p, -, hp⟩ := exists_cartan_eq hc hq' hv
  have hd : ∀ i, (q : ℂ) ^ C.d i - ((q : ℂ) ^ C.d i)⁻¹ ≠ 0 := fun i =>
    sub_inv_pow_ne_zero hq (C.d_pos i)
  have hst := A.iSup_layer_stable hd hp hv.2.2.1
  have hstab : A.IsStable (⨆ k, A.layer v k) :=
    ⟨fun i n z hz => (hst i n (.inl (i, 0)) z hz).1,
      fun i n z hz => (hst i n (.inl (i, 0)) z hz).2.1,
      fun y z hz => (hst (y.elim Prod.fst Prod.fst) 0 y z hz).2.2⟩
  have htop : (⊤ : Submodule ℂ V) ≤ ⨆ k, A.layer v k := fun z _ => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hs ▸ Submodule.mem_top :
      z ∈ Submodule.span (QuantumAffine C q) {v})
    exact smul_mem_of_isStable hc hq' hstab a v
      (le_iSup (A.layer v) 0 (Submodule.mem_span_singleton_self v))
  refine htop.trans (iSup_le fun k => ?_)
  rcases k with - | k
  · exact le_sup_left
  · refine (layer_le_iSup_weightSpace hc hq' hμ (k + 1)).trans (le_trans ?_ le_sup_right)
    refine iSup₂_le fun β hβ => le_iSup₂_of_le β ⟨hβ.1, fun h => ?_⟩ le_rfl
    have := hβ.2
    simp only [h, Pi.zero_apply, Finset.sum_const_zero] at this
    omega

/-- The lower weight spaces are independent of the highest one. -/
theorem disjoint_weightSpace (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    Disjoint (weightSpace C q V μ)
      (⨆ (β : I → ℤ) (_ : 0 ≤ β ∧ β ≠ 0), weightSpace C q V (μ - C.toWeight β)) := by
  refine (iSupIndep_weightSpace (V := V) (fun i h => hq (h.of_pow (C.d_pos i).ne')) μ).mono_right
    (iSup₂_le fun β hβ => le_iSup₂_of_le _ (fun h => hβ.2 (hC.toWeight_injective ?_)) le_rfl)
  rw [C.toWeight_zero, ← sub_eq_self.1 h]

/-- The weights of a module generated by a highest ℓ-weight vector. -/
theorem exists_eq_sub_toWeight (hq : ¬ IsOfFinOrder q) (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hv : IsHighestLWeightVectorOf C q V Φ v) (hμ : v ∈ weightSpace C q V μ)
    (hs : Submodule.span (QuantumAffine C q) {v} = ⊤) {ν : I → ℤ} (hw : w ∈ weightSpace C q V ν)
    (h0 : w ≠ 0) : ∃ β, 0 ≤ β ∧ ν = μ - C.toWeight β := by
  by_contra h
  push Not at h
  refine h0 (Submodule.disjoint_def.1 (iSupIndep_weightSpace (V := V)
    (fun i h => hq (h.of_pow (C.d_pos i).ne')) ν) w hw ?_)
  have hle : Submodule.span ℂ {v} ⊔ ⨆ (β : I → ℤ) (_ : 0 ≤ β ∧ β ≠ 0),
      weightSpace C q V (μ - C.toWeight β) ≤ ⨆ (y : I → ℤ) (_ : y ≠ ν), weightSpace C q V y := by
    refine sup_le ?_ (iSup₂_le fun β hβ => le_iSup₂_of_le _ (h β hβ.1).symm le_rfl)
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem
      (by simpa [C.toWeight_zero] using (h 0 le_rfl).symm) hμ)
  exact hle (top_le_span_sup hq hc hv hμ hs Submodule.mem_top)

/-- **The highest ℓ-weight of a module is unique**, and so is its vector up to a scalar. -/
theorem eq_of_isHighestLWeightVectorOf (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h1 : IsTypeOne C q V) (hv : IsHighestLWeightVectorOf C q V Φ v)
    (hvs : Submodule.span (QuantumAffine C q) {v} = ⊤) (hw : IsHighestLWeightVectorOf C q V Ψ w)
    (hws : Submodule.span (QuantumAffine C q) {w} = ⊤) : Φ = Ψ ∧ ∃ a : ℂ, w = a • v := by
  obtain ⟨μ, hμ⟩ := exists_mem_weightSpace hq h1 hv
  obtain ⟨ν, hν⟩ := exists_mem_weightSpace hq h1 hw
  obtain ⟨β, hβ, rfl⟩ := exists_eq_sub_toWeight hq h1.1 hv hμ hvs hν hw.1
  obtain ⟨γ, hγ, h⟩ := exists_eq_sub_toWeight hq h1.1 hw hν hws hμ hv.1
  have h0 : β + γ = 0 := hC.toWeight_injective (by
    rw [C.toWeight_add, C.toWeight_zero]
    rw [sub_sub] at h
    exact sub_eq_self.1 h.symm)
  obtain rfl : β = 0 := le_antisymm (fun i => by
    have := congrFun h0 i
    have := hγ i
    simp only [Pi.add_apply, Pi.zero_apply] at *
    omega) hβ
  rw [C.toWeight_zero, sub_zero] at hν
  obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.1
    (top_le_span_sup hq h1.1 hv hμ hvs (Submodule.mem_top (x := w)))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
  obtain rfl : z = 0 := Submodule.disjoint_def.1 (disjoint_weightSpace hC hq) z
    ((Submodule.add_mem_iff_right _ (Submodule.smul_mem _ a hμ)).1 (huz ▸ hν)) hz
  rw [add_zero] at huz
  subst huz
  refine ⟨?_, a, rfl⟩
  funext s i n
  refine smul_left_injective ℂ hw.1 ?_
  change _ • a • v = _ • a • v
  rw [← hw.2.2.2 s i n, smul_comm (phi C q s i n), hv.2.2.2, smul_comm]

/-- **The maximal submodule** of a highest ℓ-weight module is unique. -/
theorem existsUnique_isCoatom (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h : IsHighestLWeight C q V) : ∃! N : Submodule (QuantumAffine C q) V, IsCoatom N := by
  obtain ⟨h1, Φ, v, hv, hs⟩ := h
  obtain ⟨μ, hμ⟩ := exists_mem_weightSpace hq h1 hv
  set L : Submodule ℂ V :=
    ⨆ (β : I → ℤ) (_ : 0 ≤ β ∧ β ≠ 0), weightSpace C q V (μ - C.toWeight β) with hL
  have hvL : v ∉ L := fun h => hv.1 (Submodule.disjoint_def.1 (disjoint_weightSpace hC hq) v hμ h)
  have hle (N : Submodule (QuantumAffine C q) V) (hN : N ≠ ⊤) {u : V} (hu : u ∈ N) : u ∈ L := by
    obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1
      (top_le_span_sup hq h1.1 hv hμ hs (Submodule.mem_top (x := u)))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hb
    suffices a • v = 0 by rwa [this, zero_add]
    have hmap (y : I → ℤ) : weightSpace C q V y ≤
        (weightSpace C q (V ⧸ N) y).comap (N.mkQ.restrictScalars ℂ) := fun w hw i => by
      show k C q 1 i • N.mkQ w = _ • N.mkQ w
      rw [← map_smul, hw i, LinearMap.map_smul_of_tower]
    have h0 : N.mkQ (a • v) = 0 := by
      refine Submodule.disjoint_def.1 (disjoint_weightSpace (V := V ⧸ N) (μ := μ) hC hq) _
        (hmap μ (Submodule.smul_mem _ a hμ)) ?_
      rw [← neg_mem_iff, ← map_neg, show N.mkQ (-(a • v)) = N.mkQ z from ?_]
      · refine (iSup₂_le fun β hβ => (hmap _).trans (Submodule.comap_mono
          (le_iSup₂_of_le β hβ le_rfl)) : L ≤ Submodule.comap (N.mkQ.restrictScalars ℂ) _) hz
      · rw [eq_comm, ← sub_eq_zero, ← map_sub, sub_neg_eq_add, add_comm]
        exact (Submodule.Quotient.mk_eq_zero N).2 hu
    by_contra ha
    have ha' : a ≠ 0 := fun h => ha (by rw [h, zero_smul])
    refine hN (top_le_iff.1 (hs ▸ (Submodule.span_singleton_le_iff_mem _ _).2 ?_))
    have := N.smul_mem (algebraMap ℂ (QuantumAffine C q) a⁻¹)
      ((Submodule.Quotient.mk_eq_zero N).1 h0)
    rwa [algebraMap_smul, inv_smul_smul₀ ha'] at this
  have : Module.Finite (QuantumAffine C q) V := ⟨⟨{v}, by simpa using hs⟩⟩
  have : Nontrivial (Submodule (QuantumAffine C q) V) :=
    ⟨⊥, ⊤, fun h => hv.1 ((Submodule.mem_bot _).1 (h ▸ Submodule.mem_top))⟩
  obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (Submodule (QuantumAffine C q) V)
  refine ⟨N, hN, fun N' hN' => ?_⟩
  by_contra hne
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    ((hN'.sup_eq_top_of_ne hN hne).symm ▸ Submodule.mem_top : v ∈ N' ⊔ N)
  exact hvL (hab ▸ L.add_mem (hle N' hN'.1 ha) (hle N hN.1 hb))

/-- **The simple quotient of `M(Φ)`**: when a module of type 1 has a highest ℓ-weight vector of
ℓ-weight `Φ`, then `M(Φ)` has exactly one maximal submodule, and its quotient is isomorphic to every
simple module of type 1 with such a vector. -/
theorem existsUnique_simple_quotient (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h1 : IsTypeOne C q V) (hv : IsHighestLWeightVectorOf C q V Φ v) :
    (∃! N : Submodule (QuantumAffine C q) (HighestModule C q Φ), IsCoatom N) ∧
      ∀ [IsSimpleModule (QuantumAffine C q) V]
        (N : Submodule (QuantumAffine C q) (HighestModule C q Φ)), IsCoatom N →
          Nonempty ((HighestModule C q Φ ⧸ N) ≃ₗ[QuantumAffine C q] V) := by
  obtain ⟨μ, hμ⟩ := exists_mem_weightSpace hq h1 hv
  obtain ⟨h0, f, hf⟩ := isHighestLWeightVectorOf_iff.1 hv
  set m : HighestModule C q Φ := Submodule.Quotient.mk 1
  have hm : IsHighestLWeightVectorOf C q (HighestModule C q Φ) Φ m :=
    isHighestLWeightVectorOf_iff.2 ⟨fun h => h0 (by rw [← hf, h, map_zero]), LinearMap.id, rfl⟩
  have hs (u : HighestModule C q Φ) : ∃ a : QuantumAffine C q, a • m = u := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    exact ⟨a, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩
  have hs' : Submodule.span (QuantumAffine C q) {m} = ⊤ :=
    eq_top_iff.2 fun u _ => Submodule.mem_span_singleton.2 (hs u)
  have hc (u : HighestModule C q Φ) : cHalf C q 1 • u = u := by
    obtain ⟨a, rfl⟩ := hs u
    rw [← mul_smul, (commute_cHalf a).eq, mul_smul, hm.2.1]
  have hμ' : m ∈ weightSpace C q (HighestModule C q Φ) μ := fun i => by
    rw [← phi_zero, hm.2.2.2]
    congr 1
    refine smul_left_injective ℂ h0 ?_
    change _ • v = _ • v
    rw [← hv.2.2.2, phi_zero, hμ i]
  have hu := existsUnique_isCoatom hC hq (V := HighestModule C q Φ) ⟨⟨hc, top_le_iff.1
    ((top_le_span_sup hq hc hm hμ' hs').trans (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.mem_iSup_of_mem μ hμ')) (iSup₂_le fun β _ => le_iSup _ _)))⟩, Φ, m, hm, hs'⟩
  refine ⟨hu, fun N hN => ?_⟩
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.1
    ((eq_bot_or_eq_top _).resolve_left fun h => h0 (hf ▸ (Submodule.mem_bot _).1
      (h ▸ LinearMap.mem_range_self f m)))
  have e := f.quotKerEquivOfSurjective hsurj
  rw [hu.unique hN (isSimpleModule_iff_isCoatom.1 (IsSimpleModule.congr e))]
  exact ⟨e⟩

end FiniteType

end Checks.QuantumAffine
