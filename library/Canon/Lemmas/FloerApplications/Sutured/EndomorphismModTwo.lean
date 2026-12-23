/-
The integral homology of a free complex of finite rank determines the one modulo two.
-/
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Universal coefficients modulo two

Let `δ` square to zero on the integral vectors over a finite set and reduce to `ε` modulo two.
Reduction maps the homology `H` of `δ` to that of `ε` with kernel `2H`, and halving the boundary
of a lift maps the latter onto the elements of order two of `H`, with the reduced classes as
kernel.  So the homology modulo two has `[H : 2H] · |H[2]|` elements and is determined up to
isomorphism by `H` as a group.

## Main results

* `FarFloer.natCard_cyclesModBoundaries_modTwo`: the number of classes modulo two.
* `FarFloer.nonempty_equiv_cyclesModBoundaries_modTwo`: isomorphic integral homologies give
  isomorphic homologies modulo two.
-/

noncomputable section

namespace FarFloer

variable {G : Type*} {δ : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)}
  {ε : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}

/-- The homology modulo two has as many elements as the quotient by the doubles times the
elements of order two of the integral homology. -/
theorem natCard_cyclesModBoundaries_modTwo (hd : ∀ v, δ (δ v) = 0)
    (hr : ∀ v, Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) (δ v) =
      ε (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) v)) :
    Nat.card (CyclesModBoundaries ε) =
      (nsmulAddMonoidHom (α := CyclesModBoundaries δ) 2).range.index *
        Nat.card {x : CyclesModBoundaries δ // 2 • x = 0} := by
  set r : (G →₀ ℤ) →+ (G →₀ ZMod 2) := Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))
  have hsurj : Function.Surjective r :=
    Finsupp.mapRange_surjective (Int.castAddHom (ZMod 2)) (map_zero _)
      (ZMod.intCast_surjective (n := 2))
  have hzero : ∀ v, r v = 0 → ∃ u, 2 • u = v := fun v hv =>
    ⟨v.mapRange (fun a => a / 2) (by simp), Finsupp.ext fun x => by
      have h : ((v x : ℤ) : ZMod 2) = 0 := DFunLike.congr_fun hv x
      simpa using Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h)⟩
  have hinj : Function.Injective fun v : G →₀ ℤ => 2 • v := fun v w h =>
    Finsupp.ext fun x => mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) <| by
      simpa [two_smul, two_mul] using DFunLike.congr_fun h x
  have htwo : ∀ v : G →₀ ℤ, r (2 • v) = 0 := fun v =>
    Finsupp.ext fun x => by simp [map_nsmul, CharTwo.two_eq_zero]
  -- the classes of lifts and of half their boundaries
  let P : AddSubgroup (G →₀ ℤ) := (r.comp δ.toAddMonoidHom).ker
  choose half hhalf using fun v : ↥P => hzero (δ (v : G →₀ ℤ)) v.2
  have hcyc : ∀ v, δ (half v) = 0 := fun v => hinj <| by
    change 2 • δ (half v) = 2 • 0
    rw [← map_nsmul, hhalf, hd, smul_zero]
  let a : ↥P →+ CyclesModBoundaries ε :=
    AddMonoidHom.mk' (fun v => Submodule.Quotient.mk
        ⟨r v, LinearMap.mem_ker.2 ((hr _).symm.trans v.2)⟩) fun v w => by
      rw [← Submodule.Quotient.mk_add]
      exact congrArg _ (Subtype.ext (map_add r (v : G →₀ ℤ) w))
  let b : ↥P →+ CyclesModBoundaries δ :=
    AddMonoidHom.mk' (fun v => Submodule.Quotient.mk ⟨half v, LinearMap.mem_ker.2 (hcyc v)⟩)
      fun v w => by
      rw [← Submodule.Quotient.mk_add]
      refine congrArg _ (Subtype.ext (hinj ?_))
      change 2 • half (v + w) = 2 • (half v + half w)
      rw [smul_add, hhalf, hhalf, hhalf, AddSubgroup.coe_add, map_add]
  have ha : Function.Surjective a := fun z => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨v, rfl⟩ := hsurj z
    exact ⟨⟨v, (hr v).trans hz⟩, rfl⟩
  have hab : a.ker ≤ b.ker := fun v hv => by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hv
    obtain ⟨w, rfl⟩ := hsurj w
    obtain ⟨u, hu⟩ := hzero ((v : G →₀ ℤ) - δ w) (by rw [map_sub, hr, sub_eq_zero]; exact hw.symm)
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨u, hinj ?_⟩
    change 2 • δ u = 2 • half v
    rw [hhalf, ← map_nsmul, hu, map_sub, hd, sub_zero]
  let β : CyclesModBoundaries ε →+ CyclesModBoundaries δ := a.liftOfSurjective ha ⟨b, hab⟩
  have hβ : ∀ v, β (a v) = b v := fun v => a.liftOfRightInverse_comp_apply _ _ ⟨b, hab⟩ v
  -- the reduction of classes
  let red : CyclesModBoundaries δ →+ CyclesModBoundaries ε :=
    QuotientAddGroup.map _ _
      (AddMonoidHom.mk' (fun v : ↥(LinearMap.ker δ) =>
          (⟨r v, LinearMap.mem_ker.2 (by rw [← hr, LinearMap.mem_ker.1 v.2, map_zero])⟩ :
            ↥(LinearMap.ker ε)))
        fun v w => Subtype.ext (map_add r (v : G →₀ ℤ) w))
      fun v ⟨w, hw⟩ => ⟨r w, (hr w).symm.trans (congrArg r hw)⟩
  have hred : red.ker = (nsmulAddMonoidHom 2).range := by
    ext z
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    constructor
    · intro h
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
      obtain ⟨w, rfl⟩ := hsurj w
      obtain ⟨u, hu⟩ := hzero (z - δ w) (by rw [map_sub, hr, sub_eq_zero]; exact hw.symm)
      refine ⟨Submodule.Quotient.mk ⟨u, LinearMap.mem_ker.2 (hinj ?_)⟩, ?_⟩
      · change 2 • δ u = 2 • 0
        rw [← map_nsmul, hu, map_sub, hd, LinearMap.mem_ker.1 hz, sub_zero, smul_zero]
      refine (Submodule.Quotient.eq _).2 ⟨-w, ?_⟩
      change δ (-w) = 2 • u - z
      rw [hu, map_neg]
      abel
    · rintro ⟨x, hx⟩
      obtain ⟨⟨x, hx'⟩, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [AddMonoidHom.mem_ker, ← hx]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨0, (map_zero ε).trans (htwo x).symm⟩
  have hker : β.ker = red.range := by
    ext z
    constructor
    · intro h
      obtain ⟨v, rfl⟩ := ha z
      rw [AddMonoidHom.mem_ker, hβ] at h
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
      refine ⟨Submodule.Quotient.mk ⟨(v : G →₀ ℤ) - 2 • w, LinearMap.mem_ker.2 ?_⟩,
        congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
      · rw [map_sub, map_nsmul, hw]
        exact sub_eq_zero.2 (hhalf v).symm
      · change r ((v : G →₀ ℤ) - 2 • w) = r v
        rw [map_sub, htwo, sub_zero]
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [AddMonoidHom.mem_ker]
      refine (hβ ⟨x, ?_⟩).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨0, hinj ?_⟩)
      · exact (congrArg r (LinearMap.mem_ker.1 hx)).trans (map_zero r)
      · change 2 • δ 0 = 2 • half _
        rw [hhalf, map_zero, smul_zero]
        exact (LinearMap.mem_ker.1 hx).symm
  have hrange : ∀ x, x ∈ β.range ↔ 2 • x = 0 := fun x => by
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨v, rfl⟩ := ha z
      rw [hβ]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v, (hhalf v).symm⟩
    · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ x
      intro h
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
      have hv' : δ v = 2 • x := hv
      let v' : ↥P := ⟨v, (congrArg r hv').trans (htwo x)⟩
      refine ⟨a v', (hβ v').trans (congrArg Submodule.Quotient.mk (Subtype.ext (hinj ?_)))⟩
      exact (hhalf v').trans hv'
  rw [← β.ker.card_mul_index, AddSubgroup.index_ker, hker, ← AddSubgroup.index_ker, hred]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight hrange))

variable {G' : Type*} {δ' : (G' →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}
  {ε' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}

/-- **Integral homology determines the homology modulo two.** -/
theorem nonempty_equiv_cyclesModBoundaries_modTwo [Finite G] [Finite G']
    (hd : ∀ v, δ (δ v) = 0)
    (hr : ∀ v, Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) (δ v) =
      ε (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) v))
    (hd' : ∀ v, δ' (δ' v) = 0)
    (hr' : ∀ v, Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) (δ' v) =
      ε' (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) v))
    (e : CyclesModBoundaries δ ≃+ CyclesModBoundaries δ') :
    Nonempty (CyclesModBoundaries ε ≃ₗ[ZMod 2] CyclesModBoundaries ε') := by
  have hindex : (nsmulAddMonoidHom (α := CyclesModBoundaries δ') 2).range.index =
      (nsmulAddMonoidHom (α := CyclesModBoundaries δ) 2).range.index := by
    rw [← AddSubgroup.index_comap_of_surjective
      (f := (e : CyclesModBoundaries δ →+ CyclesModBoundaries δ')) _ e.surjective]
    congr 1
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨e.symm y, e.injective (by simpa [map_nsmul] using hy)⟩,
      fun ⟨y, hy⟩ => ⟨e y, by simp [← hy, map_nsmul]⟩⟩
  have hcard : Nat.card {x : CyclesModBoundaries δ // 2 • x = 0} =
      Nat.card {x : CyclesModBoundaries δ' // 2 • x = 0} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
      simp [← map_nsmul])
  have h : Nat.card (CyclesModBoundaries ε) = Nat.card (CyclesModBoundaries ε') := by
    rw [natCard_cyclesModBoundaries_modTwo hd hr, natCard_cyclesModBoundaries_modTwo hd' hr',
      hindex, hcard]
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := CyclesModBoundaries ε),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := CyclesModBoundaries ε'), Nat.card_zmod] at h
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (Nat.pow_right_injective le_rfl h)

end FarFloer
