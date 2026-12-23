import Canon.Lemmas.ClassicalLanglands.LineModule.Finite

/-!
# Kernel and cokernel of a symbol on the projective line

A map of a sheaf on the projective line to its twist by the differential forms that is linear over
the functions has a kernel and a cokernel, which are again sheaves on the projective line.

## Main definitions

* `LineSheaf.FormMap.IsSymbol`: linear over the functions.
* `LineSheaf.FormMap.IsSymbol.kernel`
* `LineSheaf.FormMap.IsSymbol.cokernel`
-/

noncomputable section

open Submodule

namespace LineSheaf.FormMap

variable {S N₀ N₁ N : Type*} [CommRing S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] {L : LineSheaf S N₀ N₁ N}

/-- Powers of endomorphisms that correspond under a linear map. -/
theorem _root_.LinearMap.apply_end_pow {Q Q' : Type*} [AddCommGroup Q] [Module S Q]
    [AddCommGroup Q'] [Module S Q'] {f : Q →ₗ[S] Q'} {a : Module.End S Q} {b : Module.End S Q'}
    (h : ∀ x, f (a x) = b (f x)) (i : ℕ) (x : Q) : f ((a ^ i) x) = (b ^ i) (f x) := by
  rw [Module.End.pow_apply, Module.End.pow_apply]
  exact Function.Semiconj.iterate_right h i x

/-- Powers of automorphisms that correspond under a linear map. -/
theorem _root_.LinearMap.apply_equiv_pow {Q Q' : Type*} [AddCommGroup Q] [Module S Q]
    [AddCommGroup Q'] [Module S Q'] {f : Q →ₗ[S] Q'} {a : Q ≃ₗ[S] Q} {b : Q' ≃ₗ[S] Q'}
    (h : ∀ x, f (a x) = b (f x)) (i : ℕ) (x : Q) : f ((a ^ i) x) = (b ^ i) (f x) := by
  rw [LinearEquiv.pow_apply, LinearEquiv.pow_apply]
  exact Function.Semiconj.iterate_right h i x

theorem _root_.LineSheaf.coord_pow (L : LineSheaf S N₀ N₁ N) (i : ℕ) (x : N) :
    L.coord ((L.coord ^ i) x) = (L.coord ^ i) (L.coord x) :=
  LinearMap.apply_equiv_pow (f := L.coord.toLinearMap) (fun _ => rfl) i x

/-- A map to the twist by the differential forms is a symbol if it is linear over the functions. -/
structure IsSymbol (ξ : L.FormMap) : Prop where
  op₀_coord₀ : ∀ x, ξ.op₀ (L.coord₀ x) = L.coord₀ (ξ.op₀ x)
  op₁_coord₁ : ∀ x, ξ.op₁ (L.coord₁ x) = L.coord₁ (ξ.op₁ x)
  op_coord : ∀ x, ξ.op (L.coord x) = L.coord (ξ.op x)

namespace IsSymbol

variable {ξ : L.FormMap} (h : ξ.IsSymbol)

include h

theorem op₀_pow (i : ℕ) (x : N₀) : ξ.op₀ ((L.coord₀ ^ i) x) = (L.coord₀ ^ i) (ξ.op₀ x) :=
  LinearMap.apply_end_pow h.op₀_coord₀ i x

theorem op₁_pow (i : ℕ) (x : N₁) : ξ.op₁ ((L.coord₁ ^ i) x) = (L.coord₁ ^ i) (ξ.op₁ x) :=
  LinearMap.apply_end_pow h.op₁_coord₁ i x

theorem op_pow (i : ℕ) (x : N) : ξ.op ((L.coord ^ i) x) = (L.coord ^ i) (ξ.op x) :=
  LinearMap.apply_equiv_pow h.op_coord i x

theorem op_symm (x : N) : ξ.op (L.coord.symm x) = L.coord.symm (ξ.op x) :=
  L.coord.injective (by rw [← h.op_coord, L.coord.apply_symm_apply, L.coord.apply_symm_apply])

/-- The kernel of a symbol. -/
def kernel : LineSheaf S (LinearMap.ker ξ.op₀) (LinearMap.ker ξ.op₁) (LinearMap.ker ξ.op) where
  coord₀ := L.coord₀.restrict fun x hx => by
    rw [LinearMap.mem_ker, h.op₀_coord₀, LinearMap.mem_ker.1 hx, map_zero]
  coord₁ := L.coord₁.restrict fun x hx => by
    rw [LinearMap.mem_ker, h.op₁_coord₁, LinearMap.mem_ker.1 hx, map_zero]
  coord := LinearEquiv.ofLinearMap
    (L.coord.toLinearMap.restrict fun x hx => by
      rw [LinearMap.mem_ker, LinearEquiv.coe_coe, h.op_coord, LinearMap.mem_ker.1 hx, map_zero])
    (L.coord.symm.toLinearMap.restrict fun x hx => by
      rw [LinearMap.mem_ker, LinearEquiv.coe_coe, h.op_symm, LinearMap.mem_ker.1 hx, map_zero])
    (LinearMap.ext fun x => Subtype.ext (L.coord.apply_symm_apply _))
    (LinearMap.ext fun x => Subtype.ext (L.coord.symm_apply_apply _))
  res₀ := L.res₀.restrict fun x hx => by
    rw [LinearMap.mem_ker, ← ξ.res₀_op₀, LinearMap.mem_ker.1 hx, map_zero]
  res₁ := L.res₁.restrict fun x hx => by
    have h1 := ξ.res₁_op₁ x
    rw [LinearMap.mem_ker.1 hx, map_zero, eq_comm, neg_eq_zero, map_eq_zero_iff _ L.coord.injective,
      map_eq_zero_iff _ L.coord.injective] at h1
    exact h1
  res₀_coord₀ x := Subtype.ext (L.res₀_coord₀ x)
  coord_res₁ x := Subtype.ext (L.coord_res₁ x)
  exists_res₀ y := by
    obtain ⟨i, x, hx⟩ := L.exists_res₀ y
    obtain ⟨j, hj⟩ := L.exists_coord₀ (ξ.op₀ x) (by
      rw [ξ.res₀_op₀, hx, h.op_pow, LinearMap.mem_ker.1 y.2, map_zero])
    refine ⟨j + i, ⟨(L.coord₀ ^ j) x, by rw [LinearMap.mem_ker, h.op₀_pow, hj]⟩, Subtype.ext ?_⟩
    refine Eq.trans ?_ (LinearMap.apply_equiv_pow (f := Submodule.subtype _) (b := L.coord)
      (fun _ => rfl) (j + i) y).symm
    rw [pow_add, LinearEquiv.mul_apply]
    exact (L.res₀_pow_coord₀ j x).trans (congrArg _ hx)
  exists_res₁ y := by
    obtain ⟨i, x, hx⟩ := L.exists_res₁ y
    have hx' : ξ.op (L.res₁ x) = 0 := (L.coord ^ i).injective (by
      rw [← h.op_pow, hx, LinearMap.mem_ker.1 y.2, map_zero])
    obtain ⟨j, hj⟩ := L.exists_coord₁ (ξ.op₁ x) (by
      rw [ξ.res₁_op₁, hx', map_zero, map_zero, neg_zero])
    refine ⟨i + j, ⟨(L.coord₁ ^ j) x, by rw [LinearMap.mem_ker, h.op₁_pow, hj]⟩, Subtype.ext ?_⟩
    refine (LinearMap.apply_equiv_pow (f := Submodule.subtype _) (b := L.coord)
      (fun _ => rfl) (i + j) _).trans ?_
    rw [pow_add, LinearEquiv.mul_apply]
    exact (congrArg _ (L.pow_coord_res₁ j x)).trans hx
  exists_coord₀ x hx := by
    obtain ⟨i, hi⟩ := L.exists_coord₀ x (congrArg Subtype.val hx)
    exact ⟨i, Subtype.ext ((LinearMap.apply_end_pow (f := Submodule.subtype _) (b := L.coord₀)
      (fun _ => rfl) i x).trans hi)⟩
  exists_coord₁ x hx := by
    obtain ⟨i, hi⟩ := L.exists_coord₁ x (congrArg Subtype.val hx)
    exact ⟨i, Subtype.ext ((LinearMap.apply_end_pow (f := Submodule.subtype _) (b := L.coord₁)
      (fun _ => rfl) i x).trans hi)⟩

/-- The cokernel of a symbol. -/
def cokernel : LineSheaf S (N₀ ⧸ LinearMap.range ξ.op₀) (N₁ ⧸ LinearMap.range ξ.op₁)
    (N ⧸ LinearMap.range ξ.op) where
  coord₀ := Submodule.mapQ _ _ L.coord₀ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨L.coord₀ x, h.op₀_coord₀ x⟩)
  coord₁ := Submodule.mapQ _ _ L.coord₁ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨L.coord₁ x, h.op₁_coord₁ x⟩)
  coord := Submodule.Quotient.equiv _ _ L.coord (by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨L.coord x, h.op_coord x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨L.coord.symm x, rfl⟩, by
        rw [LinearEquiv.coe_coe, h.op_symm, L.coord.apply_symm_apply]⟩)
  res₀ := Submodule.mapQ _ _ L.res₀ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨L.res₀ x, (ξ.res₀_op₀ x).symm⟩)
  res₁ := Submodule.mapQ _ _ (-(L.coord.symm.toLinearMap ∘ₗ L.coord.symm.toLinearMap ∘ₗ L.res₁)) (by
    rintro _ ⟨x, rfl⟩
    refine ⟨L.res₁ x, ?_⟩
    rw [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply, ξ.res₁_op₁, map_neg,
      map_neg, neg_neg, LinearEquiv.coe_coe, L.coord.symm_apply_apply, L.coord.symm_apply_apply])
  res₀_coord₀ x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact congrArg (Submodule.mkQ _) (L.res₀_coord₀ x)
  coord_res₁ x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    refine congrArg (Submodule.mkQ _) ?_
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_neg,
      LinearEquiv.apply_symm_apply]
    rw [← L.coord_res₁ x, L.coord.symm_apply_apply]
  exists_res₀ y := by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨i, x, hx⟩ := L.exists_res₀ y
    exact ⟨i, Submodule.mkQ _ x, (congrArg (Submodule.mkQ _) hx).trans
      (LinearMap.apply_equiv_pow (f := Submodule.mkQ _) (fun _ => rfl) i y)⟩
  exists_res₁ y := by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨i, x, hx⟩ := L.exists_res₁ (-(L.coord (L.coord y)))
    refine ⟨i, Submodule.mkQ _ x, (LinearMap.apply_equiv_pow (f := Submodule.mkQ _) (b :=
      Submodule.Quotient.equiv _ _ L.coord _) (fun _ => rfl) i _).symm.trans
        (congrArg (Submodule.mkQ _) ?_)⟩
    refine L.coord.injective (L.coord.injective ?_)
    rw [L.coord_pow, L.coord_pow]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_neg,
      LinearEquiv.apply_symm_apply, hx, neg_neg]
  exists_coord₀ x hx := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, hy⟩ : L.res₀ x ∈ LinearMap.range ξ.op := (Submodule.Quotient.mk_eq_zero _).1 hx
    obtain ⟨i, z, hz⟩ := L.exists_res₀ y
    obtain ⟨j, hj⟩ := L.exists_coord₀ ((L.coord₀ ^ i) x - ξ.op₀ z) (by
      rw [map_sub, L.res₀_pow_coord₀, ξ.res₀_op₀, hz, h.op_pow, hy, sub_self])
    refine ⟨j + i, (LinearMap.apply_end_pow (f := Submodule.mkQ _) (fun _ => rfl) _ x).symm.trans
      ((Submodule.Quotient.mk_eq_zero _).2 ⟨(L.coord₀ ^ j) z, ?_⟩)⟩
    rw [map_sub, sub_eq_zero] at hj
    rw [h.op₀_pow, ← hj, pow_add, Module.End.mul_apply]
  exists_coord₁ x hx := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, hy⟩ : -(L.coord.symm (L.coord.symm (L.res₁ x))) ∈ LinearMap.range ξ.op :=
      (Submodule.Quotient.mk_eq_zero _).1 hx
    obtain ⟨i, z, hz⟩ := L.exists_res₁ y
    have h1 : L.res₁ x = (L.coord ^ i) (L.res₁ (ξ.op₁ z)) := by
      rw [ξ.res₁_op₁, map_neg, ← L.coord_pow, ← L.coord_pow, ← h.op_pow, hz, hy, map_neg, map_neg,
        neg_neg, L.coord.apply_symm_apply, L.coord.apply_symm_apply]
    obtain ⟨j, hj⟩ := L.exists_coord₁ ((L.coord₁ ^ i) x - ξ.op₁ z) ((L.coord ^ i).injective (by
      rw [map_sub, map_sub, L.pow_coord_res₁, map_zero, h1, sub_self]))
    refine ⟨j + i, (LinearMap.apply_end_pow (f := Submodule.mkQ _) (fun _ => rfl) _ x).symm.trans
      ((Submodule.Quotient.mk_eq_zero _).2 ⟨(L.coord₁ ^ j) z, ?_⟩)⟩
    rw [map_sub, sub_eq_zero] at hj
    rw [h.op₁_pow, ← hj, pow_add, Module.End.mul_apply]

end IsSymbol

end LineSheaf.FormMap
