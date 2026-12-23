import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Canon.Models.GradedHomotopySetting
import Canon.Models.TameModuleLevels

open CategoryTheory Limits Equiv InjectionMonoid

noncomputable section

attribute [local instance high] Rep.hV2 Finsupp.module Submodule.Quotient.module

namespace SymmetricSpectrum.Sanity

/-- `π^0 𝕊`, `π_n Sⁿ = ℤ` with identity stabilisations and `γ_* = sgn(γ)`. -/
def sphereLevels : LevelHomotopy.{0} where
  levels := (Functor.const ℕ).obj (AddCommGrpCat.of ℤ)
  act _ :=
    { toFun σ := ((Perm.sign σ : ℤˣ) : ℤ) • LinearMap.id
      map_one' := by ext; simp [← Module.End.one_eq_id]
      map_mul' σ τ := by ext; simp [mul_smul, ← Module.End.one_eq_id] }
  act_map _ σ γ _ x := by
    show ((Perm.sign γ : ℤˣ) : ℤ) • x = ((Perm.sign γ * Perm.sign σ : ℤˣ) : ℤ) •
      (((Perm.sign σ : ℤˣ) : ℤ) • x)
    rw [smul_smul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]

/-- `ℤ` with `Σₙ` acting by sign, identity stabilisations (`π^0` of the sphere spectrum),
satisfies the sign law of `LevelHomotopy`. -/
theorem sphere_levelHomotopy : ∃ D : LevelHomotopy.{0},
    D.levels = (Functor.const ℕ).obj (AddCommGrpCat.of ℤ) ∧
      ∀ n σ (x : D.levels.obj n), D.act n σ x = ((Perm.sign σ : ℤˣ) : ℤ) • x :=
  ⟨{ levels := (Functor.const ℕ).obj (AddCommGrpCat.of ℤ)
     act _ :=
      { toFun σ := ((Perm.sign σ : ℤˣ) : ℤ) • LinearMap.id
        map_one' := by ext; simp [← Module.End.one_eq_id]
        map_mul' σ τ := by ext; simp [mul_smul, ← Module.End.one_eq_id] }
     act_map _ σ γ _ x := by
      show ((Perm.sign γ : ℤˣ) : ℤ) • x = ((Perm.sign γ * Perm.sign σ : ℤˣ) : ℤ) •
        (((Perm.sign σ : ℤˣ) : ℤ) • x)
      rw [smul_smul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one] },
    rfl, fun _ _ _ => rfl⟩

/-- The trivial `M`-action on `π̂_0 𝕊 = ℤ` satisfies Schwede's signed formula. -/
theorem sphere_naiveAction_nonempty : Nonempty sphereLevels.NaiveAction :=
  ⟨{ ρ := Representation.trivial ℤ _ _
     ρ_ι f n m h γ _ x := by
      show colimit.ι sphereLevels.levels n x = colimit.ι sphereLevels.levels m
        (((Perm.sign γ : ℤˣ) : ℤ) • (((Perm.sign γ : ℤˣ) : ℤ) • x))
      rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
      exact (colimit.w_apply sphereLevels.levels (homOfLE h) x).symm }⟩

/-- Characterisation (Proposition 8.4, printed p. 174, pdf p. 175): the `M`-action is tame, `f`
fixing `{1, …, n}` fixes every class represented in level `n`. -/
theorem naiveAction_isTame {D : LevelHomotopy.{0}} (A : D.NaiveAction) : IsTame A.ρ := by
  intro v
  obtain ⟨n, x, rfl⟩ := Concrete.colimit_exists_rep D.levels v
  refine ⟨n, fun f hf => ?_⟩
  rw [A.ρ_ι f le_rfl 1 fun j => by rw [Perm.one_apply, Fin.val_castLE, hf j j.2]]
  simp [homOfLE_refl]

/-- `M` acts trivially on `π̂_0 𝕊 = ℤ`. -/
theorem sphere_naiveAction_trivial (A : sphereLevels.NaiveAction) (f : InjectionMonoid)
    (v : sphereLevels.naive) : A.ρ f v = v := by
  obtain ⟨n, x, rfl⟩ := Concrete.colimit_exists_rep sphereLevels.levels v
  have e : colimit.ι sphereLevels.levels n x = colimit.ι sphereLevels.levels 0 x :=
    colimit.w_apply sphereLevels.levels (homOfLE (Nat.zero_le n)) x
  rw [e]
  refine (A.ρ_ι f le_rfl 1 (fun j => j.elim0) x).trans ?_
  simp [homOfLE_refl]
  rfl

variable {W : Type} [AddCommGroup W]

/-- For a trivial `M`-module `W` (so `HW` is the ordinary `HW`) every `W^(n)` is `W` and
`Σₙ` acts trivially. -/
theorem eilenbergMacLaneCoefficients_trivial (n : ℕ) (w : W) (σ : Perm (Fin n))
    (x : (eilenbergMacLaneCoefficients (Representation.trivial ℤ InjectionMonoid W)).levels.obj n) :
    (∃ y : (eilenbergMacLaneCoefficients (Representation.trivial ℤ InjectionMonoid W)).levels.obj n,
      (y : filtration (Representation.trivial ℤ InjectionMonoid W) n).1 = w) ∧
    (eilenbergMacLaneCoefficients (Representation.trivial ℤ InjectionMonoid W)).act n σ x = x :=
  ⟨⟨⟨w, fun _ _ => rfl⟩, rfl⟩, Subtype.ext rfl⟩

/-- The tuple `(1) ∈ I_1`, i.e. `0 ↦ 0`. -/
def tupleZero : Fin 1 ↪ ℕ := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩

/-- Characterisation in its easiest instance: in `P_1`, the basis element `e_(1)` lies in the level
`W^(1)` of the coefficients of `HP_1`. -/
theorem eilenbergMacLaneCoefficients_tuple_mem :
    ∃ x : (eilenbergMacLaneCoefficients (tupleRep 1)).levels.obj 1,
      (x : filtration (tupleRep 1) 1).1 = MonoidAlgebra.single tupleZero 1 := by
  refine ⟨⟨MonoidAlgebra.single tupleZero 1, fun f hf => ?_⟩, rfl⟩
  have h0 : f.1 0 = 0 := by
    by_contra hne
    unfold fixLength at hf
    exact absurd (Nat.cast_le.1 (hf.trans (iInf₂_le 0 hne))) (by omega)
  rw [tupleRep, Representation.ofMulAction_single]
  congr 1
  ext j
  exact h0

/-- Non-instance: `e_(1)` is not in `W^(0)` (it is moved by `i ↦ i + 1`). -/
theorem eilenbergMacLaneCoefficients_tuple_not_mem :
    ¬ ∃ x : (eilenbergMacLaneCoefficients (tupleRep 1)).levels.obj 0,
      (x : filtration (tupleRep 1) 0).1 = MonoidAlgebra.single tupleZero 1 := by
  rintro ⟨x, hx⟩
  have h := x.2 ⟨Nat.succ, Nat.succ_injective⟩ zero_le
  rw [hx, tupleRep, Representation.ofMulAction_single,
    MonoidAlgebra.single_left_inj one_ne_zero] at h
  exact absurd (congrArg (fun e : Fin 1 ↪ ℕ => e 0) h) (Nat.succ_ne_zero 0)

variable {m : ℕ} (U : Rep ℤ (Perm (Fin m) × InjectionMonoid)) {V : Rep ℤ InjectionMonoid}
  (φ : U ⟶ Rep.of (twistedShift m V.ρ))

/-- Characterisation: in `ℤM⟨m⟩ ⊗_{Σₘ×M} U`, `σ ⊗ u = sgn(σ) (1 ⊗ σu)` for `σ ∈ Σₘ ⊆ M`. -/
theorem inducedShift_perm (σ : Perm (Fin m)) (u : U) :
    (Submodule.Quotient.mk (Finsupp.single (permExtend m σ) u) : InducedShift U) =
      ((Perm.sign σ : ℤˣ) : ℤ) • Submodule.Quotient.mk (Finsupp.single 1 (U.ρ (σ, 1) u)) := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ⟨1, (σ, 1), u, ?_⟩
  show _ = Finsupp.single (1 * (permExtend m σ * shiftPow m 1)) u - _
  rw [map_one, mul_one, one_mul]

/-- Characterisation: `η̂(1 ⊗ x) = φ(x)` (`η̂` is adjoint to `φ`). -/
theorem inducedShiftLift_one (u : U) :
    inducedShiftLift U φ (Submodule.Quotient.mk (Finsupp.single 1 u)) = φ.hom u := by
  show (Finsupp.lsum ℕ fun a => V.ρ a ∘ₗ φ.hom.toLinearMap) (Finsupp.single 1 u) = φ.hom u
  rw [Finsupp.lsum_single, LinearMap.comp_apply, map_one, Module.End.one_apply]
  rfl

/-- Characterisation: `η̂` is `M`-linear on generators, `η̂(fa ⊗ x) = f · η̂(a ⊗ x)`. -/
theorem inducedShiftLift_mul (f a : InjectionMonoid) (u : U) :
    inducedShiftLift U φ (Submodule.Quotient.mk (Finsupp.single (f * a) u)) =
      V.ρ f (inducedShiftLift U φ (Submodule.Quotient.mk (Finsupp.single a u))) := by
  show (Finsupp.lsum ℕ fun a => V.ρ a ∘ₗ φ.hom.toLinearMap) (Finsupp.single (f * a) u) =
    V.ρ f ((Finsupp.lsum ℕ fun a => V.ρ a ∘ₗ φ.hom.toLinearMap) (Finsupp.single a u))
  rw [Finsupp.lsum_single, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.comp_apply,
    map_mul, Module.End.mul_apply]

/-- Characterisation: `M` acts on `ℤM⟨m⟩ ⊗_{Σₘ×M} U` by left multiplication,
`f · [a ⊗ u] = [fa ⊗ u]`. -/
theorem inducedShift_rep_single (f a : InjectionMonoid) (u : U) :
    InducedShift.rep U f (Submodule.Quotient.mk (Finsupp.single a u)) =
      Submodule.Quotient.mk (Finsupp.single (f * a) u) := by
  show Submodule.Quotient.mk (Finsupp.mapDomain (f * ·) (Finsupp.single a u)) = _
  rw [Finsupp.mapDomain_single]

/-- Characterisation (8.16): the declared `η̂ = inducedShiftLift U φ` is `M`-linear,
`η̂(f · x) = f · η̂(x)` for every `x ∈ ℤM⟨m⟩ ⊗_{Σₘ×M} U`. -/
theorem inducedShiftLift_rep (f : InjectionMonoid) (x : InducedShift U) :
    inducedShiftLift U φ (InducedShift.rep U f x) = V.ρ f (inducedShiftLift U φ x) :=
  Rep.hom_comm_apply (inducedShiftLift U φ) f x

/-- Degenerate (`m = 0`): `Σ₀ × M = M` and `blockSum 0 (1, a) = a` with sign `1`, so
`[a ⊗ u] = [1 ⊗ (1, a)u]` in `ℤM⟨0⟩ ⊗_{Σ₀×M} U` (which is `U`). -/
theorem inducedShift_zero (U₀ : Rep ℤ (Perm (Fin 0) × InjectionMonoid)) (a : InjectionMonoid)
    (u : U₀) :
    (Submodule.Quotient.mk (Finsupp.single a u) : InducedShift U₀) =
      Submodule.Quotient.mk (Finsupp.single 1 (U₀.ρ (1, a) u)) := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ⟨1, (1, a), u, ?_⟩
  show _ = Finsupp.single (1 * (permExtend 0 1 * shiftPow 0 a)) u -
    ((Perm.sign (1 : Perm (Fin 0)) : ℤˣ) : ℤ) • _
  simp only [map_one, Units.val_one, one_smul, one_mul]
  rfl

universe v u

/-- A level `n + max{f(0)+1, …, f(n-1)+1}`, at least `n` and above `f(0), …, f(n-1)`. -/
def coverLevel (f : InjectionMonoid) (n : ℕ) : ℕ :=
  n + (Finset.range n).sup fun j => f.1 j + 1

/-- `n ≤ coverLevel f n`. -/
theorem le_coverLevel (f : InjectionMonoid) (n : ℕ) : n ≤ coverLevel f n :=
  Nat.le_add_right _ _

/-- `f(j) < coverLevel f n` for `j < n`. -/
theorem lt_coverLevel (f : InjectionMonoid) {n : ℕ} (j : Fin n) : f.1 j < coverLevel f n := by
  have h := Finset.le_sup (f := fun j => f.1 j + 1) (Finset.mem_range.2 j.2)
  unfold coverLevel
  omega

/-- A permutation `γ ∈ Σₘ`, `m = coverLevel f n`, agreeing with `f` on `{0, …, n-1}`. -/
theorem exists_perm_agreeing (f : InjectionMonoid) (n : ℕ) :
    ∃ γ : Perm (Fin (coverLevel f n)), ∀ j : Fin n,
      (γ (Fin.castLE (le_coverLevel f n) j) : ℕ) = f.1 j := by
  classical
  let α : Fin n ↪ Fin (coverLevel f n) :=
    ⟨fun j => ⟨f.1 j, lt_coverLevel f j⟩, fun a b h => Fin.ext (f.2 (congrArg Fin.val h))⟩
  have hc := Fin.castLE_injective (le_coverLevel f n)
  refine ⟨((Equiv.ofInjective _ hc).symm.trans (Equiv.ofInjective α α.injective)).extendSubtype,
    fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨j, rfl⟩]
  simp only [trans_apply, ofInjective_symm_apply hc j, ofInjective_apply]
  rfl

/-- A permutation of `Fin m` extending an embedding `α : Fin n ↪ Fin m`. -/
theorem exists_perm_extending_emb {n m : ℕ} (α : Fin n ↪ Fin m) (h : n ≤ m) :
    ∃ γ : Perm (Fin m), ∀ j, γ (Fin.castLE h j) = α j := by
  classical
  have hc := Fin.castLE_injective h
  refine ⟨((Equiv.ofInjective _ hc).symm.trans (Equiv.ofInjective α α.injective)).extendSubtype,
    fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨j, rfl⟩]
  simp only [trans_apply, ofInjective_symm_apply hc j, ofInjective_apply]

/-- Characterisation (Construction 8.2, independence): the signed formula determines the
`M`-action: two `NaiveAction`s on the same levels have the same `ρ`. -/
theorem naiveAction_unique {D : LevelHomotopy.{0}} (A B : D.NaiveAction) : A.ρ = B.ρ := by
  refine MonoidHom.ext fun f => LinearMap.ext fun v => ?_
  obtain ⟨n, x, rfl⟩ := Concrete.colimit_exists_rep D.levels v
  obtain ⟨γ, hγ⟩ := exists_perm_agreeing f n
  rw [A.ρ_ι f (le_coverLevel f n) γ hγ, B.ρ_ι f (le_coverLevel f n) γ hγ]

/-- Two permutations of `Fin m` agreeing on `{0, …, n-1}` give the same signed
representative `sgn(γ) γ_* ι^{m-n} x` ((8.3)). -/
theorem signed_eq_of_agree (D : LevelHomotopy.{0}) {n m : ℕ} (h : n ≤ m) (γ γ' : Perm (Fin m))
    (hγ : ∀ j, γ (Fin.castLE h j) = γ' (Fin.castLE h j)) (x : D.levels.obj n) :
    ((Perm.sign γ' : ℤˣ) : ℤ) • D.act m γ' (D.levels.map (homOfLE h) x) =
      ((Perm.sign γ : ℤˣ) : ℤ) • D.act m γ (D.levels.map (homOfLE h) x) := by
  obtain ⟨τ, rfl⟩ : ∃ τ, γ' = γ * τ := ⟨γ⁻¹ * γ', by rw [mul_inv_cancel_left]⟩
  have hτ := D.act_map h 1 τ (fun j => γ.injective (hγ j).symm) x
  simp only [map_one, Module.End.one_apply, mul_one] at hτ
  rw [Perm.sign_mul, map_mul, Module.End.mul_apply, hτ]
  simp only [map_zsmul, smul_smul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]

/-- Stabilising a signed representative, `ι^{r-m}(sgn(γ) γ_* y) = sgn(γ₂) γ₂_* ι^{r-m} y`
for `γ₂ ∈ Σ_r` extending `γ ∈ Σₘ`. -/
theorem map_signed (D : LevelHomotopy.{0}) {m r : ℕ} (h : m ≤ r) (γ : Perm (Fin m))
    (γ₂ : Perm (Fin r)) (hγ₂ : ∀ j, γ₂ (Fin.castLE h j) = Fin.castLE h (γ j))
    (y : D.levels.obj m) :
    D.levels.map (homOfLE h) (((Perm.sign γ : ℤˣ) : ℤ) • D.act m γ y) =
      ((Perm.sign γ₂ : ℤˣ) : ℤ) • D.act r γ₂ (D.levels.map (homOfLE h) y) := by
  rw [D.act_map h γ γ₂ hγ₂ y, map_zsmul, smul_smul, ← Units.val_mul, ← mul_assoc,
    Int.units_mul_self, one_mul]

/-- `ι^{r-m} ι^{m-n} = ι^{r-n}`. -/
theorem levels_map_map (D : LevelHomotopy.{0}) {n m r : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ r)
    (x : D.levels.obj n) :
    D.levels.map (homOfLE h₂) (D.levels.map (homOfLE h₁) x) =
      D.levels.map (homOfLE (h₁.trans h₂)) x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The class `[sgn(γ) γ_* ι^{m-n} x]` does not depend on `m` nor on `γ ∈ Σₘ` agreeing
with `f` on `{0, …, n-1}` (Construction 8.2, independence of the choice of `γ`). -/
theorem signed_class_indep (D : LevelHomotopy.{0}) (f : InjectionMonoid) {n m m' : ℕ}
    (h : n ≤ m) (h' : n ≤ m') (γ : Perm (Fin m)) (γ' : Perm (Fin m'))
    (hγ : ∀ j : Fin n, (γ (Fin.castLE h j) : ℕ) = f.1 j)
    (hγ' : ∀ j : Fin n, (γ' (Fin.castLE h' j) : ℕ) = f.1 j) (x : D.levels.obj n) :
    colimit.ι D.levels m (((Perm.sign γ : ℤˣ) : ℤ) • D.act m γ (D.levels.map (homOfLE h) x)) =
      colimit.ι D.levels m'
        (((Perm.sign γ' : ℤˣ) : ℤ) • D.act m' γ' (D.levels.map (homOfLE h') x)) := by
  have hr : m ≤ m + m' := Nat.le_add_right m m'
  have hr' : m' ≤ m + m' := Nat.le_add_left m' m
  obtain ⟨γ₂, hγ₂⟩ := exists_perm_extending_emb (γ.toEmbedding.trans (Fin.castLEEmb hr)) hr
  obtain ⟨γ₂', hγ₂'⟩ := exists_perm_extending_emb (γ'.toEmbedding.trans (Fin.castLEEmb hr')) hr'
  rw [← colimit.w_apply D.levels (homOfLE hr), ← colimit.w_apply D.levels (homOfLE hr'),
    map_signed D hr γ γ₂ hγ₂, map_signed D hr' γ' γ₂' hγ₂', levels_map_map, levels_map_map]
  congr 1
  refine (signed_eq_of_agree D (h.trans hr) γ₂ γ₂' (fun j => Fin.ext ?_) x).symm
  have e₁ : Fin.castLE (h.trans hr) j = Fin.castLE hr (Fin.castLE h j) := Fin.ext rfl
  have e₂ : Fin.castLE (h.trans hr) j = Fin.castLE hr' (Fin.castLE h' j) := Fin.ext rfl
  have a₁ := hγ₂ (Fin.castLE h j)
  have a₂ := hγ₂' (Fin.castLE h' j)
  have v₁ : (γ₂ (Fin.castLE (h.trans hr) j) : ℕ) = f.1 j := by
    rw [e₁, a₁]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.castLEEmb_apply,
      Fin.val_castLE, hγ]
  have v₂ : (γ₂' (Fin.castLE (h.trans hr) j) : ℕ) = f.1 j := by
    rw [e₂, a₂]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.castLEEmb_apply,
      Fin.val_castLE, hγ']
  exact v₁.trans v₂.symm

/-- Characterisation (Construction 8.2, existence): every level system carries an `M`-action obeying
the signed formula `f · [x] = [sgn(γ) γ_* ι^{m-n} x]`. -/
theorem naiveAction_nonempty (D : LevelHomotopy.{0}) : Nonempty D.NaiveAction := by
  choose γ hγ using exists_perm_agreeing
  let c (f : InjectionMonoid) (n : ℕ) : D.levels.obj n ⟶ D.naive :=
    AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => colimit.ι D.levels (coverLevel f n)
      (((Perm.sign (γ f n) : ℤˣ) : ℤ) • D.act _ (γ f n)
        (D.levels.map (homOfLE (le_coverLevel f n)) x)))
      (fun a b => by simp only [map_add, smul_add]))
  have key (f : InjectionMonoid) {n m : ℕ} (h : n ≤ m) (δ : Perm (Fin m))
      (hδ : ∀ j : Fin n, (δ (Fin.castLE h j) : ℕ) = f.1 j) (x : D.levels.obj n) :
      c f n x = colimit.ι D.levels m
        (((Perm.sign δ : ℤˣ) : ℤ) • D.act m δ (D.levels.map (homOfLE h) x)) :=
    signed_class_indep D f _ h _ δ (hγ f n) hδ x
  let cocone (f : InjectionMonoid) : Cocone D.levels :=
    { pt := D.naive
      ι :=
        { app := c f
          naturality := fun n n' g => by
            ext x
            have hn : n ≤ n' := leOfHom g
            change c f n' (D.levels.map g x) = c f n x
            refine Eq.symm
              (key f (hn.trans (le_coverLevel f n')) (γ f n') (fun j => ?_) x |>.trans ?_)
            · rw [show Fin.castLE (hn.trans (le_coverLevel f n')) j =
                Fin.castLE (le_coverLevel f n') (Fin.castLE hn j) from Fin.ext rfl, hγ f n']
              rfl
            · show _ = colimit.ι D.levels (coverLevel f n')
                (((Perm.sign (γ f n') : ℤˣ) : ℤ) • D.act _ (γ f n')
                  (D.levels.map (homOfLE (le_coverLevel f n')) (D.levels.map (homOfLE hn) x)))
              rw [levels_map_map] } }
  let r (f : InjectionMonoid) : D.naive ⟶ D.naive := colimit.desc D.levels (cocone f)
  have hr (f : InjectionMonoid) {n : ℕ} (x : D.levels.obj n) :
      r f (colimit.ι D.levels n x) = c f n x := by
    rw [← ConcreteCategory.comp_apply, colimit.ι_desc]
  have one : (r 1).hom.toIntLinearMap = 1 := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨n, x, rfl⟩ := Concrete.colimit_exists_rep D.levels v
    show r 1 (colimit.ι D.levels n x) = colimit.ι D.levels n x
    rw [hr, key 1 le_rfl 1 (fun j => rfl) x]
    simp only [Units.val_one, one_smul, map_one, Module.End.one_apply, homOfLE_refl,
      CategoryTheory.Functor.map_id, AddCommGrpCat.id_apply]
  have mul (f g : InjectionMonoid) :
      (r (f * g)).hom.toIntLinearMap = (r f).hom.toIntLinearMap * (r g).hom.toIntLinearMap := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨n, x, rfl⟩ := Concrete.colimit_exists_rep D.levels v
    show r (f * g) (colimit.ι D.levels n x) = r f (r g (colimit.ι D.levels n x))
    have hm := le_coverLevel g n
    have hr' := le_coverLevel f (coverLevel g n)
    obtain ⟨γ₂, hγ₂⟩ := exists_perm_extending_emb
      ((γ g n).toEmbedding.trans (Fin.castLEEmb hr')) hr'
    rw [hr, hr, show c g n x = colimit.ι D.levels (coverLevel g n)
        (((Perm.sign (γ g n) : ℤˣ) : ℤ) • D.act _ (γ g n) (D.levels.map (homOfLE hm) x)) from rfl,
      hr, show c f (coverLevel g n) _ =
        colimit.ι D.levels (coverLevel f (coverLevel g n)) _ from rfl,
      map_signed D hr' (γ g n) γ₂ hγ₂, levels_map_map,
      map_zsmul (D.act (coverLevel f (coverLevel g n)) (γ f (coverLevel g n))),
      ← Module.End.mul_apply, ← map_mul,
      smul_smul, ← Units.val_mul, ← Perm.sign_mul]
    refine key (f * g) (hm.trans hr') _ (fun j => ?_) x
    rw [Perm.mul_apply, show Fin.castLE (hm.trans hr') j =
      Fin.castLE hr' (Fin.castLE hm j) from Fin.ext rfl, hγ₂]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.castLEEmb_apply]
    rw [hγ f (coverLevel g n), hγ g n]
    rfl
  let ρ : Representation ℤ InjectionMonoid D.naive :=
    { toFun := fun f => (r f).hom.toIntLinearMap
      map_one' := one
      map_mul' := mul }
  exact ⟨{ ρ := ρ
           ρ_ι := fun f {_ _} h δ hδ x => (hr f x).trans (key f h δ hδ x) }⟩

/-- Characterisation (`π̂_k f` is `M`-linear): `colim f_*` commutes with the `M`-actions. -/
theorem levelSetting_colimMap_action {C : Type u} [Category.{v} C] {S : HomotopySetting.{0} C}
    (P : LevelSetting S) (k : ℤ) {X Y : C} (f : X ⟶ Y) (g : InjectionMonoid)
    (v : (P.homotopy k X).naive) :
    colimMap (P.homotopyMap k f) ((P.action k X).ρ g v) =
      (P.action k Y).ρ g (colimMap (P.homotopyMap k f) v) := by
  obtain ⟨n, x, rfl⟩ := Concrete.colimit_exists_rep (P.homotopy k X).levels v
  obtain ⟨γ, hγ⟩ := exists_perm_agreeing g n
  have e (r : ℕ) (y : (P.homotopy k X).levels.obj r) :
      colimMap (P.homotopyMap k f) (colimit.ι (P.homotopy k X).levels r y) =
        colimit.ι (P.homotopy k Y).levels r ((P.homotopyMap k f).app r y) := by
    rw [← ConcreteCategory.comp_apply, ι_colimMap, ConcreteCategory.comp_apply]
  rw [(P.action k X).ρ_ι g (le_coverLevel g n) γ hγ, e, e,
    (P.action k Y).ρ_ι g (le_coverLevel g n) γ hγ, map_zsmul, P.homotopyMap_act,
    ← ConcreteCategory.comp_apply, (P.homotopyMap k f).naturality, ConcreteCategory.comp_apply]

/-- Characterisation (the levels carry the action): on constant levels `A` with identity
stabilisations and `γ_* = sgn(γ)`, a `NaiveAction` exists and every one is trivial, since
`sgn(γ) · sgn(γ) = 1`; a nontrivial `M`-action needs other levels. -/
theorem constLevels_naiveAction_trivial (A : AddCommGrpCat.{0}) :
    ∃ D : LevelHomotopy.{0}, D.levels = (Functor.const ℕ).obj A ∧
      (∀ n σ (x : D.levels.obj n), D.act n σ x = ((Perm.sign σ : ℤˣ) : ℤ) • x) ∧
      Nonempty D.NaiveAction ∧
      ∀ (N : D.NaiveAction) (f : InjectionMonoid) (v : D.naive), N.ρ f v = v := by
  let D : LevelHomotopy.{0} :=
    { levels := (Functor.const ℕ).obj A
      act _ :=
        { toFun σ := ((Perm.sign σ : ℤˣ) : ℤ) • LinearMap.id
          map_one' := by
            ext
            simp only [Functor.const_obj_obj, Perm.sign_one, Units.val_one,
              ← Module.End.one_eq_id, one_smul, Module.End.one_apply]
          map_mul' σ τ := by
            ext
            simp only [Functor.const_obj_obj, Perm.sign_mul, Units.val_mul,
              ← Module.End.one_eq_id, mul_smul, zsmul_eq_mul, mul_one, Module.End.mul_apply,
              Module.End.intCast_apply, map_smul] }
      act_map _ σ γ _ x := by
        show ((Perm.sign γ : ℤˣ) : ℤ) • x = ((Perm.sign γ * Perm.sign σ : ℤˣ) : ℤ) •
          (((Perm.sign σ : ℤˣ) : ℤ) • x)
        rw [smul_smul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one] }
  let T : D.NaiveAction :=
    { ρ := Representation.trivial ℤ _ _
      ρ_ι f n m h γ _ x := by
        show colimit.ι D.levels n x = colimit.ι D.levels m
          (((Perm.sign γ : ℤˣ) : ℤ) • (((Perm.sign γ : ℤˣ) : ℤ) • x))
        rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
        exact (colimit.w_apply D.levels (homOfLE h) x).symm }
  refine ⟨D, rfl, fun _ _ _ => rfl, ⟨T⟩, fun N f v => ?_⟩
  rw [naiveAction_unique N T]
  rfl

/-- Characterisation (the adjunction, injective half): `φ` is recovered from `inducedShiftLift U φ`
on `1 ⊗ u`. -/
theorem inducedShiftLift_injective (ψ : U ⟶ Rep.of (twistedShift m V.ρ))
    (h : inducedShiftLift U φ = inducedShiftLift U ψ) : φ = ψ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun u => ?_))
  have e := congrArg (fun F => F (Submodule.Quotient.mk (Finsupp.single 1 u) : InducedShift U)) h
  exact (inducedShiftLift_one U φ u).symm.trans (e.trans (inducedShiftLift_one U ψ u))

/-- Characterisation (the adjunction, surjective half): every `M`-map `ψ` out of
`ℤM⟨m⟩ ⊗_{Σₘ×M} U` is `inducedShiftLift U φ` for the `Σₘ × M`-map `φ(u) = ψ[1 ⊗ u]`. -/
theorem inducedShiftLift_surjective (ψ : Rep.of (InducedShift.rep U) ⟶ V) :
    ∃ φ : U ⟶ Rep.of (twistedShift m V.ρ), inducedShiftLift U φ = ψ := by
  have rel (p : Perm (Fin m) × InjectionMonoid) (u : U) :
      (Submodule.Quotient.mk (Finsupp.single 1 (U.ρ p u)) : InducedShift U) =
        ((Perm.sign p.1 : ℤˣ) : ℤ) • InducedShift.rep U (blockSum m p)
          (Submodule.Quotient.mk (Finsupp.single 1 u)) := by
    have h : (Submodule.Quotient.mk (Finsupp.single (blockSum m p) u) : InducedShift U) =
        ((Perm.sign p.1 : ℤˣ) : ℤ) • Submodule.Quotient.mk (Finsupp.single 1 (U.ρ p u)) := by
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨1, p, u, by rw [one_mul]⟩
    rw [inducedShift_rep_single, mul_one, h, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul]
  let L : U →ₗ[ℤ] V := ψ.hom.toLinearMap ∘ₗ (balancing U).mkQ ∘ₗ Finsupp.lsingle 1
  refine ⟨ConcreteCategory.ofHom (C := Rep ℤ (Perm (Fin m) × InjectionMonoid))
    (L.intertwiningMap_of_isIntertwiningMap U.ρ (twistedShift m V.ρ) fun p u => ?_), ?_⟩
  · show ψ.hom (Submodule.Quotient.mk (Finsupp.single 1 (U.ρ p u))) =
      ((Perm.sign p.1 : ℤˣ) : ℤ) • V.ρ (blockSum m p)
        (ψ.hom (Submodule.Quotient.mk (Finsupp.single 1 u)))
    rw [rel, map_zsmul, Rep.hom_comm_apply]
  · refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun a u => ?_)))
    have h1 : (Submodule.Quotient.mk (Finsupp.single a u) : InducedShift U) =
        InducedShift.rep U a (Submodule.Quotient.mk (Finsupp.single 1 u)) := by
      rw [inducedShift_rep_single, mul_one]
    show inducedShiftLift U _ (Submodule.Quotient.mk (Finsupp.single a u)) =
      ψ.hom (Submodule.Quotient.mk (Finsupp.single a u))
    rw [h1, inducedShiftLift_rep, inducedShiftLift_one]
    exact (Rep.hom_comm_apply ψ a _).symm

end SymmetricSpectrum.Sanity

namespace SymmetricSpectrum.Sanity

open CategoryTheory Limits Equiv InjectionMonoid

/-- The coefficient system of the integral Eilenberg-Mac Lane spectrum `Hℤ`: the trivial
`M`-module `ℤ`, so every level `ℤ^(n)` is `ℤ` and every `Σₙ` acts trivially (degenerate).
See more: Schwede, Symmetric spectra, Example 8.10, printed p. 177, pdf p. 178, where `Hℤ` is
treated as the Eilenberg-Mac Lane spectrum of a trivial `M`-module. -/
def hzCoeffs : CoefficientSystem.{0} :=
  eilenbergMacLaneCoefficients (Representation.trivial ℤ InjectionMonoid ℤ)

/-- The coefficient system `n ↦ P_1^(n)` of `HP_1`, for the tame `M`-module `P_1 = ℤ[I_1]` of
Example 8.9 (pdf p. 178), with basis the points `i ∈ ω` and `f · e_i = e_{f(i)}`;
`Σₙ` permutes `e_0, …, e_{n-1}`.
Basic facts about the filtration of this module (Example 8.9), namely which tuples lie in it:
`eilenbergMacLaneCoefficients_tuple_mem`, `eilenbergMacLaneCoefficients_tuple_not_mem`.
See more: Schwede, Symmetric spectra, Example 8.10, printed p. 177, pdf p. 178, where `HP_1` is
built from this coefficient system. -/
def pOneCoeffs : CoefficientSystem.{0} := eilenbergMacLaneCoefficients (tupleRep 1)

/-- The point `i ∈ ω` as the `1`-tuple `(i) ∈ I_1`. -/
def pointTuple (i : ℕ) : Fin 1 ↪ ℕ := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- An injection moving some `i < n` has filtration below `n`. -/
theorem fixes_of_le_fixLength {n : ℕ} {f : InjectionMonoid} (hf : (n : ℕ∞) ≤ fixLength f)
    {i : ℕ} (hi : i < n) : f.1 i = i := by
  by_contra hne
  unfold fixLength at hf
  exact absurd (Nat.cast_le.1 (hf.trans (iInf₂_le i hne))) (by omega)

/-- The basis element `e_i` of `P_1` lies in the filtration level `P_1^(n)` for `i < n`. -/
theorem single_mem_filtration {n i : ℕ} (hi : i < n) (a : ℤ) :
    MonoidAlgebra.single (pointTuple i) a ∈ filtration (tupleRep 1) n := fun f hf => by
  rw [tupleRep, Representation.ofMulAction_single]
  congr 1
  ext j
  exact fixes_of_le_fixLength hf hi

/-- The filtration levels of any `M`-module increase with `n`. -/
theorem filtration_le_of_le {W : Type} [AddCommGroup W] {_ : Module ℤ W}
    (ρ : Representation ℤ InjectionMonoid W) {n m : ℕ} (h : n ≤ m) :
    filtration ρ n ≤ filtration ρ m := fun _ hx f hf => hx f ((Nat.cast_le.2 h).trans hf)

/-- `P_1` is tame: every element lies in some filtration level `P_1^(n)`. -/
theorem tupleRep_one_tame (x : MonoidAlgebra ℤ (Fin 1 ↪ ℕ)) :
    ∃ n, x ∈ filtration (tupleRep 1) n := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, add_mem (filtration_le_of_le _ (le_max_left a b) ha)
      (filtration_le_of_le _ (le_max_right a b) hb)⟩
  | single t r =>
    refine ⟨t 0 + 1, ?_⟩
    have ht : t = pointTuple (t 0) := by
      ext j
      rw [Subsingleton.elim j 0]
      rfl
    rw [ht]
    exact single_mem_filtration (Nat.lt_succ_self _) r

/-- `π^0 HA` for a coefficient system `A`: the levels of `A`, with `γ ∈ Σₙ` acting diagonally,
by its action on `Aₙ` and by `sgn(γ)` on the sphere coordinates of `Sⁿ`. -/
def linearLevels (A : CoefficientSystem.{0}) : LevelHomotopy.{0} where
  levels := A.levels
  act n :=
    { toFun σ := ((Perm.sign σ : ℤˣ) : ℤ) • A.act n σ
      map_one' := by rw [map_one, map_one, Units.val_one, one_smul]
      map_mul' σ τ := by
        rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm] }
  act_map h σ γ hγ x := by
    change ((Perm.sign γ : ℤˣ) : ℤ) • A.act _ γ (A.levels.map (homOfLE h) x) =
      ((Perm.sign γ * Perm.sign σ : ℤˣ) : ℤ) •
        A.levels.map (homOfLE h) (((Perm.sign σ : ℤˣ) : ℤ) • A.act _ σ x)
    rw [A.act_map h σ γ hγ, map_zsmul, smul_smul, ← Units.val_mul, mul_assoc,
      Int.units_mul_self, mul_one]

/-- `π^0 HP_1`: the groups `π_n (HP_1)_n = P_1^(n)` at every level (level 1 is `ℤ e_0`, not cut
to `0` for `k + n < 2`; the cut form is `tameLevels (tupleRep 1) 0`), inclusions, `γ ∈ Σₙ` acting
by `e_i ↦ sgn(γ) e_{γ(i)}`.
The action of Construction 8.2 exists on these levels and is `P_1`
(`pOneAction`, `pOne_naiveAction_iso_linear`; computed: `pOneLevels_swap`).
See more: Schwede, Symmetric spectra, Example 8.10, printed p. 177, pdf p. 178, where the
homotopy groups of `HP_1` are described. -/
def pOneLevels : LevelHomotopy.{0} := linearLevels pOneCoeffs

variable {W : Type} [AddCommGroup W] {_ : Module ℤ W} (ρ : Representation ℤ InjectionMonoid W)

/-- The cocone of inclusions `W^(n) ⊆ W`. -/
def unionCocone : Cocone (eilenbergMacLaneCoefficients ρ).levels where
  pt := AddCommGrpCat.of W
  ι :=
    { app n := AddCommGrpCat.ofHom (filtration ρ n).subtype
      naturality _ _ _ := rfl }

/-- A cocone under `n ↦ W^(n)` takes the same value on `x` from every level containing `x`. -/
theorem filtrationCocone_eq (s : Cocone (eilenbergMacLaneCoefficients ρ).levels) {n m : ℕ} (x : W)
    (hn : x ∈ filtration ρ n) (hm : x ∈ filtration ρ m) :
    s.ι.app n ⟨x, hn⟩ = s.ι.app m ⟨x, hm⟩ := by
  rw [← s.w (homOfLE (le_max_left n m)), ← s.w (homOfLE (le_max_right n m))]
  rfl

/-- For tame `W`, `W = ⋃ₙ W^(n)` is the colimit of its filtration levels. -/
def unionIsColimit (tame : ∀ x : W, ∃ n, x ∈ filtration ρ n) : IsColimit (unionCocone ρ) where
  desc s := AddCommGrpCat.ofHom
    { toFun x := s.ι.app (tame x).choose ⟨x, (tame x).choose_spec⟩
      map_zero' := by
        rw [filtrationCocone_eq ρ s 0 _ (zero_mem (filtration ρ 0))]
        exact map_zero (s.ι.app 0).hom
      map_add' x y := by
        have hx := (tame x).choose_spec
        have hy := (tame y).choose_spec
        have hxy := (tame (x + y)).choose_spec
        let K := (tame x).choose ⊔ (tame y).choose
        have hxK : x ∈ filtration ρ K := filtration_le_of_le ρ (le_max_left _ _) hx
        have hyK : y ∈ filtration ρ K := filtration_le_of_le ρ (le_max_right _ _) hy
        rw [filtrationCocone_eq ρ s x hx hxK, filtrationCocone_eq ρ s y hy hyK,
          filtrationCocone_eq ρ s (x + y) hxy (add_mem hxK hyK)]
        exact (s.ι.app K).hom.map_add (⟨x, hxK⟩ : filtration ρ K) ⟨y, hyK⟩ }
  fac s n := by
    ext ⟨x, hx⟩
    exact filtrationCocone_eq ρ s x _ hx
  uniq s m hm := by
    ext x
    exact ConcreteCategory.congr_hom (hm (tame x).choose) ⟨x, (tame x).choose_spec⟩

/-- `f x` for `x ∈ W^(n)` depends only on `f` restricted to `{1, …, n}`: it is `γ x` for any
`γ ∈ Σₘ` agreeing with `f` there.
See more: Schwede, Symmetric spectra, Lemma 8.7 (i), printed p. 176, pdf p. 177. -/
theorem apply_eq_perm (f : InjectionMonoid) {n m : ℕ} (h : n ≤ m) (γ : Perm (Fin m))
    (hγ : ∀ j : Fin n, (γ (Fin.castLE h j) : ℕ) = f.1 j) (x : W) (hx : x ∈ filtration ρ n) :
    ρ f x = ρ (permExtend m γ) x := by
  have ext {m : ℕ} (σ : Perm (Fin m)) (i : ℕ) (hi : i < m) :
      (permExtend m σ).1 i = σ ⟨i, hi⟩ :=
    σ.extendDomain_apply_subtype Fin.equivSubtype hi
  have e : f = permExtend m γ * (permExtend m γ⁻¹ * f) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have fix : ∀ i < n, (permExtend m γ⁻¹ * f).1 i = i := fun i hin => by
    show (permExtend m γ⁻¹).1 (f.1 i) = i
    have hfi : f.1 i = γ ⟨i, lt_of_lt_of_le hin h⟩ := (hγ ⟨i, hin⟩).symm
    rw [hfi, ext γ⁻¹ _ (γ ⟨i, _⟩).2, Fin.eta]
    simp only [Perm.coe_inv, symm_apply_apply]
  rw [e, map_mul, Module.End.mul_apply]
  refine congrArg _ (hx _ ?_)
  unfold fixLength
  exact le_iInf₂ fun i hi => Nat.cast_le.2 (not_lt.1 fun hin => hi (fix i hin))

/-- `colim_n W^(n) ≅ W` for a tame `M`-module `W`. -/
def unionIso (tame : ∀ x : W, ∃ n, x ∈ filtration ρ n) :
    colimit (eilenbergMacLaneCoefficients ρ).levels ≅ AddCommGrpCat.of W :=
  colimit.isoColimitCocone ⟨_, unionIsColimit ρ tame⟩

/-- The class of `x ∈ W^(n)` in `colim_n W^(n)` goes to `x ∈ W`. -/
theorem unionIso_hom_ι (tame : ∀ x : W, ∃ n, x ∈ filtration ρ n) (n : ℕ)
    (x : (eilenbergMacLaneCoefficients ρ).levels.obj n) :
    (unionIso ρ tame).hom (colimit.ι (eilenbergMacLaneCoefficients ρ).levels n x) =
      (show filtration ρ n from x).1 :=
  ConcreteCategory.congr_hom (colimit.isoColimitCocone_ι_hom ⟨_, unionIsColimit ρ tame⟩ n) x

/-- The `M`-action on `π̂_0 HW = colim_n W^(n)`: the action of `M` on `W` through `unionIso`. -/
def linearAction (tame : ∀ x : W, ∃ n, x ∈ filtration ρ n) :
    (linearLevels (eilenbergMacLaneCoefficients ρ)).NaiveAction where
  ρ :=
    { toFun f := ((unionIso ρ tame).inv.hom.comp
        ((ρ f).toAddMonoidHom.comp (unionIso ρ tame).hom.hom)).toIntLinearMap
      map_one' := LinearMap.ext fun v => by
        show (unionIso ρ tame).inv (ρ 1 ((unionIso ρ tame).hom v)) = v
        rw [map_one, Module.End.one_apply, Iso.hom_inv_id_apply]
      map_mul' f g := LinearMap.ext fun v => by
        show (unionIso ρ tame).inv (ρ (f * g) ((unionIso ρ tame).hom v)) =
          (unionIso ρ tame).inv (ρ f ((unionIso ρ tame).hom
            ((unionIso ρ tame).inv (ρ g ((unionIso ρ tame).hom v)))))
        rw [Iso.inv_hom_id_apply, map_mul, Module.End.mul_apply] }
  ρ_ι f n m h γ hγ x := by
    set w := (eilenbergMacLaneCoefficients ρ).act m γ
      ((eilenbergMacLaneCoefficients ρ).levels.map (homOfLE h) x) with hw
    show (unionIso ρ tame).inv (ρ f ((unionIso ρ tame).hom
        (colimit.ι (eilenbergMacLaneCoefficients ρ).levels n x))) =
      colimit.ι (eilenbergMacLaneCoefficients ρ).levels m
        (((Perm.sign γ : ℤˣ) : ℤ) • (((Perm.sign γ : ℤˣ) : ℤ) • w))
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    refine (congrArg (fun y => (unionIso ρ tame).inv (ρ f y)) (unionIso_hom_ι ρ tame n x)).trans ?_
    refine (congrArg (unionIso ρ tame).inv (apply_eq_perm ρ f h γ hγ _ x.2)).trans ?_
    exact (congrArg (unionIso ρ tame).inv (unionIso_hom_ι ρ tame m w)).symm.trans
      (Iso.hom_inv_id_apply _ _)

/-- The `M`-action on `π̂_0 HP_1 ≅ P_1`: `f · [e_i] = [e_{f(i)}]`.
See more: Schwede, Symmetric spectra, Construction 8.2, printed p. 173, pdf p. 174, which defines
the `M`-action on the homotopy groups of a symmetric spectrum. -/
def pOneAction : pOneLevels.NaiveAction := linearAction (tupleRep 1) tupleRep_one_tame

/-- The `M`-action on `π̂_0 𝕊 = ℤ` (degenerate: `M` acts trivially). -/
def sphereAction : sphereLevels.NaiveAction where
  ρ := Representation.trivial ℤ _ _
  ρ_ι f n m h γ _ x := by
    show colimit.ι sphereLevels.levels n x = colimit.ι sphereLevels.levels m
      (((Perm.sign γ : ℤˣ) : ℤ) • (((Perm.sign γ : ℤˣ) : ℤ) • x))
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    exact (colimit.w_apply sphereLevels.levels (homOfLE h) x).symm

/-- By construction of `linearAction`: ρ is `tupleRep 1` carried through `unionIso`.
See more: Schwede, Symmetric spectra, Example 8.10, printed p. 177, pdf p. 178, identifying the
`M`-action on `π̂_0 HP_1` with `P_1`. -/
theorem pOne_naive_iso_linear (f : InjectionMonoid) (v : pOneLevels.naive) :
    (unionIso (tupleRep 1) tupleRep_one_tame).hom (pOneAction.ρ f v) =
      tupleRep 1 f ((unionIso (tupleRep 1) tupleRep_one_tame).hom v) :=
  Iso.inv_hom_id_apply _ _

/-- The basis elements `e_i`, `e_j` of `P_1` differ for `i ≠ j`. -/
theorem single_tuple_ne {i j : ℕ} (hij : i ≠ j) :
    MonoidAlgebra.single (pointTuple i) (1 : ℤ) ≠ MonoidAlgebra.single (pointTuple j) 1 := fun h =>
  hij (congrArg (fun e : Fin 1 ↪ ℕ => e 0) ((MonoidAlgebra.single_left_inj one_ne_zero).1 h))

/-- Separation from `sphereAction`, where `M` acts trivially: the shift `i ↦ i + 1` moves the
class of `e_0` in `π̂_0 HP_1`.
See more: Schwede, Symmetric spectra, Example 8.9, printed p. 177, pdf p. 178. The example there
concerns the `M`-action on `π̂_0 HP_1`. Here some injection `f` and some element `v` of the naive
levels satisfy `ρ f v ≠ v`, so the action is nontrivial. -/
theorem pOneAction_nontrivial :
    ∃ (f : InjectionMonoid) (v : pOneLevels.naive), pOneAction.ρ f v ≠ v := by
  refine ⟨⟨Nat.succ, Nat.succ_injective⟩,
    (unionIso (tupleRep 1) tupleRep_one_tame).inv (MonoidAlgebra.single (pointTuple 0) 1),
    fun h => ?_⟩
  have h' := (pOne_naive_iso_linear _ _).symm.trans
    (congrArg (unionIso (tupleRep 1) tupleRep_one_tame).hom h)
  have h'' : tupleRep 1 ⟨Nat.succ, Nat.succ_injective⟩ (MonoidAlgebra.single (pointTuple 0) 1) =
      MonoidAlgebra.single (pointTuple 0) 1 :=
    (congrArg _ (Iso.inv_hom_id_apply (unionIso (tupleRep 1) tupleRep_one_tame) _).symm).trans
      (h'.trans (Iso.inv_hom_id_apply _ _))
  rw [tupleRep, Representation.ofMulAction_single] at h''
  exact single_tuple_ne (Nat.succ_ne_zero 0) h''

/-- `(0 1) ∈ Σ₂` sends `e_0 ∈ P_1^(2)` to `e_1`. -/
theorem pOneCoeffs_swap :
    (show filtration (tupleRep 1) 2 from pOneCoeffs.act 2 (swap 0 1)
      ⟨MonoidAlgebra.single (pointTuple 0) 1, single_mem_filtration (by omega) 1⟩).1 =
      MonoidAlgebra.single (pointTuple 1) 1 := by
  show tupleRep 1 (permExtend 2 (swap 0 1)) (MonoidAlgebra.single (pointTuple 0) 1) = _
  rw [tupleRep, Representation.ofMulAction_single]
  congr 1

/-- Separation from `hzCoeffs`, on which every `Σₙ` acts trivially: `(0 1) ∈ Σ₂` moves `e_0`
in `P_1^(2)`. -/
theorem pOneCoeffs_act_ne : ∃ x : pOneCoeffs.levels.obj 2, pOneCoeffs.act 2 (swap 0 1) x ≠ x :=
  ⟨⟨MonoidAlgebra.single (pointTuple 0) 1, single_mem_filtration (by omega) 1⟩, fun h =>
    single_tuple_ne one_ne_zero (pOneCoeffs_swap.symm.trans (congrArg Subtype.val h))⟩

/-- Schwede's (8.3): the field `act_map` at `σ = 1`, which holds in every `LevelHomotopy`. Read at
`π^0 HP_1`: if `γ ∈ Σₘ` fixes `{1, …, n}`, then `γ_* ι^{m-n} x` is `sgn(γ) ι^{m-n} x`.
See more: Schwede, Symmetric spectra, Construction 8.2, printed p. 173, pdf p. 174. The condition
there relates the action of a permutation that fixes the first `n` letters to the map from level
`n` to level `m`. Here that permutation acts on the image of `x` by its sign. -/
theorem pOneLevels_fix {n m : ℕ} (h : n ≤ m) (γ : Perm (Fin m))
    (hγ : ∀ j, γ (Fin.castLE h j) = Fin.castLE h j) (x : pOneLevels.levels.obj n) :
    pOneLevels.act m γ (pOneLevels.levels.map (homOfLE h) x) =
      ((Perm.sign γ : ℤˣ) : ℤ) • pOneLevels.levels.map (homOfLE h) x := by
  rw [pOneLevels.act_map h 1 γ hγ x, map_one (pOneLevels.act n), Module.End.one_apply,
    Perm.sign_one, mul_one]

/-- Separation from `sphereLevels`, where `γ` acts by the scalar `sgn(γ)`: on `π_2 (HP_1)_2`,
`(0 1)` does not act as `sgn(0 1) = -1`. -/
theorem pOneLevels_act_ne : ∃ x : pOneLevels.levels.obj 2,
    pOneLevels.act 2 (swap 0 1) x ≠ ((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) • x := by
  obtain ⟨x, hx⟩ := pOneCoeffs_act_ne
  refine ⟨x, fun h => hx ?_⟩
  have h1 : pOneLevels.act 2 (swap 0 1) x =
      ((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) • pOneCoeffs.act 2 (swap 0 1) x := rfl
  rw [h1] at h
  have e (y : pOneCoeffs.levels.obj 2) :
      ((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) • ((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) •
        y = y := by
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  exact (e _).symm.trans ((congrArg (((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) • ·) h).trans
    (e x))

/-- At `π^0 HP_1`: `(0 1) ∈ Σ₂` sends `e_0 ∈ π_2 (HP_1)_2` to `-e_1`, the permutation of the
basis element times the sign of the sphere coordinates. -/
theorem pOneLevels_swap :
    (show filtration (tupleRep 1) 2 from pOneLevels.act 2 (swap 0 1)
      ⟨MonoidAlgebra.single (pointTuple 0) 1, single_mem_filtration (by omega) 1⟩).1 =
      -MonoidAlgebra.single (pointTuple 1) 1 := by
  change ((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) •
      (show filtration (tupleRep 1) 2 from pOneCoeffs.act 2 (swap 0 1)
        ⟨MonoidAlgebra.single (pointTuple 0) 1, single_mem_filtration (by omega) 1⟩).1 = _
  rw [pOneCoeffs_swap, Perm.sign_swap (by decide), Units.val_neg, Units.val_one, neg_one_smul]

/-- Every injection `f`, restricted to `{1, …, n}`, is the restriction of some `γ ∈ Σₘ` with
`m ≥ n`. -/
theorem exists_perm_extending_injection (f : InjectionMonoid) (n : ℕ) :
    ∃ (m : ℕ) (h : n ≤ m) (γ : Perm (Fin m)),
      ∀ j : Fin n, (γ (Fin.castLE h j) : ℕ) = f.1 j := by
  classical
  have hf : ∀ j < n, f.1 j < n + (Finset.range n).sup f.1 + 1 := fun j hj => by
    have := Finset.le_sup (f := f.1) (Finset.mem_range.2 hj)
    omega
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq
    (α := Fin (n + (Finset.range n).sup f.1 + 1))
    (t := Finset.range (n + (Finset.range n).sup f.1 + 1)) (s := {i | (i : ℕ) < n})
    (f := fun i => f.1 i) (by rw [Fintype.card_fin, Finset.card_range])
    (fun i hi => Finset.mem_range.2 (hf _ hi)) (fun _ _ _ _ hij => Fin.ext (f.2 hij))
  refine ⟨_, by omega, g.trans ((Equiv.subtypeEquivRight fun _ => Finset.mem_range).trans
    Fin.equivSubtype.symm), fun j => ?_⟩
  exact hg (Fin.castLE _ j) j.2

/-- A `NaiveAction` is determined by its level groups: any two agree, since every `f ∈ M`
agrees on `{1, …, n}` with some `γ ∈ Σₘ` and the field `ρ_ι` fixes `f · [x]` through `γ`. -/
theorem naiveAction_ρ_eq {D : LevelHomotopy.{0}} (A B : D.NaiveAction) (f : InjectionMonoid)
    (v : D.naive) : A.ρ f v = B.ρ f v := by
  obtain ⟨n, x, rfl⟩ := Concrete.colimit_exists_rep D.levels v
  obtain ⟨m, h, γ, hγ⟩ := exists_perm_extending_injection f n
  rw [A.ρ_ι f h γ hγ x, B.ρ_ι f h γ hγ x]

/-- Schwede's first assertion at `HP_1`, for every action of Construction 8.2 on these levels:
`π̂_0 HP_1 ≅ P_1` as `M`-modules.
See more: Schwede, Symmetric spectra, Example 8.10, printed p. 177, pdf p. 178. The example
identifies `π̂_0` of an Eilenberg–MacLane spectrum with the underlying `M`-module. Here the
isomorphism `unionIso` commutes with the action `A.ρ f` and with `tupleRep 1 f`. -/
theorem pOne_naiveAction_iso_linear (A : pOneLevels.NaiveAction) (f : InjectionMonoid)
    (v : pOneLevels.naive) :
    (unionIso (tupleRep 1) tupleRep_one_tame).hom (A.ρ f v) =
      tupleRep 1 f ((unionIso (tupleRep 1) tupleRep_one_tame).hom v) := by
  rw [naiveAction_ρ_eq A pOneAction]
  exact pOne_naive_iso_linear f v

section Graded

open Canon.Models.GradedHomotopySetting

/-- `γ ∈ Σₙ` acts on `π_{k+n} Xₙ` by `sgn(γ)`. -/
def lvlAct (k : ℤ) (G : AddCommGrpCat.{0}) (n : ℕ) :
    Representation ℤ (Perm (Fin n)) ((lvlFun k G).obj n) where
  toFun σ := ((Perm.sign σ : ℤˣ) : ℤ) • LinearMap.id
  map_one' := by ext; simp [← Module.End.one_eq_id]
  map_mul' σ τ := by ext; simp [mul_smul, ← Module.End.one_eq_id]

/-- `π^k X` of the graded model: `X_k` from level `2 - k` on, `γ_* = sgn(γ)`. -/
def levelHomotopy (k : ℤ) (G : AddCommGrpCat.{0}) : LevelHomotopy.{0} where
  levels := lvlFun k G
  act := lvlAct k G
  act_map {n} _ _ σ γ _ x := Subtype.ext (by
    change ((Perm.sign γ : ℤˣ) : ℤ) • (show lvl k n G from x).1 =
      ((Perm.sign γ * Perm.sign σ : ℤˣ) : ℤ) •
        (((Perm.sign σ : ℤˣ) : ℤ) • (show lvl k n G from x).1)
    rw [smul_smul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one])

/-- The trivial `M`-action on `π̂_k` of the graded model satisfies Schwede's formula. -/
def levelAction (k : ℤ) (G : AddCommGrpCat.{0}) : (levelHomotopy k G).NaiveAction where
  ρ := Representation.trivial ℤ _ _
  ρ_ι f n m h γ _ x := by
    change colimit.ι (lvlFun k G) n x = colimit.ι (lvlFun k G) m
      (((Perm.sign γ : ℤˣ) : ℤ) • (((Perm.sign γ : ℤˣ) : ℤ) • (lvlFun k G).map (homOfLE h) x))
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    exact (colimit.w_apply (lvlFun k G) (homOfLE h) x).symm

/-- The level homotopy groups of the graded model `Gr` of `Hℤ`-module spectra: `π_{k+n} Xₙ = X_k`
for `k + n ≥ 2`, identity stabilisations, `γ_* = sgn(γ)`, `M` acting trivially on `π̂_k X = X_k`.
See more: Schwede, Symmetric spectra, Construction 8.2. -/
def gradedLevelSetting : LevelSetting gradedSetting where
  homotopy k X := levelHomotopy k (X.obj ⟨k⟩)
  homotopyMap k _ _ f := levelMap k (f.app ⟨k⟩)
  homotopyMap_act k X Y f n γ x := Subtype.ext (by
    change f.app ⟨k⟩ (((Perm.sign γ : ℤˣ) : ℤ) • x.1) = ((Perm.sign γ : ℤˣ) : ℤ) • f.app ⟨k⟩ x.1
    exact map_zsmul _ _ _)
  homotopyMap_id _ _ := rfl
  homotopyMap_comp _ _ _ _ _ _ := rfl
  subsingleton k X n h := ⟨fun a b => Subtype.ext ((a.2 h).trans (b.2 h).symm)⟩
  action k X := levelAction k (X.obj ⟨k⟩)
  naiveIso k X := lvlIso k (X.obj ⟨k⟩)
  naiveIso_naturality k X Y f := by
    refine colimit.hom_ext fun n => ?_
    change colimit.ι (lvlFun k (X.obj ⟨k⟩)) n ≫ colimMap (levelMap k (f.app ⟨k⟩)) ≫
        (lvlIso k (Y.obj ⟨k⟩)).hom =
      colimit.ι (lvlFun k (X.obj ⟨k⟩)) n ≫ (lvlIso k (X.obj ⟨k⟩)).hom ≫ f.app ⟨k⟩
    rw [ι_colimMap_assoc, lvlIso, lvlIso]
    erw [colimit.isoColimitCocone_ι_hom, colimit.isoColimitCocone_ι_hom_assoc]
    rfl

/-- In the graded model, `π̂_k X = X_k` and every `x ∈ X_k` is the class of
`x ∈ π_{k+n} Xₙ` for `k + n ≥ 2`. -/
theorem gradedLevelSetting_naiveIso (k : ℤ) (X : Gr) (n : ℕ) (h : ¬ k + (n : ℤ) < 2)
    (x : X.obj ⟨k⟩) :
    (gradedLevelSetting.naiveIso k X).hom
      (colimit.ι (gradedLevelSetting.homotopy k X).levels n ⟨x, fun h' => absurd h' h⟩) = x := by
  change (lvlIso k (X.obj ⟨k⟩)).hom (colimit.ι (lvlFun k (X.obj ⟨k⟩)) n _) = x
  exact ConcreteCategory.congr_hom (colimit.isoColimitCocone_ι_hom
    (⟨_, lvlIsColimit k (X.obj ⟨k⟩)⟩ : ColimitCocone _) n) _

/-- Degenerate: `M` acts trivially on every `π̂_k X` of the graded model (every object is
semistable), so `gradedLevelSetting` carries the least `M`-action. -/
theorem gradedLevelSetting_action_trivial (k : ℤ) (X : Gr) (f : InjectionMonoid)
    (v : (gradedLevelSetting.homotopy k X).naive) : (gradedLevelSetting.action k X).ρ f v = v :=
  rfl

end Graded

end SymmetricSpectrum.Sanity

namespace SymmetricSpectrum.Sanity

section TameLevels

open CategoryTheory Limits Equiv InjectionMonoid Canon.Models.TameModuleLevels

variable {W : Type} [AddCommGroup W] {_ : Module ℤ W} (ρ : Representation ℤ InjectionMonoid W)

/-- The action of `γ ∈ Σₙ` on the level `n` part of `W` in degree `k`: `x ↦ sgn(γ) γ x`, the
action on `W^(n)` and the sign on the sphere coordinates. -/
def tameAct (k : ℤ) (n : ℕ) :
    Representation ℤ (Perm (Fin n)) ((chainFun (levelSub ρ k) (levelSub_mono ρ k)).obj n) where
  toFun σ := ((Perm.sign σ : ℤˣ) : ℤ) •
    (((ρ (permExtend n σ)).toAddMonoidHom.comp (levelSub ρ k n).subtype).codRestrict
      (levelSub ρ k n) fun x => perm_mem_levelSub ρ k σ x.2).toIntLinearMap
  map_one' := LinearMap.ext fun x => Subtype.ext (show
      ((Perm.sign (1 : Perm (Fin n)) : ℤˣ) : ℤ) • ρ (permExtend n 1) x.1 = x.1 by
    simp only [map_one, Units.val_one, one_smul, Module.End.one_apply])
  map_mul' σ τ := LinearMap.ext fun x => Subtype.ext (show
      ((Perm.sign (σ * τ) : ℤˣ) : ℤ) • ρ (permExtend n (σ * τ)) x.1 =
        ((Perm.sign σ : ℤˣ) : ℤ) • ρ (permExtend n σ)
          (((Perm.sign τ : ℤˣ) : ℤ) • ρ (permExtend n τ) x.1) by
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, map_zsmul, smul_smul, Units.val_mul])

/-- The underlying element of `γ · x` is `sgn(γ) γ x`. -/
theorem tameAct_val (k : ℤ) {n : ℕ} (σ : Perm (Fin n))
    (x : (chainFun (levelSub ρ k) (levelSub_mono ρ k)).obj n) :
    (show levelSub ρ k n from tameAct ρ k n σ x).1 =
      ((Perm.sign σ : ℤˣ) : ℤ) • ρ (permExtend n σ) (show levelSub ρ k n from x).1 :=
  rfl

/-- `π^k` of the `k`-fold suspended Eilenberg-Mac Lane spectrum `Sᵏ ∧ HW` of an `M`-module `W`:
the groups
`W^(n)` for `k + n ≥ 2` (`0` below), inclusions, `γ ∈ Σₙ` acting diagonally with its sign. -/
def tameLevels (k : ℤ) : LevelHomotopy.{0} where
  levels := chainFun (levelSub ρ k) (levelSub_mono ρ k)
  act := tameAct ρ k
  act_map h σ γ hγ x := Subtype.ext (by
    change ((Perm.sign γ : ℤˣ) : ℤ) • ρ (permExtend _ γ) (show levelSub ρ k _ from x).1 =
      ((Perm.sign γ * Perm.sign σ : ℤˣ) : ℤ) •
        (((Perm.sign σ : ℤˣ) : ℤ) • ρ (permExtend _ σ) (show levelSub ρ k _ from x).1)
    rw [smul_smul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
    congr 1
    exact congrArg Subtype.val ((eilenbergMacLaneCoefficients ρ).act_map h σ γ hγ ⟨x.1, x.2.1⟩))

/-- Below `k + n = 2` the level groups vanish. -/
theorem tameLevels_subsingleton (k : ℤ) (n : ℕ) (h : k + n < 2) :
    Subsingleton ((tameLevels ρ k).levels.obj n) :=
  ⟨fun a b => Subtype.ext (((show levelSub ρ k n from a).2.2 h).trans
    ((show levelSub ρ k n from b).2.2 h).symm)⟩

/-- For tame `W`, `colim_n π_{k+n} = W`. -/
def tameIso (k : ℤ) (tame : ∀ x : W, ∃ n, x ∈ filtration ρ n) :
    (tameLevels ρ k).naive ≅ AddCommGrpCat.of W :=
  chainIso (levelSub ρ k) (levelSub_mono ρ k) (levelSub_cover ρ k tame)

/-- The class of `x` in level `n` is `x ∈ W`. -/
theorem tameIso_hom_ι (k : ℤ) (tame : ∀ x : W, ∃ n, x ∈ filtration ρ n) (n : ℕ)
    (x : (tameLevels ρ k).levels.obj n) :
    (tameIso ρ k tame).hom (colimit.ι (tameLevels ρ k).levels n x) =
      (show levelSub ρ k n from x).1 :=
  chainIso_hom_ι _ _ _ n x

/-- The `M`-action on `colim_n π_{k+n} ≅ W`: the action of `M` on `W`, which satisfies Schwede's
formula `f · [x] = [sgn(γ) γ_* ι^{m-n} x]`. -/
def tameAction (k : ℤ) (tame : ∀ x : W, ∃ n, x ∈ filtration ρ n) :
    (tameLevels ρ k).NaiveAction where
  ρ :=
    { toFun f := ((tameIso ρ k tame).inv.hom.comp
        ((ρ f).toAddMonoidHom.comp (tameIso ρ k tame).hom.hom)).toIntLinearMap
      map_one' := LinearMap.ext fun v => by
        show (tameIso ρ k tame).inv (ρ 1 ((tameIso ρ k tame).hom v)) = v
        rw [map_one, Module.End.one_apply, Iso.hom_inv_id_apply]
      map_mul' f g := LinearMap.ext fun v => by
        show (tameIso ρ k tame).inv (ρ (f * g) ((tameIso ρ k tame).hom v)) =
          (tameIso ρ k tame).inv (ρ f ((tameIso ρ k tame).hom
            ((tameIso ρ k tame).inv (ρ g ((tameIso ρ k tame).hom v)))))
        rw [Iso.inv_hom_id_apply, map_mul, Module.End.mul_apply] }
  ρ_ι f n m h γ hγ x := by
    set w := (tameLevels ρ k).act m γ ((tameLevels ρ k).levels.map (homOfLE h) x) with hw
    show (tameIso ρ k tame).inv (ρ f ((tameIso ρ k tame).hom
        (colimit.ι (tameLevels ρ k).levels n x))) =
      colimit.ι (tameLevels ρ k).levels m (((Perm.sign γ : ℤˣ) : ℤ) • w)
    rw [← Iso.hom_inv_id_apply (tameIso ρ k tame)
      (colimit.ι (tameLevels ρ k).levels m (((Perm.sign γ : ℤˣ) : ℤ) • w))]
    refine congrArg (tameIso ρ k tame).inv ?_
    rw [tameIso_hom_ι, tameIso_hom_ι]
    change ρ f (show levelSub ρ k n from x).1 = ((Perm.sign γ : ℤˣ) : ℤ) •
      (((Perm.sign γ : ℤˣ) : ℤ) • ρ (permExtend m γ) (show levelSub ρ k n from x).1)
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    exact apply_eq_perm ρ f h γ hγ _ (show levelSub ρ k n from x).2.1

/-- By the definition of `tameAction` (Schwede's assertion only at `k = 0`):
`colim_n π_{k+n} ≅ W` as `M`-modules. -/
theorem tameAction_iso (k : ℤ) (tame : ∀ x : W, ∃ n, x ∈ filtration ρ n) (f : InjectionMonoid)
    (v : (tameLevels ρ k).naive) :
    (tameIso ρ k tame).hom ((tameAction ρ k tame).ρ f v) = ρ f ((tameIso ρ k tame).hom v) :=
  Iso.inv_hom_id_apply _ _

variable {V : Type} [AddCommGroup V] {_ : Module ℤ V} {τ : Representation ℤ InjectionMonoid V}
  (φ : W →ₗ[ℤ] V) (hφ : ∀ f x, φ (ρ f x) = τ f (φ x))

/-- An `M`-map `φ : W → V` on the level groups: `φ_*`, compatible with the inclusions. -/
def tameMap (k : ℤ) : (tameLevels ρ k).levels ⟶ (tameLevels τ k).levels where
  app n := AddCommGrpCat.ofHom ((φ.toAddMonoidHom.comp (levelSub ρ k n).subtype).codRestrict
    (levelSub τ k n) fun x => map_mem_levelSub ρ τ φ hφ k x.2)
  naturality _ _ _ := rfl

/-- `φ_*` is `Σₙ`-equivariant. -/
theorem tameMap_act (k : ℤ) (n : ℕ) (γ : Perm (Fin n)) (x : (tameLevels ρ k).levels.obj n) :
    (tameMap ρ φ hφ k).app n ((tameLevels ρ k).act n γ x) =
      (tameLevels τ k).act n γ ((tameMap ρ φ hφ k).app n x) := Subtype.ext (by
  change φ (((Perm.sign γ : ℤˣ) : ℤ) • ρ (permExtend n γ) (show levelSub ρ k n from x).1) =
    ((Perm.sign γ : ℤˣ) : ℤ) • τ (permExtend n γ) (φ (show levelSub ρ k n from x).1)
  rw [map_zsmul, hφ])

/-- `colim_n π_{k+n} ≅ W` is natural in the `M`-map `φ`. -/
theorem tameIso_naturality (k : ℤ) (tameW : ∀ x : W, ∃ n, x ∈ filtration ρ n)
    (tameV : ∀ x : V, ∃ n, x ∈ filtration τ n) :
    colimMap (tameMap ρ φ hφ k) ≫ (tameIso τ k tameV).hom =
      (tameIso ρ k tameW).hom ≫ AddCommGrpCat.ofHom φ.toAddMonoidHom := by
  refine colimit.hom_ext fun n => ?_
  ext x
  change (tameIso τ k tameV).hom
      (colimMap (tameMap ρ φ hφ k) (colimit.ι (tameLevels ρ k).levels n x)) =
    φ ((tameIso ρ k tameW).hom (colimit.ι (tameLevels ρ k).levels n x))
  rw [show colimMap (tameMap ρ φ hφ k) (colimit.ι (tameLevels ρ k).levels n x) =
      colimit.ι (tameLevels τ k).levels n ((tameMap ρ φ hφ k).app n x) from
    ConcreteCategory.congr_hom (ι_colimMap (tameMap ρ φ hφ k) n) x, tameIso_hom_ι, tameIso_hom_ι]
  rfl

/-- At `W = P_1` and every degree `k`, the shift `i ↦ i + 1` moves the class of `e_0`: `M` acts
non-trivially on `colim_n π_{k+n}`. -/
theorem tameAction_pOne_nontrivial (k : ℤ) : ∃ (f : InjectionMonoid)
    (v : (tameLevels (tupleRep 1) k).naive), (tameAction _ k tupleRep_one_tame).ρ f v ≠ v := by
  refine ⟨⟨Nat.succ, Nat.succ_injective⟩,
    (tameIso _ k tupleRep_one_tame).inv (MonoidAlgebra.single (pointTuple 0) 1), fun h => ?_⟩
  have h' := (tameAction_iso _ k tupleRep_one_tame _ _).symm.trans
    (congrArg (tameIso _ k tupleRep_one_tame).hom h)
  have h'' : tupleRep 1 ⟨Nat.succ, Nat.succ_injective⟩ (MonoidAlgebra.single (pointTuple 0) 1) =
      MonoidAlgebra.single (pointTuple 0) 1 := by
    rw [Iso.inv_hom_id_apply] at h'
    exact h'
  rw [tupleRep, Representation.ofMulAction_single] at h''
  exact single_tuple_ne (Nat.succ_ne_zero 0) h''

/-- At `W = P_1` in degree `0`, `(0 1) ∈ Σ₂` does not act on `π_2` by the scalar `sgn(0 1)`: the
level groups are not those of a spectrum with trivial `M`-action. -/
theorem tameLevels_pOne_act_ne : ∃ x : (tameLevels (tupleRep 1) 0).levels.obj 2,
    (tameLevels _ 0).act 2 (swap 0 1) x ≠ ((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) • x := by
  refine ⟨⟨MonoidAlgebra.single (pointTuple 0) 1,
    single_mem_filtration (by omega) 1, fun h => absurd h (by omega)⟩, fun h => ?_⟩
  have h1 := congrArg (fun y => ((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) •
    (show levelSub (tupleRep 1) 0 2 from y).1) h
  change ((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) •
      (((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) •
        tupleRep 1 (permExtend 2 (swap 0 1)) (MonoidAlgebra.single (pointTuple 0) 1)) =
    ((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) • (((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) •
      MonoidAlgebra.single (pointTuple 0) 1) at h1
  rw [smul_smul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
    one_smul, tupleRep, Representation.ofMulAction_single] at h1
  have e : MonoidAlgebra.single (pointTuple 1) (1 : ℤ) =
      MonoidAlgebra.single (permExtend 2 (swap 0 1) • pointTuple 0) 1 := by
    congr 1
  exact single_tuple_ne one_ne_zero (e.trans h1)

/-- Tame `M`-modules `W` with `M`-maps, `W` read as a 1-periodic object with `π̂_k = W` in every
degree (not `HW`, which is concentrated in degree 0). In degree `k` the level groups are those of
`HW` moved to degree `k`:
* `W^(n)` at level `n` for `k + n ≥ 2` (`0` below);
* `γ ∈ Σₙ` acts diagonally;
* `M` acts on the colimit `W` as on `W`.
This is over the collapse setting on tame `M`-modules, where `S¹ ∧ − = Ω = 𝟭`, every map is a
stable equivalence and `Q = 0`. That is a degenerate `HomotopySetting`; `LevelSetting` reads only
its `naive`. The Ω-spectra are the zero modules, so `Hℤ` is not one, against Example 8.10.
`action` is determined by `homotopy` (`naiveAction_ρ_eq`).
See more: Schwede, Symmetric spectra, Example 8.10, printed p. 177, pdf p. 178. The example
concerns Eilenberg–MacLane spectra `HW` of tame `M`-modules and their homotopy groups. -/
def tameLevelSetting : LevelSetting collapseSetting where
  homotopy k X := tameLevels X.ρ k
  homotopyMap k _ _ a := tameMap _ a.hom.hom.toIntLinearMap a.comm k
  homotopyMap_act k _ _ a n γ x := tameMap_act _ a.hom.hom.toIntLinearMap a.comm k n γ x
  homotopyMap_id _ _ := rfl
  homotopyMap_comp _ _ _ _ _ _ := rfl
  subsingleton k X n h := tameLevels_subsingleton X.ρ k n h
  action k X := tameAction X.ρ k X.tame
  naiveIso k X := tameIso X.ρ k X.tame
  naiveIso_naturality k X Y a :=
    tameIso_naturality _ a.hom.hom.toIntLinearMap a.comm k X.tame Y.tame

/-- The tame `M`-module `P_1 = ℤ[I_1]` of Example 8.9, `f · e_i = e_{f(i)}`. -/
def pOneTame : TMod :=
  ⟨AddCommGrpCat.of (MonoidAlgebra ℤ (Fin 1 ↪ ℕ)), tupleRep 1, tupleRep_one_tame⟩

/-- At the term: `naiveIso k X` carries the action of Construction 8.2 to the action of `M` on `W`,
for every tame `W` and every `k`. This holds by the definition of `tameAction`, whose content is
its field `ρ_ι`. Only `k = 0` is Schwede's `π̂_0 HW ≅ W`; for `k ≠ 0` the source has
`π̂_k HW = 0`.
See more: Schwede, Symmetric spectra, Example 8.10, printed p. 177, pdf p. 178. The example
identifies `π̂_0 HW` with `W` as `M`-modules. -/
theorem tameLevelSetting_naiveIso_linear (k : ℤ) (X : TMod) (f : InjectionMonoid)
    (v : (tameLevelSetting.homotopy k X).naive) :
    (tameLevelSetting.naiveIso k X).hom ((tameLevelSetting.action k X).ρ f v) =
      X.ρ f ((tameLevelSetting.naiveIso k X).hom v) :=
  tameAction_iso X.ρ k X.tame f v

/-- At the term, for every action of Construction 8.2 on the levels of `tameLevelSetting`:
`naiveIso k X` carries it to the action of `M` on `W`. Only `k = 0` is Schwede's `π̂_0 HW ≅ W`.
See more: Schwede, Symmetric spectra, Example 8.10, printed p. 177, pdf p. 178. The example
identifies `π̂_0 HW` with `W` as `M`-modules. -/
theorem tameLevelSetting_naiveAction_iso_linear (k : ℤ) (X : TMod)
    (A : (tameLevelSetting.homotopy k X).NaiveAction) (f : InjectionMonoid)
    (v : (tameLevelSetting.homotopy k X).naive) :
    (tameLevelSetting.naiveIso k X).hom (A.ρ f v) =
      X.ρ f ((tameLevelSetting.naiveIso k X).hom v) := by
  rw [naiveAction_ρ_eq A (tameLevelSetting.action k X)]
  exact tameLevelSetting_naiveIso_linear k X f v

/-- Separation from `gradedLevelSetting`, where `M` acts trivially on every `π̂_k X`: at
`W = P_1`, in every degree `k` (only `k = 0` is `π̂_0 HP_1`), the shift `i ↦ i + 1` moves the class
of `e_0`. -/
theorem tameLevelSetting_action_nontrivial (k : ℤ) : ∃ (f : InjectionMonoid)
    (v : (tameLevelSetting.homotopy k pOneTame).naive),
    (tameLevelSetting.action k pOneTame).ρ f v ≠ v :=
  tameAction_pOne_nontrivial k

/-- Separation from `gradedLevelSetting`, where `γ ∈ Σₙ` acts by the scalar `sgn(γ)`: on
`π_2 (HP_1)_2`, `(0 1)` does not. -/
theorem tameLevelSetting_act_ne : ∃ x : (tameLevelSetting.homotopy 0 pOneTame).levels.obj 2,
    (tameLevelSetting.homotopy 0 pOneTame).act 2 (swap 0 1) x ≠
      ((Perm.sign (swap (0 : Fin 2) 1) : ℤˣ) : ℤ) • x :=
  tameLevels_pOne_act_ne

end TameLevels

end SymmetricSpectrum.Sanity

