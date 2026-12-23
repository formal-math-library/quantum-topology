import Canon.Algebra.Vertex.FreeField.Basic.Sanity
import Canon.Algebra.Vertex.Orbifold.Basic
import Canon.Lemmas.ComplementaryLemmas.RationalCFT.Fermion
import Canon.Lemmas.ComplementaryLemmas.RationalCFT.Symmetry
import Canon.RepresentationTheory.FiniteGroup.Character
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

open TensorProduct DirectSum

def orbifoldSignRep : Representation ℚ ℤˣ ℚ where
  toFun u := ((u : ℤ) : ℚ) • LinearMap.id
  map_one' := by ext; simp only [Units.val_one, Int.cast_one, one_smul, LinearMap.id_coe, id_eq,
      Module.End.one_apply]
  map_mul' a b := by ext; simp only [Units.val_mul, Int.cast_mul, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, mul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Module.End.mul_apply, mul_comm]

lemma orbifoldSignRep_apply (u : ℤˣ) (x : ℚ) : orbifoldSignRep u x = ((u : ℤ) : ℚ) * x := rfl

lemma neg_one_mem_centralizer (g : ℤˣ) : (-1 : ℤˣ) ∈ Subgroup.centralizer ({g} : Set ℤˣ) :=
  Subgroup.mem_centralizer_iff.2 fun _ _ => mul_comm _ _

lemma eq_zero_of_sign_fixed {x : ℚ} (h : orbifoldSignRep (-1) x = x) : x = 0 := by
  rw [orbifoldSignRep_apply] at h
  push_cast at h
  linarith

namespace RationalCFT

variable {k ι H : Type*} [Field k] [Finite ι] [AddCommGroup H] [Module k H]

theorem disjoint_sector (C : RationalCFT k ι H) {p q : ι × ι} (hpq : p ≠ q) :
    Disjoint (C.sector p) (C.sector q) :=
  C.iSupIndep_sector.pairwiseDisjoint hpq

theorem exists_trivial_symmetry (C : RationalCFT k ι H) (G : Type*) [Group G] [Finite G] :
    ∃ S : C.Symmetry G, S.ρ.invariants = ⊤ ∧ S.IsInner :=
  ⟨{ ρ := Representation.trivial k G H
     perm := 1
     perm_vacuum := fun _ => rfl
     fusion_perm := fun _ _ _ _ => rfl
     map_sector := fun _ _ _ => Submodule.map_id _
     commute_virasoro := fun _ _ _ => Commute.one_left _ },
    eq_top_iff.2 fun _ _ _ => rfl, fun _ => rfl⟩

/-- The basic representation couples with `i` and `j`, and then once, if and only if `j` is conjugate
to `i`. -/
theorem fusion_vacuum_ne_zero_iff (C : RationalCFT k ι H) (i j : ι) :
    C.fusion C.vacuum i j ≠ 0 ↔ j = C.conj i :=
  ⟨fun h => by_contra fun hj => h (C.fusion_vacuum_of_ne i j hj), fun h => by
    rw [h, C.fusion_vacuum_conj]
    exact one_ne_zero⟩

/-- Some fusion coefficient is not zero. -/
theorem exists_fusion_ne_zero (C : RationalCFT k ι H) : ∃ i j l, C.fusion i j l ≠ 0 :=
  ⟨_, _, _, (C.fusion_vacuum_ne_zero_iff C.vacuum _).2 rfl⟩

/-- The representation conjugate to `ī` is `i`. -/
theorem conj_conj (C : RationalCFT k ι H) (i : ι) : C.conj (C.conj i) = i := by
  refine ((C.fusion_vacuum_ne_zero_iff (C.conj i) i).1 ?_).symm
  rw [C.fusion_rotate, C.fusion_comm, ← C.fusion_rotate, C.fusion_vacuum_conj]
  exact one_ne_zero

/-- There is a vacuum: a state other than zero that all `L_n` and `L̄_n` with `n ≥ -1` kill. -/
theorem exists_vacuum (C : RationalCFT k ι H) :
    ∃ x ≠ 0, ∀ b n, -1 ≤ n → C.virasoro b n x = 0 :=
  ⟨_, C.vacuumState_ne_zero, C.virasoro_vacuumState⟩

/-- Non-instance: a space without states other than zero. -/
theorem isEmpty_of_subsingleton [Subsingleton H] : IsEmpty (RationalCFT k ι H) :=
  ⟨fun C => C.vacuumState_ne_zero (Subsingleton.elim _ _)⟩

/-- The stress tensor has the norm `c/2`: `L_2 L_{-2}|0⟩ = (c/2)|0⟩`. -/
theorem virasoro_two_virasoro_neg_two (C : RationalCFT k ι H) [CharZero k] (b : Bool) :
    C.virasoro b 2 (C.virasoro b (-2) C.vacuumState) = (C.centralCharge b / 2) • C.vacuumState := by
  have h := LinearMap.congr_fun (C.virasoro_mul_sub b 2 (-2)) C.vacuumState
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    C.virasoro_vacuumState b 2 (by norm_num), map_zero, sub_zero, LinearMap.add_apply,
    LinearMap.smul_apply, show (2 : ℤ) + -2 = 0 from rfl, C.virasoro_vacuumState b 0 (by norm_num),
    smul_zero, zero_add, if_pos rfl, LinearMap.smul_apply, Module.End.one_apply] at h
  rw [h]
  congr 1
  push_cast
  ring

/-- A symmetry maps the vacuum to a multiple of itself. -/
theorem Symmetry.exists_eq_smul_vacuumState {C : RationalCFT k ι H} {G : Type*} [Group G] [Finite G]
    (S : C.Symmetry G) (g : G) : ∃ a : k, S.ρ g C.vacuumState = a • C.vacuumState :=
  C.eq_smul_vacuumState _ fun b n hn => by
    rw [← Module.End.mul_apply, ← (S.commute_virasoro g b n).eq, Module.End.mul_apply,
      C.virasoro_vacuumState b n hn, map_zero]

/-- A symmetry maps conjugate representations to conjugate representations. -/
theorem Symmetry.perm_conj {C : RationalCFT k ι H} {G : Type*} [Group G] [Finite G]
    (S : C.Symmetry G) (g : G) (i : ι) : S.perm g (C.conj i) = C.conj (S.perm g i) := by
  rw [← C.fusion_vacuum_ne_zero_iff, ← S.perm_vacuum g, S.fusion_perm, C.fusion_vacuum_conj]
  exact one_ne_zero

/-- Non-instance: the permutations of all labels do not act, since some move the basic one. -/
theorem not_symmetry_of_perm_vacuum [Nontrivial ι] (C : RationalCFT k ι H) :
    ¬ ∃ S : C.Symmetry (Equiv.Perm ι), S.perm = MonoidHom.id _ := by
  classical
  rintro ⟨S, hS⟩
  obtain ⟨i, hi⟩ := exists_ne C.vacuum
  have h := S.perm_vacuum (Equiv.swap C.vacuum i)
  rw [hS, MonoidHom.id_apply, Equiv.swap_apply_left] at h
  exact hi h

theorem sector_vacuum_eq_top (C : RationalCFT k ι H) (h : C.IsHolomorphic) :
    C.sector (C.vacuum, C.vacuum) = ⊤ := by
  rw [← C.iSup_sector]
  refine le_antisymm (le_iSup C.sector _) (iSup_le fun p => ?_)
  rw [show p = (C.vacuum, C.vacuum) from Prod.ext (h _) (h _)]

theorem not_isHolomorphic (C : RationalCFT k ι H) {i j : ι} (hij : i ≠ j) : ¬ C.IsHolomorphic :=
  fun h => hij ((h i).trans (h j).symm)

theorem isInner_iff_forall_not_isOuter {C : RationalCFT k ι H} {G : Type*} [Group G] [Finite G]
    (S : C.Symmetry G) : S.IsInner ↔ ∀ g, ¬ S.IsOuter g := by
  simp only [Symmetry.IsInner, Symmetry.IsOuter, ne_eq, not_not]

theorem not_isOuter_one {C : RationalCFT k ι H} {G : Type*} [Group G] [Finite G]
    (S : C.Symmetry G) : ¬ S.IsOuter 1 := fun h => h (map_one S.perm)

/-- The trivial theory: the vacuum is the only state. -/
def unitCFT : RationalCFT ℚ Unit ℚ where
  vacuum := ()
  conj := id
  conj_vacuum := rfl
  fusion _ _ _ := 1
  fusion_comm _ _ _ := rfl
  fusion_rotate _ _ _ := rfl
  fusion_vacuum_conj _ := rfl
  fusion_vacuum_of_ne _ _ h := absurd rfl h
  fusion_assoc _ _ _ _ := rfl
  centralCharge _ := 0
  virasoro _ _ := 0
  virasoro_mul_sub _ _ _ := by simp
  commute_virasoro _ _ := Commute.zero_left _
  sector _ := ⊤
  iSupIndep_sector i :=
    disjoint_bot_right.mono_right (iSup₂_le fun j hj => absurd (Subsingleton.elim j i) hj)
  iSup_sector := eq_top_iff.2 (le_iSup_of_le ((), ()) le_rfl)
  virasoro_mem _ _ _ _ _ := Submodule.mem_top
  exists_sector_ne_bot _ := ⟨⟨(), top_ne_bot⟩, ⟨(), top_ne_bot⟩⟩
  vacuumState := 1
  vacuumState_ne_zero := one_ne_zero
  vacuumState_mem := Submodule.mem_top
  virasoro_vacuumState _ _ _ := rfl
  eq_smul_vacuumState x _ := ⟨x, (mul_one x).symm⟩

theorem unitCFT_isHolomorphic : unitCFT.IsHolomorphic := fun _ => rfl

def e8Comark : Fin 8 → ℕ := ![2, 3, 4, 6, 5, 4, 3, 2]

abbrev E8LevelOne : Type := {l : Fin 8 → Fin 2 // ∑ i, e8Comark i * (l i : ℕ) ≤ 1}

lemma two_le_e8Comark (i : Fin 8) : 2 ≤ e8Comark i := by
  fin_cases i <;> decide

lemma E8LevelOne.val_eq_zero (l : E8LevelOne) : l.1 = 0 := by
  funext i
  refine Fin.ext ?_
  have hi := (Finset.single_le_sum (fun j _ => Nat.zero_le (e8Comark j * (l.1 j : ℕ)))
    (Finset.mem_univ i)).trans l.2
  have h2 := two_le_e8Comark i
  by_contra hne
  have h1 : 1 ≤ (l.1 i : ℕ) := Nat.one_le_iff_ne_zero.2 hne
  have := Nat.mul_le_mul_left (e8Comark i) h1
  rw [mul_one] at this
  omega

theorem isHolomorphic_of_e8LevelOne (C : RationalCFT k E8LevelOne H) : C.IsHolomorphic :=
  fun i => Subtype.ext ((E8LevelOne.val_eq_zero i).trans (E8LevelOne.val_eq_zero C.vacuum).symm)

end RationalCFT

namespace Representation

variable {k G R R₁ R₂ R₃ V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup R] [Module k R] [AddCommGroup R₁] [Module k R₁] [AddCommGroup R₂] [Module k R₂]
  [AddCommGroup R₃] [Module k R₃]

theorem mem_multiplicitySpace (σ : Representation k G R) (ρ : Representation k G V)
    (f : R →ₗ[k] V) : f ∈ multiplicitySpace σ ρ ↔ ∀ g, f ∘ₗ σ g = ρ g ∘ₗ f := by
  simp only [multiplicitySpace, mem_invariants, linHom_apply]
  constructor
  · intro h g
    ext x
    have := LinearMap.congr_fun (h g) (σ g x)
    simp only [LinearMap.comp_apply, inv_self_apply] at this ⊢
    exact this.symm
  · intro h g
    ext x
    have := LinearMap.congr_fun (h g⁻¹) x
    simp only [LinearMap.comp_apply] at this ⊢
    rw [this, self_inv_apply]

theorem multiplicitySpace_of_subsingleton [Subsingleton G] (σ : Representation k G R)
    (ρ : Representation k G V) : multiplicitySpace σ ρ = ⊤ :=
  eq_top_iff.2 fun f _ => (mem_multiplicitySpace σ ρ f).2 fun g => by
    rw [Subsingleton.elim g 1, map_one, map_one]
    rfl

theorem isotypicComponent_trivial (ρ : Representation k G V) :
    isotypicComponent (trivial k G k) ρ = ρ.invariants := by
  apply le_antisymm
  · rw [isotypicComponent, LinearMap.range_le_iff_comap, eq_top_iff]
    rintro t -
    induction t using TensorProduct.induction_on with
    | zero => simp only [zero_mem]
    | tmul f r =>
      intro g
      have := LinearMap.congr_fun ((mem_multiplicitySpace _ ρ f).1 f.2 g) r
      simp only [LinearMap.comp_apply, trivial_apply] at this
      simpa only [lift.tmul, Submodule.subtype_apply] using this.symm
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  · intro v hv
    have hf : LinearMap.toSpanSingleton k V v ∈ multiplicitySpace (trivial k G k) ρ :=
      (mem_multiplicitySpace _ ρ _).2 fun g => LinearMap.ext_ring (by simpa only [isTrivial_def,
          LinearMap.comp_id, LinearMap.toSpanSingleton_apply, one_smul, LinearMap.coe_comp,
          Function.comp_apply] using (hv g).symm)
    exact ⟨⟨_, hf⟩ ⊗ₜ 1, by simp only [lift.tmul, Submodule.subtype_apply,
        LinearMap.toSpanSingleton_apply, one_smul]⟩

theorem isotypicComponent_sign_trivial :
    isotypicComponent orbifoldSignRep (trivial ℚ ℤˣ ℚ) = ⊥ := by
  rw [eq_bot_iff, isotypicComponent, LinearMap.range_le_iff_comap, eq_top_iff]
  rintro t -
  induction t using TensorProduct.induction_on with
  | zero => simp only [Submodule.comap_bot, zero_mem]
  | tmul f r =>
    have := LinearMap.congr_fun ((mem_multiplicitySpace _ _ (f : ℚ →ₗ[ℚ] ℚ)).1 f.2 (-1 : ℤˣ)) (-r)
    simp only [LinearMap.comp_apply, trivial_apply, orbifoldSignRep_apply, map_neg] at this
    simp only [Submodule.mem_comap, lift.tmul, Submodule.subtype_apply, Submodule.mem_bot]
    push_cast at this
    simp only [neg_mul, one_mul, neg_neg, map_neg] at this
    linarith
  | add x y hx hy => exact Submodule.add_mem _ hx hy

theorem chiralVertexMap_tmul (σ₁ : Representation k G R₁) (σ₂ : Representation k G R₂)
    (σ₃ : Representation k G R₃) (ρ : Representation k G V) (f₁ : multiplicitySpace σ₁ ρ)
    (f₂ : multiplicitySpace σ₂ ρ) (f₃ : multiplicitySpace σ₃ ρ) (r₁ : R₁) (r₂ : R₂) (r₃ : R₃)
    (h : (r₁ ⊗ₜ[k] r₂) ⊗ₜ[k] r₃ ∈ (tprod (tprod σ₁ σ₂) σ₃).invariants) :
    chiralVertexMap σ₁ σ₂ σ₃ ρ (((f₁ ⊗ₜ f₂) ⊗ₜ f₃) ⊗ₜ ⟨_, h⟩) =
      ((f₁ : R₁ →ₗ[k] V) r₁ ⊗ₜ (f₂ : R₂ →ₗ[k] V) r₂) ⊗ₜ (f₃ : R₃ →ₗ[k] V) r₃ := by
  simp only [chiralVertexMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      map_tmul, LinearMap.id_coe, id_eq, Submodule.subtype_apply, tensorTensorTensorComm_tmul,
      lift.tmul]

theorem tprod_chiralVertexMap_tmul (σ₁ : Representation k G R₁) (σ₂ : Representation k G R₂)
    (σ₃ : Representation k G R₃) (ρ : Representation k G V) (f₁ : multiplicitySpace σ₁ ρ)
    (f₂ : multiplicitySpace σ₂ ρ) (f₃ : multiplicitySpace σ₃ ρ) (r₁ : R₁) (r₂ : R₂) (r₃ : R₃)
    (h : (r₁ ⊗ₜ[k] r₂) ⊗ₜ[k] r₃ ∈ (tprod (tprod σ₁ σ₂) σ₃).invariants) (g : G) :
    tprod (tprod ρ ρ) ρ g (chiralVertexMap σ₁ σ₂ σ₃ ρ (((f₁ ⊗ₜ f₂) ⊗ₜ f₃) ⊗ₜ ⟨_, h⟩)) =
      chiralVertexMap σ₁ σ₂ σ₃ ρ (((f₁ ⊗ₜ f₂) ⊗ₜ f₃) ⊗ₜ ⟨_, h⟩) := by
  have ht := congrArg (TensorProduct.map (TensorProduct.map (f₁ : R₁ →ₗ[k] V) (f₂ : R₂ →ₗ[k] V))
    (f₃ : R₃ →ₗ[k] V))
    ((mem_invariants _ _).1 h g)
  simp only [tprod_apply, TensorProduct.map_tmul] at ht
  have e₁ := LinearMap.congr_fun ((mem_multiplicitySpace σ₁ ρ _).1 f₁.2 g) r₁
  have e₂ := LinearMap.congr_fun ((mem_multiplicitySpace σ₂ ρ _).1 f₂.2 g) r₂
  have e₃ := LinearMap.congr_fun ((mem_multiplicitySpace σ₃ ρ _).1 f₃.2 g) r₃
  simp only [LinearMap.comp_apply] at e₁ e₂ e₃
  rw [chiralVertexMap_tmul, tprod_apply, tprod_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul, ← e₁, ← e₂, ← e₃, ht]

theorem chiralVertexMap_eq_zero_of_multiplicitySpace_eq_bot (σ₁ : Representation k G R₁)
    (σ₂ : Representation k G R₂) (σ₃ : Representation k G R₃) (ρ : Representation k G V)
    (h : multiplicitySpace σ₁ ρ = ⊥) : chiralVertexMap σ₁ σ₂ σ₃ ρ = 0 := by
  have h₀ (f : multiplicitySpace σ₁ ρ) : f = 0 :=
    Subtype.ext ((Submodule.mem_bot k).1 (h ▸ f.2))
  refine TensorProduct.ext_fourfold fun f₁ f₂ f₃ a => ?_
  rw [h₀ f₁, TensorProduct.zero_tmul, TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero,
    LinearMap.zero_apply]

theorem chiralVertexMap_trivial_ne_zero (G : Type*) [Group G] :
    chiralVertexMap (trivial ℚ G ℚ) (trivial ℚ G ℚ) (trivial ℚ G ℚ) (trivial ℚ G ℚ) ≠ 0 := by
  intro h
  have hid : (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈ multiplicitySpace (trivial ℚ G ℚ) (trivial ℚ G ℚ) :=
    (mem_multiplicitySpace _ _ _).2 fun _ => LinearMap.ext fun _ => rfl
  have ha : ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ) ∈
      (tprod (tprod (trivial ℚ G ℚ) (trivial ℚ G ℚ)) (trivial ℚ G ℚ)).invariants := fun g => by
    rw [tprod_apply, tprod_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, trivial_apply]
  have h1 := congrArg (fun F => F (((⟨_, hid⟩ ⊗ₜ ⟨_, hid⟩) ⊗ₜ ⟨_, hid⟩) ⊗ₜ ⟨_, ha⟩)) h
  simp only [chiralVertexMap_tmul, LinearMap.id_apply, LinearMap.zero_apply] at h1
  have h2 := congrArg
    ((_root_.TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
      TensorProduct.map (_root_.TensorProduct.lid ℚ ℚ).toLinearMap LinearMap.id) h1
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_tmul, lid_tmul,
      smul_eq_mul, mul_one, LinearMap.id_coe, id_eq, map_zero, one_ne_zero] at h2

lemma apply_asAlgebraHom {σ : Representation k G R} {ρ : Representation k G V}
    (f : multiplicitySpace σ ρ) (a : MonoidAlgebra k G) (x : R) :
    (f : R →ₗ[k] V) (σ.asAlgebraHom a x) = ρ.asAlgebraHom a ((f : R →ₗ[k] V) x) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [asAlgebraHom_of, asAlgebraHom_of]
    exact LinearMap.congr_fun ((mem_multiplicitySpace σ ρ _).1 f.2 g) x
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha,
      hb]
  | smul c a ha =>
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul, ha]

noncomputable def asModuleHom {σ : Representation k G R} {ρ : Representation k G V} (f :
    multiplicitySpace σ ρ) :
    σ.asModule →ₗ[MonoidAlgebra k G] ρ.asModule where
  toFun x := ρ.asModuleEquiv.symm ((f : R →ₗ[k] V) (σ.asModuleEquiv x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    apply ρ.asModuleEquiv.injective
    rw [RingHom.id_apply, asModuleEquiv_map_smul, asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, apply_asAlgebraHom]

noncomputable def ofAsModuleHom {σ : Representation k G R} {ρ : Representation k G V}
    (F : σ.asModule →ₗ[MonoidAlgebra k G] ρ.asModule) : multiplicitySpace σ ρ :=
  ⟨ρ.asModuleEquiv.toLinearMap ∘ₗ F.restrictScalars k ∘ₗ σ.asModuleEquiv.symm.toLinearMap,
    (mem_multiplicitySpace σ ρ _).2 fun g => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_restrictScalars,
        asModuleEquiv_symm_map_rho, LinearMap.map_smul, asModuleEquiv_map_smul, asAlgebraHom_of]⟩

theorem mem_isotypicComponent_iff (σ : Representation k G R) (ρ : Representation k G V)
    [IsSimpleModule (MonoidAlgebra k G) σ.asModule] (v : V) :
    v ∈ isotypicComponent σ ρ ↔
      ρ.asModuleEquiv.symm v ∈ _root_.isotypicComponent (MonoidAlgebra k G) ρ.asModule σ.asModule
          := by
  constructor
  · intro hv
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.1 hv
    clear hv
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul f r =>
      have hr : LinearMap.range (asModuleHom f) ≤
          _root_.isotypicComponent (MonoidAlgebra k G) ρ.asModule σ.asModule := by
        obtain inj | eq := (asModuleHom f).injective_or_eq_zero
        · exact le_sSup ⟨(LinearEquiv.ofInjective _ inj).symm⟩
        · rw [eq, LinearMap.range_zero]
          exact bot_le
      refine hr ⟨σ.asModuleEquiv.symm r, ?_⟩
      show ρ.asModuleEquiv.symm ((f : R →ₗ[k] V) (σ.asModuleEquiv (σ.asModuleEquiv.symm r))) = _
      rw [LinearEquiv.apply_symm_apply, lift.tmul, Submodule.subtype_apply]
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  · intro hv
    rw [_root_.isotypicComponent, sSup_eq_iSup'] at hv
    have := Submodule.iSup_induction _
      (motive := fun x => ρ.asModuleEquiv x ∈ isotypicComponent σ ρ) hv ?_ ?_ ?_
    · rwa [LinearEquiv.apply_symm_apply] at this
    · rintro ⟨m, ⟨e⟩⟩ x hx
      refine LinearMap.mem_range.2 ⟨ofAsModuleHom (m.subtype ∘ₗ e.symm.toLinearMap) ⊗ₜ
        σ.asModuleEquiv (e ⟨x, hx⟩), ?_⟩
      simp only [lift.tmul, Submodule.subtype_apply, ofAsModuleHom, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.coe_restrictScalars,
        LinearEquiv.symm_apply_apply]
    · rw [map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

end Representation

namespace Orbifold.TwistedSectors

variable {k G W R : Type*} [CommRing k] [Group G] [DecidableEq G] [AddCommGroup W] [Module k W]
  [AddCommGroup R] [Module k R]

lemma coe_sectorRep_apply (S : TwistedSectors k G W) (g : G)
    (n : Subgroup.centralizer ({g} : Set G)) (x : S.sector g) :
    (S.sectorRep g n x : W) = S.ρ n x := rfl

lemma mem_hilbertSpace_iff [Finite G] (S : TwistedSectors k G W) (w : W) :
    w ∈ S.hilbertSpace ↔ ∀ g, S.ρ g w = w := Iff.rfl

lemma ρ_injective (S : TwistedSectors k G W) (h : G) : Function.Injective (S.ρ h) :=
  fun x y hxy => by
    simpa only [Representation.inv_self_apply] using congrArg (S.ρ h⁻¹) hxy

lemma ρ_mem_sector (S : TwistedSectors k G W) {g g' : G} (h : G) (hg : h * g * h⁻¹ = g') {x : W}
    (hx : x ∈ S.sector g) : S.ρ h x ∈ S.sector g' := by
  subst hg
  rw [← S.map_sector]
  exact Submodule.mem_map_of_mem hx

def untwisted (ρ : Representation k G W) : TwistedSectors k G W where
  ρ := ρ
  sector g := if g = 1 then ⊤ else ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun i => by
      by_cases hi : i = 1
      · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => (if_neg (hi ▸ hj)).le)
      · exact (if_neg hi).symm ▸ disjoint_bot_left)
    (eq_top_iff.2 (le_iSup_of_le 1 (if_pos rfl).ge))
  map_sector g h := by
    by_cases hg : g = 1
    · subst hg
      rw [if_pos rfl, mul_one, mul_inv_cancel, if_pos rfl, Submodule.map_top,
        LinearMap.range_eq_top]
      exact fun x => ⟨ρ h⁻¹ x, Representation.self_inv_apply ρ h x⟩
    · rw [if_neg hg, if_neg (mt conj_eq_one_iff.1 hg), Submodule.map_bot]

end Orbifold.TwistedSectors

namespace Orbifold

open TwistedSectors

abbrev signSectors : TwistedSectors ℚ ℤˣ ℚ := untwisted orbifoldSignRep

abbrev trivialSectors : TwistedSectors ℚ ℤˣ ℚ := untwisted (Representation.trivial ℚ ℤˣ ℚ)

theorem subsingleton_hilbertSpace_sign : Subsingleton signSectors.hilbertSpace :=
  ⟨fun v w => Subtype.ext <| by
    rw [eq_zero_of_sign_fixed (v.2 (-1)), eq_zero_of_sign_fixed (w.2 (-1))]⟩

theorem nontrivial_hilbertSpace_trivial : Nontrivial trivialSectors.hilbertSpace :=
  ⟨⟨⟨1, fun _ => rfl⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩

namespace TwistedSectors

variable {k G W R : Type*} [CommRing k] [Group G] [DecidableEq G] [AddCommGroup W] [Module k W]
  [AddCommGroup R] [Module k R]

lemma mem_twistedModule_iff (S : TwistedSectors k G W) (g : G)
    (σ : Representation k (Subgroup.centralizer ({g} : Set G)) R) (f : R →ₗ[k] S.sector g) :
    f ∈ S.twistedModule g σ ↔ ∀ n r, (f (σ n r) : W) = S.ρ n (f r) := by
  rw [twistedModule, Representation.mem_multiplicitySpace]
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, Subtype.ext_iff, coe_sectorRep_apply]

theorem twistedModule_one (S : TwistedSectors k G W) (σ : Representation k G R)
    (f : R →ₗ[k] S.sector 1) :
    f ∈ S.twistedModule 1 (σ.comp (Subgroup.centralizer ({1} : Set G)).subtype) ↔
      (S.sector 1).subtype ∘ₗ f ∈ Representation.multiplicitySpace σ S.ρ := by
  rw [mem_twistedModule_iff, Representation.mem_multiplicitySpace]
  exact ⟨fun h g => LinearMap.ext fun r =>
    h ⟨g, Subgroup.mem_centralizer_singleton_iff.2 (by rw [mul_one, one_mul])⟩ r,
    fun h n r => LinearMap.congr_fun (h n) r⟩

def conjCentralizer (h g : G) :
    Subgroup.centralizer ({h * g * h⁻¹} : Set G) →* Subgroup.centralizer ({g} : Set G) where
  toFun m := ⟨h⁻¹ * m * h, Subgroup.mem_centralizer_singleton_iff.2 <| by
    have hm := Subgroup.mem_centralizer_singleton_iff.1 m.2
    calc h⁻¹ * m * h * g = h⁻¹ * ((m : G) * (h * g * h⁻¹)) * h := by group
      _ = h⁻¹ * ((h * g * h⁻¹) * m) * h := by rw [hm]
      _ = g * (h⁻¹ * m * h) := by group⟩
  map_one' := Subtype.ext <| by
    show h⁻¹ * 1 * h = 1
    group
  map_mul' a b := Subtype.ext <| by
    show h⁻¹ * ((a : G) * b) * h = h⁻¹ * a * h * (h⁻¹ * b * h)
    group

noncomputable def sectorConj (S : TwistedSectors k G W) (g h : G) :
    S.sector g ≃ₗ[k] S.sector (h * g * h⁻¹) :=
  (Submodule.equivMapOfInjective (S.ρ h) (S.ρ_injective h) _).trans
    (LinearEquiv.ofEq _ _ (S.map_sector g h))

lemma mem_twistedModule_conj_iff (S : TwistedSectors k G W) (g h : G)
    (σ : Representation k (Subgroup.centralizer ({g} : Set G)) R) (f : R →ₗ[k] S.sector g) :
    f ∈ S.twistedModule g σ ↔
      LinearEquiv.arrowCongr (LinearEquiv.refl k R) (S.sectorConj g h) f ∈
        S.twistedModule (h * g * h⁻¹) (σ.comp (conjCentralizer h g)) := by
  have hE (r : R) : (LinearEquiv.arrowCongr (LinearEquiv.refl k R) (S.sectorConj g h) f r : W) =
      S.ρ h (f r) := rfl
  rw [mem_twistedModule_iff, mem_twistedModule_iff]
  simp only [hE]
  constructor
  · intro hf m r
    have e : h * (conjCentralizer h g m : G) = m * h := by
      show h * (h⁻¹ * m * h) = m * h
      group
    rw [MonoidHom.comp_apply, hf, ← Module.End.mul_apply, ← map_mul, e, map_mul,
      Module.End.mul_apply]
  · intro hf n r
    have hn := Subgroup.mem_centralizer_singleton_iff.1 n.2
    have hm : h * n * h⁻¹ ∈ Subgroup.centralizer ({h * g * h⁻¹} : Set G) :=
      Subgroup.mem_centralizer_singleton_iff.2 <| by
        calc h * n * h⁻¹ * (h * g * h⁻¹) = h * ((n : G) * g) * h⁻¹ := by group
          _ = h * (g * n) * h⁻¹ := by rw [hn]
          _ = h * g * h⁻¹ * (h * n * h⁻¹) := by group
    have hc : conjCentralizer h g ⟨h * n * h⁻¹, hm⟩ = n := Subtype.ext <| by
      show h⁻¹ * (h * n * h⁻¹) * h = n
      group
    have := hf ⟨h * n * h⁻¹, hm⟩ r
    rw [MonoidHom.comp_apply, hc, ← Module.End.mul_apply, ← map_mul,
      show h * n * h⁻¹ * h = h * n by group, map_mul, Module.End.mul_apply] at this
    exact S.ρ_injective h this

theorem nonempty_twistedModule_conj_equiv (S : TwistedSectors k G W) (g h : G)
    (σ : Representation k (Subgroup.centralizer ({g} : Set G)) R) :
    Nonempty (S.twistedModule g σ ≃ₗ[k]
      S.twistedModule (h * g * h⁻¹) (σ.comp (conjCentralizer h g))) :=
  ⟨(LinearEquiv.arrowCongr (LinearEquiv.refl k R) (S.sectorConj g h)).ofSubmodules _ _ <| by
    ext F
    rw [Submodule.mem_map_equiv, S.mem_twistedModule_conj_iff g h, LinearEquiv.apply_symm_apply]⟩

theorem twistedModule_sign_trivial :
    signSectors.twistedModule 1 (Representation.trivial ℚ _ ℚ) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [mem_twistedModule_iff] at hf
  rw [Submodule.mem_bot]
  exact LinearMap.ext fun r =>
    Subtype.ext (eq_zero_of_sign_fixed (hf ⟨-1, neg_one_mem_centralizer 1⟩ r).symm)

noncomputable def component (S : TwistedSectors k G W) (g : G) : W →ₗ[k] S.sector g :=
  DirectSum.component k G (fun g => S.sector g) g ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap S.sector) S.isInternal).symm.toLinearMap

lemma coe_component_of_mem (S : TwistedSectors k G W) {g g' : G} {x : W} (hx : x ∈ S.sector g') :
    (S.component g x : W) = if g' = g then x else 0 := by
  change ((LinearEquiv.ofBijective (DirectSum.coeLinearMap S.sector) S.isInternal).symm x g : W) = _
  split_ifs with h
  · subst h
    rw [S.isInternal.ofBijective_coeLinearMap_of_mem hx]
  · rw [S.isInternal.ofBijective_coeLinearMap_of_mem_ne h hx, ZeroMemClass.coe_zero]

lemma coe_component_ρ (S : TwistedSectors k G W) {g g' : G} (h : G) (hg : g' = h * g * h⁻¹)
    (x : W) : (S.component g' (S.ρ h x) : W) = S.ρ h (S.component g x) := by
  subst hg
  have hx : x ∈ ⨆ i, S.sector i := S.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction _
    (motive := fun x => (S.component (h * g * h⁻¹) (S.ρ h x) : W) = S.ρ h (S.component g x))
    hx (fun i y hy => ?_) ?_ fun y z hy hz => ?_
  · rw [S.coe_component_of_mem (S.ρ_mem_sector h rfl hy), S.coe_component_of_mem hy]
    by_cases hi : i = g
    · rw [if_pos (congrArg (fun a => h * a * h⁻¹) hi), if_pos hi]
    · rw [if_neg fun e => hi (mul_left_cancel (mul_right_cancel e)), if_neg hi, map_zero]
  · simp only [map_zero, ZeroMemClass.coe_zero]
  · rw [map_add, map_add, Submodule.coe_add, hy, hz, map_add, Submodule.coe_add, map_add]

lemma eq_zero_of_component (S : TwistedSectors k G W) {x : W} (h : ∀ g, S.component g x = 0) :
    x = 0 :=
  (LinearEquiv.map_eq_zero_iff _).1
    (DirectSum.ext fun g => by rw [DirectSum.zero_apply]; exact h g :
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap S.sector) S.isInternal).symm x = 0)

omit [DecidableEq G] in
lemma ρ_eq_of_conj_eq (ρ : Representation k G W) (a : G) {x : W}
    (hx : ∀ n ∈ Subgroup.centralizer ({a} : Set G), ρ n x = x) {h₁ h₂ : G}
    (h : h₁ * a * h₁⁻¹ = h₂ * a * h₂⁻¹) : ρ h₁ x = ρ h₂ x := by
  have hn : h₂⁻¹ * h₁ ∈ Subgroup.centralizer ({a} : Set G) :=
    Subgroup.mem_centralizer_singleton_iff.2 <| by
      calc h₂⁻¹ * h₁ * a = h₂⁻¹ * (h₁ * a * h₁⁻¹) * h₁ := by group
        _ = h₂⁻¹ * (h₂ * a * h₂⁻¹) * h₁ := by rw [h]
        _ = a * (h₂⁻¹ * h₁) := by group
  rw [show h₁ = h₂ * (h₂⁻¹ * h₁) by group, map_mul, Module.End.mul_apply, hx _ hn]

open Classical in
noncomputable def conjugator (r : ConjClasses G → G) (c : ConjClasses G) (g : G) : G :=
  if H : ∃ h, h * r c * h⁻¹ = g then H.choose else 1

omit [DecidableEq G] in
lemma conjugator_spec (r : ConjClasses G → G) (hr : ∀ c, ConjClasses.mk (r c) = c)
    {c : ConjClasses G} {g : G} (hg : ConjClasses.mk g = c) :
    conjugator r c g * r c * (conjugator r c g)⁻¹ = g := by
  have H : ∃ h, h * r c * h⁻¹ = g :=
    isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 ((hr c).trans hg.symm))
  rw [conjugator, dif_pos H]
  exact H.choose_spec

theorem nonempty_hilbertSpace_equiv [Finite G] (S : TwistedSectors k G W)
    (r : ConjClasses G → G) (hr : ∀ c, ConjClasses.mk (r c) = c) :
    Nonempty (S.hilbertSpace ≃ₗ[k] ⨁ c, (S.sectorRep (r c)).invariants) := by
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (ConjClasses G) := Fintype.ofFinite _
  let coord (c : ConjClasses G) : S.hilbertSpace →ₗ[k] (S.sectorRep (r c)).invariants :=
    LinearMap.codRestrict _ (S.component (r c) ∘ₗ S.hilbertSpace.subtype) fun w n =>
      Subtype.ext <| by
        rw [coe_sectorRep_apply, LinearMap.comp_apply, Submodule.subtype_apply,
          ← S.coe_component_ρ n (by rw [Subgroup.mem_centralizer_singleton_iff.1 n.2,
            mul_inv_cancel_right]), (S.mem_hilbertSpace_iff _).1 w.2 n]
  refine ⟨(LinearEquiv.ofBijective (LinearMap.pi coord) ⟨?_, ?_⟩).trans
    (DirectSum.linearEquivFunOnFintype k _ _).symm⟩
  · refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext ?_)
    refine S.eq_zero_of_component fun g => Subtype.ext ?_
    obtain ⟨h, hh⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (hr (ConjClasses.mk g)))
    have h0 : S.component (r (ConjClasses.mk g)) w = 0 :=
      congrArg Subtype.val (congrFun hw (ConjClasses.mk g))
    rw [← (S.mem_hilbertSpace_iff _).1 w.2 h, S.coe_component_ρ h hh.symm, h0,
      ZeroMemClass.coe_zero, map_zero, ZeroMemClass.coe_zero]
  · intro v
    have hinv (c : ConjClasses G) : ∀ n ∈ Subgroup.centralizer ({r c} : Set G),
        S.ρ n ((v c : S.sector (r c)) : W) = (v c : S.sector (r c)) :=
      fun n hn => congrArg Subtype.val ((v c).2 ⟨n, hn⟩)
    let T (g : G) : W := S.ρ (conjugator r (ConjClasses.mk g) g)
      ((v (ConjClasses.mk g) : S.sector (r (ConjClasses.mk g))) : W)
    have hT (g : G) : T g ∈ S.sector g :=
      S.ρ_mem_sector _ (conjugator_spec r hr rfl) (v (ConjClasses.mk g)).1.2
    have hw : ∑ g, T g ∈ S.hilbertSpace := fun k' => by
      rw [map_sum, ← Equiv.sum_comp (MulAut.conj k').toEquiv T]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hm : ConjClasses.mk (k' * g * k'⁻¹) = ConjClasses.mk g :=
        ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨k'⁻¹, by group⟩)
      have e₁ := conjugator_spec r hr (rfl : ConjClasses.mk g = _)
      have e₂ := conjugator_spec r hr hm
      show S.ρ k' (T g) = T (k' * g * k'⁻¹)
      simp only [T]
      rw [hm, ← Module.End.mul_apply, ← map_mul]
      refine ρ_eq_of_conj_eq S.ρ _ (hinv _) ?_
      rw [e₂]
      calc k' * conjugator r (ConjClasses.mk g) g * r (ConjClasses.mk g) *
            (k' * conjugator r (ConjClasses.mk g) g)⁻¹ =
          k' * (conjugator r (ConjClasses.mk g) g * r (ConjClasses.mk g) *
            (conjugator r (ConjClasses.mk g) g)⁻¹) * k'⁻¹ := by group
        _ = k' * g * k'⁻¹ := by rw [e₁]
    refine ⟨⟨∑ g, T g, hw⟩, funext fun c => Subtype.ext (Subtype.ext ?_)⟩
    change (S.component (r c) (∑ g, T g) : W) = _
    rw [map_sum, Submodule.coe_sum, Finset.sum_congr rfl fun g _ => S.coe_component_of_mem (hT g),
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    simp only [T]
    rw [hr c, ρ_eq_of_conj_eq (h₂ := 1) S.ρ _ (hinv c) (by
      rw [conjugator_spec r hr (hr c), one_mul, inv_one, mul_one]), map_one, Module.End.one_apply]

theorem nonempty_directSum_invariants_equiv [Finite G] (S : TwistedSectors k G W)
    (r r' : ConjClasses G → G) (hr : ∀ c, ConjClasses.mk (r c) = c)
    (hr' : ∀ c, ConjClasses.mk (r' c) = c) :
    Nonempty ((⨁ c, (S.sectorRep (r c)).invariants) ≃ₗ[k]
      ⨁ c, (S.sectorRep (r' c)).invariants) :=
  ⟨(S.nonempty_hilbertSpace_equiv r hr).some.symm.trans (S.nonempty_hilbertSpace_equiv r' hr').some⟩

end TwistedSectors

end Orbifold

namespace ConjClasses

variable {G : Type*} [Group G]

lemma mem_interactionSet (A B C : ConjClasses G) (x : G × G × G) :
    x ∈ interactionSet A B C ↔ ConjClasses.mk x.1 = A ∧ ConjClasses.mk x.2.1 = B ∧
      ConjClasses.mk x.2.2 = C ∧ x.1 * x.2.1 = x.2.2 := Iff.rfl

theorem fusionClasses_comm (A B : ConjClasses G) : fusionClasses A B = fusionClasses B A := by
  have key : ∀ A B : ConjClasses G, fusionClasses A B ⊆ fusionClasses B A := by
    rintro A B C ⟨g₁, g₂, rfl, rfl, rfl⟩
    exact ⟨g₂, g₁, rfl, rfl, mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g₁, by simp only [mul_assoc,
        mul_inv_cancel, mul_one]⟩)⟩
  exact (key A B).antisymm (key B A)

theorem fusionClasses_mk_of_comm {G : Type*} [CommGroup G] (a b : G) :
    fusionClasses (ConjClasses.mk a) (ConjClasses.mk b) = {ConjClasses.mk (a * b)} := by
  ext C
  constructor
  · rintro ⟨g₁, g₂, h₁, h₂, rfl⟩
    rw [mk_eq_mk_iff_isConj, isConj_iff_eq] at h₁ h₂
    rw [h₁, h₂]
    exact Set.mem_singleton _
  · intro h
    rw [Set.mem_singleton_iff.1 h]
    exact ⟨a, b, rfl, rfl, rfl⟩

theorem nonempty_interactionSet_iff (A B C : ConjClasses G) :
    (∃ x, x ∈ interactionSet A B C) ↔ C ∈ fusionClasses A B := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_interactionSet A B C x).1 hx
    exact ⟨x.1, x.2.1, h₁, h₂, h₄ ▸ h₃⟩
  · rintro ⟨g₁, g₂, h₁, h₂, h₃⟩
    exact ⟨(g₁, g₂, g₁ * g₂), h₁, h₂, h₃, rfl⟩

theorem eq_of_mem_interactionSet_of_comm {G : Type*} [CommGroup G] (a b : G) (C : ConjClasses G)
    (x : G × G × G) (hx : x ∈ interactionSet (ConjClasses.mk a) (ConjClasses.mk b) C) :
    ConjClasses.mk (a * b) = C ∧ x = (a, b, a * b) := by
  obtain ⟨x₁, x₂, x₃⟩ := x
  simp only [mem_interactionSet, mk_eq_mk_iff_isConj, isConj_iff_eq] at hx
  obtain ⟨rfl, rfl, h₃, rfl⟩ := hx
  exact ⟨h₃, rfl⟩

lemma interactionCount_eq_one [Finite G] {A B C : ConjClasses G} (y : G × G × G)
    (hy : y ∈ interactionSet A B C)
    (h : ∀ x ∈ interactionSet A B C, ∃ c : ConjAct G, c • y = x) : interactionCount A B C = 1 := by
  rw [interactionCount, Nat.card_eq_one_iff_exists]
  refine ⟨Quotient.mk'' ⟨y, hy⟩, fun p => Quotient.inductionOn p fun x => Quotient.sound ?_⟩
  obtain ⟨c, hc⟩ := h x.1 x.2
  exact MulAction.mem_orbit_iff.2 ⟨c, Subtype.ext hc⟩

lemma interactionCount_eq_zero [Finite G] {A B C : ConjClasses G} (h : ∀ x,
    x ∉ interactionSet A B C) :
    interactionCount A B C = 0 := by
  rw [interactionCount, Nat.card_eq_zero]
  exact Or.inl ⟨fun p => Quotient.inductionOn p fun x => h x.1 x.2⟩

open Classical in
theorem interactionCount_one_left [Finite G] (A C : ConjClasses G) :
    interactionCount (ConjClasses.mk 1) A C = if A = C then 1 else 0 := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective A
  have key : ∀ x ∈ interactionSet (ConjClasses.mk 1) (ConjClasses.mk g) C,
      ConjClasses.mk g = C ∧ ∃ c : G, x = (1, c * g * c⁻¹, c * g * c⁻¹) := by
    rintro ⟨x₁, x₂, x₃⟩ hx
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_interactionSet _ _ _ _).1 hx
    simp only at h₁ h₂ h₃ h₄
    rw [eq_comm, mk_eq_mk_iff_isConj, isConj_one_right] at h₁
    obtain ⟨c, rfl⟩ := isConj_iff.1 (mk_eq_mk_iff_isConj.1 h₂.symm)
    subst h₁
    rw [one_mul] at h₄
    subst h₄
    exact ⟨h₂.symm.trans h₃, c, rfl⟩
  split_ifs with h
  · subst h
    refine interactionCount_eq_one ((1 : G), g, g) ⟨rfl, rfl, rfl, one_mul g⟩ fun x hx => ?_
    obtain ⟨-, c, rfl⟩ := key x hx
    exact ⟨ConjAct.toConjAct c, by simp only [Prod.smul_mk, smul_one, ConjAct.toConjAct_smul]⟩
  · exact interactionCount_eq_zero fun x hx => h (key x hx).1

open Classical in
theorem interactionCount_of_comm {G : Type*} [CommGroup G] [Finite G] (a b : G) (C : ConjClasses G)
    :
    interactionCount (ConjClasses.mk a) (ConjClasses.mk b) C =
      if ConjClasses.mk (a * b) = C then 1 else 0 := by
  split_ifs with h
  · refine interactionCount_eq_one (a, b, a * b) ⟨rfl, rfl, h, rfl⟩ fun x hx => ⟨1, ?_⟩
    rw [one_smul, (eq_of_mem_interactionSet_of_comm a b C x hx).2]
  · exact interactionCount_eq_zero fun x hx => h (eq_of_mem_interactionSet_of_comm a b C x hx).1

theorem pairCount_mk [Finite G] (A B : ConjClasses G) (c : G) :
    pairCount A B (ConjClasses.mk c) =
      Nat.card {p : G × G // ConjClasses.mk p.1 = A ∧ ConjClasses.mk p.2 = B ∧ p.1 * p.2 = c} := by
  obtain ⟨u, hu⟩ : ∃ u : G, u * c * u⁻¹ = Quotient.out (ConjClasses.mk c) :=
    isConj_iff.1 (mk_eq_mk_iff_isConj.1 (Quotient.out_eq (ConjClasses.mk c)).symm)
  have hm (x : G) : ConjClasses.mk (u⁻¹ * x * u) = ConjClasses.mk x :=
    (mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨u⁻¹, by group⟩)).symm
  rw [pairCount, ← hu]
  refine Nat.card_congr (Equiv.subtypeEquiv
    ((MulAut.conj u⁻¹).toEquiv.prodCongr (MulAut.conj u⁻¹).toEquiv) fun p => ?_)
  simp only [Equiv.prodCongr_apply, Prod.map, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    MulAut.conj_apply, inv_inv, hm]
  refine and_congr_right' (and_congr_right' ⟨fun h => ?_, fun h => ?_⟩)
  · rw [show u⁻¹ * p.1 * u * (u⁻¹ * p.2 * u) = u⁻¹ * (p.1 * p.2) * u by group, h]
    group
  · rw [← h]
    group

theorem pairCount_comm [Finite G] (A B C : ConjClasses G) :
    pairCount A B C = pairCount B A C := by
  obtain ⟨c, rfl⟩ := mk_surjective C
  have hm (x u : G) : ConjClasses.mk (u * x * u⁻¹) = ConjClasses.mk x :=
    (mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨u, rfl⟩)).symm
  rw [pairCount_mk, pairCount_mk]
  exact Nat.card_congr
    { toFun := fun p => ⟨(p.1.2, p.1.2⁻¹ * p.1.1 * p.1.2⁻¹⁻¹), p.2.2.1, (hm _ _).trans p.2.1, by
        simpa only [inv_inv, mul_assoc, mul_inv_cancel_left] using p.2.2.2⟩
      invFun := fun q => ⟨(q.1.1 * q.1.2 * q.1.1⁻¹, q.1.1), (hm _ _).trans q.2.2.1, q.2.1, by
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using q.2.2.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (by dsimp only; group) rfl)
      right_inv := fun q => Subtype.ext (Prod.ext rfl (by dsimp only; group)) }

open Classical in
theorem pairCount_one_left [Finite G] (A C : ConjClasses G) :
    pairCount (ConjClasses.mk 1) A C = if A = C then 1 else 0 := by
  obtain ⟨c, rfl⟩ := mk_surjective C
  rw [pairCount_mk]
  have key (p : G × G) (hp : ConjClasses.mk p.1 = ConjClasses.mk 1 ∧ ConjClasses.mk p.2 = A ∧
      p.1 * p.2 = c) : A = ConjClasses.mk c ∧ p = (1, c) := by
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨h₁, h₂, h₃⟩ := hp
    rw [eq_comm, mk_eq_mk_iff_isConj, isConj_one_right] at h₁
    simp only at h₁ h₂ h₃
    subst h₁
    rw [one_mul] at h₃
    subst h₃
    exact ⟨h₂.symm, rfl⟩
  split_ifs with h
  · rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨(1, c), rfl, h.symm, one_mul c⟩, fun q => Subtype.ext (key q.1 q.2).2⟩
  · rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun q => h (key q.1 q.2).1⟩

open Classical in
theorem pairCount_of_comm {G : Type*} [CommGroup G] [Finite G] (a b : G) (C : ConjClasses G) :
    pairCount (ConjClasses.mk a) (ConjClasses.mk b) C =
      if ConjClasses.mk (a * b) = C then 1 else 0 := by
  obtain ⟨c, rfl⟩ := mk_surjective C
  rw [pairCount_mk]
  have key (p : G × G) (hp : ConjClasses.mk p.1 = ConjClasses.mk a ∧
      ConjClasses.mk p.2 = ConjClasses.mk b ∧ p.1 * p.2 = c) : p = (a, b) ∧ a * b = c := by
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨h₁, h₂, h₃⟩ := hp
    rw [mk_eq_mk_iff_isConj, isConj_iff_eq] at h₁ h₂
    subst h₁ h₂
    exact ⟨rfl, h₃⟩
  split_ifs with h
  · rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨(a, b), rfl, rfl, isConj_iff_eq.1 (mk_eq_mk_iff_isConj.1 h)⟩,
      fun q => Subtype.ext (key q.1 q.2).1⟩
  · rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun q => h (congrArg ConjClasses.mk (key q.1 q.2).2)⟩

variable (k : Type*) [CommSemiring k] [Fintype G] [DecidableEq G]

theorem classAlgebraMul_single (A B : ConjClasses G) :
    classAlgebraMul k (Pi.single A 1) (Pi.single B 1) = fun C => (pairCount A B C : k) := by
  ext C
  simp only [classAlgebraMul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.compr₂_apply,
      LinearMap.compl₁₂_apply, LinearMap.coe_proj, Function.eval, Pi.single_apply,
      LinearMap.mul_apply_apply, mul_ite, mul_one, mul_zero, LinearMap.toSpanSingleton_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_apply,
      Pi.zero_apply]

theorem classAlgebraMul_one_left (A : ConjClasses G) :
    classAlgebraMul k (Pi.single (ConjClasses.mk 1) 1) (Pi.single A 1) = Pi.single A 1 := by
  rw [classAlgebraMul_single]
  ext C
  rw [pairCount_one_left, Pi.single_apply]
  by_cases h : A = C
  · subst h; simp only [↓reduceIte, Nat.cast_one]
  · simp only [h, ↓reduceIte, Nat.cast_zero, Ne.symm h]

theorem classAlgebraMul_single_of_comm {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (a b : G) :
    classAlgebraMul k (Pi.single (ConjClasses.mk a) 1) (Pi.single (ConjClasses.mk b) 1) =
      Pi.single (ConjClasses.mk (a * b)) 1 := by
  rw [classAlgebraMul_single]
  ext C
  rw [pairCount_of_comm, Pi.single_apply]
  by_cases h : ConjClasses.mk (a * b) = C
  · subst h; simp only [↓reduceIte, Nat.cast_one]
  · simp only [h, ↓reduceIte, Nat.cast_zero, Ne.symm h]

lemma interactionCount_mk_eq_one {G : Type*} [Group G] [Finite G] (a b c y₁ y₂ : G)
    (hy : (∃ u, u * a * u⁻¹ = y₁) ∧ (∃ u, u * b * u⁻¹ = y₂) ∧ ∃ u, u * c * u⁻¹ = y₁ * y₂)
    (h : ∀ x₁ x₂ : G, (∃ u, u * a * u⁻¹ = x₁) → (∃ u, u * b * u⁻¹ = x₂) →
      (∃ u, u * c * u⁻¹ = x₁ * x₂) → ∃ u : G, u * y₁ * u⁻¹ = x₁ ∧ u * y₂ * u⁻¹ = x₂) :
    interactionCount (ConjClasses.mk a) (ConjClasses.mk b) (ConjClasses.mk c) = 1 := by
  have hc {x y : G} (e : ∃ u, u * x * u⁻¹ = y) : ConjClasses.mk y = ConjClasses.mk x :=
    (mk_eq_mk_iff_isConj.2 (isConj_iff.2 e)).symm
  have hc' {x y : G} (e : ConjClasses.mk y = ConjClasses.mk x) : ∃ u, u * x * u⁻¹ = y :=
    isConj_iff.1 (mk_eq_mk_iff_isConj.1 e.symm)
  refine interactionCount_eq_one (y₁, y₂, y₁ * y₂) ⟨hc hy.1, hc hy.2.1, hc hy.2.2, rfl⟩ ?_
  rintro ⟨x₁, x₂, x₃⟩ hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_interactionSet _ _ _ _).1 hx
  simp only at h₁ h₂ h₃ h₄
  subst h₄
  obtain ⟨u, hu₁, hu₂⟩ := h x₁ x₂ (hc' h₁) (hc' h₂) (hc' h₃)
  refine ⟨ConjAct.toConjAct u, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, ConjAct.toConjAct_smul]
  · exact hu₁
  · exact hu₂
  · rw [← hu₁, ← hu₂]
    group

lemma interactionCount_mk_eq_zero {G : Type*} [Group G] [Finite G] (a b c : G)
    (h : ∀ x₁ x₂ : G, (∃ u, u * a * u⁻¹ = x₁) → (∃ u, u * b * u⁻¹ = x₂) →
      ¬ ∃ u, u * c * u⁻¹ = x₁ * x₂) :
    interactionCount (ConjClasses.mk a) (ConjClasses.mk b) (ConjClasses.mk c) = 0 :=
  interactionCount_eq_zero fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_interactionSet _ _ _ _).1 hx
    refine h x.1 x.2.1 (isConj_iff.1 (mk_eq_mk_iff_isConj.1 h₁.symm))
      (isConj_iff.1 (mk_eq_mk_iff_isConj.1 h₂.symm)) ?_
    rw [h₄]
    exact isConj_iff.1 (mk_eq_mk_iff_isConj.1 h₃.symm)

lemma classAlgebraMul_apply (x y : ConjClasses G → k) (C : ConjClasses G) :
    classAlgebraMul k x y C = ∑ A, ∑ B, x A * y B * (pairCount A B C : k) := by
  simp only [classAlgebraMul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.compr₂_apply,
      LinearMap.compl₁₂_apply, LinearMap.coe_proj, Function.eval, LinearMap.mul_apply_apply,
      LinearMap.toSpanSingleton_apply, Pi.smul_apply, smul_eq_mul]

lemma pairCount_mk_eq_card (A B : ConjClasses G) (g : G) :
    pairCount A B (ConjClasses.mk g) =
      (Finset.univ.filter fun a : G =>
        ConjClasses.mk a = A ∧ ConjClasses.mk (a⁻¹ * g) = B).card := by
  rw [pairCount_mk, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun p => ⟨p.1.1, p.2.1, by rw [inv_mul_eq_of_eq_mul p.2.2.2.symm]; exact p.2.2.1⟩
      invFun := fun a => ⟨(a.1, a.1⁻¹ * g), a.2.1, a.2.2, mul_inv_cancel_left _ _⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (inv_mul_eq_of_eq_mul p.2.2.2.symm))
      right_inv := fun _ => rfl }

lemma pairCount_mk_mk_mk (a b c : G) :
    pairCount (ConjClasses.mk a) (ConjClasses.mk b) (ConjClasses.mk c) =
      (Finset.univ.filter fun x : G =>
        (∃ u, u * x * u⁻¹ = a) ∧ ∃ u, u * (x⁻¹ * c) * u⁻¹ = b).card := by
  rw [pairCount_mk_eq_card]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mk_eq_mk_iff_isConj, isConj_iff]

theorem classAlgebraMul_apply_mk (x y : ConjClasses G → k) (g : G) :
    classAlgebraMul k x y (ConjClasses.mk g) =
      ∑ a, x (ConjClasses.mk a) * y (ConjClasses.mk (a⁻¹ * g)) := by
  classical
  have h (a : G) : x (ConjClasses.mk a) * y (ConjClasses.mk (a⁻¹ * g)) = ∑ A, ∑ B, x A * y B *
      if ConjClasses.mk a = A then if ConjClasses.mk (a⁻¹ * g) = B then 1 else 0 else 0 := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [classAlgebraMul_apply, pairCount_mk_eq_card, Finset.natCast_card_filter,
    Finset.mul_sum, ite_and]
  simp_rw [h]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_comm

theorem classAlgebraMul_mul_comm (x y : ConjClasses G → k) :
    classAlgebraMul k x y = classAlgebraMul k y x := by
  funext C
  rw [classAlgebraMul_apply, classAlgebraMul_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => by
    rw [pairCount_comm, mul_comm (x A)]

theorem classAlgebraMul_mul_assoc (x y z : ConjClasses G → k) :
    classAlgebraMul k (classAlgebraMul k x y) z = classAlgebraMul k x (classAlgebraMul k y z) := by
  funext C
  obtain ⟨d, rfl⟩ := mk_surjective C
  simp only [classAlgebraMul_apply_mk, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft b)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, mul_assoc]

theorem _root_.MonoidAlgebra.coeff_classSum_apply (C : ConjClasses G) (g : G) :
    (MonoidAlgebra.classSum k C).coeff g = if ConjClasses.mk g = C then 1 else 0 := by
  classical
  rw [MonoidAlgebra.classSum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

theorem classSum_mul_classSum (A B : ConjClasses G) :
    MonoidAlgebra.classSum k A * MonoidAlgebra.classSum k B =
      ∑ C, (pairCount A B C : k) • MonoidAlgebra.classSum k C := by
  classical
  rw [← MonoidAlgebra.coeff_inj]
  ext g
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ => zero_mul _,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    MonoidAlgebra.coeff_classSum_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, pairCount_mk_eq_card, Finset.natCast_card_filter, ite_and]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl

section Dihedral

private abbrev D₃ : Type := DihedralGroup 3

private abbrev sr (i : ZMod 3) : D₃ := .sr i

private abbrev rot (i : ZMod 3) : D₃ := .r i

lemma univ_conjClasses_dihedralGroup_three :
    (Finset.univ : Finset (ConjClasses D₃)) = {ConjClasses.mk 1, ConjClasses.mk (sr 0),
        ConjClasses.mk (rot 1)} := by
  ext A
  obtain ⟨g, rfl⟩ := mk_surjective A
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
    mk_eq_mk_iff_isConj, isConj_iff]
  revert g
  decide

lemma mk_one_ne_mk_sr_dihedralGroup_three :
    (ConjClasses.mk 1 : ConjClasses D₃) ≠ ConjClasses.mk (sr 0) := by
  rw [Ne, mk_eq_mk_iff_isConj, isConj_iff]
  decide

lemma mk_one_ne_mk_r_dihedralGroup_three :
    (ConjClasses.mk 1 : ConjClasses D₃) ≠ ConjClasses.mk (rot 1) := by
  rw [Ne, mk_eq_mk_iff_isConj, isConj_iff]
  decide

lemma mk_sr_ne_mk_r_dihedralGroup_three :
    (ConjClasses.mk (sr 0) : ConjClasses D₃) ≠ ConjClasses.mk (rot 1) := by
  rw [Ne, mk_eq_mk_iff_isConj, isConj_iff]
  decide

theorem pairCount_dihedralGroup_three :
    pairCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk (sr 0)) (ConjClasses.mk (rot 1)) =
      3 := by
  rw [pairCount_mk_mk_mk]
  decide

theorem classAlgebraMul_dihedralGroup_three :
    classAlgebraMul ℚ (Pi.single (ConjClasses.mk (sr 0 : D₃)) 1)
        (Pi.single (ConjClasses.mk (sr 0)) 1) =
      Pi.single (ConjClasses.mk 1) 3 + Pi.single (ConjClasses.mk (rot 1)) 3 := by
  have n1 : pairCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk (sr 0)) (ConjClasses.mk 1) =
      3 := by
    rw [pairCount_mk_mk_mk]
    decide
  have nT : pairCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk (sr 0))
      (ConjClasses.mk (sr 0)) = 0 := by
    rw [pairCount_mk_mk_mk]
    decide
  have d₁ := mk_one_ne_mk_sr_dihedralGroup_three
  have d₂ := mk_one_ne_mk_r_dihedralGroup_three
  have d₃ := mk_sr_ne_mk_r_dihedralGroup_three
  rw [classAlgebraMul_single]
  funext C
  have hC := Finset.mem_univ C
  rw [univ_conjClasses_dihedralGroup_three] at hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl <;>
    simp only [Pi.add_apply, Pi.single_apply, n1, nT, pairCount_dihedralGroup_three, d₂, d₃,
      d₁.symm, d₂.symm, ↓reduceIte] <;>
    norm_num

theorem classAlgebraMul_dihedralGroup_three_not_assoc :
    ∑ E, interactionCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk (sr 0)) E *
        interactionCount E (ConjClasses.mk (rot 1)) (ConjClasses.mk (rot 1)) ≠
      ∑ E, interactionCount (ConjClasses.mk (sr 0 : D₃)) E (ConjClasses.mk (rot 1)) *
        interactionCount (ConjClasses.mk (sr 0)) (ConjClasses.mk (rot 1)) E := by
  have nTT1 : interactionCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk (sr 0)) (ConjClasses.mk
      1) = 1 :=
    interactionCount_mk_eq_one _ _ _ (sr 0) (sr 0) (by decide) (by decide)
  have nTTT : interactionCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk (sr 0)) (ConjClasses.mk
      (sr 0)) = 0 :=
    interactionCount_mk_eq_zero _ _ _ (by decide)
  have nTTR : interactionCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk (sr 0)) (ConjClasses.mk
      (rot 1)) = 1 :=
    interactionCount_mk_eq_one _ _ _ (sr 0) (sr 1) (by decide) (by decide)
  have n1RR : interactionCount (ConjClasses.mk (1 : D₃)) (ConjClasses.mk (rot 1)) (ConjClasses.mk
      (rot 1)) = 1 :=
    interactionCount_mk_eq_one _ _ _ 1 (rot 1) (by decide) (by decide)
  have nTRR : interactionCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk (rot 1))
      (ConjClasses.mk (rot 1)) = 0 :=
    interactionCount_mk_eq_zero _ _ _ (by decide)
  have nRRR : interactionCount (ConjClasses.mk (rot 1 : D₃)) (ConjClasses.mk (rot 1))
      (ConjClasses.mk (rot 1)) = 1 :=
    interactionCount_mk_eq_one _ _ _ (rot 1) (rot 1) (by decide) (by decide)
  have nTR1 : interactionCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk (rot 1))
      (ConjClasses.mk 1) = 0 :=
    interactionCount_mk_eq_zero _ _ _ (by decide)
  have nTRT : interactionCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk (rot 1))
      (ConjClasses.mk (sr 0)) = 1 :=
    interactionCount_mk_eq_one _ _ _ (sr 0) (rot 1) (by decide) (by decide)
  have nT1R : interactionCount (ConjClasses.mk (sr 0 : D₃)) (ConjClasses.mk 1) (ConjClasses.mk (rot
      1)) = 0 :=
    interactionCount_mk_eq_zero _ _ _ (by decide)
  have h₁ : (ConjClasses.mk 1 : ConjClasses D₃) ∉ ({ConjClasses.mk (sr 0), ConjClasses.mk (rot 1)} :
      Finset (ConjClasses D₃)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, mk_one_ne_mk_sr_dihedralGroup_three,
      mk_one_ne_mk_r_dihedralGroup_three, or_self, not_false_eq_true]
  have h₂ : (ConjClasses.mk (sr 0) : ConjClasses D₃) ∉ ({ConjClasses.mk (rot 1)} :
      Finset (ConjClasses D₃)) := by
    simp only [Finset.mem_singleton, mk_sr_ne_mk_r_dihedralGroup_three, not_false_eq_true]
  rw [univ_conjClasses_dihedralGroup_three, Finset.sum_insert h₁, Finset.sum_insert h₂,
    Finset.sum_singleton, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton,
    nTT1, nTTT, nTTR, n1RR, nTRR, nRRR, nTR1, nTRT, nT1R]
  decide

end Dihedral

end ConjClasses

namespace OrbifoldSanity

variable {ι : Type*} [DecidableEq ι]

def lineAt (i : ι) : Submodule ℚ (ι → ℚ) := ℚ ∙ Pi.single i 1

lemma iSupIndep_lineAt [Finite ι] : iSupIndep (lineAt (ι := ι)) := by
  have h := (Pi.basisFun ℚ ι).linearIndependent.iSupIndep_span_singleton
  simp only [Pi.basisFun_apply] at h
  exact h

lemma iSup_lineAt [Finite ι] : ⨆ i, lineAt (ι := ι) i = ⊤ := by
  have h := (Pi.basisFun ℚ ι).span_eq
  rw [Submodule.span_range_eq_iSup] at h
  simp only [Pi.basisFun_apply] at h
  exact h

lemma lineAt_ne_bot (i : ι) : lineAt i ≠ ⊥ :=
  Submodule.span_singleton_eq_bot.not.2 (Pi.single_ne_zero_iff.2 one_ne_zero)

def diagMap (d : ι → ℚ) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun f i := d i * f i
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, mul_add]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [DecidableEq ι] in
lemma diagMap_apply (d : ι → ℚ) (f : ι → ℚ) (i : ι) : diagMap d f i = d i * f i := rfl

lemma diagMap_single (d : ι → ℚ) (i : ι) (c : ℚ) :
    diagMap d (Pi.single i c) = d i • Pi.single i c := by
  ext j
  rw [diagMap_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    rfl
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

lemma map_lineAt_diagMap (d : ι → ℚ) {i : ι} (hd : d i ≠ 0) :
    (lineAt i).map (diagMap d) = lineAt i := by
  rw [lineAt, Submodule.map_span, Set.image_singleton, diagMap_single,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hd)]

variable {G : Type*} [Group G]

def diagRep (χ : ι → G →* ℚˣ) : Representation ℚ G (ι → ℚ) where
  toFun g := diagMap fun i => (χ i g : ℚ)
  map_one' := by
    ext f i
    simp only [diagMap_apply, map_one, Units.val_one, one_mul, Module.End.one_apply]
  map_mul' a b := by
    ext f i
    simp only [diagMap_apply, map_mul, Units.val_mul, Module.End.mul_apply, mul_assoc]

omit [DecidableEq ι] in
lemma diagRep_apply (χ : ι → G →* ℚˣ) (g : G) (f : ι → ℚ) (i : ι) :
    diagRep χ g f i = (χ i g : ℚ) * f i := rfl

lemma map_lineAt_diagRep (χ : ι → G →* ℚˣ) (g : G) (i : ι) :
    (lineAt i).map (diagRep χ g) = lineAt i :=
  map_lineAt_diagMap _ (χ i g).ne_zero

def signChar : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

inductive Ising
  | one
  | sigma
  | eps
  deriving DecidableEq

instance : Fintype Ising := ⟨{.one, .sigma, .eps}, fun x => by cases x <;> simp⟩

def isingFusion : Ising → Ising → Ising → ℕ
  | .one, j, l => if j = l then 1 else 0
  | i, .one, l => if i = l then 1 else 0
  | .sigma, .sigma, .one => 1
  | .sigma, .sigma, .eps => 1
  | .sigma, .eps, .sigma => 1
  | .eps, .sigma, .sigma => 1
  | .eps, .eps, .one => 1
  | _, _, _ => 0

lemma signChar_neg_one : (signChar (-1) : ℚ) = -1 := by
  simp [signChar]

def twoSectorChar (g : ℤˣ) : ℤˣ →* ℚˣ := if g = 1 then 1 else signChar

def twoSectors : Orbifold.TwistedSectors ℚ ℤˣ (ℤˣ → ℚ) where
  ρ := diagRep twoSectorChar
  sector := lineAt
  isInternal :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_lineAt iSup_lineAt
  map_sector g h := by
    rw [mul_comm h g, mul_inv_cancel_right]
    exact map_lineAt_diagRep _ _ _

theorem twoSectors_sector_neg_one_ne_bot : twoSectors.sector (-1) ≠ ⊥ := lineAt_ne_bot _

theorem twoSectors_neg_one_twisted :
    twoSectors.ρ (-1) (Pi.single (-1) 1) = -Pi.single (-1) 1 := by
  show diagMap _ (Pi.single (-1 : ℤˣ) 1) = -Pi.single (-1 : ℤˣ) 1
  rw [diagMap_single]
  show ((if (-1 : ℤˣ) = 1 then 1 else signChar) (-1) : ℚ) • Pi.single (-1 : ℤˣ) (1 : ℚ) =
    -Pi.single (-1 : ℤˣ) 1
  rw [if_neg (by decide), signChar_neg_one, neg_one_smul]

end OrbifoldSanity

namespace ComplementaryLemmas.RationalCFT

open MajoranaFermion OrbifoldSanity

/-- The sector and the parity of the states of a representation of the Ising model. -/
def isingKind : Ising → FermionSector × ℤˣ
  | .one => (.neveuSchwarz, 1)
  | .sigma => (.ramond, 1)
  | .eps => (.neveuSchwarz, -1)

/-- The three representations of the Ising model: the even and the odd states of the Neveu–Schwarz
sector and the even states of the Ramond sector of a free Majorana fermion. -/
def IsingRep (i : Ising) : Type := part (isingKind i).1 (isingKind i).2

noncomputable instance (i : Ising) : AddCommGroup (IsingRep i) :=
  inferInstanceAs (AddCommGroup (part (isingKind i).1 (isingKind i).2))

noncomputable instance (i : Ising) : Module ℂ (IsingRep i) :=
  inferInstanceAs (Module ℂ (part (isingKind i).1 (isingKind i).2))

/-- The vacuum is even. -/
theorem vacuum_mem_part (s : FermionSector) : vacuum s ∈ part s 1 :=
  mem_part.2 (by
    rw [Majorana.parity_vacuum, Units.val_one, Int.cast_one]
    exact (one_smul ℂ (vacuum s)).symm)

/-- The states `ψ_r|0⟩` are odd. -/
theorem mode_vacuum_mem_part (s : FermionSector) (k : ℤ) : mode s k • vacuum s ∈ part s (-1) :=
  mem_part.2 (by
    rw [Majorana.parity_mode_smul, Majorana.parity_vacuum, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]
    exact (neg_one_smul ℂ (mode s k • vacuum s)).symm)

/-- No state of the Ramond sector has energy zero. -/
theorem eq_zero_ramond {x : part .ramond 1} (hx : partMode .ramond 1 0 x = 0) : x = 0 := by
  by_contra h0
  obtain ⟨m, hm⟩ := Majorana.exists_eq_of_ramond (c := 0)
    ((congrArg Subtype.val hx).trans (zero_smul ℂ (x : SectorSpace .ramond)).symm)
    fun h => h0 (Subtype.ext h)
  have h1 : (16⁻¹ + m : ℝ) = 0 := Complex.ofReal_injective (by push_cast; exact hm.symm)
  linarith [m.cast_nonneg (α := ℝ)]

/-- No odd state of the Neveu–Schwarz sector has energy zero. -/
theorem eq_zero_odd {x : part .neveuSchwarz (-1)} (hx : partMode .neveuSchwarz (-1) 0 x = 0) :
    x = 0 := by
  obtain ⟨a, ha⟩ := Majorana.exists_eq_smul_vacuum_neveuSchwarz (congrArg Subtype.val hx)
  have h1 := mem_part.1 x.2
  have h2 : parity .neveuSchwarz x = (x : SectorSpace .neveuSchwarz) := by
    rw [show (x : SectorSpace .neveuSchwarz) = a • vacuum .neveuSchwarz from ha, map_smul,
      Majorana.parity_vacuum]
  rw [h2, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
  refine Subtype.ext ?_
  change (x : SectorSpace .neveuSchwarz) = 0
  linear_combination (norm := module) (2⁻¹ : ℂ) • h1

/-- The three representations of the Ising model with their Virasoro modes and fusion rules. -/
noncomputable def ising : Chiral Ising IsingRep where
  vacuum := .one
  conj := id
  conj_vacuum := rfl
  fusion := isingFusion
  fusion_comm := by decide
  fusion_rotate := by decide
  fusion_vacuum_conj := by decide
  fusion_vacuum_of_ne := by decide
  fusion_assoc := by
    simp only [finsum_eq_sum_of_fintype]
    decide
  c := 2⁻¹
  L i := partMode _ _
  mul_sub i := partMode_mul_sub
  nontrivial i := by
    cases i
    · exact ⟨⟨_, vacuum_mem_part _⟩, 0, fun h => vacuum_ne_zero _ (congrArg Subtype.val h)⟩
    · exact ⟨⟨_, vacuum_mem_part _⟩, 0, fun h => vacuum_ne_zero _ (congrArg Subtype.val h)⟩
    · exact ⟨⟨_, mode_vacuum_mem_part _ (-1)⟩, 0, fun h =>
        neveuSchwarz_mode_neg_half_smul_vacuum_ne_zero (congrArg Subtype.val h)⟩
  isNonneg i := isNonneg_partMode _ _
  state := ⟨_, vacuum_mem_part _⟩
  state_ne_zero h := vacuum_ne_zero _ (congrArg Subtype.val h)
  L_state n hn := Subtype.ext
    (virasoro_vacuum (Majorana.isFock .neveuSchwarz) (Majorana.isVirasoro .neveuSchwarz) hn)
  eq_smul_state x hx := by
    obtain ⟨a, ha⟩ := Majorana.exists_eq_smul_vacuum_neveuSchwarz (congrArg Subtype.val hx)
    exact ⟨a, Subtype.ext ha⟩
  eq_zero i hi x hx := by
    cases i
    · exact absurd rfl hi
    · exact eq_zero_ramond hx
    · exact eq_zero_odd hx

/-- **The Ising model** is a rational conformal field theory of central charge `1/2` with the three
representations `1`, `σ` and `ε` and the fusion rules `σ × σ = 1 + ε`, `σ × ε = σ`, `ε × ε = 1`. -/
theorem exists_ising : ∃ C : RationalCFT ℂ Ising (∀ i, IsingRep i ⊗[ℂ] IsingRep i),
    C.vacuum = .one ∧ C.fusion = isingFusion ∧ ∀ b, C.centralCharge b = 2⁻¹ :=
  ⟨ising.theory, rfl, rfl, fun _ => rfl⟩

/-- The Ising model is not holomorphic. -/
theorem not_isHolomorphic_ising : ¬ ising.theory.IsHolomorphic :=
  _root_.RationalCFT.not_isHolomorphic _ (i := .one) (j := .sigma) (by decide)

/-- The symmetry of the Ising model that changes the sign of the spin field. -/
noncomputable def isingFlip : ising.theory.Symmetry ℤˣ :=
  ising.phases fun i => if i = .sigma then Units.map (Int.castRingHom ℂ).toMonoidHom else 1

/-- The spin flip is inner. -/
theorem isInner_isingFlip : isingFlip.IsInner := fun _ => rfl

/-- The spin flip changes the sign of the states in the sector of the spin field. -/
theorem isingFlip_neg_one {x : ∀ i, IsingRep i ⊗[ℂ] IsingRep i}
    (hx : x ∈ ising.theory.sector (.sigma, .sigma)) : isingFlip.ρ (-1) x = -x := by
  refine funext fun i => ?_
  change ((if i = .sigma then Units.map (Int.castRingHom ℂ).toMonoidHom else 1 : ℤˣ →* ℂˣ) (-1) : ℂ) •
    x i = -x i
  by_cases hi : i = .sigma
  · rw [if_pos hi]
    simp
  · rw [hx i fun h => hi (congrArg Prod.fst h), smul_zero, neg_zero]

/-- No symmetry exchanges `σ` and `ε`, or moves labels of the Ising model in any other way: the fusion
rules tell the labels apart. So all its symmetries are inner. -/
theorem isInner_of_ising {k H G : Type*} [Field k] [AddCommGroup H] [Module k H] [Group G] [Finite G]
    {C : RationalCFT k Ising H} (hv : C.vacuum = .one) (hf : C.fusion = isingFusion)
    (S : C.Symmetry G) : S.IsInner := fun g => by
  have key : ∀ π : Equiv.Perm Ising, π .one = .one →
      (∀ i j l, isingFusion (π i) (π j) (π l) = isingFusion i j l) → π = 1 := by decide
  refine key _ ?_ ?_
  · rw [← hv, S.perm_vacuum]
  · rw [← hf]
    exact S.fusion_perm g

/-- The exchange of the two factors of a pair of Ising models is outer: it exchanges the
representations `σ ⊗ 1` and `1 ⊗ σ`. -/
theorem isOuter_swapSymmetry : ising.swapSymmetry.IsOuter (-1) := fun h => by
  have h1 := congrArg (fun π : Equiv.Perm (Ising × Ising) => π (.sigma, .one)) h
  change ((Ising.one, Ising.sigma) : Ising × Ising) = (.sigma, .one) at h1
  exact absurd h1 (by decide)

end ComplementaryLemmas.RationalCFT

namespace OrbifoldValueRows

open Representation

variable {H : Type*} [AddCommGroup H]

theorem disjoint_sector_false_true [Module ℚ H] :
    ∀ C : RationalCFT ℚ Bool H, Disjoint (C.sector (false, false)) (C.sector (true, true)) :=
  fun C => RationalCFT.disjoint_sector C (by decide)

theorem not_exists_symmetry_perm_id_bool [Module ℚ H] :
    ¬ ∃ (C : RationalCFT ℚ Bool H) (S : C.Symmetry (Equiv.Perm Bool)),
      S.perm = MonoidHom.id _ :=
  fun ⟨C, h⟩ => RationalCFT.not_symmetry_of_perm_vacuum C h

theorem not_exists_symmetry_breaking_fusion [Module ℂ H] :
    ¬ ∃ (C : RationalCFT ℂ OrbifoldSanity.Ising H) (S : C.Symmetry ℤˣ),
      C.fusion = OrbifoldSanity.isingFusion ∧ S.perm (-1) .sigma = .eps := by
  rintro ⟨C, S, hN, hp⟩
  have h : S.perm (-1) .eps = .sigma := by
    rw [← hp, ← Equiv.Perm.mul_apply, ← map_mul, neg_one_mul, neg_neg, map_one, Equiv.Perm.one_apply]
  have h1 := S.fusion_perm (-1) .sigma .sigma .eps
  rw [hp, h, hN] at h1
  exact absurd h1 (by decide)

theorem single_one_not_mem_isotypicComponent :
    MonoidAlgebra.single (1 : ℤˣ) (1 : ℚ) ∉
      isotypicComponent (Representation.trivial ℚ ℤˣ ℚ) (Representation.ofMulAction ℚ ℤˣ ℤˣ) := by
  intro h
  obtain ⟨t, ht⟩ := LinearMap.mem_range.1 h
  have key : ∀ t, Representation.ofMulAction ℚ ℤˣ ℤˣ (-1)
      (TensorProduct.lift (multiplicitySpace (Representation.trivial ℚ ℤˣ ℚ)
        (Representation.ofMulAction ℚ ℤˣ ℤˣ)).subtype t) =
      TensorProduct.lift (multiplicitySpace (Representation.trivial ℚ ℤˣ ℚ)
        (Representation.ofMulAction ℚ ℤˣ ℤˣ)).subtype t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x =>
      have := LinearMap.congr_fun (f.2 (-1)) x
      simpa [Representation.linHom_apply] using this
    | add a b ha hb => simp only [map_add, ha, hb]
  have := key t
  rw [ht, Representation.ofMulAction_single] at this
  simp [MonoidAlgebra.single_left_inj] at this

theorem chiralVertexMap_inl_inr_inl :
    ∀ (f₁ f₂ f₃ : multiplicitySpace (Representation.trivial ℚ ℤˣ ℚ)
        (Representation.trivial ℚ ℤˣ (ℚ × ℚ)))
      (a : (tprod (tprod (Representation.trivial ℚ ℤˣ ℚ) (Representation.trivial ℚ ℤˣ ℚ))
        (Representation.trivial ℚ ℤˣ ℚ)).invariants),
      (f₁ : ℚ →ₗ[ℚ] ℚ × ℚ) = LinearMap.inl ℚ ℚ ℚ → (f₂ : ℚ →ₗ[ℚ] ℚ × ℚ) = LinearMap.inr ℚ ℚ ℚ →
      (f₃ : ℚ →ₗ[ℚ] ℚ × ℚ) = LinearMap.inl ℚ ℚ ℚ → (a : (ℚ ⊗[ℚ] ℚ) ⊗[ℚ] ℚ) = (1 ⊗ₜ 1) ⊗ₜ 1 →
      chiralVertexMap _ _ _ _ (((f₁ ⊗ₜ f₂) ⊗ₜ f₃) ⊗ₜ a) =
        (((1, 0) : ℚ × ℚ) ⊗ₜ ((0, 1) : ℚ × ℚ)) ⊗ₜ ((1, 0) : ℚ × ℚ) := by
  rintro f₁ f₂ f₃ ⟨a, ha⟩ h₁ h₂ h₃ rfl
  rw [chiralVertexMap_tmul, h₁, h₂, h₃]
  rfl

theorem single_one_not_mem_hilbertSpace :
    ∀ S : Orbifold.TwistedSectors ℚ ℤˣ (MonoidAlgebra ℚ ℤˣ),
      S.ρ = Representation.ofMulAction ℚ ℤˣ ℤˣ →
      MonoidAlgebra.single 1 1 ∉ S.hilbertSpace := by
  intro S hS h
  have := (Orbifold.TwistedSectors.mem_hilbertSpace_iff S _).1 h (-1)
  rw [hS, Representation.ofMulAction_single] at this
  simp [MonoidAlgebra.single_left_inj] at this

theorem apply_one_ne_single_of_mem_twistedModule :
    ∀ S : Orbifold.TwistedSectors ℚ ℤˣ (MonoidAlgebra ℚ ℤˣ),
      S.ρ = Representation.ofMulAction ℚ ℤˣ ℤˣ →
      ∀ f ∈ S.twistedModule 1 (Representation.trivial ℚ (Subgroup.centralizer ({1} : Set ℤˣ)) ℚ),
        ((f 1 : S.sector 1) : MonoidAlgebra ℚ ℤˣ) ≠ MonoidAlgebra.single 1 1 := by
  intro S hS f hf h
  have := congrArg Subtype.val (LinearMap.congr_fun (hf ⟨-1, Subgroup.mem_centralizer_iff.2
    fun _ _ => mul_comm _ _⟩) 1)
  simp only [Representation.linHom_apply, LinearMap.comp_apply, Representation.trivial_apply]
    at this
  rw [Orbifold.TwistedSectors.coe_sectorRep_apply, h, hS, Representation.ofMulAction_single]
    at this
  simp [MonoidAlgebra.single_left_inj] at this

theorem mk_one_not_mem_fusionClasses_zmod_three :
    ConjClasses.mk (1 : Multiplicative (ZMod 3)) ∉
      ConjClasses.fusionClasses (ConjClasses.mk (Multiplicative.ofAdd 1))
        (ConjClasses.mk (Multiplicative.ofAdd 1)) := by
  rw [ConjClasses.fusionClasses_mk_of_comm, Set.mem_singleton_iff,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq]
  decide

theorem r_one_sr_zero_mem_interactionSet :
    ((DihedralGroup.r 1, DihedralGroup.sr 0, DihedralGroup.sr 2) :
        DihedralGroup 3 × DihedralGroup 3 × DihedralGroup 3) ∈
      ConjClasses.interactionSet (ConjClasses.mk (DihedralGroup.r 1))
        (ConjClasses.mk (DihedralGroup.sr 0)) (ConjClasses.mk (DihedralGroup.sr 2)) :=
  ⟨rfl, rfl, rfl, by decide⟩

theorem interactionCount_one_sr_sr :
    ConjClasses.interactionCount (ConjClasses.mk (1 : DihedralGroup 3))
      (ConjClasses.mk (DihedralGroup.sr 0)) (ConjClasses.mk (DihedralGroup.sr 0)) = 1 := by
  rw [ConjClasses.interactionCount_one_left, if_pos rfl]

theorem pairCount_one_sr_sr :
    ConjClasses.pairCount (ConjClasses.mk (1 : DihedralGroup 3))
      (ConjClasses.mk (DihedralGroup.sr 0)) (ConjClasses.mk (DihedralGroup.sr 0)) = 1 := by
  rw [ConjClasses.pairCount_one_left, if_pos rfl]

theorem classAlgebraMul_zmod_three_apply :
    ConjClasses.classAlgebraMul ℚ
        (Pi.single (ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 3))) 1)
        (Pi.single (ConjClasses.mk (Multiplicative.ofAdd 1)) 1)
        (ConjClasses.mk (Multiplicative.ofAdd 2)) = 1 := by
  rw [ConjClasses.classAlgebraMul_single_of_comm]
  exact Pi.single_eq_same _ _

end OrbifoldValueRows
