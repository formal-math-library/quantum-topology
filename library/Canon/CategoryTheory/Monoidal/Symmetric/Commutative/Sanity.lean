import Canon.CategoryTheory.Monoidal.Symmetric.Commutative
import Canon.Models.BarrattEccles
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Polynomial.Div
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Canon.RingTheory.FormalGroup.Lazard
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

universe u

open CategoryTheory CochainComplex Polynomial
open scoped TensorProduct

section KoszulSign

/-- Swapping two odd elements costs the Koszul sign `-1`. -/
theorem Equiv.Perm.koszulSign_swap_odd_odd :
    (Equiv.swap (0 : Fin 2) 1).koszulSign ![1, 1] = -1 := by
  simp [Equiv.Perm.koszulSign, Fin.sum_univ_two, Int.negOnePow_one]

/-- Reordering by the identity carries no sign, whatever the degrees. -/
theorem Equiv.Perm.koszulSign_one {n : ℕ} (k : Fin n → ℤ) :
    (1 : Equiv.Perm (Fin n)).koszulSign k = 1 := by
  unfold Equiv.Perm.koszulSign
  rw [Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
    if_neg fun h => lt_asymm h.1 (by simpa using h.2), Int.negOnePow_zero]

/-- In an E∞ operad the transposition never acts trivially on a nonzero group of binary
operations: a strictly commutative product (the operad `Com`) is not E∞. -/
theorem DGOperad.IsEInfinity.relabel_swap_ne_id {O : DGOperad.{u}} (hO : O.IsEInfinity) (a : ℤ)
    [Nontrivial ((O.ops 2).X a)] : (O.relabel (Equiv.swap (0 : Fin 2) 1)).f a ≠ 𝟙 _ := by
  intro h
  obtain ⟨ι, act, b, hfree, hb⟩ := hO.1 2 a
  obtain ⟨i⟩ : Nonempty ι := b.index_nonempty
  have h1 := hb (Equiv.swap 0 1) i
  rw [h] at h1
  have h2 : act (Equiv.swap 0 1) i = i := b.injective (by simpa using h1.symm)
  exact absurd (hfree _ _ h2) (by decide)

/-- The zero cochain complex. -/
def zeroComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ PUnit
  d _ _ := 0

instance : Subsingleton (Total zeroComplex) :=
  ⟨fun _ _ => DirectSum.ext fun _ => Subsingleton.elim (α := PUnit) _ _⟩

/-- The zero dg operad, `O(n) = 0`. -/
def zeroOperad : DGOperad.{0} where
  ops _ := zeroComplex
  relabel _ := 𝟙 _
  relabel_refl _ := rfl
  relabel_trans _ _ := (Category.id_comp _).symm
  comp _ := 0
  comp_of := by intros; exact ⟨0, Subsingleton.elim _ _⟩
  d_comp := by intros; exact Subsingleton.elim _ _
  unit := 0
  d_unit := map_zero _
  unit_comp := by intros; exact Subsingleton.elim _ _
  comp_unit := by intros; exact Subsingleton.elim _ _
  comp_assoc := by intros; exact Subsingleton.elim _ _
  comp_comm := by intros; exact Subsingleton.elim _ _
  relabel_comp := by intros; exact Subsingleton.elim _ _

instance (n : ℕ) : Subsingleton (Total (zeroOperad.ops n)) :=
  inferInstanceAs (Subsingleton (Total zeroComplex))

/-- The zero operad is not E∞: its `H⁰(O(1))` is `0`, not `ℤ`. -/
theorem zeroOperad_not_isEInfinity : ¬ zeroOperad.IsEInfinity := by
  rintro ⟨_, _, ⟨ε⟩⟩
  have h0 : ε.aug 1 (DirectSum.of (fun k => (zeroOperad.ops 1).X k) 0 zeroOperad.unit) = 0 := by
    rw [Subsingleton.elim (α := Total (zeroOperad.ops 1))
      (DirectSum.of (fun k => (zeroOperad.ops 1).X k) 0 zeroOperad.unit) 0, map_zero]
  exact zero_ne_one (h0.symm.trans ε.aug_unit)

/-- An algebra over the zero operad is the zero complex (the unit acts as the identity). -/
theorem zeroOperad_algebra_subsingleton (A : zeroOperad.Algebra) : Subsingleton A.C.Total := by
  refine ⟨fun x y => ?_⟩
  have hx := A.act_unit (fun _ => x)
  have hy := A.act_unit (fun _ => y)
  rw [Subsingleton.elim (α := Total (zeroOperad.ops 1))
    (DirectSum.of (fun k => (zeroOperad.ops 1).X k) 0 zeroOperad.unit) 0, map_zero] at hx hy
  exact (show (0 : A.C.Total) = x from hx).symm.trans (show (0 : A.C.Total) = y from hy)

end KoszulSign

namespace CategoryTheory.FreeCommMon

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] {V : C}

/-- The comparison maps between two realisations of `Sym(V)` are mutually inverse. -/
theorem lift_ι_comp_lift_ι (F G : FreeCommMon V) : F.lift G.ι ≫ G.lift F.ι = 𝟙 F.obj :=
  (F.lift_unique F.ι _ (by
    rw [CommMon.comp_hom]
    exact (Category.assoc _ _ _).symm.trans (by rw [F.ι_lift]; exact G.ι_lift _))).trans
    (F.lift_unique F.ι (𝟙 _) (by rw [CommMon.id_hom]; exact Category.comp_id _)).symm

/-- `Sym(V)` is unique up to isomorphism of commutative monoids. -/
theorem nonempty_iso (F G : FreeCommMon V) : Nonempty (F.obj ≅ G.obj) :=
  ⟨⟨F.lift G.ι, G.lift F.ι, lift_ι_comp_lift_ι F G, lift_ι_comp_lift_ι G F⟩⟩

end CategoryTheory.FreeCommMon

namespace KTheory

/-- The free module of rank one. -/
abbrev freeOne (R : Type u) [CommRing R] : FGProj R :=
  ⟨ModuleCat.of R R, inferInstance, inferInstance⟩

/-- The zero module. -/
abbrev zeroMod (R : Type u) [CommRing R] : FGProj R :=
  ⟨ModuleCat.of R PUnit, inferInstance, inferInstance⟩

/-- `M ≃ M × 0`. -/
def prodZero {R : Type u} [CommRing R] (M : FGProj R) : M.1 ≃ₗ[R] M.1 × (zeroMod R).1 where
  toFun x := (x, 0)
  invFun p := p.1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Subsingleton.elim (α := PUnit) _ _)

private theorem cls_rel {R : Type u} [CommRing R] {L M N : FGProj R}
    (e : L.1 ≃ₗ[R] M.1 × N.1) : K0.cls L - K0.cls M - K0.cls N = 0 := by
  unfold K0.cls
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨L, M, N, ⟨e⟩, rfl⟩

private theorem cls_eq_of_equiv {R : Type u} [CommRing R] {M N : FGProj R}
    (e : M.1 ≃ₗ[R] N.1) : K0.cls M = K0.cls N := by
  have hZ := cls_rel (prodZero (zeroMod R))
  rw [sub_self, zero_sub, neg_eq_zero] at hZ
  have h := cls_rel (e.trans (prodZero N))
  rwa [hZ, sub_zero, sub_eq_zero] at h

/-- Base change sends the trivial line bundle to the trivial line bundle: `f^*[R] = [S]`. -/
theorem K0.map_cls_freeOne {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    K0.map f (K0.cls (freeOne R)) = K0.cls (freeOne S) := by
  let _ : Algebra R S := f.toAlgebra
  simp only [K0.map, K0.cls, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]
  exact cls_eq_of_equiv (TensorProduct.AlgebraTensorModule.rid R S S)

/-- Rank over `ℂ`. -/
noncomputable def rankC : K0 ℂ →+ ℤ :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun M : FGProj ℂ => (Module.finrank ℂ M.1 : ℤ)) <| by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨L, M, N, ⟨e⟩, rfl⟩
    have := M.2.1
    have := N.2.1
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    rw [e.finrank_eq, Module.finrank_prod]
    push_cast
    ring

/-- Evaluation at a point. -/
noncomputable def evalAt {X : Type} [TopologicalSpace X] (x₀ : X) : C(X, ℂ) →+* ℂ where
  toFun g := g x₀
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- For `X ≠ ∅` the trivial line bundle on `S¹ × X` is not in `K¹(X)`: `K¹` is the relative
group, not all of `K⁰(S¹ × X)` nor the part pulled back from `X`. -/
theorem TopologicalK1.cls_freeOne_not_mem (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (x₀ : X) : K0.cls (freeOne C(Circle × X, ℂ)) ∉ TopologicalK1 X := by
  intro h
  rw [TopologicalK1, AddMonoidHom.mem_ker, K0.map_cls_freeOne] at h
  have h2 := congrArg (fun y => rankC (K0.map (evalAt x₀) y)) h
  simp only [map_zero, K0.map_cls_freeOne] at h2
  have h1 : rankC (K0.cls (freeOne ℂ)) = 1 := by
    simp only [rankC, K0.cls, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]
    exact_mod_cast Module.finrank_self ℂ
  exact one_ne_zero (h1.symm.trans h2)

end KTheory

private theorem iSup_last_le {α : Type*} [CompleteLattice α] {n : ℕ} (P : Fin (n + 1) → α) :
    (⨆ (i : Fin (n + 1)) (_ : Fin.last n ≤ i), P i) = P (Fin.last n) :=
  le_antisymm (iSup₂_le fun i hi => by rw [le_antisymm (Fin.le_last i) hi])
    (le_iSup₂_of_le (Fin.last n) le_rfl le_rfl)

/-- Mathlib's triangulated envelope of the empty property is empty, not the zero objects. -/
private theorem triangEnvelope_bot {C : Type*} [Category C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [Pretriangulated C] : (⊥ : ObjectProperty C).triangEnvelope = ⊥ := by
  ext X
  simp only [ObjectProperty.prop_triangEnvelope_iff, ObjectProperty.triangEnvelopeIter,
    ObjectProperty.shiftClosure_bot, ObjectProperty.limitsClosure_bot,
    ObjectProperty.retractClosure_bot, ObjectProperty.extensionProductIter_bot]
  simp

namespace CategoryTheory.Pretriangulated.SemiOrthogonalDecomposition

variable {C : Type*} [Category C] [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Under a mutation by `σ`, the last piece and the piece `σ(last)` generate the same
subcategory. -/
theorem IsMutationOf.triangEnvelope_last {n : ℕ} {𝒜 𝒜' : SemiOrthogonalDecomposition C (n + 1)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : 𝒜'.IsMutationOf 𝒜 σ) :
    (𝒜.piece (Fin.last n)).triangEnvelope = (𝒜'.piece (σ (Fin.last n))).triangEnvelope := by
  have := h (Fin.last n)
  rwa [iSup_last_le 𝒜.piece, iSup_last_le (fun i => 𝒜'.piece (σ i))] at this

/-- For two pieces, `𝒜'` is the mutation of `𝒜` by the transposition iff `⟨𝒜₁⟩ = ⟨𝒜'₀⟩` (a right
mutation `⟨A, B⟩ ↦ ⟨B, R_B A⟩`); the `j = 0` condition is the generation of both. -/
theorem isMutationOf_swap_iff (𝒜 𝒜' : SemiOrthogonalDecomposition C 2) :
    𝒜'.IsMutationOf 𝒜 (Equiv.swap 0 1) ↔
      (𝒜.piece 1).triangEnvelope = (𝒜'.piece 0).triangEnvelope := by
  constructor
  · intro h
    have := h.triangEnvelope_last
    rwa [show Fin.last 1 = (1 : Fin 2) from rfl, Equiv.swap_apply_right] at this
  · intro h j
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · have e1 : (⨆ (i : Fin 2) (_ : (0 : Fin 2) ≤ i), 𝒜.piece i) = ⨆ i, 𝒜.piece i :=
        le_antisymm (iSup₂_le fun i _ => le_iSup 𝒜.piece i)
          (iSup_le fun i => le_iSup₂_of_le i (Fin.zero_le i) le_rfl)
      have e2 : (⨆ (i : Fin 2) (_ : (0 : Fin 2) ≤ i), 𝒜'.piece (Equiv.swap 0 1 i)) =
          ⨆ i, 𝒜'.piece i :=
        le_antisymm (iSup₂_le fun i _ => le_iSup 𝒜'.piece _)
          (iSup_le fun i => le_iSup₂_of_le (Equiv.swap 0 1 i) (Fin.zero_le _)
            (le_of_eq (by simp)))
      rw [e1, e2, 𝒜.generates, 𝒜'.generates]
    · rw [show (1 : Fin 2) = Fin.last 1 from rfl, iSup_last_le 𝒜.piece,
        iSup_last_le (fun i => 𝒜'.piece (Equiv.swap 0 (Fin.last 1) i)), Equiv.swap_apply_right]
      exact h

/-- Two distinct pieces meet only in zero objects. -/
theorem isZero_of_mem_of_mem {n : ℕ} (𝒜 : SemiOrthogonalDecomposition C n) {i j : Fin n}
    (hij : i ≠ j) {X : C} (hi : 𝒜.piece i X) (hj : 𝒜.piece j X) : Limits.IsZero X := by
  rw [Limits.IsZero.iff_id_eq_zero]
  rcases lt_or_gt_of_ne hij with h | h
  · exact 𝒜.hom_eq_zero h hj hi (𝟙 X)
  · exact 𝒜.hom_eq_zero h hi hj (𝟙 X)

/-- Convention: morphisms go to zero from the later piece to the earlier one. -/
theorem hom_one_zero (𝒜 : SemiOrthogonalDecomposition C 2) {X Y : C} (hX : 𝒜.piece 1 X)
    (hY : 𝒜.piece 0 Y) (f : X ⟶ Y) : f = 0 :=
  𝒜.hom_eq_zero (by decide) hX hY f

/-- Degenerate case `n = 0`, as the Lean decides it: no pretriangulated category has a
decomposition into zero pieces, not even the zero category, since Mathlib's `triangEnvelope ⊥`
is `⊥` (mathematically `⟨∅⟩ = {0}`). Without the field `generates` this would be false. -/
theorem isEmpty_zero : IsEmpty (SemiOrthogonalDecomposition C 0) := by
  refine ⟨fun 𝒜 => ?_⟩
  have h := 𝒜.generates
  rw [show (⨆ i, 𝒜.piece i) = ⊥ from iSup_of_empty _, triangEnvelope_bot] at h
  obtain ⟨Z, -⟩ := Limits.HasZeroObject.zero (C := C)
  have := congrArg (fun P : ObjectProperty C => P Z) h
  simp at this

end CategoryTheory.Pretriangulated.SemiOrthogonalDecomposition

namespace CommutativeSanity

section Degree0

variable (R : Type) [CommRing R]

/-- All of `R` in degree `0`, zero in the other degrees. -/
def deg0 (k : ℤ) : Submodule ℤ R := if k = 0 then ⊤ else ⊥

/-- The cochain complex with `R` in degree `0` and zero elsewhere. -/
def R0 : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X k := ModuleCat.of ℤ (deg0 R k)
  d _ _ := 0

variable {R}

theorem val_eq_zero {k : ℤ} (hk : k ≠ 0) (v : (R0 R).X k) : (v : deg0 R k).1 = 0 := by
  have h := (v : deg0 R k).2
  simp only [deg0, if_neg hk] at h
  exact (Submodule.mem_bot ℤ).1 h

/-- The degree-`0` value of an element of the total group. -/
def πR : Total (R0 R) →+ R :=
  AddMonoidHom.mk' (fun t => ((t 0 : (R0 R).X 0) : deg0 R 0).1) (fun _ _ => rfl)

/-- `r ∈ R` placed in degree `0`. -/
def ι0 : R →+ Total (R0 R) :=
  (DirectSum.of (fun k => (R0 R).X k) 0).comp
    (AddMonoidHom.mk' (fun r => (⟨r, by simp [deg0]⟩ : deg0 R 0)) (fun _ _ => rfl))

theorem πR_of (d : ℤ) (v : (R0 R).X d) :
    πR (DirectSum.of (fun k => (R0 R).X k) d v) = (v : deg0 R d).1 := by
  show (((DirectSum.of (fun k => (R0 R).X k) d v) 0 : (R0 R).X 0) : deg0 R 0).1 = _
  by_cases hd : d = 0
  · subst hd
    rw [DirectSum.of_eq_same]
  · rw [val_eq_zero hd v, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hd)]
    rfl

theorem πR_ι0 (r : R) : πR (ι0 r) = r := by
  show (((DirectSum.of (fun k => (R0 R).X k) 0 _) 0 : (R0 R).X 0) : deg0 R 0).1 = _
  rw [DirectSum.of_eq_same]
  rfl

theorem tot_ext {s t : Total (R0 R)} (h : πR s = πR t) : s = t := by
  refine DirectSum.ext fun k => ?_
  by_cases hk : k = 0
  · subst hk
    exact Subtype.ext h
  · exact Subtype.ext ((val_eq_zero hk _).trans (val_eq_zero hk _).symm)

theorem exists_of (t : Total (R0 R)) (d : ℤ) (h : d ≠ 0 → πR t = 0) :
    ∃ z, t = DirectSum.of (fun k => (R0 R).X k) d z := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨t 0, tot_ext (by rw [πR_of]; rfl)⟩
  · exact ⟨0, tot_ext (by rw [h hd, map_zero, map_zero])⟩

theorem total_d (t : Total (R0 R)) : Total.d (R0 R) t = 0 := by
  induction t using DirectSum.induction_on with
  | zero => exact map_zero _
  | of k v =>
    rw [Total.d, DirectSum.toAddMonoid_of]
    exact map_zero (DirectSum.of (fun k => (R0 R).X k) (k + 1))
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

theorem total_map_id (t : Total (R0 R)) : Total.map (𝟙 (R0 R)) t = t := by
  induction t using DirectSum.induction_on with
  | zero => exact map_zero _
  | of k v => simp [Total.map]
  | add x y hx hy => rw [map_add, hx, hy]

end Degree0

section Com

/-- The unit `1 ∈ Com(1)⁰`. -/
def oneZ : (R0 ℤ).X 0 := ⟨1, by simp [deg0]⟩

/-- `Com(1)`'s unit has degree-`0` value `1`. -/
theorem πR_oneZ : πR (DirectSum.of (fun k => (R0 ℤ).X k) 0 oneZ) = 1 := πR_of 0 oneZ

/-- The commutative operad `Com`: `Com(n) = ℤ` in degree `0`, trivial `Σₙ`-actions, and
`x ∘ᵢ y = x y`. -/
@[reducible] def comOperad : DGOperad.{0} where
  ops _ := R0 ℤ
  relabel _ := 𝟙 _
  relabel_refl _ := rfl
  relabel_trans _ _ := (Category.id_comp _).symm
  comp _ := AddMonoidHom.mk' (fun x => ι0.comp ((AddMonoidHom.mulLeft (πR x)).comp πR))
    (fun x y => AddMonoidHom.ext fun z => by simp [add_mul])
  comp_of := by
    intro m k i a b x y
    refine exists_of _ _ fun h => ?_
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_mulLeft, πR_ι0, πR_of]
    by_cases ha : a = 0
    · subst ha
      rw [val_eq_zero (by simpa using h) y, mul_zero]
    · rw [val_eq_zero ha x, zero_mul]
  d_comp := by intros; simp [total_d]
  unit := oneZ
  d_unit := rfl
  unit_comp := by intros; refine tot_ext ?_; simp [total_map_id, πR_ι0, πR_oneZ]
  comp_unit := by intros; refine tot_ext ?_; simp [total_map_id, πR_ι0, πR_oneZ]
  comp_assoc := by intros; refine tot_ext ?_; simp [total_map_id, πR_ι0, mul_assoc]
  comp_comm := by
    intro m k l i i' _ x b c y z
    refine tot_ext ?_
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_mulLeft, πR_ι0, πR_of, total_map_id, map_zsmul, smul_eq_mul]
    by_cases hb : b = 0
    · subst hb
      simp [mul_right_comm]
    · simp [val_eq_zero hb y]
  relabel_comp := by intros; simp [total_map_id]

/-- The identity augmentation `Com → Com`: the degree-`0` value, a quasi-isomorphism. -/
def comAugmentation : comOperad.Augmentation where
  aug _ := πR
  aug_of_ne a ha x := (πR_of a x).trans (val_eq_zero ha x)
  aug_d x := (congrArg πR (total_d x)).trans (map_zero _)
  aug_relabel σ x := congrArg πR (total_map_id x)
  aug_unit := πR_oneZ
  aug_comp i x y := πR_ι0 _
  aug_surj _ := ⟨oneZ, rfl, πR_oneZ⟩
  exact {n} a x hx hε := by
    refine ⟨0, ?_⟩
    rw [map_zero]
    refine (Subtype.ext ?_ : (0 : deg0 ℤ a) = x)
    by_cases ha : a = 0
    · subst ha
      exact ((πR_of 0 x).symm.trans hε).symm
    · exact (val_eq_zero ha x).symm

end Com

/-- `Total.map` of an identity chain map is the identity. -/
theorem total_map_one (C : CochainComplex (ModuleCat.{0} ℤ) ℤ) (t : Total C) :
    Total.map (𝟙 C) t = t := by
  induction t using DirectSum.induction_on with
  | zero => exact map_zero _
  | of k v => simp [Total.map]
  | add x y hx hy => rw [map_add, hx, hy]

noncomputable section Koszul

/-- The Koszul complex `K = ℤ[y] ⊕ x ℤ[y]` (`|x| = -1`, `|y| = 0`): `p + x q` is `(p, q)`. -/
abbrev KoszulElt : Type := ℤ[X] × ℤ[X]

/-- `Kᵏ`: the even part `ℤ[y]` in degree `0`, the odd part `x ℤ[y]` in degree `-1`. -/
def kdeg (k : ℤ) : Submodule ℤ KoszulElt :=
  if k = 0 then LinearMap.ker (LinearMap.snd ℤ ℤ[X] ℤ[X])
  else if k = -1 then LinearMap.ker (LinearMap.fst ℤ ℤ[X] ℤ[X]) else ⊥

theorem mem_kdeg_zero {v : KoszulElt} : v ∈ kdeg 0 ↔ v.2 = 0 := by
  simp [kdeg]

theorem mem_kdeg_neg_one {v : KoszulElt} : v ∈ kdeg (-1) ↔ v.1 = 0 := by
  simp [kdeg]

theorem mem_kdeg_other {k : ℤ} (h0 : k ≠ 0) (h1 : k ≠ -1) {v : KoszulElt} : v ∈ kdeg k ↔ v = 0 := by
  simp [kdeg, h0, h1]

theorem kdeg_cases {k : ℤ} (v : kdeg k) :
    (k = 0 ∧ (v : KoszulElt).2 = 0) ∨ (k = -1 ∧ (v : KoszulElt).1 = 0) ∨
      (k ≠ 0 ∧ k ≠ -1 ∧ (v : KoszulElt) = 0) := by
  by_cases h0 : k = 0
  · subst h0; exact .inl ⟨rfl, mem_kdeg_zero.1 v.2⟩
  by_cases h1 : k = -1
  · subst h1; exact .inr (.inl ⟨rfl, mem_kdeg_neg_one.1 v.2⟩)
  exact .inr (.inr ⟨h0, h1, (mem_kdeg_other h0 h1).1 v.2⟩)

/-- The differential `x q ↦ y q` of `K`, from degree `-1` to degree `0`. -/
def kd (i j : ℤ) : kdeg i →ₗ[ℤ] kdeg j :=
  if h : i = -1 ∧ j = 0 then
    { toFun v := ⟨(X * (v : KoszulElt).2, 0), by rw [h.2, mem_kdeg_zero]⟩
      map_add' a b := Subtype.ext (Prod.ext (by simp [mul_add]) (by simp))
      map_smul' n a := Subtype.ext (Prod.ext (by simp [mul_left_comm]) (by simp)) }
  else 0

/-- The Koszul complex `K`: `x ℤ[y] → ℤ[y]`, `x q ↦ y q`, in degrees `-1, 0`; `H(K) = ℤ`. -/
def koszulComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X k := ModuleCat.of ℤ (kdeg k)
  d i j := ModuleCat.ofHom (kd i j)
  shape i j h := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_ofHom, kd, dif_neg (fun e => h (by simp [ComplexShape.up_Rel]; omega))]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    by_cases h : i = -1 ∧ j = 0
    · rw [show kd j k = 0 from dif_neg (fun e => by omega), LinearMap.zero_comp]; rfl
    · rw [show kd i j = 0 from dif_neg h, LinearMap.comp_zero]; rfl

/-- The value `p + x q ∈ K` of an element of the total group. -/
def πK : Total koszulComplex →+ KoszulElt :=
  DirectSum.toAddMonoid fun k => (kdeg k).subtype.toAddMonoidHom

/-- `(p, q) ↦ p + x q`, placed in degrees `0` and `-1`. -/
def ιK : KoszulElt →+ Total koszulComplex :=
  (DirectSum.of (fun k => koszulComplex.X k) 0).comp
      (AddMonoidHom.mk' (fun a => (⟨(a.1, 0), mem_kdeg_zero.2 rfl⟩ : koszulComplex.X 0))
        (fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm))) +
    (DirectSum.of (fun k => koszulComplex.X k) (-1)).comp
      (AddMonoidHom.mk' (fun a => (⟨(0, a.2), mem_kdeg_neg_one.2 rfl⟩ : koszulComplex.X (-1)))
        (fun _ _ => Subtype.ext (Prod.ext (add_zero 0).symm rfl)))

theorem πK_of (k : ℤ) (v : koszulComplex.X k) :
    πK (DirectSum.of (fun k => koszulComplex.X k) k v) = (v : kdeg k).1 := by
  exact DirectSum.toAddMonoid_of _ _ _

theorem πK_ιK (a : KoszulElt) : πK (ιK a) = a := by
  simp only [ιK, AddMonoidHom.add_apply, AddMonoidHom.coe_comp, Function.comp_apply, map_add,
    πK_of]
  exact Prod.ext (add_zero _) (zero_add _)

theorem ιK_eq_of (k : ℤ) (v : koszulComplex.X k) :
    ιK (v : kdeg k).1 = DirectSum.of (fun k => koszulComplex.X k) k v := by
  rcases kdeg_cases v with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h0, h1, h⟩
  · have e1 : (⟨((v : kdeg 0).1.1, 0), mem_kdeg_zero.2 rfl⟩ : koszulComplex.X 0) = v :=
      Subtype.ext (Prod.ext rfl h.symm)
    have e2 : (⟨(0, (v : kdeg 0).1.2), mem_kdeg_neg_one.2 rfl⟩ : koszulComplex.X (-1)) = 0 :=
      Subtype.ext (Prod.ext rfl h)
    simp only [ιK, AddMonoidHom.add_apply, AddMonoidHom.coe_comp, Function.comp_apply]
    exact (congrArg₂ (· + ·) (congrArg (DirectSum.of (fun k => koszulComplex.X k) 0) e1)
      ((congrArg (DirectSum.of (fun k => koszulComplex.X k) (-1)) e2).trans
        (map_zero _))).trans (add_zero _)
  · have e1 : (⟨((v : kdeg (-1)).1.1, 0), mem_kdeg_zero.2 rfl⟩ : koszulComplex.X 0) = 0 :=
      Subtype.ext (Prod.ext h rfl)
    have e2 : (⟨(0, (v : kdeg (-1)).1.2), mem_kdeg_neg_one.2 rfl⟩ : koszulComplex.X (-1)) = v :=
      Subtype.ext (Prod.ext h.symm rfl)
    simp only [ιK, AddMonoidHom.add_apply, AddMonoidHom.coe_comp, Function.comp_apply]
    exact (congrArg₂ (· + ·) ((congrArg (DirectSum.of (fun k => koszulComplex.X k) 0) e1).trans
        (map_zero _))
      (congrArg (DirectSum.of (fun k => koszulComplex.X k) (-1)) e2)).trans (zero_add _)
  · have hv : v = 0 := Subtype.ext h
    subst hv
    rw [map_zero]
    exact map_zero ιK

theorem ιK_πK (t : Total koszulComplex) : ιK (πK t) = t := by
  induction t using DirectSum.induction_on with
  | zero => simp
  | of k v => rw [πK_of, ιK_eq_of]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

theorem πK_injective : Function.Injective πK :=
  fun s t h => (ιK_πK s).symm.trans ((congrArg ιK h).trans (ιK_πK t))

theorem πK_d (t : Total koszulComplex) : πK (Total.d koszulComplex t) = (X * (πK t).2, 0) := by
  induction t using DirectSum.induction_on with
  | zero => simp only [map_zero]; exact Prod.ext (by simp) (by simp)
  | of k v =>
    simp only [Total.d, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply,
      LinearMap.toAddMonoidHom_coe, πK_of]
    change (kd k (k + 1) v : kdeg (k + 1)).1 = (X * (v : kdeg k).1.2, 0)
    by_cases hk : k = -1
    · subst hk; rw [kd, dif_pos ⟨rfl, by norm_num⟩]; rfl
    · rw [kd, dif_neg (fun h => hk h.1)]
      rcases kdeg_cases v with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
      · exact (congrArg Subtype.val (LinearMap.zero_apply v)).trans
          (Prod.ext (by simp [h]) (by simp))
      · exact absurd h hk
      · exact (congrArg Subtype.val (LinearMap.zero_apply v)).trans
          (Prod.ext (by simp [h]) (by simp))
  | add s t hs ht =>
    rw [map_add, map_add, hs, ht, map_add]
    exact Prod.ext (by simp [mul_add]) (by simp)

/-- The product `(p + x q)(p' + x q') = p p' + x (p q' + q p')` of `K` (`x² = 0`). -/
def kmul : KoszulElt →+ KoszulElt →+ KoszulElt :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (a.1 * b.1, a.1 * b.2 + a.2 * b.1))
      (fun b b' => Prod.ext (mul_add _ _ _) (by simp only [Prod.snd_add, Prod.fst_add]; ring)))
    (fun a a' => AddMonoidHom.ext fun b => Prod.ext (add_mul _ _ _)
      (by simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.snd_add,
        Prod.fst_add, Prod.mk_add_mk]; ring))

theorem kmul_apply (a b : KoszulElt) : kmul a b = (a.1 * b.1, a.1 * b.2 + a.2 * b.1) := rfl

theorem kmul_mem {a b : ℤ} (x : koszulComplex.X a) (y : koszulComplex.X b) :
    kmul (x : kdeg a).1 (y : kdeg b).1 ∈ kdeg (a + b) := by
  rcases kdeg_cases x with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨_, _, hx⟩
  · rcases kdeg_cases y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨_, _, hy⟩
    · rw [add_zero, mem_kdeg_zero, kmul_apply]; simp [hx, hy]
    · rw [zero_add, mem_kdeg_neg_one, kmul_apply]; simp [hy]
    · rw [hy, map_zero]; exact zero_mem _
  · rcases kdeg_cases y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨_, _, hy⟩
    · rw [add_zero, mem_kdeg_neg_one, kmul_apply]; simp [hx]
    · rw [show kmul _ _ = 0 from Prod.ext (by simp [kmul_apply, hx, hy])
        (by simp [kmul_apply, hx, hy])]
      exact zero_mem _
    · rw [hy, map_zero]; exact zero_mem _
  · rw [hx, map_zero, AddMonoidHom.zero_apply]; exact zero_mem _

/-- The insertion `s ∘ᵢ t = s t` of `K ⊗ Com`. -/
def kcomp : Total koszulComplex →+ Total koszulComplex →+ Total koszulComplex :=
  AddMonoidHom.mk' (fun s => ιK.comp ((kmul (πK s)).comp πK))
    (fun s s' => AddMonoidHom.ext fun t => by simp)

theorem kcomp_apply (s t : Total koszulComplex) : kcomp s t = ιK (kmul (πK s) (πK t)) := rfl

/-- The unit `1 ∈ K⁰`. -/
def kunit : koszulComplex.X 0 := ⟨(1, 0), mem_kdeg_zero.2 rfl⟩

theorem πK_kunit : πK (DirectSum.of (fun k => koszulComplex.X k) 0 kunit) = (1, 0) := πK_of 0 kunit

/-- The dg operad `K ⊗ Com`: `O(n) = K` for every `n`, trivial relabellings, `s ∘ᵢ t = s t`.
Its odd element `x` has `x ∘ dx = x y ≠ 0`, so its Leibniz rule needs the Koszul sign. -/
@[reducible] def koszulOperad : DGOperad.{0} where
  ops _ := koszulComplex
  relabel _ := 𝟙 _
  relabel_refl _ := rfl
  relabel_trans _ _ := (Category.id_comp _).symm
  comp _ := kcomp
  comp_of i a b x y := ⟨⟨_, kmul_mem x y⟩, by
    rw [kcomp_apply, πK_of, πK_of]
    exact ιK_eq_of (a + b) ⟨_, kmul_mem x y⟩⟩
  d_comp i a x y := by
    refine πK_injective ?_
    simp only [kcomp_apply, map_add, map_zsmul, πK_d, πK_ιK, πK_of, kmul_apply]
    rcases kdeg_cases x with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨_, _, hx⟩
    · simp only [hx, Int.negOnePow_zero, Units.val_one, one_smul]
      exact Prod.ext (by simp; ring) (by simp)
    · simp only [hx, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
        neg_smul, one_smul]
      exact Prod.ext (by simp; ring) (by simp; ring)
    · simp [hx]
  unit := kunit
  d_unit := by
    show kd 0 1 kunit = 0
    rw [kd, dif_neg (by norm_num)]; rfl
  unit_comp x := by
    rw [total_map_one, kcomp_apply, πK_kunit]
    convert ιK_πK x using 2
    exact Prod.ext (by simp [kmul_apply]) (by simp [kmul_apply])
  comp_unit i x := by
    rw [total_map_one, kcomp_apply, πK_kunit]
    convert ιK_πK x using 2
    exact Prod.ext (by simp [kmul_apply]) (by simp [kmul_apply])
  comp_assoc i j x y z := by
    rw [total_map_one, kcomp_apply, kcomp_apply, kcomp_apply, kcomp_apply, πK_ιK, πK_ιK]
    exact congrArg ιK (Prod.ext (by simp [kmul_apply]; ring) (by simp [kmul_apply]; ring))
  comp_comm i i' _ x b c y z := by
    rw [total_map_one]
    refine πK_injective ?_
    simp only [kcomp_apply, map_zsmul, πK_ιK, πK_of, kmul_apply]
    rcases kdeg_cases y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨_, _, hy⟩
    · simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact Prod.ext (by ring) (by ring)
    · rcases kdeg_cases z with ⟨rfl, hz⟩ | ⟨rfl, hz⟩ | ⟨_, _, hz⟩
      · simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
        exact Prod.ext (by ring) (by ring)
      · simp [hy, hz]
      · simp [hz]
    · simp [hy]
  relabel_comp i σ τ e he x y := by simp only [total_map_one]

/-- The augmentation `K ⊗ Com → Com`, `p + x q ↦ p(0)`: it kills `x` and `y = dx`, and is a
quasi-isomorphism since `H(K) = ℤ`. -/
def koszulAugmentation : koszulOperad.Augmentation where
  aug _ :=
    (Polynomial.evalRingHom (0 : ℤ)).toAddMonoidHom.comp ((AddMonoidHom.fst ℤ[X] ℤ[X]).comp πK)
  aug_of_ne a ha x := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, πK_of, AddMonoidHom.coe_fst,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, coe_evalRingHom]
    rcases kdeg_cases x with ⟨h, _⟩ | ⟨_, hx⟩ | ⟨_, _, hx⟩
    · exact absurd h ha
    · simp [hx]
    · simp [hx]
  aug_d x := by simp [πK_d]
  aug_relabel σ x := by rw [total_map_one]
  aug_unit := by simp [πK_kunit]
  aug_comp i x y := by simp [kcomp_apply, πK_ιK, kmul_apply]
  aug_surj _ := ⟨kunit, koszulOperad.d_unit, by simp [πK_kunit]⟩
  exact {n} a x hx hε := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, πK_of, AddMonoidHom.coe_fst,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, coe_evalRingHom] at hε
    rcases kdeg_cases x with ⟨rfl, hx0⟩ | ⟨rfl, hx1⟩ | ⟨h0, h1, hxz⟩
    · obtain ⟨q, hq⟩ := (Polynomial.X_dvd_iff (f := (x : kdeg 0).1.1)).2
        (by rwa [coeff_zero_eq_eval_zero])
      refine ⟨⟨(0, q), by rw [show (0 : ℤ) - 1 = -1 by norm_num, mem_kdeg_neg_one]⟩, ?_⟩
      show kd (0 - 1) 0 _ = x
      rw [kd, dif_pos ⟨by norm_num, rfl⟩]
      exact Subtype.ext (Prod.ext hq.symm hx0.symm)
    · have h2 : (x : kdeg (-1)).1.2 = 0 := by
        have e := congrArg (fun v : koszulComplex.X (-1 + 1) => (v : kdeg (-1 + 1)).1.1) hx
        change (kd (-1) (-1 + 1) x : kdeg (-1 + 1)).1.1 = (0 : KoszulElt).1 at e
        rw [kd, dif_pos ⟨rfl, by norm_num⟩] at e
        simpa using e
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact (Subtype.ext (Prod.ext hx1.symm h2.symm) : (0 : koszulComplex.X (-1)) = x)
    · refine ⟨0, ?_⟩
      rw [map_zero]
      exact (Subtype.ext hxz.symm : (0 : koszulComplex.X a) = x)

/-- The odd generator `x ∈ K⁻¹`. -/
def kx : koszulComplex.X (-1) := ⟨(0, 1), mem_kdeg_neg_one.2 rfl⟩

/-- The zero algebra over `K ⊗ Com` (degenerate). -/
def koszulZeroAlgebra : koszulOperad.Algebra where
  C := zeroComplex
  act := 0
  act_of := by intros; exact ⟨0, Subsingleton.elim _ _⟩
  d_act := by intros; exact Subsingleton.elim _ _
  act_unit := by intros; exact Subsingleton.elim _ _
  act_relabel := by intros; exact Subsingleton.elim _ _
  act_comp := by intros; exact Subsingleton.elim _ _

/-- The Leibniz rule of `K ⊗ Com` on the odd `x` is the signed one, `d(x ∘ x) = dx ∘ x - x ∘ dx`,
and the unsigned one fails there: `dx ∘ x + x ∘ dx = 2 x y ≠ 0 = d(x ∘ x)`. -/
theorem koszulOperad_d_comp_odd :
    let ξ : Total koszulComplex := DirectSum.of (fun k => koszulComplex.X k) (-1) kx
    Total.d koszulComplex (koszulOperad.comp (m := 1) (k := 1) 0 ξ ξ) =
        koszulOperad.comp (m := 1) (k := 1) 0 (Total.d koszulComplex ξ) ξ -
          koszulOperad.comp (m := 1) (k := 1) 0 ξ (Total.d koszulComplex ξ) ∧
      Total.d koszulComplex (koszulOperad.comp (m := 1) (k := 1) 0 ξ ξ) ≠
        koszulOperad.comp (m := 1) (k := 1) 0 (Total.d koszulComplex ξ) ξ +
          koszulOperad.comp (m := 1) (k := 1) 0 ξ (Total.d koszulComplex ξ) := by
  intro ξ
  have hξ : πK ξ = (0, 1) := πK_of _ kx
  refine ⟨πK_injective ?_, fun h => ?_⟩
  · simp only [kcomp_apply, map_sub, πK_d, πK_ιK, hξ, kmul_apply]
    exact Prod.ext (by simp) (by simp)
  · have h2 := congrArg (fun t => (πK t).2) h
    simp only [kcomp_apply, map_add, πK_d, πK_ιK, hξ, kmul_apply] at h2
    simp only [mul_one, mul_zero, add_zero, zero_mul, one_mul, zero_add, Prod.snd_add] at h2
    have h3 : (X + X : ℤ[X]).coeff 1 = 2 := by simp [coeff_X]
    rw [← h2, coeff_zero] at h3
    exact absurd h3 (by norm_num)

/-- In `K ⊗ Com`, `dx ∘ x = x ∘ dx` for the odd generator `x`: the field `d_comp` at `x`, with
the sign `(-1)^{|x|} = -1`, together with `x ∘ x = 0` (the unsigned rule would give
`dx ∘ x = -(x ∘ dx)`). -/
theorem koszulOperad_comp_d_comm :
    let ξ : Total koszulComplex := DirectSum.of (fun k => koszulComplex.X k) (-1) kx
    koszulOperad.comp (m := 1) (k := 1) 0 (Total.d koszulComplex ξ) ξ =
      koszulOperad.comp (m := 1) (k := 1) 0 ξ (Total.d koszulComplex ξ) := by
  intro ξ
  have hξ : πK ξ = (0, 1) := πK_of _ kx
  have h := koszulOperad.d_comp (m := 1) (k := 1) 0 (-1) kx ξ
  have h0 : koszulOperad.comp (m := 1) (k := 1) 0 ξ ξ = 0 := by
    refine πK_injective ?_
    simp only [kcomp_apply, πK_ιK, hξ, kmul_apply, map_zero]
    exact Prod.ext (by simp) (by simp)
  rw [h0, map_zero, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_one_smul] at h
  exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h.symm)).trans rfl

/-- In an algebra over `K ⊗ Com`, `y = dx` acts null-homotopically: `θ(dx) = d θ(x) + θ(x) d` on
homogeneous elements (the Leibniz rule of `θ` with the sign `(-1)^{|x|} = -1`). -/
theorem koszulOperad_act_d_kx (A : koszulOperad.Algebra) (k : ℤ) (c : A.C.X k) :
    A.act (n := 1) (Total.d koszulComplex (DirectSum.of (fun k => koszulComplex.X k) (-1) kx))
        (fun _ => DirectSum.of (fun k => A.C.X k) k c) =
      Total.d A.C (A.act (n := 1) (DirectSum.of (fun k => koszulComplex.X k) (-1) kx)
        (fun _ => DirectSum.of (fun k => A.C.X k) k c)) +
      A.act (n := 1) (DirectSum.of (fun k => koszulComplex.X k) (-1) kx)
        (fun _ => Total.d A.C (DirectSum.of (fun k => A.C.X k) k c)) := by
  have h := A.d_act (n := 1) (-1) kx (fun _ => k) (fun _ => c)
  have hu : Function.update (fun _ : Fin 1 => DirectSum.of (fun k => A.C.X k) k c) 0
      (Total.d A.C (DirectSum.of (fun k => A.C.X k) k c)) =
      fun _ => Total.d A.C (DirectSum.of (fun k => A.C.X k) k c) :=
    funext fun p => by rw [Subsingleton.elim p 0, Function.update_self]
  simp only [Fin.sum_univ_one, Fin.isValue, hu, Int.negOnePow_neg, Int.negOnePow_one,
    Units.val_neg, Units.val_one, neg_smul, one_smul] at h
  have hs : (∑ q ∈ Finset.univ.filter (fun q : Fin 1 => q < 0), k) = 0 :=
    Finset.sum_eq_zero fun q hq => absurd (Finset.mem_filter.1 hq).2 (Fin.not_lt_zero q)
  rw [hs, Int.negOnePow_zero, Units.val_one, one_smul] at h
  rw [h]
  abel

/-- The augmentation of `K ⊗ Com` is not the identity and sees a nonzero differential: the
boundary `y = dx` of the odd generator is nonzero, and the augmentation kills it. -/
theorem koszulAugmentation_aug_d_kx :
    Total.d koszulComplex (DirectSum.of (fun k => koszulComplex.X k) (-1) kx) ≠ 0 ∧
      koszulAugmentation.aug 1
        (Total.d koszulComplex (DirectSum.of (fun k => koszulComplex.X k) (-1) kx)) = 0 := by
  refine ⟨fun h => X_ne_zero (R := ℤ) ?_, koszulAugmentation.aug_d _⟩
  have h1 := congrArg (fun t => (πK t).1) h
  simp only [πK_d, πK_of, map_zero] at h1
  simp [kx] at h1

end Koszul

section Algebra

/-- Reindexing a product along `Fin.insertPos`. -/
theorem prod_insertPos {M : Type*} [CommMonoid M] {m l : ℕ} (i : Fin m)
    (f : Fin (m + l - 1) → M) (A : M) :
    A * ∏ p, f p = ∏ j : Fin m, (if h : j = i then A * ∏ r : Fin l, f (Fin.insertPos l i (.inr r))
      else f (Fin.insertPos l i (.inl ⟨j, h⟩))) := by
  rw [← Fintype.prod_bijective _ (Fin.insertPos_bijective l i) (fun s => f (Fin.insertPos l i s)) f
    (fun _ => rfl), Fintype.prod_sum_type]
  conv_rhs => rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i), dif_pos rfl,
    Finset.prod_subtype (Finset.univ \ {i}) (p := (· ≠ i)) (by simp)]
  have h : ∀ a : {j // j ≠ i}, (if h : (a : Fin m) = i then A * ∏ r, f (Fin.insertPos l i (.inr r))
      else f (Fin.insertPos l i (.inl ⟨a, h⟩))) = f (Fin.insertPos l i (.inl a)) :=
    fun a => dif_neg a.2
  simp only [h]
  rw [mul_comm (∏ a : {j // j ≠ i}, _), mul_assoc]

variable (R : Type) [CommRing R]

/-- `(c₀, …, cₙ₋₁) ↦ c₀ ⋯ cₙ₋₁` on the degree-`0` complex. -/
def mulMap (n : ℕ) : MultilinearMap ℤ (fun _ : Fin n => Total (R0 R)) (Total (R0 R)) :=
  (ι0 (R := R)).toIntLinearMap.compMultilinearMap
    ((MultilinearMap.mkPiAlgebra ℤ (Fin n) R).compLinearMap fun _ => (πR (R := R)).toIntLinearMap)

/-- The `Com`-action on the degree-`0` complex of `R`: `θ(x)(c₀, …) = x c₀ ⋯ cₙ₋₁`. -/
def comAct (n : ℕ) :
    (comOperad.ops n).Total →+ MultilinearMap ℤ (fun _ : Fin n => Total (R0 R)) (Total (R0 R)) :=
  AddMonoidHom.mk' (fun x => (πR (R := ℤ) x) • mulMap R n) (fun x y => by rw [map_add, add_smul])

variable {R} in
theorem πR_comAct {n : ℕ} (x : (comOperad.ops n).Total) (c : Fin n → Total (R0 R)) :
    πR (comAct R n x c) = πR x • ∏ p, πR (c p) := by
  simp [comAct, mulMap, πR_ι0, MultilinearMap.mkPiAlgebra_apply]

/-- A commutative ring `R`, concentrated in degree `0`, as an algebra over `Com`:
`θ(x)(c₀, …, cₙ₋₁) = x c₀ ⋯ cₙ₋₁`. -/
def comAlgebra : comOperad.Algebra where
  C := R0 R
  act {n} := comAct R n
  act_of := by
    intro n a x k c
    refine exists_of _ _ fun h => ?_
    rw [πR_comAct]
    simp only [πR_of]
    by_cases ha : a = 0
    · subst ha
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := k)
        (by simpa using h)
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (val_eq_zero hp (c p)), smul_zero]
    · rw [val_eq_zero ha x, zero_smul]
  d_act := by
    intro n a x k c
    simp [total_d]
  act_unit := by
    intro c
    refine tot_ext ?_
    rw [πR_comAct, πR_oneZ, Fin.prod_univ_one, one_smul]
  act_relabel := by
    intro n σ x k c
    refine tot_ext ?_
    rw [show Total.map (comOperad.relabel σ) x = x from total_map_id x, map_zsmul, πR_comAct,
      πR_comAct]
    simp only [πR_of]
    by_cases hk : ∀ p, k p = 0
    · have : σ.koszulSign k = 1 := by simp [Equiv.Perm.koszulSign, hk]
      rw [this, Units.val_one, one_smul,
        Equiv.prod_comp σ (fun p => (show deg0 R (k p) from c p).1)]
    · push Not at hk
      obtain ⟨p, hp⟩ := hk
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (val_eq_zero hp (c p)),
        Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ p)) (val_eq_zero (by simpa using hp) _)]
      simp
  act_comp := by
    intro m l i x b y k c
    refine tot_ext ?_
    rw [map_zsmul, πR_comAct, πR_comAct]
    simp only [πR_of, apply_dite πR, πR_comAct, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, AddMonoidHom.coe_mulLeft, πR_ι0]
    by_cases hb : b = 0
    · subst hb
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, zsmul_eq_mul]
      rw [← prod_insertPos i (fun p => (show deg0 R (k p) from c p).1)]
      push_cast
      ring
    · rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [dif_pos rfl, val_eq_zero hb y, zero_smul]),
        val_eq_zero hb y]
      simp

/-- The cochains `C*(S⁰; ℤ) = ℤ × ℤ` of the two-point space (concentrated in degree `0`) as a
strictly commutative cochain algebra, i.e. an algebra over `Com`. -/
def comAlgebraS0 : comOperad.Algebra := comAlgebra (Fin 2 → ℤ)

variable {R} {S : Type} [CommRing S]

/-- The chain map `R0 R ⟶ R0 S` of a ring map `φ : R → S`, applied in degree `0`. -/
def r0Map (φ : R →+* S) : R0 R ⟶ R0 S where
  f k := ModuleCat.ofHom (φ.toAddMonoidHom.toIntLinearMap.restrict fun v hv => by
    by_cases hk : k = 0
    · simp [deg0, hk]
    · simp only [deg0, if_neg hk, Submodule.mem_bot] at hv ⊢
      simp [hv])
  comm' _ _ _ := by simp [R0]

theorem πR_r0Map (φ : R →+* S) (t : Total (R0 R)) :
    πR (Total.map (r0Map φ) t) = φ (πR t) := by
  show (((Total.map (r0Map φ) t : Total (R0 S)) 0 : (R0 S).X 0) : deg0 S 0).1 = _
  rw [Total.map, DirectSum.map_apply]
  rfl

theorem πR_r0Map_comAct (φ : R →+* S) {n : ℕ} (x : (comOperad.ops n).Total)
    (c : Fin n → Total (R0 R)) : πR (Total.map (r0Map φ) (comAct R n x c)) =
      πR (comAct S n x fun p => Total.map (r0Map φ) (c p)) := by
  rw [πR_r0Map, πR_comAct, πR_comAct, map_zsmul, map_prod]
  simp only [πR_r0Map]

/-- The morphism `comAlgebra R ⟶ comAlgebra S` of `Com`-algebras induced by a ring map. -/
def comAlgebraHom (φ : R →+* S) : DGOperad.Algebra.Hom (comAlgebra R) (comAlgebra S) where
  f := r0Map φ
  map_act x c := tot_ext (πR_r0Map_comAct φ x c)

/-- Restriction of cochains to the base point, `C*(S⁰; ℤ) ⟶ C*(pt; ℤ)`, `(a, b) ↦ a`: the
pull-back along `pt → S⁰`, a morphism of `Com`-algebras (strictly commutative cochain algebras).
-/
def comAlgebraS0Restrict : DGOperad.Algebra.Hom comAlgebraS0 (comAlgebra ℤ) :=
  comAlgebraHom (Pi.evalRingHom (fun _ : Fin 2 => ℤ) 0)

/-- The restriction to the base point is not zero: it sends the unit `1` to `1`. -/
theorem comAlgebraS0Restrict_one :
    πR (Total.map comAlgebraS0Restrict.f (ι0 (1 : Fin 2 → ℤ))) = 1 := by
  show πR (Total.map (r0Map _) _) = 1
  rw [πR_r0Map, πR_ι0]
  rfl

/-- The nullary operation `1 ∈ Com(0)` acts on `comAlgebra T` as the unit `1 ∈ T`. -/
theorem comAct_zero_oneZ (T : Type) [CommRing T] (c : Fin 0 → Total (R0 T)) :
    comAct T 0 (DirectSum.of (fun k => (R0 ℤ).X k) 0 oneZ) c = ι0 1 :=
  tot_ext (by rw [πR_comAct, πR_oneZ, Finset.univ_eq_empty, Finset.prod_empty, one_smul, πR_ι0])

/-- Every morphism `comAlgebra R ⟶ comAlgebra S` of `Com`-algebras is unital: `map_act` at the
nullary operation `1 ∈ Com(0)` sends `1 ∈ R` to `1 ∈ S`. -/
theorem comAlgebra_hom_one (f : comAlgebra R ⟶ comAlgebra S) :
    πR (Total.map (DGOperad.Algebra.Hom.f f) (ι0 (1 : R))) = (1 : S) := by
  let x := DirectSum.of (fun k => (comOperad.ops 0).X k) 0 oneZ
  have h := DGOperad.Algebra.Hom.map_act f (n := 0) x Fin.elim0
  have eR : (comAlgebra R).act x Fin.elim0 = ι0 1 := comAct_zero_oneZ R _
  have eS (c : Fin 0 → (comAlgebra S).C.Total) : (comAlgebra S).act x c = ι0 1 :=
    comAct_zero_oneZ S c
  rw [eR, eS] at h
  exact (congrArg πR h).trans (πR_ι0 _)

/-- The zero chain map is not a morphism of `Com`-algebras `comAlgebra R ⟶ comAlgebra S` for
`S ≠ 0`: `map_act` forces `1 ↦ 1`. -/
theorem comAlgebra_hom_f_ne_zero [Nontrivial S] (f : comAlgebra R ⟶ comAlgebra S) :
    DGOperad.Algebra.Hom.f f ≠ 0 := by
  intro h0
  have h := comAlgebra_hom_one f
  rw [h0] at h
  refine one_ne_zero (h.symm.trans ?_)
  show (((Total.map (0 : R0 R ⟶ R0 S) (ι0 1) : Total (R0 S)) 0 : (R0 S).X 0) : deg0 S 0).1 = 0
  rw [Total.map, DirectSum.map_apply]
  rfl

end Algebra

/-- In every algebra over `Com` the product of a degree-`1` element with itself is `2`-torsion:
`act_relabel` at the transposition carries the Koszul sign `-1` of two odd inputs. -/
theorem comOperad_algebra_two_smul_act_odd (A : comOperad.Algebra)
    (μ : (comOperad.ops 2).Total) (c : A.C.X 1) :
    2 • A.act μ (fun _ => DirectSum.of (fun k => A.C.X k) 1 c) = 0 := by
  have hs : (Equiv.swap (0 : Fin 2) 1).koszulSign (fun _ => 1) = -1 := by
    rw [show (fun _ : Fin 2 => (1 : ℤ)) = ![1, 1] from funext fun p => by fin_cases p <;> rfl]
    exact Equiv.Perm.koszulSign_swap_odd_odd
  have h := A.act_relabel (Equiv.swap (0 : Fin 2) 1) μ (fun _ => 1) (fun _ => c)
  rw [show Total.map (comOperad.relabel _) μ = μ from total_map_one _ μ, hs] at h
  change A.act μ (fun _ => DirectSum.of (fun k => A.C.X k) 1 c) =
    ((-1 : ℤˣ) : ℤ) • A.act μ (fun _ => DirectSum.of (fun k => A.C.X k) 1 c) at h
  rw [Units.val_neg, Units.val_one, neg_one_smul] at h
  rw [two_nsmul]
  nth_rewrite 1 [h]
  exact neg_add_cancel _

section FreeCommMon

variable (V : Type)

/-- The multiset monoid `Multiplicative (Multiset V)` as a commutative monoid object in `Type`. -/
noncomputable def multisetCommMon : CommMon Type :=
  CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of (Multiplicative (Multiset V)))

variable {V}

/-- `s ↦ ∏_{v ∈ s} f v`, the monoid map out of the multisets on `V`. -/
def multisetLift {B : Type} [CommMonoid B] (f : V → B) : Multiplicative (Multiset V) →* B where
  toFun s := ((Multiplicative.toAdd s).map f).prod
  map_one' := by simp
  map_mul' s t := by simp [Multiset.map_add, Multiset.prod_add]

/-- The free commutative monoid object `Sym(V) = Multiset V` on a type `V`, in the cartesian
symmetric monoidal category `Type`: `ι v = {v}`, `lift f s = ∏_{v ∈ s} f v`. -/
noncomputable def multisetFreeCommMon : FreeCommMon V where
  obj := multisetCommMon V
  ι := ↾fun v => Multiplicative.ofAdd ({v} : Multiset V)
  lift {B} f := CommMonTypeEquivalenceCommMon.inverse.map
      (CommMonCat.ofHom (multisetLift (B := B.X) f)) ≫
        commMonTypeEquivalenceCommMon.unitIso.inv.app B
  ι_lift {B} f := by
    ext v
    show multisetLift (B := B.X) f (Multiplicative.ofAdd {v}) = f v
    simp [multisetLift]
  lift_unique {B} f g hg := by
    let φ : Multiplicative (Multiset V) →* B.X := (CommMonTypeEquivalenceCommMon.functor.map g).hom
    have hι (v : V) : φ (Multiplicative.ofAdd ({v} : Multiset V)) = f v :=
      ConcreteCategory.congr_hom hg v
    have key (s : Multiset V) :
        φ (Multiplicative.ofAdd s) = multisetLift (B := B.X) f (Multiplicative.ofAdd s) := by
      induction s using Multiset.induction_on with
      | empty => exact (map_one φ).trans (map_one _).symm
      | cons a t ih =>
        rw [← Multiset.singleton_add, ofAdd_add, map_mul, map_mul, ih, hι]
        simp [multisetLift]
    ext s
    exact key (Multiplicative.toAdd s)

/-- `Sym(Fin 2) = Multiset (Fin 2) ≅ ℕ²`, the free commutative monoid on two generators. -/
noncomputable def multisetFreeCommMonFin2 : FreeCommMon (Fin 2 : Type) :=
  multisetFreeCommMon (V := Fin 2)

end FreeCommMon

section SOD

/-- The trivial one-piece decomposition `K(ℤ) = ⟨K(ℤ)⟩` of the homotopy category of complexes of
abelian groups (degenerate: `n = 1`, the single piece is everything). -/
def trivialSOD :
    Pretriangulated.SemiOrthogonalDecomposition
      (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) 1 where
  piece _ := ⊤
  isTriangulated _ := { ext₂' := fun T _ _ _ => ObjectProperty.le_isoClosure _ T.obj₂ trivial }
  isStableUnderRetracts _ := inferInstance
  hom_eq_zero {i j} hij := absurd hij (by omega)
  generates := top_unique ((le_iSup (fun _ : Fin 1 => (⊤ : ObjectProperty _)) 0).trans
    (ObjectProperty.le_triangEnvelope _))

open Limits ZeroObject

/-- `K(ℤ)`, the homotopy category of cochain complexes of abelian groups. -/
abbrev KZ := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

/-- The zero objects of `K(ℤ)`, a thick triangulated piece. -/
def zeroPiece : ObjectProperty KZ := fun X => IsZero X

instance : zeroPiece.IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, isZero_zero _⟩
  isStableUnderShiftBy a := ⟨fun _ hX => (CategoryTheory.shiftFunctor KZ a).map_isZero hX⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _
    (Pretriangulated.Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃)

instance : zeroPiece.IsStableUnderRetracts where
  of_retract r h := by
    show IsZero _
    have h' : IsZero _ := h
    rw [IsZero.iff_id_eq_zero, ← r.retract, h'.eq_of_tgt r.i 0, Limits.zero_comp]

/-- `ℤ` in degree `0` is a nonzero object of `K(ℤ)`: its `H⁰` is `ℤ`. -/
theorem single_int_not_isZero : ¬ IsZero ((HomotopyCategory.quotient (ModuleCat.{0} ℤ)
    (ComplexShape.up ℤ)).obj ((HomologicalComplex.single _ _ 0).obj (ModuleCat.of ℤ ℤ))) := by
  intro h
  have h1 :=
    (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_isZero h
  have h2 := h1.of_iso (((HomotopyCategory.homologyFunctorFactors _ _ 0).app _).trans
    (HomologicalComplex.singleObjHomologySelfIso _ _ _)).symm
  rw [ModuleCat.isZero_iff_subsingleton] at h2
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

open Pretriangulated in
/-- The two-piece decomposition `K(ℤ) = ⟨K(ℤ), 0⟩` (degenerate: the second piece is zero). -/
def topZeroSOD : SemiOrthogonalDecomposition KZ 2 where
  piece i := if i = 0 then ⊤ else zeroPiece
  isTriangulated i := by
    fin_cases i
    · change (⊤ : ObjectProperty KZ).IsTriangulated
      exact { ext₂' := fun T _ _ _ => ObjectProperty.le_isoClosure _ T.obj₂ trivial }
    · change zeroPiece.IsTriangulated
      infer_instance
  isStableUnderRetracts i := by fin_cases i <;> simp <;> infer_instance
  hom_eq_zero {i j} hij X Y hX hY f := by
    have hj : j = 1 := by omega
    subst hj
    exact (show IsZero X from hX).eq_of_src f 0
  generates := top_unique ((le_iSup (fun i : Fin 2 => if i = 0 then ⊤ else zeroPiece) 0).trans
    (ObjectProperty.le_triangEnvelope _))

open Pretriangulated in
/-- The two-piece decomposition `K(ℤ) = ⟨0, K(ℤ)⟩` (degenerate: the first piece is zero). -/
def zeroTopSOD : SemiOrthogonalDecomposition KZ 2 where
  piece i := if i = 0 then zeroPiece else ⊤
  isTriangulated i := by
    fin_cases i
    · change zeroPiece.IsTriangulated
      infer_instance
    · change (⊤ : ObjectProperty KZ).IsTriangulated
      exact { ext₂' := fun T _ _ _ => ObjectProperty.le_isoClosure _ T.obj₂ trivial }
  isStableUnderRetracts i := by fin_cases i <;> simp <;> infer_instance
  hom_eq_zero {i j} hij X Y hX hY f := by
    have hi : i = 0 := by omega
    subst hi
    exact (show IsZero Y from hY).eq_of_tgt f 0
  generates := top_unique ((le_iSup (fun i : Fin 2 => if i = 0 then zeroPiece else ⊤) 1).trans
    (ObjectProperty.le_triangEnvelope _))

open Pretriangulated SemiOrthogonalDecomposition in
/-- `⟨0, K(ℤ)⟩` is the mutation of `⟨K(ℤ), 0⟩` by the transposition (a right mutation
`⟨A, B⟩ ↦ ⟨B, R_B A⟩` with `B = 0`). -/
theorem zeroTopSOD_isMutationOf : zeroTopSOD.IsMutationOf topZeroSOD (Equiv.swap 0 1) := by
  rw [isMutationOf_swap_iff]
  rfl

open Pretriangulated SemiOrthogonalDecomposition in
/-- `⟨K(ℤ), 0⟩` is not its own mutation by the transposition: that would need
`⟨0⟩ = ⟨K(ℤ)⟩`, and `K(ℤ)` has the nonzero object `ℤ[0]`. -/
theorem topZeroSOD_not_isMutationOf_self :
    ¬ topZeroSOD.IsMutationOf topZeroSOD (Equiv.swap 0 1) := by
  rw [isMutationOf_swap_iff]
  intro h
  have hle : (topZeroSOD.piece 1).triangEnvelope ≤ zeroPiece :=
    (ObjectProperty.triangEnvelope_le_iff _).2 (le_of_eq (by simp [topZeroSOD]))
  apply single_int_not_isZero
  exact hle _ (h ▸ ObjectProperty.le_triangEnvelope _ _ trivial)

end SOD

end CommutativeSanity

namespace CategoryTheory.FreeCommMon

variable {V : Type}

/-- In `Type`, `Sym(V)` is the monoid of multisets on `V`, with `ι v = {v}`: the free commutative
monoid, not the free monoid `FreeMonoid V` (words) nor a quotient of it. -/
theorem exists_mulEquiv_multiset (F : FreeCommMon V) :
    ∃ e : F.obj.X ≃* Multiplicative (Multiset V), ∀ v, e (F.ι v) = Multiplicative.ofAdd {v} := by
  let G : FreeCommMon V := CommutativeSanity.multisetFreeCommMon
  refine ⟨(CommMonTypeEquivalenceCommMon.functor.mapIso ⟨F.lift G.ι, G.lift F.ι,
    lift_ι_comp_lift_ι F G, lift_ι_comp_lift_ι G F⟩).commMonCatIsoToMulEquiv, fun v => ?_⟩
  exact ConcreteCategory.congr_hom (F.ι_lift G.ι) v

/-- Degenerate case: `Sym(∅)` is the unit, a one-point commutative monoid in `Type`. -/
theorem subsingleton_pempty (F : FreeCommMon (PEmpty : Type)) : Subsingleton F.obj.X := by
  obtain ⟨e, -⟩ := exists_mulEquiv_multiset F
  refine ⟨fun a b => e.injective ?_⟩
  have h (s : Multiplicative (Multiset PEmpty)) : s = 1 :=
    Multiset.eq_zero_of_forall_notMem fun x => x.elim
  rw [h (e a), h (e b)]

end CategoryTheory.FreeCommMon

namespace CommutativeSanity

/-- `x ∈ (span s) • ⊤` iff `x` is a sum of multiples `r • m` with `r ∈ s`. -/
theorem mem_span_smul_top_iff_closure {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (s : Set R) (x : M) :
    x ∈ (Ideal.span s • ⊤ : Submodule R M) ↔
      x ∈ AddSubgroup.closure {z | ∃ r ∈ s, ∃ m : M, r • m = z} := by
  constructor
  · intro hx
    have key : ∀ r ∈ Ideal.span s, ∀ m : M,
        r • m ∈ AddSubgroup.closure {z | ∃ r ∈ s, ∃ m : M, r • m = z} := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem r hr => exact fun m => AddSubgroup.subset_closure ⟨r, hr, m, rfl⟩
      | zero => intro m; simp
      | add a b _ _ ha hb => intro m; rw [add_smul]; exact add_mem (ha m) (hb m)
      | smul a b _ hb => intro m; rw [smul_eq_mul, mul_comm, mul_smul]; exact hb _
    exact Submodule.smul_induction_on hx (fun r hr m _ => key r hr m)
      (fun a b ha hb => add_mem ha hb)
  · intro hx
    refine (AddSubgroup.closure_le
      (K := (Ideal.span s • ⊤ : Submodule R M).toAddSubgroup)).mpr ?_ hx
    rintro _ ⟨r, hr, m, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span hr) Submodule.mem_top

/-- `(y 0, …, y (i-1)) • M` is the additive closure of the multiples `y j • m`, `j < i`. -/
theorem mem_ofList_take_iff_closure {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (y : ℕ → R) {k i : ℕ} (hi : i ≤ k) (x : M) :
    x ∈ (Ideal.ofList ((List.ofFn fun j : Fin k => y j).take i) • ⊤ : Submodule R M) ↔
      x ∈ AddSubgroup.closure {z | ∃ j < i, ∃ m : M, y j • m = z} := by
  rw [Ideal.ofList, mem_span_smul_top_iff_closure]
  have : {z | ∃ r ∈ {r | r ∈ (List.ofFn fun j : Fin k => y j).take i}, ∃ m : M, r • m = z} =
      {z | ∃ j < i, ∃ m : M, y j • m = z} := by
    ext z
    simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.length_ofFn,
      List.getElem_ofFn]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, m, rfl⟩
      exact ⟨j, lt_of_lt_of_le hj (min_le_left _ _), m, rfl⟩
    · rintro ⟨j, hj, m, rfl⟩
      exact ⟨_, ⟨j, lt_min hj (lt_of_lt_of_le hj hi), rfl⟩, m, rfl⟩
  rw [this]

end CommutativeSanity

namespace CommutativeSanity

section RepGz

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {𝒱 : ZMod 2 → Submodule k V} [DirectSum.Decomposition 𝒱] {A : Type*} [Ring A] [Algebra k A]
  [Coalgebra k A] {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜]

/-- Agreement for `Rep(G, z)`: a super comodule `ρ` lies in `Rep(G, z)` (`IsRepGz`, for the
parity element `z`) exactly when `z` acts through `ρ` by the parity automorphism, as the source
says: `z v = v` for `v` even and `z v = -v` for `v` odd.
Catalogue: qt-con-rep-g-z. -/
theorem parityElement_isRepGz_iff (h : HopfSuperalgebra 𝒜) (z : h.ParityElement)
    (ρ : SuperComodule 𝒱 𝒜) :
    SuperComodule.IsRepGz 𝒱 𝒜 z ρ ↔
      (∀ v ∈ 𝒱 0, TensorProduct.rid k V (z.z.toLinearMap.lTensor V (ρ.coact v)) = v) ∧
        ∀ v ∈ 𝒱 1, TensorProduct.rid k V (z.z.toLinearMap.lTensor V (ρ.coact v)) = -v := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h0 : ∀ v ∈ 𝒱 0, DirectSum.superParity 𝒱 v = v := fun v hv => by
    rw [DirectSum.superParity_apply, DirectSum.decompose_of_mem_same 𝒱 hv,
      DirectSum.decompose_of_mem_ne 𝒱 hv h01, sub_zero]
  have h1 : ∀ v ∈ 𝒱 1, DirectSum.superParity 𝒱 v = -v := fun v hv => by
    rw [DirectSum.superParity_apply, DirectSum.decompose_of_mem_same 𝒱 hv,
      DirectSum.decompose_of_mem_ne 𝒱 hv h01.symm, zero_sub]
  unfold SuperComodule.IsRepGz
  constructor
  · intro hρ
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have := LinearMap.congr_fun hρ v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
      rw [this, h0 v hv]
    · have := LinearMap.congr_fun hρ v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
      rw [this, h1 v hv]
  · rintro ⟨he, ho⟩
    have key : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    refine LinearMap.ext fun v => ?_
    induction v using DirectSum.Decomposition.inductionOn 𝒱 with
    | zero => simp only [map_zero]
    | @homogeneous i m =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rcases key i with rfl | rfl
      · rw [he m m.2, h0 m m.2]
      · rw [ho m m.2, h1 m m.2]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

end RepGz

open RingTheory.Sequence in
/-- Agreement for regular sequences: over a commutative ring `R` (trivial grading),
`(y 0, …, y (m-1))` is `IsHomogeneousWeaklyRegular` on `R` (each `y i` a nonzerodivisor on
`R/(y 0, …, y (i-1))`) with `R/(y 0, …, y (m-1)) ≠ 0` exactly when it is `R`-regular in the
source's sense, Mathlib's `RingTheory.Sequence.IsRegular`.
Catalogue: qt-def-regular-sequence. -/
theorem isHomogeneousWeaklyRegular_agreement {R : Type*} [CommRing R] (y : ℕ → R) (m : ℕ) :
    (IsHomogeneousWeaklyRegular (fun _ : Unit => (⊤ : AddSubgroup R)) R y m ∧
        Nontrivial (R ⧸ Ideal.ofList (List.ofFn fun i : Fin m => y i))) ↔
      IsRegular R (List.ofFn fun i : Fin m => y i) := by
  have hw : IsHomogeneousWeaklyRegular (fun _ : Unit => (⊤ : AddSubgroup R)) R y m ↔
      IsWeaklyRegular R (List.ofFn fun i : Fin m => y i) := by
    rw [isWeaklyRegular_iff]
    unfold IsHomogeneousWeaklyRegular
    constructor
    · intro h i hi
      have hk : i < m := by simpa using hi
      rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
      intro x hx
      simp only [List.getElem_ofFn] at hx
      rw [mem_ofList_take_iff_closure y hk.le] at hx ⊢
      exact (h i (by exact_mod_cast hk)).2 x hx
    · intro h i hi
      have hi' : i < m := by exact_mod_cast hi
      refine ⟨⟨(), AddSubgroup.mem_top _⟩, fun x hx => ?_⟩
      have := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp (h i (by simpa using hi')) x
      simp only [List.getElem_ofFn] at this
      rw [mem_ofList_take_iff_closure y hi'.le, mem_ofList_take_iff_closure y hi'.le] at this
      exact this hx
  rw [isRegular_iff, hw, Ideal.Quotient.nontrivial_iff, Ideal.smul_eq_mul, Ideal.mul_top,
    ne_comm]

end CommutativeSanity

namespace CommutativeSanity

section SmulKills

variable {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C] [Linear R C]

/-- The objects on which the scalar `r` acts as zero. -/
def smulKills (r : R) : ObjectProperty C := fun X => (r • 𝟙 X : X ⟶ X) = 0

/-- Scalars act centrally. -/
theorem smul_id_comp_eq (r : R) {X Y : C} (g : X ⟶ Y) : (r • 𝟙 X) ≫ g = g ≫ (r • 𝟙 Y) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Being killed by `r` passes to retracts. -/
theorem isStableUnderRetracts_smulKills (r : R) :
    (smulKills (C := C) r).IsStableUnderRetracts := by
  refine ⟨fun {X Y} h hY => ?_⟩
  have hY' : (r • 𝟙 Y : Y ⟶ Y) = 0 := hY
  show (r • 𝟙 X : X ⟶ X) = 0
  have e : (r • 𝟙 X : X ⟶ X) = h.i ≫ (r • 𝟙 Y) ≫ h.r := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, h.retract]
  rw [e, hY', Limits.zero_comp, Limits.comp_zero]

end SmulKills

/-- `(1, 0) + (0, 1) = 1` in `ℤ × ℤ`. -/
theorem one_zero_add_zero_one : ((1, 0) + (0, 1) : ℤ × ℤ) = 1 := Prod.ext (by simp) (by simp)

/-- In `Fin 2`, `i < j` forces `i = 0`, `j = 1`. -/
theorem fin_two_eq_of_lt : ∀ {i j : Fin 2}, i < j → i = 0 ∧ j = 1 := by decide

/-- `K(Mod(ℤ × ℤ))`, the homotopy category of cochain complexes of `ℤ × ℤ`-modules. -/
abbrev KZZ := HomotopyCategory (ModuleCat.{0} (ℤ × ℤ)) (ComplexShape.up ℤ)

/-- For an idempotent `r`, the objects of `K(Mod(ℤ × ℤ))` killed by `r` form a triangulated
subcategory: on the middle term `r` is an idempotent factoring through the first one. -/
theorem isTriangulated_smulKills (r : ℤ × ℤ) (hr : r * r = r) :
    (smulKills (C := KZZ) r).IsTriangulated where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := Limits.HasZeroObject.zero (C := KZZ)
    exact ⟨Z, hZ, hZ.eq_of_src _ _⟩
  isStableUnderShiftBy a := ⟨fun X hX => by
    have hX' : (r • 𝟙 X : X ⟶ X) = 0 := hX
    show (r • 𝟙 (X⟦a⟧) : X⟦a⟧ ⟶ X⟦a⟧) = 0
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_smul, hX',
      CategoryTheory.Functor.map_zero]⟩
  ext₂' T hT h₁ h₃ := by
    refine ObjectProperty.le_isoClosure _ _ ?_
    have h₁' : (r • 𝟙 T.obj₁ : T.obj₁ ⟶ T.obj₁) = 0 := h₁
    have h₃' : (r • 𝟙 T.obj₃ : T.obj₃ ⟶ T.obj₃) = 0 := h₃
    show (r • 𝟙 T.obj₂ : T.obj₂ ⟶ T.obj₂) = 0
    obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₂ T hT (r • 𝟙 T.obj₂)
      (by rw [smul_id_comp_eq, h₃', Limits.comp_zero])
    have hidem : (r • 𝟙 T.obj₂ : T.obj₂ ⟶ T.obj₂) = (r • 𝟙 T.obj₂) ≫ (r • 𝟙 T.obj₂) := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, hr]
    rw [hidem]
    nth_rewrite 1 [hg]
    rw [Category.assoc, ← smul_id_comp_eq, h₁', Limits.zero_comp, Limits.comp_zero]

/-- Every complex `K` of `ℤ × ℤ`-modules is, in `K(Mod(ℤ × ℤ))`, a retract of `E ⊞ F` with `E`
killed by `(0, 1)` and `F` killed by `(1, 0)` (`E`, `F` the kernels of the two idempotents). -/
theorem exists_retract_biprod_smulKills (K : CochainComplex (ModuleCat.{0} (ℤ × ℤ)) ℤ) :
    ∃ (E F : KZZ), smulKills (C := KZZ) ((0, 1) : ℤ × ℤ) E ∧
      smulKills (C := KZZ) ((1, 0) : ℤ × ℤ) F ∧
      Nonempty (Retract ((HomotopyCategory.quotient _ _).obj K) (E ⊞ F)) := by
  obtain ⟨p, hp⟩ : ∃ p : K ⟶ K, p = ((1, 0) : ℤ × ℤ) • 𝟙 K := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : K ⟶ K, q = ((0, 1) : ℤ × ℤ) • 𝟙 K := ⟨_, rfl⟩
  have hpq : p ≫ q = 0 := by
    rw [hp, hq, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      show ((1, 0) * (0, 1) : ℤ × ℤ) = 0 from Prod.ext (by simp) (by simp), zero_smul]
  have hqp : q ≫ p = 0 := by
    rw [hp, hq, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      show ((0, 1) * (1, 0) : ℤ × ℤ) = 0 from Prod.ext (by simp) (by simp), zero_smul]
  have hsum : p + q = 𝟙 K := by rw [hp, hq, ← add_smul, one_zero_add_zero_one, one_smul]
  let Q := HomotopyCategory.quotient (ModuleCat.{0} (ℤ × ℤ)) (ComplexShape.up ℤ)
  refine ⟨Q.obj (Limits.kernel q), Q.obj (Limits.kernel p), ?_, ?_, ⟨?_⟩⟩
  · have h0 : (((0, 1) : ℤ × ℤ) • 𝟙 (Limits.kernel q) : Limits.kernel q ⟶ _) = 0 :=
      (cancel_mono (Limits.kernel.ι q)).1 (by
        rw [smul_id_comp_eq, ← hq, Limits.kernel.condition, Limits.zero_comp])
    show (((0, 1) : ℤ × ℤ) • 𝟙 (Q.obj (Limits.kernel q)) : _ ⟶ _) = 0
    rw [← Q.map_id, ← CategoryTheory.Functor.map_smul, h0, Q.map_zero]
  · have h0 : (((1, 0) : ℤ × ℤ) • 𝟙 (Limits.kernel p) : Limits.kernel p ⟶ _) = 0 :=
      (cancel_mono (Limits.kernel.ι p)).1 (by
        rw [smul_id_comp_eq, ← hp, Limits.kernel.condition, Limits.zero_comp])
    show (((1, 0) : ℤ × ℤ) • 𝟙 (Q.obj (Limits.kernel p)) : _ ⟶ _) = 0
    rw [← Q.map_id, ← CategoryTheory.Functor.map_smul, h0, Q.map_zero]
  · refine ⟨Limits.biprod.lift (Q.map (Limits.kernel.lift q p hpq))
        (Q.map (Limits.kernel.lift p q hqp)),
      Limits.biprod.desc (Q.map (Limits.kernel.ι q)) (Q.map (Limits.kernel.ι p)), ?_⟩
    rw [Limits.biprod.lift_desc, ← Q.map_comp, ← Q.map_comp, Limits.kernel.lift_ι,
      Limits.kernel.lift_ι, ← Q.map_add, hsum, Q.map_id]

end CommutativeSanity

namespace CommutativeSanity

/-- The two pieces of `K(Mod(ℤ × ℤ))`: the complexes supported on the first factor (killed by
`(0, 1)`), then those supported on the second (killed by `(1, 0)`). -/
def zzPiece : Fin 2 → ObjectProperty KZZ :=
  ![smulKills ((0, 1) : ℤ × ℤ), smulKills ((1, 0) : ℤ × ℤ)]

/-- The two-piece semi-orthogonal decomposition `K(Mod(ℤ × ℤ)) = ⟨K(ℤ)₁, K(ℤ)₂⟩` by the central
idempotents `(1, 0)`, `(0, 1)` of `ℤ × ℤ`: both pieces are copies of `K(ℤ)` (nonzero), there are
no morphisms from the second to the first, and every complex splits as `eK ⊕ fK`.
Catalogue: qt-def-mutation-of-a-semi-orthogonal-decomposition-by-a-permutation. -/
def zzSOD : Pretriangulated.SemiOrthogonalDecomposition KZZ 2 where
  piece := zzPiece
  isTriangulated := by
    intro i
    fin_cases i
    · exact isTriangulated_smulKills _ (Prod.ext (by simp) (by simp))
    · exact isTriangulated_smulKills _ (Prod.ext (by simp) (by simp))
  isStableUnderRetracts := by
    intro i
    fin_cases i
    · exact isStableUnderRetracts_smulKills _
    · exact isStableUnderRetracts_smulKills _
  hom_eq_zero := by
    intro i j hij X Y hX hY f
    obtain ⟨rfl, rfl⟩ := fin_two_eq_of_lt hij
    have hX' : (((1, 0) : ℤ × ℤ) • 𝟙 X : X ⟶ X) = 0 := hX
    have hY' : (((0, 1) : ℤ × ℤ) • 𝟙 Y : Y ⟶ Y) = 0 := hY
    calc f = ((1, 0) : ℤ × ℤ) • f + ((0, 1) : ℤ × ℤ) • f := by
          rw [← add_smul, one_zero_add_zero_one, one_smul]
      _ = (((1, 0) : ℤ × ℤ) • 𝟙 X) ≫ f + f ≫ (((0, 1) : ℤ × ℤ) • 𝟙 Y) := by
          rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
      _ = 0 := by rw [hX', hY', Limits.zero_comp, Limits.comp_zero, add_zero]
  generates := by
    refine eq_top_iff.2 fun X _ => ?_
    obtain ⟨E, F, hE, hF, ⟨h⟩⟩ := exists_retract_biprod_smulKills X.as
    have h₁ : (⨆ i, zzPiece i).triangEnvelope E :=
      ObjectProperty.le_triangEnvelope _ _ (le_iSup zzPiece 0 _ hE)
    have h₃ : (⨆ i, zzPiece i).triangEnvelope F :=
      ObjectProperty.le_triangEnvelope _ _ (le_iSup zzPiece 1 _ hF)
    obtain ⟨W, hW, ⟨e⟩⟩ := ObjectProperty.ext_of_isTriangulatedClosed₂' _
      (Pretriangulated.binaryBiproductTriangle E F)
      (Pretriangulated.binaryBiproductTriangle_distinguished E F) h₁ h₃
    exact ObjectProperty.prop_of_retract (P := (⨆ i, zzPiece i).triangEnvelope) (X := X)
      ⟨h.i ≫ e.hom, e.inv ≫ h.r, (Category.assoc _ _ _).trans
        ((congrArg (h.i ≫ ·) (e.hom_inv_id_assoc h.r)).trans h.retract)⟩ hW

end CommutativeSanity

namespace CommutativeSanity

noncomputable section LeibnizSign

/-- The Koszul sign of the Leibniz rule of a dg operad cannot be dropped. In `K ⊗ Com` the
boundary `y = dx` of the odd generator has `2 (dx ∘ dx) = 2 y² ≠ 0`. With the unsigned rule
`d(x ∘ x') = dx ∘ x' + x ∘ dx'`, applying `d` twice would give `2 (dx ∘ dx') = 0` for all
operations of every dg operad. -/
theorem exists_two_nsmul_comp_d_d_ne_zero :
    ∃ (O : DGOperad.{0}) (m k : ℕ) (i : Fin m) (a : ℤ) (x : (O.ops m).X a) (y : (O.ops k).Total),
      2 • O.comp i (Total.d _ (DirectSum.of (fun j => (O.ops m).X j) a x)) (Total.d _ y) ≠ 0 := by
  refine ⟨koszulOperad, 1, 1, 0, -1, kx,
    DirectSum.of (fun k => koszulComplex.X k) (-1) kx, fun h => ?_⟩
  have h1 := congrArg (fun t => (πK t).1) h
  simp only [kcomp_apply, map_nsmul, πK_d, πK_ιK, πK_of, kmul_apply, map_zero] at h1
  have h4 : (2 : ℕ) • (X * 1 * (X * 1) : ℤ[X]) = 0 := h1
  simp at h4

/-- An augmentation only asks the cocycles of augmentation zero to be boundaries: `K ⊗ Com` is
augmented, and its odd generator `x` (of degree `-1`, not a cocycle) is not a boundary. -/
theorem exists_augmentation_and_not_boundary :
    ∃ (O : DGOperad.{0}) (_ : O.Augmentation) (n : ℕ) (a : ℤ) (x : (O.ops n).X a), a ≠ 0 ∧
      ¬ ∃ y : (O.ops n).X (a - 1), ((O.ops n).d (a - 1) a).hom y = x := by
  refine ⟨koszulOperad, koszulAugmentation, 1, -1, kx, by norm_num, ?_⟩
  rintro ⟨y, hy⟩
  have hy0 : y = 0 :=
    Subtype.ext ((mem_kdeg_other (k := -1 - 1) (by norm_num) (by norm_num)).1 (y : kdeg (-1 - 1)).2)
  rw [hy0, map_zero] at hy
  have h1 : (0 : ℤ[X]) = 1 := congrArg (fun v : koszulComplex.X (-1) => (v : kdeg (-1)).1.2) hy
  exact zero_ne_one h1

end LeibnizSign

section HomId

variable {O : DGOperad.{u}}

/-- The identity morphism of an algebra over an operad fixes every element. -/
theorem hom_id_apply (A : O.Algebra) (t : A.C.Total) :
    Total.map (𝟙 A : A ⟶ A).f t = t := by
  induction t using DirectSum.induction_on with
  | zero => exact map_zero _
  | of k v =>
    show Total.map (𝟙 A.C) _ = _
    simp only [Total.map, HomologicalComplex.id_f, ModuleCat.hom_id, DirectSum.map_of,
      LinearMap.toAddMonoidHom_coe, LinearMap.id_coe, id_eq]
  | add s t hs ht => rw [map_add, hs, ht]

/-- The identity is neutral for the composition of morphisms of algebras, on both sides. -/
theorem hom_id_comp_and_comp_id {A B : O.Algebra} (φ : DGOperad.Algebra.Hom A B) :
    (𝟙 A : A ⟶ A).comp φ = φ ∧ φ.comp (𝟙 B : B ⟶ B) = φ :=
  ⟨DGOperad.Algebra.Hom.ext (Category.id_comp _), DGOperad.Algebra.Hom.ext (Category.comp_id _)⟩

/-- The swap of the two points of `S⁰`, on cochains `ℤ × ℤ`. -/
def swapS0 : (Fin 2 → ℤ) →+* (Fin 2 → ℤ) :=
  RingHom.pi fun i => Pi.evalRingHom (fun _ : Fin 2 => ℤ) (Equiv.swap 0 1 i)

/-- The morphism of `Com`-algebras induced by the identity ring map is the identity, and the
identity is not the morphism induced by another ring endomorphism: on `C*(S⁰; ℤ) = ℤ × ℤ` it differs from the
one induced by the swap of the two points. -/
theorem comAlgebraHom_id_and_swap_ne :
    comAlgebraHom (RingHom.id ℤ) = (𝟙 (comAlgebra ℤ) : comAlgebra ℤ ⟶ comAlgebra ℤ) ∧
      comAlgebraHom swapS0 ≠ (𝟙 comAlgebraS0 : comAlgebraS0 ⟶ comAlgebraS0) := by
  constructor
  · refine DGOperad.Algebra.Hom.ext ?_
    ext k v
    rfl
  · intro h
    have e1 : πR (Total.map (comAlgebraHom swapS0).f (ι0 (Pi.single 0 1 : Fin 2 → ℤ))) =
        swapS0 (Pi.single 0 1) := by
      show πR (Total.map (r0Map _) _) = _
      rw [πR_r0Map, πR_ι0]
    have e2 : πR (Total.map (𝟙 comAlgebraS0 : comAlgebraS0 ⟶ comAlgebraS0).f
        (ι0 (Pi.single 0 1 : Fin 2 → ℤ))) = Pi.single 0 1 :=
      (congrArg πR (hom_id_apply comAlgebraS0 _)).trans (πR_ι0 _)
    rw [h] at e1
    have h0 := congrFun (e1.symm.trans e2) 0
    simp [swapS0] at h0

end HomId

end CommutativeSanity

namespace CommutativeSanity

section Perm

/-- The place of the marked input of `e_a ∘ᵢ e_b`, for operations with one marked input: the
marked input `a` of the outer operation if `a ≠ i`, the marked input `b` of the inserted one if
`a = i`; in both cases at its place among the `m + k - 1` inputs of the composite. -/
def permPos {m k : ℕ} (i a : Fin m) (b : Fin k) : Fin (m + k - 1) :=
  Fin.insertPos k i (if h : a = i then .inr b else .inl ⟨a, h⟩)

theorem permPos_val {m k : ℕ} (i a : Fin m) (b : Fin k) :
    (permPos i a b : ℕ) =
      if (a : ℕ) < i then (a : ℕ) else if (a : ℕ) = i then i + b else a + k - 1 := by
  unfold permPos
  by_cases h : a = i
  · subst h
    simp [Fin.insertPos]
  · have h' : (a : ℕ) ≠ i := fun e => h (Fin.ext e)
    simp only [dif_neg h, Fin.insertPos]
    split_ifs <;> rfl

/-- The four binary-into-binary insertions: a marked input before the slot stays, one after the
slot moves past the inserted block, and the slot's mark goes to the inserted mark. -/
theorem permPos_two_two (b : Fin 2) :
    (permPos (0 : Fin 2) 0 b : ℕ) = b ∧ (permPos (0 : Fin 2) 1 b : ℕ) = 2 ∧
      (permPos (1 : Fin 2) 0 b : ℕ) = 0 ∧ (permPos (1 : Fin 2) 1 b : ℕ) = 1 + b := by
  simp [permPos_val]

theorem permPos_unit_left {k : ℕ} (b : Fin k) (h : k = 1 + k - 1) :
    permPos (0 : Fin 1) 0 b = finCongr h b := by
  refine Fin.ext ?_
  simp [permPos_val]

theorem permPos_unit_right {m : ℕ} (i a : Fin m) (h : m = m + 1 - 1) :
    permPos i a (0 : Fin 1) = finCongr h a := by
  refine Fin.ext ?_
  simp only [permPos_val, finCongr_apply, Fin.val_cast, Fin.val_zero]
  split_ifs <;> omega

theorem permPos_assoc {m k l : ℕ} (i a : Fin m) (j b : Fin k) (d : Fin l)
    (h1 : (i : ℕ) + j < m + k - 1) (h : m + (k + l - 1) - 1 = m + k - 1 + l - 1) :
    permPos ⟨i + j, h1⟩ (permPos i a b) d = finCongr h (permPos i a (permPos j b d)) := by
  have := b.2
  have := d.2
  refine Fin.ext ?_
  simp only [permPos_val, finCongr_apply, Fin.val_cast]
  split_ifs <;> omega

theorem permPos_comm {m k l : ℕ} (i i' a : Fin m) (hii' : (i : ℕ) < i') (b : Fin k) (d : Fin l)
    (h1 : (i' : ℕ) + k - 1 < m + k - 1) (h2 : (i : ℕ) < m + l - 1)
    (h : m + l - 1 + k - 1 = m + k - 1 + l - 1) :
    permPos ⟨i' + k - 1, h1⟩ (permPos i a b) d =
      finCongr h (permPos ⟨i, h2⟩ (permPos i' a d) b) := by
  have := b.2
  have := d.2
  refine Fin.ext ?_
  simp only [permPos_val, finCongr_apply, Fin.val_cast]
  split_ifs <;> omega

theorem permPos_equivariant {m k : ℕ} (i a : Fin m) (b : Fin k) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin k)) (e : Equiv.Perm (Fin (m + k - 1)))
    (he : ∀ s, e (Fin.insertPos k i s) = Fin.insertPos k (σ i)
      (Sum.map (fun j : {j : Fin m // j ≠ i} =>
        (⟨σ j, fun h => j.2 (σ.injective h)⟩ : {j : Fin m // j ≠ σ i})) τ s)) :
    permPos (σ i) (σ a) (τ b) = e (permPos i a b) := by
  unfold permPos
  rw [he]
  by_cases h : a = i
  · subst h
    simp
  · have h' : σ a ≠ σ i := fun e => h (σ.injective e)
    simp [h, h']

/-- A bijection of the inputs permuting the basis of `ℤᵐ`: `e · e_a = e_{e a}`. -/
def permRelabel {m n : ℕ} (e : Fin m ≃ Fin n) : (Fin m → ℤ) →+* (Fin n → ℤ) :=
  RingHom.pi fun q => Pi.evalRingHom (fun _ : Fin m => ℤ) (e.symm q)

theorem permRelabel_single {m n : ℕ} (e : Fin m ≃ Fin n) (a : Fin m) (u : ℤ) :
    permRelabel e (Pi.single a u) = Pi.single (e a) u := by
  ext q
  simp only [permRelabel, RingHom.pi_apply, Pi.evalRingHom_apply, Pi.single_apply,
    Equiv.symm_apply_eq]

/-- The insertion `ℤᵐ × ℤᵏ → ℤ^(m+k-1)` of `Perm`: biadditive, with
`e_a ∘ᵢ e_b = e_{permPos i a b}`. -/
def permComp {m k : ℕ} (i : Fin m) : (Fin m → ℤ) →+ (Fin k → ℤ) →+ (Fin (m + k - 1) → ℤ) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => ∑ a, ∑ b, Pi.single (permPos i a b) (x a * y b))
      (fun y y' => by simp [mul_add, Pi.single_add, Finset.sum_add_distrib]))
    (fun x x' => AddMonoidHom.ext fun y => by
      simp [add_mul, Pi.single_add, Finset.sum_add_distrib])

theorem permComp_single {m k : ℕ} (i a : Fin m) (b : Fin k) (u v : ℤ) :
    permComp i (Pi.single a u) (Pi.single b v) = Pi.single (permPos i a b) (u * v) := by
  show ∑ a', ∑ b', (Pi.single (permPos i a' b')
    ((Pi.single a u : Fin m → ℤ) a' * (Pi.single b v : Fin k → ℤ) b') : Fin (m + k - 1) → ℤ) = _
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp
  · intro a' _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

/-- A property of the vectors of `ℤⁿ` that holds for `0`, for sums and for the multiples of the
basis vectors holds for all. -/
theorem fin_fun_induction {n : ℕ} {P : (Fin n → ℤ) → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hs : ∀ a u, P (Pi.single a u)) (x : Fin n → ℤ) :
    P x := by
  rw [← Finset.univ_sum_single x]
  exact Finset.sum_induction _ P hadd h0 fun a _ => hs a (x a)

theorem single_one_inj {n : ℕ} {a b : Fin n}
    (h : (Pi.single a 1 : Fin n → ℤ) = Pi.single b 1) : a = b := by
  by_contra hab
  have h1 := congrFun h a
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hab] at h1
  exact one_ne_zero h1

theorem permComp_unit_left {k : ℕ} (y : Fin k → ℤ) (h : k = 1 + k - 1) :
    permComp (0 : Fin 1) (Pi.single 0 1) y = permRelabel (finCongr h) y := by
  induction y using fin_fun_induction with
  | h0 => simp
  | hadd y y' hy hy' => rw [map_add, map_add, hy, hy']
  | hs b v => rw [permComp_single, permRelabel_single, permPos_unit_left b h, one_mul]

theorem permComp_unit_right {m : ℕ} (i : Fin m) (x : Fin m → ℤ) (h : m = m + 1 - 1) :
    permComp i x (Pi.single (0 : Fin 1) 1) = permRelabel (finCongr h) x := by
  induction x using fin_fun_induction with
  | h0 => simp
  | hadd x x' hx hx' => rw [map_add, map_add, AddMonoidHom.add_apply, hx, hx']
  | hs a u => rw [permComp_single, permRelabel_single, permPos_unit_right i a h, mul_one]

theorem permComp_assoc {m k l : ℕ} (i : Fin m) (j : Fin k) (x : Fin m → ℤ) (y : Fin k → ℤ)
    (z : Fin l → ℤ) (h1 : (i : ℕ) + j < m + k - 1) (h : m + (k + l - 1) - 1 = m + k - 1 + l - 1) :
    permComp ⟨i + j, h1⟩ (permComp i x y) z =
      permRelabel (finCongr h) (permComp i x (permComp j y z)) := by
  induction x using fin_fun_induction with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, AddMonoidHom.add_apply, hx, hx']
  | hs a u =>
    induction y using fin_fun_induction with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']
    | hs b v =>
      induction z using fin_fun_induction with
      | h0 => simp
      | hadd z z' hz hz' => simp only [map_add, hz, hz']
      | hs d w =>
        simp only [permComp_single, permRelabel_single, permPos_assoc i a j b d h1 h, mul_assoc]

theorem permComp_comm {m k l : ℕ} (i i' : Fin m) (hii' : (i : ℕ) < i') (x : Fin m → ℤ)
    (y : Fin k → ℤ) (z : Fin l → ℤ) (h1 : (i' : ℕ) + k - 1 < m + k - 1)
    (h2 : (i : ℕ) < m + l - 1) (h : m + l - 1 + k - 1 = m + k - 1 + l - 1) :
    permComp ⟨i' + k - 1, h1⟩ (permComp i x y) z =
      permRelabel (finCongr h) (permComp ⟨i, h2⟩ (permComp i' x z) y) := by
  induction x using fin_fun_induction with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, AddMonoidHom.add_apply, hx, hx']
  | hs a u =>
    induction y using fin_fun_induction with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']
    | hs b v =>
      induction z using fin_fun_induction with
      | h0 => simp
      | hadd z z' hz hz' => simp only [map_add, AddMonoidHom.add_apply, hz, hz']
      | hs d w =>
        simp only [permComp_single, permRelabel_single, permPos_comm i i' a hii' b d h1 h2 h,
          mul_right_comm]

theorem permComp_equivariant {m k : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin k)) (e : Equiv.Perm (Fin (m + k - 1)))
    (he : ∀ s, e (Fin.insertPos k i s) = Fin.insertPos k (σ i)
      (Sum.map (fun j : {j : Fin m // j ≠ i} =>
        (⟨σ j, fun h => j.2 (σ.injective h)⟩ : {j : Fin m // j ≠ σ i})) τ s))
    (x : Fin m → ℤ) (y : Fin k → ℤ) :
    permComp (σ i) (permRelabel σ x) (permRelabel τ y) = permRelabel e (permComp i x y) := by
  induction x using fin_fun_induction with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, AddMonoidHom.add_apply, hx, hx']
  | hs a u =>
    induction y using fin_fun_induction with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | hs b v =>
      simp only [permComp_single, permRelabel_single, permPos_equivariant i a b σ τ e he]

theorem r0Map_id (R : Type) [CommRing R] : r0Map (RingHom.id R) = 𝟙 (R0 R) := by
  ext k v
  rfl

theorem r0Map_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S)
    (ψ : S →+* T) : r0Map (ψ.comp φ) = r0Map φ ≫ r0Map ψ := by
  ext k v
  rfl

/-- The unit `e₀ ∈ Perm(1)⁰`. -/
def permUnit : (R0 (Fin 1 → ℤ)).X 0 := ⟨Pi.single 0 1, by simp [deg0]⟩

/-- The operad `Perm` of Chapoton as a dg operad: `Perm(n) = ℤⁿ` in degree `0`, with basis the
operations `e_a` having one marked input `a`; a bijection `σ` of the inputs sends `e_a` to
`e_{σ a}`, and `e_a ∘ᵢ e_b` is marked at `a` if `a ≠ i` and at the marked input `b` of the
inserted operation if `a = i`. The symmetric groups act faithfully and the insertions of basis
operations are never zero. -/
@[reducible] def permOperad : DGOperad.{0} where
  ops n := R0 (Fin n → ℤ)
  relabel e := r0Map (permRelabel e)
  relabel_refl n := r0Map_id _
  relabel_trans e e' := r0Map_comp (permRelabel e) (permRelabel e')
  comp i := AddMonoidHom.mk' (fun x => ι0.comp ((permComp i (πR x)).comp πR))
    (fun x y => AddMonoidHom.ext fun z => by simp)
  comp_of := by
    intro m k i a b x y
    refine exists_of _ _ fun h => ?_
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, πR_ι0, πR_of]
    by_cases ha : a = 0
    · subst ha
      rw [val_eq_zero (by simpa using h) y, map_zero]
    · rw [val_eq_zero ha x, map_zero, AddMonoidHom.zero_apply]
  d_comp := by intros; simp [total_d]
  unit := permUnit
  d_unit := rfl
  unit_comp := by
    intro k x
    refine tot_ext ?_
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, πR_ι0, πR_of,
      πR_r0Map]
    exact permComp_unit_left _ _
  comp_unit := by
    intro m i x
    refine tot_ext ?_
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, πR_ι0, πR_of,
      πR_r0Map]
    exact permComp_unit_right i _ _
  comp_assoc := by
    intro m k l i j x y z
    refine tot_ext ?_
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, πR_ι0,
      πR_r0Map]
    exact permComp_assoc i j _ _ _ _ _
  comp_comm := by
    intro m k l i i' hii' x b c y z
    refine tot_ext ?_
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, πR_ι0, πR_of,
      πR_r0Map, map_zsmul]
    by_cases hb : b = 0
    · subst hb
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact permComp_comm i i' hii' _ _ _ _ _ _
    · simp [val_eq_zero hb y]
  relabel_comp := by
    intro m k i σ τ e he x y
    refine tot_ext ?_
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, πR_ι0,
      πR_r0Map]
    exact permComp_equivariant i σ τ e he _ _

/-- In `Perm` the relabelling along a bijection `e` of the inputs sends the basis operation `e_a`
to `e_{e a}`: the bijections act on the left, on the marked input. -/
theorem permOperad_relabel_single {m n : ℕ} (e : Fin m ≃ Fin n) (a : Fin m) :
    Total.map (permOperad.relabel e) (ι0 (Pi.single a 1)) = ι0 (Pi.single (e a) 1) :=
  tot_ext (by rw [πR_r0Map, πR_ι0, πR_ι0, permRelabel_single])

/-- In `Perm` the insertion `e_a ∘ᵢ e_b` is the basis operation marked at `permPos i a b`; it is
never zero. -/
theorem permOperad_comp_single {m k : ℕ} (i a : Fin m) (b : Fin k) :
    permOperad.comp i (ι0 (Pi.single a 1)) (ι0 (Pi.single b 1)) =
      ι0 (Pi.single (permPos i a b) 1) := by
  show ι0 (permComp i (πR (ι0 (Pi.single a 1))) (πR (ι0 (Pi.single b 1)))) = _
  rw [πR_ι0, πR_ι0, permComp_single, one_mul]

theorem ι0_single_one_inj {n : ℕ} {a b : Fin n}
    (h : ι0 (Pi.single a 1 : Fin n → ℤ) = ι0 (Pi.single b 1)) : a = b := by
  have h1 := congrArg πR h
  rw [πR_ι0, πR_ι0] at h1
  exact single_one_inj h1

/-- The symmetric groups act faithfully on `Perm`: different permutations of the inputs relabel
differently (in `Com` every relabelling is the identity). -/
theorem permOperad_relabel_injective (n : ℕ) :
    Function.Injective fun σ : Equiv.Perm (Fin n) => permOperad.relabel σ := by
  intro σ τ h
  refine Equiv.ext fun a => ?_
  have h1 : Total.map (permOperad.relabel σ) (ι0 (Pi.single a 1)) =
      Total.map (permOperad.relabel τ) (ι0 (Pi.single a 1)) := by
    rw [show permOperad.relabel σ = permOperad.relabel τ from h]
  rw [permOperad_relabel_single, permOperad_relabel_single] at h1
  exact ι0_single_one_inj h1

/-- The relabellings of a dg operad form a left action of the symmetric group: the relabelling
along a product `σ τ` is the relabelling along `τ` followed by that along `σ`. -/
theorem relabel_mul (O : DGOperad.{u}) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    O.relabel (σ * τ) = O.relabel τ ≫ O.relabel σ :=
  O.relabel_trans τ σ

/-- The order in `relabel_mul` matters: in some dg operad (`Perm`, on ternary operations) the
relabelling along `σ τ` is not the relabelling along `σ` followed by that along `τ`. -/
theorem exists_dgOperad_relabel_mul_ne :
    ∃ (O : DGOperad.{0}) (σ τ : Equiv.Perm (Fin 3)),
      O.relabel (σ * τ) ≠ O.relabel σ ≫ O.relabel τ := by
  refine ⟨permOperad, Equiv.swap 0 1, Equiv.swap 1 2, fun h => ?_⟩
  rw [← relabel_mul] at h
  exact absurd (permOperad_relabel_injective 3 h) (by decide)

/-- Equivariance of the insertions in its smallest case with a genuine block. For binary `x`,
`y` in any dg operad and the swap `σ` of the two inputs of `x`, the slot `0` of `x` becomes the
slot `σ 0 = 1` of `σ x`, and `(σ x) ∘₁ y = c (x ∘₀ y)` for the block permutation `c = (0 1 2)`:
it carries the inserted block `{0, 1}` to `{1, 2}` and the remaining input `2` to `0`. -/
theorem comp_relabel_swap (O : DGOperad.{0}) (x y : (O.ops 2).Total) :
    O.comp (1 : Fin 2) (Total.map (O.relabel (Equiv.swap 0 1)) x) y =
      Total.map (O.relabel (finRotate 3)) (O.comp (0 : Fin 2) x y) := by
  have h := O.relabel_comp (0 : Fin 2) (Equiv.swap 0 1) (Equiv.refl _) (finRotate 3)
    (by decide) x y
  rwa [O.relabel_refl, total_map_one] at h

/-- The block permutation in `comp_relabel_swap` cannot be replaced by its inverse: in some dg
operad (`Perm`, with `x = y = e₀`) the left side is `e₁` and the inverse would give `e₂`. -/
theorem exists_dgOperad_comp_relabel_swap_ne_symm :
    ∃ (O : DGOperad.{0}) (x y : (O.ops 2).Total),
      O.comp (1 : Fin 2) (Total.map (O.relabel (Equiv.swap 0 1)) x) y ≠
        Total.map (O.relabel (finRotate 3).symm) (O.comp (0 : Fin 2) x y) := by
  refine ⟨permOperad, ι0 (Pi.single 0 1), ι0 (Pi.single 0 1), fun h => ?_⟩
  rw [permOperad_relabel_single, permOperad_comp_single, permOperad_comp_single,
    permOperad_relabel_single] at h
  exact absurd (ι0_single_one_inj h) (by decide)

/-- The slot moves with the relabelling in `comp_relabel_swap`: in some dg operad (`Perm`, with
`x = y = e₀`) inserting into the old slot `0` of `σ x` gives `e₂`, not `c (x ∘₀ y) = e₁`. -/
theorem exists_dgOperad_comp_relabel_swap_ne_slot :
    ∃ (O : DGOperad.{0}) (x y : (O.ops 2).Total),
      O.comp (0 : Fin 2) (Total.map (O.relabel (Equiv.swap 0 1)) x) y ≠
        Total.map (O.relabel (finRotate 3)) (O.comp (0 : Fin 2) x y) := by
  refine ⟨permOperad, ι0 (Pi.single 0 1), ι0 (Pi.single 0 1), fun h => ?_⟩
  rw [permOperad_relabel_single, permOperad_comp_single, permOperad_comp_single,
    permOperad_relabel_single] at h
  exact absurd (ι0_single_one_inj h) (by decide)

/-- `Perm` has no augmentation over `Com` that is a quasi-isomorphism. An invariant augmentation
takes the same value on `e₀` and on `e₁ = (0 1) e₀` in `Perm(2)`, so the cocycle `e₀ - e₁` has
augmentation `0`, and it is not a boundary. -/
theorem isEmpty_augmentation_permOperad : IsEmpty permOperad.Augmentation := by
  refine ⟨fun ε => ?_⟩
  let x : (permOperad.ops 2).X 0 := ⟨Pi.single 0 1 - Pi.single 1 1, by simp [deg0]⟩
  have hx : DirectSum.of (fun k => (permOperad.ops 2).X k) 0 x =
      ι0 (Pi.single 0 1) - ι0 (Pi.single 1 1) :=
    tot_ext (by rw [πR_of, map_sub, πR_ι0, πR_ι0])
  have hrel := ε.aug_relabel (Equiv.swap (0 : Fin 2) 1) (ι0 (Pi.single 0 1))
  rw [permOperad_relabel_single, Equiv.swap_apply_left] at hrel
  obtain ⟨y, hy⟩ := ε.exact 0 x rfl (by rw [hx, map_sub, hrel, sub_self])
  have h0 : (0 : (permOperad.ops 2).X 0) = x := hy
  have h1 : (0 : ℤ) = (Pi.single 0 1 - Pi.single 1 1 : Fin 2 → ℤ) 0 :=
    congrArg (fun v : (permOperad.ops 2).X 0 => (v : deg0 (Fin 2 → ℤ) 0).1 0) h0
  simp at h1

/-- `Perm` is not an E∞ operad: it has no quasi-isomorphic augmentation over `Com`. -/
theorem permOperad_not_isEInfinity : ¬ permOperad.IsEInfinity :=
  fun h => isEmpty_augmentation_permOperad.false h.2.2.some

end Perm

end CommutativeSanity

namespace CommutativeSanity

section GradedAmbient

variable {ι : Type} (deg : ι → ℤ)

/-- The vectors of `ℤ^ι` supported on the indices of degree `k`. -/
def gdeg (k : ℤ) : Submodule ℤ (ι → ℤ) where
  carrier := {v | ∀ j, deg j ≠ k → v j = 0}
  add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hv j hj => by simp [hv j hj]

variable {deg}

theorem single_mem_gdeg [DecidableEq ι] (j : ι) (u : ℤ) : Pi.single j u ∈ gdeg deg (deg j) := by
  intro j' hj'
  show (Pi.single j u : ι → ℤ) j' = 0
  rw [Pi.single_eq_of_ne]
  exact fun h => hj' (congrArg deg h)

theorem single_coord_mem_gdeg [DecidableEq ι] {k : ℤ} {v : ι → ℤ} (hv : v ∈ gdeg deg k) (j : ι) :
    Pi.single j (v j) ∈ gdeg deg k := by
  intro j' hj'
  by_cases h : j' = j
  · subst h
    rw [hv j' hj', Pi.single_zero]
    rfl
  · show (Pi.single j (v j) : ι → ℤ) j' = 0
    rw [Pi.single_eq_of_ne h]

variable (deg) in
/-- A differential on the ambient `ℤ^ι`: additive, raising the degree by one, of square zero. -/
structure GDiff where
  /-- The differential. -/
  D : (ι → ℤ) →ₗ[ℤ] (ι → ℤ)
  mem (k : ℤ) (v : ι → ℤ) (hv : v ∈ gdeg deg k) : D v ∈ gdeg deg (k + 1)
  sq (v : ι → ℤ) : D (D v) = 0

/-- The cochain complex with `Cᵏ` the vectors supported in degree `k`. -/
def gComplex (δ : GDiff deg) : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X k := ModuleCat.of ℤ (gdeg deg k)
  d i j := if h : i + 1 = j then
    ModuleCat.ofHom (δ.D.restrict (p := gdeg deg i) (q := gdeg deg j) fun v hv => h ▸ δ.mem i v hv)
    else 0
  shape i j h := dif_neg h
  d_comp_d' i j k hij hjk := by
    subst hij hjk
    rw [dif_pos rfl, dif_pos rfl]
    exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (δ.sq _))

variable (δ : GDiff deg)

/-- The value in `ℤ^ι` of an element of the total group. -/
def πG : Total (gComplex δ) →+ (ι → ℤ) :=
  DirectSum.toAddMonoid fun k => (gdeg deg k).subtype.toAddMonoidHom

/-- The inclusion of the degree `k` part in the total group. -/
def gOf (k : ℤ) : gdeg deg k →+ Total (gComplex δ) :=
  DirectSum.of (fun k => (gComplex δ).X k) k

theorem πG_of (k : ℤ) (v : gdeg deg k) : πG δ (gOf δ k v) = v.1 :=
  DirectSum.toAddMonoid_of _ _ _

theorem πG_d (t : Total (gComplex δ)) : πG δ (Total.d (gComplex δ) t) = δ.D (πG δ t) := by
  induction t using DirectSum.induction_on with
  | zero => simp
  | of k v =>
    simp only [Total.d, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply,
      LinearMap.toAddMonoidHom_coe]
    refine (πG_of δ (k + 1) _).trans ?_
    rw [show πG δ (DirectSum.of (fun k => (gComplex δ).X k) k v) = (v : gdeg deg k).1 from
      πG_of δ k v]
    simp only [gComplex, dite_true]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

variable [DecidableEq ι]

theorem gOf_single_eq (k : ℤ) (j : ι) (u : ℤ) (hu : deg j ≠ k → u = 0)
    (h1 : Pi.single j u ∈ gdeg deg (deg j)) (h2 : Pi.single j u ∈ gdeg deg k) :
    gOf δ (deg j) ⟨Pi.single j u, h1⟩ = gOf δ k ⟨Pi.single j u, h2⟩ := by
  by_cases h : deg j = k
  · subst h
    rfl
  · obtain rfl := hu h
    have e1 : (⟨Pi.single j 0, h1⟩ : gdeg deg (deg j)) = 0 := Subtype.ext (Pi.single_zero j)
    have e2 : (⟨Pi.single j 0, h2⟩ : gdeg deg k) = 0 := Subtype.ext (Pi.single_zero j)
    rw [e1, e2, map_zero, map_zero]

variable [Fintype ι]

/-- A vector of `ℤ^ι` as an element of the total group: its coordinates in their degrees. -/
def ιG : (ι → ℤ) →+ Total (gComplex δ) :=
  ∑ j, (gOf δ (deg j)).comp
    (AddMonoidHom.mk' (fun v => (⟨Pi.single j (v j), single_mem_gdeg j (v j)⟩ : gdeg deg (deg j)))
      (fun v w => Subtype.ext (by
        show (Pi.single j ((v + w) j) : ι → ℤ) = Pi.single j (v j) + Pi.single j (w j)
        exact Pi.single_add (f := fun _ => ℤ) j (v j) (w j))))

theorem ιG_apply (v : ι → ℤ) :
    ιG δ v = ∑ j, gOf δ (deg j) ⟨Pi.single j (v j), single_mem_gdeg j (v j)⟩ := by
  rw [ιG, AddMonoidHom.finsetSum_apply]
  rfl

theorem πG_ιG (v : ι → ℤ) : πG δ (ιG δ v) = v := by
  rw [ιG_apply, map_sum]
  simp only [πG_of]
  exact Finset.univ_sum_single v

theorem ιG_of (k : ℤ) (v : gdeg deg k) : ιG δ v.1 = gOf δ k v := by
  rw [ιG_apply, Finset.sum_congr rfl fun j _ => gOf_single_eq δ k j (v.1 j) (v.2 j)
    (single_mem_gdeg j _) (single_coord_mem_gdeg v.2 j), ← map_sum]
  congr 1
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Finset.univ_sum_single _

theorem ιG_πG (t : Total (gComplex δ)) : ιG δ (πG δ t) = t := by
  induction t using DirectSum.induction_on with
  | zero => simp
  | of k v => exact (congrArg (ιG δ) (πG_of δ k v)).trans (ιG_of δ k v)
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- An element of the total group is determined by its value in `ℤ^ι`. -/
theorem πG_injective : Function.Injective (πG δ) :=
  fun s t h => (ιG_πG δ s).symm.trans ((congrArg (ιG δ) h).trans (ιG_πG δ t))

end GradedAmbient

section OddAlgebra

/-- The degrees of the basis `b, a, b', p, q` of the ambient `ℤ⁵`. -/
def deg5 : Fin 5 → ℤ := ![0, 1, 1, 1, 2]

/-- The differential `b ↦ b'`, `p ↦ q` of the ambient `ℤ⁵`. -/
def diff5 : GDiff deg5 where
  D :=
    { toFun := fun v => ![0, 0, v 0, 0, v 3]
      map_add' := fun v w => by
        ext j
        fin_cases j <;> simp
      map_smul' := fun n v => by
        ext j
        fin_cases j <;> simp }
  mem k v hv := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · exact hv 0 fun h => hj (by simp [deg5] at h ⊢; omega)
    · rfl
    · exact hv 3 fun h => hj (by simp [deg5] at h ⊢; omega)
  sq v := by
    ext j
    fin_cases j <;> rfl

/-- The product `μ(u, v) = v_a (u_b p + u_{b'} q)` on the ambient `ℤ⁵`: `b a = p`, `b' a = q`. -/
def mu5 (u v : Fin 5 → ℤ) : Fin 5 → ℤ := ![0, 0, 0, u 0 * v 1, u 2 * v 1]

/-- The product with the factors exchanged and the Koszul sign: `a b = p`, `a b' = -q`. -/
def muT5 (u v : Fin 5 → ℤ) : Fin 5 → ℤ := ![0, 0, 0, u 1 * v 0, -(u 1 * v 2)]

/-- The operation of `x ∈ Perm(n)` on the ambient `ℤ⁵`, a multilinear map: `x₀` times the
identity for `n = 1`, `x₀ μ + x₁ μ^τ` for `n = 2`, zero in the other arities. -/
def act5 : (n : ℕ) → (Fin n → ℤ) → MultilinearMap ℤ (fun _ : Fin n => Fin 5 → ℤ) (Fin 5 → ℤ)
  | 1, x =>
    { toFun := fun c => x 0 • c 0
      map_update_add' := by
        intro _ c i u v
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp
      map_update_smul' := by
        intro _ c i r u
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp only [Function.update_self]
        exact smul_comm _ _ _ }
  | 2, x =>
    { toFun := fun c => x 0 • mu5 (c 0) (c 1) + x 1 • muT5 (c 0) (c 1)
      map_update_add' := by
        intro _ c i u v
        fin_cases i <;> (ext j; fin_cases j <;> simp [mu5, muT5] <;> ring)
      map_update_smul' := by
        intro _ c i r u
        fin_cases i <;> (ext j; fin_cases j <;> simp [mu5, muT5] <;> ring) }
  | _, _ => 0

theorem act5_zero_arity (x : Fin 0 → ℤ) : act5 0 x = 0 := rfl

theorem act5_one (x : Fin 1 → ℤ) (c : Fin 1 → Fin 5 → ℤ) : act5 1 x c = x 0 • c 0 := rfl

theorem act5_two (x : Fin 2 → ℤ) (c : Fin 2 → Fin 5 → ℤ) :
    act5 2 x c = x 0 • mu5 (c 0) (c 1) + x 1 • muT5 (c 0) (c 1) := rfl

theorem act5_of_three_le {n : ℕ} (h : 3 ≤ n) (x : Fin n → ℤ) : act5 n x = 0 := by
  match n, h with
  | n + 3, _ => rfl

theorem act5_add {n : ℕ} (x y : Fin n → ℤ) : act5 n (x + y) = act5 n x + act5 n y := by
  match n with
  | 0 => simp [act5_zero_arity]
  | 1 =>
    ext c j
    simp [act5_one, add_mul]
  | 2 =>
    ext c j
    simp only [act5_two, add_apply, Pi.add_apply]
    fin_cases j <;> simp [mu5, muT5] <;> ring
  | n + 3 => simp [act5_of_three_le]

theorem act5_fun_zero (n : ℕ) : act5 n 0 = 0 := by
  have h := act5_add (n := n) 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem mono_sign {k k' : ℤ} {u v : Fin 5 → ℤ} (hu : u ∈ gdeg deg5 k) (hv : v ∈ gdeg deg5 k')
    (j j' : Fin 5) : u j * v j' = 0 ∨ (k = deg5 j ∧ k' = deg5 j') := by
  by_cases h : deg5 j = k
  · by_cases h' : deg5 j' = k'
    · exact .inr ⟨h.symm, h'.symm⟩
    · exact .inl (by rw [hv j' h', mul_zero])
  · exact .inl (by rw [hu j h, zero_mul])

theorem deg5_val : deg5 0 = 0 ∧ deg5 1 = 1 ∧ deg5 2 = 1 ∧ deg5 3 = 1 ∧ deg5 4 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The operations preserve the degree: homogeneous inputs give a homogeneous value. -/
theorem act5_mem {n : ℕ} (x : Fin n → ℤ) (k : Fin n → ℤ) (u : Fin n → Fin 5 → ℤ)
    (hu : ∀ p, u p ∈ gdeg deg5 (k p)) : act5 n x u ∈ gdeg deg5 (∑ p, k p) := by
  match n with
  | 0 => exact Submodule.zero_mem _
  | 1 =>
    rw [Fin.sum_univ_one]
    exact Submodule.smul_mem _ _ (hu 0)
  | 2 =>
    rw [Fin.sum_univ_two]
    obtain ⟨d0, d1, d2, d3, d4⟩ := deg5_val
    intro j hj
    rw [act5_two]
    fin_cases j
    · simp [mu5, muT5]
    · simp [mu5, muT5]
    · simp [mu5, muT5]
    · rcases mono_sign (hu 0) (hu 1) 0 1 with h | ⟨h, h'⟩ <;>
        rcases mono_sign (hu 0) (hu 1) 1 0 with g | ⟨g, g'⟩ <;>
        first
          | (simp [mu5, muT5, h, g]; done)
          | (exfalso; apply hj; simp only [Fin.reduceFinMk] at *; omega)
    · rcases mono_sign (hu 0) (hu 1) 2 1 with h | ⟨h, h'⟩ <;>
        rcases mono_sign (hu 0) (hu 1) 1 2 with g | ⟨g, g'⟩ <;>
        first
          | (simp [mu5, muT5, h, g]; done)
          | (exfalso; apply hj; simp only [Fin.reduceFinMk] at *; omega)
  | n + 3 =>
    rw [act5_of_three_le (by omega)]
    exact Submodule.zero_mem _

theorem filter_lt_zero_fin_two : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide

theorem filter_lt_one_fin_two : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide

/-- The graded Leibniz rule of the operations on the ambient `ℤ⁵`: the differential passes the
inputs before the `p`-th one with the sign of their total degree. -/
theorem act5_leibniz {n : ℕ} (x : Fin n → ℤ) (k : Fin n → ℤ) (u : Fin n → Fin 5 → ℤ)
    (hu : ∀ p, u p ∈ gdeg deg5 (k p)) :
    diff5.D (act5 n x u) = ∑ p, ((∑ q ∈ Finset.univ.filter (· < p), k q).negOnePow : ℤ) •
      act5 n x (Function.update u p (diff5.D (u p))) := by
  match n with
  | 0 => simp [act5_zero_arity]
  | 1 =>
    rw [Fin.sum_univ_one, act5_one, act5_one, Function.update_self, map_smul]
    simp
  | 2 =>
    obtain ⟨d0, d1, d2, d3, d4⟩ := deg5_val
    rw [Fin.sum_univ_two, filter_lt_zero_fin_two, filter_lt_one_fin_two, Finset.sum_empty,
      Finset.sum_singleton, Int.negOnePow_zero, Units.val_one, one_smul, act5_two, act5_two,
      act5_two]
    ext j
    fin_cases j
    · simp [diff5, mu5, muT5]
    · simp [diff5, mu5, muT5]
    · simp [diff5, mu5, muT5]
    · simp [diff5, mu5, muT5]
    · rcases mono_sign (hu 0) (hu 1) 1 0 with h | ⟨h, h'⟩
      · rcases mul_eq_zero.1 h with h | h <;> simp [diff5, mu5, muT5, h]
      · simp [diff5, mu5, muT5, h, d1]
  | n + 3 => simp [act5_of_three_le]

theorem koszulSign_swap_fin_two (k : Fin 2 → ℤ) :
    (Equiv.swap (0 : Fin 2) 1).koszulSign k = Int.negOnePow (k 1 * k 0) := by
  simp [Equiv.Perm.koszulSign, Fin.sum_univ_two]

theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ
  decide

/-- Equivariance of the operations on the ambient `ℤ⁵`, with the Koszul sign of the inputs. -/
theorem act5_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ) (k : Fin n → ℤ)
    (u : Fin n → Fin 5 → ℤ) (hu : ∀ p, u p ∈ gdeg deg5 (k p)) :
    act5 n (permRelabel σ x) u = (σ.koszulSign k : ℤ) • act5 n x (fun p => u (σ p)) := by
  match n with
  | 0 => simp [act5_zero_arity]
  | 1 =>
    obtain rfl : σ = 1 := Subsingleton.elim _ _
    rw [Equiv.Perm.koszulSign_one, Units.val_one, one_smul]
    rfl
  | 2 =>
    obtain ⟨d0, d1, d2, d3, d4⟩ := deg5_val
    rcases perm_fin_two σ with rfl | rfl
    · rw [Equiv.Perm.koszulSign_one, Units.val_one, one_smul]
      rfl
    · rw [koszulSign_swap_fin_two, act5_two, act5_two]
      have e0 : permRelabel (Equiv.swap (0 : Fin 2) 1) x 0 = x 1 := rfl
      have e1 : permRelabel (Equiv.swap (0 : Fin 2) 1) x 1 = x 0 := rfl
      rw [e0, e1, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ext j
      fin_cases j
      · simp [mu5, muT5]
      · simp [mu5, muT5]
      · simp [mu5, muT5]
      · rcases mono_sign (hu 0) (hu 1) 0 1 with h | ⟨h, h'⟩ <;>
          rcases mono_sign (hu 0) (hu 1) 1 0 with g | ⟨g, g'⟩
        · rcases mul_eq_zero.1 h with h | h <;> rcases mul_eq_zero.1 g with g | g <;>
            simp [mu5, muT5, h, g]
        · rcases mul_eq_zero.1 h with h | h <;> simp [mu5, muT5, h, g, g', d0, d1, mul_comm]
        · rcases mul_eq_zero.1 g with g | g <;> simp [mu5, muT5, h, h', g, d0, d1, mul_comm]
        · exfalso
          omega
      · rcases mono_sign (hu 0) (hu 1) 2 1 with h | ⟨h, h'⟩ <;>
          rcases mono_sign (hu 0) (hu 1) 1 2 with g | ⟨g, g'⟩
        · rcases mul_eq_zero.1 h with h | h <;> rcases mul_eq_zero.1 g with g | g <;>
            simp [mu5, muT5, h, g]
        · rcases mul_eq_zero.1 h with h | h <;> simp [mu5, muT5, h, g, g', d1, d2, mul_comm]
        · rcases mul_eq_zero.1 g with g | g <;> simp [mu5, muT5, h, h', g, d1, d2, mul_comm]
        · simp [mu5, muT5, h, h', d1, d2]
          ring
  | n + 3 => simp [act5_of_three_le]

theorem act5_smul {n : ℕ} (r : ℤ) (x : Fin n → ℤ) : act5 n (r • x) = r • act5 n x :=
  map_zsmul (AddMonoidHom.mk' (act5 n) act5_add) r x

/-- Renumbering the inputs along an equality of arities. -/
theorem act5_cast {n n' : ℕ} (h : n = n') (x : Fin n → ℤ) (u : Fin n' → Fin 5 → ℤ) :
    act5 n' (permRelabel (finCongr h) x) u = act5 n x (fun p => u (finCongr h p)) := by
  subst h
  rfl

/-- The values of the operations of arity other than one have no component along `b`, `a`,
`b'`: they are multiples of the products `p` and `q`. -/
theorem act5_low {l : ℕ} (hl : l ≠ 1) (y : Fin l → ℤ) (c : Fin l → Fin 5 → ℤ) :
    act5 l y c 0 = 0 ∧ act5 l y c 1 = 0 ∧ act5 l y c 2 = 0 := by
  match l, hl with
  | 0, _ => exact ⟨rfl, rfl, rfl⟩
  | 2, _ =>
    rw [act5_two]
    simp [mu5, muT5]
  | n + 3, _ =>
    rw [act5_of_three_le (by omega)]
    exact ⟨rfl, rfl, rfl⟩

theorem fin_fun_one_eq (x : Fin 1 → ℤ) : x = x 0 • Pi.single 0 1 := by
  ext r
  obtain rfl : r = 0 := Subsingleton.elim _ _
  simp

/-- The operations are compatible with the insertions of `Perm`: inserting `y` in the slot `i`
of `x` and then operating is operating with `y` on the inputs of its block and then with `x`. -/
theorem act5_comp {m l : ℕ} (i : Fin m) (x : Fin m → ℤ) (y : Fin l → ℤ)
    (u : Fin (m + l - 1) → Fin 5 → ℤ) :
    act5 (m + l - 1) (permComp i x y) u = act5 m x (fun j => if h : j = i then
        act5 l y (fun r => u (Fin.insertPos l i (.inr r)))
      else u (Fin.insertPos l i (.inl ⟨j, h⟩))) := by
  have hi := i.2
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl : m = 1 := by omega
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h : l = 1 + l - 1 := by omega
    rw [fin_fun_one_eq x, map_zsmul, AddMonoidHom.smul_apply, permComp_unit_left y h, act5_smul,
      act5_smul, smul_apply, smul_apply, act5_cast h, act5_one]
    simp only [Pi.single_eq_same, one_smul, dite_true]
    congr 2
    funext r
    congr 1
    exact Fin.ext (by simp [Fin.insertPos])
  · by_cases hl : l = 1
    · subst hl
      have h : m = m + 1 - 1 := rfl
      rw [fin_fun_one_eq y, map_zsmul, permComp_unit_right i x h, act5_smul,
        smul_apply, act5_cast h]
      have hf : (fun j => if h' : j = i then
            act5 1 (y 0 • Pi.single 0 1) (fun r => u (Fin.insertPos 1 i (.inr r)))
          else u (Fin.insertPos 1 i (.inl ⟨j, h'⟩))) =
          Function.update (fun p => u (finCongr h p)) i (y 0 • u (finCongr h i)) := by
        funext j
        by_cases hj : j = i
        · subst hj
          rw [dif_pos rfl, Function.update_self, act5_one]
          simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          congr 2
        · rw [dif_neg hj, Function.update_of_ne hj]
          congr 1
          refine Fin.ext ?_
          have hj' : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
          simp only [Fin.insertPos, finCongr_apply, Fin.val_cast]
          split_ifs <;> simp
      rw [hf, MultilinearMap.map_update_smul, Function.update_eq_self]
    · have hL : act5 (m + l - 1) (permComp i x y) = 0 := by
        rcases Nat.eq_zero_or_pos l with rfl | hl0
        · rw [show y = 0 from Subsingleton.elim _ _, map_zero, act5_fun_zero]
        · exact act5_of_three_le (by omega) _
      rw [hL, zero_apply]
      symm
      rcases Nat.lt_or_ge m 3 with hm3 | hm3
      · obtain rfl : m = 2 := by omega
        obtain ⟨W, hW0, hW1, hW2, hW⟩ : ∃ W : Fin 5 → ℤ, W 0 = 0 ∧ W 1 = 0 ∧ W 2 = 0 ∧
            act5 l y (fun r => u (Fin.insertPos l i (.inr r))) = W :=
          ⟨_, (act5_low hl y _).1, (act5_low hl y _).2.1, (act5_low hl y _).2.2, rfl⟩
        rw [hW, act5_two]
        rcases (Fin.forall_fin_two (p := fun i : Fin 2 => i = 0 ∨ i = 1)).2 ⟨.inl rfl, .inr rfl⟩ i
          with rfl | rfl
        · ext j
          fin_cases j <;> simp [mu5, muT5, hW0, hW1, hW2]
        · ext j
          fin_cases j <;> simp [mu5, muT5, hW0, hW1, hW2]
      · rw [act5_of_three_le hm3, zero_apply]

/-- The graded complex `ℤ b ⊕ (ℤ a ⊕ ℤ b' ⊕ ℤ p) ⊕ ℤ q` in degrees `0`, `1`, `2`, with
`d b = b'` and `d p = q`. -/
abbrev oddComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ := gComplex diff5

/-- The action of `Perm` on `oddComplex`: the operations of the ambient `ℤ⁵` on the values. -/
def oddAct (n : ℕ) : (permOperad.ops n).Total →+
    MultilinearMap ℤ (fun _ : Fin n => Total oddComplex) (Total oddComplex) :=
  AddMonoidHom.mk' (fun x => (ιG diff5).toIntLinearMap.compMultilinearMap
      ((act5 n (πR x)).compLinearMap fun _ => (πG diff5).toIntLinearMap))
    (fun x y => MultilinearMap.ext fun c => by
      simp [act5_add])

theorem πG_oddAct {n : ℕ} (x : (permOperad.ops n).Total) (c : Fin n → Total oddComplex) :
    πG diff5 (oddAct n x c) = act5 n (πR x) (fun p => πG diff5 (c p)) :=
  πG_ιG diff5 _

theorem πG_of_mem (k : ℤ) (v : oddComplex.X k) :
    πG diff5 (DirectSum.of (fun k => oddComplex.X k) k v) ∈ gdeg deg5 k := by
  rw [show πG diff5 (DirectSum.of (fun k => oddComplex.X k) k v) = (v : gdeg deg5 k).1 from
    πG_of diff5 k v]
  exact (v : gdeg deg5 k).2

/-- A graded algebra over `Perm` with odd elements and a non-zero differential: on
`ℤ b ⊕ (ℤ a ⊕ ℤ b' ⊕ ℤ p) ⊕ ℤ q`, with `d b = b'`, `d p = q`, the binary operation `e₀` is the
product with `b a = p`, `b' a = q` (all other products of basis elements zero) and `e₁` is the
product of the exchanged factors with the Koszul sign. -/
def oddPermAlgebra : permOperad.Algebra where
  C := oddComplex
  act {n} := oddAct n
  act_of := by
    intro n a x k c
    by_cases ha : a = 0
    · subst ha
      rw [zero_add]
      have hmem : act5 n (πR (DirectSum.of (fun k => (permOperad.ops n).X k) 0 x))
          (fun p => πG diff5 (DirectSum.of (fun k => oddComplex.X k) (k p) (c p))) ∈
          gdeg deg5 (∑ p, k p) := act5_mem _ k _ fun p => πG_of_mem (k p) (c p)
      refine ⟨⟨_, hmem⟩, πG_injective diff5 ?_⟩
      rw [πG_oddAct]
      exact (πG_of diff5 _ ⟨_, hmem⟩).symm
    · refine ⟨0, ?_⟩
      rw [show x = 0 from Subtype.ext (val_eq_zero ha x)]
      simp
  d_act := by
    intro n a x k c
    rw [total_d, map_zero, zero_apply, zero_add]
    by_cases ha : a = 0
    · subst ha
      refine πG_injective diff5 ?_
      rw [Int.negOnePow_zero, Units.val_one, one_smul, πG_d, πG_oddAct, map_sum]
      simp only [map_zsmul, πG_oddAct, Function.apply_update (fun _ => πG diff5), πG_d]
      exact act5_leibniz _ k _ fun p => πG_of_mem (k p) (c p)
    · rw [show x = 0 from Subtype.ext (val_eq_zero ha x)]
      simp
  act_unit := by
    intro c
    refine πG_injective diff5 ?_
    rw [πG_oddAct, act5_one, πR_of]
    show (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) 0 • _ = _
    rw [Pi.single_eq_same, one_smul]
  act_relabel := by
    intro n σ x k c
    refine πG_injective diff5 ?_
    rw [map_zsmul, πG_oddAct, πG_oddAct, πR_r0Map]
    exact act5_relabel σ _ k _ fun p => πG_of_mem (k p) (c p)
  act_comp := by
    intro m l i x b y k c
    by_cases hb : b = 0
    · subst hb
      refine πG_injective diff5 ?_
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, πG_oddAct, πG_oddAct]
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply, πR_ι0,
        apply_dite (πG diff5), πG_oddAct]
      exact act5_comp i _ _ _
    · rw [show y = 0 from Subtype.ext (val_eq_zero hb y), map_zero, map_zero, map_zero, zero_apply,
        MultilinearMap.map_coord_zero _ i (by rw [dif_pos rfl, map_zero, zero_apply]), smul_zero]

/-- The basis elements `b, a, b', p, q` of `oddComplex`, in the total group. -/
def oddBasis (j : Fin 5) : Total oddComplex := ιG diff5 (Pi.single j 1)

theorem πG_oddBasis (j : Fin 5) : πG diff5 (oddBasis j) = Pi.single j 1 := πG_ιG diff5 _

/-- In the example the operation `x = x₀ e₀ + x₁ e₁` of arity two is `x₀` times the product plus
`x₁` times the product of the exchanged factors with the Koszul sign. -/
theorem πG_oddAct_two (x : (permOperad.ops 2).Total) (c : Fin 2 → Total oddComplex) :
    πG diff5 (oddAct 2 x c) = πR x 0 • mu5 (πG diff5 (c 0)) (πG diff5 (c 1)) +
      πR x 1 • muT5 (πG diff5 (c 0)) (πG diff5 (c 1)) :=
  (πG_oddAct x c).trans (act5_two _ _)

/-- The differential of the example: `d b = b'` and `d p = q`, and `a`, `b'`, `q` are cocycles. -/
theorem oddComplex_d_oddBasis :
    Total.d oddComplex (oddBasis 0) = oddBasis 2 ∧ Total.d oddComplex (oddBasis 3) = oddBasis 4 ∧
      Total.d oddComplex (oddBasis 1) = 0 ∧ Total.d oddComplex (oddBasis 2) = 0 ∧
      Total.d oddComplex (oddBasis 4) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine πG_injective diff5 ?_ <;>
    simp only [πG_d, πG_oddBasis, map_zero] <;> ext j <;> fin_cases j <;> simp [diff5]

/-- A value of a binary operation of the example is determined in the ambient `ℤ⁵`. -/
theorem oddAct_two_eq (x : (permOperad.ops 2).Total) (c : Fin 2 → Total oddComplex)
    (t : Total oddComplex) (h : πR x 0 • mu5 (πG diff5 (c 0)) (πG diff5 (c 1)) +
      πR x 1 • muT5 (πG diff5 (c 0)) (πG diff5 (c 1)) = πG diff5 t) : oddAct 2 x c = t :=
  πG_injective diff5 ((πG_oddAct_two x c).trans h)

/-- The products of the example: `e₀` multiplies, `θ(e₀)(b, a) = p` and `θ(e₀)(b', a) = q`, with
the factors in this order only: `θ(e₀)(a, b) = 0`. -/
theorem oddPermAlgebra_act_e₀ :
    oddPermAlgebra.act (ι0 (Pi.single 0 1)) ![oddBasis 0, oddBasis 1] = oddBasis 3 ∧
      oddPermAlgebra.act (ι0 (Pi.single 0 1)) ![oddBasis 2, oddBasis 1] = oddBasis 4 ∧
      oddPermAlgebra.act (ι0 (Pi.single 0 1)) ![oddBasis 1, oddBasis 0] = 0 := by
  show oddAct 2 (ι0 (Pi.single 0 1)) ![oddBasis 0, oddBasis 1] = oddBasis 3 ∧
    oddAct 2 (ι0 (Pi.single 0 1)) ![oddBasis 2, oddBasis 1] = oddBasis 4 ∧
    oddAct 2 (ι0 (Pi.single 0 1)) ![oddBasis 1, oddBasis 0] = 0
  refine ⟨oddAct_two_eq _ _ _ ?_, oddAct_two_eq _ _ _ ?_, oddAct_two_eq _ _ _ ?_⟩ <;>
    simp only [πR_ι0, Matrix.cons_val_zero, Matrix.cons_val_one, πG_oddBasis, map_zero] <;>
    ext j <;> fin_cases j <;> simp [mu5, muT5]

/-- The operation `e₁` of the example multiplies the exchanged factors with the Koszul sign of
the exchange: `θ(e₁)(a, b) = b a = p` for the even `b`, and `θ(e₁)(a, b') = -b' a = -q` for the
two odd elements `a`, `b'`. -/
theorem oddPermAlgebra_act_e₁ :
    oddPermAlgebra.act (ι0 (Pi.single 1 1)) ![oddBasis 1, oddBasis 0] = oddBasis 3 ∧
      oddPermAlgebra.act (ι0 (Pi.single 1 1)) ![oddBasis 1, oddBasis 2] = -oddBasis 4 := by
  show oddAct 2 (ι0 (Pi.single 1 1)) ![oddBasis 1, oddBasis 0] = oddBasis 3 ∧
    oddAct 2 (ι0 (Pi.single 1 1)) ![oddBasis 1, oddBasis 2] = -oddBasis 4
  refine ⟨oddAct_two_eq _ _ _ ?_, oddAct_two_eq _ _ _ ?_⟩ <;>
    simp only [πR_ι0, Matrix.cons_val_zero, Matrix.cons_val_one, πG_oddBasis, map_neg] <;>
    ext j <;> fin_cases j <;> simp [mu5, muT5]

/-- The Leibniz rule of an algebra for a binary cocycle `m` of degree `0`: the operation `θ(m)`
is a product with `d(u v) = (du) v + (-1)^{|u|} u (dv)`. -/
theorem algebra_d_act_two {O : DGOperad.{u}} (A : O.Algebra) (m : (O.ops 2).X 0)
    (hm : Total.d (O.ops 2) (.of _ 0 m) = 0) (k₀ k₁ : ℤ) (u : A.C.X k₀) (v : A.C.X k₁) :
    Total.d A.C (A.act (.of _ 0 m) ![.of _ k₀ u, .of _ k₁ v]) =
      A.act (.of _ 0 m) ![Total.d A.C (.of _ k₀ u), .of _ k₁ v] +
        (k₀.negOnePow : ℤ) • A.act (.of _ 0 m) ![.of _ k₀ u, Total.d A.C (.of _ k₁ v)] := by
  let c : ∀ p : Fin 2, A.C.X ((![k₀, k₁] : Fin 2 → ℤ) p) :=
    Fin.cases u (fun j => Fin.cases v (fun q => q.elim0) j)
  have hf : (fun p => DirectSum.of (fun k => A.C.X k) ((![k₀, k₁] : Fin 2 → ℤ) p) (c p)) =
      ![DirectSum.of (fun k => A.C.X k) k₀ u, DirectSum.of (fun k => A.C.X k) k₁ v] := by
    funext p
    fin_cases p <;> rfl
  have e0 (a b z : A.C.Total) : Function.update ![a, b] 0 z = ![z, b] := by
    funext p
    fin_cases p <;> simp
  have e1 (a b z : A.C.Total) : Function.update ![a, b] 1 z = ![a, z] := by
    funext p
    fin_cases p <;> simp
  have key := A.d_act 0 m ![k₀, k₁] c
  rw [hf, hm, map_zero, zero_apply, zero_add, Int.negOnePow_zero, Units.val_one, one_smul,
    Fin.sum_univ_two, filter_lt_zero_fin_two, filter_lt_one_fin_two, Finset.sum_empty,
    Finset.sum_singleton, Int.negOnePow_zero, Units.val_one, one_smul, e0, e1] at key
  exact key

/-- The sign in the Leibniz rule of an algebra comes from the inputs BEFORE the one that is
differentiated. In some algebra over a dg operad (the example over `Perm`, with `x = e₀`,
`s = b` even and `t = a` an odd cocycle) a binary cocycle `x` of degree `0` has
`d(θ(x)(s, t)) = θ(x)(ds, t)`, without sign although the odd `t` stands after the differentiated
input, and twice this element is not zero: the sign `(-1)^{|t|}` of the inputs after the
differentiated one would be wrong there. -/
theorem exists_algebra_leibniz_sign :
    ∃ (O : DGOperad.{0}) (A : O.Algebra) (m : (O.ops 2).X 0) (u : A.C.X 0) (v : A.C.X 1)
      (x : (O.ops 2).Total) (s t : A.C.Total), x = .of _ 0 m ∧ s = .of _ 0 u ∧ t = .of _ 1 v ∧
      Total.d _ x = 0 ∧ Total.d A.C t = 0 ∧
      Total.d A.C (A.act x ![s, t]) = A.act x ![Total.d A.C s, t] ∧
      2 • Total.d A.C (A.act x ![s, t]) ≠ 0 := by
  have hm : (Pi.single 0 1 : Fin 2 → ℤ) ∈ deg0 (Fin 2 → ℤ) 0 := by simp [deg0]
  let m : (permOperad.ops 2).X 0 := ⟨Pi.single 0 1, hm⟩
  let u : oddComplex.X 0 := ⟨Pi.single 0 1, single_mem_gdeg (deg := deg5) 0 1⟩
  let v : oddComplex.X 1 := ⟨Pi.single 1 1, single_mem_gdeg (deg := deg5) 1 1⟩
  have hu : πG diff5 (DirectSum.of (fun k => oddComplex.X k) 0 u) = Pi.single 0 1 :=
    πG_of diff5 0 u
  have hv : πG diff5 (DirectSum.of (fun k => oddComplex.X k) 1 v) = Pi.single 1 1 :=
    πG_of diff5 1 v
  have hx : πR (DirectSum.of (fun k => (permOperad.ops 2).X k) 0 m) = Pi.single 0 1 := πR_of 0 m
  have key (c : Fin 2 → Total oddComplex) :
      πG diff5 (oddAct 2 (DirectSum.of (fun k => (permOperad.ops 2).X k) 0 m) c) =
        mu5 (πG diff5 (c 0)) (πG diff5 (c 1)) := by
    rw [πG_oddAct_two, hx]
    simp
  have h0 : Total.d oddComplex (DirectSum.of (fun k => oddComplex.X k) 1 v) = 0 := by
    refine πG_injective diff5 ?_
    rw [πG_d, hv, map_zero]
    ext j
    fin_cases j <;> simp [diff5]
  have h1 : Total.d oddComplex (oddAct 2 (DirectSum.of (fun k => (permOperad.ops 2).X k) 0 m)
      ![DirectSum.of (fun k => oddComplex.X k) 0 u, DirectSum.of (fun k => oddComplex.X k) 1 v]) =
      oddAct 2 (DirectSum.of (fun k => (permOperad.ops 2).X k) 0 m)
        ![Total.d oddComplex (DirectSum.of (fun k => oddComplex.X k) 0 u),
          DirectSum.of (fun k => oddComplex.X k) 1 v] := by
    refine πG_injective diff5 ?_
    rw [πG_d, key, key]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, πG_d, hu, hv]
    ext j
    fin_cases j <;> simp [mu5, diff5]
  have h2 : 2 • Total.d oddComplex (oddAct 2 (DirectSum.of (fun k => (permOperad.ops 2).X k) 0 m)
      ![DirectSum.of (fun k => oddComplex.X k) 0 u,
        DirectSum.of (fun k => oddComplex.X k) 1 v]) ≠ 0 := by
    intro h
    have h4 := congrFun (congrArg (πG diff5) h) 4
    rw [map_nsmul, πG_d, key, map_zero] at h4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu, hv] at h4
    simp [mu5, diff5] at h4
  exact ⟨permOperad, oddPermAlgebra, m, u, v, _, _, _, rfl, rfl, rfl, total_d _, h0, h1, h2⟩

/-- Equivariance of an algebra on two odd inputs, for every dg operad: exchanging them costs the
Koszul sign `-1`, `θ(τ x)(u, v) = -θ(x)(v, u)` for the transposition `τ` of the two inputs. -/
theorem algebra_act_swap_odd {O : DGOperad.{u}} (A : O.Algebra) (x : (O.ops 2).Total)
    (u v : A.C.X 1) :
    A.act (Total.map (O.relabel (Equiv.swap 0 1)) x) ![.of _ 1 u, .of _ 1 v] =
      -A.act x ![.of _ 1 v, .of _ 1 u] := by
  have h := A.act_relabel (Equiv.swap (0 : Fin 2) 1) x ![1, 1]
    (Fin.cases u (fun j => Fin.cases v (fun q => q.elim0) j))
  rw [Equiv.Perm.koszulSign_swap_odd_odd, Units.val_neg, Units.val_one, neg_one_smul] at h
  have e1 : (fun p => DirectSum.of (fun k => A.C.X k) ((![1, 1] : Fin 2 → ℤ) p)
      ((Fin.cases u (fun j => Fin.cases v (fun q => q.elim0) j) :
        ∀ p : Fin 2, A.C.X ((![1, 1] : Fin 2 → ℤ) p)) p)) =
      ![DirectSum.of (fun k => A.C.X k) 1 u, DirectSum.of (fun k => A.C.X k) 1 v] := by
    funext p
    fin_cases p <;> rfl
  have e2 : (fun p => DirectSum.of (fun k => A.C.X k)
      ((![1, 1] : Fin 2 → ℤ) (Equiv.swap (0 : Fin 2) 1 p))
      ((Fin.cases u (fun j => Fin.cases v (fun q => q.elim0) j) :
        ∀ p : Fin 2, A.C.X ((![1, 1] : Fin 2 → ℤ) p)) (Equiv.swap (0 : Fin 2) 1 p))) =
      ![DirectSum.of (fun k => A.C.X k) 1 v, DirectSum.of (fun k => A.C.X k) 1 u] := by
    funext p
    fin_cases p <;> rfl
  rw [e1, e2] at h
  exact h

/-- The Koszul sign of the equivariance law is there: in some algebra over a dg operad (the
example over `Perm`, with `x = e₀`, `u = a` and `v = b'` both odd) the two sides
`θ(τ x)(u, v) = -θ(x)(v, u)` are not `2`-torsion, so the sign cannot be dropped. -/
theorem exists_algebra_act_swap_odd_ne :
    ∃ (O : DGOperad.{0}) (A : O.Algebra) (x : (O.ops 2).Total) (u v : A.C.X 1),
      A.act (Total.map (O.relabel (Equiv.swap 0 1)) x) ![.of _ 1 u, .of _ 1 v] =
        -A.act x ![.of _ 1 v, .of _ 1 u] ∧
      2 • A.act x ![.of _ 1 v, .of _ 1 u] ≠ 0 := by
  let u : oddComplex.X 1 := ⟨Pi.single 1 1, single_mem_gdeg (deg := deg5) 1 1⟩
  let v : oddComplex.X 1 := ⟨Pi.single 2 1, single_mem_gdeg (deg := deg5) 2 1⟩
  have hu : πG diff5 (DirectSum.of (fun k => oddComplex.X k) 1 u) = Pi.single 1 1 :=
    πG_of diff5 1 u
  have hv : πG diff5 (DirectSum.of (fun k => oddComplex.X k) 1 v) = Pi.single 2 1 :=
    πG_of diff5 1 v
  have h2 : 2 • oddAct 2 (ι0 (Pi.single 0 1)) ![DirectSum.of (fun k => oddComplex.X k) 1 v,
      DirectSum.of (fun k => oddComplex.X k) 1 u] ≠ 0 := by
    intro h
    have h4 := congrFun (congrArg (πG diff5) h) 4
    rw [map_nsmul, πG_oddAct_two, map_zero] at h4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu, hv, πR_ι0] at h4
    simp [mu5, muT5] at h4
  exact ⟨permOperad, oddPermAlgebra, ι0 (Pi.single 0 1), u, v,
    algebra_act_swap_odd oddPermAlgebra _ u v, h2⟩

end OddAlgebra

end CommutativeSanity

namespace CommutativeSanity

section Exterior

/-- The degrees of the basis `1, ξ, η, ξη` of the exterior algebra `Λ = Λ[ξ, η]`. -/
def deg4 : Fin 4 → ℤ := ![0, 1, 1, 2]

/-- The zero differential of `Λ`. -/
def diff4 : GDiff deg4 where
  D := 0
  mem _ _ _ := Submodule.zero_mem _
  sq _ := rfl

/-- The exterior algebra `Λ[ξ, η]` on two generators of degree `1`, with zero differential. -/
abbrev extComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ := gComplex diff4

/-- The product of `Λ[ξ, η]` in the basis `1, ξ, η, ξη`: `ξ η = ξη = -η ξ`, `ξ² = η² = 0`. -/
def mul4 : (Fin 4 → ℤ) →+ (Fin 4 → ℤ) →+ (Fin 4 → ℤ) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
      (fun b => ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 2 * b 0,
        a 0 * b 3 + a 3 * b 0 + a 1 * b 2 - a 2 * b 1])
      (fun b b' => by
        ext j
        fin_cases j <;> simp <;> ring))
    (fun a a' => AddMonoidHom.ext fun b => by
      ext j
      fin_cases j <;> simp <;> ring)

theorem mul4_apply (a b : Fin 4 → ℤ) :
    mul4 a b = ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 2 * b 0,
      a 0 * b 3 + a 3 * b 0 + a 1 * b 2 - a 2 * b 1] := rfl

theorem mul4_assoc (a b c : Fin 4 → ℤ) : mul4 (mul4 a b) c = mul4 a (mul4 b c) := by
  ext j
  fin_cases j <;> simp [mul4_apply] <;> ring

theorem mul4_one (a : Fin 4 → ℤ) : mul4 a (Pi.single 0 1) = a := by
  ext j
  fin_cases j <;> simp [mul4_apply]

theorem one_mul4 (a : Fin 4 → ℤ) : mul4 (Pi.single 0 1) a = a := by
  ext j
  fin_cases j <;> simp [mul4_apply]

/-- A homogeneous element of `Λ` is a multiple of `1`, a combination of `ξ` and `η`, or a multiple
of `ξη`. -/
theorem gdeg4_cases {k : ℤ} {v : Fin 4 → ℤ} (hv : v ∈ gdeg deg4 k) :
    (k = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0) ∨ (k = 1 ∧ v 0 = 0 ∧ v 3 = 0) ∨
      (k = 2 ∧ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ∨ v = 0 := by
  have d0 : deg4 0 = 0 := rfl
  have d1 : deg4 1 = 1 := rfl
  have d2 : deg4 2 = 1 := rfl
  have d3 : deg4 3 = 2 := rfl
  by_cases h0 : k = 0
  · exact .inl ⟨h0, hv 1 (by omega), hv 2 (by omega), hv 3 (by omega)⟩
  · by_cases h1 : k = 1
    · exact .inr (.inl ⟨h1, hv 0 (by omega), hv 3 (by omega)⟩)
    · by_cases h2 : k = 2
      · exact .inr (.inr (.inl ⟨h2, hv 0 (by omega), hv 1 (by omega), hv 2 (by omega)⟩))
      · refine .inr (.inr (.inr ?_))
        ext j
        fin_cases j
        · exact hv 0 (by omega)
        · exact hv 1 (by omega)
        · exact hv 2 (by omega)
        · exact hv 3 (by omega)

/-- The product of `Λ` adds the degrees. -/
theorem mul4_mem {a b : ℤ} {u v : Fin 4 → ℤ} (hu : u ∈ gdeg deg4 a) (hv : v ∈ gdeg deg4 b) :
    mul4 u v ∈ gdeg deg4 (a + b) := by
  have d0 : deg4 0 = 0 := rfl
  have d1 : deg4 1 = 1 := rfl
  have d2 : deg4 2 = 1 := rfl
  have d3 : deg4 3 = 2 := rfl
  rcases gdeg4_cases hu with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h0, h3⟩ | ⟨rfl, h0, h1, h2⟩ | rfl
  · rcases gdeg4_cases hv with ⟨rfl, g1, g2, g3⟩ | ⟨rfl, g0, g3⟩ | ⟨rfl, g0, g1, g2⟩ | rfl
    · intro j hj
      fin_cases j <;> first | (exfalso; apply hj; simp only [Fin.reduceFinMk] at *; omega) |
        simp [mul4_apply, h1, h2, h3, g1, g2, g3]
    · intro j hj
      fin_cases j <;> first | (exfalso; apply hj; simp only [Fin.reduceFinMk] at *; omega) |
        simp [mul4_apply, h1, h2, h3, g0, g3]
    · intro j hj
      fin_cases j <;> first | (exfalso; apply hj; simp only [Fin.reduceFinMk] at *; omega) |
        simp [mul4_apply, h1, h2, h3, g0, g1, g2]
    · rw [map_zero]
      exact Submodule.zero_mem _
  · rcases gdeg4_cases hv with ⟨rfl, g1, g2, g3⟩ | ⟨rfl, g0, g3⟩ | ⟨rfl, g0, g1, g2⟩ | rfl
    · intro j hj
      fin_cases j <;> first | (exfalso; apply hj; simp only [Fin.reduceFinMk] at *; omega) |
        simp [mul4_apply, h0, h3, g1, g2, g3]
    · intro j hj
      fin_cases j <;> first | (exfalso; apply hj; simp only [Fin.reduceFinMk] at *; omega) |
        simp [mul4_apply, h0, h3, g0, g3]
    · intro j hj
      fin_cases j <;> simp [mul4_apply, h0, h3, g0, g1, g2]
    · rw [map_zero]
      exact Submodule.zero_mem _
  · rcases gdeg4_cases hv with ⟨rfl, g1, g2, g3⟩ | ⟨rfl, g0, g3⟩ | ⟨rfl, g0, g1, g2⟩ | rfl
    · intro j hj
      fin_cases j <;> first | (exfalso; apply hj; simp only [Fin.reduceFinMk] at *; omega) |
        simp [mul4_apply, h0, h1, h2, g1, g2, g3]
    · intro j hj
      fin_cases j <;> simp [mul4_apply, h0, h1, h2, g0, g3]
    · intro j hj
      fin_cases j <;> simp [mul4_apply, h0, h1, h2, g0, g1, g2]
    · rw [map_zero]
      exact Submodule.zero_mem _
  · rw [map_zero, AddMonoidHom.zero_apply]
    exact Submodule.zero_mem _

/-- `Λ` is graded commutative: two homogeneous factors on the right are exchanged at the cost of
the Koszul sign. -/
theorem mul4_comm_right (x : Fin 4 → ℤ) {b c : ℤ} {y z : Fin 4 → ℤ} (hy : y ∈ gdeg deg4 b)
    (hz : z ∈ gdeg deg4 c) :
    mul4 (mul4 x y) z = ((b * c).negOnePow : ℤ) • mul4 (mul4 x z) y := by
  rcases gdeg4_cases hy with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h0, h3⟩ | ⟨rfl, h0, h1, h2⟩ | rfl
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    ext j
    fin_cases j <;> simp [mul4_apply, h1, h2, h3] <;> ring
  · rcases gdeg4_cases hz with ⟨rfl, g1, g2, g3⟩ | ⟨rfl, g0, g3⟩ | ⟨rfl, g0, g1, g2⟩ | rfl
    · rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      ext j
      fin_cases j <;> simp [mul4_apply, h0, h3, g1, g2, g3] <;> ring
    · rw [mul_one, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul]
      ext j
      fin_cases j <;> simp [mul4_apply, h0, h3, g0, g3]
      ring
    · rw [one_mul, Int.negOnePow_even 2 even_two, Units.val_one, one_smul]
      ext j
      fin_cases j <;> simp [mul4_apply, h0, h3, g0, g1, g2]
    · simp
  · rw [Int.negOnePow_even _ (even_two.mul_right c), Units.val_one, one_smul]
    ext j
    fin_cases j <;> simp [mul4_apply, h0, h1, h2]
    ring
  · simp

theorem extComplex_total_d (t : Total extComplex) : Total.d extComplex t = 0 :=
  πG_injective diff4 (by rw [πG_d, map_zero]; rfl)

/-- The insertion `s ∘ᵢ t = s t` of `Λ ⊗ Com`. -/
def extComp : Total extComplex →+ Total extComplex →+ Total extComplex :=
  AddMonoidHom.mk' (fun s => (ιG diff4).comp ((mul4 (πG diff4 s)).comp (πG diff4)))
    (fun s s' => AddMonoidHom.ext fun t => by simp)

theorem extComp_apply (s t : Total extComplex) :
    extComp s t = ιG diff4 (mul4 (πG diff4 s) (πG diff4 t)) := rfl

theorem πG_extComplex_of (k : ℤ) (v : extComplex.X k) :
    πG diff4 (DirectSum.of (fun k => extComplex.X k) k v) = (v : gdeg deg4 k).1 :=
  πG_of diff4 k v

/-- The unit `1 ∈ Λ⁰`. -/
def extUnit : extComplex.X 0 := ⟨Pi.single 0 1, single_mem_gdeg (deg := deg4) 0 1⟩

/-- The dg operad `Λ ⊗ Com` for the exterior algebra `Λ = Λ[ξ, η]` on two generators of degree
`1`: `O(n) = Λ` for every `n`, trivial relabellings, `s ∘ᵢ t = s t`. It has two odd operations
`ξ`, `η` with `ξ ∘ η = ξη ≠ 0`. -/
@[reducible] def extOperad : DGOperad.{0} where
  ops _ := extComplex
  relabel _ := 𝟙 _
  relabel_refl _ := rfl
  relabel_trans _ _ := (Category.id_comp _).symm
  comp _ := extComp
  comp_of i a b x y := ⟨⟨_, mul4_mem (x : gdeg deg4 a).2 (y : gdeg deg4 b).2⟩, by
    rw [extComp_apply, πG_extComplex_of, πG_extComplex_of]
    exact ιG_of diff4 (a + b) ⟨_, mul4_mem (x : gdeg deg4 a).2 (y : gdeg deg4 b).2⟩⟩
  d_comp i a x y := by
    rw [extComplex_total_d, extComplex_total_d, extComplex_total_d, map_zero, map_zero,
      AddMonoidHom.zero_apply, smul_zero, add_zero]
  unit := extUnit
  d_unit := by
    show ((gComplex diff4).d 0 1).hom extUnit = 0
    simp only [gComplex, zero_add, dite_true]
    exact Subtype.ext rfl
  unit_comp x := by
    rw [total_map_one, extComp_apply, πG_extComplex_of]
    exact (congrArg (ιG diff4) (one_mul4 _)).trans (ιG_πG diff4 x)
  comp_unit i x := by
    rw [total_map_one, extComp_apply, πG_extComplex_of]
    exact (congrArg (ιG diff4) (mul4_one _)).trans (ιG_πG diff4 x)
  comp_assoc i j x y z := by
    rw [total_map_one, extComp_apply, extComp_apply, extComp_apply, extComp_apply, πG_ιG, πG_ιG,
      mul4_assoc]
  comp_comm i i' _ x b c y z := by
    rw [total_map_one]
    refine πG_injective diff4 ?_
    simp only [extComp_apply, map_zsmul, πG_ιG, πG_extComplex_of]
    exact mul4_comm_right _ (y : gdeg deg4 b).2 (z : gdeg deg4 c).2
  relabel_comp i σ τ e he x y := by simp only [total_map_one]

/-- The basis `1, ξ, η, ξη` of `Λ`, as operations of `Λ ⊗ Com` of any arity. -/
def extBasis (j : Fin 4) : Total extComplex := ιG diff4 (Pi.single j 1)

theorem πG_extBasis (j : Fin 4) : πG diff4 (extBasis j) = Pi.single j 1 := πG_ιG diff4 _

/-- The insertions of `Λ ⊗ Com` multiply in `Λ`: `ξ ∘ η = ξη`, `η ∘ ξ = -ξη`, `ξ ∘ ξ = 0`, in
every slot and in all arities. -/
theorem extOperad_comp_extBasis {m k : ℕ} (i : Fin m) :
    extOperad.comp (k := k) i (extBasis 1) (extBasis 2) = extBasis 3 ∧
      extOperad.comp (k := k) i (extBasis 2) (extBasis 1) = -extBasis 3 ∧
      extOperad.comp (k := k) i (extBasis 1) (extBasis 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> refine πG_injective diff4 ?_ <;>
    simp only [extComp_apply, πG_ιG, πG_extBasis, map_neg, map_zero] <;> ext j <;>
    fin_cases j <;> simp [mul4_apply]

/-- Parallel associativity on two odd unary operations, in every dg operad: inserting `y` into
the first and `z` into the second input of a binary `x`, in the two orders, differs by the Koszul
sign `-1`. -/
theorem comp_comm_odd_odd (O : DGOperad.{0}) (x : (O.ops 2).Total) (y z : (O.ops 1).X 1) :
    O.comp (1 : Fin 2) (O.comp (0 : Fin 2) x (.of _ 1 y)) (.of _ 1 z) =
      -O.comp (0 : Fin 2) (O.comp (1 : Fin 2) x (.of _ 1 z)) (.of _ 1 y) := by
  have h := O.comp_comm (0 : Fin 2) 1 (by decide) x 1 1 y z
  simp only [finCongr_refl, O.relabel_refl, total_map_one, one_mul, Int.negOnePow_one,
    Units.val_neg, Units.val_one, neg_one_smul] at h
  exact h

/-- The Koszul sign of parallel associativity is there: in some dg operad (`Λ ⊗ Com`, with
`x = 1` and the odd `y = ξ`, `z = η`) the two sides of `comp_comm_odd_odd` are `ξη` and `-(-ξη)`,
not `2`-torsion, so the sign cannot be dropped. -/
theorem exists_dgOperad_comp_comm_odd_odd_ne :
    ∃ (O : DGOperad.{0}) (x : (O.ops 2).Total) (y z : (O.ops 1).X 1),
      O.comp (1 : Fin 2) (O.comp (0 : Fin 2) x (.of _ 1 y)) (.of _ 1 z) =
        -O.comp (0 : Fin 2) (O.comp (1 : Fin 2) x (.of _ 1 z)) (.of _ 1 y) ∧
      2 • O.comp (1 : Fin 2) (O.comp (0 : Fin 2) x (.of _ 1 y)) (.of _ 1 z) ≠ 0 := by
  let y : extComplex.X 1 := ⟨Pi.single 1 1, single_mem_gdeg (deg := deg4) 1 1⟩
  let z : extComplex.X 1 := ⟨Pi.single 2 1, single_mem_gdeg (deg := deg4) 2 1⟩
  refine ⟨extOperad, extBasis 0, y, z, comp_comm_odd_odd extOperad _ y z, fun h => ?_⟩
  have h3 := congrFun (congrArg (πG diff4) h) 3
  simp only [map_nsmul, extComp_apply, πG_ιG, πG_extComplex_of, πG_extBasis, map_zero] at h3
  simp [mul4_apply, y, z] at h3

end Exterior

section EInfinityCommutative

/-- The total differential of a homogeneous element. -/
theorem total_d_of (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (k j : ℤ) (hkj : k + 1 = j)
    (x : C.X k) : Total.d C (.of _ k x) = .of _ j ((C.d k j).hom x) := by
  subst hkj
  exact DirectSum.toAddMonoid_of _ _ _

/-- The map of total groups on a homogeneous element. -/
theorem total_map_of {C D : CochainComplex (ModuleCat.{u} ℤ) ℤ} (f : C ⟶ D) (k : ℤ) (x : C.X k) :
    Total.map f (.of _ k x) = .of _ k ((f.f k).hom x) :=
  DirectSum.map_of _ _ _

/-- Over an E∞ operad every product is graded commutative up to homotopy: for a binary cocycle
`m` of degree `0` and cocycles `u`, `v` of an algebra, the difference
`θ(m)(u, v) - (-1)^{|u||v|} θ(m)(v, u)` is a coboundary (of `θ(h)(u, v)`, where `h` is a
homotopy from `m` to its transpose, which the augmentation gives). -/
theorem exists_d_eq_act_sub_act_swap_of_isEInfinity {O : DGOperad.{u}} (hO : O.IsEInfinity)
    (A : O.Algebra) (m : (O.ops 2).X 0) (hm : ((O.ops 2).d 0 1).hom m = 0) (k₀ k₁ : ℤ)
    (u : A.C.X k₀) (v : A.C.X k₁) (hu : (A.C.d k₀ (k₀ + 1)).hom u = 0)
    (hv : (A.C.d k₁ (k₁ + 1)).hom v = 0) :
    ∃ w : A.C.Total, Total.d A.C w = A.act (.of _ 0 m) ![.of _ k₀ u, .of _ k₁ v] -
      ((k₀ * k₁).negOnePow : ℤ) • A.act (.of _ 0 m) ![.of _ k₁ v, .of _ k₀ u] := by
  obtain ⟨-, -, ⟨ε⟩⟩ := hO
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hc : ((O.ops 2).d 0 1).hom (((O.relabel τ).f 0).hom m) =
      ((O.relabel τ).f 1).hom (((O.ops 2).d 0 1).hom m) :=
    congrArg (fun g => g.hom m) ((O.relabel τ).comm 0 1)
  have hn : ((O.ops 2).d 0 (0 + 1)).hom (m - ((O.relabel τ).f 0).hom m) = 0 := by
    change ((O.ops 2).d 0 1).hom (m - ((O.relabel τ).f 0).hom m) = 0
    rw [map_sub, hc, hm, map_zero, sub_zero]
  have hε : ε.aug 2 (.of _ 0 (m - ((O.relabel τ).f 0).hom m)) = 0 := by
    rw [map_sub, map_sub, ← total_map_of, ε.aug_relabel, sub_self]
  obtain ⟨h, hh⟩ := ε.exact 0 _ hn hε
  let c : ∀ p : Fin 2, A.C.X ((![k₀, k₁] : Fin 2 → ℤ) p) :=
    Fin.cases u (fun j => Fin.cases v (fun q => q.elim0) j)
  have hf : (fun p => DirectSum.of (fun k => A.C.X k) ((![k₀, k₁] : Fin 2 → ℤ) p) (c p)) =
      ![DirectSum.of (fun k => A.C.X k) k₀ u, DirectSum.of (fun k => A.C.X k) k₁ v] := by
    funext p
    fin_cases p <;> rfl
  have hf' : (fun p => DirectSum.of (fun k => A.C.X k) ((![k₀, k₁] : Fin 2 → ℤ) (τ p))
      (c (τ p))) =
      ![DirectSum.of (fun k => A.C.X k) k₁ v, DirectSum.of (fun k => A.C.X k) k₀ u] := by
    funext p
    fin_cases p <;> rfl
  have hd (p : Fin 2) : Total.d A.C (.of _ ((![k₀, k₁] : Fin 2 → ℤ) p) (c p)) = 0 := by
    fin_cases p
    · exact (total_d_of A.C k₀ _ rfl u).trans (by rw [hu, map_zero])
    · exact (total_d_of A.C k₁ _ rfl v).trans (by rw [hv, map_zero])
  have key := A.d_act (0 - 1) h ![k₀, k₁] c
  have hsum : ∑ p : Fin 2, ((∑ q ∈ Finset.univ.filter (· < p),
      (![k₀, k₁] : Fin 2 → ℤ) q).negOnePow : ℤ) • A.act (.of _ (0 - 1) h)
        (Function.update (fun p => .of _ ((![k₀, k₁] : Fin 2 → ℤ) p) (c p)) p
          (Total.d A.C (.of _ ((![k₀, k₁] : Fin 2 → ℤ) p) (c p)))) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [hd, MultilinearMap.map_update_zero, smul_zero]
  have hdh : Total.d (O.ops 2) (.of _ (0 - 1) h) =
      .of _ 0 m - Total.map (O.relabel τ) (.of _ 0 m) := by
    rw [total_d_of (O.ops 2) (0 - 1) 0 (by norm_num) h, hh, map_sub, total_map_of]
  have hrel := A.act_relabel τ (.of _ 0 m) ![k₀, k₁] c
  rw [hsum, smul_zero, add_zero, hdh, map_sub, sub_apply, hrel, hf, hf',
    koszulSign_swap_fin_two] at key
  refine ⟨_, key.trans ?_⟩
  simp [mul_comm]

end EInfinityCommutative

section ActComp

/-- Compatibility of an algebra with insertion into the second input, for every dg operad: for a
binary `x` and a binary `y` of degree `0`, `θ(x ∘₁ y)(u, v, w) = θ(x)(u, θ(y)(v, w))`. -/
theorem algebra_act_comp_one {O : DGOperad.{u}} (A : O.Algebra) (x : (O.ops 2).Total)
    (y : (O.ops 2).X 0) (k₀ k₁ k₂ : ℤ) (u : A.C.X k₀) (v : A.C.X k₁) (w : A.C.X k₂) :
    A.act (O.comp (1 : Fin 2) x (.of _ 0 y)) ![.of _ k₀ u, .of _ k₁ v, .of _ k₂ w] =
      A.act x ![.of _ k₀ u, A.act (.of _ 0 y) ![.of _ k₁ v, .of _ k₂ w]] := by
  let c : ∀ p : Fin (2 + 2 - 1), A.C.X ((![k₀, k₁, k₂] : Fin 3 → ℤ) p) :=
    Fin.cases u (fun j => Fin.cases v (fun q => Fin.cases w (fun t => t.elim0) q) j)
  have key := A.act_comp (1 : Fin 2) x 0 y ![k₀, k₁, k₂] c
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at key
  have e1 : (fun p => DirectSum.of (fun k => A.C.X k) ((![k₀, k₁, k₂] : Fin 3 → ℤ) p) (c p)) =
      ![DirectSum.of (fun k => A.C.X k) k₀ u, DirectSum.of (fun k => A.C.X k) k₁ v,
        DirectSum.of (fun k => A.C.X k) k₂ w] := by
    funext p
    fin_cases p <;> rfl
  have e2 : (fun r : Fin 2 => DirectSum.of (fun k => A.C.X k) _
      (c (Fin.insertPos 2 (1 : Fin 2) (.inr r)))) =
      ![DirectSum.of (fun k => A.C.X k) k₁ v, DirectSum.of (fun k => A.C.X k) k₂ w] := by
    funext r
    fin_cases r <;> rfl
  have e3 : (fun j : Fin 2 => if h : j = 1 then
        A.act (.of _ 0 y) (fun r => DirectSum.of (fun k => A.C.X k) _
          (c (Fin.insertPos 2 (1 : Fin 2) (.inr r))))
      else DirectSum.of (fun k => A.C.X k) _ (c (Fin.insertPos 2 (1 : Fin 2) (.inl ⟨j, h⟩)))) =
      ![DirectSum.of (fun k => A.C.X k) k₀ u,
        A.act (.of _ 0 y) ![DirectSum.of (fun k => A.C.X k) k₁ v,
          DirectSum.of (fun k => A.C.X k) k₂ w]] := by
    rw [e2]
    funext j
    fin_cases j <;> rfl
  rw [e1] at key
  exact key.trans (congrArg (A.act x) e3)

/-- Compatibility of an algebra with insertion into the first input, for every dg operad: for a
binary `x` and a binary `y` of degree `0`, `θ(x ∘₀ y)(u, v, w) = θ(x)(θ(y)(u, v), w)`. -/
theorem algebra_act_comp_zero {O : DGOperad.{u}} (A : O.Algebra) (x : (O.ops 2).Total)
    (y : (O.ops 2).X 0) (k₀ k₁ k₂ : ℤ) (u : A.C.X k₀) (v : A.C.X k₁) (w : A.C.X k₂) :
    A.act (O.comp (0 : Fin 2) x (.of _ 0 y)) ![.of _ k₀ u, .of _ k₁ v, .of _ k₂ w] =
      A.act x ![A.act (.of _ 0 y) ![.of _ k₀ u, .of _ k₁ v], .of _ k₂ w] := by
  let c : ∀ p : Fin (2 + 2 - 1), A.C.X ((![k₀, k₁, k₂] : Fin 3 → ℤ) p) :=
    Fin.cases u (fun j => Fin.cases v (fun q => Fin.cases w (fun t => t.elim0) q) j)
  have key := A.act_comp (0 : Fin 2) x 0 y ![k₀, k₁, k₂] c
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at key
  have e1 : (fun p => DirectSum.of (fun k => A.C.X k) ((![k₀, k₁, k₂] : Fin 3 → ℤ) p) (c p)) =
      ![DirectSum.of (fun k => A.C.X k) k₀ u, DirectSum.of (fun k => A.C.X k) k₁ v,
        DirectSum.of (fun k => A.C.X k) k₂ w] := by
    funext p
    fin_cases p <;> rfl
  have e2 : (fun r : Fin 2 => DirectSum.of (fun k => A.C.X k) _
      (c (Fin.insertPos 2 (0 : Fin 2) (.inr r)))) =
      ![DirectSum.of (fun k => A.C.X k) k₀ u, DirectSum.of (fun k => A.C.X k) k₁ v] := by
    funext r
    fin_cases r <;> rfl
  have e3 : (fun j : Fin 2 => if h : j = 0 then
        A.act (.of _ 0 y) (fun r => DirectSum.of (fun k => A.C.X k) _
          (c (Fin.insertPos 2 (0 : Fin 2) (.inr r))))
      else DirectSum.of (fun k => A.C.X k) _ (c (Fin.insertPos 2 (0 : Fin 2) (.inl ⟨j, h⟩)))) =
      ![A.act (.of _ 0 y) ![DirectSum.of (fun k => A.C.X k) k₀ u,
          DirectSum.of (fun k => A.C.X k) k₁ v],
        DirectSum.of (fun k => A.C.X k) k₂ w] := by
    rw [e2]
    funext j
    fin_cases j <;> rfl
  rw [e1] at key
  exact key.trans (congrArg (A.act x) e3)

/-- Associativity of the product of an algebra: if a binary operation `m` of degree `0` is
associative in the operad, `m ∘₀ m = m ∘₁ m`, then `θ(m)(θ(m)(u, v), w) = θ(m)(u, θ(m)(v, w))`
in every algebra over it. This is the compatibility of the action with the insertions. -/
theorem algebra_act_assoc {O : DGOperad.{u}} (A : O.Algebra) (m : (O.ops 2).X 0)
    (hm : O.comp (0 : Fin 2) (.of _ 0 m) (.of _ 0 m) = O.comp (1 : Fin 2) (.of _ 0 m) (.of _ 0 m))
    (k₀ k₁ k₂ : ℤ) (u : A.C.X k₀) (v : A.C.X k₁) (w : A.C.X k₂) :
    A.act (.of _ 0 m) ![A.act (.of _ 0 m) ![.of _ k₀ u, .of _ k₁ v], .of _ k₂ w] =
      A.act (.of _ 0 m) ![.of _ k₀ u, A.act (.of _ 0 m) ![.of _ k₁ v, .of _ k₂ w]] := by
  rw [← algebra_act_comp_zero, ← algebra_act_comp_one, hm]

/-- Every algebra over `Com` has an associative product: the binary operation `m` of degree `0`
of `Com` has `m ∘₀ m = m ∘₁ m`. -/
theorem comOperad_algebra_act_assoc (A : comOperad.Algebra) (m : (comOperad.ops 2).X 0)
    (k₀ k₁ k₂ : ℤ) (u : A.C.X k₀) (v : A.C.X k₁) (w : A.C.X k₂) :
    A.act (.of _ 0 m) ![A.act (.of _ 0 m) ![.of _ k₀ u, .of _ k₁ v], .of _ k₂ w] =
      A.act (.of _ 0 m) ![.of _ k₀ u, A.act (.of _ 0 m) ![.of _ k₁ v, .of _ k₂ w]] :=
  algebra_act_assoc A m rfl k₀ k₁ k₂ u v w

/-- The inserted operation is applied to the inputs from its slot on: in some algebra over a dg
operad (the integers over `Com`, with `x = y` the product) the operation `θ(x ∘₁ y)` depends on
its last input, `θ(x ∘₁ y)(1, 1, 1) = 1 · (1 · 1) = 1` and `θ(x ∘₁ y)(1, 1, 0) = 1 · (1 · 0) = 0`.
An action that gave `y` the inputs from the first one on, `θ(x)(u, θ(y)(u, v))`, would not. -/
theorem exists_algebra_act_comp_one_ne :
    ∃ (O : DGOperad.{0}) (A : O.Algebra) (x : (O.ops 2).Total) (y : (O.ops 2).X 0)
      (u v w w' : A.C.X 0),
      A.act (O.comp (1 : Fin 2) x (.of _ 0 y)) ![.of _ 0 u, .of _ 0 v, .of _ 0 w] ≠
        A.act (O.comp (1 : Fin 2) x (.of _ 0 y)) ![.of _ 0 u, .of _ 0 v, .of _ 0 w'] := by
  let A : comOperad.Algebra := comAlgebra ℤ
  let e : A.C.X 0 := oneZ
  let μ : (comOperad.ops 2).Total := .of _ 0 oneZ
  have h3 (a b : A.C.Total) : πR (A.act μ ![a, b]) = πR a * πR b :=
    (πR_comAct μ ![a, b]).trans (by rw [Fin.prod_univ_two, πR_oneZ, one_smul]; rfl)
  have h4 : πR (DirectSum.of (fun k => A.C.X k) 0 e) = 1 := πR_oneZ
  have h5 : πR (DirectSum.of (fun k => A.C.X k) 0 0) = 0 :=
    (congrArg πR (map_zero _)).trans (map_zero πR)
  refine ⟨comOperad, A, μ, oneZ, e, e, e, 0, fun h => ?_⟩
  have h' := congrArg πR ((algebra_act_comp_one A μ oneZ 0 0 0 e e e).symm.trans
    (h.trans (algebra_act_comp_one A μ oneZ 0 0 0 e e 0)))
  rw [h3, h3, h3, h3, h4, h5] at h'
  norm_num at h'

end ActComp

section OddOperation

/-- The dg operad `Λ ⊗ Com` without insertions of nullary operations into operations of arity
other than one: `O(n) = Λ = Λ[ξ, η]` for every `n`, trivial relabellings, `s ∘ᵢ t = s t` if `t`
has an input or `s` is unary, and `s ∘ᵢ t = 0` otherwise. Its algebras need no unit. -/
@[reducible] def truncOperad : DGOperad.{0} where
  ops _ := extComplex
  relabel _ := 𝟙 _
  relabel_refl _ := rfl
  relabel_trans _ _ := (Category.id_comp _).symm
  comp {m k} _ := if k = 0 ∧ m ≠ 1 then 0 else extComp
  comp_of {m k} i a b x y := by
    by_cases h : k = 0 ∧ m ≠ 1
    · exact ⟨0, by rw [if_pos h, map_zero]; rfl⟩
    · rw [if_neg h]
      exact extOperad.comp_of (m := m) (k := k) i a b x y
  d_comp {m k} i a x y := by
    rw [extComplex_total_d, extComplex_total_d, extComplex_total_d, map_zero, map_zero,
      AddMonoidHom.zero_apply, smul_zero, add_zero]
  unit := extUnit
  d_unit := extOperad.d_unit
  unit_comp {k} x := by
    have h : ¬(k = 0 ∧ (1 : ℕ) ≠ 1) := by simp
    rw [if_neg h]
    exact extOperad.unit_comp (k := k) x
  comp_unit {m} i x := by
    have h : ¬((1 : ℕ) = 0 ∧ m ≠ 1) := by simp
    rw [if_neg h]
    exact extOperad.comp_unit (m := m) i x
  comp_assoc {m k l} i j x y z := by
    have hm := i.2
    have hk := j.2
    rw [total_map_one]
    split_ifs <;> first
      | (exfalso; omega)
      | simp only [AddMonoidHom.zero_apply, map_zero]
      | rw [extComp_apply, extComp_apply, extComp_apply, extComp_apply, πG_ιG, πG_ιG, mul4_assoc]
  comp_comm {m k l} i i' hii' x b c y z := by
    have hm := i'.2
    rw [total_map_one]
    split_ifs <;> first
      | (exfalso; omega)
      | simp only [AddMonoidHom.zero_apply, map_zero, smul_zero]
      | (refine πG_injective diff4 ?_
         simp only [extComp_apply, map_zsmul, πG_ιG, πG_extComplex_of]
         exact mul4_comm_right _ (y : gdeg deg4 b).2 (z : gdeg deg4 c).2)
  relabel_comp i σ τ e he x y := by simp only [total_map_one]

/-- The degrees of the basis `t, s, ξt, ξs, p, ξp` of the ambient `ℤ⁶`. -/
def deg6 : Fin 6 → ℤ := ![0, 1, 1, 2, 1, 2]

/-- The differential `t ↦ p`, `ξt ↦ -ξp` of the ambient `ℤ⁶`. -/
def diff6 : GDiff deg6 where
  D :=
    { toFun := fun v => ![0, 0, 0, 0, v 0, -v 2]
      map_add' := fun v w => by
        ext j
        fin_cases j <;> simp
        ring
      map_smul' := fun n v => by
        ext j
        fin_cases j <;> simp }
  mem k v hv := by
    intro j hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hv 0 fun h => hj (by
        have h' : (0 : ℤ) = k := h
        show (1 : ℤ) = k + 1
        omega)
    · show -v 2 = 0
      rw [hv 2 fun h => hj (by
        have h' : (1 : ℤ) = k := h
        show (2 : ℤ) = k + 1
        omega), neg_zero]
  sq v := by
    ext j
    fin_cases j <;> simp

/-- The product on the ambient `ℤ⁶`: `s t = t s = p`, `s (ξt) = -ξp`, `(ξt) s = ξp`,
`(ξs) t = t (ξs) = ξp`, all other products of basis elements zero. It is graded commutative,
bilinear over `Λ` in the graded sense, and all its triple products vanish. -/
def star6 (a b : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![0, 0, 0, 0, a 1 * b 0 + a 0 * b 1, -(a 1 * b 2) + a 2 * b 1 + a 3 * b 0 + a 0 * b 3]

/-- The action of `x = x₀ + x₁ ξ + x₂ η + x₃ ξη ∈ Λ` on the ambient `ℤ⁶`: `x₀ + x₁ ξ`, where
the operator `ξ` is `t ↦ ξt`, `s ↦ ξs`, `p ↦ ξp`, of square zero (and `η` acts by zero). -/
def smul6 (x : Fin 4 → ℤ) (v : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![x 0 * v 0, x 0 * v 1, x 0 * v 2 + x 1 * v 0, x 0 * v 3 + x 1 * v 1, x 0 * v 4,
    x 0 * v 5 + x 1 * v 4]

/-- The operation of `x ∈ Λ` of arity `n` on the ambient `ℤ⁶`: the action of `x` for `n = 1`,
the action of `x` on the product for `n = 2`, zero in the other arities. -/
def act6 : (n : ℕ) → (Fin 4 → ℤ) → MultilinearMap ℤ (fun _ : Fin n => Fin 6 → ℤ) (Fin 6 → ℤ)
  | 1, x =>
    { toFun := fun c => smul6 x (c 0)
      map_update_add' := by
        intro _ c i u v
        obtain rfl : i = 0 := Subsingleton.elim _ _
        ext j
        fin_cases j <;> simp [smul6] <;> ring
      map_update_smul' := by
        intro _ c i r u
        obtain rfl : i = 0 := Subsingleton.elim _ _
        ext j
        fin_cases j <;> simp [smul6] <;> ring }
  | 2, x =>
    { toFun := fun c => smul6 x (star6 (c 0) (c 1))
      map_update_add' := by
        intro _ c i u v
        fin_cases i <;> (ext j; fin_cases j <;> simp [smul6, star6] <;> ring)
      map_update_smul' := by
        intro _ c i r u
        fin_cases i <;> (ext j; fin_cases j <;> simp [smul6, star6] <;> ring) }
  | _, _ => 0

theorem act6_zero_arity (x : Fin 4 → ℤ) : act6 0 x = 0 := rfl

theorem act6_one (x : Fin 4 → ℤ) (c : Fin 1 → Fin 6 → ℤ) : act6 1 x c = smul6 x (c 0) := rfl

theorem act6_two (x : Fin 4 → ℤ) (c : Fin 2 → Fin 6 → ℤ) :
    act6 2 x c = smul6 x (star6 (c 0) (c 1)) := rfl

theorem act6_of_three_le {n : ℕ} (h : 3 ≤ n) (x : Fin 4 → ℤ) : act6 n x = 0 := by
  match n, h with
  | n + 3, _ => rfl

theorem act6_add {n : ℕ} (x y : Fin 4 → ℤ) : act6 n (x + y) = act6 n x + act6 n y := by
  match n with
  | 0 => simp [act6_zero_arity]
  | 1 =>
    ext c j
    simp only [act6_one, add_apply, Pi.add_apply]
    fin_cases j <;> simp [smul6] <;> ring
  | 2 =>
    ext c j
    simp only [act6_two, add_apply, Pi.add_apply]
    fin_cases j <;> simp [smul6, star6] <;> ring
  | n + 3 => simp [act6_of_three_le]

theorem act6_fun_zero (n : ℕ) : act6 n 0 = 0 := by
  have h := act6_add (n := n) 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- A homogeneous vector of the ambient `ℤ⁶` is supported on the basis elements of its degree. -/
theorem gdeg6_cases {k : ℤ} {v : Fin 6 → ℤ} (hv : v ∈ gdeg deg6 k) :
    (k = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0) ∨
      (k = 1 ∧ v 0 = 0 ∧ v 3 = 0 ∧ v 5 = 0) ∨
      (k = 2 ∧ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 4 = 0) ∨ v = 0 := by
  have d0 : deg6 0 = 0 := rfl
  have d1 : deg6 1 = 1 := rfl
  have d2 : deg6 2 = 1 := rfl
  have d3 : deg6 3 = 2 := rfl
  have d4 : deg6 4 = 1 := rfl
  have d5 : deg6 5 = 2 := rfl
  by_cases h0 : k = 0
  · exact .inl ⟨h0, hv 1 (by omega), hv 2 (by omega), hv 3 (by omega), hv 4 (by omega),
      hv 5 (by omega)⟩
  · by_cases h1 : k = 1
    · exact .inr (.inl ⟨h1, hv 0 (by omega), hv 3 (by omega), hv 5 (by omega)⟩)
    · by_cases h2 : k = 2
      · exact .inr (.inr (.inl ⟨h2, hv 0 (by omega), hv 1 (by omega), hv 2 (by omega),
          hv 4 (by omega)⟩))
      · refine .inr (.inr (.inr ?_))
        ext j
        fin_cases j
        · exact hv 0 (by omega)
        · exact hv 1 (by omega)
        · exact hv 2 (by omega)
        · exact hv 3 (by omega)
        · exact hv 4 (by omega)
        · exact hv 5 (by omega)

theorem negOnePow_two : Int.negOnePow 2 = 1 := Int.negOnePow_even 2 even_two

theorem negOnePow_four : Int.negOnePow 4 = 1 := Int.negOnePow_even 4 ⟨2, rfl⟩

/-- The product of the ambient `ℤ⁶` adds the degrees. -/
theorem star6_mem {k k' : ℤ} {u v : Fin 6 → ℤ} (hu : u ∈ gdeg deg6 k) (hv : v ∈ gdeg deg6 k') :
    star6 u v ∈ gdeg deg6 (k + k') := by
  have d0 : deg6 0 = 0 := rfl
  have d1 : deg6 1 = 1 := rfl
  have d2 : deg6 2 = 1 := rfl
  have d3 : deg6 3 = 2 := rfl
  have d4 : deg6 4 = 1 := rfl
  have d5 : deg6 5 = 2 := rfl
  rcases gdeg6_cases hu with ⟨rfl, h1, h2, h3, h4, h5⟩ | ⟨rfl, h0, h3, h5⟩ |
      ⟨rfl, h0, h1, h2, h4⟩ | rfl <;>
    rcases gdeg6_cases hv with ⟨rfl, g1, g2, g3, g4, g5⟩ | ⟨rfl, g0, g3, g5⟩ |
      ⟨rfl, g0, g1, g2, g4⟩ | rfl <;>
    intro j hj <;>
    fin_cases j <;>
    first
      | (exfalso; apply hj; simp only [Fin.reduceFinMk] at *; omega)
      | simp [star6, *]

/-- The action of `Λ` on the ambient `ℤ⁶` adds the degrees. -/
theorem smul6_mem {a k : ℤ} {x : Fin 4 → ℤ} {v : Fin 6 → ℤ} (hx : x ∈ gdeg deg4 a)
    (hv : v ∈ gdeg deg6 k) : smul6 x v ∈ gdeg deg6 (a + k) := by
  have d0 : deg6 0 = 0 := rfl
  have d1 : deg6 1 = 1 := rfl
  have d2 : deg6 2 = 1 := rfl
  have d3 : deg6 3 = 2 := rfl
  have d4 : deg6 4 = 1 := rfl
  have d5 : deg6 5 = 2 := rfl
  rcases gdeg4_cases hx with ⟨rfl, x1, x2, x3⟩ | ⟨rfl, x0, x3⟩ | ⟨rfl, x0, x1, x2⟩ | rfl <;>
    rcases gdeg6_cases hv with ⟨rfl, g1, g2, g3, g4, g5⟩ | ⟨rfl, g0, g3, g5⟩ |
      ⟨rfl, g0, g1, g2, g4⟩ | rfl <;>
    intro j hj <;>
    fin_cases j <;>
    first
      | (exfalso; apply hj; simp only [Fin.reduceFinMk] at *; omega)
      | simp [smul6, *]

theorem smul6_zero (x : Fin 4 → ℤ) : smul6 x 0 = 0 := by
  ext j
  fin_cases j <;> simp [smul6]

theorem smul6_zsmul (r : ℤ) (x : Fin 4 → ℤ) (v : Fin 6 → ℤ) :
    smul6 x (r • v) = r • smul6 x v := by
  ext j
  fin_cases j <;> simp [smul6] <;> ring

theorem smul6_one (v : Fin 6 → ℤ) : smul6 (Pi.single 0 1) v = v := by
  ext j
  fin_cases j <;> simp [smul6]

/-- The differential of the ambient `ℤ⁶` passes an operation of `Λ` of degree `a` with the sign
`(-1)^a`. -/
theorem D_smul6 {a : ℤ} {x : Fin 4 → ℤ} (hx : x ∈ gdeg deg4 a) (v : Fin 6 → ℤ) :
    diff6.D (smul6 x v) = (a.negOnePow : ℤ) • smul6 x (diff6.D v) := by
  rcases gdeg4_cases hx with ⟨rfl, x1, x2, x3⟩ | ⟨rfl, x0, x3⟩ | ⟨rfl, x0, x1, x2⟩ | rfl <;>
    (ext j; fin_cases j <;> simp [diff6, smul6, negOnePow_two, *])

theorem D_star6 (u v : Fin 6 → ℤ) : diff6.D (star6 u v) = 0 := by
  ext j
  fin_cases j <;> simp [diff6, star6]

theorem star6_D_left (u v : Fin 6 → ℤ) : star6 (diff6.D u) v = 0 := by
  ext j
  fin_cases j <;> simp [diff6, star6]

theorem star6_D_right (u v : Fin 6 → ℤ) : star6 u (diff6.D v) = 0 := by
  ext j
  fin_cases j <;> simp [diff6, star6]

/-- The product of the ambient `ℤ⁶` is graded commutative. -/
theorem star6_comm {k k' : ℤ} {u v : Fin 6 → ℤ} (hu : u ∈ gdeg deg6 k) (hv : v ∈ gdeg deg6 k') :
    star6 u v = ((k' * k).negOnePow : ℤ) • star6 v u := by
  rcases gdeg6_cases hu with ⟨rfl, h1, h2, h3, h4, h5⟩ | ⟨rfl, h0, h3, h5⟩ |
      ⟨rfl, h0, h1, h2, h4⟩ | rfl <;>
    rcases gdeg6_cases hv with ⟨rfl, g1, g2, g3, g4, g5⟩ | ⟨rfl, g0, g3, g5⟩ |
      ⟨rfl, g0, g1, g2, g4⟩ | rfl <;>
    (ext j; fin_cases j <;> simp [star6, negOnePow_two, negOnePow_four, *] <;> ring)

/-- The action of `Λ` on the ambient `ℤ⁶` is an action of the algebra `Λ`. -/
theorem smul6_mul4 (x y : Fin 4 → ℤ) (v : Fin 6 → ℤ) :
    smul6 (mul4 x y) v = smul6 x (smul6 y v) := by
  ext j
  fin_cases j <;> simp [smul6, mul4_apply] <;> ring

/-- The product of the ambient `ℤ⁶` is linear over `Λ` in its first factor. -/
theorem star6_smul_left (y : Fin 4 → ℤ) (u v : Fin 6 → ℤ) :
    star6 (smul6 y u) v = smul6 y (star6 u v) := by
  ext j
  fin_cases j <;> simp [smul6, star6] <;> ring

/-- The product of the ambient `ℤ⁶` is linear over `Λ` in its second factor in the graded sense:
an operation of degree `b` passes a first factor of degree `k` with the sign `(-1)^{b k}`. -/
theorem star6_smul_right {b k : ℤ} {y : Fin 4 → ℤ} {u : Fin 6 → ℤ} (hy : y ∈ gdeg deg4 b)
    (hu : u ∈ gdeg deg6 k) (v : Fin 6 → ℤ) :
    star6 u (smul6 y v) = ((b * k).negOnePow : ℤ) • smul6 y (star6 u v) := by
  rcases gdeg4_cases hy with ⟨rfl, y1, y2, y3⟩ | ⟨rfl, y0, y3⟩ | ⟨rfl, y0, y1, y2⟩ | rfl <;>
    rcases gdeg6_cases hu with ⟨rfl, h1, h2, h3, h4, h5⟩ | ⟨rfl, h0, h3, h5⟩ |
      ⟨rfl, h0, h1, h2, h4⟩ | rfl <;>
    (ext j; fin_cases j <;> simp [smul6, star6, negOnePow_two, negOnePow_four, *] <;> ring)

theorem star6_left_low {W : Fin 6 → ℤ} (h0 : W 0 = 0) (h1 : W 1 = 0) (h2 : W 2 = 0)
    (h3 : W 3 = 0) (u : Fin 6 → ℤ) : star6 W u = 0 := by
  ext j
  fin_cases j <;> simp [star6, h0, h1, h2, h3]

theorem star6_right_low {W : Fin 6 → ℤ} (h0 : W 0 = 0) (h1 : W 1 = 0) (h2 : W 2 = 0)
    (h3 : W 3 = 0) (u : Fin 6 → ℤ) : star6 u W = 0 := by
  ext j
  fin_cases j <;> simp [star6, h0, h1, h2, h3]

/-- The values of the operations of arity other than one are multiples of `p` and `ξp`. -/
theorem act6_low {l : ℕ} (hl : l ≠ 1) (y : Fin 4 → ℤ) (c : Fin l → Fin 6 → ℤ) :
    act6 l y c 0 = 0 ∧ act6 l y c 1 = 0 ∧ act6 l y c 2 = 0 ∧ act6 l y c 3 = 0 := by
  match l, hl with
  | 0, _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | 2, _ =>
    rw [act6_two]
    simp [smul6, star6]
  | n + 3, _ =>
    rw [act6_of_three_le (by omega)]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The operations preserve the degree: an operation of degree `a` on homogeneous inputs gives a
homogeneous value of the sum of the degrees. -/
theorem act6_mem {n : ℕ} {a : ℤ} {x : Fin 4 → ℤ} (hx : x ∈ gdeg deg4 a) (k : Fin n → ℤ)
    (u : Fin n → Fin 6 → ℤ) (hu : ∀ p, u p ∈ gdeg deg6 (k p)) :
    act6 n x u ∈ gdeg deg6 (a + ∑ p, k p) := by
  match n with
  | 0 => exact Submodule.zero_mem _
  | 1 =>
    rw [Fin.sum_univ_one]
    exact smul6_mem hx (hu 0)
  | 2 =>
    rw [Fin.sum_univ_two]
    exact smul6_mem hx (star6_mem (hu 0) (hu 1))
  | n + 3 =>
    rw [act6_of_three_le (by omega)]
    exact Submodule.zero_mem _

/-- The graded Leibniz rule of the operations on the ambient `ℤ⁶`: the differential passes an
operation of degree `a` with the sign `(-1)^a`, and then the inputs before the `p`-th one with the
sign of their total degree. -/
theorem act6_leibniz {n : ℕ} {a : ℤ} {x : Fin 4 → ℤ} (hx : x ∈ gdeg deg4 a) (k : Fin n → ℤ)
    (u : Fin n → Fin 6 → ℤ) :
    diff6.D (act6 n x u) = (a.negOnePow : ℤ) •
      ∑ p, ((∑ q ∈ Finset.univ.filter (· < p), k q).negOnePow : ℤ) •
        act6 n x (Function.update u p (diff6.D (u p))) := by
  match n with
  | 0 => simp [act6_zero_arity]
  | 1 =>
    rw [Fin.sum_univ_one, act6_one, act6_one, Function.update_self, D_smul6 hx]
    simp
  | 2 =>
    rw [Fin.sum_univ_two, act6_two, act6_two, act6_two]
    simp [D_smul6 hx, D_star6, star6_D_left, star6_D_right, smul6_zero]
  | n + 3 => simp [act6_of_three_le]

/-- Equivariance of the operations on the ambient `ℤ⁶`, with the Koszul sign of the inputs. -/
theorem act6_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin 4 → ℤ) (k : Fin n → ℤ)
    (u : Fin n → Fin 6 → ℤ) (hu : ∀ p, u p ∈ gdeg deg6 (k p)) :
    act6 n x u = (σ.koszulSign k : ℤ) • act6 n x (fun p => u (σ p)) := by
  match n with
  | 0 => simp [act6_zero_arity]
  | 1 =>
    obtain rfl : σ = 1 := Subsingleton.elim _ _
    rw [Equiv.Perm.koszulSign_one, Units.val_one, one_smul]
    rfl
  | 2 =>
    rcases perm_fin_two σ with rfl | rfl
    · rw [Equiv.Perm.koszulSign_one, Units.val_one, one_smul]
      rfl
    · rw [koszulSign_swap_fin_two, act6_two, act6_two, Equiv.swap_apply_left,
        Equiv.swap_apply_right, star6_comm (hu 0) (hu 1), smul6_zsmul]
  | n + 3 => simp [act6_of_three_le]

/-- Renumbering the inputs along an equality of arities. -/
theorem act6_cast {n n' : ℕ} (h : n = n') (x : Fin 4 → ℤ) (u : Fin n' → Fin 6 → ℤ) :
    act6 n' x u = act6 n x (fun p => u (finCongr h p)) := by
  subst h
  rfl

theorem act6_mul4 (l : ℕ) (x y : Fin 4 → ℤ) (w : Fin l → Fin 6 → ℤ) :
    act6 l (mul4 x y) w = smul6 x (act6 l y w) := by
  match l with
  | 0 => simp [act6_zero_arity, smul6_zero]
  | 1 => exact smul6_mul4 x y _
  | 2 => exact smul6_mul4 x y _
  | n + 3 => simp [act6_of_three_le, smul6_zero]

/-- The operations are compatible with the insertions `s ∘ᵢ t = s t`, with the Koszul sign of
`act_comp`: an inserted operation `y` of degree `b` passes the inputs before its slot. -/
theorem act6_comp {m l : ℕ} (i : Fin m) (x y : Fin 4 → ℤ) {b : ℤ} (hy : y ∈ gdeg deg4 b)
    (hml : ¬(l = 0 ∧ m ≠ 1)) (k : Fin (m + l - 1) → ℤ) (u : Fin (m + l - 1) → Fin 6 → ℤ)
    (hu : ∀ p, u p ∈ gdeg deg6 (k p)) :
    act6 (m + l - 1) (mul4 x y) u =
      ((b * ∑ p ∈ Finset.univ.filter (fun p : Fin (m + l - 1) => (p : ℕ) < i), k p).negOnePow :
          ℤ) •
        act6 m x (fun j => if h : j = i then
            act6 l y (fun r => u (Fin.insertPos l i (.inr r)))
          else u (Fin.insertPos l i (.inl ⟨j, h⟩))) := by
  have hi := i.2
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl : m = 1 := by omega
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h : l = 1 + l - 1 := by omega
    have hs : Finset.univ.filter (fun p : Fin (1 + l - 1) => (p : ℕ) < ((0 : Fin 1) : ℕ)) = ∅ := by
      ext p
      simp
    rw [hs, Finset.sum_empty, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, act6_cast h,
      act6_mul4, act6_one]
    simp only [dite_true]
    congr 2
    funext r
    congr 1
    exact Fin.ext (by simp [Fin.insertPos])
  · by_cases hl : l = 1
    · subst hl
      rcases Nat.lt_or_ge m 3 with hm3 | hm3
      · obtain rfl : m = 2 := by omega
        rcases (Fin.forall_fin_two (p := fun i : Fin 2 => i = 0 ∨ i = 1)).2 ⟨.inl rfl, .inr rfl⟩ i
          with rfl | rfl
        · have hs : Finset.univ.filter
              (fun p : Fin (2 + 1 - 1) => (p : ℕ) < ((0 : Fin 2) : ℕ)) = ∅ := by decide
          rw [hs, Finset.sum_empty, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
          show smul6 (mul4 x y) (star6 (u 0) (u 1)) = smul6 x (star6 (smul6 y (u 0)) (u 1))
          rw [smul6_mul4, star6_smul_left]
        · have hs : Finset.univ.filter
              (fun p : Fin (2 + 1 - 1) => (p : ℕ) < ((1 : Fin 2) : ℕ)) = {0} := by decide
          rw [hs, Finset.sum_singleton]
          show smul6 (mul4 x y) (star6 (u 0) (u 1)) =
            ((b * k 0).negOnePow : ℤ) • smul6 x (star6 (u 0) (smul6 y (u 1)))
          rw [smul6_mul4, star6_smul_right hy (hu 0), smul6_zsmul, smul_smul, ← Units.val_mul,
            Int.units_mul_self, Units.val_one, one_smul]
      · rw [act6_of_three_le (show 3 ≤ m + 1 - 1 by omega), act6_of_three_le hm3, zero_apply,
          zero_apply, smul_zero]
    · have hl0 : l ≠ 0 := fun h0 => hml ⟨h0, by omega⟩
      have hL : act6 (m + l - 1) (mul4 x y) = 0 := act6_of_three_le (by omega) _
      rw [hL, zero_apply]
      symm
      rcases Nat.lt_or_ge m 3 with hm3 | hm3
      · obtain rfl : m = 2 := by omega
        obtain ⟨W, hW0, hW1, hW2, hW3, hW⟩ : ∃ W : Fin 6 → ℤ, W 0 = 0 ∧ W 1 = 0 ∧ W 2 = 0 ∧
            W 3 = 0 ∧ act6 l y (fun r => u (Fin.insertPos l i (.inr r))) = W :=
          ⟨_, (act6_low hl y _).1, (act6_low hl y _).2.1, (act6_low hl y _).2.2.1,
            (act6_low hl y _).2.2.2, rfl⟩
        rw [hW, act6_two]
        rcases (Fin.forall_fin_two (p := fun i : Fin 2 => i = 0 ∨ i = 1)).2 ⟨.inl rfl, .inr rfl⟩ i
          with rfl | rfl
        · simp [star6_left_low hW0 hW1 hW2 hW3, smul6_zero]
        · simp [star6_right_low hW0 hW1 hW2 hW3, smul6_zero]
      · rw [act6_of_three_le hm3, zero_apply, smul_zero]

/-- The graded complex `ℤ t ⊕ (ℤ s ⊕ ℤ ξt ⊕ ℤ p) ⊕ (ℤ ξs ⊕ ℤ ξp)` in degrees `0`, `1`, `2`, with
`d t = p` and `d (ξt) = -ξp`. -/
abbrev sixComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ := gComplex diff6

/-- The action of `truncOperad` on `sixComplex`: the operations of the ambient `ℤ⁶` on the
values. -/
def sixAct (n : ℕ) : (truncOperad.ops n).Total →+
    MultilinearMap ℤ (fun _ : Fin n => Total sixComplex) (Total sixComplex) :=
  AddMonoidHom.mk' (fun x => (ιG diff6).toIntLinearMap.compMultilinearMap
      ((act6 n (πG diff4 x)).compLinearMap fun _ => (πG diff6).toIntLinearMap))
    (fun x y => MultilinearMap.ext fun c => by
      simp [act6_add])

theorem πG_sixAct {n : ℕ} (x : (truncOperad.ops n).Total) (c : Fin n → Total sixComplex) :
    πG diff6 (sixAct n x c) = act6 n (πG diff4 x) (fun p => πG diff6 (c p)) :=
  πG_ιG diff6 _

theorem πG_six_of_mem (k : ℤ) (v : sixComplex.X k) :
    πG diff6 (DirectSum.of (fun k => sixComplex.X k) k v) ∈ gdeg deg6 k := by
  rw [show πG diff6 (DirectSum.of (fun k => sixComplex.X k) k v) = (v : gdeg deg6 k).1 from
    πG_of diff6 k v]
  exact (v : gdeg deg6 k).2

theorem πG_ext_of_mem (a : ℤ) (x : extComplex.X a) :
    πG diff4 (DirectSum.of (fun k => extComplex.X k) a x) ∈ gdeg deg4 a := by
  rw [πG_extComplex_of]
  exact (x : gdeg deg4 a).2

/-- A graded algebra with a non-zero differential on which operations of odd degree act: over
`truncOperad`, on `ℤ t ⊕ (ℤ s ⊕ ℤ ξt ⊕ ℤ p) ⊕ (ℤ ξs ⊕ ℤ ξp)` with `d t = p`, `d (ξt) = -ξp`,
the unary operation `ξ` is the operator `t ↦ ξt`, `s ↦ ξs`, `p ↦ ξp`, the binary operation `1` is
the graded commutative product with `s t = p` (so `s (ξt) = -ξp`, `(ξs) t = ξp`), and all
operations of other arities are zero. -/
def oddOpAlgebra : truncOperad.Algebra where
  C := sixComplex
  act {n} := sixAct n
  act_of := by
    intro n a x k c
    have hmem : act6 n (πG diff4 (DirectSum.of (fun k => (truncOperad.ops n).X k) a x))
        (fun p => πG diff6 (DirectSum.of (fun k => sixComplex.X k) (k p) (c p))) ∈
        gdeg deg6 (a + ∑ p, k p) :=
      act6_mem (πG_ext_of_mem a x) k _ fun p => πG_six_of_mem (k p) (c p)
    refine ⟨⟨_, hmem⟩, πG_injective diff6 ?_⟩
    rw [πG_sixAct]
    exact (πG_of diff6 _ ⟨_, hmem⟩).symm
  d_act := by
    intro n a x k c
    rw [extComplex_total_d, map_zero, zero_apply, zero_add]
    refine πG_injective diff6 ?_
    rw [πG_d, πG_sixAct, map_zsmul, map_sum]
    simp only [map_zsmul, πG_sixAct, Function.apply_update (fun _ => πG diff6), πG_d]
    exact act6_leibniz (πG_ext_of_mem a x) k _
  act_unit := by
    intro c
    refine πG_injective diff6 ?_
    rw [πG_sixAct, act6_one, πG_extComplex_of]
    exact smul6_one _
  act_relabel := by
    intro n σ x k c
    refine πG_injective diff6 ?_
    rw [map_zsmul, πG_sixAct, πG_sixAct, total_map_one]
    exact act6_relabel σ _ k _ fun p => πG_six_of_mem (k p) (c p)
  act_comp := by
    intro m l i x b y k c
    refine πG_injective diff6 ?_
    rw [map_zsmul, πG_sixAct, πG_sixAct]
    simp only [apply_dite (πG diff6), πG_sixAct]
    by_cases h : l = 0 ∧ m ≠ 1
    · rw [if_pos h, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero, act6_fun_zero,
        zero_apply, MultilinearMap.map_coord_zero _ i (by
          rw [dif_pos rfl]
          obtain ⟨rfl, -⟩ := h
          rfl), smul_zero]
    · rw [if_neg h, extComp_apply, πG_ιG]
      exact act6_comp i _ _ (πG_ext_of_mem b y) h k _ fun p => πG_six_of_mem (k p) (c p)

/-- The Leibniz rule of an algebra for a unary cocycle `x` of degree `a`, for every dg operad:
the differential passes the operation with the sign of its degree,
`d(θ(x)(c)) = (-1)^a θ(x)(dc)`. -/
theorem algebra_d_act_one {O : DGOperad.{u}} (A : O.Algebra) (a : ℤ) (x : (O.ops 1).X a)
    (hx : Total.d (O.ops 1) (.of _ a x) = 0) (k : ℤ) (c : A.C.X k) :
    Total.d A.C (A.act (.of _ a x) ![.of _ k c]) =
      (a.negOnePow : ℤ) • A.act (.of _ a x) ![Total.d A.C (.of _ k c)] := by
  let c' : ∀ p : Fin 1, A.C.X ((![k] : Fin 1 → ℤ) p) := Fin.cases c (fun q => q.elim0)
  have hf : (fun p => DirectSum.of (fun k => A.C.X k) ((![k] : Fin 1 → ℤ) p) (c' p)) =
      ![DirectSum.of (fun k => A.C.X k) k c] := by
    funext p
    fin_cases p
    rfl
  have e0 (s z : A.C.Total) : Function.update ![s] 0 z = ![z] := by
    funext p
    fin_cases p
    simp
  have hs : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by decide
  have key := A.d_act a x ![k] c'
  rw [hf, hx, map_zero, zero_apply, zero_add, Fin.sum_univ_one, hs, Finset.sum_empty,
    Int.negOnePow_zero, Units.val_one, one_smul, e0] at key
  exact key

/-- The sign `(-1)^a` of the operation in the Leibniz rule of an algebra is there: in some algebra
over a dg operad (`oddOpAlgebra`, with the odd unary cocycle `x = ξ` and `c = t`) the two sides of
`d(θ(x)(c)) = -θ(x)(dc)` are `-ξp`, not `2`-torsion, so the sign cannot be dropped. -/
theorem exists_algebra_d_act_odd_ne :
    ∃ (O : DGOperad.{0}) (A : O.Algebra) (x : (O.ops 1).X 1) (c : A.C.X 0),
      Total.d (O.ops 1) (.of _ 1 x) = 0 ∧
      Total.d A.C (A.act (.of _ 1 x) ![.of _ 0 c]) =
        -A.act (.of _ 1 x) ![Total.d A.C (.of _ 0 c)] ∧
      2 • A.act (.of _ 1 x) ![Total.d A.C (.of _ 0 c)] ≠ 0 := by
  let x : extComplex.X 1 := ⟨Pi.single 1 1, single_mem_gdeg (deg := deg4) 1 1⟩
  let c : sixComplex.X 0 := ⟨Pi.single 0 1, single_mem_gdeg (deg := deg6) 0 1⟩
  have hx : Total.d (truncOperad.ops 1) (DirectSum.of (fun k => extComplex.X k) 1 x) = 0 :=
    extComplex_total_d _
  have h1 := algebra_d_act_one oddOpAlgebra 1 x hx 0 c
  rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul] at h1
  have hc : πG diff6 (DirectSum.of (fun k => sixComplex.X k) 0 c) = Pi.single 0 1 :=
    πG_of diff6 0 c
  have hxv : πG diff4 (DirectSum.of (fun k => extComplex.X k) 1 x) = Pi.single 1 1 :=
    πG_of diff4 1 x
  have h2 : 2 • sixAct 1 (DirectSum.of (fun k => extComplex.X k) 1 x)
      ![Total.d sixComplex (DirectSum.of (fun k => sixComplex.X k) 0 c)] ≠ 0 := by
    intro h
    have h5 := congrFun (congrArg (πG diff6) h) 5
    rw [map_nsmul, πG_sixAct, act6_one, map_zero] at h5
    simp only [Matrix.cons_val_zero, πG_d, hc, hxv] at h5
    simp [smul6, diff6] at h5
  exact ⟨truncOperad, oddOpAlgebra, x, c, hx, h1, h2⟩

/-- The Koszul sign of the compatibility with insertions, for every dg operad: an odd unary
operation `y` inserted into the second input of a binary `x` passes an odd first input with the
sign `-1`, `θ(x ∘₁ y)(u, v) = -θ(x)(u, θ(y)(v))`. -/
theorem algebra_act_comp_one_odd {O : DGOperad.{u}} (A : O.Algebra) (x : (O.ops 2).Total)
    (y : (O.ops 1).X 1) (u : A.C.X 1) (k : ℤ) (v : A.C.X k) :
    A.act (O.comp (1 : Fin 2) x (.of _ 1 y)) ![.of _ 1 u, .of _ k v] =
      -A.act x ![.of _ 1 u, A.act (.of _ 1 y) ![.of _ k v]] := by
  let c : ∀ p : Fin (2 + 1 - 1), A.C.X ((![1, k] : Fin 2 → ℤ) p) :=
    Fin.cases u (fun j => Fin.cases v (fun q => q.elim0) j)
  have key := A.act_comp (1 : Fin 2) x 1 y ![1, k] c
  have hs : Finset.univ.filter (fun p : Fin (2 + 1 - 1) => (p : ℕ) < ((1 : Fin 2) : ℕ)) = {0} := by
    decide
  have e1 : (fun p => DirectSum.of (fun k => A.C.X k) ((![1, k] : Fin 2 → ℤ) p) (c p)) =
      ![DirectSum.of (fun k => A.C.X k) 1 u, DirectSum.of (fun k => A.C.X k) k v] := by
    funext p
    fin_cases p <;> rfl
  have e2 : (fun r : Fin 1 => DirectSum.of (fun k => A.C.X k) _
      (c (Fin.insertPos 1 (1 : Fin 2) (.inr r)))) = ![DirectSum.of (fun k => A.C.X k) k v] := by
    funext r
    fin_cases r
    rfl
  have e3 : (fun j : Fin 2 => if h : j = 1 then
        A.act (.of _ 1 y) (fun r => DirectSum.of (fun k => A.C.X k) _
          (c (Fin.insertPos 1 (1 : Fin 2) (.inr r))))
      else DirectSum.of (fun k => A.C.X k) _ (c (Fin.insertPos 1 (1 : Fin 2) (.inl ⟨j, h⟩)))) =
      ![DirectSum.of (fun k => A.C.X k) 1 u,
        A.act (.of _ 1 y) ![DirectSum.of (fun k => A.C.X k) k v]] := by
    rw [e2]
    funext j
    fin_cases j <;> rfl
  rw [hs, Finset.sum_singleton, e1] at key
  have hk : (![1, k] : Fin 2 → ℤ) 0 = 1 := rfl
  rw [hk, one_mul, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul] at key
  exact key.trans (congrArg (fun f => -A.act x f) e3)

/-- The Koszul sign of the compatibility with insertions is there: in some algebra over a dg
operad (`oddOpAlgebra`, with the binary `x = 1`, the odd unary `y = ξ`, the odd `u = s` and
`v = t`) the two sides of `θ(x ∘₁ y)(u, v) = -θ(x)(u, θ(y)(v))` are `ξp = -(s (ξt))`, not
`2`-torsion, so the sign cannot be dropped. -/
theorem exists_algebra_act_comp_odd_ne :
    ∃ (O : DGOperad.{0}) (A : O.Algebra) (x : (O.ops 2).Total) (y : (O.ops 1).X 1) (u : A.C.X 1)
      (v : A.C.X 0),
      A.act (O.comp (1 : Fin 2) x (.of _ 1 y)) ![.of _ 1 u, .of _ 0 v] =
        -A.act x ![.of _ 1 u, A.act (.of _ 1 y) ![.of _ 0 v]] ∧
      2 • A.act x ![.of _ 1 u, A.act (.of _ 1 y) ![.of _ 0 v]] ≠ 0 := by
  let y : extComplex.X 1 := ⟨Pi.single 1 1, single_mem_gdeg (deg := deg4) 1 1⟩
  let u : sixComplex.X 1 := ⟨Pi.single 1 1, single_mem_gdeg (deg := deg6) 1 1⟩
  let v : sixComplex.X 0 := ⟨Pi.single 0 1, single_mem_gdeg (deg := deg6) 0 1⟩
  have hy : πG diff4 (DirectSum.of (fun k => extComplex.X k) 1 y) = Pi.single 1 1 :=
    πG_of diff4 1 y
  have hu : πG diff6 (DirectSum.of (fun k => sixComplex.X k) 1 u) = Pi.single 1 1 :=
    πG_of diff6 1 u
  have hv : πG diff6 (DirectSum.of (fun k => sixComplex.X k) 0 v) = Pi.single 0 1 :=
    πG_of diff6 0 v
  have h2 : 2 • sixAct 2 (extBasis 0) ![DirectSum.of (fun k => sixComplex.X k) 1 u,
      sixAct 1 (DirectSum.of (fun k => extComplex.X k) 1 y)
        ![DirectSum.of (fun k => sixComplex.X k) 0 v]] ≠ 0 := by
    intro h
    have h5 := congrFun (congrArg (πG diff6) h) 5
    rw [map_nsmul, πG_sixAct, act6_two, map_zero] at h5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, πG_sixAct, act6_one, hy, hu, hv,
      πG_extBasis] at h5
    simp [smul6, star6] at h5
  exact ⟨truncOperad, oddOpAlgebra, extBasis 0, y, u, v,
    algebra_act_comp_one_odd oddOpAlgebra _ y u 0 v, h2⟩

end OddOperation

end CommutativeSanity

namespace CommutativeSanity

noncomputable section EInfinityExamples

/-- An E∞ operad exists: the Barratt–Eccles operad. -/
theorem exists_isEInfinity : ∃ O : DGOperad.{0}, O.IsEInfinity :=
  ⟨BarrattEccles.operad, BarrattEccles.isEInfinity⟩

/-- The strictly commutative operad is not E∞: the transposition fixes its binary product. -/
theorem comOperad_not_isEInfinity : ¬ comOperad.IsEInfinity := by
  intro h
  have : Nontrivial ((comOperad.ops 2).X 0) :=
    ⟨⟨oneZ, 0, fun e => one_ne_zero (α := ℤ) (congrArg Subtype.val e)⟩⟩
  exact DGOperad.IsEInfinity.relabel_swap_ne_id h 0 rfl

/-- The zero operad is the operad of no E∞-algebra. -/
theorem not_exists_eInfinityAlgebra_zeroOperad :
    ¬ ∃ A : EInfinityAlgebra.{0}, A.operad = zeroOperad := by
  rintro ⟨A, hA⟩
  exact zeroOperad_not_isEInfinity (hA ▸ A.isEInfinity)

/-- An E∞ operad has no operations of positive degree. -/
theorem isEInfinity_subsingleton_of_pos {O : DGOperad.{u}} (hO : O.IsEInfinity) (n : ℕ) {a : ℤ}
    (ha : 0 < a) : Subsingleton ((O.ops n).X a) :=
  hO.2.1 n a ha

/-- An E∞ operad may have operations in every non-positive degree: the nullary, unary or
binary operations of the Barratt–Eccles operad in degree `-p`. -/
theorem exists_isEInfinity_nontrivial_of_nonpos :
    ∃ O : DGOperad.{0}, O.IsEInfinity ∧
      ∀ (n : ℕ) (p : ℕ), Nontrivial ((O.ops n).X (-(p : ℤ))) := by
  refine ⟨BarrattEccles.operad, BarrattEccles.isEInfinity, fun n p => ?_⟩
  have hL : List.replicate (p + 1) (BarrattEccles.Word.standard n) ∈
      BarrattEccles.simplices n (-(p : ℤ)) := ⟨by simp, by simp⟩
  exact ⟨⟨_, 0, (BarrattEccles.simplexBasis n (-(p : ℤ))).ne_zero ⟨_, hL⟩⟩⟩

/-- The transposition does not fix the binary products of the Barratt–Eccles operad. -/
theorem barrattEccles_relabel_swap_ne_id :
    (BarrattEccles.operad.relabel (Equiv.swap (0 : Fin 2) 1)).f 0 ≠ 𝟙 _ := by
  have hL : [BarrattEccles.Word.standard 2] ∈ BarrattEccles.simplices 2 0 := ⟨by simp, by simp⟩
  have : Nontrivial ((BarrattEccles.operad.ops 2).X 0) :=
    ⟨⟨_, 0, (BarrattEccles.simplexBasis 2 0).ne_zero ⟨_, hL⟩⟩⟩
  exact DGOperad.IsEInfinity.relabel_swap_ne_id BarrattEccles.isEInfinity 0

variable {O : DGOperad.{0}} (ε : O.Augmentation) (R : Type) [CommRing R]

/-- The operations of `O` on the degree-`0` complex of `R`, through the augmentation. -/
def augAct (n : ℕ) :
    (O.ops n).Total →+ MultilinearMap ℤ (fun _ : Fin n => Total (R0 R)) (Total (R0 R)) :=
  AddMonoidHom.mk' (fun x => ε.aug n x • mulMap R n) (fun x y => by rw [map_add, add_smul])

theorem πR_augAct {n : ℕ} (x : (O.ops n).Total) (c : Fin n → Total (R0 R)) :
    πR (augAct ε R n x c) = ε.aug n x • ∏ p, πR (c p) := by
  simp [augAct, mulMap, πR_ι0, MultilinearMap.mkPiAlgebra_apply]

/-- A commutative ring in degree `0` is an algebra over every augmented dg operad, an operation
multiplying its inputs and scaling the product by its augmentation. -/
def augAlgebra : O.Algebra where
  C := R0 R
  act {n} := augAct ε R n
  act_of := by
    intro n a x k c
    refine exists_of _ _ fun h => ?_
    rw [πR_augAct]
    simp only [πR_of]
    by_cases ha : a = 0
    · subst ha
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := k)
        (by simpa using h)
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (val_eq_zero hp (c p)), smul_zero]
    · rw [ε.aug_of_ne a ha x, zero_smul]
  d_act := by
    intro n a x k c
    refine tot_ext ?_
    simp [total_d, πR_augAct, ε.aug_d]
  act_unit := by
    intro c
    refine tot_ext ?_
    rw [πR_augAct, ε.aug_unit, Fin.prod_univ_one, one_smul]
  act_relabel := by
    intro n σ x k c
    refine tot_ext ?_
    rw [map_zsmul, πR_augAct, πR_augAct, ε.aug_relabel]
    simp only [πR_of]
    by_cases hk : ∀ p, k p = 0
    · have : σ.koszulSign k = 1 := by simp [Equiv.Perm.koszulSign, hk]
      rw [this, Units.val_one, one_smul,
        Equiv.prod_comp σ (fun p => (show deg0 R (k p) from c p).1)]
    · push Not at hk
      obtain ⟨p, hp⟩ := hk
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (val_eq_zero hp (c p)),
        Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ p)) (val_eq_zero (by simpa using hp) _)]
      simp
  act_comp := by
    intro m l i x b y k c
    refine tot_ext ?_
    rw [map_zsmul, πR_augAct, πR_augAct, ε.aug_comp]
    simp only [πR_of, apply_dite πR, πR_augAct]
    by_cases hb : b = 0
    · subst hb
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, zsmul_eq_mul]
      rw [← prod_insertPos i (fun p => (show deg0 R (k p) from c p).1)]
      push_cast
      ring
    · rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [dif_pos rfl, ε.aug_of_ne b hb y, zero_smul]), ε.aug_of_ne b hb y]
      simp

/-- A commutative ring in degree `0` as an E∞-algebra, over the Barratt–Eccles operad. For
`R = ℤ^X` with `X` finite it is the cochain algebra of the discrete space `X`. -/
def ringEInfinityAlgebra : EInfinityAlgebra.{0} :=
  ⟨BarrattEccles.operad, BarrattEccles.isEInfinity, augAlgebra BarrattEccles.augmentation R⟩

/-- The cochains of a two-point space, as an E∞-algebra. -/
def cochainsS0 : EInfinityAlgebra.{0} := ringEInfinityAlgebra (Fin 2 → ℤ)

/-- On the cochains of two points an ordering of two inputs acts as the pointwise product. -/
theorem cochainsS0_act_vertex (f g : Fin 2 → ℤ) (w : BarrattEccles.Word 2) :
    πR (cochainsS0.toAlgebra.act (n := 2)
        (BarrattEccles.ofChain 2 (Finsupp.single [w] (1 : ℤ))) ![ι0 f, ι0 g]) = f * g := by
  refine (πR_augAct BarrattEccles.augmentation _ _ _).trans ?_
  rw [Fin.prod_univ_two, show BarrattEccles.augmentation.aug 2
      (BarrattEccles.ofChain 2 (Finsupp.single [w] (1 : ℤ))) = 1 from ?_, one_smul]
  · exact congrArg₂ (· * ·) (πR_ι0 f) (πR_ι0 g)
  show ShuffleChains.eps (ShuffleChains.boundary (BarrattEccles.toChain 2 _)) = 1
  rw [BarrattEccles.toChain_ofChain_of_eps (by simp)]
  simp [ShuffleChains.boundaryList]

/-- The cochains of two points are not the zero algebra. -/
theorem cochainsS0_nontrivial : Nontrivial cochainsS0.toAlgebra.C.Total :=
  ⟨⟨(ι0 (1 : Fin 2 → ℤ) : Total (R0 (Fin 2 → ℤ))), 0, fun h => by
    have := congrArg πR h
    rw [πR_ι0] at this
    exact one_ne_zero (this.trans (map_zero (πR (R := Fin 2 → ℤ))))⟩⟩

/-- The zero complex is an algebra over every dg operad. -/
def zeroAlgebra (P : DGOperad.{0}) : P.Algebra where
  C := zeroComplex
  act {n} := 0
  act_of := by intros; exact ⟨0, Subsingleton.elim _ _⟩
  d_act := by intros; exact Subsingleton.elim _ _
  act_unit := by intros; exact Subsingleton.elim _ _
  act_relabel := by intros; exact Subsingleton.elim _ _
  act_comp := by intros; exact Subsingleton.elim _ _

/-- The degenerate E∞-algebra: the zero complex, with the only action an E∞ operad has on it. -/
theorem zeroAlgebra_isEInfinityAlgebra {P : DGOperad.{0}} (hP : P.IsEInfinity) :
    ∃ A : EInfinityAlgebra.{0}, A.operad = P ∧ Subsingleton A.toAlgebra.C.Total ∧
      ∀ B : P.Algebra, B.C = zeroComplex → Nonempty (B ≅ zeroAlgebra P) := by
  refine ⟨⟨P, hP, zeroAlgebra P⟩, rfl, inferInstanceAs (Subsingleton (Total zeroComplex)), ?_⟩
  intro B hB
  obtain ⟨C, _⟩ := B
  subst hB
  exact ⟨eqToIso (by
    congr 1
    funext n
    exact AddMonoidHom.ext fun x => MultilinearMap.ext fun c => Subsingleton.elim _ _)⟩

end EInfinityExamples

end CommutativeSanity

