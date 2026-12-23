import Canon.DerivedGeometry.Representation.Tuple
import Canon.Lemmas.Comodule.Grothendieck
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The pieces of a complex of comodules

The pieces of a complex of comodules are comodules, and with the differential they form a
cochain complex of comodules, the homological degree `n` being the cohomological degree `-n`.  A
multilinear map in one variable is a family of linear maps of the pieces that commute with the
differentials, and it is equivariant exactly when these are maps of comodules.

## Main definitions

* `DerivedGeometry.ComoduleComplex.piece M n`, `DerivedGeometry.ComoduleComplex.toCochain M`;
* `DerivedGeometry.ComoduleComplex.component f`, `DerivedGeometry.ComoduleComplex.ofComponents g`:
  the two passages between maps in one variable and families of linear maps.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- The coaction on a piece exists. -/
theorem exists_pieceCoact (M : ComoduleComplex k H) (n : ℤ) :
    ∃ c : M.deg n →ₗ[k] M.deg n ⊗[k] H,
      (M.deg n).subtype.rTensor H ∘ₗ c = M.toComod.coact ∘ₗ (M.deg n).subtype ∧
      ((TensorProduct.assoc k (M.deg n) H H).toLinearMap ∘ₗ c.rTensor H ∘ₗ c =
        (Coalgebra.comul (R := k) (A := H)).lTensor (M.deg n) ∘ₗ c) ∧
      ((Coalgebra.counit (R := k) (A := H)).lTensor (M.deg n) ∘ₗ c =
        (TensorProduct.mk k (M.deg n) k).flip 1) :=
  Comod.exists_comod_of_injective M.toComod (M.deg n).subtype Subtype.val_injective
    fun y => M.coact_mem y.2

/-- The piece of degree `n` of a complex of comodules, as a comodule. -/
@[reducible] def piece (M : ComoduleComplex k H) (n : ℤ) : Comod.{u, u, u} k H where
  carrier := M.deg n
  coact := (M.exists_pieceCoact n).choose
  coassoc := (M.exists_pieceCoact n).choose_spec.2.1
  counit := (M.exists_pieceCoact n).choose_spec.2.2

/-- The coaction on a piece is that of the complex. -/
theorem rTensor_subtype_piece_coact (M : ComoduleComplex k H) (n : ℤ) (u : M.deg n) :
    (M.deg n).subtype.rTensor H ((M.piece n).coact u) = M.toComod.coact u.1 :=
  LinearMap.congr_fun (M.exists_pieceCoact n).choose_spec.1 u

/-- Tensoring with `H` the inclusion of a piece keeps it injective. -/
theorem injective_rTensor_subtype (M : ComoduleComplex k H) (n : ℤ) :
    Function.Injective ((M.deg n).subtype.rTensor H) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective

/-- A linear map of pieces through which the coactions commute is a map of comodules. -/
def pieceHom {M N : ComoduleComplex k H} {n m : ℤ} (g : M.deg n →ₗ[k] N.deg m)
    (hg : ∀ u, N.toComod.coact (g u).1 =
      ((N.deg m).subtype ∘ₗ g).rTensor H ((M.piece n).coact u)) :
    M.piece n ⟶ N.piece m :=
  Comod.ofHom (M := M.piece n) (N := N.piece m) g (LinearMap.ext fun u => by
    refine N.injective_rTensor_subtype m ?_
    refine (N.rTensor_subtype_piece_coact m (g u)).trans ((hg u).trans ?_)
    rw [LinearMap.rTensor_comp]
    rfl)

/-- A map of pieces respects the coactions of the complexes. -/
theorem coact_hom_apply {M N : ComoduleComplex k H} {n m : ℤ} (g : M.piece n ⟶ N.piece m)
    (u : M.deg n) : N.toComod.coact (Comod.Hom.toLinearMap g u).1 =
      ((N.deg m).subtype ∘ₗ Comod.Hom.toLinearMap g).rTensor H ((M.piece n).coact u) := by
  rw [← N.rTensor_subtype_piece_coact m (Comod.Hom.toLinearMap g u),
    LinearMap.rTensor_comp_apply]
  exact congrArg _ (Comod.Hom.comm_apply g u)

/-- The differential between two pieces of consecutive degrees. -/
def pieceD (M : ComoduleComplex k H) (n m : ℤ) (h : m = n - 1) : M.piece n ⟶ M.piece m :=
  pieceHom ((M.diff ∘ₗ (M.deg n).subtype).codRestrict (M.deg m)
      fun u => h ▸ M.d_mem u.2) fun u => by
    rw [LinearMap.subtype_comp_codRestrict, LinearMap.rTensor_comp_apply,
      rTensor_subtype_piece_coact]
    exact Comod.Hom.comm_apply M.d u.1

/-- The cochain complex of the pieces. -/
def toCochain (M : ComoduleComplex k H) : CochainComplex (Comod.{u, u, u} k H) ℤ :=
  CochainComplex.of (fun i => M.piece (-i)) (fun i => M.pieceD _ _ (by omega)) fun i =>
    Comod.hom_ext (LinearMap.ext fun u : M.deg (-i) => Subtype.ext (M.diff_diff u.1))

/-- An element of a term of the cochain complex, in the complex. -/
def toCochainVal (M : ComoduleComplex k H) (i : ℤ) (u : (M.toCochain.X i).carrier) :
    M.toComod.carrier :=
  (show M.deg (-i) from u).1

/-- The differential of the cochain complex is the differential. -/
theorem toCochainVal_d (M : ComoduleComplex k H) (i : ℤ) (u : (M.toCochain.X i).carrier) :
    M.toCochainVal (i + 1) (Comod.Hom.toLinearMap (M.toCochain.d i (i + 1)) u) =
      M.diff (M.toCochainVal i u) := by
  have h : M.toCochain.d i (i + 1) = M.pieceD (-i) (-(i + 1)) (by omega) :=
    CochainComplex.of_d (fun i => M.piece (-i))
      (fun i => M.pieceD (-i) (-(i + 1)) (by omega)) i
  rw [h]
  rfl

/-- The differential into a term of the cochain complex is the differential. -/
theorem toCochainVal_d_pred (M : ComoduleComplex k H) (i : ℤ)
    (u : (M.toCochain.X (i - 1)).carrier) :
    M.toCochainVal i (Comod.Hom.toLinearMap (M.toCochain.d (i - 1) i) u) =
      M.diff (M.toCochainVal (i - 1) u) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  revert u
  rw [add_sub_cancel_right]
  exact M.toCochainVal_d j

section components

variable {p : ℕ} {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
  {M : Fin p → ComoduleComplex k H} {S : Finset (Fin p)} {N : ComoduleComplex k H}
  (f : MultilinearMap φ (fun b => (M b).toDGModule) S N.toDGModule) {a : Fin p} (hS : S = {a})

include hS in
/-- A map in one variable sends an element of degree `n` to one of degree `n`. -/
theorem single_mem (n : ℤ) (u : (M a).deg n) : f.single a n u.1 u.2 ∈ N.deg n := by
  have h := f.mem' (DGModule.slot (fun b => (M b).toDGModule.zeroHomog) a ⟨n, u.1, u.2⟩)
  subst hS
  simp only [Finset.sum_singleton, DGModule.slot, Function.update_self] at h
  exact h

/-- The component of degree `n` of a map in one variable. -/
def component (n : ℤ) : (M a).deg n →ₗ[k] N.deg n where
  toFun u := ⟨f.single a n u.1 u.2, single_mem f hS n u⟩
  map_add' u v := Subtype.ext (f.map_add' (hS ▸ Finset.mem_singleton_self a) _ u.1 v.1 u.2 v.2)
  map_smul' c u := Subtype.ext (map_smul_slot f (hS ▸ Finset.mem_singleton_self a) _ c u)

/-- A map in one variable is given by its components. -/
theorem toFun_eq_component (x : ∀ b, (M b).toDGModule.Homog) :
    f.toFun x = (component f hS (x a).degree ⟨(x a).val, (x a).mem⟩).1 := by
  refine f.congr' fun b hb => ?_
  subst hS
  obtain rfl := Finset.mem_singleton.1 hb
  simp

/-- The components commute with the differentials. -/
theorem diff_component (n m : ℤ) (h : m = n - 1) (u : (M a).deg n) :
    N.diff (component f hS n u).1 =
      (component f hS m ⟨(M a).diff u.1, h ▸ (M a).d_mem u.2⟩).1 := by
  subst h
  subst hS
  refine (f.d_apply' _).trans ?_
  rw [Finset.sum_singleton]
  simp [before, component, MultilinearMap.single, DGModule.Homog.boundary]

/-- The value on expansions of a map in one variable. -/
theorem valueOnExpansions_eq (x : ∀ b, (M b).toDGModule.Homog)
    (E : ∀ b : {b // b ∈ S}, Expansion (M b) (x b).degree) (ha : a ∈ S) :
    valueOnExpansions f x E = ((N.deg (x a).degree).subtype ∘ₗ component f hS (x a).degree).rTensor H
      (E ⟨a, ha⟩).toTensor := by
  subst hS
  let _ : Unique {b // b ∈ ({a} : Finset (Fin p))} :=
    { default := ⟨a, ha⟩, uniq := fun b => Subtype.ext (Finset.mem_singleton.1 b.2) }
  rw [Expansion.toTensor, map_sum, valueOnExpansions]
  refine Fintype.sum_equiv (Equiv.piUnique fun b => Fin (E b).1) _ _ fun c => ?_
  rw [LinearMap.rTensor_tmul, Fintype.prod_unique]
  congr 1
  refine f.congr' fun b hb => ?_
  obtain rfl := Finset.mem_singleton.1 hb
  rw [replaceAt_of_mem _ _ hb, DGModule.slot, Function.update_self]
  rfl

variable {f} in
/-- The components of an equivariant map respect the coactions. -/
theorem coact_component (hf : IsEquivariant f) (n : ℤ) (u : (M a).deg n) :
    N.toComod.coact (component f hS n u).1 =
      ((N.deg n).subtype ∘ₗ component f hS n).rTensor H (((M a).piece n).coact u) := by
  have ha : a ∈ S := hS ▸ Finset.mem_singleton_self a
  have key : ∀ (x : ∀ b, (M b).toDGModule.Homog) (z : (M a).toDGModule.Homog), x a = z →
      N.toComod.coact (component f hS z.degree ⟨z.val, z.mem⟩).1 =
        ((N.deg z.degree).subtype ∘ₗ component f hS z.degree).rTensor H
          (((M a).piece z.degree).coact ⟨z.val, z.mem⟩) := by
    rintro x z rfl
    choose E hE using fun b : {b // b ∈ S} => exists_expands (M b.1) (x b.1).mem
    rw [← toFun_eq_component f hS x, hf x E hE, valueOnExpansions_eq f hS x E ha]
    refine congrArg _ ((M a).injective_rTensor_subtype _ ?_)
    rw [rTensor_subtype_piece_coact]
    exact (hE ⟨a, ha⟩).symm
  exact key (DGModule.slot (fun b => (M b).toDGModule.zeroHomog) a ⟨n, u.1, u.2⟩) ⟨n, u.1, u.2⟩
    (Function.update_self ..)

/-- A map in one variable with equivariant components is equivariant. -/
theorem isEquivariant_of_component
    (hg : ∀ n (u : (M a).deg n), N.toComod.coact (component f hS n u).1 =
      ((N.deg n).subtype ∘ₗ component f hS n).rTensor H (((M a).piece n).coact u)) :
    IsEquivariant f := by
  intro x E hE
  have ha : a ∈ S := hS ▸ Finset.mem_singleton_self a
  rw [valueOnExpansions_eq f hS x E ha, toFun_eq_component f hS, hg]
  refine congrArg _ ((M a).injective_rTensor_subtype _ ?_)
  rw [rTensor_subtype_piece_coact]
  exact hE ⟨a, ha⟩

end components

section ofComponents

variable {p : ℕ} (φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj)
  {M : Fin p → ComoduleComplex k H} {S : Finset (Fin p)} {N : ComoduleComplex k H}
  {a : Fin p} (hS : S = {a}) (g : ∀ n, (M a).deg n →ₗ[k] N.deg n)
  (hd : ∀ n (u : (M a).deg n),
    N.diff (g n u).1 = (g (n - 1) ⟨(M a).diff u.1, (M a).d_mem u.2⟩).1)

/-- A family of linear maps of the pieces, on one homogeneous element. -/
def evalHomog (z : (M a).toDGModule.Homog) : N.toComod.carrier :=
  (g z.degree ⟨z.val, z.mem⟩).1

/-- The map in one variable with given components. -/
def ofComponents : MultilinearMap φ (fun b => (M b).toDGModule) S N.toDGModule where
  toFun x := evalHomog g (x a)
  mem' x := by
    subst hS
    rw [Finset.sum_singleton]
    exact (g _ _).2
  congr' {x y} h := congrArg (evalHomog g) (h a (hS ▸ Finset.mem_singleton_self a))
  map_add' {b} hb x n u v hu hv := by
    subst hS
    obtain rfl := Finset.mem_singleton.1 hb
    simp only [DGModule.slot, Function.update_self]
    exact congrArg Subtype.val (map_add (g n) ⟨u, hu⟩ ⟨v, hv⟩)
  map_smul' {b} hb x e r hr := by
    subst hS
    obtain rfl := Finset.mem_singleton.1 hb
    simp only [DGModule.slot, Function.update_self]
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul,
        show φ.toAlgHom r = r from AlgHom.commutes φ.toAlgHom r]
      have key : ∀ (m : ℤ) (_ : m = (x b).degree) (hm : r • (x b).val ∈ (M b).deg m),
          (g m ⟨r • (x b).val, hm⟩).1 = r • (g (x b).degree ⟨(x b).val, (x b).mem⟩).1 := by
        rintro m rfl hm
        exact congrArg Subtype.val (map_smul (g (x b).degree) r ⟨(x b).val, (x b).mem⟩)
      exact key _ (zero_add _) _
    · obtain rfl : r = 0 := eq_zero_of_mem_groundDeg k he hr
      simp only [evalHomog, DGModule.Homog.smul, zero_smul, map_zero, smul_zero]
      exact congrArg Subtype.val (map_zero (g (e + (x b).degree)))
  d_apply' x := by
    subst hS
    rw [Finset.sum_singleton]
    simp only [DGModule.slot, Function.update_self, before, Finset.sum_singleton, lt_irrefl,
      if_false, Int.negOnePow_zero, Units.val_one, one_smul]
    exact hd _ _

/-- The components of the map with given components. -/
theorem component_ofComponents (n : ℤ) :
    component (ofComponents φ hS g hd) hS n = g n :=
  LinearMap.ext fun u => Subtype.ext <| by
    change evalHomog g
      (DGModule.slot (fun b => (M b).toDGModule.zeroHomog) a ⟨n, u.1, u.2⟩ a) = (g n u).1
    rw [DGModule.slot, Function.update_self]
    rfl

end ofComponents

end DerivedGeometry.ComoduleComplex
