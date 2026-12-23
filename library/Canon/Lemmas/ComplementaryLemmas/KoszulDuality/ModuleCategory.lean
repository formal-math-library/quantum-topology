import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Canon.DerivedGeometry.DG.HomComplex
import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# The differential graded category of differential graded modules

The morphisms between two differential graded modules over `A` are the finite sums of maps of the
several degrees, which are linear up to the Koszul sign; they form a differential graded category.

## Main definitions

* `ComplementaryLemmas.KoszulDuality.DGModuleCat A`: the differential graded category of differential
  graded modules over `A`.
-/

universe u v

open CategoryTheory

namespace ComplementaryLemmas.KoszulDuality

open DerivedGeometry DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] (A : DGAlgCat.{u} k)

/-- The objects of the differential graded category of differential graded modules over `A`. -/
structure DGModuleCat where
  /-- The module. -/
  module : DGModule A

variable {A}

/-- The scalars act on a differential graded module through the algebra. -/
abbrev scalarModule (N : DGModule A) : Module k N.carrier :=
  Module.compHom N.carrier (algebraMap k A.carrier)

attribute [local instance] scalarModule

theorem scalar_smul (N : DGModule A) (c : k) (x : N.carrier) :
    c • x = algebraMap k A.carrier c • x :=
  rfl

theorem d_scalar_smul (N : DGModule A) (c : k) (x : N.carrier) : N.d (c • x) = c • N.d x := by
  have h : A.d (1 : A.carrier) = 0 := by
    simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
  rw [scalar_smul, N.d_smul x (SetLike.algebraMap_mem_graded A.deg c), Int.negOnePow_zero,
    Units.val_one, one_smul, Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero, zero_smul,
    zero_add, scalar_smul, Algebra.algebraMap_eq_smul_one]

/-- The part of degree `n` of a module, over the scalars. -/
def scalarDeg (N : DGModule A) (n : ℤ) : Submodule k N.carrier where
  toAddSubmonoid := (N.deg n).toAddSubmonoid
  smul_mem' c x hx := by
    have := N.smul_mem (SetLike.algebraMap_mem_graded A.deg c) hx
    rwa [zero_add] at this

/-- The maps of degree `n`, over the scalars. -/
def homPart (M N : DGModule A) (n : ℤ) : Submodule k (M.carrier →+ N.carrier) where
  toAddSubmonoid := (gradedHom M N n).toAddSubmonoid
  smul_mem' c f hf := by
    refine ⟨fun hx => (scalarDeg N _).smul_mem c (hf.1 hx), fun {e a} ha x => ?_⟩
    rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hf.2 ha, scalar_smul, scalar_smul,
      smul_comm, smul_smul, smul_smul, Algebra.commutes]

/-- The value at an element, over the scalars. -/
def evalAt {M : DGModule A} (N : DGModule A) (x : M.carrier) :
    (M.carrier →+ N.carrier) →ₗ[k] N.carrier where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem iSupIndep_homPart (M N : DGModule A) : iSupIndep (homPart M N) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro f hf hf'
  ext x
  refine M.induction_on (C := fun x => f x = 0) x (map_zero f) (fun p x hx => ?_)
    fun x y hx hy => by rw [map_add, hx, hy, add_zero]
  have hN : iSupIndep (scalarDeg N) :=
    DirectSum.IsInternal.submodule_iSupIndep (A := scalarDeg N) N.isInternal
  have hle : (⨆ (m : ℤ) (_ : m ≠ n), homPart M N m) ≤
      (⨆ (q : ℤ) (_ : q ≠ p + n), scalarDeg N q).comap (evalAt N x) :=
    iSup₂_le fun m hm g hg => Submodule.mem_iSup_of_mem (p + m)
      (Submodule.mem_iSup_of_mem (fun h => hm (by omega)) (hg.1 hx))
  exact Submodule.disjoint_def.1 (iSupIndep_def.1 hN (p + n)) _ (hf.1 hx) (hle hf')

/-- The finite sums of maps of several degrees. -/
def homTotal (M N : DGModule A) : Submodule k (M.carrier →+ N.carrier) := ⨆ n, homPart M N n

theorem homPart_le_homTotal (M N : DGModule A) (n : ℤ) : homPart M N n ≤ homTotal M N :=
  le_iSup (homPart M N) n

theorem comp_mem_homTotal {L M N : DGModule A} {f : L.carrier →+ M.carrier}
    {g : M.carrier →+ N.carrier} (hf : f ∈ homTotal L M) (hg : g ∈ homTotal M N) :
    g.comp f ∈ homTotal L N := by
  refine Submodule.iSup_induction _ (motive := fun f => g.comp f ∈ homTotal L N) hf
    (fun n f hf => ?_) ?_ ?_
  · refine Submodule.iSup_induction _ (motive := fun g => g.comp f ∈ homTotal L N) hg
      (fun m g hg => Submodule.mem_iSup_of_mem (n + m) (comp_mem_gradedHom hg hf)) ?_ ?_
    · rw [AddMonoidHom.zero_comp]
      exact zero_mem _
    · intro g g' h h'
      rw [AddMonoidHom.add_comp]
      exact add_mem h h'
  · rw [AddMonoidHom.comp_zero]
    exact zero_mem _
  · intro f f' h h'
    rw [AddMonoidHom.comp_add]
    exact add_mem h h'

theorem map_scalar_smul {M N : DGModule A} {f : M.carrier →+ N.carrier} (hf : f ∈ homTotal M N)
    (c : k) (x : M.carrier) : f (c • x) = c • f x := by
  refine Submodule.iSup_induction _ (motive := fun f => f (c • x) = c • f x) hf
    (fun n f hf => ?_) ?_ ?_
  · rw [scalar_smul, scalar_smul, hf.2 (SetLike.algebraMap_mem_graded A.deg c), mul_zero,
      Int.negOnePow_zero, Units.val_one, one_smul]
  · rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, smul_zero]
  · intro f g hf hg
    rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf, hg, smul_add]

theorem id_mem_gradedHom (M : DGModule A) : AddMonoidHom.id M.carrier ∈ gradedHom M M 0 :=
  ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩

namespace DGModuleCat

instance : Category (DGModuleCat A) where
  Hom M N := homTotal M.module N.module
  id M := ⟨AddMonoidHom.id _, homPart_le_homTotal _ _ 0 (id_mem_gradedHom M.module)⟩
  comp f g := ⟨g.1.comp f.1, comp_mem_homTotal f.2 g.2⟩

instance : Preadditive (DGModuleCat A) where
  homGroup M N := inferInstanceAs (AddCommGroup (homTotal M.module N.module))
  add_comp _ _ _ _ _ g := Subtype.ext (AddMonoidHom.comp_add g.1 _ _)
  comp_add _ _ _ f _ _ := Subtype.ext (AddMonoidHom.add_comp _ _ f.1)

instance : Linear k (DGModuleCat A) where
  homModule M N := inferInstanceAs (Module k (homTotal M.module N.module))
  smul_comp _ _ _ c f g := Subtype.ext (AddMonoidHom.ext fun x => map_scalar_smul g.2 c (f.1 x))
  comp_smul _ _ _ _ _ _ := rfl

/-- The morphisms of degree `n`. -/
def homDeg (M N : DGModuleCat A) (n : ℤ) : Submodule k (M ⟶ N) :=
  (homPart M.module N.module n).comap (homTotal M.module N.module).subtype

theorem isInternal_homDeg (M N : DGModuleCat A) : DirectSum.IsInternal (homDeg M N) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · have h : ((homTotal M.module N.module).mapIic ∘ homDeg M N) =
        fun n => ⟨homPart M.module N.module n, homPart_le_homTotal _ _ n⟩ := by
      ext n f
      show f ∈ ((homPart M.module N.module n).comap _).map _ ↔ _
      rw [Submodule.map_comap_subtype, inf_of_le_right (homPart_le_homTotal _ _ n)]
    rw [← iSupIndep_map_orderIso_iff (homTotal M.module N.module).mapIic, h]
    exact .of_coe_Iic_comp (iSupIndep_homPart M.module N.module)
  · refine Submodule.map_injective_of_injective (homTotal M.module N.module).injective_subtype ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    refine iSup_congr fun n => ?_
    show ((homPart M.module N.module n).comap _).map _ = _
    rw [Submodule.map_comap_subtype, inf_of_le_right (homPart_le_homTotal _ _ n)]

noncomputable instance (M N : DGModuleCat A) : DirectSum.Decomposition (homDeg M N) :=
  (isInternal_homDeg M N).chooseDecomposition

/-- The differential of the maps of degree `n`. -/
def homDLinear (M N : DGModuleCat A) (n : ℤ) : homDeg M N n →ₗ[k] (M ⟶ N) where
  toFun f := ⟨homD M.module N.module n f.1.1, homPart_le_homTotal _ _ (n - 1) (homD_mem _ _ f.2)⟩
  map_add' f g := Subtype.ext (map_add (homD M.module N.module n) f.1.1 g.1.1)
  map_smul' c f := Subtype.ext (AddMonoidHom.ext fun x => by
    show N.module.d (c • f.1.1 x) - (n.negOnePow : ℤ) • c • f.1.1 (M.module.d x) =
      c • (N.module.d (f.1.1 x) - (n.negOnePow : ℤ) • f.1.1 (M.module.d x))
    rw [d_scalar_smul, smul_sub, smul_comm c])

/-- The differential. -/
noncomputable def differential (M N : DGModuleCat A) : (M ⟶ N) →ₗ[k] (M ⟶ N) :=
  DirectSum.toModule k ℤ (M ⟶ N) (homDLinear M N) ∘ₗ
    (DirectSum.decomposeLinearEquiv (homDeg M N)).toLinearMap

theorem differential_of_mem {M N : DGModuleCat A} {n : ℤ} {f : M ⟶ N} (hf : f ∈ homDeg M N n) :
    differential M N f = homDLinear M N n ⟨f, hf⟩ := by
  obtain ⟨f, rfl⟩ : ∃ g : homDeg M N n, g.1 = f := ⟨⟨f, hf⟩, rfl⟩
  simp only [differential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of k,
    DirectSum.toModule_lof]

theorem differential_mem {M N : DGModuleCat A} {n : ℤ} {f : M ⟶ N} (hf : f ∈ homDeg M N n) :
    differential M N f ∈ homDeg M N (n - 1) := by
  rw [differential_of_mem hf]
  exact homD_mem M.module N.module hf

noncomputable instance : ChainDGCategory k (DGModuleCat A) where
  homDeg := homDeg
  decomposition _ _ := inferInstance
  d := differential
  d_mem := differential_mem
  d_d {M N} f := by
    induction f using DirectSum.Decomposition.inductionOn (homDeg M N) with
    | zero => rw [map_zero, map_zero]
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | homogeneous f =>
      rw [differential_of_mem (differential_mem f.2)]
      refine Subtype.ext ?_
      show homD _ _ _ (differential M N f.1).1 = 0
      rw [differential_of_mem f.2]
      exact homD_homD M.module N.module _ f.1.1
  id_mem M := id_mem_gradedHom M.module
  comp_mem hf hg := comp_mem_gradedHom hg hf
  d_comp {L M N q} f g hg := by
    induction f using DirectSum.Decomposition.inductionOn (homDeg L M) with
    | zero => simp only [Limits.zero_comp, map_zero, smul_zero, add_zero]
    | add f f' hf hf' =>
      rw [Preadditive.add_comp, map_add, hf, hf', map_add, Preadditive.add_comp,
        Preadditive.add_comp, smul_add]
      abel
    | @homogeneous n f =>
      rw [differential_of_mem (comp_mem_gradedHom hg f.2), differential_of_mem hg,
        differential_of_mem f.2]
      exact Subtype.ext (homD_comp q n g.1 f.1.1)

end DGModuleCat

end ComplementaryLemmas.KoszulDuality
