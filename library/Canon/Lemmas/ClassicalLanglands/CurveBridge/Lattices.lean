/-
The lattice family of a vector bundle on a smooth projective curve.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.GenericFibre
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Basic

/-!
# The lattices of a vector bundle

On a smooth projective connected curve over an algebraically closed field `k`, the stalks of a
module with frames form a lattice family in its generic fibre, a vector space over the function
field, indexed by the places; the global sections are the intersection of the family.

## Main definitions

* `CurveBridge.fibreModule`, `CurveBridge.lattice`, `CurveBridge.globalSectionsEquiv`.

## Main results

* `CurveBridge.isLatticeFamily_lattice`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) (M : X.Modules)

/-- The generic fibre as a vector space over the constants. -/
abbrev fibreModule : Module k (GenericFibre M) :=
  letI := functionFieldAlgebra f
  Module.compHom (GenericFibre M) (algebraMap k X.functionField)

/-- The constants act through the function field. -/
theorem fibreModule_isScalarTower :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    IsScalarTower k X.functionField (GenericFibre M) :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  .of_algebraMap_smul fun _ _ ↦ rfl

variable {M}

/-- The stalk in the generic fibre is stable under the local ring. -/
theorem smul_mem_stalkSubgroup {x : X} {a : X.functionField}
    (ha : a ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) {v : GenericFibre M}
    (hv : v ∈ stalkSubgroup M x) : a • v ∈ stalkSubgroup M x := by
  obtain ⟨U, hU, s, rfl⟩ := mem_stalkSubgroup.mp hv
  obtain ⟨t, rfl⟩ := ha
  obtain ⟨W, hW, b, rfl⟩ := X.presheaf.exists_germ_eq t
  have : Nonempty W := ⟨⟨x, hW⟩⟩
  have : Nonempty U := ⟨⟨x, hU⟩⟩
  have : Nonempty (W ⊓ U : X.Opens) := ⟨⟨x, hW, hU⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField X hW b,
    ← toFibre_res (inf_le_right : W ⊓ U ≤ U) s,
    ← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (inf_le_left : W ⊓ U ≤ W)) _
      (genericPoint_mem (W ⊓ U)) b]
  exact (toFibre_smul (M := M) (U := W ⊓ U)
    (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op b)
    (M.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op s)) ▸
    toFibre_mem_stalkSubgroup (M := M) (U := W ⊓ U) _ ⟨hW, hU⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f]

variable (M) in
/-- The lattice of a module at a place: its stalk at the closed point of the place. -/
def lattice :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    Place k X.functionField → Submodule k (GenericFibre M) :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  fun P ↦
  { toAddSubmonoid := (stalkSubgroup M ((placeEquiv f).symm P).1).toAddSubmonoid
    smul_mem' c _ hv := smul_mem_stalkSubgroup (M := M)
      (show algebraMap k X.functionField c ∈ _ from
        (toPlace f ((placeEquiv f).symm P)).algebraMap_mem c) hv }

/-- The lattice at the place of a closed point. -/
theorem mem_lattice_toPlace {x : closedPoints X} {v : GenericFibre M} :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    v ∈ lattice f M (toPlace f x) ↔ v ∈ stalkSubgroup M x.1 := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  change v ∈ stalkSubgroup M ((placeEquiv f).symm (placeEquiv f x)).1 ↔ _
  rw [Equiv.symm_apply_apply]

/-- The lattices at the points of the open of a frame are those of the basis of the frame. -/
theorem lattice_eq_basisLattice {ι : Type*} [Fintype ι] {U : X.Opens} [Nonempty U]
    {e : ι → Γ(M, U)} (he : IsFrame M e) (x : closedPoints X) (hx : x.1 ∈ U) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    haveI := fibreModule_isScalarTower f M
    lattice f M (toPlace f x) = CurveField.basisLattice he.fibreBasis (toPlace f x) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have := fibreModule_isScalarTower f M
  refine Submodule.ext fun v ↦ ?_
  rw [mem_lattice_toPlace, he.mem_stalkSubgroup_iff hx, CurveField.mem_basisLattice]
  exact forall_congr' fun i ↦ (mem_toPlace_ring_iff f x _).symm

omit [Field k] in
/-- Any frame has as many members as the dimension of the generic fibre. -/
theorem finrank_eq_card {M : X.Modules} {ι : Type*} [Fintype ι] {U : X.Opens} [Nonempty U] {e : ι → Γ(M, U)}
    (he : IsFrame M e) : finrank X.functionField (GenericFibre M) = Fintype.card ι :=
  Module.finrank_eq_card_basis he.fibreBasis

/-- The stalks of a module with frames form a lattice family. -/
theorem isLatticeFamily_lattice (hM : HasFrames M) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    haveI := fibreModule_isScalarTower f M
    CurveField.IsLatticeFamily (lattice f M) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have := fibreModule_isScalarTower f M
  have hreindex {ι : Type} (b : Basis ι X.functionField (GenericFibre M))
      (σ : ι ≃ Fin (finrank X.functionField (GenericFibre M))) (P : Place k X.functionField) :
      CurveField.basisLattice (b.reindex σ) P = CurveField.basisLattice b P := by
    ext v
    simp only [CurveField.mem_basisLattice, Basis.repr_reindex_apply]
    exact (σ.symm.surjective.forall (p := fun i ↦ b.repr v i ∈ P.ring)).symm
  constructor
  · intro P
    obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    obtain ⟨U, hx, n, e, he⟩ := hM x.1
    have : Nonempty U := ⟨⟨_, hx⟩⟩
    refine ⟨he.fibreBasis.reindex
      (finCongr ((finrank_eq_card he).trans (Fintype.card_fin n)).symm), ?_⟩
    rw [hreindex]
    exact lattice_eq_basisLattice f he x hx
  · obtain ⟨U, hx, n, e, he⟩ := hM (genericPoint X)
    have : Nonempty U := ⟨⟨_, hx⟩⟩
    refine ⟨he.fibreBasis.reindex
      (finCongr ((finrank_eq_card he).trans (Fintype.card_fin n)).symm), ?_⟩
    refine ((((finite_compl_of_nonempty f U ⟨_, hx⟩).preimage
      (f := (Subtype.val : closedPoints X → X)) Subtype.val_injective.injOn).image
        (placeEquiv f))).subset ?_
    intro P hP
    obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    refine ⟨x, ⟨trivial, fun hxU ↦ hP ?_⟩, rfl⟩
    rw [hreindex]
    exact lattice_eq_basisLattice f he x hxU

/-- A vector in all lattices lies in the stalk at every point. -/
theorem mem_stalkSubgroup_of_forall_mem_lattice {v : GenericFibre M}
    (hv : letI := functionFieldAlgebra f
      letI := fibreModule f M
      ∀ P, v ∈ lattice f M P) (x : X) : v ∈ stalkSubgroup M x := by
  rcases eq_genericPoint_or_isClosed f x with rfl | hx
  · obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    exact toFibre_mem_stalkSubgroup s hU
  · exact (mem_lattice_toPlace f (x := ⟨x, hx⟩)).mp (hv _)

/-- The global sections of a module with frames are the intersection of its lattices. -/
def globalSectionsEquiv (hM : HasFrames M) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    Γ(M, ⊤) ≃+ CurveField.H0 (lattice f M) :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  AddEquiv.ofBijective
    ((toFibre M ⊤).codRestrict (CurveField.H0 (lattice f M)).toAddSubgroup fun s ↦
      (Submodule.mem_iInf _).mpr fun _ ↦ toFibre_mem_stalkSubgroup s trivial)
    ⟨fun _ _ h ↦ toFibre_injective hM ⊤ (congrArg Subtype.val h), fun v ↦ by
      obtain ⟨s, hs⟩ := exists_toFibre_eq hM ⊤ fun x _ ↦
        mem_stalkSubgroup_of_forall_mem_lattice f ((Submodule.mem_iInf _).mp v.2) x
      exact ⟨s, Subtype.ext hs⟩⟩

end ClassicalLanglands.CurveBridge
