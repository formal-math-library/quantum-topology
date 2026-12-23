/-
The disks among the surfaces as a part on some vertices of a coCartesian fibration.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Bridge.Proofs.InfinityCat.SliceCoCartesian
import Canon.FactorizationHomology.SurfaceDisks
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# The disks as a part of the surfaces

The disks are the part of the surfaces on the families of disjoint unions of planes.  The
structure map of the surfaces is a coCartesian fibration and every map of pointed finite sets
lifts at a family of disks to a coCartesian edge that ends at a family of disks.  So in the disks
over a family of surfaces those over the identity of the index set are right anodyne.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.IsDisksVertex`
* `FactorizationHomology.Mfld2Op.fullSubcomplex_isDisksVertex`
* `FactorizationHomology.Mfld2Op.isCoCartesianFibration`
* `FactorizationHomology.Mfld2Op.rightAnodyne_fibre_disksSlice`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Mfld2Op

variable (s : Bool)

/-- The vertices of the families all of whose members are disjoint unions of planes. -/
def IsDisksVertex (v : (Mfld2Op.{u} s).1 _⦋0⦌) : Prop :=
  ∀ i, Surface.IsDiskUnion false ((family v).2 i)

/-- The part of the surfaces on the families of disks is the subcategory of disks. -/
theorem fullSubcomplex_isDisksVertex :
    (Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s) = Disk2Op s false := by
  refine Subfunctor.ext (funext fun m => Set.ext fun σ => ⟨fun h v => ?_, fun h i => h _⟩)
  have e : v = SimplexCategory.const ⦋0⦌ m.unop (v.toOrderHom 0) := by
    ext k : 3
    exact congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
  exact e ▸ h _

theorem quasicategory : SSet.Quasicategory (Mfld2Op.{u} s).1 :=
  OperadicNerve.quasicategory (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)

/-- The structure map of the surfaces is a coCartesian fibration. -/
theorem isCoCartesianFibration : IsCoCartesianFibration (Mfld2Op.{u} s).2 :=
  isCoCartesianFibration_proj _ _
    (let ⟨S₀, _, h, hu⟩ := Surface.exists_empty.{u} s false; ⟨S₀, h, hu⟩)
    fun A B => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
      ⟨S, inl, inr, h⟩

/-- A map of pointed finite sets has, at a family of disks, a coCartesian lift that ends at a
family of disks. -/
theorem exists_disks_lift (v : (Mfld2Op.{u} s).1 _⦋0⦌) (f : NFin.{u + 1} _⦋1⦌)
    (hf : NFin.δ 1 f = (Mfld2Op.{u} s).2.app _ v) (hv : IsDisksVertex s v) :
    ∃ e : (Mfld2Op.{u} s).1 _⦋1⦌, (Mfld2Op.{u} s).1.δ 1 e = v ∧
      (Mfld2Op.{u} s).2.app _ e = f ∧ IsCoCartesianEdge (Mfld2Op.{u} s).2 e ∧
        IsDisksVertex s ((Mfld2Op.{u} s).1.δ 0 e) := by
  have hf' : NFin.δ 1 f = NFin.pt (family v).1 := by
    rw [hf]
    exact (congrArg _ (vertex_family v).symm).trans (proj_app_vertex (family v))
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  obtain ⟨Y, e, hY, he, hcc⟩ := exists_isCoCartesianEdge_edge (Surface.forget.{u} s)
    (Surface.continuous_comp.{u} s) (Surface.IsDiskUnion false)
    (Surface.exists_empty.{u} s false)
    (fun A B => Surface.exists_sum_of_isDiskUnion A B) (family v) hv α
  refine ⟨edge e, (δ_one_edge e).trans (vertex_family v), (proj_app_edge e).trans (by rw [he]),
    hcc, ?_⟩
  have h0 : (Mfld2Op.{u} s).1.δ 0 (edge e) = vertex (Fam.ofFn _ _ Y) := δ_zero_edge e
  rw [h0]
  exact fun i => hY i

/-- In the disks over a family of surfaces those over the identity of its index set are right
anodyne. -/
theorem rightAnodyne_fibre_disksSlice (x : (Mfld2Op.{u} s).1 _⦋0⦌) :
    SSet.rightAnodyne (fibre (slicePart (Mfld2Op.{u} s).2 x (IsDisksVertex s))
      (SSet.overVertex.idVertex ((Mfld2Op.{u} s).2.app _ x))).ι :=
  rightAnodyne_fibre_slicePart (isCoCartesianFibration s)
    (fun v => isCoCartesianEdge_σ_zero (isCoCartesianFibration s).1 v) (exists_disks_lift s)

end FactorizationHomology.Mfld2Op
