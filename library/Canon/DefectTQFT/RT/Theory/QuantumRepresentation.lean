/-
The quantum representation of a topological field theory on decorated cobordisms, constructed
from mapping cylinders.
-/
import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.Lemmas.FurtherTheory.RTMappingClasses
import Canon.Lemmas.LinearAlgebra.ProjectiveGeneralLinearGroup

/-!
# The quantum representation

For a symmetric monoidal functor `Z` on decorated cobordisms, such as the theory of Reshetikhin
and Turaev, and a surface `S` without marked points, the mapping cylinder `M_f` of an
orientation-preserving diffeomorphism `f` of `S` is sent by `Z` to an automorphism `Z(M_f)` of
the state space.  It depends on the mapping class of `f` only, and composites go to
composites up to a non-zero scalar, so `f ↦ [Z(M_f)]` is a homomorphism from the mapping class
group to the projective general linear group of the state space.

## Main definitions

* `DefectTQFT.QuantumRepresentation.mappingCylinder`: the cobordism `M_f`.
* `DefectTQFT.quantumRepresentation`: the homomorphism `f ↦ [Z(M_f)]`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR
open FurtherTheory.RTMappingClasses
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {S : DecoratedSurface C}

namespace QuantumRepresentation

/-- A member of the group of diffeomorphisms of the surface of `S`, as a diffeomorphism. -/
def diffeomorphism (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier where
  toEquiv := f.1.toEquiv
  contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup f.2
  contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup f.2

/-- Every member of the group has a mapping cylinder: `[0, 1] × Σ` with the incoming end identified
with `Σ` through it, without ribbons. -/
theorem exists_isMappingCylinder (hS : S.marks = ∅)
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    ∃ M : DecoratedCobordism S S, M.IsMappingCylinder (diffeomorphism f) :=
  ⟨_, isMappingCylinder_plain hS hS (diffeomorphism f) f.2.1.1.2.2⟩

/-- A mapping cylinder `M_f` of `f`; every other one has the same image in a theory
(`FurtherTheory.RTMappingClasses.map_eq`). -/
def mappingCylinder (hS : S.marks = ∅)
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    DecoratedCobordism S S :=
  (exists_isMappingCylinder hS f).choose

/-- `M_f` is a mapping cylinder of `f`. -/
theorem isMappingCylinder_mappingCylinder (hS : S.marks = ∅)
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    (mappingCylinder hS f).IsMappingCylinder (diffeomorphism f) :=
  (exists_isMappingCylinder hS f).choose_spec

/-- The automorphism `Z(M_f)` of the state space. -/
def cylinderAutomorphism (hZ : IsGraphFunctor obj map μ ε) (hS : S.marks = ∅)
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    obj S ≃ₗ[k] obj S :=
  haveI := isIso_map hZ hS hS f.2.1.1.2.2 (isMappingCylinder_mappingCylinder hS f)
  (asIso (map (mappingCylinder hS f))).toLinearEquiv

/-- The class of `Z(M_{f g})` is the product of those of `Z(M_f)` and `Z(M_g)`. -/
theorem mk_cylinderAutomorphism_mul (hZ : IsGraphFunctor obj map μ ε) (hS : S.marks = ∅)
    (f g : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    (QuotientGroup.mk (cylinderAutomorphism hZ hS (f * g)) :
        LinearEquiv.ProjGenLinGroup k (obj S)) =
      QuotientGroup.mk (cylinderAutomorphism hZ hS f) *
        QuotientGroup.mk (cylinderAutomorphism hZ hS g) := by
  obtain ⟨a, ha⟩ := exists_smul_comp hZ hS hS hS g.2.1.1.2.2 f.2.1.1.2.2
    (isMappingCylinder_mappingCylinder hS g) (isMappingCylinder_mappingCylinder hS f)
    (Y := mappingCylinder hS (f * g)) (by
      convert isMappingCylinder_mappingCylinder hS (f * g) using 1
      exact Diffeomorph.ext fun x => rfl)
  rw [← QuotientGroup.mk_mul, LinearEquiv.mk_eq_mk_iff_exists_smul]
  exact ⟨a, fun x => congrArg (fun φ : obj S ⟶ obj S => φ.hom x) ha⟩

/-- A diffeomorphism isotopic to the identity has the identity. -/
theorem cylinderAutomorphism_of_isotopic (hZ : IsGraphFunctor obj map μ ε) (hS : S.marks = ∅)
    {f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)}
    (hf : f ∈ Surface.smoothIsotopicToOne S.surface.orientation (∅ : Set S.surface.carrier)) :
    cylinderAutomorphism hZ hS f = 1 := by
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := Surface.mem_smoothIsotopicToOne.1 hf
  have h := map_eq_id_of_isotopic hZ hS (f := ⟨diffeomorphism f, f.2.1.1.2.2⟩)
    ⟨fun t => ⟨diffeomorphism ⟨F t, hF t⟩, (hF t).1.1.2.2⟩, hFs,
      Subtype.ext (Diffeomorph.ext fun x => congrArg (fun e => e x) hF0),
      Subtype.ext (Diffeomorph.ext fun x => congrArg (fun e => e x) hF1)⟩
    (isMappingCylinder_mappingCylinder hS f)
  exact LinearEquiv.ext fun x => congrArg (fun φ : obj S ⟶ obj S => φ.hom x) h

end QuantumRepresentation

open QuantumRepresentation in
/-- The **quantum representation** of the field theory `Z = (obj, map, μ, ε)`, a symmetric
monoidal functor on decorated cobordisms, on the state space of a surface `S` without marked
points: the homomorphism from the mapping class group to the projective general linear group of
the state space which sends the class of a diffeomorphism `f` to the class of `Z(M_f)`, `M_f` the
mapping cylinder of `f`.  It is the only homomorphism whose value at every `f` is the class of the
operator of a mapping cylinder of `f` (`DefectTQFT.isQuantumRepresentation_iff_eq`).  For a
Reshetikhin–Turaev theory `Z` it is `quantumRepresentation Z.isGraphTQFT.1`.

See more: detcherry-kalfagianni-gromov-norm p.10
See more: alekseev-schomerus-representation-theory-chern p.17
Convention: generalised to every TQFT, the source's being `RT`; no marked points, so `PM(g,0)` is all of it; classes of diffeomorphisms stand for those of homeomorphisms; `M_f` is any mapping cylinder of `f`, of weight `0`, all with one image; right factor first. -/
def quantumRepresentation (hZ : IsGraphFunctor obj map μ ε) (S : DecoratedSurface C)
    (hS : S.marks = ∅) :
    Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      LinearEquiv.ProjGenLinGroup k (obj S) :=
  QuotientGroup.lift _
    (MonoidHom.mk' (fun f => QuotientGroup.mk (cylinderAutomorphism hZ hS f))
      (mk_cylinderAutomorphism_mul hZ hS))
    fun f hf => by
      rw [MonoidHom.mem_ker, MonoidHom.mk'_apply, cylinderAutomorphism_of_isotopic hZ hS hf]
      rfl

end DefectTQFT

end
