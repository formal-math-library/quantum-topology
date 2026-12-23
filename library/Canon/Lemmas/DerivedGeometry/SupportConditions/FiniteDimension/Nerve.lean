/-
Groupoids in affine schemes through their nerves.
-/
import Canon.Lemmas.Homology.FiniteSetCochains
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.RingHom.Flat

/-!
# Nerves of groupoids in affine schemes

A groupoid in affine schemes is determined by its nerve, a functor of finite sets to rings: the
value at a finite set parametrises objects indexed by it with compatible arrows between them. The
groupoid axioms say that adding a point along a point is a pushout. A quasi-coherent sheaf on the
quotient is a module over this functor which is extended from every single point, and its
cohomology is computed by the cochains of the underlying functor to abelian groups.
-/

open CategoryTheory Limits Opposite

universe u

namespace FintypeCat

/-- The one point set. -/
abbrev point : FintypeCat.{0} := of PUnit

/-- The map picking one element. -/
def vertex {S : FintypeCat.{0}} (s : S) : point ⟶ S := homMk fun _ ↦ s

/-- The inclusion of a set into the one with a fixed set added. -/
def inlHom (S T : FintypeCat.{0}) : S ⟶ (appendRight T).obj S := homMk Sum.inl

end FintypeCat

namespace DerivedGeometry.SupportConditions

open FintypeCat

variable (U : FintypeCat.{0} ⥤ CommRingCat.{u})

/-- A functor on finite sets as a presheaf of rings on the opposite category. -/
abbrev ringPresheaf : FintypeCat.{0}ᵒᵖᵒᵖ ⥤ CommRingCat.{u} := unopUnop _ ⋙ U

/-- Modules over the nerve. -/
abbrev NerveModule := PresheafOfModules.{u} (ringPresheaf U ⋙ forget₂ CommRingCat RingCat)

/-- The nerve axioms: every vertex is flat, and adding a set along a vertex is a pushout. -/
structure IsGroupoidNerve : Prop where
  /-- Each vertex is flat. -/
  flat (S : FintypeCat.{0}) (s : S) : (U.map (vertex s)).hom.Flat
  /-- Arrows glue along a common object. -/
  isPushout (S T : FintypeCat.{0}) (s : S) :
    IsPushout (U.map (vertex s)) (U.map (inlHom point T))
      (U.map (inlHom S T)) (U.map ((appendRight T).map (vertex s)))

namespace NerveModule

/-- The value at a finite set. -/
noncomputable def eval (S : FintypeCat.{0}) : NerveModule U ⥤ ModuleCat.{u} (U.obj S) :=
  PresheafOfModules.evaluation (ringPresheaf U ⋙ forget₂ CommRingCat RingCat) (op (op S))

instance (S : FintypeCat.{0}) : (eval U S).Additive :=
  inferInstanceAs ((PresheafOfModules.evaluation.{u}
    (ringPresheaf U ⋙ forget₂ CommRingCat RingCat) (op (op S))).Additive)

instance (S : FintypeCat.{0}) : PreservesFiniteLimits (eval U S) :=
  inferInstanceAs (PreservesFiniteLimits (PresheafOfModules.evaluation.{u}
    (ringPresheaf U ⋙ forget₂ CommRingCat RingCat) (op (op S))))

instance (S : FintypeCat.{0}) : PreservesFiniteColimits (eval U S) :=
  inferInstanceAs (PreservesFiniteColimits (PresheafOfModules.evaluation.{u}
    (ringPresheaf U ⋙ forget₂ CommRingCat RingCat) (op (op S))))

/-- The transition map along a map of finite sets. -/
noncomputable def restriction {S T : FintypeCat.{0}} (f : S ⟶ T) :
    eval U S ⟶ eval U T ⋙ ModuleCat.restrictScalars (U.map f).hom :=
  PresheafOfModules.restriction (ringPresheaf U ⋙ forget₂ CommRingCat RingCat) f.op.op

/-- The transition map, extended linearly. -/
noncomputable def baseChange {S T : FintypeCat.{0}} (f : S ⟶ T) :
    eval U S ⋙ ModuleCat.extendScalars (U.map f).hom ⟶ eval U T where
  app M := ((ModuleCat.extendRestrictScalarsAdj (U.map f).hom).homEquiv _ _).symm
    ((restriction U f).app M)
  naturality M N φ := by
    refine ((ModuleCat.extendRestrictScalarsAdj (U.map f).hom).homEquiv_naturality_left_symm _ _).symm.trans
      (Eq.trans (congrArg _ ((restriction U f).naturality φ)) ?_)
    exact (ModuleCat.extendRestrictScalarsAdj (U.map f).hom).homEquiv_naturality_right_symm _ _

/-- The underlying functor to abelian groups. -/
noncomputable abbrev underlying : NerveModule U ⥤ FintypeCat.{0} ⥤ AddCommGrpCat.{u} :=
  PresheafOfModules.toPresheaf _ ⋙ (Functor.whiskeringLeft _ _ _).obj (opOp _)

/-- The cochains of a module over the nerve. -/
noncomputable abbrev cochains : NerveModule U ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  underlying U ⋙ FintypeCat.cochains

instance {S T : FintypeCat.{0}} (f : S ⟶ T) :
    (ModuleCat.extendScalars.{u, u, u} (U.map f).hom).PreservesZeroMorphisms :=
  have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (U.map f).hom).isLeftAdjoint
  Functor.preservesZeroMorphisms_of_isLeftAdjoint _

variable {U}

/-- A module over the nerve is cartesian when it is extended from every point. -/
def IsCartesian (M : NerveModule U) : Prop :=
  ∀ (S : FintypeCat.{0}) (s : S), IsIso ((baseChange U (vertex s)).app M)

/-- Cartesian modules are closed under isomorphism. -/
theorem IsCartesian.of_iso {M N : NerveModule U} (hM : IsCartesian M) (e : M ≅ N) :
    IsCartesian N := fun S s ↦
  (NatTrans.isIso_app_iff_of_iso _ e).mp (hM S s)

end NerveModule

end DerivedGeometry.SupportConditions

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (α : F ⟶ G)

/-- A natural transformation invertible at both ends of a map is invertible at its kernel, for
functors preserving that kernel. -/
theorem NatTrans.isIso_app_kernel {X Y : C} (f : X ⟶ Y) [HasKernel f]
    [PreservesLimit (parallelPair f 0) F] [PreservesLimit (parallelPair f 0) G]
    [IsIso (α.app X)] [IsIso (α.app Y)] : IsIso (α.app (kernel f)) := by
  have : α.app (kernel f) = (PreservesKernel.iso F f).hom ≫
      kernel.map (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f) ≫
        (PreservesKernel.iso G f).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (kernel.ι (G.map f))]
    simp [α.naturality]
  rw [this]
  infer_instance

/-- A natural transformation invertible at both ends of a map is invertible at its cokernel, for
functors preserving that cokernel. -/
theorem NatTrans.isIso_app_cokernel {X Y : C} (f : X ⟶ Y) [HasCokernel f]
    [PreservesColimit (parallelPair f 0) F] [PreservesColimit (parallelPair f 0) G]
    [IsIso (α.app X)] [IsIso (α.app Y)] : IsIso (α.app (cokernel f)) := by
  have : α.app (cokernel f) = (PreservesCokernel.iso F f).hom ≫
      cokernel.map (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f) ≫
        (PreservesCokernel.iso G f).inv := by
    have h : F.map (cokernel.π f) =
        cokernel.π (F.map f) ≫ (PreservesCokernel.iso F f).inv := by
      rw [Iso.eq_comp_inv]
      simp
    have : Epi (F.map (cokernel.π f)) := by rw [h]; exact epi_comp _ _
    rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_epi (F.map (cokernel.π f))]
    simp
  rw [this]
  infer_instance

end CategoryTheory

namespace DerivedGeometry.SupportConditions

open FintypeCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} (hU : IsGroupoidNerve U)

namespace NerveModule

include hU

/-- Kernels of maps of cartesian modules are cartesian. -/
theorem IsCartesian.kernel {M N : NerveModule U} (hM : IsCartesian M) (hN : IsCartesian N)
    (f : M ⟶ N) : IsCartesian (kernel f) := fun S s ↦ by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (hU.flat S s)
  have := hM S s
  have := hN S s
  exact NatTrans.isIso_app_kernel _ f

omit hU in
/-- Cokernels of maps of cartesian modules are cartesian. -/
theorem IsCartesian.cokernel {M N : NerveModule U} (hM : IsCartesian M) (hN : IsCartesian N)
    (f : M ⟶ N) : IsCartesian (cokernel f) := fun S s ↦ by
  have := hM S s
  have := hN S s
  have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (U.map (vertex s)).hom).leftAdjoint_preservesColimits
  exact NatTrans.isIso_app_cokernel _ f

/-- The homology of a complex of cartesian modules is cartesian. -/
theorem IsCartesian.homology (K : CochainComplex (NerveModule U) ℕ)
    (hK : ∀ j, IsCartesian (K.X j)) (j : ℕ) : IsCartesian (K.homology j) := by
  have hcycles : IsCartesian (K.cycles j) :=
    (IsCartesian.kernel hU (hK j) (hK (j + 1)) (K.d j (j + 1))).of_iso
      (IsLimit.conePointUniqueUpToIso (kernelIsKernel (K.d j (j + 1)))
        (K.cyclesIsKernel j (j + 1) (CochainComplex.next ℕ j)))
  exact ((hK _).cokernel hcycles (K.toCycles ((ComplexShape.up ℕ).prev j) j)).of_iso
    (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
      (K.homologyIsCokernel _ j rfl))

end NerveModule

end DerivedGeometry.SupportConditions
