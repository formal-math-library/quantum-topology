import Canon.AlgebraicGeometry.FarguesFontaine.PhiModule

universe u v

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FarguesFontaine

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O]

variable {p} (ϖ : O)

variable (p)

structure LatticeData (C : Type u) [Category.{v} C] where
  ring : Cᵒᵖ ⥤ CommRingCat.{v}
  ringη : Cᵒᵖ ⥤ CommRingCat.{v}
  res : ring ⟶ ringη
  res_injective : ∀ S, Function.Injective (res.app S).hom
  frobInv : ring ⟶ ring
  frobInvη : ringη ⟶ ringη
  res_frobInvη : res ≫ frobInvη = frobInv ≫ res
  sections : Cᵒᵖ ⥤ AddCommGrpCat.{v}
  [module : ∀ S, Module (ringη.obj S) (sections.obj S)]
  sections_finite : ∀ S, Module.Finite (ringη.obj S) (sections.obj S)
  sections_projective : ∀ S, Module.Projective (ringη.obj S) (sections.obj S)
  map_smul : ∀ {S S' : Cᵒᵖ} (f : S ⟶ S') (a : ringη.obj S) (x : sections.obj S),
    (sections.map f).hom (a • x) = (ringη.map f).hom a • (sections.map f).hom x
  frob : sections ⟶ sections
  frob_smul : ∀ (S : Cᵒᵖ) (a : ringη.obj S) (x : sections.obj S),
    (frob.app S).hom (a • x) = (frobInvη.app S).hom a • (frob.app S).hom x
  frob_linearization : ∀ S : Cᵒᵖ, ∃ e : (ModuleCat.extendScalars (frobInvη.app S).hom).obj
      (ModuleCat.of (ringη.obj S) (sections.obj S)) ≅ ModuleCat.of (ringη.obj S) (sections.obj S),
    ∀ x : sections.obj S,
      e.hom.hom (TensorProduct.tmul (ringη.obj S) (M := (ModuleCat.restrictScalars
        (frobInvη.app S).hom).obj (ModuleCat.of _ (ringη.obj S))) (1 : ringη.obj S) x) =
          (frob.app S).hom x
  sections_cartesian : ∀ {S S' : Cᵒᵖ} (f : S ⟶ S'),
    ∃ e : (ModuleCat.extendScalars (ringη.map f).hom).obj
      (ModuleCat.of (ringη.obj S) (sections.obj S)) ≅ ModuleCat.of (ringη.obj S') (sections.obj S'),
    ∀ x : sections.obj S,
      e.hom.hom (TensorProduct.tmul (ringη.obj S) (M := (ModuleCat.restrictScalars
        (ringη.map f).hom).obj (ModuleCat.of _ (ringη.obj S'))) (1 : ringη.obj S') x) =
          (sections.map f).hom x

namespace LatticeData

attribute [instance] LatticeData.module

variable {C : Type u} [Category.{v} C] (D : LatticeData C)

noncomputable instance moduleRing (S : Cᵒᵖ) : Module (D.ring.obj S) (D.sections.obj S) :=
  Module.compHom _ (D.res.app S).hom

noncomputable instance algebraRing (S : Cᵒᵖ) : Algebra (D.ring.obj S) (D.ringη.obj S) :=
  (D.res.app S).hom.toAlgebra

instance (S : Cᵒᵖ) : IsScalarTower (D.ring.obj S) (D.ringη.obj S) (D.sections.obj S) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def lattices (S : Cᵒᵖ) : Set (Submodule (D.ring.obj S) (D.sections.obj S)) :=
  {N | Module.Finite (D.ring.obj S) N ∧ Module.Projective (D.ring.obj S) N ∧
    Submodule.span (D.ring.obj S) ((D.frob.app S).hom '' N) = N ∧
    IsBaseChange (D.ringη.obj S) N.subtype}

def pullback {S S' : Cᵒᵖ} (f : S ⟶ S') (N : Submodule (D.ring.obj S) (D.sections.obj S)) :
    Submodule (D.ring.obj S') (D.sections.obj S') :=
  Submodule.span _ ((D.sections.map f).hom '' N)

theorem pullback_mem_lattices {S S' : Cᵒᵖ} (f : S ⟶ S')
    {N : Submodule (D.ring.obj S) (D.sections.obj S)} (hN : N ∈ D.lattices S) :
    D.pullback f N ∈ D.lattices S' := by
  obtain ⟨hfin, hproj, hspan, hbc⟩ := hN
  have hnat : ∀ r : D.ring.obj S, (D.res.app S').hom ((D.ring.map f).hom r) =
      (D.ringη.map f).hom ((D.res.app S).hom r) := fun r =>
    congrArg (fun g => CommRingCat.Hom.hom g r) (D.res.naturality f)
  have hsmul : ∀ (r : D.ring.obj S) (x : D.sections.obj S),
      (D.sections.map f).hom (r • x) = (D.ring.map f).hom r • (D.sections.map f).hom x :=
    fun r x => by
      show (D.sections.map f).hom ((D.res.app S).hom r • x) =
        (D.res.app S').hom ((D.ring.map f).hom r) • (D.sections.map f).hom x
      rw [D.map_smul, hnat]
  have hfrob : ∀ x : D.sections.obj S, (D.frob.app S').hom ((D.sections.map f).hom x) =
      (D.sections.map f).hom ((D.frob.app S).hom x) := fun x =>
    congrArg (fun g => AddCommGrpCat.Hom.hom g x) (D.frob.naturality f)
  have hfrobInv : ∀ r : D.ring.obj S', (D.frobInvη.app S').hom ((D.res.app S').hom r) =
      (D.res.app S').hom ((D.frobInv.app S').hom r) := fun r =>
    congrArg (fun g => CommRingCat.Hom.hom (NatTrans.app g S') r) D.res_frobInvη
  have hfsmul : ∀ (r : D.ring.obj S') (y : D.sections.obj S'),
      (D.frob.app S').hom (r • y) = (D.frobInv.app S').hom r • (D.frob.app S').hom y :=
    fun r y => by
      show (D.frob.app S').hom ((D.res.app S').hom r • y) =
        (D.res.app S').hom ((D.frobInv.app S').hom r) • (D.frob.app S').hom y
      rw [D.frob_smul, hfrobInv]
  let iRR' : Algebra (D.ring.obj S) (D.ring.obj S') := (D.ring.map f).hom.toAlgebra
  let iAA' : Algebra (D.ringη.obj S) (D.ringη.obj S') := (D.ringη.map f).hom.toAlgebra
  let iRA' : Algebra (D.ring.obj S) (D.ringη.obj S') :=
    ((D.res.app S').hom.comp (D.ring.map f).hom).toAlgebra
  have : IsScalarTower (D.ring.obj S) (D.ring.obj S') (D.ringη.obj S') :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (D.ring.obj S) (D.ringη.obj S) (D.ringη.obj S') :=
    IsScalarTower.of_algebraMap_eq fun r => hnat r
  let mAM' : Module (D.ringη.obj S) (D.sections.obj S') :=
    Module.compHom _ (D.ringη.map f).hom
  let mRM' : Module (D.ring.obj S) (D.sections.obj S') :=
    Module.compHom _ (algebraMap (D.ring.obj S) (D.ringη.obj S'))
  have : IsScalarTower (D.ringη.obj S) (D.ringη.obj S') (D.sections.obj S') :=
    ⟨fun a b m => mul_smul ((D.ringη.map f).hom a) b m⟩
  have : IsScalarTower (D.ring.obj S) (D.ringη.obj S') (D.sections.obj S') :=
    ⟨fun r b m => mul_smul (algebraMap (D.ring.obj S) (D.ringη.obj S') r) b m⟩
  have : IsScalarTower (D.ring.obj S) (D.ringη.obj S) (D.sections.obj S') :=
    ⟨fun r a m => by
      show (D.ringη.map f).hom ((D.res.app S).hom r * a) • m =
        (D.res.app S').hom ((D.ring.map f).hom r) • ((D.ringη.map f).hom a • m)
      rw [map_mul, mul_smul, hnat]⟩
  have : IsScalarTower (D.ring.obj S) (D.ring.obj S') (D.sections.obj S') :=
    ⟨fun r b m => by
      show (D.res.app S').hom ((D.ring.map f).hom r * b) • m =
        (D.res.app S').hom ((D.ring.map f).hom r) • ((D.res.app S').hom b • m)
      rw [map_mul, mul_smul]⟩
  let gA : D.sections.obj S →ₗ[D.ringη.obj S] D.sections.obj S' :=
    { toFun := (D.sections.map f).hom
      map_add' := map_add _
      map_smul' := fun a x => D.map_smul f a x }
  obtain ⟨e, he⟩ := D.sections_cartesian f
  have hgA : IsBaseChange (D.ringη.obj S') gA := IsBaseChange.of_equiv e.toLinearEquiv he
  have hK := hbc.comp hgA
  let φ : N →ₗ[D.ring.obj S] D.sections.obj S' :=
    (gA.restrictScalars (D.ring.obj S)).comp N.subtype
  let L : TensorProduct (D.ring.obj S) (D.ring.obj S') N →ₗ[D.ring.obj S'] D.sections.obj S' :=
    φ.liftBaseChange (D.ring.obj S')
  let j : D.ring.obj S' →ₗ[D.ring.obj S] D.ringη.obj S' :=
    (Algebra.linearMap (D.ring.obj S') (D.ringη.obj S')).restrictScalars (D.ring.obj S)
  have hj : Function.Injective j := D.res_injective S'
  have hjN : Function.Injective (j.rTensor N) :=
    Module.Flat.rTensor_preserves_injective_linearMap j hj
  have hL : ∀ x, L x = hK.equiv (j.rTensor N x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul a n => rfl
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  have hLinj : Function.Injective L := fun x y h =>
    hjN (hK.equiv.injective (by rw [← hL, ← hL]; exact h))
  have hrange : LinearMap.range L = D.pullback f N := by
    rw [LinearMap.range_liftBaseChange]
    congr 1
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let eP : TensorProduct (D.ring.obj S) (D.ring.obj S') N ≃ₗ[D.ring.obj S'] D.pullback f N :=
    (LinearEquiv.ofInjective L hLinj).trans (LinearEquiv.ofEq _ _ hrange)
  refine ⟨Module.Finite.equiv eP, Module.Projective.of_equiv eP, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        rw [hfrob]
        exact Submodule.subset_span ⟨_, hspan ▸ Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul a y _ hy => rw [hfsmul]; exact Submodule.smul_mem _ _ hy
    · rw [LatticeData.pullback, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [← hspan] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, hm, rfl⟩ := hx
        rw [← hfrob]
        exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨m, hm, rfl⟩, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul a y _ hy => rw [hsmul]; exact Submodule.smul_mem _ _ hy
  · let ψ : N →ₗ[D.ring.obj S] D.pullback f N :=
      { toFun := fun n => ⟨(D.sections.map f).hom n, Submodule.subset_span ⟨n, n.2, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add _ _ _)
        map_smul' := fun r n => Subtype.ext (hsmul r n) }
    have hψ : IsBaseChange (D.ring.obj S') ψ := IsBaseChange.of_equiv eP fun n =>
      Subtype.ext (one_smul (D.ring.obj S') ((D.sections.map f).hom n))
    exact IsBaseChange.of_comp hψ hK

end LatticeData

end FarguesFontaine

end
