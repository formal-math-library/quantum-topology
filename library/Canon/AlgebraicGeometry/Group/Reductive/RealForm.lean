import Canon.AlgebraicGeometry.Group.Reductive.ChevalleyInvolution
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Topology.Connected.PathConnected


open CategoryTheory MonoidalCategory

def IsCompactRealLocus {P A : Type*} (ev : P → A → ℂ) (U : Set P) : Prop :=
  IsCompact (ev '' U) ∧ ∀ g, ∃ u ∈ U, JoinedIn (Set.range ev) (ev g) (ev u)

namespace HopfAlgebra

variable (H : Type*) [CommRing H] [HopfAlgebra ℂ H]

structure RealStructure where
  toSemilinearMap : H →ₛₗ[starRingEnd ℂ] H
  map_one : toSemilinearMap 1 = 1
  map_mul : ∀ a b, toSemilinearMap (a * b) = toSemilinearMap a * toSemilinearMap b
  involutive : ∀ h, toSemilinearMap (toSemilinearMap h) = h
  comul_apply : ∀ h, Coalgebra.comul (R := ℂ) (toSemilinearMap h) =
    TensorProduct.map toSemilinearMap toSemilinearMap (Coalgebra.comul (R := ℂ) h)
  counit_apply : ∀ h, Coalgebra.counit (R := ℂ) (toSemilinearMap h) =
    starRingEnd ℂ (Coalgebra.counit (R := ℂ) h)

instance : CoeFun (RealStructure H) (fun _ => H → H) := ⟨fun σ => σ.toSemilinearMap⟩

variable {H}

def realPoints (τ : H → H) : Set (H →ₐ[ℂ] ℂ) := {g | ∀ h, g (τ h) = starRingEnd ℂ (g h)}

def IsCompactRealForm (τ : H → H) : Prop :=
  IsCompactRealLocus (fun g : H →ₐ[ℂ] ℂ => (g : H → ℂ)) (realPoints τ)

structure RealStructure.IsCartanInvolution (σ : RealStructure H) (θ : H ≃ₐc[ℂ] H) : Prop where
  involutive : ∀ h, θ (θ h) = h
  comm : ∀ h, θ (σ h) = σ (θ h)
  isCompactRealForm : IsCompactRealForm fun h => θ (σ h)

variable (H) in
structure CartanTriple where
  θ : H ≃ₐc[ℂ] H
  σ : RealStructure H
  τ : RealStructure H
  involutive : ∀ h, θ (θ h) = h
  comm_σ : ∀ h, θ (σ h) = σ (θ h)
  comm_τ : ∀ h, θ (τ h) = τ (θ h)
  τ_eq : ∀ h, τ h = θ (σ h)
  isCompactRealForm : IsCompactRealForm τ

noncomputable def conjAlgHom (g : Points ℂ H ℂ) : H →ₐ[ℂ] H :=
  (pointsMap ℂ H (Algebra.ofId ℂ H) g * universalPoint ℂ H *
    (pointsMap ℂ H (Algebra.ofId ℂ H) g)⁻¹).val.ofConv

namespace SplitReductiveGroup

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y]

structure IsQuasiSplit (G : SplitReductiveGroup ℂ H ι X Y) (θ : H ≃ₐc[ℂ] H) : Prop where
  involutive : ∀ h, θ (θ h) = h
  exists_opposite : ∃ (g : Points ℂ H ℂ) (f : X →+ X) (b : G.rootDatum.Base),
    ((G.torus : H →ₐ[ℂ] AddMonoidAlgebra ℂ X).comp (conjAlgHom g)).comp (θ : H →ₐ[ℂ] H) =
      (AddMonoidAlgebra.mapDomainBialgHom ℂ f :
        AddMonoidAlgebra ℂ X →ₐ[ℂ] AddMonoidAlgebra ℂ X).comp
        ((G.torus : H →ₐ[ℂ] _).comp (conjAlgHom g)) ∧
    ∀ i, b.IsPos i → ∃ j, ¬ b.IsPos j ∧ f (G.rootDatum.root i) = G.rootDatum.root j

end SplitReductiveGroup

end HopfAlgebra

namespace AlgebraicGeometry.Scheme

structure RealStructure (X : Scheme) (p : X ⟶ Spec (CommRingCat.of ℂ)) where
  α : X ⟶ X
  involutive : α ≫ α = 𝟙 X
  comp_structure : α ≫ p = p ≫ Spec.map (CommRingCat.ofHom (starRingEnd ℂ))

end AlgebraicGeometry.Scheme

namespace CategoryTheory.Functor

open LaxMonoidal

variable {C : Type*} [Category C] [MonoidalCategory C] (ω : C ⥤ ModuleCat ℂ) [ω.LaxMonoidal]

structure InvolutiveStructure (ρ : ℂ →+* ℂ) [RingHomInvPair ρ ρ] where
  inv : C ⥤ C
  [monoidal : inv.Monoidal]
  invIso : inv ⋙ inv ≅ 𝟭 C
  isMonoidal_invIso : NatTrans.IsMonoidal invIso.hom
  φ : ∀ X, ω.obj (inv.obj X) ≃ₛₗ[ρ] ω.obj X
  naturality : ∀ {X Y : C} (f : X ⟶ Y) (v : ω.obj (inv.obj X)),
    φ Y ((ω.map (inv.map f)).hom v) = (ω.map f).hom (φ X v)
  involutive : ∀ (X : C) (v : ω.obj (inv.obj (inv.obj X))),
    φ X (φ (inv.obj X) v) = (ω.map (invIso.hom.app X)).hom v
  tensor : ∀ (X Y : C) (v : ω.obj (inv.obj X)) (w : ω.obj (inv.obj Y)),
    φ (X ⊗ Y) ((ω.map (μ inv X Y)).hom ((μ ω (inv.obj X) (inv.obj Y)).hom (v ⊗ₜ w))) =
      (μ ω X Y).hom (φ X v ⊗ₜ φ Y w)
  unit : ∀ c : ℂ, φ (𝟙_ C) ((ω.map (ε inv)).hom ((ε ω).hom c)) = (ε ω).hom (ρ c)

attribute [instance] InvolutiveStructure.monoidal

def matrixCoeff (g : Aut (LaxMonoidalFunctor.of ω)) :
    (Σ X : C, ω.obj X × (ω.obj X →ₗ[ℂ] ℂ)) → ℂ :=
  fun p => p.2.2 ((g.hom.hom.app p.1).hom p.2.1)

def twistedFixedPoints (F : C ⥤ C) (ψ : ∀ X, ω.obj (F.obj X) → ω.obj X) :
    Set (Aut (LaxMonoidalFunctor.of ω)) :=
  {g | ∀ X v, ψ X ((g.hom.hom.app (F.obj X)).hom v) = (g.hom.hom.app X).hom (ψ X v)}

variable {ω}

def InvolutiveStructure.IsCompactPair (S : ω.InvolutiveStructure (starRingEnd ℂ)) : Prop :=
  IsCompactRealLocus (matrixCoeff ω) (twistedFixedPoints ω S.inv fun X => S.φ X)

structure InvolutiveStructure.IsCartanInvolution (θ : ω.InvolutiveStructure (RingHom.id ℂ))
    (σ : ω.InvolutiveStructure (starRingEnd ℂ)) (ε : σ.inv ⋙ θ.inv ≅ θ.inv ⋙ σ.inv) : Prop where
  comm : ∀ X v, σ.φ X (θ.φ (σ.inv.obj X) v) =
    θ.φ X (σ.φ (θ.inv.obj X) ((ω.map (ε.hom.app X)).hom v))
  isCompact : IsCompactRealLocus (matrixCoeff ω)
    (twistedFixedPoints ω (σ.inv ⋙ θ.inv) fun X v => σ.φ X (θ.φ (σ.inv.obj X) v))

variable (ω) in
structure CartanTriple where
  θ : ω.InvolutiveStructure (RingHom.id ℂ)
  σ : ω.InvolutiveStructure (starRingEnd ℂ)
  τ : ω.InvolutiveStructure (starRingEnd ℂ)
  ε : σ.inv ⋙ θ.inv ≅ θ.inv ⋙ σ.inv
  η : τ.inv ≅ σ.inv ⋙ θ.inv
  comm : ∀ X v, σ.φ X (θ.φ (σ.inv.obj X) v) =
    θ.φ X (σ.φ (θ.inv.obj X) ((ω.map (ε.hom.app X)).hom v))
  φ_τ : ∀ X v, τ.φ X v = σ.φ X (θ.φ (σ.inv.obj X) ((ω.map (η.hom.app X)).hom v))
  isCompactPair : τ.IsCompactPair

end CategoryTheory.Functor
