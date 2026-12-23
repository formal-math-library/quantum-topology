import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

/-- Goerss's `P`-covers: a presieve on `X` is covering when it is the family of a finite
collection `fᵢ : Vᵢ ⟶ X` that is jointly surjective and such that, for every affine open
`U ⊆ X`, each pulled-back map `fᵢ⁻¹(U) ⟶ U` has affine source and has property `P`. The
topology it generates, `(finiteAffinePrecoverage P).toGrothendieck`, is the `P`-topology
`J_P`. For `P` the open immersions or the étale maps, on quasi-compact, quasi-separated schemes
it recovers Goerss's Zariski and étale sites. In general it is coarser, because every member of
a cover is an affine morphism (e.g. the two-chart cover of the plane with a doubled origin
generates no covering sieve).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.2, p. 16, prose.
Catalogue: ht-con-p-topology-generated-by-a-class-of-morphisms-p. -/
def finiteAffinePrecoverage (P : MorphismProperty Scheme.{u}) : Precoverage Scheme.{u} where
  coverings X := {R | ∃ (n : ℕ) (V : Fin n → Scheme.{u}) (f : ∀ i, V i ⟶ X),
    R = Presieve.ofArrows V f ∧ (∀ x : X, ∃ i, x ∈ Set.range (f i)) ∧
      ∀ i, ∀ U ∈ X.affineOpens, IsAffineOpen (f i ⁻¹ᵁ U) ∧ P (f i ∣_ U)}

/-- Goerss's fppf topology on schemes: the `P`-topology for `P` the class of flat, finitely
presented, quasi-finite morphisms. Its covers are finite, jointly surjective families that are
affine over every affine open of the target, with flat, finitely presented and quasi-finite
restrictions.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 17, prose
(remark within the discussion of Definition 1.10).
Catalogue: ht-def-fppf-topology. -/
def quasiFiniteFppfTopology : GrothendieckTopology Scheme.{u} :=
  (finiteAffinePrecoverage
    (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)).toGrothendieck

/-- The structure presheaf `O_X^P` on the big site of schemes over `X`. It sends `T ⟶ X` to
the ring of global sections `Γ(T, O_T)`, so `O_X^P(Spec B ⟶ X) = B`, and a map over `X` to the
induced map of global sections. It is the presheaf underlying the structure sheaf of every
`P`-topology on `Over X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.14, p. 18.
Catalogue: ht-con-structure-sheaf-and-module-sheaves-for-a-p-topology-pullback. -/
def bigStructurePresheaf (X : Scheme.{u}) : (Over X)ᵒᵖ ⥤ CommRingCat.{u} :=
  (Over.forget X).op ⋙ Scheme.Γ

/-- The morphism of ring sheaves `O_X ⟶ ε_* O_X^P` on the Zariski site of `X`, for a topology
`J` on `Over X` for which `O_X^P` is a sheaf `h` and `Scheme.restrictFunctor : X.Opens ⥤ Over X`
is continuous. On an open `U ⊆ X` it is Mathlib's isomorphism `O_X(U) ≅ Γ(U, O_U)`, the inverse
of `Scheme.restrictFunctorΓ : restrictFunctor.op ⋙ bigStructurePresheaf X ≅ X.presheaf`. It is
the ring map along which `ε_*` and `ε^*` transport modules.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.14, p. 18,
Equation 1.2.
Catalogue: ht-con-structure-sheaf-and-module-sheaves-for-a-p-topology-pullback. -/
noncomputable def bigStructureSheafComparison (X : Scheme.{u})
    (J : GrothendieckTopology (Over X))
    (h : Presheaf.IsSheaf J (X.bigStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    [X.restrictFunctor.IsContinuous (Opens.grothendieckTopology X) J] :
    X.ringCatSheaf ⟶ (X.restrictFunctor.sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X) J).obj ⟨_, h⟩ :=
  ⟨Functor.whiskerRight
    (X.restrictFunctorΓ : X.restrictFunctor.op ⋙ X.bigStructurePresheaf ≅ X.presheaf).inv
    (forget₂ CommRingCat RingCat)⟩

/-- Goerss's `ε_* : Mod_X^P ⥤ Mod_X`, for a topology `J` on `Over X` for which `O_X^P` is a sheaf
`h`. It restricts a sheaf of `O_X^P`-modules `M` to the open immersions `U ⟶ X`, so
`ε_* M (U) = M(U ⟶ X)`. It is the pushforward along `Scheme.restrictFunctor : X.Opens ⥤ Over X`
(assumed continuous) and the ring map `bigStructureSheafComparison`, so `O_X` acts on `ε_* M`
through `O_X(U) ≅ Γ(U, O_U)`. Its left adjoint is `ε^*` (`bigModulesPullback`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.14, p. 18,
Equation 1.2.
Catalogue: ht-con-structure-sheaf-and-module-sheaves-for-a-p-topology-pullback. -/
noncomputable def bigModulesRestrict (X : Scheme.{u}) (J : GrothendieckTopology (Over X))
    (h : Presheaf.IsSheaf J (X.bigStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    [X.restrictFunctor.IsContinuous (Opens.grothendieckTopology X) J] :
    SheafOfModules.{u} (⟨_, h⟩ : Sheaf J RingCat.{u}) ⥤ X.Modules :=
  SheafOfModules.pushforward (X.bigStructureSheafComparison J h)

/-- Goerss's `ε^* : Mod_X ⥤ Mod_X^P`, pull-back of Zariski `O_X`-modules to the big site
`(Over X, J)`. It is Mathlib's `SheafOfModules.pullback` along `Scheme.restrictFunctor` and the
ring map `bigStructureSheafComparison`, which is by definition the left adjoint of the
pushforward `ε_* = bigModulesRestrict X J h`; it is written as that left adjoint so that the
hypothesis is the right-adjoint structure on `ε_*` itself. The adjunction `ε^* ⊣ ε_*` of
Equation 1.2 is `SheafOfModules.pullbackPushforwardAdjunction`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.14, p. 18,
Equation 1.2.
Catalogue: ht-con-structure-sheaf-and-module-sheaves-for-a-p-topology-pullback. -/
noncomputable def bigModulesPullback (X : Scheme.{u}) (J : GrothendieckTopology (Over X))
    (h : Presheaf.IsSheaf J (X.bigStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    [X.restrictFunctor.IsContinuous (Opens.grothendieckTopology X) J]
    [(X.bigModulesRestrict J h).IsRightAdjoint] :
    X.Modules ⥤ SheafOfModules.{u} (⟨_, h⟩ : Sheaf J RingCat.{u}) :=
  (X.bigModulesRestrict J h).leftAdjoint

/-- A cartesian `O_X`-module sheaf on an `I`-diagram of schemes `X`. It consists of a
quasi-coherent sheaf `Fᵢ` on each `Xᵢ` and an isomorphism `θ_f : f^* F_j ≅ F_i` for each arrow
`f : i ⟶ j`. These satisfy the cocycle condition: `θ_{f ≫ g}` is the composite of the canonical
isomorphism `(X(f ≫ g))^* ≅ X(f)^* X(g)^*`, then `X(f)^* θ_g`, then `θ_f`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 1.13,
pp. 17–18.
Catalogue: ht-def-cartesian-sheaf. -/
structure CartesianModule {I : Type*} [Category* I] (X : I ⥤ Scheme.{u}) where
  /-- The sheaf `Fᵢ` on `Xᵢ`. -/
  obj (i : I) : (X.obj i).Modules
  /-- Each `Fᵢ` is quasi-coherent. -/
  isQuasicoherent (i : I) : (obj i).IsQuasicoherent
  /-- The comparison isomorphism `θ_f : X(f)^* F_j ≅ F_i`. -/
  iso {i j : I} (f : i ⟶ j) : (Modules.pullback (X.map f)).obj (obj j) ≅ obj i
  /-- The cocycle condition for composable arrows. -/
  iso_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    (iso (f ≫ g)).hom = (Modules.pullbackCongr (X.map_comp f g)).hom.app (obj k) ≫
      (Modules.pullbackComp (X.map f) (X.map g)).inv.app (obj k) ≫
        (Modules.pullback (X.map f)).map (iso g).hom ≫ (iso f).hom

end AlgebraicGeometry.Scheme
