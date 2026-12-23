import Canon.AlgebraicGeometry.Spectral.FormalGroup
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Cotangent

universe u

open CategoryTheory TensorProduct

namespace AlgHom

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (ε : A →ₐ[k] k)

/-- The dualizing line `ω = k ⊗_A ker ε` of an augmented algebra `ε : A → k`. Here `k` is the
`A`-algebra `A ⧸ ker ε`, which `ε` identifies with `k`. For `A = O_X` of a 1-dimensional formal
hyperplane and `ε` the augmentation of `η`, this is `R ⊗_{O_X} O_X(-η)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.2.1, p. 173.
Catalogue: ht-def-dualizing-line. -/
abbrev dualizingLine : Type u :=
  (A ⧸ RingHom.ker ε) ⊗[A] RingHom.ker ε

/-- The comparison `ρ : ω → I/I²`, `[f] ⊗ i ↦ [f i]`, from the dualizing line to the cotangent
space `I/I²` of `I = ker ε` (`π₀` of the cotangent fiber): Mathlib's
`(A ⧸ I) ⊗_A I ≅ I ⧸ I • I`, as a `k`-linear map.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 4.2.7, p. 174.
Catalogue: ht-con-comparison-map-from-the-dualizing-line-to-the-cotangent-fibe. -/
noncomputable def dualizingLineToCotangent :
    (A ⧸ RingHom.ker ε) ⊗[A] RingHom.ker ε →ₗ[k] (RingHom.ker ε).Cotangent :=
  (TensorProduct.quotTensorEquivQuotSMul (RingHom.ker ε) (RingHom.ker ε)).toLinearMap
    |>.restrictScalars k

/-- The dualizing line in dimension `n`, `Λⁿ_k(I/I²)` for `I = ker ε`: the value of the source's
`Σ^{-n} Map_{O_X}(R, O_X)^{-1}` given by the Koszul resolution of `R` over `O_X`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 4.2.13, p. 178.
Catalogue: ht-def-dualizing-line-3. -/
abbrev dualizingLineOfDim (n : ℕ) : Type u :=
  ⋀[k]^n (RingHom.ker ε).Cotangent

end AlgHom

namespace Coalgebra

variable {k : Type u} [CommRing k]

variable (k) in
/-- A functor `X` on commutative `k`-algebras is a *formal hyperplane of dimension `n`* if
`X ≅ cSpec(C)` for a smooth coalgebra `C` of dimension `n` (`C ≅ Γ*_k(M)`, `M` of rank `n`). A
formal group has dimension `n` when its underlying formal hyperplane does.
See more: Lurie, Elliptic Cohomology II: Orientations, §4.2.5, unnumbered, p. 178.
Catalogue: ht-def-dimension-of-a-formal-group. -/
def IsFormalHyperplaneOfDim (n : ℕ) (X : CommAlgCat.{u} k ⥤ Type u) : Prop :=
  ∃ C : SmoothCoalgCat.{u, u} k, IsSmoothOfDim k C.obj.obj n ∧ Nonempty (X ≅ cospectrum k C.obj.obj)

namespace IsFormalHyperplane

variable {X : CommAlgCat.{u} k ⥤ Type u}

/-- The augmentation `ε_η : O_X → k` determined by a base point `η ∈ X(k)`. `η` is a grouplike
`g ∈ k ⊗ C` of the presenting coalgebra, and `ε_η(φ) = φ(g)`, computed by `cSpec(C) → Spec(C^∨)`.
See more: Lurie, Elliptic Cohomology II: Orientations, §4.2, unnumbered, p. 171.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, Definition B.2.3, p. 130.
Catalogue: ht-def-cotangent-space. -/
noncomputable def augmentation (h : IsFormalHyperplane k X) (η : X.obj (CommAlgCat.of k k)) :
    h.ringOfFunctions →ₐ[k] k :=
  letI := h.choose.obj.property.2
  ((cospectrumToSpecDual k h.choose.obj.obj).app (CommAlgCat.of k k)
    (h.choose_spec.some.hom.app (CommAlgCat.of k k) η)).hom

/-- The cotangent space `T*_{X,η} = I/I²` of a formal hyperplane `X` over `k` at `η ∈ X(k)`, where
`I ⊆ O_X` is the kernel of the augmentation `ε_η` (Mathlib's `Ideal.Cotangent`), a `k`-module.
See more: Lurie, Elliptic Cohomology II: Orientations, §4.2, unnumbered, p. 171.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, Definition B.2.3, p. 130.
Catalogue: ht-def-cotangent-space. -/
abbrev cotangentSpace (h : IsFormalHyperplane k X) (η : X.obj (CommAlgCat.of k k)) : Type u :=
  (RingHom.ker (h.augmentation η)).Cotangent

end IsFormalHyperplane

end Coalgebra

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}

/-- An *augmented smooth coalgebra* over `R`, an object of `(cCAlg^sm_R)_{R/}`: a smooth flat
coalgebra `C` over `R` with a point `η ∈ GLike(C)`, carried by a grouplike element of `π₀C`
(`π₀ GLike(C) = GLike(π₀C)` for smooth `C`).
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 2.1.3, parenthetical, p. 72.
Catalogue: ht-def-augmented-smooth-coalgebra-over-r. -/
structure AugmentedSmoothCoalgebra (R : EInfinityRingSpace P) where
  /-- The flat coalgebra `C` over `R`. -/
  toFlatCoalgebra : R.FlatCoalgebra
  /-- `C` is smooth: `π₀C` is a smooth coalgebra over `π₀R`. -/
  isSmooth : toFlatCoalgebra.IsSmooth
  /-- The point `η`, an element of `π₀C`. -/
  point : toFlatCoalgebra.coalg.obj
  /-- `η` is grouplike, `Δη = η ⊗ η` and `ε(η) = 1`: a point of `GLike(C)`. -/
  isGroupLikeElem_point : IsGroupLikeElem toFlatCoalgebra.pi0Ring.ring point

variable {R₀ : R.Pi0Ring} {X : CommAlgCat.{u} R₀.ring ⥤ Type u}

namespace IsFormalHyperplane

/-- The augmentation `ε_η : π₀O_X → π₀R` of a base point `η ∈ X(π₀R)`, on the ring of functions
`h.ringOfFunctions = (π₀C)^∨` of the chosen presentation `X ≅ cSpec(C)`. `η` is a grouplike
`g ∈ π₀C` (through the given isomorphism, along `π₀C`'s base `= π₀R`), and `ε_η(φ) = φ(g)`,
computed by `cSpec(π₀C) → Spec((π₀C)^∨)`.
See more: Lurie, Elliptic Cohomology II: Orientations, §4.2, unnumbered, p. 172.
Catalogue: ht-def-cotangent-fiber. -/
noncomputable def pi0Augmentation (h : IsFormalHyperplane R₀ X)
    (η : X.obj (CommAlgCat.of R₀.ring R₀.ring)) : h.ringOfFunctions →ₐ[R₀.ring] R₀.ring :=
  letI := h.choose.coalg.property.2
  let g : h.choose.cospectrum.obj (CommAlgCat.of h.choose.pi0Ring.ring h.choose.pi0Ring.ring) :=
    cast (by
      have key : ∀ {A B : R.Pi0Ring} (e : A = B) (F : CommAlgCat.{u} A.ring ⥤ Type u),
          (e ▸ F).obj (CommAlgCat.of B.ring B.ring) = F.obj (CommAlgCat.of A.ring A.ring) := by
        rintro _ _ rfl _; rfl
      exact key h.choose_spec.fst _) (h.choose_spec.snd.2.some.hom.app _ η)
  let ε := ((Coalgebra.cospectrumToSpecDual _ h.choose.coalg.obj).app _ g).hom
  let φ : h.choose.pi0Ring.ring ⟶ R₀.ring := eqToHom (congrArg Pi0Ring.ring h.choose_spec.fst)
  { φ.hom.comp ε.toRingHom with
    commutes' r := (congrArg φ.hom (ε.commutes _)).trans <| by
      have key : ∀ {A B : CommRingCat.{u}} (e : A = B) (r : B),
          (eqToHom e).hom ((eqToHom e.symm).hom r) = r := by
        rintro _ _ rfl _; rfl
      exact key _ r }

/-- The cotangent fiber `η*L_{X/Spec R}` of a formal hyperplane over `R` at `η`, carried by its
`π₀`, the `π₀R`-module `I/I²` of `I = ker(π₀O_X → π₀R)`.
See more: Lurie, Elliptic Cohomology II: Orientations, §4.2, unnumbered, p. 172.
Catalogue: ht-def-cotangent-fiber. -/
abbrev cotangentFiber (h : IsFormalHyperplane R₀ X) (η : X.obj (CommAlgCat.of R₀.ring R₀.ring)) :
    Type u :=
  (RingHom.ker (h.pi0Augmentation η)).Cotangent

/-- The dualizing line `ω_{X,η} = R ⊗_{O_X} O_X(-η)` of a 1-dimensional formal hyperplane over
`R` at `η`, carried by its `π₀`, `π₀R ⊗_{π₀O_X} I`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.2.1, p. 173.
Catalogue: ht-def-dualizing-line. -/
abbrev dualizingLine (h : IsFormalHyperplane R₀ X)
    (_h1 : Coalgebra.IsFormalHyperplaneOfDim R₀.ring 1 X)
    (η : X.obj (CommAlgCat.of R₀.ring R₀.ring)) : Type u :=
  (h.pi0Augmentation η).dualizingLine

/-- The dualizing line of an `n`-dimensional formal hyperplane over `R` at `η`,
`Σ^{-n} Map_{O_X}(R, O_X)^{-1}`, carried by its `π₀`, `Λⁿ_{π₀R}(I/I²)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 4.2.13, p. 178.
Catalogue: ht-def-dualizing-line-3. -/
abbrev dualizingLineOfDim (h : IsFormalHyperplane R₀ X) {n : ℕ}
    (_hn : Coalgebra.IsFormalHyperplaneOfDim R₀.ring n X)
    (η : X.obj (CommAlgCat.of R₀.ring R₀.ring)) : Type u :=
  (h.pi0Augmentation η).dualizingLineOfDim n

/-- The comparison map `ρ` from the dualizing line `ω_{X,η}` to the cotangent fiber of `X` at
`η`, on `π₀`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 4.2.7, p. 174.
Catalogue: ht-con-comparison-map-from-the-dualizing-line-to-the-cotangent-fibe. -/
noncomputable def dualizingLineToCotangentFiber (h : IsFormalHyperplane R₀ X)
    (_h1 : Coalgebra.IsFormalHyperplaneOfDim R₀.ring 1 X)
    (η : X.obj (CommAlgCat.of R₀.ring R₀.ring)) :
    h.dualizingLine _h1 η →ₗ[R₀.ring] h.cotangentFiber η :=
  (h.pi0Augmentation η).dualizingLineToCotangent

end IsFormalHyperplane

open ComplementaryLemmas.ModuleFunctor in
/-- A formal group `Ĝ` over `R` *has dimension `n`* if its underlying formal hyperplane `Ω^∞Ĝ`
does.
See more: Lurie, Elliptic Cohomology II: Orientations, §4.2.5, unnumbered, p. 178.
Catalogue: ht-def-dimension-of-a-formal-group. -/
def IsFormalGroupOfDim (R₀ : R.Pi0Ring) (n : ℕ)
    (G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}) : Prop :=
  IsFormalGroup R₀ G ∧ Coalgebra.IsFormalHyperplaneOfDim R₀.ring n (underlyingHyperplane R₀ G)

open ComplementaryLemmas.ModuleFunctor in
/-- The dualizing line `ω_Ĝ = ω_{Ω^∞Ĝ, 0}` of a 1-dimensional formal group, at the identity `0`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 4.2.14, p. 179.
Catalogue: ht-def-dualizing-line-2. -/
abbrev IsFormalGroupOfDim.dualizingLine
    {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}}
    (hG : IsFormalGroupOfDim R₀ 1 G) : Type u :=
  (hG.1.isFormalHyperplane.pi0Augmentation
    (0 : (discrete R₀ G).obj (CommAlgCat.of R₀.ring R₀.ring))).dualizingLine

end EInfinityRingSpace
