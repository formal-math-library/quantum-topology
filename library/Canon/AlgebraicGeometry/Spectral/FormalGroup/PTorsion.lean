import Canon.AlgebraicGeometry.Spectral.FormalGroup
import Mathlib.Algebra.Category.Ring.Colimits

universe u

open CategoryTheory Limits

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}

namespace IsFormalHyperplane

variable {X : CommAlgCat.{u} R₀.ring ⥤ Type u}

/-- Evaluation of functions at a point through a presentation `e : X ≅ cSpec(C)`: for `x ∈ X(S)`,
the ring map `C^∨ → S`, `φ ↦ (id ⊗ φ)(e x)`, that is, the comparison `cSpec(C) → Spec(C^∨)` at
`e x`, read over `π₀R` along `π₀C = π₀R`.
See more: Lurie, Elliptic Cohomology II: Orientations, Warning 2.3.21, p. 100.
Catalogue: ht-con-the-e-ring-a-corepresenting-p-when-p-is-finite-flat. -/
noncomputable def evalOfIso (C : R.FlatCoalgebra) (hC : C.pi0Ring = R₀)
    (e : X ≅ hC ▸ C.cospectrum) {S : CommAlgCat.{u} R₀.ring} (x : X.obj S) :
    WithConv (C.coalg.obj →ₗ[C.pi0Ring.ring] C.pi0Ring.ring) →+* S := by
  subst hC
  letI := C.coalg.property.2
  exact ((Coalgebra.cospectrumToSpecDual _ C.coalg.obj).app S (e.hom.app S x)).hom.toRingHom

/-- Evaluation `ev_x : O_X → S` of the functions on a formal hyperplane `X` at a point
`x ∈ X(S)`, through the presentation `X ≅ cSpec(C)` defining `O_X = C^∨`.
See more: Lurie, Elliptic Cohomology II: Orientations, Warning 2.3.21, p. 100.
Catalogue: ht-con-the-e-ring-a-corepresenting-p-when-p-is-finite-flat. -/
noncomputable def eval (h : IsFormalHyperplane R₀ X) {S : CommAlgCat.{u} R₀.ring} (x : X.obj S) :
    h.ringOfFunctions →+* S :=
  evalOfIso h.choose h.choose_spec.fst h.choose_spec.snd.2.some x

end IsFormalHyperplane

namespace IsFormalGroup

open ComplementaryLemmas.ModuleFunctor

variable {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}}

/-- The map `π₀O_Ĝ → π₀O_Ĝ` that the pullback map `[n]* : O_Ĝ → O_Ĝ` of multiplication by `n` on a
formal group `Ĝ` gives on path components: the ring endomorphism `φ` of the functions on `Ĝ` for
which the value of `φ f` at a point `x` is the value of `f` at `n • x`, for every ordinary
`π₀R`-algebra `S` and every `x ∈ Ĝ(S)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Warning 2.3.21, p. 100.
Catalogue: ht-con-the-e-ring-a-corepresenting-p-when-p-is-finite-flat. -/
structure NsmulPullback (hG : IsFormalGroup R₀ G) (n : ℕ) where
  /-- The ring endomorphism `π₀[n]*` of `π₀O_Ĝ`. -/
  toRingHom : hG.ringOfFunctions →+* hG.ringOfFunctions
  /-- `ev_{n • x} = ev_x ∘ [n]*`. -/
  eval_nsmul (S : CommAlgCat.{u} R₀.ring) (x : (discrete R₀ G).obj S) :
    hG.isFormalHyperplane.eval (n • x) =
      (hG.isFormalHyperplane.eval x).comp toRingHom

variable (hG : IsFormalGroup R₀ G)

/-- The `E∞`-ring `A` with `Ω^∞Ĝ[p] = Spf A`, carried by `π₀A`: the pushout of
`O_Ĝ ←[p]*– O_Ĝ –ε→ π₀R`, where `ε` is evaluation at the identity `0 ∈ Ĝ(π₀R)`. So
`π₀A = O_Ĝ ⊗_{[p]*, O_Ĝ, ε} π₀R`, the functions on the fibre of `[p]` over `0`.
See more: Lurie, Elliptic Cohomology II: Orientations, Warning 2.3.21, p. 100.
Catalogue: ht-con-the-e-ring-a-corepresenting-p-when-p-is-finite-flat. -/
noncomputable def pTorsionRing {p : ℕ} (φ : hG.NsmulPullback p) : CommRingCat.{u} :=
  pushout (CommRingCat.ofHom φ.toRingHom)
    (CommRingCat.ofHom (hG.isFormalHyperplane.eval
      (0 : (discrete R₀ G).obj (CommAlgCat.of R₀.ring R₀.ring)) : hG.ringOfFunctions →+* R₀.ring))

/-- `A` as an algebra over `π₀R`, through the pushout leg `π₀R → A`.
See more: Lurie, Elliptic Cohomology II: Orientations, Warning 2.3.21, p. 100.
Catalogue: ht-con-the-e-ring-a-corepresenting-p-when-p-is-finite-flat. -/
noncomputable instance pTorsionRing.algebra {p : ℕ} (φ : hG.NsmulPullback p) :
    Algebra R₀.ring (hG.pTorsionRing φ) :=
  (pushout.inr _ _ : CommRingCat.of R₀.ring ⟶ hG.pTorsionRing φ).hom.toAlgebra

/-- The adic topology on `A`, the pushout topology with `π₀R` discrete: the `I`-adic topology for
`I` the image of the augmentation ideal `ker ε ⊆ O_Ĝ` under `O_Ĝ → A`.
See more: Lurie, Elliptic Cohomology II: Orientations, Warning 2.3.21, p. 100.
Catalogue: ht-con-the-e-ring-a-corepresenting-p-when-p-is-finite-flat. -/
noncomputable instance pTorsionRing.topologicalSpace {p : ℕ} (φ : hG.NsmulPullback p) :
    TopologicalSpace (hG.pTorsionRing φ) :=
  Ideal.adicTopology <| Ideal.map
    (pushout.inl _ _ : CommRingCat.of hG.ringOfFunctions ⟶ hG.pTorsionRing φ).hom
    (RingHom.ker (F := hG.ringOfFunctions →+* R₀.ring)
      (hG.isFormalHyperplane.eval
        (0 : (discrete R₀ G).obj (CommAlgCat.of R₀.ring R₀.ring))))

end IsFormalGroup

end EInfinityRingSpace
