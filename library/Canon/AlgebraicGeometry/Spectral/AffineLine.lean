import Canon.AlgebraicTopology.Quasicategory.Coalgebra
import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

noncomputable section

set_option hygiene false in
local notation "N(Fin∗)" => nerve (AsSmall.{u} FinBasedSet.Skel)
set_option hygiene false in
local notation "N(Fin∗)ᵒᵖ" => nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ

namespace SSet

/-- The vertex `⟨n⟩` of `N(Fin∗)`.
See more: Lurie, Elliptic Cohomology I, Construction 3.5.1.
Catalogue: ht-con-affine-line. -/
def finPointedVertex (n : ℕ) : N(Fin∗) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from n))

/-- The edge of `N(Fin∗)` named by a based map `f : ⟨m⟩ → ⟨n⟩`.
See more: Lurie, Elliptic Cohomology I, Construction 3.9.4.
Catalogue: ht-con-units-functor-gl-1. -/
def finPointedEdge {m n : FinBasedSet.Skel} (f : m ⟶ n) : N(Fin∗) _⦋1⦌ :=
  (nerve.edgeMk (AsSmall.up.map f)).edge

/-- The vertex `⟨n⟩` of `N(Fin∗)ᵒᵖ`.
See more: Lurie, Elliptic Cohomology I, Notation 3.4.1 (The Spectrum of a Commutative Algebra).
Catalogue: ht-def-spectrum-of-a-commutative-ring-functor-of-points-yoneda-form. -/
def finPointedOpVertex (n : ℕ) : N(Fin∗)ᵒᵖ _⦋0⦌ :=
  nerveEquiv.symm (op (AsSmall.up.obj (show FinBasedSet.Skel from n)))

variable {E : SSet.{u}} (r : E ⟶ N(Fin∗) ⊗ N(Fin∗)ᵒᵖ)

/-- `CAlg(C)`: the fibre over `⟨1⟩` of `CAlg(C)^∨ ⟶ N(Fin∗)ᵒᵖ`.
See more: Lurie, Elliptic Cohomology I, Notation 3.4.1 (The Spectrum of a Commutative Algebra).
Catalogue: ht-def-spectrum-of-a-commutative-ring-functor-of-points-yoneda-form. -/
abbrev commAlgebras : SSet.{u} := fiber (commAlgebraFamilyProj r) (finPointedOpVertex 1)

/-- The underlying commutative algebra `H⟨1⟩ ∈ CAlg(C)` of a bialgebra object `H`.
See more: Lurie, Elliptic Cohomology I, Variant 3.4.2 (The Spectrum of a Bialgebra).
Catalogue: ht-def-spectrum-of-a-bialgebra-object-as-a-cmon-valued-functor. -/
def BialgebraObject.underlying (H : BialgebraObject r) : (commAlgebras r) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (const (H.sec.app _ (finPointedOpVertex 1))) (𝟙 Δ[0]) (by
    rw [const_comp, Category.id_comp]
    congr 1
    simpa only [NatTrans.comp_app, comp_apply, NatTrans.id_app, id_apply] using
      congrArg (fun f => f.app _ (finPointedOpVertex 1)) H.sec_proj))

/-- The total space `Q_{x/} = {x} ×_Q Q^{Δ¹}` of the functor corepresented by `x`: edges from `x`.
See more: Lurie, Elliptic Cohomology I, Notation 3.4.1 (The Spectrum of a Commutative Algebra).
Catalogue: ht-def-spectrum-of-a-commutative-ring-functor-of-points-yoneda-form. -/
abbrev underSpace (Q : SSet.{u}) (x : Q _⦋0⦌) : SSet.{u} :=
  pullback (evalAt (K := Δ[1]) Q (stdSimplex.obj₀Equiv.symm 0)) (const (X := Δ[0]) x)

/-- The functor `Map_Q(x, -) : Q → S` corepresented by `x`, as the left fibration `Q_{x/} ⟶ Q`
(target of the edge).
See more: Lurie, Elliptic Cohomology I, Notation 3.4.1 (The Spectrum of a Commutative Algebra).
Catalogue: ht-def-spectrum-of-a-commutative-ring-functor-of-points-yoneda-form. -/
def corepresented (Q : SSet.{u}) (x : Q _⦋0⦌) : underSpace Q x ⟶ Q :=
  pullback.fst _ _ ≫ evalAt (K := Δ[1]) Q (stdSimplex.obj₀Equiv.symm 1)

/-- The *spectrum* `Spec_C(A) : CAlg(C) → S`, `B ↦ Map_{CAlg(C)}(A, B)`, of `A ∈ CAlg(C)`.
See more: Lurie, Elliptic Cohomology I, Notation 3.4.1 (The Spectrum of a Commutative Algebra).
Catalogue: ht-def-spectrum-of-a-commutative-ring-functor-of-points-yoneda-form. -/
def spec (A : (commAlgebras r) _⦋0⦌) : underSpace (commAlgebras r) A ⟶ commAlgebras r :=
  corepresented _ A

/-- `f : T ⟶ T'` is an equivalence over `Q`: an inverse over `Q` up to homotopies over `Q`.
See more: Lurie, Elliptic Cohomology I, Remark 3.4.3.
Catalogue: ht-def-corepresentable-cmon-valued-functor. -/
def IsFiberHomotopyEquiv {Q T T' : SSet.{u}} (π : T ⟶ Q) (π' : T' ⟶ Q) (f : T ⟶ T') : Prop :=
  f ≫ π' = π ∧ ∃ g : T' ⟶ T, g ≫ π = π' ∧
    (∃ h : Homotopy (f ≫ g) (𝟙 T), h.h ≫ π = fst _ _ ≫ π) ∧
    ∃ h : Homotopy (g ≫ f) (𝟙 T'), h.h ≫ π' = fst _ _ ≫ π'

variable {Q T : SSet.{u}}

/-- The total space of the underlying `S`-valued functor of `p : T ⟶ Q × N(Fin∗)`: over `⟨1⟩`.
See more: Lurie, Elliptic Cohomology I, Remark 3.4.3.
Catalogue: ht-def-corepresentable-cmon-valued-functor. -/
abbrev underlyingSpace (p : T ⟶ Q ⊗ N(Fin∗)) : SSet.{u} :=
  pullback (p ≫ snd _ _) (const (X := Δ[0]) (finPointedVertex 1))

/-- The underlying functor `Q → CMon → S` of a `CMon`-valued functor `p : T ⟶ Q × N(Fin∗)`.
See more: Lurie, Elliptic Cohomology I, Remark 3.4.3.
Catalogue: ht-def-corepresentable-cmon-valued-functor. -/
def underlyingFunctor (p : T ⟶ Q ⊗ N(Fin∗)) : underlyingSpace p ⟶ Q :=
  pullback.fst _ _ ≫ p ≫ fst _ _

/-- See more: Lurie, Elliptic Cohomology I, Remark 3.4.3.
Catalogue: ht-def-corepresentable-cmon-valued-functor. -/
def IsCorepresentable (p : T ⟶ Q ⊗ N(Fin∗)) : Prop :=
  ∃ (A : Q _⦋0⦌) (f : underlyingSpace p ⟶ underSpace Q A),
    IsFiberHomotopyEquiv (underlyingFunctor p) (corepresented Q A) f

/-- Evaluation `CAlg(C) × N(Fin∗) ⟶ C^⊠`, `(B, ⟨m⟩) ↦ B⟨m⟩`.
See more: Lurie, Elliptic Cohomology I, Construction 3.5.1 (The Affine Line).
Catalogue: ht-con-affine-line. -/
def commAlgebraEval : commAlgebras r ⊗ N(Fin∗) ⟶ E :=
  lift (snd _ _) (fst _ _ ≫ pullback.fst _ _ ≫ (commAlgebraFamily r).ι ≫ pullback.fst _ _) ≫
    (ihom.ev N(Fin∗)).app E

/-- The total space of `A¹`: over `(B, ⟨m⟩)`, edges `1⟨m⟩ → B⟨m⟩` of `C^⊠` over the degenerate
edge at `(⟨m⟩, ⟨1⟩)`, i.e. `Map_{C^m}(1, B)^{×m}`, `1 = u` the unit (initial) algebra.
See more: Lurie, Elliptic Cohomology I, Construction 3.5.1 (The Affine Line).
Catalogue: ht-con-affine-line. -/
abbrev affineLineTotal (u : {a : (commAlgebras r) _⦋0⦌ // IsHomInitial _ a}) : SSet.{u} :=
  pullback (lift (lift (evalAt (K := Δ[1]) E (stdSimplex.obj₀Equiv.symm 0))
      (evalAt (K := Δ[1]) E (stdSimplex.obj₀Equiv.symm 1))) ((ihom Δ[1]).map r))
    (lift (lift (lift (const u.1) (snd _ _) ≫ commAlgebraEval r) (commAlgebraEval r))
      (commAlgebraEval r ≫ r ≫ curry (snd Δ[1] _)))

/-- The *affine line* `A¹ : CAlg(C) → CMon`, `B ↦ Map_C(1, B)`: `CAlg(e)` for the lax symmetric
monoidal `e = Map_C(1, -)`.
See more: Lurie, Elliptic Cohomology I, Construction 3.5.1 (The Affine Line).
Catalogue: ht-con-affine-line. -/
def affineLine (u : {a : (commAlgebras r) _⦋0⦌ // IsHomInitial _ a}) :
    affineLineTotal r u ⟶ commAlgebras r ⊗ N(Fin∗) :=
  pullback.snd _ _

/-- An edge `e` of `T` lies over `(id_B, φ)` for `p : T ⟶ Q × N(Fin∗)`.
See more: Lurie, Elliptic Cohomology I, Construction 3.9.4 (The Functor GL_1).
Catalogue: ht-con-units-functor-gl-1. -/
def IsVerticalOver (p : T ⟶ Q ⊗ N(Fin∗)) (e : T _⦋1⦌) (φ : N(Fin∗) _⦋1⦌) : Prop :=
  (p ≫ fst _ _).app _ e = Q.σ 0 ((p ≫ fst _ _).app _ (T.δ 1 e)) ∧ (p ≫ snd _ _).app _ e = φ

/-- `v` is invertible in `π₀` of its fibre: some `w` has `[v][w] = 1`, read on edges of `T` over
`ρ¹, ρ², μ : ⟨2⟩ → ⟨1⟩` and `⟨0⟩ → ⟨1⟩`.
See more: Lurie, Elliptic Cohomology I, Construction 3.9.4 (The Functor GL_1).
Catalogue: ht-con-units-functor-gl-1. -/
def IsInvertibleVertex (p : T ⟶ Q ⊗ N(Fin∗)) (v : T _⦋0⦌) : Prop :=
  ∃ (w y z z₀ : T _⦋0⦌) (e₁ : Edge z v) (e₂ : Edge z w) (e₃ : Edge z y) (e₄ : Edge z₀ y),
    IsVerticalOver p e₁.edge (finPointedEdge (FinBasedSet.rho 2 0)) ∧
    IsVerticalOver p e₂.edge (finPointedEdge (FinBasedSet.rho 2 1)) ∧
    IsVerticalOver p e₃.edge (finPointedEdge (FinBasedSet.fold 2)) ∧
    IsVerticalOver p e₄.edge (finPointedEdge (FinBasedSet.fold 0))

/-- The total space of `GL₁`: vertices of `A¹` whose inert transports to `⟨1⟩` are invertible.
See more: Lurie, Elliptic Cohomology I, Construction 3.9.4 (The Functor GL_1).
Catalogue: ht-con-units-functor-gl-1. -/
def unitsTotal (u : {a : (commAlgebras r) _⦋0⦌ // IsHomInitial _ a}) :
    (affineLineTotal r u).Subcomplex :=
  fullSubcomplex _ fun x => ∀ (v : (affineLineTotal r u) _⦋0⦌) (e : Edge x v) (φ : N(Fin∗) _⦋1⦌),
    IsVerticalOver (affineLine r u) e.edge φ → IsInertEdge φ →
      N(Fin∗).δ 0 φ = finPointedVertex 1 → IsInvertibleVertex (affineLine r u) v

/-- The *units functor* `GL₁ : CAlg(C) → CMon^gp`, `R ↦` the invertible components of `A¹(R)`.
See more: Lurie, Elliptic Cohomology I, Construction 3.9.4 (The Functor GL_1).
Catalogue: ht-con-units-functor-gl-1. -/
def units (u : {a : (commAlgebras r) _⦋0⦌ // IsHomInitial _ a}) :
    (unitsTotal r u : SSet.{u}) ⟶ commAlgebras r ⊗ N(Fin∗) :=
  (unitsTotal r u).ι ≫ affineLine r u

end SSet
