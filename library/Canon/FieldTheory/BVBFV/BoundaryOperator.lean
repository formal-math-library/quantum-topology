/-
The boundary operator and the BV Laplacian of BF-like theories.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Canon.Manifold.Integral
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# The boundary operator

The operator `Ω = Ω₀ + Ω_pert` acts on functions of composite boundary fields.  `Ω₀` is
`(-1)^d i ħ` times the derivation induced by the de Rham differential of the fields.  A term of
`Ω_pert` comes from a subgraph collapsing at the boundary: it replaces the composite fields at the
boundary vertices of the subgraph by one composite field of the word of external fields, whose
value is the form of the face.

## Main definitions

* `BVBFV.boundaryDeRhamOperator`: `Ω₀`.
* `BVBFV.residualLaplacian`: `Δ` on functions of the residual fields.
* `BVBFV.perturbativeBoundaryOperator`: `Ω_pert`.
* `BVBFV.boundaryOperator`, `BVBFV.masterOperator`: `Ω` and `ħ² Δ + Ω`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)

/-- `ħ ^ e` times the complex number `c`, as a constant series in the vertex variable. -/
def constantCoefficient (c : ℂ) (e : ℤ) : StateRing :=
  PowerSeries.C (hbarMonomial c e)

open Classical in
/-- The form `(-1)^r dα` for a form `α` of degree `q` in the place of a field with parameter of
degree `r`, as an element of the forms on the part `s`. -/
def signedDerivative (s : Set N) (r : ℤ) (q : ℕ) (α : sideForms n N s q) :
    sideForms n N s (q + 1) :=
  if h : Manifold.extDeriv (𝓡 n) α.1 ∈ sideForms n N s (q + 1) then
    (((r.negOnePow : ℤˣ) : ℤ) : ℝ) • ⟨Manifold.extDeriv (𝓡 n) α.1, h⟩
  else 0

/-- The differential of the boundary fields on one variable: nothing for a residual one, and for
a composite field the signed differential of its form. -/
def boundaryDifferential : (x : (G.variables ι).Point) → List (G.variables ι).Point
  | ⟨Sum.inl _, _⟩ => []
  | ⟨Sum.inr (inA, I, q), α⟩ =>
      [⟨Sum.inr (inA, I, q + 1),
        signedDerivative (bif inA then G.aPart else G.aPartᶜ)
          (compositeDegree n inA I.1.length - q) q α⟩]

/-- The recursion of `BVBFV.boundaryDeRhamOperator`. -/
def boundaryDeRhamAux (F : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → List (G.variables ι).Point → StateRing
  | _, [] => 0
  | pre, x :: l =>
      koszulSign StateRing (-1) ((G.variables ι).listDegree pre) *
          ((boundaryDifferential G x).map fun y => F (pre ++ y :: l)).sum +
        boundaryDeRhamAux F (pre ++ [x]) l

/-- **The unperturbed boundary operator** `Ω₀`: `(-1)^d i ħ` times the derivation by the de Rham
differential on all composite boundary fields.

See more: cmr-perturbative-quantum-gauge p.56
See more: cmr-perturbative-quantum-gauge p.41
Convention: it acts on all families of coefficients, on the multilinear graded symmetric ones as the source's operator; the differential of a form on a part of the boundary is one on that part if this is a union of components, and reads as zero where it is not; `(-1)^r` moves `d` past the field's parameter. -/
def boundaryDeRhamOperator (F : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing := fun l =>
  constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * boundaryDeRhamAux G F [] l

/-- The unit vector of a residual coordinate. -/
def residualPoint (inA : Bool) (i : ι) (r : G.Res) : (G.variables ι).Point :=
  ⟨Sum.inl (inA, i, r), (1 : ℝ)⟩

/-- **The BV Laplacian of the residual fields**,
`Δ = Σ (-1)^{k + (d - k) deg z} ∂/∂z ∂/∂z⁺` with `k = 1`, the sum over components and basis
elements, `deg z^{i,r} = 1 - deg r`.

See more: cmr-perturbative-quantum-gauge p.35
Convention: derivatives act from the left, so the coefficient of `∂F/∂z` on a list is that of `F` on the list with `z` put first; functions stand for half-densities through the constant coordinate density. -/
def residualLaplacian [Fintype ι] (F : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing := fun l =>
  ∑ i : ι, ∑ r : G.Res,
    koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) *
      F (residualPoint G false i r :: residualPoint G true i r :: l)

variable [T2Space N] [CompactSpace N]

open Classical in
/-- The variable with a composite field set to zero at the point `y`; meant for a boundary of
dimension zero, where this is again smooth. -/
def offPoint (y : N) : (G.variables ι).Point → (G.variables ι).Point
  | ⟨Sum.inr c, α⟩ => ⟨Sum.inr c,
      show sideForms n N (bif c.1 then G.aPart else G.aPartᶜ) c.2.2 from
        if h : (fun z => if z = y then 0 else
            (show sideForms n N (bif c.1 then G.aPart else G.aPartᶜ) c.2.2 from α).1 z) ∈
            sideForms n N (bif c.1 then G.aPart else G.aPartᶜ) c.2.2 then ⟨_, h⟩ else 0⟩
  | x => x

open Classical in
/-- The value of `F` after the collapse: on the new composite field of the word `J` with the form
`σ` followed by the remaining variables, or, for an empty word, the integral of `σ` times the
value on the remaining variables; in the latter case the point of collapse is distinct from those
of the remaining fields, which matters on a boundary of dimension zero. -/
def collapsedValue (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι) (q : ℕ)
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (F : List (G.variables ι).Point → StateRing) (rest : List (G.variables ι).Point) :
    StateRing :=
  if hJ : J ≠ [] then
    if hσ : σ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q then
      F (⟨Sum.inr (inA, ⟨J, hJ⟩, q), (⟨σ, hσ⟩ :
        sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)⟩ :: rest)
    else 0
  else if n = 0 then
    ∑ᶠ y : N,
      constantCoefficient ((Manifold.integral (𝓡 n) oN (fun z => if z = y then σ z else 0) : ℝ) : ℂ)
        0 * F (rest.map (offPoint G y))
  else constantCoefficient ((Manifold.integral (𝓡 n) oN σ : ℝ) : ℂ) 0 * F rest

variable [Fintype ι]

open Classical in
/-- The term of `Ω_pert` with `k' + 1` collapsing bulk vertices, on the list `l`: the sum over the
part of the boundary, over the boundary variables `A` of the collapsing subgraph, over the
monomials and over the joins, of the constant of the face times the collapsed value. -/
def collapseTerm (oN : Manifold.Orientation (𝓡 n) N) (k' : ℕ)
    (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) : StateRing :=
  ∑ inA : Bool,
    ∑ A ∈ (Finset.univ : Finset (Fin l.length)).powerset.filter (fun A =>
        ∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)),
      let inside := (List.finRange l.length).filter fun a => a ∈ A
      let outside := (List.finRange l.length).filter fun a => a ∉ A
      let S := inside.map l.get
      let order := ((inside ++ outside).map fun a => ((G.variables ι).degree (l.get a).1, a.1))
      ∑ τ : Fin (k' + 1) → V.Monomial,
        ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V G τ S inA),
          let J := externalWord V G τ S P
          let f : ℤ := (k' : ℤ) * (n + 1) + (boundaryCount G S : ℤ) * n
          let ext : ℤ := ((externalInsertions V G τ S P).map fun h => fieldDegree n h.field).sum
          let dimP : ℤ := ((k' : ℤ) + 1) * (n + 1) + (boundaryCount G S : ℤ) * n
          let sign : ℤˣ := (dimP + f * (ext + 1)).negOnePow * sortingSign order
          constantCoefficient
            (((k' + 1).factorial : ℂ)⁻¹ * ((sign : ℤ) : ℂ) * Complex.I * Complex.I ^ (k' + 1) *
              (∏ b, blockConstant n (blockAt G S b).1 (blockAt G S b).2.length) *
              ((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ S P *
              (blockConstant n inA J.length)⁻¹)
            (1 + (internalEdgeCount V G τ S P : ℤ) - ((k' : ℤ) + 1) -
              (∑ b, ((blockAt G S b).2.length : ℤ)) + J.length) *
          collapsedValue G oN inA J _ (boundaryFaceForm V G S τ P oN inA) F (outside.map l.get)

open Classical in
/-- **The perturbation `Ω_pert` of the boundary operator**: the sum, over the subgraphs with at
least one bulk vertex that may collapse to one point of the boundary, of the operators that
replace the composite fields at their boundary vertices by the composite field of their external
word times the form of the face, with `i ħ` and the sign of the face in Stokes' theorem; the
coefficient of the `K`th power of the vertex variable gathers `k` collapsing vertices and the
coefficient `K - k` of the function.

See more: cmr-perturbative-quantum-gauge p.59
See more: cmr-perturbative-quantum-gauge p.63
Convention: defined by the boundary faces: its standard part, the quantised boundary action, is a property, not put in; constant `± (i ħ) ^ (L + |J|)` for `L` loops and simple boundary fields; non-smooth face forms are zero; subgraphs whose composite fields keep external ones, `•`'s diagonal terms, count. -/
def perturbativeBoundaryOperator (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (G.variables ι).Point → StateRing) : List (G.variables ι).Point → StateRing :=
  fun l => PowerSeries.mk fun K => ∑ k' ∈ Finset.range K,
    PowerSeries.coeff (K - (k' + 1)) (collapseTerm V G oN k' F l)

/-- **The boundary operator** `Ω = Ω₀ + Ω_pert` of a BF-like theory. -/
def boundaryOperator (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (G.variables ι).Point → StateRing) : List (G.variables ι).Point → StateRing :=
  boundaryDeRhamOperator G F + perturbativeBoundaryOperator V G oN F

/-- The operator `ħ² Δ + Ω` of the modified quantum master equation. -/
def masterOperator (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (G.variables ι).Point → StateRing) : List (G.variables ι).Point → StateRing :=
  (fun l => constantCoefficient 1 2 * residualLaplacian G F l) + boundaryOperator V G oN F

end BVBFV
