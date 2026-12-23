/-
The contact class of an open book over the integers, through its turned two-handle.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.HeegaardFloer.ContactClass.Reversed
import Canon.HeegaardFloer.PlusHomology
import Canon.Manifold3.ContactSpinClass
import Canon.StatementNotions.SignedFloerLimit

/-!
# The class of an open book over the integers

Surgery on the connected binding of an open book, framed by the page, gives a cobordism from `Y`
to a fibred manifold `Y₀`; read backwards it gives a map of hat groups over the integers, the
signed count of the triangles of a Heegaard triple.  The class of the open book is the image of a
homogeneous class over the generator of the plus group of the fibred structure.  It is an element
of `ĤF(-Y; ℤ)/{±1}`, in the summand of the canonical `Spin^c` structure of the contact structure.

## Main definitions

* `FarFloer.ContactIndependence.IsIntegralTwoHandleMap σ o₀ o m`: the map `m` of hat groups over the
  integers is induced by a two-handle cobordism turned around.
* `FarFloer.ContactIndependence.IsOpenBookClass α S c`: the element `c` is the class that the open
  book of the surgery `S` gives for the contact structure of `α`.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis StatementNotions

noncomputable section

namespace FarFloer.ContactIndependence

section Map

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- The linear map `m` is the map `F̂_W : ĤF(-Y₀; ℤ) → ĤF(-Y; ℤ)` of the *two-handle cobordism* `W`
from `Y` to `Y₀`, *turned around*, read in a Heegaard triple `σ` subordinate to the knot: it is
induced by the signed count of all triangles with a top generator `θ` in the middle corner,
`x ↦ f(x ⊗ θ)`, for one regular choice of the path of that corner and of the family over the
triangle, and for the orientations `o₀` and `o`.  For regular `J₀` and `J` and suitable orientations
there is such a map: `Supplements.ContactIndependence.exists_isIntegralTwoHandleMap`.

See more: ozsvath-szabo-holomorphic-disks p.66 ; ozsvath-szabo-holomorphic-disks p.68 ; ozsvath-szabo-genus-bounds p.16
Convention: hat map over ℤ, untwisted, no U-shift, on all generators, summed over Spin^c structures; triangle families nearly symmetric, so n_z ≥ 0; meant for generic `J₀`, `J`; that choices alter only signs is a theorem, not built in; `o₀`, `o` arbitrary, tied by that of triangles; `σ` carries subordination. -/
def IsIntegralTwoHandleMap (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (o₀ : D₀.Orientations)
    (o : D.Orientations)
    (m : D₀.integralHomology o₀ J₀ Flavour.hat univ →ₗ[ℤ[X]]
      D.integralHomology o J Flavour.hat univ) : Prop :=
  IsSignedUpperMap.ofTriple (X := TurnedTwoHandleTriple.reversed X₀)
    (X' := TurnedTwoHandleTriple.reversed X) σ.toTripleData σ.output σ.surfaceEquiv.1 o₀ o m

end Map

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}

open Classical in
/-- The class `e` of the total hat group of the diagram at the vertex `n` is the class `h` of the
summand of the structure `s`, with each generator `x` sent to `x`. -/
def IsOpenBookClass.IsInSummand {X : BasedThreeManifold} {s : X.SpinClass}
    (n : FloerVertex X .hat s) (o : n.diagram.Orientations) (h : integralGroup n o)
    (e : n.diagram.integralHomology o n.path .hat univ) : Prop :=
  ∃ ι, HasCoefficients (fun x y k => if x.1 = y.1 ∧ k = 0 then 1 else 0) ι ∧ ι h = e

/-- For groups `A₀ i` and `A j`: some element with the property `start` is carried to an element,
and all elements to which such elements are carried have the property `final`. -/
def IsOpenBookClass.HaveImages {ι κ : Type*} {A₀ : ι → Type*} {A : κ → Type*}
    (start : ∀ i, A₀ i → Prop) (carries : ∀ i j, A₀ i → A j → Prop) (final : ∀ j, A j → Prop) :
    Prop :=
  (∃ i j a b, start i a ∧ carries i j a b) ∧
    ∀ i j a b, start i a → carries i j a b → final j b

/-- The element `c` of `ĤF(-Y; ℤ)/{±1}` is the *class of the open book* of the surgery `S` for the
contact structure `ξ` of `α`, which the open book supports: it is `F̂_W(c₀)` up to sign, and it lies
in the summand of the canonical structure `s = k(ξ)`.  Here `c₀` is a homogeneous class of
`ĤF(-Y₀, k; ℤ)`, `k` the canonical structure of the fibration, whose image generates
`HF⁺(-Y₀, k; ℤ)`, and `F̂_W` is the map of the two-handle turned around.  The fibre of `Y₀`, a page
capped off, has genus at least two.  Two such open books of one contact structure can have no class
in common (`Supplements.ContactIndependence.exists_books_forall_not_isOpenBookClass`).

See more: ozsvath-szabo-genus-bounds p.16 ; ozsvath-szabo-heegaard-floer-homologies p.9 ; ozsvath-szabo-holomorphic-disks-three p.66
Convention: `c` is the one element that arises, whatever the diagrams, triple, `c₀` and signs; that one arises is a theorem, not built in; all groups have the canonical orientations; for fibre genus below two, outside the source, nothing qualifies. -/
def IsOpenBookClass (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (S : BindingSurgery X K π) {s : X.SpinClass}
    (c : SignedFloerLimit (reversedBased X.orientation X.basepoint) s) : Prop :=
  Manifold3.IsSupportingOpenBook X.orientation α K π ∧
    Manifold3.IsContactSpinClass X.orientation α s ∧
    IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1} ∧
    IsOpenBookClass.HaveImages
      (fun (i : (n : FloerVertex (reversedBased S.result.orientation S.result.basepoint) .hat
          S.canonicalClass) × n.diagram.Orientations)
          (a : i.1.diagram.integralHomology i.2 i.1.path .hat univ) =>
        i.1.diagram.IsCanonicalOrientation i.2 S.canonicalClass ∧
          ∃ c₀, i.1.diagram.IsHomogeneousGenerator i.2 i.1.path
            (i.1.diagram.spinGenerators S.canonicalClass) c₀ ∧
              IsOpenBookClass.IsInSummand i.1 i.2 c₀ a)
      (fun i (j : (n : FloerVertex (reversedBased X.orientation X.basepoint) .hat s) ×
          n.diagram.Orientations) a (b : j.1.diagram.integralHomology j.2 j.1.path .hat univ) =>
        j.1.diagram.IsCanonicalOrientation j.2 s ∧
          ∃ (σ : TurnedTwoHandleTriple S.isTwoHandle i.1.diagram i.1.path j.1.diagram j.1.path)
            (m : _), IsIntegralTwoHandleMap σ i.2 j.2 m ∧ m a = b)
      fun j b => ∃ h, IsOpenBookClass.IsInSummand j.1 j.2 h b ∧
        SignedFloerLimit.of j.1 j.2 h = c

end FarFloer.ContactIndependence

end
