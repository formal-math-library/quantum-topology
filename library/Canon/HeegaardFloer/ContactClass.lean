/-
The contact class in the Heegaard Floer homology of the manifold with the opposite orientation.
-/
import Canon.FloerApplications.ContactIndependence.SignedSystem
import Canon.HeegaardFloer.Contact
import Canon.HeegaardFloer.ContactClass.Reversed

/-!
# The contact class

The class of the distinguished generator of a contact diagram, read in the hat groups of the
system of a based manifold, is the contact class of the structure.

## Main definitions

* `HeegaardFloer.IsGeneratorClass x h`: the generator `x` is a cycle of the hat complex and `h` is
  its class.
* `HeegaardFloer.IsContactClass o w α c`: the element `c` of the total group `ĤF(-Y, w)` is
  the contact class of the structure of `α`.
* `HeegaardFloer.IsIntegralContactClass o w α or Ψ c`: the family `c` over the integers is the
  contact class up to sign, for the signed system `or`, `Ψ` of the groups at the diagrams.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace HeegaardFloer

open FloerAnalysis

/-- The element `h` of the hat homology is the *class of the generator* `x`: the pair `[x, 0]` is
a cycle and `h` is its homology class.

See more: standard textbooks
Convention: for the complex of any coefficients in any commutative ring on any set of generators, so over `F₂` and over `ℤ` alike. -/
def IsGeneratorClass {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R} (x : G)
    (h : levelHomology c Flavour.hat.levels) : Prop :=
  ∃ hx : Module.AEval'.of (lowerLevel R G Flavour.hat.levels) (Finsupp.single (x, ⟨0, rfl⟩) 1) ∈
      stableCycles (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels),
    Submodule.Quotient.mk ⟨_, hx⟩ = h

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- For vertices `N s` in the parts `s`, elements `G s n` at them with those of the part `mem s n`,
some of them `marked`, and groups `A s n`: the family `c` is at every marked element the class of
it when it is of the part and zero when not, and it is zero at every vertex of a part that has no
marked element of its own. -/
def IsContactClass.model {S : Type*} {N : S → Type*} {G A : ∀ s, N s → Type*}
    [∀ s n, Zero (A s n)] (marked : ∀ s n, G s n → Prop) (mem : ∀ s n, Set (G s n))
    (isClass : ∀ s n (x : G s n), x ∈ mem s n → A s n → Prop) (c : ∀ s n, A s n) : Prop :=
  (∀ s n x, marked s n x →
      (∀ hx : x ∈ mem s n, isClass s n x hx (c s n)) ∧ (x ∉ mem s n → c s n = 0)) ∧
    ∀ s n, c s n ≠ 0 → ∃ (n' : N s) (x : G s n'), marked s n' x ∧ x ∈ mem s n'

/-- The element `c` of the total group `ĤF(-Y, w)` over the field with two elements, the module of
the edges between the diagrams of `(-Y, w)`, is the *contact class* of the structure of `α` on
`(Y, o)`: at
every vertex whose diagram comes, with the distinguished generator `x`, from a supporting open
book and a basis of arcs, its component is the class of `x` when `x` is a generator of the
`Spin^c` structure of the vertex, and is zero when not; and it lies in the summands of the
structures of these generators: it is zero in the other ones.

See more: ghiggini-genus-one-fibred p.4 ; standard
Convention: coefficients F₂; the generator is that of Honda, Kazez and Matić (`IsContactDiagram`); that one element qualifies (independence of book and arcs) is a theorem, not built in; a form without contact diagrams, as one that is no contact form, has the class zero alone. -/
def IsContactClass (o : Manifold.Orientation (𝓡 3) Y) (w : Y)
    (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (c : totalModule (reversedBased o w) Flavour.hat) : Prop :=
  IsContactClass.model (N := FloerVertex (reversedBased o w) Flavour.hat)
    (A := fun _ n => n.floerGroup)
    (fun _ n (x : n.diagram.Generator) => IsContactDiagram o α n.diagram x)
    (fun s n => n.diagram.spinGenerators s)
    (fun s n x hx =>
      IsGeneratorClass (R := ZMod 2) (G := ↥(n.diagram.spinGenerators s))
        (c := fun u v => levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
          (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1)
        ⟨x, hx⟩)
    fun s n => (c s).1 n

/-- The element `h` is the class of the generator `x` or its negative. -/
def IsIntegralContactClass.IsSignedClass {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R}
    (x : G) (h : levelHomology c Flavour.hat.levels) : Prop :=
  IsGeneratorClass x h ∨ IsGeneratorClass x (-h)

/-- The family `c` is carried by each map `Ψ` to itself or its negative, and is a class in the
sense of `IsContactClass.model`. -/
def IsIntegralContactClass.model {S : Type*} {N : S → Type*} {G A : ∀ s, N s → Type*}
    [∀ s n, AddGroup (A s n)] (marked : ∀ s n, G s n → Prop) (mem : ∀ s n, Set (G s n))
    (isClass : ∀ s n (x : G s n), x ∈ mem s n → A s n → Prop)
    (Ψ : ∀ s n n', A s n → A s n') (c : ∀ s n, A s n) : Prop :=
  (∀ s n n', Ψ s n n' (c s n) = c s n' ∨ Ψ s n n' (c s n) = -c s n') ∧
    IsContactClass.model marked mem isClass c

/-- The family `c` of elements of the groups over the integers is the *contact class up to sign*
of the structure of `α`, in the one group up to sign that the orientations `or` and isomorphisms
`Ψ` make of the groups at the vertices of each structure: they form a signed system, whose maps on
the edges are the counts with signs, it carries `c` to itself or its negative, and at every vertex
with a contact diagram `c` is plus or minus the class of the distinguished generator `x` when `x`
is a generator of the structure, and zero when not; in the structures without such a generator
`c` is zero.

See more: ghiggini-genus-one-fibred p.4 ; standard
Convention: an element of `ĤF(-Y) / ±1` is a family over the vertices for a signed system, up to a sign in each structure, at most one being non-zero for a contact form; that one family qualifies is a theorem, not built in; with no contact diagram the class is zero. -/
def IsIntegralContactClass (o : Manifold.Orientation (𝓡 3) Y) (w : Y)
    (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (or : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s), n.diagram.Orientations)
    (Ψ : ∀ s (n n' : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology (or s n') n'.path Flavour.hat (n'.diagram.spinGenerators s))
    (c : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s)) :
    Prop :=
  (∀ s, FarFloer.ContactIndependence.IsSignedSystem (or s) (Ψ s)) ∧
    IsIntegralContactClass.model (N := FloerVertex (reversedBased o w) Flavour.hat)
      (fun _ n (x : n.diagram.Generator) => IsContactDiagram o α n.diagram x)
      (fun s n => n.diagram.spinGenerators s)
      (fun s n x hx =>
        IsIntegralContactClass.IsSignedClass (⟨x, hx⟩ : ↥(n.diagram.spinGenerators s)))
      (fun s n n' => Ψ s n n') c

end HeegaardFloer
