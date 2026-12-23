/-
The index of a holomorphic current in embedded contact homology.
-/
import Canon.EmbeddedContact.Current
import Canon.Manifold3.ConleyZehnder

/-!
# The ECH index

Fix a trivialisation `τ` of `ker α` over the orbits concerned.  It is given here by a section `ψ`
of `ker α` without zeros on them, with the frame `(ψ, J ψ)`.  The index of a current `𝒞` from the
orbit set `p` to the orbit set `m` is

`I(𝒞) = c_τ(𝒞) + Q_τ(𝒞) + ∑_C ∑_{k ≤ p C} CZ_τ(C^k) - ∑_C ∑_{k ≤ m C} CZ_τ(C^k)`.

The relative Chern number `c_τ` is the number of zeros of a section of `ker α` along the curves
that equals `ψ` near the punctures.  The relative intersection number `Q_τ` is the number of
intersections of the current with a copy that is pushed a small way along `ψ` near the punctures;
the pushed copy has linking number zero with the current in the frame of `ψ`, so no linking
correction occurs.

## Main definitions

* `EmbeddedContact.HasOrbitIndex α J ψ C k n`: `n` is `CZ_τ(C^k)`.
* `EmbeddedContact.HasRelativeChernNumber α ψ u c`: `c` is `c_τ` of one curve.
* `EmbeddedContact.HasRelativeIntersection α ψ u v q`: `q` is `Q_τ` of two curves.
* `EmbeddedContact.HasECHIndex α J p m 𝒞 I`: `I` is the ECH index of the current `𝒞`.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (ψ : (x : M) → TangentSpace (𝓡 3) x)

/-- Over the set `C` the vector field `ψ` lies in `ker α` and has no zero, so that there it gives
a trivialisation of `ker α`. -/
def IsFrameOn (C : Set M) : Prop :=
  ∀ y ∈ C, α y (fun _ => ψ y) = 0 ∧ ψ y ≠ 0

/-- The map `u` is a surface framed by `ψ` at its ends: a compact Riemann surface less finitely
many punctures, mapped smoothly, each puncture an end at a closed orbit, such that `ψ` trivialises
`ker α` over these orbits and is continuous at their points. -/
def IsFramedSurface (u : Parametrisation M) : Prop :=
  IsManifold 𝓘(ℂ) ω u.Domain ∧ CompactSpace u.Domain ∧ T2Space u.Domain ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior ∧
    ∀ p ∈ u.punctures, ∃ σ C m, u.IsEnd α p σ C m ∧ IsFrameOn α ψ C ∧
      ∀ y ∈ C, ContinuousAt (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) y

/-- The linearised flow `φ` along the trajectory of `x`, on `ker α`, written in the frame
`(ψ, J ψ)`: a point `a + b i` of the plane stands for `a ψ + b J ψ`, and the coordinates of a
vector are read with `dα`, which drops the Reeb direction. -/
def framedFlow (φ : ℝ → M → M) (x : M) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  let y := φ t x
  let a : EuclideanSpace ℝ (Fin 3) := ψ y
  let b : EuclideanSpace ℝ (Fin 3) := J y (ψ y)
  let dα : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α y
  let re : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := -(dα ![a, b])⁻¹ • dα.toContinuousLinearMap ![b, 0] 1
  let im : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (dα ![a, b])⁻¹ • dα.toContinuousLinearMap ![a, 0] 1
  (re.smulRight (1 : ℂ) + im.smulRight Complex.I).comp
    ((Manifold3.flowDifferential φ t x).comp
      (Complex.reCLM.smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x) +
        Complex.imCLM.smulRight (show EuclideanSpace ℝ (Fin 3) from J x (ψ x))))

/-- The integer `n` is the *Conley–Zehnder index of the `k`-fold cover of the closed Reeb orbit
`C`* in the trivialisation of `ker α` by `(ψ, J ψ)`, the cover being nondegenerate: the index of
the linearised flow over `k` periods in this frame, which at that time fixes no non-zero vector.
There is exactly one such integer in each trivialisation: `EmbeddedContact.exists_hasOrbitIndex`,
`EmbeddedContact.HasOrbitIndex.unique`. For a nondegenerate contact form the indices of all covers
of `C` come from one real number `θ`, the index of the `k`-fold cover being `⌊kθ⌋ + ⌈kθ⌉`:
`EmbeddedContact.exists_hasOrbitIndex_eq_floor_add_ceil`.

See more: standard textbooks
Convention: a relation, for positive `k` and nondegenerate covers; on `C` the frame `(ψ, J ψ)` is continuous, `ψ` lies in `ker α` without zeros and `dα(ψ, J ψ)` is positive, so that the frame is positive; `J` is otherwise free; the orbit may be read from any of its points. -/
def HasOrbitIndex (C : Set M) (k : ℕ) (n : ℤ) : Prop :=
  0 < k ∧ IsFrameOn α ψ C ∧ (∀ y ∈ C, 0 < Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)]) ∧
    ContinuousOn (fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) M)) C ∧
    ContinuousOn (fun y => (⟨y, J y (ψ y)⟩ : TangentBundle (𝓡 3) M)) C ∧
    ∃ (φ : ℝ → M → M) (γ : ℝ → M) (T : ℝ), Manifold3.IsReebFlow α φ ∧
      Manifold3.IsReebOrbit α γ T ∧ range γ = C ∧
      (∀ v, framedFlow α J ψ φ (γ 0) (k * T) v = v → v = 0) ∧
      Manifold3.conleyZehnderIndex (framedFlow α J ψ φ (γ 0)) (k * T) = n

/-- The derivative at `z` of a section `s` along `f`, read in the chart at `f z`. -/
def sectionDeriv {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (f : D → M)
    (s : D → EuclideanSpace ℝ (Fin 3)) (z : D) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun z' => tangentCoordChange (𝓡 3) (f z') (f z) (f z') (s z')) z

/-- The local sign of the zero `z` of a section `s` of `ker α` along `f`: that of `dα` on the
images of `1` and `i` under its derivative. -/
def zeroSign {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (f : D → M)
    (s : D → EuclideanSpace ℝ (Fin 3)) (z : D) : ℤ :=
  SignType.sign (Manifold.extDeriv (𝓡 3) α (f z)
    ![sectionDeriv f s z 1, sectionDeriv f s z Complex.I])

/-- The integer `c` is the *relative first Chern number* `c_τ` of the curve `u` for the
trivialisation `τ` that `ψ` gives over the orbits at the ends of `u`: some smooth section of
`ker α` along `u` equals `ψ` outside a compact subset of the punctured surface, has finitely many
zeros, all transverse, and `c` is the sum of their signs. There is exactly one such number, by
`EmbeddedContact.existsUnique_hasRelativeChernNumber`. On a closed manifold it depends only on the
ends of `u` and on the class of `u` relative to the orbits there, as in the source:
`EmbeddedContact.HasSameClass.relativeChernNumber_eq`. On a closed manifold it is the number that
the source defines by a compact surface in `[-1, 1] × M` representing the class of `u` and a section
of `ker α` along it that is constant with respect to `τ` on the boundary:
`EmbeddedContact.hasRelativeChernNumber_iff_exists_isRepresentative`. Another trivialisation changes
it by the turns over the orbits at the ends, counted with the signs and the multiplicities of the
ends: `EmbeddedContact.HasRelativeChernNumber.change_frame`.

See more: Hutchings, An index inequality for embedded pseudoholomorphic curves in symplectizations, §2
See more: standard textbooks
Convention: the surface is oriented by its charts and `ker α` by `dα`; the surface is a compact Riemann surface less the punctures, mapped smoothly, and each puncture is an end at an orbit over which `ψ` lies in `ker α` without zeros and is continuous. -/
def HasRelativeChernNumber (u : Parametrisation M) (c : ℤ) : Prop :=
  IsFramedSurface α ψ u ∧ ∃ (s : u.Domain → EuclideanSpace ℝ (Fin 3)) (K : Set u.Domain),
    IsCompact K ∧ K ⊆ u.interior ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨(u.map z).2, s z⟩ : TangentBundle (𝓡 3) M)) u.interior ∧
    (∀ z ∈ u.interior, α (u.map z).2 (fun _ => s z) = 0) ∧
    (∀ z ∈ u.interior \ K, s z = ψ (u.map z).2) ∧
    ∃ Z : Finset u.Domain,
      (Z : Set u.Domain) = {z ∈ u.interior | s z = 0} ∧
      (∀ z ∈ Z, zeroSign α (fun z' => (u.map z').2) s z ≠ 0) ∧
      ∑ z ∈ Z, zeroSign α (fun z' => (u.map z').2) s z = c

/-- The differential at `z` of a map to `ℝ × M`, by its two components. -/
def pairDeriv {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (g : D → ℝ × M) (z : D)
    (h : ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  ((show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (g z').1) z) h,
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (g z').2) z) h)

/-- The volume form `ds ∧ α ∧ dα` of `ℝ × M` at a point over `x`. -/
def volume (x : M) (w : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 4, (-1) ^ (i : ℕ) * (w i).1 *
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) x
      (fun j => (w (i.succAbove j)).2)

/-- The sign of the intersection of the maps `g` at `z` and `g'` at `w`, a common point. -/
def intersectionSign {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
    [ChartedSpace ℂ D'] (g : D → ℝ × M) (g' : D' → ℝ × M) (z : D) (w : D') : ℤ :=
  SignType.sign (volume α (g z).2
    ![pairDeriv g z 1, pairDeriv g z Complex.I, pairDeriv g' w 1, pairDeriv g' w Complex.I])

/-- The map `g` is the curve `v` with the point over `x` moved to `P x` near the punctures: it is
homotopic to that map through maps which all equal it outside one compact subset of the punctured
surface. -/
def IsPushed (v : Parametrisation M) (P : M → M) (g : v.Domain → ℝ × M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g v.interior ∧
    ∃ (K : Set v.Domain) (H : ℝ → v.Domain → ℝ × M), IsCompact K ∧ K ⊆ v.interior ∧
      ContinuousOn (fun q : ℝ × v.Domain => H q.1 q.2) (Icc 0 1 ×ˢ v.interior) ∧
      (∀ z ∈ v.interior, H 0 z = ((v.map z).1, P (v.map z).2) ∧ H 1 z = g z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ v.interior \ K, H t z = ((v.map z).1, P (v.map z).2)

/-- The integer `q` is the *relative intersection number* `Q_τ` of the curves `u` and `v` for the
trivialisation `τ` that `ψ` gives over the orbits at their ends: for some motion `P` of `M`
starting at the identity with initial velocity `ψ`, and all small positive `ε`, a copy of `v`
pushed by `P ε` near its punctures meets `u` transversally in finitely many points, with signs
adding up to `q`. This is the number `#(S ∩ S') - l_τ(S, S')` of the source, for some
representatives `S` and `S'` of the classes of `u` and `v` in `[-1, 1] × M`:
`EmbeddedContact.hasRelativeIntersection_iff_exists_isRepresentative`. On a closed contact manifold,
for smooth `ψ`, every pair of representatives gives the same number
(`EmbeddedContact.IsRepresentative.hasRelativeIntersection_iff`), and two such curves have exactly
one (`EmbeddedContact.existsUnique_hasRelativeIntersection`).

See more: Hutchings, An index inequality for embedded pseudoholomorphic curves in symplectizations, §2
See more: standard textbooks
Convention: `ℝ × M` is oriented by `ds ∧ α ∧ dα`; pushing along `τ` makes each end's linking number zero, so none is subtracted; both are compact Riemann surfaces less punctures, mapped smoothly, the punctures being ends at orbits over which `ψ` lies in `ker α`, continuous and without zeros. -/
def HasRelativeIntersection (u v : Parametrisation M) (q : ℤ) : Prop :=
  IsFramedSurface α ψ u ∧ IsFramedSurface α ψ v ∧ ∃ P : ℝ → M → M,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun r : ℝ × M => P r.1 r.2) ∧
    (∀ x, P 0 x = x) ∧
    (∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x))) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (g : v.Domain → ℝ × M) (S : Finset (u.Domain × v.Domain)),
      IsPushed v (P ε) g ∧
      (S : Set (u.Domain × v.Domain)) =
        {r ∈ u.interior ×ˢ v.interior | u.map r.1 = g r.2} ∧
      (∀ r ∈ S, intersectionSign α u.map g r.1 r.2 ≠ 0) ∧
      ∑ r ∈ S, intersectionSign α u.map g r.1 r.2 = q

/-- The sum of `n C k` over the orbits `C` of the orbit set `p` and `1 ≤ k ≤ p C`: all covers up to
the multiplicity count, where a Fredholm index counts only the covers at the ends. -/
def coverSum {α : Type*} (n : α → ℕ → ℤ) (p : α →₀ ℕ) : ℤ :=
  ∑ C ∈ p.support, ∑ k ∈ Finset.Icc 1 (p C), n C k

/-- The value `c_τ + Q_τ + CZ^I_τ` from the invariants `c`, `q` of components of multiplicities
`d` and the indices `n` of the covers: linear in `d` in the first term, quadratic in the
second. -/
def indexValue {ι α : Type*} [Fintype ι] (d : ι → ℕ) (c : ι → ℤ) (q : ι → ι → ℤ)
    (n : α → ℕ → ℤ) (p m : α →₀ ℕ) : ℤ :=
  ∑ i, (d i : ℤ) * c i + ∑ i, ∑ j, (d i : ℤ) * (d j : ℤ) * q i j + (coverSum n p - coverSum n m)

/-- The integer `I` is the **ECH index** of the current `𝒞` from the orbit set `p` to the orbit
set `m`: for a section `ψ` of `ker α` without zeros on the orbits of `p` and `m` it is
`c_τ + Q_τ + CZ^I_τ`, where `c_τ` is linear and `Q_τ` quadratic in the components with their
multiplicities and `CZ^I_τ` adds the Conley–Zehnder indices of the covers of degree up to the
multiplicity at the positive ends and subtracts them at the negative ends. It is the index that the
source defines for the relative class of the current, by `c_τ` and `Q_τ` of one surface of this
class: `EmbeddedContact.Parametrises.hasECHIndex_iff`; there is such a surface:
`EmbeddedContact.exists_hasFamilyClass`. Every current of a nondegenerate contact form on a closed
manifold has exactly one index: `EmbeddedContact.existsUnique_hasECHIndex`.

See more: Hutchings, An index inequality for embedded pseudoholomorphic curves in symplectizations, §2
See more: standard textbooks
Convention: a relation; the class of the current enters only through its parametrised components, which form a representative; `J` is required to be compatible, and the index of the empty current is `0`. -/
def HasECHIndex (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ) (I : ℤ) : Prop :=
  IsCompatibleStructure α J ∧ ∃ ψ : (x : M) → TangentSpace (𝓡 3) x,
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) ∧
    (∀ x, α x (fun _ => ψ x) = 0) ∧
    ∃ u : ↥𝒞.support → Parametrisation M, Parametrises α J p m 𝒞 u ∧
    ∃ (c : ↥𝒞.support → ℤ) (q : ↥𝒞.support → ↥𝒞.support → ℤ) (n : Set M → ℕ → ℤ),
      (∀ i, HasRelativeChernNumber α ψ (u i) (c i)) ∧
      (∀ i j, HasRelativeIntersection α ψ (u i) (u j) (q i j)) ∧
      (∀ C ∈ p.support ∪ m.support, ∀ k ∈ Finset.Icc 1 (max (p C) (m C)),
        HasOrbitIndex α J ψ C k (n C k)) ∧
      I = indexValue (fun i : ↥𝒞.support => 𝒞 (i : Set (ℝ × M))) c q n p m

end EmbeddedContact

end
