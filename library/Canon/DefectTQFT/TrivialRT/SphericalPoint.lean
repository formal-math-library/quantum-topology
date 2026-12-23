import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.DefectTQFT.TrivialRT.Data
import Canon.DefectTQFT.TrivialRT.SphericalDatum
import Mathlib.Data.Nat.Bitwise

/-!
# The point labels of the orbifold datum of a spherical fusion category

The sphere around a point dual to a tetrahedron `0123` is the decorated dual of the boundary of
the tetrahedron: the vertex numbered `∑ 2 ^ i` is the barycentre of the face with the vertices
`i`.  Its four points are dual to the triangles and carry the sums of the spaces of triangles.

## Main definitions

* `DefectTQFT.tetrahedronSphere`: this sphere.
* `DefectTQFT.IsSphericalPointLabel`: the point labels `A₀⁺` and `A₀⁻`.
-/

universe u v v₁ u₁

open CategoryTheory MonoidalCategory Finset

noncomputable section

namespace DefectTQFT

/-- The vertices of the face whose barycentre has the number `m`. -/
def faceVertices (m : ℕ) : Finset ℕ :=
  (range 4).filter fun i => m.testBit i

/-- The numbers in `u` are those of a chain of proper faces of the tetrahedron. -/
def IsFaceChain (u : Finset ℕ) : Prop :=
  u.Nonempty ∧ ∀ m ∈ u, 1 ≤ m ∧ m ≤ 14 ∧
    ∀ m' ∈ u, m ≤ m' → faceVertices m ⊆ faceVertices m'

instance : DecidablePred IsFaceChain := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- A chain of proper faces has at most as many members as lead from its least one to a
triangle. -/
theorem IsFaceChain.card_add_card_le {u : Finset ℕ} (hu : IsFaceChain u) :
    u.card + (faceVertices (u.min' hu.1)).card ≤ 4 := by
  have hne := hu.1
  have hsub : u.image (fun m => (faceVertices m).card) ⊆
      Finset.Icc (faceVertices (u.min' hne)).card 3 := fun c hc => by
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hc
    obtain ⟨-, h14, -⟩ := hu.2 m hm
    refine mem_Icc.2 ⟨card_le_card
      ((hu.2 _ (u.min'_mem hne)).2.2 m hm (u.min'_le m hm)), ?_⟩
    have h3 : ∀ j < 15, (faceVertices j).card ≤ 3 := by decide +kernel
    exact h3 m (by omega)
  have hinj : Set.InjOn (fun m => (faceVertices m).card) (u : Set ℕ) := by
    intro a ha b hb hab
    have key : ∀ p < 15, ∀ q < 15, faceVertices p ⊆ faceVertices q →
        (faceVertices p).card = (faceVertices q).card → p = q := by decide +kernel
    rcases le_total a b with h | h
    · exact key a (by have := hu.2 a ha; omega) b (by have := hu.2 b hb; omega)
        ((hu.2 a ha).2.2 b hb h) hab
    · exact (key b (by have := hu.2 b hb; omega) a (by have := hu.2 a ha; omega)
        ((hu.2 b hb).2.2 a ha h) hab.symm).symm
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc] at this
  have := card_pos.2 hne
  omega

variable {L : Fin 4 → Type v} (r : L 3) (σ : L 2) (l : L 1)

/-- The label of an open simplex of the sphere around a point dual to a tetrahedron: by the number
of vertices of the least face of the chain. -/
def tetrahedronLabel (u : Finset ℕ) : Option (Σ i, L i) :=
  if h : IsFaceChain u then
    some (if (faceVertices (u.min' h.1)).card = 1 then ⟨3, r⟩
      else if (faceVertices (u.min' h.1)).card = 2 then ⟨2, σ⟩ else ⟨1, l⟩)
  else none

/-- The sphere around a positive point dual to a tetrahedron `0123`: the decorated dual of its
boundary, with the region label `r`, the surface label `σ` and the line label `l`.  A stratum is
oriented opposite to the dual orientation of a positive tetrahedron, read on chains that end at
the tetrahedron.  The sphere is the boundary of the ball around the point, the outward direction
last; around a negative point it is reversed. -/
def tetrahedronSphere : StratifiedComplex L 1 where
  label := tetrahedronLabel r σ l
  label_empty := by simp [tetrahedronLabel, IsFaceChain]
  finite_faces := (range 15).powerset.finite_toSet.subset fun u hu => by
    simp only [Set.mem_ofPred_eq, tetrahedronLabel] at hu
    by_cases h : IsFaceChain u
    · exact mem_coe.2 (mem_powerset.2 fun m hm => mem_range.2 (by
        have := h.2 m hm; omega))
    · simp [dif_neg h] at hu
  isSome_of_subset u t hu htu ht := by
    simp only [tetrahedronLabel] at hu ⊢
    by_cases h : IsFaceChain u
    · have h' : IsFaceChain t := ⟨ht, fun m hm =>
        ⟨(h.2 m (htu hm)).1, (h.2 m (htu hm)).2.1, fun m' hm' =>
          (h.2 m (htu hm)).2.2 m' (htu hm')⟩⟩
      simp [dif_pos h']
    · simp [dif_neg h] at hu
  card_le u x hx := by
    simp only [tetrahedronLabel] at hx
    by_cases h : IsFaceChain u
    swap
    · simp [dif_neg h] at hx
    rw [dif_pos h] at hx
    obtain rfl := Option.some_inj.1 hx
    have h1 := h.card_add_card_le
    have h0 : ∀ j < 15, 1 ≤ j → 1 ≤ (faceVertices j).card := by decide +kernel
    have := h0 _ (by have := h.2 _ (u.min'_mem h.1); omega) (h.2 _ (u.min'_mem h.1)).1
    split_ifs
    · change u.card + 1 ≤ 3 + 1; omega
    · change u.card + 1 ≤ 2 + 1; omega
    · change u.card + 1 ≤ 1 + 1; omega
  orient := StratifiedComplex.topOrient (tetrahedronLabel r σ l) 1 fun u =>
    -dualOrientation (fun _ => 1) ((u.sort (· ≤ ·) ++ [15]).map faceVertices)
  orient_eq_one := StratifiedComplex.topOrient_eq_one _ _ _

/-- The number of the barycentre of the face of the tetrahedron opposite to the vertex `i`. -/
def oppositeFace (i : Fin 4) : ℕ :=
  15 - 2 ^ (i : ℕ)

/-- The position among the three sheets at a triangle `abc`, `a < b < c`, of its edge with the
number `e`: `ac`, `ab`, `bc` in this order. -/
def edgeSlot (face e : ℕ) : ℕ :=
  if faceVertices face \ faceVertices e = ∅ then 3
  else
    let i := (faceVertices face \ faceVertices e).sup id
    let smaller := ((faceVertices face).filter (· < i)).card
    if smaller = 1 then 0 else if smaller = 0 then 2 else 1

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} (S : Fin N → C)
  (hS : ∀ i, IsSimpleObject k (S i)) (ψ : Fin N → kˣ) (φ : kˣ)

open Classical in
/-- The label `x` is the point label `A₀⁺` (`ε = 1`) or `A₀⁻` (`ε = -1`) of the orbifold datum of
the simple objects `S`: its sphere is the dual of the boundary of a tetrahedron in the labels of
the datum, the sheets at the point dual to a triangle are numbered as in the line label, and for
the sign `ε` its element has the coordinates `sphericalPointWeight`, a line that leaves the point
contributing a vector and one that arrives a covector; for the other sign, which does not occur,
the element is zero. -/
def IsSphericalPointLabel (ε : ℤˣ) (x : PointLabel k) : Prop :=
  x.sphere = tetrahedronSphere (L := trivialRTLabels k PEmpty.{u + 2}) (ULift.up φ)
      (sphericalSurface ψ φ) (sphericalLine S ψ φ) ∧
    (∀ p t, ∀ face ∈ p.cell, ∀ e ∈ t.1.cell, e ≠ face →
      (((x.marking p).number t : Fin p.label.size) : ℕ) = edgeSlot face e) ∧
    x.element (-ε) = 0 ∧
    ∀ y, x.element ε y = ∑ s : Fin 4 → TriangleColour k S,
      sphericalPointWeight S hS ε s * ∏ᶠ q : {q : Fin 4 × LineCell x.sphere //
          q.2.cell = {oppositeFace q.1}},
        if IsEmitting ε q.1.2 then
          (sphericalLine S ψ φ).coord (y q.1.2 : ℕ) (Pi.single (s q.1.1) 1 : TriangleColour k S → k)
        else ((sphericalLine S ψ φ).vec (y q.1.2 : ℕ) : TriangleColour k S → k) (s q.1.1)

end DefectTQFT
