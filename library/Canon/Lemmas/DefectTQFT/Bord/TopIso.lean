/-
Homeomorphisms of labelled complexes that keep labels and orientations.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.SmoothSphere.Basic

/-!
# Homeomorphisms that keep labels and orientations

A homeomorphism of the realisations of two labelled complexes may keep the labels and orientations
without being piecewise linear.  These are the notions with which such homeomorphisms are made
piecewise linear, one stratum after the other.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsTopIso g`: the homeomorphism `g` keeps labels and orientations.
* `DefectTQFT.StratifiedComplex.IsPLAt g x`, `DefectTQFT.StratifiedComplex.IsPLOn g A`: piecewise
  linearity at a point and on a subset.
* `DefectTQFT.StratifiedComplex.walls P`, `DefectTQFT.StratifiedComplex.bare P`: the points below
  the top index, and those where a complex of dimension three is singular without a wall.
* `DefectTQFT.StratifiedComplex.IsSurfaceComplex P A`: subcomplexes along which a complex of
  dimension three can be cut open.
* `DefectTQFT.DefectBordism.ends W`: the points of the two ends.
-/

open Set Topology Filter SignedModel

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- The map `g` is piecewise linear at `x`. -/
def IsPLAt (g : P.Space → Q.Space) (x : P.Space) : Prop :=
  PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ g) x

/-- The map `g` is piecewise linear on the set `A`. -/
def IsPLOn (g : P.Space → Q.Space) (A : Set P.Space) : Prop :=
  ∀ x : A, PL.IsAffineSelectionAt (fun y : A => y.1.1) (fun y : A => (g y).1) x

/-- A map is piecewise linear near the points where it is. -/
theorem isOpen_isPLAt (g : P.Space → Q.Space) : IsOpen {x | IsPLAt g x} :=
  isOpen_iff_mem_nhds.2 fun x ⟨u, hu, A, hA⟩ => by
    obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
    exact mem_of_superset (hv.mem_nhds hxv) fun y hy =>
      ⟨u, mem_of_superset (hv.mem_nhds hy) hvu, A, hA⟩

/-- A map that is piecewise linear at the points of a set is so on the set. -/
theorem isPLOn_of_isPLAt {g : P.Space → Q.Space} {A : Set P.Space} (h : ∀ x ∈ A, IsPLAt g x) :
    IsPLOn g A := fun x => by
  obtain ⟨u, hu, B, hB⟩ := h x.1 x.2
  exact ⟨Subtype.val ⁻¹' u, continuous_subtype_val.continuousAt.preimage_mem_nhds hu, B,
    fun y hy => hB y.1 hy⟩

/-- The homeomorphism `g` keeps the labels, and the orientations of the simplices that are top in
their stratum: read in the coordinates of two such simplices it has the local degree that their
signs ask for. -/
structure IsTopIso (g : P.Space ≃ₜ Q.Space) : Prop where
  labelAt_eq : ∀ x, Q.labelAt (g x) = P.labelAt x
  orientation : ∀ {k s t} (hs : s.card = k + 1) (ht : t.card = k + 1), P.IsTop s → Q.IsTop t →
    ∀ x, P.support x.1 = s → Q.support (g x).1 = t →
      ∃ f, HasLocalDegree (P.orient s * Q.orient t) f (simplexCoords hs x.1) ∧
        ∀ᶠ y in 𝓝 x, P.support y.1 = s → simplexCoords ht (g y).1 = f (simplexCoords hs y.1)

/-- The points below the top index. -/
def walls (P : StratifiedComplex L c) : Set P.Space :=
  {x | ∃ y, P.labelAt x = some y ∧ y.1 ≠ Fin.last n}

/-- The points of index `0` and the points of bare lines, which meet no wall. -/
def bare {L : Fin 4 → Type u} (P : StratifiedComplex L 0) : Set P.Space :=
  {x | ∃ y, P.labelAt x = some y ∧ ((y.1 : ℕ) = 0 ∨ (y.1 : ℕ) = 1 ∧
    ∀ t z, P.support x.1 ⊆ t → P.label t = some z → (z.1 : ℕ) ≠ 2)}

/-- The set `A` of simplices of `P` is a subcomplex of pure dimension two that meets every component
and has connected links at its vertices. -/
structure IsSurfaceComplex (P : StratifiedComplex L c) (A : Set (Finset ℕ)) : Prop where
  subset_faces : A ⊆ P.faces
  mem_of_subset : ∀ s ∈ A, ∀ t ⊆ s, t.Nonempty → t ∈ A
  exists_triangle : ∀ s ∈ A, ∃ t ∈ A, s ⊆ t ∧ t.card = 3
  card_le_three : ∀ s ∈ A, s.card ≤ 3
  connected : ∀ v a b, {v, a} ∈ A → {v, b} ∈ A → a ≠ v → b ≠ v →
    Relation.ReflTransGen (fun x y => x ≠ v ∧ y ≠ v ∧ {v, x, y} ∈ A) a b
  exists_mem_component : ∀ x : P.Space, ∃ y ∈ connectedComponent x, P.support y.1 ∈ A

/-- Near the set `A`, on which they are equal, the maps `e` and `g` take every point to the same
side of the image of `A`. -/
def SameSides (A : Set P.Space) (g e : P.Space → Q.Space) : Prop :=
  ∀ x ∈ A, ∀ U ∈ 𝓝 (g x), ∀ᶠ y in 𝓝 x, y ∉ A → e y ∈ connectedComponentIn (U \ g '' A) (g y)

end StratifiedComplex

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- The vertices of the two ends. -/
def endVertices (W : DefectBordism M N) : Set ℕ :=
  W.inMap '' M.complex.vertices ∪ W.outMap '' N.complex.vertices

/-- The points of the two ends. -/
def ends (W : DefectBordism M N) : Set W.complex.Space :=
  {x | (∃ s ∈ M.complex.faces, W.complex.support x.1 = s.image W.inMap) ∨
    ∃ s ∈ N.complex.faces, W.complex.support x.1 = s.image W.outMap}

/-- The homeomorphism `g` is linear on the simplices that meet the two ends, and is the identity of
the ends. -/
def IsIdNearEnds (W W' : DefectBordism M N) (g : W.complex.Space ≃ₜ W'.complex.Space) : Prop :=
  ∃ κ : ℕ → ℕ, (∀ v ∈ M.complex.vertices, κ (W.inMap v) = W'.inMap v) ∧
    (∀ v ∈ N.complex.vertices, κ (W.outMap v) = W'.outMap v) ∧
    ∀ x : W.complex.Space, (∃ v ∈ W.endVertices, x.1 v ≠ 0) →
      (g x).1 = markPoint κ (W.complex.support x.1) x.1

end DefectBordism

end DefectTQFT
