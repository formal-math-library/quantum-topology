import Canon.DefectTQFT.Bord.DefectData
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.DefectTQFT.Orbifold.Triangulation
import Mathlib.Data.Nat.Bitwise

/-!
# Decorated duals of triangulations

An orbifold tuple has a label for the strata of each positive dimension and two labels for
points.  It decorates the dual stratification of a triangulation with total order: the stratum
dual to a simplex gets the label of its dimension, and a point the label of its sign.  The
decorated dual is a stratified complex on the barycentric subdivision, the barycentre of a
simplex `s` being the vertex numbered `∑ i ∈ s, 2 ^ i`; along a chain of simplices these numbers
increase.

## Main definitions

* `DefectTQFT.OrbifoldLabels D`: the tuples `(A_n, …, A_1, A_0^+, A_0^-)`.
* `DefectTQFT.OrbifoldLabels.dualComplex`: the decorated dual of a signed ordered complex.
* `DefectTQFT.OrbifoldLabels.dualObjectComplex`: the decorated dual in an object.
-/

noncomputable section

namespace DefectTQFT

universe u

variable {n : ℕ}

/-- The labels underlying an orbifold datum for defect data `D` of dimension `n`: an element of
`D j` for each `1 ≤ j ≤ n` and two labels for points, one for each sign.  They become an orbifold
datum with the compatibility and the invariance of `OrbifoldDatum`. -/
def OrbifoldLabels (D : DefectData.{u} n) : Type u :=
  (∀ j : Fin n, D.Label j.succ) × D.Label 0 × D.Label 0

namespace OrbifoldLabels

/-- The labels with `label j` on the strata of dimension `j + 1` and `pos`, `neg` on points. -/
def mk {D : DefectData.{u} n} (label : ∀ j : Fin n, D.Label j.succ) (pos neg : D.Label 0) :
    OrbifoldLabels D :=
  (label, pos, neg)

/-- The label `A_(j+1)` of the strata of dimension `j + 1`. -/
def label {D : DefectData.{u} n} (A : OrbifoldLabels D) (j : Fin n) : D.Label j.succ :=
  A.1 j

/-- The label `A_0^+` of positive points. -/
def pos {D : DefectData.{u} n} (A : OrbifoldLabels D) : D.Label 0 :=
  A.2.1

/-- The label `A_0^-` of negative points. -/
def neg {D : DefectData.{u} n} (A : OrbifoldLabels D) : D.Label 0 :=
  A.2.2

variable {D : DefectData.{u} n} (A : OrbifoldLabels D)

/-- The index and label of the stratum dual to a simplex with `p` vertices in an `n`-manifold
that has the sign `ε` when it is a top simplex. -/
def stratum (p : ℕ) (ε : ℤˣ) : Σ i, D.Label i :=
  if h : p ≤ n then
    if h₀ : 0 < p then ⟨Fin.succ ⟨n - p, by omega⟩, A.label _⟩ else ⟨0, A.pos⟩
  else ⟨0, if ε = 1 then A.pos else A.neg⟩

end OrbifoldLabels

variable {N : ℕ}

/-- The number of the barycentre of a set of vertices. -/
def barycentreNumber (s : Finset (Fin N)) : ℕ := ∑ i ∈ s, 2 ^ (i : ℕ)

/-- The set of vertices with a given number. -/
def vertexSetOf (N m : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => m.testBit (i : ℕ)

/-- The simplices that a set of numbers stands for. -/
def chainOf (N : ℕ) (u : Finset ℕ) : Finset (Finset (Fin N)) :=
  u.image (vertexSetOf N)

/-- The numbers in `u` are those of the members of a chain of simplices of `K`. -/
def IsNumberedChain (K : PreAbstractSimplicialComplex (Fin N)) (u : Finset ℕ) : Prop :=
  (∀ m ∈ u, barycentreNumber (vertexSetOf N m) = m) ∧
    chainOf N u ∈ (barycentricSubdivision K).faces

theorem IsNumberedChain.mono {K : PreAbstractSimplicialComplex (Fin N)} {u t : Finset ℕ}
    (hu : IsNumberedChain K u) (htu : t ⊆ u) (ht : t.Nonempty) : IsNumberedChain K t :=
  ⟨fun m hm => hu.1 m (htu hm), ((barycentricSubdivision K).isRelLowerSet_faces hu.2).2
    (Finset.image_subset_image htu) (ht.image _)⟩

/-- The least member of a chain is a member of it. -/
theorem dualCell_mem {c : Finset (Finset (Fin N))}
    (hc : IsChain (· ⊆ ·) (c : Set (Finset (Fin N)))) (hne : c.Nonempty) : dualCell c ∈ c := by
  obtain ⟨a, ha, hmin⟩ := c.exists_min_image Finset.card hne
  have hle : ∀ t ∈ c, a ⊆ t := fun t ht => by
    rcases hc.total ha ht with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmin t ht)).ge
  rwa [dualCell, dif_pos hne, le_antisymm (Finset.inf'_le id ha)
    (Finset.le_inf' hne id fun t ht => hle t ht), id_eq]

/-- A chain of sets has at most as many members as the numbers of vertices from its least member
to a bound. -/
theorem card_add_card_dualCell_le {c : Finset (Finset (Fin N))}
    (hc : IsChain (· ⊆ ·) (c : Set (Finset (Fin N)))) (hne : c.Nonempty) {b : ℕ}
    (hb : ∀ s ∈ c, s.card ≤ b) : c.card + (dualCell c).card ≤ b + 1 := by
  classical
  have hle : ∀ t ∈ c, dualCell c ⊆ t := fun t ht => by
    rw [dualCell, dif_pos hne]
    exact Finset.inf'_le id ht
  have hinj : Set.InjOn Finset.card (c : Set (Finset (Fin N))) := fun x hx y hy hxy => by
    rcases hc.total hx hy with h | h
    · exact Finset.eq_of_subset_of_card_le h hxy.ge
    · exact (Finset.eq_of_subset_of_card_le h hxy.le).symm
  have := Finset.card_le_card (show c.image Finset.card ⊆ Finset.Icc (dualCell c).card b from
    fun x hx => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_Icc.2 ⟨Finset.card_le_card (hle t ht), hb t ht⟩)
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at this
  have := hb _ (dualCell_mem hc hne)
  omega

/-- A numbered chain has as many numbers as members. -/
theorem IsNumberedChain.card_eq {K : PreAbstractSimplicialComplex (Fin N)} {u : Finset ℕ}
    (hu : IsNumberedChain K u) : (chainOf N u).card = u.card :=
  Finset.card_image_of_injOn fun x hx y hy h => by rw [← hu.1 x hx, ← hu.1 y hy, h]

/-- The factor of a stratum dual to a simplex with `p` vertices: `1` in a manifold of dimension
`n` and, in an end of one (`c = 1`), `(-1)` to one more than the index `n + 1 - p`. -/
abbrev endFactor (n c p : ℕ) : ℤˣ :=
  (-1) ^ (c * (n + 1 - p + 1))

namespace OrbifoldLabels

variable {D : DefectData.{u} n} (A : OrbifoldLabels D)

open Classical in
/-- The index and label of the open simplex of the subdivision with the numbers `u`, for chains
of simplices of dimension at most `n - c`. -/
def dualLabel (c : ℕ) (K : PreAbstractSimplicialComplex (Fin N)) (sign : Finset (Fin N) → ℤˣ)
    (u : Finset ℕ) : Option (Σ i, D.Label i) :=
  if IsNumberedChain K u ∧ ∀ s ∈ chainOf N u, s.card + c ≤ n + 1 then
    some (A.stratum (dualCell (chainOf N u)).card (sign (dualCell (chainOf N u))))
  else none

/-- The decorated dual of the complex `K` with ordered vertices and with signs on the increasing
listings of its simplices of dimension `n - c`: `c = 0` for manifolds of dimension `n` and
`c = 1` for the ends of such.  The stratum dual to a simplex with `j + 1` vertices has index
`n - j` and label `A (n - j)`, a point the label of its sign.  A stratum is oriented so that,
followed by the simplex, it gives the orientation of `K`; in an end, a stratum of index `i` has
`(-1) ^ (i + 1)` times that orientation.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.48
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.49
Convention: an end is oriented from its strata with the outward direction last, as a product with an interval, its signs with it first: hence the factor at `c = 1`. Meant for manifolds of dimension `n - c`; other complexes get the same formula, larger simplices dropped, smaller maximal ones with dual strata. -/
def dualComplex (c : ℕ) (K : PreAbstractSimplicialComplex (Fin N))
    (sign : Finset (Fin N) → ℤˣ) : StratifiedComplex D.Label c where
  label := A.dualLabel c K sign
  label_empty := by
    rw [dualLabel, if_neg]
    rintro ⟨⟨-, h⟩, -⟩
    simpa [chainOf] using h.1
  finite_faces := by
    refine (((Finset.univ : Finset (Finset (Fin N))).image
      barycentreNumber).powerset.finite_toSet).subset fun u hu => ?_
    simp only [Set.mem_ofPred_eq, dualLabel] at hu
    split_ifs at hu with h
    · exact Finset.mem_powerset.2 fun m hm =>
        Finset.mem_image.2 ⟨vertexSetOf N m, Finset.mem_univ _, h.1.1 m hm⟩
    · simp at hu
  isSome_of_subset u t hu htu ht := by
    simp only [dualLabel] at hu ⊢
    split_ifs at hu with h
    · rw [if_pos ⟨h.1.mono htu ht, fun s hs => h.2 s (Finset.image_subset_image htu hs)⟩]
      simp
    · simp at hu
  card_le u x hx := by
    simp only [dualLabel] at hx
    split_ifs at hx with h
    obtain rfl := Option.some.inj hx
    have hne : (chainOf N u).Nonempty := h.1.2.1
    have hmem := dualCell_mem h.1.2.2.2 hne
    have hp := h.2 _ hmem
    have hp0 := Finset.card_pos.2 (K.isRelLowerSet_faces (h.1.2.2.1 _ hmem)).1
    have key := card_add_card_dualCell_le h.1.2.2.2 hne (b := n + 1 - c)
      fun s hs => by have := h.2 s hs; omega
    rw [h.1.card_eq] at key
    unfold stratum
    split_ifs with h₁ h₂
    · simp only [Fin.val_succ]
      omega
    all_goals
      simp only [Fin.val_zero]
      omega
  orient := StratifiedComplex.topOrient (A.dualLabel c K sign) c fun u =>
    endFactor n c (dualCell (chainOf N u)).card *
      dualOrientation sign ((u.sort (· ≤ ·)).map (vertexSetOf N))
  orient_eq_one := StratifiedComplex.topOrient_eq_one _ _ _

end OrbifoldLabels

/-- The signs on the simplices of dimension `d` of a triangulation, as a function on all sets of
vertices. -/
def extendSign {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}
    (ε : T.Simplex d → ℤˣ) (s : Finset (Fin T.numVertices)) : ℤˣ :=
  open Classical in
  if h : s ∈ T.complex.faces ∧ s.card = d + 1 then ε ⟨s, h⟩ else 1

namespace OrbifoldLabels

variable {m : ℕ} {D : DefectData.{u} (m + 1)} (A : OrbifoldLabels D)

/-- The decorated dual `Σ^{τ,A}` of an ordered triangulation of a closed manifold of dimension
one below the defect data: the dual of a simplex with `j + 1` vertices lies in a stratum of index
`m + 1 - j`, with the orientation that such strata of a triangulated bordism induce on the
boundary. -/
def dualObjectComplex {X : BordismB.ClosedOrientedManifold m} (τ : OrderedTriangulation X) :
    StratifiedComplex D.Label 1 :=
  A.dualComplex 1 τ.toTriangulation.complex.toPreAbstractSimplicialComplex
    (extendSign τ.sign)

/-- The decorated dual `M^{t,A}` of an ordered triangulation of a bordism. -/
def dualBordismComplex {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂) : StratifiedComplex D.Label 0 :=
  A.dualComplex 0 t.toTriangulation.complex.toPreAbstractSimplicialComplex
    (extendSign t.sign)

/-- The number in a triangulated bordism of the barycentre with a given number in an end. -/
def endBarycentre {X : BordismB.ClosedOrientedManifold m} {τ : OrderedTriangulation X} {M : ℕ}
    (f : Fin τ.toTriangulation.numVertices → Fin M) (v : ℕ) : ℕ :=
  barycentreNumber ((vertexSetOf τ.toTriangulation.numVertices v).image f)

end OrbifoldLabels

end DefectTQFT

end
