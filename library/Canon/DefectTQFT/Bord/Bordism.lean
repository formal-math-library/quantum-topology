/-
Decorated defect bordisms.
-/
import Canon.DefectTQFT.Bord.DefectData

/-!
# Decorated defect surfaces and bordisms

For defect data of dimension `n`, an object is a closed decorated complex of dimension `n - 1`
and a bordism is a decorated complex of dimension `n` with simplicial maps of the two objects to
its ends.

## Main definitions

* `DefectTQFT.DefectObj D`: the objects.
* `DefectTQFT.DefectBordism M N`: the bordisms; `DefectTQFT.Prebordism M N` is their data.
* `Prebordism.cylinder`, `Prebordism.comp`: prism cylinders and gluing along them.
* `DefectBordism.Equivalent`: the equivalence of bordisms.
-/

noncomputable section

open Finset

namespace DefectTQFT

universe u

open StratifiedComplex

variable {n : ℕ}

/-- A decorated closed stratified manifold of dimension `n - 1`: a finite complex, each stratum
of which has the index one above its dimension, modelled on the defect data at every vertex. In
dimensions up to three the bordisms of these complexes are those of decorated manifolds with smooth
strata (`DefectTQFT.DefectObj.exists_equivalence`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.14
Convention: strata are piecewise linear; a stratum is oriented as the boundary of its product with an interval, the direction of the interval last. -/
structure DefectObj (D : DefectData.{u} n) where
  /-- The decorated complex. -/
  complex : StratifiedComplex D.Label 1
  isModelled : ∀ v ∈ complex.vertices, IsModelledAt D.adjacency complex v

variable {D : DefectData.{u} n}

/-- The data of a bordism: a complex and the maps of the vertices of the two ends into it, only
the values of which on the vertices of the ends are used. -/
def Prebordism (_M _N : DefectObj D) : Type u :=
  StratifiedComplex D.Label 0 × (ℕ → ℕ) × (ℕ → ℕ)

/-- A complex and the maps of the two ends as a prebordism. -/
abbrev Prebordism.mk {M N : DefectObj D} (complex : StratifiedComplex D.Label 0)
    (inMap outMap : ℕ → ℕ) : Prebordism M N :=
  (complex, inMap, outMap)

/-- The decorated complex. -/
abbrev Prebordism.complex {M N : DefectObj D} (W : Prebordism M N) :
    StratifiedComplex D.Label 0 :=
  W.1

/-- The incoming end. -/
abbrev Prebordism.inMap {M N : DefectObj D} (W : Prebordism M N) : ℕ → ℕ := W.2.1

/-- The outgoing end. -/
abbrev Prebordism.outMap {M N : DefectObj D} (W : Prebordism M N) : ℕ → ℕ := W.2.2

@[ext]
theorem Prebordism.ext {M N : DefectObj D} {W W' : Prebordism M N} (hc : W.complex = W'.complex)
    (hi : W.inMap = W'.inMap) (ho : W.outMap = W'.outMap) : W = W' :=
  Prod.ext hc (Prod.ext hi ho)

namespace Prebordism

variable {M N P : DefectObj D}

@[simp]
theorem complex_mk (K : StratifiedComplex D.Label 0) (i o : ℕ → ℕ) :
    (mk K i o : Prebordism M N).complex = K :=
  rfl

@[simp]
theorem inMap_mk (K : StratifiedComplex D.Label 0) (i o : ℕ → ℕ) :
    (mk K i o : Prebordism M N).inMap = i :=
  rfl

@[simp]
theorem outMap_mk (K : StratifiedComplex D.Label 0) (i o : ℕ → ℕ) :
    (mk K i o : Prebordism M N).outMap = o :=
  rfl

/-- An isomorphism between the complexes of two bordisms with the same ends that is the identity
on both ends. -/
def IsoRelEnds (W W' : Prebordism M N) : Prop :=
  ∃ e : StratifiedComplex.Iso W.complex W'.complex,
    e.Fixes M.complex.faces W.inMap W'.inMap ∧ e.Fixes N.complex.faces W.outMap W'.outMap

/-- The label in the cylinder on `M` of a simplex with vertices `3 * v + t`, `t ≤ 2` the level:
the simplices are the monotone staircases within two neighbouring levels over simplices of `M`,
lying in the products of the strata of `M` with the interval. -/
def prismLabel (M : StratifiedComplex D.Label 1) (s : Finset ℕ) : Option (Σ i, D.Label i) :=
  if (∀ p ∈ s, ∀ q ∈ s, p % 3 ≤ q % 3 + 1) ∧ (∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3)
    then M.label (s.image (· / 3)) else none

/-- A monotone staircase has at most one vertex more than its projection. -/
theorem card_le_card_image_div_add_one (s : Finset ℕ) (h : ∀ p ∈ s, ∀ q ∈ s, p % 3 ≤ q % 3 + 1)
    (h' : ∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3) :
    s.card ≤ (s.image (· / 3)).card + 1 := by
  classical
  set A := s.filter fun p => ∃ q ∈ s, p % 3 < q % 3
  set B := s.filter fun p => ¬ ∃ q ∈ s, p % 3 < q % 3
  have hA : Set.InjOn (· / 3) (A : Set ℕ) := fun a ha b hb hab => by
    obtain ⟨haS, q, hq, hlt⟩ := mem_filter.1 (mem_coe.1 ha)
    obtain ⟨hbS, r, hr, hlt'⟩ := mem_filter.1 (mem_coe.1 hb)
    have := h q hq a haS
    have := h q hq b hbS
    have := h r hr a haS
    have := h r hr b hbS
    simp only at hab
    omega
  have hB : Set.InjOn (· / 3) (B : Set ℕ) := fun a ha b hb hab => by
    obtain ⟨haS, ha'⟩ := mem_filter.1 (mem_coe.1 ha)
    obtain ⟨hbS, hb'⟩ := mem_filter.1 (mem_coe.1 hb)
    have := not_lt.1 fun hlt => ha' ⟨b, hbS, hlt⟩
    have := not_lt.1 fun hlt => hb' ⟨a, haS, hlt⟩
    simp only at hab
    omega
  have hle : ∀ a ∈ A, ∀ b ∈ B, a / 3 ≤ b / 3 := fun a ha b hb => by
    obtain ⟨haS, q, hq, hlt⟩ := mem_filter.1 ha
    obtain ⟨hbS, hb'⟩ := mem_filter.1 hb
    have := not_lt.1 fun hlt' => hb' ⟨q, hq, hlt'⟩
    exact h' a haS b hbS (by omega)
  have hI : (A.image (· / 3) ∩ B.image (· / 3)).card ≤ 1 := card_le_one.2 fun x hx y hy => by
    obtain ⟨hxA, hxB⟩ := mem_inter.1 hx
    obtain ⟨hyA, hyB⟩ := mem_inter.1 hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hxA
    obtain ⟨a', ha', rfl⟩ := mem_image.1 hyA
    obtain ⟨b, hb, hab⟩ := mem_image.1 hxB
    obtain ⟨b', hb', hab'⟩ := mem_image.1 hyB
    have := hle a ha b' hb'
    have := hle a' ha' b hb
    omega
  have hu : A.image (· / 3) ∪ B.image (· / 3) = s.image (· / 3) := by
    rw [← image_union, filter_union_filter_not_eq]
  have hc : A.card + B.card = s.card := card_filter_add_card_filter_not _
  have := card_union_add_card_inter (A.image (· / 3)) (B.image (· / 3))
  rw [hu, card_image_of_injOn hA, card_image_of_injOn hB] at this
  omega

/-- The cylinder of two layers of prisms on `M`.  A listing `v₀, …, v_l` at the lower and
`v_l, …` at the upper level has the sign of its projection times `(-1)` to one less than the
number of upper vertices, so the interval comes last. -/
def prism (M : StratifiedComplex D.Label 1) : StratifiedComplex D.Label 0 where
  label := prismLabel M
  label_empty := by simp [prismLabel, M.label_empty]
  finite_faces := by
    refine ((M.vertexFinset.biUnion fun v =>
      {3 * v, 3 * v + 1, 3 * v + 2}).powerset.finite_toSet).subset fun s hs => ?_
    simp only [Set.mem_ofPred_eq, prismLabel] at hs
    split_ifs at hs
    · refine mem_powerset.2 fun p hp => mem_biUnion.2
        ⟨p / 3, subset_vertexFinset hs (mem_image_of_mem _ hp), ?_⟩
      simp only [mem_insert, mem_singleton]
      omega
    · simp at hs
  isSome_of_subset s t hs hts ht := by
    simp only [prismLabel] at hs ⊢
    split_ifs at hs with h
    · rw [if_pos ⟨fun p hp q hq => h.1 p (hts hp) q (hts hq),
        fun p hp q hq => h.2 p (hts hp) q (hts hq)⟩]
      exact M.isSome_of_subset hs (image_subset_image hts) (ht.image _)
    · simp at hs
  card_le s x hx := by
    simp only [prismLabel] at hx
    split_ifs at hx with h
    have := M.card_le hx
    have := card_le_card_image_div_add_one s h.1 h.2
    omega
  orient := topOrient (prismLabel M) 0 fun s =>
    M.orient (s.image (· / 3)) * (-1) ^ ((s.filter fun p => ∃ q ∈ s, q % 3 < p % 3).card + 1)
  orient_eq_one := topOrient_eq_one _ _ _

/-- The cylinder `M × [0, 1]` as the data of a bordism from `M` to itself, one end included at
each side; it represents the identity. It triangulates the cylinder on every manifold with smooth
strata that `M` triangulates (`DefectTQFT.Prebordism.exists_isTriangulation_cylinder`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
Convention: the cylinder is triangulated by two layers of prisms with the levels 0, 1, 2 of a vertex v at 3v, 3v+1, 3v+2; a stratum is oriented as the product with the interval, the interval last. -/
def cylinder (M : DefectObj D) : Prebordism M M :=
  .mk (prism M.complex) (fun v => 3 * v) fun v => 3 * v + 2

/-- Where the vertices of the middle cylinder go in a composite. -/
def collarMap (W : Prebordism M N) (V : Prebordism N P) (p : ℕ) : ℕ :=
  if p % 3 = 0 then 3 * W.outMap (p / 3)
  else if p % 3 = 2 then 3 * V.inMap (p / 3) + 2 else p

/-- Gluing of representatives along the common end, read through the parametrisations of that end by
`W.outMap` and `V.inMap`: the two bordisms with a cylinder on that end glued between them, with the
outer parametrisations.  Of two bordisms it is again a bordism, `DefectBordism.comp`, and the
composite of two morphisms of `DefectObj.category` is the class of this gluing.  A union of the two
bordisms along the common end is isomorphic to it when a cylinder at that end is absorbed
(`DefectTQFT.Prebordism.isoRelEnds_union`), which is so for decorated bordisms whenever the two
complexes can be glued there (`DefectTQFT.DefectBordism.isoRelEnds_comp_of_union`).  If the two
bordisms triangulate bordisms with smooth strata, it triangulates their gluing, with a cylinder
between them (`DefectTQFT.Prebordism.IsTriangulation.comp`).  In dimensions up to three every
decorated bordism with smooth strata has such a triangulation (`DefectTQFT.exists_defectBordism`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
Convention: the step on representatives; classes are taken in DefectObj.category. Gluing is on the data alone, meant for parametrisations injective on the ends; the cylinder in between keeps it simplicial, identifying only simplices of the common end, and is absorbed up to equivalence. -/
def comp (W : Prebordism M N) (V : Prebordism N P) : Prebordism M P :=
  .mk (((W.complex.map (3 * ·)).union ((prism N.complex).map (collarMap W V))).union
    (V.complex.map (3 * · + 2))) (fun v => 3 * W.inMap v) fun v => 3 * V.outMap v + 2

/-- The bordism with a cylinder attached at each end. -/
def collared (W : Prebordism M N) : Prebordism M N :=
  ((cylinder M).comp W).comp (cylinder N)

end Prebordism

/-- A decorated bordism from `M` to `N`: a complex of dimension `n` with disjoint simplicial
embeddings of the two ends that keep the labels, modelled on the defect data at the other
vertices, and such that at an end vertex the link is a cone on the link in the end, relative to
that link, with the strata of the product of the end with an interval. Two of them are equivalent
exactly when they are isomorphic relative to their ends
(`DefectTQFT.DefectBordism.equivalent_iff_isoRelEnds`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.14
Convention: bordisms are piecewise linear and triangulated; the collars are local, at each end vertex, the direction of the bordism pointing inwards at the incoming and outwards at the outgoing end. -/
structure DefectBordism (M N : DefectObj D) where
  /-- The decorated complex. -/
  complex : StratifiedComplex D.Label 0
  /-- The incoming end; only its values on the vertices of `M` are used. -/
  inMap : ℕ → ℕ
  /-- The outgoing end; only its values on the vertices of `N` are used. -/
  outMap : ℕ → ℕ
  injOn_in : Set.InjOn inMap M.complex.vertices
  injOn_out : Set.InjOn outMap N.complex.vertices
  label_in : ∀ s ∈ M.complex.faces, complex.label (s.image inMap) = M.complex.label s
  label_out : ∀ s ∈ N.complex.faces, complex.label (s.image outMap) = N.complex.label s
  disjoint_ends : Disjoint (inMap '' M.complex.vertices) (outMap '' N.complex.vertices)
  isModelled : ∀ v ∈ complex.vertices, v ∉ inMap '' M.complex.vertices →
    v ∉ outMap '' N.complex.vertices → IsModelledAt D.adjacency complex v
  cone_in : ∀ v ∈ M.complex.vertices, EquivalentRel (M.complex.link v).faces
    (complex.link (inMap v), inMap) (M.complex.endCone v (-1), (· + 1))
  cone_out : ∀ v ∈ N.complex.vertices, EquivalentRel (N.complex.link v).faces
    (complex.link (outMap v), outMap) (N.complex.endCone v 1, (· + 1))

namespace DefectBordism

variable {M N : DefectObj D}

/-- The data of a bordism, forgetting its properties. -/
def toPrebordism (W : DefectBordism M N) : Prebordism M N :=
  .mk W.complex W.inMap W.outMap

/-- Equivalence of bordisms: with a collar attached at each end, a piecewise linear homeomorphism
relative to the ends that keeps strata, labels and orientations.  In dimension at most three two
bordisms are equivalent exactly when there is a homeomorphism of their realisations, manifolds with
smooth strata, that is an orientation-preserving diffeomorphism on every stratum, keeps the labels
and commutes with the parametrisations of the ends on germs of collars
(`DefectTQFT.DefectBordism.exists_realisation`, `DefectTQFT.DefectBordism.equivalent_iff_equiv`).

For piecewise linear bordisms this is the relation of the source in dimension at most three. From
dimension five on this relation can be strictly finer than the source's: a homeomorphism that is a
diffeomorphism on each stratum, such as one identifying `T^5` with a fake torus away from a stratum
of codimension three, need not be realised by any piecewise linear isomorphism. The ends of every
bordism have collars `M × [0, 1)` and `N × (-1, 0]` (`DefectTQFT.DefectBordism.nonempty_collars`),
and for any choice `ι` and `ι'` of such collars two bordisms are equivalent if and only if there is
an isomorphism `f` of the one with the other with `f ∘ ι = ι'` near the ends
(`DefectTQFT.DefectBordism.equivalent_iff_exists_collars`). The relation is isomorphism relative to
the ends (`DefectTQFT.DefectBordism.equivalent_iff_isoRelEnds`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
Convention: the homeomorphism is piecewise linear and compares the bordisms with a cylinder attached at each end, as parametrised by collars; by the collar theorem this is the same as comparing the bordisms. -/
def Equivalent (W W' : DefectBordism M N) : Prop :=
  W.toPrebordism.collared.IsoRelEnds W'.toPrebordism.collared

end DefectBordism

end DefectTQFT

end
