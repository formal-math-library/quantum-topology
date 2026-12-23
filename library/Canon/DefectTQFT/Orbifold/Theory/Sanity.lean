import Canon.DefectTQFT.Orbifold.Theory
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.DefectTQFT.Examples.Plane.Sphere
import Canon.Lemmas.DefectTQFT.Examples.PointDecoration
import Canon.Lemmas.DefectTQFT.Examples.PointDual
import Canon.Lemmas.DefectTQFT.Examples.PointOrbifold
import Canon.Lemmas.DefectTQFT.Examples.PointNoColour
import Canon.Lemmas.DefectTQFT.Orbifold.DecorationUnique
import Canon.Lemmas.DefectTQFT.Orbifold.IntervalTriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.SumTriangulation
import Canon.Lemmas.FurtherTheory.DualStrata.IntervalSigns
import Canon.Lemmas.FurtherTheory.SurfaceDual.Circle
import Canon.Lemmas.FurtherTheory.SurfaceDual.Datum
import Canon.Lemmas.FurtherTheory.SurfaceDual.Duals
import Canon.Lemmas.FurtherTheory.SurfaceDual.Sphere

/-!
# Tests of decorations and orbifold theories

A decoration is determined by the labels, so an orbifold theory has its maps for every one.  In
every dimension it gives the middle of a simplex the label for the dimension of the dual stratum,
and the middle of a top simplex that for its sign.  It orients the pieces of the strata so that a
piece, followed by the simplex, is oriented as the bordism; at the ends a sign comes in addition.

In dimension two every orbifold datum decorates the triangulations of all closed curves and of the
surfaces between them.  The dual of the circle, as an end, runs against it, and that of the boundary
of the tetrahedron has points of two kinds, by the signs of the triangles.

The first label on lines decorates every triangulated bordism of points, while the second label on
lines decorates nothing, since on the interval the middle point separates lines that the data do
not allow.  The middle of an edge of the interval gets the label of positive or negative points as
the order of its ends agrees with the orientation or not, and the halves of the interval run from
the first end to the second or back.  Along a disjoint union the barycentres of the two parts go
by even and odd numbers.

In an orbifold theory a state space is the limit of the values on the decorated triangulations, as
large as the image of a decorated cylinder, so any two orbifold theories of one datum agree on
state spaces and on bordisms, and a cylinder of value zero leaves no state.  The theory with weight
zero at every point has for orbifold a theory without a state on the point, though its own value on
each decorated point is a line; it gives the circle the value zero.  In dimension two the datum of
the separable algebra of functions on two colours gives every orbifold the value two on the
sphere.
-/

noncomputable section

namespace DefectTQFT.OrbifoldTheorySanity

open CategoryTheory MonoidalCategory PointModel FurtherTheory

/-- There is at most one decoration by given labels. -/
theorem subsingleton_decoration {m : ℕ} {D : DefectData.{0} (m + 1)} (A : OrbifoldLabels D) :
    Subsingleton A.Decoration :=
  inferInstance

/-- The objects and bordisms of a decoration are the decorated duals, with the ends at the
barycentres. -/
theorem decoration_values {m : ℕ} {D : DefectData.{0} (m + 1)} {A : OrbifoldLabels D}
    (Δ : A.Decoration) {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂) :
    (Δ.obj τ₁).complex = A.dualObjectComplex τ₁ ∧
      (Δ.bordism t).complex = A.dualBordismComplex t ∧
        (Δ.bordism t).inMap = OrbifoldLabels.endBarycentre t.inVertex :=
  ⟨Δ.obj_complex τ₁, Δ.bordism_complex t, Δ.bordism_inMap t⟩

section Strata

variable {m : ℕ} {D : DefectData.{0} (m + 1)} {A : OrbifoldLabels D} (Δ : A.Decoration)
  {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)

/-- In every dimension, in every decoration, the middle of a simplex of dimension `j ≤ m`, of a
bordism as of an end, lies in a stratum with the label for the dimension `m + 1 - j`. -/
theorem decoration_label {j k : ℕ} (h : j + k = m) (s : t.toTriangulation.Simplex j)
    (r : τ₁.toTriangulation.Simplex j) :
    (Δ.bordism t).complex.label {barycentreNumber s.1} =
        some ⟨Fin.succ ⟨k, by omega⟩, A.label ⟨k, by omega⟩⟩ ∧
      (Δ.obj τ₁).complex.label {barycentreNumber r.1} =
        some ⟨Fin.succ ⟨k, by omega⟩, A.label ⟨k, by omega⟩⟩ := by
  have hst : ∀ ε, A.stratum (j + 1) ε = ⟨Fin.succ ⟨k, by omega⟩, A.label ⟨k, by omega⟩⟩ :=
    fun ε => by
      simp only [OrbifoldLabels.stratum, dif_pos (show j + 1 ≤ m + 1 by omega),
        dif_pos (Nat.succ_pos j)]
      exact congrArg (fun i : Fin (m + 1) => (⟨i.succ, A.label i⟩ : Σ i, D.Label i))
        (Fin.ext (show m + 1 - (j + 1) = k by omega))
  constructor
  · rw [Δ.bordism_complex]
    refine (FurtherTheory.DualStrata.label_singleton A s.2.1 (by rw [s.2.2]; omega)).trans ?_
    rw [s.2.2, hst]
  · rw [Δ.obj_complex]
    refine (FurtherTheory.DualStrata.label_singleton A r.2.1 (by rw [r.2.2]; omega)).trans ?_
    rw [r.2.2, hst]

/-- In every decoration the middle of a top simplex of a bordism is a point with the sign of the
simplex and the label for this sign. -/
theorem decoration_top (s : t.toTriangulation.Simplex (m + 1)) :
    (Δ.bordism t).complex.label {barycentreNumber s.1} =
        some ⟨0, if t.sign s = 1 then A.pos else A.neg⟩ ∧
      (Δ.bordism t).complex.orient {barycentreNumber s.1} = t.sign s := by
  rw [Δ.bordism_complex]
  constructor
  · refine (FurtherTheory.DualStrata.label_singleton A s.2.1 (by rw [s.2.2])).trans ?_
    rw [s.2.2, OrbifoldLabels.stratum, dif_neg (by omega), extendSign, dif_pos s.2]
  · refine (FurtherTheory.DualStrata.orient_singleton A s.2.1 (by rw [s.2.2])).trans ?_
    rw [extendSign, dif_pos s.2]

/-- **The strata are oriented in every dimension.**  List the vertices of a top simplex by a
permutation `π` that increases up to the place `j`.  The middles of the simplices on the vertices
up to the places `j`, `j + 1`, … span a piece of the stratum dual to the simplex up to `j`.  This
piece, followed by that simplex, has the orientation of the bordism. -/
theorem decoration_orient (s : t.toTriangulation.Simplex (m + 1)) (π : Equiv.Perm (Fin (m + 2)))
    (j : Fin (m + 2)) (hj : StrictMonoOn π (Set.Iic j)) :
    (Δ.bordism t).complex.orient ((Finset.Ici j).image fun i =>
        barycentreNumber ((Finset.Iic i).image (s.vertex ∘ π))) =
      (-1) ^ ((j : ℕ) * (m + 1 - j)) * Equiv.Perm.sign π * t.sign s := by
  rw [Δ.bordism_complex]
  refine (FurtherTheory.DualStrata.orient_simplex (c := 0) A rfl t.sign s π j hj).trans ?_
  rw [zero_mul, pow_zero, one_mul]

/-- At an end a piece of dimension `i` has `(-1) ^ i` times the orientation that, followed by the
simplex, gives that of the end: the strata of a bordism end with the outward direction last. -/
theorem decoration_orient_end (s : τ₁.toTriangulation.Simplex m) (π : Equiv.Perm (Fin (m + 1)))
    (j : Fin (m + 1)) (hj : StrictMonoOn π (Set.Iic j)) :
    (Δ.obj τ₁).complex.orient ((Finset.Ici j).image fun i =>
        barycentreNumber ((Finset.Iic i).image (s.vertex ∘ π))) =
      (-1) ^ (m - j : ℕ) * ((-1) ^ ((j : ℕ) * (m - j)) * Equiv.Perm.sign π * τ₁.sign s) := by
  rw [Δ.obj_complex]
  refine (FurtherTheory.DualStrata.orient_simplex (c := 1) A rfl τ₁.sign s π j hj).trans ?_
  rw [one_mul, show m + 1 + 1 - (j : ℕ) = m - j + 2 by omega, pow_add,
    show (-1 : ℤˣ) ^ 2 = 1 from rfl, mul_one, mul_assoc, mul_assoc, mul_assoc]

end Strata

/-- With the first label on lines the decorated dual of the point is an object: one point of a
stratum of lines with that label. -/
theorem exists_obj_point : ∃ M : DefectObj pointData,
    M.complex = (lineTuple true).dualObjectComplex point ∧
      M.complex.label {1} = some (⟨1, true⟩ : Σ i, pointLabels i) := by
  have hl : ((lineTuple true).dualObjectComplex point).label {1} =
      some ((lineTuple true).stratum (dualCell (chainOf 1 {1})).card
        (extendSign point.sign (dualCell (chainOf 1 {1})))) := by
    refine if_pos ⟨⟨by decide, (show (chainOf 1 {1}).Nonempty by decide), fun s hs => ?_,
      fun a ha b hb hne => ?_⟩, by decide⟩
    · exact (show ∀ s ∈ chainOf 1 {1}, s.Nonempty by decide) s hs
    · exact absurd ((show ∀ s ∈ chainOf 1 {1}, s = ({0} : Finset (Fin 1)) by decide) a ha)
        fun e => hne (e.trans ((show ∀ s ∈ chainOf 1 {1}, s = ({0} : Finset (Fin 1)) by decide)
          b hb).symm)
  refine ⟨objOf ((lineTuple true).dualObjectComplex point), rfl, hl.trans ?_⟩
  rw [show (dualCell (chainOf 1 {1})).card = 1 by decide]
  rfl

/-- In every decoration by the first label on lines the middle of an edge from the positive point
is marked by the label of positive points when the edge leaves the point at its first vertex,
where the order agrees with the orientation, and by that of negative points otherwise. -/
theorem decoration_middle (Δ : (lineTuple true).Decoration) {Y : BordismB.ClosedOrientedManifold 0}
    {W : BordismB BordismB.point Y} {τ : OrderedTriangulation Y}
    (t : BordismTriangulation W point τ) (i : Fin point.toTriangulation.numVertices)
    (e : t.toTriangulation.Simplex 1) (he : t.inVertex i ∈ e.1) :
    (Δ.bordism t).complex.label {barycentreNumber e.1} =
      some (⟨0, if e.vertex 0 = t.inVertex i then true else false⟩ : Σ i, pointLabels i) := by
  obtain ⟨e', hset, hsign⟩ := t.exists_one_edge.1 i
  have hmem : e ∈ t.edgesAt (t.inVertex i) := Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
  rw [hset, Finset.mem_singleton] at hmem
  subst hmem
  have hc : e.1.card = 2 := e.2.2
  have hlabel : (Δ.bordism t).complex.label {barycentreNumber e.1} =
      some ((lineTuple true).stratum e.1.card (extendSign t.sign e.1)) := by
    rw [Δ.bordism_complex t]
    exact label_barycentre e.2.1 (le_of_eq hc)
  rw [hlabel, extendSign, dif_pos ⟨e.2.1, hc⟩, Subtype.coe_eta, hc]
  have hp : point.sign (vertexFace point.toTriangulation i) = 1 := rfl
  rw [hp, BordismTriangulation.edgeSign] at hsign
  by_cases h0 : e.vertex 0 = t.inVertex i
  · rw [if_pos h0] at hsign
    rw [if_pos h0, Units.val_inj.1 hsign]
    rfl
  · rw [if_neg h0] at hsign
    have hs : t.sign e = -1 := by
      rcases Int.units_eq_one_or (t.sign e) with h | h
      · rw [h] at hsign
        split_ifs at hsign <;> simp at hsign
      · exact h
    rw [if_neg h0, hs]
    rfl

/-- The middle of the interval is marked by the label of positive points if its first vertex is
on the incoming end, and by that of negative points if it is on the outgoing one. -/
theorem decoration_interval_middle (Δ : (lineTuple true).Decoration) :
    (Δ.bordism IntervalModel.interval).complex.label {3} =
        some (⟨0, true⟩ : Σ i, pointLabels i) ∧
      (Δ.bordism IntervalModel.flippedInterval).complex.label {3} =
        some (⟨0, false⟩ : Σ i, pointLabels i) := by
  let t := IntervalModel.interval
  let t' := IntervalModel.flippedInterval
  have hfirst : ∀ f : Fin 2 → Fin 2, StrictMono f → f 0 = 0 := fun f hf => by
    have h : f 0 < f 1 := hf Fin.zero_lt_one
    omega
  let e : t.toTriangulation.Simplex 1 :=
    ⟨Finset.univ, (Finset.univ_nonempty (α := Fin 2)), Finset.card_fin 2⟩
  let e' : t'.toTriangulation.Simplex 1 :=
    ⟨Finset.univ, (Finset.univ_nonempty (α := Fin 2)).map, Finset.card_fin 2⟩
  refine ⟨(decoration_middle Δ t ⟨0, Nat.one_pos⟩ e (Finset.mem_univ _)).trans ?_,
    (decoration_middle Δ t' ⟨0, Nat.one_pos⟩ e' (Finset.mem_univ _)).trans ?_⟩
  · rw [if_pos (show e.vertex 0 = t.inVertex ⟨0, Nat.one_pos⟩ from
      hfirst e.vertex e.vertex.strictMono)]
  · rw [if_neg (show e'.vertex 0 ≠ t'.inVertex ⟨0, Nat.one_pos⟩ from
      fun h => absurd ((hfirst e'.vertex e'.vertex.strictMono).symm.trans h)
        (show (0 : Fin 2) ≠ 1 by decide))]

/-- The first label on lines decorates all triangulations.  The dual of the positive point is a
positively oriented point of a line; that of the interval over it, from the first end to the
second, has in the middle a point that separates two lines, and its ends at the barycentres of
the vertices. -/
theorem exists_decoration_first_label : ∃ Δ : (lineTuple true).Decoration,
    (Δ.obj point).complex.label {1} = some (⟨1, true⟩ : Σ i, pointLabels i) ∧
      (Δ.obj point).complex.orient {1} = 1 ∧
      (Δ.bordism IntervalModel.interval).complex.label {3} =
        some (⟨0, true⟩ : Σ i, pointLabels i) ∧
      (Δ.bordism IntervalModel.interval).complex.label {3, 1} =
        some (⟨1, true⟩ : Σ i, pointLabels i) ∧
      (Δ.bordism IntervalModel.interval).inMap 1 = 1 ∧
        (Δ.bordism IntervalModel.interval).outMap 1 = 2 := by
  let Δ := firstDecoration
  let t := IntervalModel.interval
  have hp : (Δ.obj point).complex.label {1} = some (⟨1, true⟩ : Σ i, pointLabels i) := by
    obtain ⟨M, hM, hl⟩ := exists_obj_point
    rw [Δ.obj_complex, ← hM, hl]
  have hlab : ∀ u : Finset ℕ, (∀ m ∈ u, barycentreNumber (vertexSetOf 2 m) = m) →
      (chainOf 2 u).Nonempty → (∀ s ∈ chainOf 2 u, s.Nonempty ∧ s.card + 0 ≤ 2) →
      IsChain (· ⊆ ·) (chainOf 2 u : Set (Finset (Fin 2))) →
      (Δ.bordism t).complex.label u = some ((lineTuple true).stratum (dualCell (chainOf 2 u)).card
        (extendSign t.sign (dualCell (chainOf 2 u)))) := fun u h1 h2 h3 h4 => by
    rw [Δ.bordism_complex t]
    exact if_pos ⟨⟨h1, h2, fun s hs => (h3 s hs).1, h4⟩, fun s hs => (h3 s hs).2⟩
  refine ⟨Δ, hp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Δ.obj_complex] at hp ⊢
    refine (if_pos ⟨_, hp, rfl⟩).trans ?_
    have hs : ∀ s, extendSign point.sign s = 1 := fun s => by
      unfold extendSign; split_ifs <;> rfl
    simp only [funext hs]
    decide +kernel
  · exact (decoration_interval_middle Δ).1
  · rw [hlab {3, 1} (by decide) (by decide) (by decide) (by
      rw [show chainOf 2 {3, 1} = {{0, 1}, {0}} by decide]
      intro a ha b hb _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide)]
    rw [show (dualCell (chainOf 2 {3, 1})).card = 1 by decide]
    rfl
  · rw [Δ.bordism_inMap]
    decide +kernel
  · rw [Δ.bordism_outMap]
    decide +kernel

/-- The first label on lines decorates all triangulations.  The dual of the interval runs along
it, through a positive point when the order of its vertices does so too, and through a negative
one with the other order. -/
theorem exists_decoration_signs : ∃ Δ : (lineTuple true).Decoration,
    ((Δ.bordism IntervalModel.interval).complex.orient {3} = 1 ∧
      (Δ.bordism IntervalModel.interval).complex.orient {1, 3} = 1 ∧
      (Δ.bordism IntervalModel.interval).complex.orient {2, 3} = -1) ∧
    (Δ.bordism IntervalModel.flippedInterval).complex.label {3} =
        some (⟨0, false⟩ : Σ i, pointLabels i) ∧
      (Δ.bordism IntervalModel.flippedInterval).complex.orient {3} = -1 ∧
      (Δ.bordism IntervalModel.flippedInterval).complex.orient {1, 3} = -1 ∧
      (Δ.bordism IntervalModel.flippedInterval).complex.orient {2, 3} = 1 := by
  let Δ := firstDecoration
  let e : IntervalModel.interval.toTriangulation.Simplex 1 :=
    ⟨Finset.univ, (Finset.univ_nonempty (α := Fin 2)), Finset.card_fin 2⟩
  let e' : IntervalModel.flippedInterval.toTriangulation.Simplex 1 :=
    ⟨Finset.univ, (Finset.univ_nonempty (α := Fin 2)).map, Finset.card_fin 2⟩
  refine ⟨Δ, ?_, (decoration_interval_middle Δ).2, ?_⟩
  all_goals
    rw [Δ.bordism_complex]
  · exact FurtherTheory.DualStrata.orient_edge (lineTuple true) e.2.1
      ((dif_pos e.2).trans (FurtherTheory.DualStrata.sign_interval e))
  · exact FurtherTheory.DualStrata.orient_edge (lineTuple true) e'.2.1
      ((dif_pos e'.2).trans (FurtherTheory.DualStrata.sign_flippedInterval e'))

/-- **In dimension two every orbifold datum decorates all triangulations**, of closed curves and of
the surfaces between them. -/
theorem nonempty_decoration_surface {D : DefectData.{0} 2} {k : Type} [Field k]
    {Z : DefectObj D ⥤ ModuleCat.{0} k} [Z.Braided] (A : OrbifoldDatum Z) :
    Nonempty A.toOrbifoldLabels.Decoration := by
  choose obj hobj using fun (X : BordismB.ClosedOrientedManifold 1) (τ : OrderedTriangulation X) =>
    SurfaceDual.exists_defectObj A τ
  choose bordism hbordism using fun (X Y : BordismB.ClosedOrientedManifold 1) (W : BordismB X Y)
    (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y)
    (t : BordismTriangulation W τ₁ τ₂) =>
      SurfaceDual.exists_defectBordism A t (hobj X τ₁) (hobj Y τ₂)
  exact ⟨{
    obj := fun {X} τ => obj X τ
    obj_complex := fun {X} τ => hobj X τ
    bordism := fun {X Y W τ₁ τ₂} t => bordism X Y W τ₁ τ₂ t
    bordism_complex := fun {X Y W τ₁ τ₂} t => (hbordism X Y W τ₁ τ₂ t).1
    bordism_inMap := fun {X Y W τ₁ τ₂} t => (hbordism X Y W τ₁ τ₂ t).2.1
    bordism_outMap := fun {X Y W τ₁ τ₂} t => (hbordism X Y W τ₁ τ₂ t).2.2 }⟩

/-- There are labels that decorate all triangulations of curves and surfaces, and on the circle, the
boundary of a triangle, the middle of a positive edge is then a positive point, and the dual runs
against the circle on both sides of it. -/
theorem exists_decoration_circle :
    ∃ (D : DefectData.{0} 2) (A : OrbifoldLabels D) (Δ : A.Decoration),
      (Δ.obj SurfaceDual.circle).complex.orient {3} = 1 ∧
        (Δ.obj SurfaceDual.circle).complex.orient {1, 3} = -1 ∧
        (Δ.obj SurfaceDual.circle).complex.orient {2, 3} = 1 := by
  obtain ⟨Δ⟩ := nonempty_decoration_surface (SurfaceDual.constantDatum ℚ
    (PlaneModel.planeTuple_hasLowerSpheres false))
  refine ⟨_, _, Δ, ?_⟩
  rw [Δ.obj_complex]
  exact SurfaceDual.orient_triangle _ (TriangulationB.simplexBoundaryB.facet (n := 1) 2).2.1
    (SurfaceDual.extendSign_circle 2)

/-- Trivalent points in the plane, of one kind for positive and of another for negative ones,
decorate all triangulations of curves and surfaces.  On the sphere the middle of a triangle is a
point of the kind for its sign, and the line through the first edge of a positive triangle runs away
from this point. -/
theorem exists_decoration_plane : ∃ Δ : (PlaneModel.planeTuple false).Decoration,
    ((Δ.bordism PlaneModel.sphereBordism).complex.label {14} =
        some (⟨0, true⟩ : Σ i, PlaneModel.planeLabels i) ∧
      (Δ.bordism PlaneModel.sphereBordism).complex.label {7} =
        some (⟨0, false⟩ : Σ i, PlaneModel.planeLabels i)) ∧
      (Δ.bordism PlaneModel.sphereBordism).complex.orient {14} = 1 ∧
      (Δ.bordism PlaneModel.sphereBordism).complex.orient {6, 14} = -1 ∧
      (Δ.bordism PlaneModel.sphereBordism).complex.orient {2, 6, 14} = 1 := by
  obtain ⟨Δ⟩ := nonempty_decoration_surface (SurfaceDual.constantDatum ℚ
    (PlaneModel.planeTuple_hasLowerSpheres false))
  have hface := fun a => (TriangulationB.simplexBoundaryB.facet (n := 2) a).2.1
  refine ⟨Δ, ?_⟩
  rw [Δ.bordism_complex]
  exact ⟨⟨SurfaceDual.label_tetrahedron _ (hface 0) (SurfaceDual.extendSign_sphere 0),
    SurfaceDual.label_tetrahedron _ (hface 3) (SurfaceDual.extendSign_sphere 3)⟩,
    SurfaceDual.orient_tetrahedron _ (hface 0) (SurfaceDual.extendSign_sphere 0)⟩

/-- Every decoration by the first label on lines puts a point of a line at the barycentre of the
point. -/
theorem decoration_point (Δ : (lineTuple true).Decoration) :
    (Δ.obj point).complex.label {1} = some (⟨1, true⟩ : Σ i, pointLabels i) := by
  obtain ⟨M, hM, hl⟩ := exists_obj_point
  rw [Δ.obj_complex, ← hM, hl]

/-- With the second label on lines the triangulated interval has no decoration. -/
theorem isEmpty_decoration_second_label : IsEmpty (lineTuple false).Decoration := by
  refine ⟨fun Δ => ?_⟩
  let t := IntervalModel.interval
  let B := Δ.bordism t
  have hB : ∀ u, B.complex.label u = ((lineTuple false).dualBordismComplex t).label u :=
    fun u => by rw [show B.complex = _ from Δ.bordism_complex t]
  have hend : ∀ (f : Fin point.toTriangulation.numVertices → Fin t.toTriangulation.numVertices)
      (w : ℕ), OrbifoldLabels.endBarycentre f w ≠ 3 := by
    intro f w h
    have h1 : ∀ (g : Fin 1 → Fin 2) (s : Finset (Fin 1)), barycentreNumber (s.image g) ≠ 3 := by
      decide +kernel
    exact h1 f _ h
  have hF : ∀ s : Finset (Fin 2),
      s ∈ t.toTriangulation.complex.toPreAbstractSimplicialComplex.faces ↔ s.Nonempty :=
    fun s => Iff.rfl
  have hlab : ∀ u : Finset ℕ, (∀ m ∈ u, barycentreNumber (vertexSetOf 2 m) = m) →
      (chainOf 2 u).Nonempty → (∀ s ∈ chainOf 2 u, s.Nonempty ∧ s.card + 0 ≤ 2) →
      IsChain (· ⊆ ·) (chainOf 2 u : Set (Finset (Fin 2))) →
      B.complex.label u = some ((lineTuple false).stratum (dualCell (chainOf 2 u)).card
        (extendSign t.sign (dualCell (chainOf 2 u)))) := fun u h1 h2 h3 h4 => by
    rw [hB]
    exact if_pos ⟨⟨h1, h2, fun s hs => (hF s).2 (h3 s hs).1, h4⟩, fun s hs => (h3 s hs).2⟩
  have h3 : ∃ b : Bool, B.complex.label {3} = some (⟨0, b⟩ : Σ i, pointLabels i) := by
    rw [hlab {3} (by decide) (by decide) (by decide) (by
      rw [show chainOf 2 {3} = {{0, 1}} by decide]
      simp [IsChain])]
    rw [show (dualCell (chainOf 2 {3})).card = 2 by decide]
    exact ⟨_, rfl⟩
  have h31 : B.complex.label {3, 1} = some (⟨1, false⟩ : Σ i, pointLabels i) := by
    rw [hlab {3, 1} (by decide) (by decide) (by decide) (by
      rw [show chainOf 2 {3, 1} = {{0, 1}, {0}} by decide]
      intro a ha b hb _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide)]
    rw [show (dualCell (chainOf 2 {3, 1})).card = 1 by decide]
    rfl
  refine not_isModelledAt_of_second_line B.complex h3 h31 (B.isModelled 3 ?_ ?_ ?_)
  · obtain ⟨b, hb⟩ := h3
    show (B.complex.label {3}).isSome = true
    rw [hb]
    rfl
  · rintro ⟨w, -, hw⟩
    rw [show B.inMap = _ from Δ.bordism_inMap t] at hw
    exact hend _ w hw
  · rintro ⟨w, -, hw⟩
    rw [show B.outMap = _ from Δ.bordism_outMap t] at hw
    exact hend _ w hw

/-- The single vertex of a point and the two of a pair of points, sent to the pair with the pair's
order turned round. -/
theorem sumBarycentre_values :
    let f₁ : Fin point.toTriangulation.numVertices →
        Fin SumModel.swappedPoints.toTriangulation.numVertices := fun _ => ⟨0, Nat.two_pos⟩
    let f₂ : Fin SumModel.swappedPoints.toTriangulation.numVertices →
        Fin SumModel.swappedPoints.toTriangulation.numVertices := Fin.rev
    sumBarycentre f₁ f₂ 2 = 1 ∧ sumBarycentre f₁ f₂ 3 = 2 ∧ sumBarycentre f₁ f₂ 5 = 1 := by
  decide +kernel

/-- The empty manifold has no vertices. -/
theorem vertices_unit : (𝟙_ (DefectObj pointData)).complex.vertices = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => Bool.false_ne_true h

/-- The trivial theory of points on lines has an orbifold by the first label: the theory with
every state space the field. -/
theorem exists_orbifold_trivial :
    ∃ (A : OrbifoldDatum (trivialTheory ℚ)) (T : BordismB.TQFT 0 (ModuleCat.{0} ℚ)),
      A.toOrbifoldLabels = lineTuple true ∧ IsOrbifoldTheory A T :=
  ⟨datum ℚ vertices_unit, constantClosed ℚ, rfl,
    isOrbifoldTheory_constant ℚ vertices_unit⟩

/-- **An orbifold smaller than the values on its triangulations.**  With weight zero at every point
the theory of one state has an orbifold by the first label on lines.  It has no state on the
point, whereas on the decorated point the theory itself has the line of its one state. -/
theorem exists_orbifold_vanishing :
    ∃ (A : OrbifoldDatum (vanishingTheory ℚ)) (T : BordismB.TQFT 0 (ModuleCat.{0} ℚ)),
      A.toOrbifoldLabels = lineTuple true ∧ IsOrbifoldTheory A T ∧
        Subsingleton (T.obj BordismB.point) ∧
        ∀ M : DefectObj pointData, ¬ Subsingleton ((vanishingTheory ℚ).obj M) := by
  refine ⟨vanishingDatum ℚ, _, rfl, isOrbifoldTheory_noColour, ?_, fun M h => ?_⟩
  · have : IsEmpty (LocallyConstant BordismB.point.carrier (Fin 0)) :=
      ⟨fun c => (c (uniquePointCarrier.default)).elim0⟩
    show Subsingleton (LocallyConstant BordismB.point.carrier (Fin 0) → ℚ)
    infer_instance
  · have h' : Subsingleton (ColourModel.State M Unit →₀ ℚ) := h
    exact one_ne_zero (Finsupp.single_eq_zero.1
      (Subsingleton.elim (stateVector ℚ M) 0))

/-- **The circle.** The orbifold without a state on the point gives the circle the value zero, not
that of the empty bordism: only the cylinders fix all states. -/
theorem exists_orbifold_circle :
    ∃ (A : OrbifoldDatum (vanishingTheory ℚ)) (T : BordismB.TQFT 0 (ModuleCat.{0} ℚ)),
      A.toOrbifoldLabels = lineTuple true ∧ IsOrbifoldTheory A T ∧
        T.map (BordismB.Hom.mk (BordismB.sphere 0)) = 0 ∧
        T.map (BordismB.Hom.mk (BordismB.sphere 0)) ≠ 𝟙 _ := by
  have h0 : BordismB.Colouring.colourMap ℚ (Fin 0) (BordismB.sphere 0) = 0 := by
    have : IsEmpty (LocallyConstant (BordismB.sphere 0).carrier (Fin 0)) :=
      ⟨fun c => (c (Classical.arbitrary _)).elim0⟩
    let := Fintype.ofFinite (LocallyConstant (BordismB.sphere 0).carrier (Fin 0))
    classical
    refine LinearMap.ext fun f => funext fun ψ => ?_
    rw [BordismB.Colouring.colourMap, LinearMap.spanMap_apply]
    simp [Finset.univ_eq_empty]
  have h1 : (BordismB.colouringTQFT ℚ (Fin 0) 0).map (BordismB.Hom.mk (BordismB.sphere 0)) = 0 :=
    ModuleCat.hom_ext h0
  refine ⟨vanishingDatum ℚ, _, rfl, isOrbifoldTheory_noColour, h1, fun h => ?_⟩
  obtain ⟨c₀, -⟩ := BordismB.Colouring.exists_forall_eq_empty 0 (Fin 0)
  have h2 := congrArg (fun g => g.hom (fun _ => (1 : ℚ)) c₀) (h1.symm.trans h)
  exact zero_ne_one h2

section Theory

universe w

variable {m : ℕ} {D : DefectData.{0} (m + 1)} {k : Type w} [Field k]
  {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided] {A : OrbifoldDatum Z}
  {Δ : A.toOrbifoldLabels.Decoration}
  {T T' : BordismB.TQFT m (ModuleCat.{w} k)} {X Y : BordismB.ClosedOrientedManifold m}

/-- Two orbifold theories of the same data have the same state spaces and, through these, the same
map on every bordism that has a triangulation between triangulated cylinders. -/
theorem map_unique (h : IsOrbifoldTheory A T) (h' : IsOrbifoldTheory A T')
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {C : BordismB X X}
    {C' : BordismB Y Y} (c : BordismTriangulation C τ₁ τ₁) (hC : BordismB.Hom.mk C = 𝟙 X)
    (c' : BordismTriangulation C' τ₂ τ₂) (hC' : BordismB.Hom.mk C' = 𝟙 Y) {W : BordismB X Y}
    (t : BordismTriangulation W τ₁ τ₂) :
    ∃ (e₁ : T.obj X ≅ T'.obj X) (e₂ : T.obj Y ≅ T'.obj Y),
      T.map (BordismB.Hom.mk W) ≫ e₂.hom = e₁.hom ≫ T'.map (BordismB.Hom.mk W) := by
  obtain ⟨Δ₀, ι, hι, -, hmap, -⟩ := h
  obtain ⟨Δ₁, ι', hι', -, hmap', -⟩ := h'
  obtain rfl := Subsingleton.elim Δ₁ Δ₀
  have he : ∀ {P : BordismB.ClosedOrientedManifold m} {τ : OrderedTriangulation P}
      {C₀ : BordismB P P} (c₀ : BordismTriangulation C₀ τ τ), BordismB.Hom.mk C₀ = 𝟙 P →
      ∃ e : T.obj P ≅ T'.obj P, e.hom ≫ ι' τ = ι τ := fun {P τ C₀} c₀ hC₀ => by
    let e : T.obj P ≃ₗ[k] T'.obj P :=
      ((LinearEquiv.ofInjective (ι τ).hom (hι C₀ c₀ hC₀).1).trans (LinearEquiv.ofEq _ _
        ((hι C₀ c₀ hC₀).2.trans (hι' C₀ c₀ hC₀).2.symm))).trans
          (LinearEquiv.ofInjective (ι' τ).hom (hι' C₀ c₀ hC₀).1).symm
    refine ⟨e.toModuleIso, ?_⟩
    ext x
    exact congrArg Subtype.val ((LinearEquiv.ofInjective (ι' τ).hom
      (hι' C₀ c₀ hC₀).1).apply_symm_apply _)
  obtain ⟨e₁, he₁⟩ := he c hC
  obtain ⟨e₂, he₂⟩ := he c' hC'
  refine ⟨e₁, e₂, ?_⟩
  ext x
  refine (hι' C' c' hC').1 ?_
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he₂) _).trans ?_
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hmap t)) x
  have e' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hmap' t)) (e₁.hom.hom x)
  have e₀ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he₁) x
  exact e.trans ((congrArg _ e₀).symm.trans e'.symm)

/-- An orbifold theory has its maps into the values on whatever decorated duals one takes, so
none is chosen: they intertwine the two theories on every triangulated bordism. -/
theorem exists_maps (h : IsOrbifoldTheory A T) :
    ∀ Δ' : A.toOrbifoldLabels.Decoration,
      ∃ ι : ∀ {P : BordismB.ClosedOrientedManifold m} (σ : OrderedTriangulation P),
          T.obj P ⟶ Z.obj (Δ'.obj σ),
        ∀ {P Q : BordismB.ClosedOrientedManifold m} {W : BordismB P Q}
          {σ : OrderedTriangulation P} {σ' : OrderedTriangulation Q}
          (t : BordismTriangulation W σ σ'),
          T.map (BordismB.Hom.mk W) ≫ ι σ' = ι σ ≫ Z.map (Δ'.bordism t).toHom := by
  intro Δ'
  obtain ⟨Δ₀, ι, -, -, hmap, -⟩ := h
  obtain rfl := Subsingleton.elim Δ₀ Δ'
  exact ⟨@ι, hmap⟩

/-- Where triangulations of manifolds, of bordisms and of disjoint unions exist, the orbifold
theory is unique: two orbifold theories of the same data are isomorphic as monoidal functors. -/
theorem exists_monoidal_iso (h : IsOrbifoldTheory A T) (h' : IsOrbifoldTheory A T')
    (hτ : ∀ P : BordismB.ClosedOrientedManifold m, Nonempty (OrderedTriangulation P))
    (ht : ∀ {P Q : BordismB.ClosedOrientedManifold m} (W : BordismB P Q)
      (σ : OrderedTriangulation P) (σ' : OrderedTriangulation Q),
      Nonempty (BordismTriangulation W σ σ'))
    (hs : ∀ {P Q : BordismB.ClosedOrientedManifold m} (σ : OrderedTriangulation P)
      (σ' : OrderedTriangulation Q),
      ∃ (ρ : OrderedTriangulation (P ⊗ Q)) (f₁ : _) (f₂ : _), ρ.IsSum σ σ' f₁ f₂) :
    letI := T.laxBraided
    letI := T'.laxBraided
    ∃ e : T.toFunctor ≅ T'.toFunctor, NatTrans.IsMonoidal e.hom := by
  obtain ⟨Δ₀, ι, hι, hcyl, hmap, hunit, hprod⟩ := h
  obtain ⟨Δ₁, ι', hι', hcyl', hmap', hunit', hprod'⟩ := h'
  obtain rfl := Subsingleton.elim Δ₁ Δ₀
  let τ := fun P : BordismB.ClosedOrientedManifold m => Classical.choice (hτ P)
  have hid : ∀ P : BordismB.ClosedOrientedManifold m,
      ∃ C : BordismB P P, BordismB.Hom.mk C = 𝟙 P := fun P => BordismB.Hom.exists_rep _
  have hmono : ∀ {P : BordismB.ClosedOrientedManifold m} (σ : OrderedTriangulation P),
      Mono (ι' σ) := fun {P} σ => by
    obtain ⟨C, hC⟩ := hid P
    obtain ⟨c⟩ := ht C σ σ
    exact (ModuleCat.mono_iff_injective _).2 (hι' C c hC).1
  have he : ∀ P, ∃ e : T.obj P ≅ T'.obj P,
      ∀ σ : OrderedTriangulation P, e.hom ≫ ι' σ = ι σ := fun P => by
    obtain ⟨C, hC⟩ := hid P
    obtain ⟨c⟩ := ht C (τ P) (τ P)
    let e : T.obj P ≃ₗ[k] T'.obj P :=
      ((LinearEquiv.ofInjective (ι (τ P)).hom (hι C c hC).1).trans (LinearEquiv.ofEq _ _
        ((hι C c hC).2.trans (hι' C c hC).2.symm))).trans
          (LinearEquiv.ofInjective (ι' (τ P)).hom (hι' C c hC).1).symm
    have e₀ : e.toModuleIso.hom ≫ ι' (τ P) = ι (τ P) := by
      ext x
      exact congrArg Subtype.val ((LinearEquiv.ofInjective (ι' (τ P)).hom
        (hι' C c hC).1).apply_symm_apply _)
    refine ⟨e.toModuleIso, fun σ => ?_⟩
    obtain ⟨c'⟩ := ht C (τ P) σ
    rw [← hcyl C c' hC, ← hcyl' C c' hC, reassoc_of% e₀]
  choose e he using he
  have hnat : ∀ {P Q : BordismB.ClosedOrientedManifold m} (f : P ⟶ Q),
      T.map f ≫ (e Q).hom = (e P).hom ≫ T'.map f := fun {P Q} f => by
    obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
    obtain ⟨t⟩ := ht W (τ P) (τ Q)
    have := hmono (τ Q)
    rw [← cancel_mono (ι' (τ Q))]
    simp only [Category.assoc]
    rw [he Q, hmap t, hmap' t, reassoc_of% (he P)]
  let := T.laxBraided
  let := T'.laxBraided
  refine ⟨NatIso.ofComponents e hnat, ⟨?_, fun P Q => ?_⟩⟩
  · obtain ⟨σ⟩ := hτ (𝟙_ _)
    obtain ⟨_, e₁⟩ := hunit σ
    obtain ⟨_, e₂⟩ := hunit' σ
    have := hmono σ
    rw [← cancel_mono (ι' σ), Category.assoc, NatIso.ofComponents_hom_app e hnat, he, e₁, e₂]
  · obtain ⟨ρ, f₁, f₂, hρ⟩ := hs (τ P) (τ Q)
    obtain ⟨_, _, e₁⟩ := hprod f₁ f₂ hρ
    obtain ⟨_, _, e₂⟩ := hprod' f₁ f₂ hρ
    have := hmono ρ
    rw [← cancel_mono (ι' ρ)]
    simp only [NatIso.ofComponents_hom_app e hnat, Category.assoc]
    rw [he, e₁, e₂, tensorHom_comp_tensorHom_assoc, he, he]

/-- **The state space is the limit over the triangulations.** It maps to the values on the
decorated triangulations of a manifold, compatibly with the decorated cylinders, and every other
vector space with such maps has exactly one map to it through which they go. -/
theorem existsUnique_lift (h : IsOrbifoldTheory A T) (Δ : A.toOrbifoldLabels.Decoration)
    (X : BordismB.ClosedOrientedManifold m) [Nonempty (OrderedTriangulation X)]
    (hX : ∀ σ σ' : OrderedTriangulation X, ∃ (C : BordismB X X) (_ : BordismTriangulation C σ σ'),
      BordismB.Hom.mk C = 𝟙 X) :
    ∃ ι : ∀ σ : OrderedTriangulation X, T.obj X ⟶ Z.obj (Δ.obj σ),
      (∀ {σ σ' : OrderedTriangulation X} {C : BordismB X X} (c : BordismTriangulation C σ σ'),
        BordismB.Hom.mk C = 𝟙 X → ι σ ≫ Z.map (Δ.bordism c).toHom = ι σ') ∧
      ∀ {V : ModuleCat.{w} k} (f : ∀ σ : OrderedTriangulation X, V ⟶ Z.obj (Δ.obj σ)),
        (∀ {σ σ' : OrderedTriangulation X} {C : BordismB X X} (c : BordismTriangulation C σ σ'),
          BordismB.Hom.mk C = 𝟙 X → f σ ≫ Z.map (Δ.bordism c).toHom = f σ') →
        ∃! g : V ⟶ T.obj X, ∀ σ, g ≫ ι σ = f σ := by
  obtain ⟨Δ₀, ι, hι, hcyl, -⟩ := h
  obtain rfl := Subsingleton.elim Δ₀ Δ
  refine ⟨fun σ => ι σ, fun {_ _ C} c hC => hcyl C c hC, fun {V} f hf => ?_⟩
  let σ₀ : OrderedTriangulation X := Classical.arbitrary _
  obtain ⟨C, c, hC⟩ := hX σ₀ σ₀
  obtain ⟨hinj, hr⟩ := hι C c hC
  have hmem : ∀ v, (f σ₀).hom v ∈ LinearMap.range (ι σ₀).hom := fun v => by
    rw [hr, ← hf c hC]
    exact LinearMap.mem_range_self _ _
  let e := LinearEquiv.ofInjective (ι σ₀).hom hinj
  let g : V ⟶ T.obj X := ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ (f σ₀).hom.codRestrict _ hmem)
  have hg : g ≫ ι σ₀ = f σ₀ := by
    ext v
    exact congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨g, fun σ => ?_, fun g' hg' => ?_⟩
  · obtain ⟨C', c', hC'⟩ := hX σ₀ σ
    show g ≫ ι σ = f σ
    rw [← hcyl C' c' hC', ← hf c' hC', reassoc_of% hg]
  · have := (ModuleCat.mono_iff_injective _).2 hinj
    rw [← cancel_mono (ι σ₀), hg, hg']

/-- On a closed manifold an orbifold theory has the value of the defect theory on each decorated
triangulation. -/
theorem map_closed (h : IsOrbifoldTheory A T)
    {W : BordismB (𝟙_ (BordismB.ClosedOrientedManifold m))
      (𝟙_ (BordismB.ClosedOrientedManifold m))}
    {τ₁ τ₂ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))}
    (t : BordismTriangulation W τ₁ τ₂) :
    letI := T.laxBraided
    letI := T.isIso_ε
    ∃ (h₁ : 𝟙_ (DefectObj D) = Δ.obj τ₁) (h₂ : 𝟙_ (DefectObj D) = Δ.obj τ₂),
      Functor.LaxMonoidal.ε T.toFunctor ≫ T.map (BordismB.Hom.mk W) ≫
          inv (Functor.LaxMonoidal.ε T.toFunctor) =
        Functor.LaxMonoidal.ε Z ≫ Z.map (eqToHom h₁ ≫ (Δ.bordism t).toHom ≫ eqToHom h₂.symm) ≫
          Functor.OplaxMonoidal.η Z := by
  obtain ⟨Δ₀, ι, -, -, hmap, hunit, -⟩ := h
  obtain rfl := Subsingleton.elim Δ₀ Δ
  obtain ⟨h₁, e₁⟩ := hunit τ₁
  obtain ⟨h₂, e₂⟩ := hunit τ₂
  let := T.laxBraided
  let := T.isIso_ε
  have h₂' : inv (Functor.LaxMonoidal.ε T.toFunctor) =
      ι τ₂ ≫ Z.map (eqToHom h₂.symm) ≫ Functor.OplaxMonoidal.η Z := by
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [reassoc_of% e₂, ← Z.map_comp_assoc, eqToHom_trans, eqToHom_refl, Z.map_id,
      Category.id_comp, Functor.Monoidal.ε_η]
  refine ⟨h₁, h₂, ?_⟩
  rw [h₂', reassoc_of% (hmap t), reassoc_of% e₁]
  simp only [Functor.map_comp, Category.assoc]

/-- A state space has the dimension of the image of a decorated cylinder over it. -/
theorem finrank_obj (h : IsOrbifoldTheory A T) {τ : OrderedTriangulation X} {C : BordismB X X}
    (c : BordismTriangulation C τ τ) (hC : BordismB.Hom.mk C = 𝟙 X) :
    Module.finrank k (T.obj X) =
      Module.finrank k (LinearMap.range (Z.map (Δ.bordism c).toHom).hom) := by
  obtain ⟨Δ₀, ι, hι, -⟩ := h
  obtain rfl := Subsingleton.elim Δ₀ Δ
  rw [← (hι C c hC).2]
  exact (LinearEquiv.ofInjective _ (hι C c hC).1).finrank_eq

/-- A theory with a state over a manifold is no orbifold if a decorated cylinder over it has the
value zero. -/
theorem not_isOrbifoldTheory {τ : OrderedTriangulation X} {C : BordismB X X}
    (c : BordismTriangulation C τ τ) (hC : BordismB.Hom.mk C = 𝟙 X)
    (h0 : (Z.map (Δ.bordism c).toHom).hom = 0) [Nontrivial (T.obj X)] :
    ¬ IsOrbifoldTheory A T := by
  rintro ⟨Δ₀, ι, hι, -⟩
  obtain rfl := Subsingleton.elim Δ₀ Δ
  obtain ⟨x, hx⟩ := exists_ne (0 : T.obj X)
  refine hx ((hι C c hC).1 ?_)
  have hr := (hι C c hC).2
  rw [h0, LinearMap.range_zero, LinearMap.range_eq_bot] at hr
  rw [hr, LinearMap.zero_apply, LinearMap.zero_apply]

/-- In an orbifold theory the decorated cylinder fixes the states. -/
theorem map_cylinder_fix (h : IsOrbifoldTheory A T) {τ : OrderedTriangulation X}
    {C : BordismB X X} (c : BordismTriangulation C τ τ) (hC : BordismB.Hom.mk C = 𝟙 X) :
    ∃ ι : T.obj X ⟶ Z.obj (Δ.obj τ), Function.Injective ι.hom ∧
      ι ≫ Z.map (Δ.bordism c).toHom = ι := by
  obtain ⟨Δ₀, ι, hι, hcomp, -⟩ := h
  obtain rfl := Subsingleton.elim Δ₀ Δ
  exact ⟨ι τ, (hι C c hC).1, hcomp C c hC⟩

end Theory

/-- The theory of two colours is no orbifold of the trivial theory: its states on the point are
the functions of two values, more than the decorated cylinder leaves. -/
theorem exists_not_isOrbifoldTheory : ∃ (A : OrbifoldDatum (trivialTheory ℚ))
    (T : BordismB.TQFT 0 (ModuleCat.{0} ℚ)),
      A.toOrbifoldLabels = lineTuple true ∧ ¬ IsOrbifoldTheory A T := by
  refine ⟨datum ℚ vertices_unit, BordismB.colouringTQFT ℚ (Fin 2) 0, rfl,
    fun h => ?_⟩
  have h' := finrank_obj (Δ := firstDecoration) h IntervalModel.interval rfl
  have h1 : Module.finrank ℚ ((BordismB.colouringTQFT ℚ (Fin 2) 0).obj BordismB.point) = 2 := by
    classical
    let e : LocallyConstant BordismB.point.carrier (Fin 2) ≃ Fin 2 :=
      { toFun := fun c => c (0 : EuclideanSpace ℝ (Fin 0))
        invFun := fun a => LocallyConstant.const _ a
        left_inv := fun c => LocallyConstant.ext fun x =>
          congrArg c (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ x)
        right_inv := fun _ => rfl }
    let _ : Fintype (LocallyConstant BordismB.point.carrier (Fin 2)) := Fintype.ofEquiv _ e.symm
    change Module.finrank ℚ (LocallyConstant BordismB.point.carrier (Fin 2) → ℚ) = 2
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr e, Fintype.card_fin]
  have h2 : ∀ V : Submodule ℚ ℚ, Module.finrank ℚ V ≤ 1 := fun V =>
    (Submodule.finrank_le V).trans_eq (Module.finrank_self ℚ)
  exact absurd (h1.symm.trans h' ▸ h2 _) (by decide)

/-- The datum in the plane of the algebra of functions on two colours with the diagonal coproduct,
whose product after coproduct is the identity. -/
abbrev colours : OrbifoldDatum (ColourModel.theory Bool (PlaneModel.pointValue (2 : ℚ))) :=
  PlaneModel.colourDatum Bool 2

/-- Every orbifold of that datum gives the 2-sphere the number two, the counit of the algebra at
its unit: the dual of the boundary of the tetrahedron has one colour. -/
theorem orbifold_colours_sphere {T : BordismB.TQFT 1 (ModuleCat.{0} ℚ)}
    (h : IsOrbifoldTheory colours T) :
    letI := T.laxBraided
    letI := T.isIso_ε
    Functor.LaxMonoidal.ε T.toFunctor ≫ T.map (BordismB.Hom.mk (BordismB.sphere 1)) ≫
        inv (Functor.LaxMonoidal.ε T.toFunctor) =
      (2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  obtain ⟨Δ, -⟩ := id h
  obtain ⟨h₁, h₂, e⟩ := map_closed (Δ := Δ) h PlaneModel.sphereBordism
  refine e.trans ?_
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  have e' := PlaneModel.theory_map_sphere (X := Bool) (2 : ℚ) h₁ h₂
    (Δ.bordism PlaneModel.sphereBordism) (Δ.bordism_complex _)
    (ColourModel.State.ofFun _ fun _ => default)
  refine (congrArg (Functor.OplaxMonoidal.η (ColourModel.theory Bool
    (PlaneModel.pointValue (2 : ℚ)))).hom e').trans ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat, ModuleCat.hom_smul,
    ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]
  exact Finsupp.single_eq_same

end DefectTQFT.OrbifoldTheorySanity

end
