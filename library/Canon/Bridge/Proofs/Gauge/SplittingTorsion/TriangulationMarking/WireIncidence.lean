/-
The incidences along the wire of an edge of a triangulated three-manifold.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Data
import Canon.Lemmas.Gauge.SplittingTorsion.BlockMatrix
import Canon.Lemmas.Gauge.SplittingTorsion.WireWord

/-!
# The incidences along the wire of an edge

The wire of an edge passes once each triangle on the edge and returns to the tetrahedron that it
leaves first.  Taken as a closed chain of crossings from the sides of the triangles, its word is
`wireWord`, and, when the order of the vertices is that of their numbers, the number of signed
crossings of a triangle is its incidence to the edge times one sign of the edge.

* `Gauge.SplittingTorsion.crossings`: the chain of crossings of an edge.
* `Gauge.SplittingTorsion.wireWord_eq_crossingWord`, `Gauge.SplittingTorsion.isWire_crossings`,
  `Gauge.SplittingTorsion.mem_map_fst_crossings`: its word, its ends and its triangles.
* `Gauge.SplittingTorsion.inducedSign_eq_mul_incidenceSign`: induced signs as incidences.
* `Gauge.SplittingTorsion.exists_wireDegree_crossings`: its degrees.
-/

noncomputable section

open Function
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram
open Canon.OrderedSimplicialComplex

namespace Gauge.SplittingTorsion

variable {n : ℕ} (T : OrientedSingularManifold (Fin n))

/-- The crossings of the wire of an edge: each triangle with whether the wire leaves there the
tetrahedron that induces the sign `1`. -/
def crossings (e : T.Simplex 1) : List (T.Simplex 2 × Bool) :=
  (wireList T e).map fun p => (p.1, decide (tailSign p.2 = 1))

/-- The word of a wire is that of its crossings. -/
theorem wireWord_eq_crossingWord {g : ℕ} (τ : Fin g → T.Simplex 2) (e : T.Simplex 1) :
    wireWord T τ e = crossingWord (Function.extend τ FreeGroup.of 1) (crossings T e) := by
  rw [wireWord, crossingWord, crossings, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  rcases Int.units_eq_one_or (tailSign p.2) with h | h <;>
    simp [h, show (-1 : ℤˣ) ≠ 1 by decide]

private theorem wireTail_fst (p : T.Simplex 2 × Fin 3) :
    (wireTail T p).1 = (if decide (tailSign p.2 = 1) then (fun s => sideTet s true) else
      fun s => sideTet s false) p.1 := by
  rcases Int.units_eq_one_or (tailSign p.2) with h | h <;>
    simp [wireTail, sideTet, h, show (-1 : ℤˣ) ≠ 1 by decide]

private theorem wireHead_fst (p : T.Simplex 2 × Fin 3) :
    (wireHead T p).1 = (if decide (tailSign p.2 = 1) then (fun s => sideTet s false) else
      fun s => sideTet s true) p.1 := by
  rcases Int.units_eq_one_or (tailSign p.2) with h | h <;>
    simp [wireHead, sideTet, h, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The crossings of an edge form a wire from the tail of the first of them back to it. -/
theorem isWire_crossings (e : T.Simplex 1) :
    IsWire (fun s => sideTet s false) (fun s => sideTet s true)
      (wireTail T (wireCrossing T e 0)).1 (crossings T e)
      (wireTail T (wireCrossing T e 0)).1 := by
  have key : ∀ (k : ℕ) (z : ℤ), IsWire (fun s => sideTet s false) (fun s => sideTet s true)
      (wireTail T (wireCrossing T e z)).1
      ((List.range k).map fun i : ℕ => ((wireCrossing T e (z + i)).1,
        decide (tailSign (wireCrossing T e (z + i)).2 = 1)))
      (wireTail T (wireCrossing T e (z + k))).1 := by
    intro k
    induction k with
    | zero => intro z; simp [IsWire]
    | succ k ih =>
      intro z
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine ⟨by simpa using wireTail_fst T (wireCrossing T e z), ?_⟩
      simp only [Nat.cast_zero, add_zero]
      rw [← wireHead_fst, ← wireTail_wireStep, ← wireCrossing_succ]
      convert ih (z + 1) using 2
      · exact funext fun i => by simp [add_assoc, add_comm (1 : ℤ)]
      · push_cast
        rw [add_right_comm, add_assoc]
  have h := key (wireLength T e) 0
  rw [periodic_wireCrossing T e 0] at h
  simpa [crossings, wireList, List.map_map, comp_def] using h

/-- The wire of an edge passes no triangle twice. -/
theorem nodup_map_fst_crossings (e : T.Simplex 1) : ((crossings T e).map Prod.fst).Nodup := by
  rw [crossings, List.map_map]
  refine (nodup_wireList T e).map_on fun p hp q hq (h : p.1 = q.1) => Prod.ext h ?_
  refine p.1.injective (by_contra fun hne => ?_)
  have hv := congrArg Simplex.vertices
    (((mem_wireList T).1 hp).trans ((mem_wireList T).1 hq).symm)
  rw [triangleSide_eq_face, triangleSide_eq_face, Simplex.vertices_face,
    Simplex.vertices_face, ← h] at hv
  have hm : p.1.1 p.2 ∈ p.1.vertices.erase (p.1.1 q.2) :=
    Finset.mem_erase.2 ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [← hv] at hm
  exact Finset.notMem_erase _ _ hm

/-- The triangles passed by the wire of an edge are those containing the edge. -/
theorem mem_map_fst_crossings {e : T.Simplex 1} {s : T.Simplex 2} :
    s ∈ (crossings T e).map Prod.fst ↔ e.vertices ⊆ s.vertices := by
  simp only [crossings, List.map_map, List.mem_map, comp_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [← (mem_wireList T).1 hp, ← insert_side_eq_vertices p]
    exact Finset.subset_insert _ _
  · intro hs
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (s.vertices \ e.vertices).card = 1 by
      rw [Finset.card_sdiff_of_subset hs, Simplex.card_vertices, Simplex.card_vertices])
    have hvs : v ∈ s.vertices :=
      (Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)).1
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hvs
    refine ⟨(s, m), (mem_wireList T).2 (Simplex.eq_of_vertices_eq ?_), rfl⟩
    rw [triangleSide_eq_face, Simplex.vertices_face, ← Finset.sdiff_singleton_eq_erase, ← hv,
      Finset.sdiff_sdiff_eq_self hs]

variable {T}

/-- When the order of the vertices is that of their numbers, the sign that a tetrahedron induces
on a face is its sign times their incidence. -/
theorem inducedSign_eq_mul_incidenceSign (hrel : ∀ v w, T.rel v w → v < w) {τ : T.Simplex 3}
    {i : Fin 4} {s : T.Simplex 2} (h : τ.face i = s) :
    ((T.inducedSign (τ, i) : ℤ) : ℝ) =
      ((T.sign τ : ℤ) : ℝ) * incidenceSign τ.vertices s.vertices := by
  have hmono : StrictMono τ.1 := fun a b hab => hrel _ _ (τ.2.1 a b hab)
  have hpos : τ.vertices.filter (· < τ.1 i) = (Finset.Iio i).image τ.1 := by
    ext v
    simp only [Simplex.vertices, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_Iio]
    exact ⟨fun ⟨⟨a, ha⟩, hv⟩ => ⟨a, hmono.lt_iff_lt.1 (ha ▸ hv), ha⟩,
      fun ⟨a, hi, ha⟩ => ⟨⟨a, ha⟩, ha ▸ hmono hi⟩⟩
  rw [← h, Simplex.vertices_face,
    incidenceSign_erase (show τ.1 i ∈ τ.vertices from
      Finset.mem_image_of_mem _ (Finset.mem_univ i)),
    hpos, Finset.card_image_of_injective _ hmono.injective, Fin.card_Iio]
  simp [OrientedSingularManifold.inducedSign]

private theorem sign_mul_incidenceSign_sideTet (hrel : ∀ v w, T.rel v w → v < w)
    (s : T.Simplex 2) (b : Bool) :
    ((T.sign (sideTet s b) : ℤ) : ℝ) * incidenceSign (sideTet s b).vertices s.vertices =
      if b then 1 else -1 := by
  rw [sideTet, ← inducedSign_eq_mul_incidenceSign hrel (coface_face T s _),
    inducedSign_coface]
  cases b <;> simp

/-- Two triangles of one tetrahedron through one edge have opposite incidences to the edge. -/
private theorem incidenceSign_mul_add_eq_zero {τ : T.Simplex 3} {s s' : T.Simplex 2}
    {e : T.Simplex 1} (hs : s.vertices ⊆ τ.vertices) (hs' : s'.vertices ⊆ τ.vertices)
    (he : e.vertices ⊆ s.vertices) (he' : e.vertices ⊆ s'.vertices) (hne : s ≠ s') :
    incidenceSign τ.vertices s.vertices * incidenceSign s.vertices e.vertices +
      incidenceSign τ.vertices s'.vertices * incidenceSign s'.vertices e.vertices = 0 := by
  have hface : ∀ r : T.Simplex 2, r.vertices ⊆ τ.vertices →
      ∃ v ∈ τ.vertices, r.vertices = τ.vertices.erase v := fun r hr => by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (τ.vertices \ r.vertices).card = 1 by
      rw [Finset.card_sdiff_of_subset hr, Simplex.card_vertices, Simplex.card_vertices])
    exact ⟨v, (Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)).1, by
      rw [← Finset.sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self hr]⟩
  obtain ⟨v, hv, hsv⟩ := hface s hs
  obtain ⟨u, hu, hsu⟩ := hface s' hs'
  have hvu : v ≠ u := fun h => hne (Simplex.eq_of_vertices_eq (by rw [hsv, hsu, h]))
  have heq : e.vertices = (τ.vertices.erase v).erase u := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2 ⟨?_, hsv ▸ he hx⟩) ?_
    · exact (Finset.mem_erase.1 (hsu ▸ he' hx)).1
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hvu.symm, hu⟩),
        Finset.card_erase_of_mem hv, Simplex.card_vertices, Simplex.card_vertices]
  have h₁ : incidenceSign s.vertices e.vertices =
      (-1) ^ ((τ.vertices.erase v).filter (· < u)).card := by
    rw [hsv, heq, incidenceSign_erase (Finset.mem_erase.2 ⟨hvu.symm, hu⟩)]
  have h₂ : incidenceSign s'.vertices e.vertices =
      (-1) ^ ((τ.vertices.erase u).filter (· < v)).card := by
    rw [hsu, heq, Finset.erase_right_comm, incidenceSign_erase (Finset.mem_erase.2 ⟨hvu, hv⟩)]
  rw [h₁, h₂, hsv, hsu, incidenceSign_erase hv, incidenceSign_erase hu]
  exact IsReidemeisterTorsion.neg_one_pow_card_filter_erase_add τ.vertices hv hu hvu

/-- **The degrees along the wire of an edge** are the incidences of the triangles to the edge
times one sign of the edge. -/
theorem exists_wireDegree_crossings (hrel : ∀ v w, T.rel v w → v < w) (e : T.Simplex 1) :
    ∃ ε₀ : ℝ, ε₀ ^ 2 = 1 ∧ ∀ s,
      wireDegree ℝ (crossings T e) s = ε₀ * incidenceSign s.vertices e.vertices := by
  have hside : ∀ (s : T.Simplex 2) (b : Bool), s.vertices ⊆ (sideTet s b).vertices := fun s b =>
    vertices_sideTet s b ▸ Finset.subset_insert _ _
  have hsub : ∀ p ∈ crossings T e, e.vertices ⊆ p.1.vertices := fun p hp =>
    (mem_map_fst_crossings T).1 (List.mem_map_of_mem hp)
  have hsrc : ∀ s : T.Simplex 2, ((T.sign (sideTet s false) : ℤ) : ℝ) *
      incidenceSign (sideTet s false).vertices s.vertices = -1 := fun s => by
    simpa using sign_mul_incidenceSign_sideTet hrel s false
  have htgt : ∀ s : T.Simplex 2, ((T.sign (sideTet s true) : ℤ) : ℝ) *
      incidenceSign (sideTet s true).vertices s.vertices = 1 := fun s => by
    simpa using sign_mul_incidenceSign_sideTet hrel s true
  have hc : ∀ p ∈ crossings T e, ∀ q ∈ crossings T e, p.1 ≠ q.1 → ∀ w,
      (w = sideTet p.1 false ∨ w = sideTet p.1 true) →
      (w = sideTet q.1 false ∨ w = sideTet q.1 true) →
      incidenceSign w.vertices p.1.vertices * incidenceSign p.1.vertices e.vertices +
        incidenceSign w.vertices q.1.vertices * incidenceSign q.1.vertices e.vertices = 0 := by
    intro p hp q hq hne w hw hw'
    refine incidenceSign_mul_add_eq_zero ?_ ?_ (hsub p hp) (hsub q hq) hne
    · rcases hw with rfl | rfl <;> exact hside _ _
    · rcases hw' with rfl | rfl <;> exact hside _ _
  obtain ⟨ε₀, hε, h⟩ := exists_wireDegree_eq
    (src := fun s : T.Simplex 2 => sideTet s false) (tgt := fun s => sideTet s true)
    (o := fun τ => ((T.sign τ : ℤ) : ℝ))
    (s := fun τ s => incidenceSign τ.vertices s.vertices)
    (c := fun s => incidenceSign s.vertices e.vertices)
    (isWire_crossings T e) (nodup_map_fst_crossings T e)
    (fun p _ => by
      show _ * _ = -(_ * _)
      rw [hsrc, htgt]) hc
    (fun s hs => incidenceSign_of_not_subset fun h => hs ((mem_map_fst_crossings T).2 h))
    (fun p hp => ⟨by
        show (_ * _) ^ 2 = 1
        rw [htgt, one_pow],
      (sq _).trans (incidenceSign_sq (hsub p hp)
        (by rw [Simplex.card_vertices, Simplex.card_vertices]))⟩)
  refine ⟨ε₀, hε, fun s => (h s).trans ?_⟩
  rw [htgt, one_mul]

end Gauge.SplittingTorsion
