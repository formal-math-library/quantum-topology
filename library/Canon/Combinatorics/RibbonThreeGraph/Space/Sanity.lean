import Canon.Combinatorics.RibbonThreeGraph.Space
import Canon.Combinatorics.RibbonThreeGraph.Sanity
import Canon.Lemmas.RibbonThreeGraph.SpaceWeight
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tests for the space of 3-graphs

* The relations hold: isomorphic 3-graphs have the same class, reversing the cyclic order at a
  vertex changes the sign, and the IHX relation holds.
* The space is the quotient by these relations and no more: a function on the 3-graphs that
  respects isomorphisms and the two relations extends to the space in exactly one way, so the
  linear functionals on the space are the weight systems of 3-graphs. The cross product weight
  is one.
* The space is graded by the degree: there is a projection to the 3-graphs of each degree.
* Degree `0`: all 3-graphs without edges have the same class, the circle, and it is not zero.
* Degree `1`, the source's examples: the theta graph is not zero, the twisted theta graph is
  minus the theta graph and is different from it, the dumbbell is zero, and every 3-graph with
  three edges is a multiple of the theta graph.
-/

namespace RibbonThreeGraph

namespace Space

open FockGoncharov

section Relations

variable (R : Type*) [CommRing R]

/-- Isomorphic 3-graphs have the same class in the space of 3-graphs. -/
theorem mk_eq_mk_of_isIso {n n' : ℕ} (G : RibbonThreeGraph (Fin n))
    (G' : RibbonThreeGraph (Fin n')) (h : G.IsIso G') :
    (Space.mk R G : Space R) = Space.mk R G' :=
  mk_eq_of_isIso R G G' h

/-- The antisymmetry relation holds in the space of 3-graphs: the 3-graph with the cyclic order
reversed at one vertex is minus the 3-graph. -/
theorem mk_eq_neg_mk_of_reverseAt {n : ℕ} (G G' : RibbonThreeGraph (Fin n)) (d : Fin n × Bool)
    (h : G'.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reverseAt d) :
    (Space.mk R G' : Space R) = -Space.mk R G :=
  eq_neg_of_add_eq_zero_right (mk_add_mk_of_reverseAt R G G' d h)

/-- The IHX relation `I = H - X` holds in the space of 3-graphs. -/
theorem mk_eq_mk_sub_mk_of_ihx {n : ℕ} (G H X : RibbonThreeGraph (Fin n)) (d : Fin n × Bool)
    (hd : ¬G.rot.SameCycle d (otherEnd d))
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxH d)
    (hX : X.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxX d) :
    (Space.mk R G : Space R) = Space.mk R H - Space.mk R X := by
  have h := mk_sub_mk_add_mk_of_ihx R G H X d hd hH hX
  rw [← sub_eq_zero, ← h]
  abel

/-- The space of 3-graphs is the quotient by the relations and no more: a function `w` on the
3-graphs with values in a module that takes the same value on isomorphic 3-graphs, changes sign
when the cyclic order at a vertex is reversed and satisfies the IHX relation extends in exactly
one way to a linear map on the space of 3-graphs. -/
theorem existsUnique_linearMap {M : Type*} [AddCommGroup M] [Module R M]
    (w : ∀ n : ℕ, RibbonThreeGraph (Fin n) → M)
    (hiso : ∀ (n n' : ℕ) (G : RibbonThreeGraph (Fin n)) (G' : RibbonThreeGraph (Fin n')),
      G.IsIso G' → w n G = w n' G')
    (has : ∀ (n : ℕ) (G G' : RibbonThreeGraph (Fin n)) (d : Fin n × Bool),
      G'.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reverseAt d → w n G + w n G' = 0)
    (hihx : ∀ (n : ℕ) (G H X : RibbonThreeGraph (Fin n)) (d : Fin n × Bool),
      ¬G.rot.SameCycle d (otherEnd d) →
      H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxH d →
      X.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxX d → w n G - w n H + w n X = 0) :
    ∃! φ : Space R →ₗ[R] M, ∀ (n : ℕ) (G : RibbonThreeGraph (Fin n)), φ (Space.mk R G) = w n G := by
  have hsingle : ∀ (n : ℕ) (G : RibbonThreeGraph (Fin n)),
      Finsupp.linearCombination R (fun x : Σ n : ℕ, RibbonThreeGraph (Fin n) => w x.1 x.2)
        (Finsupp.single ⟨n, G⟩ 1) = w n G := by
    intro n G
    rw [Finsupp.linearCombination_single, one_smul]
  have hrel : ∀ r ∈ spaceRelators R,
      Finsupp.linearCombination R (fun x : Σ n : ℕ, RibbonThreeGraph (Fin n) => w x.1 x.2) r =
        0 := by
    rintro r (⟨n, n', G, G', h, rfl⟩ | ⟨n, G, G', d, h, rfl⟩ | ⟨n, G, H, X, d, hd, hH, hX, rfl⟩)
    · rw [map_sub, hsingle, hsingle, hiso _ _ G G' h, sub_self]
    · rw [map_add, hsingle, hsingle, has _ G G' d h]
    · rw [map_add, map_sub, hsingle, hsingle, hsingle, hihx _ G H X d hd hH hX]
  refine ⟨(Submodule.span R (spaceRelators R)).liftQ _
    (Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 (hrel r hr)), fun n G => ?_,
    fun ψ hψ => ?_⟩
  · unfold Space.mk
    rw [Submodule.liftQ_apply]
    exact hsingle n G
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_)
    obtain ⟨n, G⟩ := x
    have h1 := hψ n G
    unfold Space.mk at h1
    change ψ (Submodule.Quotient.mk (Finsupp.single ⟨n, G⟩ 1)) = _
    rw [h1]
    exact (hsingle n G).symm

/-- The cross product weight is a weight system of 3-graphs: a linear functional on the space
of 3-graphs whose value on a 3-graph is the signed number of the colourings of its edges with
three colours. -/
theorem exists_weight :
    ∃ φ : Space R →ₗ[R] R, ∀ (n : ℕ) (G : RibbonThreeGraph (Fin n)),
      φ (Space.mk R G) = ((G.toTrivalentRibbonGraph.penrose : ℤ) : R) :=
  ⟨weight R, fun _ G => weight_mk R G⟩

/-- Two 3-graphs with the same number of edges have the same degree. -/
theorem degree_eq_of_fin {n : ℕ} (G G' : RibbonThreeGraph (Fin n)) : G.degree = G'.degree := by
  have h := card_edge G
  have h' := card_edge G'
  omega

/-- The space of 3-graphs is graded by the degree: for every `m` there is a linear map of the
space to itself that keeps the classes of the 3-graphs of degree `m` and kills the classes of
the 3-graphs of the other degrees, the projection to the space of 3-graphs of degree `m`. -/
theorem exists_linearMap_degree (m : ℕ) :
    ∃ p : Space R →ₗ[R] Space R, ∀ (n : ℕ) (G : RibbonThreeGraph (Fin n)),
      p (Space.mk R G) = if G.degree = m then Space.mk R G else 0 := by
  obtain ⟨p, hp, -⟩ := existsUnique_linearMap R (M := Space R)
    (fun _ G => if G.degree = m then Space.mk R G else 0)
    (by
      intro n n' G G' h
      rw [h.degree_eq, mk_eq_of_isIso R G G' h])
    (by
      intro n G G' d h
      rw [degree_eq_of_fin G' G]
      split_ifs
      · exact mk_add_mk_of_reverseAt R G G' d h
      · exact add_zero 0)
    (by
      intro n G H X d hd hH hX
      rw [degree_eq_of_fin H G, degree_eq_of_fin X G]
      split_ifs
      · exact mk_sub_mk_add_mk_of_ihx R G H X d hd hH hX
      · rw [sub_zero, add_zero])
  exact ⟨p, hp⟩

end Relations

section DegreeZero

variable (R : Type*) [CommRing R]

/-- All 3-graphs without edges have the same class: the circle. -/
theorem mk_eq_mk_of_fin_zero (G G' : RibbonThreeGraph (Fin 0)) :
    (Space.mk R G : Space R) = Space.mk R G' :=
  mk_eq_of_isIso R G G' (isIso_of_isEmpty G G')

/-- The circle is not zero in the space of 3-graphs. -/
theorem mk_ne_zero_of_fin_zero [Nontrivial R] (G : RibbonThreeGraph (Fin 0)) :
    (Space.mk R G : Space R) ≠ 0 := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_linearMap R (M := R) (fun n _ => if n = 0 then 1 else 0)
    (by
      intro n n' G G' h
      obtain ⟨f, -, -⟩ := h
      have hc := Fintype.card_congr f
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
      have hn : n = n' := by omega
      rw [hn])
    (by
      intro n G G' d _
      have hn : n ≠ 0 := by
        rintro rfl
        exact d.1.elim0
      rw [if_neg hn, add_zero])
    (by
      intro n G H X d _ _ _
      have hn : n ≠ 0 := by
        rintro rfl
        exact d.1.elim0
      rw [if_neg hn, sub_zero, add_zero])
  intro h0
  have h1 := hφ 0 G
  rw [h0, map_zero, if_pos rfl] at h1
  exact zero_ne_one h1

end DegreeZero

section DegreeOne

variable (R : Type*) [CommRing R]

/-- The theta graph is not zero in the space of 3-graphs over a ring of characteristic zero. -/
theorem mk_planarTheta_ne_zero' [CharZero R] :
    (Space.mk R (ofFinThree TrivalentRibbonGraph.planarTheta) : Space R) ≠ 0 :=
  mk_planarTheta_ne_zero R

/-- The twisted theta graph is minus the theta graph in the space of 3-graphs. -/
theorem mk_twistedTheta_eq_neg :
    (Space.mk R (ofFinThree TrivalentRibbonGraph.twistedTheta) : Space R) =
      -Space.mk R (ofFinThree TrivalentRibbonGraph.planarTheta) :=
  mk_twistedTheta R

/-- The twisted theta graph and the theta graph are different elements of the space of
3-graphs over a ring of characteristic zero: the sign of the antisymmetry relation matters. -/
theorem mk_twistedTheta_ne_mk_planarTheta [CharZero R] :
    (Space.mk R (ofFinThree TrivalentRibbonGraph.twistedTheta) : Space R) ≠
      Space.mk R (ofFinThree TrivalentRibbonGraph.planarTheta) := by
  intro h
  have h1 := congrArg (weight R) h
  rw [weight_mk, weight_mk] at h1
  change ((TrivalentRibbonGraph.twistedTheta.penrose : ℤ) : R) =
    ((TrivalentRibbonGraph.planarTheta.penrose : ℤ) : R) at h1
  rw [TrivalentRibbonGraph.penrose_twistedTheta, TrivalentRibbonGraph.penrose_planarTheta] at h1
  exact absurd (Int.cast_injective h1) (by decide)

/-- Every 3-graph with three edges is a multiple of the theta graph in the space of 3-graphs
over a field of characteristic zero: the part of degree `1` is spanned by the theta graph. -/
theorem exists_mk_eq_smul_mk_planarTheta (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (G : RibbonThreeGraph (Fin 3)) :
    ∃ c : 𝕜, (Space.mk 𝕜 G : Space 𝕜) =
      c • Space.mk 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta) := by
  refine ⟨-((G.toTrivalentRibbonGraph.penrose : ℤ) : 𝕜) / 6, ?_⟩
  have h6 := six_smul_mk 𝕜 G
  have h1 : Space.mk 𝕜 G = (1 / 6 : 𝕜) • ((6 : 𝕜) • Space.mk 𝕜 G) := by
    rw [smul_smul]
    norm_num
  rw [h1, h6, smul_smul]
  congr 1
  ring

/-- The dumbbell is zero in the space of 3-graphs over a field of characteristic zero: a
3-graph with a loop vanishes by the antisymmetry relation. -/
theorem mk_dumbbell_eq_zero (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (Space.mk 𝕜 (ofFinThree TrivalentRibbonGraph.dumbbell) : Space 𝕜) = 0 := by
  have h6 := six_smul_mk 𝕜 (ofFinThree TrivalentRibbonGraph.dumbbell)
  change (6 : 𝕜) • _ = -((TrivalentRibbonGraph.dumbbell.penrose : ℤ) : 𝕜) • _ at h6
  rw [TrivalentRibbonGraph.penrose_dumbbell, Int.cast_zero, neg_zero, zero_smul] at h6
  exact (smul_eq_zero.1 h6).resolve_left (by norm_num)

end DegreeOne

end Space

end RibbonThreeGraph
