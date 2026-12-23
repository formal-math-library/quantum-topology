import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.FurtherTheory.DefectTQFT.ChiralTorus
import Canon.Lemmas.FurtherTheory.DijkgraafWitten.SimplicialTransport

/-!
# The monodromy of the three-torus along the edges of its triangulation

The covering of the torus `ℝ³ / ℤ³` by `ℝ³`, read modulo `n`, gives a homomorphism from the
fundamental group to `(ℤ / n)³`.  If every vertex of the triangulation by 27 cubes is joined to the
origin by a path that crosses no wall, the value of an edge consists of the walls that it crosses.

* `FurtherTheory.TorusCobordism.exists_monodromy`
-/

open TorusKuhn

noncomputable section

namespace FurtherTheory.TorusCobordism

/-- The vertex next to `v` on the way to the origin: every level that is not zero goes down. -/
def towardsOrigin (v : Fin (3 ^ 3)) : Fin (3 ^ 3) :=
  vertexAt fun j => if level v j = 0 then 0 else level v j - 1

theorem towardsOrigin_towardsOrigin : ∀ v, towardsOrigin (towardsOrigin v) = 0 := by
  decide +kernel

theorem towardsOrigin_lt : ∀ v, v ≠ 0 → towardsOrigin v < v := by
  decide +kernel

theorem crossing_towardsOrigin : ∀ v j, crossing j (towardsOrigin v) v = 0 := by
  decide +kernel

theorem exists_eq_cubeVertex : ∀ v, ∃ S, v = cubeVertex (level (towardsOrigin v)) S := by
  decide +kernel

theorem eq_cubeVertex_empty : ∀ v, towardsOrigin v = cubeVertex (level (towardsOrigin v)) ∅ := by
  decide +kernel

/-- The way to the origin runs along the edges. -/
theorem towardsOrigin_mem (v : Fin (3 ^ 3)) : {towardsOrigin v, v} ∈ (complex 3).faces := by
  obtain ⟨S, hS⟩ := exists_eq_cubeVertex v
  have key : ∀ T, cubeVertex (level (towardsOrigin v)) T ∈ ({towardsOrigin v, v} : Finset _) →
      T = ∅ ∨ T = S := fun T hT => by
    rcases Finset.mem_insert.1 hT with h | h
    · exact .inl (cubeVertex_injective _ (h.trans (eq_cubeVertex_empty v)))
    · exact .inr (cubeVertex_injective _ ((Finset.mem_singleton.1 h).trans hS))
  refine ⟨Finset.insert_nonempty _ _, level (towardsOrigin v), fun k hk => ?_,
    fun T T' hT hT' => ?_⟩
  · rcases Finset.mem_insert.1 hk with h | h
    · exact ⟨∅, h.trans (eq_cubeVertex_empty v)⟩
    · exact ⟨S, (Finset.mem_singleton.1 h).trans hS⟩
  · rcases key T hT with rfl | rfl
    · exact .inl (Finset.empty_subset _)
    · rcases key T' hT' with rfl | rfl
      · exact .inr (Finset.empty_subset _)
      · exact .inl subset_rfl

variable (n : ℕ)

/-- The walls that the edges cross, as a flat colouring. -/
def flatHolonomy : triangulation.FlatColouring (Multiplicative (Fin 3 → ZMod n)) :=
  ⟨fun s => (holonomy n (triangulation.ordEdgeEquiv.symm s))⁻¹, fun s => by
    have h {i j : Fin 3} (hij : i < j) :
        holonomy n (triangulation.ordEdgeEquiv.symm (s.edge i j hij)) =
          .ofAdd fun l => (crossing l (s.vertex i) (s.vertex j) : ZMod n) :=
      congrArg (holonomy n) (triangulation.ordEdgeEquiv.symm_apply_eq.2 (Subtype.ext rfl :
        s.edge i j hij = triangulation.ordEdgeEquiv
          ⟨(s.vertex i, s.vertex j), s.vertex.strictMono hij, (s.edge i j hij).2.1⟩))
    beta_reduce
    rw [← mul_inv, h, h, h, ← ofAdd_add]
    refine congrArg (fun x => (Multiplicative.ofAdd x)⁻¹) (funext fun l => ?_)
    rw [Pi.add_apply, ← Int.cast_add, crossing_add s.2.1 (s.vertex_mem 0) (s.vertex_mem 1)
      (s.vertex_mem 2) (s.vertex.strictMono (by decide)) (s.vertex.strictMono (by decide))]⟩

/-- **The monodromy of the torus.**  A homomorphism from its fundamental group to `(ℤ / n)³` and
paths from the vertices to the origin give every edge the walls that it crosses. -/
theorem exists_monodromy [NeZero n] :
    ∃ (φ : FundamentalGroup.Concat Torus (triangulation.vertex (0 : Fin (3 ^ 3))) →*
        Multiplicative (Fin 3 → ZMod n))
      (δ : ∀ v, Path (triangulation.vertex v) (triangulation.vertex (0 : Fin (3 ^ 3)))),
      ∀ e : triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
        φ (FundamentalGroup.Concat.mk (((δ e.1.1).symm.trans
          (triangulation.edgePath (v := e.1.1) (w := e.1.2) e.2.2)).trans (δ e.1.2))) =
            (holonomy n e)⁻¹ := by
  obtain ⟨ρ, hρ⟩ := exists_edgeValue_eq triangulation (flatHolonomy n)
  have hedge (e : triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge) :
      ρ.toFun (triangulation.edgePath (v := e.1.1) (w := e.1.2) e.2.2) = (holonomy n e)⁻¹ := by
    have h := fun hs => (comap_toHomeomorph_linePath triangulation ρ
      (triangulation.ordEdgeEquiv e) hs).trans (hρ _ 0 1 (by decide))
    obtain ⟨h0, h1⟩ := (triangulation.ordEdgeEquiv e).vertex_eq_of_eq_pair e.2.1 rfl
    have he : (triangulation.ordEdgeEquiv e).edge 0 1 (by decide) = triangulation.ordEdgeEquiv e :=
      Subtype.ext (triangulation.ordEdgeEquiv e).pair_vertex
    rw [h0, h1, he] at h
    refine (h (triangulation.segment_vertex_mem_realization e.2.2)).trans ?_
    exact congrArg (fun e => (holonomy n e)⁻¹) (triangulation.ordEdgeEquiv.symm_apply_apply e)
  have hstep (v : Fin (3 ^ 3)) : ∃ p : Path (triangulation.vertex v)
      (triangulation.vertex (towardsOrigin v)), ρ.toFun p = 1 := by
    by_cases hv : v = 0
    · subst hv
      exact ⟨Path.refl _, ρ.map_refl _⟩
    · let e : triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
        ⟨(towardsOrigin v, v), towardsOrigin_lt v hv, towardsOrigin_mem v⟩
      refine ⟨(triangulation.edgePath (v := e.1.1) (w := e.1.2) e.2.2).symm, ?_⟩
      rw [ρ.toFun_symm, hedge, inv_inv]
      exact congrArg Multiplicative.ofAdd (funext fun j => by
        rw [show crossing j e.1.1 e.1.2 = 0 from crossing_towardsOrigin v j, Int.cast_zero]
        rfl)
  have hδ (v : Fin (3 ^ 3)) : ∃ p : Path (triangulation.vertex v)
      (triangulation.vertex (0 : Fin (3 ^ 3))), ρ.toFun p = 1 := by
    obtain ⟨p, hp⟩ := hstep v
    obtain ⟨q, hq⟩ := hstep (towardsOrigin v)
    refine ⟨(p.trans q).cast rfl
      (congrArg triangulation.vertex (towardsOrigin_towardsOrigin v).symm), ?_⟩
    rw [ρ.map_cast, ρ.map_trans, hp, hq, one_mul]
  choose δ hδ using hδ
  let φ : FundamentalGroup.Concat Torus (triangulation.vertex (0 : Fin (3 ^ 3))) →*
      Multiplicative (Fin 3 → ZMod n) :=
    { toFun := fun a => Quotient.lift ρ.toFun (fun _ _ => ρ.map_homotopic)
        (FundamentalGroup.toPath a.unop)
      map_one' := ρ.map_refl _
      map_mul' := fun a b => by
        obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath a.unop)
        obtain ⟨q, hq⟩ := Quotient.exists_rep (FundamentalGroup.toPath b.unop)
        obtain rfl : FundamentalGroup.Concat.mk p = a := congrArg MulOpposite.op hp
        obtain rfl : FundamentalGroup.Concat.mk q = b := congrArg MulOpposite.op hq
        exact ρ.map_trans p q }
  refine ⟨φ, δ, fun e => ?_⟩
  change ρ.toFun _ = _
  rw [ρ.map_trans, ρ.map_trans, ρ.toFun_symm]
  refine (congrArg₂ (fun a b => a⁻¹ * _ * b) (hδ e.1.1) (hδ e.1.2)).trans ?_
  rw [inv_one, one_mul, mul_one, hedge]

end FurtherTheory.TorusCobordism

end
