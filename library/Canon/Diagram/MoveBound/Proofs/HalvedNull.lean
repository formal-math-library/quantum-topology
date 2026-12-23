/-
Null-homotopic vertex polygons in the exterior of a grid diagram of the trivial knot.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.ExteriorLoop
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Meridian
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.PolygonLoop

/-!
# Polygons of linking number zero

The linking cocycle gives a map of the exterior to the circle, which turns once on a meridian.
For the trivial knot a closed polygon of vertices on which the cocycle sums to zero is therefore
null-homotopic.

## Main results

* `LowDimensionalTopology.GridJoin.nullhomotopic_vertexPolygon`.
-/

open Canon Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n}

/-- The segment between two vertices of a face lies in the exterior. -/
theorem segment_subset_exterior {v w : Fin (exterior G).numVertices}
    (h : ({v, w} : Finset _) ∈ (exterior G).complex.faces) :
    segment ℝ (Pi.single v (1 : ℝ)) (Pi.single w 1) ⊆ (exterior G).geometricComplex.space := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rw [(exterior G).space_geometricComplex]
  exact Set.mem_iUnion₂.2 ⟨_, h, convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ v)
    (single_mem_stdSimplex ℝ w) ha hb hab, fun u hu => by
      simp only [mem_insert, mem_singleton, not_or] at hu
      simp [hu.1, hu.2]⟩

/-- The circle map of the linking cocycle turns on a polygon of vertices by the linking number. -/
theorem circleDegreeHom_vertexPolygon (hn : 3 ≤ n)
    (f : C((exterior G).geometricComplex.space, Circle))
    (hf : ∀ x, f x = cocycleAngle (fun a b => linkValue G a b) x.1)
    {M : ℕ} (hM : 0 < M) {u : ℕ → Fin (exterior G).numVertices} {k : ℤ}
    (hu : (Pi.single (u M) (1 : ℝ) : Fin (exterior G).numVertices → ℝ) = Pi.single (u 0) 1)
    (hu' : ∀ i < M, ({u i, u (i + 1)} : Finset _) ∈ (exterior G).complex.faces)
    (hk : ∑ i ∈ range M, linkValue G (u i) (u (i + 1)) = k) :
    circleDegreeHom f _ (FundamentalGroup.fromPath (.mk
      (polygonPath (q := fun i => (Pi.single (u i) 1 : Fin (exterior G).numVertices → ℝ))
        (Z := (exterior G).geometricComplex.space) hM hu
        fun i hi => segment_subset_exterior (hu' i hi)))) = Multiplicative.ofAdd k := by
  have hd : ∑ i ∈ range M, (linkValue G (u i) (u (i + 1)) : ℝ) = (k : ℝ) := by exact_mod_cast hk
  refine circleDegreeHom_polygonPath
    (q := fun i => (Pi.single (u i) 1 : Fin (exterior G).numVertices → ℝ)) hM hu
    (fun i hi => segment_subset_exterior (hu' i hi)) f
    (cocycleAngle fun a b => linkValue G a b) hf _ ?_ hd
  intro i hi r hr
  have hw : ∀ t ∈ ({({u i, u (i + 1)} : Finset _)} : Finset (Finset _)), ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t,
      linkValue G a c = linkValue G a b + linkValue G b c :=
    fun t ht a ha b hb c hc => linkValue_add hn (mem_singleton.1 ht ▸ hu' i hi) ha hb hc
  have hseg := fun {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) =>
    cocycleAngle_segment hw (mem_singleton_self _) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) hr
  have hone := hseg (r := 0) (Set.left_mem_Icc.2 zero_le_one)
  simp only [sub_zero, one_smul, zero_smul, add_zero, zero_mul, mul_zero, Circle.exp_zero] at hone
  rw [hone, one_mul, hseg hr]

/-- **A polygon of vertices of linking number zero is null-homotopic for the trivial knot.** -/
theorem nullhomotopic_vertexPolygon (hn : 3 ≤ n) (h : G.Presents Knot.unknot.toSphere) {N : ℕ}
    (hN : 0 < N) {v : ℕ → Fin (exterior G).numVertices} (hclosed : v N = v 0)
    (hstep : ∀ i < N, ({v i, v (i + 1)} : Finset _) ∈ (exterior G).complex.faces)
    (h0 : ∑ i ∈ range N, linkValue G (v i) (v (i + 1)) = 0) :
    (polygonPath (q := fun i => (Pi.single (v i) 1 : Fin (exterior G).numVertices → ℝ))
        (Z := (exterior G).geometricComplex.space) hN (congrArg (Pi.single · 1) hclosed)
        fun i hi => segment_subset_exterior (hstep i hi)).circleCurve.Nullhomotopic := by
  classical
  have hF : ContinuousOn (cocycleAngle fun a b => linkValue G a b)
      (⋃ t ∈ ({t | t ∈ (exterior G).complex.faces} : Finset (Finset _)), closedSimplex t) :=
    continuousOn_cocycleAngle
      (fun t ht a ha b hb c hc => linkValue_add hn (mem_filter.1 ht).2 ha hb hc)
      fun t ht => (mem_filter.1 ht).2.1
  have hsub : (exterior G).geometricComplex.space ⊆
      ⋃ t ∈ ({t | t ∈ (exterior G).complex.faces} : Finset (Finset _)), closedSimplex t := by
    intro x hx
    rw [(exterior G).space_geometricComplex] at hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨t, mem_filter.2 ⟨mem_univ t, ht⟩, hxt⟩
  let f : C((exterior G).geometricComplex.space, Circle) := ⟨_, (hF.mono hsub).domRestrict⟩
  obtain ⟨x, -, hx⟩ := exists_meridian (G := G) hn 0
  refine nullhomotopic_circleCurve_exterior hn h f
    (circleDegreeHom_vertexPolygon hn f (fun _ => rfl) (M := 8) (by norm_num)
      (u := fun i => x (Fin.ofNat 8 i)) (k := 1) rfl (fun i _ => ?_) ?_)
    ((circleDegreeHom_vertexPolygon hn f (fun _ => rfl) hN
      (congrArg (Pi.single · 1) hclosed) hstep h0).trans ofAdd_zero)
  · rw [show Fin.ofNat 8 (i + 1) = Fin.ofNat 8 i + 1 by ext; simp [Fin.val_add, Nat.add_mod]]
    exact meridian_edge_mem 0 hx _
  · rw [← sum_meridian_linkValue hn 0 hx,
      ← Fin.sum_univ_eq_sum_range fun i =>
        linkValue G (x (Fin.ofNat 8 i)) (x (Fin.ofNat 8 (i + 1)))]
    refine sum_congr rfl fun i _ => ?_
    congr 2
    all_goals ext; simp

end LowDimensionalTopology.GridJoin
