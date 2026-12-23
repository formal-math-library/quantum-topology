import Canon.AlgebraicTopology.EquivariantCohomology.Borel.Sanity

universe u
open CategoryTheory Limits MonoidalCategory TopCat Opposite SimplexCategory Simplicial
namespace Action.Sanity.EquivariantBorel
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A point of a simplex has an index of nonzero weight, its weights summing to `1`.

See more: Schwede, Global homotopy theory, Example 4.5.19.
Catalogue: ht-con-borel-equivariant-cohomology. -/
lemma nonempty_support {k : ℕ} (u : stdSimplex ℝ (Fin k)) :
    (Finset.univ.filter fun i => u i ≠ 0).Nonempty := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    have h1 := stdSimplex.sum_eq_one u
    simp [not_exists_not.1 h] at h1
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩

/-- The first index of nonzero weight of a point of a simplex.

See more: Schwede, Global homotopy theory, Example 4.5.19.
Catalogue: ht-con-borel-equivariant-cohomology. -/
noncomputable def firstSupport {k : ℕ} (u : stdSimplex ℝ (Fin k)) : Fin k :=
  (Finset.univ.filter fun i => u i ≠ 0).min' (nonempty_support u)

/-- The weight at the first index of nonzero weight is nonzero.

See more: Schwede, Global homotopy theory, Example 4.5.19.
Catalogue: ht-con-borel-equivariant-cohomology. -/
lemma firstSupport_ne_zero {k : ℕ} (u : stdSimplex ℝ (Fin k)) : u (firstSupport u) ≠ 0 :=
  (Finset.mem_filter.1
    (Finset.min'_mem (Finset.univ.filter fun i => u i ≠ 0) (nonempty_support u))).2

/-- Every index of nonzero weight comes at or after the first one.

See more: Schwede, Global homotopy theory, Example 4.5.19.
Catalogue: ht-con-borel-equivariant-cohomology. -/
lemma firstSupport_le {k : ℕ} (u : stdSimplex ℝ (Fin k)) {a : Fin k} (ha : u a ≠ 0) :
    firstSupport u ≤ a :=
  Finset.min'_le (Finset.univ.filter fun i => u i ≠ 0) a
    (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)

/-- A monotone map `θ` of vertices (the `g` of the statement) carries the first index of nonzero
weight of `u` to that of
the push-forward `θ_* u` (monotonicity is used: the sum of point masses at the vertices, each with
its weight, forgets the order, this does
not).

See more: Schwede, Global homotopy theory, Example 4.5.19.
Catalogue: ht-con-borel-equivariant-cohomology. -/
lemma firstSupport_map {i j : SimplexCategory} (g : i ⟶ j) (u : stdSimplex ℝ (Fin (i.len + 1))) :
    firstSupport (stdSimplex.map g u) = g (firstSupport u) := by
  have hmono : Monotone (g : Fin (i.len + 1) → Fin (j.len + 1)) := g.toOrderHom.monotone
  have hval (b : Fin (j.len + 1)) :
      (stdSimplex.map g u) b = ∑ a ∈ Finset.univ.filter (fun a => g a = b), u a := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine le_antisymm (firstSupport_le _ ?_) ?_
  · rw [hval]
    have hpos : 0 < u (firstSupport u) :=
      lt_of_le_of_ne (stdSimplex.zero_le u _) (firstSupport_ne_zero u).symm
    refine ne_of_gt (lt_of_lt_of_le hpos ?_)
    exact Finset.single_le_sum (f := fun a => u a) (fun a _ => stdSimplex.zero_le u a)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
  · have hb := firstSupport_ne_zero (stdSimplex.map g u)
    rw [hval] at hb
    obtain ⟨a, ha, hua⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    rw [← (Finset.mem_filter.1 ha).2]
    exact hmono (firstSupport_le u hua)

/-- The point `((g₀, …, gₙ), u)` of level `n` of `|[n] ↦ Gⁿ⁺¹|` goes to its first vertex of
nonzero weight `gₖ`, `k` least with `uₖ ≠ 0`.

See more: Schwede, Global homotopy theory, Example 4.5.19.
Catalogue: ht-con-borel-equivariant-cohomology. -/
noncomputable def firstVertexApp (n : SimplexCategory) :
    ((barDiagram G).obj (op n)).obj n → G :=
  fun p => p.1.1 (firstSupport p.2.down)

variable (G) in
/-- The first vertex of nonzero weight `|B(G, G, *)| → G`, `G` with the indiscrete topology.

See more: Schwede, Global homotopy theory, Example 4.5.19.
Catalogue: ht-con-borel-equivariant-cohomology. -/
noncomputable def firstVertex : (barEG G).V ⟶ TopCat.trivial.obj G :=
  coend.desc (F := barDiagram G)
    (fun n => @TopCat.ofHom _ G _ ⊤ (@ContinuousMap.mk _ G _ ⊤ (firstVertexApp n) continuous_top))
    (fun i j g => by
      ext p
      exact congrArg p.1.1 (firstSupport_map g p.2.down).symm)

/-- The first vertex is equivariant: the first vertex of `g · p` is `g` times that of `p`.

See more: Schwede, Global homotopy theory, Example 4.5.19.
Catalogue: ht-con-borel-equivariant-cohomology. -/
lemma firstVertex_ρ (g : G) :
    (barEG G).ρ g ≫ firstVertex G =
      firstVertex G ≫ TopCat.trivial.map (TypeCat.ofHom fun a : G => g * a) := by
  refine coend.hom_ext fun n => ?_
  erw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc]
  ext q
  rfl

/-- The freeness half of the source's description of `EG`.

For every topological group `G`, the model `barEG G = |B(G, G, *)|` that `borelSpace` takes for
`EG` is a free `G`-space: `g · x = x` forces `g = 1`. This includes the source's compact Lie
groups and needs no further hypothesis.

The sum of point masses at the vertices, each with its weight, does not show freeness: for
`g² = 1` the measure `½ δ₁ + ½ δ_g` is `g`-fixed. The first vertex of nonzero weight does show it.
Contractibility, the other half, is not shown here.
See more: Schwede, Global homotopy theory, Example 4.5.19.
Catalogue: ht-con-borel-equivariant-cohomology-sanity-5. -/
theorem barEG_eq_one_of_smul_eq (g : G) (x : (barEG G).V)
    (h : TopCat.Hom.hom ((barEG G).ρ g) x = x) : g = 1 := by
  have h1 : firstVertex G (TopCat.Hom.hom ((barEG G).ρ g) x) =
      TopCat.trivial.map (TypeCat.ofHom fun a : G => g * a) (firstVertex G x) :=
    ConcreteCategory.congr_hom (firstVertex_ρ g) x
  rw [h] at h1
  obtain ⟨v, hv⟩ : ∃ v : G, firstVertex G x = v := ⟨_, rfl⟩
  rw [hv] at h1
  exact mul_eq_right.1 (h1.symm : g * v = v)

/-- Injectivity on `borelSpace` itself. Let `G` be a topological group and `A` a `G`-space. This
includes the source's case of compact Lie `G` and cofibrant `A`.
For a point `e` of `EG`, the map `a ↦ [e, a]` into `borelSpace G A = EG ×_G A` is injective.
The same holds for the source's `EG`, which the source takes to be free.

With a one-point space in place of `EG` the map is `A → A/G`. That map is not injective once `G`
moves a point of `A`.
See more: Schwede, Global homotopy theory, Example 4.5.19.
Catalogue: ht-con-borel-equivariant-cohomology-sanity-6. -/
theorem borelSpace_mk_injective (A : Action TopCat.{u} G) (e : (barEG G).V) :
    Function.Injective fun a : A.V =>
      (Quot.mk _ ((e, a) : (barEG G ⊗ A).V) : (borelSpace G).obj A) := by
  intro a a' h
  change (Quot.mk _ ((e, a) : (barEG G ⊗ A).V) : orbitSpace.obj (barEG G ⊗ A)) =
    Quot.mk _ ((e, a') : (barEG G ⊗ A).V) at h
  have hr : Equivalence fun x y : (barEG G ⊗ A).V =>
      ∃ g : G, ((barEG G ⊗ A).ρ g).hom x = y := by
    refine ⟨fun x => ⟨1, by rw [(barEG G ⊗ A).ρ.map_one]; rfl⟩, fun ⟨g, hg⟩ => ⟨g⁻¹, ?_⟩,
      fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, ?_⟩⟩
    · rw [← hg]
      change ((barEG G ⊗ A).ρ g⁻¹ * (barEG G ⊗ A).ρ g).hom _ = _
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    · rw [← hg', ← hg, map_mul]; rfl
  obtain ⟨g, hg⟩ := hr.eqvGen_iff.1 (Quot.eqvGen_exact h)
  have h1 : ((barEG G).ρ g).hom e = e := congrArg Prod.fst hg
  have h2 : (A.ρ g).hom a = a' := congrArg Prod.snd hg
  obtain rfl := barEG_eq_one_of_smul_eq g e h1
  rw [← h2, A.ρ.map_one]
  rfl

end Action.Sanity.EquivariantBorel
