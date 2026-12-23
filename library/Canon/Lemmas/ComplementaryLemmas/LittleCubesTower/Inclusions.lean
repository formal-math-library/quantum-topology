import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Stabilization
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.InertEdges
import Canon.Lemmas.FurtherTheory.GluedHomology.Inclusion

/-!
# The inclusions of the operads of little cubes

The products of little cubes by intervals, as maps of ∞-operads over pointed finite sets, and the
vertices and edges of the ∞-operads of little cubes.

## Main definitions and results

* `ComplementaryLemmas.LittleCubesTower.stabilization_comp_proj`: the products by an interval keep the
  maps of pointed sets.
* `ComplementaryLemmas.LittleCubesTower.incl`: the inclusion of the little `k`-cubes in the little
  `l`-cubes, for `k ≤ l`.
* `ComplementaryLemmas.LittleCubesTower.card_le_one`: the operations of points have at most one input.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open ComplementaryLemmas.LittleCubes (stabilization stabilizationFunctor stabilize stabilizeHom)

noncomputable section

namespace ComplementaryLemmas.LittleCubesTower

variable {k : ℕ}

/-- The product of a morphism by an interval has the same map of pointed sets. -/
theorem index_stabilizeHom {m n : ℕ} (f : CubeFam.Hom k m n) :
    (stabilizeHom f).index = f.index := by
  have h : ∀ s : CubeFam.Slot k n, CubeFam.Slot.index
      (s.map id fun s => ⟨s.1, stabilize s.2⟩ : CubeFam.Slot (k + 1) n) = s.index := by
    rintro (_ | _) <;> rfl
  exact funext fun i => h (f.1 i)

/-- The product by an interval keeps the maps of pointed sets. -/
theorem stabilization_comp_proj (k : ℕ) : stabilization k ≫ proj (k + 1) = proj.{u} k := by
  have h : CoherentNerve.underlying (stabilizationFunctor k) ⋙ CubeFam.indexFunctor (k + 1) =
      CubeFam.indexFunctor k := by
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun m n f => heq_of_eq ?_
    refine Eq.trans ?_ (index_stabilizeHom f)
    refine congrArg CubeFam.Hom.index ?_
    rw [CoherentNerve.underlying_map, CubeFam.homEquiv'_eq]
    exact CubeFam.homEquiv'_symm_eq _
  ext d S
  exact congrArg (fun y => UniverseLift.finPointedIso.hom.app d (ULift.up (nfinHom.app d y)))
    (FurtherTheory.GluedHomology.toNerveApp_comp_enriched (stabilizationFunctor k)
      (CubeFam.isConstantOnEdges_indexFunctor k) (CubeFam.isConstantOnEdges_indexFunctor (k + 1)) h
      d.unop.len S.down)

/-- The inclusions of the operads, as a functor on the natural numbers. -/
def inclFunctor : ℕ ⥤ SSet.{u} :=
  Functor.ofSequence stabilization

/-- The inclusion of the little `k`-cubes in the little `l`-cubes, for `k ≤ l`. -/
def incl {k l : ℕ} (h : k ≤ l) : LittleCubesOperad.lift.{u} k ⟶ LittleCubesOperad.lift l :=
  inclFunctor.map (homOfLE h)

/-- The inclusion in the next operad is the product by an interval. -/
theorem incl_le_succ (k : ℕ) : incl k.le_succ = stabilization.{u} k :=
  Functor.ofSequence_map_homOfLE_succ _ k

/-- The inclusions keep the maps of pointed sets. -/
theorem incl_comp_proj {k l : ℕ} (h : k ≤ l) : incl h ≫ proj l = proj.{u} k := by
  induction l, h using Nat.le_induction with
  | base => exact (congrArg (· ≫ proj k) (inclFunctor.map_id k)).trans (Category.id_comp _)
  | succ l h ih =>
    have h₁ : incl (h.trans l.le_succ) = incl h ≫ stabilization.{u} l :=
      (inclFunctor.map_comp (homOfLE h) (homOfLE l.le_succ)).trans
        (congrArg (incl h ≫ ·) (incl_le_succ l))
    exact (congrArg (· ≫ proj (l + 1)) h₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (incl h ≫ ·) (stabilization_comp_proj l)).trans ih))

/-- The vertex of `⟨n⟩`. -/
def vertex (k n : ℕ) : (LittleCubesOperad.lift.{u} k) _⦋0⦌ :=
  ULift.up (LittleCubesOperad.vertex k n)

/-- The vertex of `⟨n⟩` lies over `⟨n⟩`. -/
theorem proj_vertex (k n : ℕ) : (proj.{u} k).app _ (vertex k n) = finStarVertex n :=
  congrArg (fun x => UniverseLift.finPointedIso.hom.app _ (ULift.up x))
    ((congrArg _ (FoundationalLemmas.LittleCubes.proj_vertex n)).trans (nfinIso_hom_pt n))

/-- Every vertex is one of the vertices of `⟨n⟩`. -/
theorem exists_eq_vertex (x : (LittleCubesOperad.lift.{u} k) _⦋0⦌) : ∃ n, x = vertex k n := by
  obtain ⟨n, hn⟩ := LittleCubesOperad.bijective_vertex.2 x.down
  exact ⟨n, congrArg ULift.up hn.symm⟩

/-- The vertex of `⟨n⟩` in pointed finite sets determines `n`. -/
theorem finStarVertex_injective : Function.Injective finStarVertex.{u} := fun _ _ h =>
  congrArg (fun v : finPointedNerve.{u} _⦋0⦌ => (v.down.obj 0 : ℕ)) h

/-- Every edge is that of a morphism of the category of operators. -/
theorem exists_hom_of_edge (e : (LittleCubesOperad.lift.{u} k) _⦋1⦌) :
    ∃ (m n : ℕ) (f : CubeFam.Hom k m n), e = ULift.up (LittleCubesOperad.edge f) := by
  obtain ⟨m, n, f, hf⟩ := LittleCubesOperad.exists_eq_edge e.down
  exact ⟨m, n, f, congrArg ULift.up hf⟩

/-- The edge of a morphism lies over the edge of its map of pointed sets. -/
theorem proj_edge {m n : ℕ} (f : CubeFam.Hom k m n) :
    (proj.{u} k).app _ (ULift.up (LittleCubesOperad.edge f)) =
      finStarEdge (FinPointed.ofPartial f.index) :=
  congrArg (fun x => UniverseLift.finPointedIso.hom.app _ (ULift.up x))
    ((congrArg (nfinHom.app _) (FoundationalLemmas.LittleCubes.proj_edge f)).trans
      (congrArg ULift.up
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)))

/-- An operation on points has at most one input: the only little cube of dimension `0` is the
whole point. -/
theorem card_le_one (e : (LittleCubesOperad.lift.{u} 0) _⦋1⦌) (he : IsMultimorphism (proj 0) e) :
    (proj.{u} 0).app _ ((LittleCubesOperad.lift 0).δ 1 e) = finStarVertex 0 ∨
      (proj.{u} 0).app _ ((LittleCubesOperad.lift 0).δ 1 e) = finStarVertex 1 := by
  obtain ⟨m, n, f, rfl⟩ := exists_hom_of_edge e
  have h₁ : (LittleCubesOperad.lift.{u} 0).δ 1 (ULift.up (LittleCubesOperad.edge f)) =
    vertex 0 m := congrArg ULift.up (LittleCubesOperad.δ_one_edge f)
  have h₀ : (LittleCubesOperad.lift.{u} 0).δ 0 (ULift.up (LittleCubesOperad.edge f)) =
    vertex 0 n := congrArg ULift.up (LittleCubesOperad.δ_zero_edge f)
  obtain ⟨ha, hn⟩ := he
  rw [h₀, proj_vertex] at hn
  obtain rfl := finStarVertex_injective hn
  replace ha := (congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => FinPointed.IsActive x.down.hom)
    (proj_edge f)).mp ha
  have hf : ∀ i, ∃ c, f.1 i = Sum.inr ⟨0, c⟩ := fun i => by
    rcases hi : f.1 i with _ | ⟨j, c⟩
    · exact (Option.some_ne_none i (ha (some i) (congrArg CubeFam.Slot.index hi))).elim
    · exact ⟨c, by rw [Subsingleton.elim j 0]⟩
  choose c hc using hf
  have hm : Subsingleton (Fin m) := ⟨fun i i' => by
    by_contra hne
    exact Set.disjoint_left.1 (f.2 i i' 0 _ _ hne (hc i) (hc i')) ((c i).shift_mem_image)
      (Subsingleton.elim (c i').shift (c i).shift ▸ (c i').shift_mem_image)⟩
  rw [h₁, proj_vertex]
  have : m ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.2 hm
  interval_cases m
  exacts [.inl rfl, .inr rfl]

end ComplementaryLemmas.LittleCubesTower

end
