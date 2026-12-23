/-
The star of an exchange as a copy of a model ball on five vertices.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Named
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.FiveCoordinates
import Canon.Lemmas.SimplicialComplex.Pachner.Chains
import Canon.Triangulation.Simplex

/-!
# The star of an exchange

The tetrahedra that contain the face of a bistellar move are those of a model ball on five
vertices, named in their order, and form an embedded copy of the ball; the other tetrahedra make
the far part, which meets the copy in the frontier only.

## Main definitions

* `DefectTQFT.NamedTriangulation.farPart`: the union of the tetrahedra that do not contain a face.

## Main results

* `DefectTQFT.NamedTriangulation.exists_star_simplices`: the tetrahedra of the star.
* `DefectTQFT.NamedTriangulation.exists_star_embedding`: the copy of the ball.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.NamedTriangulation

variable {W : Type} [TopologicalSpace W] {V : Type*} (p : NamedTriangulation W V)

/-- The coordinates of a point of a simplex. -/
theorem coord_of_toSingular_eq {d : ℕ} {s : p.T.Simplex d} {y : stdSimplex ℝ (Fin (d + 1))}
    {z : p.T.complex.stdRealization} (hz : p.T.toHomeomorph z = s.toSingular y) :
    p.coord z = extend (p.name ∘ s.vertex) y 0 := by
  have hzy : (z : Fin p.T.numVertices → ℝ) = stdSimplex.map s.vertex y :=
    congrArg Subtype.val (p.T.toHomeomorph.injective hz)
  funext w
  by_cases hw : ∃ i, p.name (s.vertex i) = w
  · obtain ⟨i, rfl⟩ := hw
    rw [p.coord_name, hzy, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Eq.trans ?_ ((p.name.injective.comp s.vertex.injective).extend_apply y 0 i).symm
    exact Finset.sum_eq_single i (fun j hj hne => absurd
      (s.vertex.injective (Finset.mem_filter.1 hj).2) hne)
      fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)).elim
  · rw [Function.extend_apply' (f := p.name ∘ s.vertex) _ _ _ hw]
    by_cases hw' : ∃ i, p.name i = w
    · obtain ⟨i, rfl⟩ := hw'
      rw [p.coord_name, hzy, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_zero fun j hj => absurd ⟨j, congrArg p.name (Finset.mem_filter.1 hj).2⟩ hw
    · exact Function.extend_apply' _ _ _ hw'

/-- Simplices with the same names of their vertices are one singular simplex in triangulations
that coincide. -/
theorem toSingular_eq_of_names {q : NamedTriangulation W V} (h : Coincide p q) {d : ℕ}
    {s : p.T.Simplex d} {s' : q.T.Simplex d} (hs : p.name ∘ s.vertex = q.name ∘ s'.vertex) :
    s.toSingular = s'.toSingular := by
  ext y
  obtain ⟨z, hz⟩ := p.T.toHomeomorph.surjective (s.toSingular y)
  obtain ⟨z', hz'⟩ := q.T.toHomeomorph.surjective (s'.toSingular y)
  rw [← hz, ← hz']
  exact h z z' (by rw [p.coord_of_toSingular_eq hz, q.coord_of_toSingular_eq hz', hs])

/-- Points with non-zero coordinates at the names of a set lie only in simplices with these
names. -/
theorem subset_image_of_coord_ne_zero [DecidableEq V] {d : ℕ} {s : p.T.Simplex d}
    {y : stdSimplex ℝ (Fin (d + 1))} {z : p.T.complex.stdRealization}
    (hz : p.T.toHomeomorph z = s.toSingular y) {A : Finset V} (hA : ∀ a ∈ A, p.coord z a ≠ 0) :
    A ⊆ s.1.image p.name := fun a ha => by
  by_contra hn
  refine hA a ha ?_
  rw [p.coord_of_toSingular_eq hz]
  exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
    hn (Finset.mem_image.2 ⟨s.vertex i, Finset.orderEmbOfFin_mem _ _ _, hi⟩)

/-- The union of the tetrahedra that do not contain the vertices named in `A`. -/
def farPart [DecidableEq V] (A : Finset V) : Set W :=
  ⋃ s ∈ {s : p.T.Simplex 3 | ¬A ⊆ s.1.image p.name}, range s.toSingular

theorem isClosed_farPart [T2Space W] [DecidableEq V] (A : Finset V) : IsClosed (p.farPart A) :=
  (toFinite _).isClosed_biUnion fun s _ => (isCompact_range s.toSingular.continuous).isClosed

theorem mem_farPart [DecidableEq V] {A : Finset V} {x : W} :
    x ∈ p.farPart A ↔ ∃ s : p.T.Simplex 3, ¬A ⊆ s.1.image p.name ∧ x ∈ range s.toSingular := by
  simp [farPart]

variable {v : Fin 5 ↪ V} {m : ℕ} {missing : Fin m ↪ Fin 5}

/-- The coordinates on five names of a point in five coordinates. -/
theorem extend_comp_succAbove (l : Fin 5) (y : stdSimplex ℝ (Fin 4)) :
    extend (v ∘ l.succAbove) (y : Fin 4 → ℝ) 0 =
      extend v (ModelBall.point l y : Fin 5 → ℝ) 0 := by
  funext w
  by_cases hw : ∃ a, v a = w
  · obtain ⟨a, rfl⟩ := hw
    rw [v.injective.extend_apply]
    rcases Fin.eq_self_or_eq_succAbove l a with rfl | ⟨j, rfl⟩
    · rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => Fin.succAbove_ne _ _ (v.injective hj)]
      simp only [ModelBall.point, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Pi.zero_apply]
      exact (Finset.sum_eq_zero fun j hj =>
        absurd (Finset.mem_filter.1 hj).2 (Fin.succAbove_ne _ _)).symm
    · refine Eq.trans ((v.injective.comp Fin.succAbove_right_injective).extend_apply _ _ j) ?_
      simp only [ModelBall.point, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact (Finset.sum_eq_single j (fun i hi hne => absurd
        (Fin.succAbove_right_injective (Finset.mem_filter.1 hi).2) hne)
        fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩)).elim).symm
  · rw [Function.extend_apply' _ _ _ hw, Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hw ⟨_, hj⟩]

/-- The coordinates of a point of a tetrahedron of the star. -/
theorem coord_star {s : Fin m → p.T.Simplex 3}
    (hs : ∀ t, p.name ∘ (s t).vertex = v ∘ (missing t).succAbove) {t : Fin m}
    {y : stdSimplex ℝ (Fin 4)} {z : p.T.complex.stdRealization}
    (hz : p.T.toHomeomorph z = (s t).toSingular y) :
    p.coord z = extend v (ModelBall.point (missing t) y : Fin 5 → ℝ) 0 := by
  rw [p.coord_of_toSingular_eq hz, hs, extend_comp_succAbove]

variable [DecidableEq V] {A Q : Finset V}

/-- **The tetrahedra of the star of an exchange.**  When the five vertices are named in their
order, the faces of the five without one vertex of the second face are tetrahedra. -/
theorem exists_star_simplices (hex : Pachner.IsExchange p.faces A Q)
    (hv : A ∪ Q = Finset.univ.map v) (hQ : ∀ l, l ∈ range missing ↔ v l ∈ Q)
    (hord : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j) :
    ∃ s : Fin m → p.T.Simplex 3, ∀ t, p.name ∘ (s t).vertex = v ∘ (missing t).succAbove := by
  have hmem : ∀ t, (Finset.univ.erase (missing t)).map v ∈ p.faces := by
    intro t
    have hl : v (missing t) ∈ Q := (hQ _).1 ⟨t, rfl⟩
    have hlA : v (missing t) ∉ A := fun h => Finset.disjoint_left.1 hex.disjoint h hl
    have e : (Finset.univ.erase (missing t)).map v = A ∪ Q.erase (v (missing t)) := by
      rw [Finset.map_erase, ← hv, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hlA]
    rw [e]
    refine hex.union_mem _ (hex.disjoint.mono_right (Finset.erase_subset _ _))
      (fun h => (Finset.mem_erase.1 (h hl)).1 rfl) ?_
    rw [Finset.sdiff_eq_empty_iff_subset.2 (Finset.erase_subset _ _), Finset.union_empty]
    exact hex.mem
  choose r hr hre using fun t => hmem t
  have hcard : ∀ t, (r t).card = 3 + 1 := fun t => by
    have := congrArg Finset.card (hre t)
    rw [Finset.card_image_of_injective _ p.name.injective, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ _)] at this
    simpa using this
  have hface : ∀ t, r t ∈ p.T.complex.faces := fun t => (hr t).resolve_left fun h => by
    have := hcard t
    simp [h] at this
  refine ⟨fun t => ⟨r t, hface t, hcard t⟩, fun t => ?_⟩
  have hpre : ∀ j, ∃ i ∈ r t, p.name i = v ((missing t).succAbove j) := fun j => by
    have h := Finset.mem_map_of_mem v (Finset.mem_erase.2
      ⟨Fin.succAbove_ne (missing t) j, Finset.mem_univ _⟩)
    rw [← hre t] at h
    exact Finset.mem_image.1 h
  choose f hf hfe using hpre
  have := Finset.orderEmbOfFin_unique (h := hcard t) hf fun i j hij =>
    hord _ _ _ _ (hfe i) (hfe j) (Fin.strictMono_succAbove _ hij)
  funext j
  exact (congrArg p.name (congrFun this j).symm).trans (hfe j)

/-- Tetrahedra that contain the first face of a bistellar move are those of the star. -/
theorem exists_eq_star (hadm : Pachner.IsAdmissible (some 4) p.faces A Q)
    (hv : A ∪ Q = Finset.univ.map v) (hQ : ∀ l, l ∈ range missing ↔ v l ∈ Q)
    {s : Fin m → p.T.Simplex 3} (hs : ∀ t, p.name ∘ (s t).vertex = v ∘ (missing t).succAbove)
    {r : p.T.Simplex 3} (hA : A ⊆ r.1.image p.name) : ∃ t, s t = r := by
  have hr : r.1.image p.name ∈ p.faces := ⟨r.1, Or.inr r.2.1, rfl⟩
  have hw := (hadm 4 rfl).2 ((r.1.image p.name) \ (A ∪ Q))
    (Finset.disjoint_sdiff.mono_left Finset.subset_union_left)
    (Finset.disjoint_sdiff.mono_left Finset.subset_union_right)
    (p.isFiniteComplex_faces.mem_of_subset hr (Finset.union_subset hA Finset.sdiff_subset))
  rw [Finset.sdiff_eq_empty_iff_subset, hv] at hw
  obtain ⟨u, hu, hru⟩ := Finset.subset_map_iff.1 hw
  have hucard : u.card = 4 := by
    have := congrArg Finset.card hru
    rw [Finset.card_image_of_injective _ p.name.injective, Finset.card_map] at this
    omega
  obtain ⟨l, hl⟩ : ∃ l, l ∉ u := by
    by_contra hne
    push Not at hne
    simp [Finset.eq_univ_of_forall hne] at hucard
  have hue : u = Finset.univ.erase l := Finset.eq_of_subset_of_card_le
    (fun a ha => Finset.mem_erase.2 ⟨fun e => hl (e ▸ ha), Finset.mem_univ _⟩)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), hucard]; simp)
  have hlA : v l ∉ A := fun h => hl (by
    obtain ⟨a, ha, e⟩ := Finset.mem_map.1 (hru ▸ hA h)
    exact v.injective e ▸ ha)
  have hlQ : v l ∈ Q := (Finset.mem_union.1 (hv.symm ▸ Finset.mem_map_of_mem v
    (Finset.mem_univ l))).resolve_left hlA
  obtain ⟨t, rfl⟩ := (hQ l).2 hlQ
  refine ⟨t, Subtype.ext (Finset.image_injective p.name.injective ?_)⟩
  show (s t).1.image p.name = r.1.image p.name
  rw [hru, hue, ← Finset.image_orderEmbOfFin_univ (s t).1 (s t).2.2, Finset.image_image,
    show p.name ∘ (s t).1.orderEmbOfFin (s t).2.2 = v ∘ (missing t).succAbove from hs t,
    ← Finset.image_image, Fin.image_succAbove_univ, Finset.compl_singleton, Finset.map_eq_image]

section Ball

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {n : ℕ} {M : ModelBall C ι n} {miss : ∀ i, Fin (M.system i).card ↪ Fin 5}
  (hM : M.FiveCoordinates miss) (i : ι)

include hM in
/-- **The star of an exchange is a copy of the ball.**  With a tetrahedron of the model for each
of the star, the ball embeds, covers with the far part everything, and meets the far part and
keeps zero coordinates at the face of the move in the frontier only. -/
theorem exists_star_embedding {s : Fin (M.system i).card → p.T.Simplex 3}
    (hs : ∀ t, p.name ∘ (s t).vertex = v ∘ (miss i t).succAbove)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A Q) (hv : A ∪ Q = Finset.univ.map v)
    (hQ : ∀ l, l ∈ range (miss i) ↔ v l ∈ Q) (hdisj : Disjoint A Q)
    (hsurj : ∀ x, ∃ (r : p.T.Simplex 3) (y : stdSimplex ℝ (Fin 4)), r.toSingular y = x) :
    ∃ E : C(M.space, W), Injective E ∧
      (∀ t y, E ((M.system i).cell t y) = (s t).toSingular y) ∧
      range E ∪ p.farPart A = univ ∧
      ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∉ frontier M.space → E x ∉ p.farPart A ∧
        ∀ z, p.T.toHomeomorph z = E x → ∀ a ∈ A, p.coord z a ≠ 0 := by
  have hcoord : ∀ t y z, p.T.toHomeomorph z = (s t).toSingular y →
      p.coord z = extend v (ModelBall.point (miss i t) y : Fin 5 → ℝ) 0 :=
    fun t y z hz => p.coord_star hs hz
  obtain ⟨E, hE, hcell⟩ := hM.exists_embedding i (fun t => (s t).toSingular) fun t t' y y' => by
    obtain ⟨z, hz⟩ := p.T.toHomeomorph.surjective ((s t).toSingular y)
    obtain ⟨z', hz'⟩ := p.T.toHomeomorph.surjective ((s t').toSingular y')
    rw [← hz, ← hz', p.T.toHomeomorph.injective.eq_iff, ← p.coord_injective.eq_iff,
      hcoord t y z hz, hcoord t' y' z' hz']
    exact ⟨fun e => Subtype.ext (funext fun a => by
      have h := congrFun e (v a)
      rwa [v.injective.extend_apply, v.injective.extend_apply] at h), fun e => by rw [e]⟩
  refine ⟨E, hE, hcell, eq_univ_of_forall fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨r, y, rfl⟩ := hsurj x
    by_cases hA : A ⊆ r.1.image p.name
    · obtain ⟨t, rfl⟩ := p.exists_eq_star hadm hv hQ hs hA
      exact Or.inl ⟨_, hcell t y⟩
    · exact Or.inr ((p.mem_farPart).2 ⟨r, hA, y, rfl⟩)
  obtain ⟨t, y, rfl⟩ := (M.system i).cell_surjective x
  have hne : ∀ z, p.T.toHomeomorph z = E ((M.system i).cell t y) → ∀ a ∈ A, p.coord z a ≠ 0 := by
    intro z hz a ha h0
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 (hv ▸ Finset.mem_union_left Q ha)
    rw [hcoord t y z (hz.trans (hcell t y)), v.injective.extend_apply] at h0
    exact hx ((hM.mem_frontier_iff i t y).2
      ⟨l, fun hl => Finset.disjoint_left.1 hdisj ha ((hQ l).1 hl), h0⟩)
  refine ⟨fun hfar => ?_, hne⟩
  obtain ⟨r, hr, y', hy'⟩ := (p.mem_farPart).1 hfar
  obtain ⟨z, hz⟩ := p.T.toHomeomorph.surjective (E ((M.system i).cell t y))
  exact hr (p.subset_image_of_coord_ne_zero (hz.trans hy'.symm) (hne z hz))

end Ball

end DefectTQFT.NamedTriangulation

end
