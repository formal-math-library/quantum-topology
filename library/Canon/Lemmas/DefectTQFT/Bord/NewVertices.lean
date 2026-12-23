/-
Subdivisions of complexes with given new vertices.
-/
import Canon.Lemmas.DefectTQFT.Bord.Map
import Canon.Lemmas.DefectTQFT.Bord.Refinement
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.SimplicialComplex.StellarPoints

/-!
# New vertices

Finitely many points of a labelled complex become vertices in a subdivision that has no other new
vertices.  Where no new point comes near, the simplices and their numbers stay.

## Main results

* `DefectTQFT.StratifiedComplex.exists_iso_card_support`.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The support of a vertex. -/
theorem support_single {P : StratifiedComplex L c} {v : ℕ} (hv : v ∈ P.vertices) :
    P.support (Pi.single v 1) = {v} := by
  ext u
  rw [mem_support, mem_singleton]
  refine ⟨fun hu => by_contra fun huv => hu.2 (Pi.single_eq_of_ne huv _), ?_⟩
  rintro rfl
  exact ⟨mem_vertexFinset.2 hv, by simp⟩

/-- The vertices of the realisation are the points with one coordinate. -/
theorem mem_vertices_realisation {P : StratifiedComplex L c} {x : ℕ → ℝ} (hx : x ∈ P.points) :
    x ∈ P.realisation.vertices ↔ (P.support x).card = 1 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, hs, h⟩ := mem_faces_realisation.1 (show {x} ∈ P.realisation.faces from h)
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
    have hx : Pi.single v 1 = x := mem_singleton.1 (h ▸ mem_image_of_mem _ hv)
    rw [← hx, support_single (mem_vertices_of_mem hs hv), card_singleton]
  · obtain ⟨v, hv⟩ := card_eq_one.1 h
    exact mem_faces_realisation.2 ⟨{v}, hv ▸ hx.2.2.1, by
      rw [image_singleton, ← eq_single_of_support_subset_singleton ⟨x, hx⟩ hv.subset]⟩

/-- The combination of unit vectors that a marking gives. -/
theorem sum_smul_single (r : ℕ → ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    ∑ v ∈ s, w v • (Pi.single (r v) 1 : ℕ → ℝ) = markPoint r s w := funext fun p => by
  simp [markPoint, sum_filter, Finset.sum_apply, Pi.single_apply, eq_comm]

/-- **Finitely many points become vertices** of a subdivision without further new vertices; if none
of them lies in a simplex at a vertex in `E`, except at vertices, these simplices stay. -/
theorem exists_iso_card_support (S : StratifiedComplex L c) {F : Set S.Space} (hF : F.Finite)
    {E : Set ℕ} (hE : E ⊆ S.vertices)
    (hEF : ∀ p ∈ F, ∀ v ∈ E, insert v (S.support p.1) ∈ S.faces → (S.support p.1).card = 1) :
    ∃ (P : StratifiedComplex L c) (e : Iso P S),
      (∀ x, (∃ v ∈ E, x.1 v ≠ 0 ∨ (e.toHomeomorph x).1 v ≠ 0) → (e.toHomeomorph x).1 = x.1) ∧
      ∀ x, (P.support x.1).card = 1 ↔
        (S.support (e.toHomeomorph x).1).card = 1 ∨ e.toHomeomorph x ∈ F := by
  classical
  let δ : ℕ → ℕ → ℝ := fun v => Pi.single v 1
  obtain ⟨K, hK, hKs, hKv, hKf⟩ := Geometry.SimplicialComplex.exists_subdivision_vertices_eq
    (K := S.realisation) (F := Subtype.val '' F) (Z := δ '' E) S.finite_faces_realisation
    (hF.image _) (by
      rw [space_realisation]
      rintro _ ⟨p, -, rfl⟩
      exact p.2) (by
      rintro _ ⟨v, hv, rfl⟩
      exact mem_faces_realisation.2 ⟨{v}, hE hv, image_singleton _ _⟩) (by
      rintro σ hσ _ ⟨v, hv, rfl⟩ hvσ _ ⟨p, hp, rfl⟩ hpσ
      obtain ⟨s, hs, rfl⟩ := mem_faces_realisation.1 hσ
      obtain ⟨w, hw, hwv⟩ := mem_image.1 hvσ
      obtain rfl : w = v := single_injective hwv
      obtain ⟨-, h0, -⟩ := mem_convexHull_single.1 hpσ
      refine (mem_vertices_realisation p.2).2 (hEF p hp w hv (S.isSome_of_subset hs
        (insert_subset hw fun i hi => by_contra fun his => (mem_support.1 hi).2 (h0 i his))
        (insert_nonempty _ _))))
  obtain ⟨R, g, e₀, hg, hRK, hKR, he₀⟩ := exists_iso_of_triangulation S K hK
    (hKs.trans S.space_realisation)
  -- the old vertices keep their numbers
  let r : ℕ → ℕ := fun i => if h : ∃ v ∈ S.vertexFinset, g i = δ v then h.choose
    else S.vertexFinset.sup id + 1 + i
  have hr : ∀ i, ∀ v ∈ S.vertexFinset, g i = δ v → r i = v := fun i v hv h => by
    have h' : ∃ v ∈ S.vertexFinset, g i = δ v := ⟨v, hv, h⟩
    exact (dif_pos h').trans (single_injective (h'.choose_spec.2.symm.trans h))
  have hr' : ∀ i, (r i ∈ S.vertexFinset ∧ g i = δ (r i)) ∨
      r i = S.vertexFinset.sup id + 1 + i := fun i => by
    by_cases h : ∃ v ∈ S.vertexFinset, g i = δ v
    · obtain ⟨v, hv, h⟩ := h
      exact Or.inl (by rw [hr i v hv h]; exact ⟨hv, h⟩)
    · exact Or.inr (dif_neg h)
  have hlt : ∀ i, r i ∈ S.vertexFinset → g i = δ (r i) := fun i hi => by
    refine ((hr' i).resolve_right fun h => ?_).2
    have := le_sup (f := id) hi
    simp only [id] at this
    omega
  have hri : Set.InjOn r R.vertices := fun i hi j hj hij => by
    rcases hr' i with ⟨h, h'⟩ | h
    · exact hg hi hj (h'.trans (hij ▸ (hlt j (hij ▸ h)).symm))
    rcases hr' j with ⟨h', h''⟩ | h'
    · exact hg hi hj ((hlt i (hij ▸ h')).trans (hij ▸ h''.symm))
    · omega
  obtain ⟨e₁, he₁⟩ := exists_iso_map R hri
  -- near the vertices in `E` the two isomorphisms agree
  have key : ∀ y, (∃ v ∈ E, (e₁.toHomeomorph y).1 v ≠ 0) →
      (e₀.toHomeomorph y).1 = (e₁.toHomeomorph y).1 := fun y ⟨v, hv, hy⟩ => by
    rw [he₁] at hy ⊢
    obtain ⟨i, hi, hyi⟩ := exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨hiR, hiv⟩ := mem_filter.1 hi
    have hgi : g i = δ v := hiv ▸ hlt i (hiv ▸ mem_vertexFinset.2 (hE hv))
    obtain ⟨t, ht, hts⟩ := mem_faces_realisation.1 ((hKf _ _ (Set.mem_image_of_mem δ hv)
      (hgi ▸ mem_image_of_mem g (mem_support.2 ⟨hiR, hyi⟩))).1 (hRK _ y.2.2.2.1))
    rw [he₀, evalAt_eq_sum R g y (filter_subset _ _) subset_rfl, ← sum_smul_single,
      ← sum_subset (filter_subset (fun j => y.1 j ≠ 0) R.vertexFinset) fun j hj hj' => by
        rw [not_not.1 fun h => hj' (mem_filter.2 ⟨hj, h⟩), zero_smul]]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨u, hu, huj⟩ := mem_image.1 (hts ▸ mem_image_of_mem g hj)
    rw [hr j u (subset_vertexFinset ht hu) huj.symm, ← huj]
  have hcard : ∀ y, (R.support y.1).card = 1 ↔ (e₀.toHomeomorph y).1 ∈ K.vertices := fun y => by
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨i, hi⟩ := card_eq_one.1 hy
      have hiR : i ∈ R.vertexFinset := (mem_support.1 (hi ▸ mem_singleton_self i)).1
      have h := hRK _ y.2.2.2.1
      rw [hi, image_singleton] at h
      rw [he₀, evalAt_eq_sum R g y (singleton_subset_iff.2 hiR) hi.subset, sum_singleton,
        eq_single_of_support_subset_singleton y hi.subset, Pi.single_eq_same, one_smul]
      exact h
    · obtain ⟨s, hs, hsy⟩ := hKR _ hy
      obtain ⟨i, hi⟩ := nonempty_of_mem_faces hs
      have hiR := mem_vertices_of_mem hs hi
      have h : e₀.toHomeomorph ⟨_, single_mem_points hiR⟩ = e₀.toHomeomorph y := Subtype.ext (by
        rw [he₀, evalAt_eq_sum R g _ (singleton_subset_iff.2 (mem_vertexFinset.2 hiR))
          (support_single hiR).subset, sum_singleton]
        change (Pi.single i 1 : ℕ → ℝ) i • g i = _
        rw [Pi.single_eq_same, one_smul]
        exact mem_singleton.1 (hsy ▸ mem_image_of_mem g hi))
      rw [← e₀.toHomeomorph.injective h, support_single hiR, card_singleton]
  refine ⟨R.map r, e₁.symm.trans e₀, fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := e₁.toHomeomorph.surjective x
    change (∃ v ∈ E, _ ∨ (e₀.toHomeomorph (e₁.toHomeomorph.symm (e₁.toHomeomorph y))).1 v ≠ 0) at hx
    change (e₀.toHomeomorph (e₁.toHomeomorph.symm (e₁.toHomeomorph y))).1 = _
    rw [Homeomorph.symm_apply_apply] at hx ⊢
    obtain ⟨v, hv, hx | hx⟩ := hx
    · exact key y ⟨v, hv, hx⟩
    set z := e₀.toHomeomorph y
    have hvz := (ne_zero_iff_mem_support z v).1 hx
    obtain ⟨s, hs, hst⟩ := hKR _ ((hKf _ _ (Set.mem_image_of_mem δ hv)
      (mem_image_of_mem δ hvz)).2 (mem_faces_realisation.2 ⟨_, z.2.2.2.1, rfl⟩))
    have hsr : s.image r = S.support z.1 := by
      ext u
      rw [mem_image]
      refine ⟨fun ⟨j, hj, hju⟩ => ?_, fun hu => ?_⟩
      · obtain ⟨w, hw, hwj⟩ := mem_image.1 (hst ▸ mem_image_of_mem g hj)
        rwa [← hju, hr j w (mem_support.1 hw).1 hwj.symm]
      · obtain ⟨j, hj, hju⟩ := mem_image.1 (hst.symm ▸ mem_image_of_mem δ hu)
        exact ⟨j, hj, hr j u (mem_support.1 hu).1 hju⟩
    have hz : z.1 ∈ (R.map r).points := mem_points_of_mem_faces (s := S.support z.1)
      (by rw [← hsr, mem_faces, label_map_image hri (subset_vertexFinset hs)]; exact hs) z.2.1
      (fun u hu => eq_zero_of_support_subset z subset_rfl hu)
      (sum_eq_one S z (filter_subset _ _) subset_rfl)
    obtain ⟨y', hy'⟩ := e₁.toHomeomorph.surjective ⟨z.1, hz⟩
    have h := key y' ⟨v, hv, by rwa [hy']⟩
    rw [hy'] at h
    rw [← e₀.toHomeomorph.injective (Subtype.ext h : e₀.toHomeomorph y' = z), hy']
  · obtain ⟨y, rfl⟩ := e₁.toHomeomorph.surjective x
    change _ ↔ (S.support (e₀.toHomeomorph (e₁.toHomeomorph.symm (e₁.toHomeomorph y))).1).card = 1 ∨
      e₀.toHomeomorph (e₁.toHomeomorph.symm (e₁.toHomeomorph y)) ∈ F
    rw [Homeomorph.symm_apply_apply, he₁, support_markPoint hri,
      card_image_of_injOn (hri.mono fun i hi => mem_vertexFinset.1 (mem_support.1 hi).1), hcard y,
      hKv, ← mem_vertices_realisation (e₀.toHomeomorph y).2, Set.mem_union,
      Subtype.val_injective.mem_set_image]

end DefectTQFT.StratifiedComplex

end
