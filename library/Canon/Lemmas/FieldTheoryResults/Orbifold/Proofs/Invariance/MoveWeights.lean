/-
Weightings and vertices on the two sides of a bistellar move.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.PatternChain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.MoveHomeomorph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.ValueCongr
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedBall

/-!
# Weights along a bistellar move

A move changes only the simplices that contain the exchanged faces; those in the open star are
inside.  So balanced exponents on the two stars, with the same exponents off them, turn a
weighting of one side into one of the other, and a move of two or three tetrahedra keeps the
weights of the vertices.

## Main results

* `FieldTheoryResults.Orbifold.boundaryWeight_of_star`: the faces in the open star have weight `2`.
* `FieldTheoryResults.Orbifold.isWeighting_exchange`: balanced exponents keep weightings.
* `FieldTheoryResults.Orbifold.vertexFactor_exchange`: the vertices keep their weights.
-/

open Function Set
open CategoryTheory MonoidalCategory DefectTQFT
open DefectTQFT.Away (InFaces)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  {p q : NamedTriangulation W ℕ} {A₀ Q : Finset ℕ}

/-- A simplex that contains a face whose open star is inside has weight `2`. -/
theorem boundaryWeight_of_star {A : Finset ℕ} {d : ℕ}
    (hbd : ∀ z, (∀ a ∈ A, p.coord z a ≠ 0) →
      p.T.toHomeomorph z ∉ (𝓡∂ (2 + 1)).boundary W)
    (e : p.T.Simplex d) (he : A ⊆ e.1.image p.name) : boundaryWeight p.T e.1 = 2 := by
  classical
  let y : stdSimplex ℝ (Fin (d + 1)) :=
    ⟨fun _ => 1 / (d + 1), fun _ => by positivity, by simp; field_simp⟩
  have hmem : ∀ i, e.vertex i ∈ e.1 := fun i => Finset.orderEmbOfFin_mem e.1 e.2.2 i
  let z : p.T.complex.stdRealization :=
    ⟨stdSimplex.map e.vertex y, p.T.complex.map_mem_realization e.vertex e.2.1 hmem y⟩
  refine if_neg fun h => hbd z (fun a ha => ?_)
    (h z (AbstractSimplicialComplex.map_mem_closedFace e.vertex hmem y))
  have ha' := he ha
  rw [← p.image_name_vertex] at ha'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha'
  rw [Function.comp_apply, p.coord_name]
  show (stdSimplex.map e.vertex y : Fin p.T.numVertices → ℝ) (e.vertex i) ≠ 0
  rw [TriangulationB.Simplex.map_apply_vertex]
  exact ne_of_gt (show (0 : ℝ) < 1 / (d + 1) by positivity)

/-- **Balanced exponents keep weightings.** -/
theorem isWeighting_exchange (hex : p.IsExchangeOf q A₀ Q)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
    (hbd : ∀ z, (∀ a ∈ A₀, p.coord z a ≠ 0) →
      p.T.toHomeomorph z ∉ (𝓡∂ (2 + 1)).boundary W)
    {v : Fin 5 ↪ ℕ} (hv : A₀ ∪ Q = Finset.univ.map v) {P : Finset (Fin 5)} (hP : P.map v = Q)
    {m : Fin 5 → Fin 4 → Fin 4 → ℕ} (hm : IsBalanced P m)
    {κ : Type*} [Fintype κ] {c c' : ℕ} {miss : Fin c ↪ Fin 5} {miss' : Fin c' ↪ Fin 5}
    (hmiss : range miss = (P : Set (Fin 5))) (hmiss' : range miss' = (P : Set (Fin 5))ᶜ)
    {sp : Fin c → p.T.Simplex 3} {sq : Fin c' → q.T.Simplex 3}
    {far : κ → p.T.Simplex 3} {far' : κ → q.T.Simplex 3}
    (hsp : ∀ t, p.name ∘ (sp t).vertex = v ∘ (miss t).succAbove)
    (hsq : ∀ t, q.name ∘ (sq t).vertex = v ∘ (miss' t).succAbove)
    (hfarQ : ∀ x, ¬Q ⊆ (far' x).1.image q.name)
    (hfar : ∀ x, q.name ∘ (far' x).vertex = p.name ∘ (far x).vertex)
    (hbp : Bijective (Sum.elim sp far)) (hbq : Bijective (Sum.elim sq far'))
    {w : p.T.Simplex 3 → Fin 4 → Fin 4 → ℕ} (hw : IsWeighting p.T w)
    {w' : q.T.Simplex 3 → Fin 4 → Fin 4 → ℕ} (hwp : ∀ t, w (sp t) = m (miss t))
    (hwq : ∀ t, w' (sq t) = m (miss' t)) (hwfar : ∀ x, w' (far' x) = w (far x)) :
    IsWeighting q.T w' := by
  classical
  intro e'
  have hK := p.isFiniteComplex_faces
  have hcard := (hadm 4 rfl).1
  have hPc : Pᶜ.map v = A₀ := by
    ext a
    simp only [Finset.mem_map, Finset.mem_compl]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_union.1 (hv ▸ Finset.mem_map_of_mem v (Finset.mem_univ i))).resolve_right
        fun h => hi ((Finset.mem_map' v).1 (hP.symm ▸ h))
    · intro ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hv ▸ Finset.mem_union_left Q ha)
      exact ⟨i, fun hi => Finset.disjoint_left.1 hex.exchange.disjoint ha
        (hP ▸ Finset.mem_map_of_mem v hi), rfl⟩
  have hmiss'' : range miss' = ((Pᶜ : Finset (Fin 5)) : Set (Fin 5)) := by
    rw [hmiss', Finset.coe_compl]
  have hsumq : ∑ s, edgeShare q.T w' e'.1 s =
      ∑ t, edgeShare q.T w' e'.1 (sq t) + ∑ x, edgeShare q.T w' e'.1 (far' x) :=
    (hbq.sum_comp (fun s => edgeShare q.T w' e'.1 s)).symm.trans (Fintype.sum_sum_type _)
  rw [hsumq]
  have hplaces : e'.1.image q.name ⊆ Finset.univ.map v →
      ∃ x y, x < y ∧ e'.1.image q.name = {v x, v y} := fun hsub => by
    obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.1
      ((Finset.card_image_of_injective e'.1 q.name.injective).trans e'.2.2)
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 (hsub (hab'.symm ▸ Finset.mem_insert_self a _))
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1
      (hsub (hab'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    rcases lt_trichotomy x y with h | rfl | h
    · exact ⟨x, y, h, hab'⟩
    · exact absurd rfl hab
    · exact ⟨y, x, h, hab'.trans (Finset.pair_comm _ _)⟩
  have hpair : ∀ {R : Finset (Fin 5)} {x y : Fin 5}, R ⊆ {x, y} ↔ R.map v ⊆ {v x, v y} := by
    intro R x y
    rw [show ({v x, v y} : Finset ℕ) = ({x, y} : Finset (Fin 5)).map v by simp,
      Finset.map_subset_map]
  by_cases hQe : Q ⊆ e'.1.image q.name
  · -- the new inner edge
    have hadmq : Pachner.IsAdmissible (some 4) q.faces Q A₀ := fun d hd =>
      ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h1 h2 hm => (hadm d hd).2 w h2 h1
        ((hex.exchange.union_mem_exchange_iff_of_disjoint hK h2 h1).1 (hex.faces_eq ▸ hm))⟩
    obtain ⟨x, y, hxy, hxy'⟩ := hplaces ((Away.subset_union_of_mem_star q.isFiniteComplex_faces
      hadmq (q.image_name_mem_faces e') hQe).trans (by rw [Finset.union_comm, hv]))
    rw [boundaryWeight_of_star (fun z hz => hex.notMem_of_star hbd z hz) e' hQe,
      sum_edgeShare_star hmiss'' hsq hwq hxy hxy',
      Finset.sum_eq_zero fun x _ => edgeShare_eq_zero w' fun h =>
        hfarQ x (hQe.trans (Finset.image_subset_image h))]
    have h := hm x y hxy
    have hin : P ⊆ {x, y} := hpair.2 (by rw [hP, ← hxy']; exact hQe)
    rw [innerWeight, if_neg fun h' => ?_, innerWeight, if_pos hin, sideShare_eq_zero m hin] at h
    · omega
    · have := (Finset.card_le_card (Finset.union_subset hin h')).trans Finset.card_le_two
      simp at this
  · -- a common edge
    obtain ⟨e, hn, -⟩ := hex.exists_simplex_eq e' hQe
    have himage : e'.1.image q.name = e.1.image p.name := by
      rw [← q.image_name_vertex, hn, p.image_name_vertex]
    have hAe : ¬A₀ ⊆ e.1.image p.name :=
      himage ▸ (hex.mem_faces_of_not_subset (q.image_name_mem_faces e') hQe).2
    rw [boundaryWeight_congr hex.coincide e.2.1 e'.2.1 himage, ← hw e]
    have hsump : ∑ s, edgeShare p.T w e.1 s =
        ∑ t, edgeShare p.T w e.1 (sp t) + ∑ x, edgeShare p.T w e.1 (far x) :=
      (hbp.sum_comp (fun s => edgeShare p.T w e.1 s)).symm.trans (Fintype.sum_sum_type _)
    rw [hsump]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun x _ =>
      edgeShare_congr (hfar x) (fun a b _ => congrFun (congrFun (hwfar x) a) b) himage)
    by_cases hsub : e'.1.image q.name ⊆ Finset.univ.map v
    · obtain ⟨x, y, hxy, hxy'⟩ := hplaces hsub
      rw [sum_edgeShare_star hmiss'' hsq hwq hxy hxy',
        sum_edgeShare_star hmiss hsp hwp hxy (himage.symm.trans hxy')]
      have h := hm x y hxy
      rw [innerWeight, if_neg fun h' => hAe ?_, innerWeight, if_neg fun h' => hQe ?_] at h
      · exact h
      all_goals first
        | (rw [← himage, hxy', ← hPc]; exact hpair.1 h')
        | (rw [hxy', ← hP]; exact hpair.1 h')
    · rw [Finset.sum_eq_zero fun t _ => edgeShare_eq_zero_of_star (hsq t) hsub,
        Finset.sum_eq_zero fun t _ => edgeShare_eq_zero_of_star (hsp t) (himage ▸ hsub)]

/-- **A move of two or three tetrahedra keeps the weights of the vertices.** -/
theorem vertexFactor_exchange {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {k : Type v} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    {D : SpecialOrbifoldDatum k θ} (hex : p.IsExchangeOf q A₀ Q) (hA2 : 1 < A₀.card)
    (hQ2 : 1 < Q.card) : vertexFactor D q.T = vertexFactor D p.T := by
  classical
  refine congrArg (fun n : ℕ => ((D.phi ^ n : kˣ) : k)) ?_
  refine sum_vertices_congr _ _ (fun i => ?_) (fun j => ?_) fun i j e =>
    boundaryWeight_congr hex.coincide (p.T.singleton_mem i) (q.T.singleton_mem j) (by simp [e])
  · refine NamedTriangulation.singleton_mem_faces_iff.1 ?_
    rw [hex.faces_eq]
    exact ⟨fun h => by simpa using (Finset.card_le_card h).trans_lt' hA2,
      Or.inl (NamedTriangulation.singleton_mem_faces_iff.2 ⟨i, rfl⟩)⟩
  · obtain ⟨i, hi⟩ := NamedTriangulation.singleton_mem_faces_iff.1
      (hex.mem_faces_of_not_subset (NamedTriangulation.singleton_mem_faces_iff.2 ⟨j, rfl⟩)
        fun h => by simpa using (Finset.card_le_card h).trans_lt' hQ2).1
    exact ⟨i, hi.symm⟩

end FieldTheoryResults.Orbifold

end
