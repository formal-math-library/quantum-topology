/-
Subdivisions for which a homeomorphism of bordisms takes vertices to vertices.
-/
import Canon.Lemmas.DefectTQFT.Bord.Framed
import Canon.Lemmas.DefectTQFT.Bord.LinearStars

/-!
# Subdivisions framed by a homeomorphism

A homeomorphism of two bordisms that keeps the labels and is linear near the ends takes, after
subdivisions away from the ends, the vertices to vertices and the edges of index one to edges.

## Main results

* `DefectTQFT.StratifiedComplex.support_apply_eq_image_of_edge`: the edges.
* `DefectTQFT.DefectBordism.exists_isFramed`: the subdivisions.
-/

open Finset Topology
open scoped unitInterval

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L 0}

/-- A homeomorphism that keeps the labels and takes vertices to vertices takes the edges of index
one to edges. -/
theorem support_apply_eq_image_of_edge {h : P.Space ≃ₜ Q.Space}
    (hl : ∀ x, Q.labelAt (h x) = P.labelAt x)
    (hv : ∀ x, (Q.support (h x).1).card = 1 → (P.support x.1).card = 1) {κ : ℕ → ℕ}
    (hκ : ∀ x v, x.1 = Pi.single v 1 → (h x).1 = Pi.single (κ v) 1) {x : P.Space}
    (hx : (P.support x.1).card = 2) {y} (hy : P.labelAt x = some y) (hy1 : (y.1 : ℕ) = 1) :
    Q.support (h x).1 = (P.support x.1).image κ := by
  have hsP : ∀ a ∈ P.support x.1, a ∈ P.vertices := fun a ha => mem_vertices_of_mem x.2.2.2.1 ha
  have hcard : ∀ z : P.Space, P.support z.1 = P.support x.1 → (Q.support (h z).1).card = 2 :=
    fun z hz => by
      have h1 : Q.label (Q.support (h z).1) = some y := by
        rw [← hy, labelAt, ← hz]
        exact hl z
      have h2 := Q.card_le h1
      have h3 := (nonempty_of_mem_faces (h z).2.2.2.1).card_pos
      have h4 := fun h => hz ▸ hv z h
      omega
  have key : ∀ a ∈ P.support x.1, κ a ∈ Q.support (h x).1 := fun a ha => by
    have hf : insert a (P.support x.1) ∈ P.faces := by rw [insert_eq_of_mem ha]; exact x.2.2.2.1
    let γ := segmentTo hf
    have hγ : Continuous fun r => h (γ r) := h.continuous.comp (continuous_segmentTo hf)
    have hs : ∀ r ∈ Set.Ioi (0 : I), P.support (γ r).1 = P.support x.1 := fun r hr => by
      have hr' : 0 < (r : ℝ) := hr
      ext u
      rw [← ne_zero_iff_mem_support (γ r), ← ne_zero_iff_mem_support x]
      change ray a r x.1 u ≠ 0 ↔ _
      rcases eq_or_ne u a with rfl | hu
      · have hxu := (ne_zero_iff_mem_support x u).2 ha
        have h1 := mul_pos hr' ((x.2.1 u).lt_of_ne' hxu)
        refine ⟨fun _ => hxu, fun _ => ?_⟩
        simp only [ray, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        linarith [r.2.2]
      · rw [ray_of_ne hu, mul_ne_zero_iff]
        exact ⟨fun h => h.2, fun h => ⟨hr'.ne', h⟩⟩
    have hconst : ∀ r ∈ Set.Ioi (0 : I), Q.support (h (γ r)).1 = Q.support (h x).1 := fun r hr => by
      have h1 : γ 1 = x := Subtype.ext (by simp [γ, segmentTo, ray])
      rw [← h1]
      refine isPreconnected_Ioi.induction₂
        (fun r r' => Q.support (h (γ r)).1 = Q.support (h (γ r')).1) (fun r hr => ?_)
        (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hr (zero_lt_one' I)
      have h2 : ∀ᶠ r' in 𝓝[Set.Ioi 0] r, ∀ u ∈ Q.support (h (γ r)).1, (h (γ r')).1 u ≠ 0 :=
        (Finset.eventually_all _).2 fun u hu => (((continuous_apply u).comp
          (continuous_subtype_val.comp hγ)).continuousAt.eventually_ne
            ((ne_zero_iff_mem_support _ u).2 hu)).filter_mono nhdsWithin_le_nhds
      filter_upwards [h2, self_mem_nhdsWithin] with r' h2 hr'
      exact eq_of_subset_of_card_le (fun u hu => (ne_zero_iff_mem_support _ u).1 (h2 u hu))
        (by rw [hcard _ (hs r hr), hcard _ (hs r' hr')])
    have hc : IsClosed {r | ∀ u ∉ Q.support (h x).1, (h (γ r)).1 u = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_eq
        ((continuous_apply u).comp (continuous_subtype_val.comp hγ)) continuous_const
    have h0 : (0 : I) ∈ closure (Set.Ioi 0) := by
      rw [closure_Ioi' ⟨1, zero_lt_one⟩]
      exact Set.self_mem_Ici
    have h0 := closure_minimal (fun r hr u hu => ?_) hc h0
    · by_contra hn
      have h1 : (h (γ 0)).1 = Pi.single (κ a) 1 := hκ _ a (by simp [γ, segmentTo, ray])
      simpa [h1] using h0 (κ a) hn
    · exact eq_zero_of_support_subset _ (hconst r hr).subset hu
  refine (eq_of_subset_of_card_le (image_subset_iff.2 key) ?_).symm
  rw [hcard x rfl, card_image_of_injOn, hx]
  intro a ha b hb hab
  have h1 := hκ ⟨_, single_mem_points (hsP a ha)⟩ a rfl
  have h2 := hκ ⟨_, single_mem_points (hsP b hb)⟩ b rfl
  exact single_injective (congrArg Subtype.val
    (h.injective (Subtype.ext (h1.trans (hab ▸ h2.symm)))))

/-- A complex has finitely many vertices. -/
theorem finite_setOf_card_support (P : StratifiedComplex L 0) :
    {x : P.Space | (P.support x.1).card = 1}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => P.support x.1)
    (P.finite_faces.subset ?_) fun x hx y hy h => ?_
  · rintro _ ⟨x, -, rfl⟩
    exact x.2.2.2.1
  · obtain ⟨a, ha⟩ := card_eq_one.1 hx
    exact Subtype.ext ((eq_single_of_support_subset_singleton x ha.subset).trans
      (eq_single_of_support_subset_singleton y ((Eq.symm h).trans ha).subset).symm)

end StratifiedComplex

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D} {W W' : DefectBordism M N}

/-- A subdivision of a bordism away from its ends whose new vertices are those that a homeomorphism
takes to vertices. -/
theorem IsIdNearEnds.exists_iso {g : W.complex.Space ≃ₜ W'.complex.Space}
    (hg : IsIdNearEnds W W' g) :
    ∃ (P : StratifiedComplex D.Label 0) (e : Iso P W.complex),
      (∀ x, (∃ v ∈ W.endVertices, x.1 v ≠ 0 ∨ (e.toHomeomorph x).1 v ≠ 0) →
        (e.toHomeomorph x).1 = x.1) ∧
      ∀ x, (P.support x.1).card = 1 ↔ (W.complex.support (e.toHomeomorph x).1).card = 1 ∨
        (W'.complex.support (g (e.toHomeomorph x)).1).card = 1 := by
  obtain ⟨κ, -, -, hE⟩ := hg
  refine exists_iso_card_support W.complex (F := g ⁻¹' {y | (W'.complex.support y.1).card = 1})
    ((finite_setOf_card_support _).preimage g.injective.injOn) W.endVertices_subset
    fun p hp v hv hf => ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, support_apply_eq_image hE hv hf,
    card_image_of_injOn] at hp
  · exact hp
  · refine (injOn_star hE).mono fun a ha => ?_
    exact ⟨v, hv, W.complex.isSome_of_subset hf
      (insert_subset_insert v (singleton_subset_iff.2 ha)) (insert_nonempty _ _)⟩

/-- **Subdivisions of two bordisms away from their ends** for which a homeomorphism that is linear
near the ends takes vertices to vertices and bare edges to bare edges. -/
theorem exists_isFramed {D : DefectData.{u} 3} {M N : DefectObj D} (W W' : DefectBordism M N)
    (g : W.complex.Space ≃ₜ W'.complex.Space)
    (hg : ∀ x, W'.complex.labelAt (g x) = W.complex.labelAt x) (hE : IsIdNearEnds W W' g) :
    ∃ (P Q : StratifiedComplex D.Label 0) (e : Iso P W.complex) (e' : Iso Q W'.complex)
      (κ : ℕ → ℕ),
      IsFramed ((e.toHomeomorph.trans g).trans e'.toHomeomorph.symm) κ W.endVertices ∧
      (∀ x, (∃ v ∈ W.endVertices, x.1 v ≠ 0 ∨ (e.toHomeomorph x).1 v ≠ 0) →
        (e.toHomeomorph x).1 = x.1) ∧
      (∀ x, (∃ v ∈ W'.endVertices, x.1 v ≠ 0 ∨ (e'.toHomeomorph x).1 v ≠ 0) →
        (e'.toHomeomorph x).1 = x.1) ∧
      (∀ x, (W.complex.support (e.toHomeomorph x).1).card = 1 → (P.support x.1).card = 1) ∧
      ∀ x, (W'.complex.support (g (e.toHomeomorph x)).1).card = 1 → (P.support x.1).card = 1 := by
  obtain ⟨P, e, he, hP⟩ := hE.exists_iso
  obtain ⟨Q, e', he', hQ⟩ := hE.symm.exists_iso
  set h := (e.toHomeomorph.trans g).trans e'.toHomeomorph.symm with hh
  have heh : ∀ x, e'.toHomeomorph (h x) = g (e.toHomeomorph x) := fun x =>
    e'.toHomeomorph.apply_symm_apply _
  have hl : ∀ x, Q.labelAt (h x) = P.labelAt x := fun x => by
    rw [← e'.labelAt_eq, heh, hg, e.labelAt_eq]
  have hv : ∀ x, (Q.support (h x).1).card = 1 ↔ (P.support x.1).card = 1 := fun x => by
    rw [hQ, hP, heh, g.symm_apply_apply, or_comm]
  -- the numbers of the images of the vertices
  have hκ : ∀ v, ∃ k, ∀ x : P.Space, x.1 = Pi.single v 1 → (h x).1 = Pi.single k 1 := fun v => by
    by_cases hx : ∃ x : P.Space, x.1 = Pi.single v 1
    · obtain ⟨x, hx⟩ := hx
      have hvP : v ∈ P.vertices := mem_vertices_of_mem x.2.2.2.1
        ((ne_zero_iff_mem_support x v).1 (by simp [hx]))
      obtain ⟨k, hk⟩ := card_eq_one.1 ((hv x).2 (by rw [hx, support_single hvP, card_singleton]))
      refine ⟨k, fun x' hx' => ?_⟩
      rw [show x' = x from Subtype.ext (hx'.trans hx.symm)]
      exact eq_single_of_support_subset_singleton _ hk.subset
    · exact ⟨0, fun x hx' => absurd ⟨x, hx'⟩ hx⟩
  choose κ hκ using hκ
  obtain ⟨κ₀, hi, ho, hE⟩ := hE
  have hst : ∀ x, (∃ v ∈ W.endVertices, x.1 v ≠ 0) →
      (h x).1 = markPoint κ₀ (P.support x.1) x.1 := fun x ⟨v, hv, hx⟩ => by
    have h1 := he x ⟨v, hv, Or.inl hx⟩
    have hx' : (e.toHomeomorph x).1 v ≠ 0 := by rwa [h1]
    have h2 : κ₀ v ∈ W'.endVertices := by
      obtain ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ := hv
      · exact Or.inl ⟨u, hu, (hi u hu).symm⟩
      · exact Or.inr ⟨u, hu, (ho u hu).symm⟩
    rw [← he' (h x) ⟨κ₀ v, h2, Or.inr (by rwa [heh, apply_apply_of_ne hE hv hx'])⟩, heh,
      hE _ ⟨v, hv, hx'⟩]
    congr 1
    ext u
    rw [← ne_zero_iff_mem_support, ← ne_zero_iff_mem_support x, h1]
  refine ⟨P, Q, e, e', κ, ⟨hl, fun x v hx => hκ v x hx, fun x hx ⟨y, hy, hy1, _⟩ =>
    support_apply_eq_image_of_edge hl (fun x => (hv x).1) (fun x v hx => hκ v x hx) hx hy hy1,
    fun x hx => ?_⟩, he, he', fun x hx => (hP x).2 (Or.inl hx), fun x hx => (hP x).2 (Or.inr hx)⟩
  obtain ⟨v, hv, hx⟩ := hx
  rw [hst x ⟨v, hv, hx⟩, ← sum_smul_single, ← sum_smul_single]
  refine sum_congr rfl fun a ha => ?_
  have haP := mem_vertices_of_mem x.2.2.2.1 ha
  rw [← apply_vertex_eq hst hv (x := ⟨_, single_mem_points haP⟩) (P.isSome_of_subset x.2.2.2.1
    (insert_subset ((ne_zero_iff_mem_support x v).1 hx) (singleton_subset_iff.2 ha))
    (insert_nonempty _ _)) rfl, hκ a _ rfl]

end DefectBordism

end DefectTQFT

end
