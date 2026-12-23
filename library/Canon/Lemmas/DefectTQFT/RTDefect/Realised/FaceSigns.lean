/-
The boundary of the signs of a triangulated plain manifold.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cofaces
import Canon.Lemmas.FurtherTheory.SurfaceDual.FaceCoefficient

/-!
# Signs and cofaces

The coefficient of a face in the boundary of the signs of a plain manifold is zero if the face has
two cofaces, and a sign if it has one.

## Main results

* `DefectTQFT.StratifiedComplex.HasTwoCofaces.faceCoefficient_eq_zero`.
* `DefectTQFT.StratifiedComplex.faceCoefficient_eq`.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

open FurtherTheory.SurfaceDual

variable {n c d : ℕ} {K : StratifiedComplex (bulkLabels.{u} n) c} {X : Type*} [TopologicalSpace X]
  {T : TriangulationB X} {v : Fin T.numVertices → ℕ}

/-- All simplices of a plain manifold have the same label. -/
theorem label_eq_of_mem_faces {s t : Finset ℕ} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    K.label s = K.label t := by
  obtain ⟨⟨_, ⟨⟨⟩, rfl⟩⟩, hx⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨⟨_, ⟨⟨⟩, rfl⟩⟩, hy⟩ := Option.isSome_iff_exists.1 ht
  rw [hx, hy]

/-- The coefficient of a face in the boundary of the signs of a plain manifold comes from its
cofaces. -/
theorem faceCoefficient_eq_sum (hv : StrictMono v) (hf : ∀ s, s ∈ T.faces ↔ s.image v ∈ K.faces)
    (t : T.Simplex d) [DecidablePred (K.IsCoface (t.1.image v))] :
    faceCoefficient (fun s : T.Simplex (d + 1) => K.orient (s.1.image v)) t =
      ∑ a with K.IsCoface (t.1.image v) (v a),
        (-1) ^ (d + 1) * (K.cofaceSign (t.1.image v) (v a) : ℤ) := by
  classical
  have ht := (hf _).1 t.2.1
  rw [faceCoefficient, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  have hins : ∀ a, a ∉ t.1 → (K.IsCoface (t.1.image v) (v a) ↔ insert a t.1 ∈ T.faces) :=
    fun a ha => by
      rw [hf, image_insert]
      refine ⟨fun h => mem_faces.2 (h.2 ▸ mem_faces.1 ht), fun h => ⟨fun hm => ha ?_,
        label_eq_of_mem_faces h ht⟩⟩
      exact (hv.injective.mem_finset_image).1 hm
  refine Finset.sum_bij (fun p _ => p.1.vertex p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun a ha => ?_) fun p hp => ?_
  · have hp := (mem_filter.1 hp).2
    have hm : p.1.vertex p.2 ∈ p.1.1 := Finset.orderEmbOfFin_mem _ _ _
    refine mem_filter.2 ⟨mem_univ _, (hins _ (hp ▸ notMem_erase _ _)).2 ?_⟩
    rw [← hp, insert_erase hm]
    exact p.1.2.1
  · have hp := (mem_filter.1 hp).2
    have hq := (mem_filter.1 hq).2
    have hm : p.1.vertex p.2 ∈ p.1.1 := Finset.orderEmbOfFin_mem _ _ _
    have hm' : q.1.vertex q.2 ∈ q.1.1 := Finset.orderEmbOfFin_mem _ _ _
    have hpq : p.1 = q.1 := Subtype.ext (by
      rw [← insert_erase hm, ← insert_erase hm', hp, hq]
      exact congrArg (insert · t.1) h)
    obtain ⟨s, i⟩ := p
    obtain ⟨s', j⟩ := q
    obtain rfl : s = s' := hpq
    exact Prod.ext rfl (s.vertex.injective h)
  · have ha := (mem_filter.1 ha).2
    have hat : a ∉ t.1 := fun h => ha.1 (mem_image_of_mem v h)
    let s : T.Simplex (d + 1) := ⟨insert a t.1, (hins a hat).1 ha, by
      rw [card_insert_of_notMem hat, t.2.2]⟩
    obtain ⟨i, hi⟩ : a ∈ Set.range s.vertex := by
      rw [TriangulationB.Simplex.vertex, Finset.range_orderEmbOfFin]
      exact mem_insert_self a t.1
    refine ⟨(s, i), mem_filter.2 ⟨mem_univ _, ?_⟩, hi⟩
    show s.1.erase (s.vertex i) = t.1
    rw [hi]
    exact erase_insert hat
  · obtain ⟨s, i⟩ := p
    have hp : s.1.erase (s.vertex i) = t.1 := (mem_filter.1 hp).2
    have hm : s.vertex i ∈ s.1 := Finset.orderEmbOfFin_mem _ _ _
    have hfil : (t.1.image v).filter (v (s.vertex i) < ·) = ((Ioi i).image s.vertex).image v := by
      rw [← hp]
      ext x
      simp only [mem_filter, mem_image, mem_erase, mem_Ioi, exists_exists_and_eq_and]
      constructor
      · rintro ⟨⟨a, ⟨-, ha⟩, rfl⟩, hlt⟩
        obtain ⟨j, rfl⟩ : a ∈ Set.range s.vertex := by
          rwa [TriangulationB.Simplex.vertex, Finset.range_orderEmbOfFin]
        exact ⟨j, s.vertex.lt_iff_lt.1 (hv.lt_iff_lt.1 hlt), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨_, ⟨s.vertex.injective.ne hj.ne', Finset.orderEmbOfFin_mem _ _ _⟩, rfl⟩,
          hv (s.vertex.lt_iff_lt.2 hj)⟩
    rw [cofaceSign_eq, ← image_insert, ← hp, insert_erase hm, hp, shuffleSign_singleton_right, hfil,
      card_image_of_injective _ hv.injective, card_image_of_injective _ s.vertex.injective,
      Fin.card_Ioi]
    obtain ⟨k, hk⟩ : ∃ k, d + 1 = i + k := ⟨d + 1 - i, by omega⟩
    have hpow : (-1 : ℤ) ^ (d + 1) = (-1) ^ (i : ℕ) * (-1) ^ k := by rw [← pow_add, hk]
    rw [show d + 2 - 1 - (i : ℕ) = k by omega, hpow]
    push_cast
    rw [mul_comm (K.orient _ : ℤ), ← mul_assoc, mul_assoc ((-1) ^ (i : ℕ)), ← mul_pow,
      neg_one_mul, neg_neg, one_pow, mul_one]

/-- The signs cancel at a face with two cofaces. -/
theorem HasTwoCofaces.faceCoefficient_eq_zero (hv : StrictMono v)
    (hf : ∀ s, s ∈ T.faces ↔ s.image v ∈ K.faces) (hr : ∀ t ∈ K.faces, (t : Set ℕ) ⊆ Set.range v)
    {t : T.Simplex d} (ht : K.HasTwoCofaces (t.1.image v)) :
    faceCoefficient (fun s : T.Simplex (d + 1) => K.orient (s.1.image v)) t = 0 := by
  classical
  obtain ⟨a, b, hab, hall, hsign⟩ := ht
  have hmem : ∀ a, K.IsCoface (t.1.image v) a → a ∈ Set.range v := fun a ha =>
    hr _ (mem_faces.2 (ha.2 ▸ mem_faces.1 ((hf _).1 t.2.1))) (mem_insert_self a _)
  obtain ⟨i, rfl⟩ := hmem a ((hall a).2 (.inl rfl))
  obtain ⟨j, rfl⟩ := hmem b ((hall b).2 (.inr rfl))
  have hij : i ≠ j := fun h => hab (congrArg v h)
  rw [faceCoefficient_eq_sum hv hf, show ({a | K.IsCoface (t.1.image v) (v a)} : Finset _) = {i, j}
    from ?_, sum_pair hij, hsign]
  · push_cast
    ring
  · ext a
    simp [hall, hv.injective.eq_iff]

/-- A face with one coface gets a sign. -/
theorem faceCoefficient_eq (hv : StrictMono v)
    (hf : ∀ s, s ∈ T.faces ↔ s.image v ∈ K.faces) (hr : ∀ t ∈ K.faces, (t : Set ℕ) ⊆ Set.range v)
    {t : T.Simplex d} {a : ℕ} (ht : ∀ b, K.IsCoface (t.1.image v) b ↔ b = a) :
    faceCoefficient (fun s : T.Simplex (d + 1) => K.orient (s.1.image v)) t =
      (-1) ^ (d + 1) * (K.cofaceSign (t.1.image v) a : ℤ) := by
  classical
  obtain ⟨i, rfl⟩ := hr _ (mem_faces.2 (((ht a).2 rfl).2 ▸ mem_faces.1 ((hf _).1 t.2.1)))
    (mem_insert_self a _)
  rw [faceCoefficient_eq_sum hv hf, show ({a | K.IsCoface (t.1.image v) (v a)} : Finset _) = {i}
    from ?_, sum_singleton]
  ext a
  simp [ht, hv.injective.eq_iff]

end DefectTQFT.StratifiedComplex
