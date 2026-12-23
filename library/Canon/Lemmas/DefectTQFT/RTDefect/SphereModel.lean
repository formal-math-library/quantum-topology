/-
The tetrahedral sphere of one region as a decorated surface.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Triangulation.SpherePositiveOrdering

/-!
# The sphere in one region

For any label of regions, the boundary of a tetrahedron in one region is a decorated surface, in
which the triangle that omits the `a`-th vertex, listed increasingly, has the sign `(-1) ^ a`;
in the radially projected triangulation of the round sphere this is its sign for the standard
orientation.

## Main definitions

* `DefectTQFT.RTDefect.sphereObj r`: this decorated surface.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace DefectTQFT.RTDefect

/-- An ordering of a triangle of the round sphere is positive for the reversed orientation when
its vectors have negative determinant. -/
theorem isPositiveOrdering_neg_sphere {s : Fin 3 → Fin 4} (hs : Function.Injective s)
    (hdet : Manifold.facetDet s < 0) :
    (Manifold.sphereTriangulation 2).IsPositiveOrdering (-Manifold.sphereOrientation 2) s := by
  refine ⟨hs, Manifold.image_mem_simplexBoundary hs, Manifold.facetRadial hs,
    fun t => (Manifold.simplexBoundaryHomeomorphSphere_barycentric hs t _).symm, fun t => ?_⟩
  set s' := s ∘ Equiv.swap 1 2 with hs'_def
  have hs' : Function.Injective s' := hs.comp (Equiv.injective _)
  have hdet' : 0 < Manifold.facetDet s' := by
    have e : Manifold.facetDet s' = Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) *
        Manifold.facetDet s :=
      Matrix.det_permute' (Equiv.swap (1 : Fin 3) 2) (Matrix.of fun i j : Fin 3 =>
        if s j = 0 then (-1 : ℤ) else if s j = i.succ then 1 else 0)
    rw [e, Equiv.Perm.sign_swap (by decide)]
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
    omega
  let Λ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv
  have hΛ : ∀ (y : EuclideanSpace ℝ (Fin 2)), Λ y 0 = y 1 ∧ Λ y 1 = y 0 := fun y => by
    refine ⟨?_, ?_⟩ <;> simp [Λ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hmem : ∀ y ∈ TriangulationB.openSimplex 2, Λ y ∈ TriangulationB.openSimplex 2 :=
    fun y hy => ⟨fun i => by
      fin_cases i
      · exact (hΛ y).1 ▸ hy.1 1
      · exact (hΛ y).2 ▸ hy.1 0, by
      have h := hy.2
      rw [Fin.sum_univ_two] at h ⊢
      rw [(hΛ y).1, (hΛ y).2, add_comm]; exact h⟩
  have hfac : ∀ y : EuclideanSpace ℝ (Fin 2),
      Manifold.facetPoint s y = Manifold.facetPoint s' (Λ y) := fun y => by
    have h0 : s' 0 = s 0 := by simp [hs'_def, Equiv.swap_apply_def]
    have h1 : s' 1 = s 2 := by simp [hs'_def]
    have h2 : s' 2 = s 1 := by simp [hs'_def]
    simp only [Manifold.facetPoint, Fin.sum_univ_two, show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
      show (1 : Fin 2).succ = (2 : Fin 3) from rfl, h0, h1, h2, (hΛ y).1, (hΛ y).2]
    abel
  have hev : Manifold.facetRadialExt hs =ᶠ[nhds t.1] Manifold.facetRadialExt hs' ∘ Λ := by
    filter_upwards [(TriangulationB.openSimplex 2).2.mem_nhds t.2] with y hy
    simp only [Function.comp, Manifold.facetRadialExt]
    rw [dif_pos (show y ∈ TriangulationB.openSimplex 2 from hy),
      dif_pos (show Λ y ∈ TriangulationB.openSimplex 2 from hmem y hy)]
    exact Subtype.ext (by simp only [Manifold.facetRadial, hfac])
  set t' : TriangulationB.openSimplex 2 := ⟨Λ t.1, hmem _ t.2⟩
  have hp' := (Manifold.preservesAt_facetRadial_iff hs' t').2
    (by rw [Manifold.det_simplexVertex_comp]; exact_mod_cast hdet')
  obtain ⟨A, hA, -⟩ := hp'
  have hcomp : ∀ {r : Fin 3 → Fin 4} (hr : Function.Injective r),
      Manifold.facetRadialExt hr ∘ Subtype.val = Manifold.facetRadial hr :=
    fun hr => funext fun y => dif_pos y.2
  have hd : ∀ {r : Fin 3 → Fin 4} (hr : Function.Injective r) (y : TriangulationB.openSimplex 2),
      MDifferentiableAt (𝓡 2) (𝓡 2) (Manifold.facetRadialExt hr) y.1 :=
    fun hr y => (Manifold.contMDiffAt_of_eq_on_opens (Manifold.contMDiff_facetRadial hr)
      (fun z => dif_pos z.2) y).mdifferentiableAt one_ne_zero
  have hval : ∀ {r : Fin 3 → Fin 4} (hr : Function.Injective r) (y : TriangulationB.openSimplex 2)
      (v : EuclideanSpace ℝ (Fin 2)),
      mfderiv (𝓡 2) (𝓡 2) (Manifold.facetRadial hr) y v =
        mfderiv (𝓡 2) (𝓡 2) (Manifold.facetRadialExt hr) y.1 v := fun hr y v => by
    rw [← hcomp hr, mfderiv_comp y (hd hr y)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val]
    rfl
  have hbij : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (Manifold.facetRadial hs) t) := by
    have e : ∀ v : EuclideanSpace ℝ (Fin 2),
        mfderiv (𝓡 2) (𝓡 2) (Manifold.facetRadial hs) t v = A (Λ v) := fun v => by
      refine ((hval hs t v).trans ?_).trans
        ((hval hs' t' (Λ v)).symm.trans (hA (Λ v)).symm)
      rw [hev.mfderiv_eq, mfderiv_comp t.1 (hd hs' t') Λ.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, Λ.fderiv]
      rfl
    have e' : ⇑(mfderiv (𝓡 2) (𝓡 2) (Manifold.facetRadial hs) t) = fun v => A (Λ v) := funext e
    rw [e']
    exact A.bijective.comp Λ.bijective
  refine (Manifold.Orientation.preservesAt_or_neg _ (Manifold.sphereOrientation 2)
    hbij).resolve_left
    fun h => ?_
  have := (Manifold.preservesAt_facetRadial_iff hs t).1 h
  rw [Manifold.det_simplexVertex_comp] at this
  exact absurd (Int.cast_pos.1 this) (not_lt.2 hdet.le)

open StratifiedComplex

/-- A label given on the sets with a property is defined exactly there. -/
theorem isSome_ite_none {α : Type*} (p : Prop) [Decidable p] (x : α) :
    (if p then some x else none).isSome = true ↔ p := by
  by_cases h : p <;> simp [h]

variable {D : DefectData.{u} 3} (r : D.Label 3)

/-- The vertices of the boundary of the simplex with `m` vertices, at even numbers. -/
def evenVertices (m : ℕ) : Finset ℕ :=
  (range m).image (2 * ·)

/-- The simplices of the boundary of a simplex in the region `r` are the proper nonempty sets of
its vertices. -/
theorem label_joinSphere_empty {c : ℕ} (hc : c ≤ 3) (o : ℤˣ) (u : Finset ℕ) :
    (joinSphere c (⟨3, r⟩ : Σ i, D.Label i) o (StratifiedComplex.empty D.Label 4)).label u =
      if u.Nonempty ∧ u ⊂ evenVertices (5 - c) then some ⟨3, r⟩ else none := by
  change (if u = ∅ ∨ ¬ evenPart u ⊂ range (3 + 1 - c + 1) ∨ 3 + 1 < c then none
    else if oddPart u = ∅ then some (⟨3, r⟩ : Σ i, D.Label i) else none) = _
  rw [show 3 + 1 - c + 1 = 5 - c by omega]
  have hodd : u ⊂ evenVertices (5 - c) → oddPart u = ∅ := fun h => by
    refine image_eq_empty.2 (filter_eq_empty_iff.2 fun w hw => ?_)
    obtain ⟨p, -, rfl⟩ := mem_image.1 (h.1 hw)
    omega
  have hev : oddPart u = ∅ → (evenPart u ⊂ range (5 - c) ↔ u ⊂ evenVertices (5 - c)) := fun h => by
    have hu : u = (evenPart u).image (2 * ·) := by
      refine subset_antisymm ?_ (image_subset_iff.2 fun p hp => ?_)
      · have := subset_of_parts (u := u) subset_rfl h.le
        simpa using this
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hp
        have hw' := mem_filter.1 hw
        rw [show 2 * (w / 2) = w by omega]
        exact hw'.1
    conv_rhs => rw [hu]
    exact (image_ssubset_image (f := fun p : ℕ => 2 * p) fun a b h => by simpa using h).symm
  by_cases ho : oddPart u = ∅
  · rw [if_pos ho]
    by_cases h : u.Nonempty ∧ u ⊂ evenVertices (5 - c)
    · rw [if_pos h, if_neg]
      rintro (h' | h' | h')
      · exact h.1.ne_empty h'
      · exact h' ((hev ho).2 h.2)
      · omega
    · rw [if_neg h, if_pos]
      by_cases hu : u = ∅
      · exact Or.inl hu
      · exact Or.inr (Or.inl fun h' => h ⟨nonempty_iff_ne_empty.2 hu, (hev ho).1 h'⟩)
  · rw [if_neg ho, ite_self, if_neg fun h => ho (hodd h.2)]

/-- The boundary of the tetrahedron on `0, 2, 4, 6` in the region `r`. -/
def tetrahedronComplex : StratifiedComplex D.Label 1 :=
  joinSphere 1 ⟨3, r⟩ 1 (StratifiedComplex.empty D.Label 4)

/-- Its simplices. -/
theorem label_tetrahedron (u : Finset ℕ) :
    (tetrahedronComplex r).label u =
      if u.Nonempty ∧ u ⊂ ({0, 2, 4, 6} : Finset ℕ) then some ⟨3, r⟩ else none :=
  label_joinSphere_empty r (by norm_num) 1 u

/-- The sign of a simplex top in the boundary of a simplex. -/
theorem orient_joinSphere_empty {c : ℕ} (hc : c ≤ 3) {u : Finset ℕ}
    (hu : u.Nonempty ∧ u ⊂ evenVertices (5 - c)) (hcard : u.card + c = 4) :
    (joinSphere c (⟨3, r⟩ : Σ i, D.Label i) 1 (StratifiedComplex.empty D.Label 4)).orient u =
      (-1) ^ ((range (5 - c) \ evenPart u).sum id) := by
  have hl := label_joinSphere_empty r hc 1 u
  rw [if_pos hu] at hl
  refine (if_pos ⟨_, hl, hcard⟩).trans ?_
  have ho : oddPart u = ∅ := by
    refine image_eq_empty.2 (filter_eq_empty_iff.2 fun w hw => ?_)
    obtain ⟨p, -, rfl⟩ := mem_image.1 (hu.2.1 hw)
    omega
  simp [ho, shuffleSign, show 3 + 1 - c + 1 = 5 - c by omega]

/-- The link cycle of the vertex `2 * a`. -/
def linkCycle (a i : ℕ) : ℕ :=
  if i < 3 then 2 *
    ((([[1, 3, 2], [0, 2, 3], [0, 3, 1], [0, 1, 2]] : List (List ℕ)).getD a []).getD i 0)
  else 2 * i + 9

theorem linkCycle_injective {a : ℕ} (ha : a < 4) : Function.Injective (linkCycle a) := by
  intro i j h
  unfold linkCycle at h
  split_ifs at h with hi hj hj
  · interval_cases a <;> interval_cases i <;> interval_cases j <;> simp_all
  all_goals omega

/-- Combinatorics of the link of a vertex of the tetrahedron. -/
theorem link_simplices : ∀ a < 4, ∀ u ∈ ({0, 2, 4, 6} : Finset ℕ).powerset,
    (¬(2 * a ∈ u ∨ u = ∅) ∧ (insert (2 * a) u).Nonempty ∧
        insert (2 * a) u ⊂ ({0, 2, 4, 6} : Finset ℕ)) ↔
      ∃ i < 3, u = {linkCycle a i} ∨ u = {linkCycle a i, linkCycle a ((i + 1) % 3)} := by
  decide

/-- The cycle runs through the vertices of the tetrahedron. -/
theorem link_subset : ∀ a < 4, ∀ i < 3,
    ({linkCycle a i, linkCycle a ((i + 1) % 3)} : Finset ℕ) ⊆ {0, 2, 4, 6} ∧
      ({linkCycle a i} : Finset ℕ) ⊆ {0, 2, 4, 6} := by
  decide

/-- The signs along the cycle. -/
theorem link_signs : ∀ a < 4, ∀ i < 3,
    (insert (2 * a) ({linkCycle a i, linkCycle a ((i + 1) % 3)} : Finset ℕ)).card = 3 ∧
    ({linkCycle a i, linkCycle a ((i + 1) % 3)} : Finset ℕ).card = 2 ∧
    ((-1 : ℤˣ) ^ ((range 4 \ evenPart (insert (2 * a)
        {linkCycle a i, linkCycle a ((i + 1) % 3)})).sum id)) *
      shuffleSign {linkCycle a i, linkCycle a ((i + 1) % 3)} {2 * a} =
      if linkCycle a i < linkCycle a ((i + 1) % 3) then 1 else -1 := by
  decide

/-- The combinatorics of the standard circle. -/
theorem circle_simplices : ∀ u ∈ ({0, 2, 4} : Finset ℕ).powerset,
    (u.Nonempty ∧ u ⊂ ({0, 2, 4} : Finset ℕ)) ↔
      ∃ i < 3, u = {2 * i} ∨ u = {2 * i, 2 * ((i + 1) % 3)} := by
  decide

/-- The signs of the standard circle. -/
theorem circle_signs : ∀ i < 3,
    ({2 * i, 2 * ((i + 1) % 3)} : Finset ℕ).card = 2 ∧
    (-1 : ℤˣ) ^ ((range 3 \ evenPart {2 * i, 2 * ((i + 1) % 3)}).sum id) =
      if 2 * i < 2 * ((i + 1) % 3) then 1 else -1 := by
  decide

/-- The link of every vertex of the tetrahedron is the circle of its region. -/
theorem link_tetrahedron {a : ℕ} (ha : a < 4) :
    Equivalent ((tetrahedronComplex r).link (2 * a))
      (joinSphere 2 ⟨3, r⟩ 1 (StratifiedComplex.empty D.Label 4)) := by
  have hl : ∀ u : Finset ℕ, ((tetrahedronComplex r).link (2 * a)).label u =
      if ¬(2 * a ∈ u ∨ u = ∅) ∧ (insert (2 * a) u).Nonempty ∧
        insert (2 * a) u ⊂ ({0, 2, 4, 6} : Finset ℕ) then some ⟨3, r⟩ else none := fun u => by
    change (if 2 * a ∈ u ∨ u = ∅ then none else (tetrahedronComplex r).label (insert (2 * a) u)) = _
    by_cases h : 2 * a ∈ u ∨ u = ∅
    · rw [if_pos h, if_neg fun h' => h'.1 h]
    · rw [if_neg h, label_tetrahedron]
      simp [h]
  have hq : ∀ u : Finset ℕ,
      (joinSphere 2 (⟨3, r⟩ : Σ i, D.Label i) 1 (StratifiedComplex.empty D.Label 4)).label u =
        if u.Nonempty ∧ u ⊂ ({0, 2, 4} : Finset ℕ) then some ⟨3, r⟩ else none :=
    fun u => label_joinSphere_empty r (by norm_num) 1 u
  refine equivalent_of_circles (m := 1) (m' := 1) one_pos one_pos (linkCycle_injective ha)
    (f' := fun i => 2 * i) (fun i j h => by simpa using h) (ℓ := ⟨3, r⟩) rfl ?_ ?_
    (fun s x hx => ?_) (fun s x hx => ?_) ?_ ?_
  · intro u
    rw [hl, isSome_ite_none]
    by_cases hu : u ∈ ({0, 2, 4, 6} : Finset ℕ).powerset
    · exact link_simplices a ha u hu
    · refine iff_of_false (fun h => hu (mem_powerset.2 ((subset_insert _ _).trans h.2.2.1))) ?_
      rintro ⟨i, hi, h⟩
      rcases h with rfl | rfl
      · exact hu (mem_powerset.2 (link_subset a ha i (by omega)).2)
      · exact hu (mem_powerset.2 (link_subset a ha i (by omega)).1)
  · intro u
    rw [hq, isSome_ite_none]
    by_cases hu : u ∈ ({0, 2, 4} : Finset ℕ).powerset
    · exact circle_simplices u hu
    · refine iff_of_false (fun h => hu (mem_powerset.2 h.2.1)) ?_
      rintro ⟨i, hi, h⟩
      exact hu (by
        have : i < 3 := by omega
        interval_cases i <;> rcases h with rfl | rfl <;> decide)
  · rw [hl] at hx
    split_ifs at hx
    exact (Option.some_inj.1 hx).symm
  · rw [hq] at hx
    split_ifs at hx
    exact (Option.some_inj.1 hx).symm
  · intro i hi
    have hi' : i < 3 := by omega
    obtain ⟨h3, h2, hsign⟩ := link_signs a ha i hi'
    set u : Finset ℕ := {linkCycle a i, linkCycle a ((i + 1) % (3 * 1))} with hudef
    have hus : ¬(2 * a ∈ u ∨ u = ∅) ∧ (insert (2 * a) u).Nonempty ∧
        insert (2 * a) u ⊂ ({0, 2, 4, 6} : Finset ℕ) :=
      (link_simplices a ha u (mem_powerset.2 (link_subset a ha i hi').1)).2
        ⟨i, hi', Or.inr rfl⟩
    have hlu := hl u
    rw [if_pos hus] at hlu
    refine (if_pos ⟨⟨3, r⟩, hlu, show u.card + 2 = 4 by rw [h2]⟩).trans ?_
    rw [show (tetrahedronComplex r).orient (insert (2 * a) u) = _ from
      orient_joinSphere_empty r (c := 1) (by norm_num) ⟨hus.2.1, hus.2.2⟩ (by
        rw [show (insert (2 * a) u).card = 3 from h3])]
    exact hsign
  · intro i hi
    have hi' : i < 3 := by omega
    obtain ⟨h2, hsign⟩ := circle_signs i hi'
    rw [orient_joinSphere_empty r (c := 2) (by norm_num)
      ((circle_simplices _ (mem_powerset.2 (by interval_cases i <;> decide))).2
        ⟨i, hi', Or.inr rfl⟩) (by rw [h2])]
    exact hsign

/-- The sphere of one region as a decorated surface. -/
def sphereObj : DefectObj D where
  complex := tetrahedronComplex r
  isModelled v hv := by
    have hv' := (mem_faces (P := tetrahedronComplex r)).1 hv
    rw [label_tetrahedron] at hv'
    split_ifs at hv' with h
    · obtain ⟨a, ha, rfl⟩ : ∃ a < 4, v = 2 * a := by
        have := h.2.1 (mem_singleton_self v)
        simp only [mem_insert, mem_singleton] at this
        exact ⟨v / 2, by omega, by omega⟩
      refine ⟨⟨3, r⟩, 1, ?_, by norm_num, Or.inl ⟨rfl, fun h' => ?_, link_tetrahedron r ha⟩⟩
      · rw [label_tetrahedron, if_pos h]
      · simp at h'
    · simp at hv'

/-- The simplices of the triangulation of the sphere. -/
theorem sphere_faces : ∀ s : Finset (Fin 4),
    (s.Nonempty ∧ s ≠ univ) ↔ ((s.image fun a : Fin 4 => 2 * (a : ℕ)).Nonempty ∧
      (s.image fun a : Fin 4 => 2 * (a : ℕ)) ⊂ ({0, 2, 4, 6} : Finset ℕ)) := by
  decide

/-- The signs of the triangles of the sphere. -/
theorem sphere_signs : ∀ a : Fin 3 → Fin 4,
    2 * (a 0 : ℕ) < 2 * (a 1 : ℕ) → 2 * (a 1 : ℕ) < 2 * (a 2 : ℕ) →
      (univ.image fun j => 2 * (a j : ℕ)).Nonempty ∧
      (univ.image fun j => 2 * (a j : ℕ)) ⊂ ({0, 2, 4, 6} : Finset ℕ) ∧
      (univ.image fun j => 2 * (a j : ℕ)).card = 3 ∧
      ((0 < Manifold.facetDet a ∧
          (-1 : ℤˣ) ^ ((range 4 \ evenPart (univ.image fun j => 2 * (a j : ℕ))).sum id) = 1) ∨
        (Manifold.facetDet a < 0 ∧
          (-1 : ℤˣ) ^ ((range 4 \ evenPart (univ.image fun j => 2 * (a j : ℕ))).sum id) = -1)) := by
  simp only [Manifold.facetDet]
  decide

end DefectTQFT.RTDefect

end
