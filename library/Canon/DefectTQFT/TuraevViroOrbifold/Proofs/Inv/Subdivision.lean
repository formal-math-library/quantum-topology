/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Bord.Complex
import Canon.DefectTQFT.Proofs.PL.Transfer
import Canon.Bridge.Proofs.PL.Basic

/-!
# Isomorphic labelled complexes have a common subdivision

The realisation of a labelled complex is that of the abstract complex of its simplices on its
vertices, so an isomorphism gives a piecewise linear homeomorphism of abstract complexes and with
it a common subdivision, linked to both complexes by starrings of edges and renamings.

## Main results

* `DefectTQFT.StratifiedComplex.exists_commonSubdivision`.
-/

open Finset Pachner

noncomputable section

namespace DefectTQFT.StratifiedComplex

universe u

variable {n c : ℕ} {L : Fin (n + 1) → Type u} (P : StratifiedComplex L c)

/-- The simplices as an abstract complex on the vertices. -/
def faceComplex : AbstractSimplicialComplex P.vertexFinset where
  faces := {s | s.map (Function.Embedding.subtype _) ∈ P.faces}
  isRelLowerSet_faces {s} hs :=
    ⟨Finset.map_nonempty.1 (nonempty_of_mem_faces hs), fun t hts ht =>
      P.isSome_of_subset hs (Finset.map_subset_map.2 hts) (ht.map)⟩
  singleton_mem v := by
    rw [Set.mem_ofPred_eq, Finset.map_singleton]
    exact P.finite_vertices.mem_toFinset.1 v.2

variable {P}

/-- The coordinates on the vertices as coordinates on all numbers. -/
def extendVertices : (P.vertexFinset → ℝ) →ₗ[ℝ] ℕ → ℝ where
  toFun x v := if h : v ∈ P.vertexFinset then x ⟨v, h⟩ else 0
  map_add' x y := funext fun v => by by_cases h : v ∈ P.vertexFinset <;> simp [h]
  map_smul' r x := funext fun v => by by_cases h : v ∈ P.vertexFinset <;> simp [h]

variable (P) in
/-- The coordinates at the vertices. -/
def restrictVertices : (ℕ → ℝ) →ₗ[ℝ] P.vertexFinset → ℝ :=
  LinearMap.funLeft ℝ ℝ Subtype.val

theorem continuous_extendVertices : Continuous (extendVertices (P := P)) :=
  LinearMap.continuous_of_finiteDimensional _

theorem continuous_restrictVertices : Continuous (restrictVertices P) :=
  continuous_pi fun v => continuous_apply v.1

theorem restrictVertices_extendVertices (x : P.vertexFinset → ℝ) :
    restrictVertices P (extendVertices x) = x :=
  funext fun v => by simp [restrictVertices, extendVertices, v.2]

theorem extendVertices_restrictVertices (y : P.Space) :
    extendVertices (restrictVertices P y.1) = y.1 := by
  funext v
  by_cases h : v ∈ P.vertexFinset
  · simp [restrictVertices, extendVertices, h]
  · simp [extendVertices, h, y.2.2.1 v h]

/-- The vertices at which coordinates do not vanish. -/
theorem map_filter_ne_zero (x : P.vertexFinset → ℝ) :
    (univ.filter (x · ≠ 0)).map (Function.Embedding.subtype _) = P.support (extendVertices x) := by
  ext v
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, support]
  refine ⟨?_, fun ⟨hv, hx⟩ => ⟨⟨v, hv⟩, by simpa [extendVertices, hv] using hx, rfl⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact ⟨w.2, by simpa [extendVertices, w.2] using hw⟩

theorem mem_geometricRealization_iff (x : P.vertexFinset → ℝ) :
    x ∈ Canon.geometricRealization P.faceComplex ↔ extendVertices x ∈ P.points := by
  have hsum : ∑ v ∈ P.vertexFinset, extendVertices x v = ∑ v, x v := by
    rw [← sum_coe_sort]
    exact sum_congr rfl fun v _ => by simp [extendVertices, v.2]
  constructor
  · intro h
    obtain ⟨s, hs, hx, hxs⟩ := Set.mem_iUnion₂.1 h
    refine ⟨fun v => ?_, fun v hv => by simp [extendVertices, hv], ?_, hsum.trans hx.2⟩
    · by_cases hv : v ∈ P.vertexFinset
      · simpa [extendVertices, hv] using hx.1 ⟨v, hv⟩
      · simp [extendVertices, hv]
    · rw [← map_filter_ne_zero]
      refine P.isSome_of_subset hs (Finset.map_subset_map.2 fun v hv => ?_)
        (Finset.Nonempty.map ?_)
      · by_contra hvs
        exact (mem_filter.1 hv).2 (hxs v hvs)
      · by_contra h0
        rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h0
        have h1 := hx.2
        rw [sum_eq_zero fun v hv => not_not.1 (h0 hv)] at h1
        exact zero_ne_one h1
  · rintro ⟨h0, -, hmem, h1⟩
    refine Set.mem_iUnion₂.2 ⟨univ.filter (x · ≠ 0), ?_, ⟨fun v => ?_, hsum.symm.trans h1⟩,
      fun v hv => not_not.1 fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)⟩
    · show Finset.map _ _ ∈ P.faces
      rwa [map_filter_ne_zero]
    · simpa [extendVertices, v.2] using h0 v.1

variable (P) in
/-- A point of the realisation from its coordinates at the vertices. -/
def toSpace : C(Canon.geometricRealization P.faceComplex, P.Space) where
  toFun x := ⟨extendVertices x.1, (mem_geometricRealization_iff x.1).1 x.2⟩
  continuous_toFun := (continuous_extendVertices.comp continuous_subtype_val).subtype_mk _

theorem restrictVertices_mem (y : P.Space) :
    restrictVertices P y.1 ∈ Canon.geometricRealization P.faceComplex :=
  (mem_geometricRealization_iff _).2 (by rw [extendVertices_restrictVertices]; exact y.2)

theorem toSpace_restrictVertices (y : P.Space) :
    toSpace P ⟨restrictVertices P y.1, restrictVertices_mem y⟩ = y :=
  Subtype.ext (extendVertices_restrictVertices y)

variable {Q : StratifiedComplex L c}

open Classical in
/-- A map of realisations in coordinates at the vertices. -/
def vertexMap (f : P.Space → Q.Space) (x : P.vertexFinset → ℝ) : Q.vertexFinset → ℝ :=
  if h : x ∈ Canon.geometricRealization P.faceComplex then
    restrictVertices Q (f (toSpace P ⟨x, h⟩)).1
  else 0

theorem isPiecewiseAffineOn_vertexMap {f : P.Space → Q.Space} (hf : Continuous f)
    (hPL : ∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ f) x) :
    Canon.IsPiecewiseAffineOn (vertexMap f) (Canon.geometricRealization P.faceComplex) := by
  have hg : ∀ x : Canon.geometricRealization P.faceComplex,
      vertexMap f x.1 = restrictVertices Q (f (toSpace P x)).1 := fun x => dif_pos x.2
  refine (PL.isPiecewiseAffineOn_iff_forall_isAffineSelectionAt _).2 ⟨?_, fun x => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_restrictVertices.comp (continuous_subtype_val.comp
      (hf.comp (toSpace P).continuous))).congr fun x => (hg x).symm
  · classical
    obtain ⟨u, hu, A, hA⟩ := hPL (toSpace P x)
    refine ⟨toSpace P ⁻¹' u, (toSpace P).continuous.continuousAt.preimage_mem_nhds hu,
      A.image fun a => (restrictVertices Q).toAffineMap.comp
        (a.comp (extendVertices (P := P)).toAffineMap), fun y hy => ?_⟩
    obtain ⟨a, ha, hfa⟩ := hA _ hy
    exact ⟨_, mem_image_of_mem _ ha, (hg y).trans (congrArg (restrictVertices Q) hfa)⟩

theorem mapsTo_vertexMap (f : P.Space → Q.Space) :
    Set.MapsTo (vertexMap f) (Canon.geometricRealization P.faceComplex)
      (Canon.geometricRealization Q.faceComplex) := fun x hx => by
  rw [vertexMap, dif_pos hx]
  exact restrictVertices_mem _

theorem vertexMap_vertexMap {f : P.Space → Q.Space} {g : Q.Space → P.Space}
    (hgf : ∀ y, g (f y) = y) {x : P.vertexFinset → ℝ}
    (hx : x ∈ Canon.geometricRealization P.faceComplex) : vertexMap g (vertexMap f x) = x := by
  rw [vertexMap, dif_pos (mapsTo_vertexMap f hx)]
  simp only [vertexMap, dif_pos hx, toSpace_restrictVertices, hgf]
  exact restrictVertices_extendVertices x

/-- An isomorphism as a piecewise linear homeomorphism of abstract complexes. -/
def Iso.toPLHomeomorph (e : P.Iso Q) : Canon.PLHomeomorph P.faceComplex Q.faceComplex where
  toFun := vertexMap e.toHomeomorph
  invFun := vertexMap e.toHomeomorph.symm
  mapsTo := mapsTo_vertexMap _
  mapsTo_inv := mapsTo_vertexMap _
  leftInvOn _ hx := vertexMap_vertexMap e.toHomeomorph.symm_apply_apply hx
  rightInvOn _ hy := vertexMap_vertexMap e.toHomeomorph.apply_symm_apply hy
  isPiecewiseAffineOn := isPiecewiseAffineOn_vertexMap e.toHomeomorph.continuous e.isPL
  isPiecewiseAffineOn_inv :=
    isPiecewiseAffineOn_vertexMap e.toHomeomorph.symm.continuous e.isPL_symm

theorem rename_baseFaces_faceComplex :
    rename (Function.Embedding.subtype (· ∈ P.vertexFinset))
      (Canon.Stellar.baseFaces P.faceComplex) = insert ∅ P.faces := by
  ext s
  constructor
  · rintro ⟨t, ht | ht, rfl⟩
    · exact Or.inl (by subst ht; rfl)
    · exact Or.inr (by
        have ht' : t.map (Function.Embedding.subtype _) ∈ P.faces := ht
        simpa [map_eq_image] using ht')
  · rintro (rfl | hs)
    · exact ⟨∅, Or.inl rfl, rfl⟩
    · refine ⟨s.subtype _, Or.inr ?_, ?_⟩
      all_goals
        have h : (s.subtype (· ∈ P.vertexFinset)).map (Function.Embedding.subtype _) = s :=
          subtype_map_of_mem fun v hv => subset_vertexFinset hs hv
      · show Finset.map _ _ ∈ P.faces
        rwa [h]
      · simpa [map_eq_image] using h

theorem isFiniteComplex_insert_faces (P : StratifiedComplex L c) :
    IsFiniteComplex (insert ∅ P.faces) where
  empty_mem := Set.mem_insert _ _
  mem_of_subset {s t} hs hts := by
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact Set.mem_insert _ _
    · rcases hs with rfl | hs
      · exact absurd (subset_empty.1 hts) ht.ne_empty
      · exact Or.inr (P.isSome_of_subset hs hts ht)
  bounded := ⟨P.vertexFinset, fun t ht => by
    rcases ht with rfl | ht
    · exact empty_subset _
    · exact subset_vertexFinset ht⟩

/-- Isomorphic complexes have a common subdivision: a complex with carriers in both, linked to
both by starrings of edges and renamings, and places of its vertices between which the
isomorphism is linear. -/
theorem exists_commonSubdivision (e : P.Iso Q) :
    ∃ (A : Set (Finset ℕ)) (car car' : ℕ → Finset ℕ) (ι ι' : Equiv.Perm ℕ) (q r : ℕ → ℕ → ℝ),
      (∀ x ∈ P.vertices, car (ι x) = {x}) ∧ (∀ x ∈ Q.vertices, car' (ι' x) = {x}) ∧
      CarEquiv ∅ car (rename ι (insert ∅ P.faces)) A ∧
      CarEquiv ∅ car' (rename ι' (insert ∅ Q.faces)) A ∧
      (∀ x ∈ vertexSet A, ∃ y : P.Space, y.1 = q x ∧ (e.toHomeomorph y).1 = r x ∧
        P.support (q x) = car x ∧ Q.support (r x) = car' x) ∧
      ∀ t ∈ A, ∀ a : ℕ → ℝ, (∀ x ∈ t, 0 ≤ a x) → ∑ x ∈ t, a x = 1 →
        ∃ y : P.Space, y.1 = ∑ x ∈ t, a x • q x ∧
          (e.toHomeomorph y).1 = ∑ x ∈ t, a x • r x := by
  classical
  obtain ⟨A, car, car', ι, ι', p, hι, hι', hA, hA', hp⟩ :=
    exists_positionedSubdivision (P := (∅ : Finset ℕ))
      (Function.Embedding.subtype (· ∈ P.vertexFinset))
      (Function.Embedding.subtype (· ∈ Q.vertexFinset)) e.toPLHomeomorph
  simp only [rename_baseFaces_faceComplex] at hι hι' hA hA'
  have hgen : ∀ {x}, x ∈ Canon.geometricRealization P.faceComplex → ∃ y : P.Space,
      y.1 = extendVertices x ∧
        (e.toHomeomorph y).1 = extendVertices (e.toPLHomeomorph.toFun x) := fun {x} hx =>
    ⟨toSpace P ⟨x, hx⟩, rfl, by
      change _ = extendVertices (vertexMap e.toHomeomorph x)
      rw [vertexMap, dif_pos hx, extendVertices_restrictVertices]⟩
  have hlink : ∀ {R : StratifiedComplex L c} (v : ℕ), v ∈ R.vertices →
      v ∈ vertexSet (insert ∅ R.faces) := fun v hv => Set.mem_insert_of_mem _ hv
  refine ⟨A, car, car', ι, ι', fun x => extendVertices (p x),
    fun x => extendVertices (e.toPLHomeomorph.toFun (p x)), fun x hx => (hι.2 x (hlink x hx)).2,
    fun x hx => (hι'.2 x (hlink x hx)).2, hA, hA', fun x hx => ?_, fun t ht a ha hsum => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := hgen (hp.mem_realization x hx)
    refine ⟨y, hy, hy', ?_, ?_⟩
    · rw [← map_filter_ne_zero, hp.car_eq x hx, map_eq_image]
    · rw [← map_filter_ne_zero, hp.car'_eq x hx, map_eq_image]
  · have hmem : ∑ x ∈ t, a x • p x ∈ Canon.geometricRealization P.faceComplex := by
      obtain ⟨F, hF, hFt⟩ : t.biUnion car ∈ rename _ _ := hp.carried t ht
      have hvert : ∀ x ∈ t, x ∈ vertexSet A := fun x hx =>
        (hA.isFiniteComplex ((isFiniteComplex_insert_faces P).rename ι)).subset_vertexSet ht hx
      obtain ⟨x₀, hx₀, -⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
      have hsupp : ∀ x ∈ t, p x ∈ Canon.closedSimplex F := fun x hx => by
        obtain ⟨_, -, hps, -⟩ := Set.mem_iUnion₂.1 (hp.mem_realization x (hvert x hx))
        refine ⟨hps, fun v hv => by_contra fun hne => hv ?_⟩
        have hmem : v.1 ∈ t.biUnion car := mem_biUnion.2 ⟨x, hx, hp.car_eq x (hvert x hx) ▸
          mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hne⟩)⟩
        obtain ⟨w, hw, hwv⟩ := mem_image.1
          ((show F.image (Function.Embedding.subtype _) = t.biUnion car from hFt).symm ▸ hmem)
        exact Subtype.ext hwv ▸ hw
      rcases hF with rfl | hF
      · obtain ⟨h, h0⟩ := hsupp x₀ hx₀
        exact absurd h.2 (by simp [sum_eq_zero fun v _ => h0 v (notMem_empty v)])
      · refine Set.mem_iUnion₂.2 ⟨F, hF, (convex_stdSimplex ℝ _).sum_mem ha hsum fun x hx =>
          (hsupp x hx).1, fun v hv => ?_⟩
        rw [Finset.sum_apply, sum_eq_zero fun x hx => by simp [(hsupp x hx).2 v hv]]
    obtain ⟨y, hy, hy'⟩ := hgen hmem
    refine ⟨y, ?_, ?_⟩
    · rw [hy, map_sum]
      simp only [map_smul]
    · rw [hy', hp.linear t ht a ha hsum, map_sum]
      simp only [map_smul]

end DefectTQFT.StratifiedComplex
