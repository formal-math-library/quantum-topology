/-
The triangulation of a labelled glued system.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Simplicial
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeNumbering

/-!
# Triangulations from labellings

In a glued system with numbers that increase, agree and glue, the space is the realisation of
the complex of the sets of numbers.  Unlike in
`DefectTQFT.TetraSystem.IsVertexNumbering`, a number may stand at different positions.  The
numbers of the free faces can be made to increase with a given function of their points.

## Main definitions

* `FieldTheoryResults.Orbifold.Separates T v`: equal coordinates on the numbers give glued points.
* `FieldTheoryResults.Orbifold.HasFullRim T v`: numbers of free faces come first, and several of them in
  one tetrahedron are those of one free face.

## Main results

* `FieldTheoryResults.Orbifold.exists_rimNumbering`: numbers in the order of the points on the free faces.
* `FieldTheoryResults.Orbifold.exists_triangulation_of_labelling`: the triangulation.
-/

open Function Set Topology
open DefectTQFT DefectTQFT.TetraSystem
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- Points with equal coordinates on the numbers are glued. -/
def Separates (T : TetraSystem W B) {N : ℕ} (v : Fin T.card → Fin 4 → Fin N) : Prop :=
  ∀ t t' (y y' : stdSimplex ℝ (Fin 4)), stdSimplex.map (v t) y = stdSimplex.map (v t') y' →
    EqvGen T.Glue (t, y) (t', y')

/-- The numbers of free faces come first in every tetrahedron, and those in one tetrahedron are
numbers of one free face. -/
structure HasFullRim (T : TetraSystem W B) {N : ℕ} (v : Fin T.card → Fin 4 → Fin N) : Prop where
  /-- They come first. -/
  first : ∀ t p q, p < q → IsRimLabel T v (v t q) → IsRimLabel T v (v t p)
  /-- They lie on one free face. -/
  exists_free : ∀ t (P : Finset (Fin 4)), P.Nonempty → (∀ p ∈ P, IsRimLabel T v (v t p)) →
    ∃ a, T.mate a = none ∧ ∀ p ∈ P, ∃ l, v t p = v a.1 (a.2.succAbove l)

variable {T : TetraSystem W B} {N : ℕ} {v : Fin T.card → Fin 4 → Fin N}

/-- A round gives numbers that separate, with full rim. -/
theorem IsRelativeRound.exists_separating {T₀ : TetraSystem W B}
    {u : Fin T₀.card → Flag → Fin T.card} (hR : IsRelativeRound T₀ T u) (hT₀ : T₀.IsGlued)
    (hinj : ∀ c, Injective fun i => cellPoint T₀ c {i}) {o : W → ℕ}
    (hrim : IsSimplicialRim (freeFaces T₀) o) :
    ∃ (N : ℕ) (v : Fin T.card → Fin 4 → Fin N),
      IsLabelling T v ∧ Separates T v ∧ HasFullRim T v := by
  obtain ⟨N, v, hlab, hv⟩ :=
    hR.exists_labelling hT₀ o fun a ha => hrim.strictMono _ ⟨a, ha, rfl⟩
  refine ⟨N, v, hlab, IsRelativeRound.eqvGen_of_map_eq hR hT₀ hinj hlab hv hrim,
    fun t p q hpq h => ?_, fun t P hP h => ?_⟩ <;> obtain ⟨c, x, rfl⟩ := hR.surjective t
  · exact IsRelativeRound.isRimLabel_of_lt hR hT₀ hv hpq h
  · exact IsRelativeRound.exists_free_of_isRimLabel hR hT₀ hv hP h

section

variable (hlab : IsLabelling T v) (hsep : Separates T v)

include hlab hsep in
/-- **The points are told apart by their coordinates on the numbers.** -/
theorem cell_eq_iff_map_eq (hT : T.IsGlued) (t t' : Fin T.card) (y y' : stdSimplex ℝ (Fin 4)) :
    T.cell t y = T.cell t' y' ↔ stdSimplex.map (v t) y = stdSimplex.map (v t') y' :=
  ⟨fun e => hlab.map_eq (hT (t, y) (t', y') e),
    fun e => T.eq_of_eqvGen_cell (hsep t t' y y' e)⟩

include hlab hsep in
/-- Vertices with one number are one point, and vertices at one point have one number. -/
theorem cellPoint_singleton_eq_iff (hT : T.IsGlued) (t t' : Fin T.card) (p p' : Fin 4) :
    cellPoint T t {p} = cellPoint T t' {p'} ↔ v t p = v t' p' := by
  rw [cellPoint, cellPoint, cell_eq_iff_map_eq hlab hsep hT, cellCentre_singleton,
    cellCentre_singleton, stdSimplex.map_vertex, stdSimplex.map_vertex]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  by_contra hne
  have h' := congrArg (fun z : stdSimplex ℝ (Fin N) => (z : Fin N → ℝ) (v t p)) h
  simp [stdSimplex.vertex_coe, hne] at h'

end

/-- **Numbers in the order of the points of the free faces**: if a function increases along the
free faces, the numbers can be chosen so that it increases with the numbers of their vertices. -/
theorem exists_rimNumbering (hT : T.IsGlued) (hlab : IsLabelling T v) (hsep : Separates T v)
    (hfull : HasFullRim T v) (o : W → ℕ)
    (ho : ∀ a, T.mate a = none →
      StrictMono fun i : Fin 3 => o (faceMapping T a (stdSimplex.vertex i))) :
    ∃ v' : Fin T.card → Fin 4 → Fin N, IsLabelling T v' ∧ Separates T v' ∧ HasFullRim T v' ∧
      ∀ a b, T.mate a = none → T.mate b = none → ∀ i j,
        o (faceMapping T a (stdSimplex.vertex i)) < o (faceMapping T b (stdSimplex.vertex j)) →
          v' a.1 (a.2.succAbove i) < v' b.1 (b.2.succAbove j) := by
  classical
  choose tt pp hvp using hlab.surjective
  let pt : Fin N → W := fun i => cellPoint T (tt i) {pp i}
  have hpt : ∀ t p, pt (v t p) = cellPoint T t {p} := fun t p =>
    (cellPoint_singleton_eq_iff hlab hsep hT _ _ _ _).2 (hvp _)
  have hface : ∀ (a : Fin T.card × Fin 4) i,
      faceMapping T a (stdSimplex.vertex i) = cellPoint T a.1 {a.2.succAbove i} := fun a i => by
    rw [← cellCentre_singleton, faceMapping_cellCentre a (Finset.singleton_nonempty i),
      Finset.map_singleton]
    rfl
  -- free faces first, in the order of their points
  let code : Fin N → ℕ ×ₗ ℕ ×ₗ Fin N := fun i =>
    if IsRimLabel T v i then toLex (0, toLex (o (pt i), i)) else toLex (1, toLex (0, i))
  have hcode : Injective code := fun i j e => by
    by_cases hi : IsRimLabel T v i <;> by_cases hj : IsRimLabel T v j <;>
      simp [code, hi, hj] at e <;> first | exact e.2 | exact e
  let V : Finset (ℕ ×ₗ ℕ ×ₗ Fin N) := Finset.univ.image code
  have hV : V.card = N := by
    rw [Finset.card_image_of_injective _ hcode, Finset.card_univ, Fintype.card_fin]
  let π : Fin N ≃ Fin N := Equiv.ofBijective
    (fun i => (V.orderIsoOfFin hV).symm ⟨code i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    (Finite.injective_iff_bijective.1 fun i j e =>
      hcode (congrArg Subtype.val ((V.orderIsoOfFin hV).symm.injective e)))
  have hπ : ∀ i j, code i < code j → π i < π j := fun i j h =>
    (V.orderIsoOfFin hV).symm.strictMono h
  have hrim : ∀ i, IsRimLabel T (fun t p => π (v t p)) (π i) ↔ IsRimLabel T v i := fun i =>
    exists_congr fun a => and_congr_right fun _ => exists_congr fun l => π.injective.eq_iff
  refine ⟨fun t p => π (v t p), ⟨fun t p q hpq => hπ _ _ ?_, fun i => ?_, fun a b h i => ?_⟩,
    fun t t' y y' e => hsep t t' y y' ?_, ⟨fun t p q hpq h => ?_, fun t P hP h => ?_⟩,
    fun a b ha hb i j h => hπ _ _ ?_⟩
  · by_cases hq : IsRimLabel T v (v t q)
    · have hp := hfull.first t p q hpq hq
      obtain ⟨a, ha, hl⟩ := hfull.exists_free t {p, q} ⟨p, Finset.mem_insert_self _ _⟩ fun r hr => by
        rcases Finset.mem_insert.1 hr with rfl | hr
        · exact hp
        · exact (Finset.mem_singleton.1 hr) ▸ hq
      obtain ⟨i, hi⟩ := hl p (Finset.mem_insert_self _ _)
      obtain ⟨j, hj⟩ := hl q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      have hij : i < j := Fin.succAbove_lt_succAbove_iff.1 ((hlab.strictMono a.1).lt_iff_lt.1
        (hi ▸ hj ▸ hlab.strictMono t hpq))
      simp only [code, hp, hq, if_true, Prod.Lex.toLex_lt_toLex]
      refine Or.inr ⟨trivial, Or.inl ?_⟩
      rw [hi, hj, hpt, hpt, ← hface, ← hface]
      exact ho a ha hij
    · by_cases hp : IsRimLabel T v (v t p) <;>
        simp [code, hp, hq, Prod.Lex.toLex_lt_toLex, hlab.strictMono t hpq]
  · obtain ⟨t, p, e⟩ := hlab.surjective (π.symm i)
    exact ⟨t, p, by simp only [e, π.apply_symm_apply]⟩
  · exact congrArg π (hlab.agree a b h i)
  · have := congrArg (stdSimplex.map π.symm) e
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply] at this
    simpa [Function.comp_def] using this
  · exact (hrim _).2 (hfull.first t p q hpq ((hrim _).1 h))
  · obtain ⟨a, ha, hl⟩ := hfull.exists_free t P hP fun p hp => (hrim _).1 (h p hp)
    exact ⟨a, ha, fun p hp => (hl p hp).imp fun l hl => congrArg π hl⟩
  · have hai : IsRimLabel T v (v a.1 (a.2.succAbove i)) := ⟨a, ha, i, rfl⟩
    have hbj : IsRimLabel T v (v b.1 (b.2.succAbove j)) := ⟨b, hb, j, rfl⟩
    simp only [code, hai, hbj, if_true, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨trivial, Or.inl (by rw [hpt, hpt, ← hface, ← hface]; exact h)⟩

variable [T2Space W] [CompactSpace W]

/-- **The triangulation of a labelled glued system.** -/
theorem exists_triangulation_of_labelling (hT : T.IsGlued) (hlab : IsLabelling T v)
    (hsep : Separates T v) :
    ∃ (S : TriangulationB W) (σ : Fin T.card ≃ S.Simplex 3) (ι : Fin N → Fin S.numVertices),
      StrictMono ι ∧ Surjective ι ∧ (∀ t p, (σ t).vertex p = ι (v t p)) ∧
        (∀ t, (σ t).toSingular = T.cell t) ∧ ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1 := by
  classical
  let K : AbstractSimplicialComplex (Fin N) :=
    { faces := {s | s.Nonempty ∧ ∃ t, s ⊆ Finset.univ.image (v t)}
      isRelLowerSet_faces := fun s hs =>
        ⟨hs.1, fun r hr hne => ⟨hne, hs.2.imp fun t ht => Finset.Subset.trans hr ht⟩⟩
      singleton_mem := fun i => by
        obtain ⟨t, p, rfl⟩ := hlab.surjective i
        exact ⟨Finset.singleton_nonempty _, t, by simp⟩ }
  have himg : ∀ t, Finset.univ.image (v t) ∈ K.faces := fun t =>
    ⟨Finset.univ_nonempty.image _, t, subset_rfl⟩
  let q : C((Σ _ : Fin T.card, stdSimplex ℝ (Fin 4)), W) :=
    ⟨fun z => T.cell z.1 z.2, continuous_sigma fun t => (T.cell t).continuous⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun x => by
    obtain ⟨t, y, hy⟩ := T.cell_surjective x
    exact ⟨⟨t, y⟩, hy⟩) q.continuous
  let F : C((Σ _ : Fin T.card, stdSimplex ℝ (Fin 4)), K.stdRealization) :=
    ⟨fun z => ⟨(stdSimplex.map (v z.1) z.2 : Fin N → ℝ),
      K.map_mem_realization (v z.1) (himg z.1)
        (fun p => Finset.mem_image_of_mem _ (Finset.mem_univ p)) z.2⟩,
      continuous_sigma fun t =>
        ((continuous_subtype_val.comp (stdSimplex.continuous_map (v t))).subtype_mk _)⟩
  have hF : FactorsThrough F q := fun z z' e => Subtype.ext
    (congrArg (fun x : stdSimplex ℝ (Fin N) => (x : Fin N → ℝ))
      ((cell_eq_iff_map_eq hlab hsep hT _ _ _ _).1 e))
  obtain ⟨Ψ, hΨF⟩ : ∃ Ψ : C(W, K.stdRealization), Ψ.comp q = F :=
    ⟨hq.lift F hF, hq.lift_comp F hF⟩
  have hΨ : ∀ t y, (Ψ (T.cell t y) : Fin N → ℝ) = stdSimplex.map (v t) y := fun t y =>
    congrArg Subtype.val (DFunLike.congr_fun hΨF ⟨t, y⟩)
  have hbij : Bijective Ψ := by
    refine ⟨fun x x' e => ?_, fun z => ?_⟩
    · obtain ⟨t, y, rfl⟩ := T.cell_surjective x
      obtain ⟨t', y', rfl⟩ := T.cell_surjective x'
      have := congrArg Subtype.val e
      rw [hΨ, hΨ] at this
      exact (cell_eq_iff_map_eq hlab hsep hT t t' y y').2 (stdSimplex.ext this)
    · obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2
      obtain ⟨-, t, hst⟩ := hs
      have hout : ∀ i ∉ Finset.univ.image (v t), (z : Fin N → ℝ) i = 0 := fun i hi =>
        hz.2 i fun his => hi (hst his)
      have hsum : ∑ p, (z : Fin N → ℝ) (v t p) = 1 := by
        rw [← hz.1.2, ← Finset.sum_image (g := v t) (f := (z : Fin N → ℝ))
          fun p _ p' _ e => (hlab.strictMono t).injective e]
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hout i hi
      refine ⟨T.cell t ⟨fun p => (z : Fin N → ℝ) (v t p), fun p => hz.1.1 _, hsum⟩,
        Subtype.ext (funext fun i => ?_)⟩
      rw [hΨ]
      by_cases hi : i ∈ Finset.univ.image (v t)
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
        rw [map_apply_of_injective (hlab.strictMono t).injective]
        rfl
      · rw [hout i hi]
        by_contra hne
        obtain ⟨p, hp, -⟩ := exists_weight_of_map_ne hne
        exact hi (hp ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p))
  let Θ : W ≃ₜ K.stdRealization :=
    Ψ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ hbij)
  let S : TriangulationB W := TriangulationB.ofHomeomorph K Θ.symm
  let φ : Fin T.card → S.Simplex 3 := fun t => ⟨Finset.univ.image (v t), himg t,
    (Finset.card_image_of_injective _ (hlab.strictMono t).injective).trans (Finset.card_fin 4)⟩
  have hvert : ∀ t p, (φ t).vertex p = v t p := fun t p =>
    (congrFun (Finset.orderEmbOfFin_unique (φ t).2.2 (f := v t)
      (fun p => Finset.mem_image_of_mem _ (Finset.mem_univ p)) (hlab.strictMono t)) p).symm
  have hφ : Bijective φ := by
    refine ⟨fun t t' e => ?_, fun s => ?_⟩
    · have ev : v t = v t' := funext fun p => by rw [← hvert, ← hvert, e]
      have hc : (Finset.univ.filter fun i => (centre : stdSimplex ℝ (Fin 4)) i = 0).card ≤ 1 := by
        rw [show (Finset.univ.filter fun i => (centre : stdSimplex ℝ (Fin 4)) i = 0) = ∅ from
          Finset.filter_false_of_mem fun i _ => show (1 : ℝ) / 4 ≠ 0 by norm_num]
        simp
      rcases T.cell_injective t t' centre centre hc
        ((cell_eq_iff_map_eq hlab hsep hT t t' _ _).2 (by rw [ev])) with he | ⟨j, -, -, hj, -⟩
      · exact he.1
      · exact absurd hj (show (1 : ℝ) / 4 ≠ 0 by norm_num)
    · obtain ⟨-, t, ht⟩ := s.2.1
      exact ⟨t, Subtype.ext (Finset.eq_of_subset_of_card_le ht
        (le_of_eq ((φ t).2.2.trans s.2.2.symm))).symm⟩
  refine ⟨S, Equiv.ofBijective φ hφ, id, strictMono_id, surjective_id, hvert,
    fun t => ContinuousMap.ext fun y => ?_, fun s hs => hs.2⟩
  show Θ.symm ⟨stdSimplex.map (φ t).vertex y, _⟩ = T.cell t y
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext ((congrArg (fun f => (stdSimplex.map f y : Fin N → ℝ))
    (funext (hvert t))).trans (hΨ t y).symm)

end FieldTheoryResults.Orbifold

end
