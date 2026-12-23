/-
Realisations of monomorphisms and compact subsets of a realisation.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.Extend

/-!
# Subcomplexes of a realisation

* `SSet.toTop_map_injective`, `SSet.isClosedEmbedding_toTop_map`: the realisation of a
  monomorphism is a closed embedding.
* `SSet.simplexMap_mem_range_toTop_map_iff`: the cells in the realisation of a subcomplex.
* `SSet.exists_finite_cells`: a compact set meets only finitely many cells.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits

namespace SSet

variable {X Y : SSet.{u}}

/-- The image of a nondegenerate simplex under a monomorphism is nondegenerate. -/
theorem app_mem_nonDegenerate_of_mono (φ : X ⟶ Y) [Mono φ] {n : ℕ} (y : X.nonDegenerate n) :
    φ.app (op ⦋n⦌) y.1 ∈ Y.nonDegenerate n :=
  (nonDegenerate_iff_of_mono φ y.1).2 y.2

/-- A monomorphism is injective on simplices. -/
theorem app_injective_of_mono (φ : X ⟶ Y) [Mono φ] (n : SimplexCategoryᵒᵖ) :
    Function.Injective (φ.app n) :=
  (mono_iff_injective _).1 inferInstance

/-- The realisation of a monomorphism is injective. -/
theorem toTop_map_injective (φ : X ⟶ Y) [Mono φ] : Function.Injective (SSet.toTop.map φ) := by
  intro a b hab
  obtain ⟨p, t, hp, hpa⟩ := exists_cell a
  obtain ⟨q, s, hq, hqb⟩ := exists_cell b
  generalize cellDim a = n at p t hp hpa
  generalize cellDim b = m at q s hq hqb
  subst hpa hqb
  rw [toTop_map_simplexMap, toTop_map_simplexMap] at hab
  have h := eq_of_simplexMap_eq ⟨_, app_mem_nonDegenerate_of_mono φ p⟩
    ⟨_, app_mem_nonDegenerate_of_mono φ q⟩ t s hp hq hab
  obtain rfl : n = m := congrArg Sigma.fst h
  have h' := eq_of_heq (Sigma.mk.inj h).2
  obtain rfl : p = q := Subtype.ext (app_injective_of_mono φ _
    (congrArg (fun r => r.1.1) h'))
  obtain rfl : t = s := congrArg Prod.snd h'
  rfl

/-- The realisation of a monomorphism maps closed sets to closed sets. -/
theorem isClosed_image_toTop_map (φ : X ⟶ Y) [Mono φ] {C : Set (SSet.toTop.obj X)}
    (hC : IsClosed C) : IsClosed (SSet.toTop.map φ '' C) := by
  refine isClosed_iff_simplexMap.2 fun n τ => ?_
  let J := Σ k : Fin (n + 1),
    { i : ⦋k.1⦌ ⟶ ⦋n⦌ // ∃ σ, φ.app (op ⦋k.1⦌) σ = Y.map i.op τ.1 }
  have : Finite J := inferInstance
  let S : J → Set (_root_.stdSimplex ℝ (Fin (n + 1))) := fun j =>
    _root_.stdSimplex.map j.2.1 '' (simplexMap j.2.2.choose ⁻¹' C)
  have hS : ∀ j, IsClosed (S j) := fun j =>
    ((hC.preimage (simplexMap j.2.2.choose).continuous).isCompact.image
      (_root_.stdSimplex.continuous_map _)).isClosed
  have heq : simplexMap τ.1 ⁻¹' (SSet.toTop.map φ '' C) = ⋃ j, S j := by
    ext t
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨z, hz, hzt⟩
      obtain ⟨k, m, i, e, w, y, hi, he, hw, hiw, hy⟩ := exists_normalForm τ.1 t
      obtain ⟨y', v, hv, hyv⟩ := exists_cell z
      generalize cellDim z = m' at y' v hv hyv
      subst hyv
      rw [toTop_map_simplexMap] at hzt
      have h := eq_of_simplexMap_eq ⟨_, app_mem_nonDegenerate_of_mono φ y'⟩ y v
        (_root_.stdSimplex.map e w) hv (stdSimplex_map_pos_of_epi e hw)
        (by rw [hzt, ← simplexMap_map, ← hy, simplexMap_map, hiw])
      obtain rfl : m' = m := congrArg Sigma.fst h
      have h' := eq_of_heq (Sigma.mk.inj h).2
      have hy' : φ.app _ y'.1 = y.1 := congrArg (fun r => r.1.1) h'
      have hv' : v = _root_.stdSimplex.map e w := congrArg Prod.snd h'
      have hσ : φ.app (op ⦋k⦌) (X.map e.op y'.1) = Y.map i.op τ.1 := by
        rw [hy, ← hy']
        exact NatTrans.naturality_apply φ e.op y'.1
      have hk : k ≤ n := by simpa using Fintype.card_le_of_injective _ hi.injective
      let j : J := ⟨⟨k, by omega⟩, i, X.map e.op y'.1, hσ⟩
      refine ⟨j, w, ?_, hiw⟩
      change simplexMap j.2.2.choose w ∈ C
      rw [show j.2.2.choose = X.map e.op y'.1 from
        app_injective_of_mono φ _ (j.2.2.choose_spec.trans hσ.symm), simplexMap_map, ← hv']
      exact hz
    · rintro ⟨j, w, hw, rfl⟩
      refine ⟨simplexMap j.2.2.choose w, hw, ?_⟩
      rw [toTop_map_simplexMap, j.2.2.choose_spec, simplexMap_map]
  rw [heq]
  exact isClosed_iUnion_of_finite hS

/-- The realisation of a monomorphism is a closed embedding. -/
theorem isClosedEmbedding_toTop_map (φ : X ⟶ Y) [Mono φ] :
    Topology.IsClosedEmbedding (SSet.toTop.map φ) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (SSet.toTop.map φ).hom.continuous
    (toTop_map_injective φ) fun _ hC => isClosed_image_toTop_map φ hC

/-- An interior point of a nondegenerate simplex lies in the realisation of a subcomplex exactly
when the simplex does. -/
theorem simplexMap_mem_range_toTop_map_iff (A : X.Subcomplex) {n : ℕ} (y : X.nonDegenerate n)
    (t : _root_.stdSimplex ℝ (Fin (n + 1))) (ht : ∀ j, 0 < t j) :
    simplexMap y.1 t ∈ Set.range (SSet.toTop.map A.ι) ↔ y.1 ∈ A.obj (op ⦋n⦌) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨a', s, hs, has⟩ := exists_cell a
    generalize cellDim a = m at a' s hs has
    subst has
    rw [toTop_map_simplexMap] at ha
    have h := eq_of_simplexMap_eq ⟨_, app_mem_nonDegenerate_of_mono A.ι a'⟩ y s t hs ht ha
    obtain rfl : m = n := congrArg Sigma.fst h
    rw [← congrArg (fun r => r.1.1) (eq_of_heq (Sigma.mk.inj h).2)]
    exact a'.1.2
  · intro hy
    exact ⟨simplexMap (X := (A : SSet.{u})) ⟨y.1, hy⟩ t, toTop_map_simplexMap A.ι _ t⟩

/-- The nondegenerate simplices of the cells that meet one simplex are finite in number. -/
theorem finite_cells_simplexMap {n : ℕ} (σ : X _⦋n⦌) :
    ∃ S : Set (Σ m : ℕ, X.nonDegenerate m), S.Finite ∧
      ∀ (m : ℕ) (y : X.nonDegenerate m) (v : _root_.stdSimplex ℝ (Fin (m + 1))),
        (∀ j, 0 < v j) → simplexMap y.1 v ∈ Set.range (simplexMap σ) →
          (⟨m, y⟩ : Σ m : ℕ, X.nonDegenerate m) ∈ S := by
  let J := Σ k : Fin (n + 1), ⦋k.1⦌ ⟶ ⦋n⦌
  choose d e he y hy using fun j : J => X.exists_nonDegenerate (X.map j.2.op σ)
  refine ⟨Set.range fun j => ⟨d j, y j⟩, Set.finite_range _, ?_⟩
  rintro m y' v hv ⟨t, ht⟩
  obtain ⟨k, i, w, hi, hw, hiw⟩ := exists_interior_face t
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective _ hi.injective
  let j : J := ⟨⟨k, by omega⟩, i⟩
  have := he j
  refine ⟨j, ?_⟩
  exact congrArg (fun r : Σ m : ℕ, X.nonDegenerate m × _root_.stdSimplex ℝ (Fin (m + 1)) =>
      (⟨r.1, r.2.1⟩ : Σ m : ℕ, X.nonDegenerate m))
    (eq_of_simplexMap_eq (y j) y' _ v (stdSimplex_map_pos_of_epi (e j) hw) hv
      (by rw [← ht, ← hiw, ← simplexMap_map, ← simplexMap_map, hy j]))

/-- A compact set in the realisation is covered by finitely many nondegenerate simplices. -/
theorem exists_finite_cells {K : Set (SSet.toTop.obj X)} (hK : IsCompact K) :
    ∃ S : Set (Σ n : ℕ, X.nonDegenerate n), S.Finite ∧
      ∀ x ∈ K, ∃ p ∈ S, ∃ t : _root_.stdSimplex ℝ (Fin (p.1 + 1)),
        (∀ j, 0 < t j) ∧ simplexMap p.2.1 t = x := by
  classical
  have := t2Space_toTop (X := X)
  choose c tc htc hc using exists_cell (X := X)
  let cl : SSet.toTop.obj X → Σ n : ℕ, X.nonDegenerate n := fun x => ⟨_, c x⟩
  let pt : cl '' K → SSet.toTop.obj X := fun p => p.2.choose
  have hpt : ∀ p, pt p ∈ K ∧ cl (pt p) = p.1 := fun p => p.2.choose_spec
  have hclosed : ∀ T : Set (SSet.toTop.obj X), T ⊆ Set.range pt → IsClosed T := by
    intro T hT
    refine isClosed_iff_simplexMap.2 fun n σ => ?_
    obtain ⟨S, hS, hSσ⟩ := finite_cells_simplexMap σ.1
    have hfin : (T ∩ Set.range (simplexMap σ.1)).Finite := by
      refine ((hS.preimage Subtype.val_injective.injOn).image pt).subset ?_
      rintro x ⟨hxT, hxσ⟩
      obtain ⟨p, rfl⟩ := hT hxT
      refine ⟨p, ?_, rfl⟩
      rw [Set.mem_preimage, ← (hpt p).2]
      exact hSσ _ _ _ (htc (pt p)) ((hc (pt p)).symm ▸ hxσ)
    rw [← Set.preimage_inter_range]
    exact hfin.isClosed.preimage (simplexMap σ.1).continuous
  refine ⟨cl '' K, ?_, fun x hx => ⟨cl x, Set.mem_image_of_mem cl hx, tc x, htc x, hc x⟩⟩
  have hdisc : DiscreteTopology (Set.range pt) := discreteTopology_iff_forall_isClosed.2 fun s =>
    ⟨(hclosed (Subtype.val '' s) (Subtype.coe_image_subset _ s)).preimage continuous_subtype_val |>
      fun h => (Set.preimage_image_eq s Subtype.val_injective ▸ h).isOpen_compl⟩
  have hcompact : IsCompact (Set.range pt) :=
    hK.of_isClosed_subset (hclosed _ subset_rfl) (by rintro _ ⟨p, rfl⟩; exact (hpt p).1)
  refine ((hcompact.finite ⟨hdisc⟩).image cl).subset fun p hp => ?_
  exact ⟨pt ⟨p, hp⟩, Set.mem_range_self _, (hpt ⟨p, hp⟩).2⟩

end SSet
