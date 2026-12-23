/-
Signed relations of generators as maps of complexes.
-/
import Canon.FloerApplications.ContactIndependence.SignedRelation
import Canon.Lemmas.FloerApplications.ContactIndependence.ScalarMaps
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Mathlib.Tactic

/-!
# Signed relations as maps of complexes

A relation of generators with signs sends a generator at a level to a sum of generators at the same
level.  Without differentials it induces a map of the homology.

## Main results

* `FarFloer.ContactIndependence.levelMap_signedPointCoefficient_single`: the value at a generator.
* `FarFloer.ContactIndependence.exists_inducesOnHomology_signed`: the map of the homology.
* `FarFloer.ContactIndependence.exists_inducesOnHomology_ne`: one that is no multiple of the
  identity.
* `FarFloer.ContactIndependence.existsUnique_isInducedBySignedRelation_iff`: a signed relation
  induces a map of the Floer groups exactly where it is a map of complexes.
-/

open scoped Polynomial
open FloerAnalysis HeegaardFloer

noncomputable section

namespace FarFloer.ContactIndependence

variable {G G' : Type*} [Fintype G'] {L : Set ℤ}

/-- A matching with signs keeps the level. -/
theorem levelMap_signedPointCoefficient_single (r : G → G' → Prop) (ε : G → G' → ℤˣ) (x) (j : L) :
    levelMap (signedPointCoefficient r ε) L (Finsupp.single (x, j) 1) =
      ∑ y : G', Finsupp.single (y, j) (signedPointCoefficient r ε x y 0) := by
  rw [levelMap, Finsupp.linearCombination_single, one_smul]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map ⟨fun y : G' => (y, j),
    fun a b h => congrArg Prod.fst h⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun y _ => ?_
    show Finsupp.single (y, j) (signedPointCoefficient r ε x y ((j : ℤ) - j)) = _
    rw [sub_self]
  · intro p hp
    have h : signedPointCoefficient r ε x p.1 ((j : ℤ) - p.2) ≠ 0 := fun h => hp (by simp [h])
    simp only [signedPointCoefficient, ne_eq, ite_eq_right_iff, not_forall] at h
    obtain ⟨⟨h, -⟩, -⟩ := h
    exact Finset.mem_coe.2 (Finset.mem_map.2
      ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Subtype.ext (sub_eq_zero.1 h))⟩)

/-- Without differentials every matching with signs induces a map. -/
theorem exists_inducesOnHomology_signed (r : G → G' → Prop) (ε : G → G' → ℤˣ) {c : G → G → ℤ → ℤ}
    {c' : G' → G' → ℤ → ℤ} (hc : ∀ x y n, c x y n = 0) (hc' : ∀ x y n, c' x y n = 0) :
    ∃ m, InducesOnHomology (cG := c) (cG' := c') (L := L)
      (levelMap (signedPointCoefficient r ε) L) m := by
  refine exists_inducesOnHomology ?_ (Finsupp.lhom_ext fun p t => ?_)
  · rw [show levelDifferential c L = 0 from Finsupp.lhom_ext fun p t => by
        simp [levelDifferential, hc],
      show levelDifferential c' L = 0 from Finsupp.lhom_ext fun p t => by
        simp [levelDifferential, hc'], LinearMap.comp_zero, LinearMap.zero_comp]
  · obtain ⟨x, j⟩ := p
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    refine congrArg (t • ·) ?_
    simp only [LinearMap.comp_apply]
    rw [levelMap_signedPointCoefficient_single, map_sum, lowerLevel,
      Finsupp.linearCombination_single, one_smul]
    by_cases h : (j : ℤ) - 1 ∈ L
    · rw [dif_pos h, levelMap_signedPointCoefficient_single]
      simp [lowerLevel, h]
    · rw [dif_neg h, map_zero]
      simp [lowerLevel, h]

/-- Where the differential vanishes, two maps that induce the same map of homology agree. -/
private theorem eq_of_inducesOnHomology {c₀ : G → G → ℤ → ℤ} (hd : levelDifferential c₀ L = 0)
    {F F' : (G × L →₀ ℤ) →ₗ[ℤ] (G × L →₀ ℤ)}
    {m : levelHomology c₀ L →ₗ[ℤ[X]] levelHomology c₀ L} (h : InducesOnHomology F m)
    (h' : InducesOnHomology F' m) : F = F' := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨hv₁, e₁⟩ := h.2.2 v fun P => LinearMap.congr_fun hd _
  obtain ⟨hv₂, e₂⟩ := h'.2.2 v fun P => LinearMap.congr_fun hd _
  have e := (Submodule.Quotient.eq _).1 (e₁.symm.trans e₂)
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
    AddSubgroupClass.coe_sub] at e
  erw [hd] at e
  simpa only [LinearMap.range_zero, Submodule.bot_coe, Set.image_singleton, map_zero,
    Submodule.span_singleton_eq_bot.2, Submodule.mem_bot, sub_eq_zero,
    EmbeddingLike.apply_eq_iff_eq] using e

/-- **Different signs**: without differentials the matching of each generator with itself, with
different signs at two generators, induces a map that is no multiple of the identity. -/
theorem exists_inducesOnHomology_ne {r : G' → G' → Prop} (hr : ∀ x y, r x y ↔ y = x) {ε : G' → ℤˣ}
    {c : G' → G' → ℤ → ℤ} (hc : ∀ x y n, c x y n = 0) {x y : G'} (hxy : ε x ≠ ε y) (i : L) :
    ∃ m : levelHomology c L →ₗ[ℤ[X]] levelHomology c L,
      InducesOnHomology (levelMap (signedPointCoefficient r fun x _ => ε x) L) m ∧
        ∀ k : ℤ, m ≠ k • LinearMap.id := by
  obtain ⟨m, hm⟩ := exists_inducesOnHomology_signed (L := L) r (fun x _ => ε x) hc hc
  refine ⟨m, hm, fun k hk => hxy (Units.ext ?_)⟩
  have hd : levelDifferential c L = 0 := Finsupp.lhom_ext fun p t => by simp [levelDifferential, hc]
  have key := eq_of_inducesOnHomology hd hm
    (hk ▸ ScalarMaps.inducesOnHomology_smul_id k)
  have hval : ∀ z, (ε z : ℤ) = k := fun z => by
    have h := LinearMap.congr_fun key (Finsupp.single (z, i) 1)
    rw [levelMap_signedPointCoefficient_single, Finset.sum_eq_single z (fun y _ hy => by
      simp [signedPointCoefficient, hr, hy]) (by simp)] at h
    simpa [signedPointCoefficient, hr] using DFunLike.congr_fun h (z, i)
  exact (hval x).trans (hval y).symm

omit [Fintype G'] in
/-- A generator goes to the sum of those related to it, at the same level. -/
theorem levelMap_signedPointCoefficient_eq_finsum (r : G → G' → Prop) (ε : G → G' → ℤˣ) (x : G)
    (i : L) :
    levelMap (signedPointCoefficient r ε) L (Finsupp.single (x, i) 1) =
      ∑ᶠ (y : G') (_ : r x y), Finsupp.single (y, i) (ε x y : ℤ) := by
  classical
  have hinj : Function.Injective fun y : G' => (y, i) := fun _ _ h => congrArg Prod.fst h
  rw [levelMap, Finsupp.linearCombination_single, one_smul, ← finsum_mem_univ,
    finsum_mem_inter_support_eq _ _ (Set.range fun y : G' => (y, i)) ?_, finsum_mem_range hinj]
  · exact finsum_congr fun y => by by_cases h : r x y <;> simp [signedPointCoefficient, h]
  · rw [Set.univ_inter, eq_comm, Set.inter_eq_right]
    rintro ⟨y, j⟩ h
    refine ⟨y, Prod.ext rfl (Subtype.ext (sub_eq_zero.1 (by_contra fun hij => h ?_)))⟩
    rw [Finsupp.single_eq_zero, signedPointCoefficient, if_neg fun h' => hij h'.1]

omit [Fintype G'] in
/-- The map of chains of a signed relation commutes with `U`. -/
theorem levelMap_signedPointCoefficient_comp_lowerLevel (r : G → G' → Prop) (ε : G → G' → ℤˣ) :
    levelMap (signedPointCoefficient r ε) L ∘ₗ lowerLevel ℤ G L =
      lowerLevel ℤ G' L ∘ₗ levelMap (signedPointCoefficient r ε) L := by
  classical
  refine Finsupp.lhom_ext fun ⟨x, i⟩ c => ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    levelMap_signedPointCoefficient_eq_finsum]
  refine congrArg (c • ·) ?_
  have hs (j : L) : (Function.support fun y : G' => ∑ᶠ _ : r x y,
      (Finsupp.single (y, j) (ε x y : ℤ) : G' × L →₀ ℤ)) = {y | r x y} := by
    ext y
    by_cases h : r x y <;> simp [h]
  have e : lowerLevel ℤ G' L (∑ᶠ (y : G') (_ : r x y), Finsupp.single (y, i) (ε x y : ℤ)) =
      ∑ᶠ (y : G') (_ : r x y), lowerLevel ℤ G' L (Finsupp.single (y, i) (ε x y : ℤ)) := by
    by_cases hf : {y | r x y}.Finite
    · refine ((lowerLevel ℤ G' L).toAddMonoidHom.map_finsum (hf.subset (hs i).subset)).trans ?_
      exact finsum_congr fun y => by by_cases hy : r x y <;> simp [hy]
    · rw [finsum_of_infinite_support ((hs i).symm ▸ hf), map_zero]
      by_cases h : (i : ℤ) - 1 ∈ L
      · refine (finsum_of_infinite_support ((hs ⟨(i : ℤ) - 1, h⟩).symm ▸ hf)).symm.trans
          (finsum_congr fun y => ?_)
        by_cases hy : r x y <;> simp [hy, lowerLevel, h]
      · simp [lowerLevel, h]
  rw [e]
  by_cases h : (i : ℤ) - 1 ∈ L
  · simpa [lowerLevel, h] using levelMap_signedPointCoefficient_eq_finsum r ε x ⟨(i : ℤ) - 1, h⟩
  · simp [lowerLevel, h]

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}

/-- **A signed relation of generators induces a map of the Floer groups exactly where it is a map of
complexes**: the map `F` that sends `[x, i]` to the sum of the `ε x y [y, i]`, `y` related to `x`,
always commutes with `U`; it induces a map, and then just one, if and only if it also commutes with
the differentials. -/
theorem existsUnique_isInducedBySignedRelation_iff {r : D.SymProduct → D'.SymProduct → Prop}
    {ε : D.Generator → D'.Generator → ℤˣ} {o : D.Orientations} {o' : D'.Orientations} {f : Flavour}
    {J : D.StructurePath} {J' : D'.StructurePath} {G : Set D.Generator} {G' : Set D'.Generator}
    {F : (G × f.levels →₀ ℤ) →ₗ[ℤ] (G' × f.levels →₀ ℤ)}
    (hF : ∀ x i, F (Finsupp.single (x, i) 1) =
      ∑ᶠ (y : G') (_ : r x.1.1 y.1.1), Finsupp.single (y, i) (ε x.1 y.1 : ℤ)) :
    (∃! m, IsInducedBySignedRelation r ε o o' f J J' G G' m) ↔
      F ∘ₗ AnalyticDiagram.integralHomology.differential SymmetricProductSpace.mk
          (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J
            (fun _ _ => CoherentOrientation.diskSign o J) f.levels G =
        AnalyticDiagram.integralHomology.differential SymmetricProductSpace.mk
          (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) D'.basepoint J'
            (fun _ _ => CoherentOrientation.diskSign o' J') f.levels G' ∘ₗ F := by
  obtain rfl : levelMap (signedPointCoefficient (fun (x : G) (y : G') => r x.1.1 y.1.1)
      fun x y => ε x.1 y.1) f.levels = F := Finsupp.lhom_ext fun ⟨x, i⟩ c => by
    rw [← Finsupp.smul_single_one, map_smul, map_smul, hF,
      levelMap_signedPointCoefficient_eq_finsum]
  constructor
  · rintro ⟨m, hm, -⟩
    exact hm.1
  · intro h
    obtain ⟨m, hm⟩ := exists_inducesOnHomology h
      (levelMap_signedPointCoefficient_comp_lowerLevel _ _)
    exact ⟨m, hm, fun m' hm' => InducesOnHomology.unique hm' hm⟩

end FarFloer.ContactIndependence

end
