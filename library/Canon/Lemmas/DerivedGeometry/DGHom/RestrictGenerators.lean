import Canon.Lemmas.DerivedGeometry.DGHom.Obstruction
import Canon.Lemmas.DerivedGeometry.DGHom.FiniteMaps

/-!
# Restricting maps to some of the generators

Let `h` send the generators of a semifree module `M'` injectively to generators of `M`, compatibly
with degrees and differentials, so that it gives an inclusion `M' → M`.  Maps out of `M'` extend
with any values on the remaining generators.  Over a connective algebra restriction along the
inclusion is bijective on homotopy classes of maps of degree `n` into a module without homology
above degree `b`, provided all remaining generators have degree greater than `b + 1 - n`.

## Main results

* `DerivedGeometry.SemifreeModule.exists_comp_mapBasis`: extension of maps.
* `DerivedGeometry.SemifreeModule.homClass_eq_zero_of_gen_eq_zero`: a class killed on the low
  generators vanishes.
* `DerivedGeometry.SemifreeModule.bijective_precompClass_mapBasis`: restriction is bijective.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

open DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- The differential of maps commutes with composition before a cycle of degree zero. -/
theorem DGModule.homD_comp_cycle {L M N : DGModule A} (ι : homCycles L M 0) (n : ℤ)
    (g : M.carrier →+ N.carrier) :
    homD L N n (g.comp ι.1) = (homD M N n g).comp ι.1 :=
  AddMonoidHom.ext fun x => by
    simp only [homD_apply, AddMonoidHom.comp_apply, homCycles_zero_d ι]

namespace SemifreeModule

variable {M' M : SemifreeModule A} {W : DGModule A} (h : M'.basis → M.basis)
  (hdeg : ∀ i, M.degree (h i) = M'.degree i)
  (hδ : ∀ i, M.differential (h i) = Finsupp.mapDomain h (M'.differential i))

/-- A map of degree `n` restricted along a map of generators has degree `n`. -/
theorem comp_mapBasis_mem {n : ℤ} {g : M.toDGModule.carrier →+ W.carrier}
    (hg : g ∈ gradedHom M.toDGModule W n) :
    g.comp (toHomCycle (mapBasis h hdeg hδ)).1 ∈ gradedHom M'.toDGModule W n := by
  simpa using comp_mem_gradedHom hg (toHomCycle (mapBasis h hdeg hδ)).2.1

/-- A restriction on a generator. -/
theorem comp_mapBasis_gen (g : M.toDGModule.carrier →+ W.carrier) (i : M'.basis) :
    g.comp (toHomCycle (mapBasis h hdeg hδ)).1 (M'.gen i).val = g (M.gen (h i)).val :=
  congrArg g (mapBasis_gen h hdeg hδ i)

/-- **Extension.**  A map out of the smaller module extends with given values on the remaining
generators. -/
theorem exists_comp_mapBasis (hh : Function.Injective h) {n : ℤ}
    {g : M'.toDGModule.carrier →+ W.carrier} (hg : g ∈ gradedHom M'.toDGModule W n)
    (w : M.basis → W.carrier) (hw : ∀ i, w i ∈ W.deg (M.degree i + n)) :
    ∃ G ∈ gradedHom M.toDGModule W n, G.comp (toHomCycle (mapBasis h hdeg hδ)).1 = g ∧
      ∀ i, i ∉ Set.range h → G (M.gen i).val = w i := by
  classical
  let v : M.basis → W.carrier := Function.extend h (fun j => g (M'.gen j).val) w
  have hv : ∀ i, v i ∈ W.deg (M.degree i + n) := fun i => by
    by_cases hi : i ∈ Set.range h
    · obtain ⟨j, rfl⟩ := hi
      rw [show v (h j) = g (M'.gen j).val from hh.extend_apply _ _ j, hdeg]
      exact hg.1 (M'.gen j).mem
    · rw [show v i = w i from Function.extend_apply' _ _ i hi]
      exact hw i
  refine ⟨M.extendDeg n v, extendDeg_mem n hv, AddMonoidHom.ext fun x =>
    apply_congr (comp_mapBasis_mem h hdeg hδ (extendDeg_mem n hv)) hg x fun j _ => ?_,
    fun i hi => ?_⟩
  · rw [comp_mapBasis_gen, extendDeg_gen]
    exact hh.extend_apply _ _ j
  · rw [extendDeg_gen]
    exact Function.extend_apply' _ _ i hi

variable (hA : ∀ e < 0, A.deg e = ⊥) {b : ℤ} (hW : ∀ m, b < m → W.HomologyVanishes m)
include hW

/-- Cocycles lift in the degrees where the target has no homology. -/
theorem liftsCocycles_of_lt {n q : ℤ} (hq : b < q + n) : M.LiftsCocycles W n q :=
  fun φ hφ _ _ => ⟨0, fun _ _ => zero_mem _, fun _ _ => rfl, fun i hi => by
    rw [show M.extendDeg 0 0 (M.differential i) = (0 : W.carrier) from
      extendDeg_eq_zero _ fun _ _ => rfl, sub_zero]
    exact hW _ hq (hφ i hi)⟩

include hA

/-- A cycle that is zero on the generators of degree at most `b - n` is null-homotopic. -/
theorem homClass_eq_zero_of_gen_eq_zero {n : ℤ} (f : homCycles M.toDGModule W n)
    (hf : ∀ i, M.degree i ≤ b - n → f.1 (M.gen i).val = 0) : homClass f = 0 := by
  obtain ⟨g, hg, hd, -⟩ := exists_homD_eq (a := f) hA (q₀ := b - n)
    (fun q hq => liftsCocycles_of_lt hW (by omega)) (h₀ := 0) (zero_mem _)
    fun i hi => by rw [map_zero, AddMonoidHom.zero_apply, hf i hi]
  exact (homClass_eq_zero_iff f).2 ⟨g, hg, hd⟩

omit hA hW

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M' M : SemifreeModule R.obj}
  {W : DGModule R.obj} (h : M'.basis → M.basis)
  (hdeg : ∀ i, M.degree (h i) = M'.degree i)
  (hδ : ∀ i, M.differential (h i) = Finsupp.mapDomain h (M'.differential i))

/-- **Restriction to the low generators is bijective.** -/
theorem bijective_precompClass_mapBasis (hR : ∀ e < 0, R.obj.deg e = ⊥) {b : ℤ}
    (hW : ∀ m, b < m → W.HomologyVanishes m) (hh : Function.Injective h) {n : ℤ}
    (hout : ∀ i, i ∉ Set.range h → b + 1 - n < M.degree i) :
    Function.Bijective (precompClass (N := W) (toHomCycle (mapBasis h hdeg hδ)) n) := by
  let ι := toHomCycle (mapBasis h hdeg hδ)
  have hlow : ∀ i, M.degree i ≤ b + 1 - n → i ∈ Set.range h := fun i hi =>
    by_contra fun hn => (hout i hn).not_ge hi
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨g, hg, hgd⟩ := (homClass_eq_zero_iff _).1 hy
    obtain ⟨G, hG, hGι, -⟩ := exists_comp_mapBasis h hdeg hδ hh hg 0 fun _ => zero_mem _
    have hD : homD M.toDGModule W (n + 1) G ∈ homCycles M.toDGModule W n :=
      homBoundaries_le_homCycles n ⟨G, hG, rfl⟩
    have h0 : homClass (f - ⟨_, hD⟩) = 0 :=
      homClass_eq_zero_of_gen_eq_zero hR hW _ fun i hi => by
        obtain ⟨j, rfl⟩ := hlow i (by omega)
        have e := DFunLike.congr_fun (((congrArg _ hGι).trans hgd).symm.trans
          (homD_comp_cycle ι (n + 1) G)) (M'.gen j).val
        refine sub_eq_zero.2 ?_
        exact ((comp_mapBasis_gen h hdeg hδ f.1 j).symm.trans e).trans
          (comp_mapBasis_gen h hdeg hδ _ j)
    refine (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).trans h0
    exact ⟨G, hG, by simp⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨G, hG, hGι, -⟩ := exists_comp_mapBasis h hdeg hδ hh f.2.1 0 fun _ => zero_mem _
    have hcyc : homD M.toDGModule W n G ∈ homCycles M.toDGModule W (n - 1) :=
      ⟨homD_mem _ _ hG, homD_homD _ _ n G⟩
    obtain ⟨g, hg, hgd, hgeq⟩ := exists_homD_eq (a := ⟨_, hcyc⟩) hR (q₀ := b + 1 - n)
      (fun q hq => liftsCocycles_of_lt hW (by omega)) (h₀ := 0) (zero_mem _) fun i hi => by
        obtain ⟨j, rfl⟩ := hlow i hi
        rw [map_zero, AddMonoidHom.zero_apply]
        have e := DFunLike.congr_fun ((homD_comp_cycle ι n G).symm.trans
          ((congrArg _ hGι).trans (show homD M'.toDGModule W n f.1 = 0 from f.2.2))) (M'.gen j).val
        exact ((comp_mapBasis_gen h hdeg hδ _ j).symm.trans e).symm
    rw [sub_add_cancel] at hg hgd
    have hc : G - g ∈ homCycles M.toDGModule W n :=
      ⟨sub_mem (H := gradedHom M.toDGModule W n) hG hg, by
      show homD M.toDGModule W n (G - g) = 0
      rw [map_sub]
      exact sub_eq_zero.2 hgd.symm⟩
    refine ⟨homClass ⟨_, hc⟩, ?_⟩
    let δ : homCycles M'.toDGModule W n :=
      ⟨(G - g).comp ι.1, comp_mem_homCycles (zero_add n) hc ι.2⟩ - f
    have hδ0 : homClass δ = 0 := homClass_eq_zero_of_gen_eq_zero hR hW δ fun j hj => by
      show (G - g).comp ι.1 (M'.gen j).val - f.1 (M'.gen j).val = 0
      rw [AddMonoidHom.sub_comp, AddMonoidHom.sub_apply, hGι,
        show g.comp ι.1 (M'.gen j).val = 0 from (comp_mapBasis_gen h hdeg hδ g j).trans
          (hgeq (h j) (by have := hdeg j; omega)), sub_zero, sub_self]
    exact eq_of_sub_eq_zero hδ0

end SemifreeModule

end DerivedGeometry
