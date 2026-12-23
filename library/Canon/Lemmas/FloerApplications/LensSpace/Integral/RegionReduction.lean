/-
Lemmas only: the blocks of a reduced differential on regions that meet every column once.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.FieldRank
import Canon.Lemmas.FloerApplications.LensSpace.Integral.StaircaseField

/-!
# Regions with one basis element in every column

When a region of the plane contains exactly one basis element over each generator and the entries
of the differential between these are the reductions modulo a prime of those of an integral map,
the rank of the block is that of the reduction.  So free integral homology of rank `p` gives the
region homology of dimension `p` over every prime field.

## Main results

* `FarFloer.LensSpace.blockRank_range_eq_finrank_reduceMod`: the rank of the block.
* `FarFloer.LensSpace.regionDim_eq_of_addEquiv`: the dimension and the number of generators.
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module KnotFloer

variable {G ι : Type*} [Finite ι] {l : ℕ} [Fact l.Prime]
  {D : (G × ℤ →₀ ZMod l) →ₗ[ZMod l] (G × ℤ →₀ ZMod l)} {d : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)}
  {f : ι → G × ℤ} (hf : Function.Injective f)
  (hDd : ∀ x y, D (single (f x) 1) (f y) = ((d (single x 1) y : ℤ) : ZMod l))

omit [Finite ι] in
include hf hDd in
/-- The block on the image of a section is the reduced map. -/
theorem blockRank_range_eq_finrank_reduceMod :
    blockRank D (Set.range f) = finrank (ZMod l) (LinearMap.range (reduceMod d l)) := by
  classical
  let incl : (ι →₀ ZMod l) →ₗ[ZMod l] (G × ℤ →₀ ZMod l) := lmapDomain (ZMod l) (ZMod l) f
  have hi : Function.Injective incl := mapDomain_injective hf
  have hentry : ∀ x y, D (incl (single x 1)) (f y) = reduceMod d l (single x 1) y := fun x y => by
    simp [incl, reduceMod, hDd]
  have key : ∀ v y, D (incl v) (f y) = reduceMod d l v y := fun v y => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [map_add, hv, hw]
    | single x c => rw [← smul_single_one x c, map_smul, map_smul, map_smul, Finsupp.smul_apply,
        Finsupp.smul_apply, hentry]
  have hproj : ∀ u, coordProj (ZMod l) (Set.range f) u =
      incl (comapDomain f u hf.injOn) := fun u => Finsupp.ext fun p => by
    rw [coordProj_apply]
    split_ifs with hp
    · obtain ⟨x, rfl⟩ := hp
      exact ((mapDomain_apply hf _ x).trans (comapDomain_apply ..)).symm
    · exact (mapDomain_of_notMem_range _ _ hp).symm
  have hblock : ∀ v, blockMap D (Set.range f) (incl v) = incl (reduceMod d l v) := fun v => by
    simp only [blockMap, LinearMap.comp_apply]
    rw [hproj (incl v), show comapDomain f (incl v) hf.injOn = v from
      Finsupp.ext fun x => (comapDomain_apply ..).trans (mapDomain_apply hf v x), hproj]
    exact congrArg incl (Finsupp.ext fun y => (comapDomain_apply ..).trans (key v y))
  have hrange : LinearMap.range (blockMap D (Set.range f)) =
      (LinearMap.range (reduceMod d l)).map incl := by
    rw [← LinearMap.range_comp]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      refine ⟨comapDomain f u hf.injOn, ?_⟩
      rw [LinearMap.comp_apply, ← hblock, ← hproj]
      simp only [blockMap, LinearMap.comp_apply, hproj (coordProj (ZMod l) _ u)]
      rw [← hproj (coordProj (ZMod l) _ u)]
      exact congrArg _ (congrArg D (Finsupp.ext fun p => by
        simp only [coordProj_apply]; split_ifs <;> rfl))
    · rintro _ ⟨v, rfl⟩
      exact ⟨incl v, hblock v⟩
  rw [blockRank, hrange]
  exact (Submodule.equivMapOfInjective incl hi _).finrank_eq.symm

include hf hDd in
/-- **Free integral homology on a region with one element in every column.** -/
theorem regionDim_eq_of_addEquiv {A : G → ℤ} {S : Set (ℤ × ℤ)}
    (hS : regionBasis A S = Set.range f) (hd : ∀ v, d (d v) = 0) {p : ℕ}
    (e : (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
      (Fin p → ℤ)) :
    regionDim D A S = p ∧
      Nat.card ι = p + 2 * finrank (ZMod l) (LinearMap.range (reduceMod d l)) := by
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have h := natCard_eq_add_two_mul_finrank_of_addEquiv l hd e
  refine ⟨?_, h⟩
  rw [regionDim, hS, blockRank_range_eq_finrank_reduceMod hf hDd,
    Nat.card_range_of_injective hf, h, Nat.add_sub_cancel]

/-- **The two axes.**  If the integral maps on the axes `i = 0` and `j = 0` have homology free of
rank one, the axes have one-dimensional homology modulo `l` and the generators are odd in
number. -/
theorem regionDim_axes_eq_one {A : G → ℤ} {d₁ d₂ : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)} (u : ι ≃ G)
    (h₁ : ∀ x y, D (single (u x, 0) 1) (u y, 0) = ((d₁ (single x 1) y : ℤ) : ZMod l))
    (h₂ : ∀ x y,
      D (single (u x, -A (u x)) 1) (u y, -A (u y)) = ((d₂ (single x 1) y : ℤ) : ZMod l))
    (hd₁ : ∀ v, d₁ (d₁ v) = 0) (hd₂ : ∀ v, d₂ (d₂ v) = 0)
    (e₁ : (LinearMap.ker d₁ ⧸ (LinearMap.range d₁).submoduleOf (LinearMap.ker d₁)) ≃+
      (Fin 1 → ℤ))
    (e₂ : (LinearMap.ker d₂ ⧸ (LinearMap.range d₂).submoduleOf (LinearMap.ker d₂)) ≃+
      (Fin 1 → ℤ)) :
    regionDim D A {p : ℤ × ℤ | p.1 = 0} = 1 ∧ regionDim D A {p : ℤ × ℤ | p.2 = 0} = 1 ∧
      Odd (Nat.card G) := by
  obtain ⟨hi, hcard⟩ := regionDim_eq_of_addEquiv (f := fun x : ι => (u x, (0 : ℤ)))
    (fun x y h => u.injective (congrArg Prod.fst h)) h₁ (A := A) (S := {p : ℤ × ℤ | p.1 = 0})
    (Set.ext fun ⟨x, a⟩ => ⟨fun (h : a = 0) =>
      ⟨u.symm x, by simp [h]⟩, fun ⟨y, hy⟩ =>
      (congrArg Prod.snd hy).symm⟩) hd₁ e₁
  refine ⟨hi, (regionDim_eq_of_addEquiv (f := fun x : ι => (u x, -A (u x)))
    (fun x y h => u.injective (congrArg Prod.fst h)) h₂ (A := A) (S := {p : ℤ × ℤ | p.2 = 0})
    (Set.ext fun ⟨x, a⟩ => ?_) hd₂ e₂).1,
      Nat.card_congr u ▸ ⟨_, hcard.trans (add_comm _ _)⟩⟩
  show a + A x = 0 ↔ ∃ y, (u y, -A (u y)) = (x, a)
  constructor
  · exact fun h => ⟨u.symm x, Prod.ext (u.apply_symm_apply x) (by
      simp only [Equiv.apply_symm_apply]; omega)⟩
  · rintro ⟨y, hy⟩
    cases hy
    omega

end FarFloer.LensSpace

end
