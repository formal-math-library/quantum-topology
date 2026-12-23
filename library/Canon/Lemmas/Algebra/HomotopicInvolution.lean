/-
Exactness of an endomorphism from a factorisation of `l + l τ` for a free involution `τ`.
-/
import Canon.Lemmas.Algebra.FactoredInvolution
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Free involutions and exactness up to homotopy

Let `τ` be an involution without fixed points of a finite set `X`, and let `d` be an endomorphism of
the vector space over the field with two elements with the basis `X` which commutes with `τ`.  Let
`l + l τ` factor, up to a homotopy, through a space with an exact endomorphism, and let the identity
be homotopic to a combination of `l` and `l τ`.  Then `d` is exact.

If `l` is the identity, the long exact sequence of the invariant vectors, all vectors and their
quotient has an invertible connecting map.  Here this is a count of dimensions.

## Main results

* `FurtherProofs.FreeTwoGroup.ker_le_range_of_homotopic`
-/

open Finsupp Module

namespace FurtherProofs.FreeTwoGroup

section Dimension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {d N : V →ₗ[K] V}

/-- An endomorphism `d` of square zero is exact if it commutes with an exact endomorphism `N`, and
`N v` is a value of `d` whenever `N` vanishes on `d v`. -/
theorem ker_le_range_of_sq_eq_zero (hdd : ∀ v, d (d v) = 0) (hd : ∀ v, d (N v) = N (d v))
    (hN : N.ker = N.range) (h : ∀ v, N (d v) = 0 → N v ∈ d.range) : d.ker ≤ d.range := by
  let Z := (N ∘ₗ d).ker
  have h0 {w} (hw : w ∈ N.range) : N w = 0 := hN.ge hw
  have ker {f : V →ₗ[K] V} (hf : f.ker ≤ Z) :
      finrank K (f.domRestrict Z).ker = finrank K f.ker := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.submoduleOfEquivOfLe hf).finrank_eq
  have h1 : (N.domRestrict Z).range ≤ (d.domRestrict Z).range := by
    rintro - ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := h v v.2
    exact ⟨⟨w, (congrArg N hw).trans (h0 ⟨_, rfl⟩)⟩, hw⟩
  have h2 := (N.domRestrict Z).finrank_range_add_finrank_ker
  have h3 := (d.domRestrict Z).finrank_range_add_finrank_ker
  rw [ker fun v hv => show N (d v) = 0 by rw [← hd, hv, map_zero]] at h2
  rw [ker fun v hv => show N (d v) = 0 by rw [hv, map_zero]] at h3
  have h4 := N.finrank_range_add_finrank_ker
  have h5 := d.finrank_range_add_finrank_ker
  have h6 := Submodule.finrank_mono h1
  rw [← hN] at h4
  refine (Submodule.eq_of_le_of_finrank_le ?_ (by omega)).ge
  rintro - ⟨v, rfl⟩
  exact hdd v

end Dimension

variable {X V : Type*} [Finite X] [AddCommGroup V] [Module (ZMod 2) V] {τ : X → X}
  {d h k l : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2} {e : V →ₗ[ZMod 2] V}
  {f : (X →₀ ZMod 2) →ₗ[ZMod 2] V} {g : V →ₗ[ZMod 2] X →₀ ZMod 2}

/-- **Exactness from a factorisation of `1 + τ`** over a finite set.  Only the source of `f` and of
the homotopy does not see the involution. -/
theorem ker_le_range_of_factors_of_finite (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x)
    (hd : ∀ v, d (v.mapDomain τ) = (d v).mapDomain τ)
    (hdd : ∀ x, ∃ c : ZMod 2, d (d (single x 1)) = single x c) (hf : ∀ v, f (d v) = e (f v))
    (hg : ∀ w, g (e w) = d (g w)) (hfτ : ∀ v, f (v.mapDomain τ) = f v)
    (hhτ : ∀ v, h (v.mapDomain τ) = h v)
    (hgf : ∀ v, g (f v) = v + v.mapDomain τ + (d (h v) + h (d v))) (he : e.ker ≤ e.range) :
    d.ker ≤ d.range := by
  have hd4 := sq_apply_sq_of_single hdd
  let N : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2 := LinearMap.id + lmapDomain _ (ZMod 2) τ
  have hN v : N v = v + v.mapDomain τ := rfl
  have hdN v : d (N v) = N (d v) := by rw [hN, map_add, hd, hN]
  have hNN v : N (N v) = 0 := by
    rw [hN, hN, mapDomain_add, ← mapDomain_comp, hτ.comp_self, mapDomain_id, add_comm _ v,
      ZModModule.add_self]
  have hN' {v} (hv : N v = 0) : ∃ w, v = N w :=
    exists_eq_add_of_eq_mapDomain hτ hτ' (eq_of_sub_eq_zero (ZModModule.sub_eq_add v _ ▸ hv))
  -- the summand on which the square of `d` vanishes
  let C := (d ∘ₗ d).ker
  have hC {v} (hv : v ∈ C) : d (d v) = 0 := hv
  have hdC {v} (hv : v ∈ C) : d v ∈ C := show d (d (d v)) = 0 by rw [hC hv, map_zero]
  have hNC {v} (hv : v ∈ C) : N v ∈ C := show d (d (N v)) = 0 by rw [hdN, hdN, hC hv, map_zero]
  have hp v : v + d (d v) ∈ C := show d (d (v + d (d v))) = 0 by
    rw [map_add, map_add, hd4, ZModModule.add_self]
  let d' : C →ₗ[ZMod 2] C := d.restrict fun _ => hdC
  let N' : C →ₗ[ZMod 2] C := N.restrict fun _ => hNC
  have key := ker_le_range_of_sq_eq_zero (K := ZMod 2) (d := d') (N := N')
    (fun v => Subtype.ext (hC v.2)) (fun v => Subtype.ext (hdN v))
    (le_antisymm (fun v hv => ?_) ?_) fun v hv => ?_
  · exact fun v hv => (key (show (⟨v, show d (d v) = 0 by rw [hv, map_zero]⟩ : C) ∈ _ from
      Subtype.ext hv)).imp' _ fun w hw => congrArg Subtype.val hw
  · obtain ⟨w, hw : (v : X →₀ ZMod 2) = N w⟩ := hN' (congrArg Subtype.val hv)
    refine ⟨⟨_, hp w⟩, Subtype.ext ?_⟩
    change N (w + d (d w)) = v
    rw [map_add, ← hdN, ← hdN, ← hw, hC v.2, add_zero]
  · rintro - ⟨v, rfl⟩
    exact Subtype.ext (hNN v)
  · obtain ⟨y, hy : d v = N y⟩ := hN' (congrArg Subtype.val hv)
    obtain ⟨u, hu⟩ := he (show e (f v) = 0 by rw [← hf, hy, hN, map_add, hfτ, ZModModule.add_self])
    have hz : N v = d (g u + h v) := by
      have h1 := hgf v
      rw [← hu, hg, hy, hN y, map_add h, hhτ, ZModModule.add_self, add_zero, ← hN] at h1
      rw [map_add, h1, add_assoc, ZModModule.add_self, add_zero]
    refine ⟨⟨_, hp (g u + h v)⟩, Subtype.ext ?_⟩
    change d (g u + h v + d (d (g u + h v))) = N v
    rw [map_add, ← hz, hdN, hdN, hC v.2, map_zero, add_zero]

/-- **Exactness from a factorisation of `l + l τ`**, where `1` is homotopic to a combination of `l`
and `l τ`. -/
theorem ker_le_range_of_homotopic (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x)
    (hd : ∀ v, d (v.mapDomain τ) = (d v).mapDomain τ)
    (hdd : ∀ x, ∃ c : ZMod 2, d (d (single x 1)) = single x c) (hf : ∀ v, f (d v) = e (f v))
    (hg : ∀ w, g (e w) = d (g w)) (hfτ : ∀ v, f (v.mapDomain τ) = f v)
    (hhτ : ∀ v, h (v.mapDomain τ) = h v)
    (hgf : ∀ v, g (f v) = l v + l (v.mapDomain τ) + (d (h v) + h (d v))) {c c' : ZMod 2}
    (hk : ∀ v, v + (c • l v + c' • l (v.mapDomain τ)) = d (k v) + k (d v))
    (he : e.ker ≤ e.range) : d.ker ≤ d.range := by
  have hττ (v : X →₀ ZMod 2) : (v.mapDomain τ).mapDomain τ = v := by
    rw [← mapDomain_comp, hτ.comp_self, mapDomain_id]
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 (c' - c) with h0 | h0
  · obtain rfl := eq_of_sub_eq_zero h0
    intro v hv
    obtain ⟨u, hu⟩ := he (show e (f v) = 0 by rw [← hf, LinearMap.mem_ker.1 hv, map_zero])
    have h1 := hk v
    have h2 := hgf v
    rw [LinearMap.mem_ker.1 hv, map_zero, add_zero] at h1 h2
    refine ⟨c' • (g u + h v) + k v, ?_⟩
    rw [map_add, map_smul, map_add, ← hg, hu, h2, ← h1]
    rcases h01 c' with rfl | rfl <;> match_scalars <;> decide
  · -- the sum `l + l τ` is homotopic to `1 + τ`
    obtain rfl := eq_add_of_sub_eq h0
    refine ker_le_range_of_factors_of_finite (h := h + k + k ∘ₗ lmapDomain _ (ZMod 2) τ) hτ hτ' hd
      hdd hf hg hfτ (fun v => ?_) (fun v => ?_) he
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, lmapDomain_apply, hhτ, hττ]
      abel
    · have h1 := hk v
      have h2 := hk (v.mapDomain τ)
      rw [hττ, hd] at h2
      simp only [LinearMap.add_apply, LinearMap.comp_apply, lmapDomain_apply, map_add]
      rw [add_add_add_comm (d (h v) + d (k v)), add_add_add_comm (d (h v)),
        add_assoc (_ + _) (_ + _), ← h1, ← h2, hgf]
      rcases h01 c with rfl | rfl <;> match_scalars <;> decide

end FurtherProofs.FreeTwoGroup
