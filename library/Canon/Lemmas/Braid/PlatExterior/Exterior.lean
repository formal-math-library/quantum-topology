/-
The exterior of a plat with prescribed longitudes.
-/
import Canon.Lemmas.Braid.PlatExterior.BoundaryMap
import Canon.Lemmas.Braid.PlatExterior.FaceValues
import Canon.Lemmas.Braid.PlatExterior.FrontierTwist
import Canon.Lemmas.GroupTheory.FreeGroup.LongitudeHom
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.OrzechProperty

/-!
# The exterior with prescribed longitudes

Let the elements `l a` of the term `k ≥ 1` of the lower central series of the free group on the
letters `x a` fix the product of the letters modulo the term `k + 2` when they conjugate them.  The
exterior of the plat that realises them, with the boundary map corrected by twists along the tubes,
carries a homomorphism to the quotient by the term `k + 1` which is `c ↦ I c * ∏ l a ^ χ c a` on
the boundary, where `I` is the projection to the slice and `χ` counts the turns along the tubes.

## Main results

* `Braid.PlatExterior.exists_monoidHom_frontier`: the boundary map with prescribed longitudes.
* `Braid.PlatExterior.injective_abelianization_map`: the criterion of injectivity.
-/

noncomputable section

open Set Topology
open scoped commutatorElement

namespace Braid

namespace PlatExterior

open Straighten

variable {m k : ℕ}

/-- A map onto a nilpotent quotient of a free group is injective on abelianisations when the
source has as few generators as the target. -/
theorem injective_abelianization_map {P : Type*} [Group P] (hk : 1 ≤ k)
    (ψ : P →* FreeGroup (Fin m) ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries k)
    (hψ : Function.Surjective ψ) (f : (Fin m → ℤ) →+ Additive (Abelianization P))
    (hf : Function.Surjective f) : Function.Injective (Abelianization.map ψ) := by
  classical
  let φ₀ : FreeGroup (Fin m) →* Multiplicative (Fin m → ℤ) :=
    FreeGroup.lift fun a => Multiplicative.ofAdd (Pi.single a 1)
  let φ : FreeGroup (Fin m) ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries k →*
      Multiplicative (Fin m → ℤ) :=
    QuotientGroup.lift _ φ₀ fun d hd => Subgroup.map_eq_one_of_mem_lowerCentralSeries φ₀ hk hd
  have hφ : Function.Surjective φ := by
    intro d
    refine ⟨QuotientGroup.mk (List.ofFn fun a => FreeGroup.of a ^ d.toAdd a).prod, ?_⟩
    show φ₀ _ = d
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
    refine Multiplicative.toAdd.injective (funext fun b => ?_)
    simp [φ₀, Pi.single_apply]
  let F : (Fin m → ℤ) →+ (Fin m → ℤ) := AddMonoidHom.mk'
    (fun v => (Abelianization.lift φ (Abelianization.map ψ (f v).toMul)).toAdd)
    fun v v' => by simp [map_add, toMul_add, map_mul, toAdd_mul]
  have hFs : Function.Surjective F := by
    intro d
    obtain ⟨q, hq⟩ := hφ (Multiplicative.ofAdd d)
    obtain ⟨p, rfl⟩ := hψ q
    obtain ⟨v, hv⟩ := hf (Additive.ofMul (Abelianization.of p))
    exact ⟨v, by simp [F, hv, hq]⟩
  have hFi := OrzechProperty.injective_of_surjective_endomorphism F.toIntLinearMap hFs
  intro x y hxy
  obtain ⟨v, hv⟩ := hf (Additive.ofMul x)
  obtain ⟨v', hv'⟩ := hf (Additive.ofMul y)
  have h : v = v' := hFi (by
    show F v = F v'
    simp [F, hv, hv', hxy])
  exact Additive.ofMul.injective (hv.symm.trans ((congrArg f h).trans hv'))

/-- **The boundary map with prescribed longitudes.** -/
theorem exists_monoidHom_frontier (hm : 1 ≤ m)
    (e : FundamentalGroup ↥(slice m) (sliceBase hm) ≃* FreeGroup (Fin m))
    (he : ∀ a, e (sliceMeridian hm a) = FreeGroup.of a)
    (l : Fin m → (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries k)
    (hl : (List.ofFn fun a => FreeGroup.of a).prod⁻¹ *
        (List.ofFn fun a => (l a).1 * FreeGroup.of a * (l a).1⁻¹).prod ∈
      (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 2)) :
    ∃ (r : ℕ) (w : List (Fin (m + 2 * r - 1) × Bool))
      (Θ : C(↥(frontier (solid m)), ↥(carrier m r w)))
      (ψ : FundamentalGroup ↥(carrier m r w) (Θ (bottomFace m (sliceBase hm))) →*
        FreeGroup (Fin m) ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1)),
      (∀ p < m + 2 * r, IsOnOpen m (wordPerm w) p) ∧
      IsEmbedding Θ ∧ range Θ = TopManifold.manifoldBoundary 3 ↥(carrier m r w) ∧
      (∀ c, ψ (FundamentalGroup.map Θ _ c) = QuotientGroup.mk
        (e (FundamentalGroup.map (projSlice m) _ c) *
          (FreeGroup.powProd (windingHom hm c).toAdd l).1)) ∧
      Function.Surjective ψ ∧
      ∃ z : ℕ → Multiplicative (ℕ →₀ ℤ), IsPlatLabelling m r (wordPerm w) z := by
  classical
  have hl' : ((List.ofFn fun a => (l a).1 * FreeGroup.of a * (l a).1⁻¹).prod)⁻¹ *
      (List.ofFn fun a => FreeGroup.of a).prod ∈
      (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1 + 1) := by
    have h := inv_mem hl
    rwa [mul_inv_rev, inv_inv] at h
  obtain ⟨r, w₀, b, c, x, u, hplat, hx, hu, hopen⟩ :=
    FreeGroup.exists_plat_of_prod_conj (k + 1) (fun a => (l a).1) hl'
  let w : List (Fin (m + 2 * r - 1) × Bool) := w₀.attach.map fun a =>
    (⟨a.1.1, by have := hplat.word_lt a.1 a.2; omega⟩, a.1.2)
  have hw : (w.map fun a => (a.1.val, a.2)) = w₀ := by
    simp only [w, List.map_map, Function.comp_def]
    exact List.attach_map_subtype_val w₀
  rw [← hw] at hplat hopen
  let φ₀ : FreeGroup (Fin m) →* Multiplicative (ℕ →₀ ℤ) :=
    FreeGroup.lift fun a => Multiplicative.ofAdd (Finsupp.single (a : ℕ) 1)
  let φ : FreeGroup (Fin m) ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1 + 1) →*
      Multiplicative (ℕ →₀ ℤ) :=
    QuotientGroup.lift _ φ₀ fun d hd =>
      Subgroup.map_eq_one_of_mem_lowerCentralSeries φ₀ (by omega) hd
  have hlab := hplat.isPlatLabelling (φ := φ)
    (fun p hp => by rw [hx ⟨p, hp⟩]; exact FreeGroup.lift_apply_of)
    (fun p hp => by rw [hu ⟨p, hp⟩]; show φ₀ _ = _; simp [φ₀, mul_comm])
  obtain ⟨Θ₀, hΘ₀, hrange, hbot, htop, hwall⟩ := exists_boundaryMap hlab hm hopen
  obtain ⟨ψ₀, hψ₀⟩ := exists_monoidHom_faces hm w hplat Θ₀
    (fun q => hbot (bottomFace m q) rfl) (fun q => htop (topFace m q) rfl) fun y hy =>
      hwall y ⟨(mem_frontier_solid_iff.1 y.2).1.1, Or.inr (Or.inr (Or.inl hy))⟩
  -- the values on the seams
  have hseam : ∀ a : Fin m, ∃ t : ℤ, ∀ y : FreeGroup (Fin m),
      ψ₀ (FundamentalGroup.map Θ₀ _ (seamLoop hm a)) = QuotientGroup.mk y →
      (QuotientGroup.mk y : _ ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1)) =
        QuotientGroup.mk ((l a).1 * FreeGroup.of a ^ t) := by
    intro a
    obtain ⟨y₀, hy₀⟩ := QuotientGroup.mk_surjective
      (ψ₀ (FundamentalGroup.map Θ₀ _ (seamLoop hm a)))
    have h := congrArg (ψ₀ ∘ FundamentalGroup.map Θ₀ _) (topLoop_sliceMeridian hm a)
    simp only [Function.comp_apply, map_mul, map_inv, (hψ₀ a).1, (hψ₀ a).2, hx a, hu a,
      ← hy₀] at h
    obtain ⟨t, ht⟩ := FreeGroup.exists_mk_eq_mul_zpow_of_conj_eq (k := k) (l a).1 y₀ h.symm
    refine ⟨t, fun y hy => ?_⟩
    rw [← ht]
    exact QuotientGroup.eq.2 (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ _)
      (QuotientGroup.eq.1 (hy.symm.trans hy₀.symm)))
  choose t ht using hseam
  let D : C(↥(frontier (solid m)), ↥(frontier (solid m))) := frontierTwist fun a => -t a
  have hD : D (bottomFace m (sliceBase hm)) = bottomFace m (sliceBase hm) :=
    twistMap_bottomFace _ _
  let q : FreeGroup (Fin m) ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1 + 1) →*
      FreeGroup (Fin m) ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1) :=
    QuotientGroup.lift _ (QuotientGroup.mk' _) fun d hd => (QuotientGroup.eq_one_iff d).2
      (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ _) hd)
  have hqmk : ∀ d, q (QuotientGroup.mk d) = QuotientGroup.mk d := fun d => rfl
  let ψ := (q.comp ψ₀).comp (FundamentalGroup.mapOfEq (ContinuousMap.id ↥(carrier m r w))
    (x := Θ₀.comp D (bottomFace m (sliceBase hm))) (congrArg Θ₀ hD))
  have hψ : ∀ g, ψ (FundamentalGroup.map (Θ₀.comp D) _ g) =
      q (ψ₀ (FundamentalGroup.map Θ₀ _ (FundamentalGroup.mapOfEq D hD g))) := fun g => by
    refine congrArg (fun d => q (ψ₀ d)) ?_
    induction g using Path.Homotopic.Quotient.ind with | _ γ
    rw [FundamentalGroup.mapOfEq_apply]
    exact (FundamentalGroup.mapOfEq_apply _ _ _).trans
      (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))
  have hbottom : ∀ a : Fin m, ψ (FundamentalGroup.map (Θ₀.comp D) _
      (bottomLoop hm (sliceMeridian hm a))) = QuotientGroup.mk (FreeGroup.of a) := fun a => by
    rw [hψ, mapOfEq_frontierTwist_bottomLoop hm _ _, (hψ₀ a).1, hx a, hqmk]
  refine ⟨r, w, Θ₀.comp D, ψ, hopen, hΘ₀.comp (frontierTwist _).isEmbedding, ?_, ?_, ?_, _,
    hlab⟩
  · rw [ContinuousMap.coe_comp, range_comp, show range D = univ from
      (frontierTwist _).surjective.range_eq, image_univ, hrange]
  · obtain ⟨η, hη⟩ := FreeGroup.exists_monoidHom_mk_mul_powProd
      (e.toMonoidHom.comp (FundamentalGroup.map (projSlice m)
        (bottomFace m (sliceBase hm)))) (windingHom hm) l
    suffices h : ψ.comp (FundamentalGroup.map (Θ₀.comp D) _) = η from fun g =>
      (DFunLike.congr_fun h g).trans (hη g)
    refine MonoidHom.eq_of_eqOn_dense (closure_bottomLoop_seamLoop hm) ?_
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · show ψ _ = η _
      rw [Function.comp_apply, hbottom, hη, windingHom_bottomLoop, toAdd_one]
      rw [QuotientGroup.mk_mul, FreeGroup.mk_powProd_zero, mul_one]
      exact congrArg QuotientGroup.mk
        ((he a).symm.trans (congrArg e (projSlice_bottomLoop hm _).symm))
    · show ψ _ = η _
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective
        (ψ₀ (FundamentalGroup.map Θ₀ _ (seamLoop hm a)))
      rw [hψ, mapOfEq_frontierTwist_seamLoop hm _ a, map_mul, map_mul, map_mul, map_zpow,
        map_zpow, map_zpow, (hψ₀ a).1, ← hy, hx a, hqmk, hqmk, ht a y hy.symm, hη,
        windingHom_seamLoop, toAdd_ofAdd]
      have hI : e (FundamentalGroup.map (projSlice m) _ (seamLoop hm a)) = 1 := by
        refine (congrArg e (projSlice_seamAt hm _ _)).trans ?_
        exact map_one e
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_zpow,
        FreeGroup.mk_powProd_single]
      refine Eq.trans ?_ (congrArg (fun d => QuotientGroup.mk d * _) hI.symm)
      rw [mul_assoc, zpow_neg, mul_inv_cancel, mul_one]
      exact (one_mul _).symm
  · intro d
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective d
    have hd : d ∈ Subgroup.closure (range (FreeGroup.of (α := Fin m))) :=
      FreeGroup.closure_range_of (Fin m) ▸ Subgroup.mem_top d
    show QuotientGroup.mk d ∈ ψ.range
    induction hd using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact ⟨_, hbottom a⟩
    | one => exact one_mem _
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
    | inv _ _ h1 => exact inv_mem h1

end PlatExterior

end Braid
