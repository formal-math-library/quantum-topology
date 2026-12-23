/-
A piece two tori of which have one group is a product, and the manifold is its far side.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.BoundaryGroups
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CompressingCyclic
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertBandSplitting
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Manifold3.TorusDecomposition.Proofs.ProductPiece
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval

/-!
# A product piece

If the group of the torus `0` of the piece of a split is that of another torus along a path, the
piece is a collar between the two, so there is one far side and the manifold is homeomorphic to
it, by a homeomorphism under which the two tori correspond.  The bound for the far side then
passes to the manifold.

## Main results

* `Manifold3.CyclicSurgery.exists_product_of_boundary_groups`
* `Manifold3.CyclicSurgery.TorusSplit.boundsCyclicSlopes_of_boundary_groups`
-/

noncomputable section

open Set Topology Metric Function
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

namespace Manifold3.CyclicSurgery

section Piece

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ}

/-- **A piece two tori of which have one group is a product** between them, and they are all its
tori. -/
theorem exists_product_of_boundary_groups (hP : IsToralPiece P) (T : BoundaryTori P (k + 1))
    (j : Fin k) (γ : Path (boundaryTorusMap T 0 (1, 1)) (boundaryTorusMap T j.succ (1, 1)))
    (hgrp : (boundaryClassHom T j.succ γ).range = (torusClassHom (boundaryTorusMap T 0)).range) :
    ∃ (Ψ : P ≃ₜ (Circle × Circle) × I) (h : Circle × Circle ≃ₜ Circle × Circle),
      k = 1 ∧ (∀ x, Ψ (T.torus 0 x) = (h x, 0)) ∧ ∀ x, Ψ (T.torus j.succ x) = (x, 1) := by
  classical
  have := hP.compactSpace
  have := hP.connectedSpace
  have := hP.isOrientableManifold.1.t2Space
  let D := Canon.manifoldBoundary 3 P
  have hbd : D = ⋃ i, range (T.torus i) := manifoldBoundary_eq_iUnion hP T
  have hmem : ∀ i x, T.torus i x ∈ D := fun i x =>
    hbd.symm.subset (mem_iUnion.2 ⟨i, mem_range_self x⟩)
  let e : ∀ i, C(Circle × Circle, D) := fun i =>
    ⟨fun x => ⟨T.torus i x, hmem i x⟩, (T.isEmbedding i).continuous.subtype_mk _⟩
  let pt : Fin (k + 1) → D := fun i => e i (1, 1)
  have hcomp : ∀ i, connectedComponent (pt i) = range (e i) := fun i => by
    refine subset_antisymm ?_ ((isPreconnected_range (e i).continuous).subset_connectedComponent
      (mem_range_self _))
    intro z hz
    have h1 : (z : P) ∈ connectedComponentIn D (T.torus i (1, 1)) := by
      rw [connectedComponentIn_eq_image (hmem i (1, 1))]
      exact ⟨z, hz, rfl⟩
    rw [connectedComponentIn_eq_range hP T i] at h1
    obtain ⟨x, hx⟩ := h1
    exact ⟨x, Subtype.ext hx⟩
  let ι : C(D, P) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the group of a torus is that of the boundary
  have hr : ∀ i, (torusClassHom (boundaryTorusMap T i)).range =
      (FundamentalGroup.map ι (pt i)).range := fun i => by
    rw [← Export.range_map_connectedComponent ι (pt i)]
    have he : IsEmbedding (e i) :=
      IsEmbedding.of_comp (e i).continuous continuous_subtype_val (T.isEmbedding i)
    let H : Circle × Circle ≃ₜ connectedComponent (pt i) :=
      he.toHomeomorph.trans (Homeomorph.setCongr (hcomp i).symm)
    let ι' : C(connectedComponent (pt i), P) :=
      ι.comp ⟨Subtype.val, continuous_subtype_val⟩
    let H' : C(Circle × Circle, connectedComponent (pt i)) := H
    have key : ∀ P', FundamentalGroup.map (boundaryTorusMap T i) (1, 1) P' =
        FundamentalGroup.map ι' (H (1, 1)) (FundamentalGroup.map H' (1, 1) P') := fun P' =>
      FundamentalGroup.map_comp_apply ι' H' (1, 1) P'
    refine le_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨FundamentalGroup.map H' (1, 1) (slopeClass (Multiplicative.toAdd t)), (key _).symm⟩
    · rintro _ ⟨c, rfl⟩
      obtain ⟨Q, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective H (1, 1)).2 c
      obtain ⟨t, rfl⟩ := exists_slopeClass_eq Q
      exact ⟨Multiplicative.ofAdd t, key _⟩
  have hne : ∀ {i l : Fin (k + 1)}, i ≠ l → Disjoint (range (T.torus i)) (range (T.torus l)) :=
    fun h => T.disjoint h
  have hac : pt j.succ ∉ connectedComponent (pt 0) := fun h => by
    rw [hcomp] at h
    obtain ⟨x, hx⟩ := h
    exact disjoint_left.1 (hne (Fin.succ_ne_zero j).symm) ⟨x, congrArg Subtype.val hx⟩
      (mem_range_self (1, 1))
  let He : Circle × Circle ≃ₜ connectedComponent (pt 0) :=
    (IsEmbedding.toHomeomorph (IsEmbedding.of_comp (e 0).continuous continuous_subtype_val
      (T.isEmbedding 0))).trans (Homeomorph.setCongr (hcomp 0).symm)
  have hns : IsEmpty (connectedComponent (pt 0) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun s => Canon.isEmpty_sphere_homeomorph_torus.false
      (He.trans s)⟩
  have hmap : (FundamentalGroup.map ι (pt 0)).range.map
      (fundamentalGroupMulEquivOfPath γ).toMonoidHom =
        (FundamentalGroup.map ι (pt j.succ)).range := by
    rw [← hr, ← hr, ← hgrp]
    ext a
    simp only [Subgroup.mem_map, MonoidHom.mem_range, boundaryClassHom, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, ((fundamentalGroupMulEquivOfPath γ).apply_symm_apply _).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, (fundamentalGroupMulEquivOfPath γ).apply_symm_apply _⟩
  let γ' : Path (ι (pt 0)) (ι (pt j.succ)) := γ
  obtain ⟨hle, hge⟩ := (Export.map_range_map_eq_iff ι γ').1 hmap
  obtain ⟨Φ⟩ := NormalSurfaces.TorusFamily.nonempty_homeomorph_prod_of_boundary_groups
    hP.isOrientableManifold hP.isIrreducible hP.isPi1Injective hns hac
    (Path.Homotopic.Quotient.mk γ') hle hge
  let Ψ : P ≃ₜ (Circle × Circle) × I := Φ.trans (He.symm.prodCongr (Homeomorph.refl I))
  -- the tori are the two ends
  have hend : ∀ y, y ∈ D ↔ (Ψ y).2 = 0 ∨ (Ψ y).2 = 1 := fun y => by
    rw [← Canon.mem_manifoldBoundary_torus_prod_interval_iff (Ψ y),
      ← Canon.image_manifoldBoundary Ψ]
    exact (Ψ.injective.mem_set_image).symm
  have hside : ∀ (i : Fin (k + 1)), ∃ s : I, (s = 0 ∨ s = 1) ∧
      range (T.torus i) = {y | (Ψ y).2 = s} := fun i => by
    obtain hs := (hend _).1 (hmem i (1, 1))
    refine ⟨(Ψ (T.torus i (1, 1))).2, hs, ?_⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hc : Continuous fun x => (Ψ (T.torus i x)).2 :=
        (Ψ.continuous.comp (T.isEmbedding i).continuous).snd
      have hfin : range (fun x => (Ψ (T.torus i x)).2) ⊆ {0, 1} :=
        range_subset_iff.2 fun x => (hend _).1 (hmem i x)
      exact not_nontrivial_iff.1 (fun hn => ((isPreconnected_range hc).infinite_of_nontrivial hn)
        ((toFinite ({0, 1} : Set I)).subset hfin)) (mem_range_self x) (mem_range_self (1, 1))
    · intro y hy
      have hyD : y ∈ D := (hend y).2 (hs.imp hy.trans hy.trans)
      have hpc : IsPreconnected (Ψ.symm '' {p | p.2 = (Ψ (T.torus i (1, 1))).2}) := by
        refine IsPreconnected.image ?_ _ Ψ.symm.continuous.continuousOn
        rw [show {p : (Circle × Circle) × I | p.2 = (Ψ (T.torus i (1, 1))).2} =
          range fun x => (x, (Ψ (T.torus i (1, 1))).2) from
          Set.ext fun p => ⟨fun h => ⟨p.1, Prod.ext rfl (Eq.symm h)⟩,
            by rintro ⟨x, rfl⟩; rfl⟩]
        exact isPreconnected_range (by fun_prop)
      rw [← connectedComponentIn_eq_range hP T i (1, 1)]
      refine hpc.subset_connectedComponentIn
        ⟨_, rfl, Ψ.symm_apply_apply _⟩ ?_ ⟨_, hy, Ψ.symm_apply_apply y⟩
      rintro _ ⟨p, hp, rfl⟩
      refine (hend _).2 ?_
      rw [Ψ.apply_symm_apply, show p.2 = _ from hp]
      exact hs
  choose s hs hsr using hside
  have hsinj : Injective s := fun i l h => by
    by_contra hne'
    have h1 : T.torus i (1, 1) ∈ range (T.torus l) := by
      rw [hsr l, ← h, ← hsr i]
      exact mem_range_self _
    exact disjoint_left.1 (hne hne') (mem_range_self _) h1
  have hk : k = 1 := by
    have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (k + 1))))
      (t := ({0, 1} : Finset I)) s (fun i _ => by simpa using hs i) hsinj.injOn
    have h2 : ({0, 1} : Finset I).card ≤ 2 := Finset.card_le_two
    have := j.pos
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  -- orient the interval and take the coordinates of the other torus
  obtain ⟨Ψ', h0, h1⟩ : ∃ Ψ' : P ≃ₜ (Circle × Circle) × I,
      range (T.torus 0) = {y | (Ψ' y).2 = 0} ∧ range (T.torus j.succ) = {y | (Ψ' y).2 = 1} := by
    have hne' : s 0 ≠ s j.succ := fun h => Fin.succ_ne_zero j (hsinj h).symm
    rcases hs 0 with h00 | h00
    · have hj : s j.succ = 1 := (hs j.succ).resolve_left fun h => hne' (h00.trans h.symm)
      exact ⟨Ψ, by rw [hsr 0, h00], by rw [hsr j.succ, hj]⟩
    · have hj : s j.succ = 0 := (hs j.succ).resolve_right fun h => hne' (h00.trans h.symm)
      refine ⟨Ψ.trans ((Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph), ?_, ?_⟩
      · rw [hsr 0, h00]
        exact Set.ext fun y => unitInterval.symm_eq_zero.symm
      · rw [hsr j.succ, hj]
        exact Set.ext fun y => unitInterval.symm_eq_one.symm
  have hend' : ∀ (τ : Circle × Circle → P), IsEmbedding τ → ∀ t : I,
      range τ = {y | (Ψ' y).2 = t} →
        ∃ g : Circle × Circle ≃ₜ Circle × Circle, ∀ x, Ψ' (τ x) = (g x, t) := by
    intro τ hτ t ht
    have hg : ∀ x, Ψ' (τ x) = ((Ψ' (τ x)).1, t) := fun x =>
      Prod.ext rfl (ht.subset (mem_range_self x))
    have hbij : Bijective fun x => (Ψ' (τ x)).1 := by
      refine ⟨fun a b hab => hτ.injective (Ψ'.injective ?_), fun y => ?_⟩
      · exact Prod.ext hab ((congrArg Prod.snd (hg a)).trans (congrArg Prod.snd (hg b)).symm)
      · obtain ⟨x, hx⟩ := ht.superset (show (Ψ' (Ψ'.symm (y, t))).2 = t by
          rw [Ψ'.apply_symm_apply])
        exact ⟨x, by show (Ψ' _).1 = y; rw [hx, Ψ'.apply_symm_apply]⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      (Ψ'.continuous.comp hτ.continuous).fst, hg⟩
  obtain ⟨G, hG⟩ := hend' _ (T.isEmbedding j.succ) 1 h1
  obtain ⟨F, hF⟩ := hend' _ (T.isEmbedding 0) 0 h0
  refine ⟨Ψ'.trans (G.symm.prodCongr (Homeomorph.refl I)), F.trans G.symm, hk, fun x => ?_,
    fun x => ?_⟩
  · show (G.symm (Ψ' (T.torus 0 x)).1, (Ψ' (T.torus 0 x)).2) = _
    rw [hF]; rfl
  · show (G.symm (Ψ' (T.torus j.succ x)).1, (Ψ' (T.torus j.succ x)).2) = _
    rw [hG, G.symm_apply_apply]

end Piece

/-- A homeomorphism of the torus acts on the slopes preserving their distances. -/
theorem exists_slope_transport (h : Circle × Circle ≃ₜ Circle × Circle)
    (γ₀ : Path ((1 : Circle), (1 : Circle)) (h (1, 1))) :
    ∃ L : ℤ × ℤ → ℤ × ℤ, (∀ a, IsCoprime a.1 a.2 → IsCoprime (L a).1 (L a).2) ∧
      (∀ a b, slopeDistance (L a) (L b) = slopeDistance a b) ∧
      ∀ a, slopeClass (L a) = fundamentalGroupMulEquivOfPath γ₀.symm
        (FundamentalGroup.map (h : C(Circle × Circle, Circle × Circle)) (1, 1) (slopeClass a)) := by
  let Θ := (MulEquiv.ofBijective
    (FundamentalGroup.map (h : C(Circle × Circle, Circle × Circle)) ((1 : Circle), (1 : Circle)))
    (FundamentalGroup.map_homeomorph_bijective h _)).trans (fundamentalGroupMulEquivOfPath γ₀.symm)
  choose co hco using exists_slopeClass_eq
  have hinj : ∀ {a b : ℤ × ℤ}, slopeClass a = slopeClass b → a = b := fun {a b} hab => by
    have h' := congrArg (FundamentalGroup.torusEquiv 1 1) hab
    simp only [slopeClass, MulEquiv.apply_symm_apply, Prod.mk.injEq] at h'
    exact Prod.ext (congrArg Multiplicative.toAdd h'.1) (congrArg Multiplicative.toAdd h'.2)
  let L : ℤ × ℤ → ℤ × ℤ := fun a => co (Θ (slopeClass a))
  have hL : ∀ a, slopeClass (L a) = Θ (slopeClass a) := fun a => hco _
  let u := L (1, 0)
  let v := L (0, 1)
  have hlin : ∀ a, L a = a.1 • u + a.2 • v := fun a => hinj (by
    rw [slopeClass_add, slopeClass_zsmul, slopeClass_zsmul, hL, hL, hL, ← map_zpow, ← map_zpow,
      ← map_mul, ← slopeClass_zsmul, ← slopeClass_zsmul, ← slopeClass_add]
    exact congrArg (fun x => Θ (slopeClass x)) (Prod.ext (by simp) (by simp)))
  have hdet : ∀ a b, (L a).1 * (L b).2 - (L a).2 * (L b).1 =
      (a.1 * b.2 - a.2 * b.1) * (u.1 * v.2 - u.2 * v.1) := fun a b => by
    rw [hlin a, hlin b]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hpre : ∀ c, ∃ a, L a = c := fun c => by
    obtain ⟨a, ha⟩ := exists_slopeClass_eq (Θ.symm (slopeClass c))
    exact ⟨a, hinj (by rw [hL, ha, Θ.apply_symm_apply])⟩
  obtain ⟨a₁, ha₁⟩ := hpre (1, 0)
  obtain ⟨a₂, ha₂⟩ := hpre (0, 1)
  have hunit := hdet a₁ a₂
  rw [ha₁, ha₂] at hunit
  have habs : (u.1 * v.2 - u.2 * v.1).natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one (a₁.1 * a₂.2 - a₁.2 * a₂.1)
      (by linear_combination -hunit))
  refine ⟨L, fun a ⟨x, y, hxy⟩ => ?_, fun a b => ?_, hL⟩
  · rcases Int.natAbs_eq_iff.1 habs with hD | hD
    · exact ⟨(L (-y, x)).2, -(L (-y, x)).1, by
        linear_combination hdet a (-y, x) + (a.1 * x + a.2 * y) * hD + hxy⟩
    · exact ⟨-(L (-y, x)).2, (L (-y, x)).1, by
        linear_combination -hdet a (-y, x) - (a.1 * x + a.2 * y) * hD + hxy⟩
  · rw [slopeDistance, slopeDistance, hdet, Int.natAbs_mul, habs, mul_one]

namespace TorusSplit

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {TM : BoundaryTori M 1} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ} {T : BoundaryTori P (k + 1)}

omit [SecondCountableTopology M] [ConnectedSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- **A collar piece is absorbed** by the far side. -/
theorem exists_homeomorph_far (S : TorusSplit TM T) (j : Fin k) (hk : k = 1)
    (Ψ : P ≃ₜ (Circle × Circle) × I) (h : Circle × Circle ≃ₜ Circle × Circle)
    (h0 : ∀ x, Ψ (T.torus 0 x) = (h x, 0)) (h1 : ∀ x, Ψ (T.torus j.succ x) = (x, 1)) :
    ∃ g : S.far j ≃ₜ M, ∀ x, g (S.farTorus j (h x)) = TM.torus 0 x := by
  classical
  subst hk
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hcj := S.isOpenEmbedding_collar (0 : Fin 1)
  -- the far side is a collar and a rest, and so is the manifold
  let E : (Circle × Circle) × Icc (0 : ℝ) 1 → S.far 0 := fun p =>
    ⟨S.collar 0 (p.1, p.2), (S.collar_mem_far_iff 0 _).2 p.2.2.1⟩
  have hEc : Continuous E := (hcj.continuous.comp (by fun_prop)).subtype_mk _
  have hE : IsClosedEmbedding E := hEc.isClosedEmbedding fun p q hpq => by
    have h' := hcj.injective (congrArg Subtype.val hpq)
    exact Prod.ext (Prod.ext_iff.1 h').1 (Subtype.ext (congrArg Prod.snd h' : (p.2 : ℝ) = q.2))
  let a : (Circle × Circle) × Icc (0 : ℝ) 1 → M := fun p =>
    if (p.2 : ℝ) ≤ 1 / 2 then S.incl (Ψ.symm (p.1, projIcc 0 1 zero_le_one (2 * p.2)))
      else S.collar 0 (p.1, 2 * p.2 - 1)
  have hjoin : ∀ x, S.incl (Ψ.symm (x, 1)) = S.collar 0 (x, 0) := fun x => by
    rw [S.collar_zero, ← h1, Ψ.symm_apply_apply]
  have hac : Continuous a := by
    refine Continuous.if_le (S.incl.continuous.comp (Ψ.symm.continuous.comp
      (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop)))))
      (hcj.continuous.comp (by fun_prop)) (by fun_prop) continuous_const fun p hp => ?_
    rw [hp, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right, show (1 : ℝ) - 1 = 0 by norm_num]
    exact hjoin p.1
  let R : Set M := S.far 0 \ S.collar 0 '' {p | p.2 < 1}
  have hR : IsClosed R :=
    (S.isClosed_far 0).sdiff (hcj.isOpenMap _ (isOpen_lt continuous_snd continuous_const))
  let R' : Set (S.far 0) := Subtype.val ⁻¹' R
  have hcover : ∀ y : S.far 0, y ∈ range E ∨ y ∈ R' := fun y => by
    by_cases hy : (y : M) ∈ S.collar 0 '' {p | p.2 < 1}
    · obtain ⟨p, hp, hpy⟩ := hy
      have h0' : 0 ≤ p.2 := (S.collar_mem_far_iff 0 p).1 (hpy ▸ y.2)
      exact Or.inl ⟨(p.1, ⟨p.2, h0', le_of_lt hp⟩), Subtype.ext hpy⟩
    · exact Or.inr ⟨y.2, hy⟩
  -- where both descriptions apply they agree
  have hagree : ∀ p, E p ∈ R' → a p = S.collar 0 (p.1, p.2) := fun p hp => by
    have h1' : (p.2 : ℝ) = 1 :=
      le_antisymm p.2.2.2 (not_lt.1 fun hlt => hp.2 ⟨(p.1, p.2), hlt, rfl⟩)
    show (if (p.2 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_neg (by rw [h1']; norm_num), h1', show (2 : ℝ) * 1 - 1 = 1 by norm_num]
  let g : S.far 0 → M := fun y => if hy : y ∈ range E then a hy.choose else y
  have hgE : ∀ p, g (E p) = a p := fun p => by
    have hp : E p ∈ range E := mem_range_self p
    show (if hy : E p ∈ range E then a hy.choose else _) = _
    rw [dif_pos hp, hE.injective hp.choose_spec]
  have hgR : ∀ y ∈ R', g y = y := fun y hy => by
    by_cases h' : y ∈ range E
    · obtain ⟨p, rfl⟩ := h'
      rw [hgE, hagree p hy]
    · exact dif_neg h'
  have hgc : Continuous g := by
    rw [← continuousOn_univ,
      show (univ : Set (S.far 0)) = range E ∪ R' from (eq_univ_of_forall hcover).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hE.isClosed_range
      (hR.preimage continuous_subtype_val)
    · rw [← image_univ, hE.isInducing.continuousOn_image_iff, continuousOn_univ,
        show g ∘ E = a from funext hgE]
      exact hac
    · exact continuous_subtype_val.continuousOn.congr hgR
  -- the images of the collar in the manifold
  have ha : ∀ p, ((p.2 : ℝ) ≤ 1 / 2 → a p ∈ range S.incl) ∧
      (1 / 2 < (p.2 : ℝ) → a p ∈ S.collar 0 '' {q | 0 < q.2 ∧ q.2 ≤ 1}) := fun p => by
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rw [show a p = _ from if_pos hp]
      exact mem_range_self _
    · rw [show a p = _ from if_neg (not_le.2 hp)]
      exact ⟨_, ⟨show (0 : ℝ) < 2 * (p.2 : ℝ) - 1 by linarith,
        show 2 * (p.2 : ℝ) - 1 ≤ 1 by linarith [p.2.2.2]⟩, rfl⟩
  have hnot : ∀ q : (Circle × Circle) × ℝ, 0 < q.2 → S.collar 0 q ∉ range S.incl :=
    fun q hq h' => absurd ((S.collar_mem_range_iff 0 q).1 h') (not_le.2 hq)
  have hRnot : ∀ y ∈ R, y ∉ range S.incl := fun y hy h' => by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (S.range_inter_far 0).subset ⟨h', hy.1⟩
    exact hy.2 ⟨(x, 0), show (0 : ℝ) < 1 from one_pos, (S.collar_zero 0 x).trans hx⟩
  have hainj : Injective a := by
    intro p q hpq
    by_cases hp : (p.2 : ℝ) ≤ 1 / 2 <;> by_cases hq : (q.2 : ℝ) ≤ 1 / 2
    · simp only [a, if_pos hp, if_pos hq] at hpq
      have h' := Ψ.symm.injective (S.isClosedEmbedding_incl.injective hpq)
      have h2 := congrArg (fun x : (Circle × Circle) × I => (x.2 : ℝ)) h'
      simp only at h2
      rw [projIcc_of_mem zero_le_one ⟨by linarith [p.2.2.1], by linarith⟩,
        projIcc_of_mem zero_le_one ⟨by linarith [q.2.2.1], by linarith⟩] at h2
      exact Prod.ext (Prod.ext_iff.1 h').1 (Subtype.ext (by simp only at h2; linarith))
    · obtain ⟨r, hr, hrq⟩ := (ha q).2 (not_le.1 hq)
      exact absurd (hrq ▸ hpq ▸ (ha p).1 hp) (hnot r hr.1)
    · obtain ⟨r, hr, hrp⟩ := (ha p).2 (not_le.1 hp)
      exact absurd (hrp ▸ hpq ▸ (ha q).1 hq) (hnot r hr.1)
    · simp only [a, if_neg hp, if_neg hq] at hpq
      have h' := hcj.injective hpq
      exact Prod.ext (Prod.ext_iff.1 h').1
        (Subtype.ext (by linarith [congrArg Prod.snd h']))
  have haR : ∀ p, a p ∈ R → E p ∈ R' := fun p hp => by
    rcases le_or_gt (p.2 : ℝ) (1 / 2) with hp' | hp'
    · exact absurd ((ha p).1 hp') (hRnot _ hp)
    refine ⟨(E p).2, ?_⟩
    rintro ⟨q, hq, hqp⟩
    rw [hcj.injective hqp] at hq
    refine hp.2 ⟨_, ?_, (if_neg (not_le.2 hp')).symm⟩
    show 2 * (p.2 : ℝ) - 1 < 1
    linarith [show (p.2 : ℝ) < 1 from hq]
  have hinj : Injective g := by
    intro y z hyz
    rcases hcover y with ⟨p, rfl⟩ | hy <;> rcases hcover z with ⟨q, rfl⟩ | hz
    · rw [hgE, hgE] at hyz
      rw [hainj hyz]
    · rw [hgE, hgR z hz] at hyz
      have hp := haR p (hyz ▸ hz)
      exact Subtype.ext ((hagree p hp).symm.trans hyz)
    · rw [hgR y hy, hgE] at hyz
      have hq := haR q (hyz ▸ hy)
      exact Subtype.ext (hyz.trans (hagree q hq))
    · rw [hgR y hy, hgR z hz] at hyz
      exact Subtype.ext hyz
  have hsurj : Surjective g := fun y => by
    rcases S.range_union_far.symm.subset (mem_univ y) with ⟨z, rfl⟩ | hy
    · have h2 : ((Ψ z).2 : ℝ) / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [(Ψ z).2.2.1], by linarith [(Ψ z).2.2.2]⟩
      refine ⟨E ((Ψ z).1, ⟨_, h2⟩), ?_⟩
      rw [hgE, show a _ = _ from if_pos (by show ((Ψ z).2 : ℝ) / 2 ≤ 1 / 2; linarith [(Ψ z).2.2.2])]
      show S.incl (Ψ.symm ((Ψ z).1, projIcc 0 1 zero_le_one (2 * (((Ψ z).2 : ℝ) / 2)))) = _
      rw [show (2 : ℝ) * (((Ψ z).2 : ℝ) / 2) = (Ψ z).2 by ring, projIcc_val, Prod.mk.eta,
        Ψ.symm_apply_apply]
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hy
      obtain rfl : l = 0 := Subsingleton.elim _ _
      by_cases hc : y ∈ S.collar 0 '' {p | p.2 < 1}
      · obtain ⟨q, hq, rfl⟩ := hc
        rcases ((S.collar_mem_far_iff 0 q).1 hl).eq_or_lt with hz | hz
        · refine ⟨E (q.1, ⟨1 / 2, by norm_num, by norm_num⟩), ?_⟩
          rw [hgE, show a _ = _ from if_pos (le_refl (1 / 2 : ℝ))]
          show S.incl (Ψ.symm (q.1, projIcc 0 1 zero_le_one (2 * (1 / 2)))) = _
          rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
          exact (hjoin q.1).trans (congrArg (S.collar 0) (Prod.ext rfl hz))
        · refine ⟨E (q.1, ⟨(q.2 + 1) / 2, by linarith, by linarith [show q.2 < 1 from hq]⟩), ?_⟩
          rw [hgE, show a _ = _ from if_neg (by show ¬ (q.2 + 1) / 2 ≤ 1 / 2; linarith)]
          exact congrArg (S.collar 0) (Prod.ext rfl (show 2 * ((q.2 + 1) / 2) - 1 = q.2 by ring))
      · exact ⟨⟨y, hl⟩, hgR _ ⟨hl, hc⟩⟩
  have : CompactSpace (S.far 0) := isCompact_iff_compactSpace.1 (S.isClosed_far 0).isCompact
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hgc,
    fun x => ?_⟩
  show g (E (h x, ⟨0, le_rfl, zero_le_one⟩)) = _
  rw [hgE, show a _ = _ from if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  show S.incl (Ψ.symm (h x, projIcc 0 1 zero_le_one (2 * 0))) = _
  rw [mul_zero, projIcc_left]
  exact (congrArg S.incl ((congrArg Ψ.symm (h0 x)).symm.trans (Ψ.symm_apply_apply _))).trans
    (S.incl_torus_zero x)

/-- **A piece two tori of which have one group** passes the bound from the far side on. -/
theorem boundsCyclicSlopes_of_boundary_groups (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hP : IsToralPiece P) (S : TorusSplit TM T)
    (hfar : ∀ i, BoundsCyclicSlopes (S.far i) (S.farTorus i)) (j : Fin k)
    (γ : Path (boundaryTorusMap T 0 (1, 1)) (boundaryTorusMap T j.succ (1, 1)))
    (hgrp : (boundaryClassHom T j.succ γ).range = (torusClassHom (boundaryTorusMap T 0)).range) :
    BoundsCyclicSlopes M ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩ := by
  obtain ⟨Ψ, h, hk, h0, h1⟩ := exists_product_of_boundary_groups hP T j γ hgrp
  obtain ⟨g, hg⟩ := S.exists_homeomorph_far j hk Ψ h h0 h1
  intro r₁ r₂ hr₁ hr₂ W₁ W₂ _ _ hW₁ hW₂ x₁ x₂ hc₁ hc₂
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨csB, -, TB, -, -, -, hTB⟩ :=
    (S.isTorusCut_near j).exists_boundaryTori_right hor TM (S.range_torus_subset_near j)
  let := csB
  have := (S.isTorusCut_near j).pathConnectedSpace_right
  let γ₀ := PathConnectedSpace.somePath ((1 : Circle), (1 : Circle)) (h (1, 1))
  obtain ⟨L, hLco, hLd, hL⟩ := exists_slope_transport h γ₀
  let τ : C(Circle × Circle, M) := ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩
  let h' : C(Circle × Circle, Circle × Circle) := h
  let g' : C(S.far j, M) := g
  let θ := g'.comp (S.farTorus j)
  -- the classes of a slope on the two tori
  have key : ∀ τ' : C(Circle × Circle, M), θ.comp h' = τ' →
      ∃ γ' : Path (θ (1, 1)) (τ' (1, 1)), ∀ b, fundamentalGroupMulEquivOfPath γ'.symm
        (FundamentalGroup.map τ' (1, 1) (slopeClass b)) =
          FundamentalGroup.map θ (1, 1) (slopeClass (L b)) := by
    rintro _ rfl
    refine ⟨γ₀.map θ.continuous, fun b => ?_⟩
    rw [hL, FundamentalGroup.map_fundamentalGroupMulEquivOfPath θ γ₀.symm]
    exact congrArg _ (FundamentalGroup.map_comp_apply θ h' (1, 1) _)
  obtain ⟨γ', hγ'⟩ := key τ (ContinuousMap.ext hg)
  have hcyc : ∀ (r : ℤ × ℤ), IsCoprime r.1 r.2 → ∀ (W : Type) [TopologicalSpace W],
      IsDehnFilling M (fun _ : Unit => range τ) (fun _ u => τ (u ^ r.1, u ^ r.2)) W → ∀ w : W,
      IsCyclic (FundamentalGroup W w) → ∃ (Y : Type) (_ : TopologicalSpace Y) (y : Y),
        IsCyclic (FundamentalGroup Y y) ∧ IsDehnFilling (S.far j)
          (fun _ : Unit => range (S.farTorus j))
          (fun _ u => S.farTorus j (u ^ (L r).1, u ^ (L r).2)) Y := by
    intro r hr W _ hW w hw
    refine exists_cyclic_filling TB (S.farTorus j) hTB (hLco r hr) ?_
    obtain ⟨J, _, -, hJ⟩ := TM.exists_fillingMap 0 hr hW
    let q := QuotientGroup.mk' (Subgroup.normalClosure
      {FundamentalGroup.map (S.farTorus j) (1, 1) (slopeClass (L r))})
    let Eg := MulEquiv.ofBijective (FundamentalGroup.map g' (S.farTorus j (1, 1)))
      (FundamentalGroup.map_homeomorph_bijective g _)
    let q' : FundamentalGroup M (θ (1, 1)) →* _ := q.comp Eg.symm.toMonoidHom
    have hq' : q' (fundamentalGroupMulEquivOfPath γ'.symm
        (FundamentalGroup.map τ (1, 1) (slopeClass r))) = 1 := by
      rw [hγ']
      show q (Eg.symm (FundamentalGroup.map θ (1, 1) (slopeClass (L r)))) = 1
      rw [show FundamentalGroup.map θ (1, 1) (slopeClass (L r)) =
        Eg (FundamentalGroup.map (S.farTorus j) (1, 1) (slopeClass (L r))) from
        FundamentalGroup.map_comp_apply g' (S.farTorus j) _ _, Eg.symm_apply_apply]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    have : IsCyclic (FundamentalGroup W (J (θ (1, 1)))) :=
      (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath w _)).isCyclic.1 hw
    have hker := (hJ (θ (1, 1))).2 q' (killsLoopsThrough_of_slopeClass τ r γ' q' hq')
    refine isCyclic_of_surjective (MonoidHom.liftOfRightInverse _ _
      (surjInv_eq (hJ (θ (1, 1))).1) ⟨q', hker⟩) fun b => ?_
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ b
    refine ⟨FundamentalGroup.map J _ (Eg b),
      (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans ?_⟩
    exact congrArg q (Eg.symm_apply_apply b)
  obtain ⟨Y₁, _, y₁, hy₁, hY₁⟩ := hcyc r₁ hr₁ W₁ hW₁ x₁ hc₁
  obtain ⟨Y₂, _, y₂, hy₂, hY₂⟩ := hcyc r₂ hr₂ W₂ hW₂ x₂ hc₂
  rcases hfar j (L r₁) (L r₂) (hLco r₁ hr₁) (hLco r₂ hr₂) Y₁ Y₂ hY₁ hY₂ y₁ y₂ hy₁ hy₂ with hle | hF
  · exact Or.inl (hLd r₁ r₂ ▸ hle)
  · exact Or.inr ((nonempty_seifertFibration_congr g).1 hF)

end TorusSplit

end Manifold3.CyclicSurgery
