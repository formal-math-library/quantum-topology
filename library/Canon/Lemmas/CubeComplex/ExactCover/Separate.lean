/-
The separations behind exact covers.
-/
import Canon.Lemmas.CubeComplex.ExactCover.Pair

/-!
# Deep subgroups separating configurations

First one normal subgroup of finite index, the same for all cores, moves cores far, identifies no
two hyperplanes within reach, changes no nearness and creates no crossing. Below it a subgroup of
finite index of the stabiliser of a core is extended to one of the group that identifies no more
hyperplanes cutting the core. For two orbits of hyperplanes within reach but not near, a
subgroup of finite index containing the group of their chain keeps the cores cut by one apart
from those cut by the other.

## Main results

* `CubeComplex.ExactCover.IsCoreFamily.exists_constants`, `exists_threshold`.
* `CubeComplex.ExactCover.Threshold.exists_extension`, `exists_pair`.
-/

open MulAction
open scoped Classical

universe u

namespace CubeComplex.ExactCover

variable {G V P α : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G α]

/-- Finitely many properties, each forced by some normal subgroup of finite index, are forced by
one. -/
theorem exists_normal_forall {I : Type*} [Finite I] {Q : I → G → Prop}
    (h : ∀ i, ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ n ∈ N, Q i n) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ n ∈ N, ∀ i, Q i n := by
  choose N hN hfin hQ using h
  exact ⟨⨅ i, N i, Subgroup.normal_iInf_normal hN, Subgroup.finiteIndex_iInf hfin,
    fun n hn i => hQ i n (Subgroup.mem_iInf.1 hn i)⟩

/-- Bounds for a core family: hyperbolicity, overlaps, and dimension. -/
structure Bounds (X : HalfspaceSystem V P) (C : α → Set V) (δ K D : ℕ) : Prop where
  /-- The four-point condition. -/
  fourPoint : ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
    max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ
  /-- The segments are long. -/
  le_bound : 2 * δ ≤ K
  /-- Points of a core near another one are at most `K` apart. -/
  overlap : ∀ b c : α, b ≠ c → ∀ x ∈ C b, ∀ y ∈ C b, (∃ v ∈ C c, X.graph.dist x v ≤ 3 * δ) →
    (∃ v ∈ C c, X.graph.dist y v ≤ 3 * δ) → X.graph.dist x y ≤ K
  /-- Hyperplanes cutting two cores are near in each. -/
  nearIn : ∀ b c : α, b ≠ c → ∀ p q, X.CutsSet (C b) p → X.CutsSet (C c) p → X.CutsSet (C b) q →
    X.CutsSet (C c) q → X.NearIn (C b) K p q
  /-- Pairwise crossing hyperplanes are at most `D`. -/
  dimension : ∀ s : Finset P, (s : Set P).Pairwise X.Crosses → s.card ≤ D

/-- How far the walks of colours may look. -/
def reach (K D : ℕ) : ℕ := max K ((K + 2) * D + 1)

namespace IsCoreFamily

variable {X : HalfspaceSystem V P} {C : α → Set V} (hC : IsCoreFamily G X C)
include hC

/-- The bounds exist. -/
theorem exists_constants : ∃ δ K D, Bounds X C δ K D := by
  have := hC.finite_orbits
  have := hC.finite_cores
  have := hC.nonempty
  obtain ⟨δ, hδ⟩ := HalfspaceSystem.exists_fourPoint hC.hyperbolic hC.smul_step hC.finite_next
    hC.finite_stabilizer
  obtain ⟨D, hD⟩ := HalfspaceSystem.exists_card_le_of_pairwise_crosses (G := G) hC.smul_step
    hC.finite_next
  obtain ⟨L, hL⟩ := HalfspaceSystem.exists_overlap_bound hC.smul_step hC.finite_next
    hC.finite_stabilizer hC.smul_mem hC.smul_mem hC.cofinite hC.cofinite (3 * δ)
  have hov : ∀ b c : α, b ≠ c → ∀ x ∈ C b, ∀ y ∈ C b, (∃ v ∈ C c, X.graph.dist x v ≤ 3 * δ) →
      (∃ v ∈ C c, X.graph.dist y v ≤ 3 * δ) → X.graph.dist x y ≤ L := fun b c hbc =>
    hL b c (hC.malnormal b c hbc)
  refine ⟨δ, 4 * (δ + L), D, hδ, by omega, fun b c hbc x hx y hy h h' =>
    (hov b c hbc x hx y hy h h').trans (by omega), fun b c hbc p q hp hp' hq hq' => ?_, hD⟩
  exact HalfspaceSystem.nearIn_of_cuts_both hδ (hC.convex b) (hC.core_nonempty b) (hC.convex c)
    (fun x hx y hy ⟨v, hv, hxv⟩ ⟨w, hw, hyw⟩ =>
      hov b c hbc x hx y hy ⟨v, hv, by omega⟩ ⟨w, hw, by omega⟩) hp hp' hq hq'

/-- Two sets cofinite under two subgroups meet in one cofinite under their intersection. -/
theorem exists_finite_inter {A B : Set V} {H K : Subgroup G}
    (hA : ∃ F : Set V, F.Finite ∧ ∀ v ∈ A, ∃ g ∈ H, g • v ∈ F)
    (hB : ∃ F : Set V, F.Finite ∧ ∀ v ∈ B, ∃ g ∈ K, g • v ∈ F) :
    ∃ F : Set V, F.Finite ∧ ∀ v ∈ A ∩ B, ∃ g ∈ H ⊓ K, g • v ∈ F := by
  obtain ⟨FA, hFA, hA⟩ := hA
  obtain ⟨FB, hFB, hB⟩ := hB
  -- an element of `K` and one of `H` differ by one moving the first finite set to the second
  let Φ : Set G := ⋃ f ∈ FA, {φ | φ • f ∈ FB}
  have hΦ : Φ.Finite := hFA.biUnion fun f _ =>
    HalfspaceSystem.finite_setOf_smul_mem hC.finite_stabilizer f hFB
  let pick : G → G := fun φ => if h : ∃ h₀ ∈ H, φ * h₀ ∈ K then h.choose else 1
  refine ⟨⋃ φ ∈ Φ, ((pick φ)⁻¹ • ·) '' FA, hΦ.biUnion fun φ _ => hFA.image _, fun v hv => ?_⟩
  obtain ⟨h, hh, hhv⟩ := hA v hv.1
  obtain ⟨k, hk, hkv⟩ := hB v hv.2
  have hex : ∃ h₀ ∈ H, (k * h⁻¹) * h₀ ∈ K := ⟨h, hh, by simpa using hk⟩
  have hp : pick (k * h⁻¹) ∈ H ∧ (k * h⁻¹) * pick (k * h⁻¹) ∈ K := by
    simp only [pick, dif_pos hex]
    exact hex.choose_spec
  refine ⟨(pick (k * h⁻¹))⁻¹ * h, ⟨H.mul_mem (H.inv_mem hp.1) hh, ?_⟩,
    Set.mem_iUnion₂.2 ⟨k * h⁻¹, Set.mem_biUnion hhv (by
      rw [Set.mem_ofPred_eq, mul_smul, inv_smul_smul]; exact hkv), h • v, hhv,
      (mul_smul _ _ _).symm⟩⟩
  have := K.mul_mem (K.inv_mem hp.2) hk
  simpa [mul_assoc] using this

end IsCoreFamily

/-- A normal subgroup of finite index that separates the configurations common to all cores. -/
structure Threshold (X : HalfspaceSystem V P) (C : α → Set V) (K D : ℕ) (N : Subgroup G) :
    Prop where
  /-- It is normal. -/
  normal : N.Normal
  /-- It has finite index. -/
  finiteIndex : N.FiniteIndex
  /-- It fixes no vertex. -/
  free : ∀ n ∈ N, ∀ v : V, n • v = v → n = 1
  /-- It moves cores far. -/
  far : ∀ n ∈ N, ∀ a : α, n • a ≠ a → ∀ x ∈ C a, ∀ y ∈ C (n • a), K < X.graph.dist x y
  /-- It identifies no hyperplanes within reach. -/
  self : ∀ n ∈ N, ∀ a p, X.NearIn (C a) (reach K D) p (n • p) → n • p = p
  /-- It changes no nearness within reach. -/
  cross : ∀ n ∈ N, ∀ a p q, X.NearIn (C a) (reach K D) p q → X.NearIn (C a) K p (n • q) →
    X.NearIn (C a) K p q
  /-- It creates no crossing at a vertex. -/
  crosses : ∀ n ∈ N, ∀ u p q, (∃ w, X.Step u p w) → (∃ w, X.Step u q w) →
    X.Crosses (n • p) q → X.Crosses p q

namespace IsCoreFamily

variable {X : HalfspaceSystem V P} {C : α → Set V} (hC : IsCoreFamily G X C)
include hC

/-- A threshold exists. -/
theorem exists_threshold (K D : ℕ) : ∃ N : Subgroup G, Threshold X C K D N := by
  have := hC.finite_orbits
  have := hC.nonempty
  have := hC.separable.residuallyFinite hC.hyperbolic
  obtain ⟨S, hS, hSg⟩ := hC.exists_generators
  obtain ⟨k₀, hk₀⟩ := Subgroup.exists_isCentredHyperbolic_mulCayley hC.hyperbolic hS hSg
  set R : Set V := Set.range fun o : orbitRel.Quotient G V => o.out with hR
  have hRfin : R.Finite := Set.finite_range _
  have hrep : ∀ x : V, ∃ g : G, g • x ∈ R := fun x => by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) x)
    exact ⟨g, ⟦x⟧, hg.symm⟩
  let ball : V → Set V := fun x => {y | X.graph.dist x y ≤ reach K D}
  have hball : ∀ x, (ball x).Finite := fun x =>
    HalfspaceSystem.finite_setOf_dist_le hC.finite_next x _
  let next : V → Set P := fun x => {p | ∃ w, X.Step x p w}
  -- the configurations at the representatives
  let Icore : Set (α × α) :=
    ⋃ x ∈ R, ⋃ y ∈ ball x, {b | x ∈ C b} ×ˢ {b | y ∈ C b}
  have hIcore : Icore.Finite := hRfin.biUnion fun x _ => (hball x).biUnion fun y _ =>
    (hC.finite_cores_through x).prod (hC.finite_cores_through y)
  let Iwall : Set (P × P) := ⋃ x ∈ R, ⋃ y ∈ ball x, next x ×ˢ next y
  have hIwall : Iwall.Finite := hRfin.biUnion fun x _ => (hball x).biUnion fun y _ =>
    (hC.finite_next x).prod (hC.finite_next y)
  let Iat : Set (α × P × P) :=
    ⋃ x ∈ R, ⋃ y ∈ ball x, {b | x ∈ C b} ×ˢ (next x ×ˢ next y)
  have hIat : Iat.Finite := hRfin.biUnion fun x _ => (hball x).biUnion fun y _ =>
    (hC.finite_cores_through x).prod ((hC.finite_next x).prod (hC.finite_next y))
  have hqcwall : ∀ {x : V} {p : P}, p ∈ next x → (stabilizer G p).IsQuasiconvex S :=
    fun {x p} ⟨w, hw⟩ => hC.isQuasiconvex_stabilizer_wall hS hSg ⟨x, w, hw⟩
  have := hIcore.to_subtype
  obtain ⟨Nfar, hfarN, hfarF, hfar⟩ := exists_normal_forall
    (Q := fun (i : Icore) n => n • i.1.1 = i.1.2 → i.1.1 = i.1.2) fun i => by
      obtain ⟨N, hN, hf, h⟩ := hC.exists_normal_orbit hS hSg
        (Subgroup.isQuasiconvex_bot hSg hk₀) i.1.1 i.1.2 (hC.isQuasiconvex_stabilizer hS hSg _)
      refine ⟨N, hN, hf, fun n hn e => ?_⟩
      obtain ⟨h', hh', e'⟩ := h n hn 1 (one_mem _) (by rw [one_smul]; exact e)
      rwa [Subgroup.mem_bot.1 hh', one_smul] at e'
  have := hIwall.to_subtype
  obtain ⟨Nself, hselfN, hselfF, hself⟩ := exists_normal_forall
    (Q := fun (i : Iwall) n => n • i.1.1 = i.1.2 → i.1.1 = i.1.2) fun i => by
      obtain ⟨x, -, hx⟩ := Set.mem_iUnion₂.1 i.2
      obtain ⟨y, -, hp, -⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨N, hN, hf, h⟩ := hC.exists_normal_orbit hS hSg
        (Subgroup.isQuasiconvex_bot hSg hk₀) i.1.1 i.1.2 (hqcwall hp)
      refine ⟨N, hN, hf, fun n hn e => ?_⟩
      obtain ⟨h', hh', e'⟩ := h n hn 1 (one_mem _) (by rw [one_smul]; exact e)
      rwa [Subgroup.mem_bot.1 hh', one_smul] at e'
  have := hIat.to_subtype
  have hcar : ∀ p : P, ∃ F : Set V, F.Finite ∧ ∀ v, (∃ w, X.Step v p w) →
      ∃ g ∈ stabilizer G p, g • v ∈ F := fun p =>
    let ⟨T, hT, hTp⟩ := HalfspaceSystem.exists_finite_carrier_orbits (G := G) hC.smul_step
      hC.finite_next p
    ⟨T, hT, fun v hv => let ⟨g, hg, t, ht, e⟩ := hTp v hv
      ⟨g⁻¹, inv_mem hg, by rwa [e, inv_smul_smul]⟩⟩
  obtain ⟨Ncross, hcrossN, hcrossF, hcross⟩ := exists_normal_forall
    (Q := fun (i : Iat) n => X.NearIn (C i.1.1) K i.1.2.1 (n • i.1.2.2) →
      X.NearIn (C i.1.1) K i.1.2.1 i.1.2.2) fun i => by
      obtain ⟨⟨b, p, q⟩, hi⟩ := i
      obtain ⟨x, -, hx⟩ := Set.mem_iUnion₂.1 hi
      obtain ⟨y, -, -, hp, hq⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨F, hF, hFc⟩ := hC.exists_finite_inter (hC.cofinite b)
        (B := {v | ∃ w, X.Step v p w}) (hcar p)
      let J : Set P := ⋃ f ∈ F, ⋃ z ∈ {z | X.graph.dist f z ≤ K}, next z
      have hJ : J.Finite := hF.biUnion fun f _ =>
        (HalfspaceSystem.finite_setOf_dist_le hC.finite_next f K).biUnion fun z _ =>
          hC.finite_next z
      have := hJ.to_subtype
      obtain ⟨N, hN, hf, h⟩ := exists_normal_forall (Q := fun (r : J) n =>
        ∀ h ∈ stabilizer G b ⊓ stabilizer G p, n • q = h • r.1 →
          ∃ h' ∈ stabilizer G b ⊓ stabilizer G p, q = h' • r.1) fun r =>
        hC.exists_normal_orbit hS hSg
          ((hC.isQuasiconvex_stabilizer hS hSg b).inf hSg hS hk₀ (hqcwall hp)) q r.1 (hqcwall hq)
      refine ⟨N, hN, hf, fun n hn hnear => ?_⟩
      obtain ⟨x', hx', y', hy', ⟨x'', hx'', hxp⟩, ⟨y'', hy'', hyq⟩, hd⟩ := hnear
      obtain ⟨g, hg, hgx⟩ := hFc x' ⟨hx', x'', hxp⟩
      have hgb : ∀ v ∈ C b, g • v ∈ C b := fun v hv => hC.smul_mem_of_stabilizer hg.1 hv
      have hmem : g • n • q ∈ J := Set.mem_iUnion₂.2 ⟨g • x', hgx, Set.mem_iUnion₂.2
        ⟨g • y', by rw [Set.mem_ofPred_eq, HalfspaceSystem.dist_smul hC.smul_step]; exact hd,
          g • y'', hC.smul_step g hyq⟩⟩
      have hgnear : X.NearIn (C b) K p (g • n • q) := by
        have := HalfspaceSystem.NearIn.smul hC.smul_step g hgb
          (⟨x', hx', y', hy', ⟨x'', hx'', hxp⟩, ⟨y'', hy'', hyq⟩, hd⟩ :
            X.NearIn (C b) K p (n • q))
        rwa [mem_stabilizer_iff.1 hg.2] at this
      obtain ⟨h', hh', e⟩ := h n hn ⟨_, hmem⟩ g⁻¹ (inv_mem hg) (inv_smul_smul g (n • q)).symm
      have := hgnear.smul hC.smul_step h'
        (fun v hv => hC.smul_mem_of_stabilizer hh'.1 hv : ∀ v ∈ C b, h' • v ∈ C b)
      rw [mem_stabilizer_iff.1 hh'.2] at this
      simp only at e
      rwa [← e] at this
  obtain ⟨Nosc, hoscN, hoscF, hosc⟩ := exists_normal_forall
    (Q := fun (i : Iwall) n => X.Crosses (n • i.1.1) i.1.2 → X.Crosses i.1.1 i.1.2) fun i => by
      obtain ⟨⟨p, q⟩, hi⟩ := i
      obtain ⟨x, -, hx⟩ := Set.mem_iUnion₂.1 hi
      obtain ⟨y, -, hp, hq⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨F, hF, hFc⟩ := hcar q
      have hJ : (⋃ f ∈ F, next f).Finite := hF.biUnion fun f _ => hC.finite_next f
      have := hJ.to_subtype
      obtain ⟨N, hN, hf, h⟩ := exists_normal_forall (Q := fun (r : (⋃ f ∈ F, next f : Set P)) n =>
        ∀ h ∈ stabilizer G q, n • p = h • r.1 → ∃ h' ∈ stabilizer G q, p = h' • r.1) fun r =>
        hC.exists_normal_orbit hS hSg (hqcwall hq) p r.1 (hqcwall hp)
      refine ⟨N, hN, hf, fun n hn hcr => ?_⟩
      obtain ⟨z, ⟨zp, hzp⟩, hzq⟩ := hcr.exists_nextTo
      obtain ⟨g, hg, hgz⟩ := hFc z hzq
      have hgcr := hcr.smul hC.smul_step g
      rw [mem_stabilizer_iff.1 hg] at hgcr
      obtain ⟨h', hh', e⟩ := h n hn
        ⟨g • n • p, Set.mem_iUnion₂.2 ⟨g • z, hgz, g • zp, hC.smul_step g hzp⟩⟩ g⁻¹ (inv_mem hg)
        (inv_smul_smul g (n • p)).symm
      have := hgcr.smul hC.smul_step h'
      rw [mem_stabilizer_iff.1 hh'] at this
      simp only at e
      rwa [← e] at this
  obtain ⟨Nfree, hfreeN, hfreeF, hfree⟩ := HalfspaceSystem.exists_finiteIndex_le_dist (G := G)
    hC.smul_step hC.finite_next hC.finite_stabilizer 1
  have hconj : ∀ {N : Subgroup G}, N.Normal → ∀ {n : G}, n ∈ N → ∀ g : G,
      g * n * g⁻¹ ∈ N := fun {N} hN {n} hn g => hN.conj_mem n hn g
  have hsmul : ∀ {β : Type u} [MulAction G β] (g n : G) (b : β),
      (g * n * g⁻¹) • g • b = g • n • b := fun g n b => by
    rw [mul_smul, mul_smul, inv_smul_smul]
  refine ⟨Nfar ⊓ Nself ⊓ Ncross ⊓ Nosc ⊓ Nfree, ⟨inferInstance, inferInstance,
    fun n hn v e => ?_, fun n hn a hna x hx y hy => ?_, fun n hn a p hnear => ?_,
    fun n hn a p q hnear hK => ?_, fun n hn u p q hp hq hcr => ?_⟩⟩
  · by_contra hne
    have := hfree n hn.2 hne v
    rw [e, SimpleGraph.dist_self] at this
    omega
  · by_contra hle
    obtain ⟨g, hg⟩ := hrep x
    refine hna (smul_left_cancel g ?_)
    have hmem : (g • a, g • n • a) ∈ Icore := Set.mem_iUnion₂.2 ⟨g • x, hg,
      Set.mem_iUnion₂.2 ⟨g • y, by
        rw [Set.mem_ofPred_eq, HalfspaceSystem.dist_smul hC.smul_step]
        exact (not_lt.1 hle).trans (le_max_left _ _),
      hC.smul_mem g a x hx, hC.smul_mem g _ y hy⟩⟩
    exact (hfar (g * n * g⁻¹) (hconj hfarN hn.1.1.1.1 g) ⟨_, hmem⟩ (hsmul g n a)).symm
  · obtain ⟨x, hx, y, hy, ⟨x', -, hxp⟩, ⟨y', -, hyp⟩, hd⟩ := hnear
    obtain ⟨g, hg⟩ := hrep x
    refine smul_left_cancel g ?_
    have hmem : (g • p, g • n • p) ∈ Iwall := Set.mem_iUnion₂.2 ⟨g • x, hg,
      Set.mem_iUnion₂.2 ⟨g • y, by
        rw [Set.mem_ofPred_eq, HalfspaceSystem.dist_smul hC.smul_step]
        exact hd, ⟨g • x', hC.smul_step g hxp⟩, g • y', hC.smul_step g hyp⟩⟩
    exact (hself (g * n * g⁻¹) (hconj hselfN hn.1.1.1.2 g) ⟨_, hmem⟩ (hsmul g n p)).symm
  · obtain ⟨x, hx, y, hy, ⟨x', -, hxp⟩, ⟨y', -, hyq⟩, hd⟩ := hnear
    obtain ⟨g, hg⟩ := hrep x
    have hmem : (g • a, g • p, g • q) ∈ Iat := Set.mem_iUnion₂.2 ⟨g • x, hg,
      Set.mem_iUnion₂.2 ⟨g • y, by
        rw [Set.mem_ofPred_eq, HalfspaceSystem.dist_smul hC.smul_step]
        exact hd, hC.smul_mem g a x hx, ⟨g • x', hC.smul_step g hxp⟩,
        g • y', hC.smul_step g hyq⟩⟩
    have h1 := hcross (g * n * g⁻¹) (hconj hcrossN hn.1.1.2 g) ⟨_, hmem⟩ (by
      rw [hsmul]; exact hK.smul hC.smul_step g (hC.smul_mem g a))
    have h2 := h1.smul hC.smul_step g⁻¹ (hC.smul_mem g⁻¹ (g • a))
    simpa using h2
  · obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    obtain ⟨g, hg⟩ := hrep u
    have hmem : (g • p, g • q) ∈ Iwall := Set.mem_iUnion₂.2 ⟨g • u, hg,
      Set.mem_iUnion₂.2 ⟨g • u, by simp [ball],
        ⟨g • p', hC.smul_step g hp'⟩, g • q', hC.smul_step g hq'⟩⟩
    have h1 := hosc (g * n * g⁻¹) (hconj hoscN hn.1.2 g) ⟨_, hmem⟩ (by
      rw [hsmul]; exact hcr.smul hC.smul_step g)
    exact (HalfspaceSystem.crosses_smul_iff hC.smul_step g).1 h1

end IsCoreFamily

namespace Threshold

variable {X : HalfspaceSystem V P} {C : α → Set V} {δ K D : ℕ} {N : Subgroup G}
  (hC : IsCoreFamily G X C) (hB : Bounds X C δ K D) (hN : Threshold X C K D N) {a : α}
  {J : Subgroup G} (hJa : J ≤ stabilizer G a) (hJN : J ≤ N)
  (hJi : J.relIndex (stabilizer G a) ≠ 0)

include hC hN hJa hJN hJi in
/-- A subgroup of a core stabiliser extends without identifying more of the core. -/
theorem exists_extension : ∃ U : Subgroup G, U.FiniteIndex ∧ J ≤ U ∧ U ≤ N ∧
    (∀ u ∈ U, u • a = a → u ∈ J) ∧
    ∀ u ∈ U, ∀ p, X.CutsSet (C a) p → X.CutsSet (C a) (u • p) → ∃ j ∈ J, j • p = u • p := by
  have := hN.normal
  have := hN.finiteIndex
  obtain ⟨S, hS, hSg⟩ := hC.exists_generators
  obtain ⟨k₀, hk₀⟩ := Subgroup.exists_isCentredHyperbolic_mulCayley hC.hyperbolic hS hSg
  have hJqc : J.IsQuasiconvex S :=
    (hC.isQuasiconvex_stabilizer hS hSg a).of_relIndex_ne_zero hSg hk₀ hJa hJi
  obtain ⟨W, hW, hWcut, hWc⟩ := hC.exists_finite_walls hJa hJi
  have := hW.to_subtype
  obtain ⟨N₁, hN₁n, hN₁f, hN₁⟩ := exists_normal_forall (Q := fun (i : W × W) n =>
    ∀ h ∈ J, n • i.1.1 = h • i.2.1 → ∃ h' ∈ J, i.1.1 = h' • i.2.1) fun i => by
    obtain ⟨v, hv, w, hw, hne⟩ := hWcut _ i.1.2
    obtain ⟨x, -, ⟨y, -, hxy⟩, -⟩ := HalfspaceSystem.exists_edge_between (hC.convex a) hv hw hne
    exact hC.exists_normal_orbit hS hSg hJqc _ _
      (hC.isQuasiconvex_stabilizer_wall hS hSg ⟨x, y, hxy⟩)
  have : (J.subgroupOf (stabilizer G a)).FiniteIndex := ⟨hJi⟩
  have : Finite (stabilizer G a ⧸ J.subgroupOf (stabilizer G a)) :=
    Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨N₂, hN₂n, hN₂f, hN₂⟩ := exists_normal_forall
    (Q := fun (c : stabilizer G a ⧸ J.subgroupOf (stabilizer G a)) n =>
      ∀ h ∈ J, n * h = (c.out : G) → (c.out : G) ∈ J) fun c => by
    by_cases hc : (c.out : G) ∈ J
    · exact ⟨⊤, inferInstance, inferInstance, fun _ _ _ _ _ => hc⟩
    obtain ⟨L, hL, hJL, hcL⟩ := hC.separable S hS hSg J hJqc _ hc
    refine ⟨L.normalCore, inferInstance, inferInstance, fun n hn h hh e => (hcL ?_).elim⟩
    rw [← e]
    exact L.mul_mem (Subgroup.normalCore_le _ hn) (hJL hh)
  refine ⟨J ⊔ (N ⊓ N₁ ⊓ N₂), Subgroup.finiteIndex_of_le le_sup_right, le_sup_left,
    sup_le hJN (inf_le_left.trans inf_le_left), fun u hu hua => ?_, fun u hu p hp hup => ?_⟩
  · obtain ⟨j, hj, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hu
    have hna : n ∈ stabilizer G a := by
      have := mul_mem ((stabilizer G a).inv_mem (hJa hj)) (mem_stabilizer_iff.2 hua)
      simpa using this
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf (stabilizer G a))
      (⟨n, hna⟩ : stabilizer G a)
    have h1 := hN₂ n hn.2 (QuotientGroup.mk (⟨n, hna⟩ : stabilizer G a)) _
      (Subgroup.mem_subgroupOf.1 l.2) (by rw [hl]; rfl)
    rw [hl] at h1
    refine J.mul_mem hj ?_
    simpa using J.mul_mem h1 (J.inv_mem (Subgroup.mem_subgroupOf.1 l.2))
  · obtain ⟨j, hj, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hu
    obtain ⟨j₁, hj₁, h₁⟩ := hWc p hp
    obtain ⟨j₂, hj₂, h₂⟩ := hWc _ hup
    obtain ⟨h', hh', e⟩ := hN₁ (j₁ * n * j₁⁻¹) (hN₁n.conj_mem n hn.1.2 j₁) (⟨_, h₁⟩, ⟨_, h₂⟩)
      (j₁ * j⁻¹ * j₂⁻¹) (J.mul_mem (J.mul_mem hj₁ (J.inv_mem hj)) (J.inv_mem hj₂))
      (by simp [mul_smul])
    simp only at e
    refine ⟨j₂⁻¹ * h'⁻¹ * j₁, J.mul_mem (J.mul_mem (J.inv_mem hj₂) (J.inv_mem hh')) hj₁, ?_⟩
    rw [mul_smul, mul_smul, e, inv_smul_smul, inv_smul_smul]

include hC hB hN hJa hJN hJi in
/-- Two orbits within reach but not near give a subgroup of finite index in which no core outside
the orbit of the given one joins them. -/
theorem exists_pair {U : Subgroup G} (hUf : U.FiniteIndex) (hJU : J ≤ U) (hUN : U ≤ N)
    (hUa : ∀ u ∈ U, u • a = a → u ∈ J)
    (hUinj : ∀ u ∈ U, ∀ p, X.CutsSet (C a) p → X.CutsSet (C a) (u • p) → ∃ j ∈ J, j • p = u • p)
    {p q : P} (hp : X.CutsSet (C a) p) (hq : X.CutsSet (C a) q)
    (hnear : X.NearIn (C a) (reach K D) p q) (hfar : ¬X.NearIn (C a) K p q) :
    ∃ E : Subgroup G, E.FiniteIndex ∧ J ≤ E ∧ E ≤ U ∧
      (∀ r, (∃ j ∈ J, j • p = r ∨ j • q = r) → U ⊓ stabilizer G r ≤ E) ∧
      ∀ e ∈ E, ∀ b b', X.CutsSet (C b) p → X.CutsSet (C b') q → e • b' = b → ∃ u ∈ U, u • a = b := by
  set T : Set P := {r | ∃ j ∈ J, j • p = r ∨ j • q = r} with hT
  have hstab : ∀ {j}, j ∈ J → ∀ v ∈ C a, j • v ∈ C a := fun hj v hv =>
    hC.smul_mem_of_stabilizer (hJa hj) hv
  have hrefl : ∀ r, X.CutsSet (C a) r → X.NearIn (C a) K r r := by
    rintro r ⟨v, hv, w, hw, hne⟩
    obtain ⟨x, hx, hxe, -⟩ := HalfspaceSystem.exists_edge_between (hC.convex a) hv hw hne
    exact ⟨x, hx, x, hx, hxe, hxe, by simp⟩
  have hKr : K ≤ reach K D := le_max_left _ _
  have hD' : ChainData X C a J U T δ K := by
    refine ⟨hC, hB.fourPoint, hB.le_bound, hB.overlap, hJa, hJi, hJU, hUf, hUa,
      fun u hu => hN.far u (hUN hu) a, ?_, ?_, ?_, ?_⟩
    · rintro r ⟨j, hj, rfl | rfl⟩
      exacts [hp.smul hC.smul_step j (hstab hj), hq.smul hC.smul_step j (hstab hj)]
    · rintro i hi r ⟨j, hj, rfl | rfl⟩
      exacts [⟨i * j, J.mul_mem hi hj, Or.inl (mul_smul _ _ _)⟩,
        ⟨i * j, J.mul_mem hi hj, Or.inr (mul_smul _ _ _)⟩]
    · refine ⟨{p, q}, by simp, ?_, ?_⟩
      · rintro r (rfl | rfl)
        exacts [⟨1, J.one_mem, Or.inl (one_smul _ _)⟩, ⟨1, J.one_mem, Or.inr (one_smul _ _)⟩]
      · rintro r ⟨j, hj, rfl | rfl⟩
        exacts [⟨j⁻¹, J.inv_mem hj, Or.inl (inv_smul_smul _ _)⟩,
          ⟨j⁻¹, J.inv_mem hj, Or.inr (Set.mem_singleton_iff.2 (inv_smul_smul _ _))⟩]
    · rintro s ⟨i, hi, hs⟩ t ⟨j, hj, ht⟩ hst hclose
      have hmove := hclose.smul hC.smul_step i⁻¹ (hstab (J.inv_mem hi))
      have hn : i⁻¹ * j ∈ N := hJN (J.mul_mem (J.inv_mem hi) hj)
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp only [smul_smul, inv_mul_cancel, one_smul] at hmove
      · have e := hN.self _ hn a p (hmove.mono hKr)
        rw [← smul_smul, inv_smul_eq_iff] at e
        exact hst e.symm
      · exact hfar (hN.cross _ hn a p q hnear hmove)
      · exact hfar (hN.cross _ hn a q p hnear.symm hmove).symm
      · have e := hN.self _ hn a q (hmove.mono hKr)
        rw [← smul_smul, inv_smul_eq_iff] at e
        exact hst e.symm
  obtain ⟨S, hS, hSg⟩ := hC.exists_generators
  have hidx : ∀ r : P, (U ⊓ stabilizer G r).relIndex (stabilizer G r) ≠ 0 := fun r => by
    rw [Subgroup.inf_relIndex_right]
    exact fun h0 => hUf.index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h0)
  obtain ⟨Bp, hBp, hBpc, hBp'⟩ := hC.exists_finite_cores inf_le_right (hidx p)
  obtain ⟨Bq, hBq, hBqc, hBq'⟩ := hC.exists_finite_cores inf_le_right (hidx q)
  have := hBp.to_subtype
  have := hBq.to_subtype
  set H := chainGroup J U T with hH
  obtain ⟨N₃, hN₃n, hN₃f, hN₃⟩ := exists_normal_forall (Q := fun (i : Bp × Bq) n =>
    ∀ h ∈ H, n • i.2.1 = h • i.1.1 → ∃ h' ∈ H, i.2.1 = h' • i.1.1) fun i =>
    hC.exists_normal_orbit hS hSg (hD'.isQuasiconvex hS hSg) _ _
      (hC.isQuasiconvex_stabilizer hS hSg _)
  have : U.FiniteIndex := hUf
  have : (H ⊔ N₃).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have hHU : H ≤ U := chainGroup_le hJU T
  refine ⟨U ⊓ (H ⊔ N₃), inferInstance, le_inf hJU ((le_chainGroup J U T).trans le_sup_left),
    inf_le_left, fun r hr => le_inf inf_le_left
      ((inf_stabilizer_le_chainGroup J U (show r ∈ T from hr)).trans le_sup_left),
    fun e he b b' hb hb' heb => ?_⟩
  obtain ⟨s, hs, hsb⟩ := hBp' b hb
  obtain ⟨t, ht, htb⟩ := hBq' b' hb'
  have hpT : p ∈ T := ⟨1, J.one_mem, Or.inl (one_smul _ _)⟩
  have hqT : q ∈ T := ⟨1, J.one_mem, Or.inr (one_smul _ _)⟩
  have hsH : s ∈ H := inf_stabilizer_le_chainGroup J U hpT hs
  have htH : t ∈ H := inf_stabilizer_le_chainGroup J U hqT ht
  obtain ⟨h, hh, n, hn, hen⟩ := Subgroup.mem_sup_of_normal_right.1
    (mul_mem (mul_mem (le_sup_left (b := N₃) hsH) he.2) (inv_mem (le_sup_left (b := N₃) htH)))
  obtain ⟨h', hh', e'⟩ := hN₃ n hn (⟨_, hsb⟩, ⟨_, htb⟩) h⁻¹ (inv_mem hh) (by
    show n • t • b' = h⁻¹ • s • b
    rw [eq_inv_smul_iff, ← mul_smul h n, hen, mul_smul, mul_smul, inv_smul_smul, heb])
  simp only at e'
  set g := t⁻¹ * h' * s with hg
  have hgH : g ∈ H := mul_mem (mul_mem (inv_mem htH) hh') hsH
  have hgb : g • b = b' := by rw [hg, mul_smul, mul_smul, ← e', inv_smul_smul]
  by_contra hout
  have hbq : X.CutsSet (C b) (g⁻¹ • q) := by
    have := hb'.smul hC.smul_step g⁻¹ (hC.smul_mem g⁻¹ b')
    rwa [← hgb, inv_smul_smul] at this
  have hb0 : ∀ k ∈ H, k • a ≠ b := fun k hk hkb => hout ⟨k, hHU hk, hkb⟩
  have heq := hD'.eq_of_cuts hb0 hpT hqT (inv_mem hgH) hb hbq
  obtain ⟨j, hj, hjp⟩ := hUinj g (hHU hgH) p hp (by rw [heq, smul_inv_smul]; exact hq)
  rw [heq, smul_inv_smul, ← heq] at hjp
  have hpq : j • p = p := hN.self j (hJN hj) a p (hjp.symm ▸ hnear)
  exact hfar (hjp ▸ hpq.symm ▸ hrefl p hp)

end Threshold

end CubeComplex.ExactCover
