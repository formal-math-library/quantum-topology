/-
Parity subgroups of cubulated groups with separable quasiconvex subgroups.
-/
import Canon.Lemmas.CubeComplex.Filling.ParityClass
import Canon.Lemmas.CubeComplex.HalfspaceSystem.SideStabiliser
import Canon.Lemmas.CubeComplex.HalfspaceSystem.SpecialQuotient
import Canon.Lemmas.GroupTheory.Quasiconvex.Separable

/-!
# Parity subgroups of a cubulated group

A word-hyperbolic group with separable quasiconvex subgroups acts properly and cofinitely on a
halfspace system. Below any subgroup of finite index it has a normal subgroup of finite index in
whose orbits different hyperplanes are far apart and whose parity subgroup has this property:
when each orbit separating two vertices oddly has a member near one of them, an element of the
parity subgroup takes one of them near the other. The core of a labelling subgroup of a prepared
subgroup does this, as conjugation permutes the classes and the elements that move one given
vertex near the other coincide.

## Main results

* `CubeComplex.HalfspaceSystem.exists_normal_parity_subgroup`
-/

open MulAction

universe u

namespace CubeComplex.HalfspaceSystem

/-- A vertex has boundedly many hyperplanes near it. -/
theorem exists_ncard_hyperplanes_near_le {G V P : Type*} [Group G] [MulAction G V]
    [MulAction G P]
    {X : HalfspaceSystem V P} [Finite (orbitRel.Quotient G V)]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) (r : ℕ) :
    ∃ b, ∀ x : V, {p | ∃ z z', X.Step z p z' ∧ X.graph.dist x z ≤ r}.ncard ≤ b := by
  let near : V → Set P := fun x => {p | ∃ z z', X.Step z p z' ∧ X.graph.dist x z ≤ r}
  obtain ⟨b, hb⟩ := (Set.finite_range fun o : orbitRel.Quotient G V => (near o.out).ncard).bddAbove
  refine ⟨b, fun x => ?_⟩
  have : Nonempty V := ⟨x⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) x)
  simp only at hg
  have hfin : (near (g • x)).Finite :=
    ((finite_setOf_dist_le hnext (g • x) r).biUnion fun z _ => hnext z).subset
      fun p ⟨z, z', hs, hd⟩ => Set.mem_biUnion hd ⟨z', hs⟩
  refine le_trans ?_ (hb ⟨⟦x⟧, rfl⟩)
  simp only
  rw [← hg, ← Set.ncard_image_of_injective (near x) (MulAction.injective g)]
  refine Set.ncard_le_ncard ?_ hfin
  rintro _ ⟨p, ⟨z, z', hs, hd⟩, rfl⟩
  exact ⟨g • z, g • z', hstep g hs, by rwa [dist_smul hstep]⟩

variable {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}

/-- The orbits of a subgroup seen inside a larger one. -/
theorem orbit_subgroupOf {K L : Subgroup G} (h : K ≤ L) (p : P) :
    orbit ↥(K.subgroupOf L) p = orbit K p := by
  ext q
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨⟨x, h hx⟩, hx⟩, rfl⟩

/-- **Parity subgroups.** Below any subgroup of finite index of a cubulated word-hyperbolic group
with separable quasiconvex subgroups there is a normal subgroup of finite index with far apart
orbits whose parity subgroup detects vertices that are near in all but the orbits near them. -/
theorem exists_normal_parity_subgroup [Nonempty V] [Finite (orbitRel.Quotient G V)]
    (hG : Group.IsWordHyperbolic G) (hqc : Group.HasSeparableQuasiconvexSubgroups G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hused : ∀ p, ∃ v w, X.Step v p w)
    {r b : ℕ} (hball : ∀ x : V, {p | ∃ z z', X.Step z p z' ∧ X.graph.dist x z ≤ r}.ncard ≤ b)
    (R : ℕ) (D : Subgroup G) [D.FiniteIndex] :
    ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧ U ≤ D ∧
      (∀ g ∈ U, ∀ p, g • p ≠ p → ∀ v v' w w', X.Step v p v' → X.Step w (g • p) w' →
        R < X.graph.dist v w) ∧
      (X.parityKernel U).Normal ∧ (X.parityKernel U).FiniteIndex ∧
      ∀ u v : V, (∀ p : P, X.parityBetween (orbit U p) u v ≠ 0 →
          ∃ q ∈ orbit U p, ∃ z z', X.Step z q z' ∧
            (X.graph.dist u z ≤ r ∨ X.graph.dist v z ≤ r)) →
        ∃ e ∈ X.parityKernel U, X.graph.dist (e • u) v ≤ 2 * b := by
  classical
  have := hqc.residuallyFinite hG
  obtain ⟨T, hT, hTg, -⟩ := id hG
  have hsep : ∀ p : P, (stabilizer G p).IsSeparable := fun p =>
    hqc T hT hTg _ (isQuasiconvex_stabilizer hG hstep hnext hstab (hused p) hT hTg)
  -- classes inside the orbits of a special subgroup are special
  obtain ⟨N, hN, _, hspec⟩ := exists_finiteIndex_special hstep hnext hstab hsep
    (fun p A hA => isSeparable_side hG hqc hstep hnext hstab (hused p) hA)
    fun p q _ x hx => hqc.exists_normal_forall_mul_ne hG hT hTg
      (isQuasiconvex_stabilizer hG hstep hnext hstab (hused q) hT hTg)
      (isQuasiconvex_stabilizer hG hstep hnext hstab (hused p) hT hTg) x hx
  obtain ⟨S, δ, B, R', G₀, hX, hG₀n, hG₀f, -, -, hS, hcore, -, hperm, hcls, hR⟩ :=
    Filling.exists_isPrepared (ι := PUnit.{u + 1}) X hG hstep hnext hstab hused hsep
      (C := fun _ => Set.univ) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ => Set.univ_nonempty)
      (fun i => by
        refine ⟨Set.range fun o : orbitRel.Quotient G V => o.out, Set.finite_range _, fun v _ => ?_⟩
        obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
        exact ⟨g, Subsingleton.elim _ _, ⟦v⟧, hg.symm⟩)
      (fun i j h => absurd (Subsingleton.elim i j) h) ⊤ N (max R (2 * (r + 4 * b) + 1))
  obtain rfl : X = S.X := hX.symm
  have hsp : S.HasSpecialClasses := fun {u v w p q p' q'} hp hq hp' hq' hcr => by
    obtain ⟨n, hn, rfl⟩ := hcls _ _ hp'
    obtain ⟨m, hm, rfl⟩ := hcls _ _ hq'
    refine (hspec (m⁻¹ * n) (mul_mem (inv_mem hm) hn)).2.2 u p q ⟨v, hp⟩ ⟨w, hq⟩ ?_
    have := hcr.smul hstep m⁻¹
    rwa [inv_smul_smul, ← mul_smul] at this
  obtain ⟨M, hMn, hMf, hM⟩ := exists_finiteIndex_le_dist hstep hnext hstab (4 * b + 1)
  have htop : stabilizer G₀ (PUnit.unit : PUnit.{u + 1}) = ⊤ :=
    eq_top_iff.2 fun g _ => mem_stabilizer_iff.2 (Subsingleton.elim _ _)
  obtain ⟨H, hHn, hHf, hHle, hHsep⟩ := hS.exists_labelling_subgroup hsp (b := 2 * b) (by omega)
    (F := fun _ : PUnit => ((D ⊓ M).normalCore).subgroupOf G₀)
    (fun g _ h hh => (Subgroup.Normal.subgroupOf inferInstance G₀).conj_mem h hh g)
    (fun i => by rw [htop, Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero)
  have hHDM : ∀ h ∈ H, (h : G) ∈ D ⊓ M := fun h hh =>
    Subgroup.normalCore_le _ (hHle PUnit.unit ⟨hh, htop ▸ Subgroup.mem_top h⟩)
  let H' := H.map G₀.subtype
  have : H'.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hHf.index_ne_zero hG₀f.index_ne_zero⟩
  set U := H'.normalCore with hU
  have hUn : U.Normal := Subgroup.normalCore_normal _
  have hUH : U ≤ H' := Subgroup.normalCore_le _
  have hUG₀ : U ≤ G₀ := hUH.trans (Subgroup.map_subtype_le _)
  have hUDM : ∀ g ∈ U, g ∈ D ⊓ M := fun g hg => by
    obtain ⟨h, hh, rfl⟩ := hUH hg
    exact hHDM h hh
  have hconj : ∀ (g x : G), g * x * g⁻¹ ∈ U ↔ x ∈ U := fun g x =>
    ⟨fun h => by simpa [mul_assoc] using hUn.conj_mem _ h g⁻¹, fun h => hUn.conj_mem x h g⟩
  have hregion : ∀ u v : V, ∀ T : Finset ℕ, T.card ≤ 2 * b →
      (∀ n ∉ T, ∃ h ∈ U, S.X.regionOf (S.classSet n) (h • u) = S.X.regionOf (S.classSet n) v) →
      ∃ h ∈ U, S.X.graph.dist (h • u) v ≤ 2 * b := by
    intro u v T hT hreg
    -- a translate of the labelling subgroup moves `u` near `v`, for every translation
    have key : ∀ g : G, ∃ x ∈ M, g⁻¹ * x * g ∈ H' ∧ S.X.graph.dist (x • u) v ≤ 2 * b := by
      intro g
      let T' := T.image fun t => if h : ∃ p, S.cls p = t then S.cls (g⁻¹ • h.choose) else 0
      obtain ⟨h, hh, hd⟩ := hHsep PUnit.unit (g⁻¹ • u) (hcore _ trivial) (g⁻¹ • v)
        (hcore _ trivial) T' (Finset.card_image_le.trans hT) fun n hn => by
          by_cases hq : ∃ q, S.cls q = n
          · obtain ⟨q, rfl⟩ := hq
            have hm : S.cls (g • q) ∉ T := fun hm => hn (Finset.mem_image.2 ⟨_, hm, by
              have hex : ∃ p, S.cls p = S.cls (g • q) := ⟨_, rfl⟩
              rw [dif_pos hex, hperm g⁻¹ _ _ hex.choose_spec, inv_smul_smul]⟩)
            obtain ⟨h, hh, hside⟩ := hreg _ hm
            rw [regionOf_eq_iff] at hside
            obtain ⟨h', hh', he⟩ := hUH ((hconj g⁻¹ h).2 hh)
            refine ⟨h', hh', regionOf_eq_iff.2 fun p hp => ?_⟩
            have hs := hside (g • p) (hperm g p q hp)
            change S.X.side p ((h' : G) • g⁻¹ • u) = S.X.side p (g⁻¹ • v)
            rw [← side_smul_eq_iff hstep g, show (h' : G) = g⁻¹ * h * g⁻¹⁻¹ from he, inv_inv,
              smul_inv_smul, mul_smul, mul_smul, smul_inv_smul, smul_inv_smul]
            exact hs
          · exact ⟨1, one_mem H, regionOf_eq_iff.2 fun p hp => absurd ⟨p, hp⟩ hq⟩
      refine ⟨g * h * g⁻¹, hMn.conj_mem _ (hHDM h hh.1).2 g,
        ⟨h, hh.1, by simp [mul_assoc]⟩, ?_⟩
      rw [← dist_smul hstep g⁻¹, mul_smul, mul_smul, inv_smul_smul]
      exact hd
    choose x hxM hxH hxd using key
    -- all these elements are one, as the translations are long
    have heq : ∀ g, x g = x 1 := fun g => by
      by_contra hne
      have hne' : x g * (x 1)⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.1 h)
      have h1 := hM _ (mul_mem (hxM g) (inv_mem (hxM 1))) hne' (x 1 • u)
      rw [mul_smul, inv_smul_smul] at h1
      have h2 := (connected_graph (X := S.X)).dist_triangle
        (u := x 1 • u) (v := v) (w := x g • u)
      have h3 := hxd g
      have h4 := hxd 1
      rw [SimpleGraph.dist_comm (u := x g • u)] at h3
      omega
    exact ⟨x 1, fun c => by simpa [heq] using hxH c⁻¹, hxd 1⟩
  have hker : (S.X.parityKernel U).FiniteIndex := by
    obtain ⟨o⟩ := ‹Nonempty V›
    have := finite_orbits_hyperplanes (G := G) hstep hnext hused
    have := MulAction.finite_orbits_subgroup (α := P) U
    have h := relIndex_parityKernel_ne_zero (X := S.X) hstep (Q := U) o
      (Set.finite_range fun c : orbitRel.Quotient U P => c.out) fun e _ q _ =>
        ⟨_, ⟨Quotient.mk (orbitRel U P) q, rfl⟩,
          orbit_eq_iff.1 (orbit_eq_iff.2 (orbitRel_apply.1 (Quotient.mk_out (s := orbitRel U P) q))).symm⟩
    refine ⟨fun h0 => ?_⟩
    rw [← Subgroup.relIndex_mul_index (parityKernel_le (X := S.X) U)] at h0
    exact mul_ne_zero h Subgroup.FiniteIndex.index_ne_zero h0
  refine ⟨U, hUn, inferInstance, fun g hg => (hUDM g hg).1, fun g hg p hne v v' w w' hv hw =>
    lt_of_le_of_lt (by omega) (hS.far p (g • p) (Ne.symm hne)
      (hS.cls_smul ⟨g, hUG₀ hg⟩ p).symm v v' w w' hv hw),
    ⟨fun e he g => conj_mem_parityKernel hstep g (hconj g) he⟩, hker, fun u v hodd => ?_⟩
  set Q := U.subgroupOf G₀ ⊓ stabilizer G₀ (PUnit.unit : PUnit.{u + 1}) with hQ
  have horb : ∀ p : P, orbit Q p = orbit U p := fun p => by
    rw [hQ, htop, inf_top_eq, orbit_subgroupOf hUG₀]
  obtain ⟨e, he, hd⟩ := hS.exists_mem_parityKernel (U := U.subgroupOf G₀) (i := PUnit.unit)
    (r := r) (b := b) (by omega) hball
    (fun u _ v _ T hT hreg => by
      obtain ⟨h, hh, hd⟩ := hregion u v T hT fun n hn =>
        (hreg n hn).elim fun h hh => ⟨h, hh.1, hh.2⟩
      exact ⟨⟨h, hUG₀ hh⟩, ⟨hh, htop ▸ Subgroup.mem_top _⟩, hd⟩)
    (hcore _ trivial : u ∈ _) (hcore _ trivial : v ∈ _)
    (fun p hp => by rw [horb] at hp ⊢; exact hodd p hp)
  refine ⟨e, ⟨he.1.1, fun p w => ?_⟩, hd⟩
  have := he.2 p w
  rwa [horb] at this

end CubeComplex.HalfspaceSystem
