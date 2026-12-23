/-
Parity subgroups at the cores of an almost malnormal family.
-/
import Canon.Lemmas.CubeComplex.Combination.ConvexHull
import Canon.Lemmas.CubeComplex.Filling.Gates
import Canon.Lemmas.CubeComplex.Filling.LinkedPath
import Canon.Lemmas.CubeComplex.Filling.ParitySubgroup
import Canon.Lemmas.CubeComplex.Filling.Restrict
import Canon.Lemmas.GroupTheory.DehnFilling.Family

/-!
# Parity subgroups at cores

A word-hyperbolic group acts properly and cofinitely on a halfspace system and has an almost
malnormal family of quasiconvex subgroups, given as the stabilisers of the points of a set. Convex
cores of the stabilisers overlap boundedly. When the stabilisers have separable quasiconvex
subgroups, there are equivariant subgroups of finite index of the stabilisers below any given ones
in whose orbits different hyperplanes cutting the core are far apart and whose parity subgroups
detect vertices of the core that are near in all but the orbits near them.

## Main results

* `CubeComplex.HalfspaceSystem.exists_cores`: cores with bounded overlaps.
* `CubeComplex.HalfspaceSystem.exists_parity_core`: the parity subgroup at one core.
* `CubeComplex.HalfspaceSystem.exists_parity_family`: the equivariant family.
-/

open MulAction

universe u

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}
  (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))

omit hstep [MulAction G V] in
/-- The parity of an orbit between two vertices of a preserved convex set is read in the set. -/
theorem parityBetween_restrict {Y : Set V} (hY : X.IsConvex Y) {H : Subgroup G}
    {W : SubMulAction H P}
    (hW : ∀ p, p ∈ W ↔ X.CutsSet Y p) (U : Subgroup H) (p : W) (u v : Y) :
    (X.restrict hY fun q a ha b hb hne => (hW q).2 ⟨a, ha, b, hb, hne⟩).parityBetween
        (orbit U p) u v =
      X.parityBetween (orbit ↥(U.map H.subtype) (p : P)) u v := by
  unfold parityBetween
  rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ W)))]
  refine congrArg (fun s : Set P => (s.ncard : ZMod 2)) (Set.ext fun q => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨⟨⟨g, hg⟩, rfl⟩, hne⟩, rfl⟩
    exact ⟨⟨⟨g, g, hg, rfl⟩, rfl⟩, hne⟩
  · rintro ⟨⟨⟨_, g, hg, rfl⟩, rfl⟩, hne⟩
    exact ⟨g • p, ⟨⟨⟨g, hg⟩, rfl⟩, hne⟩, rfl⟩

include hstep in
/-- An orbit none of whose members cuts a preserved set is crossed evenly inside the set. -/
theorem parityBetween_eq_zero_of_not_cutsSet {Y : Set V} {H U : Subgroup G} (hUH : U ≤ H)
    (hinv : ∀ h ∈ H, ∀ v ∈ Y, h • v ∈ Y) {p : P} (hp : ¬X.CutsSet Y p) {u v : V} (hu : u ∈ Y)
    (hv : v ∈ Y) : X.parityBetween (orbit U p) u v = 0 := by
  by_contra hne
  obtain ⟨q, ⟨⟨g, hg⟩, rfl⟩, hside⟩ := exists_mem_of_parityBetween_ne_zero hne
  refine hp ⟨g⁻¹ • u, hinv _ (inv_mem (hUH hg)) u hu, g⁻¹ • v, hinv _ (inv_mem (hUH hg)) v hv,
    (side_smul_ne_iff hstep g p _ _).1 ?_⟩
  rw [smul_inv_smul, smul_inv_smul]
  exact hside

include hstep in
/-- **The parity subgroup at one core.** A word-hyperbolic subgroup with separable quasiconvex
subgroups acts cofinitely on a convex set. -/
theorem exists_parity_core {H : Subgroup G} (hH : Group.IsWordHyperbolic H)
    (hgood : Group.HasSeparableQuasiconvexSubgroups H) {Y : Set V} (hY : X.IsConvex Y) {o : V}
    (ho : o ∈ Y) (hinv : ∀ h ∈ H, ∀ v ∈ Y, h • v ∈ Y)
    (hcof : ∃ F : Set V, F.Finite ∧ ∀ v ∈ Y, ∃ h ∈ H, h • v ∈ F)
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {r b : ℕ}
    (hball : ∀ x : V, {p | ∃ z z', X.Step z p z' ∧ X.graph.dist x z ≤ r}.ncard ≤ b) (R : ℕ)
    {D : Subgroup G} (hD : D.relIndex H ≠ 0) :
    ∃ U ≤ H, U ≤ D ∧ U.relIndex H ≠ 0 ∧ (∀ h ∈ H, ∀ x ∈ U, h * x * h⁻¹ ∈ U) ∧
      (∀ g ∈ U, ∀ p, X.CutsSet Y p → g • p ≠ p → ∀ v v' w w',
        X.Step v p v' → X.Step w (g • p) w' → R < X.graph.dist v w) ∧
      (X.parityKernel U).relIndex H ≠ 0 ∧
      ∀ u ∈ Y, ∀ v ∈ Y, (∀ p : P, X.parityBetween (orbit U p) u v ≠ 0 →
          ∃ q ∈ orbit U p, ∃ z z', X.Step z q z' ∧
            (X.graph.dist u z ≤ r ∨ X.graph.dist v z ≤ r)) →
        ∃ e ∈ X.parityKernel U, X.graph.dist (e • u) v ≤ 2 * b := by
  let Z : SubMulAction H V :=
    { carrier := Y
      smul_mem' := fun h v hv => hinv h h.2 v hv }
  let W : SubMulAction H P :=
    { carrier := {p | X.CutsSet Y p}
      smul_mem' := fun h p ⟨v, hv, w, hw, hne⟩ =>
        ⟨(h : G) • v, hinv h h.2 v hv, (h : G) • w, hinv h h.2 w hw,
          (side_smul_ne_iff hstep (h : G) p v w).2 hne⟩ }
  have hW : ∀ p, p ∈ W ↔ X.CutsSet Y p := fun _ => Iff.rfl
  let Xr : HalfspaceSystem Z W := X.restrict hY fun q a ha b hb hne => ⟨a, ha, b, hb, hne⟩
  have hZne : Nonempty Z := ⟨⟨o, ho⟩⟩
  have : Nonempty V := ⟨o⟩
  have hstep' : ∀ (h : H) {v p w}, Xr.Step v p w → Xr.Step (h • v) (h • p) (h • w) :=
    fun h {_ _ _} hs => step_restrict_iff.2 (hstep (h : G) (step_restrict_iff.1 hs))
  have hnext' : ∀ v, {p | ∃ w, Xr.Step v p w}.Finite := fun v =>
    ((hnext v.1).preimage (f := ((↑) : W → P)) Subtype.val_injective.injOn).subset
      fun p ⟨w, hw⟩ => ⟨w.1, step_restrict_iff.1 hw⟩
  have hstab' : ∀ v : Z, (stabilizer H v : Set H).Finite := fun v =>
    ((hstab v.1).preimage Subtype.val_injective.injOn).subset fun g hg => congrArg Subtype.val hg
  have hused' : ∀ p, ∃ v w, Xr.Step v p w := fun p => by
    obtain ⟨a, ha, a', ha', hs⟩ := p.2.exists_step hY
    exact ⟨⟨a, ha⟩, ⟨a', ha'⟩, step_restrict_iff.2 hs⟩
  have : Finite (orbitRel.Quotient H Z) := by
    obtain ⟨F, hF, hcov⟩ := hcof
    have := (hF.preimage (f := ((↑) : Z → V)) Subtype.val_injective.injOn).to_subtype
    refine Finite.of_surjective
      (fun x : ((↑) ⁻¹' F : Set Z) => (Quotient.mk'' x.1 : orbitRel.Quotient H Z)) fun q => ?_
    obtain ⟨v, rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨g, hg, hgF⟩ := hcov v.1 v.2
    exact ⟨⟨(⟨g, hg⟩ : H) • v, hgF⟩, Quotient.sound' ⟨⟨g, hg⟩, rfl⟩⟩
  have hdist : ∀ v w : Z, Xr.graph.dist v w = X.graph.dist v.1 w.1 := fun v w =>
    dist_restrict (X := X) v w
  have hball' : ∀ x : Z, {p | ∃ z z', Xr.Step z p z' ∧ Xr.graph.dist x z ≤ r}.ncard ≤ b := by
    intro x
    have hfin : {p | ∃ z z', X.Step z p z' ∧ X.graph.dist x.1 z ≤ r}.Finite :=
      ((finite_setOf_dist_le hnext x.1 r).biUnion fun z _ => hnext z).subset
        fun p ⟨z, z', hs, hd⟩ => Set.mem_biUnion hd ⟨z', hs⟩
    refine le_trans ?_ (hball x.1)
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ W)))]
    refine Set.ncard_le_ncard ?_ hfin
    rintro _ ⟨p, ⟨z, z', hs, hd⟩, rfl⟩
    exact ⟨z.1, z'.1, step_restrict_iff.1 hs, hdist x z ▸ hd⟩
  have : (D.subgroupOf H).FiniteIndex := ⟨hD⟩
  obtain ⟨U₀, hU₀, hU₀f, hU₀D, hfar, -, hNf, hdet⟩ :=
    exists_normal_parity_subgroup hH hgood hstep' hnext' hstab' hused' hball' R (D.subgroupOf H)
  set U := U₀.map H.subtype with hU
  have hUH : U ≤ H := Subgroup.map_subtype_le _
  have horb : ∀ (p : W) (u v : Z), Xr.parityBetween (orbit U₀ p) u v =
      X.parityBetween (orbit U (p : P)) u.1 v.1 :=
    fun p u v => parityBetween_restrict hY hW U₀ p u v
  have hmap : (Xr.parityKernel U₀).map H.subtype ≤ X.parityKernel U := by
    rintro _ ⟨e, he, rfl⟩
    refine mem_parityKernel hstep ⟨e, he.1, rfl⟩ o fun p => ?_
    by_cases hp : X.CutsSet Y p
    · have h1 := horb ⟨p, hp⟩ ⟨o, ho⟩ (e • (⟨o, ho⟩ : Z))
      rw [he.2 ⟨p, hp⟩ _] at h1
      exact h1.symm
    · exact parityBetween_eq_zero_of_not_cutsSet hstep hUH hinv hp ho (hinv e e.2 o ho)
  have hindex : ∀ K : Subgroup H, K.FiniteIndex → (K.map H.subtype).relIndex H ≠ 0 := fun K hK => by
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
    exact hK.index_ne_zero
  refine ⟨U, hUH, fun g hg => ?_, hindex U₀ hU₀f, fun h hh x hx => ?_, fun g hg p hp hne v v' w w'
    hv hw => ?_, fun h => hindex _ hNf (Subgroup.relIndex_eq_zero_of_le_left hmap h),
    fun u hu v hv hodd => ?_⟩
  · obtain ⟨g, hg', rfl⟩ := hg
    exact Subgroup.mem_subgroupOf.1 (hU₀D hg')
  · obtain ⟨x, hx', rfl⟩ := hx
    exact ⟨⟨h, hh⟩ * x * ⟨h, hh⟩⁻¹, hU₀.conj_mem x hx' _, rfl⟩
  · obtain ⟨g, hg', rfl⟩ := hg
    have hq : X.CutsSet Y ((g : G) • p) := (g • (⟨p, hp⟩ : W)).2
    obtain ⟨c, hc, c', hcs⟩ := hp.exists_mem_carrier hY
    obtain ⟨d, hd, d', hds⟩ := hq.exists_mem_carrier hY
    obtain ⟨gv, hgv⟩ := hY.exists_isGate ⟨o, ho⟩ v
    obtain ⟨gw, hgw⟩ := hY.exists_isGate ⟨o, ho⟩ w
    obtain ⟨a, ha⟩ := hgv.mem_of_mem (isConvex_carrier p) ⟨v', hv⟩ hc ⟨c', hcs⟩
    obtain ⟨a₂, ha₂⟩ := hgw.mem_of_mem (isConvex_carrier _) ⟨w', hw⟩ hd ⟨d', hds⟩
    refine lt_of_lt_of_le ?_ (hgv.dist_le hgw)
    have := hfar g hg' ⟨p, hp⟩ (fun e => hne (congrArg Subtype.val e)) ⟨gv, hgv.1⟩
      ⟨a, hY.mem_of_step hgv.1 hp ha⟩ ⟨gw, hgw.1⟩ ⟨a₂, hY.mem_of_step hgw.1 hq ha₂⟩
      (step_restrict_iff.2 ha) (step_restrict_iff.2 ha₂)
    rwa [hdist] at this
  · obtain ⟨e, he, hd⟩ := hdet ⟨u, hu⟩ ⟨v, hv⟩ fun p hp => by
      rw [horb] at hp
      obtain ⟨q, hq, z, z', hs, hzd⟩ := hodd p hp
      obtain ⟨⟨g, hg⟩, rfl⟩ := hq
      obtain ⟨g, hg', rfl⟩ := hg
      have hqY : X.CutsSet Y ((g : G) • (p : P)) := (g • p).2
      obtain ⟨c, hc, c', hcs⟩ := hqY.exists_mem_carrier hY
      obtain ⟨gz, hgz⟩ := hY.exists_isGate ⟨o, ho⟩ z
      obtain ⟨a, ha⟩ := hgz.mem_of_mem (isConvex_carrier _) ⟨z', hs⟩ hc ⟨c', hcs⟩
      refine ⟨g • p, ⟨⟨g, hg'⟩, rfl⟩, ⟨gz, hgz.1⟩, ⟨a, hY.mem_of_step hgz.1 hqY ha⟩,
        step_restrict_iff.2 ha, ?_⟩
      rw [hdist, hdist]
      exact hzd.imp (((isGate_self hu).dist_le hgz).trans ·)
        (((isGate_self hv).dist_le hgz).trans ·)
    refine ⟨e, hmap ⟨e, he, rfl⟩, ?_⟩
    rw [hdist] at hd
    exact hd

variable {α : Type u} [MulAction G α]

open DehnFilling in
include hstep in
/-- **Parity families.** Equivariant subgroups of finite index of the stabilisers below given
ones, with far apart orbits at the cores and parity subgroups detecting vertices of the cores. -/
theorem exists_parity_family {C : α → Set V} (hC : ∀ (g : G) a, ∀ v ∈ C a, g • v ∈ C (g • a))
    (hconv : ∀ a, X.IsConvex (C a)) (hne : ∀ a, (C a).Nonempty)
    (hCF : ∀ a, ∃ F : Set V, F.Finite ∧ ∀ v ∈ C a, ∃ g ∈ stabilizer G a, g • v ∈ F)
    (hhyp : ∀ a : α, Group.IsWordHyperbolic (stabilizer G a))
    (hgood : ∀ a : α, Group.HasSeparableQuasiconvexSubgroups (stabilizer G a))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {r b : ℕ}
    (hball : ∀ x : V, {p | ∃ z z', X.Step z p z' ∧ X.graph.dist x z ≤ r}.ncard ≤ b) (R : ℕ)
    {D : α → Subgroup G} (hD : ∀ a, (D a).relIndex (stabilizer G a) ≠ 0)
    (hDconj : ∀ (g : G) a, ∀ h ∈ D a, g * h * g⁻¹ ∈ D (g • a)) :
    ∃ U : α → Subgroup G, (∀ a, U a ≤ stabilizer G a) ∧ (∀ a, U a ≤ D a) ∧
      (∀ (g : G) a, ∀ h ∈ U a, g * h * g⁻¹ ∈ U (g • a)) ∧
      (∀ a, (U a).relIndex (stabilizer G a) ≠ 0) ∧
      (∀ a, ∀ g ∈ U a, ∀ p, X.CutsSet (C a) p → g • p ≠ p → ∀ v v' w w',
        X.Step v p v' → X.Step w (g • p) w' → R < X.graph.dist v w) ∧
      (∀ (g : G) a, ∀ h ∈ X.parityKernel (U a), g * h * g⁻¹ ∈ X.parityKernel (U (g • a))) ∧
      (∀ a, (X.parityKernel (U a)).relIndex (stabilizer G a) ≠ 0) ∧
      ∀ a, ∀ u ∈ C a, ∀ v ∈ C a, (∀ p : P, X.parityBetween (orbit ↥(U a) p) u v ≠ 0 →
          ∃ q ∈ orbit ↥(U a) p, ∃ z z', X.Step z q z' ∧
            (X.graph.dist u z ≤ r ∨ X.graph.dist v z ≤ r)) →
        ∃ e ∈ X.parityKernel (U a), X.graph.dist (e • u) v ≤ 2 * b := by
  choose U₀ hle hUD hrel hnorm hfar hker hdet using fun a : α =>
    exists_parity_core hstep (hhyp a) (hgood a) (hconv a) (hne a).some_mem
      (fun h hh v hv => mem_stabilizer_iff.1 hh ▸ hC h a v hv) (hCF a) hnext hstab hball R (hD a)
  choose u hu using fun a : α => carrier_nonempty (G := G) a
  let U : α → Subgroup G := fun a =>
    (U₀ (orbitRep G a)).map (MulAut.conj (u a)).toMonoidHom
  have hmem : ∀ a x, x ∈ U a ↔ (u a)⁻¹ * x * u a ∈ U₀ (orbitRep G a) := fun a x => by
    simp only [U, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have hconj : ∀ (g : G) a, ∀ h ∈ U a, g * h * g⁻¹ ∈ U (g • a) := fun g a h hh => by
    rw [hmem] at hh ⊢
    rw [orbitRep_smul]
    have hy : (u (g • a))⁻¹ * (g * u a) ∈ stabilizer G (orbitRep G a) := by
      rw [← orbitRep_smul g a]
      refine (mem_carrier_iff (hu _) _).1 ?_
      rw [carrier_smul]
      exact Set.smul_mem_smul_set (hu a)
    simpa [mul_assoc] using hnorm _ _ hy _ hh
  have hiff : ∀ (g : G) a x, g * x * g⁻¹ ∈ U (g • a) ↔ x ∈ U a := fun g a x =>
    ⟨fun h => by simpa [mul_assoc] using hconj g⁻¹ _ _ h, hconj g a x⟩
  have hrep : ∀ a, (u a)⁻¹ • a = orbitRep G a := fun a => inv_smul_eq_iff.2 (hu a).symm
  have hCrep : ∀ a, ∀ v ∈ C a, (u a)⁻¹ • v ∈ C (orbitRep G a) := fun a v hv =>
    hrep a ▸ hC _ a v hv
  have hkconj : ∀ (g : G) a, ∀ h ∈ X.parityKernel (U a),
      g * h * g⁻¹ ∈ X.parityKernel (U (g • a)) := fun g a h hh =>
    conj_mem_parityKernel hstep g (hiff g a) hh
  have hrel' : ∀ {K : α → Subgroup G} {K₀ : Subgroup G} (a : α),
      (∀ x, (u a)⁻¹ * x * u a ∈ K₀ → x ∈ K a) → K₀.relIndex (stabilizer G (orbitRep G a)) ≠ 0 →
      (K a).relIndex (stabilizer G a) ≠ 0 := by
    intro K K₀ a hK h₀ h
    have hs : stabilizer G a =
        (stabilizer G (orbitRep G a)).map (MulAut.conj (u a)).toMonoidHom := by
      rw [← stabilizer_smul_eq_stabilizer_map_conj]
      exact congrArg _ (hu a).symm
    rw [hs] at h
    have h' := Subgroup.relIndex_eq_zero_of_le_left (H := K₀.map (MulAut.conj (u a)).toMonoidHom)
      (fun x hx => hK x (by
        obtain ⟨y, hy, rfl⟩ := hx
        simpa [mul_assoc] using hy)) h
    rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj _).injective] at h'
    exact h₀ h'
  refine ⟨U, fun a x hx => ?_, fun a x hx => ?_, hconj, fun a => hrel' a (fun x => (hmem a x).2)
    (hrel _), fun a g hg p hp hne' v v' w w' hv hw => ?_, hkconj,
    fun a => hrel' (K := fun a => X.parityKernel (U a)) a (fun x hx => ?_) (hker _),
    fun a x hx y hy hodd => ?_⟩
  · exact (mem_stabilizer_carrier_iff (hu a) x).1 (hle _ ((hmem a x).1 hx))
  · have := hDconj (u a) _ _ (hUD _ ((hmem a x).1 hx))
    rwa [show u a • orbitRep G a = a from hu a, mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel,
      mul_one, mul_inv_cancel_left] at this
  · have hg' := (hmem a g).1 hg
    rw [← dist_smul hstep (u a)⁻¹]
    refine hfar _ _ hg' ((u a)⁻¹ • p) ?_ (fun e => hne' ?_) _ _ _ ((u a)⁻¹ • w') (hstep _ hv) ?_
    · obtain ⟨c, hc, d, hd, hcd⟩ := hp
      exact ⟨_, hCrep a c hc, _, hCrep a d hd, (side_smul_ne_iff hstep _ p c d).2 hcd⟩
    · simpa [mul_smul] using e
    · simpa [mul_smul] using hstep (u a)⁻¹ hw
  · have := conj_mem_parityKernel (X := X) (Q := U₀ (orbitRep G a)) (Q' := U a) hstep (u a)
      (fun h => by rw [hmem]; simp [mul_assoc]) hx
    simpa [mul_assoc] using this
  · -- carry the odd orbits to the representative
    have hodd' : ∀ p, X.parityBetween (orbit (U₀ (orbitRep G a)) p) ((u a)⁻¹ • x) ((u a)⁻¹ • y) ≠ 0
        → ∃ q ∈ orbit (U₀ (orbitRep G a)) p, ∃ z z', X.Step z q z' ∧
          (X.graph.dist ((u a)⁻¹ • x) z ≤ r ∨ X.graph.dist ((u a)⁻¹ • y) z ≤ r) := by
      intro p hp
      have horb : ∀ q, u a • q ∈ orbit ↥(U a) (u a • p) ↔ q ∈ orbit (U₀ (orbitRep G a)) p := by
        intro q
        constructor
        · rintro ⟨⟨g, hg⟩, hq⟩
          refine ⟨⟨_, (hmem a g).1 hg⟩, ?_⟩
          change ((u a)⁻¹ * g * u a) • p = q
          rw [mul_smul, mul_smul, inv_smul_eq_iff]
          exact hq
        · rintro ⟨⟨g, hg⟩, rfl⟩
          refine ⟨⟨u a * g * (u a)⁻¹, (hmem a _).2 (by simpa [mul_assoc] using hg)⟩, ?_⟩
          change (u a * g * (u a)⁻¹) • u a • p = u a • g • p
          rw [mul_smul, mul_smul, inv_smul_smul]
      have h := parityBetween_smul (X := X) hstep (u a) horb ((u a)⁻¹ • x) ((u a)⁻¹ • y)
      rw [smul_inv_smul, smul_inv_smul] at h
      obtain ⟨q, hq, z, z', hs, hd⟩ := hodd _ (h ▸ hp)
      refine ⟨(u a)⁻¹ • q, (horb _).1 (by rwa [smul_inv_smul]), _, _, hstep _ hs, ?_⟩
      rwa [dist_smul hstep, dist_smul hstep]
    obtain ⟨e, he, hd⟩ := hdet _ _ (hCrep a x hx) _ (hCrep a y hy) hodd'
    refine ⟨u a * e * (u a)⁻¹, conj_mem_parityKernel hstep (u a)
      (fun h => by rw [hmem]; simp [mul_assoc]) he, ?_⟩
    rw [← dist_smul hstep (u a)⁻¹, mul_smul, mul_smul, inv_smul_smul]
    exact hd

variable [Finite (orbitRel.Quotient G V)] [Nonempty V] [Finite (orbitRel.Quotient G α)]

include hstep in
/-- **Cores**: equivariant convex cofinite sets with bounded overlaps for an almost malnormal
quasiconvex family, cut by the hyperplanes with infinitely much stabiliser in common. -/
theorem exists_cores (hG : Group.IsWordHyperbolic G)
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hused : ∀ p, ∃ v w, X.Step v p w)
    {S : Set G} (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
    (hqc : ∀ a : α, (stabilizer G a).IsQuasiconvex S)
    (hmal : ∀ a b : α, a ≠ b →
      ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite) :
    ∃ (C : α → Set V) (δ B : ℕ), X.HasBoundedOverlaps C δ B ∧
      (∀ (g : G) a, ∀ v ∈ C a, g • v ∈ C (g • a)) ∧
      (∀ a, ∃ F : Set V, F.Finite ∧ ∀ v ∈ C a, ∃ g ∈ stabilizer G a, g • v ∈ F) ∧
      ∀ p a, ((stabilizer G p ⊓ stabilizer G a : Subgroup G) : Set G).Infinite →
        X.CutsSet (C a) p := by
  obtain ⟨δ, hδ⟩ := exists_fourPoint hG hstep hnext hstab
  obtain ⟨C₀, hC₀, hconv, hne, hCF⟩ := exists_equivariant_family (ι := α) hstep fun a => by
    obtain ⟨C, hne, hinv, hC, hcof⟩ :=
      Agol.isConvexCocompact_of_isQuasiconvex hG hstep hnext hstab hS hSg (hqc a)
    exact ⟨C, isConvex_iff.2 hC, hne, hinv, hcof⟩
  obtain ⟨C, B, hsub, hsm, hcc, hcF, hthick, hov, hov'⟩ :=
    exists_thick_cores hδ hstep hnext hstab hused hC₀ hconv hne hCF hmal
  exact ⟨C, δ, B, ⟨hδ, hcc, fun a => (hne a).mono (hsub a), hov, hov'⟩, hsm, hcF, hthick⟩

end CubeComplex.HalfspaceSystem
