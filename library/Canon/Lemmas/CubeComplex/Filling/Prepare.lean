/-
Preparing a hyperbolic action for deep fillings.
-/
import Canon.GroupTheory.SubgroupSeparable
import Canon.Lemmas.CubeComplex.Filling.PrepareCores
import Canon.Lemmas.CubeComplex.Filling.System
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Tactic.Group

/-!
# Preparing systems for deep fillings

A residually finite word-hyperbolic group acts properly and cofinitely on a halfspace system with
separable hyperplane stabilisers, and an equivariant almost malnormal family of convex cofinite
sets is given. Thicken the sets, pass to a normal subgroup of finite index under which translates
of a hyperplane are far apart, take its orbits as the classes, and to a smaller one that is free
and changes no parity: the result is prepared. Elements of a deep enough normal subgroup of
finite index move every vertex far, so families below it are deep.

## Main results

* `CubeComplex.Filling.exists_isPrepared`: the prepared setting.
* `CubeComplex.HalfspaceSystem.exists_finiteIndex_le_dist`: subgroups with large translation.
* `CubeComplex.Filling.Setting.isDeep_of_le`, `Setting.IsDeep.subgroup`: deep families.
-/

open MulAction

open scoped Classical

universe u

/-- A subgroup of finite index has finitely many orbits as soon as the group has. -/
theorem MulAction.finite_orbits_subgroup {G α : Type*} [Group G] [MulAction G α]
    (H : Subgroup G) [H.FiniteIndex] [Finite (orbitRel.Quotient G α)] :
    Finite (orbitRel.Quotient H α) := by
  refine Finite.of_surjective
    (fun x : (G ⧸ H) × orbitRel.Quotient G α => ⟦x.1.out⁻¹ • x.2.out⟧) fun c =>
      Quotient.inductionOn c fun v => ?_
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G α) v)
  simp only at hg
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  refine ⟨((g : G ⧸ H), ⟦v⟧), Quotient.sound ⟨h⁻¹, ?_⟩⟩
  simp only [hh, ← hg, mul_inv_rev, mul_smul, inv_smul_smul]
  rfl

/-- A set cofinite under a subgroup is cofinite under its intersection with one of finite
index. -/
theorem MulAction.exists_finite_inf {G α : Type*} [Group G] [MulAction G α] (H K : Subgroup G)
    [K.FiniteIndex] {A : Set α} (hA : ∃ F : Set α, F.Finite ∧ ∀ v ∈ A, ∃ g ∈ H, g • v ∈ F) :
    ∃ F : Set α, F.Finite ∧ ∀ v ∈ A, ∃ g ∈ K ⊓ H, g • v ∈ F := by
  obtain ⟨F, hF, hA⟩ := hA
  let r : G ⧸ K → G := fun q => if h : ∃ x ∈ H, (x : G ⧸ K) = q then h.choose else 1
  refine ⟨⋃ q, ((r q)⁻¹ • ·) '' F, Set.finite_iUnion fun _ => hF.image _, fun v hv => ?_⟩
  obtain ⟨g, hg, hgv⟩ := hA v hv
  have hex : ∃ x ∈ H, (x : G ⧸ K) = g := ⟨g, hg, rfl⟩
  have hr : r g ∈ H ∧ (r g : G ⧸ K) = g := by
    simp only [r, dif_pos hex]
    exact hex.choose_spec
  refine ⟨(r g)⁻¹ * g, ⟨QuotientGroup.eq.1 hr.2, H.mul_mem (H.inv_mem hr.1) hg⟩,
    Set.mem_iUnion.2 ⟨g, g • v, hgv, (mul_smul _ _ _).symm⟩⟩

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type*} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}

/-- In a residually finite group a normal subgroup of finite index moves every vertex far. -/
theorem exists_finiteIndex_le_dist [Finite (orbitRel.Quotient G V)] [Nonempty V]
    [Group.ResiduallyFinite G]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (L : ℕ) :
    ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧
      ∀ h ∈ M, h ≠ 1 → ∀ v, L ≤ X.graph.dist v (h • v) := by
  have hE : {h : G | h ≠ 1 ∧ ∃ o : orbitRel.Quotient G V,
      X.graph.dist o.out (h • o.out) ≤ L}.Finite := by
    refine (Set.finite_iUnion fun o : orbitRel.Quotient G V =>
      finite_setOf_dist_smul_le (G := G) hnext hstab o.out L).subset ?_
    rintro h ⟨-, o, ho⟩
    exact Set.mem_iUnion.2 ⟨o, ho⟩
  have := hE.to_subtype
  choose K hK hgK using fun h : {h : G | h ≠ 1 ∧ ∃ o : orbitRel.Quotient G V,
      X.graph.dist o.out (h • o.out) ≤ L} =>
    Group.residuallyFinite_iff_exists_finiteIndex.1 ‹_› h.1 h.2.1
  have := Subgroup.finiteIndex_iInf hK
  refine ⟨(⨅ h, K h).normalCore, Subgroup.normalCore_normal _, inferInstance,
    fun h hh hne v => not_lt.1 fun hlt => ?_⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
  simp only at hg
  have e : (g * h * g⁻¹) • (⟦v⟧ : orbitRel.Quotient G V).out = g • h • v := by
    rw [← hg, mul_smul, mul_smul, inv_smul_smul]
  let x : {h : G | h ≠ 1 ∧ ∃ o : orbitRel.Quotient G V,
      X.graph.dist o.out (h • o.out) ≤ L} := ⟨g * h * g⁻¹, fun e' => hne (by simpa using e'),
    ⟦v⟧, by rw [e, ← hg, dist_smul hstep]; exact hlt.le⟩
  exact hgK x (Subgroup.mem_iInf.1 (Subgroup.normalCore_le _
    ((Subgroup.normalCore_normal _).conj_mem h hh g)) x)

/-- With separable stabilisers, in a normal subgroup of finite index different translates of a
hyperplane are far apart. -/
theorem exists_finiteIndex_far [Finite (orbitRel.Quotient G V)] [Nonempty V]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) (hp : ∀ p, ∃ v w, X.Step v p w)
    (hsep : ∀ p : P, (stabilizer G p).IsSeparable) (R : ℕ) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ g ∈ N, ∀ p, g • p ≠ p →
      ∀ v v' w w', X.Step v p v' → X.Step w (g • p) w' → R < X.graph.dist v w := by
  have := finite_orbits_hyperplanes (G := G) hstep hnext hp
  choose T hT hTp using fun o : orbitRel.Quotient G P =>
    exists_finite_carrier_orbits (G := G) hstep hnext o.out
  let Q : orbitRel.Quotient G P → Set P := fun o =>
    ⋃ t ∈ T o, ⋃ x ∈ {x | X.graph.dist t x ≤ R}, {q | ∃ w, X.Step x q w}
  let I := {z : orbitRel.Quotient G P × P |
    z.2 ∈ Q z.1 ∧ z.2 ≠ z.1.out ∧ ∃ c : G, c • z.1.out = z.2}
  have hQ : ∀ o, (Q o).Finite := fun o =>
    (hT o).biUnion fun t _ => (finite_setOf_dist_le hnext t R).biUnion fun x _ => hnext x
  have hI : I.Finite :=
    (Set.finite_iUnion fun o => (hQ o).image (Prod.mk o)).subset fun z hz =>
      Set.mem_iUnion.2 ⟨z.1, z.2, hz.1, rfl⟩
  have := hI.to_subtype
  choose c hc using fun z : I => z.2.2.2
  choose K hK hKp hcK using fun z : I => hsep z.1.1.out (c z) fun h =>
    z.2.2.1 ((hc z).symm.trans (mem_stabilizer_iff.1 h))
  have := Subgroup.finiteIndex_iInf fun z : I => (inferInstance : (K z).normalCore.FiniteIndex)
  refine ⟨⨅ z, (K z).normalCore,
    Subgroup.normal_iInf_normal fun z => Subgroup.normalCore_normal _, inferInstance,
    fun g hg p hgp v v' w w' hv hw => not_le.1 fun hle => ?_⟩
  -- move `p` to its representative and `v` next to it
  obtain ⟨a, ha⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G P) p)
  simp only at ha
  obtain ⟨s, hs, t, ht, hst⟩ := hTp ⟦p⟧ (a • v) ⟨a • v', ha ▸ hstep a hv⟩
  have hgn : a * g * a⁻¹ ∈ ⨅ z, (K z).normalCore :=
    (Subgroup.normal_iInf_normal fun z => Subgroup.normalCore_normal (K z)).conj_mem g hg a
  have hq : (s⁻¹ * (a * g * a⁻¹)) • (⟦p⟧ : orbitRel.Quotient G P).out = (s⁻¹ * a) • g • p := by
    rw [← ha]
    simp only [mul_smul, inv_smul_smul]
  let z : I := ⟨(⟦p⟧, (s⁻¹ * a) • g • p),
    Set.mem_iUnion₂.2 ⟨t, ht, Set.mem_iUnion₂.2 ⟨(s⁻¹ * a) • w, ?_, _,
      hstep (s⁻¹ * a) hw⟩⟩, fun e => hgp ?_, _, hq⟩
  · refine hcK z ?_
    have h₁ : s⁻¹ * (a * g * a⁻¹) ∈ K z :=
      (K z).mul_mem ((K z).inv_mem (hKp z hs))
        (Subgroup.normalCore_le _ (Subgroup.mem_iInf.1 hgn z))
    have h₂ : (c z)⁻¹ * (s⁻¹ * (a * g * a⁻¹)) ∈ K z := hKp z <| by
      rw [mem_stabilizer_iff, mul_smul, hq, inv_smul_eq_iff]
      exact (hc z).symm
    have h₃ := (K z).mul_mem h₁ ((K z).inv_mem h₂)
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h₃
  · rw [Set.mem_ofPred_eq, show t = (s⁻¹ * a) • v by rw [mul_smul, hst, inv_smul_smul],
      dist_smul hstep]
    exact hle
  · have e' : s • (⟦p⟧ : orbitRel.Quotient G P).out = a • g • p := by
      rw [← e, ← mul_smul, mul_inv_cancel_left]
    rw [mem_stabilizer_iff.1 hs, ← ha, smul_left_cancel_iff] at e'
    exact e'.symm

/-- Parities of separation add along triples of vertices. -/
theorem parity_add (cls : P → ℕ) (n : ℕ) (u v w : V) :
    ({p | cls p = n ∧ X.side p u ≠ X.side p w}.ncard : ZMod 2) =
      {p | cls p = n ∧ X.side p u ≠ X.side p v}.ncard +
        {p | cls p = n ∧ X.side p v ≠ X.side p w}.ncard := by
  set T := ((X.finite_separating u v).union (X.finite_separating v w)).toFinset with hT
  have key : ∀ a b : V, {p | cls p = n ∧ X.side p a ≠ X.side p b} ⊆ (T : Set P) →
      ({p | cls p = n ∧ X.side p a ≠ X.side p b}.ncard : ZMod 2) =
        ∑ p ∈ T, if cls p = n ∧ X.side p a ≠ X.side p b then 1 else 0 := fun a b h => by
    rw [Finset.sum_boole, ← Set.ncard_coe_finset, Finset.coe_filter]
    refine congrArg (fun s : Set P => (s.ncard : ZMod 2)) (Set.ext fun p => ?_)
    exact ⟨fun hp => ⟨h hp, hp⟩, fun hp => hp.2⟩
  have hsub : ∀ p, X.side p u ≠ X.side p w →
      X.side p u ≠ X.side p v ∨ X.side p v ≠ X.side p w := fun p hp => by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hp (h.1.trans h.2)
  rw [key u w fun p hp => by simpa [hT] using hsub p hp.2,
    key u v fun p hp => by simpa [hT] using Or.inl hp.2,
    key v w fun p hp => by simpa [hT] using Or.inr hp.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : cls p = n
  · cases X.side p u <;> cases X.side p v <;> cases X.side p w <;>
      simp [h, CharTwo.add_self_eq_zero]
  · simp [h]

/-- In a normal subgroup of finite index every element crosses each of finitely many invariant
classes an even number of times. -/
theorem exists_finiteIndex_even [Nonempty V]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (N : Subgroup G)
    [N.FiniteIndex] (cls : P → ℕ) {k : ℕ} (hk : ∀ p, cls p < k)
    (hcls : ∀ g ∈ N, ∀ p, cls (g • p) = cls p) :
    ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧ M ≤ N ∧
      ∀ g ∈ M, ∀ (v : V) n, Even {p | cls p = n ∧ X.side p v ≠ X.side p (g • v)}.ncard := by
  obtain ⟨o⟩ := ‹Nonempty V›
  let f : ℕ → V → V → ZMod 2 := fun n v w => {p | cls p = n ∧ X.side p v ≠ X.side p w}.ncard
  have hadd : ∀ n u v w, f n u w = f n u v + f n v w := fun n u v w => parity_add cls n u v w
  have hcomm : ∀ n v w, f n v w = f n w v := fun n v w => by simp only [f, ne_comm]
  have hinv : ∀ g ∈ N, ∀ n v w, f n (g • v) (g • w) = f n v w := fun g hg n v w => by
    simp only [f]
    rw [← Set.ncard_image_of_injective {p | cls p = n ∧ X.side p v ≠ X.side p w}
      (MulAction.injective g)]
    refine congrArg (fun s : Set P => (s.ncard : ZMod 2)) (Set.ext fun p => ?_)
    refine ⟨fun hp => ⟨g⁻¹ • p, ⟨?_, ?_⟩, smul_inv_smul g p⟩, ?_⟩
    · rw [hcls _ (N.inv_mem hg)]
      exact hp.1
    · exact (side_smul_ne_iff hstep g _ v w).1 (by rw [smul_inv_smul]; exact hp.2)
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hcls g hg q).trans hq.1, (side_smul_ne_iff hstep g q v w).2 hq.2⟩
  let φ : N →* Multiplicative (Fin k → ZMod 2) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd fun n => f n o ((g : G) • o)) fun g h => by
      rw [← ofAdd_add]
      refine congrArg _ (funext fun n => ?_)
      rw [Subgroup.coe_mul, mul_smul, hadd n o ((g : G) • o), hinv g g.2]
      rfl
  let M := φ.ker.map N.subtype
  have hM : M.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype, Subgroup.index_ker]
    exact mul_ne_zero Nat.card_pos.ne' Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨M.normalCore, Subgroup.normalCore_normal M, inferInstance,
    (Subgroup.normalCore_le M).trans (Subgroup.map_subtype_le _), fun g hg v n => ?_⟩
  obtain ⟨g, hg', rfl⟩ := Subgroup.normalCore_le M hg
  rcases lt_or_ge n k with hn | hn
  · have h₀ : f n o ((g : G) • o) = 0 :=
      congrFun (congrArg Multiplicative.toAdd hg') ⟨n, hn⟩
    have h : f n v ((g : G) • v) = 0 := by
      rw [hadd n v ((g : G) • o), hadd n v o, h₀, add_zero, hinv g g.2, hcomm n v o,
        CharTwo.add_self_eq_zero]
    exact ZMod.natCast_eq_zero_iff_even.1 h
  · rw [show {p | cls p = n ∧ _} = (∅ : Set P) from
      Set.eq_empty_of_forall_notMem fun p hp => absurd (hp.1 ▸ hk p) (not_lt.2 hn)]
    simp

end CubeComplex.HalfspaceSystem

namespace CubeComplex.Filling.Setting

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι}

omit [MulAction G P] in
/-- An equivariant finite-index family below a subgroup with large translation is deep. -/
theorem isDeep_of_le {M : Subgroup G} {L : ℕ}
    (hM : ∀ h ∈ M, h ≠ 1 → ∀ v, L ≤ S.X.graph.dist v (h • v)) {N : ι → Subgroup G}
    (hle : ∀ i, N i ≤ stabilizer G i) (hNM : ∀ i, N i ≤ M)
    (hconj : ∀ (g : G) i, ∀ h ∈ N i, g * h * g⁻¹ ∈ N (g • i))
    (hrel : ∀ i, (N i).relIndex (stabilizer G i) ≠ 0) : S.IsDeep G N L :=
  ⟨hle, hconj, hrel, fun i h hh hne v _ => hM h (hNM i hh) hne v⟩

omit [MulAction G P] in
/-- A deep family stays deep for a subgroup. -/
theorem IsDeep.subgroup {N : ι → Subgroup G} {L : ℕ} (hN : S.IsDeep G N L) (H : Subgroup G) :
    S.IsDeep H (fun i => (N i).comap H.subtype) L where
  le_stabilizer i h hh := hN.le_stabilizer i hh
  conj_mem g i h hh := hN.conj_mem g i h hh
  relIndex_ne_zero i := by
    have e : stabilizer H i = (stabilizer G i).comap H.subtype := rfl
    rw [e, Subgroup.relIndex_comap, Subgroup.map_comap_eq, Subgroup.range_subtype]
    exact fun h => hN.relIndex_ne_zero i (Subgroup.relIndex_eq_zero_of_le_right inf_le_right h)
  le_dist i h hh hne v hv := hN.le_dist i h hh (fun e => hne (Subtype.ext e)) v hv

end CubeComplex.Filling.Setting

namespace CubeComplex.Filling

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]

/-- **Preparation**: some normal subgroup of finite index in a given one has a prepared setting,
with classes and cores kept by the whole group, classes inside the orbits of a given normal
subgroup of finite index and radius above any bound. -/
theorem exists_isPrepared (X : HalfspaceSystem V P) [Finite (orbitRel.Quotient G V)] [Nonempty V]
    [Finite (orbitRel.Quotient G ι)] [Group.ResiduallyFinite G]
    (hG : Group.IsWordHyperbolic G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hp : ∀ p, ∃ v w, X.Step v p w)
    (hsep : ∀ p : P, (stabilizer G p).IsSeparable)
    {C : ι → Set V} (hC : ∀ (g : G) i, ∀ v ∈ C i, g • v ∈ C (g • i))
    (hconv : ∀ i, X.IsConvex (C i)) (hne : ∀ i, (C i).Nonempty)
    (hCF : ∀ i, ∃ F : Set V, F.Finite ∧ ∀ v ∈ C i, ∃ g ∈ stabilizer G i, g • v ∈ F)
    (hmal : ∀ i j : ι, i ≠ j → ((stabilizer G i ⊓ stabilizer G j : Subgroup G) : Set G).Finite)
    (K : Subgroup G) [K.FiniteIndex] (N₁ : Subgroup G) [N₁.Normal] [N₁.FiniteIndex] (R₀ : ℕ) :
    ∃ (S : Setting V P ι) (δ B R : ℕ) (G₀ : Subgroup G), S.X = X ∧ G₀.Normal ∧ G₀.FiniteIndex ∧
      G₀ ≤ K ∧ Setting.IsRadius δ B R ∧ S.IsPrepared G₀ δ B R ∧ (∀ i, C i ⊆ S.core i) ∧
      (∀ (g : G) i, ∀ v ∈ S.core i, g • v ∈ S.core (g • i)) ∧
      (∀ (g : G) p q, S.cls p = S.cls q → S.cls (g • p) = S.cls (g • q)) ∧
      (∀ p q, S.cls p = S.cls q → ∃ n ∈ N₁, n • q = p) ∧ R₀ ≤ R := by
  obtain ⟨δ, hδ⟩ := HalfspaceSystem.exists_fourPoint hG hstep hnext hstab
  obtain ⟨core, B, hsub, hsm, hcc, hcF, hthick, hov, hov'⟩ :=
    HalfspaceSystem.exists_thick_cores hδ hstep hnext hstab hp hC hconv hne hCF hmal
  obtain ⟨N', hN', _, hfar⟩ :=
    HalfspaceSystem.exists_finiteIndex_far hstep hnext hp hsep (max R₀ (1000 * (δ + B + 1)))
  let N := N' ⊓ N₁
  have := HalfspaceSystem.finite_orbits_hyperplanes (G := G) hstep hnext hp
  have := MulAction.finite_orbits_subgroup (α := P) N
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (orbitRel.Quotient N P)
  let cls : P → ℕ := fun p => e ⟦p⟧
  have hcls : ∀ p q, cls p = cls q ↔ ∃ n ∈ N, n • q = p := fun p q => by
    simp only [cls, Fin.val_inj, e.apply_eq_iff_eq]
    exact ⟨fun h => (Quotient.exact h).elim fun n hn => ⟨n, n.2, hn⟩,
      fun ⟨n, hn, h⟩ => Quotient.sound ⟨⟨n, hn⟩, h⟩⟩
  obtain ⟨M, _, _, hMN, heven⟩ := HalfspaceSystem.exists_finiteIndex_even (X := X) hstep N cls
    (fun p => (e ⟦p⟧).2) fun g hg p => (hcls _ _).2 ⟨g, hg, rfl⟩
  obtain ⟨M', _, _, hfree⟩ :=
    HalfspaceSystem.exists_finiteIndex_le_dist (G := G) hstep hnext hstab 1
  set G₀ := M ⊓ M' ⊓ K.normalCore with hG₀
  refine ⟨⟨X, core, cls⟩, δ, B, max R₀ (1000 * (δ + B + 1)), G₀, rfl, inferInstance, inferInstance,
    inf_le_right.trans (Subgroup.normalCore_le K), le_max_right _ _, ?_, hsub, hsm,
    fun g p q h => ?_, fun p q h => ((hcls p q).1 h).imp fun n hn => ⟨hn.1.2, hn.2⟩,
    le_max_left _ _⟩
  · exact
      { smul_step := fun g {_ _ _} h => hstep g h
        nonempty := ‹_›
        finite_orbits := MulAction.finite_orbits_subgroup G₀
        finite_next := hnext
        free := fun g v hgv => Subtype.ext <| by_contra fun hne' => by
          have := hfree g g.2.1.2 hne' v
          rw [show (g : G) • v = v from hgv, SimpleGraph.dist_self] at this
          omega
        fourPoint := hδ
        finite_cores := MulAction.finite_orbits_subgroup G₀
        smul_mem_core := fun g i v hv => hsm g i v hv
        convex_core := hcc
        core_nonempty := fun i => (hne i).mono (hsub i)
        core_cofinite := fun i => by
          obtain ⟨F, hF, hF'⟩ := MulAction.exists_finite_inf (stabilizer G i) G₀ (hcF i)
          refine ⟨F, hF, fun v hv => ?_⟩
          obtain ⟨g, hg, hgv⟩ := hF' v hv
          exact ⟨⟨g, hg.1⟩, hg.2, hgv⟩
        malnormal := fun i j hij =>
          ((hmal i j hij).preimage (f := ((↑) : G₀ → G)) Subtype.val_injective.injOn).subset fun _ hg => hg
        thick := fun p i hinf => hthick p i fun hfin =>
          hinf ((hfin.preimage (f := ((↑) : G₀ → G)) Subtype.val_injective.injOn).subset fun _ hg => hg)
        overlap_core := hov
        overlap_carrier := hov'
        cls_smul := fun g p => (hcls _ _).2 ⟨g, hMN g.2.1.1, rfl⟩
        far := fun p q hpq hpq' v v' w w' hv hw => by
          obtain ⟨n, hn, rfl⟩ := (hcls p q).1 hpq'
          exact SimpleGraph.dist_comm (G := X.graph) ▸ hfar n hn.1 q hpq w w' v v' hw hv
        even := fun g v n => heven g g.2.1.1 v n }
  · obtain ⟨n, hn, rfl⟩ := (hcls p q).1 h
    exact (hcls _ _).2 ⟨g * n * g⁻¹, (inferInstance : N.Normal).conj_mem n hn g, by simp [mul_smul]⟩

end CubeComplex.Filling
