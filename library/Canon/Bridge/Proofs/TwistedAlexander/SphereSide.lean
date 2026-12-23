/-
A side of a sphere on which loops are null-homotopic is a ball, given the Poincaré conjecture.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Heegaard.Existence
import Canon.Bridge.Proofs.KneserMilnor.SphereSum
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.Manifold.OrientationCover.SimplyConnected
import Canon.Lemmas.Manifold3.Hyperbolisation.ClassVanishingOnTorus
import Canon.Lemmas.SimplyConnectedFour.Position.UnionLoops
import Canon.Lemmas.Topology.PathAvoidBall
import Canon.Manifold3.Irreducible
import Canon.Riemannian.SphericalSpaceForm
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas
import Mathlib.Topology.TietzeExtension

/-!
# Spheres with a trivial side

Let a separating bicollared sphere in a compact oriented 3-manifold bounded by tori have a side
whose loops are null-homotopic in the manifold.  Capped by a ball, the side is a retract of the
manifold up to the ball, so it is simply connected; as a torus in its boundary would make its
group infinite it is closed, and by the Poincaré conjecture it is a three-sphere.  So the sphere
bounds a ball.

* `TwistedAlexanderB.simplyConnectedSpace_capped`: the capped side is simply connected.
* `TwistedAlexanderB.boundary_capped_eq_empty`: it is closed.
* `TwistedAlexanderB.boundsBall_of_nullhomotopic_side`: the sphere bounds a ball.
-/

noncomputable section

open Set Function Topology Metric KneserMilnor
open scoped Manifold ContDiff

namespace TwistedAlexanderB

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := sphere (0 : E3) 1

private theorem one_lt_rank : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

private instance : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)

section Capped

variable {A N : Type} [TopologicalSpace A] [TopologicalSpace N] {c : S2 × ℝ → N} {P Q : Set N}
  {j : A → N}

omit [TopologicalSpace A] [TopologicalSpace N] in
/-- Off the ball the map of a capped side takes exactly the side as values. -/
private theorem mem_side_iff {i : E3 → A} {κ : E3 → N}
    (hu : P ∪ Q = (range fun v : S2 => c (v, 0))ᶜ) (hPQ : Disjoint P Q)
    (hp : ∀ v t, 0 < t → c (v, t) ∈ P) (hq : ∀ v t, t < 0 → c (v, t) ∈ Q)
    (hκc : ∀ (v : S2) (t : ℝ), κ (Real.exp t • (v : E3)) = c (v, t))
    (hinj : InjOn j {i 0}ᶜ) (hi : Injective i)
    (hjW : j '' {i 0}ᶜ = P ∪ range c) (hji : ∀ x, x ≠ 0 → j (i x) = κ x) {a : A}
    (ha : a ≠ i 0) : j a ∈ P ↔ a ∉ i '' closedBall 0 1 := by
  constructor
  · rintro h ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun e => ha (congrArg i e)
    obtain ⟨v, hv⟩ := Schoenflies.exists_eq_exp_log_norm_smul hx0
    rw [hji x hx0, hv, hκc] at h
    rcases (Real.log_nonpos (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)).lt_or_eq with ht | ht
    · exact disjoint_left.1 hPQ h (hq v _ ht)
    · rw [ht] at h
      exact hu.subset (mem_union_left Q h) ⟨v, rfl⟩
  · intro h
    rcases hjW.subset (mem_image_of_mem j (ha : a ∈ ({i 0}ᶜ : Set A))) with h' | ⟨⟨v, t⟩, h'⟩
    · exact h'
    refine h'.symm ▸ hp v t (not_le.1 fun ht => h ⟨Real.exp t • (v : E3), ?_, ?_⟩)
    · rwa [mem_closedBall_zero_iff, norm_exp_smul, Real.exp_le_one_iff]
    · refine hinj (fun e => exp_smul_ne_zero v t (hi e)) ha ?_
      rw [hji _ (exp_smul_ne_zero v t), hκc, h']

/-- **The capped side is simply connected**, when its loops are null-homotopic in the manifold:
the manifold retracts to it and every loop of it comes from the side. -/
theorem simplyConnectedSpace_capped [T2Space N] [CompactSpace N] [LocallyPathConnectedSpace N]
    [T2Space A] {i : E3 → A} {κ : E3 → N} (hc : IsOpenEmbedding c) (hP : IsOpen P) (hQ : IsOpen Q)
    (hPQ : Disjoint P Q) (hu : P ∪ Q = (range fun v : S2 => c (v, 0))ᶜ) (hPc : IsPreconnected P)
    (hp : ∀ v t, 0 < t → c (v, t) ∈ P) (hq : ∀ v t, t < 0 → c (v, t) ∈ Q)
    (hκc : ∀ (v : S2) (t : ℝ), κ (Real.exp t • (v : E3)) = c (v, t)) (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set A).domRestrict j))
    (hjW : j '' {i 0}ᶜ = P ∪ range c) (hji : ∀ x, x ≠ 0 → j (i x) = κ x) (p : S2)
    (hside : ∀ l : Path (c (p, 1)) (c (p, 1)), (∀ u, l u ∉ range fun v => c (v, 0)) →
      l.Homotopic (Path.refl _)) :
    SimplyConnectedSpace A := by
  classical
  have : Nonempty A := ⟨i 0⟩
  obtain ⟨k, hkj, hk, -⟩ := exists_leftInverse isOpen_compl_singleton hj
  rw [hjW] at hk
  have hkc : ContinuousOn k (P ∪ range c) := continuousOn_iff_continuous_domRestrict.2 hk.continuous
  have hjc : ContinuousOn j {i 0}ᶜ := continuousOn_iff_continuous_domRestrict.2 hj.continuous
  have hinj : InjOn j {i 0}ᶜ := injOn_iff_injective.2 hj.injective
  have hiff : ∀ {a : A}, a ≠ i 0 → (j a ∈ P ↔ a ∉ i '' closedBall 0 1) :=
    fun ha => mem_side_iff hu hPQ hp hq hκc hinj hi.injective hjW hji ha
  -- the retraction
  have hmid : IsEmbedding fun v : S2 => c (v, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let e := hmid.toHomeomorph
  have hS : IsClosed (range fun v : S2 => c (v, 0)) :=
    (isCompact_range hmid.continuous).isClosed
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hS
    (⟨fun x => ((e.symm x : S2) : E3), continuous_subtype_val.comp e.symm.continuous⟩ :
      C(range fun v : S2 => c (v, 0), E3))
  have hg' : ∀ v : S2, g (c (v, 0)) = (v : E3) := fun v => by
    have h := DFunLike.congr_fun hg (e v)
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, e.symm_apply_apply] at h
    exact h
  have hQc : Qᶜ ⊆ P ∪ range c := fun x hx => by
    by_cases h : x ∈ range fun v : S2 => c (v, 0)
    · obtain ⟨v, rfl⟩ := h
      exact .inr (mem_range_self _)
    · exact .inl ((hu.symm ▸ h : x ∈ P ∪ Q).resolve_right hx)
  have hagree : ∀ x, x ∈ Pᶜ → x ∈ Qᶜ → k x = i (g x) := fun x hxP hxQ => by
    obtain ⟨v, rfl⟩ : x ∈ range fun v : S2 => c (v, 0) :=
      by_contra fun h => (hu.symm ▸ h : x ∈ P ∪ Q).elim hxP hxQ
    show k (c (v, 0)) = i (g (c (v, 0)))
    have hv : (v : E3) ≠ 0 := ne_of_mem_sphere v.2 one_ne_zero
    have h1 : Real.exp 0 • (v : E3) = v := by rw [Real.exp_zero, one_smul]
    rw [hg' v, ← hκc v 0, h1, ← hji _ hv, hkj _ fun h => hv (hi.injective h)]
  let r : N → A := fun x => if x ∈ Q then i (g x) else k x
  have hr : Continuous r := by
    have hcov : Qᶜ ∪ Pᶜ = univ := by
      rw [← compl_inter, inter_comm, hPQ.inter_eq, compl_empty]
    refine continuousOn_univ.1 (hcov ▸ ((hkc.mono hQc).congr fun x hx => if_neg hx).union_of_isClosed
      ((hi.continuous.comp g.continuous).continuousOn.congr fun x hx => ?_)
      hQ.isClosed_compl hP.isClosed_compl)
    by_cases h : x ∈ Q
    · exact if_pos h
    · exact (if_neg h).trans (hagree x hx h)
  have hrj : ∀ a, a ≠ i 0 → j a ∈ P → r (j a) = a := fun a ha h => by
    rw [show r (j a) = k (j a) from if_neg (disjoint_left.1 hPQ h), hkj a ha]
  -- the side and the chart
  set U : Set A := (i '' closedBall 0 1)ᶜ with hUdef
  have hUo : IsOpen U :=
    ((isCompact_closedBall (0 : E3) 1).image hi.continuous).isClosed.isOpen_compl
  have hU0 : ∀ {a}, a ∈ U → a ≠ i 0 := fun ha h =>
    ha (h ▸ mem_image_of_mem i (mem_closedBall_self zero_le_one))
  have hUP : U = k '' P := by
    ext a
    constructor
    · exact fun ha => ⟨j a, (hiff (hU0 ha)).2 ha, hkj a (hU0 ha)⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hjW.symm.subset (.inl hx)
      rw [hkj a ha]
      exact (hiff ha).1 hx
  have hPp : IsPathConnected P :=
    hP.isConnected_iff_isPathConnected.1 ⟨⟨_, hp p 1 one_pos⟩, hPc⟩
  have hUc : IsPathConnected U :=
    hUP ▸ hPp.image' (hkc.mono subset_union_left)
  have hVc : IsPathConnected (range i) := by
    rw [← image_univ]; exact isPathConnected_univ.image hi.continuous
  have hmeet : U ∩ range i = i '' (closedBall 0 1)ᶜ := by
    rw [hUdef, inter_comm, ← image_univ, ← sdiff_eq, ← image_sdiff hi.injective, compl_eq_univ_sdiff]
  have hUV : IsPathConnected (U ∩ range i) :=
    hmeet ▸ (isPathConnected_compl_closedBall one_lt_rank zero_le_one).image hi.continuous
  have hcov : U ∪ range i = univ := eq_univ_of_forall fun a => by
    by_cases h : a ∈ U
    · exact .inl h
    · obtain ⟨x, -, rfl⟩ := not_not.1 h
      exact .inr (mem_range_self x)
  -- the base point
  set x₁ : E3 := Real.exp 1 • (p : E3)
  set b : A := i x₁ with hb
  have hjb : j b = c (p, 1) := by rw [hb, hji _ (exp_smul_ne_zero p 1), hκc]
  have hbU : b ∈ U :=
    (hiff fun h => exp_smul_ne_zero p 1 (hi.injective h)).1 (hjb.symm ▸ hp p 1 one_pos)
  have hbV : b ∈ range i := mem_range_self _
  have : SimplyConnectedSpace (range i) := by
    have : SimplyConnectedSpace E3 := inferInstance
    exact hi.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hsurj := SimplyConnectedFour.surjective_inclusion_union hUo hi.isOpen_range hUc hVc hUV
    hbU hbV fun y => ⟨1, Subsingleton.elim _ _⟩
  -- loops at the base point
  have hbase : ∀ γ : Path b b, γ.Homotopic (Path.refl b) := fun γ => by
    obtain ⟨x, hx⟩ := hsurj (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (γ.subtypeMk fun t => hcov.symm ▸ mem_univ (γ t))))
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
    have h1 : (δ.map continuous_subtype_val : Path b b).Homotopic γ :=
      (Path.Homotopic.Quotient.exact hx).map ⟨Subtype.val, continuous_subtype_val⟩
    refine h1.symm.trans ?_
    let jU : C(U, N) := ⟨fun a => j a,
      hjc.comp_continuous continuous_subtype_val fun a => hU0 a.2⟩
    let l : Path (c (p, 1)) (c (p, 1)) := (δ.map jU.continuous).cast hjb.symm hjb.symm
    have hl : l.Homotopic (Path.refl _) := hside l fun u h =>
      hu.subset (mem_union_left Q ((hiff (hU0 (δ u).2)).2 (δ u).2)) h
    have hrb : r (c (p, 1)) = b := hjb ▸ hrj b (hU0 hbU) (hjb.symm ▸ hp p 1 one_pos)
    have heq : (δ.map continuous_subtype_val : Path b b) =
        (l.map hr).cast hrb.symm hrb.symm :=
      Path.ext (funext fun u => (hrj _ (hU0 (δ u).2) ((hiff (hU0 (δ u).2)).2 (δ u).2)).symm)
    have hrefl : ((Path.refl (c (p, 1))).map hr).cast hrb.symm hrb.symm = Path.refl b :=
      Path.ext (funext fun _ => hrb)
    rw [heq, ← hrefl]
    exact (hl.map ⟨r, hr⟩).pathCast hrb.symm hrb.symm
  have : PathConnectedSpace A := by
    rw [pathConnectedSpace_iff_univ, ← hcov]
    exact hUc.union hVc ⟨b, hbU, hbV⟩
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  have : Subsingleton (FundamentalGroup A b) := ⟨fun s t => by
    obtain ⟨s, rfl⟩ := Path.Homotopic.Quotient.mk_surjective s
    obtain ⟨t, rfl⟩ := Path.Homotopic.Quotient.mk_surjective t
    exact Quotient.sound ((hbase s).trans (hbase t).symm)⟩
  have := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x b).toEquiv.subsingleton
  exact Path.Homotopic.Quotient.exact (Subsingleton.elim
    (α := FundamentalGroup A x) (Path.Homotopic.Quotient.mk γ)
    (Path.Homotopic.Quotient.mk (Path.refl x)))

end Capped

/-- A simply connected compact manifold in which some maps of tori fill the boundary has none. -/
private theorem boundary_eq_empty_of_tori {A : Type} [TopologicalSpace A] [CompactSpace A]
    [SimplyConnectedSpace A] (hA : TopManifold.IsTopologicalManifold 3 A) {k : ℕ}
    {T : Fin k → Circle × Circle → A} (hT : ∀ i, IsEmbedding (T i))
    (hd : Pairwise (onFun Disjoint fun i => range (T i)))
    (hu : ⋃ i, range (T i) = TopManifold.boundary 3 A) : TopManifold.boundary 3 A = ∅ := by
  have := hA.t2Space
  have := hA.secondCountableTopology
  have := hA.locallyPathConnectedSpace
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hA
  let := cs
  have : IsManifold (𝓡∂ 3) ∞ A := hsm
  have : IsManifold (𝓡∂ 3) 1 A := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := Manifold.nonempty_orientation_of_simplyConnectedSpace (I := 𝓡∂ 3) (S := A)
  let τ : Manifold3.BoundaryTori A k :=
    ⟨T, hT, hd, hu.trans TopManifold.boundary_eq_modelBoundary⟩
  refine eq_empty_of_forall_notMem fun a ha => ?_
  obtain ⟨i, -⟩ := mem_iUnion.1 (hu.symm.subset ha)
  have := τ.infinite_fundamentalGroup o i a
  exact not_finite (FundamentalGroup A a)

/-- **The capped side is closed**: a boundary torus would lie in it and make its group infinite. -/
theorem boundary_capped_eq_empty {N A : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {k : ℕ} (τ : Manifold3.BoundaryTori N k)
    [TopologicalSpace A] [CompactSpace A] [SimplyConnectedSpace A]
    (hA : TopManifold.IsTopologicalManifold 3 A)
    {c : S2 × ℝ → N} (hc : IsOpenEmbedding c) {P Q : Set N} (hP : IsOpen P) (hQ : IsOpen Q)
    (hPQ : Disjoint P Q) (hu : P ∪ Q = (range fun v : S2 => c (v, 0))ᶜ)
    {i : E3 → A} (hi : IsOpenEmbedding i) {j : A → N}
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set A).domRestrict j))
    (hjW : j '' {i 0}ᶜ = P ∪ range c) : TopManifold.boundary 3 A = ∅ := by
  classical
  have := hA.t2Space
  obtain ⟨h, -⟩ := Manifold3.RoundSphere.exists_homeomorph_radial E3
  have hint : ∀ x ∈ range c, x ∉ TopManifold.boundary 3 N := by
    rintro _ ⟨q, rfl⟩ hq
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc,
      TopManifold.boundary_eq_empty_of_forall_exists_chart fun q => ?_] at hq
    · exact hq
    · have : Nonempty (S2 × ℝ) := ⟨q⟩
      exact ⟨(isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
        h.isOpenEmbedding).toOpenPartialHomeomorph _, mem_univ q⟩
  have hbN : ⋃ i, range (τ.torus i) = TopManifold.boundary 3 N :=
    τ.iUnion_range.trans TopManifold.boundary_eq_modelBoundary.symm
  have hb : ∀ a ≠ i 0, (j a ∈ TopManifold.boundary 3 N ↔ a ∈ TopManifold.boundary 3 A) :=
    fun a ha => (TopManifold.mem_boundary_iff_of_isOpenEmbedding hj ⟨a, ha⟩).trans
      (TopManifold.mem_boundary_iff_of_isOpenEmbedding
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal ⟨a, ha⟩).symm
  have : Nonempty A := ⟨i 0⟩
  obtain ⟨f, hfj, hf, -⟩ := exists_leftInverse isOpen_compl_singleton hj
  rw [hjW] at hf
  let J := {m // range (τ.torus m) ⊆ P}
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let T : Fin (Fintype.card J) → Circle × Circle → A := fun m z => f (τ.torus (e m).1 z)
  have hTW : ∀ m z, τ.torus (e m).1 z ∈ P ∪ range c := fun m z =>
    .inl ((e m).2 (mem_range_self z))
  refine boundary_eq_empty_of_tori hA (T := T) (fun m => ?_) (fun m m' hne => ?_) ?_
  · exact hf.isEmbedding.comp
      ((τ.isEmbedding (e m).1).codRestrict (P ∪ range c) (hTW m))
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
    have h1 := hf.injective (a₁ := ⟨_, hTW m' z'⟩) (a₂ := ⟨_, hTW m z⟩) hz
    exact disjoint_left.1 (τ.disjoint fun h => hne (e.injective (Subtype.ext h))) (mem_range_self z)
      ⟨z', congrArg Subtype.val h1⟩
  · refine subset_antisymm (iUnion_subset fun m => range_subset_iff.2 fun z => ?_) fun a ha => ?_
    · obtain ⟨a, ha, hja⟩ := hjW.symm.subset (hTW m z)
      show f _ ∈ _
      rw [← hja, hfj a ha]
      exact (hb a ha).1 (hja ▸ hbN.subset (mem_iUnion.2 ⟨_, mem_range_self z⟩))
    · have ha0 : a ≠ i 0 := fun h => by
        subst h
        exact mem_manifoldInterior_of_chart hi 0 ha
      have hja := (hb a ha0).2 ha
      obtain ⟨m, z, hz⟩ := mem_iUnion.1 (hbN.symm.subset hja)
      have hjP : j a ∈ P := (hjW.subset (mem_image_of_mem j ha0)).resolve_right
        fun h => hint _ h hja
      have hsub : range (τ.torus m) ⊆ P ∪ Q := fun x hx => hu.symm.subset fun ⟨v, hv⟩ =>
        hint x (hv ▸ mem_range_self _) (hbN.subset (mem_iUnion.2 ⟨m, hx⟩))
      have hm : range (τ.torus m) ⊆ P :=
        ((isPreconnected_range (τ.isEmbedding m).continuous).subset_or_subset hP hQ hPQ
          hsub).resolve_right fun h => disjoint_left.1 hPQ hjP (hz ▸ h (mem_range_self z))
      refine mem_iUnion.2 ⟨e.symm ⟨m, hm⟩, z, ?_⟩
      simp only [T, e.apply_symm_apply, hz, hfj a ha0]

/-- A closed simply connected three-manifold is a three-sphere, given the Poincaré conjecture. -/
private theorem nonempty_homeomorph_sphere
    (hpoinc : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M], Manifold.IsOrientableB (𝓡 3) M →
        ∀ x : M, Finite (FundamentalGroup M x) → Riemannian.IsSphericalSpaceForm 3 M ∧
          (SimplyConnectedSpace M →
            Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {A : Type} [TopologicalSpace A] [CompactSpace A] [SimplyConnectedSpace A]
    (hA : TopManifold.IsTopologicalManifold 3 A) (hb : TopManifold.boundary 3 A = ∅) :
    Nonempty (A ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := hA.t2Space
  have := hA.locallyPathConnectedSpace
  obtain ⟨cs, hsm⟩ := Bridge.exists_smoothStructure (Y := A) fun a => by
    rcases hA.2.2 a with h | ⟨_, Φ, hΦ, h0⟩
    · exact h
    · exact absurd (⟨Φ, hΦ, h0⟩ : a ∈ TopManifold.boundary 3 A) (eq_empty_iff_forall_notMem.1 hb a)
  let := cs
  have : IsManifold (𝓡 3) ∞ A := hsm
  have : IsManifold (𝓡 3) 1 A := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨a⟩ : Nonempty A := inferInstance
  obtain ⟨e⟩ := (hpoinc A (Manifold.nonempty_orientation_of_simplyConnectedSpace (I := 𝓡 3))
    a inferInstance).2 inferInstance
  exact ⟨e.toHomeomorph⟩

/-- **A sphere with a trivial side bounds a ball.**  In a compact connected oriented 3-manifold
bounded by tori, a separating bicollared sphere with a side on which loops are null-homotopic in
the manifold bounds a ball, given the Poincaré conjecture. -/
theorem boundsBall_of_nullhomotopic_side
    (hpoinc : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M], Manifold.IsOrientableB (𝓡 3) M →
        ∀ x : M, Finite (FundamentalGroup M x) → Riemannian.IsSphericalSpaceForm 3 M ∧
          (SimplyConnectedSpace M →
            Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) {k : ℕ} (τ : Manifold3.BoundaryTori N k)
    {c : S2 × ℝ → N} {p : S2} (hc : IsOpenEmbedding c)
    (hsep : ¬ JoinedIn (range fun y => c (y, 0))ᶜ (c (p, -1)) (c (p, 1)))
    (hside : (∀ l : Path (c (p, -1)) (c (p, -1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
        l.Homotopic (Path.refl _)) ∨
      ∀ l : Path (c (p, 1)) (c (p, 1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
        l.Homotopic (Path.refl _)) :
    Manifold3.BoundsBall (range fun y => c (y, 0)) := by
  -- it suffices to take the positive side
  suffices h : ∀ c : S2 × ℝ → N, IsOpenEmbedding c →
      ¬ IsPreconnected (range fun y => c (y, 0))ᶜ →
      (∀ l : Path (c (p, 1)) (c (p, 1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
        l.Homotopic (Path.refl _)) → Manifold3.BoundsBall (range fun y => c (y, 0)) by
    have hM : TopManifold.IsTopologicalManifold 3 N :=
      TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
        ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
    have := hM.locallyPathConnectedSpace
    have hpre : ¬ IsPreconnected (range fun y => c (y, 0))ᶜ := fun hpre => hsep
      ((((isCompact_range_middle hc.continuous).isClosed.isOpen_compl).isConnected_iff_isPathConnected.1
        ⟨⟨_, bicollar_notMem_middle (v := p) hc.injective one_ne_zero⟩, hpre⟩).joinedIn _
          (bicollar_notMem_middle (v := p) hc.injective (neg_ne_zero.2 one_ne_zero)) _
          (bicollar_notMem_middle (v := p) hc.injective one_ne_zero))
    rcases hside with hs | hs
    · have hmid : (range fun v : S2 => c (v, -(0 : ℝ))) = range fun v : S2 => c (v, 0) := by simp
      rw [← hmid] at hpre hs ⊢
      exact h _ (isOpenEmbedding_flip hc) hpre hs
    · exact h c hc hpre hs
  intro c hc hpre hs
  have hM : TopManifold.IsTopologicalManifold 3 N :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.locallyPathConnectedSpace
  have : IsManifold (𝓡∂ 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o'⟩ := Export.nonempty_orientation_of_isOrientableManifold
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o⟩)
  obtain ⟨P, Q, hP, hQ, hPQ, hu, hPc, -, hp, hq⟩ := exists_sides hc hpre
  obtain ⟨κ, hκ, hκc⟩ := exists_polarChart hc
  obtain ⟨A, i, j, hAc, -, hi, hj, hjW, hji, -⟩ :=
    exists_capped_side (N := ⟨N, hM, o'⟩) hc hP hQ hPQ hu hPc hp hq hκ hκc
  have := A.isTopologicalManifold.t2Space
  have := simplyConnectedSpace_capped hc hP hQ hPQ hu hPc hp hq hκc hi hj hjW hji p hs
  obtain ⟨e⟩ := nonempty_homeomorph_sphere hpoinc A.isTopologicalManifold
    (boundary_capped_eq_empty τ A.isTopologicalManifold hc hP hQ hPQ hu hi hj hjW)
  rw [← image_polarChart_sphere hκc, ← show j '' (i '' sphere 0 1) = κ '' sphere 0 1 from by
    rw [image_image]; exact image_congr fun x hx => hji x (ne_of_mem_sphere hx one_ne_zero)]
  exact boundsBall_of_summand e hi hj

end TwistedAlexanderB
