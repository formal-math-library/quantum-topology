import Canon.Knot.Framing
import Canon.Lemmas.FiniteTypeFoundations.Regluing.AlexanderModule
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Manifold3.SurgeryGroup

/-!
# The knot of a spanned model in the regluings of a homology sphere

In every regluing of a homology sphere by a map fixing the abelian loops of the surface, the tube
of a spanned twist model is zero-framed and its knot has the normalised Alexander polynomial it
has in the homology sphere itself.

## Main results

* `IsRegluingData.isNormalizedAlexanderPolynomial_knot`;
* `IsRegluingData.isZeroFramed_tube`.
-/

open LaurentPolynomial Set Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

/-- A value of a transport is carried by a loop at any point of a path connected space. -/
theorem exists_loop_toFun_eq {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {G : Type}
    [CommGroup G] (σ : PathTransport X G) {x y : X} (p : Path x x) :
    ∃ q : Path y y, σ.toFun q = σ.toFun p :=
  ⟨((PathConnectedSpace.somePath x y).symm.trans p).trans (PathConnectedSpace.somePath x y), by
    rw [PathTransport.map_trans, PathTransport.map_trans, PathTransport.toFun_symm,
      mul_comm _ (σ.toFun p), inv_mul_cancel_right]⟩

/-- The class in the Alexander module only depends on the abelian class. -/
theorem mk_eq_of_abelianization_eq {G Γ : Type} [Group G] [Group Γ]
    {n : G →* Multiplicative ℤ} {hn : Function.Surjective n} (j : Γ →* n.ker) {g g' : Γ}
    (e : Abelianization.of g = Abelianization.of g') :
    Alexander.Module.mk n hn (j g) = Alexander.Module.mk n hn (j g') := by
  let L : Γ →* Multiplicative (Alexander.Module n hn) :=
    { toFun := fun g => Multiplicative.ofAdd (Alexander.Module.mk n hn (j g))
      map_one' := by rw [map_one, Alexander.Module.mk_one]; rfl
      map_mul' := fun a b => by rw [map_mul, Alexander.Module.mk_mul]; rfl }
  exact congrArg Multiplicative.toAdd (congrArg (Abelianization.lift L) e)

section Knot

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [PathConnectedSpace N] {K : Knot.Link (𝓡 3) N 1}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The complement of a knot in a manifold with perfect group has cyclic homology. -/
theorem isCyclic_abelianization_complement
    (hN : ∀ y : N, Subsingleton (Abelianization (FundamentalGroup N y))) (T : Knot.Tube K)
    (x : ↥K.complement) : IsCyclic (Abelianization (FundamentalGroup ↥K.complement x)) := by
  have hc : IsCyclic (Abelianization
      (FundamentalGroup ↥(Set.range (K 0))ᶜ (T.framingBase 0))) :=
    ⟨Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (T.meridianLoop 0))), fun a => by
        obtain ⟨k, hk⟩ := T.exists_abelianization_eq_meridian_zpow_of_subsingleton_abelianization
          hN 0 (T.meridianLoop 0) (fun _ => rfl) a
        exact ⟨k, hk.symm⟩⟩
  have hpc : PathConnectedSpace ↥(Set.range (K 0))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range 0)
  let e : ↥K.complement ≃ₜ ↥(Set.range (K 0))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_eq_compl_range K)
  let f₁ : FundamentalGroup ↥K.complement x ≃* FundamentalGroup ↥(Set.range (K 0))ᶜ (e x) :=
    MulEquiv.ofBijective (FundamentalGroup.map (e : C(↥K.complement, ↥(Set.range (K 0))ᶜ)) x)
      (FundamentalGroup.map_homeomorph_bijective e x)
  let f₂ := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (hpc.somePath (e x) (T.framingBase 0))
  exact isCyclic_of_surjective (f₁.trans f₂).abelianizationCongr.symm
    (f₁.trans f₂).abelianizationCongr.symm.surjective

omit [IsManifold (𝓡 3) ∞ N] in
/-- A tube is zero-framed when its parallel lies in a path connected open set on which a
surjection of the knot group onto the integers vanishes. -/
theorem isZeroFramed_of_mem (hN : ∀ y : N, Subsingleton (Abelianization (FundamentalGroup N y)))
    (T : Knot.Tube K) [PathConnectedSpace ↥K.complement] (U : Set ↥K.complement)
    [PathConnectedSpace U] (hpar : ∀ t, ∃ u : U, ((u : ↥K.complement) : N) = T 0 (t, 1)) (u₀ : U)
    (n : FundamentalGroup ↥K.complement (u₀ : ↥K.complement) →* Multiplicative ℤ)
    (hn : Function.Surjective n)
    (hnU : ∀ g : FundamentalGroup U u₀,
      FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀ g ∈ n.ker) :
    T.IsZeroFramed := by
  let e : ↥K.complement ≃ₜ ↥(Set.range (K 0))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_eq_compl_range K)
  let σ := (classTransport (u₀ : ↥K.complement)).map (Abelianization.lift n)
  have hσ : ∀ p : Path (u₀ : ↥K.complement) u₀,
      σ.toFun p = n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := fun p => by
    show Abelianization.lift n ((classTransport _).toFun p) = _
    rw [classTransport_apply, Abelianization.lift_apply_of]
  -- the transport vanishes on loops of `U`
  have hU : ∀ (a : U) (p : Path a a), σ.toFun (p.map continuous_subtype_val) = 1 := by
    intro a p
    obtain ⟨q, hq⟩ := exists_loop_toFun_eq (restrict σ U) (y := u₀) p
    refine hq.symm.trans ?_
    exact (hσ _).trans (hnU (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)))
  have : PathConnectedSpace ↥(Set.range (K 0))ᶜ :=
    e.surjective.pathConnectedSpace e.continuous
  obtain ⟨f, hf⟩ :=
    exists_map_classTransport (T.framingBase 0) (σ.comap ⟨e.symm, e.symm.continuous⟩)
  have hfa : ∀ p : Path (T.framingBase 0) (T.framingBase 0),
      f (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
        σ.toFun (p.map e.symm.continuous) := fun p => by
    rw [← classTransport_apply]
    exact hf _ p
  -- the transport takes the value one
  obtain ⟨g, hg⟩ := hn (Multiplicative.ofAdd 1)
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain ⟨q, hq⟩ := exists_loop_toFun_eq (σ.comap ⟨e.symm, e.symm.continuous⟩)
    (y := T.framingBase 0) (p.map e.continuous)
  have hone : f (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) =
      Multiplicative.ofAdd 1 := by
    refine (hfa q).trans (hq.trans ((σ.toFun_congr _ p fun t => ?_).trans ?_))
    · exact (e.symm_apply_apply (p t))
    · rw [hσ, hp]
      exact hg
  obtain ⟨m, hm⟩ := T.exists_abelianization_eq_meridian_zpow_of_subsingleton_abelianization hN 0
    (T.meridianLoop 0) (fun _ => rfl)
    (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)))
  obtain ⟨k, hk⟩ := T.exists_abelianization_eq_meridian_zpow_of_subsingleton_abelianization hN 0
    (T.meridianLoop 0) (fun _ => rfl) (T.parallelHomology 0)
  rw [hm, map_zpow] at hone
  -- the transport vanishes on the parallel
  have hpar1 : f (T.parallelHomology 0) = 1 := by
    choose u hu using fun s : unitInterval => hpar (2 * Real.pi * s)
    have hind : IsInducing fun x : U => ((x : ↥K.complement) : N) :=
      IsInducing.subtypeVal.comp IsInducing.subtypeVal
    have huc : Continuous u := hind.continuous_iff.2 (by
      rw [show (fun x : U => ((x : ↥K.complement) : N)) ∘ u =
        fun s : unitInterval => T 0 (2 * Real.pi * s, 1) from funext hu]
      exact (T.contMDiff 0).continuous.comp (by fun_prop))
    have hu01 : u 0 = u 1 := Subtype.ext (Subtype.ext (by
      rw [hu, hu]
      have := T.periodic 0 0 1
      simp only [zero_add] at this
      simpa using this.symm))
    let l : Path (u 0) (u 0) := ⟨⟨u, huc⟩, rfl, hu01.symm⟩
    rw [Knot.Tube.parallelHomology, hfa]
    refine Eq.trans ?_ (hU _ l)
    exact σ.toFun_congr _ _ fun s => Subtype.ext (hu s).symm
  rw [hk, map_zpow] at hpar1
  intro i
  rw [Subsingleton.elim i 0, hk]
  suffices k = 0 by rw [this, zpow_zero]
  have h1 := congrArg Multiplicative.toAdd hone
  have h2 := congrArg Multiplicative.toAdd hpar1
  simp only [toAdd_zpow, toAdd_ofAdd, toAdd_one, smul_eq_mul] at h1 h2
  exact (mul_eq_zero.1 h2).resolve_right fun h0 => by simp [h0] at h1

end Knot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}
  {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} {j₁ j₂ : M → N}
  {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {D : TwistModel oM H₁ H₂ τ}
  {c : ↥(H₁ ∩ H₂) × ℝ → M} {B : Set ↥(H₁ ∩ H₂)}

/-- What the cut of the knot complement yields in a regluing and in the manifold: surjections to
the integers vanishing on the complements of the pushed piece and isomorphic Alexander modules. -/
theorem IsRegluingData.exists_linearEquiv_alexanderModule [PathConnectedSpace M]
    [PathConnectedSpace ↥(H₁ ∩ H₂)] (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂)
    (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) (hc : IsBicollar H₁ H₂ c) (hsp : D.IsSpanned c B)
    (hψ : ∀ {G : Type} [CommGroup G] (σ : PathTransport ↥(H₁ ∩ H₂) G),
      SameLoops (σ.comap ψ) σ) :
    PathConnectedSpace (h.cutCompl D c B) ∧
    ∃ (u₀ : (isRegluingData_id (oM := oM) hs).cutCompl D c B) (u : h.cutCompl D c B)
      (n₀ : FundamentalGroup _ (u₀ : ↥((isRegluingData_id (oM := oM) hs).knot D).complement)
        →* Multiplicative ℤ) (hn₀ : Function.Surjective n₀)
      (n : FundamentalGroup _ (u : ↥(h.knot D).complement) →* Multiplicative ℤ)
      (hn : Function.Surjective n),
      (∀ g : FundamentalGroup (h.cutCompl D c B) u,
        FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u g ∈ n.ker) ∧
      Nonempty (Alexander.Module n₀ hn₀ ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module n hn) := by
  set h₀ := isRegluingData_id (oM := oM) hs with hh₀
  have hA : cutSet c B ⊆ interior H₁ := cutSet_subset_interior hs hc
  have hA' : ∀ z t, -1 / 4 < t → c (z, t) ∉ cutSet c B := fun z t ht =>
    notMem_cutSet hc (Or.inl (by linarith))
  have hiX : IsEmbedding (fun u : h₀.cutCompl D c B => ((u : ↥(h₀.knot D).complement) : M)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hiY : IsEmbedding (fun u : h.cutCompl D c B => ((u : ↥(h.knot D).complement) : N)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hX : range (fun u : h₀.cutCompl D c B => ((u : ↥(h₀.knot D).complement) : M)) =
      (cutSet c B)ᶜ := by rw [h₀.range_cutCompl hsp, image_id]
  let P := h.cutPaste hs hc hψ hA hA' hiX hX hiY (h.range_cutCompl hsp)
  have hU₀ : PathConnectedSpace (h₀.cutCompl D c B) := by
    rw [pathConnectedSpace_iff_univ, hiX.isInducing.isPathConnected_iff, image_univ, hX]
    exact isPathConnected_compl_cutSet hs hc hsp.closure_ne_univ
  have hU : PathConnectedSpace (h.cutCompl D c B) := P.pathConnectedSpace
  refine ⟨hU, ?_⟩
  have : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.1 hsp.isPathConnected
  obtain ⟨u₀⟩ : Nonempty (h₀.cutCompl D c B) := inferInstance
  obtain ⟨u⟩ : Nonempty (h.cutCompl D c B) := inferInstance
  have hclosed : IsClosed (cutSet c B) := isClosed_cutSet hs hc
  have hopen₀ : IsOpen (h₀.cutCompl D c B) := by
    rw [cutCompl, image_id]
    exact hclosed.isOpen_compl.preimage continuous_subtype_val
  have hopen : IsOpen (h.cutCompl D c B) :=
    (hclosed.isCompact.image_of_continuousOn
      (h.continuousOn_fst.mono (hA.trans interior_subset))).isClosed.isOpen_compl.preimage
        continuous_subtype_val
  obtain ⟨n₀, hn₀, hnU₀, hrel₀, huniv₀⟩ := Alexander.exists_module_of_cut.{0}
    (h₀.pushCollar hs hc hsp) (h₀.isOpenEmbedding_pushCollar hs hc hsp) (h₀.cutCompl D c B) hopen₀
    (isPathConnected_iff_pathConnectedSpace.2 hU₀) (h₀.compl_cutCompl hs hc hsp)
    (h₀.pushOff hs hc hsp 1 one_ne_zero) (h₀.pushOff hs hc hsp (-1) (neg_ne_zero.2 one_ne_zero))
    (fun _ => rfl) (fun _ => rfl) u₀
  obtain ⟨n, hn, hnU, hrel, huniv⟩ := Alexander.exists_module_of_cut.{0}
    (h.pushCollar hs hc hsp) (h.isOpenEmbedding_pushCollar hs hc hsp) (h.cutCompl D c B) hopen
    (isPathConnected_iff_pathConnectedSpace.2 hU) (h.compl_cutCompl hs hc hsp)
    (h.pushOff hs hc hsp 1 one_ne_zero) (h.pushOff hs hc hsp (-1) (neg_ne_zero.2 one_ne_zero))
    (fun _ => rfl) (fun _ => rfl) u
  refine ⟨u₀, u, n₀, hn₀, n, hn, hnU, ?_⟩
  obtain ⟨α, hα⟩ := P.exists_abelianization_equiv u₀ u
  -- the push-offs of a curve correspond
  have key : ∀ (γ : C(Circle, B)) (s : ℝ) (hs0 : s ≠ 0)
      (g₀ : FundamentalGroup ↥(h₀.cutCompl D c B) u₀)
      (g : FundamentalGroup ↥(h.cutCompl D c B) u),
      RepresentsLoop g₀ ((h₀.pushOff hs hc hsp s hs0).comp γ) →
      RepresentsLoop g ((h.pushOff hs hc hsp s hs0).comp γ) →
      α (Abelianization.of g₀) = Abelianization.of g := by
    intro γ s hs0 g₀ g hg₀ hg
    rw [← classTransport_circleLoop hg₀, ← classTransport_circleLoop hg]
    let δ : C(Circle, P.U₁) := ⟨fun z => ⟨h₀.pushOff hs hc hsp s hs0 (γ z),
      pushMap_mem_interior hs hc (γ z, s)⟩,
      ((h₀.pushOff hs hc hsp s hs0).continuous.comp γ.continuous).subtype_mk _⟩
    refine Eq.trans ?_ ((hα.1 _ (circleLoop δ)).trans ?_)
    · exact congrArg α ((classTransport u₀).toFun_congr _ _ fun _ => rfl)
    · refine (classTransport u).toFun_congr _ _ fun t => hiY.injective ?_
      exact h.cutPaste_eU_apply hs hc hψ hA hA' hiX hX hiY (h.range_cutCompl hsp) (circleLoop δ t)
  refine exists_linearEquiv_of_universal
    ((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(h₀.cutCompl D c B), ↥(h₀.knot D).complement)) u₀).codRestrict n₀.ker hnU₀)
    ((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(h.cutCompl D c B), ↥(h.knot D).complement)) u).codRestrict n.ker hnU) α
    (fun a b => ∃ (γ : C(Circle, B)) (gp gm : FundamentalGroup ↥(h₀.cutCompl D c B) u₀),
      RepresentsLoop gp ((h₀.pushOff hs hc hsp 1 one_ne_zero).comp γ) ∧
      RepresentsLoop gm ((h₀.pushOff hs hc hsp (-1) (neg_ne_zero.2 one_ne_zero)).comp γ) ∧
      Abelianization.of gp = a ∧ Abelianization.of gm = b)
    (fun a b => ∃ (γ : C(Circle, B)) (gp gm : FundamentalGroup ↥(h.cutCompl D c B) u),
      RepresentsLoop gp ((h.pushOff hs hc hsp 1 one_ne_zero).comp γ) ∧
      RepresentsLoop gm ((h.pushOff hs hc hsp (-1) (neg_ne_zero.2 one_ne_zero)).comp γ) ∧
      Abelianization.of gp = a ∧ Abelianization.of gm = b)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ _ ⟨γ, gp, gm, hp, hm, rfl, rfl⟩
    obtain ⟨gp', hp'⟩ := exists_representsLoop u ((h.pushOff hs hc hsp 1 one_ne_zero).comp γ)
    obtain ⟨gm', hm'⟩ := exists_representsLoop u
      ((h.pushOff hs hc hsp (-1) (neg_ne_zero.2 one_ne_zero)).comp γ)
    exact ⟨γ, gp', gm', hp', hm', (key γ _ _ _ _ hp hp').symm, (key γ _ _ _ _ hm hm').symm⟩
  · rintro _ _ ⟨γ, gp, gm, hp, hm, rfl, rfl⟩
    obtain ⟨gp', hp'⟩ := exists_representsLoop u₀ ((h₀.pushOff hs hc hsp 1 one_ne_zero).comp γ)
    obtain ⟨gm', hm'⟩ := exists_representsLoop u₀
      ((h₀.pushOff hs hc hsp (-1) (neg_ne_zero.2 one_ne_zero)).comp γ)
    exact ⟨γ, gp', gm', hp', hm', by rw [← key γ _ _ _ _ hp' hp, α.symm_apply_apply],
      by rw [← key γ _ _ _ _ hm' hm, α.symm_apply_apply]⟩
  · rintro gp gm ⟨γ, gp', gm', hp, hm, ep, em⟩
    rw [mk_eq_of_abelianization_eq _ em.symm, mk_eq_of_abelianization_eq _ ep.symm]
    exact hrel₀ γ gp' gm' hp hm
  · rintro gp gm ⟨γ, gp', gm', hp, hm, ep, em⟩
    rw [mk_eq_of_abelianization_eq _ em.symm, mk_eq_of_abelianization_eq _ ep.symm]
    exact hrel γ gp' gm' hp hm
  · intro A _ _ f hf
    exact huniv₀ A f fun γ gp gm hp hm => hf _ _ ⟨γ, gp, gm, hp, hm, rfl, rfl⟩
  · intro A _ _ f hf
    exact huniv A f fun γ gp gm hp hm => hf _ _ ⟨γ, gp, gm, hp, hm, rfl, rfl⟩

/-- **The Alexander polynomial does not depend on the regluing.**  The knot of a spanned model
has in a regluing of a homology sphere by a map fixing the abelian loops of the surface the
normalised Alexander polynomial it has in the homology sphere. -/
theorem IsRegluingData.isNormalizedAlexanderPolynomial_knot [PathConnectedSpace ↥(H₁ ∩ H₂)]
    (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hc : IsBicollar H₁ H₂ c)
    (hsp : D.IsSpanned c B)
    (hψ : ∀ {G : Type} [CommGroup G] (σ : PathTransport ↥(H₁ ∩ H₂) G),
      SameLoops (σ.comap ψ) σ)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥D.knot.complement Δ) :
    Alexander.IsNormalizedAlexanderPolynomial ↥(h.knot D).complement Δ ∧
      (h.tube D).IsZeroFramed := by
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have hN := h.isIntegralHomologySphere hs hM hψ
  have := hN.2.2.2.2.1
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N
  have hsub : ∀ y : N, Subsingleton (Abelianization (FundamentalGroup N y)) := fun y =>
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv y).1 hN.2.2.2.2.2
  obtain ⟨hU, u₀, u, n₀, hn₀, n, hn, hnU, ⟨F⟩⟩ :=
    h.exists_linearEquiv_alexanderModule hs hc hsp hψ
  have hXp : PathConnectedSpace ↥(h.knot D).complement := by
    have hp := (h.tube D).isPathConnected_compl_range 0
    rw [← Knot.Tube.coe_complement_eq_compl_range] at hp
    exact isPathConnected_iff_pathConnectedSpace.1 hp
  have hcyc := isCyclic_abelianization_complement hsub (h.tube D) (u : ↥(h.knot D).complement)
  have hker : n.ker = commutator _ := n.ker_eq_commutator_of_isCyclic_abelianization hn
  refine ⟨?_, ?_⟩
  · obtain ⟨hA, hinv, hone⟩ := hΔ
    have hk : (isRegluingData_id (oM := oM) hs).knot D = D.knot := Knot.Link.ext fun _ _ => rfl
    rw [← hk] at hA
    obtain ⟨φ, hφ, hφk, hord⟩ := hA.forall_basepoint (u₀ : _)
    have hsub₀ : ∀ y : M, Subsingleton (Abelianization (FundamentalGroup M y)) := fun y =>
      (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv y).1 hM.2.2.2.2.2
    have := isCyclic_abelianization_complement hsub₀
      ((isRegluingData_id (oM := oM) hs).tube D) (u₀ : _)
    have hker₀ := n₀.ker_eq_commutator_of_isCyclic_abelianization hn₀
    have hord₀ : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module n₀ hn₀) Δ := by
      rcases Alexander.eq_or_eq_inv_of_ker_eq hn₀ hφ (hker₀.trans hφk.symm) with rfl | rfl
      · exact hord
      · have := (Alexander.isOrder_inv_iff n₀ hn₀ hφ Δ).2 hord
        rwa [hinv] at this
    exact ⟨⟨hXp, u, n, hn, hker, hord₀.map_linearEquiv F⟩, hinv, hone⟩
  · refine isZeroFramed_of_mem hsub (h.tube D) (h.cutCompl D c B) ?_ u n hn hnU
    intro t
    obtain ⟨⟨z, s⟩, ⟨-, hs1, hs2⟩, hx⟩ := hsp.parallel_mem t
    have hni : D.tube 0 (t, 1) ∉ cutSet c B :=
      hx ▸ notMem_cutSet hc (Or.inl (ne_of_gt hs1))
    have hmem : h.tube D 0 (t, 1) ∉ j₁ '' cutSet c B := by
      rintro ⟨a, ha, hae⟩
      exact hni (h.injOn_fst (interior_subset (cutSet_subset_interior hs hc ha))
        (interior_subset (D.tube_mem 0 _)) hae ▸ ha)
    obtain ⟨v, hv⟩ := (h.range_cutCompl hsp).symm.subset hmem
    exact ⟨v, hv⟩

end FiniteTypeFoundations.Regluing

end
