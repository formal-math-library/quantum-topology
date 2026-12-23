/-
Diffeomorphisms of the outgoing end which fix the class of a handle of index zero.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.ZeroBall
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.HandleUniqueness

/-!
# The kernel of a birth

A handle of index zero is a cylinder beside a ball.  An orientation preserving diffeomorphism of
its outgoing end which does not change its class extends to a map of it which fixes the incoming
end.  Projected along the cylinder this is a homotopy to the identity on the top of the cylinder;
the sphere of the ball is kept, and there too the diffeomorphism is homotopic to the identity.

## Main results

* `BordismPresentation.Handle.IsZeroHandle.homotopic_id_of_comp_eq`: handles of index zero.
* `BordismPresentation.Surgery.IsBirth.homotopic_id_of_comp_eq`,
  `BordismPresentation.Surgery.IsBirth.homotopic_id_of_reverse_comp_eq`: births and deaths.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Topology Metric CategoryTheory BordismB

noncomputable section

namespace BordismPresentation

variable {L M : ClosedOrientedManifold 2}

/-- An orientation preserving diffeomorphism of a simply connected closed surface is homotopic to
the identity. -/
theorem homotopic_id_of_simplyConnected [SimplyConnectedSpace M.carrier]
    (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier) (hf : M.orientation.Preserves M.orientation f) :
    (f.toHomeomorph : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier) :=
  ActsThroughTracks.homotopic_id (f := f) (fun x₀ =>
    ⟨ContinuousMap.id _, fun _ _ => rfl, fun y hy => absurd (PathConnectedSpace.joined x₀ y) hy,
      PathConnectedSpace.somePath _ _, fun _ => SimplyConnectedSpace.paths_homotopic _ _⟩)
    hf fun x => by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _

namespace Handle

variable {W : BordismB L M}

/-- A point of the outgoing end in the cylinder of a handle of index zero is at its top. -/
theorem eq_one_of_outEnd_eq {c : L.carrier × I → W.carrier} (hc : IsEndCylinder W c)
    (hopen : IsOpen (range c)) {y : M.carrier} {x : L.carrier} {t : I}
    (h : W.outEnd y = c (x, t)) : t = 1 := by
  by_contra ht
  rcases eq_or_ne t 0 with rfl | ht0
  · exact disjoint_left.1 W.disjoint_range
      (show W.inEnd x ∈ range W.inCollar from mem_range_self _)
      ⟨_, h.trans (hc.apply_zero x)⟩
  let ρ : (BordismB.cylinder L).carrier → W.carrier := fun p =>
    c ((cylinderDiffeomorph L p).2, (cylinderDiffeomorph L p).1)
  have hρc : Continuous ρ := hc.continuous.comp
    ((continuous_snd.comp (cylinderDiffeomorph L).continuous).prodMk
      (continuous_fst.comp (cylinderDiffeomorph L).continuous))
  have hρi : Injective ρ := fun p p' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hc.injective e)
    exact (cylinderDiffeomorph L).injective (Prod.ext e₂ e₁ :)
  have hρr : range ρ = range c := by
    refine subset_antisymm (range_comp_subset_range _ c) ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨(cylinderDiffeomorph L).symm (p.2, p.1), by simp [ρ]⟩
  have hρ : IsOpenEmbedding ρ := ⟨(hρc.isClosedEmbedding hρi).isEmbedding, hρr ▸ hopen⟩
  let P := (cylinderDiffeomorph L).symm (t, x)
  have hb : (𝓡∂ (2 + 1)).IsBoundaryPoint P :=
    (Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) hρ P).1
      (show (𝓡∂ (2 + 1)).IsBoundaryPoint (ρ P) by
        rw [show ρ P = W.outEnd y by simp [ρ, P, h]]
        exact (mem_boundary_iff W _).2 (.inr ⟨y, rfl⟩))
  rcases (mem_boundary_iff (BordismB.cylinder L) P).1 hb with ⟨z, hz⟩ | ⟨z, hz⟩
  · have e := congrArg (cylinderDiffeomorph L) hz
    rw [inEnd_cylinder_apply, (cylinderDiffeomorph L).apply_symm_apply] at e
    exact ht0 (congrArg Prod.fst e).symm
  · have e := congrArg (cylinderDiffeomorph L) hz
    rw [outEnd_cylinder_apply, (cylinderDiffeomorph L).apply_symm_apply] at e
    exact ht (congrArg Prod.fst e).symm

/-- The part of the outgoing end in the ball of a handle of index zero is a sphere. -/
theorem exists_homeomorph_sphere {c : L.carrier × I → W.carrier}
    {b : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → W.carrier} (hc : IsEndCylinder W c)
    (hb : Continuous b) (hbi : Injective b) (hcb : IsCompl (range c) (range b)) :
    Nonempty
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ (W.outEnd ⁻¹' range b : Set M.carrier)) := by
  have hinj : Injective W.outEnd := fun _ _ h => congrArg Prod.snd (W.injective_outCollar h)
  have hmem : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ y,
      W.outEnd y = b ⟨v, sphere_subset_closedBall v.2⟩ := fun v => by
    have hv : b ⟨v, sphere_subset_closedBall v.2⟩ ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
      refine ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).2 fun h => ?_
      have := (isInteriorPoint_ball_iff hc hb hbi hcb _).1 h
      simp at this
    rcases (mem_boundary_iff W _).1 hv with ⟨x, hx⟩ | hy
    · exact absurd ⟨(x, 0), (hc.apply_zero x).trans hx⟩
        (Set.disjoint_right.1 hcb.disjoint (mem_range_self _))
    · exact hy
  choose Y hY using hmem
  have hYc : Continuous Y :=
    (W.outEnd.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff.2
      ((hb.comp (continuous_subtype_val.subtype_mk fun v => sphere_subset_closedBall v.2)).congr
        fun v => (hY v).symm)
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → (W.outEnd ⁻¹' range b : Set M.carrier) :=
    fun v => ⟨Y v, _, (hY v).symm⟩
  have he : Bijective e := by
    refine ⟨fun v v' h => ?_, fun ⟨y, ⟨v, hv⟩⟩ => ?_⟩
    · have h' := congrArg W.outEnd (congrArg Subtype.val h)
      rw [hY, hY] at h'
      exact Subtype.ext (congrArg
        (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) (hbi h'))
    · have hn : ¬ ‖(v : EuclideanSpace ℝ (Fin 3))‖ < 1 := fun hn =>
        (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1
          ((mem_boundary_iff W _).2 (.inr ⟨y, hv.symm⟩)))
            ((isInteriorPoint_ball_iff hc hb hbi hcb v).2 hn)
      have hle := mem_closedBall_zero_iff.1 v.2
      refine ⟨⟨v, mem_sphere_zero_iff_norm.2 (le_antisymm hle (not_lt.1 hn))⟩,
        Subtype.ext (hinj ?_)⟩
      exact (hY _).trans hv
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e he)
    (hYc.subtype_mk _))⟩

/-- **The kernel of a handle of index zero.** -/
theorem IsZeroHandle.homotopic_id_of_comp_eq (hW : IsZeroHandle W)
    {u : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} {hu : M.orientation.Preserves M.orientation u}
    (h : CategoryStruct.comp (X := L) (Y := M) (Z := M) (Hom.mk W) (Hom.ofDiffeo u hu) =
      Hom.mk W) :
    (u.toHomeomorph : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier) := by
  obtain ⟨c, b, hc, hb, hbi, hcb⟩ := hW
  obtain ⟨ψ, hin, hout⟩ := exists_map_of_comm
    (f := Diffeomorph.refl (𝓡 2) L.carrier ∞) (hf := preserves_refl L) (h.trans (by
      rw [Hom.ofDiffeo_refl]; exact (Category.id_comp (X := L) (Y := M) (Hom.mk W)).symm))
  have hinj : Injective W.outEnd := fun _ _ e => congrArg Prod.snd (W.injective_outCollar e)
  have hCc : IsClosed (range c) := (isCompact_range hc.continuous).isClosed
  have hBo : IsClopen (range b) := isClopen_range_ball hc hb hcb
  have hCo : IsClopen (range c) := by
    rw [show range c = (range b)ᶜ from hcb.eq_compl]; exact hBo.compl
  -- the two parts of the outgoing end
  let C : Set M.carrier := W.outEnd ⁻¹' range c
  have hC : IsClopen C := hCo.preimage W.outEnd.continuous
  have hB : (W.outEnd ⁻¹' range b : Set M.carrier) = Cᶜ := by
    rw [← preimage_compl]; exact congrArg _ hcb.symm.eq_compl
  -- projection and top
  classical
  let τ : L.carrier → M.carrier := fun x => (exists_outEnd_eq_top hc
    (isCompact_range hb).isClosed hcb.sup_eq_top
      (disjoint_left.1 hcb.disjoint (mem_range_self (x, 1)))).choose
  have hτ : ∀ x, W.outEnd (τ x) = c (x, 1) := fun x => (exists_outEnd_eq_top hc
    (isCompact_range hb).isClosed hcb.sup_eq_top
      (disjoint_left.1 hcb.disjoint (mem_range_self (x, 1)))).choose_spec
  have hτc : Continuous τ :=
    (W.outEnd.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff.2
      ((hc.continuous.comp (continuous_id.prodMk continuous_const)).congr fun x => (hτ x).symm)
  let j : L.carrier × I ≃ₜ range c :=
    (hc.continuous.isClosedEmbedding hc.injective).isEmbedding.toHomeomorph
  have hj : ∀ p, (j p : W.carrier) = c p := fun _ => rfl
  let π : range c → L.carrier := fun w => (j.symm w).1
  have hπ : Continuous π := continuous_fst.comp j.symm.continuous
  have hψc : ∀ p, ψ (c p) ∈ range c := fun ⟨x, t⟩ => by
    have hpre : IsPreconnected (range fun s : I => ψ (c (x, s))) :=
      isPreconnected_range (ψ.continuous.comp (hc.continuous.comp
        (continuous_const.prodMk continuous_id)))
    refine hpre.subset_isClopen hCo ⟨ψ (c (x, 0)), ⟨0, rfl⟩, ?_⟩ ⟨t, rfl⟩
    rw [hc.apply_zero, hin, ← hc.apply_zero]
    exact mem_range_self _
  have htop : ∀ y (hy : y ∈ C), y = τ (π ⟨W.outEnd y, hy⟩) := fun y hy => by
    obtain ⟨⟨x, t⟩, ht⟩ := hy
    obtain rfl := eq_one_of_outEnd_eq hc hCo.2 ht.symm
    refine hinj ?_
    rw [hτ]
    refine ht.symm.trans (congrArg (fun z => c (z, 1)) ?_)
    show x = (j.symm ⟨W.outEnd y, _⟩).1
    rw [show (⟨W.outEnd y, ⟨(x, 1), ht⟩⟩ : range c) = j (x, 1) from Subtype.ext ht.symm,
      j.symm_apply_apply]
  have hu' : ∀ y ∈ C, u y ∈ C := fun y hy => by
    show W.outEnd (u y) ∈ range c
    rw [← hout y]
    obtain ⟨p, hp⟩ := hy
    exact hp ▸ hψc p
  -- the homotopy on the top of the cylinder
  let H : I → C → M.carrier := fun s y =>
    τ (π ⟨ψ (c (π ⟨W.outEnd y, y.2⟩, s)), hψc _⟩)
  have hH : Continuous fun p : I × C => H p.1 p.2 :=
    hτc.comp (hπ.comp ((ψ.continuous.comp (hc.continuous.comp
      ((hπ.comp ((W.outEnd.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
        fun p => p.2.2)).prodMk continuous_fst))).subtype_mk _))
  have hH1 : ∀ y : C, H 1 y = u y := fun y => by
    have e : W.outEnd y = c (π ⟨W.outEnd y, y.2⟩, 1) := by
      conv_lhs => rw [htop y y.2]
      exact hτ _
    refine ((htop (u y) (hu' y y.2)).trans ?_).symm
    refine congrArg (fun w => τ (π w)) (Subtype.ext ?_)
    show W.outEnd (u y) = ψ (c (π ⟨W.outEnd y, y.2⟩, 1))
    rw [← e, hout]
  have hH0 : ∀ y : C, H 0 y = y := fun y => by
    refine (congrArg τ ?_).trans (htop y y.2).symm
    show (j.symm _).1 = π _
    rw [show (⟨ψ (c (π ⟨W.outEnd y, y.2⟩, 0)), hψc _⟩ : range c) =
      j (π ⟨W.outEnd y, y.2⟩, 0) from Subtype.ext (by
        show ψ _ = c _; rw [hc.apply_zero, hin]; rfl), j.symm_apply_apply]
  have hHC : ∀ (s : I) (y : C), H s y ∈ C := fun s y => by
    show W.outEnd (τ _) ∈ range c
    rw [hτ]; exact mem_range_self _
  -- the sphere of the ball is kept
  obtain ⟨e⟩ := exists_homeomorph_sphere hc hb hbi hcb
  rw [hB] at e
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.carrier
  have hout' : ∀ y, y ∉ C → u y ∉ C := fun y hy huy => by
    obtain ⟨z, hz⟩ : u y ∈ u '' (connectedComponent (u y)) := by
      have hpath : u (u y) ∈ connectedComponent (u y) := by
        have hp : IsPreconnected (range fun s => H s ⟨u y, huy⟩) :=
          isPreconnected_range (hH.comp (continuous_id.prodMk continuous_const))
        exact hp.subset_connectedComponent ⟨0, hH0 _⟩ ⟨1, hH1 _⟩
      have e' : u '' connectedComponent (u y) = connectedComponent (u (u y)) :=
        subset_antisymm (u.toHomeomorph.continuous.image_connectedComponent_subset _) fun z hz => by
          obtain ⟨z', rfl⟩ := u.toHomeomorph.surjective z
          refine ⟨z', ?_, rfl⟩
          have := u.symm.toHomeomorph.continuous.image_connectedComponent_subset (u (u y))
            (mem_image_of_mem _ hz)
          simpa using this
      rw [e', ← connectedComponent_eq hpath]
      exact mem_connectedComponent
    obtain rfl := u.injective hz.2
    exact hy (hC.connectedComponent_subset huy hz.1)
  let O : TopologicalSpace.Opens M.carrier := ⟨Cᶜ, hC.compl.2⟩
  let S := M.restrictOpens O hC.compl.1
  let uS : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier :=
    { toEquiv := u.toEquiv.subtypeEquiv fun y => ⟨hout' y, fun hy h => hy (hu' y h)⟩
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff O _).1
        (u.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff O _).1
        (u.symm.contMDiff.comp contMDiff_subtype_val) }
  have huS : S.orientation.Preserves S.orientation uS := by
    have h1 : S.orientation.Preserves M.orientation (Subtype.val ∘ uS) :=
      hu.comp (g := (Subtype.val : O → M.carrier))
        (M.orientation.restrictOpens_preserves O) (u.mdifferentiable (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
    exact fun y => Manifold.Orientation.PreservesAt.of_comp_left
      (M.orientation.restrictOpens_preserves O (uS y)) (h1 y)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (uS.mdifferentiable (by simp) y)
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace S.carrier := e.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨K⟩ := (homotopic_id_of_simplyConnected uS huS).symm
  -- the two homotopies together
  let G : I × M.carrier → M.carrier := fun p =>
    if hp : p.2 ∈ C then H p.1 ⟨p.2, hp⟩ else (K (p.1, ⟨p.2, hp⟩)).1
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ C
    · refine (((hC.2.preimage continuous_snd).isOpenEmbedding_subtypeVal).continuousAt_iff
        (x := (⟨p, hp⟩ : {q : I × M.carrier // q.2 ∈ C}))).1 ?_
      refine (hH.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk
          fun q : {q : I × M.carrier // q.2 ∈ C} => q.2))).continuousAt.congr
        (.of_forall fun q => ?_)
      show H _ _ = G q.1
      simp only [G]
      rw [dif_pos (show q.1.2 ∈ C from q.2)]
    · refine (((hC.compl.2.preimage continuous_snd).isOpenEmbedding_subtypeVal).continuousAt_iff
        (x := (⟨p, hp⟩ : {q : I × M.carrier // q.2 ∈ Cᶜ}))).1 ?_
      refine (continuous_subtype_val.comp (K.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk
            fun q : {q : I × M.carrier // q.2 ∈ Cᶜ} => q.2)))).continuousAt.congr
        (.of_forall fun q => ?_)
      show (K _).1 = G q.1
      simp only [G]
      rw [dif_neg (show q.1.2 ∉ C from q.2)]
      rfl
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨G, hG⟩, fun y => ?_, fun y => ?_⟩⟩
  · show G (0, y) = y
    by_cases hy : y ∈ C
    · exact (dif_pos hy).trans (hH0 _)
    · exact (dif_neg hy).trans (congrArg Subtype.val (K.apply_zero _))
  · show G (1, y) = u y
    by_cases hy : y ∈ C
    · exact (dif_pos hy).trans (hH1 _)
    · exact (dif_neg hy).trans (congrArg Subtype.val (K.apply_one _))

end Handle

namespace Surgery

variable {x : L ⟶ M} {u : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier}
  {hu : M.orientation.Preserves M.orientation u}

/-- **The kernel of a birth.** -/
theorem IsBirth.homotopic_id_of_comp_eq (hx : IsBirth x) (h : x ≫ Hom.ofDiffeo u hu = x) :
    (u.toHomeomorph : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier) := by
  obtain ⟨W, rfl, hW⟩ := hx
  exact hW.homotopic_id_of_comp_eq h

/-- **The kernel of a death.** -/
theorem IsBirth.homotopic_id_of_reverse_comp_eq {y : M ⟶ L}
    (hy : IsBirth (Hom.reverse y : L ⟶ M))
    (h : CategoryStruct.comp (X := M) (Y := M) (Z := L) (Hom.ofDiffeo u hu) y = y) :
    (u.toHomeomorph : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier) := by
  have h' := congrArg (fun z : M ⟶ L => (Hom.reverse z : L ⟶ M)) h
  simp only [Hom.reverse_comp_eq, Hom.reverse_ofDiffeo] at h'
  have := ((ContinuousMap.Homotopic.refl (u.toHomeomorph : C(M.carrier, M.carrier))).comp
    (hy.homotopic_id_of_comp_eq h')).symm
  convert this using 1 <;> ext z <;> simp

end Surgery

end BordismPresentation
