/-
The top terms of quantum traces of normal links.
-/
import Canon.Bridge.Proofs.Export.Skein.DualImage
import Canon.Bridge.Proofs.Export.Skein.MarkedHom
import Canon.Bridge.Proofs.Export.Skein.MarkedTraceTops
import Canon.Bridge.Proofs.Export.Skein.NormalDiagram
import Canon.Bridge.Proofs.Export.Skein.NormalLinkTangle
import Canon.Bridge.Proofs.Export.Skein.NormalTransverse
import Canon.Bridge.Proofs.Export.Skein.SmallModel
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Export.Skein.NormalLinkTraceTop.Statements
import Canon.Lemmas.Export.Skein.HoledSurface
import Canon.Lemmas.Export.Skein.MarkedPush
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Skein.ChekhovFock
import Canon.Skein.MarkedStackingProduct

/-!
# Proof of the top terms of quantum traces of normal links

The punctured surface is the complement of the marked points of a small model.  Replacing each
inner puncture by a circle without marks gives a compact surface whose links with ends over the
points on the boundary edges are those of the punctured surface and are tangles of the model.
The quantum trace of the tangle of a normal link, separated over the shared points, has the
numbers of crossings as top exponent, with coefficient one where no point is shared.

## Main results

* `Export.exists_markedTrace_normalLink_top_proved`.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Export

/-- A curve into an open part is differentiable with its image in the whole. -/
theorem mdifferentiableAt_of_subtype_val {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {U : TopologicalSpace.Opens M} {γ : ℝ → U} {t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (Subtype.val ∘ γ) t) :
    MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ t := by
  rw [mdifferentiableAt_iff] at h ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.1, h.2⟩

/-- The value of an element on its coordinates in the Weyl ordered monomials. -/
theorem eq_sum_repr_monomial {F E : Type*} [Fintype F] [Finite E] {R : Type*} [CommRing R]
    (w : Rˣ) (side : F → Fin 3 → E) (x : Skein.ChekhovFock R w side) :
    x = ((Skein.QuantumTorus.basis w (Surface.edgeForm side)).repr x).sum
      fun y z => z • Skein.ChekhovFock.monomial w side y := by
  refine ((Skein.QuantumTorus.basis w (Surface.edgeForm side)).linearCombination_repr x).symm.trans
    ?_
  rw [Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun y _ => by
    rw [Skein.ChekhovFock.monomial_eq_e, Skein.QuantumTorus.basis_apply]

/-- The quantum trace of the punctured surface exists, with the crossing numbers of a normal link
as the top exponent of its value, as `Export.exists_markedTrace_normalLink_top` states.

Route: `exists_smallTriangulation` gives a small model, in which `exists_holedSurface` puts an
unmarked circle in place of each inner puncture, so the trace is built on a compact surface and
not on the punctured one.  `exists_markedPush`, `exists_markedSkeinHom` and
`exists_linkTransferHom_exact` carry the skein module to that of the model, where
`exists_markedTraceTops` gives the trace with its top exponents.  A normal link becomes a
transverse tangle (`exists_normalTangle`), isotopic to one in diagram position with as many
crossings on each edge (`exists_normalDiagram`). Its top coefficient is a power of the parameter,
the zeroth one if each boundary edge is crossed at most once, since then the pairs of ends on the
two sides of each edge count oppositely. -/
theorem exists_markedTrace_normalLink_top_proved {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (U : TopologicalSpace.Opens S) (hU : (U : Set S)ᶜ.Finite)
    (o : Manifold.Orientation (𝓡∂ 2) U) (B : Set U) (hB : B ⊆ (𝓡∂ 2).boundary U)
    {F E : Type*} [Fintype F] [Fintype E] (Δ : Surface.IdealTriangulation U F E)
    (hΔ : Δ.IsSmooth (𝓡∂ 2) o) (hear : ∀ f, Function.Injective (Δ.side f))
    (hmark : ∀ e, Δ.IsBoundaryEdge e → ∃! b, b ∈ B ∧ b ∈ Δ.edgeSet e)
    {R K : Type*} [CommRing R] [Field K] (A : Rˣ) (w : Kˣ) (φ : R →+* K)
    (hw : w ^ (-2 : ℤ) = Units.map (φ : R →* K) A) :
    ∃ tr : Skein.MarkedSkeinModule o B R A →+* Skein.ChekhovFock K w Δ.side,
      (∀ (r : R) (x : Skein.MarkedSkeinModule o B R A), tr (r • x) = φ r • tr x) ∧
      (∀ x y : Skein.MarkedSkeinModule o B R A,
        tr (Skein.MarkedSkeinModule.stackingProduct o B R A x y) = tr x * tr y) ∧
      ∀ (L : {L : Set (U × ℝ) // Skein.IsMarkedLink (𝓡∂ 2) B L}) (n : E → ℕ),
        IsNormalLink Δ L n →
        ∃ r : (E → ℤ) →₀ K,
          tr (Submodule.Quotient.mk (Finsupp.single
            (@Quot.mk {L : Set (U × ℝ) // Skein.IsMarkedLink (𝓡∂ 2) B L} _ L :
              Skein.MarkedLinkClass (𝓡∂ 2) B) (1 : R))) =
            r.sum (fun y z => z • Skein.ChekhovFock.monomial w Δ.side y) ∧
          (∃ z : ℤ, r (fun e => (n e : ℤ)) = ((w ^ z : Kˣ) : K)) ∧
          ((∀ e, Δ.IsBoundaryEdge e → n e ≤ 1) → r (fun e => (n e : ℤ)) = 1) ∧
          ∀ y, r y ≠ 0 → ∀ e, y e ≤ n e := by
  classical
  obtain ⟨M, ψ, Δ₀, T, eE, eF, hψo, hψf, hψe, hside, hTface, hTinner⟩ :=
    exists_smallTriangulation U hU o Δ hΔ
  set oM := Manifold.Orientation.ofOther M.orientation
  -- the inner marks, and the surface with circles in their place
  set P : Set M.carrier := {x | x ∈ M.marked ∧ x ∉ M.boundary}
  have hP : P.Finite := M.marked.finite_toSet.subset fun _ h => h.1
  set W : TopologicalSpace.Opens M.carrier := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  obtain ⟨F', _, _, _, _, _, _, oF, j, hjo, hjs, hjl, hjp, hjb, hjrim⟩ :=
    exists_holedSurface oM hP (fun x hx => hx.2) W rfl
  -- the punctured surface in it
  let ι : U → W := fun x => ⟨(ψ.symm x : M.carrier), fun h => (ψ.symm x).2 h.1⟩
  let J : U → F' := fun x => j (ι x)
  let G : U → M.carrier := fun x => (ψ.symm x : M.carrier)
  have hGs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G :=
    (contMDiff_subtype_val (U := M.punctured)).comp ψ.symm.contMDiff
  have hι : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ι := (ContMDiff.subtypeVal_comp_iff W ι).1 hGs
  have hGinj : Injective G := fun x y h => ψ.symm.injective (Subtype.ext h)
  have hGo : o.Preserves oM G := fun x =>
    Manifold.Orientation.PreservesAt.comp (g := (Subtype.val : M.punctured → M.carrier))
      (oM.restrictOpens_preserves M.punctured _) (hψo.diffeomorph_symm x)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (ψ.symm.contMDiff.mdifferentiableAt (by simp))
  have hιo : o.Preserves (oM.restrictOpens W) ι := fun x =>
    Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : W → M.carrier))
      (oM.restrictOpens_preserves W _) (hGo x)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hι.mdifferentiableAt (by simp))
  have hJs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ J := hjs.comp hι
  have hJo : o.Preserves oF J := fun x =>
    Manifold.Orientation.PreservesAt.comp (g := j) (hjp _) (hιo x)
      (hjs.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
  have hJinj : Injective J := fun x y h =>
    hGinj (show ((ι x : W) : M.carrier) = ι y from congrArg Subtype.val (hjo.injective h))
  have hGbd : ∀ x, G x ∈ M.boundary ↔ x ∈ (𝓡∂ 2).boundary U := fun x => by
    refine (Canon.MarkedSurface.isBoundaryPoint_punctured_iff (x := ψ.symm x)).symm.trans ?_
    exact Set.ext_iff.1 (ψ.symm.isLocalDiffeomorph.preimage_boundary (by simp)) x
  have hJbd : ∀ x, J x ∈ (𝓡∂ 2).boundary F' ↔ x ∈ (𝓡∂ 2).boundary U := fun x =>
    (hjb _).trans (hGbd x)
  -- the marks on the boundary
  have hfin : ((Subtype.val : W → M.carrier) ⁻¹' M.marked).Finite :=
    M.marked.finite_toSet.preimage Subtype.val_injective.injOn
  let M' : Canon.MarkedSurface :=
    { carrier := F', orientation := oF.toOther, marked := (hfin.image j).toFinset }
  have hQ : ∀ y : F', y ∈ M'.marked ↔ ∃ x : W, (x : M.carrier) ∈ M.marked ∧ j x = y := fun y =>
    Set.Finite.mem_toFinset _
  have hQJ : ∀ y ∈ M'.marked, y ∉ range J := fun y hy hy' => by
    obtain ⟨x, hx, rfl⟩ := (hQ y).1 hy
    obtain ⟨u, hu⟩ := hy'
    exact (ψ.symm u).2 ((congrArg Subtype.val (hjo.injective hu)).symm ▸ hx)
  have hB' : IsDual M' (J '' B) := by
    refine isDual_image Δ hB hmark ?_ hJbd (fun y hy => ⟨?_, hQJ y hy⟩)
      fun y hy hyJ hym z hz => ?_
    · have hGe : Topology.IsEmbedding G :=
        (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ M.punctured)).comp
          ψ.symm.toHomeomorph.isEmbedding
      exact hjo.isEmbedding.comp (Topology.IsEmbedding.of_comp hι.continuous
        (continuous_subtype_val (p := fun x => x ∈ W)) hGe)
    · obtain ⟨x, hx, rfl⟩ := (hQ y).1 hy
      exact (hjb x).2 (by_contra fun h => x.2 ⟨hx, h⟩)
    · have hyj : y ∉ range j := by
        rintro ⟨x, rfl⟩
        refine hyJ ⟨ψ ⟨x, fun h => hym ((hQ _).2 ⟨x, h, rfl⟩)⟩, congrArg j (Subtype.ext ?_)⟩
        show (ψ.symm (ψ _) : M.carrier) = _
        rw [ψ.symm_apply_apply]
      refine ⟨fun ⟨u, hu⟩ => disjoint_left.1 (hjrim y hyj).2 hz ⟨ι u, hu⟩, fun h => ?_⟩
      obtain ⟨x, -, hx⟩ := (hQ z).1 h
      exact disjoint_left.1 (hjrim y hyj).2 hz ⟨x, hx⟩
  -- the filling of the circles
  set V : TopologicalSpace.Opens M'.carrier := ⟨range j, hjo.isOpen_range⟩
  let r : W → V := fun x => ⟨j x, mem_range_self x⟩
  have hr : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ r := fun x =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val V (r x)) (hjl x)
      (hjs.continuous.subtype_mk _).continuousAt
  let e : W ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ V := hr.diffeomorphOfBijective
    ⟨fun x y h => hjo.injective (congrArg Subtype.val h),
      fun y => ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩⟩
  have he : (oM.restrictOpens W).Preserves (oF.restrictOpens V) e := fun x =>
    Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : V → M'.carrier))
      (oF.restrictOpens_preserves V _) (hjp x)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (e.contMDiff.mdifferentiableAt (by simp))
  have hej : ∀ x, (e x : M'.carrier) = j x := fun x => rfl
  let L₀ : Canon.MarkedSurface.LinkTransfer M' M :=
    { source := V
      target := W
      toDiffeomorph := e.symm
      isOrientationPreserving := by
        have h := (Manifold.Orientation.preserves_toOther_iff _ _ e.symm).2 he.diffeomorph_symm
        rw [Manifold.Orientation.toOther_restrictOpens,
          Manifold.Orientation.toOther_restrictOpens] at h
        exact h
      marked_iff := fun y => by
        obtain ⟨x, rfl⟩ : ∃ x, e x = y := ⟨e.symm y, e.apply_symm_apply y⟩
        rw [e.symm_apply_apply, hej, hQ]
        exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨x', h, e'⟩ => hjo.injective e' ▸ h⟩
      carriesLinks_source := fun y hy =>
        .inr ⟨(hjrim y hy).1, fun z hz => disjoint_left.1 (hjrim y hy).2 hz⟩
      carriesLinks_target := fun x hx => .inl (not_not.1 hx) }
  have hall : ∀ α, M'.IsLink α → M'.IsLinkIn L₀.source α := fun α hα =>
    L₀.carriesLinks_source.isLinkIn (fun b hb _ => by
      obtain ⟨x, -, rfl⟩ := (hQ b).1 hb
      exact mem_range_self x) hα
  -- the homomorphism
  have hJB : ∀ x, J x ∈ J '' B ↔ x ∈ B := fun x => hJinj.mem_set_image
  obtain ⟨push, hpush⟩ := exists_markedPush (B := B) hJs hJinj hJo hJbd hJB R A
  obtain ⟨Ψ, hΨ⟩ := exists_markedSkeinHom hB' oF rfl R A
  obtain ⟨Θ, hΘ⟩ := exists_linkTransferHom_exact L₀ R A hall
  obtain ⟨f, hf, hftop⟩ := exists_markedTraceTops T eE eF hside w A φ hw
  refine ⟨f.comp ((Θ.comp (Ψ.comp push)).toRingHom), fun r x => ?_, fun x y => ?_,
    fun L n hn => ?_⟩
  · show f (Θ (Ψ (push (r • x)))) = φ r • f (Θ (Ψ (push x)))
    rw [map_smul, map_smul, map_smul, hf]
  · have hsp : ∀ x y : Skein.MarkedSkeinModule o B R A,
        Skein.MarkedSkeinModule.stackingProduct o B R A x y = x * y := fun x y =>
      LinearMap.congr_fun₂ ((Skein.MarkedSkeinModule.existsUnique_bilinear_stacked o B R A).unique
        (y₁ := Skein.MarkedSkeinModule.stackingProduct o B R A)
        (y₂ := LinearMap.mk₂ R (fun x y => x * y) (fun x x' y => add_mul x x' y)
          (fun r x y => smul_mul_assoc r x y) (fun x y y' => mul_add x y y')
          (fun r x y => mul_smul_comm r x y))
        (Skein.MarkedSkeinModule.existsUnique_bilinear_stacked o B R A).exists.choose_spec
        fun L₁ L₂ M hM => (Skein.MarkedSkeinModule.mk_mul_mk o R A L₁ L₂).trans
          (congrArg _ (Subtype.ext
            ((Skein.MarkedSkeinModule.stack_coe_eq_union B L₁ L₂).trans hM.symm)))) x y
    rw [hsp, map_mul]
  set L' : Skein.MarkedLink (𝓡∂ 2) (J '' B) := ⟨Prod.map J (id : ℝ → ℝ) '' L.1,
    L.2.map hJs hJinj (Skein.injective_mfderiv_of_preserves hJo) hJbd hJB⟩
  have hG : ∀ x (h : J x ∈ L₀.source), (L₀.toDiffeomorph ⟨J x, h⟩ : M.carrier) = G x := by
    intro x h
    show (e.symm ⟨J x, h⟩ : M.carrier) = _
    rw [show (⟨J x, h⟩ : V) = e (ι x) from Subtype.ext (hej (ι x)).symm, e.symm_apply_apply]
  obtain ⟨β, hβ, hcls, hsep, htan, hloop, hback, hcount⟩ :=
    exists_normalTangle hB' L₀ hall hJs hJinj (Skein.injective_mfderiv_of_preserves hJo) hJbd hJB
      hB hG hGs hGinj (Skein.injective_mfderiv_of_preserves hGo) hGbd Δ hn (L' := L') rfl
  set α := transferExact L₀ β (hall β hβ)
  have hval : Θ (Ψ (push (Skein.MarkedSkeinModule.mk o R A L))) =
      Canon.MarkedSurface.MarkedSkeinAlgebra.mk R A α
        (isLinkIn_transferExact L₀ (hall β hβ)).1 := by
    rw [hpush L L' rfl, hΨ, ← hΘ β hβ]
    refine congrArg Θ ?_
    show RingQuot.mkAlgHom R _ (MonoidAlgebra.single (classEquiv hB' _) 1) = _
    rw [hcls]
    rfl
  -- the edges in the two pictures
  have hinner : ∀ i, (T.edge i).inner = G '' Δ.edgeSet (eE i) := fun i => by
    rw [hTinner, hψe]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ψ y, hy, congrArg Subtype.val (ψ.symm_apply_apply y)⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨ψ.symm u, show ψ (ψ.symm u) ∈ _ from (ψ.apply_symm_apply u).symm ▸ hu, rfl⟩
  have hinj : ∀ i, Injective (T.side i) := fun i k l h =>
    hear (eF i) (by rw [← hside, ← hside, h])
  have htr : T.IsTransverseTangle α.toTangle := by
    refine isTransverseTangle_of_forall_not_tangent T _ fun c t ht i _ hm => ?_
    rintro ⟨γ, h0, hγ, hd, hv⟩
    rw [hinner] at hm
    simp only [hinner] at hγ
    choose γ' hγ' hGγ using hγ
    refine htan c t ht _ hm ⟨γ, h0, fun u => ⟨γ' u, hγ' u, hGγ u⟩,
      ⟨γ', funext hGγ, ?_⟩, hv⟩
    have hy : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => ψ.symm (γ' u)) 0 :=
      mdifferentiableAt_of_subtype_val (by rwa [show Subtype.val ∘ (fun u => ψ.symm (γ' u)) = γ
        from funext hGγ])
    have := (ψ.contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp 0 hy
    rwa [show ψ ∘ (fun u => ψ.symm (γ' u)) = γ' from
      funext fun u => ψ.apply_symm_apply _] at this
  have hnb : ∀ c a b p z, ¬T.IsBackPiece α.toTangle c a b p z := by
    refine not_isBackPiece_of_forall_ne Δ₀ T eF hTface _
      fun g c u v η k l huv hsub hη hpos hface hk hl hkl => ?_
    subst hkl
    refine hback g c u v η k huv hsub hη hpos (fun τ => ?_) hk hl
    rw [← hface τ, ← hψf]
    exact congrArg Subtype.val (ψ.symm_apply_apply _)
  have hloop' : ∀ l, ∃ t, α.toTangle.strandShadow (.inl l) t ∈ T.skeleton := fun l => by
    obtain ⟨t, e', he'⟩ := hloop l
    refine ⟨t, .inr (mem_iUnion.2 ⟨eE.symm e', ?_⟩)⟩
    rw [hinner, eE.apply_symm_apply]
    exact he'
  obtain ⟨α', hiso, hemb, htr', hloop'', hnb', hcross⟩ :=
    exists_normalDiagram T hinj α hsep htr hloop' hnb
  have hα : M.IsLink α := (isLinkIn_transferExact L₀ (hall β hβ)).1
  have hα' : M.IsLink α' := hα.of_isIsotopic hiso
  obtain ⟨⟨z, hz⟩, hz₁, hle⟩ := hftop α' hα' hemb htr' hloop'' hnb'
  have hn' : (fun e' => (T.crossingCount α'.toTangle (eE.symm e') : ℤ)) =
      fun e' => (n e' : ℤ) := by
    funext e'
    rw [hcross, hinner, eE.apply_symm_apply, Set.ncard_def]
    congr 1
    refine (congrArg ENat.toNat ?_).trans (ENat.toNat_natCast (n e'))
    rw [hcount e']
    congr 1
    ext ⟨c, t⟩
    rcases c with i | i
    · exact ⟨fun h => ⟨mem_univ _, fun _ => ⟨h.1.2, h.1.1⟩, h.2⟩,
        fun h => ⟨⟨(h.2.1 rfl).2, (h.2.1 rfl).1⟩, h.2.2⟩⟩
    · exact ⟨fun h => ⟨h.1, fun h' => Bool.noConfusion (h' : false = true), h.2⟩,
        fun h => ⟨h.1, h.2.2⟩⟩
  refine ⟨_, eq_sum_repr_monomial w Δ.side _, ⟨z, ?_⟩, fun hone => ?_, fun y hy e' => ?_⟩
  · show (Skein.QuantumTorus.basis w (Surface.edgeForm Δ.side)).repr
      (f (Θ (Ψ (push (Skein.MarkedSkeinModule.mk o R A L))))) _ = _
    rw [hval, Canon.MarkedSurface.MarkedSkeinAlgebra.mk_eq_of_isIsotopic hα hα' hiso, ← hn']
    exact hz
  · show (Skein.QuantumTorus.basis w (Surface.edgeForm Δ.side)).repr
      (f (Θ (Ψ (push (Skein.MarkedSkeinModule.mk o R A L))))) _ = _
    rw [hval, Canon.MarkedSurface.MarkedSkeinAlgebra.mk_eq_of_isIsotopic hα hα' hiso, ← hn']
    refine hz₁ fun i hi => ?_
    obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 hi
    have hb : Δ.IsBoundaryEdge (eE i) := by
      refine ⟨(eF p.1, p.2), ?_, fun q hq => ?_⟩
      · show Δ.side (eF p.1) p.2 = eE i
        rw [← hside]
        exact congrArg eE (hp.superset (mem_singleton p))
      · have hq' : T.side (eF.symm q.1) q.2 = i :=
          eE.injective (by rw [hside, eF.apply_symm_apply]; exact hq)
        have hqp : (eF.symm q.1, q.2) = p := hp.subset hq'
        subst hqp
        simp
    exact (congrFun hn' (eE i)).trans_le (by exact_mod_cast hone _ hb)
  · change (Skein.QuantumTorus.basis w (Surface.edgeForm Δ.side)).repr
      (f (Θ (Ψ (push (Skein.MarkedSkeinModule.mk o R A L))))) y ≠ 0 at hy
    rw [hval, Canon.MarkedSurface.MarkedSkeinAlgebra.mk_eq_of_isIsotopic hα hα' hiso] at hy
    exact (hle y hy e').trans_eq (congrFun hn' e')

end Export

end
