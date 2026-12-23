/-
The homeomorphisms of a compact surface isotopic to the identity are the connected component of the
identity.
-/
import Canon.Lemmas.Checks.IsotopyComponents
import Canon.Lemmas.Checks.Surface.Proofs.BorderedSmoothing
import Canon.Lemmas.Manifold.GermInDisc
import Canon.Lemmas.Surface.MarkedIsotopy.CentredFamilies
import Canon.Lemmas.Surface.MarkedIsotopy.DiscFamilies
import Canon.Lemmas.Surface.MarkedIsotopy.Proofs.Homotopy
import Canon.Lemmas.Surface.NearIdentity

/-!
# The identity component of the homeomorphisms of a surface

Paris divides the group `Homeo⁺ (Σ, P)` of a compact surface with finitely many marked points by the
connected component of the identity.  The mapping class group of the library divides it by the
homeomorphisms isotopic to the identity.  These are the same.

Route: a homeomorphism near the identity is joined to it by short segments in charts, through maps
that fix the boundary and the marked points and keep their complement
(`Surface.eventually_joinedIn_id`).  It is isotopic to a diffeomorphism, and this to one that is the
identity near the marked points.  Turns of the discs about them make the paths of the points nearby
null-homotopic, so that `Surface.exists_mem_isotopyGroup_of_homotopy` gives an isotopy.

## Main results

* `Checks.HomeoComponents.isotopicThrough_one_of_joinedIn`: homotopic homeomorphisms are isotopic.
* `Surface.HomeoMod.exists_equiv_homeoComponents`: mapping classes are connected components.
-/

open Set Filter Function Topology Manifold Surface
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace Checks.HomeoComponents

open Homeomorph (IsotopicThrough)
open StatementNotions.OpenModuli (member)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S}

/-- The maps of a surface that fix the boundary and the marked points and keep their complement. -/
abbrev fixingMaps (P : Set S) : Set C(S, S) :=
  {f | (∀ p ∈ P, f p = p) ∧ (∀ x ∉ P, f x ∉ P) ∧ ∀ x ∈ (𝓡∂ 2).boundary S, f x = x}

omit [CompactSpace S] in
/-- An isotopy of homeomorphisms that permute finitely many marked points fixes them if its start
does. -/
theorem joinedIn_of_isotopicThrough (hP : P.Finite) {f g : S ≃ₜ S}
    (h : IsotopicThrough (homeoGroup o P) f g) (hf : ∀ p ∈ P, f p = p) :
    JoinedIn (fixingMaps P) (f : C(S, S)) (g : C(S, S)) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose k hk hkF using hF
  have hfix : ∀ t, ∀ p ∈ P, F (t, p) = p := fun t p hp => by
    have hmem : ∀ s, F (s, p) ∈ P := fun s => by
      rw [← hkF s p]
      exact (hk s).2.2.subset (mem_image_of_mem _ hp)
    have hc : Continuous fun s : I => F (s, p) := by fun_prop
    exact (isPreconnected_univ.constant_of_mapsTo hP.isDiscrete hc.continuousOn (fun s _ => hmem s)
      (mem_univ t) (mem_univ 0)).trans ((h0 p).trans (hf p hp))
  refine ⟨⟨⟨fun t => F.curry t, F.curry.continuous⟩, ContinuousMap.ext h0, ContinuousMap.ext h1⟩,
    fun t => ⟨hfix t, fun x hx hx' => hx ?_, fun x hx => ?_⟩⟩
  · have h2 : k t x ∈ P := (hkF t x).symm ▸ hx'
    rw [← (hk t).2.2] at h2
    exact (k t).injective.mem_set_image.1 h2
  · exact (hkF t x).symm.trans ((hk t).2.1 x hx)

omit [CompactSpace S] in
/-- An isotopy from the identity that fixes the boundary and the marked points runs through
orientation-preserving homeomorphisms. -/
theorem isotopicThrough_one_of_fixing_isotopy {F : I → S ≃ₜ S}
    (hF : Continuous fun w : I × S => F w.1 w.2) (h0 : ∀ x, F 0 x = x)
    (hb : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, F t x = x) (hP : ∀ t, ∀ p ∈ P, F t p = p) :
    IsotopicThrough (homeoGroup o P) (F 1) 1 := by
  have hmem : ∀ t, F t ∈ homeoGroup o P := fun t =>
    have h := mem_homeoGroup_of_isotopy (o := o) hF (Homeomorph.ext h0) hb t
    ⟨h.1, h.2.1, by
      show F t '' P = P
      conv_rhs => rw [← image_id P]
      exact image_congr (hP t)⟩
  exact IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun w => F w.1 w.2, hF⟩, h0, fun _ => rfl, fun t => ⟨F t, hmem t, fun _ => rfl⟩⟩)

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The discs about the marked points contain no boundary points. -/
theorem notMem_range_of_mem_boundary {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : V → S} (he : IsLocalDiffeomorph 𝓘(ℝ, V) (𝓡∂ 2) ∞ e) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) : x ∉ range e := by
  rintro ⟨z, rfl⟩
  have h := (Set.ext_iff.1 (IsLocalDiffeomorph.preimage_boundary (by simp) he) z).1 hx
  rwa [ModelWithCorners.Boundaryless.boundary_eq_empty] at h

omit [CompactSpace S] in
/-- **A diffeomorphism that fixes the marked points is isotopic to one that is the identity near
them.** -/
theorem exists_isotopic_eq_id_near (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S)
    {d : S ≃ₜ S} (hd : d ∈ diffeoGroup o P) (hdP : ∀ p ∈ P, d p = p) :
    ∃ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, IsotopicThrough (homeoGroup o P) d φ.toHomeomorph ∧
      ∀ p ∈ P, ∀ᶠ x in 𝓝 p, φ x = x := by
  have := hP.to_subtype
  obtain ⟨e, he, hei, he0, -, hed⟩ := exists_discs_interior hP hPi (U := univ)
    fun _ _ => univ_mem
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let q (p : P) : EuclideanSpace ℝ (Fin 2) → S := e p ∘ L
  have hq : ∀ p, IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (q p) := fun p z =>
    (L.toDiffeomorph.isLocalDiffeomorph z).comp _ _ (he p (L z))
  have hq0 : ∀ p, q p 0 = p := fun p => (congrArg (e p) (map_zero L)).trans (he0 p)
  have hqi : ∀ p, Injective (q p) := fun p => (hei p).comp L.injective
  have hqd : Pairwise fun p p' => Disjoint (range (q p)) (range (q p')) := fun p p' h =>
    (hed h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  choose Φ C hC hΦC hΦ using fun p : P => exists_diffeomorph_eventually_eq (o := o) (hq p) (hqi p)
    (contMDiff_of_mem_diffeoGroup hd) (hd.1.1.2.2 _) (by rw [hq0]; exact hdP p p.2)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ p z, R ≤ ‖z‖ → Φ p z = z := by
    choose r hr using fun p => (hC p).isBounded.subset_ball 0
    obtain ⟨R, hR⟩ := (finite_range r).bddAbove
    exact ⟨R, fun p z hz => hΦC p z fun h =>
      (mem_ball_zero_iff.1 (hr p h)).not_ge ((hR ⟨p, rfl⟩).trans hz)⟩
  have hΦ0 : ∀ p, Φ p 0 = 0 := fun p => hqi p ((hΦ p).self_of_nhds.trans (by
    rw [hq0]
    exact hdP p p.2))
  choose g hg hg0 hg1 hgz hgR using fun p : P =>
    exists_isotopy_fixing_centre (Φ p).toHomeomorph (hR p) (hΦ0 p)
  have hg1' : ∀ p, g p 1 = (Φ p).toHomeomorph := fun p => Homeomorph.ext (hg1 p)
  obtain ⟨G, hG, hGe, hGoff, hGs, hGs'⟩ := exists_isotopy_of_discs hq hqi hqd hg (R := R) hgR
    (fun p => by rw [hg1']; exact (Φ p).contMDiff.contDiff)
    (fun p => by rw [hg1']; exact (Φ p).symm.contMDiff.contDiff)
  have hGid : ∀ t x, (∀ p z, q p z = x → g p t z = z) → G t x = x := fun t x hx => by
    by_cases h : ∀ p, x ∉ range (q p)
    · exact hGoff t x h
    · push Not at h
      obtain ⟨p, z, rfl⟩ := h
      rw [hGe, hx p z rfl]
  have hG1 : IsotopicThrough (homeoGroup o P) (G 1) 1 := isotopicThrough_one_of_fixing_isotopy hG
    (fun x => hGid 0 x fun p z _ => hg0 p z)
    (fun t x hx => hGoff t x fun p => notMem_range_of_mem_boundary (hq p) hx)
    fun t p hp => by
      have h := hGe t ⟨p, hp⟩ 0
      rwa [hgz, hq0] at h
  refine ⟨{ toEquiv := ((G 1)⁻¹ * d).toEquiv
            contMDiff_toFun := hGs'.comp (contMDiff_of_mem_diffeoGroup hd)
            contMDiff_invFun := (contMDiff_symm_of_mem_diffeoGroup hd).comp hGs }, ?_,
    fun p hp => ?_⟩
  · have h := (hG1.inv.mul (.refl (diffeoGroup_le_homeoGroup P hd))).symm
    rwa [inv_one, one_mul] at h
  · have h : ∀ᶠ x in map (q ⟨p, hp⟩) (𝓝 0), (G 1).symm (d x) = x :=
      eventually_map.2 ((hΦ ⟨p, hp⟩).mono fun z hz => by
        rw [Homeomorph.symm_apply_eq, hGe, hg1, ← hz]
        rfl)
    have h' := h.filter_mono ((hq ⟨p, hp⟩).isOpenMap.nhds_le 0)
    rwa [hq0] at h'

/-- **From homotopies to isotopies, near the identity at the marked points.**  A diffeomorphism that
is the identity near the marked points is isotopic to the identity if a homotopy through maps that
fix the boundary and the marked points and keep their complement joins them. -/
theorem isotopicThrough_one_of_eventually_eq (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hφ : ∀ p ∈ P, ∀ᶠ x in 𝓝 p, φ x = x)
    (hF : JoinedIn (fixingMaps P) (ContinuousMap.id S) (φ.toHomeomorph : C(S, S))) :
    IsotopicThrough (homeoGroup o P) φ.toHomeomorph 1 := by
  have := hP.to_subtype
  obtain ⟨γ, hγ⟩ := hF
  let F (w : I × S) : S := γ w.1 w.2
  have hFc : Continuous F := by fun_prop
  have h0 : ∀ x, F (0, x) = x := fun x => congrArg (fun f : C(S, S) => f x) γ.source
  have h1 : ∀ x, F (1, x) = φ x := fun x => congrArg (fun f : C(S, S) => f x) γ.target
  obtain ⟨e, he, hei, he0, -, hed⟩ := exists_discs_interior hP hPi (U := univ)
    fun _ _ => univ_mem
  have hec : ∀ p, Continuous (e p) := fun p => (he p).contMDiff.continuous
  have heo : ∀ p, IsOpenEmbedding (e p) := fun p =>
    .of_continuous_injective_isOpenMap (hec p) (hei p) (he p).isOpenMap
  have hPe : ∀ p z, e p z ∈ P → z = 0 := fun p z h => by
    by_cases hp : p = ⟨e p z, h⟩
    · exact hei p ((congrArg Subtype.val hp).symm.trans (he0 p).symm)
    · exact absurd ⟨0, he0 _⟩ (disjoint_left.1 (hed hp) ⟨z, rfl⟩)
  have hline : ∀ p : P, Tendsto (fun x : ℝ => e p x) (𝓝 0) (𝓝 p) := fun p =>
    ((hec p).comp Complex.continuous_ofReal).tendsto' _ _ (by simp [he0])
  -- the homotopy moves the points of a short segment in the disc
  have hr : ∀ p : P, ∃ r > 0, ∀ x ∈ Ioo 0 r, φ (e p (x : ℝ)) = e p x ∧
      ∀ t, F (t, e p (x : ℝ)) ∈ e p '' Metric.ball 0 1 := fun p => by
    have h2 : ∀ᶠ x in 𝓝 (p : S), ∀ t ∈ (univ : Set I), F (t, x) ∈ e p '' Metric.ball 0 1 :=
      isCompact_univ.eventually_forall_of_forall_eventually fun t _ => by
        have h3 : Tendsto (fun w : S × I => F (w.2, w.1)) (𝓝 (p, t)) (𝓝 (e p 0)) :=
          (show Continuous fun w : S × I => F (w.2, w.1) by fun_prop).tendsto' _ _
            (((hγ t).1 p p.2).trans (he0 p).symm)
        exact h3 ((he p).isOpenMap.image_mem_nhds (Metric.ball_mem_nhds 0 one_pos))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1
      ((hline p).eventually ((hφ p p.2).and h2))
    refine ⟨r, hr, fun x hx => ?_⟩
    have h3 := h (y := x) (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2)
    exact ⟨h3.1, fun t => h3.2 t trivial⟩
  choose r hr hrF using hr
  let f (p : P) (w : I × Ioo 0 (r p)) : ℂ := invFun (e p) (F (w.1, e p (w.2 : ℝ)))
  have hef : ∀ p w, e p (f p w) = F (w.1, e p (w.2 : ℝ)) := fun p w =>
    invFun_eq (image_subset_range _ _ ((hrF p _ w.2.2).2 w.1))
  have hf1 : ∀ p w, ‖f p w‖ ≤ 1 := fun p w => by
    obtain ⟨z, hz, h⟩ := (hrF p _ w.2.2).2 w.1
    rw [hei p ((hef p w).trans h.symm)]
    exact (mem_ball_zero_iff.1 hz).le
  have hfc : ∀ p, Continuous (f p) := fun p => (heo p).isEmbedding.continuous_iff.2 (by
    rw [show e p ∘ f p = _ from funext (hef p)]
    have := hec p
    fun_prop)
  have hoff : ∀ p, ∀ x : Ioo 0 (r p), e p (x : ℝ) ∉ P := fun p x h =>
    x.2.1.ne' (Complex.ofReal_eq_zero.1 (hPe p _ h))
  have hfne : ∀ p w, f p w ≠ 0 := fun p w h => (hγ w.1).2.1 _ (hoff p w.2) (by
    rw [show γ w.1 (e p (w.2 : ℝ)) = p from (hef p w).symm.trans ((congrArg (e p) h).trans (he0 p))]
    exact p.2)
  choose k θ hθ hfθ hθ0 hθ1 using fun p => exists_int_exp_of_loops (hfc p) (hfne p)
    (fun x => hei p ((hef p _).trans (h0 _)))
    (fun x => hei p ((hef p _).trans ((h1 _).trans (hrF p x x.2).1)))
  -- turn back the discs
  choose T hT hT0 hTz hTR hT1 hTs hTs' using fun p : P => exists_isotopy_turning_disc (-k p)
  obtain ⟨G, hG, hGe, hGoff, hGs, hGs'⟩ := exists_isotopy_of_discs he hei hed hT (R := 2) hTR hTs
    hTs'
  have hGid : ∀ t x, (∀ p z, e p z = x → T p t z = z) → G t x = x := fun t x hx => by
    by_cases h : ∀ p, x ∉ range (e p)
    · exact hGoff t x h
    · push Not at h
      obtain ⟨p, z, rfl⟩ := h
      rw [hGe, hx p z rfl]
  have hG0 : ∀ x, G 0 x = x := fun x => hGid 0 x fun p z _ => hT0 p z
  have hGP : ∀ t, ∀ p ∈ P, G t p = p := fun t p hp => hGid t p fun p' z hz => by
    rw [hPe p' z (hz ▸ hp), hTz]
  have hGb : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, G t x = x := fun t x hx =>
    hGoff t x fun p => notMem_range_of_mem_boundary (he p) hx
  let ψ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
    { toEquiv := (G 1 * φ.toHomeomorph).toEquiv
      contMDiff_toFun := hGs.comp φ.contMDiff
      contMDiff_invFun := φ.symm.contMDiff.comp hGs' }
  have hψ : ∀ x, ψ x = G 1 (φ x) := fun x => rfl
  have hGPc : ∀ t, ∀ x ∉ P, G t x ∉ P := fun t x hx h =>
    hx ((G t).injective (hGP t _ h) ▸ h)
  obtain ⟨U, -, hPU, A, hA0, hA1, hAK⟩ := exists_mem_isotopyGroup_of_homotopy o hP hPi (φ := ψ)
    (F := fun w => G w.1 (F w)) (fun p hp => by
      have h2 := (he ⟨p, hp⟩).isOpenMap.image_mem_nhds (Metric.ball_mem_nhds 0 one_pos)
      rw [he0] at h2
      filter_upwards [hφ p hp, h2] with x hx hx'
      obtain ⟨z, hz, rfl⟩ := hx'
      rw [hψ, hx, hGe, hT1 _ _ _ (mem_ball_zero_iff.1 hz).le,
        Complex.exp_eq_one_iff.2 ⟨-k ⟨p, hp⟩, by push_cast; ring⟩, mul_one])
    (hG.comp (continuous_fst.prodMk hFc)) (fun x => by rw [h0, hG0]) (fun x => by rw [h1, hψ])
    (fun t x hx => by
      rw [show F (t, x) = x from (hγ t).2.2 x hx, hGb t x hx]
      exact hx)
    (fun t x hx => hGPc t _ ((hγ t).2.1 x hx)) fun p hp => by
      have h2 : Tendsto (fun x : ℝ => e ⟨p, hp⟩ x) (𝓝[>] 0) (𝓝[≠] p) :=
        tendsto_nhdsWithin_iff.2 ⟨(hline ⟨p, hp⟩).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with x hx h
          refine (show (0 : ℝ) < x from hx).ne' (Complex.ofReal_eq_zero.1 (hPe ⟨p, hp⟩ _ ?_))
          rw [show e ⟨p, hp⟩ (x : ℂ) = p from h]
          exact hp⟩
      refine h2.frequently (Eventually.frequently ?_)
      filter_upwards [Ioo_mem_nhdsGT (hr ⟨p, hp⟩)] with x hx
      set q : P := ⟨p, hp⟩
      have hec' := hec q
      have hθ' := hθ q
      refine ⟨⟨fun w => e q (x * Complex.exp ((1 - (w.1 : ℝ)) *
        (θ q (w.2, ⟨x, hx⟩) - (w.2 : ℝ) * (2 * π * Complex.I * k q)))), by fun_prop⟩,
        fun t => ?_, fun t => ?_, fun s => ⟨?_, ?_⟩, fun w h => ?_⟩
      · show e q _ = G t (F (t, e q x))
        rw [← hef q (t, ⟨x, hx⟩), hGe, hT1 _ _ _ (hf1 _ _), hfθ, mul_assoc (x : ℂ),
          ← Complex.exp_add]
        congr 3
        push_cast
        ring
      · simp
      · simp [hθ0]
      · simp [hθ1]
      · exact hx.1.ne' (Complex.ofReal_eq_zero.1
          ((mul_eq_zero.1 (hPe q _ h)).resolve_right (Complex.exp_ne_zero _)))
  have hψ1 : IsotopicThrough (homeoGroup o P) (G 1 * φ.toHomeomorph) 1 := by
    have h2 := isotopicThrough_one_of_fixing_isotopy (o := o) (P := P)
      (F := fun t : I => (member A (t : ℝ)).toHomeomorph)
      (A.contMDiff_toFun.continuous.comp (f := fun w : I × S => ((w.1 : ℝ), w.2)) (by fun_prop))
      hA0 (fun t x hx => hAK t x (.inr ⟨hx, fun s => by
        rw [show F (s, x) = x from (hγ s).2.2 x hx, hGb s x hx]⟩))
      fun t p hp => hAK t p (.inl (hPU hp))
    rwa [show (member A ((1 : I) : ℝ)).toHomeomorph = G 1 * φ.toHomeomorph from
      Homeomorph.ext hA1] at h2
  have h2 := (isotopicThrough_one_of_fixing_isotopy (o := o) hG hG0 hGb hGP).inv.mul hψ1
  rwa [inv_mul_cancel_left, inv_one, mul_one] at h2

/-- **Homotopic homeomorphisms of a compact surface are isotopic**, relative to the boundary and
finitely many marked points. -/
theorem isotopicThrough_one_of_joinedIn (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S) {h : S ≃ₜ S}
    (hh : h ∈ homeoGroup o P)
    (hF : JoinedIn (fixingMaps P) (h : C(S, S)) (ContinuousMap.id S)) :
    IsotopicThrough (homeoGroup o P) h 1 := by
  obtain ⟨d, hd, hhd⟩ := BorderedSmoothing.exists_mem_diffeoGroup_isotopicThrough hP
    (fun p hp => hPi hp) hh
  have hjd := joinedIn_of_isotopicThrough hP hhd hF.source_mem.1
  obtain ⟨φ, hdφ, hφ⟩ := exists_isotopic_eq_id_near hP hPi hd hjd.target_mem.1
  exact hhd.trans (hdφ.trans (isotopicThrough_one_of_eventually_eq hP hPi hφ
    (hF.symm.trans (hjd.trans (joinedIn_of_isotopicThrough hP hdφ hjd.target_mem.1)))))

end Checks.HomeoComponents

namespace Surface

open Checks.HomeoComponents

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

attribute [local instance] Checks.IsotopyComponents.compactOpen in
/-- **The mapping class group of a compact surface is the set of connected components of
`Homeo⁺ (S, P)`**, for the compact-open topology: the homeomorphisms isotopic to the identity are
the connected component of the identity. -/
theorem HomeoMod.exists_equiv_homeoComponents (o : Manifold.Orientation (𝓡∂ 2) S) {P : Set S}
    (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S) :
    (Homeomorph.isotopicToOne (homeoGroup o P) : Set (homeoGroup o P)) = connectedComponent 1 ∧
      ∃ e : HomeoMod o P ≃ ConnectedComponents (homeoGroup o P), ∀ k, e (HomeoMod.mk k) = k := by
  let N := Homeomorph.isotopicToOne (homeoGroup o P)
  have hc : Continuous fun k : homeoGroup o P => ((k : S ≃ₜ S) : C(S, S)) := continuous_induced_dom
  have hmul : ContinuousMul (homeoGroup o P) := ⟨continuous_induced_rng.2
    (show Continuous fun w : homeoGroup o P × homeoGroup o P =>
      ((w.1 : S ≃ₜ S) : C(S, S)).comp ((w.2 : S ≃ₜ S) : C(S, S)) from
      (hc.comp continuous_fst).compCM (hc.comp continuous_snd))⟩
  have hN : IsOpen (N : Set (homeoGroup o P)) := by
    refine N.isOpen_of_mem_nhds (g := 1) ?_
    filter_upwards [(hc.tendsto 1).eventually (eventually_joinedIn_id hP hPi)] with k hk
    have hkP : ∀ x, (k : S ≃ₜ S) x ∈ P ↔ x ∈ P := fun x =>
      (iff_of_eq (congrArg ((k : S ≃ₜ S) x ∈ ·) k.2.2.2)).symm.trans
        (k : S ≃ₜ S).injective.mem_set_image
    exact isotopicThrough_one_of_joinedIn hP hPi k.2 ((hk hkP).mono fun f hf =>
      ⟨hf.1, hf.2.1, fun x hx => hf.2.2 x hx (k.2.2.1 x hx)⟩)
  have hjoin : ∀ a b : homeoGroup o P, Joined a b ↔ connectedComponent a = connectedComponent b :=
    fun a b => by
    refine ⟨fun h => connectedComponent_eq (pathComponent_subset_component a h), fun h => ?_⟩
    have h1 : IsClopen ((fun k => a⁻¹ * k) ⁻¹' (N : Set (homeoGroup o P))) :=
      (show IsClopen (N : Set (homeoGroup o P)) from ⟨N.isClosed_of_isOpen hN, hN⟩).preimage
        (continuous_const_mul a⁻¹)
    have h2 : a⁻¹ * b ∈ N := h1.connectedComponent_subset (show a⁻¹ * a ∈ N by simp [one_mem])
      (h ▸ mem_connectedComponent)
    exact Checks.IsotopyComponents.isotopicThrough_iff_joined.1
      (Homeomorph.mk_eq_mk_iff_isotopicThrough.1 (QuotientGroup.eq.2 h2))
  exact ⟨Checks.IsotopyComponents.coe_isotopicToOne.trans (Set.ext fun k =>
      (hjoin 1 k).trans (eq_comm.trans connectedComponent_eq_iff_mem)),
    Quotient.congrRight fun a b => (Quotient.eq.symm.trans
      (Homeomorph.mk_eq_mk_iff_isotopicThrough.trans
        Checks.IsotopyComponents.isotopicThrough_iff_joined)).trans (hjoin a b), fun _ => rfl⟩

end Surface
