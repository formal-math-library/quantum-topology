/-
Collared two-dimensional bordisms as normalised 2-bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedBordism
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedSquareSurface
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedSlab
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The surface of a bordism between bordisms

A bordism between bordisms of signed points, whose source and target are slabs of Moore bordisms,
embeds over the square with image the normalisation of a 2-bordism, so that thin collars are read
by the profile of the collars and the orientation of the interior by the signs of the surface.

## Main results

* `Bridge.Bord2.exists_square_surface`.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {d : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q]
  [ChartedSpace H Q] [IsManifold I 1 Q]

/-- A map preserving orientations into a signed submanifold and immersed in the ambient space
preserves them into the image of the submanifold under a diffeomorphism. -/
theorem preservesAt_transport {P : SignedSubmanifold ℤˣ d V} (e : V ≃ₜ V')
    (h : ContDiff ℝ ∞ e) (h' : ContDiff ℝ ∞ e.symm) {o : Manifold.Orientation I Q}
    {g : Q → P.Space} {g' : Q → (P.transport e h h').Space} {q : Q} (hd : finrank ℝ E = d)
    (hg : MDifferentiableAt I (𝓡 d) g q) (hg' : MDifferentiableAt I (𝓡 d) g' q)
    (hinj : Injective (mfderiv I 𝓘(ℝ, V) (P.incl ∘ g) q))
    (he : (P.transport e h h').incl ∘ g' =ᶠ[𝓝 q] e ∘ P.incl ∘ g)
    (hpres : o.PreservesAt (Manifold.Orientation.ofOther P.orientation) g q) :
    o.PreservesAt (Manifold.Orientation.ofOther (P.transport e h h').orientation) g' q := by
  obtain ⟨s, hs, hsign⟩ := exists_hasSign_of_preservesAt hg hd hinj
    ((finBasis ℝ E).reindex (finCongr hd)) hpres
  refine preservesAt_of_hasSign hg' hd _ hs ?_
  have hv : (P.transport e h h').incl (g' q) = e (P.incl (g q)) := he.self_of_nhds
  have hm : MDifferentiableAt I 𝓘(ℝ, V) (P.incl ∘ g) q :=
    ((P.contMDiff_incl _).mdifferentiableAt (by simp)).comp q hg
  have hder := ((((h.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt).comp q
    hm.hasMFDerivAt).congr_of_eventuallyEq he).mfderiv
  rw [hv, hasSign_transport, e.symm_apply_apply]
  convert hsign using 1
  funext i
  have h1 : ∀ w, fderiv ℝ e.symm (e (P.incl (g q))) (fderiv ℝ e (P.incl (g q)) w) = w := fun w => by
    have hc := (h'.differentiable (by simp) (e (P.incl (g q)))).hasFDerivAt.comp (P.incl (g q))
      (h.differentiable (by simp) (P.incl (g q))).hasFDerivAt
    have hid : HasFDerivAt ((e.symm : V' → V) ∘ e) (ContinuousLinearMap.id ℝ V) (P.incl (g q)) := by
      rw [e.symm_comp_self]
      exact hasFDerivAt_id _
    exact DFunLike.congr_fun (hc.unique hid) w
  refine Eq.trans (congrArg (fderiv ℝ e.symm (e (P.incl (g q))))
    (DFunLike.congr_fun hder _)) ?_
  exact h1 _

end Canon.SignedSubmanifold

namespace Bridge.Bord2

open Canon BordismB

section Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I 1 X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' 1 Y]

/-- A local isomorphism on tangent spaces which preserves orientations at the interior points
preserves them everywhere. -/
theorem preservesAt_of_forall_interior {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation I' Y} {f : X → Y} (hf : ContMDiff I I' 1 f)
    (hbij : ∀ x, Bijective (mfderiv I I' f x))
    (h : ∀ x, I.IsInteriorPoint x → o.PreservesAt o' f x) (x : X) : o.PreservesAt o' f x := by
  refine (Manifold.Orientation.preservesAt_or_neg o o' (hbij x)).resolve_right fun hn => ?_
  obtain ⟨z, hz, hzi⟩ := mem_closure_iff_nhds.1 (ModelWithCorners.dense_interior (I := I) x) _
    (hn.eventually (hf x))
  exact (h z hzi).not_neg hz

end Interior

variable {P Q : BordismPoints ℤˣ}

/-- A collar whose bottom preserves orientations into a signed curve, and which is read by a time
running forwards, preserves them into the cylinder on the curve. -/
theorem exists_preservesAt_face {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ W] {o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ 1)) W}
    {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 1) A]
    [IsManifold (𝓡∂ 1) ∞ A] {oH : Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1)}
    {oA : Manifold.Orientation (𝓡∂ 1) A} {M : SignedSubmanifold ℤˣ 1 (ℝ × BordismAmbient)}
    {f : EuclideanHalfSpace 1 × A → W} {p : EuclideanHalfSpace 1 × A}
    (hf : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ f p)
    (hfo : (oH.prod oA).PreservesAt o f p) {F : W → SurfaceAmbient}
    (hF : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, SurfaceAmbient) ∞ F)
    {g : A → M.Space} (hg : MDifferentiableAt (𝓡∂ 1) (𝓡 1) g p.2)
    (hgo : oA.PreservesAt (Manifold.Orientation.ofOther M.orientation) g p.2)
    {h : EuclideanHalfSpace 1 → ℝ} (hh : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) h p.1)
    (a : EuclideanSpace ℝ (Fin 1)) (ha : IsPositiveFrame (oH.toFun p.1) fun _ => a)
    (hha : 0 < id (α := ℝ) (mfderiv (𝓡∂ 1) 𝓘(ℝ) h p.1 a))
    (he : F ∘ f =ᶠ[𝓝 p] fun z => (h z.1, M.incl (g z.2))) :
    ∃ g' : W → M.cylinder.Space, M.cylinder.incl ∘ g' =ᶠ[𝓝 (f p)] F ∧
      MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡 2) g' (f p) ∧
      o.PreservesAt (Manifold.Orientation.ofOther M.cylinder.orientation) g' (f p) := by
  have hmem : F (f p) ∈ M.cylinder.carrier := by
    rw [show F (f p) = (h p.1, M.incl (g p.2)) from he.self_of_nhds]
    exact ⟨trivial, M.incl_mem _⟩
  set g' : W → M.cylinder.Space := fun y =>
    M.cylinder.pointNear (M.cylinder.point _ hmem) (F y)
  have hg' : ∀ᶠ z in 𝓝 p, M.cylinder.incl (g' (f z)) = (h z.1, M.incl (g z.2)) :=
    he.mono fun z hz => (M.cylinder.incl_pointNear _ (by
      rw [show F (f z) = (h z.1, M.incl (g z.2)) from hz]
      exact ⟨trivial, M.incl_mem _⟩)).trans hz
  obtain ⟨Φ, hp, hΦ⟩ := id hf
  have hev : M.cylinder.incl ∘ g' =ᶠ[𝓝 (f p)] F := by
    have hfp : f p = Φ p := hΦ hp
    have hnhds : Filter.map f (𝓝 p) = 𝓝 (f p) :=
      (Filter.map_congr (eventually_of_mem (Φ.open_source.mem_nhds hp) fun z hz => hΦ hz)).trans
        ((Φ.toOpenPartialHomeomorph.map_nhds_eq hp).trans (congrArg 𝓝 hfp.symm))
    rw [← hnhds]
    exact eventually_map.2 ((hg'.and he).mono fun z hz => hz.1.trans hz.2.symm)
  have hgd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡 2) g' (f p) :=
    (M.cylinder.contMDiffAt_of_incl
      (hF.contMDiffAt.congr_of_eventuallyEq hev)).mdifferentiableAt (by simp)
  refine ⟨g', hev, hgd, preservesAt_of_comp (hf.mdifferentiableAt (by simp)) hgd
    (EventuallyEq.refl _ (g' ∘ f)) hfo ?_⟩
  exact SignedSubmanifold.preservesAt_prod_cylinder (hgd.comp p (hf.mdifferentiableAt (by simp)))
    hh hg hg' finrank_euclideanSpace_fin finrank_euclideanSpace_fin a ha hha hgo

variable {M N : ClosedOrientedManifold 0}

/-- A bordism between bordisms whose faces are slabs embeds over the square as the normalisation
of a 2-bordism, rel collars. -/
theorem exists_square_surface {Mo No : MooreBordism P Q}
    (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space) {S T : BordismB M N}
    (W : BordismB.TwoBordism S T)
    (ψS : S.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo)
    (hoS : ∀ x, S.orientation.PreservesAt
      (Manifold.Orientation.ofOther (normalise Mo).toSubmanifold.orientation) (slabPoint ∘ ψS) x)
    (hinS : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
      ψS (S.inCollar p) = slabInCollar Mo (p.1, eM p.2))
    (houtS : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
      ψS (S.outCollar p) = slabOutCollar Mo (p.1, eN p.2))
    (ψT : T.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab No)
    (hoT : ∀ x, T.orientation.PreservesAt
      (Manifold.Orientation.ofOther (normalise No).toSubmanifold.orientation) (slabPoint ∘ ψT) x)
    (hinT : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
      ψT (T.inCollar p) = slabInCollar No (p.1, eM p.2))
    (houtT : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
      ψT (T.outCollar p) = slabOutCollar No (p.1, eN p.2)) :
    ∃ (R : Canon.TwoBordism Mo No) (F : W.carrier → SurfaceAmbient) (η : ℝ),
      IsSquareSurface W.forget eM eN ψS ψT R F η ∧
      ∀ g : W.carrier → (normaliseSurface R).toSubmanifold.Space,
        (∀ x, (normaliseSurface R).toSubmanifold.incl (g x) = F x) →
        ∀ x, ((𝓡∂ 1).prod (𝓡∂ 1)).IsInteriorPoint x → W.orientation.PreservesAt
          (Manifold.Orientation.ofOther (normaliseSurface R).toSubmanifold.orientation) g x := by
  have hSe : IsStripEmbedding S.forget (P.toSubmanifold.incl ∘ eM) (Q.toSubmanifold.incl ∘ eN)
      (slabVal ∘ ψS) :=
    isStripEmbedding_slabVal (S := S.forget) (M := M.forget) (N := N.forget) eM eN ψS hinS houtS
  have hTe : IsStripEmbedding T.forget (P.toSubmanifold.incl ∘ eM) (Q.toSubmanifold.incl ∘ eN)
      (slabVal ∘ ψT) :=
    isStripEmbedding_slabVal (S := T.forget) (M := M.forget) (N := N.forget) eM eN ψT hinT houtT
  obtain ⟨F, ε, c, hsm⟩ : ∃ (F : W.carrier → SurfaceAmbient) (ε c : ℝ),
      IsSquareMap W.forget (P.toSubmanifold.incl ∘ eM) (Q.toSubmanifold.incl ∘ eN)
        (slabVal ∘ ψS) (slabVal ∘ ψT) F ε c :=
    exists_square_map W.forget
      (P.toSubmanifold.contMDiff_incl.comp eM.contMDiff)
      (P.toSubmanifold.incl_injective.comp eM.injective)
      (Q.toSubmanifold.contMDiff_incl.comp eN.contMDiff)
      (Q.toSubmanifold.incl_injective.comp eN.injective) hSe hTe
  have hF : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, SurfaceAmbient) ∞ F := hsm.contMDiff
  have hFemb : IsClosedEmbedding F := hsm.isClosedEmbedding
  have hFd : ∀ x : W.carrier,
      Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, SurfaceAmbient) F x) := hsm.injective_mfderiv
  have fs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      F (W.sourceCollar p) = (collarProfile (p.1.1 0), slabVal (ψS p.2)) := hsm.apply_sourceCollar
  have ft : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      F (W.targetCollar p) = (1 - collarProfile (p.1.1 0), slabVal (ψT p.2)) :=
    hsm.apply_targetCollar
  have hls : ∀ x : W.carrier, (F x).1 < c → ∃ p : EuclideanHalfSpace 1 × S.carrier,
      p.1.1 0 < ε ∧ W.sourceCollar p = x := hsm.exists_sourceCollar
  have hlt : ∀ x : W.carrier, 1 - c < (F x).1 → ∃ p : EuclideanHalfSpace 1 × T.carrier,
      p.1.1 0 < ε ∧ W.targetCollar p = x := hsm.exists_targetCollar
  have hint : ∀ x : W.carrier, F x ∈ openSquare → ((𝓡∂ 1).prod (𝓡∂ 1)).IsInteriorPoint x :=
    fun _ hx => hsm.isInteriorPoint hx.1 hx.2
  let Wi : TopologicalSpace.Opens W.carrier := ⟨((𝓡∂ 1).prod (𝓡∂ 1)).interior W.carrier,
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  set oi := W.orientation.restrictOpens Wi
  have hFi : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, SurfaceAmbient) ∞ fun x : Wi => F x :=
    hF.comp contMDiff_subtype_val
  obtain ⟨Pm, hPm, e, he, heo⟩ := SignedSubmanifold.exists_of_isEmbedding (d := 2)
    (by rw [finrank_prod, finrank_euclideanSpace_fin]) oi.toOther hFi
    (hFemb.isEmbedding.comp IsEmbedding.subtypeVal)
    (fun x => by
      show Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, SurfaceAmbient) (F ∘ Subtype.val) x)
      rw [mfderiv_comp x (hF.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)),
        Manifold.mfderiv_opens_subtype_val]
      exact hFd _)
    (fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2)
  have hPm' : ∀ q, q ∈ Pm.carrier ↔ ∃ x, ((𝓡∂ 1).prod (𝓡∂ 1)).IsInteriorPoint x ∧ F x = q :=
    fun q => by
      rw [hPm]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, x.2, hx⟩, fun ⟨x, hx, hq⟩ => ⟨⟨x, hx⟩, hq⟩⟩
  have hval : ∀ x : Wi, oi.PreservesAt W.orientation (Subtype.val : Wi → W.carrier) x :=
    W.orientation.restrictOpens_preserves Wi
  have hvald : ∀ x : Wi, MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1))
      (Subtype.val : Wi → W.carrier) x :=
    fun x => contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have hmemO : ∀ q ∈ openSquare, (q ∈ Pm.carrier ↔ ∃ x, F x = q) := fun q hq =>
    (hPm' q).trans ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hint x (hx ▸ hq), hx⟩⟩
  set CM := (normalise Mo).toSubmanifold.cylinder
  set CN := (normalise No).toSubmanifold.cylinder
  have hO : IsOpen openSquare := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))
  have mem₁ : ∀ q ∈ openSquare, q.1 < c → (q ∈ CM.carrier ↔ ∃ x, F x = q) := fun q hq hqc =>
    hsm.mem_cylinder_source hq.1.1.le hqc (Ioo_subset_Icc_self hq.2)
  have mem₂ : ∀ q ∈ openSquare, 1 - c < q.1 → (q ∈ CN.carrier ↔ ∃ x, F x = q) := fun q hq hqc =>
    hsm.mem_cylinder_target hq.1.2.le hqc (Ioo_subset_Icc_self hq.2)
  -- the signs along the source and the target
  have h15 : SignedSubmanifold.AgreeOn ({q | q.1 < c} ∩ openSquare) CM Pm := by
    refine SignedSubmanifold.AgreeOn.symm (SignedSubmanifold.agreeOn_of_preservesOrientationAt
      (X := Wi) (o := oi.toOther) ((isOpen_lt continuous_fst continuous_const).inter hO)
      (fun q hq => (hmemO q hq.2).trans (mem₁ q hq.2 hq.1).symm) fun q hq hqP => ?_)
    obtain ⟨x, rfl⟩ : ∃ x : Wi, F x = q := by rwa [hPm] at hqP
    obtain ⟨p, hp, hpx⟩ := hls (x : W.carrier) hq.1
    obtain ⟨g, hge, hgd, hgo⟩ := exists_preservesAt_face (oH := halfLine) (g := slabPoint ∘ ψS)
      (W.isLocalDiffeomorph_sourceCollar p) (W.preserves_sourceCollar p) hF
      (((contMDiff_slabPoint.comp ψS.contMDiff) _).mdifferentiableAt (by simp)) (hoS _)
      (contMDiff_profile.mdifferentiableAt (by simp)) _ (isPositiveFrame_halfLine _)
      (by
        rw [(hasMFDerivAt_time (f := fun s => s) p.1 (hasDerivAt_id' _)).mfderiv]
        show (0 : ℝ) < 1 * (1 / (1 + 2 * p.1.1 0) ^ 2) *
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0
        have : (0 : ℝ) < 1 + 2 * p.1.1 0 := by
          linarith [Manifold.halfLineCoord_nonneg p.1,
            show Manifold.halfLineCoord p.1 = p.1.1 0 from rfl]
        simpa using inv_pos.2 (pow_pos this 2))
      (((isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).eventually_mem hp).mono fun z hz => fs z hz)
    rw [hpx] at hge hgd hgo
    refine ⟨x, e, g ∘ Subtype.val, he x, ?_, e.mdifferentiable (by simp) x,
      hgd.comp x (hvald x), heo x, ?_⟩
    · exact EventuallyEq.trans (Eventually.of_forall he : Pm.incl ∘ e =ᶠ[𝓝 x] fun y => F y)
        (hge.comp_tendsto continuous_subtype_val.continuousAt).symm
    · exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 (hgo.comp (hval x) hgd (hvald x))
  have h25 : SignedSubmanifold.AgreeOn ({q | 1 - c < q.1} ∩ openSquare) CN Pm := by
    refine SignedSubmanifold.AgreeOn.symm (SignedSubmanifold.agreeOn_of_preservesOrientationAt
      (X := Wi) (o := oi.toOther) ((isOpen_lt continuous_const continuous_fst).inter hO)
      (fun q hq => (hmemO q hq.2).trans (mem₂ q hq.2 hq.1).symm) fun q hq hqP => ?_)
    obtain ⟨x, rfl⟩ : ∃ x : Wi, F x = q := by rwa [hPm] at hqP
    obtain ⟨p, hp, hpx⟩ := hlt (x : W.carrier) hq.1
    have hpres : ((-halfLine).prod T.orientation).PreservesAt W.orientation W.targetCollar p := by
      have h' := W.reverses_targetCollar p
      rw [Manifold.Orientation.preservesAt_iff_other] at h' ⊢
      rw [Manifold.Orientation.neg_prod]
      exact (congrArg (PreservesOrientation _ _)
        (neg_neg (W.orientation.toFun (W.targetCollar p)))).mp (preservesOrientation_neg_iff.2 h')
    obtain ⟨g, hge, hgd, hgo⟩ := exists_preservesAt_face (oH := -halfLine) (g := slabPoint ∘ ψT)
      (W.isLocalDiffeomorph_targetCollar p) hpres hF
      (((contMDiff_slabPoint.comp ψT.contMDiff) _).mdifferentiableAt (by simp)) (hoT _)
      (h := fun t => 1 - collarProfile (t.1 0))
      ((contMDiff_const.sub contMDiff_profile).mdifferentiableAt (n := ∞) (by simp))
      _ (isPositiveFrame_neg_halfLine _)
      (by
        rw [(hasMFDerivAt_time (f := fun s => 1 - s) p.1
          ((hasDerivAt_id' _).const_sub 1)).mfderiv]
        show (0 : ℝ) < -1 * (1 / (1 + 2 * p.1.1 0) ^ 2) *
          (-(EuclideanSpace.single 0 (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) 0
        have : (0 : ℝ) < 1 + 2 * p.1.1 0 := by
          linarith [Manifold.halfLineCoord_nonneg p.1,
            show Manifold.halfLineCoord p.1 = p.1.1 0 from rfl]
        simpa using inv_pos.2 (pow_pos this 2))
      (((isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).eventually_mem hp).mono fun z hz => ft z hz)
    rw [hpx] at hge hgd hgo
    refine ⟨x, e, g ∘ Subtype.val, he x, ?_, e.mdifferentiable (by simp) x,
      hgd.comp x (hvald x), heo x, ?_⟩
    · exact EventuallyEq.trans (Eventually.of_forall he : Pm.incl ∘ e =ᶠ[𝓝 x] fun y => F y)
        (hge.comp_tendsto continuous_subtype_val.continuousAt).symm
    · exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 (hgo.comp (hval x) hgd (hvald x))
  obtain ⟨R, Θ, hΘ, hΘ', S₀, η, hsurf, hR, hag, hS₀⟩ :=
    exists_square_surface_of_agreeOn (W := W.forget) (M := M.forget) (N := N.forget)
      (S := S.forget) (T := T.forget) eM eN ψS ψT (F := F) (ε := ε) (c := c) hsm (Pm := Pm)
      hmemO h15 h25
  refine ⟨R, Θ ∘ F, η, hsurf, fun g hg x hx => ?_⟩
  set x' : Wi := ⟨x, hx⟩
  have hFO : F x ∈ openSquare := (hsm.mem_square x).2.2 hx
  set g₀ : W.carrier → S₀.Space := fun y =>
    S₀.point (F y) (hS₀ y)
  have hg₀ : ∀ y, S₀.incl (g₀ y) = F y := fun y => rfl
  have hg₀d : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡 2) g₀ x :=
    (S₀.contMDiffAt_of_incl (g := g₀) hF.contMDiffAt).mdifferentiableAt (by simp)
  have hg₀o : W.orientation.PreservesAt
      (Manifold.Orientation.ofOther S₀.orientation) g₀ x := by
    refine preservesAt_of_comp (f := (Subtype.val : Wi → W.carrier)) (p := x') (hvald x') hg₀d
      (EventuallyEq.refl _ _) (hval x') ?_
    refine SignedSubmanifold.preservesAt_of_agreeOn (P := Pm) (g := e)
      (by rw [finrank_prod, finrank_euclideanSpace_fin]) hag.symm ?_ (Eventually.of_forall he)
      (e.mdifferentiable (by simp) x') (hg₀d.comp x' (hvald x'))
      ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ?_)
    · rw [he x']
      exact hFO
    · exact heo x'
  revert g
  rw [hR]
  intro g hg
  refine SignedSubmanifold.preservesAt_transport Θ hΘ hΘ' (g := g₀)
    (by rw [finrank_prod, finrank_euclideanSpace_fin]) hg₀d ?_ (hFd x)
    (Eventually.of_forall fun y => hg y) hg₀o
  exact ((S₀.transport Θ hΘ hΘ').contMDiffAt_of_incl (g := g) (((hΘ.contMDiff.comp
      hF).contMDiffAt).congr_of_eventuallyEq
    (Eventually.of_forall hg))).mdifferentiableAt (by simp)

end Bridge.Bord2
