/-
Tests of links in 3-spheres and of their cobordisms.
-/
import Canon.Lasagna.FramedLink.Sanity
import Canon.Lemmas.FoamCategories.Ball.EmptySurface
import Canon.Lemmas.FoamCategories.Ball.ShellTwist
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Moved
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.EndDirection
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.FramedSphere
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.IsotopyRelation
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ParallelCircles
import Canon.Lemmas.StatementNotions.NullType.TwistedFar
import Canon.FurtherTheorems.LinksInSpheres.Cobordism
import Canon.Published2.AmbientIsotopy.Operations

/-!
# Tests of links in 3-spheres and of their cobordisms

* The 3-manifold of a link is simply connected, and some homology 3-sphere is none.
* The 4-manifold of a cobordism is simply connected, and its surface is bounded by the two links,
  whose directions it determines.
* A cobordism with its framing is a framed surface, which determines the framings of the two links.
* The product of the segment and a link is a cobordism, which joins each component of the link with
  itself, as for two parallel circles.
* Isotopy is an equivalence relation.  Isotopic cobordisms connect the same points of the two links,
  and an isotopy that moves the surface away from the boundary gives an isotopic cobordism.  A small
  2-sphere is not isotopic to the empty surface.
* Cobordisms with a common end have a gluing, which is unique up to diffeomorphisms that are the
  identity near the ends, with the framings and without them.  Gluing is associative, and the parts
  of a gluing tell which points it joins.
-/

namespace FurtherTheorems.LinksInSpheres.CobordismSanity

open scoped Manifold ContDiff
open BordismB FoamCat Lasagna Metric Published2 Set

variable {X Y Z : LinkInSphere}

/-- The 3-manifold of a link in a 3-sphere is simply connected. -/
theorem simplyConnectedSpace_sphere (X : LinkInSphere) : SimplyConnectedSpace X.sphere.carrier := by
  obtain ⟨ν⟩ := X.isSphere'
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact ν.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The homology of the 3-sphere is not enough: there is a closed oriented 3-manifold with this
homology which is the 3-manifold of no link. -/
theorem exists_homologySphere_ne : ∃ N : ClosedOrientedManifold 3,
    Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧ ∀ X : LinkInSphere, X.sphere ≠ N := by
  obtain ⟨N, -, -, -, -, -, -, -, -, -, hN, hN'⟩ :=
    StatementNotions.NullType.exists_isFramedSurgery_twistedFarY
  exact ⟨N, hN, fun X h => hN' (h ▸ simplyConnectedSpace_sphere X)⟩

/-- The 4-manifold of a link cobordism is simply connected. -/
theorem simplyConnectedSpace_space (C : OrientedCobordism X Y) :
    SimplyConnectedSpace C.space.carrier := by
  obtain ⟨e⟩ := C.isProduct'
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : SimplyConnectedSpace (Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    SimplyConnectedSpace.prod
  exact e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The surface of a link cobordism is bounded by the two links. -/
theorem boundary_surface (C : OrientedCobordism X Y) : C.surface.boundary =
    (fun x => C.space.inCollar (Manifold.halfLineMk 0, x)) '' X.link.carrier ∪
      (fun y => C.space.outCollar (Manifold.halfLineMk 0, y)) '' Y.link.carrier := by
  obtain ⟨ε, hε, h1⟩ := C.incoming'
  obtain ⟨δ, hδ, h2⟩ := C.outgoing'
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 :=
    (Manifold.halfLineCoord_mk 0).trans (max_self 0)
  have he : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = Manifold.halfLineMk 0 := fun t ht =>
    Manifold.halfLine_ext (ht.trans h0.symm)
  rw [C.boundary_surface', C.space.boundary_eq]
  ext w
  constructor
  · rintro ⟨hw, ⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩⟩
    · obtain rfl := he t ht
      exact Or.inl ⟨x, ((h1 _ (h0.trans_lt hε)).1 x).1 hw, rfl⟩
    · obtain rfl := he t ht
      exact Or.inr ⟨y, ((h2 _ (h0.trans_lt hδ)).1 y).1 hw, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨((h1 _ (h0.trans_lt hε)).1 x).2 hx, Or.inl ⟨_, h0, rfl⟩⟩
    · exact ⟨((h2 _ (h0.trans_lt hδ)).1 y).2 hy, Or.inr ⟨_, h0, rfl⟩⟩

/-- Near its ends the surface of a cobordism knows the links, with their directions. -/
theorem tangents_eq (C : OrientedCobordism X Y) {K : OrientedFramedLink (𝓡 3) X.sphere.carrier}
    (hK : IsProductNearEnd K C.space.inCollar 1 C.surface) : K.tangents = X.link.tangents := by
  have key : ∀ {K K' : OrientedFramedLink (𝓡 3) X.sphere.carrier},
      IsProductNearEnd K C.space.inCollar 1 C.surface →
      IsProductNearEnd K' C.space.inCollar 1 C.surface → K.tangents ⊆ K'.tangents := by
    rintro K K' ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩ v hv
    have h0 : (Manifold.halfLineMk 0).1 0 = 0 := (Manifold.halfLineCoord_mk 0).trans (max_self 0)
    obtain ⟨v', hv', hp⟩ := ((h' _ (h0.trans_lt hδ)).1 v.proj).1
      (((h _ (h0.trans_lt hε)).1 v.proj).2 (mem_image_of_mem _ hv))
    obtain ⟨x, v⟩ := v
    obtain ⟨y, v'⟩ := v'
    obtain rfl : y = x := hp
    obtain ⟨d, hd, rfl⟩ := exists_smul_of_frames
      (C.space.isLocalDiffeomorph_inCollar.mfderivToContinuousLinearEquiv (by simp) _).injective
      one_ne_zero ((h' _ (h0.trans_lt hδ)).2 _ hv') ((h _ (h0.trans_lt hε)).2 _ hv)
    exact smul_mem_tangents K' hv' (by simpa using hd)
  exact (key hK C.incoming').antisymm (key C.incoming' hK)

/-- A cobordism with its framing is a framed surface in its 4-manifold. -/
theorem existsUnique_surface (C : Cobordism X Y) :
    ∃! S : Surface (𝓡∂ (3 + 1)) C.space.carrier, S.carrier = C.surface.carrier ∧
      S.boundary = C.surface.boundary ∧ S.frames = C.surface.frames ∧ S.normal = C.framing := by
  obtain ⟨S, hc, hb, hf, hn⟩ := C.isFraming'.1
  exact ⟨S, ⟨hc, hb, hf, hn⟩, fun S' h => Surface.ext (h.1.trans hc.symm) (h.2.1.trans hb.symm)
    (h.2.2.1.trans hf.symm) (h.2.2.2.trans hn.symm)⟩

/-- The framing of a cobordism knows the framings of its links. -/
theorem framing_eq (C : Cobordism X Y) :
    (∀ K : OrientedFramedLink (𝓡 3) X.sphere.carrier, K.carrier = X.link.carrier →
      IsFramedNearEnd K C.space.inCollar C.framing → K.framing = X.link.framing) ∧
    ∀ K : OrientedFramedLink (𝓡 3) Y.sphere.carrier, K.carrier = Y.link.carrier →
      IsFramedNearEnd K C.space.outCollar C.framing → K.framing = Y.link.framing := by
  have key : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
      [IsManifold (𝓡 3) ∞ S] {K K' : OrientedFramedLink (𝓡 3) S}
      {c : EuclideanHalfSpace 1 × S → C.space.carrier},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ c → K.carrier = K'.carrier →
      IsFramedNearEnd K c C.framing → IsFramedNearEnd K' c C.framing →
        K.framing ⊆ K'.framing := by
    rintro S _ _ _ K K' c hc hK ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩ v hv
    have h0 : (Manifold.halfLineMk 0).1 0 = 0 := (Manifold.halfLineCoord_mk 0).trans (max_self 0)
    obtain ⟨v', hv', hp⟩ := exists_mem_framing K'
      (hK.le ((Lasagna.proj_image_framing K).le (mem_image_of_mem _ hv)))
    obtain ⟨x, v⟩ := v
    obtain ⟨y, v'⟩ := v'
    obtain rfl : y = x := hp
    have e := C.isFraming'.1.eq_of_proj (h _ (h0.trans_lt hε) _ hv)
      (h' _ (h0.trans_lt hδ) _ hv') rfl
    have e' := (hc.mfderivToContinuousLinearEquiv (by simp) _).injective
      (eq_of_heq (Bundle.TotalSpace.mk.inj e).2)
    exact mem_of_eq_of_mem (congrArg (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) =>
      (⟨y, u.2⟩ : TangentBundle (𝓡 3) S)) e') hv'
  have h := C.isFraming'
  exact ⟨fun K hK hN => (key C.space.isLocalDiffeomorph_inCollar hK hN h.2.1).antisymm
    (key C.space.isLocalDiffeomorph_inCollar hK.symm h.2.1 hN),
    fun K hK hN => (key C.space.isLocalDiffeomorph_outCollar hK hN h.2.2).antisymm
      (key C.space.isLocalDiffeomorph_outCollar hK.symm h.2.2 hN)⟩

/-- The product of the segment and a link is a framed cobordism from the link to itself: in
coordinates that are the identity at both ends its surface and its framing are products, and the
direction from the incoming to the outgoing end, followed by that of the link, is a positive
basis. -/
theorem exists_cylinder (X : LinkInSphere) : ∃ (C : Cobordism X X)
    (e : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯
      (Icc (0 : ℝ) 1 × X.sphere.carrier)),
    (∀ x, e (C.space.inCollar (Manifold.halfLineMk 0, x)) = (0, x)) ∧
    (∀ x, e (C.space.outCollar (Manifold.halfLineMk 0, x)) = (1, x)) ∧
    IsProductSurface e X.link C.surface ∧ C.framing = productFraming e X.link :=
  ⟨Cobordism.cylinder X, cylinderDiffeomorph X.sphere, cylinderDiffeomorph_inCollar_zero,
    cylinderDiffeomorph_outCollar_zero, (Exists.choose_spec (existsUnique_cylinderSurface X)).1,
    rfl⟩

/-- The product of the segment and a link joins a point at the incoming end with the points of the
same component of the link at the outgoing end, and with no others. -/
theorem joinedIn_iff_of_isProductSurface {C : OrientedCobordism X X}
    {e : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × X.sphere.carrier)}
    (h0 : ∀ x, e (C.space.inCollar (Manifold.halfLineMk 0, x)) = (0, x))
    (h1 : ∀ x, e (C.space.outCollar (Manifold.halfLineMk 0, x)) = (1, x))
    (hC : IsProductSurface e X.link C.surface) (x y : X.sphere.carrier) :
    JoinedIn C.surface.carrier (C.space.inCollar (Manifold.halfLineMk 0, x))
        (C.space.outCollar (Manifold.halfLineMk 0, y)) ↔
      JoinedIn X.link.carrier x y := by
  constructor
  · intro h
    have h' := h.map_continuousOn (f := foot e) (contMDiff_foot _).continuous.continuousOn
    rw [foot, foot, h0, h1] at h'
    exact h'.mono (image_subset_iff.2 fun w hw => (hC.1 w).1 hw)
  · rintro ⟨γ, hγ⟩
    refine ⟨⟨⟨fun t => e.symm (t, γ t), e.symm.continuous.comp (by fun_prop)⟩, ?_, ?_⟩,
      fun t => (hC.1 _).2 ?_⟩
    · exact (congrArg (fun z => e.symm (0, z)) γ.source).trans
        ((congrArg e.symm (h0 x).symm).trans (e.symm_apply_apply _))
    · exact (congrArg (fun z => e.symm (1, z)) γ.target).trans
        ((congrArg e.symm (h1 y).symm).trans (e.symm_apply_apply _))
    · exact mem_of_eq_of_mem (congrArg Prod.snd (e.apply_symm_apply (t, γ t))) (hγ t)

/-- Example: two parallel circles in the unit 3-sphere.  The product of the segment and this link
joins the ends of each circle, and not those of different circles. -/
theorem exists_parallel_circles : ∃ (X : LinkInSphere) (C : Cobordism X X) (x y : X.sphere.carrier),
    x ∈ X.link.carrier ∧ y ∈ X.link.carrier ∧
    JoinedIn C.surface.carrier (C.space.inCollar (Manifold.halfLineMk 0, x))
      (C.space.outCollar (Manifold.halfLineMk 0, x)) ∧
    ¬ JoinedIn C.surface.carrier (C.space.inCollar (Manifold.halfLineMk 0, x))
      (C.space.outCollar (Manifold.halfLineMk 0, y)) := by
  obtain ⟨K, hK, -, x, hx, hxK⟩ := exists_exchanged
  let X : LinkInSphere := ⟨{ carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                             orientation := Manifold.sphereOrientation 3 },
    ⟨Diffeomorph.refl _ _ _⟩, K⟩
  obtain ⟨C, e, h0, h1, hC, -⟩ := exists_cylinder X
  refine ⟨X, C, x, antipode x, hx, ?_, (joinedIn_iff_of_isProductSurface h0 h1 hC _ _).2 (.refl hx),
    fun h => hxK ((joinedIn_iff_of_isProductSurface h0 h1 hC _ _).1 h)⟩
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨_, hK.le (mem_image_of_mem _ hv), rfl⟩

/-- Isotopy relative to the boundary is an equivalence relation. -/
theorem equivalence_equiv :
    Equivalence (Cobordism.Equiv : Cobordism X Y → Cobordism X Y → Prop) := by
  refine ⟨fun C => ?_, fun {C C'} h => ?_, fun {C C' C''} h h' => ?_⟩
  · have e : tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1))
        ((AmbientIsotopy.refl (𝓡∂ (3 + 1)) C.space.carrier).stage 1) '' C.framing = C.framing :=
      (congrArg (· '' C.framing) tangentMap_id).trans (image_id _)
    refine ⟨.refl _ _, .of_forall fun _ _ => rfl, C.surface, C.boundary_surface', C.incoming',
      C.outgoing', e.symm ▸ C.isFraming', ?_, image_id _, mapFrames_id _⟩
    cases C
    congr
    exact e.symm
  · obtain ⟨F, hF, S, hb, hi, ho, hN, rfl, hc, hf⟩ := h
    have e : F.symm.stage 1 ∘ F.stage 1 = id := funext (F.stage 1).symm_apply_apply
    have hd := (F.symm.stage 1).mdifferentiable (by simp)
    have hd' := (F.stage 1).mdifferentiable (by simp)
    have e' : tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.symm.stage 1) ''
        (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.stage 1) '' C.framing) = C.framing := by
      rw [image_image_tangentMap hd hd', e, tangentMap_id, image_id]
    refine ⟨F.symm, hF.mono fun x hx t => (F.stage t).symm_apply_eq.2 (hx t).symm, C.surface,
      C.boundary_surface', C.incoming', C.outgoing', e'.symm ▸ C.isFraming', ?_, ?_, ?_⟩
    · cases C
      congr
      exact e'.symm
    · exact (congrArg _ hc.symm).trans ((image_comp _ _ _).symm.trans (by rw [e, image_id]))
    · rw [mapFrames, ← hf, image_mapFrames hd hd', e, mapFrames_id]
  · obtain ⟨F, hF, S, hb, hi, ho, hN, rfl, hc, hf⟩ := h
    obtain ⟨G, hG, S', hb', hi', ho', hN', rfl, hc', hf'⟩ := h'
    have hd := (G.stage 1).mdifferentiable (by simp)
    have hd' := (F.stage 1).mdifferentiable (by simp)
    have hs : ∀ t, (F.trans G).stage t = G.stage t ∘ F.stage t := fun t => funext fun x =>
      congrArg (fun p => (G.track p).2) (F.track_apply t x)
    have e : tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ((F.trans G).stage 1) '' C.framing =
        tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (G.stage 1) ''
          (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.stage 1) '' C.framing) := by
      rw [hs, image_image_tangentMap hd hd']
    refine ⟨F.trans G, ?_, S', hb', hi', ho', e.symm ▸ hN', ?_, ?_, ?_⟩
    · filter_upwards [hF, hG] with x hx hx' t
      rw [hs, Function.comp_apply, hx, hx']
    · simp only [e]
    · rw [hs, image_comp, hc, hc']
    · rw [hs, ← image_mapFrames hd hd', hf]
      exact hf'

/-- Isotopic cobordisms join the same points of the two links: a point of the link of `X` and one of
the link of `Y` lie in one component of both surfaces or of neither. -/
theorem joinedIn_iff_of_equiv {C C' : Cobordism X Y} (h : C.Equiv C') (x : X.sphere.carrier)
    (y : Y.sphere.carrier) :
    JoinedIn C.surface.carrier (C.space.inCollar (Manifold.halfLineMk 0, x))
        (C.space.outCollar (Manifold.halfLineMk 0, y)) ↔
      JoinedIn C'.surface.carrier (C'.space.inCollar (Manifold.halfLineMk 0, x))
        (C'.space.outCollar (Manifold.halfLineMk 0, y)) := by
  have key : ∀ {C C' : Cobordism X Y}, C.Equiv C' →
      JoinedIn C.surface.carrier (C.space.inCollar (Manifold.halfLineMk 0, x))
        (C.space.outCollar (Manifold.halfLineMk 0, y)) →
      JoinedIn C'.surface.carrier (C'.space.inCollar (Manifold.halfLineMk 0, x))
        (C'.space.outCollar (Manifold.halfLineMk 0, y)) := by
    rintro C C' h hJ
    obtain ⟨ψ, ⟨-, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩, hc, -⟩, -⟩ := h.diffeomorphicRel
    have h0 : (Manifold.halfLineMk 0).1 0 = 0 :=
      (Manifold.halfLineCoord_mk 0).trans (max_self 0)
    rw [← hin (Manifold.halfLineMk 0, x) (h0.trans_lt hε),
      ← hout (Manifold.halfLineMk 0, y) (h0.trans_lt hδ), ← hc]
    exact hJ.map_continuousOn ψ.continuous.continuousOn
  exact ⟨key h, key (equivalence_equiv.symm h)⟩

/-- In the product of the segment and a 3-sphere with the empty link, the empty surface is not
isotopic to a small 2-sphere. -/
theorem exists_not_equiv (X : LinkInSphere) (hX : X.link.tangents = ∅) :
    ∃ C C' : Cobordism X X, C.space = C'.space ∧ C.surface.carrier = ∅ ∧
      C'.surface.carrier.Nonempty ∧ ¬ C.Equiv C' := by
  have hK : X.link.carrier = ∅ := by rw [OrientedFramedLink.carrier, hX, image_empty]
  have hF : X.link.framing = ∅ :=
    image_eq_empty.1 ((Lasagna.proj_image_framing X.link).trans hK)
  obtain ⟨ν⟩ := X.isSphere'
  obtain ⟨S, P, hS, hP, hb, hd, hh⟩ := exists_framedSphere X.sphere ν
  let C : Cobordism X X :=
    { space := cylinder X.sphere
      isProduct' := (Cobordism.cylinder X).isProduct'
      surface := emptySurface _ _
      boundary_surface' := (empty_inter _).symm
      incoming' := ⟨1, one_pos, fun t _ => ⟨fun x => by simp [hK, emptySurface], by simp [hX]⟩⟩
      outgoing' := ⟨1, one_pos, fun t _ => ⟨fun x => by simp [hK, emptySurface], by simp [hX]⟩⟩
      framing := ∅
      isFraming' := ⟨⟨Surface.empty, rfl, rfl, rfl, rfl⟩, ⟨1, one_pos, by simp [hF]⟩,
        ⟨1, one_pos, by simp [hF]⟩⟩ }
  let C' : Cobordism X X :=
    { space := cylinder X.sphere
      isProduct' := (Cobordism.cylinder X).isProduct'
      surface := P
      boundary_surface' := hb.trans hd.inter_eq.symm
      incoming' := ⟨1 / 4, by norm_num, fun t ht => ⟨fun x => by
        simpa [hK] using (hh (t, x) ht).1, by simp [hX]⟩⟩
      outgoing' := ⟨1 / 4, by norm_num, fun t ht => ⟨fun x => by
        simpa [hK] using (hh (t, x) ht).2, by simp [hX]⟩⟩
      framing := S.normal
      isFraming' := ⟨⟨S, hS.1, hS.2.1, hS.2.2, rfl⟩, ⟨1, one_pos, by simp [hF]⟩,
        ⟨1, one_pos, by simp [hF]⟩⟩ }
  refine ⟨C, C', rfl, rfl, hP, fun h => ?_⟩
  obtain ⟨ψ, ⟨-, -, -, hc, -⟩, -⟩ := h.diffeomorphicRel
  exact hP.ne_empty (hc.symm.trans (image_empty _))

/-- An ambient isotopy of the 4-manifold that does not move the points near the boundary carries
each cobordism to an isotopic one. -/
theorem exists_equiv (C : Cobordism X Y) (F : AmbientIsotopy (𝓡∂ (3 + 1)) C.space.carrier)
    (hF : F.FixesNear ((𝓡∂ (3 + 1)).boundary C.space.carrier)) :
    ∃ S : OrientedSurface (𝓡∂ (3 + 1)) C.space.carrier,
      S.carrier = F.stage 1 '' C.surface.carrier ∧
      ∃ hb hi ho N hN, C.Equiv ⟨⟨C.space, C.isProduct', S, hb, hi, ho⟩, N, hN⟩ := by
  obtain ⟨U, hU, hbU, hFU⟩ := eventually_nhdsSet_iff_exists.1 hF
  have hg : ∀ w ∈ U, F.stage 1 w = w := fun w hw => hFU w hw 1
  have hinj : ∀ w, Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.stage 1) w) :=
    fun w => ((F.stage 1).isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) w).injective
  have hT : ∀ p : TangentBundle (𝓡∂ (3 + 1)) C.space.carrier, p.proj ∈ U →
      tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.stage 1) p = p := fun p hp =>
    tangentMap_eq_self_of_eventuallyEq (by filter_upwards [hU.mem_nhds hp] with w hw using hg w hw)
  let S := C.surface.mapImmersion (F.stage 1) (F.stage 1).contMDiff (F.stage 1).injective hinj
  have hcol : ∀ {M : ClosedOrientedManifold 3} {c : EuclideanHalfSpace 1 × M.carrier →
      C.space.carrier} {K : OrientedFramedLink (𝓡 3) M.carrier} {s : ℝ}, Continuous c →
      (∀ x, c (Manifold.halfLineMk 0, x) ∈ (𝓡∂ (3 + 1)).boundary C.space.carrier) →
      (IsProductNearEnd K c s C.surface → IsProductNearEnd K c s S) ∧
      ∀ N, IsFramedNearEnd K c N →
        IsFramedNearEnd K c (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.stage 1) '' N) := by
    intro M c K s hc hb
    obtain ⟨ε, hε, h⟩ := Manifold.exists_forall_halfLineCoord_lt_mem (hU.preimage hc) fun x =>
      hbU (hb x)
    refine ⟨fun ⟨δ, hδ, h'⟩ => ⟨min ε δ, lt_min hε hδ, fun t ht => ⟨fun x => ?_, fun v hv => ?_⟩⟩,
      fun N ⟨δ, hδ, h'⟩ => ⟨min ε δ, lt_min hε hδ, fun t ht v hv => ?_⟩⟩
    · have hx := hg _ (h (t, x) (ht.trans_le (min_le_left _ _)))
      refine Iff.trans ⟨fun hw => ?_, fun hw => ⟨_, hw, hx⟩⟩
        ((h' t (ht.trans_le (min_le_right _ _))).1 x)
      exact (F.stage 1).injective.mem_set_image.1 (mem_of_eq_of_mem hx hw)
    · exact ⟨_, (h' t (ht.trans_le (min_le_right _ _))).2 v hv,
        Prod.ext (hT _ (h (t, v.proj) (ht.trans_le (min_le_left _ _))))
          (hT _ (h (t, v.proj) (ht.trans_le (min_le_left _ _))))⟩
    · exact ⟨_, h' t (ht.trans_le (min_le_right _ _)) v hv,
        hT _ (h (t, v.proj) (ht.trans_le (min_le_left _ _)))⟩
  have hin := fun {K : OrientedFramedLink (𝓡 3) X.sphere.carrier} {s : ℝ} =>
    hcol (K := K) (s := s) C.space.isLocalDiffeomorph_inCollar.contMDiff.continuous fun x =>
      C.space.boundary_eq.ge (Or.inl ⟨_, (Manifold.halfLineCoord_mk 0).trans (max_self 0), rfl⟩)
  have hout := fun {K : OrientedFramedLink (𝓡 3) Y.sphere.carrier} {s : ℝ} =>
    hcol (K := K) (s := s) C.space.isLocalDiffeomorph_outCollar.contMDiff.continuous fun x =>
      C.space.boundary_eq.ge (Or.inr ⟨_, (Manifold.halfLineCoord_mk 0).trans (max_self 0), rfl⟩)
  have hb : S.boundary = S.carrier ∩ (𝓡∂ (3 + 1)).boundary C.space.carrier :=
    (congrArg _ C.boundary_surface').trans ((image_inter (F.stage 1).injective).trans
      (congrArg _ ((F.stage 1).image_boundary (by simp))))
  obtain ⟨⟨P, hP, hPb, hPf, hPN⟩, hNin, hNout⟩ := C.isFraming'
  have hN : IsFraming S (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.stage 1) '' C.framing) :=
    ⟨P.push (F.stage 1), congrArg (F.stage 1 '' ·) hP, congrArg (F.stage 1 '' ·) hPb,
      congrArg (Prod.map (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.stage 1))
        (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.stage 1)) '' ·) hPf,
      congrArg (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (F.stage 1) '' ·) hPN⟩
  exact ⟨S, rfl, hb, hin.1 C.incoming', hout.1 C.outgoing', _,
    ⟨hN, (hin (s := 1)).2 _ hNin, (hout (s := 1)).2 _ hNout⟩, F, hF, S, hb, hin.1 C.incoming',
    hout.1 C.outgoing', ⟨hN, (hin (s := 1)).2 _ hNin, (hout (s := 1)).2 _ hNout⟩, rfl, rfl, rfl⟩

/-- Two cobordisms with a common end can be glued. -/
theorem exists_isGluing (C₁ : Cobordism X Y) (C₂ : Cobordism Y Z) :
    ∃ C : Cobordism X Z, C₁.IsGluing C₂ C :=
  C₁.exists_isGluing C₂

/-- The gluing is unique up to diffeomorphisms that are the identity near the ends. -/
theorem isGluing_iff_diffeomorphicRel {C₁ : Cobordism X Y} {C₂ : Cobordism Y Z} {C : Cobordism X Z}
    (h : C₁.IsGluing C₂ C) (C' : Cobordism X Z) : C₁.IsGluing C₂ C' ↔ C.DiffeomorphicRel C' :=
  ⟨fun h' => h.diffeomorphicRel h' (.refl C₁) (.refl C₂), h.of_diffeomorphicRel⟩

/-- Both hold without the framings. -/
theorem exists_isGluingBy (C₁ : OrientedCobordism X Y) (C₂ : OrientedCobordism Y Z) :
    ∃ C : OrientedCobordism X Z, ∀ C', (∃ j₁ j₂, C₁.IsGluingBy C₂ C' j₁ j₂) ↔
      ∃ ψ, C.IsDiffeomorphism C' ψ := by
  obtain ⟨C, j₁, j₂, h, -⟩ := C₁.exists_isGluingBy C₂
  refine ⟨C, fun C' => ⟨fun ⟨k₁, k₂, h'⟩ => ?_, fun ⟨ψ, hψ⟩ => ⟨_, _, h.of_isDiffeomorphism hψ⟩⟩⟩
  obtain ⟨ψ, hψ, -⟩ := h.exists_isDiffeomorphism h' C₁.isDiffeomorphism_refl
    C₂.isDiffeomorphism_refl
  exact ⟨ψ, hψ⟩

/-- Gluing is associative. -/
theorem isGluing_assoc {U : LinkInSphere} {C₁ : Cobordism X Y} {C₂ : Cobordism Y Z}
    {C₃ : Cobordism Z U} {C₁₂ : Cobordism X Z} {C₂₃ : Cobordism Y U} {C : Cobordism X U}
    (h₁₂ : C₁.IsGluing C₂ C₁₂) (h₂₃ : C₂.IsGluing C₃ C₂₃) (h : C₁₂.IsGluing C₃ C) :
    C₁.IsGluing C₂₃ C :=
  h₁₂.assoc h₂₃ h

/-- A gluing joins a point of the link of `X` with one of the link of `Z` if its parts join them
with one point of the link of `Y`. -/
theorem joinedIn_of_isGluing {C₁ : Cobordism X Y} {C₂ : Cobordism Y Z} {C : Cobordism X Z}
    (h : C₁.IsGluing C₂ C) {x : X.sphere.carrier} {y : Y.sphere.carrier} {z : Z.sphere.carrier}
    (h₁ : JoinedIn C₁.surface.carrier (C₁.space.inCollar (Manifold.halfLineMk 0, x))
      (C₁.space.outCollar (Manifold.halfLineMk 0, y)))
    (h₂ : JoinedIn C₂.surface.carrier (C₂.space.inCollar (Manifold.halfLineMk 0, y))
      (C₂.space.outCollar (Manifold.halfLineMk 0, z))) :
    JoinedIn C.surface.carrier (C.space.inCollar (Manifold.halfLineMk 0, x))
      (C.space.outCollar (Manifold.halfLineMk 0, z)) := by
  obtain ⟨j₁, j₂, ⟨hj, hc, -⟩, -⟩ := h
  obtain ⟨ε, hε, hin⟩ := hj.exists_inCollar
  obtain ⟨δ, hδ, hout⟩ := hj.exists_outCollar
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := (Manifold.halfLineCoord_mk 0).trans (max_self 0)
  have h₁' := (h₁.map_continuousOn (f := j₁) hj.continuous_left.continuousOn).mono
    (subset_union_left.trans hc.ge)
  have h₂' := (h₂.map_continuousOn (f := j₂) hj.continuous_right.continuousOn).mono
    (subset_union_right.trans hc.ge)
  rw [hin _ (h0.trans_lt hε), (hj.eq_iff _ _).2 ⟨y, rfl, rfl⟩] at h₁'
  rw [hout _ (h0.trans_lt hδ)] at h₂'
  exact h₁'.trans h₂'

end FurtherTheorems.LinksInSpheres.CobordismSanity
