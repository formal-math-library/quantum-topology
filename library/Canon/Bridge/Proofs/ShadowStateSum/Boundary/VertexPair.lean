/-
The pair of balls at a vertex of a shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Rim

/-!
# The pair of balls at a vertex

The corner at a vertex is cut by the two halves into two balls.  On either sphere the discs of
the edges at the midpoints are the nodes and the corners over the triangles the bands; the rest
is where the balls meet.

## Main results

* `Canon.ShadowRow.exists_vertexPair`: the pair, with its nodes, bands and coordinates.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
  Topology

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {X : Set E} {v : E} {A : Bool → Set E}

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The place of a point of the boundary sphere of a half, on the unit sphere. -/
private theorem exists_sphereCoord (h : IsVertexCut K X v A) (b : Bool) :
    ∃ T : E → E3, ContinuousOn T (cornerPiece K X v ∩ A b) ∧
      BijOn T (cornerPiece K X v ∩ A b) (closedBall 0 1) ∧
      ∀ x ∈ cornerPiece K X v ∩ A b, (‖T x‖ = 1 ↔ x ∈ cornerSphere K X v A b) := by
  obtain ⟨ψ, hψc, hψ, hψs⟩ := h.exists_cornerBall b
  have hinv : LeftInvOn ψ (invFunOn ψ (closedBall 0 1)) (cornerPiece K X v ∩ A b) :=
    hψ.surjOn.rightInvOn_invFunOn
  refine ⟨invFunOn ψ (closedBall 0 1),
    (Canon.continuousOn_invFunOn (isCompact_closedBall _ _) hψc hψ.injOn).mono
      hψ.image_eq.superset, ⟨fun x hx => invFunOn_mem (hψ.surjOn hx), hinv.injOn, fun y hy => ?_⟩,
    fun x hx => ?_⟩
  · exact ⟨ψ y, hψ.mapsTo hy, hψ.injOn.leftInvOn_invFunOn hy⟩
  · rw [← hψs, ← mem_sphere_zero_iff_norm]
    refine ⟨fun hs => ⟨_, hs, hinv hx⟩, fun ⟨y, hy, e⟩ => ?_⟩
    rwa [← e, hψ.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hy)]

/-- **The pair of balls at a vertex.**  The halves of the corner are two balls meeting in the free
part of a figure on their spheres, whose nodes are the discs of the edges at their midpoints and
whose bands are the corners over the triangles, in the coordinates of the place along the path
and the angle.  Both spheres carry the same figure, which is not all of them. -/
theorem exists_vertexPair (h : IsVertexCut K X v A)
    {ends : facesAt K X v 3 → Bool → facesAt K X v 2} {θ : facesAt K X v 3 → Bool → E → ℝ}
    (hθ : IsVertexAngles A ends θ) :
    ∃ P : BallPair E (facesAt K X v 2) (facesAt K X v 3),
      (∀ b, P.side b = cornerPiece K X v ∩ A b) ∧ P.figure true = P.figure false ∧
      (∀ b, (P.figure b).ends = ends) ∧ (∀ b, (P.figure b).support ≠ univ) ∧
      P.support = cornerPiece K X v ∧
      (∀ e : facesAt K X v 2, P.nodePart e = levelFibre K X e) ∧
      (∀ t : facesAt K X v 3, P.bandPart t = cornerPiece K X v ∩ levelPiece K X t) ∧
      ∀ b (t : facesAt K X v 3), ∀ x ∈ bandSet K X v A t b,
        P.bandCoord b t x = pathCoord ends θ t b x := by
  classical
  have : Nonempty E := ⟨0⟩
  obtain ⟨g, hg⟩ := hθ.exists_sphereMap h
  choose T hTc hT hTs using exists_sphereCoord h
  let side : Bool → Set E := fun b => cornerPiece K X v ∩ A b
  let Sph : Bool → Set E := cornerSphere K X v A
  have hSph : ∀ b, Sph b ⊆ side b := fun b x hx => hx.1
  have hcomp : ∀ b, IsCompact (side b) := fun b => h.isCompact_cornerPiece.inter_right (h.isClosed_side b)
  -- the two spheres as the unit sphere
  let U : Bool → TwoSphere → E := fun b s => invFunOn (T b) (side b) s
  have hUm : ∀ b (s : TwoSphere), U b s ∈ side b ∧ T b (U b s) = s := fun b s =>
    ⟨invFunOn_mem ((hT b).surjOn (sphere_subset_closedBall s.2)),
      invFunOn_eq ((hT b).surjOn (sphere_subset_closedBall s.2))⟩
  have hUs : ∀ b (s : TwoSphere), U b s ∈ Sph b := fun b s =>
    (hTs b _ (hUm b s).1).1 (by rw [(hUm b s).2]; exact mem_sphere_zero_iff_norm.1 s.2)
  have hUc : ∀ b, Continuous (U b) := fun b =>
    ((Canon.continuousOn_invFunOn (hcomp b) (hTc b) (hT b).injOn).mono
      ((sphere_subset_closedBall).trans (hT b).image_eq.superset)).domRestrict
  let M : Bool → TwoSphere → TwoSphere := fun b s =>
    ⟨T (!b) (g b (U b s)), mem_sphere_zero_iff_norm.2
      ((hTs (!b) _ (hSph _ ((hg b).2.1 (hUs b s)))).2 ((hg b).2.1 (hUs b s)))⟩
  have hUT : ∀ b, ∀ x ∈ side b, ∀ s : TwoSphere, (s : E3) = T b x → U b s = x := fun b x hx s e =>
    (hT b).injOn (hUm b s).1 hx ((hUm b s).2.trans e)
  have hM : ∀ b s, M (!b) (M b s) = s := fun b s => by
    refine Subtype.ext ?_
    show T (!!b) (g (!b) (U (!b) (M b s))) = _
    rw [hUT (!b) _ (hSph _ ((hg b).2.1 (hUs b s))) _ rfl, (hg b).2.2.1 _ (hUs b s), Bool.not_not]
    exact (hUm b s).2
  have hMc : ∀ b, Continuous (M b) := fun b => by
    refine Continuous.subtype_mk ?_ _
    exact (hTc (!b)).comp_continuous ((hg b).1.comp_continuous (hUc b) (hUs b))
      fun s => hSph _ ((hg b).2.1 (hUs b s))
  let H : TwoSphere ≃ₜ TwoSphere :=
    { toFun := M false, invFun := M true, left_inv := hM false, right_inv := hM true
      continuous_toFun := hMc false, continuous_invFun := hMc true }
  -- the charts of the balls
  let toBall : Bool → E → E3 := fun b =>
    cond b (T true) fun x => radialHomeomorph H (T false x)
  let G : Bool → E → E := fun b => cond b id (g false)
  have hG : ∀ b, ∀ x ∈ Sph b, G b x ∈ Sph true ∧ toBall b x = T true (G b x) := by
    intro b x hx
    cases b
    · refine ⟨(hg false).2.1 hx, ?_⟩
      let s : TwoSphere := ⟨T false x, mem_sphere_zero_iff_norm.2 ((hTs false x (hSph _ hx)).2 hx)⟩
      show radialHomeomorph H (s : E3) = _
      rw [radialHomeomorph_coe]
      show T true (g false (U false s)) = _
      rw [hUT false x (hSph _ hx) s rfl]
      rfl
    · exact ⟨hx, rfl⟩
  have hGinj : ∀ b, InjOn (G b) (Sph b) := fun b => by
    cases b
    exacts [fun x hx y hy e => by rw [← (hg false).2.2.1 x hx, ← (hg false).2.2.1 y hy,
      show g false x = g false y from e], injOn_id _]
  have hGfix : ∀ b, ∀ x ∈ cornerPiece K X v ∩ A b, x ∈ A (!b) → G b x = x := fun b x hx hx' => by
    cases b
    exacts [(hg false).2.2.2.1 x ⟨hx, hx'⟩, rfl]
  have hnorm : ∀ b, ∀ x ∈ side b, (‖toBall b x‖ = 1 ↔ x ∈ Sph b) := fun b x hx => by
    cases b
    · show ‖radialHomeomorph H (T false x)‖ = 1 ↔ _
      rw [norm_radialHomeomorph]
      exact hTs false x hx
    · exact hTs true x hx
  -- the charts of the figure, taken on the positive side
  choose d hdc hd hds using fun e : facesAt K X v 2 => h.exists_discMap e.2 true
  let β : facesAt K X v 3 → ℝ × ℝ → E := fun t =>
    invFunOn (pathCoord ends θ t true) (bandSet K X v A t true)
  have hβm : ∀ t : facesAt K X v 3, ∀ p ∈ bandDomain, β t p ∈ bandSet K X v A t true ∧
      pathCoord ends θ t true (β t p) = p := fun t p hp =>
    ⟨invFunOn_mem ((hθ.bijOn_pathCoord h t true).surjOn hp),
      invFunOn_eq ((hθ.bijOn_pathCoord h t true).surjOn hp)⟩
  have hbandS : ∀ (t : facesAt K X v 3) b, bandSet K X v A t b ⊆ Sph b := fun t b x hx =>
    ⟨⟨hx.1.1, hx.2⟩, .inr (.inr (mem_iUnion₂.2 ⟨t, t.2, hx.1.2⟩))⟩
  have hnodeS : ∀ (e : facesAt K X v 2) b, levelFibre K X e ∩ A b ⊆ Sph b := fun e b x hx =>
    ⟨⟨levelFibre_subset_cornerPiece e.2 hx.1, hx.2⟩, .inr (.inl (mem_iUnion₂.2 ⟨e, e.2, hx.1⟩))⟩
  let o : E3 → TwoSphere := fun y =>
    if hy : ‖y‖ = 1 then ⟨y, mem_sphere_zero_iff_norm.2 hy⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩
  let place : E → TwoSphere := fun x => o (T true x)
  have hplace : ∀ x ∈ Sph true, (place x : E3) = T true x := fun x hx => by
    simp only [place, o, dif_pos ((hTs true x (hSph _ hx)).2 hx)]
  have hplc : ContinuousOn place (Sph true) :=
    IsEmbedding.subtypeVal.continuousOn_iff.2 (((hTc true).mono (hSph true)).congr hplace)
  have hpli : InjOn place (Sph true) := fun x hx y hy e =>
    (hT true).injOn (hSph _ hx) (hSph _ hy) (by rw [← hplace x hx, e, hplace y hy])
  let F : RibbonFigure TwoSphere (facesAt K X v 2) (facesAt K X v 3) :=
    { node := fun e z => place (d e z)
      band := fun t p => place (β t p)
      ends := ends
      continuousOn_node := fun e => hplc.comp (hdc e) fun z hz => hnodeS e true ((hd e).mapsTo hz)
      injOn_node := fun e => hpli.comp (hd e).injOn fun z hz => hnodeS e true ((hd e).mapsTo hz)
      continuousOn_band := fun t => hplc.comp
        ((Canon.continuousOn_invFunOn (IsVertexAngles.isCompact_bandSet h t true)
          (hθ.continuousOn_pathCoord h t true) (hθ.bijOn_pathCoord h t true).injOn).mono
          (hθ.bijOn_pathCoord h t true).image_eq.superset) fun p hp => hbandS t true (hβm t p hp).1
      injOn_band := fun t => hpli.comp (fun p hp q hq e => by
        rw [← (hβm t p hp).2, ← (hβm t q hq).2]; exact congrArg _ e)
        fun p hp => hbandS t true (hβm t p hp).1
      disjoint_node := fun e e' hne => by
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e2⟩
        have := hpli (hnodeS e' true ((hd e').mapsTo hw)) (hnodeS e true ((hd e).mapsTo hz)) e2
        exact hne.symm (Subtype.ext (Finset.eq_of_subset_of_card_le (subset_of_mem_levelFibre e'.2.1 h.card_le ⟨((hd e').mapsTo hw).1, this ▸ ((hd e).mapsTo hz).1.1⟩)
            (by rw [e.2.2.2, e'.2.2.2])))
      disjoint_band := fun t t' hne => by
        refine disjoint_left.2 ?_
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e2⟩
        have hx := (hβm t p hp).1
        have hx' := hpli (hbandS t' true (hβm t' q hq).1) (hbandS t true hx) e2 ▸ (hβm t' q hq).1
        exact hne (Subtype.ext (eq_of_mem_inter h.card_le t.2 t'.2 hx.1.2 hx'.1.2))
      band_end := fun t b a ha => by
        obtain ⟨hm, hc⟩ := hβm t (endTime b, a) ⟨endTime_mem b, ha⟩
        have hfib : β t (endTime b, a) ∈ levelFibre K X (ends t b : Finset E) :=
          (hθ.mem_levelFibre_iff h (ends t b) hm).2 ⟨b, rfl, by rw [hc]⟩
        obtain ⟨z, hz, e⟩ := (hds (ends t b)).superset ⟨⟨hfib, hm.2⟩,
          .inr (mem_iUnion₂.2 ⟨t, t.2, hm.1.2⟩)⟩
        exact ⟨z, hz, congrArg place e⟩
      band_node := fun t e p hp => by
        rintro ⟨z, hz, e2⟩
        obtain ⟨hm, hc⟩ := hβm t p hp
        have := hpli (hnodeS e true ((hd e).mapsTo hz)) (hbandS t true hm) e2
        obtain ⟨s, hs, he⟩ := (hθ.mem_levelFibre_iff h e hm).1 (this ▸ ((hd e).mapsTo hz).1)
        rw [hc] at he
        exact ⟨s, he, hs⟩ }
  have hband : ∀ (t : facesAt K X v 3), ∀ x ∈ bandSet K X v A t true, x ∉ A false →
      ((∀ n, ∀ z ∈ ball (0 : ℂ) 1, F.node n z ≠ place x) ∧
        ∀ e, ∀ p ∈ RibbonFigure.openBand, F.band e p ≠ place x) → False := by
    intro t x hx hA hf
    obtain ⟨h1, h2, h3⟩ := (hθ.bijOn_pathCoord h t true).mapsTo hx
    have hne : ¬ ((pathCoord ends θ t true x).2 = -1 ∨ (pathCoord ends θ t true x).2 = 1) :=
      fun h' => hA ((hθ.pathCoord_snd_iff h hx).1 h')
    rw [not_or] at hne
    exact hf.2 t _ ⟨h1, h2.lt_of_ne' hne.1, h3.lt_of_ne hne.2⟩
      (congrArg place ((hθ.bijOn_pathCoord h t true).injOn.leftInvOn_invFunOn hx))
  have hfree : ∀ x ∈ Sph true, place x ∈ F.free ↔ x ∈ A false := by
    intro x hx
    rw [F.mem_free_iff]
    constructor
    · intro hf
      by_contra hA
      rcases hx.2 with h' | h' | h'
      · exact hA h'
      · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 h'
        obtain ⟨z, hz, rfl⟩ := (hd ⟨e, he⟩).surjOn ⟨hxe, hx.1.2⟩
        rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
        · exact hf.1 ⟨e, he⟩ z (mem_ball_zero_iff.2 hlt) rfl
        · rcases ((hds ⟨e, he⟩).subset
            (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 heq))).2 with h'' | h''
          · exact hA h''
          · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 h''
            exact hband ⟨t, ht⟩ _ ⟨⟨hx.1.1, hxt⟩, hx.1.2⟩ hA hf
      · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 h'
        exact hband ⟨t, ht⟩ x ⟨⟨hx.1.1, hxt⟩, hx.1.2⟩ hA hf
    · intro hA
      refine ⟨fun e z hz he => ?_, fun t p hp he => ?_⟩
      · have := hpli (hnodeS e true ((hd e).mapsTo (ball_subset_closedBall hz))) hx he
        obtain ⟨w, hw, hwz⟩ := (hds e).superset
          ⟨(hd e).mapsTo (ball_subset_closedBall hz), .inl (this.symm ▸ hA)⟩
        rw [(hd e).injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
        exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
      · obtain ⟨hm, hc⟩ := hβm t p (RibbonFigure.openBand_subset hp)
        have := hpli (hbandS t true hm) hx he
        rcases (hθ.pathCoord_snd_iff h hm).2 (this.symm ▸ hA) with h' | h' <;> rw [hc] at h'
        exacts [hp.2.1.ne' h', hp.2.2.ne h']
  have hfree' : ∀ b, ∀ x ∈ side b, (x ∈ side (!b) ↔ toBall b x ∈ Subtype.val '' F.free) := by
    intro b x hx
    refine ⟨fun hx' => ?_, fun ⟨s, hs, e⟩ => ⟨hx.1, ?_⟩⟩
    · have hxs : x ∈ Sph b := ⟨hx, .inl hx'.2⟩
      obtain ⟨h1, h2⟩ := hG b x hxs
      rw [hGfix b x hx hx'.2] at h1 h2
      have hAf : x ∈ A false := by cases b; exacts [hx.2, hx'.2]
      exact ⟨place x, (hfree x h1).2 hAf, (hplace x h1).trans h2.symm⟩
    · have hxs : x ∈ Sph b := (hnorm b x hx).1 (e ▸ mem_sphere_zero_iff_norm.1 s.2)
      obtain ⟨h1, h2⟩ := hG b x hxs
      have hs' : s = place (G b x) := Subtype.ext (by rw [hplace _ h1, ← h2, e])
      have hAf := (hfree _ h1).1 (hs' ▸ hs)
      cases b
      · -- the image is common, so it is the point itself
        have hy : G false x ∈ cornerPiece K X v ∩ A false := ⟨h1.1.1, hAf⟩
        have := hGinj false (x₁ := G false x) ⟨hy, .inl h1.1.2⟩ hxs (hGfix false _ hy h1.1.2)
        exact this ▸ h1.1.2
      · exact hAf
  have htoBall : ∀ b, ContinuousOn (toBall b) (side b) ∧ BijOn (toBall b) (side b) (closedBall 0 1) := by
    intro b
    cases b
    · refine ⟨(radialHomeomorph H).continuous.comp_continuousOn (hTc false), ?_⟩
      have : BijOn (radialHomeomorph H) (closedBall 0 1) (closedBall (0 : E3) 1) :=
        ⟨fun y hy => by simpa using hy, (radialHomeomorph H).injective.injOn, fun y hy =>
          ⟨(radialHomeomorph H).symm y, by
            rw [mem_closedBall_zero_iff, ← norm_radialHomeomorph H, Homeomorph.apply_symm_apply,
              ← mem_closedBall_zero_iff]
            exact hy, Homeomorph.apply_symm_apply _ _⟩⟩
      exact this.comp (hT false)
    · exact ⟨hTc true, hT true⟩
  let P : BallPair E (facesAt K X v 2) (facesAt K X v 3) :=
    { side := side
      toBall := toBall
      figure := fun _ => F
      isCompact_side := hcomp
      continuousOn_toBall := fun b => (htoBall b).1
      bijOn_toBall := fun b => (htoBall b).2
      free_eq := rfl
      isClosed_free := by
        have : F.free = place '' (cornerPiece K X v ∩ A true ∩ A false) := by
          refine Subset.antisymm (fun s hs => ?_) (image_subset_iff.2 fun x hx =>
            (hfree x ⟨hx.1, .inl hx.2⟩).2 hx.2)
          have hs' : place (U true s) = s := Subtype.ext (by rw [hplace _ (hUs true s), (hUm true s).2])
          exact ⟨_, ⟨(hUm true s).1, (hfree _ (hUs true s)).1 (hs'.symm ▸ hs)⟩, hs'⟩
        rw [this]
        exact (((hcomp true).inter_right (h.isClosed_side false)).image_of_continuousOn
          (hplc.mono fun x hx => (⟨hx.1, .inl hx.2⟩ : x ∈ Sph true))).isClosed
      ends_eq := rfl
      band_side := fun _ _ _ _ => rfl
      mem_other_iff := hfree'
      toBall_eq := fun x ⟨ht, hf⟩ => by
        show toBall true x = toBall false x
        rw [(hG false x ⟨hf, .inl ht.2⟩).2, hGfix false x hf ht.2]
        rfl }
  have hsupp : P.support = cornerPiece K X v := by
    refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) fun x hx => ?_
    obtain ⟨b, hb⟩ := h.cornerPiece_mem_side_or hx
    cases b
    exacts [.inr ⟨hx, hb⟩, .inl ⟨hx, hb⟩]
  have hne : F.support ≠ univ := by
    obtain ⟨x, hx, hxA, hx0⟩ := h.exists_free_point
    have hxS : x ∈ Sph true := ⟨⟨levelPiece_singleton_subset h.mem hx, hxA true⟩, .inl (hxA false)⟩
    -- the weights are more than those of the point
    have key : ∀ s : Finset E, (s : Set E) ⊆ X → 1 < s.card → x ∉ levelPiece K X s := fun s hs h1 hxs => by
      obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne h1 v
      have := hxs.2.1 u hu
      rw [hx0 u (hs hu) huv] at this
      norm_num at this
    intro he
    rcases he.symm.subset (mem_univ (place x)) with hm | hm
    · obtain ⟨e, z, hz, e'⟩ := mem_iUnion.1 hm
      have := hpli (hnodeS e true ((hd e).mapsTo hz)) hxS e'
      exact key e e.2.1.2 (by rw [e.2.2.2]; norm_num) (this ▸ ((hd e).mapsTo hz).1.1)
    · obtain ⟨t, p, hp, e'⟩ := mem_iUnion.1 hm
      have := hpli (hbandS t true (hβm t p hp).1) hxS e'
      exact key t t.2.1.2 (by rw [t.2.2.2]; norm_num) (this ▸ (hβm t p hp).1.1.2)
  -- what lies over a node and over a band
  have hback : ∀ b, ∀ x ∈ side b, ∀ y ∈ Sph true,
      (toBall b x = place y ↔ x ∈ Sph b ∧ G b x = y) := by
    intro b x hx y hy
    refine ⟨fun e => ?_, fun ⟨hxs, e⟩ => by rw [(hG b x hxs).2, e, hplace y hy]⟩
    have hxs : x ∈ Sph b := (hnorm b x hx).1 (by rw [e]; exact mem_sphere_zero_iff_norm.1 (place y).2)
    obtain ⟨h1, h2⟩ := hG b x hxs
    exact ⟨hxs, (hT true).injOn (hSph _ h1) (hSph _ hy) (by rw [← h2, e, hplace y hy])⟩
  have hGnode : ∀ b (e : facesAt K X v 2), ∀ x ∈ Sph b,
      (G b x ∈ levelFibre K X e ∩ A true ↔ x ∈ levelFibre K X e ∩ A b) := fun b e x hx => by
    cases b
    · refine ⟨fun h' => ?_, fun h' => (hg false).2.2.2.2.1 e h'⟩
      have := (hg true).2.2.2.2.1 e h'
      rwa [show G false x = g false x from rfl,
        show g true (g false x) = x from (hg false).2.2.1 x hx] at this
    · exact Iff.rfl
  have hGband : ∀ b (t : facesAt K X v 3), ∀ x ∈ Sph b,
      (G b x ∈ bandSet K X v A t true ↔ x ∈ bandSet K X v A t b) ∧
        (x ∈ bandSet K X v A t b → pathCoord ends θ t true (G b x) = pathCoord ends θ t b x) :=
    fun b t x hx => by
    cases b
    · refine ⟨⟨fun h' => ?_, fun h' => ((hg false).2.2.2.2.2 t x h').1⟩,
        fun h' => ((hg false).2.2.2.2.2 t x h').2⟩
      have := ((hg true).2.2.2.2.2 t _ h').1
      rwa [show G false x = g false x from rfl,
        show g true (g false x) = x from (hg false).2.2.1 x hx] at this
    · exact ⟨Iff.rfl, fun _ => rfl⟩
  refine ⟨P, fun b => rfl, rfl, fun b => rfl, fun _ => hne, hsupp, fun e => ?_, fun t => ?_,
    fun b t x hx => ?_⟩
  · ext x
    constructor
    · rintro ⟨b, hxb, z, hz, e'⟩
      obtain ⟨hxs, e''⟩ := (hback b x hxb _ (hnodeS e true ((hd e).mapsTo hz))).1 e'
      exact ((hGnode b e x hxs).1 (e'' ▸ (hd e).mapsTo hz)).1
    · intro hxe
      obtain ⟨b, hb⟩ := h.cornerPiece_mem_side_or (levelFibre_subset_cornerPiece e.2 hxe)
      have hxs := hnodeS e b ⟨hxe, hb⟩
      obtain ⟨z, hz, e'⟩ := (hd e).surjOn ((hGnode b e x hxs).2 ⟨hxe, hb⟩)
      exact ⟨b, hSph b hxs, z, hz,
        (hback b x (hSph b hxs) _ (hnodeS e true ((hd e).mapsTo hz))).2 ⟨hxs, e'.symm⟩⟩
  · ext x
    constructor
    · rintro ⟨b, hxb, p, hp, e'⟩
      obtain ⟨hxs, e''⟩ := (hback b x hxb _ (hbandS t true (hβm t p hp).1)).1 e'
      exact ((hGband b t x hxs).1.1 (e'' ▸ (hβm t p hp).1)).1
    · intro hxt
      obtain ⟨b, hb⟩ := h.cornerPiece_mem_side_or hxt.1
      have hxs := hbandS t b ⟨hxt, hb⟩
      have hm := (hGband b t x hxs).1.2 ⟨hxt, hb⟩
      have hp := (hθ.bijOn_pathCoord h t true).mapsTo hm
      exact ⟨b, hSph b hxs, _, hp, (hback b x (hSph b hxs) _ (hbandS t true (hβm t _ hp).1)).2
        ⟨hxs, ((hθ.bijOn_pathCoord h t true).injOn (hβm t _ hp).1 hm (hβm t _ hp).2).symm⟩⟩
  · have hxs := hbandS t b hx
    have hm := (hGband b t x hxs).1.2 hx
    have hp := (hθ.bijOn_pathCoord h t true).mapsTo hm
    rw [← (hGband b t x hxs).2 hx]
    refine P.bandCoord_eq hp ((hback b x (hSph b hxs) _ (hbandS t true (hβm t _ hp).1)).2 ⟨hxs, ?_⟩)
    exact ((hθ.bijOn_pathCoord h t true).injOn (hβm t _ hp).1 hm (hβm t _ hp).2).symm

end Canon.ShadowRow

end
