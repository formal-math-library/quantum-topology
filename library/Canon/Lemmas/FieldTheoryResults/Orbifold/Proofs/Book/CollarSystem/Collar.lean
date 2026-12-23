/-
The collar system of a smooth pattern.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Regular
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.BottomEnd
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.DistinctVertices
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.EndGerms
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagSigns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Oriented

/-!
# The collar system of a smooth pattern

The straight collar system of a pattern has the flags at the lower end and the pattern at the
upper one.  The motion that makes the flags smooth, run backwards along the height, and then an
isotopy that keeps both ends make it regular.  Both together are a motion of the cylinder from
the identity that fixes the upper end pointwise.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.isBottom_straightCollar`: the flags are the lower end.
* `FieldTheoryResults.Orbifold.exists_homotopy_pushCylinder`: the push is a motion keeping the upper end.
* `FieldTheoryResults.Orbifold.SurfacePattern.exists_collarSystem`: the regular collar system.
-/

open Set Function DefectTQFT
open scoped Manifold ContDiff unitInterval Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {S : BordismB.ClosedOrientedManifold 2}

namespace SurfacePattern

variable (P : SurfacePattern S) (above below : S.carrier)

/-- The lower face over a flag in the straight collar system. -/
def straightBottom (f : Fin P.card × Fin 6) : Fin (P.straightCollar above below).card × Fin 4 :=
  P.layerOldFace above (P.layerOldFace below (P.flagBottomFace f))

/-- **The flags are the lower end of the straight collar system.** -/
theorem isBottom_straightCollar :
    IsBottom (P.straightCollar above below) P.flagComplex (P.straightBottom above below) :=
  P.isBottom_vertexLayer (P.isTop_innerLayer below)
    (P.isBottom_vertexLayer P.isTop_flagCylinder P.isBottom_flagCylinder)

end SurfacePattern

/-- The push of a motion from the identity is the end of a motion of the cylinder that keeps
the boundary, and the upper end pointwise. -/
theorem exists_homotopy_pushCylinder (H : C(I × S.carrier, S.carrier))
    (hH : ∀ t, Bijective fun x => H (t, x)) (h0 : ∀ x, H (0, x) = x) :
    ∃ K : (ContinuousMap.id (BordismB.cylinder S).carrier).Homotopy
        (pushCylinder H hH : C((BordismB.cylinder S).carrier, (BordismB.cylinder S).carrier)),
      (∀ t, Bijective fun x => K (t, x)) ∧
      (∀ t, ∀ x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier,
        K (t, x) ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier) ∧
      ∀ t z, K (t, (BordismB.cylinder S).outEnd z) = (BordismB.cylinder S).outEnd z := by
  set e := BordismB.cylinderDiffeomorph S
  let G : C(I × (BordismB.cylinder S).carrier, (BordismB.cylinder S).carrier) :=
    ⟨fun p => cylinderLevel S ((e p.2).1, H (p.1 * σ (e p.2).1, (e p.2).2)), by fun_prop⟩
  have hG : ∀ (t s : I) (x : S.carrier),
      G (t, cylinderLevel S (s, x)) = cylinderLevel S (s, H (t * σ s, x)) := fun t s x => by
    show cylinderLevel S (_, H (_, _)) = _
    rw [SurfacePattern.cylinderDiffeomorph_level]
  refine ⟨⟨G, fun w => ?_, fun w => ?_⟩, fun t => ⟨fun v w hvw => ?_, fun w => ?_⟩,
    fun t w hw => ?_, fun t z => ?_⟩
  · obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective w
    exact (hG 0 s x).trans (by rw [zero_mul, h0]; rfl)
  · obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective w
    exact (hG 1 s x).trans (by rw [one_mul]; exact (pushCylinder_level H hH s x).symm)
  · obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective v
    obtain ⟨⟨s', y⟩, rfl⟩ := bijective_cylinderLevel.surjective w
    have h := bijective_cylinderLevel.injective ((hG t s x).symm.trans (hvw.trans (hG t s' y)))
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    rw [(hH (t * σ s)).injective h]
  · obtain ⟨⟨s, y⟩, rfl⟩ := bijective_cylinderLevel.surjective w
    obtain ⟨x, rfl⟩ := (hH (t * σ s)).surjective y
    exact ⟨cylinderLevel S (s, x), hG t s x⟩
  · obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective w
    show G (t, _) ∈ _
    rw [hG, cylinderLevel_mem_boundary_iff]
    exact (cylinderLevel_mem_boundary_iff s x).1 hw
  · show G (t, _) = _
    rw [← cylinderLevel_one, hG,
      show σ (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 0 from unitInterval.symm_one, mul_zero, h0]

namespace SurfacePattern

variable {P : SurfacePattern S} {T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}

/-- A map that fixes the boundary pointwise keeps the upper end. -/
theorem IsTop.map_fixed {face : Fin P.card → Fin T.card × Fin 4} (hT : P.IsTop T face)
    (e : (BordismB.cylinder S).carrier ≃ₜ (BordismB.cylinder S).carrier)
    (he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)
    (hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier, e x = x) :
    P.IsTop (T.map e he) face where
  isGlued x x' h := hT.isGlued x x' (e.injective h)
  injective := hT.injective
  mate_eq_none := hT.mate_eq_none
  cell_apply i q := by
    show e (T.cell _ _) = _
    rw [hT.cell_apply]
    exact hfix _ ((cylinderLevel_mem_boundary_iff _ _).2 (.inr rfl))
  outgoing_eq := hT.outgoing_eq
  eq_face_or a ha := (hT.eq_face_or a ha).imp_right fun h q => by
    show ((BordismB.cylinderDiffeomorph S (e (T.cell _ _))).1 : ℝ) = 0
    obtain ⟨⟨s, x⟩, hsx⟩ := bijective_cylinderLevel.surjective
      (T.cell a.1 (stdSimplex.map a.2.succAbove q))
    have hs := h q
    rw [← hsx, cylinderDiffeomorph_level] at hs
    rw [← hsx, hfix _ ((cylinderLevel_mem_boundary_iff _ _).2 (.inl hs)), cylinderDiffeomorph_level]
    exact hs

end SurfacePattern

/-- A map that fixes the boundary pointwise keeps the lower end. -/
theorem IsBottom.map_fixed {F : Type} {T : TetraSystem (BordismB.cylinder S).carrier
      ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)} {K : FlagComplex S.carrier F}
    {low : F → Fin T.card × Fin 4} (hB : IsBottom T K low)
    (e : (BordismB.cylinder S).carrier ≃ₜ (BordismB.cylinder S).carrier)
    (he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)
    (hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier, e x = x) :
    IsBottom (T.map e he) K low where
  injective := hB.injective
  mate_eq_none := hB.mate_eq_none
  cell_apply f q := by
    show e (T.cell _ _) = _
    rw [hB.cell_apply]
    exact hfix _ ((cylinderLevel_mem_boundary_iff _ _).2 (.inl rfl))
  outgoing_eq := hB.outgoing_eq
  exists_of_height a ha h := hB.exists_of_height a ha fun q => by
    obtain ⟨⟨s, x⟩, hsx⟩ := bijective_cylinderLevel.surjective
      (T.cell a.1 (stdSimplex.map a.2.succAbove q))
    rw [← hsx, SurfacePattern.cylinderDiffeomorph_level]
    have hq := h q
    change ((BordismB.cylinderDiffeomorph S (e (T.cell _ _))).1 : ℝ) = 0 at hq
    obtain ⟨⟨s', x'⟩, hex⟩ := bijective_cylinderLevel.surjective (e (cylinderLevel S (s, x)))
    rw [← hsx, ← hex, SurfacePattern.cylinderDiffeomorph_level] at hq
    have hm : cylinderLevel S (s, x) ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier := by
      rw [← e.injective.mem_set_image (s := (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier),
        he, ← hex, cylinderLevel_mem_boundary_iff]
      exact .inl hq
    rw [hfix _ hm] at hex
    exact (Prod.ext_iff.1 (bijective_cylinderLevel.injective hex)).1 ▸ hq

namespace SurfacePattern

variable (P : SurfacePattern S)

/-- **The collar system.**  A motion `F` of the cylinder from the identity to `e`, through
bijections that keep the boundary and fix the upper end pointwise, carries the straight collar
system of a smooth pattern on a connected surface to a regular, oriented and glued one with
distinct vertices, with the pattern as its upper end and the smooth flags, numbered and signed,
as the lower one. -/
theorem exists_collarSystem [ConnectedSpace S.carrier] (hs : P.IsSmooth)
    (above below : S.carrier) :
    ∃ (h : S.carrier ≃ₜ S.carrier) (hK : (P.flagComplex.map h).HasSmoothTriangles)
      (N : (P.flagComplex.map h).VertexNumbering)
      (e : (BordismB.cylinder S).carrier ≃ₜ (BordismB.cylinder S).carrier)
      (he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier =
        (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)
      (F : (ContinuousMap.id (BordismB.cylinder S).carrier).Homotopy
        (e : C((BordismB.cylinder S).carrier, (BordismB.cylinder S).carrier))),
      (∀ t, Bijective fun x => F (t, x)) ∧
      (∀ t, ∀ x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier,
        F (t, x) ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier) ∧
      (∀ t z, F (t, (BordismB.cylinder S).outEnd z) = (BordismB.cylinder S).outEnd z) ∧
      ((P.straightCollar above below).map e he).IsRegular ∧
      ((P.straightCollar above below).map e he).IsOriented (BordismB.cylinder S).orientation ∧
      ((P.straightCollar above below).map e he).IsGlued ∧
      (∀ t, Injective fun a =>
        ((P.straightCollar above below).map e he).cell t (stdSimplex.vertex a)) ∧
      P.IsTop ((P.straightCollar above below).map e he) (P.straightTop above below) ∧
      IsBottom ((P.straightCollar above below).map e he) (P.flagComplex.map h)
        (P.straightBottom above below) ∧
      ∀ f, (N.orderedTriangulation hK).sign (N.flagSimplex f) =
        if P.flagComplex.positive f then -1 else 1 := by
  obtain ⟨i, -⟩ := P.surjective above
  have hor := P.isOriented_straightCollar above below hs i
  obtain ⟨H, h, h0, hH, h1, hK, ⟨N⟩⟩ := P.flagComplex.exists_orderedTriangulation
  obtain ⟨G, hGb, hGB, hGout⟩ := exists_homotopy_pushCylinder H hH h0
  set T₁ := (P.straightCollar above below).map (pushCylinder H hH)
    (pushCylinder_image_boundary H hH)
  have htop := (P.isTop_straightCollar above below).map_push H hH h0
  have hbot := (P.isBottom_straightCollar above below).map_push H hH h h1
  obtain ⟨r, hr, hrel, hreg⟩ := TetraSystem.exists_regular
    (hor.map_of_homotopy _ (pushCylinder_image_boundary H hH) G hGB) (T := T₁) fun a ha => by
    rcases htop.eq_face_or a ha with ⟨i, rfl⟩ | h0'
    · exact .inr ⟨P.centreGerm i, hs.isLocalDiffeomorphAt i, htop.eventually_chart_eq_outEnd i⟩
    · obtain ⟨f, rfl⟩ := hbot.exists_of_height a ha h0'
      exact .inl (exists_germ_inEnd hK fun q => (hbot.cell_apply f q).trans (cylinderLevel_zero _))
  obtain ⟨K, hKb, hKfix⟩ := hrel.exists_homotopy
  have hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier, r x = x :=
    fun x hx => (K.apply_one x).symm.trans (hKfix 1 x hx)
  let e := (pushCylinder H hH).trans r
  have he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier :=
    (image_comp r (pushCylinder H hH) _).trans (by rw [pushCylinder_image_boundary, hr])
  let F : (ContinuousMap.id (BordismB.cylinder S).carrier).Homotopy
      (e : C((BordismB.cylinder S).carrier, (BordismB.cylinder S).carrier)) :=
    ⟨⟨fun p => K (p.1, G p), by fun_prop⟩,
      fun x => show K (0, G (0, x)) = x by rw [G.apply_zero, K.apply_zero]; rfl,
      fun x => show K (1, G (1, x)) = r (pushCylinder H hH x) by
        rw [G.apply_one, K.apply_one]; rfl⟩
  have hFB : ∀ t, ∀ x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier,
      F (t, x) ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier := fun t x hx => by
    show K (t, G (t, x)) ∈ _
    rw [hKfix t _ (hGB t x hx)]
    exact hGB t x hx
  refine ⟨h, hK, N, e, he, F, fun t => (hKb t).comp (hGb t), hFB, fun t z => ?_, hreg,
    hor.map_of_homotopy e he F hFB,
    fun x y hxy => (P.isTop_straightCollar above below).isGlued x y (e.injective hxy),
    fun t a b hab => P.injective_vertex_straightCollar above below t (e.injective hab),
    htop.map_fixed r hr hfix, hbot.map_fixed r hr hfix,
    P.sign_flagSimplex hs H h h0 h1 hK N⟩
  show K (t, G (t, _)) = _
  rw [hGout]
  exact hKfix t _ ((cylinderLevel_one z) ▸ (cylinderLevel_mem_boundary_iff _ _).2 (.inr rfl))

end SurfacePattern

end FieldTheoryResults.Orbifold
