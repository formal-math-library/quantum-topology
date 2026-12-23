/-
A dot on a single strand, seen on a carried link.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.DottedAnnuli
import Canon.Lemmas.Lasagna.Twist.Base.Rescale
import Canon.Lemmas.Lasagna.Twist.Base.Transport

/-!
# A dot on a strand of a carried cable

Let the end of an isotopy of the sphere carry a cable to a framed link `K'`.  The
dotted product of `K'` with an interval is then the image of a dotted product of the cable with
that interval, a change of radius carries this one to the layer on which the dots of the strands
are defined, and there dots slide along their strands.  So the transport carries the map of the
dot on a strand to the map of a dot on any product of `K'` with an interval that lies on the
image of the sheet of the strand, whatever the radius.

## Main results

* `Lasagna.SphereLink.image_cone_of_radial`, `Lasagna.SphereLink.image_coneFraming_of_radial`:
  products under maps that act along the rays.
* `Lasagna.Diagram.exists_pullback`: a diagram pulled back along a diffeomorphism.
* `Lasagna.Theory.dotMap_comp_transport`: the dot of the strand, carried.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A vector of the sphere moved out to a radius, in coordinates. -/
theorem radialField_eq_mk (t : ℝ) (v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)) :
    radialField t v = ⟨t • (v.proj : E4), t • sphereVec v⟩ :=
  (tangentMap_euclidean_apply (fun q : E4 => t • q) _).trans
    (Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun
      ((hasFDerivAt_id (𝕜 := ℝ) (v.proj : E4)).const_smul t).fderiv (sphereVec v))))

namespace SphereLink

variable {K K' : SphereLink} {Ξ : sphere (0 : E4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1}
  {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {φ : ℝ → ℝ} {a b : ℝ}

/-- The points of a product under a map that acts along the rays. -/
theorem image_cone_of_radial (hK : K.IsMappedTo Ξ K') (hφ : φ '' Icc a 1 = Icc b 1)
    (hf : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc a 1, f (t • (p : E4)) = φ t • (Ξ p : E4)) :
    f '' K.cone a = K'.cone b := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, t, ht, rfl⟩, rfl⟩
    exact ⟨Ξ p, (OrientedFramedLink.carrier_eq_image hK).superset (mem_image_of_mem _ hp), φ t,
      hφ.subset (mem_image_of_mem φ ht), hf p t ht⟩
  · rintro ⟨q, hq, s, hs, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (OrientedFramedLink.carrier_eq_image hK).subset hq
    obtain ⟨t, ht, rfl⟩ := hφ.superset hs
    exact ⟨_, ⟨p, hp, t, ht, rfl⟩, hf p t ht⟩

/-- The framing of a product under a map that acts along the rays. -/
theorem image_coneFraming_of_radial (hK : K.IsMappedTo Ξ K') (hφ : φ '' Icc a 1 = Icc b 1)
    (hf : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc a 1, f (t • (p : E4)) = φ t • (Ξ p : E4)) :
    tangentMap (𝓡 4) (𝓡 4) f '' K.coneFraming a = K'.coneFraming b := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : MDifferentiable (𝓡 3) (𝓡 4) fun q : sphere (0 : E4) 1 => (q : E4) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)
  have hs : ∀ c : ℝ, MDifferentiable (𝓡 4) (𝓡 4) fun q : E4 => c • q := fun c =>
    (differentiable_id.const_smul c).mdifferentiable
  have key : ∀ (t : ℝ), t ∈ Icc a 1 → ∀ v : TangentBundle (𝓡 3) (sphere (0 : E4) 1),
      tangentMap (𝓡 4) (𝓡 4) f (radialField t v) =
        radialField (φ t) (tangentMap (𝓡 3) (𝓡 3) Ξ v) := fun t ht v => by
    unfold radialField
    rw [← tangentMap_comp_at _ (hs t _) (hc _),
      ← tangentMap_comp_at _ (f.mdifferentiable (by simp) _) ((hs t _).comp _ (hc _)),
      ← tangentMap_comp_at _ (hs (φ t) _) (hc _),
      ← tangentMap_comp_at _ ((hs (φ t) _).comp _ (hc _)) (Ξ.mdifferentiable (by simp) _)]
    exact congrArg (fun F => tangentMap (𝓡 3) (𝓡 4) F v) (funext fun q => hf q t ht)
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, t, ht, rfl⟩, rfl⟩
    refine ⟨_, hK.2.subset (mem_image_of_mem _ hv), φ t, hφ.subset (mem_image_of_mem φ ht), ?_⟩
    rw [← radialField_eq_mk, key t ht v, radialField_eq_mk]
  · rintro ⟨w, hw, s, hs', rfl⟩
    obtain ⟨v, hv, rfl⟩ := hK.2.superset hw
    obtain ⟨t, ht, rfl⟩ := hφ.superset hs'
    exact ⟨_, ⟨v, hv, t, ht, rfl⟩,
      by rw [← radialField_eq_mk, key t ht v, radialField_eq_mk]⟩

end SphereLink

/-- Two diagrams on the same product of a link with an interval have the same frames. -/
private theorem Diagram.frames_eq_of_cone {K : SphereLink} {r : ℝ} (hr : r ≤ 1)
    (D D' : Diagram (fun _ : Unit => K) K)
    (hc : D.surface.carrier = K.cone r) (hc' : D'.surface.carrier = K.cone r) :
    D.surface.frames = D'.surface.frames := by
  refine Surface.frames_eq_of_side (hc.trans hc'.symm) fun x hx => ?_
  rw [hc] at hx ⊢
  obtain ⟨p, hp, t, ht, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := id hp
  obtain ⟨a, ha, hq⟩ := D.crosses_standard'.2.1 v hv
  obtain ⟨a', ha', hq'⟩ := D'.crosses_standard'.2.1 v hv
  refine ⟨(fun s : ℝ => s • (v.proj : E4)) '' Icc r 1,
    image_subset_iff.2 fun s hs => ⟨v.proj, hp, s, hs, rfl⟩,
    isPreconnected_Icc.image _ ((continuous_id.smul continuous_const).continuousOn),
    mem_image_of_mem _ ht, _, hq, _, hq', rfl, ⟨1, ⟨hr, le_rfl⟩, one_smul ℝ _⟩,
    innerₛₗ ℝ (v.proj : E4), ?_, ?_, ?_⟩
  · exact inner_sphereVec v
  · show 0 < inner ℝ (v.proj : E4) (mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun (v.proj : E4) a)
    rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
    exact ha.trans_eq (real_inner_comm _ _)
  · show 0 < inner ℝ (v.proj : E4) (mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun (v.proj : E4) a')
    rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
    exact ha'.trans_eq (real_inner_comm _ _)

/-- **The pulled back diagram.**  A diffeomorphism that keeps the closed ball and given balls,
whose parametrised spheres it carries to those of a diagram, pulls the diagram back, provided
that the pulled back surface crosses these balls and the unit sphere. -/
theorem Diagram.exists_pullback {ι : Type} [Finite ι] {L L' : ι → SphereLink} {T T' : SphereLink}
    (D : Diagram L' T') (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (g : ι → sphere (0 : E4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1)
    (g₀ : sphere (0 : E4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1)
    (b : ι → Ball (Manifold.Orientation.euclidean 4))
    (hball : f '' closedBall 0 1 = closedBall 0 1) (hsph : ∀ p : sphere (0 : E4) 1, f p = g₀ p)
    (himg : ∀ i, f '' (b i).image = (D.ball i).image)
    (hmap : ∀ i p, f ((b i).sphereMap p) = (D.ball i).sphereMap (g i p))
    (hL : ∀ i, (L i).IsMappedTo (g i) (L' i)) (hT : T.IsMappedTo g₀ T')
    (hcross : ∀ i, (D.surface.push f.symm).Crosses (b i) (L i))
    (hcross₀ : (D.surface.push f.symm).Crosses Ball.standard T) :
    ∃ E : Diagram L T, E.ball = b ∧ E.surface = D.surface.push f.symm := by
  have hback : ∀ i, f.symm '' (D.ball i).image = (b i).image := fun i => by
    rw [← himg i, image_image]
    simp
  refine ⟨⟨b, D.surface.push f.symm, fun i j h => ?_, fun i => ?_, hcross, fun i => ?_, ?_,
    hcross₀, ?_⟩, rfl, rfl⟩
  · show Disjoint (b i).image (b j).image
    rw [← hback, ← hback]
    exact disjoint_image_of_injective f.symm.injective (D.disjoint' h)
  · show f.symm '' D.surface.carrier ∩ (b i).image = _
    rw [← hback, ← image_inter (f := ⇑f.symm) f.symm.injective, D.inter_image' i,
      OrientedFramedLink.carrier_eq_image (hL i), image_image, image_image]
    exact image_congr fun p _ => by rw [← hmap, f.symm_apply_apply]
  · intro x hx
    have h1 : f x ∈ Metric.ball (0 : E4) 1 :=
      D.image_subset' i ((himg i).subset (mem_image_of_mem f hx))
    obtain ⟨y, hy, e⟩ := hball.superset (ball_subset_closedBall h1)
    obtain rfl : y = x := f.injective e
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy).lt_of_ne fun h => ?_)
    rw [show f y = g₀ ⟨y, mem_sphere_zero_iff_norm.2 h⟩ from
      hsph ⟨y, mem_sphere_zero_iff_norm.2 h⟩, mem_ball_zero_iff] at h1
    exact h1.ne (norm_eq_of_mem_sphere _)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hball.superset (D.carrier_subset' hx)
    rwa [f.symm_apply_apply]
  · show f.symm '' D.surface.boundary = _
    rw [D.boundary_eq', image_union, image_iUnion]
    refine congrArg₂ (· ∪ ·) ?_ (iUnion_congr fun i => ?_)
    · rw [OrientedFramedLink.carrier_eq_image hT, image_image, image_image]
      exact image_congr fun p _ => by
        show f.symm (g₀ p : E4) = (p : E4)
        rw [← hsph, f.symm_apply_apply]
    · rw [OrientedFramedLink.carrier_eq_image (hL i), image_image, image_image]
      exact image_congr fun p _ => by rw [← hmap, f.symm_apply_apply]

variable {R : Type} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- An interior point of the layer on the ray over a point of a strand lies on its sheet. -/
theorem Shape.mem_strandSheet_of_interior {I : Diagram (fun _ : Unit => cable T k) (cable T k)}
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hb : ∀ x, (I.ball ()).toFun x = r • x)
    (hS : I.surface.HasShape T (Shape.strands k (Shape.constPath k) (Icc r 1)))
    {a : Strand k} {c s : ℝ} (hc : 0 < c)
    (hx : c • (strandCurve T a s : E4) ∈ I.surface.carrier \ I.surface.boundary) :
    c • (strandCurve T a s : E4) ∈ Shape.strandSheet T r a := by
  obtain ⟨b, ρ, hρ, t, e⟩ := Shape.mem_carrier_strands.1 (hS.carrier_eq.subset hx.1)
  obtain rfl : a = b := Shape.eq_of_shellMap_eq_point hc (hr.1.trans_le hρ.1) (t := a.direction * s)
    (show shellMap T a.1 (c, a.direction * s, a.point) = _ from e)
  rw [e] at hx ⊢
  have hmem : T a.1 (t, a.point) ∈ (cable T k).carrier := by
    rw [BraidShell.carrier_cable_eq]
    rcases a.direction_eq with h | h
    · exact ⟨a, t, by simp [strandCurve, h]⟩
    · exact ⟨a, -t, by simp [strandCurve, h]⟩
  have hbd : ∀ ρ' : ℝ, ρ' = r ∨ ρ' = 1 →
      shellMap T a.1 (ρ', t, a.point) ∈ I.surface.boundary := by
    rintro ρ' (rfl | rfl) <;> rw [I.boundary_eq']
    · exact .inr (mem_iUnion.2 ⟨(), _, hmem, hb _⟩)
    · exact .inl ⟨_, hmem, (one_smul ℝ _).symm⟩
  exact ⟨ρ, ⟨hρ.1.lt_of_ne fun e => hx.2 (hbd ρ (.inl e.symm)),
    hρ.2.lt_of_ne fun e => hx.2 (hbd ρ (.inr e))⟩, t, rfl⟩

/-- **The dot of the strand on a carried cable.**  If the end `Ξ` of an isotopy of the sphere
carries a cable to `K'`, the transport carries the map of the dot on a strand to that of any dot
on a product of `K'` with an interval, framed by the framing of `K'`, that lies on the image of
the sheet of the strand. -/
theorem Theory.dotMap_comp_transport (A : Theory.{0} R N) (a : Strand k)
    {Ξ : sphere (0 : E4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1}
    (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    {K' : SphereLink} (hmap : (cable T k).IsMappedTo Ξ K')
    (C : Diagram (fun _ : Unit => K') K') {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = r • p)
    (hc : C.surface.carrier = K'.cone r) (hn : C.surface.normal = K'.coneFraming r)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K'}
    (hF : C.IsDottedOn F)
    (hFa : ∃ c > (0 : ℝ), ∃ s, (F.ball none).toFun 0 = c • (Ξ (strandCurve T a s) : E4))
    {p : ℤ × ℤ} (x : A.space roundUnknot p) :
    A.dotMap F x ∘ₗ DirectSum.lmap (fun d =>
        (A.transport Ξ hΞ (cable T k) K' hmap d).toLinearMap) =
      DirectSum.lmap (fun d => (A.transport Ξ hΞ (cable T k) K' hmap d).toLinearMap) ∘ₗ
        A.strandDot T a x := by
  obtain ⟨f, hfo, hfn, hf⟩ := exists_shellExtension_of_pos hi hr.1
  have hfn' : ∀ y, ‖f.symm y‖ = ‖y‖ := fun y => by rw [← hfn (f.symm y), f.apply_symm_apply]
  have hcl : ∀ c : ℝ, f '' closedBall 0 c = closedBall 0 c := fun c =>
    Subset.antisymm (image_subset_iff.2 fun y hy => by
        simpa [mem_closedBall_zero_iff, hfn] using hy)
      fun y hy => ⟨f.symm y, by simpa [mem_closedBall_zero_iff, hfn'] using hy,
        f.apply_symm_apply y⟩
  have hfo' := hfo.diffeomorph_symm
  have hf1 : ∀ q : sphere (0 : E4) 1, f q = (Ξ q : E4) := fun q => by
    simpa using hf q 1 hr.2.le
  have hCb : (C.ball ()).sphereMap = fun q : sphere (0 : E4) 1 => r • (q : E4) :=
    funext fun q => hb q (sphere_subset_closedBall q.2)
  have hCi : (C.ball ()).image = closedBall 0 r := by
    rw [Ball.image, image_congr hb, image_smul, smul_closedBall r (0 : E4) zero_le_one]
    simp [abs_of_pos hr.1]
  have hFb : ∀ q ∈ closedBall (0 : E4) 1, (F.ball (some ())).toFun q = r • q := fun q hq =>
    (hF.ball_eq () hq).trans (hb q hq)
  -- the dotted product of the cable
  let g : Option Unit → (sphere (0 : E4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1) := fun b =>
    b.elim (Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) fun _ => Ξ
  let β : Option Unit → Ball (Manifold.Orientation.euclidean 4) := fun b =>
    b.elim ((F.ball none).push f.symm hfo') fun _ => F.ball (some ())
  have hunk : roundUnknot.IsMappedTo (Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞)
      roundUnknot := by
    simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  have hg : ∀ b : Option Unit,
      (b.elim roundUnknot fun _ => cable T k : SphereLink).IsMappedTo (g b)
        (b.elim roundUnknot fun _ => K') := by
    rintro (_ | ⟨⟩)
    exacts [hunk, hmap]
  have hgo : ∀ b,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g b) := by
    rintro (_ | ⟨⟩)
    exacts [Manifold.Orientation.preserves_diffeomorph_refl _, hΞ]
  have himg : ∀ b, f '' (β b).image = (F.ball b).image := by
    rintro (_ | ⟨⟩)
    · show f '' ((F.ball none).push f.symm hfo').image = _
      rw [Ball.image_push, image_image]
      simp
    · show f '' (F.ball (some ())).image = _
      rw [show (F.ball (some ())).image = (C.ball ()).image from (hF.ball_eq ()).image_eq, hCi, hcl]
  have hsph : ∀ b q, f ((β b).sphereMap q) = (F.ball b).sphereMap (g b q) := by
    rintro (_ | ⟨⟩) q
    · exact f.apply_symm_apply _
    · show f ((F.ball (some ())).toFun (q : E4)) = (F.ball (some ())).toFun (Ξ q : E4)
      rw [hFb _ (sphere_subset_closedBall q.2), hFb _ (sphere_subset_closedBall (Ξ q).2),
        hf q r le_rfl]
  obtain ⟨E, hEb, hEs⟩ := F.exists_pullback (L := fun b : Option Unit =>
      b.elim roundUnknot fun _ => cable T k) (T := cable T k) f g Ξ β (hcl 1) hf1 himg hsph hg hmap
    (by
      rintro (_ | ⟨⟩)
      · exact (F.crosses' none).push f.symm hfo'
      · exact (F.crosses' (some ())).symm_push_sphere hr.1 (fun q => hf q r le_rfl) hfn hFb hmap)
    (F.crosses_standard'.symm_push_sphere one_pos (fun q => hf q 1 hr.2.le) hfn
      (fun q _ => (one_smul ℝ q).symm) hmap)
  obtain ⟨C₀, hC₀b, hC₀s⟩ := C.exists_pullback (L := fun _ : Unit => cable T k) (T := cable T k) f
    (fun _ => Ξ) Ξ C.ball (hcl 1) hf1
    (fun _ => by rw [show C.ball _ = C.ball () from rfl, hCi, hcl])
    (fun _ q => by rw [show C.ball _ = C.ball () from rfl, hCb]; exact hf q r le_rfl)
    (fun _ => hmap) hmap
    (fun _ => (C.crosses' ()).symm_push_sphere hr.1 (fun q => hf q r le_rfl) hfn hb hmap)
    (C.crosses_standard'.symm_push_sphere one_pos (fun q => hf q 1 hr.2.le) hfn
      (fun q _ => (one_smul ℝ q).symm) hmap)
  have hsep : ∀ {α : Type} (G : α → α) (π : α → E4), (∀ u, π (G u) = f.symm (π u)) →
      ∀ S : Set α, G '' {u ∈ S | π u ∉ (F.ball none).toFun '' Metric.ball 0 1} =
        {u ∈ G '' S | π u ∉ f.symm '' ((F.ball none).toFun '' Metric.ball 0 1)} := by
    intro α G π hπ S
    ext u
    constructor
    · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
      exact ⟨mem_image_of_mem G hv,
        by rwa [hπ, (show Function.Injective ⇑f.symm from f.symm.injective).mem_set_image]⟩
    · rintro ⟨⟨v, hv, rfl⟩, hv'⟩
      exact ⟨v, ⟨hv, by
        rwa [hπ, (show Function.Injective ⇑f.symm from f.symm.injective).mem_set_image] at hv'⟩,
        rfl⟩
  have hEn : (E.ball none).toFun = f.symm ∘ (F.ball none).toFun := by rw [hEb]; rfl
  have hE : C₀.IsDottedOn E := by
    refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEb, hC₀b]
      exact hF.ball_eq i
    · rw [hEn, hC₀s, image_comp, image_comp]
      show _ ∩ f.symm '' C.surface.carrier = _
      rw [← image_inter (f := ⇑f.symm) f.symm.injective, hF.inter]
    · rw [hEn, hEs, hC₀s, image_comp]
      show f.symm '' F.surface.carrier = f.symm '' C.surface.carrier \ _
      rw [← image_sdiff (f := ⇑f.symm) f.symm.injective, hF.carrier]
    · rw [hEn, hEs, hC₀s, image_comp]
      show Prod.map _ _ '' F.surface.frames = _
      rw [hF.frames]
      exact hsep _ (fun q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => q.1.proj)
        (fun _ => rfl) _
    · rw [hEn, hEs, hC₀s, image_comp]
      show tangentMap (𝓡 4) (𝓡 4) f.symm '' F.surface.normal = _
      rw [hF.normal]
      exact hsep _ (fun q : TangentBundle (𝓡 4) E4 => q.proj) (fun _ => rfl) _
  -- the change of the radius
  have hC₀c : C₀.surface.carrier = (cable T k).cone r := by
    rw [hC₀s]
    show f.symm '' C.surface.carrier = _
    rw [hc, ← SphereLink.image_cone_of_radial (f := f) hmap (image_id' (Icc r 1))
      (fun q t ht => hf q t ht.1), image_image]
    simp
  have hC₀n : C₀.surface.normal = (cable T k).coneFraming r := by
    rw [hC₀s]
    show tangentMap (𝓡 4) (𝓡 4) f.symm '' C.surface.normal = _
    rw [hn, ← SphereLink.image_coneFraming_of_radial (f := f) hmap (image_id' (Icc r 1))
      (fun q t ht => hf q t ht.1), image_image]
    exact (image_congr fun v _ => tangentMap_symm_tangentMap f v).trans (image_id _)
  obtain ⟨I, hIb, hIS, hF₀, ha, -⟩ := (Shape.exists_strandDotting T a).choose_spec
  obtain ⟨ρ, hρ0, hρ1, hIball, hIc, hIn⟩ :=
    Shape.isRadial_of_hasShape ⟨by norm_num, by norm_num⟩ I hIb hIS
  obtain rfl : ρ = 1 / 2 := by
    have e := hIball (EuclideanSpace.single 0 1) (by simp)
    rw [hIb] at e
    exact (smul_left_injective ℝ (by simp) e).symm
  obtain ⟨E', Φ, hE'b, hE'c, hΦo, hΦball, hΦ1, hΦlin, ⟨φ, hφ, hΦ⟩, hG⟩ :=
    C₀.exists_carried_radius hr (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
      (by rw [hC₀b]; exact hb) hC₀c
  obtain ⟨G, hGd, hGb, hGmap⟩ := A.exists_dotMap_carried (D₀ := E') hE Φ hΦo hΦball
    (fun q hq => hΦ1 ⟨q, hq⟩) (fun q hq => by rw [hC₀b, hb q hq, hΦlin q hq, hE'b q hq])
    hG.1 hG.2.1 hG.2.2.1
  have hIc' : I.surface.carrier = (cable T k).cone (1 / 2) := hIc
  have hIn' : I.surface.normal = (cable T k).coneFraming (1 / 2) := by
    rw [hIn]
    ext v
    constructor <;> rintro ⟨w, hw, t, ht, rfl⟩ <;> refine ⟨w, hw, t, ht, ?_⟩
    · exact radialField_eq_mk t w
    · exact (radialField_eq_mk t w).symm
  have hGI : I.IsDottedOn G := hGd.congr (fun u q hq => by rw [hE'b q hq, hIb])
    (hIc'.trans hE'c.symm) (Diagram.frames_eq_of_cone (by norm_num) I E' hIc' hE'c) (by
      rw [hIn', ← hG.2.2.1, hC₀n]
      exact (SphereLink.image_coneFraming_of_radial (f := Φ)
        (Ξ := Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞)
        (by simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]) hφ hΦ).symm)
  obtain ⟨c, hc0, s, hFc⟩ := hFa
  have hnorm : ∀ (t : ℝ) (q : sphere (0 : E4) 1), 0 < t → ‖t • (q : E4)‖ = t := fun t q ht => by
    rw [norm_smul, norm_eq_of_mem_sphere q, mul_one, Real.norm_of_nonneg ht.le]
  have hcI : c ∈ Icc r 1 := by
    obtain ⟨q, -, t, ht, e⟩ := hc.subset (hFc ▸ (DotSlide.centre_mem hF).1)
    rw [← hnorm c _ hc0, e, hnorm t q (hr.1.trans_le ht.1)]
    exact ht
  have hGc : (G.ball none).toFun 0 = φ c • (strandCurve T a s : E4) := by
    rw [hGb, Function.comp_apply, hEn, Function.comp_apply, hFc, ← hf _ c hcI.1,
      f.symm_apply_apply, hΦ _ c hcI]
  have hφc : 0 < φ c :=
    lt_of_lt_of_le one_half_pos (hφ.subset (mem_image_of_mem φ hcI)).1
  have hdot : A.dotMap E x = A.strandDot T a x := by
    rw [← hGmap x]
    refine A.dotMap_eq_of_strandSheet hIb hIS hGI hF₀ ?_ ha x
    rw [hGc]
    exact Shape.mem_strandSheet_of_interior ⟨by norm_num, by norm_num⟩ hIb hIS hφc
      (hGc ▸ DotSlide.centre_mem hGI)
  -- naturality
  rw [← hdot]
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  have hEF : IsCarriedTo f (Equiv.refl (Option Unit)) g E.ball
      (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k) E.surface
      F.ball (fun b : Option Unit => b.elim roundUnknot fun _ => K') F.surface := by
    refine ⟨?_, ?_, ?_, fun b => by rw [hEb]; exact himg b, fun b q => by rw [hEb]; exact hsph b q,
      hgo, hg⟩
    · rw [hEs]
      show f '' (f.symm '' F.surface.carrier) = _
      simp [image_image]
    · rw [hEs]
      show Prod.map _ _ '' (Prod.map _ _ '' F.surface.frames) = _
      rw [image_image]
      exact (image_congr fun q _ => Prod.ext (tangentMap_symm_tangentMap f.symm q.1)
        (tangentMap_symm_tangentMap f.symm q.2)).trans (image_id _)
    · rw [hEs]
      show _ '' (_ '' F.surface.normal) = _
      rw [image_image]
      exact (image_congr fun q _ => tangentMap_symm_tangentMap f.symm q).trans (image_id _)
  have key := A.evaluate_natural' E F f (Equiv.refl (Option Unit)) g Ξ hEF hfo (hcl 1) hf1 hΞ hmap
    (fun b : Option Unit => b.elim p fun _ => d) (fun b : Option Unit => b.elim p fun _ => d)
    (fun b => match b with
      | none => x
      | some () => v)
    (fun b => match b with
      | none => x
      | some () => A.transport Ξ hΞ (cable T k) K' hmap d v)
    (by
      rintro (_ | ⟨⟩)
      · exact congrArg _ (A.transport_refl' _ _ _ _ _).symm
      · rfl)
  rw [koszulSign_refl, Units.val_one, one_smul] at key
  simp only [LinearMap.comp_apply]
  erw [DirectSum.lmap_lof]
  simp only [DirectSum.lof_eq_of, Theory.dotMap_of]
  erw [DirectSum.lmap_of]
  exact key

end Lasagna

end
