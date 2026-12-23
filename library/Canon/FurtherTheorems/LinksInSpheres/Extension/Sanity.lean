/-
Tests for extensions of Khovanov–Rozansky homology to links in 3-spheres.
-/
import Canon.FoamCategories.Lasagna.LinkHomology.Sanity
import Canon.Lemmas.FurtherTheory.TreeChart.VerticalUnion
import Canon.Lemmas.FoamCategories.Lasagna.FirstMoveKnots
import Canon.Lemmas.Knot.Cobordism.Opposite
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CollarHeight
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.EuclideanCobordism
import Canon.FurtherTheorems.LinksInSpheres.Extension

/-!
# Tests for `FurtherTheorems.LinksInSpheres.ExtendsKhR`

* Every link cobordism of `ℝ³ × [0, 1]` is a cobordism of links in 3-spheres, so that an extension
  has to agree with all its maps.  Its ends are the images of the two links.  The product cobordism
  is the cylinder, with one of its two orientations only.
* Inverse stereographic projection preserves orientation.
* If a link homology has maps of all oriented link cobordisms, its maps do not depend on the
  framings.
* Where there is an extension, every link cobordism has exactly one map on `KhR_N`.  So framings of
  the surface make no difference to an extension.
* An extension has the part `(h, q + (N - 1) w)` of `KhR_N` of a diagram of writhe `w` in the
  bidegree `(h, q)`.  So it is not zero on the empty link in `(0, 0)`, and on the unknot in the
  bidegrees `(0, 1 - N + 2 i)` with `i < N` only; it determines `N`, and the link homologies that
  vanish on all links are not extensions.
* A positive curl lowers the `q`-degree of an extension by `N - 1`.
* Two extensions have isomorphic values on every link of `ℝ³`, in a way that respects the maps of
  the link cobordisms.
-/

noncomputable section

namespace FurtherTheorems.LinksInSpheres.ExtensionSanity

open scoped Manifold ContDiff DirectSum
open FoamCat Lasagna Metric CategoryTheory

/-- Every link cobordism between links of `ℝ³` is one between their vertical copies in the
3-sphere. -/
theorem exists_isEuclidean {n m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {K K' : SphereLink}
    (hK : IsVerticalLink K L) (hK' : IsVerticalLink K' L') (S : Knot.LinkCobordism L L') :
    ∃ C : OrientedCobordism (ofSphereLink K) (ofSphereLink K'), C.IsEuclidean S :=
  OrientedCobordism.exists_isEuclidean hK hK' S

/-- The cylinder over a link in the 3-sphere is the product cobordism of the link in `ℝ³`. -/
theorem isEuclidean_cylinder {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K : SphereLink} (hK : IsVerticalLink K L) :
    (Cobordism.cylinder (ofSphereLink K)).IsEuclidean (Knot.LinkCobordism.cylinder L) := by
  obtain ⟨T, hc, hb, hpos, hf⟩ := exists_slabSurface (Knot.LinkCobordism.cylinder L)
  have hT : T = (Cobordism.cylinder (ofSphereLink K)).surface := by
    refine (Exists.choose_spec (existsUnique_cylinderSurface (ofSphereLink K))).2 T
      ⟨fun w => (hc w).trans ?_, hb, fun w u v hu hu' hv hv' => mem_frames_of_level hK hf hu hu' hv
        hv' (.of_forall fun τ => ⟨fun x => Iff.rfl, fun i s =>
          congrArg Knot.collarCoframe (L.velocityAt_apply i s)⟩)⟩
    refine Iff.trans ?_ (mem_carrier_of_isVerticalLink hK _).symm
    exact ⟨fun ⟨x, hx, hx'⟩ => ⟨x, hx', hx⟩, fun ⟨x, hx, hx'⟩ => ⟨x, hx', hx⟩⟩
  exact ⟨BordismB.cylinderDiffeomorph standardSphere, BordismB.cylinderDiffeomorph_inCollar_zero,
    BordismB.cylinderDiffeomorph_outCollar_zero, hT ▸ hc, hT ▸ hpos⟩

/-- The cylinder over a link in the 3-sphere is not the product cobordism with the opposite
orientation. -/
theorem not_isEuclidean_opposite {n : ℕ} (i : Fin n)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {K : SphereLink} (hK : IsVerticalLink K L) :
    ¬ (Cobordism.cylinder (ofSphereLink K)).IsEuclidean
      (Knot.LinkCobordism.cylinder L).opposite := by
  rintro ⟨e, h0, -, -, hf⟩
  obtain ⟨p, hp, q, q', hq, hq', hpos⟩ := exists_frame_end i hK one_ne_zero
    (fun t => by simpa using t.2.1) h0
  have h := hf p hp q q' hq hq'
  rw [Knot.LinkCobordism.wedge_opposite_coframe, neg_pos] at h
  exact lt_asymm h (hpos.trans_eq (one_mul _))

/-- The ends of a link cobordism of `ℝ³ × [0, 1]` are the ends of the cobordism in the 3-sphere. -/
theorem carrier_of_isEuclidean {n m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {K K' : SphereLink}
    {S : Knot.LinkCobordism L L'} {C : OrientedCobordism (ofSphereLink K) (ofSphereLink K')}
    (h : C.IsEuclidean S) :
    K.carrier = Knot.stereoInv '' L.carrier ∧ K'.carrier = Knot.stereoInv '' L'.carrier := by
  obtain ⟨e, h0, h1, hc, -⟩ := h
  obtain ⟨ε, hε, hin⟩ := C.incoming'
  obtain ⟨ε', hε', hout⟩ := C.outgoing'
  obtain ⟨η, hη, hbot⟩ := S.bottom'
  obtain ⟨η', hη', htop⟩ := S.top'
  constructor <;> ext x
  · refine (((hin (Manifold.halfLineMk 0)
      ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)).1 x).symm.trans (hc _)).trans ?_
    have hf : foot e (C.space.inCollar (Manifold.halfLineMk 0, x)) = x := congrArg Prod.snd (h0 x)
    have hh : height e (C.space.inCollar (Manifold.halfLineMk 0, x)) = 0 :=
      congrArg (fun z => (z.1 : ℝ)) (h0 x)
    rw [hf, hh]
    exact ⟨fun ⟨y, hy, hy'⟩ => ⟨y, ((hbot 0 hη).1 y).1 hy', hy⟩,
      fun ⟨y, hy', hy⟩ => ⟨y, hy, ((hbot 0 hη).1 y).2 hy'⟩⟩
  · refine (((hout (Manifold.halfLineMk 0)
      ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε')).1 x).symm.trans (hc _)).trans ?_
    have hf : foot e (C.space.outCollar (Manifold.halfLineMk 0, x)) = x := congrArg Prod.snd (h1 x)
    have hh : height e (C.space.outCollar (Manifold.halfLineMk 0, x)) = 1 :=
      congrArg (fun z => (z.1 : ℝ)) (h1 x)
    rw [hf, hh]
    exact ⟨fun ⟨y, hy, hy'⟩ => ⟨y, ((htop 1 (by linarith)).1 y).1 hy', hy⟩,
      fun ⟨y, hy', hy⟩ => ⟨y, hy, ((htop 1 (by linarith)).1 y).2 hy'⟩⟩

/-- Inverse stereographic projection preserves the orientations of `ℝ³` and the 3-sphere. -/
theorem preserves_stereoInv (K : SphereLink) (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (ofSphereLink K).sphere.orientation
      Knot.stereoInv x :=
  Knot.preserves_stereoInv x

variable {N : ℕ} {F G : LinkHomology}

/-- If a link homology has maps of all oriented link cobordisms, those of the cylinders are the
identities. -/
theorem eq_id_of_isOrientedExtension
    {T : ∀ X Y : LinkInSphere, OrientedCobordism X Y → (F.obj X ⟶ F.obj Y)}
    (hT : IsOrientedExtension F T) (X : LinkInSphere) :
    T X X (Cobordism.cylinder X).toOrientedCobordism = 𝟙 (F.obj X) :=
  (hT.2 X X _).trans ((congrArg F.map (Hom.mk_cylinder X)).trans (F.map_id X))

/-- Then an ambient isotopy that does not move the points near the boundary does not change the
maps. -/
theorem eq_of_fixesNear {T : ∀ X Y : LinkInSphere, OrientedCobordism X Y → (F.obj X ⟶ F.obj Y)}
    (hT : IsOrientedExtension F T) {X Y : LinkInSphere} {C : OrientedCobordism X Y}
    {φ : Published2.AmbientIsotopy (𝓡∂ (3 + 1)) C.space.carrier}
    (hφ : φ.FixesNear ((𝓡∂ (3 + 1)).boundary C.space.carrier))
    {S : OrientedSurface (𝓡∂ (3 + 1)) C.space.carrier} {hb hi ho}
    (hc : φ.stage 1 '' C.surface.carrier = S.carrier)
    (hf : mapFrames (φ.stage 1) C.surface = S.frames) :
    T X Y C = T X Y ⟨C.space, C.isProduct', S, hb, hi, ho⟩ := by
  obtain ⟨j₁, j₂, h⟩ := C.isGluingBy_cylinder_right
  have h' := hT.1 _ _ _ _ _ _ _ _ (h.of_isDiffeomorphism
    (C.isDiffeomorphism_of_fixesNear (hb := hb) (hi := hi) (ho := ho) hφ hc hf))
  rw [eq_id_of_isOrientedExtension hT, Category.comp_id] at h'
  exact h'.symm

/-- Then its maps of framed link cobordisms do not depend on the framing. -/
theorem map_eq_of_isOrientedExtension
    {T : ∀ X Y : LinkInSphere, OrientedCobordism X Y → (F.obj X ⟶ F.obj Y)}
    (hT : IsOrientedExtension F T) {X Y : LinkInSphere} {C C' : Cobordism X Y}
    (h : C.toOrientedCobordism = C'.toOrientedCobordism) : F.map (Hom.mk C) = F.map (Hom.mk C') :=
  (hT.2 X Y C).symm.trans ((congrArg (T X Y) h).trans (hT.2 X Y C'))

/-- Where there is an extension, every link cobordism has exactly one map. -/
theorem existsUnique_isMovieMap (hF : ExtendsKhR N F) (X Y : DrawnLink)
    (S : Knot.LinkCobordism X.link Y.link) :
    ∃! f : KhR N ℤ X.diagram →ₗ[ℤ] KhR N ℤ Y.diagram, IsMovieMap N ℤ X Y S f := by
  obtain ⟨K, hK⟩ := FurtherTheory.TreeChart.exists_isVerticalLink X
  obtain ⟨K', hK'⟩ := FurtherTheory.TreeChart.exists_isVerticalLink Y
  obtain ⟨C, hC⟩ := exists_isEuclidean hK hK' S
  obtain ⟨T, -, e, -, h⟩ := hF
  refine ⟨(e Y K' hK').toLinearMap ∘ₗ (T _ _ C).toLinearMap ∘ₗ
    (e X K hK).symm.toLinearMap, (h X Y K K' hK hK' S C hC _).2 fun x => by simp, fun f hf => ?_⟩
  refine LinearMap.ext fun y => ?_
  have := (h X Y K K' hK hK' S C hC f).1 hf ((e X K hK).symm y)
  simpa using this

/-- An extension has one map for all cobordisms in 3-spheres that come from the same link cobordism
of `ℝ³ × [0, 1]`, whatever framings they have. -/
theorem map_eq_of_isEuclidean (hF : ExtendsKhR N F) {X Y : DrawnLink} {K K' : SphereLink}
    (hK : IsVerticalLink K X.link) (hK' : IsVerticalLink K' Y.link)
    {S : Knot.LinkCobordism X.link Y.link} {C C' : Cobordism (ofSphereLink K) (ofSphereLink K')}
    (hC : C.IsEuclidean S) (hC' : C'.IsEuclidean S) (x : ⨁ p, (F.obj (ofSphereLink K)).part p) :
    (F.map (Hom.mk C)).toLinearMap x = (F.map (Hom.mk C')).toLinearMap x := by
  obtain ⟨f, hf, -⟩ := existsUnique_isMovieMap hF X Y S
  obtain ⟨T, hT, e, -, h⟩ := hF
  rw [← hT.2, ← hT.2]
  exact (e Y K' hK').injective
    (((h X Y K K' hK hK' S _ hC f).1 hf x).symm.trans ((h X Y K K' hK hK' S _ hC' f).1 hf x))

/-- An element of a part of `KhR_N` has no component in the other bidegrees, and vanishes with its
own. -/
theorem component_of_mem_part {D : GlFoam.DrawnDiagram} {c : ℤ × ℤ} {z : KhR N ℤ D}
    (hz : z ∈ KhR.part N ℤ D c) :
    (∀ c', c' ≠ c → KhR.proj N ℤ D c'.1 c'.2 z = 0) ∧
    (KhR.proj N ℤ D c.1 c.2 z = 0 → z = 0) := by
  obtain ⟨v, rfl⟩ := hz
  exact ⟨fun c' h => KhR.proj_of_ne (Ne.symm h) v,
    fun h => by rw [KhR.proj_of_self] at h; rw [h, map_zero]⟩

/-- An extension has the parts of `KhR_N` of a diagram, in the framed degrees. -/
theorem nonempty_part_equiv (hF : ExtendsKhR N F) (X : DrawnLink) {K : SphereLink}
    (hK : IsVerticalLink K X.link) (p : ℤ × ℤ) :
    Nonempty ((F.obj (ofSphereLink K)).part p ≃+
      KhR.part N ℤ X.diagram (framedDegree N X p)) := by
  classical
  obtain ⟨_, -, e, h', -⟩ := hF
  have h : ∀ q v, e X K hK (DirectSum.lof ℤ _ (fun p => (F.obj (ofSphereLink K)).part p) q v) ∈
      KhR.part N ℤ X.diagram (framedDegree N X q) := h' X K hK
  have hφ : Function.Injective (framedDegree N X) := fun a b hab => by
    simp only [framedDegree, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (by linarith [hab.2])
  let co := fun c : ℤ × ℤ => KhR.proj N ℤ X.diagram c.1 c.2
  have key : ∀ (x : ⨁ p, (F.obj (ofSphereLink K)).part p) (q : ℤ × ℤ),
      co (framedDegree N X q) (e X K hK x) = co (framedDegree N X q)
        (e X K hK (DirectSum.lof ℤ _ (fun p => (F.obj (ofSphereLink K)).part p) q (x q))) := by
    intro x q
    induction x using DirectSum.induction_on with
    | zero => simp
    | of q' v =>
      by_cases hq : q' = q
      · subst hq
        rw [DirectSum.of_eq_same]
        rfl
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq), map_zero, map_zero, map_zero]
        exact (component_of_mem_part (h q' v)).1 _ fun hc => hq (hφ hc).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply, map_add, map_add, map_add]
  let g : (F.obj (ofSphereLink K)).part p →+ KhR.part N ℤ X.diagram (framedDegree N X p) :=
    ((e X K hK).toAddEquiv.toAddMonoidHom.comp
      (DirectSum.of (fun p => (F.obj (ofSphereLink K)).part p) p)).codRestrict _ (h p)
  refine ⟨AddEquiv.ofBijective g ⟨fun v w hvw => DirectSum.of_injective p
    ((e X K hK).injective (congrArg Subtype.val hvw)), fun y => ?_⟩⟩
  have hy := component_of_mem_part y.2
  have h0 : ∀ q, q ≠ p → (e X K hK).symm y q = 0 := fun q hq => by
    have h1 := key ((e X K hK).symm y) q
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 := (component_of_mem_part (h q ((e X K hK).symm y q))).2
      (h1.symm.trans (hy.1 _ fun hc => hq (hφ hc)))
    exact DirectSum.of_injective q (((e X K hK).injective (h2.trans (map_zero _).symm)).trans
      (map_zero _).symm)
  refine ⟨(e X K hK).symm y p, Subtype.ext ((e X K hK).symm.injective ?_)⟩
  refine ((e X K hK).symm_apply_apply _).trans (DFunLike.ext _ _ fun q => ?_)
  by_cases hq : q = p
  · subst hq
    exact DirectSum.of_eq_same _ _
  · exact (DirectSum.of_eq_of_ne _ _ _ hq).trans (h0 q hq).symm

/-- On the unknot an extension has something in the `N` bidegrees `(0, 1 - N + 2 i)`, `i < N`, and
nothing elsewhere. -/
theorem nontrivial_circle_iff (hF : ExtendsKhR N F) {K : SphereLink}
    (hK : IsVerticalLink K DrawnExamples.circle.link) (p : ℤ × ℤ) :
    Nontrivial ((F.obj (ofSphereLink K)).part p) ↔ ∃ i < N, p = (0, 1 - (N : ℤ) + 2 * i) := by
  obtain ⟨u⟩ := nonempty_part_equiv hF DrawnExamples.circle hK p
  have h0 : framedDegree N DrawnExamples.circle p = p := by
    have h : (∑ c, DrawnExamples.circle.diagram.crossingSign c) = 0 :=
      Finset.sum_eq_zero fun c _ => c.elim0
    simp [framedDegree, h]
  rw [h0] at u
  rw [u.toEquiv.nontrivial_congr]
  constructor
  · intro h
    by_contra hp
    push Not at hp
    exact not_subsingleton_iff_nontrivial.2 h (LinkHomologyTest.diamond_part_eq_bot N ℤ hp)
  · rintro ⟨i, hi, rfl⟩
    exact LinkHomologyTest.diamond_part_nontrivial N ℤ i hi

/-- Diagrams with homotopy equivalent complexes have the same parts. -/
theorem nonempty_part_equiv_of_homotopyInverse {D D' : GlFoam.DrawnDiagram}
    {f : GradedChainMap N D D' 0} {g : GradedChainMap N D' D 0} (h : f.IsHomotopyInverse g)
    (p : ℤ × ℤ) : Nonempty (KhR.part N ℤ D p ≃+ KhR.part N ℤ D' p) := by
  obtain ⟨h1, h2⟩ := LinkHomologyTest.homologyMap_homotopyInverse N ℤ _ _ f g h
  have hp : (p.1, p.2 + 0) = p := Prod.ext rfl (add_zero _)
  have hf : ∀ x ∈ KhR.part N ℤ D p, f.homologyMap ℤ x ∈ KhR.part N ℤ D' p := fun x hx =>
    hp ▸ LinkHomologyTest.homologyMap_mem_part f p hx
  have hg : ∀ x ∈ KhR.part N ℤ D' p, g.homologyMap ℤ x ∈ KhR.part N ℤ D p := fun x hx =>
    hp ▸ LinkHomologyTest.homologyMap_mem_part g p hx
  exact ⟨(LinearEquiv.ofLinearMap ((f.homologyMap ℤ).restrict hf) ((g.homologyMap ℤ).restrict hg)
    (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h2 x))
    (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h1 x))).toAddEquiv⟩

/-- A positive curl lowers the quantum degree of an extension by `N - 1`. -/
theorem nonempty_part_curl (hN : 2 ≤ N) (hF : ExtendsKhR N F) {K K' : SphereLink}
    (hK : IsVerticalLink K FirstMove.source.link) (hK' : IsVerticalLink K' FirstMove.target.link)
    (p : ℤ × ℤ) : Nonempty ((F.obj (ofSphereLink K)).part p ≃+
      (F.obj (ofSphereLink K')).part (p.1, p.2 - ((N : ℤ) - 1))) := by
  obtain ⟨u⟩ := nonempty_part_equiv hF FirstMove.source hK p
  obtain ⟨u'⟩ := nonempty_part_equiv hF FirstMove.target hK' (p.1, p.2 - ((N : ℤ) - 1))
  have h0 : framedDegree N FirstMove.source p = p := by
    have h : (∑ c, FirstMove.source.diagram.crossingSign c) = 0 :=
      Finset.sum_eq_zero fun c _ => c.elim0
    simp [framedDegree, h]
  have h1 : framedDegree N FirstMove.target (p.1, p.2 - ((N : ℤ) - 1)) = p := by
    have h : (∑ c, FirstMove.target.diagram.crossingSign c) = 1 :=
      (Finset.sum_congr rfl fun c _ => if_pos ((StandardCurl.isPositive_curl true c).2 rfl)).trans
        rfl
    simp [framedDegree, h]
  rw [h0] at u
  rw [h1] at u'
  obtain ⟨f, hf⟩ := StandardCurl.exists_isReidemeisterMap_curl hN true
  obtain ⟨g, -, hfg⟩ := hf.exists_inverse
  obtain ⟨v⟩ := nonempty_part_equiv_of_homotopyInverse hfg p
  exact ⟨u.trans (v.trans u'.symm)⟩

/-- An extension determines `N`. -/
theorem eq_of_extendsKhR {M : ℕ} (hN : 1 ≤ N) (hF : ExtendsKhR N F) (hF' : ExtendsKhR M F) :
    N = M := by
  obtain ⟨K, hK⟩ := FurtherTheory.TreeChart.exists_isVerticalLink DrawnExamples.circle
  have h := fun p => (nontrivial_circle_iff hF hK p).symm.trans (nontrivial_circle_iff hF' hK p)
  obtain ⟨i, hi, h1⟩ := (h (0, 1 - (N : ℤ) + 2 * (0 : ℕ))).1 ⟨0, hN, rfl⟩
  obtain ⟨j, hj, h2⟩ := (h (0, 1 - (M : ℤ) + 2 * (0 : ℕ))).2 ⟨0, by omega, rfl⟩
  simp only [Prod.mk.injEq, true_and] at h1 h2
  omega

/-- A link homology that vanishes on all links is no extension. -/
theorem not_extendsKhR_of_subsingleton
    (h : ∀ X p, Subsingleton ((F.obj X).part p)) : ¬ ExtendsKhR N F := fun hF => by
  obtain ⟨K, hK⟩ := FurtherTheory.TreeChart.exists_isVerticalLink DrawnExamples.empty
  obtain ⟨u⟩ := nonempty_part_equiv hF DrawnExamples.empty hK (0, 0)
  have h0 : framedDegree N DrawnExamples.empty (0, 0) = (0, 0) := by
    have h : (∑ c, DrawnExamples.empty.diagram.crossingSign c) = 0 :=
      Finset.sum_eq_zero fun c _ => c.elim0
    simp [framedDegree, h]
  rw [h0] at u
  have := h (ofSphereLink K) (0, 0)
  exact not_subsingleton_iff_nontrivial.2 (LinkHomologyTest.empty_part_nontrivial N ℤ)
    u.symm.toEquiv.subsingleton

/-- Two extensions have isomorphic values on the links of `ℝ³`, in a way that respects the maps of
the link cobordisms. -/
theorem exists_equiv (hF : ExtendsKhR N F) (hG : ExtendsKhR N G) :
    ∃ u : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
        ((⨁ p, (F.obj (ofSphereLink K)).part p) ≃ₗ[ℤ] ⨁ p, (G.obj (ofSphereLink K)).part p),
      ∀ (X Y : DrawnLink) (K K' : SphereLink) (hK : IsVerticalLink K X.link)
        (hK' : IsVerticalLink K' Y.link) (S : Knot.LinkCobordism X.link Y.link)
        (C : Cobordism (ofSphereLink K) (ofSphereLink K')), C.IsEuclidean S → ∀ x,
          u Y K' hK' ((F.map (Hom.mk C)).toLinearMap x) =
            (G.map (Hom.mk C)).toLinearMap (u X K hK x) := by
  have hm := fun X Y S => (existsUnique_isMovieMap hF X Y S).exists
  obtain ⟨T, hT, e, -, h⟩ := hF
  obtain ⟨T', hT', e', -, h'⟩ := hG
  refine ⟨fun X K hK => (e X K hK).trans (e' X K hK).symm, fun X Y K K' hK hK' S C hC x => ?_⟩
  rw [← hT.2, ← hT'.2]
  obtain ⟨f, hf⟩ := hm X Y S
  have h1 := (h X Y K K' hK hK' S _ hC f).1 hf x
  have h2 := (h' X Y K K' hK hK' S _ hC f).1 hf ((e' X K hK).symm (e X K hK x))
  rw [LinearEquiv.apply_symm_apply] at h2
  rw [LinearEquiv.trans_apply, ← h1, h2, LinearEquiv.symm_apply_apply]
  rfl

end FurtherTheorems.LinksInSpheres.ExtensionSanity

end
