/-
Open-closed cobordisms as ⟨2⟩-manifolds with a parametrised black boundary.
-/
import Canon.Bordism.OpenClosed.Collared
import Canon.Lemmas.Checks.OpenClosed.CollarFaces
import Canon.Lemmas.Checks.OpenClosed.CollarOrientation
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.ProdSum
import Canon.Lemmas.OpenClosedBordism.Equiv
import Canon.Manifold.Orientation.ModelChange

/-!
# Open-closed cobordisms are the ⟨2⟩-manifolds with parametrised black boundary

Lauda and Pfeiffer define an open-closed cobordism as a compact oriented surface with two faces, the
black and the coloured boundary, and a morphism by an orientation-preserving diffeomorphism of
`X* ⊔ Y` onto the black boundary.  `OpenClosedBordism X Y` asks for collars of the two ends instead,
and for no faces.  The two notions have the same equivalence classes.

## Main definitions

* `Checks.FacedCobordism X Y`: the cobordisms of the source.
* `Checks.FacedCobordism.Equivalent V V'`: their equivalence.
* `Checks.FacedCobordism.ofBordism W`: the faces of a collared cobordism.

## Main results

* `Checks.FacedCobordism.exists_ofBordism_equivalent`: every cobordism of the source has collars.
* `Checks.FacedCobordism.ofBordism_equivalent_iff`: the two equivalences agree.
* `Checks.FacedCobordism.bijective_ofBordism`: the bijection of classes.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Module ChartedSpace

noncomputable section

namespace Checks

/-- An open-closed cobordism from `X` to `Y` as in the source: a compact oriented surface with
corners, an ⟨2⟩-manifold with faces `∂₀`, the black boundary, and `∂₁`, the coloured boundary, and a
diffeomorphism of `X* ⊔ Y` onto the black boundary, which preserves orientation and sends end points
to corners. -/
structure FacedCobordism (X Y : CompactOrientedCurve) where
  /-- The set of points of the surface. -/
  carrier : Type
  /-- The topology of the surface. -/
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  /-- The charts of the surface. -/
  [chartedSpace : ChartedSpace (EuclideanQuadrant 2) carrier]
  [isManifold : IsManifold (𝓠 2) ∞ carrier]
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓠 2) carrier
  /-- The two faces. -/
  faces : JanichStructure (m := 2) carrier 2
  /-- The parametrisation of the black boundary. -/
  black : X.carrier ⊕ Y.carrier → carrier
  contMDiff_black : ContMDiff (𝓡∂ 1) (𝓠 2) ∞ black
  injective_black : Injective black
  injective_mfderiv_black : ∀ z, Injective (mfderiv (𝓡∂ 1) (𝓠 2) black z)
  range_black : range black = faces.face 0
  black_mem : ∀ z, (𝓡∂ 1).IsBoundaryPoint z → black z ∈ faces.face 1
  isBoundaryOriented :
    IsBoundaryOriented ((-X.orientation).sum Y.orientation) black orientation

namespace FacedCobordism

variable {X Y : CompactOrientedCurve}

instance (V : FacedCobordism X Y) : TopologicalSpace V.carrier := V.topologicalSpace

instance (V : FacedCobordism X Y) : T2Space V.carrier := V.t2Space

instance (V : FacedCobordism X Y) : CompactSpace V.carrier := V.compactSpace

instance (V : FacedCobordism X Y) : ChartedSpace (EuclideanQuadrant 2) V.carrier := V.chartedSpace

instance (V : FacedCobordism X Y) : IsManifold (𝓠 2) ∞ V.carrier := V.isManifold

/-- Two cobordisms are equivalent when an orientation-preserving diffeomorphism of ⟨2⟩-manifolds
commutes with the parametrisations of the black boundaries. -/
def Equivalent (V V' : FacedCobordism X Y) : Prop :=
  ∃ ψ : V.carrier ≃ₘ^∞⟮𝓠 2, 𝓠 2⟯ V'.carrier, V.orientation.Preserves V'.orientation ψ ∧
    (∀ i, ψ '' V.faces.face i = V'.faces.face i) ∧ ∀ z, ψ (V.black z) = V'.black z

/-- **The black boundary has a collar.** -/
theorem exists_collar (V : FacedCobordism X Y) :
    ∃ c : EuclideanHalfSpace 1 × (X.carrier ⊕ Y.carrier) → V.carrier,
      IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c ∧ Injective c ∧
        (∀ z, c (halfLineMk 0, z) = V.black z) ∧
        (BordismB.halfLine.prod ((-X.orientation).sum Y.orientation)).Reverses V.orientation c := by
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_janich V.faces 0
    (by rw [finrank_euclideanSpace_fin]) V.contMDiff_black V.injective_black
    V.injective_mfderiv_black V.range_black fun z hz =>
      mem_biUnion (show (1 : Fin 2) ≠ 0 by decide) (V.black_mem z hz)
  refine ⟨c, hc, hci, hc0, ?_⟩
  have hb : (fun z => c (halfLineMk 0, z)) = V.black := funext hc0
  refine (reverses_collar_iff_of_janich V.faces 0 hc
    (fun z => by rw [hc0, ← V.range_black]; exact mem_range_self z) (by simp)).2 ?_
  rw [hb]
  exact V.isBoundaryOriented

/-- The coloured boundary is the boundary without the interior of the black boundary. -/
theorem face_one_eq (V : FacedCobordism X Y) : V.faces.face 1 =
    (𝓠 2).boundary V.carrier \ V.black '' (𝓡∂ 1).interior (X.carrier ⊕ Y.carrier) := by
  obtain ⟨c, hc, -, hc0, -⟩ := V.exists_collar
  have hb : ∀ i, V.faces.face i ⊆ (𝓠 2).boundary V.carrier := fun i => by
    rw [← V.faces.iUnion_face]
    exact subset_iUnion _ i
  ext v
  constructor
  · refine fun hv => ⟨hb 1 hv, ?_⟩
    rintro ⟨z, hz, rfl⟩
    have h2 : cornerIndex (m := 2) (c (halfLineMk 0, z)) = 2 := by
      rw [hc0, cornerIndex_eq_two_iff_mem V.faces, Fin.forall_fin_two]
      exact ⟨V.range_black ▸ mem_range_self z, hv⟩
    exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint z).1 hz
      ((cornerIndex_collar_eq_two_iff hc _ z).1 h2).2
  · rintro ⟨hv, hvi⟩
    rw [← V.faces.iUnion_face] at hv
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    fin_cases i
    · obtain ⟨z, rfl⟩ := V.range_black ▸ hi
      refine V.black_mem z (by_contra fun h => hvi (mem_image_of_mem _ ?_))
      exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint z).2 h
    · exact hi

/-- A diffeomorphism which commutes with the parametrisations respects the faces. -/
theorem image_face_eq {V V' : FacedCobordism X Y} (ψ : V.carrier ≃ₘ^∞⟮𝓠 2, 𝓠 2⟯ V'.carrier)
    (hψ : ∀ z, ψ (V.black z) = V'.black z) (i : Fin 2) :
    ψ '' V.faces.face i = V'.faces.face i := by
  have hb : ψ ∘ V.black = V'.black := funext hψ
  fin_cases i
  · change ψ '' V.faces.face 0 = V'.faces.face 0
    rw [← V.range_black, ← V'.range_black, ← range_comp, hb]
  · change ψ '' V.faces.face 1 = V'.faces.face 1
    rw [V.face_one_eq, V'.face_one_eq, image_sdiff (f := ψ) ψ.injective, ψ.image_boundary (by simp),
      ← image_comp, hb]

/-! ### The faces of a collared cobordism -/

variable (W : OpenClosedBordism X Y)

/-- The collar of both ends of a cobordism, in the surface charted over the quadrant. -/
def collar : EuclideanHalfSpace 1 × (X.carrier ⊕ Y.carrier) → OverQuadrant W.carrier :=
  fun p => overQuadrant W.carrier (elimCollar W.inCollar W.outCollar p)

/-- The collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar : IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ (collar W) := fun p =>
  (isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_inCollar
    W.isLocalDiffeomorph_outCollar p).comp (𝓠 2) _ ((overQuadrant W.carrier).isLocalDiffeomorph _)

/-- The collar is injective. -/
theorem injective_collar : Injective (collar W) :=
  (overQuadrant W.carrier).injective.comp (injective_elimCollar W.injective_inCollar
    W.injective_outCollar W.disjoint_range)

/-- The bottom of the collar is made of the two ends. -/
theorem collar_zero (z : X.carrier ⊕ Y.carrier) :
    collar W (halfLineMk 0, z) = overQuadrant W.carrier (Sum.elim W.inEnd W.outEnd z) := by
  rcases z with x | y
  exacts [congrArg _ (W.inCollar_zero x), congrArg _ (W.outCollar_zero y)]

/-- The orientation of a cobordism, in the surface charted over the quadrant. -/
def orientationOverQuadrant (W : OpenClosedBordism X Y) :
    Manifold.Orientation (𝓠 2) (OverQuadrant W.carrier) :=
  ModelChange.orientation (contMDiffOn_toQuadrant.of_le (by simp))
    (contMDiffOn_toQuadrant_symm.of_le (by simp)) W.orientation

/-- The corners are the same for both models. -/
theorem cornerIndex_overQuadrant_iff (w : W.carrier) :
    cornerIndex (m := 2) (overQuadrant W.carrier w) = 2 ↔ IsCornerPoint w := by
  rw [← isCornerPoint_overQuarterPlane_iff]
  exact IsLocalDiffeomorphAt.isCornerPoint_iff
    (f := overQuarterPlane (OverQuadrant W.carrier) ∘ overQuadrant W.carrier)
    (((overQuadrant W.carrier).isLocalDiffeomorph w).comp quarterPlane _
      ((overQuarterPlane _).isLocalDiffeomorph _))

/-- The faces of a collared cobordism: the two ends, and the free boundary. -/
theorem isTwoFaces_ends : IsTwoFaces ![range fun z => collar W (halfLineMk 0, z),
    (𝓠 2).boundary (OverQuadrant W.carrier) \
      (fun z => collar W (halfLineMk 0, z)) '' (𝓡∂ 1).interior (X.carrier ⊕ Y.carrier)] := by
  refine isTwoFaces_of_collar (isLocalDiffeomorph_collar W) (injective_collar W) fun v hv => ?_
  obtain ⟨w, rfl⟩ := (overQuadrant W.carrier).surjective v
  rcases W.corner_mem w ((cornerIndex_overQuadrant_iff W w).1 hv) with ⟨x, -, rfl⟩ | ⟨y, -, rfl⟩
  exacts [⟨Sum.inl x, collar_zero W _⟩, ⟨Sum.inr y, collar_zero W _⟩]

/-- The collar of both ends, the incoming one with the opposite orientation, reverses
orientation. -/
theorem reverses_collar :
    (BordismB.halfLine.prod ((-X.orientation).sum Y.orientation)).Reverses
      (orientationOverQuadrant W) (collar W) := by
  refine (ModelChange.reverses_equiv_comp_iff _ _
    ((isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_inCollar
      W.isLocalDiffeomorph_outCollar).contMDiff.mdifferentiable (by simp))).2 ?_
  refine (Orientation.preserves_prod_sum_iff BordismB.halfLine (-X.orientation) Y.orientation
    (-W.orientation) _).2 ⟨?_, W.reverses_outCollar⟩
  rw [Orientation.prod_neg]
  exact Orientation.preserves_neg_neg_iff.2 W.preserves_inCollar

/-- **The faces of a collared cobordism.**  The black boundary consists of the two ends. -/
def ofBordism : FacedCobordism X Y where
  carrier := OverQuadrant W.carrier
  orientation := orientationOverQuadrant W
  faces := (isTwoFaces_ends W).janichStructure
  black z := collar W (halfLineMk 0, z)
  contMDiff_black := (isLocalDiffeomorph_collar W).contMDiff.comp
    (contMDiff_const.prodMk contMDiff_id)
  injective_black _ _ h := congrArg Prod.snd (injective_collar W h)
  injective_mfderiv_black z := by
    have h := ((isLocalDiffeomorph_collar W).mfderivToContinuousLinearEquiv (by simp)
      (halfLineMk 0, z)).injective
    intro v w hvw
    have hd : MDifferentiableAt quarterPlane (𝓠 2) (collar W) (halfLineMk 0, z) :=
      ((isLocalDiffeomorph_collar W) _).mdifferentiableAt (by simp)
    exact congrArg Prod.snd (h ((mfderiv_bottom hd v).trans (hvw.trans (mfderiv_bottom hd w).symm)))
  range_black := rfl
  black_mem z hz := by
    refine ⟨(isBoundaryPoint_collar_iff (isLocalDiffeomorph_collar W) _ z).2 (Or.inl rfl), ?_⟩
    rintro ⟨z', hz', h⟩
    obtain rfl : z' = z := congrArg Prod.snd (injective_collar W h)
    exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint z').1 hz' hz
  isBoundaryOriented := (reverses_collar_iff_of_janich (isTwoFaces_ends W).janichStructure 0
    (isLocalDiffeomorph_collar W) (fun z => mem_range_self z) (by simp)).1 (reverses_collar W)

/-- The parametrisation of the black boundary is made of the two ends. -/
theorem ofBordism_black (z : X.carrier ⊕ Y.carrier) :
    (ofBordism W).black z = overQuadrant W.carrier (Sum.elim W.inEnd W.outEnd z) :=
  collar_zero W z

/-- The coloured boundary is the free boundary. -/
theorem ofBordism_face_one :
    (ofBordism W).faces.face 1 = overQuadrant W.carrier '' W.freeBoundary := by
  rw [face_one_eq, OpenClosedBordism.freeBoundary,
    image_sdiff (f := overQuadrant W.carrier) (overQuadrant W.carrier).injective,
    (overQuadrant W.carrier).image_boundary (by simp)]
  congr 1
  rw [funext (ofBordism_black W)]
  refine (image_comp (overQuadrant W.carrier) (Sum.elim W.inEnd W.outEnd) _).trans (congrArg _ ?_)
  rw [ModelWithCorners.interior_disjointUnion, image_union, image_image, image_image]
  rfl

variable {W}

/-- **The two equivalences agree.** -/
theorem ofBordism_equivalent_iff {W' : OpenClosedBordism X Y} :
    (ofBordism W).Equivalent (ofBordism W') ↔ W.Equiv W' := by
  constructor
  · rintro ⟨ψ, hψo, -, hψ⟩
    have key : ∀ z, (overQuadrant W'.carrier).symm (ψ (overQuadrant W.carrier
        (Sum.elim W.inEnd W.outEnd z))) = Sum.elim W'.inEnd W'.outEnd z := fun z => by
      have h := hψ z
      rw [ofBordism_black, ofBordism_black] at h
      exact ((overQuadrant W'.carrier).toEquiv.symm_apply_eq).2 h
    refine ⟨((overQuadrant W.carrier).trans ψ).trans (overQuadrant W'.carrier).symm, ?_,
      fun x => key (Sum.inl x), fun y => key (Sum.inr y)⟩
    exact ((ModelChange.preserves_equiv _ _ W.orientation).diffeomorph_trans hψo).diffeomorph_trans
      (ModelChange.preserves_equiv_symm _ _ W'.orientation)
  · rintro ⟨ψ, hψo, hi, ho⟩
    let φ : (ofBordism W).carrier ≃ₘ^∞⟮𝓠 2, 𝓠 2⟯ (ofBordism W').carrier :=
      ((overQuadrant W.carrier).symm.trans ψ).trans (overQuadrant W'.carrier)
    have key : ∀ z, φ ((ofBordism W).black z) = (ofBordism W').black z := fun z => by
      rw [ofBordism_black, ofBordism_black]
      refine congrArg (fun w => overQuadrant W'.carrier (ψ w))
        ((overQuadrant W.carrier).symm_apply_apply _) |>.trans ?_
      rcases z with x | y
      exacts [congrArg _ (hi x), congrArg _ (ho y)]
    exact ⟨φ, ((ModelChange.preserves_equiv_symm _ _ W.orientation).diffeomorph_trans
      hψo).diffeomorph_trans (ModelChange.preserves_equiv _ _ W'.orientation),
      image_face_eq φ key, key⟩

/-- **Every cobordism of the source has collars**: up to equivalence it is a collared cobordism. -/
theorem exists_ofBordism_equivalent (V : FacedCobordism X Y) :
    ∃ W : OpenClosedBordism X Y, (ofBordism W).Equivalent V := by
  obtain ⟨c, hc, hci, hc0, hrev⟩ := V.exists_collar
  let o : Manifold.Orientation quarterPlane (OverQuarterPlane V.carrier) :=
    ModelChange.orientation (contMDiffOn_toQuadrant_symm.of_le (by simp))
      (contMDiffOn_toQuadrant.of_le (by simp)) V.orientation
  let c' : EuclideanHalfSpace 1 × (X.carrier ⊕ Y.carrier) → OverQuarterPlane V.carrier :=
    fun p => overQuarterPlane V.carrier (c p)
  have hc' : IsLocalDiffeomorph quarterPlane quarterPlane ∞ c' := fun p =>
    (hc p).comp quarterPlane _ ((overQuarterPlane V.carrier).isLocalDiffeomorph _)
  have hci' : Injective c' := (overQuarterPlane V.carrier).injective.comp hci
  have hrev' : (BordismB.halfLine.prod ((-X.orientation).sum Y.orientation)).Reverses o c' :=
    (ModelChange.reverses_equiv_comp_iff _ _ (hc.contMDiff.mdifferentiable (by simp))).2 hrev
  have hor := (Orientation.preserves_prod_sum_iff BordismB.halfLine (-X.orientation) Y.orientation
    (-o) c').1 hrev'
  let W : OpenClosedBordism X Y :=
    { carrier := OverQuarterPlane V.carrier
      orientation := o
      inEnd := fun x => overQuarterPlane V.carrier (V.black (Sum.inl x))
      outEnd := fun y => overQuarterPlane V.carrier (V.black (Sum.inr y))
      exists_collars := by
        refine ⟨c' ∘ Prod.map id Sum.inl, c' ∘ Prod.map id Sum.inr, ⟨fun p => ?_,
          hci'.comp (injective_id.prodMap Sum.inl_injective), ?_,
            fun x => congrArg (overQuarterPlane V.carrier) (hc0 (Sum.inl x))⟩,
          ⟨fun p => ?_, hci'.comp (injective_id.prodMap Sum.inr_injective), hor.2,
            fun y => congrArg (overQuarterPlane V.carrier) (hc0 (Sum.inr y))⟩, ?_⟩
        · exact ((isLocalDiffeomorphAt_inl p).comp quarterPlane _ ((Diffeomorph.prodSumDistrib
            (𝓡∂ 1) (𝓡∂ 1) X.carrier Y.carrier (EuclideanHalfSpace 1) ∞).symm.isLocalDiffeomorph
              _)).comp quarterPlane _ (hc' _)
        · have h := hor.1
          rw [Orientation.prod_neg] at h
          exact Orientation.preserves_neg_neg_iff.1 h
        · exact ((isLocalDiffeomorphAt_inr p).comp quarterPlane _ ((Diffeomorph.prodSumDistrib
            (𝓡∂ 1) (𝓡∂ 1) X.carrier Y.carrier (EuclideanHalfSpace 1) ∞).symm.isLocalDiffeomorph
              _)).comp quarterPlane _ (hc' _)
        · rw [disjoint_left]
          rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
          exact Sum.inr_ne_inl (congrArg Prod.snd (hci' hq))
      corner_mem := by
        intro w hw
        obtain ⟨v, rfl⟩ := (overQuarterPlane V.carrier).surjective w
        have hv := (isCornerPoint_overQuarterPlane_iff v).1 hw
        obtain ⟨z, rfl⟩ : v ∈ range V.black :=
          V.range_black ▸ (cornerIndex_eq_two_iff_mem V.faces).1 hv 0
        rw [← hc0, cornerIndex_collar_eq_two_iff hc,
          ModelWithCorners.boundary_disjointUnion] at hv
        rcases hv.2 with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        exacts [Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨y, hy, rfl⟩] }
  let φ : (ofBordism W).carrier ≃ₘ^∞⟮𝓠 2, 𝓠 2⟯ V.carrier :=
    (overQuadrant W.carrier).symm.trans (overQuarterPlane V.carrier).symm
  have key : ∀ z, φ ((ofBordism W).black z) = V.black z := fun z => by
    rw [ofBordism_black]
    rcases z with x | y <;> rfl
  exact ⟨W, φ, (ModelChange.preserves_equiv_symm _ _ o).diffeomorph_trans
    (ModelChange.preserves_equiv_symm _ _ V.orientation), image_face_eq φ key, key⟩

/-- Equivalence of the cobordisms of the source is an equivalence relation. -/
theorem equivalence_equivalent :
    Equivalence (Equivalent : FacedCobordism X Y → FacedCobordism X Y → Prop) := by
  have hsymm : ∀ {V V' : FacedCobordism X Y}, V.Equivalent V' → V'.Equivalent V := by
    rintro V V' ⟨ψ, hψo, -, hψ⟩
    have key : ∀ z, ψ.symm (V'.black z) = V.black z := fun z =>
      (ψ.toEquiv.symm_apply_eq).2 (hψ z).symm
    exact ⟨ψ.symm, hψo.diffeomorph_symm, image_face_eq _ key, key⟩
  have htrans : ∀ {V V' V'' : FacedCobordism X Y}, V.Equivalent V' → V'.Equivalent V'' →
      V.Equivalent V'' := by
    rintro V V' V'' ⟨ψ, hψo, -, hψ⟩ ⟨ψ', hψo', -, hψ'⟩
    have key : ∀ z, (ψ.trans ψ') (V.black z) = V''.black z := fun z =>
      (congrArg ψ' (hψ z)).trans (hψ' z)
    exact ⟨ψ.trans ψ', hψo.diffeomorph_trans hψo', image_face_eq _ key, key⟩
  refine ⟨fun V => ?_, hsymm, htrans⟩
  obtain ⟨W, hW⟩ := V.exists_ofBordism_equivalent
  exact htrans (hsymm hW) hW

/-- **Collared cobordisms up to equivalence are the cobordisms of the source up to equivalence.** -/
theorem bijective_ofBordism : Bijective
    (Quot.map ofBordism fun _ _ => ofBordism_equivalent_iff.2 :
      Quot (OpenClosedBordism.Equiv : OpenClosedBordism X Y → OpenClosedBordism X Y → Prop) →
        Quot (Equivalent : FacedCobordism X Y → FacedCobordism X Y → Prop)) := by
  constructor
  · rintro ⟨W⟩ ⟨W'⟩ h
    exact Quot.sound (ofBordism_equivalent_iff.1 ((equivalence_equivalent.quot_mk_eq_iff _ _).1 h))
  · rintro ⟨V⟩
    obtain ⟨W, hW⟩ := V.exists_ofBordism_equivalent
    exact ⟨Quot.mk _ W, Quot.sound hW⟩

end FacedCobordism

end Checks
