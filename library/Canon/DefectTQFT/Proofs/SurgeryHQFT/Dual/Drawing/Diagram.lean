/-
The diagram of ribbons and coupons in a bordism read in space.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Reading
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The diagram of a reading

A reading of ribbons and coupons in a bordism gives a ribbon diagram in the cube between the
points of the two faces over the marks: curves, framings and squares are those of the data,
pushed into space by the reading and continued smoothly beyond their parameters.

## Main definitions

* `DefectTQFT.BordismRibbons.Reading.bottomBoundary`, `topBoundary`: the points on the faces.
* `DefectTQFT.BordismRibbons.Reading.diagram`: the diagram.
-/

open Set Function Filter Module CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.BordismRibbons.Reading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {T : BordismRibbons S S' W} (F : T.Reading)

/-- A tangent vector read in space. -/
def push (x : W.carrier) : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ × ℝ × ℝ :=
  mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) F.map x

theorem contMDiffAt_map {x : W.carrier} (hx : x ∈ F.dom) :
    ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F.map x :=
  F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hx)

theorem mdifferentiableAt_map {x : W.carrier} (hx : x ∈ F.dom) :
    MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) F.map x :=
  (F.contMDiffAt_map hx).mdifferentiableAt (by simp)

theorem strand_mem_dom (r : Fin T.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.strand r s ∈ F.dom :=
  F.points_subset (T.strand_mem_points r hs)

theorem plaque_mem_dom (c : Fin T.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.plaque c q ∈ F.dom :=
  F.points_subset (T.plaque_mem_points c hq)

/-- A core read in space, continued to the line. -/
theorem exists_strand (r : Fin T.graph.ribbons) :
    ∃ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s = F.map (T.strand r s) ∧
      deriv γ s = F.push (T.strand r s)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (T.strand r) (Icc 0 1) s (1 : ℝ)) := by
  have hmaps : MapsTo (T.strand r) (Icc 0 1) F.dom := fun s hs => F.strand_mem_dom r hs
  obtain ⟨γ, hγ, hγe⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one
    (contMDiffOn_iff_contDiffOn.1 (F.contMDiffOn.comp (T.strand_contMDiffOn r) hmaps))
  refine ⟨γ, hγ, fun s hs => ⟨hγe hs, ?_⟩⟩
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
  have h₁ := mfderiv_comp_mfderivWithin s (F.mdifferentiableAt_map (hmaps hs))
    ((T.strand_contMDiffOn r s hs).mdifferentiableWithinAt (by simp)) hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h₁
  rw [← (hγ.differentiable (by simp) s).derivWithin hu, derivWithin_congr hγe (hγe hs)]
  exact DFunLike.congr_fun h₁ (1 : ℝ)

/-- A framing read in space, continued to the line. -/
theorem exists_framing (r : Fin T.graph.ribbons) :
    ∃ ν : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ ν ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ν s = F.push (T.strand r s) (T.framing r s) := by
  have hmaps : MapsTo (T.strand r) (Icc 0 1) F.dom := fun s hs => F.strand_mem_dom r hs
  have hT := F.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    F.isOpen_dom.uniqueMDiffOn
  have hsm : ContDiffOn ℝ ∞ (fun s => F.push (T.strand r s) (T.framing r s)) (Icc 0 1) := by
    let band : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier := fun s =>
      ⟨T.strand r s, T.framing r s⟩
    refine contMDiffOn_iff_contDiffOn.1 (((contMDiff_snd_tangentBundle_modelSpace (ℝ × ℝ × ℝ)
      𝓘(ℝ, ℝ × ℝ × ℝ)).comp_contMDiffOn (hT.comp (f := band) (T.framing_contMDiffOn r)
        fun s hs => hmaps hs)).congr fun s hs => ?_)
    exact (congrArg (fun z => z.2) (tangentMapWithin_eq_tangentMap (p := band s)
      (F.isOpen_dom.uniqueMDiffWithinAt (hmaps hs))
      (F.mdifferentiableAt_map (hmaps hs))) :).symm
  obtain ⟨ν, hν, hνe⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one hsm
  exact ⟨ν, hν, hνe⟩

/-- A coupon read in space, continued to the plane. -/
theorem exists_plaque (c : Fin T.graph.coupons) :
    ∃ K : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ K ∧ (∀ q ∈ unitSquare, K q = F.map (T.plaque c q) ∧
      fderiv ℝ K q = fderiv ℝ (F.map ∘ T.plaque c) q ∧
      ∀ w, fderiv ℝ K q w = F.push (T.plaque c q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.plaque c) q w)) := by
  obtain ⟨g, hg, hge⟩ := T.exists_global_plaque c
  have hgq : ∀ q ∈ unitSquare, g q = T.plaque c q := fun q hq => (hge q hq).eq_of_nhds
  have hO : IsOpen (g ⁻¹' F.dom) := F.isOpen_dom.preimage hg.continuous
  have hsm : ContDiffOn ℝ ∞ (F.map ∘ g) (g ⁻¹' F.dom) :=
    contMDiffOn_iff_contDiffOn.1 (F.contMDiffOn.comp hg.contMDiffOn fun _ h => h)
  have hsq : unitSquare ⊆ g ⁻¹' F.dom := fun q hq => by
    show g q ∈ F.dom
    rw [hgq q hq]
    exact F.plaque_mem_dom c hq
  obtain ⟨K, hK, hKe⟩ := CGP.Bridge.exists_contDiff_eqOn_compact hO hsm
    (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare) hsq
  have hd : ∀ q ∈ unitSquare, fderiv ℝ K q = fderiv ℝ (F.map ∘ T.plaque c) q := fun q hq => by
    have hu := RibbonSkein.OtherBridge.uniqueDiffOn_unitSquare q hq
    rw [← (hK.differentiable (by simp) q).fderivWithin hu,
      fderivWithin_congr (s := unitSquare) hKe (hKe hq),
      ((hsm.contDiffAt (hO.mem_nhds (hsq hq))).differentiableAt (by simp)).fderivWithin hu]
    exact ((hge q hq).fun_comp F.map).fderiv_eq
  refine ⟨K, hK, fun q hq => ⟨(hKe hq).trans (congrArg F.map (hgq q hq)), hd q hq, fun w => ?_⟩⟩
  obtain ⟨O, hOo, hOsq, hOsm⟩ := T.plaque_contMDiffOn c
  have h₁ := mfderiv_comp q (F.mdifferentiableAt_map (F.plaque_mem_dom c hq))
    ((hOsm.contMDiffAt (hOo.mem_nhds (hOsq hq))).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h₁
  rw [hd q hq]
  exact DFunLike.congr_fun h₁ w

/-- The curve of a ribbon in space. -/
def curve (r : Fin T.graph.ribbons) : ℝ → ℝ × ℝ × ℝ :=
  (F.exists_strand r).choose

/-- The framing of a ribbon in space. -/
def normal (r : Fin T.graph.ribbons) : ℝ → ℝ × ℝ × ℝ :=
  (F.exists_framing r).choose

/-- The square of a coupon in space. -/
def square (c : Fin T.graph.coupons) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  (F.exists_plaque c).choose

theorem contDiff_curve (r : Fin T.graph.ribbons) : ContDiff ℝ ∞ (F.curve r) :=
  (F.exists_strand r).choose_spec.1

theorem curve_eq (r : Fin T.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    F.curve r s = F.map (T.strand r s) :=
  ((F.exists_strand r).choose_spec.2 s hs).1

theorem deriv_curve (r : Fin T.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (F.curve r) s = F.push (T.strand r s)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (T.strand r) (Icc 0 1) s (1 : ℝ)) :=
  ((F.exists_strand r).choose_spec.2 s hs).2

theorem contDiff_normal (r : Fin T.graph.ribbons) : ContDiff ℝ ∞ (F.normal r) :=
  (F.exists_framing r).choose_spec.1

theorem normal_eq (r : Fin T.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    F.normal r s = F.push (T.strand r s) (T.framing r s) :=
  (F.exists_framing r).choose_spec.2 s hs

theorem contDiff_square (c : Fin T.graph.coupons) : ContDiff ℝ ∞ (F.square c) :=
  (F.exists_plaque c).choose_spec.1

theorem square_eq (c : Fin T.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    F.square c q = F.map (T.plaque c q) :=
  ((F.exists_plaque c).choose_spec.2 q hq).1

theorem fderiv_square_eq (c : Fin T.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ (F.square c) q = fderiv ℝ (F.map ∘ T.plaque c) q :=
  ((F.exists_plaque c).choose_spec.2 q hq).2.1

theorem fderiv_square (c : Fin T.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (w : ℝ × ℝ) :
    fderiv ℝ (F.square c) q w = F.push (T.plaque c q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.plaque c) q w) :=
  ((F.exists_plaque c).choose_spec.2 q hq).2.2 w

omit F in
/-- The images of the standard basis under a bijective differential that preserves orientation
have a positive determinant. -/
theorem det3_pos_of_preservesAt {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}
    (hp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) h q) :
    0 < det3 (fderiv ℝ h q (1, 0, 0)) (fderiv ℝ h q (0, 1, 0)) (fderiv ℝ h q (0, 0, 1)) := by
  rcases lt_trichotomy 0
    (det3 (fderiv ℝ h q (1, 0, 0)) (fderiv ℝ h q (0, 1, 0)) (fderiv ℝ h q (0, 0, 1))) with
    hlt | heq | hgt
  · exact hlt
  · exfalso
    have hb := hp.bijective_mfderiv
    rw [mfderiv_eq_fderiv] at hb
    let e : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ := LinearEquiv.ofBijective (fderiv ℝ h q).toLinearMap hb
    have hdet := ((Basis.ofEquivFun spaceCoord).isUnit_det
      ((Basis.ofEquivFun spaceCoord).map e)).ne_zero
    rw [det_spaceBasis] at hdet
    simp only [Basis.map_apply, spaceBasis_apply.1, spaceBasis_apply.2.1,
      spaceBasis_apply.2.2] at hdet
    exact hdet heq.symm
  · exact absurd hp (not_preservesAt_space_of_det3_neg hgt)

/-- A leg of a coupon is a leg of its square in space. -/
theorem isLegAt {r : Fin T.graph.ribbons} {c : Fin T.graph.coupons} {e top : Bool} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hst : T.strand r (level e) = T.plaque c (x, level top))
    {a β : ℝ} {v₁ v₂ : EuclideanSpace ℝ (Fin (2 + 1))}
    (h₁ : v₁ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.plaque c) (x, level top) ((1 : ℝ), (0 : ℝ)))
    (h₂ : v₂ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.plaque c) (x, level top) ((0 : ℝ), (1 : ℝ)))
    (hβ : 0 < β) (hvel : (-outward e) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (T.strand r)
        (Icc 0 1) (level e) (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) =
      a • v₁ + (β * outward top) • v₂)
    {φ : ℝ × ℝ × ℝ → W.carrier} (hφ0 : φ 0 = T.strand r (level e))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0)
    (hφo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation φ 0)
    (hφ₁ : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = v₁)
    (hφ₂ : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = v₂)
    (hφ₃ : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
      (T.framing r (level e) : EuclideanSpace ℝ (Fin (2 + 1)))) :
    IsLegAt (F.curve r) (F.normal r) (F.square c) e top x := by
  have hl : level e ∈ Icc (0 : ℝ) 1 := level_mem e
  have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx, level_mem top⟩
  have hk : ∀ w, fderiv ℝ (F.square c) (x, level top) w = F.push (T.strand r (level e))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.plaque c) (x, level top) w) := fun w => by
    rw [F.fderiv_square c hq w, hst]
  set L := F.push (T.strand r (level e))
  refine ⟨?_, ⟨a, β, hβ, ?_⟩, ?_⟩
  · rw [F.curve_eq r hl, F.square_eq c hq, hst]
  · rw [F.deriv_curve r hl, hk, hk, ← h₁, ← h₂]
    exact (L.map_smul _ _).symm.trans ((congrArg L hvel).trans
      ((L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul _ _) (L.map_smul _ _))))
  · have hxdom : φ 0 ∈ F.dom := hφ0 ▸ F.strand_mem_dom r hl
    have hint : φ 0 ∈ (𝓡∂ (2 + 1)).interior W.carrier := by
      rw [hφ0, hst]
      exact T.plaque_interior c _ hq
    have hd : ∀ w, fderiv ℝ (F.map ∘ φ) 0 w =
        L (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 w) := fun w => by
      have h := mfderiv_comp (0 : ℝ × ℝ × ℝ) (F.mdifferentiableAt_map hxdom) hφ
      rw [mfderiv_eq_fderiv] at h
      rw [h, hφ0]
      rfl
    have h := det3_pos_of_preservesAt
      ((F.preserves _ hxdom hint).comp hφo (F.mdifferentiableAt_map hxdom) hφ)
    rw [hd, hd, hd, hφ₁, hφ₂, hφ₃, h₁, h₂, ← hk, ← hk, ← F.normal_eq r hl] at h
    exact h

/-- A product read along a collar: horizontal vectors stay as they are. -/
theorem push_product {Z : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × Z.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) {g : ℝ × ℝ → Z.carrier}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a : ℝ × ℝ} (ha : a ∈ U)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g U) {z : EuclideanHalfSpace 1} {h : ℝ}
    (hval : ∀ q ∈ U, c (z, g q) ∈ F.dom ∧ F.map (c (z, g q)) = (q.1, q.2, h)) (v : ℝ × ℝ) :
    F.push (c (z, g a)) (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (z, y)) (g a)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a v)) = (v.1, v.2, 0) := by
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a :=
    (hg.contMDiffAt (hU.mem_nhds ha)).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (z, y)) (g a) :=
    (hc.mdifferentiable (by simp) _).comp (g a)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hcomp := (F.mdifferentiableAt_map (hval a ha).1).hasMFDerivAt.comp a
    (hcd.hasMFDerivAt.comp a hgd.hasMFDerivAt)
  have hflat : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2, h) : ℝ × ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) a :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const h a))
  have h2 := hcomp.congr_of_eventuallyEq (f₁ := fun q : ℝ × ℝ => ((q.1, q.2, h) : ℝ × ℝ × ℝ))
    (eventually_of_mem (hU.mem_nhds ha) fun q hq => (hval q hq).2.symm)
  exact (DFunLike.congr_fun (hasMFDerivAt_unique (hasMFDerivAt_iff_hasFDerivAt.2 hflat) h2) v).symm

/-- The framing vector over a point of the bottom face. -/
def bottomVec (p : S.marks) : ℝ × ℝ :=
  ((F.bottomMap_spec p).2.2.2.2.2 p.1.vec).choose

theorem mfderiv_bottomVec (p : S.marks) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (F.bottomMap p) (F.bottom p) (F.bottomVec p) = p.1.vec :=
  ((F.bottomMap_spec p).2.2.2.2.2 p.1.vec).choose_spec

/-- The framing vector over a point of the top face. -/
def topVec (p : S'.marks) : ℝ × ℝ :=
  ((F.topMap_spec p).2.2.2.2.2 p.1.vec).choose

theorem mfderiv_topVec (p : S'.marks) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (F.topMap p) (F.top p) (F.topVec p) = p.1.vec :=
  ((F.topMap_spec p).2.2.2.2.2 p.1.vec).choose_spec

/-- The points of the bottom face. -/
def bottomBoundary : RibbonGraphB.Boundary C where
  pts := range fun p : S.marks => (F.bottom p, F.bottomVec p, p.1.colour, p.1.positive)
  finite := haveI := S.finite_marks.to_subtype; finite_range _
  mem_openSquare := by
    rintro _ ⟨p, rfl⟩
    exact F.bottom_mem p
  framing_ne_zero := by
    rintro _ ⟨p, rfl⟩ h
    have := F.mfderiv_bottomVec p
    rw [show F.bottomVec p = 0 from h] at this
    exact p.1.vec_ne_zero ((this.symm.trans (map_zero _)) :)
  position_injective := by
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ h
    obtain rfl : p = p' := F.bottom_injective h
    rfl

/-- The points of the top face. -/
def topBoundary : RibbonGraphB.Boundary C where
  pts := range fun p : S'.marks => (F.top p, F.topVec p, p.1.colour, p.1.positive)
  finite := haveI := S'.finite_marks.to_subtype; finite_range _
  mem_openSquare := by
    rintro _ ⟨p, rfl⟩
    exact F.top_mem p
  framing_ne_zero := by
    rintro _ ⟨p, rfl⟩ h
    have := F.mfderiv_topVec p
    rw [show F.topVec p = 0 from h] at this
    exact p.1.vec_ne_zero ((this.symm.trans (map_zero _)) :)
  position_injective := by
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ h
    obtain rfl : p = p' := F.top_injective h
    rfl

theorem map_inEnd (p : S.marks) :
    F.map (W.inEnd p.1.pt) = ((F.bottom p).1, (F.bottom p).2, 0) := by
  obtain ⟨-, hm, -, hp, -⟩ := F.bottomMap_spec p
  have h := (F.bottom_product p _ hm 0 ⟨le_rfl, F.width_pos⟩).2
  rwa [hp, mul_zero] at h

theorem map_outEnd (p : S'.marks) :
    F.map (W.outEnd p.1.pt) = ((F.top p).1, (F.top p).2, 1) := by
  obtain ⟨-, hm, -, hp, -⟩ := F.topMap_spec p
  have h := (F.top_product p _ hm 0 ⟨le_rfl, F.width_pos⟩).2
  rwa [hp, mul_zero, sub_zero] at h

/-- A ribbon that runs along the line over a point of a collar read as a product ends
vertically. -/
theorem isVerticalEnd_of_line {b : Fin T.graph.ribbons × Bool} {top : Bool}
    {Z : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × Z.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    {g : ℝ × ℝ → Z.carrier} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a : ℝ × ℝ} (ha : a ∈ U)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g U) {v : ℝ × ℝ} {h : ℝ → ℝ}
    (h0 : h 0 = level top)
    (hval : ∀ q ∈ U, ∀ u ∈ Ico (0 : ℝ) F.width, c (Manifold.halfLineMk u, g q) ∈ F.dom ∧
      F.map (c (Manifold.halfLineMk u, g q)) = (q.1, q.2, h u))
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 < k)
    (hline : ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < δ →
      (⟨T.strand b.1 s, T.framing b.1 s⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier) =
        tangentMap (𝓡 2) (𝓡∂ (2 + 1))
          (fun y => c (Manifold.halfLineMk (k * |s - level b.2|), y))
          ⟨g a, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a v⟩) :
    IsVerticalEnd (F.curve b.1) (F.normal b.1) b.2 top a v := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < δ → k * |s - level b.2| < F.width →
      F.curve b.1 s = (a.1, a.2, h (k * |s - level b.2|)) ∧
        F.normal b.1 s = (v.1, v.2, 0) := by
    intro s hs hsδ hsw
    have hu : k * |s - level b.2| ∈ Ico (0 : ℝ) F.width :=
      ⟨mul_nonneg hk.le (abs_nonneg _), hsw⟩
    have hT := hline s hs hsδ
    obtain ⟨hp, hv⟩ := Bundle.TotalSpace.mk.inj hT
    refine ⟨?_, ?_⟩
    · rw [F.curve_eq _ hs, hp]
      exact (hval a ha _ hu).2
    · rw [F.normal_eq _ hs]
      refine Eq.trans ?_ (F.push_product hc hU ha hg (fun q hq => hval q hq _ hu) v)
      rw [eq_of_heq hv, hp]
  have hl := level_mem b.2
  obtain ⟨hc0, hn0⟩ := key _ hl (by simpa using hδ) (by simpa using F.width_pos)
  rw [sub_self, abs_zero, mul_zero, h0] at hc0
  refine ⟨hc0, hn0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((Continuous.tendsto'
      (by fun_prop : Continuous fun s : ℝ => |s - level b.2|) (level b.2) 0 (by simp)).eventually
        (gt_mem_nhds (lt_min hδ (div_pos F.width_pos hk))))] with s hs hsd
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hsd
  obtain ⟨hc', hn'⟩ := key s hs h1 (by rwa [lt_div_iff₀' hk] at h2)
  exact ⟨by rw [hc'], by rw [hc'], hn'.trans hn0.symm⟩

/-- **The diagram of the reading.** -/
def diagram : RibbonGraphB.Diagram F.bottomBoundary F.topBoundary where
  graph := T.graph
  colouring := T.colouring
  strand := F.curve
  framing := F.normal
  plaque := F.square
  boundary_covered top a ha := by
    cases top
    · obtain ⟨p, rfl⟩ := ha
      obtain ⟨b, hb, -, -, hst, -⟩ := T.exists_end_bottom p.2
      refine ⟨b, hb, ?_⟩
      rw [F.curve_eq _ (level_mem _), hst]
      exact F.map_inEnd p
    · obtain ⟨p, rfl⟩ := ha
      obtain ⟨b, hb, -, -, hst, -⟩ := T.exists_end_top p.2
      refine ⟨b, hb, ?_⟩
      rw [F.curve_eq _ (level_mem _), hst]
      exact F.map_outEnd p
  plaque_upward c q hq := by
    rw [F.fderiv_square_eq c hq]
    exact F.upward c q hq
  strand_contDiff := F.contDiff_curve
  framing_contDiff := F.contDiff_normal
  plaque_contDiff := F.contDiff_square
  framing_independent r s hs := by
    rw [F.deriv_curve r hs, F.normal_eq r hs, LinearIndependent.pair_iff]
    intro x y hxy
    refine LinearIndependent.pair_iff.1 (T.framing_independent r s hs) x y
      ((F.bijective _ (F.strand_mem_dom r hs)).1 ?_)
    exact ((F.push (T.strand r s)).map_add _ _).trans ((congrArg₂ (· + ·)
      ((F.push (T.strand r s)).map_smul x _) ((F.push (T.strand r s)).map_smul y _)).trans
        (hxy.trans (F.push (T.strand r s)).map_zero.symm))
  plaque_immersion c q hq := fun w w' h => by
    rw [F.fderiv_square c hq, F.fderiv_square c hq] at h
    exact T.plaque_immersion c q hq ((F.bijective _ (F.plaque_mem_dom c hq)).1 h)
  annular_periodic r hr := by
    simp [T.annular_eq] at hr
  strand_injective r r' s s' hs hs' h := by
    rw [F.curve_eq r hs, F.curve_eq r' hs'] at h
    obtain ⟨rfl, rfl⟩ := T.strand_injective r r' s hs s' hs'
      (F.injOn (F.strand_mem_dom r hs) (F.strand_mem_dom r' hs') h)
    exact ⟨rfl, Or.inl rfl⟩
  plaque_injective c c' q q' hq hq' h := by
    rw [F.square_eq c hq, F.square_eq c' hq'] at h
    exact T.plaque_injective c c' q hq q' hq'
      (F.injOn (F.plaque_mem_dom c hq) (F.plaque_mem_dom c' hq') h)
  strand_plaque r c s q hs hq h := by
    rw [F.curve_eq r hs, F.square_eq c hq] at h
    exact T.strand_plaque r c s hs q hq
      (F.injOn (F.strand_mem_dom r hs) (F.plaque_mem_dom c hq) h)
  legs_attached c top := by
    obtain ⟨xs, hxs, hmem, hlegs⟩ := T.legs_attached c top
    refine ⟨xs, hxs, hmem, List.forall₂_iff_zip.2 ⟨hlegs.length_eq, fun {b x} hbx => ?_⟩⟩
    obtain ⟨hst, a, β, v₁, v₂, h₁, h₂, hβ, hvel, φ, hφ0, hφ, hφo, hφ₁, hφ₂, hφ₃⟩ :=
      List.forall₂_iff_zip.1 hlegs |>.2 hbx
    exact F.isLegAt (hmem x (List.of_mem_zip hbx).2) hst h₁ h₂ hβ hvel hφ0 hφ hφo hφ₁ hφ₂ hφ₃
  strand_mem_openCube r s hs h := by
    rw [F.curve_eq r hs]
    exact F.mem_openCube _ (T.strand_mem_points r hs) (T.strand_interior r s hs h)
  plaque_mem_openCube c q hq := by
    rw [F.square_eq c hq]
    exact F.mem_openCube _ (T.plaque_mem_points c hq) (T.plaque_interior c q hq)
  free_end b hb := by
    obtain ⟨_ | _, p, hp, hcol, hpos, -, δ, hδ, k, hk, hline⟩ := T.free_end b hb
    · refine ⟨false, _, mem_range_self (⟨p, hp⟩ : S.marks), hcol.symm, hpos, ?_⟩
      obtain ⟨hU, hm, hsm, hpt, -⟩ := F.bottomMap_spec ⟨p, hp⟩
      refine F.isVerticalEnd_of_line W.isLocalDiffeomorph_inCollar hU hm hsm
        (h := fun u => F.scale * u) (by simp [level]) (F.bottom_product ⟨p, hp⟩) hδ hk ?_
      rw [F.mfderiv_bottomVec, hpt]
      exact hline
    · refine ⟨true, _, mem_range_self (⟨p, hp⟩ : S'.marks), hcol.symm, hpos, ?_⟩
      obtain ⟨hU, hm, hsm, hpt, -⟩ := F.topMap_spec ⟨p, hp⟩
      refine F.isVerticalEnd_of_line W.isLocalDiffeomorph_outCollar hU hm hsm
        (h := fun u => 1 - F.scale * u) (by simp [level]) (F.top_product ⟨p, hp⟩) hδ hk ?_
      rw [F.mfderiv_topVec, hpt]
      exact hline

end DefectTQFT.BordismRibbons.Reading

end
