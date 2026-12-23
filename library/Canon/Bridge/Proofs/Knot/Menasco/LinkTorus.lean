/-
A link exterior has no essential torus when the group of each π₁-injective torus commutes with a
meridian.
-/
import Canon.Bridge.Proofs.Knot.Menasco.TorusMeridians
import Canon.Bridge.Proofs.Manifold3.EssentialTorus
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Knot.TubeProduct
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Essential tori and meridians in link exteriors

The punctured solid tori of a tube are the collars of end tori of the complement of the link, and
the exterior is the complement of their inner halves.  An essential torus of the exterior is then
a π₁-injective torus of the complement away from the ends, and a product from it to an end torus
makes it boundary parallel.

## Main results

* `Knot.Tube.endCut`: the end torus of a component with the punctured solid torus as collar.
* `Knot.Tube.not_exists_isEssentialTorus_of_meridians`.
-/

noncomputable section

open Set Function Topology Metric MulAction
open scoped Manifold unitInterval Topology.Homotopy

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- The punctured plane as the product of the unit circle and the line. -/
def puncturedPlane : sphere (0 : ℂ) 1 × ℝ ≃ₜ ({0}ᶜ : Set ℂ) :=
  ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
    (homeomorphUnitSphereProd ℂ).symm

theorem coe_puncturedPlane (p : sphere (0 : ℂ) 1 × ℝ) :
    (puncturedPlane p : ℂ) = Real.exp p.2 • (p.1 : ℂ) := by
  simp [puncturedPlane]

theorem norm_puncturedPlane (p : sphere (0 : ℂ) 1 × ℝ) :
    ‖(puncturedPlane p : ℂ)‖ = Real.exp p.2 := by
  rw [coe_puncturedPlane, norm_smul, Real.norm_eq_abs, Real.abs_exp,
    mem_sphere_zero_iff_norm.1 p.1.2, mul_one]

theorem circleMap_mem_complement (T : Tube L) (i : Fin n) (a : AddCircle (2 * Real.pi)) {w : ℂ}
    (hw : w ≠ 0) : T.circleMap i (a, w) ∈ L.complement := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
  exact T.mem_complement i t hw

/-- The punctured solid torus in product coordinates. -/
def endMap (T : Tube L) (i : Fin n) :
    C((AddCircle (2 * Real.pi) × sphere (0 : ℂ) 1) × ℝ, L.complement) :=
  ⟨fun q => ⟨T.circleMap i (q.1.1, (puncturedPlane (q.1.2, q.2) : ℂ)),
      T.circleMap_mem_complement i q.1.1 (puncturedPlane (q.1.2, q.2)).2⟩,
    ((T.continuous_circleMap i).comp (continuous_fst.fst.prodMk (continuous_subtype_val.comp
      (puncturedPlane.continuous.comp (continuous_fst.snd.prodMk continuous_snd))))).subtype_mk _⟩

theorem coe_endMap (T : Tube L) (i : Fin n) (θ : ℝ) (w : sphere (0 : ℂ) 1) (t : ℝ) :
    (T.endMap i (((θ : AddCircle (2 * Real.pi)), w), t) : M) =
      T i (θ, Real.exp t • (w : ℂ)) := by
  show T.circleMap i ((θ : AddCircle (2 * Real.pi)), (puncturedPlane (w, t) : ℂ)) = _
  rw [T.circleMap_coe, coe_puncturedPlane]

theorem isOpenEmbedding_endMap (T : Tube L) (i : Fin n) : IsOpenEmbedding (T.endMap i) := by
  refine .of_comp _ L.complement.isOpen.isOpenEmbedding_subtypeVal ?_
  exact (T.isOpenEmbedding_circleMap i).comp
    ((IsOpenEmbedding.id.prodMap
      ((isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal).comp
        puncturedPlane.isOpenEmbedding)).comp
      (Homeomorph.prodAssoc _ _ _).isOpenEmbedding)

/-- The image under the end map of the levels in a set of the line. -/
theorem image_endMap (T : Tube L) (i : Fin n) (S : Set ℝ) :
    T.endMap i '' (univ ×ˢ S) =
      Subtype.val ⁻¹' (T i '' (univ ×ˢ {w | w ≠ 0 ∧ Real.log ‖w‖ ∈ S})) := by
  ext z
  constructor
  · rintro ⟨⟨⟨θ, w⟩, t⟩, ⟨-, ht⟩, rfl⟩
    induction θ using QuotientAddGroup.induction_on with
    | H θ =>
      refine ⟨(θ, Real.exp t • (w : ℂ)), ⟨trivial, ?_, ?_⟩, (T.coe_endMap i θ w t).symm⟩
      · rw [← coe_puncturedPlane (w, t)]; exact (puncturedPlane (w, t)).2
      · rwa [← coe_puncturedPlane (w, t), norm_puncturedPlane, Real.log_exp]
  · rintro ⟨⟨θ, w⟩, ⟨-, hw, hlog⟩, hz⟩
    obtain ⟨⟨u, t⟩, hut⟩ := puncturedPlane.surjective ⟨w, hw⟩
    have hw' : w = puncturedPlane (u, t) := (congrArg Subtype.val hut).symm
    refine ⟨(((θ : AddCircle (2 * Real.pi)), u), t), ⟨trivial, ?_⟩, Subtype.ext ?_⟩
    · rwa [hw', norm_puncturedPlane, Real.log_exp] at hlog
    · rw [coe_endMap, ← coe_puncturedPlane (u, t), ← hw', hz]

theorem image_endMap_zero (T : Tube L) (i : Fin n) :
    T.endMap i '' (univ ×ˢ {0}) = Subtype.val ⁻¹' T.boundaryTorus i := by
  rw [T.image_endMap]
  refine congrArg (fun X => Subtype.val ⁻¹' (T i '' X)) (prod_eq_prod_iff.2 (.inl ⟨rfl, ?_⟩))
  ext w
  simp only [mem_ofPred_eq, mem_singleton_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨hw, h⟩
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 hw) h
  · intro h
    exact ⟨norm_ne_zero_iff.1 (h ▸ one_ne_zero), h ▸ Real.log_one⟩

/-- The boundary torus in the complement as a product of circles. -/
def endCoord (T : Tube L) (i : Fin n) :
    AddCircle (2 * Real.pi) × sphere (0 : ℂ) 1 ≃ₜ
      (Subtype.val ⁻¹' T.boundaryTorus i : Set L.complement) :=
  ((T.isOpenEmbedding_endMap i).isEmbedding.comp
    (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans (Homeomorph.setCongr (by
      rw [← T.image_endMap_zero i]
      ext z
      simp [eq_comm]))

theorem coe_endCoord (T : Tube L) (i : Fin n) (q) :
    (T.endCoord i q : L.complement) = T.endMap i (q, 0) := rfl

/-- The end torus of a component, with the punctured solid torus as its collar. -/
def endCut (T : Tube L) (i : Fin n) : Canon.TwoSidedCut L.complement where
  surface := Subtype.val ⁻¹' T.boundaryTorus i
  collar p := T.endMap i ((T.endCoord i).symm p.1, p.2)
  isCompact := by
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    rw [← T.image_endMap_zero i]
    exact (isCompact_univ.prod isCompact_singleton).image (T.endMap i).continuous
  isOpenEmbedding := (T.isOpenEmbedding_endMap i).comp
    ((T.endCoord i).symm.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  collar_zero s := by
    rw [← T.coe_endCoord i, Homeomorph.apply_symm_apply]

theorem nonempty_homeomorph_endCut (T : Tube L) (i : Fin n) :
    Nonempty ((T.endCut i).surface ≃ₜ Circle × Circle) :=
  ⟨(T.endCoord i).symm.trans (AddCircle.homeomorphCircle'.prodCongr
    { toFun := fun w => ⟨w.1, w.2⟩
      invFun := fun w => ⟨w.1, w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })⟩

theorem image_endCut (T : Tube L) (i : Fin n) (S : Set ℝ) :
    (T.endCut i).collar '' (univ ×ˢ S) =
      Subtype.val ⁻¹' (T i '' (univ ×ˢ {w | w ≠ 0 ∧ Real.log ‖w‖ ∈ S})) := by
  rw [← T.image_endMap i S]
  ext z
  constructor
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨((T.endCoord i).symm s, t), ⟨trivial, ht⟩, rfl⟩
  · rintro ⟨⟨q, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(T.endCoord i q, t), ⟨trivial, ht⟩, ?_⟩
    show T.endMap i ((T.endCoord i).symm (T.endCoord i q), t) = _
    rw [Homeomorph.symm_apply_apply]

/-- The collar of an end fills the punctured solid torus. -/
theorem range_endCut_collar (T : Tube L) (i : Fin n) :
    range (T.endCut i).collar = Subtype.val ⁻¹' range (T i) := by
  rw [← image_univ, ← univ_prod_univ, T.image_endCut]
  ext z
  refine ⟨fun ⟨p, _, hp⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨p, ⟨trivial, ?_, trivial⟩, hp⟩⟩
  intro h0
  refine (L.mem_complement _).1 z.2 i p.1 ?_
  rw [← T.core, ← hp]
  exact congrArg (T i) (Prod.ext rfl h0.symm)

theorem closed_endCut (T : Tube L) (i : Fin n) :
    (T.endCut i).collar '' (univ ×ˢ Iic 0) =
      Subtype.val ⁻¹' (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) := by
  rw [T.image_endCut]
  ext z
  constructor
  · rintro ⟨⟨θ, w⟩, ⟨-, hw, hlog⟩, hz⟩
    exact ⟨(θ, w), ⟨trivial, mem_closedBall_zero_iff.2
      ((Real.log_nonpos_iff (norm_nonneg w)).1 hlog)⟩, hz⟩
  · rintro ⟨⟨θ, w⟩, ⟨-, hw⟩, hz⟩
    refine ⟨(θ, w), ⟨trivial, fun h0 => ?_,
      (Real.log_nonpos_iff (norm_nonneg w)).2 (mem_closedBall_zero_iff.1 hw)⟩, hz⟩
    subst h0
    exact (L.mem_complement _).1 z.2 i θ ((T.core i θ).symm.trans hz)

theorem disjoint_closed_endCut (T : Tube L) {i j : Fin n} (h : i ≠ j) :
    Disjoint ((T.endCut i).collar '' (univ ×ˢ Iic 0))
      ((T.endCut j).collar '' (univ ×ˢ Iic 0)) := by
  rw [T.closed_endCut, T.closed_endCut]
  refine Disjoint.preimage _ (disjoint_left.2 ?_)
  rintro _ ⟨⟨θ, w⟩, -, rfl⟩ ⟨⟨θ', w'⟩, -, h'⟩
  exact h (T.injective h').1.symm

theorem isClosed_closed_endCut (T : Tube L) (i : Fin n) :
    IsClosed ((T.endCut i).collar '' (univ ×ˢ Iic 0)) := by
  rw [T.closed_endCut, ← T.range_solidTorusMap]
  exact (isCompact_range (T.continuous_solidTorusMap i)).isClosed.preimage continuous_subtype_val

theorem compl_iUnion_endCut (T : Tube L) :
    (⋃ i, (T.endCut i).collar '' (univ ×ˢ Iio 0))ᶜ =
      (Subtype.val ⁻¹' T.exterior : Set L.complement) := by
  rw [exterior, preimage_compl, compl_inj_iff, openTube, preimage_iUnion]
  refine iUnion_congr fun i => ?_
  rw [T.image_endCut]
  ext z
  constructor
  · rintro ⟨⟨θ, w⟩, ⟨-, hw, hlog⟩, hz⟩
    exact ⟨(θ, w), ⟨trivial, mem_ball_zero_iff.2
      ((Real.log_neg_iff (norm_pos_iff.2 hw)).1 hlog)⟩, hz⟩
  · rintro ⟨⟨θ, w⟩, ⟨-, hw⟩, hz⟩
    have hw0 : w ≠ 0 := fun h0 => by
      subst h0
      exact (L.mem_complement _).1 z.2 i θ ((T.core i θ).symm.trans hz)
    exact ⟨(θ, w), ⟨trivial, hw0,
      (Real.log_neg_iff (norm_pos_iff.2 hw0)).2 (mem_ball_zero_iff.1 hw)⟩, hz⟩

variable [CompactSpace M]

/-- If every π₁-injective torus group commutes with a meridian, or two meridians generate the
group of the link with a central power of their quotient, the exterior has no essential torus. -/
theorem not_exists_isEssentialTorus_of_meridians [SecondCountableTopology M]
    [ConnectedSpace L.complement] (T : Tube L)
    (hπ₂ : ∀ x : L.complement, Subsingleton (π_ 2 L.complement x))
    (hor : Canon.IsOrientableManifold 3 L.complement) (hirr : Canon.IsIrreducible L.complement)
    (hDi : ∀ i, Canon.IsPi1Injective (T.endCut i).surface) {x₀ : L.complement}
    (Mer : Set (FundamentalGroup L.complement x₀))
    (hfix : ∀ m ∈ Mer, ∃ (i : Fin n) (b : Canon.Piece x₀ (T.endCut i).surface), m • b = b)
    (hcent : ∀ m ∈ Mer, ∀ g h, Commute g m → Commute h m → Commute g h)
    (hgroup : ∀ A : Subgroup (FundamentalGroup L.complement x₀),
      Nonempty (A ≃* Multiplicative ℤ × Multiplicative ℤ) →
      (∃ m ∈ Mer, ∀ g ∈ A, Commute g m) ∨
        ∃ x ∈ Mer, ∃ y ∈ Mer, ∃ k : ℕ, Subgroup.closure {x, y} = ⊤ ∧ 0 < k ∧
          Commute ((y * x⁻¹) ^ k) x ∧ Commute ((y * x⁻¹) ^ k) y) :
    ¬∃ S : Set T.exterior, Manifold3.IsEssentialTorus S := by
  rintro ⟨S, hS⟩
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  obtain ⟨⟨⟨φ⟩, -, -, hinj⟩, -⟩ :=
    (Manifold3.isEssentialTorus_iff_isEssentialTorus hS.2.2.1.1).1 hS
  obtain ⟨⟨c, hc, hcS⟩, hd, -, hnp, -⟩ := hS
  have hcb : ∀ p, (c p : M) ∉ T.closedTube := fun p h => by
    have h' : (c p : M) ∈ ⋃ i, T.boundaryTorus i :=
      T.exterior_inter_closedTube ▸ ⟨(c p).2, h⟩
    refine disjoint_left.1 (Manifold3.TorusBoundary.disjoint_range_boundary hc)
      (mem_range_self p) ?_
    rwa [T.boundary_exterior]
  -- the torus in the complement
  let v : T.exterior → L.complement := T.exteriorInclusion
  have hv : IsEmbedding v :=
    .of_comp T.exteriorInclusion.continuous continuous_subtype_val IsEmbedding.subtypeVal
  have hvc : IsOpenEmbedding (v ∘ c) := by
    refine ⟨hv.comp hc.isEmbedding, ?_⟩
    obtain ⟨V, hV, hVc⟩ := isOpen_induced_iff.1 hc.isOpen_range
    have : range (v ∘ c) = Subtype.val ⁻¹' (V ∩ T.closedTubeᶜ) := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨show c p ∈ Subtype.val ⁻¹' V from hVc ▸ mem_range_self p, hcb p⟩
      · rintro ⟨hzV, hz⟩
        have hzE : (z : M) ∈ T.exterior := fun h => hz (T.closedTube_eq ▸ .inl h)
        obtain ⟨p, hp⟩ : (⟨z, hzE⟩ : T.exterior) ∈ range c := hVc ▸ hzV
        exact ⟨p, Subtype.ext (congrArg (fun y : T.exterior => (y : M)) hp)⟩
    rw [this]
    exact (hV.inter T.isClosed_closedTube.isOpen_compl).preimage continuous_subtype_val
  let φ' : Circle × Circle ≃ₜ (v '' S : Set L.complement) :=
    (hvc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr (by
        rw [← hcS, ← image_comp]
        ext z
        simp [eq_comm]))
  let C : Canon.TwoSidedCut L.complement :=
    { surface := v '' S
      collar := fun p => v (c (φ'.symm p.1, p.2))
      isCompact := isCompact_iff_compactSpace.2 φ'.compactSpace
      isOpenEmbedding := hvc.comp (φ'.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id)
      collar_zero := fun s => congrArg Subtype.val (φ'.apply_symm_apply s) }
  have hvE : ∀ {z : L.complement}, z ∈ v '' S → (z : M) ∉ T.closedTube := by
    rintro z ⟨s, hs, rfl⟩
    obtain ⟨p, -, rfl⟩ := hcS.symm ▸ hs
    exact hcb p
  have hCi : Canon.IsPi1Injective C.surface := fun z => by
    obtain ⟨⟨z, hz⟩, rfl⟩ : ∃ s : S, (⟨v s, mem_image_of_mem v s.2⟩ : C.surface) = z := by
      obtain ⟨s, hs, h⟩ := z.2
      exact ⟨⟨s, hs⟩, Subtype.ext h⟩
    let r : C(C.surface, S) :=
      ⟨fun w => ⟨T.exteriorRetraction w.1, by
        obtain ⟨s, hs, h⟩ := w.2
        rw [← h]
        exact (T.exteriorRetraction_exteriorInclusion s).symm ▸ hs⟩, by fun_prop⟩
    let g : C(S, C.surface) := ⟨fun s => ⟨v s.1, mem_image_of_mem v s.2⟩,
      (hv.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hid : g.comp r = ContinuousMap.id C.surface := ContinuousMap.ext fun w => by
      obtain ⟨s, hs, h⟩ := w.2
      refine Subtype.ext ?_
      show v (T.exteriorRetraction w.1) = w.1
      rw [← h]
      exact congrArg v (T.exteriorRetraction_exteriorInclusion s)
    have hr : Injective (FundamentalGroup.map r ⟨v z, mem_image_of_mem v hz⟩) := by
      refine Canon.fundamentalGroup_map_injective_of_comp (g := g) ?_
      rw [hid]
      exact Canon.fundamentalGroup_map_id_injective _
    refine Injective.of_comp (f := FundamentalGroup.map T.exteriorRetraction (v z)) ?_
    intro a a' haa
    refine hr (hinj _ ?_)
    rw [comp_apply, comp_apply] at haa
    erw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
    erw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply] at haa
    exact haa
  -- an edge and the algebra
  have hM : PathConnectedSpace L.complement :=
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) L.complement
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let ψ₀ : C.surface ≃ₜ Circle × Circle := φ'.symm
  have : PathConnectedSpace C.surface :=
    let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    φ'.surjective.pathConnectedSpace φ'.continuous
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.surface)
  obtain ⟨q₀⟩ := hM.joined x₀ (s₀ : L.complement)
  let e : Canon.Piece x₀ C.surface := Canon.Piece.of s₀.2 (Path.Homotopic.Quotient.mk q₀)
  have hA : Nonempty (stabilizer (FundamentalGroup L.complement x₀) e ≃*
      Multiplicative ℤ × Multiplicative ℤ) :=
    ⟨(C.nonempty_mulEquiv_stabilizer hCi e s₀).some.trans ((MulEquiv.ofBijective _
      (Canon.fundamentalGroup_map_bijective_of_homeomorph ψ₀ s₀)).trans
        (FundamentalGroup.torusEquiv (ψ₀ s₀).1 (ψ₀ s₀).2))⟩
  have hcpt : IsCompact (⋃ i, (T.endCut i).collar '' (univ ×ˢ Iio 0))ᶜ := by
    rw [T.compl_iUnion_endCut, IsEmbedding.subtypeVal.isCompact_iff,
      image_preimage_eq_of_subset fun x hx => ⟨⟨x, T.exterior_subset_coe_complement hx⟩, rfl⟩]
    exact T.isCompact_exterior
  obtain ⟨i, f, hf, hf0, hf1, hfN⟩ := C.exists_product_of_meridians hπ₂ hor hirr ⟨ψ₀⟩ hCi
    T.endCut T.nonempty_homeomorph_endCut hDi T.isClosed_closed_endCut
    (fun i => disjoint_left.2 fun z hz h => by
      rw [T.closed_endCut] at h
      refine hvE hz ?_
      exact mem_iUnion.2 ⟨i, h⟩)
    (fun i j h => T.disjoint_closed_endCut h) hcpt Mer hfix hcent e
    (hgroup _ hA)
  -- the product makes the torus boundary parallel
  rw [T.compl_iUnion_endCut] at hfN
  let h : S × I → T.exterior := fun p =>
    ⟨(f (⟨v p.1, mem_image_of_mem v p.1.2⟩, p.2) : L.complement), hfN _⟩
  have he : IsEmbedding fun p : S × I =>
      ((⟨v p.1, mem_image_of_mem v p.1.2⟩ : C.surface), p.2) :=
    ((hv.comp IsEmbedding.subtypeVal).codRestrict C.surface fun s =>
      mem_image_of_mem v s.2).prodMap IsEmbedding.id
  refine hnp ⟨h, ?_, fun s => Subtype.ext (congrArg (fun y : L.complement => (y : M))
    (hf0 ⟨v s.1, mem_image_of_mem v s.2⟩)), fun s => ?_,
    fun s hs => absurd hs (disjoint_left.1 hd s.2)⟩
  · exact ((IsEmbedding.subtypeVal.comp (hf.comp he)).codRestrict _ _)
  · rw [T.boundary_exterior]
    exact mem_iUnion.2 ⟨i, hf1 _⟩

end Knot.Tube

end
