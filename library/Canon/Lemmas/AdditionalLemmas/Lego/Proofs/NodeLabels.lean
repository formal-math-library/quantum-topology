/-
Labels of the moves in the pairs of pants of a sphere with holes.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Decomposition
import Canon.Lemmas.BordismPresentation.GenusZero.ModelBoundary
import Canon.Lemmas.BordismPresentation.GenusZero.Normalise
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.Piece
import Canon.Lemmas.AdditionalLemmas.Lego.Neck
import Canon.Lemmas.AdditionalLemmas.Lego.OuterCircle
import Canon.Lemmas.AdditionalLemmas.Lego.PantsPiece
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.ImageMoves
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.InnerLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsSteps
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwistAlong

/-!
# Labels of braiding and twist moves in genus zero

Flat labels of the moves of a sphere with holes are the differences of a function along all braiding
and twist moves as soon as they are so along the braiding moves which keep the outer circle of a
node and along the twists of the holes.  This is proved from the leaves of a bracketing to its root:
in one pair of pants the braiding moves about one circle and the twists along the two others decide
everything.

## Main definitions

* `AdditionalLemmas.Lego.IsDifference θ f a b`: the label of the step from `a` to `b` is that of `f`.
* `AdditionalLemmas.Lego.IsNodePotential k Φ θ f`: it is so for the braiding moves which keep the outer
  circle of a node and for the twists of the holes.

## Main results

* `AdditionalLemmas.Lego.IsFlat.isDifference_of_nodes`: then it is so for all braiding and twist moves.
-/

open scoped Manifold ContDiff
open Set Metric Surface Surface.Planar Surface.PantsModel
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.PantsParity
open BordismPresentation.Markings BordismPresentation.GenusZero BordismPresentation.FlagWalks

noncomputable section

namespace AdditionalLemmas.Lego

/-- The label of the step from `a` to `b` is the difference of the values of the function. -/
def IsDifference {V Γ : Type*} [Group Γ] (θ : V → V → Γ) (f : V → Γ) (a b : V) : Prop :=
  θ a b = (f a)⁻¹ * f b

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {X : ESurface (𝓡∂ 2) S} {k n : ℕ} {Φ Ψ : ℂ → S}
  {t : Bracketing Unit} {x : ℕ × ℕ × ℕ} {M : Marking X} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} {f : StandardMarkingClass X → Γ}

/-- Reversed steps. -/
theorem IsFlat.isDifference_symm (hθ : IsFlat θ) {a b : StandardMarkingClass X}
    (h : IsDifference θ f a b) : IsDifference θ f b a := by
  rw [IsDifference, ← hθ.inv_eq, h, mul_inv_rev, inv_inv]

variable (k Φ θ f) in
/-- The labels are the differences of the function along the braiding moves which keep the outer
circle of a node of a bracketing, and along the twists of the holes. -/
structure IsNodePotential : Prop where
  braiding : ∀ g, IsModelHomeo k g → ∀ t, size t = k → ∀ x ∈ pieces 0 t,
    ∀ M N : StandardMarking X, IsTreeMarking X (Φ ∘ g) t N.1 →
      IsBraidingBy ((Φ ∘ g) ∘ nodeMap k x.1 x.2.1 x.2.2) M.1 N.1 →
        IsDifference θ f (cls M) (cls N)
  twist : ∀ i < k, ∀ τ : homeoGroup X.orientation (∅ : Set S),
    IsTwistAlong X (Φ '' sphere (GenusZero.holeCentre k i) (1 / 2)) (HomeoMod.mk τ) →
      ∀ M, IsDifference θ f (cls M) (cls (imageStd τ M))

/-- **Models of nodes.**  The node map of a node, read in a parametrisation, is a model of its pair
of pants. -/
theorem isInnerModel_node (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) (hx : x ∈ pieces 0 t)
    (hc : M.curves = (fun C => Ψ '' C) '' treeCircles t) (hp : M.points = Ψ '' treePoints t) :
    IsInnerModel PantsModel.eSurface M (Ψ '' nodeRegion k x)
      fun p : Pants => Ψ (nodeMap k x.1 x.2.1 x.2.2 p) := by
  have h := hΨ.isPieceChart_node ht hk hx
  rw [← hc, ← hp] at h
  have := isInnerModel_of_pantsChart h
  obtain ⟨h1, h2, -⟩ := mem_pieces hx
  rwa [image_comp, image_nodeMap_open h1 h2] at this

/-- Standard markings are those of bracketings in a given parametrisation composed with
homeomorphisms of the model. -/
theorem exists_isTreeMarking_comp (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (hM : M.IsStandard) :
    ∃ (g : ℂ ≃ₜ ℂ) (t : Bracketing Unit), IsModelHomeo k g ∧ size t = k ∧
      IsTreeMarking X (Φ ∘ g) t M := by
  obtain ⟨Ψ, t, hΨ, ht, ho, hT⟩ := exists_isTreeMarking_of_isStandard hΦ hk hM
  obtain ⟨g, hg, hgT⟩ := exists_modelHomeo_treeConnected hΦ hΨ hk ho ht
  exact ⟨g, t, hg, ht, (hgT _).2 hT⟩

/-- The pairs of pants of the marking of a bracketing are its nodes. -/
theorem exists_node (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) (hT : IsTreeMarking X Ψ t M)
    {U : Set S} (hU : IsCutComponent (𝓡∂ 2) M.curves U) :
    ∃ x ∈ pieces 0 t, Ψ '' nodeRegion k x = U := by
  obtain ⟨p, hpU⟩ := (isConnected_of_isCutComponent hU).nonempty
  have h1 := subset_region hU hpU
  rw [region, hT.curves_eq, hΨ.region_eq ht hk] at h1
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 h1
  refine ⟨x, hx, (eq_or_disjoint hU ?_).resolve_right fun hd => disjoint_left.1 hd hpx hpU⟩
  rw [hT.curves_eq]
  exact hΨ.isCutComponent_node ht hk hx

/-- If all moves in a pair of pants have the labels of a function, then so have the twists along its
circles. -/
theorem isDifference_of_isTwistAlong (hS : IsOfType S 0 (n + 1) 0) {U : Set S} {π : Pants → S}
    {M : StandardMarking X} (hπ : IsInnerModel PantsModel.eSurface M.1 U π)
    (h : ∀ a b, Near (Surface.legoGraph PantsModel.eSurface) a b →
      IsDifference θ f (pushClass hπ M.2 a) (pushClass hπ M.2 b))
    {d : Set Pants} (hd : IsBoundaryCircle (𝓡∂ 2) d)
    (hC : π '' d ∈ M.1.curves ∨ IsBoundaryCircle (𝓡∂ 2) (π '' d))
    {τ : homeoGroup X.orientation (∅ : Set S)} (hτ : IsTwistAlong X (π '' d) (HomeoMod.mk τ)) :
    IsDifference θ f (cls M) (cls (imageStd τ M)) := by
  obtain ⟨R, hR, hRM⟩ := hπ.exists_push_eq (agreeOutside_refl hπ.isAdapted) M.2
  obtain ⟨j, hj⟩ := exists_corner_mem hd
  obtain ⟨v, hv⟩ := exists_hasTurns_seams hR
  obtain ⟨R', t, c, hR', hm, -, hcd, ht, he⟩ := exists_twist_push_turns hπ hR hv hd hj
  have h1 := h (cls ⟨R, hR⟩) (cls ⟨R', hR'⟩)
    (near_of_leads (l := .fwd .twist) ⟨R, R', rfl, rfl, hm⟩)
  have e1 : pushClass hπ M.2 (cls ⟨R, hR⟩) = cls M := Subtype.ext (congrArg Marking.toClass hRM)
  have e2 : pushClass hπ M.2 (cls ⟨R', hR'⟩) = cls (imageStd τ M) := Subtype.ext <| by
    refine he.symm.trans ?_
    rw [hRM]
    exact (isTwistAlong_of_coboundAnnulus hC hcd ht).toClass_eq hS hτ M.1
  rwa [e1, e2] at h1

omit [T2Space S] in
/-- Markings of a model of a pair of pants keep the curves and the points. -/
theorem push_pants {M : Marking X} {U : Set S} {π : Pants → S}
    (hπ : IsInnerModel PantsModel.eSurface M U π) (hU : IsCutComponent (𝓡∂ 2) M.curves U)
    (R : Marking PantsModel.eSurface) :
    (hπ.push R).curves = M.curves ∧ (hπ.push R).points = M.points := by
  have h1 : (hπ.push R).curves = outer M U ∪ (fun c => π '' c) '' R.curves := rfl
  have h2 : (hπ.push R).points = (M.points \ U) ∪ π '' R.points := rfl
  rw [h1, h2, curves_eq_empty, points_eq_empty, image_empty, image_empty, union_empty, union_empty,
    outer_eq_curves hU]
  refine ⟨rfl, sdiff_eq_left.2 (disjoint_left.2 fun p hp hpU => ?_)⟩
  obtain ⟨c, hc, hpc⟩ := M.points_subset hp
  exact (mem_region.1 (subset_region hU hpU)).2 c hc hpc

/-- If all moves in a node have the labels of a function, then so has the twist along its outer
circle. -/
theorem isDifference_of_outer (hS : IsOfType S 0 (n + 1) 0) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    (ht : size t = k) (hx : x ∈ pieces 0 t) {M : StandardMarking X}
    (hc : M.1.curves = (fun C => Ψ '' C) '' treeCircles t) (hp : M.1.points = Ψ '' treePoints t)
    (h : ∀ a b, Near (Surface.legoGraph PantsModel.eSurface) a b →
      IsDifference θ f (pushClass (isInnerModel_node hΨ hk ht hx hc hp) M.2 a)
        (pushClass (isInnerModel_node hΨ hk ht hx hc hp) M.2 b))
    (hC : Ψ '' nodeCircle k x ∈ M.1.curves ∨ IsBoundaryCircle (𝓡∂ 2) (Ψ '' nodeCircle k x))
    {τ : homeoGroup X.orientation (∅ : Set S)}
    (hτ : IsTwistAlong X (Ψ '' nodeCircle k x) (HomeoMod.mk τ)) :
    IsDifference θ f (cls M) (cls (imageStd τ M)) := by
  obtain ⟨hxp, hxq, -⟩ := mem_pieces hx
  have ho : sphere (0 : ℂ) 2 ∈ circles 2 pantsHoles := mem_pantsCircles.2 (.inl rfl)
  have hod : sphere (0 : ℂ) 2 ⊆ pants.carrier := fun z hz => mem_carrier_iff.2 (circle_subset ho hz)
  have himg : (fun p : Pants => Ψ (nodeMap k x.1 x.2.1 x.2.2 p)) '' (lift '' sphere 0 2) =
      Ψ '' nodeCircle k x := by
    rw [nodeCircle, ← image_nodeMap_outerCircle hxp hxq, image_image, image_image]
    exact image_congr fun z hz => by rw [val_lift (hod hz)]
  rw [← himg] at hC hτ
  exact isDifference_of_isTwistAlong hS (isInnerModel_node hΨ hk ht hx hc hp) h
    (isBoundaryCircle_lift ho) hC hτ

/-- Homeomorphisms of the model carry the circles of holes to circles of holes. -/
theorem exists_image_holeCircle {g : ℂ ≃ₜ ℂ} (hg : IsModelHomeo k g) {i : ℕ} (hi : i < k) :
    ∃ j < k, g '' sphere (GenusZero.holeCentre k i) (1 / 2) =
      sphere (GenusZero.holeCentre k j) (1 / 2) := by
  obtain ⟨j, hj, h⟩ := hg.exists_norm_eq hi
  refine ⟨j, hj, Subset.antisymm ?_ fun w hw => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_iff_norm] at hz ⊢
    rw [h z hz.le, hz]
  · rw [mem_sphere_iff_norm] at hw
    have hz : ‖w - GenusZero.holeCentre k j + GenusZero.holeCentre k i -
        GenusZero.holeCentre k i‖ = 1 / 2 := by
      rw [add_sub_cancel_right, hw]
    refine ⟨w - GenusZero.holeCentre k j + GenusZero.holeCentre k i, mem_sphere_iff_norm.2 hz, ?_⟩
    have := h _ hz.le
    rw [add_sub_cancel_right] at this
    exact sub_left_injective this

/-- The circles of the pair of pants around its holes go to the circles of the blocks of a node. -/
theorem exists_block (ht : size t = k) (hx : x ∈ pieces 0 t) {d : Fin 3 → ℤ}
    (hd : d ∈ ({1 - Pi.single 0 1, 1 - Pi.single 2 1} : Set (Fin 3 → ℤ))) :
    ∃ (j : Fin 3) (C : Set ℂ) (s m : ℕ), d = 1 - Pi.single j 1 ∧ C ∈ circles 2 pantsHoles ∧
      corner j ∈ C ∧ nodeMap k x.1 x.2.1 x.2.2 '' C = sphere (nodeCentre k s m) (nodeRadius m) ∧
      s + m ≤ k ∧ m < x.2.1 + x.2.2 ∧
      (m = 1 ∨ ∃ y ∈ (pieces 0 t).tail, y.1 = s ∧ y.2.1 + y.2.2 = m) := by
  obtain ⟨hp, hq, -, hxk⟩ := mem_pieces hx
  rcases hd with rfl | rfl
  · exact ⟨0, sphere (-1) (1 / 2), x.1, x.2.1, rfl, mem_pantsCircles.2 (.inr (.inl rfl)),
      by
        change -1 - Complex.I / 2 ∈ sphere (-1 : ℂ) (1 / 2)
        rw [mem_sphere_iff_norm, sub_sub_cancel_left]
        simp, image_nodeMap_leftCircle hp hq, by omega, by omega,
      (exists_child hx).1⟩
  · exact ⟨2, sphere 1 (1 / 2), x.1 + x.2.1, x.2.2, rfl, mem_pantsCircles.2 (.inr (.inr rfl)),
      by simp [corner, rightPoint, mem_sphere_iff_norm], image_nodeMap_rightCircle hp hq, by omega,
      by omega, (exists_child hx).2⟩

/-- **Labels in one node.** -/
theorem IsFlat.isDifference_node (hθ : IsFlat θ) (hS : IsOfType S 0 (n + 1) 0)
    (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (hf : IsNodePotential k Φ θ f) {g : ℂ ≃ₜ ℂ}
    (hg : IsModelHomeo k g) (ht : size t = k) (m : ℕ) :
    ∀ x (hx : x ∈ pieces 0 t), x.2.1 + x.2.2 = m → ∀ (M : StandardMarking X)
      (hc : M.1.curves = (fun C => (Φ ∘ g) '' C) '' treeCircles t)
      (hp : M.1.points = (Φ ∘ g) '' treePoints t) (a b),
      Near (Surface.legoGraph PantsModel.eSurface) a b →
        IsDifference θ f
          (pushClass (isInnerModel_node (hΦ.comp_modelHomeo hg) hk ht hx hc hp) M.2 a)
          (pushClass (isInnerModel_node (hΦ.comp_modelHomeo hg) hk ht hx hc hp) M.2 b) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hx hm M hc hp a b hab
  have hΨ := hΦ.comp_modelHomeo hg
  have hU : IsCutComponent (𝓡∂ 2) M.1.curves ((Φ ∘ g) '' nodeRegion k x) :=
    hc ▸ hΨ.isCutComponent_node ht hk hx
  refine hθ.eq_of_pants (isInnerModel_node hΨ hk ht hx hc hp) M.2 (fun R v hv d hd => ?_) hab
  have hπ := isInnerModel_node hΨ hk ht hx hc hp
  obtain ⟨hcR, hpR⟩ := push_pants hπ hU R.1
  obtain ⟨hxp, hxq, -⟩ := mem_pieces hx
  have hnd : nodeClosure k x ⊆ modelDisc k := nodeClosure_subset_modelDisc ht hx
  rcases hd with rfl | hd
  · obtain ⟨g', t', hg', ht', hT'⟩ := exists_isTreeMarking_comp hΦ hk (pushStd hπ M.2 R).2
    have hΨ' := hΦ.comp_modelHomeo hg'
    -- the pair of pants is a node of the new bracketing
    obtain ⟨x', hx', hxx⟩ := exists_node hΨ' hk ht' hT' (hcR.symm ▸ hU)
    obtain ⟨hxp', hxq', -⟩ := mem_pieces hx'
    have hnd' : nodeClosure k x' ⊆ modelDisc k := nodeClosure_subset_modelDisc ht' hx'
    have himg : g' '' nodeRegion k x' = g '' nodeRegion k x := by
      rw [image_comp, image_comp] at hxx
      refine (hΦ.injOn.image_eq_image_iff ?_ ?_).1 hxx
      · rintro _ ⟨z, hz, rfl⟩
        exact (hg'.mem_modelDisc_iff _).2 (hnd' (nodeRegion_subset_nodeClosure hz))
      · rintro _ ⟨z, hz, rfl⟩
        exact (hg.mem_modelDisc_iff _).2 (hnd (nodeRegion_subset_nodeClosure hz))
    have hk1 : ∀ j, (Φ ∘ g) (nodeMap k x.1 x.2.1 x.2.2 (lift (corner j))) =
        ((Φ ∘ g') ∘ nodeMap k x'.1 x'.2.1 x'.2.2) outerPoint → j = 1 := by
      intro j hj
      have hjm := (image_nodeMap_closed hxp hxq (k := k) (s := x.1)).subset
        (mem_image_of_mem _ (mem_carrier_iff.1 (corner_mem j)))
      have hom := (image_nodeMap_closed hxp' hxq' (k := k) (s := x'.1)).subset
        (mem_image_of_mem _ (mem_carrier_iff.1 (corner_mem 1)))
      rw [val_lift (corner_mem j)] at hj
      have h1 := hΦ.injOn ((hg.mem_modelDisc_iff _).2 (hnd hjm))
        ((hg'.mem_modelDisc_iff _).2 (hnd' hom)) hj
      rw [show nodeMap k x'.1 x'.2.1 x'.2.2 (corner 1) = nodePoint k x' from
        nodeMap_outerPoint hxp' hxq'] at h1
      have h2 := two_le_norm_of_image_nodeRegion (u := g'.trans g.symm) (fun z hz => by
        rw [Homeomorph.trans_apply, hg'.fixed z hz, Homeomorph.symm_apply_eq, hg.fixed z hz]) ht hx
        ht' hx' (by
          change (g.symm ∘ g') '' _ = _
          rw [image_comp, himg, ← image_comp, g.symm_comp_self, image_id])
        (w := corner j) (g.symm_apply_eq.2 h1.symm).symm
      have h3 := Complex.norm_le_abs_re_add_abs_im (corner j)
      fin_cases j
      · exact absurd (h2.trans h3) (by norm_num [corner, leftPoint])
      · rfl
      · exact absurd (h2.trans h3) (by norm_num [corner, rightPoint])
    obtain ⟨R', hR', hv', hbr⟩ := exists_isBraidingBy_push hπ R.2 hv
      (hT'.isStandardChart_nodeMap hΨ' ht' hk hx') (by
        rw [image_comp, image_nodeMap_open hxp' hxq', hxx]) hk1
    exact ⟨⟨R', hR'⟩, hv', hθ.isDifference_symm
      (hf.braiding g' hg' t' ht' x' hx' (pushStd hπ M.2 ⟨R', hR'⟩) (pushStd hπ M.2 R) hT' hbr)⟩
  · obtain ⟨j, C, s, m', rfl, hC, hjC, himg, hsk, hlt, hm'⟩ := exists_block ht hx hd
    have hCd : C ⊆ pants.carrier := fun z hz => mem_carrier_iff.2 (circle_subset hC hz)
    obtain ⟨R', τ, c, hR', -, hv', hcd, hτ, he⟩ := exists_twist_push_turns hπ R.2 hv
      (isBoundaryCircle_lift hC) (mem_image_of_mem lift hjC)
    refine ⟨⟨R', hR'⟩, hv', ?_⟩
    have e : cls (pushStd hπ M.2 ⟨R', hR'⟩) = cls (imageStd τ (pushStd hπ M.2 R)) :=
      Subtype.ext he.symm
    have himg' : (fun p : Pants => (Φ ∘ g) (nodeMap k x.1 x.2.1 x.2.2 p)) '' (lift '' C) =
        (Φ ∘ g) '' sphere (nodeCentre k s m') (nodeRadius m') := by
      rw [← himg, image_image, image_image]
      exact image_congr fun z hz => by rw [val_lift (hCd hz)]
    rw [himg'] at hcd
    rw [e]
    rcases hm' with rfl | ⟨y, hy, rfl, rfl⟩
    · obtain ⟨i, hi, hgi⟩ := exists_image_holeCircle hg (show s < k by omega)
      rw [← holeCentre_eq_nodeCentre, nodeRadius_one, image_comp, hgi] at hcd
      exact hf.twist i hi τ
        (.inr ⟨hΦ.isBoundaryCircle hk (holeCircle_mem_modelCircles hi), c, hcd, hτ⟩) _
    · have hy' := List.mem_of_mem_tail hy
      have hcR' : (pushStd hπ M.2 R).1.curves = (fun C => (Φ ∘ g) '' C) '' treeCircles t :=
        hcR.trans hc
      have hmem : (Φ ∘ g) '' nodeCircle k y ∈ (pushStd hπ M.2 R).1.curves :=
        hcR' ▸ mem_image_of_mem _ (ht ▸ mem_image_of_mem _ hy)
      exact isDifference_of_outer hS hΨ hk ht hy' hcR' (hpR.trans hp)
        (ih _ (hm ▸ hlt) y hy' rfl (pushStd hπ M.2 R) hcR' (hpR.trans hp)) (.inl hmem)
        (isTwistAlong_of_coboundAnnulus (.inl hmem) hcd hτ)

/-- **Labels of braiding and twist moves.**  Flat labels are the differences of a function along all
braiding and twist moves if they are so along the braiding moves which keep the outer circle of a
node of a bracketing and along the twists of the holes. -/
theorem IsFlat.isDifference_of_nodes (hθ : IsFlat θ) (hS : IsOfType S 0 (n + 1) 0)
    (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (hf : IsNodePotential k Φ θ f)
    {M N : StandardMarking X} (h : M.1.IsBraidingMove N.1 ∨ M.1.IsTwistMove N.1) :
    IsDifference θ f (cls M) (cls N) := by
  rcases h with ⟨φ, hφ, hc, hp, hs⟩ | h
  · obtain ⟨g, t, hg, ht, hT⟩ := exists_isTreeMarking_comp hΦ hk N.2
    have hΨ := hΦ.comp_modelHomeo hg
    obtain ⟨x, hx, hxφ⟩ := exists_node hΨ hk ht hT hφ.1.2.2.1
    have hπ := isInnerModel_node hΨ hk ht hx hT.curves_eq hT.points_eq
    obtain ⟨R, hR, hRN⟩ := hπ.exists_push_eq (agreeOutside_refl hπ.isAdapted) N.2
    obtain ⟨R', hb', hRM, hR'⟩ := exists_braiding_lift (N := M.1) hπ (φ := φ) (by rwa [hRN]) hxφ.ge
      (by rwa [hRN]) (by rwa [hRN]) (by rwa [hRN])
    have h1 := hθ.isDifference_node hS hΦ hk hf hg ht _ x hx rfl N hT.curves_eq hT.points_eq
      (cls ⟨R', hR' hR⟩) (cls ⟨R, hR⟩) (near_of_leads (l := .fwd .braiding) ⟨R', R, rfl, rfl, hb'⟩)
    have e1 : pushClass hπ N.2 (cls ⟨R, hR⟩) = cls N := Subtype.ext (congrArg Marking.toClass hRN)
    have e2 : pushClass hπ N.2 (cls ⟨R', hR' hR⟩) = cls M :=
      Subtype.ext (congrArg Marking.toClass hRM)
    rwa [e1, e2] at h1
  · obtain ⟨C, τ, hC, hτ, e⟩ := Marking.IsTwistMove.exists_isTwistAlong h
    obtain rfl : N = imageStd τ M := Subtype.ext e
    obtain ⟨g, t, hg, ht, hT⟩ := exists_isTreeMarking_comp hΦ hk M.2
    have hΨ := hΦ.comp_modelHomeo hg
    have key : ∀ x (hx : x ∈ pieces 0 t), C = (Φ ∘ g) '' nodeCircle k x →
        IsDifference θ f (cls M) (cls (imageStd τ M)) := by
      rintro x hx rfl
      exact isDifference_of_outer hS hΨ hk ht hx hT.curves_eq hT.points_eq
        (hθ.isDifference_node hS hΦ hk hf hg ht _ x hx rfl M hT.curves_eq hT.points_eq) hC hτ
    rcases hC with hC | hC
    · rw [hT.curves_eq] at hC
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hC
      exact key x (List.mem_of_mem_tail hx) (by rw [ht])
    · obtain ⟨C', hC', rfl⟩ := hΦ.exists_circle_of_isBoundaryCircle hk hC
      rcases mem_modelCircles.1 hC' with rfl | ⟨i, hi, rfl⟩
      · obtain ⟨x, hx, hx0, hxs⟩ := (exists_root t 0).resolve_left (by omega)
        refine key x hx ?_
        rw [nodeCircle, hx0, hxs, ht, nodeCentre_self, image_comp]
        congr 1
        refine (EqOn.image_eq_self fun z hz => hg.fixed z ?_).symm
        exact (mem_sphere_zero_iff_norm.1 hz).ge
      · exact hf.twist i hi τ hτ M

end AdditionalLemmas.Lego
