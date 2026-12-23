/-
The network of the two-point sphere follows the rules.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Network
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Cycle

/-!
# The rules at the network of the two-point sphere

The fragments of the network of the two-point sphere are put together by the rules: each pole has
one pair and one field, the middle of the pair enters the field, the other ribbons end at the two
edges and only the four columns start freely.  The shadow is the figure of six rectangles and six
ribbons in the slice, so its faces are discs, and there is no boundary.

## Main results

* `DefectTQFT.FRS.SphereSketch.isAssembled_network`: the network is assembled.
* `DefectTQFT.FRS.SphereSketch.hasCellDecomposition_network`: its shadow is a cell decomposition.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SphereSketch

theorem arrow_mk_eqToHom {D : Type*} [Category D] {a a' b b' : D} (p : a' = a) (f : a ⟶ b)
    (q : b = b') : Arrow.mk (eqToHom p ≫ f ≫ eqToHom q) = Arrow.mk f := by
  subst p q
  simp

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))
  (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- The legs of a coupon of the network at their places. -/
theorem getElem_legs_iff (m : Fin ((sketch A φ a c).graph (-2) (19 / 10)).coupons) (top : Bool)
    (i : ℕ) (n : Fin ((sketch A φ a c).graph (-2) (19 / 10)).ribbons) (e : Bool) :
    (((sketch A φ a c).graph (-2) (19 / 10)).legs m top)[i]? = some (n, e) ↔
      e = !top ∧ (cond top (rectOf φ a c m).above (rectOf φ a c m).below)[i]? =
        some (ribbonOf φ a c n) := by
  have hmap : ((sketch A φ a c).baseRibbons (((sketch A φ a c).couponNo (-2) (19 / 10)).symm m)
      top).map (fun x => x.1) = cond top (rectOf φ a c m).above (rectOf φ a c m).below :=
    (sketch A φ a c).map_baseRibbons _ top
  rw [← hmap]
  have key : ∀ (L : List ((sketch A φ a c).SpanRibbon (-2) (19 / 10)))
      (n' : Fin (Fintype.card ((sketch A φ a c).SpanRibbon (-2) (19 / 10)))),
      (L.map fun x => ((sketch A φ a c).ribbonNo (-2) (19 / 10) x, !top))[i]? = some (n', e) ↔
        e = !top ∧ (L.map fun x => x.1)[i]? =
          some (((sketch A φ a c).ribbonNo (-2) (19 / 10)).symm n').1 := by
    intro L n'
    rw [List.getElem?_map, List.getElem?_map, Option.map_eq_some_iff, Option.map_eq_some_iff]
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨rfl, x, hx, (congrArg Subtype.val (Equiv.symm_apply_apply _ x)).symm⟩
    · rintro ⟨rfl, x, hx, he⟩
      exact ⟨x, hx, congrArg (fun z => (z, !top)) ((Equiv.eq_symm_apply _).1 (Subtype.ext he))⟩
  exact key _ n

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- No cap is in the network. -/
theorem rectOf_ne_cap (m : Fin ((sketch A φ a c).graph (-2) (19 / 10)).coupons) (u : Bool) :
    rectOf φ a c m ≠ .cap u := fun h => by
  have hb : -2 < (rectOf φ a c m).sides.2.1 :=
    (((sketch A φ a c).couponNo (-2) (19 / 10)).symm m).2.1
  rw [h] at hb
  cases u <;> norm_num [Rect.sides] at hb

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- Every other rectangle is a coupon of the network. -/
theorem exists_rectOf {R : Rect} (h : ∀ u, R ≠ .cap u) : ∃ m, rectOf φ a c m = R := by
  have hR : -2 < R.sides.2.1 ∧ R.sides.2.2 < 19 / 10 := by
    rcases R with ⟨u⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩
    · exact absurd rfl (h u)
    all_goals norm_num [Rect.sides, poleLevel, scale]
  exact ⟨(sketch A φ a c).couponNo _ _ ⟨R, hR⟩, by simp [rectOf, Equiv.symm_apply_apply]⟩

theorem kind_eq_pair_iff (m : Fin (network φ hφ a c).graph.coupons) (b : Bool) :
    (network φ hφ a c).kind m = .pair b ↔ rectOf φ a c m = .pair b := by
  show kindOf φ hφ (rectOf φ a c m) = _ ↔ _
  generalize rectOf φ a c m = R
  rcases R with u | u | u | u <;> simp [kindOf]
  exact ⟨fun h => CouponKind.pair.inj h, fun h => h ▸ rfl⟩

theorem kind_eq_bulkField_iff (m : Fin (network φ hφ a c).graph.coupons) (b : Bool) :
    (network φ hφ a c).kind m = .bulkField b ↔ rectOf φ a c m = .field b := by
  show kindOf φ hφ (rectOf φ a c m) = _ ↔ _
  generalize rectOf φ a c m = R
  rcases R with u | u | u | u <;> simp [kindOf]
  exact ⟨fun h => CouponKind.bulkField.inj h, fun h => h ▸ rfl⟩

theorem kind_not_boundary (m : Fin (network φ hφ a c).graph.coupons) :
    (∀ x, (network φ hφ a c).kind m ≠ .boundaryVertex x) ∧
      ∀ b, (network φ hφ a c).kind m ≠ .boundaryField b := by
  refine ⟨fun x => ?_, fun b => b.elim⟩
  exact absurd x.2.1 (notMem_boundary_sheet x.1)

/-- The vertical ribbons are the columns. -/
theorem isVertical_network_iff (p above : Bool) (n : Fin (network φ hφ a c).graph.ribbons) :
    (network φ hφ a c).IsVertical p above n ↔ ribbonOf φ a c n = .column p above := by
  constructor
  · rintro ⟨m, hm, hl⟩
    obtain ⟨-, hl⟩ := (getElem_legs_iff φ a c m false _ n true).1 hl
    rw [(kind_eq_bulkField_iff φ hφ a c m p).1 hm] at hl
    cases above <;> simpa [Rect.below, eq_comm] using hl
  · intro h
    obtain ⟨m, hm⟩ := exists_rectOf φ a c (R := .field p) fun _ => by simp
    refine ⟨m, (kind_eq_bulkField_iff φ hφ a c m p).2 hm,
      (getElem_legs_iff φ a c m false _ n true).2 ⟨rfl, ?_⟩⟩
    rw [hm, h]
    cases above <;> simp [Rect.below]

/-- The ribbons in the slice are the others. -/
theorem isPlanar_network_iff (n : Fin (network φ hφ a c).graph.ribbons) :
    (network φ hφ a c).IsPlanar n ↔ ∀ b e, ribbonOf φ a c n ≠ .column b e :=
  ⟨fun h b e he => h b e ((isVertical_network_iff φ hφ a c b e n).2 he),
    fun h b e he => h b e ((isVertical_network_iff φ hφ a c b e n).1 he)⟩

/-- The shadow is the figure of the drawing. -/
theorem shadow_network : (network φ hφ a c).shadow = worldPt '' figure := by
  have hsq : ∀ m, (network φ hφ a c).plaque m '' RibbonGraphB.unitSquare =
      worldPt '' box (rectOf φ a c m) := fun m => by
    rw [← (Rect.square_image (rectOf φ a c m) (rectOf φ a c m).square fun _ => rfl).1,
      image_image]
    rfl
  have hcurve : ∀ n, (∀ b e, ribbonOf φ a c n ≠ .column b e) →
      (fun s => ((network φ hφ a c).strand n s).1) '' Icc (0 : ℝ) 1 =
        worldPt '' ((fun Z => ((ribbonOf φ a c n).place Z, Z)) ''
          Icc (ribbonOf φ a c n).ends.1 (ribbonOf φ a c n).ends.2) := fun n hn => by
    have ho : (ribbonOf φ a c n).origin = (ribbonOf φ a c n).ends.1 := by
      rcases h : ribbonOf φ a c n with ⟨b, e⟩ | b | b | b
      exacts [absurd h (hn b e), rfl, rfl, rfl]
    have hl : (ribbonOf φ a c n).levelAt '' Icc (0 : ℝ) 1 =
        Icc (ribbonOf φ a c n).ends.1 (ribbonOf φ a c n).ends.2 := by
      show (fun s => (ribbonOf φ a c n).origin + (ribbonOf φ a c n).reach * s) '' _ = _
      rw [← image_image (fun x => (ribbonOf φ a c n).origin + x)
          (fun s => (ribbonOf φ a c n).reach * s),
        image_mul_left_Icc (Ribbon.reach_pos _).le zero_le_one, image_const_add_Icc, ho,
        Ribbon.reach, ho]
      simp
    rw [← hl, image_image, image_image]
    refine image_congr fun s _ => ?_
    show worldPt (_ - shear ((ribbonOf φ a c n).elevation _), _) = _
    rw [Ribbon.elevation_eq_zero hn, shear_zero, sub_zero]
    rfl
  refine Subset.antisymm (union_subset (iUnion_subset fun m => ?_) (iUnion₂_subset fun n hn => ?_))
    ?_
  · rw [hsq]
    exact image_mono fun _ hy => Or.inl (mem_iUnion.2 ⟨⟨_, rectOf_ne_cap φ a c m⟩, hy⟩)
  · have hn' := (isPlanar_network_iff φ hφ a c n).1 hn
    rw [hcurve n hn']
    exact image_mono fun _ hy => Or.inr (mem_iUnion.2 ⟨⟨_, hn'⟩, hy⟩)
  · rw [figure, image_union, image_iUnion, image_iUnion]
    refine union_subset (iUnion_subset fun R => ?_) (iUnion_subset fun x => ?_)
    · obtain ⟨m, hm⟩ := exists_rectOf φ a c R.2
      rw [← hm, ← hsq m]
      exact fun _ hy => Or.inl (mem_iUnion.2 ⟨m, hy⟩)
    · obtain ⟨n, hn⟩ := ribbonOf_surjective φ a c x.1
      have hn' : ∀ b e, ribbonOf φ a c n ≠ .column b e := hn ▸ x.2
      rw [← hn, ← hcurve n hn']
      exact fun _ hy =>
        Or.inr (mem_iUnion₂.2 ⟨n, (isPlanar_network_iff φ hφ a c n).2 hn', hy⟩)

/-- **The shadow is a cell decomposition of the sphere.** -/
theorem hasCellDecomposition_network : (network φ hφ a c).HasCellDecomposition := by
  have hb : (𝓡∂ 2).boundary Sheet = ∅ :=
    eq_empty_iff_forall_notMem.2 notMem_boundary_sheet
  refine ⟨fun _ => 2, id, ⟨⟨contMDiff_const, fun _ => two_pos.le, fun x => ?_, fun x hx => ?_⟩,
    fun _ h => absurd h (by norm_num), fun _ _ => rfl, fun _ h => absurd h (by norm_num), ?_⟩,
    ⟨fun _ h => absurd h (by norm_num), ?_, ?_, fun b => b.elim,
      fun _ h => absurd h.2 (by norm_num)⟩, ?_⟩
  · exact iff_of_false two_ne_zero (notMem_boundary_sheet x)
  · exact absurd hx (notMem_boundary_sheet x)
  · have e : {x : Sheet | (2 : ℝ) ≤ 1} = ∅ := by norm_num
    show BijOn _ {x : Sheet | (2 : ℝ) ≤ 1} ((𝓡∂ 2).boundary Sheet ×ˢ Icc (0 : ℝ) 1)
    rw [e, hb, empty_prod]
    exact bijOn_empty _
  · rintro n ⟨m, hm | hm, -⟩
    · obtain ⟨x, hx⟩ := hm
      exact absurd hx ((kind_not_boundary φ hφ a c m).1 x)
    · obtain ⟨b, -⟩ := hm
      exact b.elim
  · rintro m (⟨x, hx⟩ | ⟨b, -⟩)
    · exact absurd hx ((kind_not_boundary φ hφ a c m).1 x)
    · exact b.elim
  · intro x hx _
    rw [shadow_network] at hx ⊢
    exact planeFaces_figure x hx

/-- The coupons have the shapes of their kinds. -/
theorem hasShape_network (m : Fin (network φ hφ a c).graph.coupons) :
    (network φ hφ a c).HasShape m := by
  set L := (sketch A φ a c).baseRibbons (((sketch A φ a c).couponNo (-2) (19 / 10)).symm m)
  have hcol : ∀ top, ((L top).map ((sketch A φ a c).ribbonNo _ _)).map
      (fun n => (sketch A φ a c).colour (ribbonOf φ a c n)) =
      (cond top (rectOf φ a c m).above (rectOf φ a c m).below).map (sketch A φ a c).colour :=
    fun top => by
      have hm : (L top).map (fun x => x.1) =
          cond top (rectOf φ a c m).above (rectOf φ a c m).below :=
        (sketch A φ a c).map_baseRibbons _ top
      rw [← hm]
      refine List.map_map.trans ((List.map_congr_left fun x _ => ?_).trans List.map_map.symm)
      exact congrArg (sketch A φ a c).colour
        (congrArg Subtype.val (Equiv.symm_apply_apply _ x))
  refine ⟨(L false).map ((sketch A φ a c).ribbonNo _ _),
    (L true).map ((sketch A φ a c).ribbonNo _ _), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ List.map_map.symm
    rfl
  · refine Eq.trans ?_ List.map_map.symm
    rfl
  · refine (hcol false).trans ?_
    show _ = (kindOf φ hφ (rectOf φ a c m)).bottom
    have hne := rectOf_ne_cap φ a c m
    generalize rectOf φ a c m = R at hne ⊢
    rcases R with u | u | u | u
    · exact absurd rfl (hne u)
    · rfl
    · rfl
    · cases u <;> rfl
  · refine (hcol true).trans ?_
    show _ = (kindOf φ hφ (rectOf φ a c m)).top
    have hne := rectOf_ne_cap φ a c m
    generalize rectOf φ a c m = R at hne ⊢
    rcases R with u | u | u | u
    · exact absurd rfl (hne u)
    all_goals rfl
  · show Arrow.mk (eqToHom _ ≫ (sketch A φ a c).morph (rectOf φ a c m) ≫ eqToHom _) =
      (kindOf φ hφ (rectOf φ a c m)).morphism
    refine (arrow_mk_eqToHom _ _ _).trans ?_
    have hne := rectOf_ne_cap φ a c m
    generalize rectOf φ a c m = R at hne ⊢
    rcases R with u | u | u | u
    · exact absurd rfl (hne u)
    · rfl
    · rfl
    · cases u <;> rfl

/-- The ribbons which enter an edge end there. -/
theorem endsAtEdge_network {n : Fin (network φ hφ a c).graph.ribbons} {i : Bool}
    (h : ribbonOf φ a c n ∈ (Rect.edge i).below) : (network φ hφ a c).EndsAtEdge n := by
  obtain ⟨m, hm⟩ := exists_rectOf φ a c (R := .edge i) fun _ => by simp
  refine ⟨m, ?_, (mem_legs_iff φ a c m false n true).2 ⟨rfl, by rw [hm]; exact h⟩⟩
  show kindOf φ hφ (rectOf φ a c m) = _
  rw [hm]
  rfl

/-- **The network follows the rules of assembly.** -/
theorem isAssembled_network : (network φ hφ a c).IsAssembled := by
  refine ⟨hasShape_network φ hφ a c, fun b => ?_, fun b => ?_, fun b => b.elim,
    fun m i n hn => ?_, fun n e => ?_⟩
  · obtain ⟨m, hm⟩ := exists_rectOf φ a c (R := .field b) fun _ => by simp
    exact ⟨m, (kind_eq_bulkField_iff φ hφ a c m b).2 hm, fun m' hm' => rectOf_injective φ a c
      (((kind_eq_bulkField_iff φ hφ a c m' b).1 hm').trans hm.symm)⟩
  · obtain ⟨m, hm⟩ := exists_rectOf φ a c (R := .pair b) fun _ => by simp
    exact ⟨m, (kind_eq_pair_iff φ hφ a c m b).2 hm, fun m' hm' => rectOf_injective φ a c
      (((kind_eq_pair_iff φ hφ a c m' b).1 hm').trans hm.symm)⟩
  · obtain ⟨-, hn⟩ := (getElem_legs_iff φ a c m true i n false).1 hn
    have hk : (network φ hφ a c).kind m = kindOf φ hφ (rectOf φ a c m) := rfl
    have hne := rectOf_ne_cap φ a c m
    unfold Network.HasTarget
    rw [hk]
    generalize rectOf φ a c m = R at hn hne ⊢
    rcases R with u | u | u | u
    · exact absurd rfl (hne u)
    · rcases i with _ | _ | i
      · have hx : ribbonOf φ a c n = .middle u := by simpa [Rect.above, eq_comm] using hn
        obtain ⟨m', hm'⟩ := exists_rectOf φ a c (R := .field u) fun _ => by simp
        refine ⟨m', (kind_eq_bulkField_iff φ hφ a c m' u).2 hm',
          (getElem_legs_iff φ a c m' false 1 n true).2 ⟨rfl, ?_⟩⟩
        rw [hm', hx]
        rfl
      · have hx : ribbonOf φ a c n = .leg u := by simpa [Rect.above, eq_comm] using hn
        exact endsAtEdge_network φ hφ a c (i := u) (by rw [hx]; cases u <;> simp [Rect.below])
      · simp [Rect.above] at hn
    · rcases i with _ | i
      · have hx : ribbonOf φ a c n = .out u := by simpa [Rect.above, eq_comm] using hn
        exact endsAtEdge_network φ hφ a c (i := !u) (by rw [hx]; cases u <;> simp [Rect.below])
      · simp [Rect.above] at hn
    · simp [Rect.above] at hn
  · have hend : ∀ x : Ribbon, ∃ R, (∀ u, R ≠ Rect.cap u) ∧ x ∈ R.below := by
      rintro (⟨b, _ | _⟩ | b | b | b)
      · exact ⟨.field b, fun _ => by simp, by simp [Rect.below]⟩
      · exact ⟨.field b, fun _ => by simp, by simp [Rect.below]⟩
      · exact ⟨.field b, fun _ => by simp, by simp [Rect.below]⟩
      · exact ⟨.edge b, fun _ => by simp, by cases b <;> simp [Rect.below]⟩
      · exact ⟨.edge !b, fun _ => by simp, by cases b <;> simp [Rect.below]⟩
    have hstart : ∀ x : Ribbon, (∀ b e, x ≠ .column b e) →
        ∃ R, (∀ u, R ≠ Rect.cap u) ∧ x ∈ R.above := by
      rintro (⟨b, e⟩ | b | b | b) hx
      · exact absurd rfl (hx b e)
      · exact ⟨.pair b, fun _ => by simp, by simp [Rect.above]⟩
      · exact ⟨.pair b, fun _ => by simp, by simp [Rect.above]⟩
      · exact ⟨.field b, fun _ => by simp, by simp [Rect.above]⟩
    constructor
    · rintro ⟨-, hno⟩
      cases e
      · refine ⟨rfl, Or.inl ?_⟩
        by_contra hv
        push Not at hv
        obtain ⟨R, hR, hx⟩ := hstart _ fun b e' he =>
          hv b e' ((isVertical_network_iff φ hφ a c b e' n).2 he)
        obtain ⟨m, hm⟩ := exists_rectOf φ a c hR
        exact hno m true ((mem_legs_iff φ a c m true n false).2 ⟨rfl, by rw [hm]; exact hx⟩)
      · obtain ⟨R, hR, hx⟩ := hend (ribbonOf φ a c n)
        obtain ⟨m, hm⟩ := exists_rectOf φ a c hR
        exact absurd ((mem_legs_iff φ a c m false n true).2 ⟨rfl, by rw [hm]; exact hx⟩)
          (hno m false)
    · rintro ⟨rfl, ⟨b, above, hv⟩ | ⟨b, -⟩⟩
      · refine ⟨rfl, fun m top hm => ?_⟩
        obtain ⟨he, hx⟩ := (mem_legs_iff φ a c m top n false).1 hm
        obtain rfl : top = true := by simpa using he
        rw [(isVertical_network_iff φ hφ a c b above n).1 hv] at hx
        have hne := rectOf_ne_cap φ a c m
        generalize rectOf φ a c m = R at hx hne
        rcases R with u | u | u | u
        · exact hne u rfl
        all_goals simp [Rect.above] at hx
      · exact b.elim

end DefectTQFT.FRS.SphereSketch

end
