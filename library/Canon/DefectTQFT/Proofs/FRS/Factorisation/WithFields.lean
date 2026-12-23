/-
Networks of a world sheet as networks of the sheet with other fields.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.DefectTQFT.FRS.Relabelling
import Canon.DefectTQFT.Proofs.RT.CouponChange

/-!
# Networks and other fields

A network of a world sheet is one of the sheet with other fields when its coupons get the
morphisms of their kinds.  If a cobordism is a connecting manifold with a network and only one
coupon changes, the cobordism with that coupon recoloured is one for the new fields.

## Main definitions

* `DefectTQFT.FRS.CouponKind.withFields F F'`: the kinds of coupons.
* `DefectTQFT.FRS.Network.withFields N F F' colour`: the network.

## Main results

* `DefectTQFT.FRS.Network.isFRS_withFields`: it is made by the prescription.
* `DefectTQFT.FRS.exists_isFRSCobordism_withFields`: the cobordisms.
-/

open CategoryTheory Set DGGPR

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {G : ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c)}
  {G' : ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c)}

namespace CouponKind

/-- A kind of coupon of the sheet with other fields. -/
def withFields (F : ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c))
    (F' : ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c)) :
    CouponKind (X.withFields G G') → CouponKind (X.withFields F F')
  | .vertex => .vertex
  | .edge => .edge
  | .pair b => .pair b
  | .bulkField b => .bulkField b
  | .boundaryVertex x => .boundaryVertex x
  | .boundaryField b => .boundaryField b

variable (F : ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c))
  (F' : ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c))

omit [RightRigidCategory C] in
theorem withFields_injective :
    Function.Injective (withFields F F' : CouponKind (X.withFields G G') → _) := by
  intro κ κ' h
  cases κ <;> cases κ' <;> cases h <;> rfl

variable (κ : CouponKind (X.withFields G G'))

omit [RightRigidCategory C] in
theorem bottom_withFields : (κ.withFields F F').bottom = κ.bottom := by
  cases κ <;> rfl

omit [RightRigidCategory C] in
theorem top_withFields : (κ.withFields F F').top = κ.top := by
  cases κ <;> rfl

omit [RightRigidCategory C] in
/-- The bases of a coupon do not see the fields. -/
theorem morphism_withFields_bases : (κ.withFields F F').morphism.left = κ.morphism.left ∧
    (κ.withFields F F').morphism.right = κ.morphism.right := by
  cases κ <;> exact ⟨rfl, rfl⟩

end CouponKind

namespace Network

variable (N : Network (X.withFields G G'))
  (F : ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c))
  (F' : ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c))

/-- A coupon can be coloured by the morphism of its kind with the other fields. -/
theorem exists_colour_withFields {c : Fin N.graph.coupons} (h : N.HasShape c) :
    ∃ g : N.graph.baseColour N.colouring.ribbon c false ⟶
        N.graph.baseColour N.colouring.ribbon c true,
      Arrow.mk g = ((N.kind c).withFields F F').morphism := by
  obtain ⟨_, _, -, -, -, hm⟩ := h
  obtain ⟨hl, hr⟩ := (N.kind c).morphism_withFields_bases F F'
  have key : ∀ {P Q : C} (a : Arrow C), a.left = P → a.right = Q →
      ∃ g : P ⟶ Q, Arrow.mk g = a := by
    rintro _ _ a rfl rfl
    exact ⟨a.hom, rfl⟩
  exact key _ (hl.trans (congrArg (·.left) hm).symm) (hr.trans (congrArg (·.right) hm).symm)

/-- The network with the morphisms `colour` at its coupons, on the sheet with other fields. -/
def withFields (colour : ∀ c, N.graph.baseColour N.colouring.ribbon c false ⟶
    N.graph.baseColour N.colouring.ribbon c true) : Network (X.withFields F F') :=
  ⟨N.graph, ⟨N.colouring.ribbon, colour⟩, fun c => (N.kind c).withFields F F', N.strand,
    N.framing, N.plaque, N.dir_eq, N.annular_eq, N.strand_contMDiffOn, N.framing_continuousOn,
    N.framing_independent, N.plaque_contMDiffOn, N.plaque_interior, N.plaque_positive,
    N.plaque_injective, N.strand_injective, N.strand_plaque, N.legs_attached⟩

variable (colour : ∀ c, N.graph.baseColour N.colouring.ribbon c false ⟶
  N.graph.baseColour N.colouring.ribbon c true)

theorem kind_withFields_iff {c : Fin N.graph.coupons} (κ : CouponKind (X.withFields G G')) :
    (N.withFields F F' colour).kind c = κ.withFields F F' ↔ N.kind c = κ :=
  (CouponKind.withFields_injective F F').eq_iff

theorem boundaryKind_withFields_iff (c : Fin N.graph.coupons) :
    ((∃ y, (N.withFields F F' colour).kind c = .boundaryVertex y) ∨ ∃ b, (N.withFields F F'
        colour).kind c = .boundaryField b) ↔
      (∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b :=
  or_congr (exists_congr fun y => kind_withFields_iff N F F' colour (.boundaryVertex y))
    (exists_congr fun b => kind_withFields_iff N F F' colour (.boundaryField b))

theorem endsAtEdge_withFields_iff (r : Fin N.graph.ribbons) :
    (N.withFields F F' colour).EndsAtEdge r ↔ N.EndsAtEdge r :=
  exists_congr fun _ => and_congr_left fun _ => kind_withFields_iff N F F' colour .edge

theorem endsAtBulk_withFields_iff (p : X.Bulk) (r : Fin N.graph.ribbons) :
    (N.withFields F F' colour).EndsAtBulk p r ↔ N.EndsAtBulk p r :=
  exists_congr fun _ => and_congr_left fun _ => kind_withFields_iff N F F' colour (.bulkField p)

theorem endsAsModule_withFields_iff (r : Fin N.graph.ribbons) :
    (N.withFields F F' colour).EndsAsModule r ↔ N.EndsAsModule r :=
  exists_congr fun c => and_congr_left fun _ => boundaryKind_withFields_iff N F F' colour c

theorem isVertical_withFields_iff (p : X.Bulk) (above : Bool) (r : Fin N.graph.ribbons) :
    (N.withFields F F' colour).IsVertical p above r ↔ N.IsVertical p above r :=
  exists_congr fun _ => and_congr_left fun _ => kind_withFields_iff N F F' colour (.bulkField p)

theorem isPlanar_withFields_iff (r : Fin N.graph.ribbons) : (N.withFields F F' colour).IsPlanar r
    ↔ N.IsPlanar r :=
  forall_congr' fun p => forall_congr' fun a => not_congr (isVertical_withFields_iff N F F' colour
      p a r)

theorem isBoundaryLeg_withFields_iff (b : X.Bdry) (r : Fin N.graph.ribbons) :
    (N.withFields F F' colour).IsBoundaryLeg b r ↔ N.IsBoundaryLeg b r :=
  exists_congr fun _ => and_congr_left fun _ => kind_withFields_iff N F F' colour (.boundaryField b)

theorem shadow_withFields : (N.withFields F F' colour).shadow = N.shadow :=
  congrArg (_ ∪ ·) (iUnion_congr fun r => iUnion_congr_Prop (isPlanar_withFields_iff N F F' colour
      r)
    fun _ => rfl)

theorem isOnBoundaryLine_withFields_iff (x : X.carrier) :
    (N.withFields F F' colour).IsOnBoundaryLine x ↔ N.IsOnBoundaryLine x :=
  or_congr (exists_congr fun r => and_congr_left fun _ => endsAsModule_withFields_iff N F F'
      colour r)
    (exists_congr fun c => and_congr_left fun _ => boundaryKind_withFields_iff N F F' colour c)

theorem hasTarget_withFields {c : Fin N.graph.coupons} {i : ℕ} {r : Fin N.graph.ribbons}
    (h : N.HasTarget c i r) : (N.withFields F F' colour).HasTarget c i r := by
  have hk' : (N.withFields F F' colour).kind c = (N.kind c).withFields F F' := rfl
  cases hk : N.kind c <;> rcases i with _ | _ | i <;>
    simp only [HasTarget, hk', hk, CouponKind.withFields] at h ⊢ <;>
    first
      | exact (endsAtEdge_withFields_iff N F F' colour r).2 h
      | exact (endsAtBulk_withFields_iff N F F' colour _ r).2 h
      | exact (endsAsModule_withFields_iff N F F' colour r).2 h

theorem existsUnique_withFields {κ : CouponKind (X.withFields G G')}
    (h : ∃! c, N.kind c = κ) : ∃! c, (N.withFields F F' colour).kind c = κ.withFields F F' :=
  (existsUnique_congr fun _ => kind_withFields_iff N F F' colour κ).2 h

theorem isAssembled_withFields (hN : N.IsAssembled)
    (hcol : ∀ c, Arrow.mk (colour c) = ((N.kind c).withFields F F').morphism) :
    (N.withFields F F' colour).IsAssembled := by
  obtain ⟨hs, hf, hp, hb, ht, hfree⟩ := hN
  refine ⟨fun c => ?_, fun b => existsUnique_withFields N F F' colour (hf b),
    fun b => existsUnique_withFields N F F' colour (hp b), fun b => existsUnique_withFields N F F'
        colour (hb b),
    fun c i r h => hasTarget_withFields N F F' colour (ht c i r h), fun r e => (hfree r e).trans ?_⟩
  · obtain ⟨bot, top, hl, hbot, htop, -⟩ := hs c
    exact ⟨bot, top, hl, hbot.trans ((N.kind c).bottom_withFields F F').symm,
      htop.trans ((N.kind c).top_withFields F F').symm, hcol c⟩
  · exact and_congr_right fun _ => or_congr
      (exists_congr fun p => exists_congr fun a => (isVertical_withFields_iff N F F' colour p a
          r).symm)
      (exists_congr fun b => (isBoundaryLeg_withFields_iff N F F' colour b r).symm)

theorem isPlacedIn_withFields {h : X.carrier → ℝ} (hN : N.IsPlacedIn h) :
    (N.withFields F F' colour).IsPlacedIn h := by
  obtain ⟨h1, h2, h3, Φ, O, hd, h4⟩ := hN
  refine ⟨fun r hr => h1 r ((isPlanar_withFields_iff N F F' colour r).1 hr),
    fun r hr hb => h2 r ((isPlanar_withFields_iff N F F' colour r).1 hr)
      fun b hl => hb b ((isBoundaryLeg_withFields_iff N F F' colour b r).2 hl),
    fun b r hl => h3 b r ((isBoundaryLeg_withFields_iff N F F' colour b r).1 hl), Φ, O, hd, fun p
        => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h4 p
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8,
    fun c hc => a9 c ((kind_withFields_iff N F F' colour (.bulkField p)).1 hc),
    fun ab r hr => a10 ab r ((isVertical_withFields_iff N F F' colour p ab r).1 hr)⟩

theorem hasCellDecomposition_withFields (hN : N.HasCellDecomposition) :
    (N.withFields F F' colour).HasCellDecomposition := by
  obtain ⟨d, π, hc, ⟨s1, s2, s3, s4, s5⟩, hf⟩ := hN
  refine ⟨d, π, hc, ⟨fun x hx => (isOnBoundaryLine_withFields_iff N F F' colour x).2 (s1 x hx),
    fun r hr => s2 r ((endsAsModule_withFields_iff N F F' colour r).1 hr), fun c hk => ?_, fun b x
        hx => ?_,
    fun x hx => ?_⟩, ?_⟩
  · obtain ⟨x₀, hx₀, hcr, hy⟩ := s3 c ((boundaryKind_withFields_iff N F F' colour c).1 hk)
    exact ⟨x₀, hx₀, hcr, fun y hy' => hy y ((kind_withFields_iff N F F' colour (.boundaryVertex
        y)).1 hy')⟩
  · exact (s4 b x hx).imp (Exists.imp fun r => And.imp_left (isBoundaryLeg_withFields_iff N F F'
      colour b r).2)
      (Exists.imp fun c => And.imp_left (kind_withFields_iff N F F' colour (.boundaryField b)).2)
  · rw [shadow_withFields N F F' colour] at hx
    exact (s5 x hx).imp (isOnBoundaryLine_withFields_iff N F F' colour x).2
      (Exists.imp fun b => Exists.imp fun r => And.imp_left (isBoundaryLeg_withFields_iff N F F'
          colour b r).2)
  · rw [shadow_withFields N F F' colour]
    exact hf

/-- The network with the new morphisms is made by the prescription. -/
theorem isFRS_withFields {D : Double X} (hN : N.IsFRS (D.withFields G G'))
    (hcol : ∀ c, Arrow.mk (colour c) = ((N.kind c).withFields F F').morphism) :
    (N.withFields F F' colour).IsFRS (D.withFields F F') :=
  ⟨isAssembled_withFields N F F' colour hN.1 hcol, isPlacedIn_withFields N F F' colour hN.2.1,
    hasCellDecomposition_withFields N F F' colour hN.2.2⟩

end Network

open RT in
/-- In a connecting manifold with a network there is the coupon of a kind which occurs once, and
with this coupon recoloured it is one for fields which differ in this kind only. -/
theorem exists_isFRSCobordism_withFields {D : Double X}
    {M : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hM : IsFRSCobordism (D.withFields G G') M) (κ₀ : CouponKind (X.withFields G G'))
    (hκ₀ : ∀ N : Network (X.withFields G G'), N.IsAssembled → ∃! c, N.kind c = κ₀) :
    ∃ c : Fin M.graph.diagram.graph.coupons,
      Arrow.mk (M.graph.diagram.colouring.coupon c) = κ₀.morphism ∧
      ∀ (F : ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c))
        (F' : ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c))
        (f : M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c false ⟶
          M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c true),
        (∀ κ, κ ≠ κ₀ → (κ.withFields F F').morphism = κ.morphism) →
        Arrow.mk f = (κ₀.withFields F F').morphism →
        IsFRSCobordism (D.withFields F F') (cobordismWithCoupon M c f) := by
  classical
  obtain ⟨hw, e, N, he, hN, h1, h2⟩ := hM
  obtain ⟨c₀, hc₀, huniq⟩ := hκ₀ N hN.1
  have hcolour : Arrow.mk (N.colouring.coupon c₀) = κ₀.morphism := by
    obtain ⟨_, _, -, -, -, hm⟩ := hN.1.1 c₀
    exact hm.trans (congrArg CouponKind.morphism hc₀)
  let K : Set (X.carrier × ℝ) := range fun q : RibbonGraphB.unitSquare =>
    (N.plaque c₀ (q : ℝ × ℝ), (0 : ℝ))
  obtain ⟨z, hz, hzw⟩ := h2.superset
    (⟨c₀, rfl, RibbonGraphB.IsSameCoupon.refl _⟩ :
      ((fun q : RibbonGraphB.unitSquare => (N.plaque c₀ (q : ℝ × ℝ), (0 : ℝ))),
        Arrow.mk (N.colouring.coupon c₀)) ∈ N.couponFigure)
  obtain ⟨c, hc, himg⟩ := exists_coupon_of_mem M.graph hz
  refine ⟨c, hc.trans ((congrArg Prod.snd hzw).trans hcolour), fun F F' f hsame hf => ?_⟩
  choose colour hcol using fun c' => N.exists_colour_withFields F F' (hN.1.1 c')
  refine ⟨hw, e, N.withFields F F' colour,
    ⟨he.contMDiff, he.injective, he.preserves, he.range_eq, he.outEnd⟩,
    Network.isFRS_withFields N F F' colour hN hcol, ?_, ?_⟩
  · show _ '' (graphWithCoupon M.graph c f).figure.1 = _
    rw [figure_fst_graphWithCoupon]
    exact h1
  have hK : e '' couponImage M.graph c = K := by
    exact ((congrArg (e '' ·) himg).trans (range_comp _ _).symm).trans
      (congrArg range (congrArg Prod.fst hzw))
  have hcase : ∀ c', Arrow.mk (colour c') =
      if c' = c₀ then Arrow.mk f else Arrow.mk (N.colouring.coupon c') := fun c' => by
    rw [hcol c']
    split_ifs with h
    · rw [h, hc₀, hf]
    · obtain ⟨_, _, -, -, -, hm⟩ := hN.1.1 c'
      exact (hsame _ fun e' => h (huniq c' e')).trans hm.symm
  have hrange : ∀ (c' : Fin N.graph.coupons) (g : RibbonGraphB.unitSquare → X.carrier × ℝ),
      RibbonGraphB.IsSameCoupon (fun q => (N.plaque c' (q : ℝ × ℝ), (0 : ℝ))) g →
        (range g = K ↔ c' = c₀) := fun c' g hg => by
    refine ⟨fun h => ?_, fun h => by subst h; exact hg.range_eq⟩
    obtain ⟨q, hq⟩ := (hg.range_eq.symm.trans h).subset (mem_range_self
      ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)
    exact (N.plaque_injective c₀ c' _ q.2 _ ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      (congrArg Prod.fst hq)).1.symm
  show (fun w => (e ∘ w.1, w.2)) '' (graphWithCoupon M.graph c f).figure.2 = _
  rw [figure_snd_graphWithCoupon, image_image]
  have hcomm : ∀ w : (RibbonGraphB.unitSquare → M.toBordismB.carrier) × Arrow C,
      (e ∘ (recolourSquare (couponImage M.graph c) (Arrow.mk f) w).1,
          (recolourSquare (couponImage M.graph c) (Arrow.mk f) w).2) =
        recolourSquare K (Arrow.mk f) (e ∘ w.1, w.2) := fun w => by
    rw [← hK]
    exact (recolourSquare_map e _ fun h => he.injective.image_injective h).symm
  simp only [hcomm]
  refine ((image_image (recolourSquare K (Arrow.mk f)) (fun w : (RibbonGraphB.unitSquare → _) ×
      Arrow C => (e ∘ w.1, w.2)) _).symm.trans
    (congrArg (recolourSquare K (Arrow.mk f) '' ·) h2)).trans ?_
  ext ⟨g, a⟩
  constructor
  · rintro ⟨⟨g', a'⟩, ⟨c', ha, hg⟩, heq⟩
    refine ⟨c', ?_, ?_⟩
    · show a = Arrow.mk (colour c')
      rw [hcase c']
      simp only [recolourSquare, hrange c' g' hg] at heq
      split_ifs at heq ⊢ <;> [exact (congrArg Prod.snd heq).symm;
        exact (congrArg Prod.snd heq).symm.trans ha]
    · have := congrArg Prod.fst heq
      rw [recolourSquare_fst] at this
      exact this ▸ hg
  · rintro ⟨c', ha, hg⟩
    refine ⟨(g, Arrow.mk (N.colouring.coupon c')), ⟨c', rfl, hg⟩, ?_⟩
    have ha' : a = _ := ha.trans (hcase c')
    simp only [recolourSquare, hrange c' g hg]
    split_ifs at ha' ⊢ <;> rw [ha']

end DefectTQFT.FRS

end
