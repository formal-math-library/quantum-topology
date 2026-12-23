/-
Networks of a world sheet as networks of the sheet with other boundary labels.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carry
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Recolour

/-!
# Networks and other boundary labels

A network of a world sheet is one of the sheet with other objects and fields at its boundary
insertions when the ribbons of those insertions get the new objects and the coupons the morphisms
of their kinds.  It is made by the prescription in any double whose height agrees with the old
one along the vertical ribbons.

## Main definitions

* `DefectTQFT.FRS.CouponKind.recolour col G`: the kinds of coupons.
* `DefectTQFT.FRS.Network.recolour N col G colour`: the network.

## Main results

* `DefectTQFT.FRS.Network.isFRS_recolour`: it is made by the prescription.
* `DefectTQFT.FRS.Network.isShiftedBoundary_recolour`, `DefectTQFT.FRS.Network.column_recolour`:
  what the fillings along a collar ask of it.
-/

open CategoryTheory Set RibbonGraphB
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} (col : X.Bdry → C)
  (G : ∀ b, boundaryFields k (X.bdrySource b) (X.bdryTarget b) (col b))

namespace CouponKind

/-- A kind of coupon of the sheet with other boundary labels. -/
def recolour : CouponKind X → CouponKind (X.recolour col G)
  | .vertex => .vertex
  | .edge => .edge
  | .pair b => .pair b
  | .bulkField b => .bulkField b
  | .boundaryVertex x => .boundaryVertex x
  | .boundaryField b => .boundaryField b

omit [RightRigidCategory C] in
theorem recolour_injective :
    Function.Injective (recolour col G : CouponKind X → CouponKind (X.recolour col G)) := by
  intro κ κ' h
  cases κ <;> cases κ' <;> cases h <;> rfl

omit [RightRigidCategory C] in
/-- The bases of a coupon are the products of their colours. -/
theorem morphism_bases (κ : CouponKind X) : κ.morphism.left = tensorList κ.bottom ∧
    κ.morphism.right = tensorList κ.top := by
  cases κ <;> exact ⟨rfl, rfl⟩

end CouponKind

namespace Network

variable (N : Network X)

open Classical in
/-- The colours of the ribbons with the new objects on those of the boundary insertions. -/
def recolourRibbon (r : Fin N.graph.ribbons) : C :=
  if h : ∃ b, N.IsBoundaryLeg b r then col h.choose else N.colouring.ribbon r

variable {N}

theorem recolourRibbon_leg {b : X.Bdry} {r : Fin N.graph.ribbons} (h : N.IsBoundaryLeg b r) :
    N.recolourRibbon col r = col b := by
  have h' : ∃ b, N.IsBoundaryLeg b r := ⟨b, h⟩
  rw [recolourRibbon, dif_pos h']
  obtain ⟨c, hc, hr⟩ := h'.choose_spec
  obtain ⟨c', hc', hr'⟩ := h
  obtain rfl : c = c' := by
    by_contra hne
    exact N.graph.legs_disjoint c false c' false (fun e => hne (congrArg Prod.fst e))
      (List.mem_of_getElem? hr) (List.mem_of_getElem? hr')
  exact congrArg col (CouponKind.boundaryField.inj (hc.symm.trans hc'))

theorem recolourRibbon_of_not {r : Fin N.graph.ribbons} (h : ∀ b, ¬ N.IsBoundaryLeg b r) :
    N.recolourRibbon col r = N.colouring.ribbon r :=
  dif_neg fun ⟨b, hb⟩ => h b hb

/-- A base which ends elsewhere is not that of a boundary leg. -/
theorem not_isBoundaryLeg_of_mem {c : Fin N.graph.coupons} {i : ℕ} {r : Fin N.graph.ribbons}
    (h : (N.graph.legs c false)[i]? = some (r, true))
    (hc : i = 1 → ∀ b, N.kind c ≠ .boundaryField b) (b : X.Bdry) : ¬ N.IsBoundaryLeg b r := by
  rintro ⟨c', hc', hr⟩
  obtain rfl : c = c' := by
    by_contra hne
    exact N.graph.legs_disjoint c false c' false (fun e => hne (congrArg Prod.fst e))
      (List.mem_of_getElem? h) (List.mem_of_getElem? hr)
  have hi : i = 1 := (List.getElem?_inj (List.getElem?_eq_some_iff.1 h).1
    (N.graph.legs_nodup c false)).1 (h.trans hr.symm)
  exact hc hi b hc'

/-- The outgoing ribbons are no boundary legs. -/
theorem not_isBoundaryLeg_of_hasTarget {c : Fin N.graph.coupons} {i : ℕ}
    {r : Fin N.graph.ribbons} (h : N.HasTarget c i r) (b : X.Bdry) : ¬ N.IsBoundaryLeg b r := by
  have hedge : N.EndsAtEdge r → ¬ N.IsBoundaryLeg b r := by
    rintro ⟨c', hc', hr⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    exact not_isBoundaryLeg_of_mem hj (fun _ b' e => by rw [hc'] at e; cases e) b
  have hmod : N.EndsAsModule r → ¬ N.IsBoundaryLeg b r := fun ⟨_, _, hr⟩ =>
    not_isBoundaryLeg_of_mem hr (fun e => absurd e zero_ne_one) b
  have hbulk : ∀ p, N.EndsAtBulk p r → ¬ N.IsBoundaryLeg b r := fun p ⟨c', hc', hr⟩ =>
    not_isBoundaryLeg_of_mem hr (fun _ b' e => by rw [hc'] at e; cases e) b
  cases hk : N.kind c <;> rcases i with _ | _ | i <;> simp only [HasTarget, hk] at h <;>
    first
      | exact hedge h
      | exact hbulk _ h
      | exact hmod h

/-- The ribbons at a coupon get the colours of its new kind. -/
theorem map_recolourRibbon (hN : N.IsAssembled) {c : Fin N.graph.coupons}
    {bot top : List (Fin N.graph.ribbons)} (hl : N.LegsAre c bot top)
    (hbot : bot.map N.colouring.ribbon = (N.kind c).bottom)
    (htop : top.map N.colouring.ribbon = (N.kind c).top) :
    bot.map (N.recolourRibbon col) = ((N.kind c).recolour col G).bottom ∧
      top.map (N.recolourRibbon col) = ((N.kind c).recolour col G).top := by
  have hget : ∀ {i : ℕ} {r}, bot[i]? = some r → (N.graph.legs c false)[i]? = some (r, true) :=
    fun {i r} h => by rw [hl.1, List.getElem?_map, h]; rfl
  have ht : top.map (N.recolourRibbon col) = top.map N.colouring.ribbon :=
    List.map_congr_left fun r hr => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
      refine recolourRibbon_of_not col (not_isBoundaryLeg_of_hasTarget (hN.2.2.2.2.1 c i r ?_))
      rw [hl.2, List.getElem?_map, hi]
      rfl
  have hb : (∀ b, N.kind c ≠ .boundaryField b) →
      bot.map (N.recolourRibbon col) = bot.map N.colouring.ribbon := fun hk =>
    List.map_congr_left fun r hr => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
      exact recolourRibbon_of_not col (not_isBoundaryLeg_of_mem (hget hi) fun _ => hk)
  have hT : ((N.kind c).recolour col G).top = (N.kind c).top := by cases N.kind c <;> rfl
  refine ⟨?_, (ht.trans htop).trans hT.symm⟩
  cases hk : N.kind c with
  | boundaryField b =>
    rw [hk] at hbot
    obtain ⟨r₀, l, rfl, h₀, hl'⟩ := List.map_eq_cons_iff.1 hbot
    obtain ⟨r₁, l', rfl, h₁, hnil⟩ := List.map_eq_cons_iff.1 hl'
    obtain rfl := List.map_eq_nil_iff.1 hnil
    have e₀ : N.recolourRibbon col r₀ = N.colouring.ribbon r₀ := recolourRibbon_of_not col
      (not_isBoundaryLeg_of_mem (hget (i := 0) rfl) fun e => absurd e zero_ne_one)
    have e₁ : N.recolourRibbon col r₁ = col b :=
      recolourRibbon_leg col ⟨c, hk, hget (i := 1) rfl⟩
    simp only [List.map_cons, List.map_nil, e₀, e₁, h₀]
    rfl
  | _ => exact (hb fun b e => by rw [hk] at e; cases e).trans (hbot.trans (by rw [hk]; rfl))

theorem baseColour_recolour (hN : N.IsAssembled) (c : Fin N.graph.coupons) :
    N.graph.baseColour (N.recolourRibbon col) c false =
        ((N.kind c).recolour col G).morphism.left ∧
      N.graph.baseColour (N.recolourRibbon col) c true =
        ((N.kind c).recolour col G).morphism.right := by
  obtain ⟨bot, top, hl, hbot, htop, -⟩ := hN.1 c
  obtain ⟨h1, h2⟩ := map_recolourRibbon col G hN hl hbot htop
  obtain ⟨m1, m2⟩ := ((N.kind c).recolour col G).morphism_bases
  have hup : ∀ t (l : List (Fin N.graph.ribbons)),
      (l.map fun r => (r, !t)).map (N.graph.legColour (N.recolourRibbon col) !t) =
        l.map (N.recolourRibbon col) := fun t l => by
    simp only [List.map_map, List.map_inj_left, Function.comp_apply]
    intro r _
    simp [legColour, upward, N.dir_eq]
  constructor
  · rw [m1, ← h1, baseColour, hl.1]
    exact congrArg tensorList (hup false bot)
  · rw [m2, ← h2, baseColour, hl.2]
    exact congrArg tensorList (hup true top)

/-- A coupon can be coloured by the morphism of its new kind. -/
theorem exists_colour_recolour (hN : N.IsAssembled) (c : Fin N.graph.coupons) :
    ∃ g : N.graph.baseColour (N.recolourRibbon col) c false ⟶
        N.graph.baseColour (N.recolourRibbon col) c true,
      Arrow.mk g = ((N.kind c).recolour col G).morphism := by
  obtain ⟨hl, hr⟩ := baseColour_recolour col G hN c
  have key : ∀ {P Q : C} (a : Arrow C), a.left = P → a.right = Q →
      ∃ g : P ⟶ Q, Arrow.mk g = a := by
    rintro _ _ a rfl rfl
    exact ⟨a.hom, rfl⟩
  exact key _ hl.symm hr.symm

variable (N) (colour : ∀ c, N.graph.baseColour (N.recolourRibbon col) c false ⟶
  N.graph.baseColour (N.recolourRibbon col) c true)

/-- The network with the new objects on the boundary legs and the morphisms `colour`. -/
def recolour : Network (X.recolour col G) :=
  ⟨N.graph, ⟨N.recolourRibbon col, colour⟩, fun c => (N.kind c).recolour col G, N.strand,
    N.framing, N.plaque, N.dir_eq, N.annular_eq, N.strand_contMDiffOn, N.framing_continuousOn,
    N.framing_independent, N.plaque_contMDiffOn, N.plaque_interior, N.plaque_positive,
    N.plaque_injective, N.strand_injective, N.strand_plaque, N.legs_attached⟩

theorem kind_recolour_iff {c : Fin N.graph.coupons} (κ : CouponKind X) :
    (N.recolour col G colour).kind c = κ.recolour col G ↔ N.kind c = κ :=
  (CouponKind.recolour_injective col G).eq_iff

theorem endsAsModule_recolour_iff (r : Fin N.graph.ribbons) :
    (N.recolour col G colour).EndsAsModule r ↔ N.EndsAsModule r :=
  exists_congr fun _ => and_congr_left fun _ => or_congr
    (exists_congr fun y => N.kind_recolour_iff col G colour (.boundaryVertex y))
    (exists_congr fun b => N.kind_recolour_iff col G colour (.boundaryField b))

theorem isVertical_recolour_iff (p : X.Bulk) (above : Bool) (r : Fin N.graph.ribbons) :
    (N.recolour col G colour).IsVertical p above r ↔ N.IsVertical p above r :=
  exists_congr fun _ => and_congr_left fun _ => N.kind_recolour_iff col G colour (.bulkField p)

theorem isPlanar_recolour_iff (r : Fin N.graph.ribbons) :
    (N.recolour col G colour).IsPlanar r ↔ N.IsPlanar r :=
  forall_congr' fun p => forall_congr' fun a =>
    not_congr (N.isVertical_recolour_iff col G colour p a r)

theorem isBoundaryLeg_recolour_iff (b : X.Bdry) (r : Fin N.graph.ribbons) :
    (N.recolour col G colour).IsBoundaryLeg b r ↔ N.IsBoundaryLeg b r :=
  exists_congr fun _ => and_congr_left fun _ =>
    N.kind_recolour_iff col G colour (.boundaryField b)

theorem shadow_recolour : (N.recolour col G colour).shadow = N.shadow :=
  congrArg (_ ∪ ·) (iUnion_congr fun r => iUnion_congr_Prop (N.isPlanar_recolour_iff col G colour r)
    fun _ => rfl)

theorem isOnBoundaryLine_recolour_iff (x : X.carrier) :
    (N.recolour col G colour).IsOnBoundaryLine x ↔ N.IsOnBoundaryLine x :=
  or_congr (exists_congr fun r => and_congr_left fun _ =>
      N.endsAsModule_recolour_iff col G colour r)
    (exists_congr fun _ => and_congr_left fun _ => or_congr
      (exists_congr fun y => N.kind_recolour_iff col G colour (.boundaryVertex y))
      (exists_congr fun b => N.kind_recolour_iff col G colour (.boundaryField b)))

theorem existsUnique_recolour {κ : CouponKind X} (h : ∃! c, N.kind c = κ) :
    ∃! c, (N.recolour col G colour).kind c = κ.recolour col G :=
  (existsUnique_congr fun _ => N.kind_recolour_iff col G colour κ).2 h

theorem hasTarget_recolour {c : Fin N.graph.coupons} {i : ℕ} {r : Fin N.graph.ribbons}
    (h : N.HasTarget c i r) : (N.recolour col G colour).HasTarget c i r := by
  have hk' : (N.recolour col G colour).kind c = (N.kind c).recolour col G := rfl
  have hedge : N.EndsAtEdge r → (N.recolour col G colour).EndsAtEdge r := fun ⟨c', hc, hr⟩ =>
    ⟨c', (N.kind_recolour_iff col G colour .edge).2 hc, hr⟩
  have hbulk : ∀ p, N.EndsAtBulk p r → (N.recolour col G colour).EndsAtBulk p r :=
    fun p ⟨c', hc, hr⟩ => ⟨c', (N.kind_recolour_iff col G colour (.bulkField p)).2 hc, hr⟩
  cases hk : N.kind c <;> rcases i with _ | _ | i <;>
    simp only [HasTarget, hk', hk, CouponKind.recolour] at h ⊢ <;>
    first
      | exact hedge h
      | exact hbulk _ h
      | exact (N.endsAsModule_recolour_iff col G colour r).2 h

theorem isAssembled_recolour (hN : N.IsAssembled)
    (hcol : ∀ c, Arrow.mk (colour c) = ((N.kind c).recolour col G).morphism) :
    (N.recolour col G colour).IsAssembled := by
  refine ⟨fun c => ?_, fun b => N.existsUnique_recolour col G colour (hN.2.1 b),
    fun b => N.existsUnique_recolour col G colour (hN.2.2.1 b),
    fun b => N.existsUnique_recolour col G colour (hN.2.2.2.1 b),
    fun c i r h => N.hasTarget_recolour col G colour (hN.2.2.2.2.1 c i r h),
    fun r e => (hN.2.2.2.2.2 r e).trans ?_⟩
  · obtain ⟨bot, top, hl, hbot, htop, -⟩ := hN.1 c
    obtain ⟨h1, h2⟩ := map_recolourRibbon col G hN hl hbot htop
    exact ⟨bot, top, hl, h1, h2, hcol c⟩
  · exact and_congr_right fun _ => or_congr
      (exists_congr fun p => exists_congr fun a =>
        (N.isVertical_recolour_iff col G colour p a r).symm)
      (exists_congr fun b => (N.isBoundaryLeg_recolour_iff col G colour b r).symm)

theorem isPlacedIn_recolour {h h' : X.carrier → ℝ} (hN : N.IsPlacedIn h)
    (hh : ∀ p above r, N.IsVertical p above r →
      ∀ s ∈ Icc (0 : ℝ) 1, h' (N.strand r s).1 = h (N.strand r s).1) :
    (N.recolour col G colour).IsPlacedIn h' := by
  obtain ⟨h1, h2, h3, Φ, O, hd, h4⟩ := hN
  refine ⟨fun r hr => h1 r ((N.isPlanar_recolour_iff col G colour r).1 hr),
    fun r hr hb => h2 r ((N.isPlanar_recolour_iff col G colour r).1 hr)
      fun b hl => hb b ((N.isBoundaryLeg_recolour_iff col G colour b r).2 hl),
    fun b r hl => h3 b r ((N.isBoundaryLeg_recolour_iff col G colour b r).1 hl), Φ, O, hd,
    fun p => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h4 p
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8,
    fun c hc => a9 c ((N.kind_recolour_iff col G colour (.bulkField p)).1 hc), fun ab r hr => ?_⟩
  have hv := (N.isVertical_recolour_iff col G colour p ab r).1 hr
  obtain ⟨g, g1, g2, g3, g4, g5, g6, g7⟩ := a10 ab r hv
  have h0 : (N.strand r 0).1 = X.bulkPt p := by
    rw [g4 0 ⟨le_rfl, zero_le_one⟩, g2, mul_zero, a7]
  have e : h' (X.bulkPt p) = h (X.bulkPt p) := h0 ▸ hh p ab r hv 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨g, g1, g2, g3, g4, g5.trans (by rw [← e]; rfl), fun s hs =>
    ⟨(g6 s hs).1, (g6 s hs).2.trans_eq (hh p ab r hv s (Ioo_subset_Icc_self hs)).symm⟩, g7⟩

theorem isShiftedBoundary_recolour {d : X.carrier → ℝ} {π : X.carrier → X.carrier}
    (hN : N.IsShiftedBoundary d π) : (N.recolour col G colour).IsShiftedBoundary d π := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hN
  refine ⟨fun x hx => (N.isOnBoundaryLine_recolour_iff col G colour x).2 (s1 x hx),
    fun r hr => s2 r ((N.endsAsModule_recolour_iff col G colour r).1 hr), fun c hk => ?_,
    fun b x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨x₀, hx₀, hcr, hy⟩ := s3 c (hk.imp
      (Exists.imp fun y => (N.kind_recolour_iff col G colour (.boundaryVertex y)).1)
      (Exists.imp fun b => (N.kind_recolour_iff col G colour (.boundaryField b)).1))
    exact ⟨x₀, hx₀, hcr,
      fun y hy' => hy y ((N.kind_recolour_iff col G colour (.boundaryVertex y)).1 hy')⟩
  · exact (s4 b x hx).imp
      (Exists.imp fun r => And.imp_left (N.isBoundaryLeg_recolour_iff col G colour b r).2)
      (Exists.imp fun c => And.imp_left (N.kind_recolour_iff col G colour (.boundaryField b)).2)
  · rw [N.shadow_recolour col G colour] at hx
    exact (s5 x hx).imp (N.isOnBoundaryLine_recolour_iff col G colour x).2
      (Exists.imp fun b => Exists.imp fun r =>
        And.imp_left (N.isBoundaryLeg_recolour_iff col G colour b r).2)

/-- The network with other boundary labels is made by the prescription. -/
theorem isFRS_recolour {D : Double X} {D' : Double (X.recolour col G)} (hN : N.IsFRS D)
    (hh : ∀ p above r, N.IsVertical p above r →
      ∀ s ∈ Icc (0 : ℝ) 1, D'.height (N.strand r s).1 = D.height (N.strand r s).1)
    (hcol : ∀ c, Arrow.mk (colour c) = ((N.kind c).recolour col G).morphism) :
    (N.recolour col G colour).IsFRS D' := by
  obtain ⟨h1, h2, d, π, hc, hs, hf⟩ := hN
  refine ⟨N.isAssembled_recolour col G colour h1 hcol,
    N.isPlacedIn_recolour col G colour h2 hh, d, π, hc,
    N.isShiftedBoundary_recolour col G colour hs, ?_⟩
  rw [N.shadow_recolour col G colour]
  exact hf

theorem hasSmoothFramingAt_recolour_iff (r : Fin N.graph.ribbons) (s : ℝ) :
    HasSmoothFramingAt (N.recolour col G colour) r s ↔ HasSmoothFramingAt N r s :=
  Iff.rfl

/-- The vertical ribbons start along the marks of another double whose marks there lie over
positive multiples of the old ones. -/
theorem column_recolour {D : Double X} {D' : Double (X.recolour col G)}
    (hcolumn : ∀ p above r, N.IsVertical p above r → ∀ m ∈ D.surface.marks,
      D.incl m.pt = N.strand r 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
        (N.strand r s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ), (N.framing r s).1 =
          β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
            EuclideanSpace ℝ (Fin 2)))
    (hmark : ∀ p above r, N.IsVertical p above r → ∀ m' ∈ D'.surface.marks,
      D'.incl m'.pt = N.strand r 0 → ∃ m ∈ D.surface.marks, D.incl m.pt = N.strand r 0 ∧
        ∃ c > (0 : ℝ), (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
            EuclideanSpace ℝ (Fin 2)) =
          c • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D'.incl z).1) m'.pt m'.vec :
            EuclideanSpace ℝ (Fin 2)))
    (p : X.Bulk) (above : Bool) (r : Fin N.graph.ribbons)
    (hr : (N.recolour col G colour).IsVertical p above r) :
    ∀ m' ∈ D'.surface.marks, D'.incl m'.pt = N.strand r 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
      (N.strand r s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ), (N.framing r s).1 =
        β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D'.incl z).1) m'.pt m'.vec :
          EuclideanSpace ℝ (Fin 2)) := by
  intro m' hm' hpt
  have hv := (N.isVertical_recolour_iff col G colour p above r).1 hr
  obtain ⟨m, hm, hmpt, c, hc, e⟩ := hmark p above r hv m' hm' hpt
  filter_upwards [hcolumn p above r hv m hm hmpt] with s ⟨h1, β, hβ, h2⟩
  exact ⟨h1, β * c, mul_pos hβ hc, by rw [h2, e]; exact smul_smul _ _ _⟩

end Network

end DefectTQFT.FRS

end
