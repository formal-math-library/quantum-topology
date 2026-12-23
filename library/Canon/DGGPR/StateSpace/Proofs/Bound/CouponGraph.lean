import Canon.DGGPR.StateSpace.Proofs.Bound.CouponWord
import Canon.DefectTQFT.Proofs.RT.CouponChange
import Canon.Lyubashenko.Proofs.Bichrome.ReadingValue
import Canon.Lyubashenko.Proofs.Bichrome.PresentedColours
import Canon.Lyubashenko.Proofs.Bichrome.FreshColours
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution

/-!
# The renormalised invariant in the colour of one coupon

Let a graph in a closed manifold have a coupon that is the only one with a colour from a set of
marked colours at its ends.  The renormalised invariant is the value of one word in the colour of
this coupon.  Hence it is linear in this colour and does not change when the colour is conjugated
by automorphisms of the marked colours.

## Main definitions

* `FieldTheoryResults.DGGPR.drawingWithCoupon`: a drawing with the colour of one coupon changed.
* `FieldTheoryResults.DGGPR.couponBox`: the colour of a coupon between the objects of its lines of ends.

## Main results

* `FieldTheoryResults.DGGPR.exists_linearMap_renormalizedValue`: linearity and invariance.
-/

open CategoryTheory MonoidalCategory Set
open Canon Canon.SlicedTangle Canon.Skein Canon.Skein.RibbonLevel TensorCat
open Lyubashenko Lyubashenko.Contraction Lyubashenko.Bichrome
open RibbonGraphB (Diagram)
open RibbonSkein.OtherBridge (lineObjIso)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.DGGPR

universe w v u

section Cast

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A coupon between equal lines. -/
def castBox {s t s' t' : List (TangleEnd C)} (hs : s = s') (ht : t = t') (f : Box C s t) :
    Box C s' t' :=
  eqToHom (congrArg lineObj hs.symm) ≫ f ≫ eqToHom (congrArg lineObj ht)

theorem label_castBox {s t s' t' : List (TangleEnd C)} (hs : s = s') (ht : t = t')
    (f : Box C s t) :
    CouponLabel.mk (Coupon := CouponColour C) s' t' (castBox hs ht f) = ⟨s, t, f⟩ := by
  subst hs ht
  simp [castBox]

theorem slice_castBox {s t s' t' l r l' r' : List (TangleEnd C)} (hs : s = s') (ht : t = t')
    (hl : l' = l) (hr : r' = r) (f : Box C s t) :
    (⟨l', .coupon (castBox hs ht f), r'⟩ : Sl C) = ⟨l, .coupon f, r⟩ := by
  subst hs ht hl hr
  simp [castBox]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem map_prodMap_id (s : List (TangleEnd C)) : s.map (Prod.map id id) = s := by
  simp

variable (s₀ t₀ : List (TangleEnd C))

open Classical in
/-- A label with the colour `y` in place of its own, if it has the lines `s₀` and `t₀`. -/
def relabel (y : Box C s₀ t₀) (l : CouponLabel C (CouponColour C)) :
    CouponLabel C (CouponColour C) :=
  if l.bottom = s₀ ∧ l.top = t₀ then ⟨s₀, t₀, y⟩ else l

open Classical in
/-- A coupon with the colour `y` in place of its own, if it has the lines `s₀` and `t₀`. -/
def subBox (y : Box C s₀ t₀) {s t : List (TangleEnd C)} (f : CouponColour C s t) :
    CouponColour C (s.map (Prod.map id id)) (t.map (Prod.map id id)) :=
  if h : s = s₀ ∧ t = t₀ then
    castBox (h.1.symm.trans (map_prodMap_id s).symm) (h.2.symm.trans (map_prodMap_id t).symm) y
  else castBox (map_prodMap_id s).symm (map_prodMap_id t).symm f

variable {s₀ t₀} (y : Box C s₀ t₀)

theorem relabel_ends (l : CouponLabel C (CouponColour C)) :
    (relabel s₀ t₀ y l).bottom = l.bottom ∧ (relabel s₀ t₀ y l).top = l.top := by
  unfold relabel
  split_ifs with h
  exacts [⟨h.1.symm, h.2.symm⟩, ⟨rfl, rfl⟩]

theorem mapColours_subBox (l : CouponLabel C (CouponColour C)) :
    l.mapColours id (fun {_ _} => subBox s₀ t₀ y) = relabel s₀ t₀ y l := by
  obtain ⟨s, t, f⟩ := l
  show CouponLabel.mk (Coupon := CouponColour C) (s.map (Prod.map id id))
    (t.map (Prod.map id id)) (subBox s₀ t₀ y f) = _
  unfold subBox relabel
  split_ifs
  exacts [label_castBox _ _ y, label_castBox _ _ f]

theorem mapColours_slice_eq (l r : List (TangleEnd C)) (f : Box C s₀ t₀) :
    (⟨l, .coupon f, r⟩ : Sl C).mapColours id (fun {_ _} => subBox s₀ t₀ y) =
      ⟨l, .coupon y, r⟩ := by
  show Slice.mk (l.map (Prod.map id id)) (.coupon (subBox s₀ t₀ y f))
    (r.map (Prod.map id id)) = _
  rw [subBox, dif_pos ⟨rfl, rfl⟩]
  exact slice_castBox _ _ (map_prodMap_id l) (map_prodMap_id r) y

theorem mapColours_slice_self : ∀ {x : Sl C},
    (∀ s t (f : Box C s t), x.gen = .coupon f → ¬ (s = s₀ ∧ t = t₀)) →
      x.mapColours id (fun {_ _} => subBox s₀ t₀ y) = x
  | ⟨l, .coupon (s := s) (t := t) f, r⟩, h => by
    show Slice.mk (l.map (Prod.map id id)) (.coupon (subBox s₀ t₀ y f))
      (r.map (Prod.map id id)) = _
    rw [subBox, dif_neg (h s t f rfl)]
    exact slice_castBox _ _ (map_prodMap_id l) (map_prodMap_id r) f
  | ⟨_, .crossing a b o, _⟩, _ => by simp [Slice.mapColours, Generator.mapColours]
  | ⟨_, .cup a, _⟩, _ => by simp [Slice.mapColours, Generator.mapColours]
  | ⟨_, .cap a, _⟩, _ => by simp [Slice.mapColours, Generator.mapColours]

end Cast

section Products

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A : Type w} [CommMonoid A]

/-- The product over the coupons of a drawn graph is that over the slices. -/
theorem prod_coupons_of_isDrawing (f : CouponLabel C (CouponColour C) → A)
    {T : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {d : SlicedTangle C (CouponColour C) [] []} (hd : IsDrawing (RibbonPicture.ofGraph T) d) :
    ∏ c, f (T.label c) = (d.slices.map (sliceFactor f)).prod := by
  classical
  obtain ⟨S, hS, -, hprod⟩ := exists_coupons_of_isWordPicture f hd.2.1
  let g : Fin T.numCoupons → (Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) ×
      CouponLabel C (CouponColour C) :=
    fun c => (fun p => T.coupon c p, T.label c)
  have hinj : Function.Injective g := fun c c' e =>
    congrArg Prod.fst (T.injOn_coupon (x₁ := (c, 0)) (x₂ := (c', 0))
      (by simp) (by simp) (congrFun (congrArg Prod.fst e) ⟨0, by simp⟩))
  have hS' : S = Finset.univ.image g := by
    ext c
    rw [hS, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, rfl⟩, -⟩
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · rintro ⟨j, -, rfl⟩
      refine ⟨⟨j, rfl⟩, ⟨0, by simp⟩, abs_le.1 ?_⟩
      exact (hd.1 _ (.inr (mem_iUnion₂.2 ⟨g j, ⟨j, rfl⟩, mem_range_self _⟩))).2.1
  rw [← hprod, hS', Finset.prod_image hinj.injOn]

/-- A list of ones and twos with product two has one two. -/
theorem exists_of_prod_eq_two {α : Type*} {f : α → ℕ} {w : List α}
    (hf : ∀ x ∈ w, f x = 1 ∨ f x = 2) (h : (w.map f).prod = 2) :
    ∃ b x a, w = b ++ x :: a ∧ f x = 2 ∧ ∀ y ∈ b ++ a, f y = 1 := by
  obtain ⟨x, hx, hne⟩ : ∃ x ∈ w, f x ≠ 1 := by
    by_contra hall
    push Not at hall
    rw [List.prod_eq_one (by simpa using hall)] at h
    exact absurd h (by norm_num)
  obtain ⟨b, a, rfl⟩ := List.append_of_mem hx
  have h2 : f x = 2 := (hf x hx).resolve_left hne
  refine ⟨b, x, a, rfl, h2, fun y hy => ?_⟩
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, h2] at h
  have h' : ((b ++ a).map f).prod = 1 := by
    rw [List.map_append, List.prod_append]
    nlinarith
  exact Nat.dvd_one.1 (h' ▸ List.dvd_prod (List.mem_map_of_mem hy))

end Products

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A drawing with the coupon `c` coloured by `g`. -/
def drawingWithCoupon (Q : RibbonGraphB.InManifold.Drawing C o)
    (c : Fin Q.diagram.graph.coupons)
    (g : Q.diagram.graph.baseColour Q.diagram.colouring.ribbon c false ⟶
      Q.diagram.graph.baseColour Q.diagram.colouring.ribbon c true) :
    RibbonGraphB.InManifold.Drawing C o :=
  ⟨(DefectTQFT.RT.withCoupon Q.diagram c g, Q.nhd, Q.chart), Q.2⟩

variable {A B : RibbonGraphB.Boundary C}

/-- A colour of a coupon between the objects of its lines of ends. -/
def couponBox (D : Diagram A B) (c : Fin D.graph.coupons)
    (g : D.graph.baseColour D.colouring.ribbon c false ⟶
      D.graph.baseColour D.colouring.ribbon c true) : Box C (D.ends c false) (D.ends c true) :=
  (lineObjIso _).inv ≫ eqToHom (D.lineObj_ends c false) ≫ g ≫
    eqToHom (D.lineObj_ends c true).symm ≫ (lineObjIso _).hom

/-- The labels of a diagram with a changed coupon, if no other coupon has the same lines. -/
theorem lab_withCoupon (D : Diagram A B) (c : Fin D.graph.coupons)
    (g : D.graph.baseColour D.colouring.ribbon c false ⟶
      D.graph.baseColour D.colouring.ribbon c true)
    (huniq : ∀ c', D.ends c' false = D.ends c false ∧ D.ends c' true = D.ends c true → c' = c)
    (c' : Fin D.graph.coupons) :
    (DefectTQFT.RT.withCoupon D c g).colourLabelling.lab c' =
      relabel (D.ends c false) (D.ends c true) (couponBox D c g) (D.colourLabelling.lab c') := by
  show CouponLabel.mk (Coupon := CouponColour C) (D.ends c' false) (D.ends c' true)
    (couponBox D c' (Function.update D.colouring.coupon c g c')) = _
  unfold relabel
  by_cases h : c' = c
  · subst h
    rw [Function.update_self, if_pos ⟨rfl, rfl⟩]
  · rw [Function.update_of_ne h]
    exact (if_neg fun h' => h (huniq c' h')).symm

end Drawing

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The invariant in the colour of a coupon.**  If `c` is the only coupon with a colour of `𝒢`
at its ends, the renormalised values of the graph with `c` coloured by a family are a linear form
in the colours that is invariant under automorphisms of the colours in `𝒢`. -/
theorem exists_linearMap_renormalizedValue (hC : IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : Λ ≠ 0) (hΛi : IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) {D : k} (hD : D ^ 2 = dp * dm)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (Q : RibbonGraphB.InManifold.Drawing C o)
    (hT : ∃ e ∈ Q.graph.strands, Projective e.2.2.2) {𝒢 : Set C} (hF𝒢 : F ∉ 𝒢)
    (c : Fin Q.diagram.graph.coupons)
    (hc : ∃ top, ∃ a ∈ Q.diagram.ends c top, a.1 ∈ 𝒢)
    (hother : ∀ c' ≠ c, ∀ top, ∀ a ∈ Q.diagram.ends c' top, a.1 ∉ 𝒢)
    {ι : Type*} [Finite ι]
    (f : ι → (Q.diagram.graph.baseColour Q.diagram.colouring.ribbon c false ⟶
      Q.diagram.graph.baseColour Q.diagram.colouring.ribbon c true))
    {V : C} {z : ι → k}
    (hz : ∀ a, IsRenormalizedValueAt k θ hF Λ t D (D / dm) (drawingWithCoupon Q c (f a)).graph V
      (z a)) :
    ∃ φ : (lineObj (Q.diagram.ends c false) ⟶ lineObj (Q.diagram.ends c true)) →ₗ[k] k,
      (∀ a, z a = φ (couponBox Q.diagram c (f a))) ∧
      ∀ e : ∀ x : C, x ≅ x, (∀ x ∉ 𝒢, e x = Iso.refl x) →
        ∀ y : lineObj (Q.diagram.ends c false) ⟶ lineObj (Q.diagram.ends c true),
          φ ((endsObjectMapIso e _).inv ≫ y ≫ (endsObjectMapIso e _).hom) = φ y := by
  classical
  let _ := toOtherRibbonCategory θ hθ
  have : Nonempty M := inferInstance
  set s₀ := Q.diagram.ends c false
  set t₀ := Q.diagram.ends c true
  obtain ⟨n, Lk, Tb, φ₀, D₀, κ, h⟩ := CGP.exists_isSurgeryPresentation Q.graph
  obtain ⟨X, e, he⟩ := CGP.exists_smallModel o
  obtain ⟨R⟩ := h.rest.exists_realisation
  obtain ⟨RQ⟩ := Q.diagram.exists_realisation
  obtain ⟨τ, σ, hτ, hg⟩ := h.exists_gluing_copy he
  let RQ' : ∀ a, (drawingWithCoupon Q c (f a)).diagram.Realisation := fun a =>
    { g := RQ.g
      side := RQ.side
      isSquareShear := ⟨RQ.isSquareShear.contDiff, RQ.isSquareShear.side, RQ.isSquareShear.pos,
        RQ.isSquareShear.port, RQ.isSquareShear.slope⟩
      side_contDiff := RQ.side_contDiff
      side_periodic := RQ.side_periodic
      side_pos := RQ.side_pos
      side_leg := RQ.side_leg }
  have hread := fun a => eq_redValue_of_reading hC h1 hθ hu hF hm hε hθF hΛ hΛi hdp hdm hd hD ht
    (drawingWithCoupon Q c (f a)).graph hT X e he (drawingWithCoupon Q c (f a)) rfl (RQ' a) (hz a)
  choose S hS hval using hread
  obtain ⟨Y, -, hY, -⟩ := exists_freshColours hC h1 hF 1
    ((⋃ a, S a) ∪ range D₀.colouring.ribbon) ((finite_iUnion hS).union (finite_range _))
  set ρ := Y 0
  have hρS : ∀ a, ρ ∉ S a := fun a hm' => hY 0 (.inl (mem_iUnion.2 ⟨a, hm'⟩))
  have hρD : ∀ r, D₀.colouring.ribbon r ≠ ρ := fun r e' => hY 0 (.inr ⟨r, e'⟩)
  obtain ⟨eP, heP, hP⟩ := hT
  have hA := isAdmissibleGraph_restGraph (red := fun W => W = ρ) (I := isProjective C) h R
    (fun r _ => hρD r) heP hP
  let L := D₀.annuliLink h.2.1 fun j => (h.2.2.1 j).1
  have hd₀ : Disjoint L.toFramedLink.image (restGraph h R).1.image :=
    disjoint_framedLink_restGraph h R
  let lab₁ : Box C s₀ t₀ → h.rest.graph.Labelling C (CouponColour C) := fun y =>
    { col := h.rest.colouring.ribbon
      lab := fun c' => relabel s₀ t₀ y (h.rest.colourLabelling.lab c')
      bottom_eq := fun c' => (relabel_ends y _).1.trans rfl
      top_eq := fun c' => (relabel_ends y _).2.trans rfl }
  let G : Box C s₀ t₀ → ClosedGraph C := fun y =>
    R.embedded (lab₁ y) RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
      h.rest.not_isFree_empty
  have hdG : ∀ y, Disjoint L.toFramedLink.image (G y).1.image := fun y => by
    rw [show (G y).1.image = (restGraph h R).1.image from
      (R.image_embedded _ _ _ _).trans (R.image_embedded _ _ _ _).symm]
    exact hd₀
  have hAG : ∀ y, IsAdmissibleGraph (fun W => W = ρ) (isProjective C) (G y) := fun y =>
    ⟨fun c' a ha => hA.1 c' a (by
      have he' := relabel_ends y (h.rest.colourLabelling.lab c')
      rw [show (G y).1.label c' = relabel s₀ t₀ y (h.rest.colourLabelling.lab c') from rfl,
        he'.1, he'.2] at ha
      exact ha), hA.2⟩
  have huniq : ∀ c', Q.diagram.ends c' false = s₀ ∧ Q.diagram.ends c' true = t₀ → c' = c := by
    rintro c' ⟨hb, htop⟩
    by_contra hne
    obtain ⟨top, a, ha, ha𝒢⟩ := hc
    refine hother c' hne top a ?_ ha𝒢
    cases top
    exacts [hb.symm ▸ ha, htop.symm ▸ ha]
  have hcarried : ∀ a, Canon.EmbeddedRibbonGraph.IsCarriedBy ((e.symm ∘ φ₀) ∘ Canon.toSphereThree)
      (G (couponBox Q.diagram c (f a))).1
      ((RQ' a).embedded (drawingWithCoupon Q c (f a)).diagram.colourLabelling
        ((drawingWithCoupon Q c (f a)).isEmbeddingOn_comp e.symm)
        (drawingWithCoupon Q c (f a)).support_subset_nhd
        (drawingWithCoupon Q c (f a)).diagram.not_isFree_empty).1 := by
    intro a
    let lab₂ : Q.diagram.graph.Labelling C (CouponColour C) :=
      { col := Q.diagram.colouring.ribbon
        lab := fun c' =>
          relabel s₀ t₀ (couponBox Q.diagram c (f a)) (Q.diagram.colourLabelling.lab c')
        bottom_eq := fun c' => (relabel_ends _ _).1.trans rfl
        top_eq := fun c' => (relabel_ends _ _).2.trans rfl }
    have hl : (drawingWithCoupon Q c (f a)).diagram.colourLabelling = lab₂ := by
      have hext : ∀ (L₁ L₂ : Q.diagram.graph.Labelling C (CouponColour C)),
          L₁.col = L₂.col → L₁.lab = L₂.lab → L₁ = L₂ := by
        rintro ⟨⟩ ⟨⟩ rfl rfl
        rfl
      exact hext _ lab₂ rfl (funext (lab_withCoupon Q.diagram c (f a) huniq))
    have hh := h.isCarriedBy_embedded R Q rfl RQ e (lab₁ (couponBox Q.diagram c (f a))) lab₂ id
      (fun _ => rfl) (fun _ => rfl) fun c₁ c₂ hl' hb =>
        congrArg (relabel s₀ t₀ _) (Q.diagram.colourLabelling_lab_eq h.rest hl' hb)
    rw [hl]
    exact hh
  obtain ⟨T, d, hiso, hdraw⟩ := exists_isIsotopic_isDrawing
    (Canon.RibbonValue.redLoops ρ (restGraph h R) L hd₀)
  let P : CouponLabel C (CouponColour C) → Prop := fun l => ∃ a ∈ l.bottom ++ l.top, a.1 ∈ 𝒢
  let wt : CouponLabel C (CouponColour C) → ℕ := fun l => if P l then 2 else 1
  have hQ : ∀ c', P (Q.diagram.colourLabelling.lab c') ↔ c' = c := by
    refine fun c' => ⟨fun ⟨a, ha, ha𝒢⟩ => ?_, ?_⟩
    · by_contra hne
      rcases List.mem_append.1 ha with ha | ha
      exacts [hother c' hne false a ha ha𝒢, hother c' hne true a ha ha𝒢]
    · rintro rfl
      obtain ⟨top, a, ha, ha𝒢⟩ := hc
      refine ⟨a, List.mem_append.2 ?_, ha𝒢⟩
      cases top
      exacts [.inl ha, .inr ha]
  obtain ⟨-, -, aC, -, -, haC, -⟩ := h.isCarriedBy_embedded R Q rfl RQ e h.rest.colourLabelling
    Q.diagram.colourLabelling id (fun _ => rfl) (fun _ => rfl)
    fun c₁ c₂ hl' hb => Q.diagram.colourLabelling_lab_eq h.rest hl' hb
  have hprod : (d.slices.map (sliceFactor wt)).prod = 2 := by
    rw [← prod_coupons_of_isDrawing wt hdraw, ← prod_coupons_isotopic wt hiso]
    calc _ = ∏ c', wt ((restGraph h R).1.label c') := by
          refine (Fintype.prod_equiv finSumFinEquiv.symm _
            (Sum.elim (fun j : Fin 0 => j.elim0) fun c' => wt ((restGraph h R).1.label c'))
            fun j => ?_).trans ?_
          · show wt (Sum.elim (fun j : Fin 0 => j.elim0) (restGraph h R).1.label
              (finSumFinEquiv.symm j)) = _
            rcases finSumFinEquiv.symm j with j | j
            exacts [j.elim0, rfl]
          · simp
      _ = ∏ c', wt (Q.diagram.colourLabelling.lab c') :=
          Fintype.prod_equiv aC _ _ fun c' => congrArg wt (haC c').symm
      _ = 2 := by
          rw [Finset.prod_eq_single c (fun c' _ hne => if_neg (mt (hQ c').1 hne))
            (fun hn => absurd (Finset.mem_univ c) hn)]
          exact if_pos ((hQ c).2 rfl)
  have hsig : ∀ x ∈ d.slices, ∀ ⦃s u : List (TangleEnd C)⦄ (box : CouponColour C s u),
      x.gen = .coupon box → P ⟨s, u, box⟩ → s = s₀ ∧ u = t₀ := by
    refine hdraw.forall_couponLabel (fun l => P l → l.bottom = s₀ ∧ l.top = t₀) fun j => ?_
    by_contra hbad
    have hp := prod_coupons_isotopic
      (fun l => if P l → l.bottom = s₀ ∧ l.top = t₀ then 1 else 0) (A := ℕ) hiso
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hbad), Finset.prod_eq_one] at hp
    · exact one_ne_zero hp
    intro j' _
    refine if_pos ?_
    have key : ∀ x : Fin 0 ⊕ Fin (restGraph h R).1.numCoupons,
        P (Sum.elim (fun j : Fin 0 => j.elim0) (restGraph h R).1.label x) →
          (Sum.elim (fun j : Fin 0 => j.elim0) (restGraph h R).1.label x).bottom = s₀ ∧
            (Sum.elim (fun j : Fin 0 => j.elim0) (restGraph h R).1.label x).top = t₀ := by
      rintro (x | x) hPl
      · exact x.elim0
      · have hx := haC x
        have hx' : Q.diagram.colourLabelling.lab (aC x) = (restGraph h R).1.label x := hx
        rw [Sum.elim_inr, ← hx'] at hPl ⊢
        have hxc : aC x = c := (hQ _).1 hPl
        exact ⟨congrArg (fun q => Q.diagram.ends q false) hxc,
          congrArg (fun q => Q.diagram.ends q true) hxc⟩
    exact key (finSumFinEquiv.symm j')
  obtain ⟨b, x, a', hsplit, hx2, hrest⟩ := exists_of_prod_eq_two
    (f := sliceFactor wt) (w := d.slices) (fun x _ => by
      obtain ⟨l, g, r⟩ := x
      cases g with
      | @coupon s u box =>
        by_cases hp : P ⟨s, u, box⟩
        · exact .inr (if_pos hp)
        · exact .inl (if_neg hp)
      | crossing _ _ _ => exact .inl rfl
      | cup _ => exact .inl rfl
      | cap _ => exact .inl rfl) hprod
  obtain ⟨l, g, r⟩ := x
  cases g with
  | crossing _ _ _ => exact absurd hx2 (by simp [sliceFactor])
  | cup _ => exact absurd hx2 (by simp [sliceFactor])
  | cap _ => exact absurd hx2 (by simp [sliceFactor])
  | @coupon s u f₀ =>
    have hPf : P ⟨s, u, f₀⟩ := by
      by_contra hp
      simp [sliceFactor, wt, hp] at hx2
    have hmem : (⟨l, .coupon f₀, r⟩ : Sl C) ∈ d.slices := by rw [hsplit]; simp
    obtain ⟨rfl, rfl⟩ := hsig _ hmem f₀ rfl hPf
    have hblue : ∀ y ∈ b ++ a', ∀ s' u' (g' : Box C s' u'), y.gen = .coupon g' →
        ∀ w ∈ s' ++ u', w.1 ∉ 𝒢 := fun y hy s' u' g' hg' w hw hw𝒢 => by
      have h1' := hrest y hy
      simp [sliceFactor, hg', wt, show P ⟨s', u', g'⟩ from ⟨w, hw, hw𝒢⟩] at h1'
    have hmap : ∀ y : Box C s₀ t₀, (d.slices.map
        (Slice.mapColours id (fun {_ _} => subBox s₀ t₀ y))) =
          b ++ (⟨l, .coupon y, r⟩ :: a') := fun y => by
      rw [hsplit, List.map_append, List.map_cons, mapColours_slice_eq]
      have hfix : ∀ q ∈ b ++ a', Slice.mapColours id (fun {_ _} => subBox s₀ t₀ y) q = q :=
        fun q hq => mapColours_slice_self y fun s' u' g' hg' hsu => by
          obtain ⟨top, w, hw, hw𝒢⟩ := hc
          obtain ⟨rfl, rfl⟩ := hsu
          refine hblue q hq _ _ g' hg' w (List.mem_append.2 ?_) hw𝒢
          cases top
          exacts [.inl hw, .inr hw]
      rw [(List.map_congr_left fun q hq => hfix q (List.mem_append_left _ hq)).trans
          (List.map_id' b), (List.map_congr_left fun q hq =>
          hfix q (List.mem_append_right _ hq)).trans (List.map_id' a')]
    have hp := d.isPath
    rw [hsplit] at hp
    obtain ⟨S₁, hb, hs₁, ha⟩ := isPath_append_iff.1 hp
    subst hs₁
    have hsep := (isAdmissible_of_isDrawing ((hA.withLoops L.toFramedLink (fun _ => ρ)
      hd₀).of_isIsotopic hiso) hdraw).1
    rw [hsplit, isSeparated_append] at hsep
    obtain ⟨ψ, hψ⟩ := exists_linearMap_value_coupon (j := toRightCoendLeg i) (α := Λ)
      (red := fun W => W = ρ) t hb ha hsep.1
      (fun q hq => hsep.2 q (List.mem_cons_of_mem _ hq))
    set N : k := (D ^ (L.numComponents + 1))⁻¹ * (dm / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg)
    refine ⟨N • ψ, fun a => ?_, fun e' he' y => ?_⟩
    · refine (hval a ρ (hρS a) L τ (e.symm ∘ φ₀) σ (G _) (hdG _) hτ hg (hcarried a)
        (hAG _)).trans ?_
      refine congrArg (N * ·) (Eq.trans ?_ (hψ _))
      set y := couponBox Q.diagram c (f a)
      have hd' : IsDrawing (RibbonPicture.ofGraph
          (T.substitute id (fun {_ _} => subBox s₀ t₀ y)).1)
          (d.mapColours id (fun {_ _} => subBox s₀ t₀ y)) := by
        rw [RibbonPicture.ofGraph_substitute]
        exact hdraw.mapColours
      have hiso' : (Canon.RibbonValue.redLoops ρ (G y) L (hdG y)).IsIsotopic
          (T.substitute id (fun {_ _} => subBox s₀ t₀ y)) := by
        refine .trans _ _ _ (.symm _ _ (.rel _ _
          (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_))) hiso.substitute
        refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
          fun j => ?_, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
        obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
        rcases j with j | j
        · exact j.elim0
        · show Sum.elim (fun j : Fin 0 => j.elim0) (G y).1.label
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) =
            CouponLabel.mapColours id (fun {_ _} => subBox s₀ t₀ y)
              (Sum.elim (fun j : Fin 0 => j.elim0) (restGraph h R).1.label
                (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))))
          rw [mapColours_subBox]
          simp only [Equiv.symm_apply_apply, Sum.elim_inr]
          rfl
      refine (graphValue_eq_of_isDrawing (isRightDualCoend_toRightCoendLeg hF) ht.2.1 ht.2.2.1
        ((hAG y).withLoops _ _ _) hiso' hd').trans ?_
      exact congrArg _ (hmap y)
    · refine congrArg (N * ·) (((hψ _).symm.trans ?_).trans (hψ _))
      exact value_coupon_conj (isRightDualCoend_toRightCoendLeg hF) (he' F hF𝒢) ht.2.2.1
        (fun q hq s' u' g' hg' w hw => he' _ (hblue q hq s' u' g' hg' w hw)) y

end FieldTheoryResults.DGGPR
