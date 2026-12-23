/-
Planar diagrams with a rising line on the right, and their pieces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponPieces
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleRow
import Canon.Lemmas.DefectTQFT.FRS.Slicing.PieceNetwork

/-!
# Planar diagrams with a line

A planar diagram has a line when some of its ribbons, the tail, rise and stay to the right of the
others, which are coloured by `A`.  Its coupons off the tail read as pieces, as vertices and edges
do.  The coupons on the tail either carry an absorbed end to one that is comultiplied into their
legs, or they multiply a leg into the absorbed end, as actions do.  The pieces of such a diagram
between two heights are such diagrams again.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.IsLineCoupon`, `DefectTQFT.FrobeniusNetwork.IsLineAction`: coupons
  on the tail.
* `DefectTQFT.FrobeniusNetwork.IsModulePlane`: planar diagrams with a line.
* `DefectTQFT.FrobeniusNetwork.tailTrace`: the points of the tail in the plane.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsModulePlane.exists_tail`: the pieces have lines.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism of a coupon beside passive points on its right. -/
def lineHom {a b : List (C × Bool)}
    (g : tensorList (a.map signedObj) ⟶ tensorList (b.map signedObj)) (rest : List (C × Bool)) :
    listObj signedObj (a ++ rest) ⟶ listObj signedObj (b ++ rest) :=
  (appIso signedObj a rest).hom ≫
    ((tensorListIso signedObj a).inv ≫ g ≫ (tensorListIso signedObj b).hom) ▷
      listObj signedObj rest ≫ (appIso signedObj b rest).inv

variable (A : C) [FrobeniusObj A] {X Y X' Y' : Boundary C} {R : C}

/-- The ribbons of the tail that meet the height of the bottom edge of the coupon. -/
def linePassing (D : Diagram X Y) (tail : Fin D.graph.ribbons → Prop)
    (c : Fin D.graph.coupons) : Set (Fin D.graph.ribbons) :=
  {r | tail r ∧ ∃ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 = (D.plaque c (0, 0)).2.2}

/-- The left edge of the coupon is left of the tail. -/
def StartsLeft (D : Diagram X Y) (tail : Fin D.graph.ribbons → Prop)
    (c : Fin D.graph.coupons) : Prop :=
  ∀ r, tail r → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (D.plaque c (0, t)).2.2 = (D.strand r s).2.2 → (D.plaque c (0, t)).2.1 < (D.strand r s).2.1

/-- A coupon on the tail: its left edge is left of the tail, its lower legs and the last of its
upper legs are tail, the other upper legs are not, and it carries an absorbed morphism into a
comultiplied one, beside as many further points as the tail has at its bottom edge. -/
def IsLineCoupon (D : Diagram X Y) (tail : Fin D.graph.ribbons → Prop)
    (Absorbs : ∀ τ : List (C × Bool), (A ⊗ R ⟶ listObj signedObj τ) → Prop)
    (c : Fin D.graph.coupons) : Prop :=
  StartsLeft D tail c ∧ ∃ (bs as : List (Fin D.graph.ribbons)) (m : Fin D.graph.ribbons),
    bs ≠ [] ∧ D.graph.legs c false = bs.map (fun r => (r, true)) ∧
    D.graph.legs c true = (as ++ [m]).map (fun r => (r, false)) ∧
    (∀ r ∈ bs, tail r) ∧ (∀ r ∈ as, ¬ tail r) ∧ tail m ∧
    ∀ (rest : List (C × Bool))
      (g : tensorList ((bs.map fun r => (D.colouring.ribbon r, true)).map signedObj) ⟶
        tensorList ((row A (List.replicate as.length true) ++
          [(D.colouring.ribbon m, true)]).map signedObj)),
      Arrow.mk g = Arrow.mk (D.colouring.coupon c) →
      bs.length + rest.length = (linePassing D tail c).ncard →
      ∀ φ, Absorbs (bs.map (fun r => (D.colouring.ribbon r, true)) ++ rest) φ →
        ∃ φ', Absorbs ((D.colouring.ribbon m, true) :: rest) φ' ∧
          φ ≫ lineHom g rest ≫ (castIso signedObj (List.append_assoc _ _ _)).hom =
            spreadTail A ((D.colouring.ribbon m, true) :: rest) φ' as.length

/-- An action on the tail: its left edge is left of the tail, the first of its two lower legs is not
tail, the other one and its upper leg are, and it multiplies the first leg into an absorbed
morphism. -/
def IsLineAction (D : Diagram X Y) (tail : Fin D.graph.ribbons → Prop)
    (Absorbs : ∀ τ : List (C × Bool), (A ⊗ R ⟶ listObj signedObj τ) → Prop)
    (c : Fin D.graph.coupons) : Prop :=
  StartsLeft D tail c ∧ ∃ a r m : Fin D.graph.ribbons,
    D.graph.legs c false = [(a, true), (r, true)] ∧ D.graph.legs c true = [(m, false)] ∧
    ¬ tail a ∧ tail r ∧ tail m ∧
    ∀ (rest : List (C × Bool))
      (g : tensorList ([(A, true), (D.colouring.ribbon r, true)].map signedObj) ⟶
        tensorList ([(D.colouring.ribbon m, true)].map signedObj)),
      Arrow.mk g = Arrow.mk (D.colouring.coupon c) →
      ∀ φ, Absorbs ((D.colouring.ribbon r, true) :: rest) φ →
        ∃ φ', Absorbs ((D.colouring.ribbon m, true) :: rest) φ' ∧
          A ◁ φ ≫ lineHom g rest = (α_ A A R).inv ≫ μ[A] ▷ R ≫ φ'

/-- A planar diagram with a line: the tail rises on the right of the ribbons of `A`. -/
structure IsModulePlane (D : Diagram X Y) (tail : Fin D.graph.ribbons → Prop)
    (Absorbs : ∀ τ : List (C × Bool), (A ⊗ R ⟶ listObj signedObj τ) → Prop) : Prop where
  isUpright : IsUprightDiagram D
  /-- Ribbons at coupons are directed from bottom base to top base. -/
  dir : ∀ r e c top, (r, e) ∈ D.graph.legs c top → D.graph.dir r = true
  /-- The ribbons off the tail carry `A`. -/
  colour : ∀ r, ¬ tail r → D.colouring.ribbon r = A
  /-- The tail is directed upwards and rises. -/
  rises : ∀ r, tail r → D.graph.dir r = true ∧
    ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (D.strand r) s).2.2
  /-- At each height the tail is on the right. -/
  side : ∀ r r', tail r → ¬ tail r' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    (D.strand r s).2.2 = (D.strand r' s').2.2 → (D.strand r' s').2.1 < (D.strand r s).2.1
  coupon : ∀ c,
    (ReadsAsPieces A (D.graph.legs c false).length (D.graph.legs c true).length
      (Arrow.mk (D.colouring.coupon c)) ∧ ∀ r e top, (r, e) ∈ D.graph.legs c top → ¬ tail r) ∨
    IsLineCoupon A D tail Absorbs c ∨ IsLineAction A D tail Absorbs c

/-- The points of the tail in the plane. -/
def tailTrace (D : Diagram X Y) (tail : Fin D.graph.ribbons → Prop) : Set (ℝ × ℝ) :=
  ⋃ r ∈ {r | tail r}, (fun s => (D.strand r s).2) '' Icc 0 1

variable {A} {D : Diagram X Y} {tail : Fin D.graph.ribbons → Prop}
  {Absorbs : ∀ τ : List (C × Bool), (A ⊗ R ⟶ listObj signedObj τ) → Prop}

/-- A point of a ribbon is on the tail trace exactly when the ribbon is tail. -/
theorem IsModulePlane.mem_tailTrace_iff (h : IsModulePlane A D tail Absorbs)
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (D.strand r s).2 ∈ tailTrace D tail ↔ tail r := by
  constructor
  · intro hm
    obtain ⟨r', hr', s', hs', e⟩ := mem_iUnion₂.1 hm
    rw [← (D.strand_injective r' r s' s hs' hs (Prod.ext
      ((h.isUpright.inPlane r' s' hs').1.trans (h.isUpright.inPlane r s hs).1.symm) e)).1]
    exact hr'
  · exact fun hr => mem_biUnion (show r ∈ {r | tail r} from hr) (mem_image_of_mem _ hs)

/-- The ribbons of a list of legs that are all at one end. -/
theorem eq_map_fst {α : Type*} {e : Bool} : ∀ {l : List (α × Bool)}, (∀ p ∈ l, p.2 = e) →
    l = (l.map Prod.fst).map fun r => (r, e)
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨Prod.ext rfl (h p List.mem_cons_self), eq_map_fst fun q hq =>
      h q (List.mem_cons_of_mem _ hq)⟩

/-- **The pieces have lines.** -/
theorem IsModulePlane.exists_tail (hD : IsModulePlane A D tail Absorbs) {T : Diagram X' Y'}
    {a b : ℝ} (h : IsPiece T D a b) (hab : a < b) (hdir : ∀ r, T.graph.dir r = true)
    (hu : IsUprightDiagram T)
    (hcp : ∀ c, ∃ c₀, Arrow.mk (T.colouring.coupon c) = Arrow.mk (D.colouring.coupon c₀) ∧
      (∀ q ∈ unitSquare, T.plaque c q = scaleHeight a b (D.plaque c₀ q)) ∧
      ∀ top, List.Forall₂ (fun p p' =>
          T.strand p.1 (level p.2) = scaleHeight a b (D.strand p'.1 (level p'.2)) ∧
            T.colouring.ribbon p.1 = D.colouring.ribbon p'.1)
        (T.graph.legs c top) (D.graph.legs c₀ top)) :
    ∃ tail' : Fin T.graph.ribbons → Prop, IsModulePlane A T tail' Absorbs ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1,
        T.strand r s = scaleHeight a b (D.strand r' s') → (tail' r ↔ tail r') := by
  classical
  set K : Bool → Set (ℝ × ℝ × ℝ) := fun t =>
    scaleHeight a b '' ⋃ r' ∈ {r' | decide (tail r') = t}, D.strand r' '' Icc 0 1 with hK
  have hKc : ∀ t, IsClosed (K t) := fun t => by
    refine (IsCompact.image ((toFinite _).isCompact_biUnion fun r' _ =>
      isCompact_Icc.image (D.strand_contDiff r').continuous) ?_).isClosed
    exact continuous_fst.prodMk (continuous_snd.fst.prodMk
      ((continuous_snd.snd.sub continuous_const).div_const _))
  have hmemK : ∀ t, ∀ r s, s ∈ Icc (0 : ℝ) 1 → ∀ r' s', s' ∈ Icc (0 : ℝ) 1 →
      T.strand r s = scaleHeight a b (D.strand r' s') →
        (T.strand r s ∈ K t ↔ decide (tail r') = t) := by
    intro t r s _ r' s' hs' e
    constructor
    · rintro ⟨_, hp, e'⟩
      obtain ⟨r₁, hr₁, u, hu', rfl⟩ := mem_iUnion₂.1 hp
      rwa [(D.strand_injective r' r₁ s' u hs' hu'
        (scaleHeight_injective hab (e'.trans e)).symm).1]
    · intro ht
      exact e ▸ mem_image_of_mem _ (mem_biUnion (show r' ∈ {r' | decide (tail r') = t} from ht)
        (mem_image_of_mem _ hs'))
  have hconst : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, T.strand r s ∈ K true ↔ T.strand r 0 ∈ K true := by
    intro r s hs
    have hI : _root_.IsPreconnected (T.strand r '' Icc 0 1) :=
      isPreconnected_Icc.image _ (T.strand_contDiff r).continuous.continuousOn
    have hsub : T.strand r '' Icc 0 1 ⊆ K true ∪ K false := by
      rintro _ ⟨u, hu', rfl⟩
      obtain ⟨r', s', hs', -, e, -⟩ := h.exists_point r hu'
      cases ht : decide (tail r')
      · exact Or.inr ((hmemK _ r u hu' r' s' hs' e).2 ht)
      · exact Or.inl ((hmemK _ r u hu' r' s' hs' e).2 ht)
    have hdisj : T.strand r '' Icc 0 1 ∩ (K true ∩ K false) = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨⟨u, hu', rfl⟩, h1, h2⟩ := hp
      obtain ⟨r', s', hs', -, e, -⟩ := h.exists_point r hu'
      exact Bool.noConfusion (((hmemK _ r u hu' r' s' hs' e).1 h1).symm.trans
        ((hmemK _ r u hu' r' s' hs' e).1 h2))
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hI _ _ (hKc true) (hKc false) hsub
      hdisj with h' | h'
    · exact iff_of_true (h' (mem_image_of_mem _ hs)) (h' (mem_image_of_mem _ h0))
    · refine iff_of_false (fun h1 => ?_) fun h1 => ?_
      · exact notMem_empty _ (hdisj.subset ⟨mem_image_of_mem _ hs, h1, h' (mem_image_of_mem _ hs)⟩)
      · exact notMem_empty _ (hdisj.subset ⟨mem_image_of_mem _ h0, h1, h' (mem_image_of_mem _ h0)⟩)
  have htail : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1,
      T.strand r s = scaleHeight a b (D.strand r' s') → (T.strand r 0 ∈ K true ↔ tail r') := by
    intro r s hs r' s' hs' e
    rw [← hconst r s hs, hmemK true r s hs r' s' hs' e, decide_eq_true_iff]
  have hTpos : ∀ r, T.strand r 0 ∈ K true →
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (T.strand r) s).2.2 := by
    intro r hr s hs
    obtain ⟨r', s', hs', -, e, -, ⟨x, hx, hv⟩, -⟩ := h.exists_point r hs
    obtain ⟨hd', hpos⟩ := hD.rises r' ((htail r s hs r' s' hs' e).1 hr)
    have hz := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
    simp only [hdir, hd', Prod.smul_snd, smul_eq_mul, slabDeriv_apply, outward, if_true,
      _root_.one_mul, _root_.mul_one] at hz
    rw [hz]
    exact mul_pos hx (mul_pos (inv_pos.2 (sub_pos.2 hab)) (hpos s' hs'))
  refine ⟨fun r => T.strand r 0 ∈ K true,
    { isUpright := hu
      dir := fun r _ _ _ _ => hdir r
      colour := fun r hr => ?_
      rises := fun r hr => ⟨hdir r, hTpos r hr⟩
      side := fun r r₁ hr hr₁ s hs s₁ hs₁ he => ?_
      coupon := fun c => ?_ }, htail⟩
  · obtain ⟨r', s', hs', -, e, hc, -⟩ := h.exists_point r (left_mem_Icc.2 zero_le_one)
    rw [hc, hD.colour r' fun h' => hr ((htail r 0 (left_mem_Icc.2 zero_le_one) r' s' hs' e).2 h')]
  · obtain ⟨r', s', hs', -, e, -⟩ := h.exists_point r hs
    obtain ⟨r₁', s₁', hs₁', -, e₁, -⟩ := h.exists_point r₁ hs₁
    rw [e, e₁] at he ⊢
    exact hD.side r' r₁' ((htail r s hs r' s' hs' e).1 hr)
      (fun h' => hr₁ ((htail r₁ s₁ hs₁ r₁' s₁' hs₁' e₁).2 h')) s' hs' s₁' hs₁'
      (congrArg Prod.snd (scaleTrace_injective hab
        (a₁ := ((0 : ℝ), (D.strand r' s').2.2)) (a₂ := ((0 : ℝ), (D.strand r₁' s₁').2.2))
        (Prod.ext rfl he)) :)
  obtain ⟨c₀, harr, hpl, hl⟩ := hcp c
  have hlev : ∀ e : Bool, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hleg : ∀ top, List.Forall₂ (fun p p' => (T.strand p.1 0 ∈ K true ↔ tail p'.1) ∧
      T.colouring.ribbon p.1 = D.colouring.ribbon p'.1)
      (T.graph.legs c top) (D.graph.legs c₀ top) := fun top =>
    (hl top).imp fun p p' hp => ⟨htail p.1 _ (hlev p.2) p'.1 _ (hlev p'.2) hp.1, hp.2⟩
  have hstart (hleft : StartsLeft D tail c₀) :
      StartsLeft T (fun r => T.strand r 0 ∈ K true) c := fun r hr s hs t ht' e => by
    obtain ⟨r', s', hs', -, es, -⟩ := h.exists_point r hs
    have hq : ((0 : ℝ), t) ∈ unitSquare := ⟨left_mem_Icc.2 zero_le_one, ht'⟩
    rw [hpl _ hq, es] at e ⊢
    exact hleft r' ((htail r s hs r' s' hs' es).1 hr) s' hs' t ht'
      (congrArg Prod.snd (scaleTrace_injective hab
        (a₁ := ((0 : ℝ), (D.plaque c₀ (0, t)).2.2)) (a₂ := ((0 : ℝ), (D.strand r' s').2.2))
        (Prod.ext rfl e)) :)
  rcases hD.coupon c₀ with ⟨hnet, hno⟩ | ⟨hleft, bs, as, m, hbs, hb, ht, hbt, hat, hmt, halg⟩ |
    ⟨hleft, a', r₁, m, hb, ht, ha, hr, hm, halg⟩
  · refine Or.inl ⟨?_, fun r e top hm hr => ?_⟩
    · rw [harr, (hl false).length_eq, (hl true).length_eq]
      exact hnet
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
    have hp := (hleg top).get i.2 ((hl top).length_eq ▸ i.2)
    simp only [Fin.eta, hi] at hp
    exact hno _ _ top (List.get_mem (D.graph.legs c₀ top) _) (hp.1.1 hr)
  swap
  · have h2 := hleg false
    have h3 := hleg true
    rw [hb] at h2
    rw [ht] at h3
    obtain ⟨p₁, _, hp₁, hl₂, e₂⟩ := List.forall₂_cons_right_iff.1 h2
    obtain ⟨p₂, _, hp₂, hn₂, rfl⟩ := List.forall₂_cons_right_iff.1 hl₂
    obtain ⟨p₃, _, hp₃, hn₃, e₃⟩ := List.forall₂_cons_right_iff.1 h3
    obtain rfl := List.forall₂_nil_right_iff.1 hn₂
    obtain rfl := List.forall₂_nil_right_iff.1 hn₃
    refine Or.inr (Or.inr ⟨hstart hleft, p₁.1, p₂.1, p₃.1,
      (eq_map_fst fun p hp => hu.ends p.1 p.2 c false hp).trans (by rw [e₂]; rfl),
      (eq_map_fst fun p hp => hu.ends p.1 p.2 c true hp).trans (by rw [e₃]; rfl),
      fun h => ha (hp₁.1.1 h), hp₂.1.2 hr, hp₃.1.2 hm, fun rest g hg φ hφ => ?_⟩)
    suffices key : ∀ x y : C, x = D.colouring.ribbon r₁ → y = D.colouring.ribbon m →
        ∀ g : tensorList ([(A, true), (x, true)].map signedObj) ⟶
          tensorList ([(y, true)].map signedObj),
        Arrow.mk g = Arrow.mk (T.colouring.coupon c) → ∀ φ, Absorbs ((x, true) :: rest) φ →
          ∃ φ', Absorbs ((y, true) :: rest) φ' ∧
            A ◁ φ ≫ lineHom g rest = (α_ A A R).inv ≫ μ[A] ▷ R ≫ φ' from
      key _ _ hp₂.2 hp₃.2 g hg φ hφ
    rintro _ _ rfl rfl g hg φ hφ
    exact halg rest g (hg.trans harr) φ hφ
  refine Or.inr (Or.inl ⟨hstart hleft, ?_⟩)
  have h2 := hleg false
  have h3 := hleg true
  rw [hb] at h2
  rw [ht] at h3
  rw [eq_map_fst fun p hp => hu.ends p.1 p.2 c false hp, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff] at h2
  rw [eq_map_fst fun p hp => hu.ends p.1 p.2 c true hp, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff] at h3
  set bs' := (T.graph.legs c false).map Prod.fst with hbs'
  obtain ⟨as', ms, hsplit, has, hms⟩ : ∃ as' ms, (T.graph.legs c true).map Prod.fst = as' ++ ms ∧
      List.Forall₂ (fun p p' => (T.strand p 0 ∈ K true ↔ tail p') ∧
        T.colouring.ribbon p = D.colouring.ribbon p') as' as ∧
      List.Forall₂ (fun p p' => (T.strand p 0 ∈ K true ↔ tail p') ∧
        T.colouring.ribbon p = D.colouring.ribbon p') ms [m] :=
    ⟨_, _, (List.take_append_drop as.length _).symm, List.forall₂_take_append _ _ _ h3,
      List.forall₂_drop_append _ _ _ h3⟩
  obtain ⟨m', rfl⟩ := List.length_eq_one_iff.1 hms.length_eq
  obtain ⟨⟨hmt', hmc⟩, -⟩ := List.forall₂_cons.1 hms
  refine ⟨bs', as', m', fun h0 => hbs (List.length_eq_zero_iff.1 (by rw [← h2.length_eq, h0]; rfl)),
    eq_map_fst fun p hp => hu.ends p.1 p.2 c false hp,
    by rw [← hsplit]; exact eq_map_fst fun p hp => hu.ends p.1 p.2 c true hp,
    fun r hr => ?_, fun r hr hr' => ?_, hmt'.2 hmt, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hr
    have hp := h2.get i.2 (h2.length_eq ▸ i.2)
    simp only [Fin.eta, hi] at hp
    exact hp.1.2 (hbt _ (List.get_mem bs _))
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hr
    have hp := has.get i.2 (has.length_eq ▸ i.2)
    simp only [Fin.eta, hi] at hp
    exact hat _ (List.get_mem as _) (hp.1.1 hr')
  have eb : bs'.map (fun r => (T.colouring.ribbon r, true)) =
      bs.map fun r => (D.colouring.ribbon r, true) := by
    refine List.forall₂_eq_eq_eq ▸ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 ?_))
    exact h2.imp fun p p' hp => by rw [hp.2]
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
    ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  have hpass : (linePassing T (fun r => T.strand r 0 ∈ K true) c).ncard =
      (linePassing D tail c₀).ncard := by
    have hc : ((D.plaque c₀ (0, 0)).2.2 - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
      have := Ioo_subset_Icc_self (T.plaque_mem_openCube c (0, 0) hq).2
      rwa [hpl _ hq] at this
    have hab' : (D.plaque c₀ (0, 0)).2.2 ∈ Icc a b := by
      obtain ⟨h1, h2⟩ := hc
      rw [le_div_iff₀ (sub_pos.2 hab)] at h1
      rw [div_le_iff₀ (sub_pos.2 hab)] at h2
      constructor <;> linarith
    have hmap : ∀ x ∈ linePassing T (fun r => T.strand r 0 ∈ K true) c,
        ∃ y ∈ linePassing D tail c₀, ∃ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
          T.strand x s = scaleHeight a b (D.strand y s') ∧
            (D.strand y s').2.2 = (D.plaque c₀ (0, 0)).2.2 := by
      rintro x ⟨hx, s, hs, e⟩
      obtain ⟨y, s', hs', -, ey, -⟩ := h.exists_point x hs
      have hh : (D.strand y s').2.2 = (D.plaque c₀ (0, 0)).2.2 := by
        rw [ey, hpl _ hq] at e
        exact (congrArg Prod.snd (scaleTrace_injective hab
          (a₁ := ((0 : ℝ), (D.strand y s').2.2)) (a₂ := ((0 : ℝ), (D.plaque c₀ (0, 0)).2.2))
          (Prod.ext rfl e)) :)
      exact ⟨y, ⟨(htail x s hs y s' hs' ey).1 hx, s', hs', hh⟩, s, hs, s', hs', ey, hh⟩
    have hmono : ∀ {Z W : Boundary C} (E : Diagram Z W) (x : Fin E.graph.ribbons),
        (∀ v ∈ Icc (0 : ℝ) 1, 0 < (deriv (E.strand x) v).2.2) →
          InjOn (fun v => (E.strand x v).2.2) (Icc (0 : ℝ) 1) := fun E x hpos =>
      (strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (E.strand_contDiff x).continuous.snd.snd.continuousOn fun v hv => by
          rw [← TangleB.Curve.deriv_snd_snd ((E.strand_contDiff x).differentiable (by simp) v)]
          exact hpos v (interior_subset hv)).injOn
    choose f hf u hu' u' hu'' he hh using hmap
    refine ncard_congr f hf (fun x y hx hy exy => ?_) fun y hy => ?_
    · have key : ∀ (g : Fin D.graph.ribbons), f y hy = g →
          T.strand y (u y hy) = scaleHeight a b (D.strand g (u' y hy)) ∧
            (D.strand g (u' y hy)).2.2 = (D.plaque c₀ (0, 0)).2.2 := by
        rintro _ rfl
        exact ⟨he y hy, hh y hy⟩
      obtain ⟨ey, hy'⟩ := key _ exy.symm
      have e : u' x hx = u' y hy := hmono D _ (hD.rises (f x hx) (hf x hx).1).2
        (hu'' x hx) (hu'' y hy) ((hh x hx).trans hy'.symm)
      exact (T.strand_injective x y (u x hx) (u y hy) (hu' x hx) (hu' y hy)
        (by rw [he x hx, ey, e])).1
    · obtain ⟨hyt, s', hs', e⟩ := hy
      obtain ⟨x, s, hs, ex, -⟩ := h.exists_of_point y hs' (e ▸ hab')
      have hxt : T.strand x 0 ∈ K true := (htail x s hs y s' hs' ex).2 hyt
      have hx : x ∈ linePassing T (fun r => T.strand r 0 ∈ K true) c :=
        ⟨hxt, s, hs, by
          rw [ex, hpl _ hq]
          exact congrArg (fun v => (v - a) / (b - a)) e⟩
      have e' : u x hx = s := hmono T x (hTpos x hxt) (hu' x hx) hs (by
        show (T.strand x (u x hx)).2.2 = (T.strand x s).2.2
        rw [he x hx, ex]
        exact congrArg (fun v => (v - a) / (b - a)) ((hh x hx).trans e.symm))
      exact ⟨x, hx, (D.strand_injective (f x hx) y (u' x hx) s' (hu'' x hx) hs'
        (scaleHeight_injective hab
          ((he x hx).symm.trans ((congrArg (T.strand x) e').trans ex)))).1⟩
  intro rest g hg hn φ hφ
  rw [hpass] at hn
  suffices key : ∀ (n : ℕ) (x : C) (w : List (C × Bool)), n = as.length →
      x = D.colouring.ribbon m → w = bs.map (fun r => (D.colouring.ribbon r, true)) →
      ∀ g : tensorList (w.map signedObj) ⟶
        tensorList ((row A (List.replicate n true) ++ [(x, true)]).map signedObj),
      Arrow.mk g = Arrow.mk (T.colouring.coupon c) → ∀ φ, Absorbs (w ++ rest) φ →
        ∃ φ', Absorbs ((x, true) :: rest) φ' ∧
          φ ≫ lineHom g rest ≫ (castIso signedObj (List.append_assoc _ _ _)).hom =
            spreadTail A ((x, true) :: rest) φ' n from key _ _ _ has.length_eq hmc eb g hg φ hφ
  rintro n x w rfl rfl rfl g hg φ hφ
  exact halg rest g (hg.trans harr) (by rwa [h2.length_eq] at hn) φ hφ

end DefectTQFT.FrobeniusNetwork

end
