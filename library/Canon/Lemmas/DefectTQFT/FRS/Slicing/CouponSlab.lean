/-
A planar piece with one coupon and no horizontal point, read as a path.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponCount
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponValue

/-!
# Coupon slabs

A planar piece with one vertex or edge and no horizontal point reads as a path whose kernel
counts the colourings of the piece.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_path_of_coupon`: the path.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A]

open Classical in
/-- A coupon of a network between passive strands reads as a path, for words given up to
equality. -/
theorem exists_path_coupon_of_eq {VX VY wl wa wb wr : List (C × Bool)} {l a b r : List Bool}
    (el : wl = row A l) (ea : wa = row A a) (eb : wb = row A b) (er : wr = row A r)
    (eX : VX = wl ++ (wa ++ wr)) (eY : VY = wl ++ (wb ++ wr))
    (g : tensorList (wa.map signedObj) ⟶ tensorList (wb.map signedObj))
    (h : (∃ n, a = [] ∧ b = List.replicate (n + 1) true ∧ Arrow.mk g = Arrow.mk (fan A n)) ∨
      a = [true, true] ∧ b = [] ∧ Arrow.mk g = Arrow.mk (pairing A)) :
    ∃ π : Path VX.length VY.length,
      Reads A ((castIso signedObj eX).hom ≫
        listWhiskerLeft signedObj wl ((appIso signedObj wa wr).hom ≫
          ((tensorListIso signedObj wa).inv ≫ g ≫ (tensorListIso signedObj wb).hom) ▷
            listObj signedObj wr ≫ (appIso signedObj wb wr).inv) ≫
        (castIso signedObj eY).inv) (π.eval A) ∧
      ∀ H T, π.kernel H T = if CouponAdmits l.length a.length b.length (List.ofFn (ofCol H))
        (List.ofFn (ofCol T)) then 1 else 0 := by
  subst el ea eb er eX eY
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
  exact exists_path_cast A (by simp [row]) (by simp [row])
    (CouponAdmits l.length a.length b.length) (exists_path_coupon A a b g h r l)

namespace CouponLanes

variable {X Y : Boundary C} {D : Diagram X Y} (L : CouponLanes D)

omit [FrobeniusObj A] in
/-- The legs of a piece whose coupons' ribbons are directed from bottom to top point upwards. -/
theorem endOf_leg (hdir : ∀ r e c top, (r, e) ∈ D.graph.legs c top → D.graph.dir r = true)
    {r : Fin D.graph.ribbons}
    (hr : r ∈ L.below ++ L.above) : endOf D r = (D.colouring.ribbon r, true) := by
  refine Prod.ext rfl ?_
  rcases List.mem_append.1 hr with hr | hr
  · simp only [endOf, (L.below_ends r hr).1, (L.below_ends r hr).2, if_pos L.bot_pos,
      hdir r true L.coupon false (L.legs_false ▸ List.mem_map_of_mem hr)]
  · simp only [endOf, (L.above_ends r hr).1, (L.above_ends r hr).2, if_pos L.top_lt_one,
      hdir r false L.coupon true (L.legs_true ▸ List.mem_map_of_mem hr)]

omit [FrobeniusObj A] in
/-- The morphism of the coupon between the objects of the words of its legs. -/
theorem exists_legHom
    (hdir : ∀ r e c top, (r, e) ∈ D.graph.legs c top → D.graph.dir r = true) :
    ∃ g : tensorList ((L.below.map (endOf D)).map signedObj) ⟶
      tensorList ((L.above.map (endOf D)).map signedObj),
      Arrow.mk g = Arrow.mk (D.colouring.coupon L.coupon) := by
  have eb : tensorList ((L.below.map (endOf D)).map signedObj) =
      D.graph.baseColour D.colouring.ribbon L.coupon false := by
    rw [RibbonGraphB.baseColour, L.legs_false]
    simp only [List.map_map]
    refine congrArg tensorList (List.map_congr_left fun r hr => ?_)
    simp only [Function.comp_apply, L.endOf_leg hdir (List.mem_append_left _ hr),
      RibbonGraphB.legColour, RibbonGraphB.upward,
      hdir r true L.coupon false (L.legs_false ▸ List.mem_map_of_mem hr)]
    rfl
  have et : D.graph.baseColour D.colouring.ribbon L.coupon true =
      tensorList ((L.above.map (endOf D)).map signedObj) := by
    rw [RibbonGraphB.baseColour, L.legs_true]
    simp only [List.map_map]
    refine congrArg tensorList (List.map_congr_left fun r hr => ?_)
    simp only [Function.comp_apply, L.endOf_leg hdir (List.mem_append_right _ hr),
      RibbonGraphB.legColour, RibbonGraphB.upward,
      hdir r false L.coupon true (L.legs_true ▸ List.mem_map_of_mem hr)]
    rfl
  exact ⟨eqToHom eb ≫ D.colouring.coupon L.coupon ≫ eqToHom et, Arrow.ext eb et.symm (by simp)⟩

/-- A coupon of a network reads as a vertex or an edge between rows. -/
theorem couponShape
    (hdir : ∀ r e c top, (r, e) ∈ D.graph.legs c top → D.graph.dir r = true) (hc : IsNetworkCoupon A D L.coupon)
    (g : tensorList ((L.below.map (endOf D)).map signedObj) ⟶
      tensorList ((L.above.map (endOf D)).map signedObj))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon L.coupon)) :
    (∃ n, (L.below.map fun r => (endOf D r).2) = [] ∧
        (L.above.map fun r => (endOf D r).2) = List.replicate (n + 1) true ∧
          Arrow.mk g = Arrow.mk (fan A n)) ∨
      (L.below.map fun r => (endOf D r).2) = [true, true] ∧
        (L.above.map fun r => (endOf D r).2) = [] ∧ Arrow.mk g = Arrow.mk (pairing A) := by
  have hrep : ∀ ls : List (Fin D.graph.ribbons), (∀ r ∈ ls, r ∈ L.below ++ L.above) →
      (ls.map fun r => (endOf D r).2) = List.replicate ls.length true := fun ls h =>
    List.eq_replicate_iff.2 ⟨List.length_map _, fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      rw [L.endOf_leg hdir (h r hr)]⟩
  rw [hrep L.below fun r hr => List.mem_append_left _ hr,
    hrep L.above fun r hr => List.mem_append_right _ hr]
  have l₀ := congrArg List.length L.legs_false
  have l₁ := congrArg List.length L.legs_true
  rw [List.length_map] at l₀ l₁
  rcases hc with ⟨n, rs, hn, e₀, e₁, hc⟩ | ⟨a, b, e₀, e₁, hc⟩ <;>
    rw [e₀] at l₀ <;> rw [e₁] at l₁
  · rw [List.length_map, hn] at l₁
    rw [← l₀, ← l₁]
    exact Or.inl ⟨n, rfl, rfl, hg.trans hc⟩
  · rw [← l₀, ← l₁]
    exact Or.inr ⟨rfl, rfl, hg.trans hc⟩

end CouponLanes

variable {A} [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {X Y : Boundary C}

open Classical in
/-- **A planar piece with one coupon and no horizontal point reads as a path.** -/
theorem exists_path_of_coupon (hθ : TensorCat.IsRibbon θ) {D : Diagram X Y}
    (hD : IsPlanarNetwork A D) (h1 : D.graph.coupons = 1) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) :
    ∃ π : Path X.colWord.length Y.colWord.length,
      Reads A (planarValue hθ D hX hY) (π.eval A) ∧
      ∀ h t, π.kernel h t = Nat.card (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim (ofCol h) (ofCol t))) := by
  obtain ⟨L⟩ := exists_couponLanes hD.isUpright h1 hmono
  have hlist : ∀ ls : List (Fin D.graph.ribbons),
      ls.map (endOf D) = row A (ls.map fun r => (endOf D r).2) := fun ls => by
    rw [row, List.map_map]
    exact List.map_congr_left fun r _ => Prod.ext (hD.colour r) rfl
  obtain ⟨g, hg⟩ := L.exists_legHom hD.dir
  obtain ⟨π, hπ, hk⟩ := exists_path_coupon_of_eq A (hlist L.lefts) (hlist L.below) (hlist L.above)
    (hlist L.rights) (L.colWord_face_split hD.isUpright hX hY).1
    (L.colWord_face_split hD.isUpright hX hY).2 g (L.couponShape A hD.dir (hD.coupon _) g hg)
  refine ⟨π, ?_, fun h t => ?_⟩
  · rw [L.planarValue_eq hθ hD.isUpright hX hY hmono g hg]
    exact hπ
  · rw [hk, L.card_colourings hD.isUpright hX hY]
    simp only [List.length_map]

end DefectTQFT.FrobeniusNetwork

end
