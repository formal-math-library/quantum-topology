/-
Pieces with a coupon whose legs run either way.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.PieceNetwork

/-!
# Pieces with a coupon, with rising parameters

A diagram whose ribbons have no horizontal point has the figure of one all whose ribbons are
parametrised upwards, whatever their directions. So a piece with one coupon and no horizontal
point is upright whatever way the legs of the coupon run.

## Main results

* `RibbonGraphB.Diagram.exists_rising`: the diagram with rising parameters.
* `DefectTQFT.FrobeniusNetwork.IsPiece.exists_coupon_rising`: the upright piece.

This file is a lemma library.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The graph of a diagram with some ribbons run the other way. -/
abbrev turnedGraph (D : Diagram A B) (f : Fin D.graph.ribbons → Bool) : RibbonGraphB where
  ribbons := D.graph.ribbons
  coupons := D.graph.coupons
  dir r := xor (D.graph.dir r) (f r)
  annular := D.graph.annular
  legs c top := (D.graph.legs c top).map fun b => (b.1, xor b.2 (f b.1))
  legs_nodup c top := (D.graph.legs_nodup c top).map fun b b' h => by
    obtain ⟨r, e⟩ := b
    obtain ⟨r', e'⟩ := b'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases e <;> cases e' <;> cases f r <;> simp_all
  legs_disjoint c top c' top' hne b h h' := by
    obtain ⟨⟨r, e⟩, hb, rfl⟩ := List.mem_map.1 h
    obtain ⟨⟨r', e'⟩, hb', he⟩ := List.mem_map.1 h'
    obtain ⟨rfl, he⟩ := Prod.mk.inj he
    obtain rfl : e' = e := by cases e <;> cases e' <;> cases f r' <;> simp_all
    exact D.graph.legs_disjoint c top c' top' hne hb hb'
  annular_not_leg r e c top hr h := by
    obtain ⟨⟨r', e'⟩, hb, he⟩ := List.mem_map.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    exact D.graph.annular_not_leg r' e' c top hr hb

/-- The objects at the bases of coupons do not change. -/
theorem baseColour_turnedGraph (D : Diagram A B) (f : Fin D.graph.ribbons → Bool)
    (c : Fin D.graph.coupons) (top below : Bool) :
    tensorList (((D.turnedGraph f).legs c top).map
      ((D.turnedGraph f).legColour D.colouring.ribbon below)) =
      tensorList ((D.graph.legs c top).map (D.graph.legColour D.colouring.ribbon below)) := by
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp_apply, legColour, upward]
  have key : ∀ e d g : Bool,
      ((((e ^^ g) == (d ^^ g)) == below) = ((e == d) == below)) := by decide +revert
  simp only [key]
  rfl

/-- **Rising parameters.** -/
theorem exists_rising (D : Diagram A B)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) :
    ∃ D' : Diagram A B, D'.figure = D.figure ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (D'.strand r) s).2.2 := by
  classical
  let f : Fin D.graph.ribbons → Bool := fun r => decide ((deriv (D.strand r) 0).2.2 < 0)
  let col : (D.turnedGraph f).Colouring C :=
    { ribbon := D.colouring.ribbon
      coupon := fun c => eqToHom (D.baseColour_turnedGraph f c false true) ≫
        D.colouring.coupon c ≫ eqToHom (D.baseColour_turnedGraph f c true false).symm }
  have key : ∀ {P P' Q Q' : C} (hP : P' = P) (hQ : Q = Q') (g : P ⟶ Q),
      Arrow.mk (eqToHom hP ≫ g ≫ eqToHom hQ) = Arrow.mk g := by
    intro P P' Q Q' hP hQ g
    subst hP hQ
    simp
  let R : D.Relabelling (D.turnedGraph f) col :=
    { ribbon := Equiv.refl _
      coupon := Equiv.refl _
      flip := f
      annular := fun _ => rfl
      dir := fun _ => rfl
      legs := fun _ _ => rfl
      colour_ribbon := fun _ => rfl
      colour_coupon := fun c => key _ _ _ }
  refine ⟨D.relabel R, D.figure_relabel R, fun r s hs => ?_⟩
  show 0 < (deriv (fun s => D.strand r (flipParam (f r) s)) s).2.2
  have hcont : ContinuousOn (fun t => (deriv (D.strand r) t).2.2) (Icc 0 1) :=
    ((D.strand_contDiff r).continuous_deriv (by simp)).snd.snd.continuousOn
  rw [deriv_comp_flipParam]
  by_cases h0 : (deriv (D.strand r) 0).2.2 < 0
  · have hneg : (deriv (D.strand r) (1 - s)).2.2 < 0 := by
      by_contra h
      have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      obtain ⟨c, hc, e⟩ := intermediate_value_Icc hs'.1 (hcont.mono (Icc_subset_Icc le_rfl hs'.2))
        (show (0 : ℝ) ∈ Icc _ _ from ⟨h0.le, not_lt.1 h⟩)
      exact hmono r c ⟨hc.1, hc.2.trans hs'.2⟩ e
    simpa [f, h0, outward] using hneg
  · have hpos : 0 < (deriv (D.strand r) s).2.2 := by
      by_contra h
      obtain ⟨c, hc, e⟩ := intermediate_value_Icc' hs.1 (hcont.mono (Icc_subset_Icc le_rfl hs.2))
        (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 h, not_lt.1 h0⟩)
      exact hmono r c ⟨hc.1, hc.2.trans hs.2⟩ e
    simpa [f, h0, outward] using hpos

end RibbonGraphB.Diagram

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {B B' X Y : Boundary C} {D : Diagram B B'} {T : Diagram X Y} {a b : ℝ}

/-- **An upright piece with one coupon and without horizontal points, its legs running either
way.** -/
theorem IsPiece.exists_coupon_rising (h : IsPiece T D a b) (hplane : D.InCentrePlane)
    (hab : a < b)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      (deriv (D.strand r) s).2.2 ≠ 0)
    {c₀ : Fin D.graph.coupons} (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo a b)
    (honly : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc a b → c = c₀)
    (hrect : ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      ∀ q ∈ unitSquare, D.plaque c₀ q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    (hne₀ : ∃ top, D.graph.legs c₀ top ≠ []) :
    ∃ T' : Diagram X Y, T'.figure = T.figure ∧ IsUprightDiagram T' ∧ T'.graph.coupons = 1 ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (T'.strand r) s).2.2 ≠ 0) ∧
      ∀ c, Arrow.mk (T'.colouring.coupon c) = Arrow.mk (D.colouring.coupon c₀) ∧
        ∀ top, List.Forall₂ (fun p p' =>
            T'.strand p.1 (level p.2) = scaleHeight a b (D.strand p'.1 (level p'.2)) ∧
              T'.colouring.ribbon p.1 = D.colouring.ribbon p'.1)
          (T'.graph.legs c top) (D.graph.legs c₀ top) := by
  obtain ⟨T', hfig, hrise⟩ := T.exists_rising fun r s hs h0 => by
    obtain ⟨r', s', hs', hmem, -, hz⟩ := h.exists_horizontal hab r hs h0
    exact hmono r' s' hs' hmem hz
  have h' : IsPiece T' D a b := by rw [IsPiece, hfig]; exact h
  have hba : 0 < b - a := sub_pos.2 hab
  have hmono' : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (T'.strand r) s).2.2 ≠ 0 := fun r s hs =>
    (hrise r s hs).ne'
  have hann : ∀ r, T'.graph.annular r = false := fun r => by
    by_contra hr
    obtain ⟨s₁, hs₁, -, -, h₁, -⟩ := exists_two_horizontal (by simpa using hr)
    exact hmono' r s₁ hs₁ h₁
  have hcp : ∀ c, (∀ q ∈ unitSquare, T'.plaque c q = scaleHeight a b (D.plaque c₀ q)) ∧
      Arrow.mk (T'.colouring.coupon c) = Arrow.mk (D.colouring.coupon c₀) := fun c => by
    obtain ⟨c', ⟨q, hq, hmem⟩, e1, e2⟩ := h'.exists_coupon c
    obtain rfl := honly c' q hq hmem
    exact ⟨e1, e2⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by constructor <;> simp
  have h1 : T'.graph.coupons = 1 := by
    obtain ⟨c, -⟩ := h'.exists_of_coupon c₀ h00 (Ioo_subset_Icc_self (hin _ h00))
    have hall : ∀ c₁ c₂ : Fin T'.graph.coupons, c₁ = c₂ := fun c₁ c₂ =>
      (T'.plaque_injective c₁ c₂ _ _ h00 h00
        (((hcp c₁).1 _ h00).trans ((hcp c₂).1 _ h00).symm)).1
    have : Unique (Fin T'.graph.coupons) := ⟨⟨c⟩, fun c' => hall c' c⟩
    have := Fintype.card_unique (α := Fin T'.graph.coupons)
    rwa [Fintype.card_fin] at this
  obtain ⟨l, r, lo, hi, hlr, hlh, hup⟩ := hrect
  have hup' : ∀ c, ∀ q ∈ unitSquare, T'.plaque c q =
      (1 / 2, l + (r - l) * q.1,
        (lo - a) / (b - a) + ((hi - a) / (b - a) - (lo - a) / (b - a)) * q.2) := by
    intro c q hq
    rw [(hcp c).1 q hq, hup q hq, scaleHeight]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (lo + (hi - lo) * q.2 - a) / (b - a) = _
    field_simp
    ring
  have hlh' : (lo - a) / (b - a) < (hi - a) / (b - a) :=
    div_lt_div_of_pos_right (by linarith) hba
  have hlegs := fun c top => h'.legs_points hab hin (hcp c).1 top
  refine ⟨T', hfig,
    { annular := hann
      ends := fun ρ e c top hm => ?_
      inPlane := h'.inCentrePlane hplane
      upright := fun c => ⟨l, r, _, _, hlr, hlh', hup' c⟩
      legs_ne := fun c => ?_ }, h1, hmono', fun c => ⟨(hcp c).2, hlegs c⟩⟩
  · obtain ⟨xs, -, hxs01, hF⟩ := T'.legs_attached c top
    obtain ⟨n, hn⟩ := List.mem_iff_get.1 hm
    have hn' : n.1 < xs.length := by rw [← hF.length_eq]; exact n.2
    have hl := hF.get (i := n) n.2 hn'
    rw [Fin.eta, hn] at hl
    have hpos := outward_mul_deriv_pos hlh' (hup' c) (hxs01 _ (List.get_mem _ _)) hl
    have hz := hrise ρ (level e) (by cases e <;> simp [level])
    cases top <;> cases e <;> simp [outward] at hpos ⊢ <;> linarith
  · obtain ⟨top, hne⟩ := hne₀
    exact ⟨top, fun h0 => hne (List.length_eq_zero_iff.1 (by
      rw [← (hlegs c top).length_eq, h0]; rfl))⟩

end DefectTQFT.FrobeniusNetwork

end
