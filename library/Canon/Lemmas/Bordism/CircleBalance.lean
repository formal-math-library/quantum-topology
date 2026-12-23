/-
The balance law for the braiding and the twist of the circle.
-/
import Canon.Bordism.BordismBicatCells
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid
import Canon.Lemmas.Bordism.CircleBalanceTwists
import Canon.Lemmas.Bordism.CircleWitnesses
import Canon.Lemmas.Bordism.DehnTwistClass
import Canon.Lemmas.Bordism.Oriented.CompanionCell
import Canon.Lemmas.Bordism.PlanarIsotopyClass

/-!
# The balance law of the circle

On a pair of pants with a standard model the clockwise half twist gives a braiding and the
positive Dehn twist a twist which satisfy the balance equation of a balanced pseudomonoid: both
sides are mapping cylinders of diffeomorphisms of the pair of pants, and in the model these
diffeomorphisms are the two ends of the isotopy of
`BordismB.IsPlanarHalfTwist.exists_balance_isotopy`.

## Main results

* `BordismB.IsStandardPants.exists_balanced`: the braiding and the twist.
-/

open Set CategoryTheory Bicategory
open scoped ContDiff Topology
open Manifold (halfLineCoord halfLineMk halfLineMap shrunkCollar collarTwist collarTwist_apply
  collarTwist_of_notMem_range)
open SmoothReparam (shrink)

noncomputable section

namespace Oriented.CobBicat

open BordismB BordismB.TwoBordism

variable {m : ℕ} {X Y : CobBicat m}

/-- Absorbing the companion of the identity is the left unitor. -/
theorem inUnit_refl (g : X ⟶ Y) : inUnit (Tight.refl X) g = λ_ g := by
  refine Iso.ext ?_
  have hJ : companionCylinder (Tight.refl X) = Iso.refl (𝟙 X) :=
    (mapCyl_congr fun _ => rfl).trans (mapCyl_refl _)
  rw [inUnit_hom]
  change (companionCylinder (Tight.refl X)).hom ▷ g ≫ (relIn (Tight.refl X)).map (λ_ g).hom = _
  rw [hJ, relIn_refl]
  exact (congrArg (· ≫ (λ_ g).hom) (id_whiskerRight _ _)).trans (Category.id_comp _)

/-- An isomorphism onto a bordism read through a diffeomorphism which is the identity, followed
by the passage through its companion, is the same map of manifolds. -/
theorem exists_comp_inUnit_inv {ψ : Tight X X} (hψ : ψ = Tight.refl X) {f g : X ⟶ Y}
    (P : CollarDiffeo (M := X.as) (N := Y.as) f (BordismB.readIn g ψ)) :
    ∃ Q : CollarDiffeo (M := X.as) (N := Y.as) f g, (∀ x, Q x = P x) ∧
      (mapCyl (X := X) (Y := Y) P).hom ≫ (inUnit ψ g).inv ≫
        eqToHom (congrArg companion hψ) ▷ g ≫ (λ_ g).hom = Class.ofDiffeo Q := by
  subst hψ
  refine ⟨P, fun _ => rfl, ?_⟩
  rw [eqToHom_refl, inUnit_refl]
  refine (congrArg (fun t => (mapCyl (X := X) (Y := Y) P).hom ≫ (λ_ g).inv ≫ t)
    ((congrArg (· ≫ (λ_ g).hom) (id_whiskerRight (companion (Tight.refl X)) g)).trans
      (Category.id_comp _))).trans ?_
  exact (congrArg (fun t => (mapCyl (X := X) (Y := Y) P).hom ≫ t) (λ_ g).inv_hom_id).trans
    (Category.comp_id _)

/-- The full twist of the syllepsis on `X ⊔ X` cancels two copies of the cylinder of the
exchange. -/
theorem exists_fullTwist_hom_eq (X : CobBicat m) :
    ∃ h : (Tight.sumComm X X).trans (Tight.sumComm X X) = Tight.refl (X.sum X),
      ((CobBicat.syllepsis m).fullTwistIso X X).hom =
        (companionComp (Tight.sumComm X X) (Tight.sumComm X X)).hom ≫
          eqToHom (congrArg companion h) := by
  have key : ∀ {φ ψ : Tight (X.sum X) (X.sum X)} (e : φ = ψ)
      (h' : ψ.trans φ = Tight.refl (X.sum X)),
      ∃ h : φ.trans φ = Tight.refl (X.sum X),
        (compareMarks (Iso.refl (companion φ)) (Iso.refl (companion ψ)) e).hom ▷ companion φ ≫
          (cancelMarks h').hom =
        (companionComp φ φ).hom ≫ eqToHom (congrArg companion h) := by
    intro φ ψ e h'
    subst e
    refine ⟨h', ?_⟩
    simp only [compareMarks, cancelMarks, markId, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv,
      Iso.refl_hom, eqToIso.hom, eqToHom_refl, Category.id_comp, id_whiskerRight]
    exact congrArg (fun t => (companionComp φ φ).hom ≫ t) (Category.comp_id _)
  exact key ((symMonCompanions m).symm_app X X) (Tight.symm_trans (Tight.sumComm X X))

end Oriented.CobBicat

namespace BordismB

open TwoBordism Oriented Oriented.CobBicat PlanarBalance

/-- Two whiskered braidings followed by the cancellation of their companions. -/
theorem double_cancel {B : Type*} [Bicategory B] {a b : B} {k e₀ : a ⟶ a} {g gi gii : a ⟶ b}
    (T : g ⟶ gi) (I : k ≫ g ≅ gi) (I' : k ≫ gi ≅ gii) (RT : gi ⟶ gii) {kk : a ⟶ a}
    (cc : k ≫ k ⟶ kk) (II : kk ≫ g ≅ gii) (e : kk ⟶ e₀) {g' : a ⟶ b} (L : e₀ ≫ g ⟶ g')
    (hn : k ◁ T ≫ I'.hom = I.hom ≫ RT)
    (hc : cc ▷ g ≫ II.hom = (α_ k k g).hom ≫ k ◁ I.hom ≫ I'.hom) :
    (T ≫ I.inv) ≫ k ◁ (T ≫ I.inv) ≫ (α_ k k g).inv ≫ (cc ≫ e) ▷ g ≫ L =
      T ≫ RT ≫ II.inv ≫ e ▷ g ≫ L := by
  have h1 : I.inv ≫ k ◁ T = RT ≫ I'.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, hn, Iso.inv_hom_id_assoc]
  have h2 : I'.inv ≫ k ◁ I.inv ≫ (α_ k k g).inv ≫ cc ▷ g = II.inv := by
    rw [← cancel_mono II.hom]
    simp only [Category.assoc, hc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rw [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id]
  simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2]

section AbsorbCompanion

variable {n : ℕ} {X' X Y : CobBicat n} (φ : Tight X' X) (g : X ⟶ Y)

/-- The isomorphism which absorbs the cylinder of a diffeomorphism into the incoming collar. -/
def absorbDiffeo : CollarDiffeo (glue (BordismB.ofDiffeo φ.1 φ.2) g) (BordismB.readIn g φ) :=
  (glueDiffeo (companionDiffeo φ) (CollarDiffeo.refl g)).trans
    ((leftUnitDiffeo g 1 one_pos).relabelIn φ)

/-- `absorbDiffeo` is the diffeomorphism behind `inUnit`. -/
theorem inUnit_eq_mapCyl : inUnit φ g = mapCyl (X := X') (Y := Y) (absorbDiffeo φ g) :=
  Iso.ext ((congrArg (· ≫ _) (mapCyl_whiskerRight (companionDiffeo φ) g)).trans
    (mapCyl_trans_hom _ _))

/-- The point `(v, x)` of the cylinder lands on the collar line over `φ x`. -/
theorem absorbDiffeo_glueL (v : Icc (0 : ℝ) 1) (x : X'.as.carrier) :
    absorbDiffeo φ g
        (glueL (BordismB.ofDiffeo φ.1 φ.2) g ((cylinderDiffeomorph X'.as).symm (v, x))) =
      g.inCollar (halfLineMap (shrink 1) (halfLineMk (Unoriented.BordismB.stdReparam v)),
        φ.1 x) := by
  let w := (cylinderDiffeomorph X'.as).symm (v, x)
  have e : companionDiffeo φ w = (cylinderDiffeomorph X.as).symm (v, φ.1 x) :=
    cylinderCongrDiffeomorph_apply φ.1 v x
  refine (congrArg (leftUnitDiffeo g 1 one_pos) ((glueDiffeo_glueL (companionDiffeo φ)
    (CollarDiffeo.refl g) w).trans (congrArg (glueL (BordismB.cylinder X.as) g) e))).trans
      ((leftUnitDiffeo_glueL g one_pos _).trans ?_)
  rw [Diffeomorph.apply_symm_apply]
  rfl

/-- The points of the bordism move along the collar. -/
theorem absorbDiffeo_glueR (q : BordismB.carrier g) :
    absorbDiffeo φ g (glueR (BordismB.ofDiffeo φ.1 φ.2) g q) =
      collarTwist (shrunkCollar g.inCollar 1) Unoriented.BordismB.stdShift q :=
  (congrArg (leftUnitDiffeo g 1 one_pos) (glueDiffeo_glueR (companionDiffeo φ)
    (CollarDiffeo.refl g) q)).trans (leftUnitDiffeo_glueR g one_pos q)

end AbsorbCompanion

variable {m : CobBicat.sum (CobBicat.of circle) (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ}

/-- The exchange of the two circles at the legs of a pair of pants. -/
abbrev legSwap : Tight (CobBicat.sum (CobBicat.of circle) (CobBicat.of circle))
    (CobBicat.sum (CobBicat.of circle) (CobBicat.of circle)) :=
  Tight.sumComm (CobBicat.of circle) (CobBicat.of circle)

/-- A clockwise half twist of the plane is, in a standard model, an isomorphism of the pair of
pants onto the pair of pants with exchanged legs. -/
theorem IsStandardPants.exists_halfTwistDiffeo (hs : IsStandardPants m ι) {h : ℂ → ℂ}
    (hh : IsPlanarHalfTwist (-1) h) :
    ∃ T : CollarDiffeo m (BordismB.readIn m legSwap), (∀ x, ι (T x) = h (ι x)) ∧
      ∀ t y, T (m.inCollar (t, y)) = m.inCollar (t, legSwap.1 y) := by
  obtain ⟨H, hH, hHh⟩ := hh.exists_isOrientedDiffeo
  have hx := hs.isAxialModel
  let cen : (circle.sum circle).carrier → ℂ := Sum.elim (fun _ => -1 / 4) fun _ => 1 / 4
  have hcen : ∀ y v, ‖v‖ ≤ 1 / 8 → H (cen y + v) = cen (legSwap.1 y) + v := fun y v hv => by
    rcases y with y | y
    · exact (hHh _).trans (hh.apply_discs v hv).1
    · exact (hHh _).trans (hh.apply_discs v hv).2
  have hball : H '' (⋃ y, Metric.ball (cen y) (1 / 12)) = ⋃ y, Metric.ball (cen y) (1 / 12) := by
    ext z
    simp only [mem_image, mem_iUnion, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨w, ⟨y, hy⟩, rfl⟩
      refine ⟨legSwap.1 y, ?_⟩
      have e := hcen y (w - cen y) (by linarith)
      rw [add_sub_cancel] at e
      rwa [e, add_sub_cancel_left]
    · rintro ⟨y, hy⟩
      obtain ⟨y', rfl⟩ := legSwap.1.surjective y
      refine ⟨cen y' + (z - cen (legSwap.1 y')), ⟨y', by rwa [add_sub_cancel_left]⟩, ?_⟩
      exact (hcen y' _ (le_of_lt (hy.trans (by norm_num)))).trans (add_sub_cancel _ _)
  have hR : (BordismB.readIn m legSwap).IsPlanarEmbedding ι := hs.1
  obtain ⟨ψ, hψ, hψι⟩ := hs.1.exists_diffeomorph_of_image hR hH (by
    rw [hx.range_eq, Set.image_sdiff H.injective, hball,
      PlaneDiffeo.image_closedBall_of_fix (R := 1 / 2) (by norm_num)
        fun z hz => (hHh z).trans (hh.apply_outside z hz)]
    exact hx.range_eq.symm)
  have hin : ∀ (t : EuclideanHalfSpace 1) (y : (circle.sum circle).carrier),
      ψ (m.inCollar (t, y)) = m.inCollar (t, legSwap.1 y) := fun t y => hs.1.1 (by
    have hv : ∀ w : Circle, ‖(((1 + Real.arctan (t.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (w : ℂ)‖ ≤
        1 / 8 := fun w => by
      have h1 : Real.arctan (t.1 0) / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two (t.1 0)]
      have h2 : 0 ≤ Real.arctan (t.1 0) / Real.pi :=
        div_nonneg (Real.arctan_nonneg.2 (Manifold.halfLineCoord_nonneg t)) Real.pi_pos.le
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    rcases y with w | w
    · exact (hψι _).trans ((congrArg H (hs.2.2.1 (t, w))).trans
        (((hHh _).trans (hh.apply_discs _ (hv w)).1).trans (hs.2.2.2.1 (t, w)).symm))
    · exact (hψι _).trans ((congrArg H (hs.2.2.2.1 (t, w))).trans
        (((hHh _).trans (hh.apply_discs _ (hv w)).2).trans (hs.2.2.1 (t, w)).symm)))
  refine ⟨⟨ψ, hψ, ⟨1, one_pos, fun q _ => hin q.1 q.2⟩, ⟨1, one_pos, fun q _ => hs.1.1 ?_⟩⟩,
    fun x => (hψι x).trans (hHh _), hin⟩
  refine (hψι _).trans ((hHh _).trans (hh.apply_outside _ ?_))
  obtain ⟨t, w⟩ := q
  rw [show ι (m.outCollar (t, w)) = _ from hs.2.2.2.2 (t, w), norm_mul, Complex.norm_real]
  have h1 : Real.arctan (t.1 0) / Real.pi ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two (t.1 0)]
  rw [Real.norm_of_nonneg (by linarith)]
  exact le_of_le_of_eq (by linarith)
    ((congrArg (_ * ·) (Circle.norm_coe w)).trans (mul_one _)).symm

/-- The half twist followed by the expansion of the exchange of the legs is a braiding of the
circle. -/
theorem IsStandardPants.isCircleBraiding_halfTwist (hs : IsStandardPants m ι) {h : ℂ → ℂ}
    (hh : IsPlanarHalfTwist (-1) h) {T : CollarDiffeo m (BordismB.readIn m legSwap)}
    (hT : ∀ x, ι (T x) = h (ι x))
    (hTin : ∀ t y, T (m.inCollar (t, y)) = m.inCollar (t, legSwap.1 y))
    {b : m ⟶ companion legSwap ≫ m}
    (hb : b = Class.ofDiffeo (T.trans (absorbDiffeo legSwap m).symm)) :
    (BordismBicat.monoidalCells 1).IsCircleBraiding (A := CobBicat.of circle) m ι b := by
  subst hb
  let c := (cylinderDiffeomorph (circle.sum circle)).symm
  let J := absorbDiffeo legSwap m
  have hinj := Manifold.injective_shrunkCollar m.injective_inCollar (δ := 1) one_pos
  have hL : ∀ v x, J (glueL (BordismB.ofDiffeo legSwap.1 legSwap.2) m (c (v, x))) =
      m.inCollar (halfLineMap (shrink 1) (halfLineMk (Unoriented.BordismB.stdReparam v)),
        legSwap.1 x) := absorbDiffeo_glueL legSwap m
  have hR := absorbDiffeo_glueR legSwap m
  have hback : ∀ p y, T p = J y → T.trans J.symm p = y := fun p y e =>
    (congrArg J.symm e).trans (J.symm_apply_apply y)
  refine ⟨legSwap.1, c, fun p => T.trans J.symm p, isProduct_ofDiffeoChart legSwap.1 legSwap.2,
    ⟨(T.trans J.symm).toDiffeomorph, (T.trans J.symm).preserves, (T.trans J.symm).inCollar,
      (T.trans J.symm).outCollar, fun _ => rfl, rfl⟩,
    h, hh, fun p q h1 h2 hq => hback p _ ?_, fun t x => ?_⟩
  · -- outside the legs the collar twist does nothing
    refine Eq.trans ?_ (hR q).symm
    refine (hs.1.1 ((hT p).trans hq.symm)).trans (collarTwist_of_notMem_range ?_ _).symm
    rintro ⟨⟨s, y⟩, rfl⟩
    obtain ⟨H, -, hHh⟩ := hh.exists_isOrientedDiffeo
    have hlt := Manifold.halfLineCoord_halfLineMap_shrink_lt one_pos (δ := 1) s
    have hb := arctan_div_pi_mem (Manifold.halfLineCoord_nonneg _) hlt
    have hv : ∀ w : Circle, ‖(((1 + Real.arctan (halfLineCoord (halfLineMap (shrink 1) s)) /
        Real.pi) / 12 : ℝ) : ℂ) * (w : ℂ)‖ < 1 / 8 := fun w => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    rcases y with w | w
    · have e := ((hHh _).trans hq.symm).trans ((hs.2.2.1 (_, w)).trans
        ((hh.apply_discs _ (hv w).le).2.symm.trans (hHh _).symm))
      rw [H.injective e, add_sub_cancel_left] at h2
      exact absurd (hv w) (not_lt.2 h2)
    · have e := ((hHh _).trans hq.symm).trans ((hs.2.2.2.1 (_, w)).trans
        ((hh.apply_discs _ (hv w).le).1.symm.trans (hHh _).symm))
      rw [H.injective e, show ∀ v : ℂ, -1 / 4 + v + 1 / 4 = v from fun v => by ring] at h1
      exact absurd (hv w) (not_lt.2 h1)
  · obtain ⟨y, hy⟩ : ∃ y, J y = T (m.inCollar (t, x)) := J.toDiffeomorph.surjective _
    have hψ := hback _ y hy.symm
    have hy' := hy.trans (hTin t x)
    rcases glue_cases (BordismB.ofDiffeo legSwap.1 legSwap.2) m y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨⟨v, x'⟩, rfl⟩ := c.surjective p
      obtain rfl : x' = x := legSwap.1.injective
        (congrArg Prod.snd (m.injective_inCollar ((hL v x').symm.trans hy')))
      exact Or.inl ⟨v, hψ⟩
    · replace hy' := (hR q).symm.trans hy'
      refine Or.inr ?_
      by_cases hq : q ∈ range (shrunkCollar m.inCollar 1)
      · obtain ⟨⟨t', y'⟩, rfl⟩ := hq
        rw [collarTwist_apply hinj] at hy'
        obtain rfl : y' = legSwap.1 x := congrArg Prod.snd (m.injective_inCollar hy')
        exact ⟨_, hψ⟩
      · rw [collarTwist_of_notMem_range hq] at hy'
        subst hy'
        exact ⟨t, hψ⟩

/-- **The balance law holds for cells of the circle**: on a pair of pants with a standard model
there are a clockwise half twist braiding and a positive Dehn twist which are balanced. -/
theorem IsStandardPants.exists_balanced (hs : IsStandardPants m ι) :
    ∃ (β : m ≅ (CobBicat.braiding 1).bApp (CobBicat.of circle) (CobBicat.of circle) ≫ m)
      (θ : 𝟙 (CobBicat.of circle) ≅ 𝟙 (CobBicat.of circle)),
      (BordismBicat.monoidalCells 1).IsCircleBraiding (A := CobBicat.of circle) m ι β.hom ∧
      θ.hom.IsDehnTwist ∧
      BalancedPseudomonoid.BalanceLaw (CobBicat.syllepsis 1) m β θ := by
  have hh : IsPlanarHalfTwist (-1) fun z => Surface.PlanarHalfTwist.isotopy (-1) (1, z) :=
    ⟨Surface.PlanarHalfTwist.isotopy (-1), Surface.PlanarHalfTwist.inverse (-1),
      Surface.PlanarHalfTwist.contDiff_isotopy _, Surface.PlanarHalfTwist.contDiff_inverse _,
      fun s z => ⟨Surface.PlanarHalfTwist.inverse_isotopy _ s z,
        Surface.PlanarHalfTwist.isotopy_inverse _ s z⟩,
      Surface.PlanarHalfTwist.isotopy_zero _, fun _ => rfl,
      fun s _ hz => Surface.PlanarHalfTwist.isotopy_of_le _ s hz,
      fun s _ hz => ⟨Surface.PlanarHalfTwist.isotopy_left _ s hz,
        Surface.PlanarHalfTwist.isotopy_right _ s hz⟩⟩
  obtain ⟨T, hT, hTin⟩ := hs.exists_halfTwistDiffeo hh
  obtain ⟨Gw, b, Dw, hGw, hb, hb1, hw0, hw1, hDw, hLw⟩ := hs.exists_waistTwist
  obtain ⟨Gl, a, Dl, hGl, ha, ha8, hl0, hl1, hDl, hLl⟩ := hs.exists_legsTwist
  obtain ⟨K, K', hK, hK', hinv, hK0, hK1, hfix⟩ :=
    hh.exists_balance_isotopy (by linarith) ha8 hb hGw hw0 hw1 hGl hl0 hl1
  let Cc := CobBicat.of circle
  let β : m ≅ companion legSwap ≫ m :=
    mapCyl (X := Cc.sum Cc) (Y := Cc) T ≪≫ (inUnit legSwap m).symm
  let θ : 𝟙 Cc ≅ 𝟙 Cc := mapCyl (X := Cc) (Y := Cc) Dw
  have hβ : β.hom = Class.ofDiffeo (T.trans (absorbDiffeo legSwap m).symm) :=
    (congrArg
      (fun t : companion legSwap ≫ m ≅ _ => (mapCyl (X := Cc.sum Cc) (Y := Cc) T).hom ≫ t.inv)
      (inUnit_eq_mapCyl legSwap m)).trans (mapCyl_trans_hom T (absorbDiffeo legSwap m).symm)
  refine ⟨β, θ, ?_, hDw, ?_⟩
  · exact hs.isCircleBraiding_halfTwist hh hT hTin hβ
  -- the double braiding is the square of the half twist
  obtain ⟨hsq, hfull⟩ := exists_fullTwist_hom_eq Cc
  obtain ⟨Q, hQ, hQe⟩ := exists_comp_inUnit_inv hsq (g := m) (f := m)
    (T.trans (T.relabelIn legSwap))
  have hdouble : Iso.hom (C := Cc.sum Cc ⟶ Cc)
      (BalancedPseudomonoid.doubleBraid (CobBicat.syllepsis 1) m β) =
      Class.ofDiffeo Q := by
    refine Eq.trans ?_ hQe
    refine Eq.trans ?_ (congrArg (fun t => t ≫ _) (mapCyl_trans_hom T (T.relabelIn legSwap)))
    change β.hom ≫ companion legSwap ◁ β.hom ≫ (α_ _ _ m).inv ≫
      ((CobBicat.syllepsis 1).fullTwistIso Cc Cc).hom ▷ m ≫ (λ_ m).hom = _
    rw [hfull]
    exact (double_cancel (mapCyl (X := Cc.sum Cc) (Y := Cc) T).hom (inUnit legSwap m)
      (inUnit legSwap ((relIn legSwap).obj m)) _ (companionComp legSwap legSwap).hom
      (inUnit (Tight.trans legSwap legSwap) m) (eqToHom (congrArg companion hsq)) (λ_ m).hom
      ((inUnit_natural legSwap (mapCyl (X := Cc.sum Cc) (Y := Cc) T).hom).trans
        (congrArg (fun t => _ ≫ t) (relIn_mapCyl legSwap T)))
      (companionComp_inUnit legSwap legSwap m)).trans (Category.assoc _ _ _).symm
  -- the twist of the waist
  let L := (rightUnitDiffeo m 1 one_pos).symm.trans
    ((glueDiffeo (CollarDiffeo.refl m) Dw).trans (rightUnitDiffeo m 1 one_pos))
  have hlhs : (ρ_ m).inv ≫ m ◁ θ.hom ≫ (ρ_ m).hom = Class.ofDiffeo L :=
    (congrArg (fun t => (ρ_ m).inv ≫ t ≫ (ρ_ m).hom) (mapCyl_whiskerLeft m Dw)).trans
      ((congrArg (fun t => (ρ_ m).inv ≫ t) (Class.vcomp_ofDiffeo _ _)).trans
        (Class.vcomp_ofDiffeo _ _))
  -- the twists of the legs
  let U := leftUnitDiffeo m 1 one_pos
  let E := cylinderSumIso circle circle
  let L' := U.symm.trans ((glueDiffeo (E.symm.trans ((Dl.sum Dl).trans E))
    (CollarDiffeo.refl m)).trans U)
  have hθθ : ((CobBicat.tensorAssociator 1).tensorHomIso θ θ).hom =
      Class.ofDiffeo (Dl.sum Dl) := by
    change Class.sum θ.hom θ.hom = _
    rw [show θ.hom = Class.ofDiffeo Dl from hDw.unique hDl]
    exact Class.sum_ofDiffeo Dl Dl
  have hrhs : ((λ_ m).symm ≪≫ whiskerRightIso
        ((CobBicat.tensorAssociator 1).tensorIdIso Cc Cc).symm m).hom ≫
      ((CobBicat.tensorAssociator 1).tensorHomIso θ θ).hom ▷ m ≫
      ((λ_ m).symm ≪≫ whiskerRightIso
        ((CobBicat.tensorAssociator 1).tensorIdIso Cc Cc).symm m).inv =
      Class.ofDiffeo L' := by
    rw [hθθ]
    let gE := glueDiffeo E (CollarDiffeo.refl m)
    let gE' := glueDiffeo E.symm (CollarDiffeo.refl m)
    let gD := glueDiffeo (Dl.sum Dl) (CollarDiffeo.refl m)
    have hw : ∀ {S S' : BordismB (circle.sum circle) (circle.sum circle)} (p : CollarDiffeo S S'),
        Class.hglue (Class.ofDiffeo p) (Class.id m) =
          Class.ofDiffeo (glueDiffeo p (CollarDiffeo.refl m)) := fun p =>
      (congrArg (Class.hglue (Class.ofDiffeo p)) (Class.ofDiffeo_refl m).symm).trans
        (Class.hglue_ofDiffeo _ _)
    change Class.vcomp (Class.vcomp (Class.ofDiffeo U.symm)
        (Class.hglue (CobBicat.tensorMapId Cc Cc).inv (Class.id m)))
      (Class.vcomp (Class.hglue (Class.ofDiffeo (Dl.sum Dl)) (Class.id m))
        (Class.vcomp (Class.hglue (CobBicat.tensorMapId Cc Cc).hom (Class.id m))
          (Class.ofDiffeo U))) = _
    rw [CobBicat.tensorMapId_hom, CobBicat.tensorMapId_inv]
    rw [hw, hw, hw, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo,
      Class.vcomp_ofDiffeo]
    refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => congrArg U ?_)
    change gE (gD (gE' (U.symm x))) = glueDiffeo _ (CollarDiffeo.refl m) (U.symm x)
    rcases glue_cases (cylinder (circle.sum circle)) m (U.symm x) with ⟨w, hw'⟩ | ⟨w, hw'⟩ <;>
      rw [hw']
    · simp only [gE, gD, gE', glueDiffeo_glueL]; rfl
    · simp only [gE, gD, gE', glueDiffeo_glueR]; rfl
  unfold BalancedPseudomonoid.BalanceLaw
  refine hlhs.trans (Eq.trans ?_ ((congrArg₂ (fun u v => u ≫ v) hrhs.symm hdouble.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (fun t => _ ≫ t) (Category.assoc _ _ _)))))
  refine Eq.trans ?_ (Class.vcomp_ofDiffeo L' Q).symm
  obtain ⟨ε₁, hε₁, hrad⟩ : ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      (1 + Real.arctan t / Real.pi) / 12 < a ∧ b < 1 - Real.arctan t / Real.pi := by
    have hc : Continuous fun t => Real.arctan t / Real.pi :=
      Real.continuous_arctan.div_const _
    have e1 := (((continuous_const (y := (1 : ℝ))).add hc).div_const
      12).continuousAt.eventually_lt (continuousAt_const (x := (0 : ℝ)) (y := a))
        (by simpa using ha)
    have e2 := (continuousAt_const (x := (0 : ℝ)) (y := b)).eventually_lt
      ((continuous_const (y := (1 : ℝ))).sub hc).continuousAt (by simpa using hb1)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    exact ⟨ε, hε, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
  refine hs.1.ofDiffeo_eq_of_isotopy hK hK' hinv (fun x => ?_) (fun x => ?_)
    (fun s z hz => hfix s z ?_) hε₁ (fun s t x ht => hfix s _ ?_) (fun s t w ht => hfix s _ ?_)
  · refine (congrArg ι (hQ (L' x))).trans ?_
    refine (hT (T (L' x))).trans ?_
    rw [hT, hLl]
    exact (hK0 _).symm
  · exact (hLw x).trans (hK1 _).symm
  · rw [hs.2.1, mem_ofPred_eq, not_and_or, not_and_or] at hz
    rcases hz with hz | hz | hz
    · exact Or.inl (by linarith [not_le.1 hz])
    · exact Or.inr (Or.inl (by
        rw [show z - -1 / 4 = z + 1 / 4 by ring]; linarith [not_le.1 hz]))
    · exact Or.inr (Or.inr (by linarith [not_le.1 hz]))
  all_goals
    have hr := hrad (halfLineCoord t) (by rwa [abs_of_nonneg (Manifold.halfLineCoord_nonneg t)])
  · have hrpos : 0 ≤ (1 + Real.arctan (halfLineCoord t) / Real.pi) / 12 := by
      have := div_nonneg (Real.arctan_nonneg.2 (Manifold.halfLineCoord_nonneg t)) Real.pi_pos.le
      linarith
    rcases x with w | w
    · refine Or.inr (Or.inl (le_of_eq_of_le ((congrArg (fun z => ‖z - -1 / 4‖)
        (hs.2.2.1 (t, w))).trans ?_) hr.1.le))
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      exact Real.norm_of_nonneg hrpos
    · refine Or.inr (Or.inr (le_of_eq_of_le ((congrArg (fun z => ‖z - 1 / 4‖)
        (hs.2.2.2.1 (t, w))).trans ?_) hr.1.le))
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      exact Real.norm_of_nonneg hrpos
  · refine Or.inl (le_of_le_of_eq hr.2.le ((congrArg norm (hs.2.2.2.2 (t, w))).trans ?_).symm)
    rw [norm_mul, Complex.norm_real]
    exact (congrArg (_ * ·) (Circle.norm_coe w)).trans ((mul_one _).trans
      (Real.norm_of_nonneg (show (0 : ℝ) ≤ _ from le_trans (by linarith) hr.2.le)))

end BordismB
