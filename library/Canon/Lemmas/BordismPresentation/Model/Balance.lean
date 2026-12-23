/-
Balance for arbitrary cells of the circle, and the existence of balanced cells.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.Bordism.CircleBalance
import Canon.Lemmas.Bordism.CircleCellsExist
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.BordismPresentation.Model.BalanceRadial

/-!
# The balanced cells of the circle

For one model of a pair of pants a braiding of the circle is unique: two half twists of the same
sense are joined by the isotopy which follows the first and then runs the second backwards, and
what is left is radial in the legs.  So the balance law, which holds for one braiding and one
Dehn twist, holds for all cells of the circle, and every pair of pants and every disc with
standard models have balanced cells of the circle, all of them invertible.

## Main results

* `BordismPresentation.Model.isCircleBraiding_unique`: the class of the braiding is unique.
* `BordismPresentation.Model.balanceLaw_of_isCircleCells`: the balance law for any cells of the
  circle.
* `BordismPresentation.Model.exists_isCircleCells_balanced`,
  `BordismPresentation.Model.exists_circle_balancedCells`: existence.
-/

open Set Filter CategoryTheory Bicategory
open scoped Manifold ContDiff Topology
open Manifold (halfLineCoord halfLineMk halfLineMap shrunkCollar collarTwist collarTwist_apply
  collarTwist_of_notMem_range)
open SmoothReparam (shrink)

noncomputable section

namespace BordismPresentation.Model

open BordismB BordismB.PlanarBalance BordismB.TwoBordism Oriented Oriented.CobBicat

variable {m : CobBicat.sum (CobBicat.of circle) (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ}

/-- A collar point of a leg lies in the open disc of radius `1 / 8` about a centre. -/
theorem not_offLegs_inCollar (hs : IsStandardPants m ι) (t : EuclideanHalfSpace 1)
    (y : (circle.sum circle).carrier) :
    ¬(1 / 8 ≤ ‖ι (m.inCollar (t, y)) + 1 / 4‖ ∧ 1 / 8 ≤ ‖ι (m.inCollar (t, y)) - 1 / 4‖) := by
  have hρ := legRadius_mem t
  have hv : ∀ w : Circle, ‖(((1 + Real.arctan (halfLineCoord t) / Real.pi) / 12 : ℝ) : ℂ) *
      (w : ℂ)‖ < 1 / 8 := fun w => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by change 0 ≤ (1 + Real.arctan (t.1 0) / Real.pi) / 12; linarith)]
    exact hρ.2
  rintro ⟨h1, h2⟩
  rcases y with w | w
  · rw [show ι (m.inCollar (t, Sum.inl w)) = _ from hs.2.2.1 (t, w),
      show ∀ v : ℂ, -1 / 4 + v + 1 / 4 = v from fun v => by ring] at h1
    exact absurd (hv w) (not_lt.2 h1)
  · rw [show ι (m.inCollar (t, Sum.inr w)) = _ from hs.2.2.2.1 (t, w), add_sub_cancel_left] at h2
    exact absurd (hv w) (not_lt.2 h2)

/-- A braiding of the circle is a half twist in the model, followed by the expansion of the
exchange of the legs. -/
theorem exists_eq_halfTwist_of_isCircleBraiding (hs : IsStandardPants m ι)
    {β : m ⟶ companion legSwap ≫ m}
    (hβ : (BordismBicat.monoidalCells 1).IsCircleBraiding (A := CobBicat.of circle) m ι β) :
    ∃ h : ℂ → ℂ, IsPlanarHalfTwist (-1) h ∧ ∃ T : CollarDiffeo m (BordismB.readIn m legSwap),
      (∀ x, ι (T x) = h (ι x)) ∧
        β = Class.ofDiffeo (T.trans (absorbDiffeo legSwap m).symm) := by
  obtain ⟨f, c, ψ, hfc, hψ, h, hh, hoff, hline⟩ := hβ
  obtain rfl : f = legSwap.1 := hfc.map_eq (isProduct_ofDiffeoChart legSwap.1 legSwap.2)
  obtain rfl := hfc.chart_eq (isProduct_ofDiffeoChart legSwap.1 legSwap.2)
  obtain ⟨P, hP, hβP⟩ : ∃ P : CollarDiffeo m (glue (BordismB.ofDiffeo legSwap.1 legSwap.2) m),
      (∀ x, P x = ψ x) ∧ β = Class.ofDiffeo P :=
    Class.IsMappingCylinder.exists_eq_ofDiffeo hψ
  obtain ⟨T, hT, hTin⟩ := hs.exists_halfTwistDiffeo hh
  let J := absorbDiffeo legSwap m
  have hinj := Manifold.injective_shrunkCollar m.injective_inCollar (δ := 1) one_pos
  have hL : ∀ v x, J (glueL (BordismB.ofDiffeo legSwap.1 legSwap.2) m
      ((cylinderDiffeomorph (circle.sum circle)).symm (v, x))) =
      m.inCollar (halfLineMap (shrink 1) (halfLineMk (Unoriented.BordismB.stdReparam v)),
        legSwap.1 x) := absorbDiffeo_glueL legSwap m
  have hR : ∀ q, J (glueR (BordismB.ofDiffeo legSwap.1 legSwap.2) m q) =
      collarTwist (shrunkCollar m.inCollar 1) Unoriented.BordismB.stdShift q :=
    absorbDiffeo_glueR legSwap m
  let φ := P.trans J
  let δ := φ.trans T.symm
  have hδoff : ∀ x, 1 / 8 ≤ ‖ι x + 1 / 4‖ → 1 / 8 ≤ ‖ι x - 1 / 4‖ → δ x = x := fun x h1 h2 => by
    have e : φ x = T x := by
      change J (P x) = T x
      rw [hP, hoff x (T x) h1 h2 (hT x)]
      refine (hR _).trans (collarTwist_of_notMem_range ?_ _)
      rintro ⟨⟨s, y⟩, hsy⟩
      obtain ⟨y', rfl⟩ := legSwap.1.surjective y
      have hx : x = m.inCollar (halfLineMap (shrink 1) s, y') :=
        T.toDiffeomorph.injective (hsy.symm.trans (hTin _ y').symm)
      subst hx
      exact not_offLegs_inCollar hs _ y' ⟨h1, h2⟩
    exact (congrArg T.symm e).trans (T.symm_apply_apply x)
  have hδline : ∀ t y, ∃ t', δ (m.inCollar (t, y)) = m.inCollar (t', y) := fun t y => by
    have key : ∃ t', φ (m.inCollar (t, y)) = m.inCollar (t', legSwap.1 y) := by
      change ∃ t', J (P (m.inCollar (t, y))) = _
      rcases hline t y with ⟨v, hv⟩ | ⟨t', ht'⟩
      · exact ⟨_, (congrArg J ((hP _).trans hv)).trans (hL v y)⟩
      · have e := (congrArg J ((hP _).trans ht')).trans (hR (m.inCollar (t', legSwap.1 y)))
        by_cases hq : m.inCollar (t', legSwap.1 y) ∈ range (shrunkCollar m.inCollar 1)
        · obtain ⟨⟨s, y'⟩, hsy⟩ := hq
          obtain rfl : y' = legSwap.1 y := congrArg Prod.snd (m.injective_inCollar hsy)
          rw [← hsy, collarTwist_apply hinj] at e
          exact ⟨_, e⟩
        · exact ⟨t', e.trans (collarTwist_of_notMem_range hq _)⟩
    obtain ⟨t', ht'⟩ := key
    exact ⟨t', (congrArg T.symm (ht'.trans (hTin t' y).symm)).trans (T.symm_apply_apply _)⟩
  have hid := ofDiffeo_eq_id_of_legLines hs δ hδoff hδline
  refine ⟨h, hh, T, hT, hβP.trans ?_⟩
  have e1 : P = δ.trans (T.trans J.symm) := CollarDiffeo.ext fun x => by
    change P x = J.symm (T (T.symm (J (P x))))
    rw [T.apply_symm_apply, J.symm_apply_apply]
  rw [e1]
  exact (Class.vcomp_ofDiffeo δ (T.trans J.symm)).symm.trans
    ((congrArg (Class.vcomp · (Class.ofDiffeo (T.trans J.symm))) hid).trans (Class.id_vcomp _))

/-- Two half twists of the same sense give isomorphisms with equal classes. -/
theorem ofDiffeo_halfTwist_eq (hs : IsStandardPants m ι) {h h' : ℂ → ℂ}
    (hh : IsPlanarHalfTwist (-1) h) (hh' : IsPlanarHalfTwist (-1) h')
    {T T' : CollarDiffeo m (BordismB.readIn m legSwap)} (hT : ∀ x, ι (T x) = h (ι x))
    (hT' : ∀ x, ι (T' x) = h' (ι x)) : Class.ofDiffeo T = Class.ofDiffeo T' := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hd⟩ := hh
  obtain ⟨Φ', Ψ', hΦ', hΨ', hinv', h0', h1', hfix', hd'⟩ := hh'
  let K : ℝ × ℂ → ℂ := fun p => Ψ' (p.1, Φ p)
  let K' : ℝ × ℂ → ℂ := fun p => Ψ (p.1, Φ' p)
  have hK : ContDiff ℝ ∞ K := hΨ'.comp (contDiff_fst.prodMk hΦ)
  have hK' : ContDiff ℝ ∞ K' := hΨ.comp (contDiff_fst.prodMk hΦ')
  have hKinv : ∀ s z, K' (s, K (s, z)) = z ∧ K (s, K' (s, z)) = z := fun s z => by
    simp only [K, K', (hinv' _ _).2, (hinv _ _).1, (hinv _ _).2, (hinv' _ _).1, and_self]
  have hundo : ∀ {s z z'}, Φ' (s, z) = z' → Ψ' (s, z') = z := fun {s z z'} e =>
    e ▸ (hinv' s z).1
  have key : ∀ s z, (1 / 2 ≤ ‖z‖ ∨ ‖z - -1 / 4‖ ≤ 1 / 8 ∨ ‖z - 1 / 4‖ ≤ 1 / 8) →
      K (s, z) = z := by
    rintro s z (hz | hz | hz)
    · simp only [K, hfix s z hz]
      exact hundo (hfix' s z hz)
    · obtain ⟨v, rfl⟩ : ∃ v, z = -1 / 4 + v := ⟨z - -1 / 4, by ring⟩
      rw [add_sub_cancel_left] at hz
      simp only [K, (hd s v hz).1]
      exact hundo (hd' s v hz).1
    · obtain ⟨v, rfl⟩ : ∃ v, z = 1 / 4 + v := ⟨z - 1 / 4, by ring⟩
      rw [add_sub_cancel_left] at hz
      simp only [K, (hd s v hz).2]
      exact hundo (hd' s v hz).2
  have main : Class.ofDiffeo (T.trans T'.symm) = Class.ofDiffeo (CollarDiffeo.refl m) := by
    refine hs.1.ofDiffeo_eq_of_isotopy hK hK' hKinv (fun x => ?_) (fun x => ?_)
      (fun s z hz => key s z ?_) one_pos (fun s t x _ => key s _ ?_) fun s t w _ => key s _ ?_
    · simp only [K, h0]
      exact (hundo (h0' (ι x))).symm
    · have e : h' (ι (T'.symm (T x))) = h (ι x) :=
        ((hT' _).symm.trans (congrArg ι (T'.apply_symm_apply (T x)))).trans (hT x)
      simp only [K, h1]
      exact ((hundo (s := 1) ((h1' _).trans e))).symm
    · rw [hs.2.1, mem_ofPred_eq, not_and_or, not_and_or] at hz
      rcases hz with hz | hz | hz
      · exact Or.inl (by linarith [not_le.1 hz])
      · exact Or.inr (Or.inl (by
          rw [show z - -1 / 4 = z + 1 / 4 by ring]; linarith [not_le.1 hz]))
      · exact Or.inr (Or.inr (by linarith [not_le.1 hz]))
    · rcases not_and_or.1 (not_offLegs_inCollar hs t x) with h2 | h2
      · exact Or.inr (Or.inl (by
          rw [show ι (m.inCollar (t, x)) - -1 / 4 = ι (m.inCollar (t, x)) + 1 / 4 by ring]
          exact (not_le.1 h2).le))
      · exact Or.inr (Or.inr (not_le.1 h2).le)
    · have e : ι (m.outCollar (t, w)) =
          ((1 - Real.arctan (halfLineCoord t) / Real.pi : ℝ) : ℂ) * (w : Circle).1 :=
        hs.2.2.2.2 (t, w)
      have h2 : Real.arctan (halfLineCoord t) / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]
        linarith [Real.arctan_lt_pi_div_two (halfLineCoord t)]
      left
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine le_of_le_of_eq ?_ ((congrArg (_ * ·) (Circle.norm_coe w)).trans (mul_one _)).symm
      linarith
  have e : T = (T.trans T'.symm).trans T' := CollarDiffeo.ext fun x => by
    simp only [CollarDiffeo.trans_apply, CollarDiffeo.apply_symm_apply]
  rw [e, ← Class.vcomp_ofDiffeo, main, Class.ofDiffeo_refl, Class.id_vcomp]

/-- **For one model the braiding of the circle is unique.** -/
theorem isCircleBraiding_unique (hs : IsStandardPants m ι) {β β' : m ⟶ companion legSwap ≫ m}
    (hβ : (BordismBicat.monoidalCells 1).IsCircleBraiding (A := CobBicat.of circle) m ι β)
    (hβ' : (BordismBicat.monoidalCells 1).IsCircleBraiding (A := CobBicat.of circle) m ι β') :
    β = β' := by
  obtain ⟨h, hh, T, hT, rfl⟩ := exists_eq_halfTwist_of_isCircleBraiding hs hβ
  obtain ⟨h', hh', T', hT', rfl⟩ := exists_eq_halfTwist_of_isCircleBraiding hs hβ'
  rw [← Class.vcomp_ofDiffeo, ← Class.vcomp_ofDiffeo, ofDiffeo_halfTwist_eq hs hh hh' hT hT']

/-- **The balance law holds for any braiding and any Dehn twist** of the circle. -/
theorem balanceLaw_of_isCircleBraiding (hs : IsStandardPants m ι)
    {β : m ≅ (CobBicat.braiding 1).bApp (CobBicat.of circle) (CobBicat.of circle) ≫ m}
    {θ : 𝟙 (CobBicat.of circle) ≅ 𝟙 (CobBicat.of circle)}
    (hβ : (BordismBicat.monoidalCells 1).IsCircleBraiding (A := CobBicat.of circle) m ι β.hom)
    (hθ : θ.hom.IsDehnTwist) :
    BalancedPseudomonoid.BalanceLaw (CobBicat.syllepsis 1) m β θ := by
  obtain ⟨β₀, θ₀, hβ₀, hθ₀, hb⟩ := hs.exists_balanced
  obtain rfl : β = β₀ := Iso.ext (isCircleBraiding_unique hs hβ hβ₀)
  obtain rfl : θ = θ₀ := Iso.ext (hθ.unique hθ₀)
  exact hb

section Cells

variable {A : (BordismBicat 1).carrier} {m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A}
  {ι : BordismB.carrier m → ℂ} {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A}
  {κ : BordismB.carrier u → ℂ}

/-- **The balance law holds for any cells of the circle.** -/
theorem balanceLaw_of_isCircleCells
    {α : (BordismBicat 1).monoidal.tensorHom m (𝟙 A) ≫ m ⟶
      (BordismBicat 1).monoidal.assocApp A A A ≫
      (BordismBicat 1).monoidal.tensorHom (𝟙 A) m ≫ m}
    {l : (BordismBicat 1).monoidal.tensorHom u (𝟙 A) ≫ m ⟶
      (BordismBicat 1).monoidal.tensorUnit.lApp A}
    {r : (BordismBicat 1).monoidal.tensorHom (𝟙 A) u ≫ m ⟶
      (BordismBicat 1).monoidal.tensorUnit.rApp A}
    {β : m ≅ (BordismBicat 1).symmetric.braiding.bApp A A ≫ m} {θ : 𝟙 A ≅ 𝟙 A}
    (h : (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α l r β.hom θ.hom) :
    BalancedPseudomonoid.BalanceLaw (BordismBicat 1).symmetric.syllepsis m β θ := by
  obtain ⟨⟨-, hA, m₀, ι₀, hs, hmm, hιι⟩, -, σ, δ, -, -, -, -, -, hβ, hθ⟩ := h
  obtain rfl : A = CobBicat.of circle := hA
  obtain rfl := eq_of_heq hmm
  obtain rfl := eq_of_heq hιι
  exact balanceLaw_of_isCircleBraiding hs hβ hθ

/-- The class of a mapping cylinder is invertible. -/
theorem exists_iso_of_isMappingCylinder {X Y : CobBicat 1} {f g : X ⟶ Y} {a : f ⟶ g}
    {ψ : BordismB.carrier f → BordismB.carrier g} (h : Class.IsMappingCylinder a ψ) :
    ∃ e : f ≅ g, e.hom = a := by
  obtain ⟨P, -, rfl⟩ := Class.IsMappingCylinder.exists_eq_ofDiffeo h
  exact ⟨mapCyl P, rfl⟩

/-- Every pair of pants and every disc with standard models have invertible cells of the circle
which satisfy the balance law. -/
theorem exists_isCircleCells_balanced (hm : IsPantsModel m ι) (hu : IsDiscModel u κ) :
    ∃ (α : (BordismBicat 1).monoidal.tensorHom m (𝟙 A) ≫ m ≅
        (BordismBicat 1).monoidal.assocApp A A A ≫
          (BordismBicat 1).monoidal.tensorHom (𝟙 A) m ≫ m)
      (l : (BordismBicat 1).monoidal.tensorHom u (𝟙 A) ≫ m ≅
        (BordismBicat 1).monoidal.tensorUnit.lApp A)
      (r : (BordismBicat 1).monoidal.tensorHom (𝟙 A) u ≫ m ≅
        (BordismBicat 1).monoidal.tensorUnit.rApp A)
      (β : m ≅ (BordismBicat 1).symmetric.braiding.bApp A A ≫ m) (θ : 𝟙 A ≅ 𝟙 A),
      (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α.hom l.hom r.hom β.hom θ.hom ∧
        BalancedPseudomonoid.BalanceLaw (BordismBicat 1).symmetric.syllepsis m β θ := by
  obtain ⟨hM, hA, m₀, ι₀, hs, hmm, hιι⟩ := hm
  obtain rfl : A = CobBicat.of circle := hA
  obtain rfl := eq_of_heq hmm
  obtain rfl := eq_of_heq hιι
  obtain ⟨β, θ, hβ, hθ, hb⟩ := hs.exists_balanced
  obtain ⟨α, l, r, β', -, hu', σ, δ, hσ, hδ, hα, hl, hr, -, -⟩ :=
    BordismBicat.exists_isCircleCells ⟨hM, rfl, m, ι, hs, HEq.rfl, HEq.rfl⟩ hu hθ
  obtain ⟨τ₁, τ₁', ⟨ψ₁, hψ₁, -⟩, -⟩ := id hα
  obtain ⟨α', rfl⟩ := exists_iso_of_isMappingCylinder hψ₁
  obtain ⟨τ₂, τ₂', ⟨ψ₂, hψ₂, -⟩, -⟩ := id hl
  obtain ⟨l', rfl⟩ := exists_iso_of_isMappingCylinder hψ₂
  obtain ⟨τ₃, τ₃', ⟨ψ₃, hψ₃, -⟩, -⟩ := id hr
  obtain ⟨r', rfl⟩ := exists_iso_of_isMappingCylinder hψ₃
  exact ⟨α', l', r', β, θ,
    ⟨⟨hM, rfl, m, ι, hs, HEq.rfl, HEq.rfl⟩, hu', σ, δ, hσ, hδ, hα, hl, hr, hβ, hθ⟩, hb⟩

end Cells

/-- A pair of pants and a disc with standard models on the circle exist, with balanced cells of
the circle. -/
theorem exists_circle_balancedCells :
    ∃ (A : (BordismBicat 1).carrier) (m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A)
      (ι : BordismB.carrier m → ℂ) (u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A)
      (κ : BordismB.carrier u → ℂ)
      (α : (BordismBicat 1).monoidal.tensorHom m (𝟙 A) ≫ m ≅
        (BordismBicat 1).monoidal.assocApp A A A ≫
          (BordismBicat 1).monoidal.tensorHom (𝟙 A) m ≫ m)
      (l : (BordismBicat 1).monoidal.tensorHom u (𝟙 A) ≫ m ≅
        (BordismBicat 1).monoidal.tensorUnit.lApp A)
      (r : (BordismBicat 1).monoidal.tensorHom (𝟙 A) u ≫ m ≅
        (BordismBicat 1).monoidal.tensorUnit.rApp A)
      (β : m ≅ (BordismBicat 1).symmetric.braiding.bApp A A ≫ m) (θ : 𝟙 A ≅ 𝟙 A),
      A = CobBicat.of circle ∧ IsPantsModel m ι ∧ IsDiscModel u κ ∧
        (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α.hom l.hom r.hom β.hom θ.hom ∧
        BalancedPseudomonoid.BalanceLaw (BordismBicat 1).symmetric.syllepsis m β θ := by
  obtain ⟨W, ι, hW⟩ := exists_isStandardPants
  obtain ⟨D, κ, hD⟩ := exists_isStandardDisc
  have hm : IsPantsModel W ι := ⟨rfl, rfl, W, ι, hW, HEq.rfl, HEq.rfl⟩
  have hu : IsDiscModel D κ := ⟨rfl, rfl, D, κ, hD, HEq.rfl, HEq.rfl⟩
  obtain ⟨α, l, r, β, θ, h, hb⟩ :=
    exists_isCircleCells_balanced (A := CobBicat.of circle) (m := W) (u := D) hm hu
  exact ⟨_, _, ι, _, κ, α, l, r, β, θ, rfl, hm, hu, h, hb⟩

end BordismPresentation.Model
