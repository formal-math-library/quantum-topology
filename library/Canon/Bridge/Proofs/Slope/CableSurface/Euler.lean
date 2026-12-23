import Canon.Bridge.Proofs.Slope.CableSurface.Glue
import Canon.Bridge.Proofs.Slope.CableSurface.LevelEuler
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.PartsGlue
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.TorusKnotSurface

/-!
# The Euler characteristic of a continued surface

Just inside the outer torus the level pair is radial, so the continued surface is cut there into
a copy of the line surface and a copy of the level pair, along circles.

## Main results

* `Canon.CableSurface.hasEulerChar_continued`
-/

noncomputable section

open Set Topology
open scoped Real unitInterval ContinuousMap
open Canon.ConnectedSumSurface

namespace Canon.CableSurface

variable {p : ℤ} {q : ℕ} {k : ℤ} {m : ℕ}

/-- Beyond three quarters of the radius the level pair is radial. -/
theorem mem_levelPair_iff_of_radial (hq : 2 ≤ q) {y : space p q} {z : Torus}
    (hy : 3 / 4 < ‖y.1.2‖) (h1 : y.1.1 = z.1) (h2 : y.1.2 = (‖y.1.2‖ : ℂ) * z.2) :
    y ∈ levelPair p q k m ↔ outerValue p q k m z ^ 2 = 1 := by
  have h := StraightSurface.two_le_of_radial (p := p) hq (x := y.1) hy
  rw [mem_preimage, mem_singleton_iff, levelMap_two_mul, levelMap_of_large p q _ _ y h z.2 h2, h1,
    outerValue]

/-- Beyond three quarters of the radius the cable space is the whole solid torus. -/
theorem mem_space_of_radial (hq : 2 ≤ q) {x : Circle × ℂ} (h : 3 / 4 < ‖x.2‖) (h' : ‖x.2‖ ≤ 1) :
    x ∈ space p q := by
  refine ⟨h', ?_⟩
  have h2 := StraightSurface.two_le_of_radial (p := p) hq (x := x) h
  have h3 := norm_sub_norm_le (orbitCoord p q x) 1
  rw [norm_one] at h3
  linarith

/-- The factor that moves a point outside the radius `7 / 8` to that radius or to the rim. -/
def radialFactor (ρ : ℝ) (s : I) (y : Circle × ℂ) : ℝ :=
  1 + (s : ℝ) * (ρ / max ‖y.2‖ (7 / 8) - 1)

theorem continuous_radialFactor (ρ : ℝ) :
    Continuous fun w : I × (Circle × ℂ) => radialFactor ρ w.1 w.2 := by
  unfold radialFactor
  exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
    ((continuous_const.div (by fun_prop) fun w => (lt_max_of_lt_right (by norm_num)).ne').sub
      continuous_const))

theorem radialFactor_mul {ρ : ℝ} (s : I) {y : Circle × ℂ} (h : 7 / 8 ≤ ‖y.2‖) :
    radialFactor ρ s y * ‖y.2‖ = (1 - s) * ‖y.2‖ + s * ρ := by
  rw [radialFactor, max_eq_left h]
  have : ‖y.2‖ ≠ 0 := by linarith
  field_simp
  ring

/-- A point moved along its radius stays in the level pair. -/
theorem scale_mem_levelPair (hq : 2 ≤ q) {y : space p q} (hy : y ∈ levelPair p q k m)
    (h : 3 / 4 < ‖y.1.2‖) {c : ℝ} (hc : 3 / 4 < c * ‖y.1.2‖) (hc' : c * ‖y.1.2‖ ≤ 1) :
    ∃ hs : (y.1.1, (c : ℂ) * y.1.2) ∈ space p q,
      (⟨_, hs⟩ : space p q) ∈ levelPair p q k m := by
  have hc0 : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c * ‖y.1.2‖) (norm_nonneg _)
  have hn : ‖(c : ℂ) * y.1.2‖ = c * ‖y.1.2‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  let w : {w : ℂ // w ≠ 0} := ⟨y.1.2, fun h0 => by rw [h0, norm_zero] at h; linarith⟩
  have hw : y.1.2 = (‖y.1.2‖ : ℂ) * unitDirection w := by
    show y.1.2 = (‖y.1.2‖ : ℂ) * (y.1.2 / (‖y.1.2‖ : ℂ))
    rw [mul_div_cancel₀]
    exact_mod_cast (by linarith : ‖y.1.2‖ ≠ 0)
  have hs : (y.1.1, (c : ℂ) * y.1.2) ∈ space p q :=
    mem_space_of_radial hq (hc.trans_eq hn.symm) (hn.trans_le hc')
  have h1 := (mem_levelPair_iff_of_radial (k := k) (m := m) hq (y := y)
    (z := (y.1.1, unitDirection w)) h rfl hw).1 hy
  have h2 : ((c : ℂ) * y.1.2) = (‖(c : ℂ) * y.1.2‖ : ℂ) * unitDirection w := by
    rw [hn]
    push_cast
    rw [mul_assoc, ← hw]
  exact ⟨hs, (mem_levelPair_iff_of_radial (k := k) (m := m) hq (y := ⟨_, hs⟩)
    (z := (y.1.1, unitDirection w)) (hc.trans_eq hn.symm) rfl h2).2 h1⟩

variable {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
  {τ : SolidTorus → SphereThree} (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ)) (P : LineSurface (knotExterior τ))
  (hτ : IsTube τ) (ht : ∀ z, P.torus z = hτ.isTubeFamily.boundaryTorus () z)
  (hline : ∀ z, P.torus z ∈ P.carrier ↔ outerValue p q k m z ^ 2 = 1)

include hq in
/-- The level pair shrinks onto its part inside the radius `7 / 8`. -/
theorem nonempty_homotopyEquiv_innerPair :
    Nonempty ({y : space p q | y ∈ levelPair p q k m ∧ ‖y.1.2‖ ≤ 7 / 8} ≃ₕ levelPair p q k m) := by
  have key : ∀ (s : I) (y : space p q), y ∈ levelPair p q k m →
      ∃ h : (y.1.1, (radialFactor (7 / 8) s y.1 : ℂ) * y.1.2) ∈ space p q,
        (⟨_, h⟩ : space p q) ∈ levelPair p q k m ∧
        ((s : ℝ) = 1 → ‖(radialFactor (7 / 8) s y.1 : ℂ) * y.1.2‖ ≤ 7 / 8) := by
    intro s y hy
    rcases le_total ‖y.1.2‖ (7 / 8) with h | h
    · have h1 : radialFactor (7 / 8) s y.1 = 1 := by
        rw [radialFactor, max_eq_right h]
        ring
      rw [show (y.1.1, (radialFactor (7 / 8) s y.1 : ℂ) * y.1.2) = y.1 by simp [h1]]
      exact ⟨y.2, hy, fun _ => by simpa [h1] using h⟩
    · have hm := radialFactor_mul (ρ := 7 / 8) s h
      have hb : (s : ℝ) * (7 / 8 - ‖y.1.2‖) ∈ Icc (7 / 8 - ‖y.1.2‖) 0 :=
        ⟨by nlinarith [s.2.2], mul_nonpos_of_nonneg_of_nonpos s.2.1 (by linarith)⟩
      obtain ⟨h', h''⟩ := scale_mem_levelPair (c := radialFactor (7 / 8) s y.1) hq hy (by linarith)
        (by rw [hm]; linarith [hb.1]) (by rw [hm]; linarith [hb.2, y.2.1])
      refine ⟨h', h'', fun hs => ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (pos_of_mul_pos_left (by rw [hm]; linarith [hb.1]) (norm_nonneg _)).le, hm, hs]
      linarith
  refine exists_homotopyEquiv_of_shrink (fun y hy => hy.1)
    ⟨fun w => ⟨⟨_, (key w.1 w.2.1 w.2.2).fst⟩, (key w.1 w.2.1 w.2.2).snd.1⟩, ?_⟩ ?_ ?_ ?_
  · refine ((continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))).prodMk ?_).subtype_mk _ |>.subtype_mk _
    exact (Complex.continuous_ofReal.comp ((continuous_radialFactor _).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))))).mul (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  · intro y
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    simp [radialFactor]
  · intro y
    exact ⟨(key 1 y.1 y.2).snd.1, (key 1 y.1 y.2).snd.2 rfl⟩
  · intro y hy
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    simp [radialFactor, max_eq_right hy.2]

variable (k m) in
/-- The part of the continued surface outside the radius `7 / 8`. -/
def outerPart : Set (knotExterior (cableTube τ p q (one_le_two.trans hq))) :=
  fromCompanion (one_le_two.trans hq) '' P.carrier ∪
    fromSpace hf hfτ (one_le_two.trans hq) hpq ''
      {y | y ∈ levelPair p q k m ∧ 7 / 8 ≤ ‖y.1.2‖}

include hτ ht hline in
/-- The outer part shrinks onto the line surface. -/
theorem nonempty_homotopyEquiv_outerPart :
    Nonempty (↥(fromCompanion (p := p) (q := q) (one_le_two.trans hq) '' P.carrier) ≃ₕ
      ↥(outerPart k m hf hfτ hq hpq P)) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  let gX : C(I × knotExterior τ, SphereThree) := ⟨fun w => w.2, by fun_prop⟩
  let gC : C(I × space p q, SphereThree) :=
    ⟨fun w => f (w.2.1.1, (radialFactor 1 w.1 w.2.1 : ℂ) * w.2.1.2),
      hf.continuous.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        ((Complex.continuous_ofReal.comp ((continuous_radialFactor _).comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd)))).mul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))⟩
  obtain ⟨g, hgX, hgC⟩ := exists_glue hf hfτ hq1 hpq hτ gX gC fun s z y hy => by
    show (hτ.isTubeFamily.boundaryTorus () z : SphereThree) =
      f (y.1.1, (radialFactor 1 s y.1 : ℂ) * y.1.2)
    rw [coe_boundaryTorus hτ hfτ, hy]
    simp [radialFactor, Circle.norm_coe, max_eq_left (show (7 : ℝ) / 8 ≤ 1 by norm_num)]
  have key : ∀ (s : I) (x : knotExterior (cableTube τ p q hq1)),
      x ∈ outerPart k m hf hfτ hq hpq P →
      ∃ x' : knotExterior (cableTube τ p q hq1), g (s, x) = x'.1 ∧
        x' ∈ outerPart k m hf hfτ hq hpq P ∧
        ((s : ℝ) = 1 → x' ∈ fromCompanion hq1 '' P.carrier) := by
    rintro s _ (⟨x, hx, rfl⟩ | ⟨y, ⟨hy, hyn⟩, rfl⟩)
    · exact ⟨fromCompanion hq1 x, hgX s x, Or.inl ⟨x, hx, rfl⟩, fun _ => ⟨x, hx, rfl⟩⟩
    · have hm := radialFactor_mul (ρ := 1) s hyn
      have hn1 : ‖y.1.2‖ ≤ 1 := y.2.1
      have hb : (s : ℝ) * (1 - ‖y.1.2‖) ∈ Icc 0 (1 - ‖y.1.2‖) :=
        ⟨mul_nonneg s.2.1 (by linarith), by nlinarith [s.2.2]⟩
      obtain ⟨h', h''⟩ := scale_mem_levelPair (c := radialFactor 1 s y.1) hq hy (by linarith)
        (by rw [hm]; linarith [hb.1]) (by rw [hm]; linarith [hb.2])
      have hnorm : ‖(radialFactor 1 s y.1 : ℂ) * y.1.2‖ =
          (1 - (s : ℝ)) * ‖y.1.2‖ + s * 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (pos_of_mul_pos_left (by rw [hm]; linarith [hb.1]) (norm_nonneg _)).le, hm]
      refine ⟨fromSpace hf hfτ hq1 hpq ⟨_, h'⟩, (hgC s y).trans rfl,
        Or.inr ⟨_, ⟨h'', ?_⟩, rfl⟩, fun hs => ?_⟩
      · show 7 / 8 ≤ ‖(radialFactor 1 s y.1 : ℂ) * y.1.2‖
        rw [hnorm]
        linarith [hb.1]
      · let z : Torus := (y.1.1, ⟨(radialFactor 1 s y.1 : ℂ) * y.1.2,
          mem_sphere_zero_iff_norm.2 (by rw [hnorm, hs]; ring)⟩)
        have e : fromCompanion hq1 (hτ.isTubeFamily.boundaryTorus () z) =
            fromSpace hf hfτ hq1 hpq ⟨_, h'⟩ := Subtype.ext (coe_boundaryTorus hτ hfτ z)
        exact ⟨_, (mem_carrier_iff_of_eq hf hfτ hq hpq P hτ ht hline e).2 h'', e⟩
  have hmem : ∀ w : I × outerPart k m hf hfτ hq hpq P,
      g (w.1, w.2.1) ∈ knotExterior (cableTube τ p q hq1) := fun w => by
    obtain ⟨x', hx', -⟩ := key w.1 w.2.1 w.2.2
    rw [hx']
    exact x'.2
  have hmem' : ∀ w : I × outerPart k m hf hfτ hq hpq P,
      (⟨g (w.1, w.2.1), hmem w⟩ : knotExterior (cableTube τ p q hq1)) ∈
        outerPart k m hf hfτ hq hpq P := fun w => by
    obtain ⟨x', hx', h1, -⟩ := key w.1 w.2.1 w.2.2
    rwa [show (⟨g (w.1, w.2.1), hmem w⟩ : knotExterior (cableTube τ p q hq1)) = x' from
      Subtype.ext hx']
  refine exists_homotopyEquiv_of_shrink subset_union_left
    ⟨fun w => ⟨⟨g (w.1, w.2.1), hmem w⟩, hmem' w⟩, ((g.continuous.comp (by fun_prop)).subtype_mk
      hmem).subtype_mk hmem'⟩ ?_ ?_ ?_
  · rintro ⟨_, (⟨x, hx, rfl⟩ | ⟨y, ⟨hy, hyn⟩, rfl⟩)⟩ <;> refine Subtype.ext (Subtype.ext ?_)
    · exact (hgX 0 x).trans rfl
    · refine (hgC 0 y).trans ?_
      simp [gC, radialFactor, fromSpace]
  · intro x
    obtain ⟨x', hx', -, h1⟩ := key 1 x.1 x.2
    show (⟨g (1, x.1), _⟩ : knotExterior (cableTube τ p q hq1)) ∈ _
    rw [show (⟨g (1, x.1), hmem (1, x)⟩ : knotExterior (cableTube τ p q hq1)) = x' from
      Subtype.ext hx']
    exact h1 rfl
  · rintro ⟨_, hw⟩ ⟨x, hx, rfl⟩
    exact Subtype.ext (Subtype.ext ((hgX 1 x).trans rfl))

include hτ ht hline in
/-- The continued surface has the Euler characteristic of the line surface plus that of the level
pair. -/
theorem hasEulerChar_continued (hk : k ≠ 0) (hm : 0 < m) {χ : ℤ}
    (hχ : HasEulerChar P.carrier χ) :
    HasEulerChar (continued k m hf hfτ hq hpq P) (χ + |2 * k| * (1 - q)) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  set F := continued k m hf hfτ hq hpq P
  let ι := fromSpace hf hfτ hq1 hpq
  have hι : IsEmbedding ι := isEmbedding_fromSpace hf hfτ hq1 hpq
  let Y : Set Torus := {z | outerValue p q k m z ^ 2 = 1}
  let g : ℝ → Ioo (-1 : ℝ) 1 := fun t => ⟨-(1 / 2) + (orderIsoIooNegOneOne ℝ t : ℝ) / 4, by
    constructor <;>
      linarith [(orderIsoIooNegOneOne ℝ t).2.1, (orderIsoIooNegOneOne ℝ t).2.2]⟩
  have hg : IsOpenEmbedding g := by
    refine (IsOpenEmbedding.of_comp_iff _ isOpen_Ioo.isOpenEmbedding_subtypeVal).1 ?_
    exact (((Homeomorph.mulRight₀ (4⁻¹ : ℝ) (by norm_num)).trans
      (Homeomorph.addLeft (-(1 / 2)))).isOpenEmbedding.comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
          (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding))
  have hg0 : (g 0 : ℝ) = -(1 / 2) := by
    simp [g, orderIsoIooNegOneOne, Set.codRestrict]
  have hgle : ∀ t, ((g t : ℝ) ≤ -(1 / 2) ↔ t ≤ 0) ∧ (-(1 / 2) ≤ (g t : ℝ) ↔ 0 ≤ t) := fun t => by
    have h := fun a b => (orderIsoIooNegOneOne ℝ).le_iff_le (x := a) (y := b)
    have h' : ∀ a b, (g a : ℝ) ≤ g b ↔ a ≤ b := fun a b => by
      rw [← h a b]
      show -(1 / 2) + (orderIsoIooNegOneOne ℝ a : ℝ) / 4 ≤
        -(1 / 2) + (orderIsoIooNegOneOne ℝ b : ℝ) / 4 ↔ _
      rw [← Subtype.coe_le_coe]
      constructor <;> intro <;> linarith
    exact ⟨hg0 ▸ h' t 0, hg0 ▸ h' 0 t⟩
  have hgr : ∀ t, -(3 / 4) < (g t : ℝ) ∧ (g t : ℝ) < -(1 / 4) := fun t => by
    show -(3 / 4) < -(1 / 2) + (orderIsoIooNegOneOne ℝ t : ℝ) / 4 ∧
      -(1 / 2) + (orderIsoIooNegOneOne ℝ t : ℝ) / 4 < -(1 / 4)
    constructor <;>
      linarith [(orderIsoIooNegOneOne ℝ t).2.1, (orderIsoIooNegOneOne ℝ t).2.2]
  let e₀ : Torus × ℝ → knotExterior (cableTube τ p q hq1) := fun w =>
    bicollar hf hfτ hq hpq (w.1, g w.2)
  have he₀ : IsOpenEmbedding e₀ :=
    (isOpenEmbedding_bicollar hf hfτ hq hpq).comp (IsOpenEmbedding.id.prodMap hg)
  have hnorm : ∀ w : Torus × ℝ, ‖(radialPoint (w.1, g w.2)).2‖ = 1 + (g w.2 : ℝ) / 4 := fun w =>
    norm_radialPoint _
  have hsp : ∀ w : Torus × ℝ, radialPoint (w.1, g w.2) ∈ space p q := fun w =>
    (radialPoint_mem_iff hq _).2 (by linarith [(hgr w.2).2])
  have he₀ι : ∀ w, e₀ w = ι ⟨_, hsp w⟩ := fun w => Subtype.ext rfl
  have hmemF : ∀ w, e₀ w ∈ F ↔ w.1 ∈ Y := fun w => by
    rw [he₀ι, fromSpace_mem_continued_iff hf hfτ hq hpq P hτ ht hline]
    refine mem_levelPair_iff_of_radial hq (by rw [hnorm]; linarith [(hgr w.2).1]) rfl ?_
    show (radialPoint (w.1, g w.2)).2 = (‖(radialPoint (w.1, g w.2)).2‖ : ℂ) * w.1.2
    rw [hnorm]
    rfl
  let eY : Y × ℝ ≃ₜ (e₀ ⁻¹' F) :=
    { toFun := fun w => ⟨(w.1.1, w.2), (hmemF _).2 w.1.2⟩
      invFun := fun w => (⟨w.1.1, (hmemF _).1 w.2⟩, w.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e : Y × ℝ → F := F.restrictPreimage e₀ ∘ eY
  have he : IsOpenEmbedding e := (he₀.restrictPreimage F).comp eY.isOpenEmbedding
  have hev : ∀ w : Y × ℝ, (e w).1 = ι ⟨_, hsp (w.1.1, w.2)⟩ := fun w => he₀ι (w.1.1, w.2)
  let A : Set F := {x | ∃ y : space p q, ι y = x.1 ∧ ‖y.1.2‖ ≤ 7 / 8}
  let B : Set F := {x | x.1 ∈ outerPart k m hf hfτ hq hpq P}
  have hA : IsClosed A := by
    have : IsClosed (ι '' {y | ‖y.1.2‖ ≤ 7 / 8}) :=
      ((isClosed_le (f := fun y : space p q => ‖y.1.2‖) (by fun_prop) continuous_const).isCompact.image
        hι.continuous).isClosed
    convert this.preimage (continuous_subtype_val : Continuous fun x : F => x.1) using 1
    ext x
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩
  have hB : IsClosed B := by
    refine IsClosed.preimage continuous_subtype_val (IsClosed.union ?_ ?_)
    · exact (P.isCompact_carrier.image (isEmbedding_fromCompanion _).continuous).isClosed
    · exact ((isClosed_levelPair.inter (isClosed_le (g := fun y : space p q => ‖y.1.2‖) continuous_const (by fun_prop))).isCompact.image
        hι.continuous).isClosed
  have hcover : A ∪ B = univ := eq_univ_of_forall fun x => by
    rcases x.2 with ⟨u, hu, e⟩ | ⟨y, hy, e⟩
    · exact Or.inr (Or.inl ⟨u, hu, e⟩)
    · rcases le_total ‖y.1.2‖ (7 / 8) with h | h
      exacts [Or.inl ⟨y, e, h⟩, Or.inr (Or.inr ⟨y, ⟨hy, h⟩, e⟩)]
  have hAe : ∀ w, e w ∈ A ↔ w.2 ≤ 0 := fun w => by
    rw [← (hgle w.2).1]
    refine ⟨fun ⟨y, hy, hy'⟩ => ?_, fun h => ⟨_, (hev w).symm, ?_⟩⟩
    · rw [hev] at hy
      rw [congrArg (fun v : space p q => ‖v.1.2‖) (hι.injective hy), hnorm] at hy'
      linarith
    · rw [hnorm]
      linarith
  have hBe : ∀ w, e w ∈ B ↔ 0 ≤ w.2 := fun w => by
    rw [← (hgle w.2).2]
    refine ⟨?_, fun h => Or.inr ⟨_, ⟨?_, ?_⟩, (hev w).symm⟩⟩
    · rintro (⟨u, hu, hu'⟩ | ⟨y, ⟨-, hy⟩, hy'⟩)
      · rw [hev] at hu'
        obtain ⟨z, hz, -⟩ := exists_torus_of_eq hτ hf hfτ hq1 hpq hu'
        have := (hnorm (w.1.1, w.2)).symm.trans
          ((congrArg (fun v : Circle × ℂ => ‖v.2‖) hz).trans (Circle.norm_coe _))
        linarith [(hgr w.2).2]
      · rw [hev] at hy'
        rw [congrArg (fun v : space p q => ‖v.1.2‖) (hι.injective hy'), hnorm] at hy
        linarith
    · refine (fromSpace_mem_continued_iff hf hfτ hq hpq P hτ ht hline _).1 ?_
      have := (e w).2
      rwa [hev w] at this
    · rw [hnorm]
      linarith
  have hAB : A ∩ B ⊆ range e := by
    rintro x ⟨⟨y, hy, hy'⟩, (⟨u, hu, hu'⟩ | ⟨y', ⟨hy'', hy7⟩, hy'''⟩)⟩
    · obtain ⟨z, hz, -⟩ := exists_torus_of_eq hτ hf hfτ hq1 hpq (hu'.trans hy.symm)
      rw [hz, Circle.norm_coe] at hy'
      norm_num at hy'
    · obtain rfl : y' = y := hι.injective (hy'''.trans hy.symm)
      have hn : ‖y'.1.2‖ = 7 / 8 := le_antisymm hy' hy7
      let z : Torus := (y'.1.1, unitDirection ⟨y'.1.2, fun h => by
        rw [h, norm_zero] at hn; norm_num at hn⟩)
      have hyz : y'.1.2 = (‖y'.1.2‖ : ℂ) * z.2 := by
        show y'.1.2 = (‖y'.1.2‖ : ℂ) * (y'.1.2 / (‖y'.1.2‖ : ℂ))
        rw [mul_div_cancel₀]
        rw [hn]
        norm_num
      refine ⟨(⟨z, (mem_levelPair_iff_of_radial hq (by rw [hn]; norm_num) rfl hyz).1 hy''⟩, 0),
        Subtype.ext ((hev _).trans ?_)⟩
      rw [← hy]
      refine congrArg ι (Subtype.ext (Prod.ext rfl ?_))
      show ((1 + (g 0 : ℝ) / 4 : ℝ) : ℂ) * z.2 = y'.1.2
      conv_rhs => rw [hyz, hn]
      rw [hg0]
      norm_num
  have hYc : HasEulerChar Y 0 := by
    set d := Int.gcd (k - p * m) ((q : ℤ) * m)
    have hd : 0 < d := Int.gcd_pos_of_ne_zero_right _ (by positivity)
    obtain ⟨a, ha⟩ : (d : ℤ) ∣ k - p * m := Int.gcd_dvd_left _ _
    obtain ⟨b, hb⟩ : (d : ℤ) ∣ (q : ℤ) * m := Int.gcd_dvd_right _ _
    have hab : IsCoprime a b := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h : Int.gcd ((d : ℤ) * a) ((d : ℤ) * b) = d := by rw [← ha, ← hb]
      rw [Int.gcd_mul_left, Int.natAbs_natCast] at h
      exact Nat.eq_of_mul_eq_mul_left hd (h.trans (mul_one d).symm)
    obtain ⟨φ⟩ := TorusLineFamily.exists_homeomorph (g := 2 * d) (v := 1) hab
    obtain ⟨r⟩ := TorusLineFamily.exists_roots_equiv (g := 2 * d) (by omega) 1
    have : Finite {x : Circle // x ^ (2 * d) = 1} := Finite.of_equiv _ r
    have h := (hasEulerChar_circle.prod_finite {x : Circle // x ^ (2 * d) = 1}).of_homeomorph
      ((Homeomorph.prodComm _ _).trans φ.symm)
    rw [mul_zero] at h
    refine h.of_homeomorph (Homeomorph.setCongr ?_)
    ext z
    simp only [TorusLineFamily.level, Y, outerValue, mem_ofPred_eq]
    rw [mul_pow, ← zpow_natCast (z.1 ^ _), ← zpow_natCast (z.2 ^ _), ← zpow_mul, ← zpow_mul,
      ha, hb]
    push_cast
    ring_nf
  have ha' : HasEulerChar A (|2 * k| * (1 - q)) := by
    obtain ⟨E⟩ := nonempty_homotopyEquiv_innerPair (p := p) (k := k) (m := m) hq
    have hL := hasEulerChar_levelMap (p := p) hq1 (mul_ne_zero two_ne_zero hk)
      (show 0 < 2 * m by omega) 1
    refine (hL.of_homotopyEquiv E.symm).of_homeomorph
      ((hι.homeomorphImage _).trans ?_)
    refine (subsetHomeomorph (show ι '' {y | y ∈ levelPair p q k m ∧ ‖y.1.2‖ ≤ 7 / 8} ⊆ F from
      image_subset_iff.2 fun y hy => Or.inr ⟨y, hy.1, rfl⟩)).trans (Homeomorph.setCongr ?_)
    ext x
    exact ⟨fun ⟨y, ⟨_, h⟩, he'⟩ => ⟨y, he', h⟩, fun ⟨y, he', h⟩ =>
      ⟨y, ⟨(fromSpace_mem_continued_iff hf hfτ hq hpq P hτ ht hline y).1 ((he'.symm ▸ x.2 : ι y ∈ F)), h⟩, he'⟩⟩
  have hb' : HasEulerChar B χ := by
    obtain ⟨E⟩ := nonempty_homotopyEquiv_outerPart hf hfτ hq hpq P hτ ht hline
    refine ((hχ.of_homeomorph ((isEmbedding_fromCompanion hq1).homeomorphImage _)).of_homotopyEquiv
      E).of_homeomorph ((subsetHomeomorph ?_).trans (Homeomorph.setCongr rfl))
    exact union_subset_union_right _ (image_mono fun y hy => hy.1)
  have h := HasEulerChar.of_seam hA hB hcover he hAe hBe hAB ha' hb' hYc
  rwa [sub_zero, add_comm] at h

end Canon.CableSurface

end
