/-
The cubes of the drawings of a tangle diagram.
-/
import Canon.BarNatan.Bracket.DiskBracket
import Canon.Lemmas.BarNatan.ArcPicture.CollaredPicture
import Canon.Lemmas.BarNatan.ArcPicture.Turned
import Canon.Lemmas.BarNatan.CubeMatrix
import Canon.Lemmas.BarNatan.DiskCob3.PictureIsotopy
import Canon.Lemmas.BarNatan.PlanarArcDiagram

/-!
# The cubes of the drawings of a tangle diagram

## Main results

* `BarNatan.PlanarArcDiagram.nonempty_drawing`: every planar arc diagram can be drawn.
* `BarNatan.PlanarArcDiagram.Drawing.nonempty_cobOp_iso`: two drawings of a planar arc diagram have
  isomorphic operations on smoothings and cobordisms.
* `BarNatan.TangleDiagram.Drawing.exists_iso_of_iso`: two drawings of a tangle diagram, for any
  numberings of its crossings and of their darts, have isomorphic cubes.
-/

open Set CategoryTheory

noncomputable section

namespace BarNatan

namespace DiskCob3

variable {B : Set ℂ}

theorem eq_of_curve_eq {S S' : DiskCob3 B} (h : S.curve = S'.curve) : S = S' := by
  cases S
  cases S'
  obtain rfl : _ = _ := h
  rfl

theorem homMk_comp_eqToHom {S S' T T' : DiskCob3 B} (hS : S = T) (hS' : S' = T')
    {C C' : Set (ℂ × ℝ)} (h : C' = C) (hC : IsCobordism S S' C) (hC' : IsCobordism T T' C') :
    homMk C hC ≫ eqToHom hS' = eqToHom hS ≫ homMk C' hC' := by
  subst hS hS' h
  simp

theorem quarter_sq_mul (r : Fin 4) (w : ℂ) :
    ((quarter r * w) ^ 2).re = (-1) ^ (r : ℕ) * (w ^ 2).re := by
  have h : (quarter r : ℂ) ^ 2 = ((-1) ^ (r : ℕ) : ℝ) := by
    rw [quarter, Circle.coe_exp, ← Complex.exp_nat_mul]
    push_cast
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-(r : ℕ), by push_cast; ring⟩
  rw [mul_pow, h, Complex.re_ofReal_mul]

theorem crossingFun_quarter_mul (r : Fin 4) (c : ℝ) (w : ℂ) :
    crossingFun c (quarter r * w) = (-1) ^ (r : ℕ) * crossingFun ((-1) ^ (r : ℕ) * c) w := by
  have h : ((-1 : ℝ) ^ (r : ℕ)) * (-1) ^ (r : ℕ) = 1 := by
    rw [← mul_pow]
    simp
  rw [crossingFun, crossingFun, quarter_sq_mul, norm_mul, Circle.norm_coe, one_mul, mul_sub,
    ← mul_assoc, ← mul_assoc, h, one_mul]

theorem crossingLevel_bne (r : Fin 4) (o b : Bool) :
    crossingLevel (o != decide (r = 1 ∨ r = 3)) b = (-1) ^ (r : ℕ) * crossingLevel o b := by
  have h₁ : ∀ r : Fin 4, r = 1 ∨ r = 3 → (r : ℕ) = 1 ∨ (r : ℕ) = 3 := by decide
  have h₀ : ∀ r : Fin 4, ¬(r = 1 ∨ r = 3) → (r : ℕ) = 0 ∨ (r : ℕ) = 2 := by decide
  by_cases hr : r = 1 ∨ r = 3
  · rcases h₁ r hr with h | h <;> cases o <;> cases b <;> norm_num [crossingLevel, hr, h]
  · rcases h₀ r hr with h | h <;> cases o <;> cases b <;> norm_num [crossingLevel, hr, h]

/-- A quarter turn of a crossing exchanges its strands. -/
theorem quarter_mul_mem_crossing (r : Fin 4) (o b : Bool) (w : ℂ) :
    quarter r * w ∈ (crossing o b).curve ↔
      w ∈ (crossing (o != decide (r = 1 ∨ r = 3)) b).curve := by
  change ‖quarter r * w‖ ≤ 1 ∧ crossingFun _ _ = 0 ↔ ‖w‖ ≤ 1 ∧ crossingFun _ _ = 0
  rw [crossingFun_quarter_mul, crossingLevel_bne, norm_mul, Circle.norm_coe, one_mul,
    mul_eq_zero_iff_left (pow_ne_zero _ (by norm_num))]

theorem ramp_mul (c a b t : ℝ) : ramp (c * a) (c * b) t = c * ramp a b t := by
  unfold ramp
  ring

/-- A quarter turn of a crossing exchanges its strands also in the cobordisms between its
smoothings. -/
theorem quarter_mul_mem_saddle (r : Fin 4) (o b b' : Bool) (w : ℂ) (t : ℝ) :
    crossingFun (ramp (crossingLevel o b') (crossingLevel o b) t) (quarter r * w) = 0 ↔
      crossingFun (ramp (crossingLevel (o != decide (r = 1 ∨ r = 3)) b')
        (crossingLevel (o != decide (r = 1 ∨ r = 3)) b) t) w = 0 := by
  rw [crossingFun_quarter_mul, crossingLevel_bne, crossingLevel_bne, ramp_mul,
    mul_eq_zero_iff_left (pow_ne_zero _ (by norm_num))]

end DiskCob3

namespace ArcPicture

variable {n n' k : ℕ} {P : ArcPicture (Fin n) (fun _ => 4) k} (hP : P.IsCollared)
  (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)

/-- A picture with turned holes makes the same curve of turned curves. -/
theorem actCurve_turned {S : Fin n → Set ℂ} {S' : Fin n' → Set ℂ}
    (h : ∀ (c) (w : ℂ), quarter (r c) * w ∈ S c ↔ w ∈ S' (e c)) :
    (turned hP e r).actCurve S' = P.actCurve S := by
  rw [actCurve, actCurve, ← e.surjective.iUnion_comp]
  refine congrArg (_ ∪ ·) (iUnion_congr fun c => ?_)
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨quarter (r c) * w, (h c w).2 hw, (coord_turned hP e r c w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' : (quarter (r c) : ℂ) * ((quarter (r c) : ℂ)⁻¹ * w) = w :=
      mul_inv_cancel_left₀ (Circle.coe_ne_zero _) w
    refine ⟨(quarter (r c) : ℂ)⁻¹ * w, (h c _).1 (by rwa [hw']), ?_⟩
    rw [coord_turned, hw']

/-- A picture with turned holes makes the same surface of turned surfaces. -/
theorem actSurface_turned {C : Fin n → Set (ℂ × ℝ)} {C' : Fin n' → Set (ℂ × ℝ)}
    (hC : ∀ c, C c ⊆ CylinderCobordism.solidCylinder)
    (hC' : ∀ c, C' c ⊆ CylinderCobordism.solidCylinder)
    (h : ∀ (c) (w : ℂ) (t : ℝ), (quarter (r c) * w, t) ∈ C c ↔ (w, t) ∈ C' (e c)) :
    (turned hP e r).actSurface C' = P.actSurface C := by
  ext ⟨z, t⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [mem_actSurface ht, mem_actSurface ht,
      actCurve_turned hP e r (S := fun c => {w | (w, t) ∈ C c}) (S' := fun c => {w | (w, t) ∈ C' c})
        fun c w => h c w t]
  · exact iff_of_false (fun h' => ht (actSurface_subset hC' h').2)
      fun h' => ht (actSurface_subset hC h').2

end ArcPicture

section Drawing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {D : PlanarArcDiagram ι ks k}

/-- Every planar arc diagram has a drawing. -/
theorem PlanarArcDiagram.nonempty_drawing (D : PlanarArcDiagram ι ks k) : Nonempty D.Drawing := by
  obtain ⟨c, rfl⟩ := Quot.exists_rep D
  obtain ⟨P, hP, hP'⟩ := ArcPicture.exists_isRecord_isCollared c
  exact ⟨⟨P, hP', c, rfl, hP⟩⟩

/-- The operations of two drawings of a planar arc diagram are isomorphic. -/
theorem PlanarArcDiagram.Drawing.nonempty_cobOp_iso (P P' : D.Drawing) :
    Nonempty (P.cobOp ≅ P'.cobOp) := by
  obtain ⟨c, hc, h⟩ := P.exists_isRecord
  obtain ⟨c', hc', h'⟩ := P'.exists_isRecord
  exact P.isCollared.nonempty_act_iso P'.isCollared h
    (h'.of_iso (PlanarArcDiagram.mk_eq_mk_iff.1 (hc'.trans hc.symm)))

end Drawing

namespace TangleDiagram.Drawing

variable {k : ℕ} {T T' : TangleDiagram k}

/-- Two drawings of a tangle diagram have isomorphic cubes. -/
theorem exists_iso (P P' : T.Drawing) : ∃ θ : ∀ s, P.smoothing s ≅ P'.smoothing s,
    ∀ s s', P.cubeCob s s' ≫ (θ s').hom = (θ s).hom ≫ P'.cubeCob s s' :=
  let ⟨α⟩ := P.nonempty_cobOp_iso P'
  ⟨fun _ => α.app _, fun _ _ => α.hom.naturality _⟩

/-- The cobordism between two smoothings of a drawn tangle diagram, as a surface. -/
theorem cubeCob_eq (P : T.Drawing) (s s' : T.State) :
    P.cubeCob s s' = DiskCob3.homMk _ (ArcPicture.isCobordism_actSurface P.isCollared fun c =>
      DiskCob3.isCobordism_crossing (T.oddOver c) (s c) (s' c)) :=
  ArcPicture.placeMap_homMk P.isCollared fun c =>
    DiskCob3.isCobordism_crossing (T.oddOver c) (s c) (s' c)

theorem isRecord (P : T.Drawing) : P.toArcPicture.IsRecord T.outside := by
  obtain ⟨c, hc, h⟩ := P.exists_isRecord
  exact h.of_iso (PlanarArcDiagram.mk_eq_mk_iff.1 hc)

/-- Drawings of two records of a tangle diagram have isomorphic cubes. -/
theorem exists_iso_of_iso (h : T.Iso T') (P : T.Drawing) (P' : T'.Drawing) :
    ∃ (e : T.Crossing ≃ T'.Crossing) (θ : ∀ s, P.smoothing s ≅ P'.smoothing (cubeReindex e s)),
      ∀ s s', (θ s).hom ≫ P'.cubeCob (cubeReindex e s) (cubeReindex e s') =
        P.cubeCob s s' ≫ (θ s').hom := by
  obtain ⟨e, r, eL, eR, hpair, hodd, hregion, hbase, hsides⟩ := h
  let P₁ : T'.Drawing := ⟨ArcPicture.turned P.isCollared e r,
    ArcPicture.isCollared_turned P.isCollared e r, T'.outside, rfl,
    ArcPicture.isRecord_turned P.isCollared e r P.isRecord eL eR hpair hregion hbase hsides⟩
  obtain ⟨θ, hθ⟩ := P₁.exists_iso P'
  have h₁ : ∀ s, P.smoothing s = P₁.smoothing (cubeReindex e s) := fun s =>
    DiskCob3.eq_of_curve_eq (ArcPicture.actCurve_turned P.isCollared e r fun c w => by
      beta_reduce
      rw [DiskCob3.quarter_mul_mem_crossing, hodd, cubeReindex_apply]).symm
  have h₂ : ∀ s s', P.cubeCob s s' ≫ eqToHom (h₁ s') =
      eqToHom (h₁ s) ≫ P₁.cubeCob (cubeReindex e s) (cubeReindex e s') := fun s s' => by
    have h₃ := ArcPicture.actSurface_turned P.isCollared e r
      (fun c => (DiskCob3.isCobordism_crossing (T.oddOver c) (s c) (s' c)).subset_solidCylinder)
      (fun c => (DiskCob3.isCobordism_crossing (T'.oddOver c) (cubeReindex e s c)
        (cubeReindex e s' c)).subset_solidCylinder) fun c w t => by
      rw [hodd, cubeReindex_apply, cubeReindex_apply]
      refine and_congr ?_ (DiskCob3.quarter_mul_mem_saddle (r c) _ _ _ w t)
      rw [EmbeddedCob3.mem_solidCylinder, EmbeddedCob3.mem_solidCylinder, norm_mul,
        Circle.norm_coe, one_mul]
    rw [cubeCob_eq, cubeCob_eq]
    exact DiskCob3.homMk_comp_eqToHom (h₁ s) (h₁ s') h₃ _ _
  refine ⟨e, fun s => eqToIso (h₁ s) ≪≫ θ _, fun s s' => ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← hθ, eqToIso.hom, eqToIso.hom,
    ← Category.assoc, ← h₂, Category.assoc]

end TangleDiagram.Drawing

end BarNatan
