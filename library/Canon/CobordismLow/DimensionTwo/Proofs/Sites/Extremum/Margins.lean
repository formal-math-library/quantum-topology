import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Coordinates
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Rescale
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Marks

/-!
# The margins of the families with an extremum

In the coordinates about the centre the last time is a family of functions with a critical point
at the origin, on the domain of the points over the plane.  The margin of a family is a scale
allowed for it, with the width of the span of the last time on the side of the sign as bound.  At a
margin the last time extends from the disc to a function with a definite second derivative, which
on the circle exceeds the cube of the margin times the width: the member squeezed by that cube is
inside the disc.

## Main definitions

* `CobordismLow.Sites.timeAt`, `CobordismLow.Sites.outerWidth`.
* `CobordismLow.Sites.extremumMargins`: the margins.
* `CobordismLow.Sites.heightAt`: the extension of the last time at a margin.

## Main results

* `CobordismLow.Sites.IsExtremum.isCriticalFamily_timeAt`.
* `CobordismLow.Sites.AllowsMargin.norm_lt`: small heights are in the disc.
-/

open CategoryTheory Opposite Set Filter Function Metric Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType fderiv_fderiv_comp_of_fderiv_eq_zero)
open CobordismLow.Opens (fieldBord)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

section Congr

variable {P P' : Type*} {ε : ℝ} {f : (Fin 2 → ℝ) × P → ℝ}
  {g : (Fin 2 → ℝ) × P' → ℝ} {p : P} {p' : P'} (he : ∀ y, g (y, p') = f (y, p))
include he

/-- The blended functions at a parameter depend only on the function there. -/
theorem blendScale_congr (w : Fin 2 → ℝ) (r : ℝ) :
    blendScale g (w, p', r) = blendScale f (w, p, r) := by
  have h : ∀ y, fibreDeriv (fibreDeriv g) (y, p') = fibreDeriv (fibreDeriv f) (y, p) := fun y ↦
    congrArg (fun φ ↦ fderiv ℝ (fderiv ℝ φ) y) (funext he)
  simp [blendScale, DimensionTwo.zoom, h]

/-- The extensions at a parameter depend only on the function and the scale there. -/
theorem scaleExtension_congr {ρ : P → ℝ} {ρ' : P' → ℝ} (hρ : ρ' p' = ρ p) (y : Fin 2 → ℝ) :
    scaleExtension g ρ' (y, p') = scaleExtension f ρ (y, p) := by
  simp only [scaleExtension, hρ, blendScale_congr he]

/-- The allowed scales at a parameter depend only on the function, domain and bound there. -/
theorem allowsScale_congr {D : Set ((Fin 2 → ℝ) × P)} {D' : Set ((Fin 2 → ℝ) × P')} {S : P → ℝ}
    {S' : P' → ℝ} (hD : ∀ y, (y, p') ∈ D' ↔ (y, p) ∈ D) (hS : S' p' = S p) (ρ : ℝ) :
    AllowsScale ε g D' S' p' ρ ↔ AllowsScale ε f D S p ρ := by
  have hH : ∀ w r, fibreDeriv (fibreDeriv (blendScale g)) (w, p', r) =
      fibreDeriv (fibreDeriv (blendScale f)) (w, p, r) := fun w r ↦
    congrArg (fun φ ↦ fderiv ℝ (fderiv ℝ φ) w) (funext fun z ↦ blendScale_congr he z r)
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun r ↦ forall_congr' fun _ ↦ ?_))
  refine ⟨fun h ↦ ⟨fun w hw ↦ (hD _).1 (h.mem w hw), fun w v hv ↦ hH w r ▸ h.definite w v hv,
    fun w hw ↦ ?_⟩, fun h ↦ ⟨fun w hw ↦ (hD _).2 (h.mem w hw),
      fun w v hv ↦ (hH w r).symm ▸ h.definite w v hv, fun w hw ↦ ?_⟩⟩
  · rw [← hS, ← blendScale_congr he]
    exact h.lt w hw
  · rw [hS, blendScale_congr he]
    exact h.lt w hw

end Congr

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}
  (σ : StructuredFamily (fieldStructure labelType) m k a)

/-- The last time at a point over the plane, less that at the centre. -/
def timeAt (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) : ℝ :=
  (coordPoint σ q).2 1 - (centre σ q.2).2 1

/-- The width of the span of the last time on the side of a sign of the centre. -/
def outerWidth (ε : ℝ) (s : Canon.TopologicalSimplex a.len) : ℝ :=
  ε * ((if ε = 1 then (σ.family.intervals 1).hi (Fin.last _) s
    else (σ.family.intervals 1).lo 0 s) - (centre σ s).2 1)

/-- A margin at a parameter. -/
abbrev AllowsMargin (ε : ℝ) (s : Canon.TopologicalSimplex a.len) (ρ : ℝ) : Prop :=
  AllowsScale ε (timeAt σ) (coordDomain σ) (outerWidth σ ε) s ρ

/-- The extension of the last time from the disc of the margin. -/
def heightAt (ρ : Canon.TopologicalSimplex a.len → ℝ) :
    (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ :=
  scaleExtension (timeAt σ) ρ

variable {σ} {ε : ℝ}

/-- The width moves continuously. -/
theorem IsExtremum.continuous_outerWidth (hσ : IsExtremum σ ε) :
    Continuous (outerWidth σ ε) := by
  refine continuous_const.mul (Continuous.sub ?_
    ((continuous_apply 1).comp hσ.continuous_centre.snd))
  split_ifs
  · exact (σ.family.intervals 1).continuous_hi _
  · exact (σ.family.intervals 1).continuous_lo _

/-- The width is positive. -/
theorem IsExtremum.outerWidth_pos (hσ : IsExtremum σ ε) (hε : ε = 1 ∨ ε = -1)
    (s : Canon.TopologicalSimplex a.len) : 0 < outerWidth σ ε s := by
  have hb := σ.family.isBordismFamily_total.mem_box _ (hσ.isCentre_centre s).1 1
  rcases hε with rfl | rfl
  · simp only [outerWidth, if_true, one_mul, sub_pos]
    exact hb.2
  · have h₁ : (σ.family.intervals 1).lo 0 s < (centre σ s).2 1 := hb.1
    rw [outerWidth, if_neg (by norm_num)]
    linarith

/-- The last time over the plane is a family with a nondegenerate critical point at the origin. -/
theorem IsExtremum.isCriticalFamily_timeAt (hσ : IsExtremum σ ε) :
    IsCriticalFamily ε (timeAt σ) (coordDomain σ) := by
  have hzero : ∀ s, timeAt σ ((0 : Fin 2 → ℝ), s) = 0 := fun s ↦ by
    simp [timeAt, hσ.coordPoint_zero]
  have hsm : IsSmoothAlongFibres (timeAt σ) (coordDomain σ) :=
    IsSmoothAlongFibres.comp_contDiff
      (g := fun z : ((Fin (coordBound σ) → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ z.1.2 1 - z.2)
      (((contDiff_apply ℝ ℝ 1).comp (contDiff_snd.comp contDiff_fst)).sub contDiff_snd)
      (hσ.isSmoothAlongFibres_coordPoint.prodMk
        (IsSmoothAlongFibres.of_contDiff_param (g := fun z : (Fin 2 → ℝ) × ℝ ↦ z.2) contDiff_snd
          ((continuous_apply 1).comp hσ.continuous_centre.snd) (coordDomain σ)))
      hσ.isOpen_coordDomain
  obtain ⟨N, dom, φ, F, h, hF, hsign, ht⟩ := hσ.form
  have key : ∀ s, fibreDeriv (timeAt σ) (0, s) = 0 ∧
      ∀ v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv (timeAt σ)) (0, s) v v := fun s ↦ by
    obtain ⟨V, θ, hV, hqV, hθ, hall⟩ := hσ.exists_local_inverse h (hσ.zero_mem_coordDomain s)
    obtain ⟨-, hd, hpt, hinj⟩ := hall _ hqV
    have hcrit : fibreDeriv F (θ (0, s), s) = 0 := (isCentre_iff h hF ht hd).1 (by
      rw [hpt, hσ.coordPoint_zero]
      exact hσ.isCentre_centre s)
    set G : (Fin 2 → ℝ) → ℝ := fun x ↦ F (x, s)
    set ψ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ θ (y, s)
    have he : (fun y ↦ timeAt σ (y, s)) =ᶠ[𝓝 0] fun y ↦ G (ψ y) - (centre σ s).2 1 := by
      filter_upwards [(hV.preimage (Continuous.prodMk_left s)).mem_nhds hqV] with y hy
      obtain ⟨-, hyd, hype, -⟩ := hall _ hy
      show (coordPoint σ (y, s)).2 1 - _ = F (θ (y, s), s) - _
      rw [← hype, ← ht _ hyd]
      rfl
    have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    have hG : ContDiffAt ℝ 3 G (ψ 0) := (hF.1 (ψ 0, s) trivial).of_le h3
    have hψ : ContDiffAt ℝ 3 ψ 0 := (hθ.1 ((0 : Fin 2 → ℝ), s) hqV).of_le h3
    have hG' : fderiv ℝ G (ψ 0) = 0 := hcrit
    have h₁ : fderiv ℝ (fun y ↦ G (ψ y) - (centre σ s).2 1) =
        fderiv ℝ (G ∘ ψ) := funext fun y ↦ fderiv_sub_const _
    refine ⟨?_, fun v hv ↦ ?_⟩
    · show fderiv ℝ (fun y ↦ timeAt σ (y, s)) 0 = 0
      rw [he.fderiv_eq, h₁, fderiv_comp 0 (hG.differentiableAt (by simp))
        (hψ.differentiableAt (by simp)), hG', ContinuousLinearMap.zero_comp]
    · show 0 < ε * fderiv ℝ (fderiv ℝ fun y ↦ timeAt σ (y, s)) 0 v v
      rw [he.fderiv.fderiv_eq, h₁, fderiv_fderiv_comp_of_fderiv_eq_zero hG hψ hG']
      exact hsign (ψ 0, s) _ fun e ↦ hv (hinj (by rw [map_zero]; exact e))
  exact
    { isOpen := hσ.isOpen_coordDomain
      star := fun q hq u hu ↦
        smul_mem_coordDomain hq (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)
      zero_mem := hσ.zero_mem_coordDomain
      smooth := hsm
      apply_zero := hzero
      critical := fun s ↦ (key s).1
      definite := fun s ↦ (key s).2 }

variable {ρ : Canon.TopologicalSimplex a.len → ℝ}
  (hσ : IsExtremum σ ε) (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
include hσ hρ

/-- Where the height is at most the cube of the margin times the width, the point is in the open
disc of the margin. -/
theorem AllowsMargin.norm_lt {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hc : Continuous ρ) (hq : ε * heightAt σ ρ q ≤ ρ q.2 ^ 3 * outerWidth σ ε q.2) :
    ‖q.1‖ < ρ q.2 := by
  obtain ⟨y, s⟩ := q
  have hf := hσ.isCriticalFamily_timeAt
  have hpos := (hρ s).1
  by_contra hle
  have hle : ρ s ≤ ‖y‖ := not_lt.1 hle
  have hy : (0 : ℝ) < ‖y‖ := hpos.trans_le hle
  set z : Fin 2 → ℝ := (ρ s / ‖y‖) • y
  have hz : ‖z‖ = ρ s := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hpos hy).le, div_mul_cancel₀ _ hy.ne']
  have hmono := extremum_radial (ε := ε) (hf.isSmoothAlongFibres_scaleExtension hρ hc)
    (fun q v hv ↦ hf.scaleExtension_definite hρ q hv) (hf.scaleExtension_zero hρ s).2.1
    (u := y) (norm_pos_iff.1 hy)
  have h₁ : ε * heightAt σ ρ (z, s) ≤ ε * heightAt σ ρ (y, s) := by
    have := hmono.monotoneOn (mem_Ici.2 (div_pos hpos hy).le) (mem_Ici.2 zero_le_one)
      ((div_le_one hy).2 hle)
    simp only [sub_zero, zero_add, one_smul] at this
    exact this
  exact absurd ((lt_scaleExtension hρ hz).trans_le h₁) (not_lt.2 hq)

end CobordismLow.Sites

namespace CobordismLow.Sites

variable {ε : ℝ} {C : Set (ℝ × ℝ)} {d : Local.Index 2}
  {β : Fin (Bridge.toCanonGamma.obj d.1).card} {θ : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2}

/-- The member of a simplex. -/
abbrev memberOf {L : SimplexCategoryᵒᵖ}
    (x : (extremumPart ε C d β θ : SSet.{0}).obj L) :
    StructuredFamily (fieldStructure labelType) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop :=
  x.1

/-- The members of a face are those of the simplex, with the same centres, coordinates and
width. -/
theorem memberOf_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (x : (extremumPart ε C d β θ : SSet.{0}).obj L) (s : Canon.TopologicalSimplex L'.unop.len) :
    centre (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) s =
        centre (memberOf x) (Canon.TopologicalSimplex.map f.unop s) ∧
      (∀ y, coordPoint (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) (y, s) =
        coordPoint (memberOf x) (y, Canon.TopologicalSimplex.map f.unop s)) ∧
      (∀ y, (y, s) ∈ coordDomain (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) ↔
        (y, Canon.TopologicalSimplex.map f.unop s) ∈ coordDomain (memberOf x)) ∧
      outerWidth (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) ε s =
        outerWidth (memberOf x) ε (Canon.TopologicalSimplex.map f.unop s) := by
  set σ := memberOf x
  set τ := σ.reindex some (fun _ ↦ OrderHom.id) f.unop
  obtain ⟨hτ, hc⟩ := IsExtremumAt.map x.2 f.unop
  have hp : Stage.IsPiece 0 σ τ (Canon.TopologicalSimplex.map f.unop) :=
    Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f.unop
  have hall : ∀ e, (e, Canon.TopologicalSimplex.map f.unop s) ∈ σ.family.total →
      (e, s) ∈ τ.family.total := fun e he ↦ by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 he
    exact τ.family.mem_total_of_mem_part ((σ.family.mem_reindex_part (fun _ ↦ OrderHom.id)
      f.unop).2 ⟨(σ.family.isBordismFamily γ).mem_box _ hγ, hγ⟩)
  refine ⟨hc s, fun y ↦ x.2.isExtremum.coordPoint_piece hp hτ.isExtremum (hc s) hall y,
    fun y ↦ x.2.isExtremum.mem_coordDomain_piece_iff hp hτ.isExtremum (hc s) hall y, ?_⟩
  show ε * (_ - (centre τ s).2 1) = _
  rw [hc]
  rfl

/-- The last times over the plane of a face are those of the simplex. -/
theorem timeAt_memberOf_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (x : (extremumPart ε C d β θ : SSet.{0}).obj L) (s : Canon.TopologicalSimplex L'.unop.len)
    (y : Fin 2 → ℝ) :
    timeAt (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) (y, s) =
      timeAt (memberOf x) (y, Canon.TopologicalSimplex.map f.unop s) := by
  simp only [timeAt, (memberOf_map f x s).1, (memberOf_map f x s).2.1]

variable (ε C d β θ) in
/-- The margins of the families with an extremum. -/
def extremumMargins : Margins (extremumPart ε C d β θ : SSet.{0}) where
  Allows _ x s r := AllowsMargin (memberOf x) ε s r
  map_iff _ _ f x s r := allowsScale_congr (timeAt_memberOf_map f x s)
    (memberOf_map f x s).2.2.1 (memberOf_map f x s).2.2.2 r
  isOpen _ x := x.2.isExtremum.isCriticalFamily_timeAt.isOpen_allowsScale
    x.2.isExtremum.continuous_outerWidth
  ordConnected _ _ s := ordConnected_allowsScale s
  exists_allows _ x s := x.2.isExtremum.isCriticalFamily_timeAt.exists_allowsScale
    x.2.isExtremum.continuous_outerWidth s

end CobordismLow.Sites
