/-
Shear-bend parameters on a Farey set: every family is realised, and it determines the surface.
-/
import Canon.Lemmas.FareySet.Pleating.Development
import Canon.Lemmas.Hyperbolic.ProjectiveLift
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.Lemmas.QuantumTeichmuller.Shadow.CuspMapParameters
import Canon.QuantumTeichmuller.HyperbolicShadow

/-!
# Pleated surfaces and their shear-bend parameters

Let `T` be an ideal triangulation on a Farey set.  A pleated surface with pleating locus `T` is
given by its holonomy `r` and by the points `z c` at infinity to which it sends the cusps.  It is
determined up to an isometry of hyperbolic space by its exponential shear-bend parameters, and
every family of non-zero complex numbers on the inner edges is the family of parameters of a
pleated surface.

The proof develops the triangulation face by face: the homogeneous coordinates of the points `z c`
are a developing family in the sense of `FareySet.Developing.IsDeveloping`, which exists for every
family of parameters and is unique up to a linear map.

## Main results

* `Checks.FareySet.exists_isShearBendCoordinates_of_ne_zero`: every family is realised.
* `Checks.FareySet.eq_iff_exists_conj_of_isShearBendCoordinates`: two pleated surfaces have the
  same parameters exactly when an element of `PSL(2, ℂ)` carries one to the other.
-/

open Hyperbolic Matrix
open FareySet.Developing (hdet BaseFace vec IsDeveloping isDeveloping_vec exists_linear_eq
  nonempty_baseFace isDeveloping_comp_smul)
open scoped MatrixGroups

namespace Checks.FareySet

open _root_.FareySet _root_.FareySet.IdealTriangulation

/-! ### Möbius transformations and homogeneous coordinates -/

/-- Every non-zero vector gives homogeneous coordinates of a point at infinity. -/
theorem exists_homogeneousCoord_eq_smul {W : ℂ × ℂ} (hW : W ≠ 0) :
    ∃ (w : OnePoint ℂ) (l : ℂ), l ≠ 0 ∧ homogeneousCoord w = l • W := by
  rcases eq_or_ne W.2 0 with h | h
  · have h1 : W.1 ≠ 0 := fun h1 => hW (Prod.ext h1 h)
    exact ⟨OnePoint.infty, W.1⁻¹, inv_ne_zero h1, by simp [h, homogeneousCoord, Prod.ext_iff, h1]⟩
  · exact ⟨((W.1 / W.2 : ℂ) : OnePoint ℂ), W.2⁻¹, inv_ne_zero h,
      by simp [h, homogeneousCoord, Prod.ext_iff, div_eq_inv_mul]⟩

/-- A linear map of non-zero determinant acts on the points at infinity as an element of
`PSL(2, ℂ)`. -/
theorem exists_pslBoundary_of_linear {C : Type*} {z z' : C → OnePoint ℂ} {m₁ m₂ : ℂ × ℂ}
    (hm : hdet m₁ m₂ ≠ 0)
    (h : ∀ c, ∃ l : ℂ, (homogeneousCoord (z c)).1 • m₁ + (homogeneousCoord (z c)).2 • m₂ =
      l • homogeneousCoord (z' c)) :
    ∃ A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, ∀ c, z' c = pslBoundary A (z c) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (hdet m₁ m₂) (show 0 < 2 by norm_num)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hm (by rw [← hs]; simp)
  let A : SL(2, ℂ) := ⟨!![m₁.1 / s, m₂.1 / s; m₁.2 / s, m₂.2 / s], by
    rw [det_fin_two_of]
    have : m₁.1 * m₂.2 - m₁.2 * m₂.1 = s ^ 2 := hs.symm
    field_simp
    linear_combination this⟩
  refine ⟨(A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ), fun c => ?_⟩
  change z' c = Matrix.SpecialLinearGroup.toGL A • z c
  obtain ⟨l, hl⟩ := h c
  obtain ⟨k, hk, e1, e2⟩ := exists_homogeneousCoord_smul A (z c)
  have a1 : (homogeneousCoord (z c)).1 * m₁.1 + (homogeneousCoord (z c)).2 * m₂.1 =
      l * (homogeneousCoord (z' c)).1 := by simpa using congrArg Prod.fst hl
  have a2 : (homogeneousCoord (z c)).1 * m₁.2 + (homogeneousCoord (z c)).2 * m₂.2 =
      l * (homogeneousCoord (z' c)).2 := by simpa using congrArg Prod.snd hl
  have b1 : m₁.1 / s * (homogeneousCoord (z c)).1 + m₂.1 / s * (homogeneousCoord (z c)).2 =
      k * (homogeneousCoord (Matrix.SpecialLinearGroup.toGL A • z c)).1 := e1
  have b2 : m₁.2 / s * (homogeneousCoord (z c)).1 + m₂.2 / s * (homogeneousCoord (z c)).2 =
      k * (homogeneousCoord (Matrix.SpecialLinearGroup.toGL A • z c)).2 := e2
  have c1 : m₁.1 * (homogeneousCoord (z c)).1 + m₂.1 * (homogeneousCoord (z c)).2 =
      k * s * (homogeneousCoord (Matrix.SpecialLinearGroup.toGL A • z c)).1 := by
    field_simp at b1
    linear_combination b1
  have c2 : m₁.2 * (homogeneousCoord (z c)).1 + m₂.2 * (homogeneousCoord (z c)).2 =
      k * s * (homogeneousCoord (Matrix.SpecialLinearGroup.toGL A • z c)).2 := by
    field_simp at b2
    linear_combination b2
  refine idealBracket_eq_zero_iff.1 ((mul_eq_zero.1 (?_ : k * s * idealBracket (z' c)
    (Matrix.SpecialLinearGroup.toGL A • z c) = 0)).resolve_left (mul_ne_zero hk hs0))
  rw [idealBracket]
  linear_combination (homogeneousCoord (z' c)).1 * (a2 - c2) -
    (homogeneousCoord (z' c)).2 * (a1 - c1)

/-- An element of `PSL(2, ℂ)` is determined by the images of three different points at infinity. -/
theorem eq_of_pslBoundary_eq {A A' : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    {u v w : OnePoint ℂ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : pslBoundary A u = pslBoundary A' u) (hv : pslBoundary A v = pslBoundary A' v)
    (hw : pslBoundary A w = pslBoundary A' w) : A = A' := by
  have hfix : ∀ {t : OnePoint ℂ}, pslBoundary A t = pslBoundary A' t →
      pslBoundary (A'⁻¹ * A) t = t := fun {t} ht => by
    rw [map_mul, Equiv.Perm.mul_apply, ht, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Equiv.Perm.one_apply]
  have hu' := hfix hu
  have hv' := hfix hv
  have hw' := hfix hw
  suffices h : A'⁻¹ * A = 1 from (inv_mul_eq_one.1 h).symm
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (A'⁻¹ * A)
  rw [← hg] at hu' hv' hw' ⊢
  have hq : ∀ t : OnePoint ℂ,
      pslBoundary (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) t = t →
      -(g 1 0) * (homogeneousCoord t).1 ^ 2 +
        (g 0 0 - g 1 1) * ((homogeneousCoord t).1 * (homogeneousCoord t).2) +
        g 0 1 * (homogeneousCoord t).2 ^ 2 = 0 := fun t ht => by
    obtain ⟨k, -, e1, e2⟩ := exists_homogeneousCoord_smul g t
    have ht' : Matrix.SpecialLinearGroup.toGL g • t = t := ht
    rw [ht'] at e1 e2
    linear_combination (homogeneousCoord t).2 * e1 - (homogeneousCoord t).1 * e2
  have qu := hq u hu'
  have qv := hq v hv'
  have qw := hq w hw'
  have d1 : idealBracket u v ≠ 0 := fun h => huv (idealBracket_eq_zero_iff.1 h)
  have d2 : idealBracket u w ≠ 0 := fun h => huw (idealBracket_eq_zero_iff.1 h)
  have d3 : idealBracket v w ≠ 0 := fun h => hvw (idealBracket_eq_zero_iff.1 h)
  have hd : idealBracket u v * idealBracket u w * idealBracket v w ≠ 0 :=
    mul_ne_zero (mul_ne_zero d1 d2) d3
  simp only [idealBracket] at hd
  generalize homogeneousCoord u = U at *
  generalize homogeneousCoord v = V at *
  generalize homogeneousCoord w = W at *
  have hc : g 1 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : g 1 0 * _ = 0)).resolve_right hd
    linear_combination -(V.2 * W.2 * (V.1 * W.2 - V.2 * W.1)) * qu +
      (U.2 * W.2 * (U.1 * W.2 - U.2 * W.1)) * qv - (U.2 * V.2 * (U.1 * V.2 - U.2 * V.1)) * qw
  have hb : g 0 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : g 0 1 * _ = 0)).resolve_right hd
    linear_combination (V.1 * W.1 * (V.1 * W.2 - V.2 * W.1)) * qu -
      (U.1 * W.1 * (U.1 * W.2 - U.2 * W.1)) * qv + (U.1 * V.1 * (U.1 * V.2 - U.2 * V.1)) * qw
  have ha : g 0 0 - g 1 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : (g 0 0 - g 1 1) * _ = 0)).resolve_right hd
    linear_combination -((V.1 * W.2 - V.2 * W.1) * (V.1 * W.2 + V.2 * W.1)) * qu +
      ((U.1 * W.2 - U.2 * W.1) * (U.1 * W.2 + U.2 * W.1)) * qv -
      ((U.1 * V.2 - U.2 * V.1) * (U.1 * V.2 + U.2 * V.1)) * qw
  have hdet := g.det_coe
  rw [det_fin_two, hc, hb] at hdet
  refine (QuotientGroup.eq_one_iff g).2 (Matrix.SpecialLinearGroup.mem_center_iff.2
    ⟨g 0 0, ?_, ?_⟩)
  · rw [Fintype.card_fin]
    linear_combination hdet + g 0 0 * ha
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hb]
    linear_combination ha

/-! ### The development of a pleated surface -/

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}

/-- The diagonal of a lifted square is an inner edge. -/
theorem isInnerEdge_of_isLiftedSquare {v₁ v₂ v₃ v₄ : C} {i : ι}
    (h : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i) : T.IsInnerEdge i := by
  have := T.isFareyAction
  obtain ⟨a1, a2⟩ : sbtw v₄ v₁ v₂ ∧ sbtw v₂ v₃ v₄ := by
    obtain ⟨k1, k2, -, -, -, -, k7⟩ := h
    have := k7.ne
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₁
    have := hbot v₂
    have := hbot v₃
    have := hbot v₄
    simp only [hL] at *
    grind
  intro a b hab
  obtain ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := T.exists_smul_eq_mk hi hab
  · exact ⟨g • v₃, (sbtw_smul_iff g).2 a2⟩
  · exact ⟨g • v₁, (sbtw_smul_iff g).2 a1⟩

open Classical in
/-- The parameters of the inner edges, continued by `1` on the boundary edges. -/
noncomputable def extend (x : {i : ι // T.IsInnerEdge i} → ℂ) (i : ι) : ℂ :=
  if h : T.IsInnerEdge i then x ⟨i, h⟩ else 1

/-- Non-zero parameters stay non-zero when they are continued. -/
theorem extend_ne_zero {x : {i : ι // T.IsInnerEdge i} → ℂ} (hx : ∀ i, x i ≠ 0) (i : ι) :
    extend x i ≠ 0 := by
  rw [extend]
  split_ifs with h
  · exact hx _
  · exact one_ne_zero

/-- The homogeneous coordinates of the points at infinity of a pleated surface are a developing
family for its shear-bend parameters. -/
theorem isDeveloping_homogeneousCoord {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    {z : C → OnePoint ℂ} {x : {i : ι // T.IsInnerEdge i} → ℂ}
    (h : T.IsShearBendCoordinates r z x) :
    IsDeveloping T (extend x) fun c => homogeneousCoord (z c) := by
  have hne : ∀ a b : C, T.IsEdge s(a, b) → idealBracket (z a) (z b) ≠ 0 := fun a b hab e =>
    h.2.1 a b hab (idealBracket_eq_zero_iff.1 e)
  refine ⟨hne, fun v₁ v₂ v₃ v₄ i hq hi => ?_⟩
  have hin := isInnerEdge_of_isLiftedSquare hq hi
  have hx := h.2.2 ⟨i, hin⟩ v₁ v₂ v₃ v₄ hq hi
  change extend x i * idealBracket (z v₁) (z v₂) * idealBracket (z v₃) (z v₄) +
    idealBracket (z v₁) (z v₄) * idealBracket (z v₃) (z v₂) = 0
  have h12 := hne _ _ hq.2.2.1
  have h34 := hne _ _ hq.2.2.2.2.1
  rw [extend, dif_pos hin, hx, shearBendRatio]
  field_simp
  ring

/-- Points at infinity with a developing family for non-zero parameters as coordinates are those
of the standard family `vec B`, up to an element of `PSL(2, ℂ)`. -/
theorem exists_pslBoundary_of_isDeveloping (B : BaseFace T) {x : ι → ℂ} (hx : ∀ i, x i ≠ 0)
    {w z : C → OnePoint ℂ} {Z : C → ℂ × ℂ} (hZ : IsDeveloping T x Z)
    (hw : ∀ c, ∃ l : ℂ, homogeneousCoord (w c) = l • vec B x c)
    (hz : ∀ c, ∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord (z c) = l • Z c) :
    ∃ A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, ∀ c, z c = pslBoundary A (w c) := by
  obtain ⟨m₁, m₂, hm, h⟩ := exists_linear_eq (B := B) hx hZ
  refine exists_pslBoundary_of_linear hm fun c => ?_
  obtain ⟨l, -, hl⟩ := h c
  obtain ⟨k, hk⟩ := hw c
  obtain ⟨j, hj, hj'⟩ := hz c
  refine ⟨k * l * j⁻¹, ?_⟩
  rw [hk, hj', smul_smul, inv_mul_cancel_right₀ hj, mul_smul, ← hl, smul_add, smul_smul, smul_smul]
  rfl

/-- The standard developing family has no zero vector. -/
theorem vec_ne_zero (B : BaseFace T) {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) (c : C) : vec B x c ≠ 0 := by
  intro h0
  obtain ⟨v, a, b, hv, e⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three c
  have hd := (isDeveloping_vec (B := B) hx).1
  rcases e with rfl | rfl | rfl
  · exact hd _ _ hv.2.1 (by rw [h0]; simp [hdet])
  · exact hd _ _ hv.2.2.1 (by rw [h0]; simp [hdet])
  · exact hd _ _ hv.2.2.2 (by rw [h0]; simp [hdet])

/-- **Every family of non-zero numbers is the family of shear-bend parameters of a pleated
surface** with a given pleating locus. -/
theorem exists_isShearBendCoordinates_of_ne_zero (T : IdealTriangulation G p cusp ι)
    (x : {i : ι // T.IsInnerEdge i} → ℂ) (hx : ∀ i, x i ≠ 0) :
    ∃ r z, T.IsShearBendCoordinates r z x := by
  have := T.isFareyAction
  obtain ⟨B⟩ := nonempty_baseFace T
  have hx' := extend_ne_zero hx
  have hdev := isDeveloping_vec (B := B) hx'
  choose w l hl hw using fun c => exists_homogeneousCoord_eq_smul (vec_ne_zero B hx' c)
  have hbr : ∀ a b, idealBracket (w a) (w b) =
      l a * l b * hdet (vec B (extend x) a) (vec B (extend x) b) := fun a b => by
    simp only [idealBracket, hw, hdet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hne : ∀ a b : C, T.IsEdge s(a, b) → w a ≠ w b := fun a b hab e => by
    have h0 := idealBracket_eq_zero_iff.2 e
    rw [hbr] at h0
    exact mul_ne_zero (mul_ne_zero (hl a) (hl b)) (hdev.1 a b hab) h0
  have hA : ∀ g : G, ∃ A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      ∀ c, w (g • c) = pslBoundary A (w c) := fun g =>
    exists_pslBoundary_of_isDeveloping B hx' (isDeveloping_comp_smul hdev g)
      (fun c => ⟨l c, hw c⟩) fun c => ⟨l (g • c), hl _, hw _⟩
  choose A hA using hA
  obtain ⟨-, e1, e2, e3⟩ := B.2
  have heq : ∀ M N : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      (∀ c, pslBoundary M (w c) = pslBoundary N (w c)) → M = N := fun M N h =>
    eq_of_pslBoundary_eq (hne _ _ e1) (hne _ _ e3).symm (hne _ _ e2) (h _) (h _) (h _)
  refine ⟨MonoidHom.mk' A fun g h => heq _ _ fun c => ?_, w, hA, hne, ?_⟩
  · rw [← hA, mul_smul, hA, hA, map_mul, Equiv.Perm.mul_apply]
  · intro i v₁ v₂ v₃ v₄ hq hi
    have h := hdev.2 v₁ v₂ v₃ v₄ i.1 hq hi
    have h12 := hdev.1 _ _ hq.2.2.1
    have h34 := hdev.1 _ _ hq.2.2.2.2.1
    have hxi : extend x i.1 = x i := by rw [extend, dif_pos i.2]
    rw [hxi] at h
    have l1 := hl v₁
    have l2 := hl v₂
    have l3 := hl v₃
    have l4 := hl v₄
    rw [shearBendRatio, hbr, hbr, hbr, hbr, eq_div_iff (by simp [hl, h12, h34])]
    linear_combination l v₁ * l v₂ * l v₃ * l v₄ * h

/-- **Two pleated surfaces with the same pleating locus have the same shear-bend parameters exactly
when they are isometric**: an element `A` of `PSL(2, ℂ)` conjugates one holonomy to the other and
carries the points at infinity of one to those of the other. -/
theorem eq_iff_exists_conj_of_isShearBendCoordinates
    {r r' : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {z z' : C → OnePoint ℂ}
    {x x' : {i : ι // T.IsInnerEdge i} → ℂ} (h : T.IsShearBendCoordinates r z x)
    (h' : T.IsShearBendCoordinates r' z' x') :
    x = x' ↔ ∃ A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      (∀ g, r' g = A * r g * A⁻¹) ∧ ∀ c, z' c = pslBoundary A (z c) := by
  constructor
  · rintro rfl
    have hx : ∀ i, x i ≠ 0 := fun i => by
      obtain ⟨s, hs⟩ := T.exists_label_eq i.1
      induction s using Sym2.ind with
      | _ a c =>
        obtain ⟨d, b, hq⟩ := i.2.exists_isLiftedSquare hs
        rw [h.2.2 i _ _ _ _ hq hs]
        obtain ⟨-, -, e12, e23, e34, e41, -⟩ := hq
        exact crossRatio_ne_zero (fun e => h.2.1 _ _ e41 e.symm) (fun e => h.2.1 _ _ e12 e)
          (fun e => h.2.1 _ _ e34 e) (fun e => h.2.1 _ _ e23 e.symm)
    obtain ⟨B⟩ := nonempty_baseFace T
    have hx' := extend_ne_zero hx
    choose w l _ hw using fun c => exists_homogeneousCoord_eq_smul (vec_ne_zero B hx' c)
    obtain ⟨A₁, h₁⟩ := exists_pslBoundary_of_isDeveloping B hx' (isDeveloping_homogeneousCoord h)
      (fun c => ⟨l c, hw c⟩) fun c => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    obtain ⟨A₂, h₂⟩ := exists_pslBoundary_of_isDeveloping B hx' (isDeveloping_homogeneousCoord h')
      (fun c => ⟨l c, hw c⟩) fun c => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    have hA : ∀ c, z' c = pslBoundary (A₂ * A₁⁻¹) (z c) := fun c => by
      rw [h₁, h₂, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right]
    refine ⟨A₂ * A₁⁻¹, fun g => ?_, hA⟩
    have key : ∀ c, pslBoundary (r' g) (z' c) =
        pslBoundary (A₂ * A₁⁻¹ * r g * (A₂ * A₁⁻¹)⁻¹) (z' c) := fun c => by
      rw [← h'.1, hA (g • c), h.1, hA c, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul,
        ← map_mul, inv_mul_cancel_right]
    obtain ⟨-, e1, e2, e3⟩ := B.2
    exact eq_of_pslBoundary_eq (h'.2.1 _ _ e1) (h'.2.1 _ _ e3).symm (h'.2.1 _ _ e2) (key _) (key _)
      (key _)
  · rintro ⟨A, -, hA⟩
    funext i
    obtain ⟨s, hs⟩ := T.exists_label_eq i.1
    induction s using Sym2.ind with
    | _ a c =>
      obtain ⟨d, b, hq⟩ := i.2.exists_isLiftedSquare hs
      rw [h.2.2 i _ _ _ _ hq hs, h'.2.2 i _ _ _ _ hq hs, hA, hA, hA, hA,
        shearBendRatio_pslBoundary]

end Checks.FareySet
