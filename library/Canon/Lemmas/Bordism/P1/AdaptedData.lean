/-
Tangent data on a filling which continue a family of p₁-structures on the collar.
-/
import Canon.Lemmas.Bordism.P1.CollarData
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.Pontryagin.CollarField

/-!
# Tangent data adapted to a p₁-structure

Tangent data on a four-manifold which bounds `M` are adapted to a family of p₁-structures on `M`
when on the collar, up to a given time, they are the data of the outward normal and the family.

## Main definitions

* `Manifold.TangentData.IsAdapted`: adapted data.

## Main results

* `Manifold.exists_isAdapted`: every filling has adapted data.
* `Manifold.TangentData.IsAdapted.exists_isAdapted_of_eq`: the family may be changed at the early
  times.
* `Manifold.TangentData.IsAdapted.comap`: adapted data pull back to adapted data.
* `Manifold.TangentData.IsAdapted.incl_collar`, `proj_collar`: they are given by the trivialisation
  which the definition of the Hirzebruch defect uses.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module

noncomputable section

namespace Manifold

/-- The data in the sum with a further vector space. -/
abbrev TangentData.inSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (D : TangentData I M F)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] : TangentData I M (F × G) :=
  D.enlarge (ContinuousLinearMap.inl ℝ F G) (ContinuousLinearMap.fst ℝ F G) (by simp)

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] {o : Orientation I P}
  {W : BordismB.Bounding I P o} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Tangent data on a filling are **adapted** to a family of p₁-structures up to the time `R` when
on this part of the collar they are the data of the family, in a sum with a further vector space. -/
def TangentData.IsAdapted (D : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × G))
    {β : ℝ → P1Lift o 0} (hβ : P1Lift.IsSmoothFamily β) (R : ℝ) : Prop :=
  ∀ p : EuclideanHalfSpace 1 × P, p.1.1 0 < R →
    (D.comap W.isLocalDiffeomorph_collar).AgreeAt ((collarData hβ).inSum G) p

/-- **Every filling has data adapted to a given family.** -/
theorem exists_isAdapted (W : BordismB.Bounding I P o) {β : ℝ → P1Lift o 0}
    (hβ : P1Lift.IsSmoothFamily β) (R : ℝ) : ∃ (n : ℕ)
      (D : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × (Fin n → CollarModel E))),
      D.IsAdapted hβ R := by
  have := W.compactSpace_boundary
  have hC : IsClosed (W.collar '' {q | halfLineCoord q.1 ≤ R}) :=
    isClosed_image_halfLineCoord_le W.isLocalDiffeomorph_collar.contMDiff.continuous _
  obtain ⟨n, D, U, -, hCU, hD⟩ := (collarData hβ).exists_extension W.isLocalDiffeomorph_collar
    W.injective_collar hC (image_subset_range _ _)
  exact ⟨n, D, fun p hp => hD p (hCU ⟨p, le_of_lt hp, rfl⟩)⟩

variable {D : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × G)} {β : ℝ → P1Lift o 0}
  {hβ : P1Lift.IsSmoothFamily β} {R R' : ℝ}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H' P'] [IsManifold I' ∞ P']
  {o' : Orientation I' P'} {W' : BordismB.Bounding I' P' o'} {G' : Type*} [NormedAddCommGroup G']
  [NormedSpace ℝ G'] {D' : TangentData ((𝓡∂ 1).prod I') W'.carrier ((Fin 4 → ℂ) × G')}
  {β' : ℝ → P1Lift o' 0} {hβ' : P1Lift.IsSmoothFamily β'}

namespace TangentData.IsAdapted

/-- Adapted data stay adapted in a larger vector space. -/
theorem enlarge (hD : D.IsAdapted hβ R) (κ : G →L[ℝ] G') (ρ : G' →L[ℝ] G)
    (h : ∀ u, ρ (κ u) = u) :
    (D.enlarge ((ContinuousLinearMap.id ℝ (Fin 4 → ℂ)).prodMap κ)
      ((ContinuousLinearMap.id ℝ (Fin 4 → ℂ)).prodMap ρ)
      fun u => Prod.ext rfl (h u.2)).IsAdapted hβ R := fun p hp => by
  obtain ⟨h1, h2⟩ := hD p hp
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · exact (congrArg ((ContinuousLinearMap.id ℝ (Fin 4 → ℂ)).prodMap κ)
      (DFunLike.congr_fun h1 v)).trans (Prod.ext rfl (map_zero κ))
  · exact DFunLike.congr_fun h2 _

/-- Adapted data exist in every vector space which is large enough. -/
theorem _root_.Manifold.exists_forall_isAdapted (W : BordismB.Bounding I P o)
    {β : ℝ → P1Lift o 0} (hβ : P1Lift.IsSmoothFamily β) (R : ℝ) : ∃ n : ℕ, ∀ m, n ≤ m →
      ∃ D : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × (Fin m → CollarModel E)),
        D.IsAdapted hβ R := by
  obtain ⟨n, D, hD⟩ := exists_isAdapted W hβ R
  refine ⟨n, fun m hm => ⟨_, hD.enlarge (ContinuousLinearMap.pi fun j => if h : j.1 < n then
    ContinuousLinearMap.proj ⟨j, h⟩ else 0) (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (Fin.castLE hm i)) fun u => funext fun i => ?_⟩⟩
  simp

/-- The form of adapted data is zero on the collar. -/
theorem form_eq_zero [FiniteDimensional ℝ G] (hD : D.IsAdapted hβ R)
    {p : EuclideanHalfSpace 1 × P} (hp : p.1.1 0 < R) : D.form (W.collar p) = 0 := by
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × P | p.1.1 0 < R} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  rw [← form_comap_eq_zero_iff W.isLocalDiffeomorph_collar,
    form_eq_of_eventually_agreeAt (eventually_of_mem (hopen.mem_nhds hp) hD)]
  exact (congrFun ((collarData hβ).form_enlarge _ _ _) p).trans (form_collarData hβ p)

/-- Data adapted to a family are adapted to any family which agrees with it at the early times. -/
theorem congr (hD : D.IsAdapted hβ R) {γ : ℝ → P1Lift o 0} (hγ : P1Lift.IsSmoothFamily γ)
    (hR : R' ≤ R) (h : ∀ t < R', β t = γ t) : D.IsAdapted hγ R' := fun p hp =>
  (hD p (hp.trans_le hR)).trans ((agreeAt_collarData hβ hγ (h _ hp)).enlarge _ _ _)

/-- **The family may be changed at the early times** without a change of the form. -/
theorem exists_isAdapted_of_eq [FiniteDimensional ℝ G] (hD : D.IsAdapted hβ R)
    {γ : ℝ → P1Lift o 0} (hγ : P1Lift.IsSmoothFamily γ) {r : ℝ} (hr : r < R)
    (h : ∀ t, r < t → β t = γ t) :
    ∃ D₁ : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × G),
      D₁.IsAdapted hγ R ∧ D₁.form = D.form := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨D, fun p => (hP.false p.2).elim, rfl⟩
  have := W.compactSpace_boundary
  have : Nonempty W.carrier := ⟨W.collar (Classical.arbitrary _)⟩
  have hid : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (id : W.carrier → W.carrier) :=
    (Diffeomorph.refl ((𝓡∂ 1).prod I) W.carrier ∞).isLocalDiffeomorph
  have hid' : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
      (id : EuclideanHalfSpace 1 × P → _) :=
    (Diffeomorph.refl ((𝓡∂ 1).prod I) (EuclideanHalfSpace 1 × P) ∞).isLocalDiffeomorph
  have hC : IsClosed (W.collar '' {q | halfLineCoord q.1 ≤ r}) :=
    isClosed_image_halfLineCoord_le W.isLocalDiffeomorph_collar.contMDiff.continuous _
  have hS : IsOpen {p : EuclideanHalfSpace 1 × P | p.1.1 0 < R} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hcov : W.collar '' {p | p.1.1 0 < R} ∪ id '' (W.collar '' {q | halfLineCoord q.1 ≤ r})ᶜ =
      univ := by
    rw [image_id]
    exact eq_univ_of_forall fun x => (em _).imp_left fun ⟨q, hq, hqx⟩ =>
      ⟨q, lt_of_le_of_lt hq hr, hqx⟩
  have hov : ∀ x ∈ {p : EuclideanHalfSpace 1 × P | p.1.1 0 < R},
      ∀ z ∈ (W.collar '' {q | halfLineCoord q.1 ≤ r})ᶜ, W.collar x = id z → ∃ q, id q = x ∧
        (((collarData hγ).inSum G).comap hid').AgreeAt (D.comap W.isLocalDiffeomorph_collar) q := by
    rintro x hx _ hz rfl
    refine ⟨x, rfl, (agreeAt_comap_id _ hid' x).trans (AgreeAt.trans ?_ (hD x hx).symm)⟩
    exact (agreeAt_collarData hγ hβ (h _ (lt_of_not_ge fun hxr => hz ⟨x, hxr, rfl⟩)).symm).enlarge
      _ _ _
  obtain ⟨D₁, h₁, h₂⟩ := TangentData.exists_glue ((collarData hγ).inSum G) D
    W.isLocalDiffeomorph_collar hid W.injective_collar injective_id hS hC.isOpen_compl hcov hid'
    W.isLocalDiffeomorph_collar (fun _ => rfl) hov
  have hD₁ : D₁.IsAdapted hγ R := h₁
  refine ⟨D₁, hD₁, funext fun x => ?_⟩
  by_cases hx : x ∈ W.collar '' {q | halfLineCoord q.1 ≤ r}
  · obtain ⟨p, hp, rfl⟩ := hx
    have hpR : p.1.1 0 < R := lt_of_le_of_lt hp hr
    rw [hD₁.form_eq_zero hpR, hD.form_eq_zero hpR]
  · exact form_eq_of_eventually_agreeAt (eventually_of_mem (hC.isOpen_compl.mem_nhds hx) fun y hy =>
      (agreeAt_comap_id _ hid y).symm.trans (h₂ y hy))

/-- Data adapted to a family, pulled back along a map which on the collar is the product with a
local diffeomorphism of the boundaries, are the data of the family pulled back. -/
theorem agreeAt_comap_of_eq (hD' : D'.IsAdapted hβ' R) {ψ : P → P'}
    (hψ : IsLocalDiffeomorph I I' ∞ ψ) (h : ∀ t < R, ∀ (x : P) (v : TangentSpace I x),
      (β t).toFun x (0, v) = (β' t).toFun (ψ x) (0, mfderiv I I' ψ x v))
    {c : EuclideanHalfSpace 1 × P → W'.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I') ∞ c)
    (hcψ : ∀ p, c p = W'.collar (p.1, ψ p.2)) {p : EuclideanHalfSpace 1 × P} (hp : p.1.1 0 < R) :
    (D'.comap hc).AgreeAt ((collarData hβ).inSum G') p := by
  have hidψ : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I') ∞
      (Prod.map id ψ : EuclideanHalfSpace 1 × P → EuclideanHalfSpace 1 × P') := fun p =>
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1).prodMap (hψ p.2)
  have a1 := agreeAt_comap_comap (D := D') W'.isLocalDiffeomorph_collar hidψ hc hcψ p
  have a2 := AgreeAt.comap hidψ (hD' (p.1, ψ p.2) hp)
  have a3 : ((collarData hβ').comap hidψ).AgreeAt (collarData hβ) p :=
    agreeAt_comap_ofComplex hidψ fun v => by
      have hd : mfderiv ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I') (Prod.map id ψ) p =
          (mfderiv (𝓡∂ 1) (𝓡∂ 1) id p.1).prodMap (mfderiv I I' ψ p.2) :=
        mfderiv_prodMap mdifferentiableAt_id ((hψ p.2).mdifferentiableAt (by simp))
      rw [mfderiv_id] at hd
      refine (congrArg (fun T : CollarModel E →L[ℝ] CollarModel E' =>
        collarP1 β' (Prod.map id ψ p) (T v)) hd).trans ?_
      exact congrArg (fun c : Fin 3 → ℂ => (Fin.cons (-(v.1 0 : ℂ)) c : Fin 4 → ℂ))
        (h _ hp p.2 v.2).symm
  have a4 : (((collarData hβ').inSum G').comap hidψ).AgreeAt
      (((collarData hβ').comap hidψ).inSum G') p := ⟨rfl, rfl⟩
  exact a1.symm.trans (a2.trans (a4.trans (a3.enlarge _ _ _)))

/-- Adapted data pull back to adapted data. -/
theorem comap (hD' : D'.IsAdapted hβ' R) {j : W.carrier → W'.carrier}
    (hj : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I') ∞ j) {ψ : P → P'}
    (hψ : IsLocalDiffeomorph I I' ∞ ψ) (hjψ : ∀ p, j (W.collar p) = W'.collar (p.1, ψ p.2))
    (h : ∀ t < R, ∀ (x : P) (v : TangentSpace I x),
      (β t).toFun x (0, v) = (β' t).toFun (ψ x) (0, mfderiv I I' ψ x v)) :
    (D'.comap hj).IsAdapted hβ R := fun p hp => by
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I') ∞ fun q => j (W.collar q) :=
    fun q => (W.isLocalDiffeomorph_collar q).comp _ _ (hj (W.collar q))
  exact (agreeAt_comap_comap hj W.isLocalDiffeomorph_collar hc (fun _ => rfl) p).trans
    (hD'.agreeAt_comap_of_eq hψ h hc hjψ hp)

end TangentData.IsAdapted

end General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {W : BordismB.Bounding (𝓡 3) M o}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The constant family of a smooth p₁-structure. -/
theorem isSmoothFamily_const {α : P1Lift o 0} (hα : BordismB.IsSmoothP1 α) :
    P1Lift.IsSmoothFamily fun _ : ℝ => α :=
  P1Lift.isSmoothFamily_const_iff.2 hα

namespace TangentData.IsAdapted

variable {D : TangentData boundingCorners W.carrier ((Fin 4 → ℂ) × G)} {α : P1Lift o 0}
  {hα : P1Lift.IsSmoothFamily fun _ : ℝ => α} {R : ℝ} {p : EuclideanHalfSpace 1 × M}

/-- The coordinates of the image of a vector tangent to the collar. -/
theorem collarValue_mfderiv (p : EuclideanHalfSpace 1 × M) (u : BoundingModel) :
    BordismB.collarValue W α p (mfderiv boundingCorners boundingCorners W.collar p u) =
      collarP1 (fun _ => α) p u := by
  have h := (isInvertible_mfderiv (W.isLocalDiffeomorph_collar p)).inverse_apply_self u
  exact congrArg (collarP1 (fun _ => α) p) h

/-- The injection of adapted data on the collar. -/
theorem incl_collar (hD : D.IsAdapted hα R) (hp : p.1.1 0 < R)
    (w : TangentSpace boundingCorners (W.collar p)) :
    D.incl (W.collar p) w = (BordismB.collarValue W α p w, 0) := by
  obtain ⟨u, rfl⟩ := (isInvertible_mfderiv (W.isLocalDiffeomorph_collar p)).bijective.2 w
  refine (DFunLike.congr_fun (hD p hp).1 u).trans ?_
  exact Prod.ext (collarValue_mfderiv p u).symm rfl

/-- The left inverse of adapted data on the collar. -/
theorem proj_collar (hD : D.IsAdapted hα R) (hp : p.1.1 0 < R)
    (a b : TangentSpace boundingCorners (W.collar p)) (g : G) :
    D.proj (W.collar p) (BordismB.collarValue W α p a +
      Complex.I • BordismB.collarValue W α p b, g) = a := by
  have hd := isInvertible_mfderiv (W.isLocalDiffeomorph_collar p)
  obtain ⟨u, rfl⟩ := hd.bijective.2 a
  obtain ⟨v, rfl⟩ := hd.bijective.2 b
  refine hd.inverse.bijective.1 ((DFunLike.congr_fun (hD p hp).2 _).trans ?_)
  refine Eq.trans ?_ (hd.inverse_apply_self u).symm
  have hi := isInvertible_complexExtension_collarP1 (fun _ => α) p
  refine Eq.trans ?_ (congrArg Prod.fst (hi.inverse_apply_self (u, v)))
  refine congrArg (fun c => ((complexExtension mulI (collarP1 (fun _ => α) p)).inverse c).1) ?_
  exact congrArg₂ (fun c d : Fin 4 → ℂ => c + Complex.I • d) (collarValue_mfderiv p u)
    (collarValue_mfderiv p v)

end TangentData.IsAdapted

end Manifold

end
