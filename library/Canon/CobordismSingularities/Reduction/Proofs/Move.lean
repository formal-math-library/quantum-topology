import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.FibrePreimage
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Moving structured simplices fibrewise

A smooth family, over the times and the parameters of the simplex, of diffeomorphisms of the
positions moves a structured simplex to a structured simplex with the same intervals, if the
image is bounded: a vertical vector goes to its image under the derivative and keeps its value in
the bundle.  A smooth family of injective affine maps of the positions does the same, as it
extends to one of affine automorphisms in more coordinates.

## Main definitions

* `CobordismSingularities.Reduction.moveVec f x`: the map of vectors of a fibrewise map.

## Main results

* `CobordismSingularities.Reduction.exists_strSimplex_diffeo`: the image under diffeomorphisms.
* `CobordismSingularities.Reduction.exists_strSimplex_map`: the image under a map that extends to
  diffeomorphisms in more coordinates, read in `ℝ^∞`.
* `CobordismSingularities.Reduction.exists_strSimplex_affine`: the image under injective affine
  maps.
* `CobordismSingularities.Reduction.exists_stableStrTuple_map`: the image of a tuple.
-/

open scoped ContDiff
open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Reduction

variable {r r' R N n d l m : ℕ} {k : Fin d → ℕ}

/-- The vectors of positions and times as vectors of the ambient space. -/
def vecIncl (r d l : ℕ) : ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] Ambient r d l :=
  (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin d → ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)).prod 0)

/-- The map on vectors of a map of the positions depending on times and parameters. -/
def moveVec (f : Ambient r d l → Fin R → ℝ) (x : Total r d l)
    (u : (Fin r → ℝ) × (Fin d → ℝ)) : (Fin R → ℝ) × (Fin d → ℝ) :=
  (fderiv ℝ f x.toAmbient (u.1, u.2, 0), u.2)

/-- A fibrewise map of the positions, between spaces of different dimensions. -/
def movePoint (f : Ambient r d l → Fin R → ℝ) (x : Total r d l) : Total R d l :=
  (f x.toAmbient, x.2)

/-- The fibrewise map with the simplex coordinate in the vector space. -/
theorem toAmbient_movePoint (f : Ambient r d l → Fin R → ℝ) (x : Total r d l) :
    (movePoint f x).toAmbient = (f x.toAmbient, x.toAmbient.2) := rfl

/-- A fibrewise map inverse to another on the left undoes it on vectors. -/
theorem moveVec_moveVec {f : Ambient r d l → Fin R → ℝ} {g : Ambient R d l → Fin r → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : ∀ e, g (f e, e.2) = e.1)
    (x : Total r d l) (u : (Fin r → ℝ) × (Fin d → ℝ)) :
    moveVec g (movePoint f x) (moveVec f x u) = u := by
  have hd := ((hg.differentiable (by simp)) (f x.toAmbient, x.toAmbient.2)).hasFDerivAt.comp
    x.toAmbient (((hf.differentiable (by simp)) x.toAmbient).hasFDerivAt.prodMk hasFDerivAt_snd)
  have hfst : HasFDerivAt (fun e : Ambient r d l => g (f e, e.2))
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))) x.toAmbient := by
    simp only [h]
    exact hasFDerivAt_fst
  refine Prod.ext ?_ rfl
  exact congrArg (fun L => L (u.1, u.2, 0)) (hd.unique hfst)

/-- The map on vectors is continuous in the point and the vector. -/
theorem continuous_moveVec {f : Ambient r d l → Fin R → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous fun q : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ)) => moveVec f q.1 q.2 :=
  (((hf.continuous_fderiv (by simp)).comp (Total.continuous_toAmbient.comp
      continuous_fst)).clm_apply
    ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_const))).prodMk
    (continuous_snd.comp continuous_snd)

/-- The vertical vectors of the preimage under a fibrewise submersion. -/
theorem mem_verticalSpace_fibrePreimage (σ : PBordSimplex r n d k l)
    {φ : Ambient r d l → Fin r → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ x u, ∃ v, fderiv ℝ φ x (v, 0) = u) {x : Total r d l}
    (hx : movePoint φ x ∈ σ.M) (u : (Fin r → ℝ) × (Fin d → ℝ)) :
    u ∈ verticalSpace (Total.fibreMap φ ⁻¹' σ.M) x ↔
      moveVec φ x u ∈ verticalSpace σ.M (movePoint φ x) := by
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion _ hx
  have hg : ContDiff ℝ ∞ fun e : Ambient r d l => (φ e, e.2) := hφ.prodMk contDiff_snd
  have htr : LinearMap.range
      (fderiv ℝ (fun e : Ambient r d l => (φ e, e.2)) x.toAmbient :
        Ambient r d l →ₗ[ℝ] Ambient r d l) ⊔
      tangentSpace (Total.toAmbient '' σ.M) (φ x.toAmbient, x.toAmbient.2) = ⊤ :=
    eq_top_iff.2 fun e _ => Submodule.mem_sup_left
      (let ⟨e', he', _⟩ := exists_fderiv_fibreMap_eq hφ (hs x.toAmbient) e; ⟨e', he'⟩)
  have hT := tangentSpace_preimage_of_transverse hg
    (show (φ x.toAmbient, x.toAmbient.2) ∈ Total.toAmbient '' σ.M from ⟨_, hx, rfl⟩) hF htr
  unfold verticalSpace
  rw [Total.image_preimage_fibreMap, hT]
  simp only [Submodule.mem_comap, toAmbient_movePoint]
  rw [show moveVec φ x u = (fderiv ℝ φ x.toAmbient (u.1, u.2, 0), u.2) from rfl]
  have hd : fderiv ℝ (fun e : Ambient r d l => (φ e, e.2)) x.toAmbient (u.1, u.2, 0) =
      (fderiv ℝ φ x.toAmbient (u.1, u.2, 0), u.2, 0) := by
    rw [((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
    rfl
  exact Iff.of_eq (congrArg (· ∈ tangentSpace _ _) hd)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The image of a structured simplex under a fibrewise diffeomorphism of the positions, with
bounded image: the vectors move by the derivative and keep their values. -/
theorem exists_strSimplex_diffeo (σ : StrSimplex F E r n d k l)
    {ψ φ : Ambient r d l → Fin r → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    (hψφ : ∀ e, ψ (φ e, e.2) = e.1) (hφψ : ∀ e, φ (ψ e, e.2) = e.1)
    (hb : Bornology.IsBounded ((fun x => ψ x.toAmbient) '' σ.M)) :
    ∃ τ : StrSimplex F E r n d k l, τ.I = σ.I ∧ τ.M = movePoint ψ '' σ.M ∧
      τ.graphInf = Set.range fun q : verticalBundle σ.M =>
        (((movePoint ψ q.1.1).toInf,
          (extendZero r (moveVec ψ q.1.1 q.1.2).1, q.1.2.2)), σ.total q) := by
  have hpt : ∀ x : Total r d l, movePoint φ (movePoint ψ x) = x :=
    fun x => Prod.ext (hφψ x.toAmbient) rfl
  have hpt' : ∀ x : Total r d l, movePoint ψ (movePoint φ x) = x :=
    fun x => Prod.ext (hψφ x.toAmbient) rfl
  have hs : ∀ x u, ∃ v, fderiv ℝ φ x (v, 0) = u := by
    intro x u
    have hd := ((hφ.differentiable (by simp)) (ψ (φ x, x.2), x.2)).hasFDerivAt.comp (φ x, x.2)
      (((hψ.differentiable (by simp)) (φ x, x.2)).hasFDerivAt.prodMk hasFDerivAt_snd)
    have hfst : HasFDerivAt (fun e : Ambient r d l => φ (ψ e, e.2))
        (ContinuousLinearMap.fst ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))) (φ x, x.2) := by
      simp only [hφψ]
      exact hasFDerivAt_fst
    refine ⟨fderiv ℝ ψ (φ x, x.2) (u, 0), ?_⟩
    have h := congrArg (fun L => L (u, 0)) (hd.unique hfst)
    simp only [hψφ] at h
    exact h
  have hM : Total.fibreMap φ ⁻¹' σ.M = movePoint ψ '' σ.M :=
    Set.ext fun x => ⟨fun hx => ⟨_, hx, hpt' x⟩, fun ⟨y, hy, he⟩ => by
      rw [← he]
      show movePoint φ (movePoint ψ y) ∈ σ.M
      rwa [hpt]⟩
  have hbd : Bornology.IsBounded (Prod.fst '' (Total.fibreMap φ ⁻¹' σ.M)) := by
    rw [hM, Set.image_image]
    exact hb
  let τ₀ := σ.toPBordSimplex.fibrePreimage φ hφ hs hbd
  have hvert : ∀ (y : Total r d l) (_ : y ∈ τ₀.M) (u : (Fin r → ℝ) × (Fin d → ℝ)),
      u ∈ verticalSpace τ₀.M y ↔ moveVec φ y u ∈ verticalSpace σ.M (movePoint φ y) :=
    fun y hy u => mem_verticalSpace_fibrePreimage σ.toPBordSimplex hφ hs hy u
  have hleft : ∀ y u, moveVec ψ (movePoint φ y) (moveVec φ y u) = u :=
    moveVec_moveVec hφ hψ hψφ
  have hright : ∀ y u, moveVec φ (movePoint ψ y) (moveVec ψ y u) = u :=
    moveVec_moveVec hψ hφ hφψ
  let e : ∀ y : τ₀.M, verticalSpace τ₀.M y.1 ≃ₗ[ℝ] verticalSpace σ.M (movePoint φ y.1) := fun y =>
    { toFun := fun u => ⟨moveVec φ y.1 u.1, (hvert y.1 y.2 u.1).1 u.2⟩
      map_add' := fun u v => Subtype.ext (Prod.ext (by
        show fderiv ℝ φ _ (u.1.1 + v.1.1, u.1.2 + v.1.2, 0) =
          fderiv ℝ φ _ (u.1.1, u.1.2, 0) + fderiv ℝ φ _ (v.1.1, v.1.2, 0)
        rw [← map_add]
        simp) rfl)
      map_smul' := fun c u => Subtype.ext (Prod.ext (by
        show fderiv ℝ φ _ (c • u.1.1, c • u.1.2, 0) = c • fderiv ℝ φ _ (u.1.1, u.1.2, 0)
        rw [← map_smul]
        simp) rfl)
      invFun := fun w => ⟨moveVec ψ (movePoint φ y.1) w.1, (hvert y.1 y.2 _).2 (by
        have h := hright (movePoint φ y.1) w.1
        rw [hpt'] at h
        rw [h]
        exact w.2)⟩
      left_inv := fun u => Subtype.ext (hleft y.1 u.1)
      right_inv := fun w => Subtype.ext (by
        have h := hright (movePoint φ y.1) w.1
        rw [hpt'] at h
        exact h) }
  have hc : Continuous (movePoint φ) := Total.continuous_fibreMap hφ.continuous
  let τ : StrSimplex F E r n d k l := StrSimplex.ofContinuous τ₀
    (fun y => σ.base ⟨movePoint φ y.1, y.2⟩)
    (σ.continuous_base.comp (Continuous.subtype_mk (hc.comp continuous_subtype_val) _))
    (fun y => (e y).trans (σ.triv ⟨movePoint φ y.1, y.2⟩))
    (by
      let χ : verticalBundle τ₀.M → verticalBundle σ.M := fun p =>
        ⟨(movePoint φ p.1.1, moveVec φ p.1.1 p.1.2), p.2.1, (hvert _ p.2.1 _).1 p.2.2⟩
      have hχ : Continuous χ := Continuous.subtype_mk
        ((hc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_moveVec hφ).comp continuous_subtype_val)) _
      exact σ.continuous_triv.comp hχ)
  have htot : ∀ p : verticalBundle τ.M, τ.total p = σ.total
      ⟨(movePoint φ p.1.1, moveVec φ p.1.1 p.1.2), p.2.1, (hvert _ p.2.1 _).1 p.2.2⟩ :=
    fun p => rfl
  refine ⟨τ, rfl, hM, ?_⟩
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨⟨(movePoint φ p.1.1, moveVec φ p.1.1 p.1.2), p.2.1, (hvert _ p.2.1 _).1 p.2.2⟩, ?_⟩
    simp only [htot, hpt', hleft]
    rfl
  · rintro ⟨q, rfl⟩
    have hy : movePoint ψ q.1.1 ∈ τ₀.M := by
      show movePoint ψ q.1.1 ∈ Total.fibreMap φ ⁻¹' σ.M
      rw [hM]
      exact Set.mem_image_of_mem _ q.2.1
    have hu : moveVec ψ q.1.1 q.1.2 ∈ verticalSpace τ₀.M (movePoint ψ q.1.1) := by
      refine (hvert _ hy _).2 ?_
      rw [hright, hpt]
      exact q.2.2
    refine ⟨⟨(movePoint ψ q.1.1, moveVec ψ q.1.1 q.1.2), hy, hu⟩, ?_⟩
    refine Prod.ext rfl ?_
    show τ.total _ = σ.total q
    rw [htot]
    exact σ.total_congr (Prod.ext (hpt _) (hright _ _))

/-- The image of a structured simplex under a map of graphs which, on the coordinates of the
simplex, is a smooth map of the positions that extends to a fibrewise diffeomorphism in `N`
coordinates: `i` pads the positions of `ℝ^r` to `ℝ^N` and `j` those of `ℝ^R`. -/
theorem exists_strSimplex_map (σ : StrSimplex F E r n d k l) (hr : r ≤ N)
    {f : Ambient r d l → Fin R → ℝ} (hf : ContDiff ℝ ∞ f)
    {ψ φ : Ambient N d l → Fin N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    (hψφ : ∀ e, ψ (φ e, e.2) = e.1) (hφψ : ∀ e, φ (ψ e, e.2) = e.1)
    (i : (Fin r → ℝ) →L[ℝ] Fin N → ℝ) (hi : ∀ v, extendZero N (i v) = extendZero r v)
    (j : (Fin R → ℝ) →L[ℝ] Fin N → ℝ) (hj : ∀ v, extendZero N (j v) = extendZero R v)
    (hext : ∀ e : Ambient r d l, ψ (i e.1, e.2) = j (f e))
    (hb : Bornology.IsBounded ((fun x => f x.toAmbient) '' σ.M))
    {Φ : GraphInf F E d l → GraphInf F E d l}
    (hΦ : ∀ x ∈ σ.M, ∀ u ∈ verticalSpace σ.M x, ∀ v : TotalSpace F E,
      Φ ((x.toInf, (extendZero r u.1, u.2)), v) =
        (((movePoint f x).toInf, (extendZero R (moveVec f x u).1, u.2)), v)) :
    ∃ τ : StrSimplex F E N n d k l, τ.I = σ.I ∧ τ.graphInf = Φ '' σ.graphInf := by
  obtain ⟨σ', hI, hG⟩ := StrSimplex.exists_graphInf_eq hr σ
  have hpt : ∀ y ∈ σ'.M, ∃ x ∈ σ.M, y = (i x.1, x.2) := fun y hy => by
    have hy' : y.toInf ∈ (fun z : GraphInf F E d l => z.1.1) '' σ.graphInf := by
      rw [← hG, σ'.image_graphInf]
      exact ⟨y, hy, rfl⟩
    rw [σ.image_graphInf] at hy'
    obtain ⟨x, hx, he⟩ := hy'
    exact ⟨x, hx, Prod.ext (extendZero_injective N ((congrArg Prod.fst he).symm.trans (hi
      x.1).symm))
      (congrArg Prod.snd he).symm⟩
  have hbd : Bornology.IsBounded ((fun x => ψ x.toAmbient) '' σ'.M) := by
    refine (j.lipschitz.isBounded_image hb).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hpt y hy
    exact ⟨_, ⟨x, hx, rfl⟩, (hext x.toAmbient).symm⟩
  obtain ⟨τ, hτI, -, hτG⟩ := exists_strSimplex_diffeo σ' hψ hφ hψφ hφψ hbd
  refine ⟨τ, hτI.trans hI, ?_⟩
  have hvec : ∀ (x : Total r d l) (u : (Fin r → ℝ) × (Fin d → ℝ)),
      moveVec ψ (i x.1, x.2) (i u.1, u.2) = (j (moveVec f x u).1, u.2) := by
    intro x u
    let P : Ambient r d l →L[ℝ] Ambient N d l :=
      i.prodMap (ContinuousLinearMap.id ℝ ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
    have h1 := ((hψ.differentiable (by simp)) (P x.toAmbient)).hasFDerivAt.comp x.toAmbient
      P.hasFDerivAt
    have h2 := j.hasFDerivAt.comp x.toAmbient
      ((hf.differentiable (by simp)) x.toAmbient).hasFDerivAt
    have he : (fun e => j (f e)) = ψ ∘ P := funext fun e => (hext e).symm
    have h3 : HasFDerivAt (fun e => j (f e))
        ((fderiv ℝ ψ (P x.toAmbient)).comp P) x.toAmbient := he ▸ h1
    refine Prod.ext ?_ rfl
    exact congrArg (fun L => L (u.1, u.2, 0)) (h3.unique h2)
  have hstep : ∀ x ∈ σ.M, ∀ (y : Total N d l), y = (i x.1, x.2) →
      ∀ u ∈ verticalSpace σ.M x, ∀ (w : (Fin N → ℝ) × (Fin d → ℝ)), w = (i u.1, u.2) →
      ∀ v : TotalSpace F E,
        ((((movePoint ψ y).toInf, (extendZero N (moveVec ψ y w).1, w.2)), v) :
            GraphInf F E d l) = Φ ((x.toInf, (extendZero r u.1, u.2)), v) := by
    intro x hx y hy u hu w hw v
    subst hy hw
    rw [hΦ x hx u hu v, hvec]
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext (hj _) rfl)) rfl
    show extendZero N (ψ (i x.1, x.toAmbient.2)) = extendZero R (f x.toAmbient)
    rw [show ψ (i x.1, x.toAmbient.2) = j (f x.toAmbient) from hext x.toAmbient, hj]
  have hsame : ∀ (q' : verticalBundle σ'.M) (q : verticalBundle σ.M),
      (((q'.1.1.toInf, (extendZero N q'.1.2.1, q'.1.2.2)), σ'.total q') : GraphInf F E d l) =
        ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), σ.total q) →
      q'.1.1 = (i q.1.1.1, q.1.1.2) ∧ q'.1.2 = (i q.1.2.1, q.1.2.2) ∧ σ'.total q' = σ.total q := by
    intro q' q h
    exact ⟨Prod.ext (extendZero_injective N
        ((congrArg (fun z => z.1.1.1) h).trans (hi _).symm)) (congrArg (fun z => z.1.1.2) h),
      Prod.ext (extendZero_injective N
        ((congrArg (fun z => z.1.2.1) h).trans (hi _).symm)) (congrArg (fun z => z.1.2.2) h),
      congrArg Prod.snd h⟩
  rw [hτG]
  ext z
  constructor
  · rintro ⟨q', rfl⟩
    have hq' : ((q'.1.1.toInf, (extendZero N q'.1.2.1, q'.1.2.2)), σ'.total q') ∈ σ.graphInf :=
      hG ▸ ⟨q', rfl⟩
    obtain ⟨q, hq⟩ := hq'
    obtain ⟨h1, h2, h3⟩ := hsame q' q hq.symm
    exact ⟨_, ⟨q, rfl⟩, by simp only [h3]; exact (hstep _ q.2.1 _ h1 _ q.2.2 _ h2 _).symm⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    have hq : ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), σ.total q) ∈ σ'.graphInf :=
      hG.symm ▸ ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := hq
    obtain ⟨h1, h2, h3⟩ := hsame q' q hq'
    exact ⟨q', by simp only [h3]; exact hstep _ q.2.1 _ h1 _ q.2.2 _ h2 _⟩

section Affine

variable {P : Type*}

/-- Positions of `ℝ^r` padded with zeros in front of or behind, as positions of `ℝ^N`. -/
def pad (r N : ℕ) : (Fin r → ℝ) →L[ℝ] Fin N → ℝ :=
  ContinuousLinearMap.pi fun a =>
    if h : (a : ℕ) < r then ContinuousLinearMap.proj ⟨a, h⟩ else 0

/-- Padding with zeros does not change the sequence. -/
theorem extendZero_pad {r N : ℕ} (h : r ≤ N) (v : Fin r → ℝ) :
    extendZero N (pad r N v) = extendZero r v := by
  funext a
  unfold extendZero pad
  by_cases ha : a < r
  · simp [ha, ha.trans_le h]
  · by_cases haN : a < N <;> simp [ha, haN]

/-- The first `r` positions and the next `R`, separately. -/
def splitCoord (r R : ℕ) : (Fin (r + R) → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin R → ℝ) :=
  (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Fin.castAdd R a)).prod
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Fin.natAdd r a))

/-- `R` positions followed by `r`. -/
def joinCoord (r R : ℕ) : ((Fin R → ℝ) × (Fin r → ℝ)) →L[ℝ] Fin (r + R) → ℝ :=
  ContinuousLinearMap.pi fun a =>
    Fin.addCases
      (fun b => (ContinuousLinearMap.proj b).comp
        (ContinuousLinearMap.fst ℝ (Fin R → ℝ) (Fin r → ℝ)))
      (fun b => (ContinuousLinearMap.proj b).comp
        (ContinuousLinearMap.snd ℝ (Fin R → ℝ) (Fin r → ℝ)))
      (Fin.cast (Nat.add_comm r R) a)

/-- Splitting the positions is injective. -/
theorem splitCoord_injective (r R : ℕ) : Function.Injective (splitCoord r R) := fun v w h => by
  funext a
  induction a using Fin.addCases with
  | left b => exact congrFun (congrArg Prod.fst h) b
  | right b => exact congrFun (congrArg Prod.snd h) b

/-- Joining positions is injective. -/
theorem joinCoord_injective (r R : ℕ) : Function.Injective (joinCoord r R) := fun v w h => by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · simpa [joinCoord] using congrFun h (Fin.cast (Nat.add_comm R r) (Fin.castAdd r b))
  · simpa [joinCoord] using congrFun h (Fin.cast (Nat.add_comm R r) (Fin.natAdd R b))

/-- The transpose of a linear map in coordinates. -/
def transposeMap (A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ) : (Fin R → ℝ) →L[ℝ] Fin r → ℝ :=
  ContinuousLinearMap.pi fun a =>
    ∑ b : Fin R, A (Pi.single a 1) b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R => ℝ) b

/-- The transpose is adjoint. -/
theorem sum_transposeMap (A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ) (x : Fin r → ℝ) (y : Fin R → ℝ) :
    ∑ a, x a * transposeMap A y a = ∑ b, A x b * y b := by
  have hx : ∀ b, A x b = ∑ a, x a * A (Pi.single a 1) b := fun b => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp
  simp only [transposeMap, ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hx,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- An injective linear map extends to an endomorphism of the positions in more coordinates. -/
def extendMap (A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ) : (Fin (r + R) → ℝ) →L[ℝ] Fin (r + R) → ℝ :=
  (joinCoord r R).comp
    (((A.comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin R → ℝ)) +
      ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin R → ℝ)).prod
        ((transposeMap A).comp (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin R → ℝ)))).comp
      (splitCoord r R))

/-- The extension of an injective map is injective. -/
theorem extendMap_injective {A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ} (hA : Function.Injective A) :
    Function.Injective (extendMap A) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := joinCoord_injective r R (hv.trans (map_zero _).symm)
  apply splitCoord_injective r R
  rw [map_zero]
  set x := (splitCoord r R v).1 with hxdef
  set y := (splitCoord r R v).2 with hydef
  have h1 : A x + y = 0 := congrArg Prod.fst h
  have h2 : transposeMap A y = 0 := congrArg Prod.snd h
  have hxy : y = -A x := eq_neg_of_add_eq_zero_right h1
  have h3 : ∑ b, y b * y b = 0 := by
    have := sum_transposeMap A x y
    rw [h2] at this
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
    calc ∑ b, y b * y b = -∑ b, A x b * y b := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun b _ => by rw [congrFun hxy b, Pi.neg_apply]; ring
      _ = 0 := by rw [← this, neg_zero]
  have hy : y = 0 := funext fun b => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (y b)).1 h3 b (Finset.mem_univ b))
  have hx : x = 0 := (injective_iff_map_eq_zero A).1 hA x (by rw [← h1, hy, add_zero])
  exact Prod.ext hx hy

/-- On padded positions the extension is the map. -/
theorem extendMap_pad (A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ) (x : Fin r → ℝ) :
    extendMap A (pad r (r + R) x) = pad R (r + R) (A x) := by
  have hs : splitCoord r R (pad r (r + R) x) = (x, 0) :=
    Prod.ext (funext fun a => by simp [splitCoord, pad]) (funext fun a => by simp [splitCoord, pad])
  show joinCoord r R
    (A (splitCoord r R (pad r (r + R) x)).1 + (splitCoord r R (pad r (r + R) x)).2,
      transposeMap A (splitCoord r R (pad r (r + R) x)).2) = _
  rw [hs, add_zero, map_zero]
  funext a
  obtain ⟨a', rfl⟩ : ∃ a', Fin.cast (Nat.add_comm R r) a' = a := ⟨Fin.cast (Nat.add_comm r R) a,
    rfl⟩
  induction a' using Fin.addCases with
  | left b => simp [joinCoord, pad]
  | right b => simp [joinCoord, pad]

/-- The extension depends smoothly on the map. -/
theorem contDiff_extendMap [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → (Fin r → ℝ) →L[ℝ] Fin R → ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ fun q => extendMap (A q) := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  show ContDiff ℝ ∞ fun q => joinCoord r R
    (A q (splitCoord r R v).1 + (splitCoord r R v).2, transposeMap (A q) (splitCoord r R v).2)
  refine (joinCoord r R).contDiff.comp (((hA.clm_apply contDiff_const).add contDiff_const).prodMk
    (contDiff_pi.2 fun a => ?_))
  simp only [transposeMap, ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact ContDiff.sum fun b _ => ((contDiff_apply ℝ ℝ b).comp (hA.clm_apply contDiff_const)).mul
    contDiff_const

/-- The inverse of a smooth family of injective endomorphisms is smooth. -/
theorem contDiff_inverse_of_injective [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P → (Fin N → ℝ) →L[ℝ] Fin N → ℝ} (hB : ContDiff ℝ ∞ B)
    (hinj : ∀ q, Function.Injective (B q)) : ContDiff ℝ ∞ fun q => (B q).inverse := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  let e := (LinearEquiv.ofInjectiveEndo (B q).toLinearMap (hinj q)).toContinuousLinearEquiv
  have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
  rw [show (e : (Fin N → ℝ) →L[ℝ] Fin N → ℝ) = B q from rfl] at h
  exact h.comp q hB.contDiffAt

/-- The image of a structured simplex under injective affine maps of the positions that depend
smoothly on the times and the parameters, if it is bounded, read in `ℝ^∞`. -/
theorem exists_strSimplex_affine (σ : StrSimplex F E r n d k l)
    {A : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → (Fin r → ℝ) →L[ℝ] Fin R → ℝ} (hA : ContDiff ℝ ∞ A)
    (hinj : ∀ q, Function.Injective (A q))
    {b : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Fin R → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbd : Bornology.IsBounded
      ((fun x : Total r d l => A (x.2.1, x.2.2.1) x.1 + b (x.2.1, x.2.2.1)) '' σ.M))
    {Φ : GraphInf F E d l → GraphInf F E d l}
    (hΦ : ∀ x ∈ σ.M, ∀ u ∈ verticalSpace σ.M x, ∀ v : TotalSpace F E,
      Φ ((x.toInf, (extendZero r u.1, u.2)), v) =
        ((((extendZero R (A (x.2.1, x.2.2.1) x.1 + b (x.2.1, x.2.2.1)), x.2) : TotalInf d l),
          (extendZero R (moveVec (fun e : Ambient r d l => A e.2 e.1 + b e.2) x u).1, u.2)), v)) :
    ∃ τ : StrSimplex F E (r + R) n d k l, τ.I = σ.I ∧ τ.graphInf = Φ '' σ.graphInf := by
  have hB := contDiff_extendMap hA
  have hBi := contDiff_inverse_of_injective hB fun q => extendMap_injective (hinj q)
  have hj := (pad R (r + R)).contDiff.comp hb
  let ψ : Ambient (r + R) d l → Fin (r + R) → ℝ :=
    fun e => extendMap (A e.2) e.1 + pad R (r + R) (b e.2)
  let φ : Ambient (r + R) d l → Fin (r + R) → ℝ :=
    fun e => (extendMap (A e.2)).inverse (e.1 - pad R (r + R) (b e.2))
  have hinv : ∀ q v, extendMap (A q) ((extendMap (A q)).inverse v) = v ∧
      (extendMap (A q)).inverse (extendMap (A q) v) = v := fun q v => by
    let e := (LinearEquiv.ofInjectiveEndo (extendMap (A q)).toLinearMap
      (extendMap_injective (hinj q))).toContinuousLinearEquiv
    rw [show extendMap (A q) = (e : (Fin (r + R) → ℝ) →L[ℝ] Fin (r + R) → ℝ) from rfl,
      ContinuousLinearMap.inverse_equiv]
    exact ⟨e.apply_symm_apply v, e.symm_apply_apply v⟩
  refine exists_strSimplex_map σ (Nat.le_add_right r R)
    (f := fun e => A e.2 e.1 + b e.2)
    (((hA.comp contDiff_snd).clm_apply contDiff_fst).add (hb.comp contDiff_snd))
    (ψ := ψ) (φ := φ) (((hB.comp contDiff_snd).clm_apply contDiff_fst).add (hj.comp contDiff_snd))
    ((hBi.comp contDiff_snd).clm_apply (contDiff_fst.sub (hj.comp contDiff_snd)))
    (fun e => ?_) (fun e => ?_) (pad r (r + R)) (extendZero_pad (Nat.le_add_right r R))
    (pad R (r + R)) (extendZero_pad (Nat.le_add_left R r)) (fun e => ?_) hbd hΦ
  · simp only [ψ, φ, (hinv _ _).1, sub_add_cancel]
  · simp only [ψ, φ, add_sub_cancel_right, (hinv _ _).2]
  · simp only [ψ, extendMap_pad, map_add]

end Affine

/-- The image of a tuple under a map of graphs that moves each of its simplices to a simplex and
is injective on the points of the tuple. -/
theorem exists_stableStrTuple_map (p : StableStrTuple F E n d m k l)
    {Φ : GraphInf F E d l → GraphInf F E d l} (P : TotalInf d l → TotalInf d l)
    (hP : ∀ z, (Φ z).1.1 = P z.1.1)
    (hinj : Set.InjOn P (⋃ β, GraphInf.support F E (p.1.2 β)))
    (h : ∀ r : ℕ, ∃ R : ℕ, ∀ σ : StrSimplex F E r n d k l, σ.I = p.1.1 →
      (∃ β, σ.graphInf = p.1.2 β) →
        ∃ τ : StrSimplex F E R n d k l, τ.I = σ.I ∧ τ.graphInf = Φ '' σ.graphInf) :
    ∃ p' : StableStrTuple F E n d m k l, p'.1.1 = p.1.1 ∧ ∀ β, p'.1.2 β = Φ '' p.1.2 β := by
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := p.2
  obtain ⟨R, hR⟩ := h r
  refine ⟨⟨(p.1.1, fun β => Φ '' p.1.2 β), ⟨⟨R, fun β => ?_⟩, fun β β' hne => ?_⟩⟩, rfl,
    fun β => rfl⟩
  · obtain ⟨σ, hI, hG⟩ := hσ β
    obtain ⟨τ, hτI, hτG⟩ := hR σ hI ⟨β, hG⟩
    exact ⟨τ, hτI.trans hI, hτG.trans (by rw [hG])⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨z', hz', rfl⟩, he⟩
    change (Φ z').1.1 = (Φ z).1.1 at he
    rw [hP, hP] at he
    have heq := hinj (Set.mem_iUnion.2 ⟨β', z', hz', rfl⟩) (Set.mem_iUnion.2 ⟨β, z, hz, rfl⟩) he
    exact Set.disjoint_left.1 (hdisj hne) ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩

end CobordismSingularities.Reduction
