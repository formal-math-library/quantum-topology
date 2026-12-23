import Canon.CobordismSingularities.Structured.Stratum
import Canon.CobordismSingularities.Reduction.Proofs.Move

/-!
# Moving doubles and framings of strata

Injective affine maps of the positions that depend smoothly on the parameters of the simplex move
a double to a family of bordisms, with the vertical vectors moved by the linear parts, and carry
a framing of the part in one orthant to one of the part in another when they match the orthants.
The framing may be a structure in any bundle.

## Main results

* `CobordismSingularities.Reduction.exists_pBordSimplex_affine`: the moved family.
* `CobordismSingularities.Reduction.isBundleGraph_affine`: the moved framing.
* `CobordismSingularities.Reduction.exists_moved_family`: disjoint doubles with framings moved by
  injective affine maps of `ℝ^∞`.
-/

open scoped ContDiff
open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Reduction

variable {r N R n d j l : ℕ} {k : Fin d → ℕ}

/-- Padding a space of positions into itself changes nothing. -/
theorem pad_self (r : ℕ) (v : Fin r → ℝ) : pad r r v = v :=
  extendZero_injective r (extendZero_pad le_rfl v)

/-- Padding by one more coordinate. -/
theorem pad_succ_apply_castSucc (h : r ≤ N) (v : Fin r → ℝ) :
    (fun a : Fin N => pad r (N + 1) v a.castSucc) = pad r N v ∧
        pad r (N + 1) v (Fin.last N) = 0 := by
  refine ⟨funext fun a => ?_, ?_⟩
  · by_cases ha : (a : ℕ) < r <;> simp [pad, ha]
  · simp [pad, not_lt.2 h]

/-- A family regarded in more coordinates, with its points and vertical vectors. -/
theorem exists_pBordSimplex_pad (σ : PBordSimplex r n d k l) (h : r ≤ N) :
    ∃ τ : PBordSimplex N n d k l, τ.I = σ.I ∧
      τ.M = (fun x : Total r d l => (pad r N x.1, x.2)) '' σ.M ∧
      ∀ x ∈ σ.M, (verticalSpace τ.M (pad r N x.1, x.2) : Set ((Fin N → ℝ) × (Fin d → ℝ))) =
        (fun u : (Fin r → ℝ) × (Fin d → ℝ) => (pad r N u.1, u.2)) ''
          (verticalSpace σ.M x : Set ((Fin r → ℝ) × (Fin d → ℝ))) := by
  induction N, h using Nat.le_induction with
  | base =>
    exact ⟨σ, rfl, by simp [pad_self], fun x _ => by simp [pad_self]⟩
  | succ N hN ih =>
    obtain ⟨τ, hI, hM, hV⟩ := ih
    have hdrop : ∀ x : Total r d l,
        (Total.dropLast (pad r (N + 1) x.1, x.2) : Total N d l) = (pad r N x.1, x.2) :=
      fun x => Prod.ext (pad_succ_apply_castSucc hN x.1).1 rfl
    have hmem : ∀ x ∈ σ.M, ((pad r (N + 1) x.1, x.2) : Total (N + 1) d l) ∈ τ.stabilize.M :=
      fun x hx => ⟨by
        rw [hdrop, hM]
        exact ⟨x, hx, rfl⟩, (pad_succ_apply_castSucc hN x.1).2⟩
    refine ⟨τ.stabilize, hI, Set.ext fun y => ⟨fun hy => ?_, fun ⟨x, hx, he⟩ => he ▸ hmem x hx⟩,
      fun x hx => Set.ext fun w => ?_⟩
    · obtain ⟨x, hx, he⟩ := hM ▸ hy.1
      have he1 : pad r N x.1 = fun a : Fin N => y.1 a.castSucc := congrArg Prod.fst he
      have he2 : x.2 = y.2 := congrArg (fun z : Total N d l => z.2) he
      refine ⟨x, hx, Prod.ext (funext fun a => ?_) he2⟩
      induction a using Fin.lastCases with
      | last => exact (pad_succ_apply_castSucc hN x.1).2.trans hy.2.symm
      | cast a => exact (congrFun (pad_succ_apply_castSucc hN x.1).1 a).trans (congrFun he1 a)
    · rw [SetLike.mem_coe, τ.mem_verticalSpace_stabilize (hmem x hx), hdrop, ← SetLike.mem_coe,
        hV x hx]
      constructor
      · rintro ⟨⟨u, hu, he⟩, hw⟩
        refine ⟨u, hu, Prod.ext (funext fun a => ?_) (congrArg Prod.snd he :)⟩
        induction a using Fin.lastCases with
        | last => exact (pad_succ_apply_castSucc hN u.1).2.trans hw.symm
        | cast a =>
          exact (congrFun (pad_succ_apply_castSucc hN u.1).1 a).trans
            (congrFun (congrArg Prod.fst he) a)
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu, Prod.ext (pad_succ_apply_castSucc hN u.1).1.symm rfl⟩,
          (pad_succ_apply_castSucc hN u.1).2⟩

/-- A map of the positions that is affine at each parameter of the simplex and does not depend
on the times, in padded coordinates. -/
def affineMove (A : (Fin (l + 1) → ℝ) → (Fin r → ℝ) →L[ℝ] Fin R → ℝ)
    (b : (Fin (l + 1) → ℝ) → Fin R → ℝ) (e : Ambient r d l) : Fin (r + R) → ℝ :=
  pad R (r + R) (A e.2.2 e.1 + b e.2.2)

variable {A : (Fin (l + 1) → ℝ) → (Fin r → ℝ) →L[ℝ] Fin R → ℝ}
  {b : (Fin (l + 1) → ℝ) → Fin R → ℝ}

/-- It is smooth. -/
theorem contDiff_affineMove (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (affineMove (d := d) A b) :=
  (pad R (r + R)).contDiff.comp
    (((hA.comp (contDiff_snd.comp contDiff_snd)).clm_apply contDiff_fst).add
      (hb.comp (contDiff_snd.comp contDiff_snd)))

/-- It moves vertical vectors by the linear part. -/
theorem moveVec_affineMove (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b) (x : Total r d l)
    (u : (Fin r → ℝ) × (Fin d → ℝ)) :
    moveVec (affineMove A b) x u = (pad R (r + R) (A x.2.2.1 u.1), u.2) := by
  let ι : ((Fin r → ℝ) × (Fin d → ℝ)) → Ambient r d l :=
    fun v => (x.1 + v.1, x.2.1 + v.2, x.2.2.1)
  have hι : HasFDerivAt ι (vecIncl r d l) 0 :=
    ((hasFDerivAt_fst).const_add x.1).prodMk
      ((hasFDerivAt_snd.const_add x.2.1).prodMk (hasFDerivAt_const x.2.2.1 0))
  have hι0 : ι 0 = x.toAmbient := by simp [ι, Total.toAmbient]
  have h1 : HasFDerivAt (affineMove A b ∘ ι)
      ((fderiv ℝ (affineMove A b) x.toAmbient).comp (vecIncl r d l)) 0 := by
    have h := (((contDiff_affineMove (d := d) hA hb).differentiable (by simp))
      (ι 0)).hasFDerivAt.comp 0 hι
    rwa [hι0] at h
  let L : ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] Fin (r + R) → ℝ :=
    (pad R (r + R)).comp ((A x.2.2.1).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin d → ℝ)))
  have h2 : HasFDerivAt (affineMove A b ∘ ι) L 0 := by
    have he : affineMove A b ∘ ι =
        fun v => L v + pad R (r + R) (A x.2.2.1 x.1 + b x.2.2.1) := by
      funext v
      simp [affineMove, ι, L, map_add]
      abel
    rw [he]
    exact L.hasFDerivAt.add_const _
  exact Prod.ext (congrArg (fun T => T u) (h1.unique h2)) rfl

/-- A family moved by injective affine maps of the positions depending smoothly on the parameters,
with bounded image: its points, its vertical vectors and a smooth left inverse. -/
theorem exists_pBordSimplex_affine (σ : PBordSimplex r n d k l) (hA : ContDiff ℝ ∞ A)
    (hinj : ∀ q, Function.Injective (A q)) (hb : ContDiff ℝ ∞ b)
    (hbd : Bornology.IsBounded ((fun x : Total r d l => A x.2.2.1 x.1 + b x.2.2.1) '' σ.M)) :
    ∃ (τ : PBordSimplex (r + R) n d k l) (g : Ambient (r + R) d l → Fin r → ℝ),
      ContDiff ℝ ∞ g ∧ (∀ e, g (affineMove A b e, e.2) = e.1) ∧ τ.I = σ.I ∧
      τ.M = movePoint (affineMove A b) '' σ.M ∧
      ∀ x ∈ σ.M, (verticalSpace τ.M (movePoint (affineMove A b) x) :
          Set ((Fin (r + R) → ℝ) × (Fin d → ℝ))) =
        moveVec (affineMove A b) x '' (verticalSpace σ.M x : Set ((Fin r → ℝ) × (Fin d → ℝ))) := by
  have hA' : ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) => A q.2 := hA.comp contDiff_snd
  have hB := contDiff_extendMap hA'
  have hBi := contDiff_inverse_of_injective hB fun q => extendMap_injective (hinj q.2)
  have hj : ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) => pad R (r + R) (b q.2) :=
    (pad R (r + R)).contDiff.comp (hb.comp contDiff_snd)
  let ψ : Ambient (r + R) d l → Fin (r + R) → ℝ :=
    fun e => extendMap (A e.2.2) e.1 + pad R (r + R) (b e.2.2)
  let φ : Ambient (r + R) d l → Fin (r + R) → ℝ :=
    fun e => (extendMap (A e.2.2)).inverse (e.1 - pad R (r + R) (b e.2.2))
  have hψ : ContDiff ℝ ∞ ψ :=
    ((hB.comp contDiff_snd).clm_apply contDiff_fst).add (hj.comp contDiff_snd)
  have hφ : ContDiff ℝ ∞ φ :=
    (hBi.comp contDiff_snd).clm_apply (contDiff_fst.sub (hj.comp contDiff_snd))
  have hinv : ∀ q v, extendMap (A q) ((extendMap (A q)).inverse v) = v ∧
      (extendMap (A q)).inverse (extendMap (A q) v) = v := fun q v => by
    let e := (LinearEquiv.ofInjectiveEndo (extendMap (A q)).toLinearMap
      (extendMap_injective (hinj q))).toContinuousLinearEquiv
    rw [show extendMap (A q) = (e : (Fin (r + R) → ℝ) →L[ℝ] Fin (r + R) → ℝ) from rfl,
      ContinuousLinearMap.inverse_equiv]
    exact ⟨e.apply_symm_apply v, e.symm_apply_apply v⟩
  have hψφ : ∀ e, ψ (φ e, e.2) = e.1 := fun e => by
    simp only [ψ, φ, (hinv _ _).1, sub_add_cancel]
  have hφψ : ∀ e, φ (ψ e, e.2) = e.1 := fun e => by
    simp only [ψ, φ, add_sub_cancel_right, (hinv _ _).2]
  obtain ⟨σ', hI', hM', hV'⟩ := exists_pBordSimplex_pad σ (Nat.le_add_right r R)
  let ι : Total r d l → Total (r + R) d l := fun x => (pad r (r + R) x.1, x.2)
  have hext : ∀ x, movePoint ψ (ι x) = movePoint (affineMove A b) x := fun x => Prod.ext (by
    show extendMap (A x.2.2.1) (pad r (r + R) x.1) + pad R (r + R) (b x.2.2.1) =
      pad R (r + R) (A x.2.2.1 x.1 + b x.2.2.1)
    rw [extendMap_pad, map_add]) rfl
  have hvecψ : ∀ (x : Total r d l) (u : (Fin r → ℝ) × (Fin d → ℝ)),
      moveVec ψ (ι x) (pad r (r + R) u.1, u.2) = moveVec (affineMove A b) x u := fun x u => by
    rw [moveVec_affineMove hA hb]
    let P : Ambient r d l →L[ℝ] Ambient (r + R) d l :=
      (pad r (r + R)).prodMap (ContinuousLinearMap.id ℝ ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
    have h1 := ((hψ.differentiable (by simp)) (P x.toAmbient)).hasFDerivAt.comp x.toAmbient
      P.hasFDerivAt
    have he : ψ ∘ P = affineMove A b := funext fun e => by
      show extendMap (A e.2.2) (pad r (r + R) e.1) + pad R (r + R) (b e.2.2) = affineMove A b e
      rw [extendMap_pad, affineMove, map_add]
    rw [he] at h1
    rw [← moveVec_affineMove hA hb x u]
    refine Prod.ext ?_ rfl
    exact (congrArg (fun L => L (u.1, u.2, 0)) h1.fderiv).symm
  have hs : ∀ x u, ∃ v, fderiv ℝ φ x (v, 0) = u := by
    intro x u
    have hd := ((hφ.differentiable (by simp)) (ψ (φ x, x.2), x.2)).hasFDerivAt.comp (φ x, x.2)
      (((hψ.differentiable (by simp)) (φ x, x.2)).hasFDerivAt.prodMk hasFDerivAt_snd)
    have hfst : HasFDerivAt (fun e : Ambient (r + R) d l => φ (ψ e, e.2))
        (ContinuousLinearMap.fst ℝ (Fin (r + R) → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
        (φ x, x.2) := by
      simp only [hφψ]
      exact hasFDerivAt_fst
    refine ⟨fderiv ℝ ψ (φ x, x.2) (u, 0), ?_⟩
    have h := congrArg (fun L => L (u, 0)) (hd.unique hfst)
    simp only [hψφ] at h
    exact h
  have hpt : ∀ x, movePoint φ (movePoint ψ x) = x := fun x => Prod.ext (hφψ x.toAmbient) rfl
  have hpt' : ∀ x, movePoint ψ (movePoint φ x) = x := fun x => Prod.ext (hψφ x.toAmbient) rfl
  have hM : Total.fibreMap φ ⁻¹' σ'.M = movePoint (affineMove A b) '' σ.M := by
    ext y
    constructor
    · intro hy
      have hy' : movePoint φ y ∈ ι '' σ.M := hM' ▸ hy
      obtain ⟨x, hx, he⟩ := hy'
      exact ⟨x, hx, by rw [← hext, he, hpt']⟩
    · rintro ⟨x, hx, rfl⟩
      show movePoint φ (movePoint (affineMove A b) x) ∈ σ'.M
      rw [← hext, hpt, hM']
      exact ⟨x, hx, rfl⟩
  have hbd' : Bornology.IsBounded (Prod.fst '' (Total.fibreMap φ ⁻¹' σ'.M)) := by
    rw [hM, Set.image_image]
    refine ((pad R (r + R)).lipschitz.isBounded_image hbd).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨σ'.fibrePreimage φ hφ hs hbd', fun e => (splitCoord r R (φ e)).1,
    contDiff_fst.comp ((splitCoord r R).contDiff.comp hφ), fun e => ?_, hI', hM, fun x hx => ?_⟩
  · have h : affineMove A b e = ψ (pad r (r + R) e.1, e.2) := by
      show pad R (r + R) (A e.2.2 e.1 + b e.2.2) =
        extendMap (A e.2.2) (pad r (r + R) e.1) + pad R (r + R) (b e.2.2)
      rw [extendMap_pad, map_add]
    show (splitCoord r R (φ (affineMove A b e, e.2))).1 = e.1
    rw [h, hφψ]
    exact funext fun a => by simp [splitCoord, pad]
  · have hιx : ι x ∈ σ'.M := hM' ▸ ⟨x, hx, rfl⟩
    have hmem := mem_verticalSpace_fibrePreimage σ' hφ hs
      (x := movePoint (affineMove A b) x) (by rw [← hext, hpt]; exact hιx)
    ext w
    rw [SetLike.mem_coe]
    constructor
    · intro hw
      have h := (hmem w).1 hw
      rw [← hext, hpt] at h
      obtain ⟨u, hu, he⟩ := (Set.ext_iff.1 (hV' x hx) _).1 h
      refine ⟨u, hu, ?_⟩
      rw [← hvecψ, show ((pad r (r + R)) u.1, u.2) = _ from he]
      have h' := moveVec_moveVec hφ hψ hψφ (movePoint (affineMove A b) x) w
      rwa [← hext, hpt] at h'
    · rintro ⟨u, hu, rfl⟩
      refine (hmem _).2 ?_
      have h' : moveVec φ (movePoint ψ (ι x)) (moveVec ψ (ι x) (pad r (r + R) u.1, u.2)) =
          (pad r (r + R) u.1, u.2) := moveVec_moveVec hψ hφ hφψ _ _
      rw [hvecψ, hext] at h'
      rw [h', ← hext, hpt]
      exact (Set.ext_iff.1 (hV' x hx) _).2 ⟨u, hu, rfl⟩

/-- A framing moved by injective affine maps of the positions that match the two orthants: the
graph is moved by the map of graphs given on the points of the family. -/
theorem isBundleGraph_affine {B : Type} {E : B → Type}
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
    {K : Fin n → ℕ} {c c' : ℕ}
    {A : (Fin (l + 1) → ℝ) → (Fin r → ℝ) →L[ℝ] Fin R → ℝ}
    {b : (Fin (l + 1) → ℝ) → Fin R → ℝ} (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b)
    {σ : PBordSimplex r (n - j) n K l} {τ : PBordSimplex (r + R) (n - j) n K l}
    {g : Ambient (r + R) n l → Fin r → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgf : ∀ e, g (affineMove A b e, e.2) = e.1)
    (hM : τ.M = movePoint (affineMove A b) '' σ.M)
    (hV : ∀ x ∈ σ.M, (verticalSpace τ.M (movePoint (affineMove A b) x) :
          Set ((Fin (r + R) → ℝ) × (Fin n → ℝ))) =
        moveVec (affineMove A b) x '' (verticalSpace σ.M x : Set ((Fin r → ℝ) × (Fin n → ℝ))))
    (hc : ∀ x ∈ σ.M, (∀ p : Fin (r + R), (p : ℕ) < c' → 0 ≤ affineMove A b x.toAmbient p) ↔
      ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p)
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} (hG : IsBundleGraph σ c G)
    {Φ : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l →
      GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l}
    (hΦ : ∀ q : cornerBundle σ.M c, ∀ v,
      Φ ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), v) =
        ((((extendZero R (A q.1.1.2.2.1 q.1.1.1 + b q.1.1.2.2.1), q.1.1.2) : TotalInf n l),
          (extendZero R (A q.1.1.2.2.1 q.1.2.1), q.1.2.2)), v)) :
    IsBundleGraph τ c' (Φ '' G) := by
  obtain ⟨F, hF, hlin, hGF⟩ := hG
  have hf := contDiff_affineMove (d := n) hA hb
  have hback : ∀ x, movePoint g (movePoint (affineMove A b) x) = x :=
    fun x => Prod.ext (hgf x.toAmbient) rfl
  have hvback : ∀ x u,
      moveVec g (movePoint (affineMove A b) x) (moveVec (affineMove A b) x u) = u :=
    moveVec_moveVec hf hg hgf
  have hφ : ∀ p : cornerBundle τ.M c',
      (movePoint g p.1.1, moveVec g p.1.1 p.1.2) ∈ cornerBundle σ.M c ∧
        p.1.1 = movePoint (affineMove A b) (movePoint g p.1.1) ∧
        p.1.2 = moveVec (affineMove A b) (movePoint g p.1.1) (moveVec g p.1.1 p.1.2) := by
    rintro ⟨⟨y, w⟩, ⟨hy, hw⟩, hpos⟩
    rw [hM] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨u, hu, rfl⟩ := (Set.ext_iff.1 (hV x hx) w).1 hw
    simp only [hback, hvback]
    exact ⟨⟨⟨hx, hu⟩, (hc x hx).1 hpos⟩, trivial, trivial⟩
  let φ : cornerBundle τ.M c' → cornerBundle σ.M c := fun p => ⟨_, (hφ p).1⟩
  have hφc : Continuous φ := Continuous.subtype_mk
    (((hg.continuous.comp (Total.continuous_toAmbient.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      ((continuous_moveVec hg).comp continuous_subtype_val)) _
  refine ⟨F ∘ φ, hF.comp hφc, fun y hy hpos => ?_, ?_⟩
  · rw [hM] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨a, e, he⟩ := hlin x hx ((hc x hx).1 hpos)
    let T : verticalSpace τ.M (movePoint (affineMove A b) x) ≃ₗ[ℝ] verticalSpace σ.M x :=
      { toFun := fun w => ⟨moveVec g (movePoint (affineMove A b) x) w.1, by
          obtain ⟨u, hu, he⟩ := (Set.ext_iff.1 (hV x hx) w.1).1 w.2
          rw [← he, hvback]
          exact hu⟩
        map_add' := fun u v => Subtype.ext (Prod.ext (by
          show fderiv ℝ g _ (u.1.1 + v.1.1, u.1.2 + v.1.2, 0) =
            fderiv ℝ g _ (u.1.1, u.1.2, 0) + fderiv ℝ g _ (v.1.1, v.1.2, 0)
          rw [← map_add]
          simp) rfl)
        map_smul' := fun s u => Subtype.ext (Prod.ext (by
          show fderiv ℝ g _ (s • u.1.1, s • u.1.2, 0) = s • fderiv ℝ g _ (u.1.1, u.1.2, 0)
          rw [← map_smul]
          simp) rfl)
        invFun := fun u => ⟨moveVec (affineMove A b) x u.1,
          (Set.ext_iff.1 (hV x hx) _).2 ⟨u.1, u.2, rfl⟩⟩
        left_inv := fun w => by
          obtain ⟨u, hu, he⟩ := (Set.ext_iff.1 (hV x hx) w.1).1 w.2
          refine Subtype.ext ?_
          show moveVec (affineMove A b) x (moveVec g _ w.1) = w.1
          rw [← he, hvback]
        right_inv := fun u => Subtype.ext (hvback x u.1) }
    refine ⟨a, T.trans e, fun q hq => ?_⟩
    obtain ⟨⟨y, w⟩, hqm⟩ := q
    change y = movePoint (affineMove A b) x at hq
    subst hq
    exact he (φ ⟨(_, w), hqm⟩) (hback x)
  · rw [hGF]
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      rw [hΦ q]
      have hp : (movePoint (affineMove A b) q.1.1, moveVec (affineMove A b) q.1.1 q.1.2) ∈
          cornerBundle τ.M c' := by
        refine ⟨⟨?_, (Set.ext_iff.1 (hV _ q.2.1.1) _).2 ⟨_, q.2.1.2, rfl⟩⟩,
          (hc _ q.2.1.1).2 q.2.2⟩
        rw [hM]
        exact ⟨_, q.2.1.1, rfl⟩
      refine ⟨⟨_, hp⟩, ?_⟩
      have hq : φ ⟨_, hp⟩ = q := Subtype.ext (Prod.ext (hback _) (hvback _ _))
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
      · exact extendZero_pad (Nat.le_add_left R r) _
      · show extendZero (r + R) (moveVec (affineMove A b) q.1.1 q.1.2).1 = _
        rw [moveVec_affineMove hA hb]
        exact extendZero_pad (Nat.le_add_left R r) _
      · exact congrArg F hq
    · rintro ⟨p, rfl⟩
      refine ⟨_, ⟨φ p, rfl⟩, ?_⟩
      rw [hΦ (φ p)]
      refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) rfl
      · show extendZero R _ = extendZero (r + R) p.1.1.1
        rw [(hφ p).2.1]
        exact (extendZero_pad (Nat.le_add_left R r) _).symm
      · exact (congrArg (fun x : Total (r + R) n l => x.2) (hφ p).2.1).symm
      · show extendZero R _ = extendZero (r + R) p.1.2.1
        rw [(hφ p).2.2, moveVec_affineMove hA hb]
        exact (extendZero_pad (Nat.le_add_left R r) _).symm
      · exact (congrArg Prod.snd (hφ p).2.2).symm

/-- A map of `ℝ^∞` at each parameter and one of its vectors, on graphs. -/
def moveTriple {X : Type} {F : Type} {E : X → Type} (P P₀ : ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ)
    (z : GraphInf F E d l) : GraphInf F E d l :=
  (((P z.1.1.2.2 z.1.1.1, z.1.1.2), (P₀ z.1.1.2.2 z.1.2.1, z.1.2.2)), z.2)

/-- Negating a coordinate commutes with the extension by zero. -/
theorem extendZero_update_neg (v : Fin r → ℝ) (p : Fin r) :
    extendZero r (Function.update v p (-(v p))) =
      Function.update (extendZero r v) p (-(extendZero r v p)) := by
  funext i
  by_cases hi : i = (p : ℕ)
  · subst hi
    simp [extendZero]
  · by_cases hr : i < r
    · simp [extendZero, hr, hi, Fin.ext_iff]
    · simp [extendZero, hr, hi]

/-- Disjoint doubles moved by injective affine maps of `ℝ^∞` that depend smoothly on the parameters
and keep them bounded: disjoint families, symmetric in the coordinates in which the moved points
are, with the framings moved along when the orthants match. -/
theorem exists_moved_family {B : Type} {E : B → Type}
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
    {K : Fin n → ℕ} {c c' m : ℕ} (S : ℕ → Prop)
    {I : ∀ i : Fin n, IntSimplex (K i) l} (σ : Fin m → PBordSimplex r (n - j) n K l)
    (hI : ∀ β, (σ β).I = I) (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    {P P₀ : ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}
    {A : (Fin (l + 1) → ℝ) → (Fin r → ℝ) →L[ℝ] Fin R → ℝ}
    {b : (Fin (l + 1) → ℝ) → Fin R → ℝ} (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b)
    (hAinj : ∀ q, Function.Injective (A q))
    (hP : ∀ (s : ExtSimplex l) v, extendZero R (A s.1 v + b s.1) = P s (extendZero r v))
    (hP₀ : ∀ (s : ExtSimplex l) v, extendZero R (A s.1 v) = P₀ s (extendZero r v))
    (hbd : ∀ β, Bornology.IsBounded
      ((fun x : Total r n l => A x.2.2.1 x.1 + b x.2.2.1) '' (σ β).M))
    (hsym : ∀ β, ∀ x ∈ (σ β).M, ∀ p, S p → ∃ x' ∈ (σ β).M, x'.2 = x.2 ∧
      P x.2.2 (extendZero r x'.1) = Function.update (P x.2.2 (extendZero r x.1)) p
        (-(P x.2.2 (extendZero r x.1) p)))
    (hcorner : ∀ β, ∀ x ∈ (σ β).M, (∀ p < c', 0 ≤ P x.2.2 (extendZero r x.1) p) ↔
      ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) :
    ∃ τ : Fin m → PBordSimplex (r + R) (n - j) n K l,
      Pairwise (Function.onFun Disjoint fun β => (τ β).M) ∧
      ∀ β, (τ β).I = I ∧
        (∀ y ∈ (τ β).M, ∀ p : Fin (r + R), S p →
          (Function.update y.1 p (-(y.1 p)), y.2) ∈ (τ β).M) ∧
        (∀ y ∈ (τ β).M, ∃ x ∈ (σ β).M, y.2 = x.2 ∧
          extendZero (r + R) y.1 = P x.2.2 (extendZero r x.1)) ∧
        ∀ G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l), IsBundleGraph (σ β) c G →
          IsBundleGraph (τ β) c' (moveTriple P P₀ '' G) := by
  choose τ g hg hgf hτI hτM hτV using fun β =>
    exists_pBordSimplex_affine (σ β) hA hAinj hb (hbd β)
  have hpt : ∀ x : Total r n l, extendZero (r + R) (affineMove A b x.toAmbient) =
      P x.2.2 (extendZero r x.1) := fun x =>
    (extendZero_pad (Nat.le_add_left R r) _).trans (hP x.2.2 x.1)
  refine ⟨τ, fun β β' hne => ?_, fun β => ⟨(hτI β).trans (hI β), ?_, ?_, fun G hG => ?_⟩⟩
  · show Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    have h2 : x'.2 = x.2 := congrArg (fun y : Total (r + R) n l => y.2) he
    have h1 : affineMove A b x'.toAmbient = affineMove A b x.toAmbient := congrArg Prod.fst he
    have h3 := hgf β x'.toAmbient
    rw [h1, show x'.toAmbient.2 = x.toAmbient.2 by
      simp only [Total.toAmbient, h2], hgf β x.toAmbient] at h3
    exact Set.disjoint_left.1 (hdisj hne) hx ((show x' = x from Prod.ext h3.symm h2) ▸ hx')
  · intro y hy p hp
    rw [hτM] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x', hx', h2, he⟩ := hsym β x hx p hp
    refine ⟨x', hx', Prod.ext (extendZero_injective _ ?_) h2⟩
    show extendZero (r + R) (affineMove A b x'.toAmbient) = _
    rw [hpt, h2, he, extendZero_update_neg]
    show _ = Function.update (extendZero (r + R) (affineMove A b x.toAmbient)) _
      (-(extendZero (r + R) (affineMove A b x.toAmbient) _))
    rw [hpt]
  · intro y hy
    rw [hτM] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl, hpt x⟩
  · refine isBundleGraph_affine hA hb (hg β) (hgf β) (hτM β) (hτV β) (fun x hx => ?_) hG
      fun q v => ?_
    · refine (Iff.trans ?_ (hcorner β x hx))
      have hb' : ∀ p, R ≤ p → P x.2.2 (extendZero r x.1) p = 0 := fun p hp => by
        rw [← hP x.2.2 x.1]
        simp [extendZero, not_lt.2 hp]
      constructor
      · intro h p hp
        rcases lt_or_ge p R with hR | hR
        · have h' := h ⟨p, by omega⟩ hp
          rw [show affineMove A b x.toAmbient ⟨p, by omega⟩ =
            extendZero (r + R) (affineMove A b x.toAmbient) p by
              simp [extendZero, show p < r + R by omega], hpt] at h'
          exact h'
        · rw [hb' p hR]
      · intro h p hp
        rw [show affineMove A b x.toAmbient p =
          extendZero (r + R) (affineMove A b x.toAmbient) p by simp [extendZero], hpt]
        exact h p hp
    · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
      · exact (hP q.1.1.2.2 q.1.1.1).symm
      · exact (hP₀ q.1.1.2.2 q.1.2.1).symm

end CobordismSingularities.Reduction
