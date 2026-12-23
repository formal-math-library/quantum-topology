/-
A reembedding is near each point the restriction of a smooth immersion of the ambient space.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Reembedding
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.StrHomeomorph

/-!
# Local extensions of reembeddings

Near a point of a family of bordisms, a reembedding of the family extends to a smooth map of the
ambient vector spaces with injective derivative: further coordinates take the values of a local
equation of the family, which is zero on it.

## Main definitions

* `HigherBord.imageMap R φ`: the first `R` coordinates of the map `φ`, over the simplex.

## Main results

* `HigherBord.IsReembedding.exists_extension`: the extension.
* `HigherBord.IsReembedding.exists_inverse`: its smooth inverse.
-/

open Filter Topology Function
open scoped ContDiff

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The first `R` coordinates in `ℝ^∞` of a point of `ℝ^∞ × ℝ^d`, with the heights. -/
def PointInf.truncate (R : ℕ) (p : PointInf d) : (Fin R → ℝ) × (Fin d → ℝ) :=
  (fun i => p.1 i, p.2)

/-- The first `R` coordinates in `ℝ^∞` of the map `φ`, over the simplex. -/
def imageMap (R : ℕ) (φ : Total r d l → PointInf d) (x : Total r d l) : Total R d l :=
  (((φ x).truncate R).1, ((φ x).truncate R).2, x.2.2)

/-- A function vanishing near a point of a family has a derivative that vanishes on the vertical
vectors. -/
theorem PBordSimplex.fderiv_eq_zero (σ : PBordSimplex r n d k l) {x : Total r d l} (hx : x ∈ σ.M)
    {c : ℕ} {G : Ambient r d l → Fin c → ℝ} (hG : ContDiff ℝ ∞ G)
    (h : ∀ᶠ e in 𝓝 x.toAmbient, e ∈ Total.toAmbient '' σ.M → G e = 0)
    {v : (Fin r → ℝ) × (Fin d → ℝ)} (hv : v ∈ verticalSpace σ.M x) :
    fderiv ℝ G x.toAmbient (v.1, v.2, 0) = 0 := by
  obtain ⟨-, c', F, -, hF, -⟩ := σ.submersion x hx
  exact fderiv_apply_eq_zero_of_mem_tangentSpace hF ⟨x, hx, rfl⟩ (hG.differentiable (by simp) _) h
    (fun z hz => hz.2 hz.1) hv

namespace IsReembedding

variable {σ : PBordSimplex r n d k l} {φ : Total r d l → PointInf d}
  {φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}

/-- Near a point of the family a reembedding extends to a smooth map of the ambient spaces with
injective derivative. -/
theorem exists_extension (h : IsReembedding σ φ φ') {N R : ℕ}
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) {x : Total r d l} (hx : x ∈ σ.M) :
    ∃ Φ : Ambient r d l → Ambient R d l, ContDiff ℝ ∞ Φ ∧
      Injective (fderiv ℝ Φ x.toAmbient) ∧ (∀ e w, (fderiv ℝ Φ e w).2.2 = w.2.2) ∧
      ∀ᶠ e in 𝓝 x.toAmbient, ∀ y ∈ σ.M, y.toAmbient = e →
        Φ e = (imageMap R φ y).toAmbient ∧ ∀ v ∈ verticalSpace σ.M y,
          fderiv ℝ Φ e (v.1, v.2, 0) = (((φ' y v).truncate R).1, (φ' y v).2, 0) := by
  subst hR
  obtain ⟨-, c, F, hc, hF, -⟩ := σ.submersion x hx
  rw [finrank_ambient] at hc
  obtain rfl : c = r + d + 1 - n := by omega
  choose G₁ hG₁ hG₁' using fun i => h.smooth_fst i x hx
  choose G₂ hG₂ hG₂' using fun a => h.smooth_snd a x hx
  obtain ⟨hFs, hFsur, U, hU, hxU, hMU⟩ := id hF
  let Φ : Ambient r d l → Ambient (N + (r + d + 1 - n)) d l := fun e =>
    (Fin.append (fun i : Fin N => G₁ i e) (F e), fun a => G₂ a e, e.2.2)
  have hΦ : ContDiff ℝ ∞ Φ := by
    refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_)
      ((contDiff_pi.2 fun a => hG₂ a).prodMk (contDiff_snd.comp contDiff_snd))
    induction i using Fin.addCases with
    | left i => simpa using hG₁ i
    | right i => simpa [Function.comp_def] using (contDiff_apply ℝ ℝ i).comp hFs
  have hd : ∀ e w (L : Ambient (N + (r + d + 1 - n)) d l →L[ℝ] ℝ),
      L (fderiv ℝ Φ e w) = fderiv ℝ (fun z => L (Φ z)) e w := fun e w L => by
    rw [show (fun z => L (Φ z)) = L ∘ Φ from rfl,
      fderiv_comp e L.differentiableAt (hΦ.differentiable (by simp) e), L.fderiv]
    rfl
  have hd₁ : ∀ e w (i : Fin N), (fderiv ℝ Φ e w).1 (Fin.castAdd _ i) = fderiv ℝ (G₁ i) e w := by
    intro e w i
    refine (hd e w ((ContinuousLinearMap.proj (Fin.castAdd _ i)).comp
      (ContinuousLinearMap.fst ℝ _ _))).trans ?_
    exact congrArg (fun g => fderiv ℝ g e w) (funext fun z => by simp [Φ])
  have hd₂ : ∀ e w i, (fderiv ℝ Φ e w).1 (Fin.natAdd N i) = fderiv ℝ F e w i := by
    intro e w i
    refine (hd e w ((ContinuousLinearMap.proj (Fin.natAdd N i)).comp
      (ContinuousLinearMap.fst ℝ _ _))).trans ?_
    refine (congrArg (fun g => fderiv ℝ g e w) (funext fun z => ?_)).trans
      (congrFun (congrArg DFunLike.coe (fderiv_apply (hFs.differentiable (by simp) e) i)) w)
    simp [Φ]
  have hd₃ : ∀ e w a, (fderiv ℝ Φ e w).2.1 a = fderiv ℝ (G₂ a) e w := fun e w a =>
    hd e w ((ContinuousLinearMap.proj a).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _)))
  have hd₄ : ∀ e w, (fderiv ℝ Φ e w).2.2 = w.2.2 := fun e w => funext fun a => by
    refine (hd e w ((ContinuousLinearMap.proj a).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _)))).trans ?_
    let L : Ambient r d l →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    exact congrArg (fun g : Ambient r d l →L[ℝ] ℝ => g w) (L.fderiv (x := e))
  refine ⟨Φ, hΦ, ?_, hd₄, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hw₃ : w.2.2 = 0 := (hd₄ x.toAmbient w).symm.trans (by rw [hw]; rfl)
    have hwF : fderiv ℝ F x.toAmbient w = 0 := funext fun i => by
      rw [← hd₂, hw]
      rfl
    have hwv : (w.1, w.2.1) ∈ verticalSpace σ.M x := by
      unfold verticalSpace
      rw [Submodule.mem_comap, tangentSpace_eq_ker hF ⟨x, hx, rfl⟩]
      exact (congrArg (fun t => fderiv ℝ F x.toAmbient (w.1, w.2.1, t)) hw₃.symm).trans hwF
    have hww : (w.1, w.2.1, 0) = w := Prod.ext rfl (Prod.ext rfl hw₃.symm)
    have := h.immersive x hx _ hwv (Prod.ext (funext fun i => ?_) (funext fun a => ?_))
    · exact Prod.ext (congrArg Prod.fst this :) (Prod.ext (congrArg Prod.snd this :) hw₃)
    · by_cases hi : i < N
      · refine (((hG₁' i).self_of_nhds x hx rfl).2 _ hwv).trans ?_
        rw [hww]
        refine (hd₁ x.toAmbient w ⟨i, hi⟩).symm.trans ?_
        rw [hw]
        rfl
      · exact (hN i (not_lt.1 hi) x hx).2 _ hwv
    · refine (((hG₂' a).self_of_nhds x hx rfl).2 _ hwv).trans ?_
      rw [hww, ← hd₃, hw]
      rfl
  · filter_upwards [eventually_all.2 fun i : Fin N => hG₁' i, eventually_all.2 hG₂',
      hU.eventually_mem hxU] with e he₁ he₂ heU y hy hye
    have hyM : y.toAmbient ∈ Total.toAmbient '' σ.M := ⟨y, hy, rfl⟩
    have hF0 : F e = 0 := ((Set.ext_iff.1 hMU e).1 ⟨hye ▸ hyM, heU⟩).1
    refine ⟨Prod.ext (funext fun i => ?_) (Prod.ext (funext fun a => ?_) ?_), fun v hv =>
      Prod.ext (funext fun i => ?_) (Prod.ext (funext fun a => ?_) (hd₄ _ _))⟩
    · induction i using Fin.addCases with
      | left i =>
        exact (Fin.append_left (fun i : Fin N => G₁ i e) (F e) i).trans (he₁ i y hy hye).1.symm
      | right i =>
        exact (Fin.append_right (fun i : Fin N => G₁ i e) (F e) i).trans
          ((congrFun hF0 i).trans (hN _ (Nat.le_add_right N i) y hy).1.symm)
    · exact (he₂ a y hy hye).1.symm
    · rw [← hye]
      rfl
    · induction i using Fin.addCases with
      | left i => exact (hd₁ _ _ i).trans ((he₁ i y hy hye).2 v hv).symm
      | right i =>
        refine (hd₂ _ _ i).trans (Eq.trans ?_ ((hN _ (Nat.le_add_right N i) y hy).2 v hv).symm)
        rw [← hye]
        refine congrFun (σ.fderiv_eq_zero hy hFs ?_ hv) i
        filter_upwards [hU.eventually_mem (hye ▸ heU : y.toAmbient ∈ U)] with z hzU hzM
        exact ((Set.ext_iff.1 hMU z).1 ⟨hzM, hzU⟩).1
    · exact (hd₃ _ _ a).trans ((he₂ a y hy hye).2 v hv).symm

end IsReembedding

end HigherBord
