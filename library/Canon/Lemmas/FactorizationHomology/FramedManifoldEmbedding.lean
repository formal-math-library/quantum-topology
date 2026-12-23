import Canon.Lemmas.FactorizationHomology.FramedEmbedding
import Canon.Lemmas.FactorizationHomology.FramedOperadFibre

/-!
# Framed embeddings between framed manifolds

## Main definitions and results

* `FactorizationHomology.isEmb1_linMap_iff`: cubes rectilinearly embedded in `ℝ^n` with a
  constant framing `A`.
* `FactorizationHomology.Emb1.cubesInLin`: such an embedding from a path of matrices from the
  identity to `A`.
* `FactorizationHomology.isEmb1_linShift_iff`: translations between two constant framings.
* `FactorizationHomology.Emb1.continuous_iff`: a family of framed embeddings is continuous
  exactly when its maps and its paths are jointly continuous.
* `FactorizationHomology.Emb1.continuous_translate`: the translations form a continuous family.
-/

universe w

open Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- A rectilinear map of cubes to `ℝ^n` with the constant framing `A`, together with paths of
matrices, is a framed embedding exactly when it is injective, the paths start at the identity
and they end at `A` composed with the differential of the map. -/
theorem isEmb1_linMap_iff (A : GLn n) {k : ℕ} (ρ : Fin k → RectMap n)
    (γ : C((Fin k × Cube n) × I, GLn n)) :
    IsEmb1 (Sum.inl k) (Sum.inr (FramedManifold.lin A))
        (linMap (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ρ) γ ↔
      Function.Injective (linMap (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ρ) ∧ (∀ p, γ (p, 0) = 1) ∧
        ∀ (c : Fin k) (y : Cube n) (v : Fin n → ℝ),
          (γ ((c, y), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v =
            (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (RectMap.diagCLM (ρ c).scale v) := by
  refine isEmb1_inl_iff.trans ?_
  constructor
  · rintro ⟨ho, h0, h⟩
    refine ⟨ho.injective, h0, fun c y v => ?_⟩
    obtain ⟨r, f, hf, hy⟩ := h c
    exact eq_of_mem_lin hf (ρ c) (fun x => (hy x).1) y ((hy y).2 v)
  · rintro ⟨hinj, h0, h⟩
    exact ⟨(isOpenEmbedding_linMap_iff _ _).2 hinj, h0, fun c =>
      linMap_chart _ ρ γ c fun y v => h c y v⟩

/-- The paths of matrices of cubes in `ℝ^n` with the constant framing `A`: a path `p` from the
identity to `A` times the paths of the rectilinear maps. -/
def framedPath {A : GLn n} (p : Path (1 : GLn n) A) {k : ℕ} (ρ : Fin k → RectMap n) :
    C((Fin k × Cube n) × I, GLn n) :=
  (p.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩) * rectPath ρ

/-- Cubes rectilinearly embedded in `ℝ^n` with the constant framing `A`, from a path `p` of
invertible matrices from the identity to `A`. -/
def Emb1.cubesInLin {A : GLn n} (p : Path (1 : GLn n) A) {k : ℕ} (ρ : Fin k → RectMap n)
    (h : Function.Injective (linMap (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ρ)) :
    Emb1 (Sum.inl k : Piece n) (Sum.inr (FramedManifold.lin A)) :=
  ⟨(linMap (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ρ, framedPath p ρ),
    (isEmb1_linMap_iff A ρ _).2 ⟨h, fun q => by
      change p 0 * rectPath ρ (q, 0) = 1
      rw [p.source, rectPath_zero, one_mul], fun c y v => by
      change ((p 1 * rectPath ρ ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = _
      rw [p.target, Units.val_mul, mul_apply_eq_comp, rectPath_one_apply]⟩⟩

/-- The translation by `c` from `ℝ^n` with the constant framing `A` to `ℝ^n` with the constant
framing `B`, as a map of the points. -/
def linShift (A B : GLn n) (c : Fin n → ℝ) :
    (FramedManifold.lin A).support ≃ₜ (FramedManifold.lin B).support :=
  ((FrGraph.linHomeomorph (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).symm.trans
    (Homeomorph.addRight c)).trans
      (FrGraph.linHomeomorph (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))

/-- A translation from `ℝ^n` with the constant framing `A` to `ℝ^n` with the constant framing
`B`, together with paths of matrices, is a framed embedding exactly when the paths start at the
identity and end at `B * A⁻¹`: the coordinates `A v` of a vector `v` are sent to `B v`. -/
theorem isEmb1_linShift_iff (A B : GLn n) (c : Fin n → ℝ)
    (γ : C((FramedManifold.lin A).support × I, GLn n)) :
    IsEmb1 (Sum.inr (FramedManifold.lin A)) (Sum.inr (FramedManifold.lin B))
        (linShift A B c : C((FramedManifold.lin A).support, (FramedManifold.lin B).support)) γ ↔
      (∀ p, γ (p, 0) = 1) ∧ ∀ p, γ (p, 1) = B * A⁻¹ := by
  constructor
  · rintro ⟨-, h0, h⟩
    refine ⟨h0, fun p => ?_⟩
    let g : ↥(@Set.univ (Fin n → ℝ)) → (FramedManifold.lin A).support := fun y =>
      FrGraph.linHomeomorph (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y.1
    obtain ⟨s, f', hf', hy⟩ := h 0 Set.univ (fun y => (0, y)) g isOpen_univ
      (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y => Prod.ext (funext fun i => by simp [Piece.incl, g, FrGraph.linHomeomorph, toInf,
        HigherBord.extendZero]) rfl
    have hp : g ⟨p.1.2, trivial⟩ = p :=
      (FrGraph.linHomeomorph (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).apply_symm_apply p
    obtain ⟨-, hv⟩ := hy ⟨p.1.2, trivial⟩
    rw [hp] at hv
    have hfd : HasFDerivAt (fun y : Fin n → ℝ => ((0 : Fin 0 → ℝ), y))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod (ContinuousLinearMap.id ℝ _)) p.1.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hd' : ∀ v, (fderiv ℝ f' p.1.2 v).2 = v := fun v => by
      have h1 : fderiv ℝ (fun y => (f' y).2) p.1.2 = (ContinuousLinearMap.snd ℝ _ _).comp
          (fderiv ℝ f' p.1.2) :=
        ((hf'.differentiableOn (by simp)).differentiableAt
          Filter.univ_mem).hasFDerivAt.snd.fderiv
      have h2 : (fun y => (f' y).2) = fun y => y + c := funext fun y =>
        (congrArg Prod.snd (hy ⟨y, trivial⟩).1).symm
      have h3 : fderiv ℝ (fun y : Fin n → ℝ => y + c) p.1.2 = ContinuousLinearMap.id ℝ _ :=
        ((hasFDerivAt_id p.1.2).add_const c).fderiv
      rw [h2, h3] at h1
      exact (congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L v) h1).symm
    have key : γ (p, 1) * A = B := Units.ext (ContinuousLinearMap.ext fun v => by
      have hm := hv v ((A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) <| by
        rw [hfd.fderiv]
        exact ⟨by rw [Piece.incl]; exact FrGraph.mem_support_lin_iff.1 p.2,
          by rw [toInf_zero], rfl⟩
      rw [Units.val_mul, mul_apply_eq_comp]
      exact hm.2.2.trans (congrArg (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (hd' v)))
    rw [← key, mul_inv_cancel_right]
  · rintro ⟨h0, h1⟩
    refine ⟨Homeomorph.isOpenEmbedding _, h0, fun r U f g hU hf hg => ?_⟩
    have hd : ∀ y ∈ U, HasFDerivAt (fun y => ((0 : Fin 0 → ℝ), (f y).2 + c))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y))) y := fun y hy =>
      (hasFDerivAt_const _ y).prodMk
        (((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt
          (by simp)).hasFDerivAt.snd.add_const c)
    refine ⟨0, fun y => (0, (f y).2 + c), contDiffOn_const.prodMk (hf.snd.add contDiffOn_const),
      fun y => ⟨?_, fun v w hw => ?_⟩⟩
    · refine Prod.ext (toInf_zero ((0 : Fin 0 → ℝ), (f y).2 + c) ▸ rfl) ?_
      change ((g y : Inf n)).2 + c = (f y).2 + c
      exact congrArg (· + c) (congrArg Prod.snd (hg y) :)
    · rw [(hd y y.2).fderiv]
      refine ⟨rfl, toInf_zero _ ▸ rfl, ?_⟩
      have hw2 : w = (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fderiv ℝ f y v).2 := hw.2.2
      change (γ (g y, 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w =
        (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fderiv ℝ f y v).2
      rw [h1, hw2, ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel_right]

namespace Emb1

/-- A family of framed embeddings of a piece in another is continuous exactly when the maps and
the paths of matrices are continuous in the parameter and the point together. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {P Q : Piece n} {h : X → Emb1 P Q} :
    Continuous h ↔ Continuous (fun q : X × P.pts => (h q.1).map q.2) ∧
      Continuous fun q : X × (P.pts × I) => (h q.1).path q.2 := by
  constructor
  · intro hc
    exact ⟨ContinuousMap.continuous_uncurry_of_continuous
        ⟨fun x => (h x).map, (continuous_map P Q).comp hc⟩,
      ContinuousMap.continuous_uncurry_of_continuous
        ⟨fun x => (h x).path, (continuous_path P Q).comp hc⟩⟩
  · rintro ⟨h1, h2⟩
    exact Continuous.subtype_mk ((ContinuousMap.continuous_of_continuous_uncurry
      (fun x => (h x).map) h1).prodMk (ContinuousMap.continuous_of_continuous_uncurry
        (fun x => (h x).path) h2)) fun x => (h x).2

/-- The translations of `ℝ^n` form a continuous family of framed embeddings. -/
theorem continuous_translate : Continuous (Emb1.translate : (Fin n → ℝ) → Emb1 _ _) := by
  refine continuous_iff.2 ⟨?_, continuous_const⟩
  exact (FrGraph.linHomeomorph ((1 : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).continuous.comp
    (((FrGraph.linHomeomorph ((1 : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).symm.continuous.comp
      continuous_snd).add continuous_fst)

end Emb1

end FactorizationHomology
