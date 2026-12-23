/-
Families of bands, their restrictions and their simplices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandSimplex

/-!
# Families of bands

A band over parameters in `ℝ^l` and intervals over the simplex of dimension `l` is a smooth
family of embeddings of a surface times a line, strictly between the intervals of the first two
directions, with height affine over the last interval, and with band frames.  It restricts along
smooth maps of the parameters and to affinely moving parts of the line, its graph only sees the
open unit interval of the line, and the faces of its simplex are its restrictions.

## Main definitions and results

* `FusionFieldTheory.IsBand φ o I J g A`: a band.
* `FusionFieldTheory.IsBand.comap`, `FusionFieldTheory.IsBand.narrow`: the restrictions.
* `FusionFieldTheory.bandGraph_congr`: the graph only sees the open interval.
* `FusionFieldTheory.preimage_bandGraph`: the graphs of the faces.
* `FusionFieldTheory.IsBand.exists_simplex`: the simplex.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The intervals pulled back along a map of the coordinates after the first. -/
def comapIntervals {k : Fin 3 → ℕ} {l m : ℕ} (I : ∀ i, IntSimplex (k i) l)
    (c : (Fin m → ℝ) → Fin l → ℝ) (hc : ContDiff ℝ ∞ c) : ∀ i, IntSimplex (k i) m := fun i =>
  { a j s := (I i).a j (timePoint (c fun a => s.1 a.succ))
    b j s := (I i).b j (timePoint (c fun a => s.1 a.succ))
    smooth_a j := by
      obtain ⟨G, hG, hGa⟩ := (I i).smooth_a j
      exact ⟨fun x => G (timePoint (c fun a => x a.succ)).1,
        hG.comp (contDiff_timePoint.comp (hc.comp
          (contDiff_pi.2 fun a => contDiff_apply ℝ ℝ a.succ))), fun s => hGa _⟩
    smooth_b j := by
      obtain ⟨G, hG, hGb⟩ := (I i).smooth_b j
      exact ⟨fun x => G (timePoint (c fun a => x a.succ)).1,
        hG.comp (contDiff_timePoint.comp (hc.comp
          (contDiff_pi.2 fun a => contDiff_apply ℝ ℝ a.succ))), fun s => hGb _⟩
    lt j _ := (I i).lt j _
    a_mono j j' h _ := (I i).a_mono j j' h _
    b_mono j j' h _ := (I i).b_mono j j' h _ }

/-- The intervals with the last one narrowed to its part between two moving proportions. -/
def narrowIntervals {l : ℕ} (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l)
    (p q : (Fin l → ℝ) → ℝ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hpq : ∀ t, p t < q t) :
    ∀ i : Fin 3, IntSimplex (surfaceSteps i) l := fun i => match i with
  | 0 => I 0
  | 1 => I 1
  | 2 =>
    { a _ s := (1 - p fun a => s.1 a.succ) * (I 2).a 0 s +
        (p fun a => s.1 a.succ) * (I 2).b (Fin.last _) s
      b _ s := (1 - q fun a => s.1 a.succ) * (I 2).a 0 s +
        (q fun a => s.1 a.succ) * (I 2).b (Fin.last _) s
      smooth_a _ := by
        obtain ⟨A, hA, hAa⟩ := (I 2).smooth_a 0
        obtain ⟨B, hB, hBb⟩ := (I 2).smooth_b (Fin.last _)
        have hp' : ContDiff ℝ ∞ fun x : Fin (l + 1) → ℝ => p fun a => x a.succ :=
          hp.comp (contDiff_pi.2 fun a => contDiff_apply ℝ ℝ a.succ)
        exact ⟨fun x => (1 - p fun a => x a.succ) * A x + (p fun a => x a.succ) * B x,
          ((contDiff_const.sub hp').mul hA).add (hp'.mul hB), fun s => by
            simp only [hAa, hBb]⟩
      smooth_b _ := by
        obtain ⟨A, hA, hAa⟩ := (I 2).smooth_a 0
        obtain ⟨B, hB, hBb⟩ := (I 2).smooth_b (Fin.last _)
        have hq' : ContDiff ℝ ∞ fun x : Fin (l + 1) → ℝ => q fun a => x a.succ :=
          hq.comp (contDiff_pi.2 fun a => contDiff_apply ℝ ℝ a.succ)
        exact ⟨fun x => (1 - q fun a => x a.succ) * A x + (q fun a => x a.succ) * B x,
          ((contDiff_const.sub hq').mul hA).add (hq'.mul hB), fun s => by
            simp only [hAa, hBb]⟩
      lt _ s := by
        have h := ((I 2).lt 0 s).trans_le ((I 2).b_mono _ _ (Fin.le_last _) s)
        nlinarith [hpq fun a => s.1 a.succ]
      a_mono _ _ _ _ := le_rfl
      b_mono _ _ _ _ := le_rfl }

/-- The coordinates after the first of the image of a point under a map of vertices. -/
def vertexMap {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (t : Fin m → ℝ) : Fin l → ℝ :=
  fun a => (ExtSimplex.map f (timePoint t)).1 a.succ

/-- The image of the point with given coordinates after the first. -/
theorem timePoint_vertexMap {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (t : Fin m → ℝ) :
    timePoint (vertexMap f t) = ExtSimplex.map f (timePoint t) :=
  timePoint_tail _

/-- The map of the coordinates is smooth. -/
theorem contDiff_vertexMap {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    ContDiff ℝ ∞ (vertexMap f) :=
  contDiff_pi.2 fun a => (contDiff_apply ℝ ℝ a.succ).comp
    ((ExtSimplex.pushforward f).contDiff.comp contDiff_timePoint)

/-- The intervals of a face are pulled back along its map of coordinates. -/
theorem spatial_eq_comapIntervals {k : Fin 3 → ℕ} {m l : ℕ} (I : ∀ i, IntSimplex (k i) l)
    (f : Fin (m + 1) → Fin (l + 1)) :
    (fun i => (I i).spatial f) = comapIntervals I (vertexMap f) (contDiff_vertexMap f) := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  all_goals
    simp only [comapIntervals, timePoint_vertexMap, timePoint_tail]
    rfl

/-- Intervals pulled back twice. -/
theorem comapIntervals_comapIntervals {k : Fin 3 → ℕ} {l m n : ℕ}
    (I : ∀ i, IntSimplex (k i) l) (c : (Fin m → ℝ) → Fin l → ℝ) (hc : ContDiff ℝ ∞ c)
    (d : (Fin n → ℝ) → Fin m → ℝ) (hd : ContDiff ℝ ∞ d) :
    comapIntervals (comapIntervals I c hc) d hd = comapIntervals I (c ∘ d) (hc.comp hd) := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  all_goals simp [comapIntervals, timePoint]

variable {X Q : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {r l : ℕ}

omit [IsManifold (𝓡 2) ∞ S] in
/-- Maps of the surface times the line with equal extensions at the points over the open unit
interval have equal differentials there. -/
theorem extendZeroProd_mfderiv_congr_on {r' : ℕ}
    {f : S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {f' : S × ℝ → (Fin r' → ℝ) × (Fin 3 → ℝ)}
    (hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) ∞ f)
    (hf' : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 3 → ℝ)) ∞ f')
    {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ p : S × ℝ, p.2 ∈ U → extendZeroProd r 3 (f p) = extendZeroProd r' 3 (f' p))
    {p : S × ℝ} (hp : p.2 ∈ U) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    extendZeroProd r 3
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) f p w) =
      extendZeroProd r' 3
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 3 → ℝ)) f' p w) := by
  let P := padProd r (max r r') 3
  let P' := padProd r' (max r r') 3
  have hr : r ≤ max r r' := le_max_left _ _
  have hr' : r' ≤ max r r' := le_max_right _ _
  have e : (P ∘ f) =ᶠ[nhds p] (P' ∘ f') := by
    filter_upwards [(continuous_snd.isOpen_preimage U hU).mem_nhds hp] with z hz
    exact extendZeroProd_injective _ 3 (((extendZeroProd_padProd hr 3 _).trans (h z hz)).trans
      (extendZeroProd_padProd hr' 3 _).symm)
  have h1 := mfderiv_comp_apply (f := f) (g := P) p P.differentiableAt.mdifferentiableAt
    (hf.mdifferentiableAt (by simp)) w
  have h2 := mfderiv_comp_apply (f := f') (g := P') p P'.differentiableAt.mdifferentiableAt
    (hf'.mdifferentiableAt (by simp)) w
  rw [e.mfderiv_eq, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
  exact ((extendZeroProd_padProd hr 3 _).symm.trans
    (congrArg (extendZeroProd _ 3) (h1.symm.trans h2))).trans (extendZeroProd_padProd hr' 3 _)

omit [IsManifold (𝓡 2) ∞ S] in
/-- Bands that agree over the open unit interval have the same graph. -/
theorem bandGraph_congr {r' : ℕ}
    {J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)}
    {J' : (Fin l → ℝ) → S × ℝ → (Fin r' → ℝ) × (Fin 3 → ℝ)}
    (hJ : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) ∞ (J t))
    (hJ' : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 3 → ℝ)) ∞ (J' t))
    {g g' : (Fin l → ℝ) × (S × ℝ) → X} {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}
    {A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)}
    (h : ∀ t (p : S × ℝ), p.2 ∈ Ioo (0 : ℝ) 1 →
      extendZeroProd r 3 (J t p) = extendZeroProd r' 3 (J' t p))
    (hA : ∀ t (p : S × ℝ), p.2 ∈ Ioo (0 : ℝ) 1 → ∀ w,
      (⟨g (t, p), A (t, p) w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g' (t, p), A' (t, p) w⟩) :
    bandGraph J g A = bandGraph J' g' A' := by
  ext z
  have hp : ∀ (t : Fin l → ℝ) (p : S × ℝ), p.2 ∈ Ioo (0 : ℝ) 1 →
      (familyPoint J (t, p)).toInf = (familyPoint J' (t, p)).toInf := fun t p hp =>
    Prod.ext (congrArg Prod.fst (h t p hp) :) (Prod.ext (congrArg Prod.snd (h t p hp) :) rfl)
  have hd := fun t (p : S × ℝ) (hu : p.2 ∈ Ioo (0 : ℝ) 1) w =>
    extendZeroProd_mfderiv_congr_on (hJ t) (hJ' t) isOpen_Ioo (h t) hu w
  constructor
  · rintro ⟨⟨t, p⟩, hu, w, rfl⟩
    exact ⟨(t, p), hu, w,
      Prod.ext (Prod.ext (hp t p hu).symm (hd t p hu w).symm) (hA t p hu w).symm⟩
  · rintro ⟨⟨t, p⟩, hu, w, rfl⟩
    exact ⟨(t, p), hu, w, Prod.ext (Prod.ext (hp t p hu) (hd t p hu w)) (hA t p hu w)⟩

omit [IsManifold (𝓡 2) ∞ S] in
/-- The graph of a face is that of the band at the moved parameters. -/
theorem preimage_bandGraph {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)) (g : (Fin l → ℝ) × (S × ℝ) → X)
    (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)) :
    GraphInf.map f ⁻¹' bandGraph J g A = bandGraph (fun t => J (vertexMap f t))
      (fun q => g (vertexMap f q.1, q.2)) fun q => A (vertexMap f q.1, q.2) := by
  ext z
  obtain ⟨⟨⟨x, y, s⟩, v⟩, a⟩ := z
  constructor
  · rintro ⟨⟨t, p⟩, hu, w, h⟩
    obtain rfl : t = vertexMap f (fun i => s.1 i.succ) := funext fun i => by
      have e := congrFun (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 l =>
        z.1.1.2.2.1) h) i.succ
      have e' : (timePoint t).1 i.succ = (ExtSimplex.map f s).1 i.succ := e
      rw [vertexMap, timePoint_tail]
      simpa [timePoint] using e'
    refine ⟨(fun i => s.1 i.succ, p), hu, w, ?_⟩
    have e1 := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 l =>
      (((z.1.1.1, z.1.1.2.1), z.1.2), z.2)) h
    obtain ⟨⟨e2, e3⟩, e4⟩ := Prod.ext_iff.1 e1 |>.imp_left Prod.ext_iff.1
    exact Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst e2 :)
      (Prod.ext (congrArg Prod.snd e2 :) (timePoint_tail s))) e3) e4
  · rintro ⟨⟨t, p⟩, hu, w, h⟩
    refine ⟨(vertexMap f t, p), hu, w, ?_⟩
    rw [← h]
    exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (timePoint_vertexMap f t))) rfl) rfl

variable [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]

/-- A band: a smooth family of embeddings of a surface times a line between the intervals, of
affine height over the last one, with band frames. -/
structure IsBand (φ : Q → OrthonormalFrameB 3 E) (o : Manifold.Orientation (𝓡 2) S)
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l)
    (J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)) (g : (Fin l → ℝ) × (S × ℝ) → X)
    (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
    𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) ∞ (fun q : (Fin l → ℝ) × (S × ℝ) => J q.1 q.2)
  injective : ∀ t, Function.Injective (J t)
  mfderiv_injective : ∀ t p, Function.Injective
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) (J t) p)
  isBounded : Bornology.IsBounded (range fun q : (Fin l → ℝ) × (S × ℝ) => (J q.1 q.2).1)
  between : ∀ t p, ∀ i : Fin 3, (i : ℕ) < 2 → (I i).b 0 (timePoint t) < (J t p).2 i ∧
    (J t p).2 i < (I i).a (Fin.last _) (timePoint t)
  height : ∀ t x u, (J t (x, u)).2 2 =
    (1 - u) * (I 2).a 0 (timePoint t) + u * (I 2).b (Fin.last _) (timePoint t)
  continuous_frame :
    Continuous fun z : (Fin l → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g (z.1, z.2.1)) (A (z.1, z.2.1) z.2.2)
  isBandFrame : ∀ q, IsBandFrame φ o q.2.1 (A q)

variable {φ : Q → OrthonormalFrameB 3 E} {o : Manifold.Orientation (𝓡 2) S}
  {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
  {J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin l → ℝ) × (S × ℝ) → X}
  {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}

/-- At every time a band is smooth. -/
theorem IsBand.contMDiff_at (h : IsBand φ o I J g A) (t : Fin l → ℝ) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) ∞ (J t) :=
  h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- A band restricts along a smooth map of the parameters. -/
theorem IsBand.comap (h : IsBand φ o I J g A) {m : ℕ} {c : (Fin m → ℝ) → Fin l → ℝ}
    (hc : ContDiff ℝ ∞ c) :
    IsBand φ o (comapIntervals I c hc) (fun t => J (c t)) (fun q => g (c q.1, q.2))
      fun q => A (c q.1, q.2) where
  contMDiff := h.contMDiff.comp ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  injective _ := h.injective _
  mfderiv_injective _ := h.mfderiv_injective _
  isBounded := h.isBounded.subset (range_subset_iff.2 fun q => ⟨(c q.1, q.2), rfl⟩)
  between t p i hi := by simpa [comapIntervals, timePoint] using h.between (c t) p i hi
  height t x u := by simpa [comapIntervals, timePoint] using h.height (c t) x u
  continuous_frame := h.continuous_frame.comp
    ((hc.continuous.comp continuous_fst).prodMk continuous_snd)
  isBandFrame q := h.isBandFrame (c q.1, q.2)

/-- A vector of the surface and a vector of the line depend continuously on both. -/
theorem continuous_bandVector {Z : Type*} [TopologicalSpace Z] {v : Z → TangentBundle (𝓡 2) S}
    (hv : Continuous v) {u a : Z → ℝ} (hu : Continuous u) (ha : Continuous a) :
    Continuous fun z => (⟨((v z).1, u z), ((v z).2, a z)⟩ :
      TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  ((contMDiff_equivTangentBundleProd_symm (I := 𝓡 2) (M := S) (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)
    (n := 0)).continuous).comp (hv.prodMk
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (f := fun z => ((u z, a z) : ModelProd ℝ ℝ)) (hu.prodMk ha)))

/-- The vector of the surface under a vector of the product depends continuously on it. -/
theorem continuous_surfaceVector :
    Continuous fun ξ : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      (⟨ξ.1.1, ξ.2.1⟩ : TangentBundle (𝓡 2) S) :=
  ((contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := S) (N := ℝ) (n := ∞)).continuous_tangentMap
    (by simp)).congr fun ξ => by
      refine TotalSpace.ext rfl ?_
      simp [tangentMap, mfderiv_fst]
      rfl

/-- The height of a vector of the product depends continuously on it. -/
theorem continuous_lineVector :
    Continuous fun ξ : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => (ξ.2.2 : ℝ) := by
  refine ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
    ((contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := S) (N := ℝ)
      (n := ∞)).continuous_tangentMap (by simp))).congr fun ξ => ?_
  simp [tangentMap, mfderiv_snd]
  rfl

/-- The linear map that scales the vector of the line. -/
def scaleLine (a : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  LinearMap.prodMap LinearMap.id (a • LinearMap.id)

variable [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]

omit [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E] in
/-- A band frame with the vector of the line scaled by a positive number is one. -/
theorem IsBandFrame.scaleLine {x : S} {y : X}
    {A : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E y} (h : IsBandFrame φ o x A) {a : ℝ} (ha : 0 < a) :
    IsBandFrame φ o x (A.comp (FusionFieldTheory.scaleLine a)) := by
  intro b hb
  obtain ⟨p, hp⟩ := h b hb
  obtain ⟨q, C, hC, hq⟩ := p.exists_coord
  obtain rfl : y = p.proj := congrArg TotalSpace.proj (hp 0)
  let d : Fin 3 → ℝ := ![1, 1, a]
  let C' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d * C
  have hC' : 0 < C'.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_pos (by simp [Fin.prod_univ_three, d, ha]) hC
  have hvec : ∀ {z : TotalSpace (EuclideanSpace ℝ (Fin 3)) E} {v : E p.proj} (c : ℝ),
      (⟨p.proj, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = z →
      (⟨p.proj, c • v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨z.proj, c • z.2⟩ := by
    rintro _ v c rfl
    rfl
  refine ⟨⟨p.proj, fun i => d i • p.vec i, q, C', hC', fun i => ?_⟩, fun i => ?_⟩
  · refine (hvec (d i) (hq i)).trans (congrArg (TotalSpace.mk _) ?_)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp [C', Matrix.diagonal_mul, smul_smul]
  · refine congrArg (TotalSpace.mk _) ?_
    change A (FusionFieldTheory.scaleLine a _) = d i • p.vec i
    rw [← (TotalSpace.mk_inj.1 (hp i))]
    refine Eq.trans (congrArg A ?_) (A.map_smul (d i) _)
    fin_cases i
    · exact Prod.ext (one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm
        (show a * 0 = 1 * (0 : ℝ) by simp)
    · exact Prod.ext (one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm
        (show a * 0 = 1 * (0 : ℝ) by simp)
    · exact Prod.ext (smul_zero (A := EuclideanSpace ℝ (Fin 2)) a).symm rfl

omit [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- A band restricts to an affinely moving part of the line. -/
theorem IsBand.narrow (h : IsBand φ o I J g A) {p q : (Fin l → ℝ) → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ t, p t < q t) :
    IsBand φ o (narrowIntervals I p q hp hq hpq)
      (fun t z => J t (z.1, (1 - z.2) * p t + z.2 * q t))
      (fun z => g (z.1, (z.2.1, (1 - z.2.2) * p z.1 + z.2.2 * q z.1)))
      fun z => (A (z.1, (z.2.1, (1 - z.2.2) * p z.1 + z.2.2 * q z.1))).comp
        (scaleLine (q z.1 - p z.1)) := by
  let ν : (Fin l → ℝ) → ℝ → ℝ := fun t u => (1 - u) * p t + u * q t
  have hν : ContDiff ℝ ∞ fun v : (Fin l → ℝ) × ℝ => ν v.1 v.2 :=
    ((contDiff_const.sub contDiff_snd).mul (hp.comp contDiff_fst)).add
      (contDiff_snd.mul (hq.comp contDiff_fst))
  have hmap : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ∞
      fun z : (Fin l → ℝ) × (S × ℝ) => (z.1, (z.2.1, ν z.1 z.2.2)) :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk (hν.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))))
  refine ⟨h.contMDiff.comp hmap, fun t z z' e => ?_, fun t z => ?_,
    h.isBounded.subset (range_subset_iff.2 fun z => ⟨(z.1, (z.2.1, ν z.1 z.2.2)), rfl⟩),
    fun t z i hi => ?_, fun t x u => ?_, ?_,
    fun z => (h.isBandFrame (z.1, (z.2.1, ν z.1 z.2.2))).scaleLine (sub_pos.2 (hpq z.1))⟩
  · have e' := Prod.ext_iff.1 (h.injective t e)
    exact Prod.ext e'.1 (mul_left_cancel₀ (sub_pos.2 (hpq t)).ne'
      (by linear_combination e'.2))
  · have hd : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (id : S → S) (ν t)) z
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prodMap
          ((q t - p t) • ContinuousLinearMap.id ℝ ℝ)) := by
      have h1 : HasFDerivAt (ν t) ((q t - p t) • ContinuousLinearMap.id ℝ ℝ) z.2 := by
        refine hasFDerivAt_iff_hasDerivAt.2 ?_
        have h0 := (((hasDerivAt_id' z.2).const_sub 1).mul_const (p t)).add
          ((hasDerivAt_id' z.2).mul_const (q t))
        refine h0.congr_deriv ?_
        simp
        ring
      have h2 := (hasMFDerivAt_id (I := 𝓡 2) z.1).prodMap h1.hasMFDerivAt
      rw [mfderiv_id, mfderiv_eq_fderiv, h1.fderiv] at h2
      exact h2
    have hc := ((h.contMDiff_at t).mdifferentiableAt (by simp)
      (x := Prod.map id (ν t) z)).hasMFDerivAt.comp z hd
    rw [show (fun w : S × ℝ => J t (w.1, (1 - w.2) * p t + w.2 * q t)) =
      J t ∘ Prod.map id (ν t) from rfl, hc.mfderiv]
    refine (h.mfderiv_injective t _).comp fun w w' e => ?_
    exact Prod.ext (congrArg Prod.fst e :) (mul_left_cancel₀ (sub_pos.2 (hpq t)).ne'
      (congrArg Prod.snd e :))
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    exacts [h.between t _ 0 hi, h.between t _ 1 hi]
  · rw [h.height t x (ν t u)]
    simp only [narrowIntervals, ν, timePoint, Fin.cons_succ]
    ring
  · refine h.continuous_frame.comp (continuous_fst.prodMk (continuous_bandVector
      (continuous_surfaceVector.comp continuous_snd)
      (hν.continuous.comp (continuous_fst.prodMk
        (continuous_snd.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd))))
      (((hq.continuous.comp continuous_fst).sub (hp.continuous.comp continuous_fst)).mul
        (continuous_lineVector.comp continuous_snd))))

variable [CompactSpace S]

omit [TopologicalSpace Q] in
/-- **The simplex of a band.** -/
theorem IsBand.exists_simplex (h : IsBand φ o I J g A) :
    ∃ σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋l⦌,
      σ.1.1 = I ∧ σ.1.2 0 = bandGraph J g A ∧ IsBetween σ :=
  exists_bandSimplex I J h.contMDiff h.injective h.mfderiv_injective h.isBounded h.between
    h.height g A h.continuous_frame fun q _ hw => (h.isBandFrame q).eq_zero hw

end FusionFieldTheory
