/-
Existence of closed framed manifolds and of the loops of framed mapping classes among the framed
bordisms.
-/
import Canon.Bordism.Higher.MappingLoop
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.FramedFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Closed framed manifolds and mapping loops exist

Every closed framed manifold is a vertex of the framed bordisms, by Whitney's embedding theorem,
and every framed mapping class has a loop there starting at any embedding that marks the vertex:
an embedding `j` and its composite with a diffeomorphism `f` are joined by the isotopy
`(1 - λ) j + λ (j ∘ f) + λ (1 - λ) j'`, where `j'` is `j` in fresh coordinates of `ℝ^∞`.

## Main results

* `HigherBord.StableStrTuple.eq_of_frame`: a framed bordism is determined by its intervals, its
  manifold and a frame at each point.
* `HigherBord.PBordFrGamma.exists_isClosedFramedManifold`: every closed framed manifold is a
  vertex of the level `(1, …, 1)`.
* `HigherBord.PBordFrGamma.exists_loop_isMappingLoop`: every mapping class has a loop.
-/

open CategoryTheory Opposite Bundle Set Function HigherCat
open scoped Manifold ContDiff Simplicial Topology

namespace HigherBord

section Graph

variable {n m l : ℕ} {k : Fin n → ℕ}

/-- Over a point at which a framed bordism sends `w v` to `v` for every vector `v`, its graph
consists of these pairs alone. -/
theorem StableStrTuple.eq_of_mem_graph
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n n m k l) (β : Fin m) {x : TotalInf n l}
    {w : EuclideanSpace ℝ (Fin n) → (ℕ → ℝ) × (Fin n → ℝ)}
    (h : ∀ v, (((x, w v), ⟨PUnit.unit, v⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) ∈
        p.1.2 β)
    {u : (ℕ → ℝ) × (Fin n → ℝ)} {v : EuclideanSpace ℝ (Fin n)}
    (hu : (((x, u), ⟨PUnit.unit, v⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) ∈
        p.1.2 β) : u = w v := by
  obtain ⟨y, V, T, hG⟩ := p.exists_linearEquiv_graph β ⟨_, hu, rfl⟩
  obtain ⟨hu₁, hu₂⟩ := (hG _ _).1 hu
  obtain ⟨hw₁, hw₂⟩ := (hG _ _).1 (h v)
  have hT : T ⟨u, hu₁⟩ = T ⟨w v, hw₁⟩ :=
    eq_of_heq (TotalSpace.mk.inj (hu₂.symm.trans hw₂)).2
  exact congrArg Subtype.val (T.injective hT)

/-- Two framed bordisms with the same intervals are equal when their manifolds are the image of
one map `e` and at each point `e a` both send `w a v` to `v`. -/
theorem StableStrTuple.eq_of_frame
    {p q : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1 k l}
    {A : Type} {e : A → TotalInf n l}
    {w : A → EuclideanSpace ℝ (Fin n) → (ℕ → ℝ) × (Fin n → ℝ)}
    (hI : p.1.1 = q.1.1)
    (hp : GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0) = range e)
    (hq : GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (q.1.2 0) = range e)
    (hp' : ∀ a v, (((e a, w a v), ⟨PUnit.unit, v⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) ∈
        p.1.2 0)
    (hq' : ∀ a v, (((e a, w a v), ⟨PUnit.unit, v⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) ∈
        q.1.2 0) : p = q := by
  refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim _ _
  ext ⟨⟨x, u⟩, y, v⟩
  constructor
  · intro h
    obtain ⟨a, rfl⟩ : x ∈ range e := hp ▸ ⟨_, h, rfl⟩
    rw [p.eq_of_mem_graph 0 (hp' a) h]
    exact hq' a v
  · intro h
    obtain ⟨a, rfl⟩ : x ∈ range e := hq ▸ ⟨_, h, rfl⟩
    rw [q.eq_of_mem_graph 0 (hq' a) h]
    exact hp' a v

end Graph

namespace PBordFrGamma

variable {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- Two constant intervals `[0, 1/4] ≤ [3/4, 1]` in a direction with two intervals. -/
noncomputable def constIntervals {j : ℕ} (l : ℕ) : IntSimplex j l where
  a i _ := if i = 0 then 0 else 3 / 4
  b i _ := if i = 0 then 1 / 4 else 1
  smooth_a i := ⟨fun _ => if i = 0 then 0 else 3 / 4, contDiff_const, fun _ => rfl⟩
  smooth_b i := ⟨fun _ => if i = 0 then 1 / 4 else 1, contDiff_const, fun _ => rfl⟩
  lt i _ := by split_ifs <;> norm_num
  a_mono i i' h _ := by
    by_cases h₂ : i' = 0
    · have h₁ : i = 0 := Fin.le_zero_iff.1 (h₂ ▸ h)
      simp [h₁, h₂]
    · split_ifs <;> norm_num
  b_mono i i' h _ := by
    by_cases h₂ : i' = 0
    · have h₁ : i = 0 := Fin.le_zero_iff.1 (h₂ ▸ h)
      simp [h₁, h₂]
    · split_ifs <;> norm_num

/-- Every closed framed manifold is a vertex of each level `(1, …, 1)` of the framed bordisms. -/
theorem exists_isClosedFramedManifold [T2Space M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M] [SecondCountableTopology M] (hK : ∀ i, (K i).len = 1)
    (hF : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M)) :
    ∃ p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      PBordFrGamma.IsClosedFramedManifold p M F := by
  obtain ⟨r, e, he, hemb, hd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ n) (M := M)
  let L : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    ((EuclideanSpace.equiv (Fin r) ℝ : EuclideanSpace ℝ (Fin r) ≃L[ℝ] (Fin r → ℝ)) :
      EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ)).prod 0
  let A : EuclideanSpace ℝ (Fin r) → (Fin r → ℝ) × (Fin n → ℝ) :=
    fun u => L u + (0, fun _ => 1 / 2)
  have hL : Injective L := fun u u' h => (EuclideanSpace.equiv (Fin r) ℝ).injective
    (congrArg Prod.fst h :)
  have hA : ∀ u, HasFDerivAt A L u := fun u => L.hasFDerivAt.add_const _
  have hAs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ A :=
    (L.contDiff.add contDiff_const).contMDiff
  have hjd : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (A ∘ e) x) := by
    intro x
    rw [((hA (e x)).hasMFDerivAt.comp x (he.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    exact hL.comp (hd x)
  have hAi : Injective A := fun u u' h => hL (add_right_cancel h)
  have hinj : Injective (A ∘ e) := hAi.comp hemb.injective
  have hm : ∀ x i, (A (e x)).2 i = 1 / 2 := fun x i => by simp [A, L]
  let D : EmbeddedFamily n r 0 (fun i => (K i).len) M :=
    { map := fun q => A (e q.2)
      smooth := (hAs.comp he).comp contMDiff_snd
      injective := fun _ => hinj
      immersive := fun _ x => hjd x
      bounded := (isCompact_range ((hAs.comp he).continuous.fst)).isBounded.subset
        (range_subset_iff.2 fun q => ⟨q.2, rfl⟩)
      frame := fun _ => F
      continuous_frame := hF.comp continuous_snd
      level := hK
      I := fun _ => constIntervals 0
      between := fun s x i => by
        have h1 : ¬ Fin.last (K i).len = 0 := fun h => by
          have := congrArg Fin.val h
          simp [hK i] at this
        have h2 : ¬ (1 : Fin ((K i).len + 1)) = 0 := fun h => by
          have := congrArg Fin.val h
          simp [hK i] at this
        simp only [constIntervals, if_neg h1, hm]
        norm_num }
  refine ⟨D.simplex, hK, hF, r, A ∘ e, hAs.comp he, hinj, hjd, ?_, fun x i => ?_,
    fun x v => D.mem_simplex (ExtSimplex.vertex 0) x v⟩
  · rw [show D.simplex.1.2 0 = D.toStrSimplex.graphInf from rfl]
    refine D.support_simplex.trans ?_
    refine Set.ext fun z => ⟨fun ⟨⟨s, x⟩, hq⟩ => ⟨x, ?_⟩, fun ⟨x, hx⟩ => ⟨(_, x), hx⟩⟩
    obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    exact hq
  · exact D.between (ExtSimplex.vertex 0) x i

/-- A map to `ℝ^(r + (r + n)) × ℝ^n` that puts a point of `ℝ^r × ℝ^n` in the fresh
coordinates. -/
noncomputable def freshCLM (r n : ℕ) :
    ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin (r + (r + n)) → ℝ) × (Fin n → ℝ) :=
  ((ContinuousLinearMap.pi fun i => Fin.addCases (fun _ => 0)
    (fun i => Fin.addCases
      (fun a => (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ _ _))
      (fun b => (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)) i) i)).prod 0

/-- The projection to the fresh coordinates. -/
noncomputable def freshProj (r n : ℕ) :
    ((Fin (r + (r + n)) → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
  ((ContinuousLinearMap.pi fun a =>
      ContinuousLinearMap.proj (Fin.natAdd r (Fin.castAdd n a))).prod
    (ContinuousLinearMap.pi fun b =>
      ContinuousLinearMap.proj (Fin.natAdd r (Fin.natAdd r b)))).comp
    (ContinuousLinearMap.fst ℝ _ _)

/-- The projection to the old coordinates. -/
noncomputable def oldProj (r n : ℕ) :
    ((Fin (r + (r + n)) → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Fin.castAdd (r + n) a)).prodMap
    (ContinuousLinearMap.id ℝ (Fin n → ℝ))

/-- The fresh coordinates of a vector moved there are the vector; of a padded vector they are
zero. -/
theorem freshProj_freshCLM (r n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ)) :
    freshProj r n (freshCLM r n u) = u ∧ freshProj r n (padProd r _ n u) = 0 := by
  constructor
  · refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · simp [freshProj, freshCLM]
    · simp [freshProj, freshCLM]
  · refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · simp [freshProj, padProd, padCLM]
    · simp [freshProj, padProd, padCLM]

/-- The old coordinates of a padded vector are the vector; of a vector moved to fresh coordinates
their first part is zero. -/
theorem oldProj_padProd (r n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ)) :
    oldProj r n (padProd r _ n u) = u ∧ oldProj r n (freshCLM r n u) = 0 := by
  constructor
  · refine Prod.ext (funext fun a => ?_) rfl
    simp [oldProj, padProd, padCLM]
  · refine Prod.ext (funext fun a => ?_) ?_
    · simp [oldProj, freshCLM]
    · simp [oldProj, freshCLM]

/-- The linear maps through which the isotopy of a pair of embeddings passes: `mix r n c (u, u')`
is `(1 - c) u + c u' + c (1 - c) u⁺`, with `u⁺` the copy of `u` in fresh coordinates. -/
noncomputable def mix (r n : ℕ) (c : ℝ) :
    (((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ))) →L[ℝ]
      (Fin (r + (r + n)) → ℝ) × (Fin n → ℝ) :=
  (((1 - c) • padProd r (r + (r + n)) n + (c * (1 - c)) • freshCLM r n).comp
      (ContinuousLinearMap.fst ℝ _ _)) +
    (c • padProd r (r + (r + n)) n).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The value of the mixing map. -/
theorem mix_apply (r n : ℕ) (c : ℝ) (u u' : (Fin r → ℝ) × (Fin n → ℝ)) :
    mix r n c (u, u') = (1 - c) • padProd r _ n u + (c * (1 - c)) • freshCLM r n u +
      c • padProd r _ n u' :=
  rfl

/-- If two pairs have the same image under the mixing map, their first or their second components
are equal. -/
theorem fst_eq_or_snd_eq_of_mix_eq {r n : ℕ} {c : ℝ} {u u' w w' : (Fin r → ℝ) × (Fin n → ℝ)}
    (h : mix r n c (u, u') = mix r n c (w, w')) : u = w ∨ u' = w' := by
  have h1 := congrArg (freshProj r n) h
  have h2 := congrArg (oldProj r n) h
  simp only [mix_apply, map_add, map_smul, (freshProj_freshCLM r n _).1,
    (freshProj_freshCLM r n _).2, (oldProj_padProd r n _).1, (oldProj_padProd r n _).2,
    smul_zero, add_zero, zero_add] at h1 h2
  by_cases hc : c * (1 - c) = 0
  · rcases mul_eq_zero.1 hc with h0 | h0
    · left
      simpa [h0] using h2
    · right
      have : c = 1 := by linarith
      simpa [this] using h2
  · exact Or.inl (smul_right_injective _ hc h1)

/-- The diffeomorphism of a framed diffeomorphism has injective differentials. -/
theorem injective_mfderiv_framedDiffeo [IsManifold (𝓡∂ n) ∞ M] {hT : Manifold.IsTangentFraming F}
    (φ : Manifold.FramedDiffeo hT) (x : M) :
    Injective (mfderiv (𝓡∂ n) (𝓡∂ n) φ.toHomeomorph x) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡∂ n) (𝓡∂ n) φ.toHomeomorph x
  have hs : Surjective L.toLinearMap := fun y =>
    ⟨_, (φ.homotopy_zero x ((F (φ.toHomeomorph x)).symm y)).trans
      ((F (φ.toHomeomorph x)).apply_symm_apply y)⟩
  exact (LinearMap.injective_iff_surjective (f := L.toLinearMap)).2 hs

/-- The mixing maps depend smoothly on the parameter and the pair together. -/
theorem contDiff_mix (r n : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × (((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ))) =>
      mix r n q.1 q.2 := by
  let P := padProd r (r + (r + n)) n
  have hc : ContDiff ℝ ∞
      fun q : ℝ × (((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ))) => q.1 :=
    contDiff_fst
  exact (((contDiff_const.sub hc).smul (P.contDiff.comp (contDiff_fst.comp contDiff_snd))).add
    ((hc.mul (contDiff_const.sub hc)).smul
      ((freshCLM r n).contDiff.comp (contDiff_fst.comp contDiff_snd)))).add
    (hc.smul (P.contDiff.comp (contDiff_snd.comp contDiff_snd)))

/-- The box coordinates of a mixed pair interpolate linearly. -/
theorem mix_snd (r n : ℕ) (c : ℝ) (u u' : (Fin r → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (mix r n c (u, u')).2 i = (1 - c) * u.2 i + c * u'.2 i := by
  simp [mix_apply, padProd, freshCLM]

/-- At the two ends the mixed pair is the padded first and second component. -/
theorem mix_zero_one (r n : ℕ) (u u' : (Fin r → ℝ) × (Fin n → ℝ)) :
    mix r n 0 (u, u') = padProd r _ n u ∧ mix r n 1 (u, u') = padProd r _ n u' := by
  simp [mix_apply]

section Isotopy

variable [IsManifold (𝓡∂ n) ∞ M] {hT : Manifold.IsTangentFraming F} {r : ℕ}
  (j : M → (Fin r → ℝ) × (Fin n → ℝ)) (φ : Manifold.FramedDiffeo hT)

/-- The isotopy from `j` to its composite with the diffeomorphism of `φ`, in padded
coordinates, constant before time `0` and after time `1`. -/
noncomputable def isotopy (t : ℝ) (x : M) : (Fin (r + (r + n)) → ℝ) × (Fin n → ℝ) :=
  mix r n (Real.smoothTransition t) (j x, j (φ.toHomeomorph x))

variable {j}

/-- The isotopy is smooth in time and point together. -/
theorem contMDiff_isotopy (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin (r + (r + n)) → ℝ) × (Fin n → ℝ)) ∞
      (fun q : ℝ × M => isotopy j φ q.1 q.2) :=
  by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n))
      𝓘(ℝ, ℝ × (((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)))) ∞
      fun q : ℝ × M => (Real.smoothTransition q.1, (j q.2, j (φ.toHomeomorph q.2))) :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk_space
      ((hj.prodMk_space (hj.comp φ.smooth)).comp contMDiff_snd)
  unfold isotopy
  have h' := (contDiff_mix r n).comp_contMDiff h
  simp only [Function.comp_def] at h'
  exact h'

/-- The differential of the isotopy at a time mixes those of the two embeddings. -/
theorem mfderiv_isotopy (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (t : ℝ)
    (x : M) (v : TangentSpace (𝓡∂ n) x) :
    mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (r + (r + n)) → ℝ) × (Fin n → ℝ)) (isotopy j φ t) x v =
      mix r n (Real.smoothTransition t)
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x v,
          mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (φ.toHomeomorph x)
            (mfderiv (𝓡∂ n) (𝓡∂ n) φ.toHomeomorph x v)) := by
  have hj' : ∀ y, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j y := fun y =>
    hj.mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) φ.toHomeomorph x :=
    φ.smooth.mdifferentiableAt (by simp)
  have h₁ := (hj' x).hasMFDerivAt
  have h₂ := (hj' _).hasMFDerivAt.comp x hφ.hasMFDerivAt
  have hpr : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, ((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)))
      (fun y => (j y, j (φ.toHomeomorph y))) x _ := ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
  exact congrArg (fun T => T v)
    ((mix r n (Real.smoothTransition t)).hasFDerivAt.hasMFDerivAt.comp x hpr).mfderiv

/-- Every map of the isotopy is injective. -/
theorem injective_isotopy (hinj : Injective j) (t : ℝ) : Injective (isotopy j φ t) :=
  fun x y h => by
  rcases fst_eq_or_snd_eq_of_mix_eq h with h' | h'
  · exact hinj h'
  · exact φ.toHomeomorph.injective (hinj h')

/-- Every map of the isotopy has injective differentials. -/
theorem injective_mfderiv_isotopy (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x)) (t : ℝ) (x : M) :
    Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (r + (r + n)) → ℝ) × (Fin n → ℝ)) (isotopy j φ t) x) :=
  fun v w h => by
  rw [mfderiv_isotopy φ hj, mfderiv_isotopy φ hj] at h
  rcases fst_eq_or_snd_eq_of_mix_eq h with h' | h'
  · exact hd x h'
  · exact injective_mfderiv_framedDiffeo φ x (hd (φ.toHomeomorph x) h')

/-- The isotopy is bounded. -/
theorem isBounded_isotopy [CompactSpace M] (hj : Continuous j) :
    Bornology.IsBounded (range fun q : ℝ × M => (isotopy j φ q.1 q.2).1) := by
  have hc : Continuous fun q : unitInterval × M =>
      (mix r n (q.1 : ℝ) (j q.2, j (φ.toHomeomorph q.2))).1 :=
    ((contDiff_mix r n).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((hj.comp continuous_snd).prodMk
        (hj.comp (φ.toHomeomorph.continuous.comp continuous_snd))))).fst
  refine (isCompact_range hc).isBounded.subset (range_subset_iff.2 fun q => ?_)
  exact ⟨(⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, q.2), rfl⟩

/-- The framing along the isotopy: at time `t` the framing of the homotopy of `φ` at time
`1 - t`, clamped to the unit interval. -/
noncomputable def isotopyFrame (t : ℝ) (x : M) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x :=
  (ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ (Fin n))
    (φ.homotopy (projIcc 0 1 zero_le_one (1 - t), x))).toLinearEquiv.trans (F x)

/-- The value of the framing along the isotopy. -/
theorem isotopyFrame_apply (t : ℝ) (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    isotopyFrame φ t x v = F x ((φ.homotopy (projIcc 0 1 zero_le_one (1 - t), x) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v) :=
  rfl

/-- The framing along the isotopy is continuous. -/
theorem continuous_isotopyFrame (hF : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
    (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M)) :
    Continuous fun q : ℝ × (M × EuclideanSpace ℝ (Fin n)) =>
      (⟨q.2.1, isotopyFrame φ q.1 q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ n) M) :=
  hF.comp (continuous_snd.fst.prodMk
    ((Units.continuous_val.comp (φ.homotopy.continuous.comp
      ((continuous_projIcc.comp (continuous_const.sub continuous_fst)).prodMk
        continuous_snd.fst))).clm_apply continuous_snd.snd))

end Isotopy

omit [NeZero n] in
/-- A face of an edge of the framed bordisms is its restriction to an end. -/
theorem delta_eq_spatial (i : Fin 2) (γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).δ i γ =
      StableStrTuple.spatial (fun _ : Fin 1 => Fin.succAbove i 0) γ := by
  change StableStrTuple.spatial _ γ = _
  exact congrArg (fun f => StableStrTuple.spatial f γ) (funext fun b => by
    fin_cases b
    rfl)

/-- An end of the simplex of a family over the extended 1-simplex, as a vertex: if the family at
the parameter `vertex i` is the padded marking `j` precomposed with a surjection `g`, carrying the
framing to the framing `F`, then the end is the vertex that `j` marks. -/
theorem spatial_simplex_eq [T2Space M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M] {k : Fin n → ℕ} {R r : ℕ} (D : EmbeddedFamily n R 1 k M)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n n 1 k 0) (i : Fin 2) {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {g : M → M} (hg : Surjective g)
    (hI : ∀ a, (D.I a).spatial (fun _ : Fin 1 => i) = p.1.1 a)
    (hpt : ∀ x, extendZero R (D.map ((ExtSimplex.vertex i).1, x)).1 = extendZero r (j (g x)).1 ∧
      (D.map ((ExtSimplex.vertex i).1, x)).2 = (j (g x)).2)
    (hdv : ∀ x v, extendZeroProd R n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
        (fun y => D.map ((ExtSimplex.vertex i).1, y)) x (D.frame (ExtSimplex.vertex i) x v)) =
      extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (g x) (F (g x) v)))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0) =
      Set.range (fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0)))
    (hfr : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)),
      ((Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0),
          (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).2)),
          (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) ∈ p.1.2 0) :
    StableStrTuple.spatial (fun _ : Fin 1 => i) D.simplex = p := by
  have hs : ∀ z, ExtSimplex.map (fun _ : Fin 1 => i) z = ExtSimplex.vertex i := fun z => by
    refine Subtype.ext (funext fun b => ?_)
    have hz : z.1 0 = 1 := by simpa using z.2
    by_cases hb : i = b <;> simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex, hb,
      hz, eq_comm]
  have hmap : ∀ x, TotalInf.map (fun _ : Fin 1 => i)
      (Total.toInf ((j (g x)).1, (j (g x)).2, ExtSimplex.vertex 0)) =
      Total.toInf ((D.map ((ExtSimplex.vertex i).1, x)).1, (D.map ((ExtSimplex.vertex i).1, x)).2,
        ExtSimplex.vertex i) := fun x =>
    Prod.ext (hpt x).1.symm (Prod.ext (hpt x).2.symm (hs _))
  refine StableStrTuple.eq_of_frame (funext hI)
    (e := fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0))
    (w := fun x v =>
      (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).1,
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).2)) ?_ hsupp ?_ hfr
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h : TotalInf.map (fun _ : Fin 1 => i) w.1.1 ∈ GraphInf.support
          (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
          (D.simplex.1.2 0) := ⟨_, hw, rfl⟩
      rw [D.support_simplex] at h
      obtain ⟨⟨s, x⟩, hsx⟩ := h
      obtain rfl : s = ExtSimplex.vertex i :=
        (congrArg (fun e : TotalInf n 1 => e.2.2) hsx).trans (hs _)
      refine ⟨g x, Prod.ext ((hpt x).1.symm.trans (congrArg (fun e : TotalInf n 1 => e.1) hsx))
        (Prod.ext ((hpt x).2.symm.trans (congrArg (fun e : TotalInf n 1 => e.2.1) hsx)) ?_)⟩
      exact Subsingleton.elim _ _
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hg y
      exact ⟨((Total.toInf ((j (g x)).1, (j (g x)).2, ExtSimplex.vertex 0),
          extendZeroProd R n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
            (fun y => D.map ((ExtSimplex.vertex i).1, y)) x
              (D.frame (ExtSimplex.vertex i) x 0))), ⟨PUnit.unit, 0⟩),
        (by
          change (((TotalInf.map (fun _ : Fin 1 => i) _, _), _) : GraphInf _ _ n 1) ∈ D.simplex.1.2
              0
          rw [hmap x]
          exact D.mem_simplex (ExtSimplex.vertex i) x 0), rfl⟩
  · intro y v
    obtain ⟨x, rfl⟩ := hg y
    change (((TotalInf.map (fun _ : Fin 1 => i) _, _), _) : GraphInf _ _ n 1) ∈ D.simplex.1.2 0
    rw [hmap x]
    have h := D.mem_simplex (ExtSimplex.vertex i) x v
    have e := hdv x v
    have h' : (((Total.toInf ((D.map ((ExtSimplex.vertex i).1, x)).1,
        (D.map ((ExtSimplex.vertex i).1, x)).2, ExtSimplex.vertex i), extendZeroProd R n
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
            (fun y => D.map ((ExtSimplex.vertex i).1, y)) x (D.frame (ExtSimplex.vertex i) x v))),
        ⟨PUnit.unit, v⟩) : GraphInf (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 1) ∈ D.simplex.1.2 0 := h
    rw [e] at h'
    exact h'

/-- Every framed mapping class has a loop at every vertex that is the closed framed manifold,
starting at every embedding that marks the vertex: an edge from the vertex to itself that is a
mapping loop of the class. -/
theorem exists_loop_isMappingLoop [T2Space M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M] [SecondCountableTopology M] (hK : ∀ i, (K i).len = 1)
    (hF : Manifold.IsTangentFraming F)
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) {r : ℕ}
    (j : M → (Fin r → ℝ) × (Fin n → ℝ))
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Injective j)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0) =
      Set.range (fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0)))
    (hgap : ∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (j x).2 i ∧
      (j x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
    (hfr : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)),
      ((Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0),
          (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).2)),
          (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) ∈ p.1.2 0)
    (a : Manifold.FramedMCG hF) :
    ∃ γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌,
      (∀ i : Fin 2, StableStrTuple.spatial (fun _ : Fin 1 => i) γ = p) ∧
        PBordFrGamma.IsMappingLoop γ M hF j a := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective a
  let pr : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  let D : EmbeddedFamily n (r + (r + n)) 1 (fun i => (K i).len) M :=
    { map := fun q => isotopy j φ (q.1 1) q.2
      smooth := by
        have h₀ : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) ∞
            fun q : (Fin 2 → ℝ) × M => (pr q.1, q.2) :=
          (pr.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
        have h := (contMDiff_isotopy φ hj).comp h₀
        simp only [Function.comp_def] at h
        exact h
      injective := fun s => injective_isotopy φ hinj (s.1 1)
      immersive := fun s x => injective_mfderiv_isotopy φ hj hd (s.1 1) x
      bounded := (isBounded_isotopy φ hj.continuous).subset
        (range_subset_iff.2 fun q => ⟨(q.1.1 1, q.2), rfl⟩)
      frame := fun s x => isotopyFrame φ (s.1 1) x
      continuous_frame := (continuous_isotopyFrame φ hF.1).comp
        ((pr.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      level := hK
      I := fun i => (p.1.1 i).spatial fun _ => 0
      between := fun s x i => by
        obtain ⟨b1, a1⟩ := hgap x i
        obtain ⟨b2, a2⟩ := hgap (φ.toHomeomorph x) i
        have hv : ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) s = ExtSimplex.vertex 0 :=
          Subsingleton.elim _ _
        rw [isotopy, mix_snd]
        simp only [IntSimplex.spatial, hv]
        have h0 := Real.smoothTransition.nonneg (s.1 1)
        have h1 := Real.smoothTransition.le_one (s.1 1)
        constructor <;> rcases h1.eq_or_lt with hc | hc
        · rw [hc]
          linarith
        · nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 b1), mul_nonneg h0 (sub_pos.2 b2).le]
        · rw [hc]
          linarith
        · nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 a1), mul_nonneg h0 (sub_pos.2 a2).le] }
  have hstart : ∀ x, isotopy j φ 0 x = padProd r (r + (r + n)) n (j x) := fun x => by
    rw [isotopy, Real.smoothTransition.zero, (mix_zero_one r n _ _).1]
  have hend : ∀ x, isotopy j φ 1 x = padProd r (r + (r + n)) n (j (φ.toHomeomorph x)) :=
    fun x => by rw [isotopy, Real.smoothTransition.one, (mix_zero_one r n _ _).2]
  have hpad : ∀ u : (Fin r → ℝ) × (Fin n → ℝ),
      extendZero (r + (r + n)) (padProd r (r + (r + n)) n u).1 = extendZero r u.1 ∧
        (padProd r (r + (r + n)) n u).2 = u.2 := fun u =>
    ⟨extendZero_padCLM (Nat.le_add_right _ _) u.1, rfl⟩
  have hI : ∀ (i : Fin 2) a, (D.I a).spatial (fun _ : Fin 1 => i) = p.1.1 a := fun i a => by
    refine IntSimplex.ext (funext fun b => funext fun z => ?_)
      (funext fun b => funext fun z => ?_)
    · change (p.1.1 a).a b _ = _
      exact congrArg _ (Subsingleton.elim _ _)
    · change (p.1.1 a).b b _ = _
      exact congrArg _ (Subsingleton.elim _ _)
  have hsp : ∀ i : Fin 2, StableStrTuple.spatial (fun _ : Fin 1 => i) D.simplex = p := by
    intro i
    fin_cases i
    · refine spatial_simplex_eq (j := j) (F := F) D p 0 (g := id) surjective_id (hI 0)
        (fun x => ?_) (fun x v => ?_) hsupp hfr
      · change extendZero _ (isotopy j φ ((ExtSimplex.vertex (0 : Fin 2)).1 1) x).1 = _ ∧
          (isotopy j φ ((ExtSimplex.vertex (0 : Fin 2)).1 1) x).2 = _
        simp only [ExtSimplex.vertex, Pi.single_eq_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
          hstart]
        exact hpad _
      · change extendZeroProd _ n (mfderiv (𝓡∂ n) _
          (isotopy j φ ((ExtSimplex.vertex (0 : Fin 2)).1 1)) x
            (isotopyFrame φ ((ExtSimplex.vertex (0 : Fin 2)).1 1) x v)) = _
        refine (congrArg (extendZeroProd _ n) (mfderiv_isotopy φ hj _ x _)).trans ?_
        simp only [ExtSimplex.vertex, Pi.single_eq_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0)]
        rw [Real.smoothTransition.zero]
        refine (congrArg (extendZeroProd _ n) ((mix_zero_one r n _ _).1)).trans ?_
        refine (extendZeroProd_padProd (Nat.le_add_right _ _) _ _).trans ?_
        rw [isotopyFrame_apply, sub_zero,
          projIcc_right]
        have h1 : (φ.homotopy ((⟨1, zero_le_one, le_rfl⟩ : unitInterval), x)) = 1 :=
          φ.homotopy_one x
        rw [h1]
        rfl
    · refine spatial_simplex_eq (j := j) (F := F) D p 1 (g := φ.toHomeomorph)
        φ.toHomeomorph.surjective (hI 1) (fun x => ?_) (fun x v => ?_) hsupp hfr
      · change extendZero _ (isotopy j φ ((ExtSimplex.vertex (1 : Fin 2)).1 1) x).1 = _ ∧
          (isotopy j φ ((ExtSimplex.vertex (1 : Fin 2)).1 1) x).2 = _
        simp only [ExtSimplex.vertex, Pi.single_eq_same, hend]
        exact hpad _
      · change extendZeroProd _ n (mfderiv (𝓡∂ n) _
          (isotopy j φ ((ExtSimplex.vertex (1 : Fin 2)).1 1)) x
            (isotopyFrame φ ((ExtSimplex.vertex (1 : Fin 2)).1 1) x v)) = _
        refine (congrArg (extendZeroProd _ n) (mfderiv_isotopy φ hj _ x _)).trans ?_
        simp only [ExtSimplex.vertex, Pi.single_eq_same]
        rw [Real.smoothTransition.one]
        refine (congrArg (extendZeroProd _ n) ((mix_zero_one r n _ _).2)).trans ?_
        refine (extendZeroProd_padProd (Nat.le_add_right _ _) _ _).trans ?_
        rw [isotopyFrame_apply, sub_self,
          projIcc_left]
        exact congrArg _ (congrArg _ (φ.homotopy_zero x v))
  refine ⟨D.simplex, hsp, hK, ?_, φ, r + (r + n), isotopy j φ, rfl, contMDiff_isotopy φ hj,
    injective_isotopy φ hinj, injective_mfderiv_isotopy φ hj hd, fun x => ?_, fun x => ?_,
    D.support_simplex, fun s x i => D.between s x i, fun s ht x v => ?_⟩
  · exact (delta_eq_spatial 1 _).trans ((hsp 0).trans (((delta_eq_spatial 0 _).trans (hsp 1)).symm))
  · rw [hstart]
    exact hpad _
  · rw [hend, hstart]
  · have h := D.mem_simplex s x v
    have e : D.frame s x v = F x ((φ.homotopy (⟨1 - s.1 1, ht⟩, x) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v) := by
      change isotopyFrame φ (s.1 1) x v = _
      rw [isotopyFrame_apply, projIcc_of_mem zero_le_one ht]
    rw [e] at h
    exact h

end PBordFrGamma

end HigherBord
