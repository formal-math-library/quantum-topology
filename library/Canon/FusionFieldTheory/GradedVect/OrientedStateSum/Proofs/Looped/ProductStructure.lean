/-
Structured families of products of an embedded surface with an interval.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductFamily
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Structures on products of surfaces with an interval

Continuous families of linear maps from `(ℝ^r × ℝ^2) × ℝ` to the fibres of a bundle, injective on
the tangent planes of a family of surfaces plus the line, are structures on the product of the
family with the interval of the last direction.

## Main definitions and results

* `FusionFieldTheory.productGraph H I g A`: the graph of the structure.
* `FusionFieldTheory.exists_productStrSimplex`: the structured family of bordisms.
-/

open Bundle Module Set Function Topology Simplicial HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- A vector of `ℝ^r × ℝ^3` split in its horizontal part and its height. -/
def heightSplit (r : ℕ) : (Fin r → ℝ) × (Fin 3 → ℝ) →L[ℝ] ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ :=
  ((ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi ![
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _),
      (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)])).prod
    ((ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Splitting undoes adding a height. -/
theorem heightSplit_withHeight {r : ℕ} (v : ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) :
    heightSplit r (withHeight r v) = v := by
  obtain ⟨⟨a, b⟩, c⟩ := v
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) ?_
  · fin_cases i <;> simp [heightSplit, withHeight]
  · simp [heightSplit, withHeight]

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {r l : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The graph of a structure on a product: at every point a vector of the tangent plane plus a
height goes to its value. -/
def productGraph (H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ))
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l) (g : (Fin l → ℝ) × S × ℝ → X)
    (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 l) :=
  {z | ∃ q ∈ productDomain I, ∃ (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    (((productPoint H q).toInf, extendZeroProd r 3 (withHeight r
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2.1 u, c))),
      (⟨g q, A q (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2.1 u, c)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) = z}

variable [IsManifold (𝓡 2) ∞ S] [CompactSpace S] {H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}
  (hH : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞
    (fun q : (Fin l → ℝ) × S => H q.1 q.2))
  (hinj : ∀ t, Injective (H t))
  (hd : ∀ t x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x))
  (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l)
  (hbdd : Bornology.IsBounded (range fun q : (Fin l → ℝ) × S => (H q.1 q.2).1))
  (h₀ : ∀ t x, (I 0).b 0 (timePoint t) < (H t x).2 0 ∧
    (H t x).2 0 < (I 0).a (Fin.last _) (timePoint t))
  (h₁ : ∀ t x, (I 1).b 0 (timePoint t) < (H t x).2 1 ∧
    (H t x).2 1 < (I 1).a (Fin.last _) (timePoint t))
  {g : (Fin l → ℝ) × S × ℝ → X} (hg : Continuous g)
  (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q))
  (hA : Continuous fun z : ((Fin l → ℝ) × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g z.1) (A z.1 z.2))
  (hker : ∀ q (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    A q (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2.1 u, c) = 0 → u = 0 ∧ c = 0)

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
/-- A structure on the product that is the given family of linear maps has its graph. -/
theorem graphInf_eq_productGraph (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E r 3 3 surfaceSteps l)
    (hM : σ.M = productPoint H '' productDomain I)
    (hvert : ∀ q ∈ productDomain I, ∀ w : (Fin r → ℝ) × (Fin 3 → ℝ),
      w ∈ verticalSpace σ.M (productPoint H q) ↔ ∃ (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
        withHeight r (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2.1 u, c) = w)
    (htot : ∀ q ∈ productDomain I, ∀ (w : (Fin r → ℝ) × (Fin 3 → ℝ))
      (hw : (productPoint H q, w) ∈ verticalBundle σ.M),
      σ.total ⟨_, hw⟩ =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g q) (A q (heightSplit r w))) :
    σ.graphInf = productGraph H I g A := by
  ext z
  constructor
  · rintro ⟨⟨⟨p, w⟩, hp, hw⟩, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hM.le hp
    obtain ⟨u, c, huc⟩ := (hvert q hq w).1 hw
    subst huc
    refine ⟨q, hq, u, c, Prod.ext rfl ?_⟩
    exact ((htot q hq _ ⟨hp, hw⟩).trans (congrArg (fun v => TotalSpace.mk'
      (EuclideanSpace ℝ (Fin 3)) (g q) (A q v)) (heightSplit_withHeight _))).symm
  · rintro ⟨q, hq, u, c, rfl⟩
    have hm := (⟨hM.ge (mem_image_of_mem _ hq), (hvert q hq _).2 ⟨u, c, rfl⟩⟩ :
      (productPoint H q, withHeight r (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))
        (H q.1) q.2.1 u, c)) ∈ verticalBundle σ.M)
    refine ⟨⟨_, hm⟩, Prod.ext rfl ?_⟩
    exact (htot q hq _ hm).trans (congrArg (fun v => TotalSpace.mk'
      (EuclideanSpace ℝ (Fin 3)) (g q) (A q v)) (heightSplit_withHeight _))

include hH hinj hd hbdd h₀ h₁ hg hA hker in
/-- **A structure on the product of a family of surfaces with the interval.** -/
theorem exists_productStrSimplex :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E r 3 3 surfaceSteps l,
      σ.I = I ∧ σ.graphInf = productGraph H I g A := by
  obtain ⟨τ, hI, hM, hemb, hvert⟩ := exists_productSimplex hH hinj hd I hbdd h₀ h₁
  let Φ : productDomain I ≃ₜ τ.M :=
    (hemb.homeomorphImage (productDomain I)).trans (Homeomorph.setCongr hM.symm)
  have hΦ : ∀ y : τ.M, productPoint H (Φ.symm y) = y := fun y =>
    congrArg Subtype.val (Φ.apply_symm_apply y)
  have hvΦ : ∀ (y : τ.M) (w : (Fin r → ℝ) × (Fin 3 → ℝ)), w ∈ verticalSpace τ.M y ↔
      ∃ (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ), withHeight r (mfderiv (𝓡 2)
        𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H (Φ.symm y).1.1) (Φ.symm y).1.2.1 u, c) = w := by
    intro y w
    rw [← hΦ y]
    exact hvert _ (Φ.symm y).2 w
  let triv₀ : ∀ y : τ.M, verticalSpace τ.M y →ₗ[ℝ] E (g (Φ.symm y)) := fun y =>
    (A (Φ.symm y)).comp ((heightSplit r).toLinearMap.comp (Submodule.subtype _))
  have hinj' : ∀ y, Injective (triv₀ y) := by
    intro y
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨u, c, huc⟩ := (hvΦ y w).1 w.2
    have hw' : A (Φ.symm y) (heightSplit r w) = 0 := hw
    rw [← huc, heightSplit_withHeight] at hw'
    obtain ⟨rfl, rfl⟩ := hker _ u c hw'
    refine Subtype.ext (huc.symm.trans ?_)
    change withHeight r ((mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))
      (H (Φ.symm y).1.1) (Φ.symm y).1.2.1 (0 : TangentSpace (𝓡 2) (Φ.symm y).1.2.1) :
        (Fin r → ℝ) × (Fin 2 → ℝ)), (0 : ℝ)) = 0
    erw [map_zero, map_zero]
  have hfin : ∀ x, finrank ℝ (E x) = 3 := fun x =>
    ((trivializationAt (EuclideanSpace ℝ (Fin 3)) E x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt _ _ x)).finrank_eq.trans finrank_euclideanSpace_fin
  let triv : ∀ y : τ.M, verticalSpace τ.M y ≃ₗ[ℝ] E (g (Φ.symm y)) := fun y =>
    have : FiniteDimensional ℝ (E (g (Φ.symm y))) :=
      Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    LinearEquiv.ofInjectiveOfFinrankEq (triv₀ y) (hinj' y)
      ((τ.finrank_verticalSpace y.2).trans (hfin _).symm)
  have hcont : Continuous fun q : verticalBundle τ.M =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g (Φ.symm ⟨q.1.1, q.2.1⟩))
        (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :=
    hA.comp ((continuous_subtype_val.comp (Φ.symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _))).prodMk
        ((heightSplit r).continuous.comp (continuous_snd.comp continuous_subtype_val)))
  let σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E r 3 3 surfaceSteps l :=
    StrSimplex.ofContinuous τ (fun y => g (Φ.symm y))
      (hg.comp (continuous_subtype_val.comp Φ.symm.continuous)) triv hcont
  refine ⟨σ, hI, graphInf_eq_productGraph I A σ hM hvert fun q hq w hw => ?_⟩
  have he : Φ.symm ⟨productPoint H q, hw.1⟩ = ⟨q, hq⟩ :=
    (Φ.symm_apply_eq).2 (Subtype.ext rfl)
  change TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g (Φ.symm ⟨productPoint H q, hw.1⟩))
    (A (Φ.symm ⟨productPoint H q, hw.1⟩) (heightSplit r w)) = _
  rw [he]

end FusionFieldTheory
