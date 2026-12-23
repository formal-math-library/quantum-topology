/-
Families of products of an embedded surface with an interval in the last direction.
-/
import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.ClosedFamilySimplex
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.HigherCat.Looping

/-!
# Products of embedded surfaces with an interval

A smooth family of embeddings of a closed surface in `ℝ^r × ℝ^2`, strictly between the intervals
of the two first directions, gives a family of bordisms of dimension three by crossing with the
interval of the last direction. Its vertical tangent spaces are the tangent planes plus the last
line.

## Main definitions

* `FusionFieldTheory.productPoint H`: the point of the product at a time, a point and a height.

## Main results

* `FusionFieldTheory.exists_productSimplex`: the family of bordisms, with its vertical spaces.
-/

open Bundle Module Set Function Topology Filter Simplicial HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {r l : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The numbers of steps of the level of the objects: one in the first two directions. -/
abbrev surfaceSteps : Fin 3 → ℕ := fun i =>
  (HigherCat.NUpleSimplicialSpace.loopIndex 2 (HigherCat.zeroIndex 1) i).len

/-- A horizontal vector and a height, as a vector of `ℝ^r × ℝ^3`. -/
def withHeight (r : ℕ) : ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →L[ℝ] (Fin r → ℝ) × (Fin 3 → ℝ) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.pi ![
      (ContinuousLinearMap.proj 0).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.fst ℝ _ _)),
      (ContinuousLinearMap.proj 1).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.fst ℝ _ _)),
      ContinuousLinearMap.snd ℝ _ _])

/-- The three coordinates of a horizontal vector with a height. -/
theorem withHeight_snd (v : (Fin r → ℝ) × (Fin 2 → ℝ)) (c : ℝ) :
    (withHeight r (v, c)).2 = ![v.2 0, v.2 1, c] := by
  funext i
  fin_cases i <;> simp [withHeight]

/-- The first coordinates of a horizontal vector with a height. -/
theorem withHeight_fst (v : (Fin r → ℝ) × (Fin 2 → ℝ)) (c : ℝ) : (withHeight r (v, c)).1 = v.1 :=
  rfl

/-- A horizontal vector and its height are determined by the vector. -/
theorem withHeight_injective : Injective (withHeight r) := by
  rintro ⟨⟨v, w⟩, c⟩ ⟨⟨v', w'⟩, c'⟩ h
  have h2 := congrArg Prod.snd h
  rw [withHeight_snd, withHeight_snd] at h2
  have e := fun i => congrFun h2 i
  refine Prod.ext (Prod.ext (congrArg Prod.fst h :) (funext fun i => ?_)) (e 2)
  fin_cases i
  · exact e 0
  · exact e 1

/-- The point of the product of a family of embeddings with the last line. -/
def productPoint (H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ))
    (q : (Fin l → ℝ) × S × ℝ) : Total r 3 l :=
  ((withHeight r (H q.1 q.2.1, q.2.2)).1, (withHeight r (H q.1 q.2.1, q.2.2)).2, timePoint q.1)

/-- The heights of the product that lie in the interval. -/
def productDomain (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l) :
    Set ((Fin l → ℝ) × S × ℝ) :=
  {q | (I 2).a 0 (timePoint q.1) < q.2.2 ∧
    q.2.2 < (I 2).b (Fin.last _) (timePoint q.1)}

/-- The directions of the time of the simplex with given coordinates after the first. -/
def timeDirection (l : ℕ) : (Fin l → ℝ) →L[ℝ] (Fin (l + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cons (-∑ i, ContinuousLinearMap.proj i)
    fun i => ContinuousLinearMap.proj i)

/-- The tangent map of the product, on a horizontal vector, a height and a time. -/
def productTangent (r l : ℕ) :
    (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) × (Fin l → ℝ) →L[ℝ] Ambient r 3 l :=
  (((ContinuousLinearMap.fst ℝ _ _).comp (withHeight r)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
    ((((ContinuousLinearMap.snd ℝ _ _).comp (withHeight r)).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
      ((timeDirection l).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The components of the tangent map of the product. -/
theorem productTangent_apply (v : (Fin r → ℝ) × (Fin 2 → ℝ)) (c : ℝ) (a : Fin l → ℝ) :
    productTangent r l ((v, c), a) =
      ((withHeight r (v, c)).1, (withHeight r (v, c)).2, timeDirection l a) :=
  rfl

/-- The tangent map of the product is injective. -/
theorem productTangent_injective : Injective (productTangent r l) := by
  rintro ⟨⟨v, c⟩, a⟩ ⟨⟨v', c'⟩, a'⟩ h
  rw [productTangent_apply, productTangent_apply] at h
  obtain ⟨h1, h23⟩ := Prod.ext_iff.1 h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h23
  refine Prod.ext (withHeight_injective (Prod.ext h1 h2)) (funext fun i => ?_)
  simpa [timeDirection] using congrFun h3 i.succ

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- The product as a map to the ambient space is the tangent map moved to the first vertex. -/
theorem toAmbient_productPoint (H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ))
    (q : (Fin l → ℝ) × S × ℝ) :
    (productPoint H q).toAmbient = ((0, 0, (timePoint (l := l) 0).1) : Ambient r 3 l) +
      productTangent r l ((H q.1 q.2.1, q.2.2), q.1) := by
  refine Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm (funext fun i => ?_))
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [productTangent, timeDirection, productPoint, timePoint, Total.toAmbient, sub_eq_add_neg]
  · simp [productTangent, timeDirection, productPoint, timePoint, Total.toAmbient]

/-- The time and the height of a point of the ambient space. -/
def timeHeight (r l : ℕ) : Ambient r 3 l →L[ℝ] (Fin l → ℝ) × ℝ :=
  ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
    ((ContinuousLinearMap.proj 2).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _)))

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- The time and the height of a point of the product. -/
theorem timeHeight_comp (H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)) :
    timeHeight r l ∘ (Total.toAmbient ∘ productPoint H) = fun q => (q.1, q.2.2) :=
  funext fun q => Prod.ext (funext fun i => by
    simp [timeHeight, productPoint, timePoint, Total.toAmbient]) (by
    simp [timeHeight, productPoint, Total.toAmbient, withHeight_snd])

variable [IsManifold (𝓡 2) ∞ S] {H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}
  (hH : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞
    (fun q : (Fin l → ℝ) × S => H q.1 q.2))

omit [IsManifold (𝓡 2) ∞ S] in
include hH in
/-- The product is smooth. -/
theorem contMDiff_productPoint :
    ContMDiff (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, Ambient r 3 l) ∞
      (Total.toAmbient ∘ productPoint H) := by
  rw [show Total.toAmbient ∘ productPoint H = _ from funext (toAmbient_productPoint H)]
  exact contMDiff_const.add ((productTangent r l).contMDiff.comp
    (((hH.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk_space
      (contMDiff_snd.comp contMDiff_snd)).prodMk_space contMDiff_fst))

omit [IsManifold (𝓡 2) ∞ S] in
/-- Forgetting the height is smooth with the projection as differential. -/
theorem hasMFDerivAt_dropHeight (q : (Fin l → ℝ) × S × ℝ) :
    HasMFDerivAt (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2))
      (fun z : (Fin l → ℝ) × S × ℝ => (z.1, z.2.1)) q
      ((ContinuousLinearMap.fst ℝ (Fin l → ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin l → ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ)))) :=
  (hasMFDerivAt_fst q).prodMk ((hasMFDerivAt_fst q.2).comp q (hasMFDerivAt_snd q))

/-- The differential of a family. -/
def familyDiff (H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)) (p : (Fin l → ℝ) × S) :
    (Fin l → ℝ) × EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ) :=
  mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))
    (fun z => H z.1 z.2) p

/-- The differential of the coordinates of a point of the product. -/
def coordDiff (H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)) (q : (Fin l → ℝ) × S × ℝ) :
    (Fin l → ℝ) × EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ]
      (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) × (Fin l → ℝ) :=
  (((familyDiff H (q.1, q.2.1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin l → ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin l → ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ))))).prod
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin l → ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ)))).prod
    (ContinuousLinearMap.fst ℝ (Fin l → ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ))

omit [IsManifold (𝓡 2) ∞ S] in
include hH in
/-- The differential of a family at the time and point of a point of the product. -/
theorem hasMFDerivAt_family (q : (Fin l → ℝ) × S × ℝ) :
    HasMFDerivAt (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (fun z => H z.1 z.2.1) q
      ((familyDiff H (q.1, q.2.1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin l → ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin l → ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ))))) := by
  have h1 : HasMFDerivAt (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))
      (fun z : (Fin l → ℝ) × S => H z.1 z.2) (q.1, q.2.1) (familyDiff H (q.1, q.2.1)) :=
    (hH.mdifferentiableAt (by simp)).hasMFDerivAt
  exact HasMFDerivAt.comp (f := fun z : (Fin l → ℝ) × S × ℝ => (z.1, z.2.1)) q h1
    (hasMFDerivAt_dropHeight q)

omit [IsManifold (𝓡 2) ∞ S] in
include hH in
/-- The differential of the coordinates of a point of the product. -/
theorem hasMFDerivAt_coord (q : (Fin l → ℝ) × S × ℝ) :
    HasMFDerivAt (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      𝓘(ℝ, (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) × (Fin l → ℝ))
      (fun z => ((H z.1 z.2.1, z.2.2), z.1)) q (coordDiff H q) := by
  have h2 : HasMFDerivAt (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ)
      (fun z : (Fin l → ℝ) × S × ℝ => z.2.2) q
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin l → ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ))) :=
    (hasMFDerivAt_snd q.2).comp q (hasMFDerivAt_snd q)
  have h3 : HasMFDerivAt (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, Fin l → ℝ)
      (fun z : (Fin l → ℝ) × S × ℝ => z.1) q
      (ContinuousLinearMap.fst ℝ (Fin l → ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
    hasMFDerivAt_fst q
  have h1 := hasMFDerivAt_family hH q
  exact ⟨(h1.1.prodMk h2.1).prodMk h3.1, (h1.2.prodMk h2.2).prodMk h3.2⟩

omit [IsManifold (𝓡 2) ∞ S] in
include hH in
/-- The differential of the product. -/
theorem hasMFDerivAt_productPoint (q : (Fin l → ℝ) × S × ℝ) :
    HasMFDerivAt (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, Ambient r 3 l)
      (Total.toAmbient ∘ productPoint H) q ((productTangent r l).comp (coordDiff H q)) := by
  have he : Total.toAmbient ∘ productPoint H =
      (fun w => ((0, 0, (timePoint (l := l) 0).1) : Ambient r 3 l) + productTangent r l w) ∘
        fun z => ((H z.1 z.2.1, z.2.2), z.1) := funext (toAmbient_productPoint H)
  rw [he]
  exact ((productTangent r l).hasFDerivAt.const_add _).hasMFDerivAt.comp q
    (hasMFDerivAt_coord hH q)

omit [IsManifold (𝓡 2) ∞ S] in
include hH in
/-- The differential of a family on a vector tangent to the surface is that of its member. -/
theorem familyDiff_zero (t : Fin l → ℝ) (x : S) (u : EuclideanSpace ℝ (Fin 2)) :
    familyDiff H (t, x) (0, u) =
      mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x u := by
  refine (mfderiv_prod_eq_add_apply (hH.mdifferentiableAt (by simp))).trans ?_
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

/-- The differential of the product. -/
def productDiff (H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)) (q : (Fin l → ℝ) × S × ℝ) :
    (Fin l → ℝ) × EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] Ambient r 3 l :=
  ((productTangent r l).comp (coordDiff H q)).toLinearMap

omit [IsManifold (𝓡 2) ∞ S] in
/-- The differential of the product on a time, a tangent vector and a height. -/
theorem productDiff_apply (q : (Fin l → ℝ) × S × ℝ) (a : Fin l → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    productDiff H q (a, (u, c)) =
      productTangent r l ((familyDiff H (q.1, q.2.1) (a, u), c), a) :=
  rfl

omit [IsManifold (𝓡 2) ∞ S] in
include hH in
/-- The differential of the product is that of the product point. -/
theorem mfderiv_productPoint (q : (Fin l → ℝ) × S × ℝ)
    (w : (Fin l → ℝ) × EuclideanSpace ℝ (Fin 2) × ℝ) :
    mfderiv (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, Ambient r 3 l)
      (Total.toAmbient ∘ productPoint H) q w = productDiff H q w :=
  congrArg (fun L => L w) (hasMFDerivAt_productPoint hH q).mfderiv

variable (hinj : ∀ t, Injective (H t))
  (hd : ∀ t x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x))

omit [IsManifold (𝓡 2) ∞ S] in
include hH hd in
/-- The product is an immersion. -/
theorem productDiff_injective (q : (Fin l → ℝ) × S × ℝ) : Injective (productDiff H q) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨a, u, c⟩ := w
  rw [productDiff_apply] at hw
  have h := productTangent_injective (hw.trans (map_zero _).symm)
  obtain ⟨h45, ha⟩ := Prod.ext_iff.1 h
  obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h45
  obtain rfl : a = 0 := ha
  exact Prod.ext rfl (Prod.ext ((injective_iff_map_eq_zero _).1 (hd q.1 q.2.1) u
    ((familyDiff_zero hH _ _ u).symm.trans h4)) h5)

variable [CompactSpace S]

omit [IsManifold (𝓡 2) ∞ S] in
include hH hinj in
/-- The product is a closed embedding. -/
theorem isClosedEmbedding_productPoint :
    IsClosedEmbedding (Total.toAmbient ∘ productPoint H) := by
  have hc := (contMDiff_productPoint hH).continuous
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hc ?_ ?_
  · intro p q h
    rw [comp_apply, comp_apply, toAmbient_productPoint, toAmbient_productPoint] at h
    have h' := productTangent_injective (add_left_cancel h)
    obtain ⟨t, x, c⟩ := p
    obtain ⟨t', x', c'⟩ := q
    obtain ⟨h45, rfl⟩ := Prod.ext_iff.1 h'
    obtain ⟨h4, rfl⟩ := Prod.ext_iff.1 h45
    exact Prod.ext rfl (Prod.ext (hinj t h4) rfl)
  · refine (isProperMap_of_comp_of_t2 hc (timeHeight r l).continuous ?_).isClosedMap
    rw [timeHeight_comp]
    exact isProperMap_id.prodMap isProperMap_snd_of_compactSpace

include hH hinj hd in
/-- The product has local equations whose tangent spaces are the ranges of its differentials. -/
theorem exists_isLocalEquation_productPoint (q : (Fin l → ℝ) × S × ℝ) :
    ∃ (c : ℕ) (G : Ambient r 3 l → Fin c → ℝ), c + (3 + l) = finrank ℝ (Ambient r 3 l) ∧
      IsLocalEquation (range (Total.toAmbient ∘ productPoint H)) (productPoint H q).toAmbient G ∧
      LinearMap.ker (fderiv ℝ G (productPoint H q).toAmbient : Ambient r 3 l →ₗ[ℝ] Fin c → ℝ) =
        LinearMap.range (productDiff H q) := by
  let e := Total.toAmbient ∘ productPoint H
  have he := contMDiff_productPoint hH
  have hfin : finrank ℝ ((Fin l → ℝ) × EuclideanSpace ℝ (Fin 2) × ℝ) = 3 + l := by
    simp [Module.finrank_prod]
    omega
  have hsub : IsSubmanifold (3 + l) (range e) :=
    hfin ▸ isSubmanifold_range_of_isClosedEmbedding he
      (isClosedEmbedding_productPoint hH hinj) fun z a b h => productDiff_injective hH hd z
      ((mfderiv_productPoint hH z a).symm.trans (h.trans (mfderiv_productPoint hH z b)))
  obtain ⟨c, G, hc, hG⟩ := hsub (e q) (mem_range_self q)
  refine ⟨c, G, hc, hG, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨hGs, -, U, hUo, hqU, hUeq⟩ := id hG
    have hev : (G ∘ e) =ᶠ[𝓝 q] fun _ => (0 : Fin c → ℝ) := by
      filter_upwards [(hUo.preimage he.continuous).mem_nhds hqU] with z hz
      exact (hUeq.subset ⟨mem_range_self z, hz⟩).1
    have hc := mfderiv_comp q (hGs.contMDiff.mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp) (x := q))
    rw [hev.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv] at hc
    rw [← mfderiv_productPoint hH q w]
    exact (congrArg (fun L => L w) hc).symm
  · change _ = finrank ℝ (LinearMap.ker (fderiv ℝ G (e q) : Ambient r 3 l →ₗ[ℝ] Fin c → ℝ))
    rw [← tangentSpace_eq_ker hG (mem_range_self q),
      finrank_tangentSpace hsub (mem_range_self q),
      LinearMap.finrank_range_of_inj (f := productDiff H q) (productDiff_injective hH hd q)]
    exact hfin

variable (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l)
  (hbdd : Bornology.IsBounded (range fun q : (Fin l → ℝ) × S => (H q.1 q.2).1))
  (h₀ : ∀ t x, (I 0).b 0 (timePoint t) < (H t x).2 0 ∧
    (H t x).2 0 < (I 0).a (Fin.last _) (timePoint t))
  (h₁ : ∀ t x, (I 1).b 0 (timePoint t) < (H t x).2 1 ∧
    (H t x).2 1 < (I 1).a (Fin.last _) (timePoint t))

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
include h₀ h₁ in
/-- The product lies in the box exactly over the heights of the interval. -/
theorem mem_boxFamily_productPoint_iff (q : (Fin l → ℝ) × S × ℝ) :
    (productPoint H q).2 ∈ boxFamily I ↔ q ∈ productDomain I := by
  refine ⟨fun hq => ?_, fun hq i => ?_⟩
  · have h2 := hq 2
    simp only [productPoint, withHeight_snd] at h2
    exact h2
  · simp only [productPoint, withHeight_snd]
    fin_cases i
    · exact ⟨((I 0).lt 0 _).trans (h₀ q.1 q.2.1).1,
        (h₀ q.1 q.2.1).2.trans ((I 0).lt (Fin.last _) _)⟩
    · exact ⟨((I 1).lt 0 _).trans (h₁ q.1 q.2.1).1,
        (h₁ q.1 q.2.1).2.trans ((I 1).lt (Fin.last _) _)⟩
    · exact hq

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
include h₀ h₁ in
/-- The product meets the intervals in the last direction only. -/
theorem eq_two_of_mem_interval (i : Fin 3) (j : Fin (surfaceSteps i + 1))
    (q : (Fin l → ℝ) × S × ℝ) (hl : (I i).a j (timePoint q.1) ≤ (productPoint H q).2.1 i)
    (hr : (productPoint H q).2.1 i ≤ (I i).b j (timePoint q.1)) : i = 2 := by
  simp only [productPoint, withHeight_snd] at hl hr
  fin_cases i
  · exfalso
    rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by have : (j : ℕ) < 2 := j.2; omega)
      with hj | hj
    · obtain rfl : j = 0 := Fin.ext hj
      exact absurd hr (not_le.2 (h₀ q.1 q.2.1).1)
    · obtain rfl : j = Fin.last _ := Fin.ext hj
      exact absurd hl (not_le.2 (h₀ q.1 q.2.1).2)
  · exfalso
    rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by have : (j : ℕ) < 2 := j.2; omega)
      with hj | hj
    · obtain rfl : j = 0 := Fin.ext hj
      exact absurd hr (not_le.2 (h₁ q.1 q.2.1).1)
    · obtain rfl : j = Fin.last _ := Fin.ext hj
      exact absurd hl (not_le.2 (h₁ q.1 q.2.1).2)
  · rfl

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
/-- The times and heights of the differential fill the simplex directions and the line. -/
theorem exists_productDiff_eq (q : (Fin l → ℝ) × S × ℝ) (c : ℝ) (w : Fin (l + 1) → ℝ)
    (hw : w ∈ simplexDirection l) :
    ∃ v ∈ LinearMap.range (productDiff H q), v.2.2 = w ∧ v.2.1 2 = c := by
  refine ⟨_, LinearMap.mem_range_self _ ((fun i : Fin l => w i.succ),
    ((0 : EuclideanSpace ℝ (Fin 2)), c)), ?_, ?_⟩
  · rw [productDiff_apply, productTangent_apply]
    have hw' : ∑ i, w i = 0 := by simpa [simplexDirection] using hw
    rw [Fin.sum_univ_succ] at hw'
    refine funext (Fin.cases ?_ fun i => ?_)
    · simp [timeDirection]
      linarith
    · simp [timeDirection]
  · rw [productDiff_apply, productTangent_apply]
    simp [withHeight_snd]

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
include h₀ h₁ in
/-- The product is, in the ambient space, the whole product cut by the box. -/
theorem exists_isOpen_image_product :
    ∃ V : Set (Ambient r 3 l), IsOpen V ∧
      Total.toAmbient '' (productPoint H '' productDomain I) =
        range (Total.toAmbient ∘ productPoint H) ∩ V ∧
      ∀ q ∈ productDomain I, (productPoint H q).toAmbient ∈ V := by
  obtain ⟨V, hVo, hV⟩ := exists_isOpen_ambient_box r I
  have hbox := mem_boxFamily_productPoint_iff I h₀ h₁
  refine ⟨V, hVo, ?_, fun q hq => (hV _).2 ((hbox q).2 hq)⟩
  ext z
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨mem_range_self q, (hV _).2 ((hbox q).2 hq)⟩
  · rintro ⟨⟨q, rfl⟩, hz⟩
    exact ⟨_, ⟨q, (hbox q).1 ((hV _).1 hz), rfl⟩, rfl⟩

include hH hinj hd h₀ h₁ in
/-- The vertical tangent spaces of the product are the tangent planes plus the last line. -/
theorem mem_verticalSpace_product_iff {q : (Fin l → ℝ) × S × ℝ} (hq : q ∈ productDomain I)
    (w : (Fin r → ℝ) × (Fin 3 → ℝ)) :
    w ∈ verticalSpace (productPoint H '' productDomain I) (productPoint H q) ↔
      ∃ (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ), withHeight r
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2.1 u, c) = w := by
  obtain ⟨V, hVo, himg, hqV⟩ := exists_isOpen_image_product I h₀ h₁
  obtain ⟨c, G, -, hG, hker⟩ := exists_isLocalEquation_productPoint hH hinj hd q
  rw [verticalSpace, himg, Submodule.mem_comap, tangentSpace_inter_of_isOpen hVo (hqV q hq),
    tangentSpace_eq_ker hG (mem_range_self q), hker]
  change ((w.1, w.2, 0) : Ambient r 3 l) ∈ LinearMap.range (productDiff H q) ↔ _
  constructor
  · rintro ⟨⟨a, u, c⟩, h⟩
    rw [productDiff_apply, productTangent_apply] at h
    obtain ⟨h1, h23⟩ := Prod.ext_iff.1 h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h23
    obtain rfl : a = 0 := funext fun i => by simpa [timeDirection] using congrFun h3 i.succ
    refine ⟨u, c, ?_⟩
    rw [← familyDiff_zero hH q.1 q.2.1 u]
    exact Prod.ext h1 h2
  · rintro ⟨u, c, rfl⟩
    refine ⟨((0 : Fin l → ℝ), (u, c)), ?_⟩
    exact ((productDiff_apply q 0 u c).trans (congrArg (fun v => productTangent r l ((v, c), 0))
      (familyDiff_zero hH _ _ u))).trans (Prod.ext rfl (Prod.ext rfl (map_zero (timeDirection l))))

include hH hinj hd hbdd h₀ h₁ in
/-- A family of embeddings of a surface, crossed with the interval of the last direction, is a
family of bordisms, with the tangent planes and the last line as vertical spaces. -/
theorem exists_productSimplex :
    ∃ τ : PBordSimplex r 3 3 surfaceSteps l, τ.I = I ∧ τ.M = productPoint H '' productDomain I ∧
      IsEmbedding (productPoint H) ∧
      ∀ q ∈ productDomain I, ∀ w : (Fin r → ℝ) × (Fin 3 → ℝ),
        w ∈ verticalSpace τ.M (productPoint H q) ↔ ∃ (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
          withHeight r
            (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2.1 u, c) = w := by
  obtain ⟨V, hVo, himg, hqV⟩ := exists_isOpen_image_product I h₀ h₁
  let N : Set (Total r 3 l) := productPoint H '' productDomain I
  have hbox := mem_boxFamily_productPoint_iff I h₀ h₁
  have hNeq : N = range (productPoint H) ∩ {y | y.2 ∈ boxFamily I} := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_range_self q, (hbox q).2 hq⟩
    · rintro ⟨⟨q, rfl⟩, hy⟩
      exact ⟨q, (hbox q).1 hy, rfl⟩
  have hemb := isClosedEmbedding_productPoint hH hinj
  have hinjA : Injective (Total.toAmbient (r := r) (d := 3) (l := l)) := fun a b h =>
    Prod.ext (congrArg (fun z : Ambient r 3 l => z.1) h)
      (Prod.ext (congrArg (fun z : Ambient r 3 l => z.2.1) h)
        (Subtype.ext (congrArg (fun z : Ambient r 3 l => z.2.2) h)))
  have hclosed : IsClosed (range (productPoint H)) := by
    rw [← preimage_image_eq (range (productPoint H)) hinjA, ← range_comp]
    exact hemb.isClosed_range.preimage Total.continuous_toAmbient
  have hcl : ∀ y ∈ closure N, y.2 ∈ boxFamily I → y ∈ N := fun y hy hb => by
    rw [hNeq] at hy ⊢
    exact ⟨hclosed.closure_subset (closure_mono inter_subset_left hy), hb⟩
  have hbddN : Bornology.IsBounded (Prod.fst '' N) := hbdd.subset (by
    rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
    exact ⟨(q.1, q.2.1), rfl⟩)
  have heq : ∀ q ∈ productDomain I, ∃ (c : ℕ) (G : Ambient r 3 l → Fin c → ℝ),
      c + (3 + l) = finrank ℝ (Ambient r 3 l) ∧
      IsLocalEquation (Total.toAmbient '' N) (productPoint H q).toAmbient G ∧
      (∀ v, fderiv ℝ G (productPoint H q).toAmbient v = 0 ↔
        v ∈ LinearMap.range (productDiff H q)) ∧
      ∀ v, fderiv ℝ G (productPoint H q).toAmbient v = 0 → v.2.2 ∈ simplexDirection l := by
    intro q hq
    obtain ⟨c, G, hc, hG, hker⟩ := exists_isLocalEquation_productPoint hH hinj hd q
    refine ⟨c, G, hc, ?_, fun v => SetLike.ext_iff.1 hker v, fun v hv => ?_⟩
    · rw [himg]
      exact (isLocalEquation_inter_iff hVo (hqV q hq) _).2 hG
    · refine hG.mem_simplexDirection (fun y hy => ?_) (mem_range_self q) hv
      obtain ⟨q', rfl⟩ := hy
      simpa [productPoint, Total.toAmbient] using (timePoint q'.1).2
  refine ⟨{
    I := I
    M := N
    subset_box := fun y hy => (hNeq.le hy).2
    isBounded := hbddN
    isClosed := hcl
    proper := fun _ hK hKc => isCompact_inter_preimage_of_isBounded hbddN hcl hK hKc
    submersion := ?_
    cut_submersive := ?_ }, rfl, rfl, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨c, G, hc, hG, hker, hdir⟩ := heq q hq
    refine ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, c, G, hc, hG, fun v hv => hdir v hv, fun w hw => ?_⟩
    obtain ⟨v, hv, h, -⟩ := exists_productDiff_eq q 0 w hw
    exact ⟨v, (hker v).2 hv, h⟩
  · rintro i j _ ⟨q, hq, rfl⟩ hl hr
    obtain rfl := eq_two_of_mem_interval I h₀ h₁ i j q hl hr
    obtain ⟨c, G, hc, hG, hker, hdir⟩ := heq q hq
    refine ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, c, G, hc, hG, fun v hv => ⟨trivial, hdir v hv⟩,
      fun w hw => ?_⟩
    obtain ⟨v, hv, h, h'⟩ := exists_productDiff_eq q (w.1 ⟨2, le_rfl⟩) w.2 hw.2
    refine ⟨v, (hker v).2 hv, Prod.ext (funext fun k => ?_) h⟩
    obtain ⟨k, hk⟩ := k
    obtain rfl : k = 2 := by fin_cases k <;> simp_all
    exact h'
  · exact IsEmbedding.of_comp
      (((withHeight r).continuous.comp ((hH.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))).fst.prodMk
        ((((withHeight r).continuous.comp ((hH.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd))).snd).prodMk
          ((contDiff_timePoint.continuous.comp continuous_fst).subtype_mk _)))
      Total.continuous_toAmbient hemb.isEmbedding
  · exact fun q hq w => mem_verticalSpace_product_iff hH hinj hd I h₀ h₁ hq w

end FusionFieldTheory
