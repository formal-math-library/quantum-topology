/-
Simplices of products of families of surfaces, and their faces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductStructure
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.UnitFaces
import Canon.Lemmas.Bordism.Higher.TimePoint

/-!
# Simplices of products of families of surfaces

A structured product of a family of surfaces between the intervals of the first two directions
is a simplex of bordisms at the level of the objects of the closed cells of dimension two, and
its restriction to a vertex is the product of the member of the family at that vertex.

## Main results

* `FusionFieldTheory.exists_surfaceSimplex`: the simplex.
* `FusionFieldTheory.preimage_productGraph`: the restriction to a vertex.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {r l : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

omit [TopologicalSpace X] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E] in
/-- The graph of a product restricted to a vertex is that of the member of the family there. -/
theorem preimage_productGraph (H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ))
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l) (g : (Fin l → ℝ) × S × ℝ → X)
    (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)) (f : Fin 1 → Fin (l + 1))
    (a : Fin l → ℝ) (hf : ExtSimplex.map f (timePoint 0) = timePoint a) :
    GraphInf.map f ⁻¹' productGraph H I g A =
      productGraph (l := 0) (fun _ => H a) (fun i => (I i).spatial f) (fun q => g (a, q.2))
        fun q => A (a, q.2) := by
  have hdom : ∀ q : (Fin 0 → ℝ) × S × ℝ,
      q ∈ productDomain (fun i => (I i).spatial f) ↔ (a, q.2) ∈ productDomain I := by
    intro q
    obtain ⟨t, x, c⟩ := q
    obtain rfl : t = 0 := Subsingleton.elim _ _
    simp only [productDomain, IntSimplex.spatial, mem_ofPred_eq, hf]
  ext z
  constructor
  · rintro ⟨⟨b, x, c⟩, hq, u, d, h⟩
    have hb : b = a := timePoint_injective ((congrArg (fun w => w.1.1.2.2) h).trans
      ((congrArg (ExtSimplex.map f) (eq_timePoint_zero z.1.1.2.2)).trans hf))
    subst hb
    refine ⟨((0 : Fin 0 → ℝ), x, c), (hdom _).2 hq, u, d, ?_⟩
    have e1 := congrArg (fun w => w.1.1.1) h
    have e2 := congrArg (fun w => w.1.1.2.1) h
    have e3 := congrArg (fun w => w.1.2) h
    have e4 := congrArg Prod.snd h
    exact Prod.ext (Prod.ext (Prod.ext e1 (Prod.ext e2 (eq_timePoint_zero _).symm)) e3) e4
  · rintro ⟨⟨t, x, c⟩, hq, u, d, rfl⟩
    refine ⟨(a, x, c), (hdom _).1 hq, u, d, ?_⟩
    obtain rfl : t = 0 := Subsingleton.elim _ _
    exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hf.symm)) rfl) rfl

variable [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  {H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}

/-- **A structured product of a family of surfaces is a simplex of bordisms** between the
intervals of the first two directions. -/
theorem exists_surfaceSimplex
    (hH : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞
      (fun q : (Fin l → ℝ) × S => H q.1 q.2))
    (hinj : ∀ t, Function.Injective (H t))
    (hd : ∀ t x, Function.Injective
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x))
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
      A q (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2.1 u, c) = 0 →
        u = 0 ∧ c = 0) :
    ∃ σ : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 (1 + 2)).obj (1 : ℕ)).obj
        (op (loopIndex 2 (zeroIndex 1)))) _⦋l⦌,
      σ.1.1 = I ∧ σ.1.2 0 = productGraph H I g A ∧ IsBetween σ := by
  obtain ⟨σ₀, hI, hG⟩ := exists_productStrSimplex hH hinj hd I hbdd h₀ h₁ hg A hA hker
  refine ⟨⟨(I, fun _ => productGraph H I g A), ⟨r, fun _ => ⟨σ₀, hI, hG⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, rfl, rfl, ?_⟩
  rintro _ ⟨z, ⟨q, -, u, c, rfl⟩, rfl⟩ i hi
  simp only [productPoint, Total.toInf, withHeight_snd]
  fin_cases i
  · exact h₀ q.1 q.2.1
  · exact h₁ q.1 q.2.1
  · exact absurd hi (by simp)

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] in
/-- The vertex of a simplex of a product at a time is the product at that time. -/
theorem eq_of_productGraph {σ : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 (1 + 2)).obj
      (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋1⦌}
    {H : (Fin 1 → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)} {g : (Fin 1 → ℝ) × S × ℝ → X}
    {A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)}
    (hσ : σ.1.2 0 = productGraph H σ.1.1 g A)
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 (1 + 2)).obj
      (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌} (j : Fin 2) (a : Fin 1 → ℝ)
    (ha : ExtSimplex.map (SimplexCategory.δ j).toOrderHom (timePoint 0) = timePoint a)
    (hI : (fun i => (σ.1.1 i).spatial (SimplexCategory.δ j).toOrderHom) = p.1.1)
    (hp : productGraph (l := 0) (fun _ => H a) p.1.1 (fun q => g (a, q.2)) (fun q => A (a, q.2)) =
      p.1.2 0) :
    (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 (1 + 2)).obj (1 : ℕ)).obj
      (op (loopIndex 2 (zeroIndex 1)))).δ j σ = p := by
  refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine Eq.trans ?_ hp
  refine ((congrArg (GraphInf.map (SimplexCategory.δ j).toOrderHom ⁻¹' ·) hσ).trans
    (preimage_productGraph H σ.1.1 g A _ a ha)).trans ?_
  exact congrArg (fun J => productGraph (l := 0) (fun _ => H a) J (fun q => g (a, q.2))
    fun q => A (a, q.2)) hI

end FusionFieldTheory
