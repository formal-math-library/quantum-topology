/-
The skein algebra of a marked surface carried along an embedding of surfaces.
-/
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.MarkedSummandAlgebra

/-!
# Marked skein algebras along embeddings

A smooth injective orientation preserving map of surfaces that keeps the boundary and the marked
points, and only them, carries links of a marked surface to links of a marked surface,
compatibly with isotopy, stacking and the skein relations.

## Main results

* `Export.exists_markedPush`: the homomorphism of skein algebras.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I F} {j : S → F}
  {B : Set S} {B' : Set F}

open Skein MarkedSkeinModule

set_option backward.isDefEq.respectTransparency false in
/-- An embedding of marked surfaces induces a homomorphism of their skein algebras, which sends
the class of a link to the class of its image. -/
theorem exists_markedPush (hj : ContMDiff I I ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (hbd : ∀ x, j x ∈ I.boundary F ↔ x ∈ I.boundary S)
    (hB : ∀ x, j x ∈ B' ↔ x ∈ B) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : MarkedSkeinModule o B R A →ₐ[R] MarkedSkeinModule o' B' R A,
      ∀ (L : MarkedLink I B) (L' : MarkedLink I B'), L'.1 = Prod.map j (id : ℝ → ℝ) '' L.1 →
        f (mk o R A L) = mk o' R A L' := by
  have hd : ∀ x, Injective (mfderiv I I j x) := Skein.injective_mfderiv_of_preserves ho
  let push : MarkedLink I B → MarkedLink I B' := fun L =>
    ⟨Prod.map j (id : ℝ → ℝ) '' L.1, L.2.map hj hinj hd hbd hB⟩
  have hJ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    hj.prodMap contMDiff_id
  have hJi : Injective (Prod.map j (id : ℝ → ℝ)) := hinj.prodMap injective_id
  have hJo : (thickenedOrientation o).Preserves (thickenedOrientation o')
      (Prod.map j (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap ho
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      (hj.mdifferentiable (by simp)) mdifferentiable_id
  have hiso : ∀ L L' : MarkedLink I B, L.IsotopicB L' →
      mk o' R A (push L) = mk o' R A (push L') := by
    rintro L L' ⟨n, m, c, a, hs, hP, h0, h1⟩
    refine mk_eq_of_isotopicB R A ⟨n, m, fun u i => Prod.map j (id : ℝ → ℝ) ∘ c u i,
      fun u i => Prod.map j (id : ℝ → ℝ) ∘ a u i,
      ⟨fun i => hJ.comp (hs.1 i), fun i => hJ.comp_contMDiffOn (hs.2 i)⟩,
      fun u hu => (hP u hu).map hj hinj hd hbd hB, ?_, ?_⟩
    · rw [TangleStack.bandSystemSet_comp, ← h0]
    · rw [TangleStack.bandSystemSet_comp, ← h1]
  have htriple : ∀ Lp L0 Li : MarkedLink I B, MarkedLink.IsSkeinTriple o Lp L0 Li →
      MarkedLink.IsSkeinTriple o' (push Lp) (push L0) (push Li) := by
    rintro Lp L0 Li ⟨φ, hφ, ⟨n, m, c, a, hP, hL, hover, hunder⟩, e1, e2, e3, e4, e5⟩
    have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsCrossStrip c φ σ →
        IsCrossStrip (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
          (Prod.map j (id : ℝ → ℝ) ∘ φ) σ := by
      rintro σ ⟨i, t₀, v, ε, hv, hε, hs⟩
      exact ⟨i, t₀, v, ε, hv, hε, fun t ht s hs' => congrArg _ (hs t ht s hs')⟩
    have harc : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsArcCrossStrip a φ σ →
        IsArcCrossStrip (fun i => Prod.map j (id : ℝ → ℝ) ∘ a i)
          (Prod.map j (id : ℝ → ℝ) ∘ φ) σ := by
      rintro σ ⟨i, t₀, v, ε, hv, hε, hs⟩
      exact ⟨i, t₀, v, ε, hv, hε, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1, congrArg _ (hs t ht s hs').2.2⟩⟩
    refine ⟨_, hφ.comp hJ hJi hJo,
      ⟨n, m, _, _, hP.map hj hinj hd hbd hB, by
        show Prod.map j (id : ℝ → ℝ) '' Lp.1 = _
        rw [hL, TangleStack.bandSystemSet_comp],
        hover.imp (hstrip _) (harc _), hunder.imp (hstrip _) (harc _)⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [push, image_comp, ← image_inter hJi, ← image_sdiff hJi, e1, e2, e3, e4]
    exact congrArg _ (e4.symm.trans e5)
  have htriv : ∀ L L' : MarkedLink I B, MarkedLink.IsTrivialUnion o L L' →
      MarkedLink.IsTrivialUnion o' (push L) (push L') := by
    rintro L L' ⟨φ, hφ, hdis, hL'⟩
    refine ⟨_, hφ.comp hJ hJi hJo, ?_, ?_⟩
    · rw [image_comp]
      exact (disjoint_image_iff hJi).2 hdis
    · show Prod.map j (id : ℝ → ℝ) '' L'.1 = _
      rw [hL', image_union, image_comp]
  obtain ⟨φ, hφ⟩ := exists_lift o R A (fun L => mk o' R A (push L)) hiso
    (fun Lp L0 Li h => mk_skeinTriple o' R A (htriple Lp L0 Li h))
    (fun L L' h => (mk_trivialUnion o' R A (htriv L L' h)).trans (neg_smul _ _).symm)
  have hmul : ∀ x y, φ (x * y) = φ x * φ y := fun x y => by
    refine induction_on R A (p := fun x => φ (x * y) = φ x * φ y) x (fun L => ?_)
      (fun u v hu hv => by rw [add_mul, map_add, map_add, hu, hv, add_mul])
      (fun t u hu => by rw [smul_mul_assoc, map_smul, map_smul, hu, smul_mul_assoc])
    refine induction_on R A
      (p := fun y => φ (mk o R A L * y) = φ (mk o R A L) * φ y) y (fun L' => ?_)
      (fun u v hu hv => by rw [mul_add, map_add, map_add, hu, hv, mul_add])
      (fun t u hu => by rw [mul_smul_comm, map_smul, map_smul, hu, mul_smul_comm])
    simp only [mk_mul_mk, hφ]
    refine congrArg (mk o' R A) (Subtype.ext ?_)
    change Prod.map j id '' (Prod.map id Height.up '' L'.1 ∪ Prod.map id Height.down '' L.1) =
      Prod.map id Height.up '' (Prod.map j id '' L'.1) ∪
        Prod.map id Height.down '' (Prod.map j id '' L.1)
    simp only [image_union, image_image]
    rfl
  refine ⟨AlgHom.ofLinearMap φ ?_ hmul, fun L L' h => ?_⟩
  · rw [one_eq_mk, hφ, one_eq_mk]
    exact congrArg (mk o' R A) (Subtype.ext (image_empty _))
  · exact (hφ L).trans (congrArg (mk o' R A) (Subtype.ext h.symm))

end Export

end
