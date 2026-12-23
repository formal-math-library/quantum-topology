/-
Skein modules of manifolds with boundary and of open parts containing their interior.
-/
import Canon.Lemmas.Skein.CoreComplement.TripleOpens
import Canon.Lemmas.Skein.CoreComplement.Relations
import Canon.Lemmas.Skein.PunctureIsotopy
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.FramedLinkOpens
import Canon.Lemmas.Skein.FiniteGeneration.Reduction
import Canon.Lemmas.Skein.Height

/-!
# Restricting skein modules to the interior

Framed links of bands, their isotopies and the balls of the skein relations stay in the interior,
so the skein module of a manifold maps linearly to that of every open part containing the
interior, each link going to itself.  For a thickened surface this map inverts the homomorphism
induced by the inclusion of the part, which is therefore an isomorphism of skein algebras.

## Main results

* `Export.exists_linearMap_restrictOpens`: the map to an open part containing the interior.
* `Export.bijective_inclOpens_of_interior_subset`: the isomorphism of skein algebras.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Export

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein module maps to that of an open part containing the interior, each framed link
going to itself. -/
theorem exists_linearMap_restrictOpens {U : Opens M} (hU : I.interior M ⊆ U) :
    ∃ ρ : Skein.SkeinModule o R A →ₗ[R] Skein.SkeinModule (o.restrictOpens U) R A,
      ∀ (L : Skein.FramedLink I M) (K : Skein.FramedLink I U),
        Subtype.val '' (K : Set U) = (L : Set M) →
          ρ (Skein.SkeinModule.mk o R A L) = Skein.SkeinModule.mk (o.restrictOpens U) R A K := by
  classical
  have hsub : ∀ L : Skein.FramedLink I M, (L : Set M) ⊆ U := fun L x hx => by
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    have hL' : (L : Set M) = Skein.bandSet b := hL
    rw [hL'] at hx
    obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact hU (hb.2.2.2.2 i s t ht)
  choose K hK using fun L : Skein.FramedLink I M => L.exists_opens (hsub L)
  let f : Skein.FramedLink I M → Skein.SkeinModule (o.restrictOpens U) R A :=
    fun L => Skein.SkeinModule.mk (o.restrictOpens U) R A (K L)
  have hf : ∀ (L : Skein.FramedLink I M) (K' : Skein.FramedLink I U),
      Subtype.val '' (K' : Set U) = (L : Set M) →
      f L = Skein.SkeinModule.mk (o.restrictOpens U) R A K' := fun L K' h =>
    congrArg (Skein.SkeinModule.mk (o.restrictOpens U) R A) (SetLike.coe_injective
      (Set.image_injective.2 Subtype.val_injective ((hK L).trans h.symm)))
  have hiso : ∀ L L' : Skein.FramedLink I M, L.IsotopicB L' → f L = f L' := fun L L' h =>
    h.map_eq fun L L' hLL' => by
      obtain ⟨n, F, hF, hband, h0, h1⟩ := hLL'
      exact Skein.SkeinModule.mk_eq_of_isotopic _ R A
        (Skein.FramedLink.bandIsotopic_opens_of_forall_mem hF hband
          (fun u hu i s t ht => hU ((hband u hu).2.2.2.2 i s t ht)) ((hK L).trans h0)
          ((hK L').trans h1)).isotopic
  have hball : ∀ φ : EuclideanSpace ℝ (Fin 3) → M, Skein.IsOrientedBall o φ →
      φ '' Skein.standardBall ⊆ U := fun φ hφ => image_subset_iff.2 fun _ _ =>
    hU (Skein.isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint)
  have hskein : ∀ Lp L0 Li : Skein.FramedLink I M, Skein.IsSkeinTriple o Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li := fun Lp L0 Li h => by
    obtain ⟨φ, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, hat⟩ := Skein.KCF.isSkeinTriple_iff_exists.1 h
    obtain ⟨Kp, K0, Ki, hKt, ep, e0, ei⟩ := Skein.CoreComplement.exists_isSkeinTriple_opens hat
      (hball φ hat.ball) (hsub Lp) (hsub L0) (hsub Li)
    rw [hf Lp Kp ep, hf L0 K0 e0, hf Li Ki ei]
    exact Skein.SkeinModule.mk_skeinTriple _ R A hKt
  have htriv : ∀ L L' : Skein.FramedLink I M, Skein.IsTrivialUnion o L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L) := by
    rintro L L' ⟨φ, hφ, hd, hL'⟩
    obtain ⟨K₀, K₁, hKt, e, e'⟩ := Skein.CoreComplement.exists_isTrivialUnion_opens hφ hd hL'
      (hball φ hφ) (hsub L)
    rw [hf L K₀ e, hf L' K₁ e']
    exact Skein.SkeinModule.mk_trivialUnion _ R A hKt
  refine ⟨Skein.SkeinModule.lift o R A f hiso hskein htriv, fun L K' h => ?_⟩
  rw [Skein.SkeinModule.lift_mk]
  exact hf L K' h

end General

section Surface

attribute [local instance 2000] ContMDiffAdd.toIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The inclusion of an open part containing the interior of a surface induces an isomorphism of
skein algebras. -/
theorem bijective_inclOpens_of_interior_subset {U : Opens F} (hU : I.interior F ⊆ U) :
    Bijective (Skein.SkeinAlgebra.inclOpens o R A U) := by
  let V : Opens (F × ℝ) := ⟨Prod.fst ⁻¹' (U : Set F), U.isOpen.preimage continuous_fst⟩
  obtain ⟨ρ, hρ⟩ := exists_linearMap_restrictOpens (Skein.thickenedOrientation o) R A (U := V)
    fun p hp => hU (Skein.Height.mem_interior_prod_real_iff.1 hp)
  let j : V → U × ℝ := fun p => (⟨(p : F × ℝ).1, p.2⟩, (p : F × ℝ).2)
  have h1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞ fun p : V => (⟨(p : F × ℝ).1, p.2⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff U fun p : V => (⟨(p : F × ℝ).1, p.2⟩ : U)).1
      (contMDiff_fst.comp contMDiff_subtype_val)
  have hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ j :=
    h1.prodMk (contMDiff_snd.comp contMDiff_subtype_val)
  have hji : Injective j := fun p q hpq =>
    Subtype.ext (Prod.ext (congrArg (fun z => (z.1 : F)) hpq) (congrArg (fun z => z.2) hpq))
  have hv : ContMDiff I I ∞ (Subtype.val : U → F) := contMDiff_subtype_val
  have hP : (Skein.thickenedOrientation (o.restrictOpens U)).Preserves
      (Skein.thickenedOrientation o) (Prod.map (Subtype.val : U → F) (id : ℝ → ℝ)) :=
    Skein.preserves_prodMap_id_of_contMDiff hv (o.restrictOpens_preserves U)
  have hjo : ((Skein.thickenedOrientation o).restrictOpens V).Preserves
      (Skein.thickenedOrientation (o.restrictOpens U)) j := fun p =>
    Manifold.Orientation.PreservesAt.of_comp_left
      (g := Prod.map (Subtype.val : U → F) (id : ℝ → ℝ)) (f := j) (hP _)
      ((Skein.thickenedOrientation o).restrictOpens_preserves V p)
      ((hv.prodMap (contMDiff_id (I := 𝓘(ℝ, ℝ)))).mdifferentiableAt (by simp))
      (hj.mdifferentiableAt (by simp))
  let ψ := (Skein.SkeinModule.map ((Skein.thickenedOrientation o).restrictOpens V)
    (Skein.thickenedOrientation (o.restrictOpens U)) R A j).comp ρ
  let ι := (Skein.SkeinAlgebra.inclOpens o R A U).toLinearMap
  have hψ : ∀ K, ψ (ι (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens U))
      R A K)) = Skein.SkeinModule.mk _ R A K := by
    intro K
    let L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
      ⟨Prod.map Subtype.val id '' (K : Set (U × ℝ)),
          Skein.FramedLink.exists_bands_image_of_preserves
        (Skein.contMDiff_prodMap_id hv) (Subtype.val_injective.prodMap injective_id) hP K⟩
    have hι : ι (Skein.SkeinModule.mk _ R A K) = Skein.SkeinModule.mk _ R A L :=
      Skein.SkeinModule.map_prodMap_id_mk_of_coe_eq hv Subtype.val_injective
        (o.restrictOpens_preserves U) rfl
    obtain ⟨K₀, hK₀⟩ := L.exists_opens (U := V) fun p hp => by
      obtain ⟨q, -, rfl⟩ := hp
      exact q.1.2
    show (Skein.SkeinModule.map _ _ R A j) (ρ (ι _)) = _
    rw [hι, hρ L K₀ hK₀, Skein.SkeinModule.map_mk_of_coe_eq hj hji hjo]
    refine (Set.image_injective.2 (Subtype.val_injective.prodMap injective_id)) ?_
    rw [image_image]
    exact hK₀.symm
  have hleft : ψ.comp ι = LinearMap.id := Skein.SkeinModule.hom_ext _ R A hψ
  have hinv : LeftInverse (ψ : _ → _) (Skein.SkeinAlgebra.inclOpens o R A U) := fun x =>
    LinearMap.congr_fun hleft x
  refine ⟨hinv.injective, fun x => ?_⟩
  induction x using Skein.SkeinModule.induction_on with
  | hmk L =>
    exact Skein.SkeinAlgebra.mk_mem_range_inclOpens o R A fun p hp =>
      hU (L.fst_mem_interior hp)
  | hadd x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | hsmul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, map_smul _ r a⟩

end Surface

end Export
