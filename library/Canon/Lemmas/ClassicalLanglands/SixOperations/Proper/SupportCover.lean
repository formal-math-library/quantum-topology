import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.LineProduct
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# A morphism near a closed set that is closed over the target

If a closed subscheme `Z` of `T` stays a closed subscheme of `S` under `g : T ⟶ S`, then locally
on `S` the part of `Z` lies in an affine open of `T`, which immerses over `S` into a product with
projective lines in which that part of `Z` is closed. This reduces the direct image of objects
supported on `Z` to projections from such products.

## Main results

* `AlgebraicGeometry.exists_isAffineOpen_preimage_subset`.
* `AlgebraicGeometry.exists_isImmersion_lineProduct_of_support`.
-/

open CategoryTheory Limits TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry

/-- If `Z` is closed in `T` and in `S`, then every point of `S` has an affine neighbourhood over
which the part of `Z` lies in an affine open of `T`. -/
theorem exists_isAffineOpen_preimage_subset {T S Z : Scheme.{u}} (g : T ⟶ S) (i : Z ⟶ T)
    [IsClosedImmersion (i ≫ g)] (s : S) :
    ∃ (W : S.Opens) (Ω : T.Opens), s ∈ W ∧ IsAffineOpen W ∧ IsAffineOpen Ω ∧
      Ω ≤ g ⁻¹ᵁ W ∧ i ⁻¹ᵁ Ω = (i ≫ g) ⁻¹ᵁ W := by
  by_cases hs : s ∈ Set.range (i ≫ g)
  · obtain ⟨z, rfl⟩ := hs
    obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hsW₀, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((i ≫ g) z)) isOpen_univ
    obtain ⟨_, ⟨Ω₀, hΩ₀, rfl⟩, hzΩ₀, hΩW⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open
        (show i z ∈ (g ⁻¹ᵁ W₀ : Set T) from hsW₀) (g ⁻¹ᵁ W₀).isOpen
    have hΩW' : Ω₀ ≤ g ⁻¹ᵁ W₀ := hΩW
    -- the part of `Z` outside `Ω₀` has closed image missing the point
    let E : S.Opens := ⟨((i ≫ g) '' ((i ⁻¹ᵁ Ω₀ : Z.Opens) : Set Z)ᶜ)ᶜ,
      ((i ≫ g).isClosedEmbedding.isClosedMap _ (i ⁻¹ᵁ Ω₀).isOpen.isClosed_compl).isOpen_compl⟩
    have hzE : (i ≫ g) z ∈ E := fun ⟨z', hz', he⟩ =>
      hz' ((i ≫ g).isClosedEmbedding.injective he ▸ hzΩ₀)
    obtain ⟨r, hrE, hzr⟩ := hW₀.exists_basicOpen_le (V := E) ⟨_, hzE⟩ hsW₀
    refine ⟨S.basicOpen r,
      T.basicOpen (T.presheaf.map (homOfLE hΩW').op (g.app W₀ r)), hzr, hW₀.basicOpen r,
      hΩ₀.basicOpen _, ?_, ?_⟩
    · rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
      exact inf_le_right
    · rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
      ext z'
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      by_contra hz'
      exact hrE h ⟨z', hz', rfl⟩
  · obtain ⟨_, ⟨W, hW, rfl⟩, hsW, hWs⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
      (show s ∈ (Set.range (i ≫ g))ᶜ from hs)
      (i ≫ g).isClosedEmbedding.isClosed_range.isOpen_compl
    exact ⟨W, ⊥, hsW, hW, isAffineOpen_bot T, bot_le,
      TopologicalSpace.Opens.ext (Set.ext fun z =>
        ⟨fun h => h.elim, fun h => (hWs h ⟨z, rfl⟩).elim⟩)⟩

variable {A : Type u} [CommRing A]

/-- Let `g : T ⟶ S` be of finite type between schemes over a ring `A`, and let `i : Z ⟶ T` be a
closed immersion that stays one in `S`. Near every point of `S`, the part of `Z` lies in an affine
open `Ω` of `T` with an immersion over `S` into the product of an affine open `W` with a proper
member of `C`, in which that part of `Z` is closed. -/
theorem exists_isImmersion_lineProduct_of_support {T S Z : Scheme.{u}} (a : S ⟶ Spec (.of A))
    [LocallyOfFiniteType a] (g : T ⟶ S) [LocallyOfFiniteType g] (i : Z ⟶ T)
    [IsClosedImmersion (i ≫ g)]
    (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of A)) → Prop)
    (hline : C (projectiveLine A).hom)
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of A)) (r : R ⟶ Spec (.of A)),
      C q → C r → C (pullback.fst q r ≫ q))
    (s : S) :
    ∃ (W : S.Opens) (Ω : T.Opens) (hΩW : Ω ≤ g ⁻¹ᵁ W) (Q : Scheme.{u}) (t : Q ⟶ Spec (.of A))
      (k : Ω.toScheme ⟶ pullback (W.ι ≫ a) t),
      s ∈ W ∧ IsAffineOpen W ∧ IsAffineOpen Ω ∧ i ⁻¹ᵁ Ω = (i ≫ g) ⁻¹ᵁ W ∧ C t ∧ IsProper t ∧
        IsImmersion k ∧ k ≫ pullback.fst (W.ι ≫ a) t = g.resLE W Ω hΩW ∧
        IsClosedImmersion ((i ∣_ Ω) ≫ k) := by
  obtain ⟨W, Ω, hsW, hW, hΩ, hΩW, hZ⟩ := exists_isAffineOpen_preimage_subset g i s
  have : IsAffine Ω.toScheme := hΩ
  obtain ⟨Q, t, j, hCt, ht, hj, hjt⟩ :=
    exists_isImmersion_lineProduct C hline hprod (g.resLE W Ω hΩW ≫ W.ι ≫ a)
  let k : Ω.toScheme ⟶ pullback (W.ι ≫ a) t := pullback.lift (g.resLE W Ω hΩW) j hjt.symm
  have hfst : k ≫ pullback.fst (W.ι ≫ a) t = g.resLE W Ω hΩW := pullback.lift_fst _ _ _
  have : IsImmersion k := by
    have : IsImmersion (k ≫ pullback.snd (W.ι ≫ a) t) := by rw [pullback.lift_snd]; exact hj
    exact IsImmersion.of_comp k (pullback.snd (W.ι ≫ a) t)
  refine ⟨W, Ω, hΩW, Q, t, k, hsW, hW, hΩ, hZ, hCt, ht, this, hfst, ?_⟩
  have hρ : ((i ∣_ Ω) ≫ k) ≫ pullback.fst (W.ι ≫ a) t =
      (Z.isoOfEq hZ).hom ≫ (i ≫ g) ∣_ W := by
    rw [← cancel_mono W.ι, Category.assoc, Category.assoc, reassoc_of% hfst, Category.assoc,
      Scheme.Hom.resLE_comp_ι, morphismRestrict_ι_assoc, morphismRestrict_ι,
      Scheme.isoOfEq_hom_ι_assoc]
  have : IsClosedImmersion (((i ∣_ Ω) ≫ k) ≫ pullback.fst (W.ι ≫ a) t) :=
    hρ ▸ IsClosedImmersion.comp _ _
  exact IsClosedImmersion.of_comp _ (pullback.fst (W.ι ≫ a) t)

end AlgebraicGeometry
