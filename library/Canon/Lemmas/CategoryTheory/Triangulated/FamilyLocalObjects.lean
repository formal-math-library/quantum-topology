import Canon.Lemmas.CategoryTheory.Triangulated.Colocalization
import Canon.Lemmas.CategoryTheory.Triangulated.FamilyGenerators

/-!
# Compactness and local objects of a finite family of localisations

Let finitely many localisations of a triangulated category jointly detect zero objects, each
preserving what the others kill. An object is compact if all its images are. If the localisations
are monoidal and the unit generates each target, the objects pushed forward from each target are
closed under tensoring with any object: both the objects killed and the local ones are ideals.

## Main results

* `CategoryTheory.Triangulated.factorsFiniteSums_of_family`: compactness is local.
* `CategoryTheory.Triangulated.isIso_unit_app_tensor`: local objects form an ideal.
-/

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick MonoidalCategory

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {ι : Type*} {B : ι → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  [∀ i, HasShift (B i) ℤ] [∀ i, HasZeroObject (B i)]
  [∀ i, ∀ n : ℤ, (shiftFunctor (B i) n).Additive] [∀ i, Pretriangulated (B i)]
  {l : ∀ i, T ⥤ B i} [∀ i, (l i).CommShift ℤ] [∀ i, (l i).IsTriangulated]
  {r : ∀ i, B i ⥤ T} (adj : ∀ i, l i ⊣ r i) [∀ i, (r i).CommShift ℤ]
  [∀ i, (r i).IsTriangulated] [∀ i, (r i).Full] [∀ i, (r i).Faithful]
  (hcover : ∀ M, (∀ i, IsZero ((l i).obj M)) → IsZero M)
  (hcomm : ∀ i j M, IsZero ((l j).obj M) → IsZero ((l j).obj ((r i).obj ((l i).obj M))))
  [HasCoproducts.{w} T] [∀ i, HasCoproducts.{w} (B i)]
  [∀ i, ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (r i)]

include adj hcover hcomm in
omit [∀ i, (r i).IsTriangulated] in
/-- **Compactness is local on a finite cover.** -/
theorem factorsFiniteSums_of_family [Finite ι] {X : T}
    (hX : ∀ i, factorsFiniteSums.{w} (B i) ((l i).obj X)) : factorsFiniteSums.{w} T X := by
  suffices main : ∀ (t : List ι) {J : Type w} (N : J → T),
      (∀ j k, k ∉ t → IsZero ((l k).obj (N j))) →
      ∀ f : X ⟶ ∐ N, ∃ s : Finset J, f ≫ sigmaRestrict N s = f by
    intro J N _ f
    have := Fintype.ofFinite ι
    exact main Finset.univ.toList N (fun j k hk => absurd (by simp) hk) f
  intro t
  induction t with
  | nil =>
    intro J N hN f
    have h0 : IsZero (∐ N) := (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j =>
      (hcover _ fun k => hN j k List.not_mem_nil).eq_of_src _ _)
    exact ⟨∅, h0.eq_of_tgt _ _⟩
  | cons i t ih =>
    intro J N hN f
    classical
    have : PreservesColimitsOfSize.{w, w} (l i) := (adj i).leftAdjoint_preservesColimits
    obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict (l i) N (hX i) ((l i).map f)
    have hg : (l i).map (f - f ≫ sigmaRestrict N s) = 0 := by
      rw [Functor.map_sub, (l i).map_comp, hs, sub_self]
    choose F a δ hF hF₀ using fun j => exists_fibre_triangle (adj i) (N j)
    have hloc := isClosedUnderColimitsOfShape_localisationKernel.{w} adj i
    obtain ⟨K, p, q, hK, hK'⟩ := CompactLocalizing.trW_sigmaMap
      (localisationKernel l i).rightOrthogonal a fun j =>
        ObjectProperty.trW.mk _ (hF j) (rightOrthogonal_localisationKernel_obj adj i _)
    have := isIso_unit_of_rightOrthogonal adj hK'
    obtain ⟨h, hh⟩ : ∃ h : X ⟶ ∐ F, f - f ≫ sigmaRestrict N s = h ≫ Limits.Sigma.map a :=
      Triangle.coyoneda_exact₂ _ hK _ ((cancel_mono ((adj i).unit.app K)).1
        ((assoc _ _ _).trans ((comp_eq_zero_of_map_eq_zero (adj i) hg
          (p ≫ (adj i).unit.app K)).trans zero_comp.symm)))
    obtain ⟨u, hu⟩ := ih F (fun j k hk => by
      rcases eq_or_ne k i with rfl | hki
      · exact hF₀ j
      · have hk' : IsZero ((l k).obj (N j)) := hN j k (by simp [hk, hki])
        exact Triangle.isZero₁_of_isZero₂₃ _ ((l k).map_distinguished _ (hF j)) hk'
          (hcomm i k _ hk')) h
    refine ⟨s ∪ u, ?_⟩
    have hgu : (f - f ≫ sigmaRestrict N s) ≫ sigmaRestrict N u = f - f ≫ sigmaRestrict N s := by
      have hnat : Limits.Sigma.map a ≫ sigmaRestrict N u =
          sigmaRestrict F u ≫ Limits.Sigma.map a := Sigma.hom_ext _ _ fun j => by
        rw [Sigma.ι_map_assoc, ← assoc (Sigma.ι F j)]
        by_cases hj : j ∈ u
        · rw [ι_sigmaRestrict_of_mem N hj, ι_sigmaRestrict_of_mem F hj, Sigma.ι_map]
        · rw [ι_sigmaRestrict_of_notMem N hj, ι_sigmaRestrict_of_notMem F hj, comp_zero, zero_comp]
      rw [hh, assoc, hnat, ← assoc, hu]
    have hss : (f ≫ sigmaRestrict N s) ≫ sigmaRestrict N s = f ≫ sigmaRestrict N s := by
      rw [assoc]
      congr 1
      conv_lhs => rw [sigmaRestrict, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun j hj => by
        rw [assoc, ← sigmaRestrict, ι_sigmaRestrict_of_mem N hj]
    have hsum : f = f ≫ sigmaRestrict N s + (f - f ≫ sigmaRestrict N s) := by abel
    rw [hsum, Preadditive.add_comp, comp_sigmaRestrict_mono N Finset.subset_union_left hss,
      comp_sigmaRestrict_mono N Finset.subset_union_right hgu]

variable [IsTriangulated T] [MonoidalCategory T] [∀ i, MonoidalCategory (B i)] [∀ i, (l i).Monoidal]
  [∀ i, ∀ b : B i, (tensorLeft b).CommShift ℤ] [∀ i, ∀ b : B i, (tensorLeft b).IsTriangulated]
  [∀ i, ∀ b : B i, ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft b)]
  [∀ i, IsTriangulated (B i)] [∀ i, LocallySmall.{w} (B i)]
  (hunit : ∀ i, factorsFiniteSums.{w} (B i) (𝟙_ (B i)))
  (hunit' : ∀ i, ∀ b : B i, (∀ (n : ℤ) (f : (𝟙_ (B i))⟦n⟧ ⟶ b), f = 0) → IsZero b)

include adj hcover hcomm hunit hunit' in
omit [HasCoproducts.{w} T] [IsTriangulated T] in
/-- **The objects pushed forward from one target form an ideal.** -/
theorem isIso_unit_app_tensor (i : ι) (W X : T) (hW : IsIso ((adj i).unit.app W)) :
    IsIso ((adj i).unit.app (W ⊗ X)) := by
  let K := localisationKernel l i
  have hWloc : K.rightOrthogonal W := K.rightOrthogonal.prop_of_iso
    (asIso ((adj i).unit.app W)).symm (rightOrthogonal_localisationKernel_obj adj i _)
  obtain ⟨z, a, δ, hT⟩ := distinguished_cocone_triangle₁ ((adj i).unit.app (W ⊗ X))
  have hz : IsZero ((l i).obj z) := (Triangle.isZero₁_iff_isIso₂ _
    ((l i).map_distinguished _ hT)).2 (inferInstanceAs (IsIso ((l i).map ((adj i).unit.app _))))
  refine (Triangle.isZero₁_iff_isIso₂ _ hT).1 (hcover z fun j => ?_)
  let K' : ObjectProperty (B j) := K.inverseImage (r j)
  have hK' : ∀ b : B j, K'.rightOrthogonal b ↔ K.rightOrthogonal ((r j).obj b) := fun b => by
    refine ⟨fun hb Y f hY => ((adj j).homEquiv _ _).symm.injective ?_, fun hb Y f hY =>
      (r j).map_injective ((hb ((r j).map f) hY).trans ((r j).map_zero _ _).symm)⟩
    have hY' : K' ((l j).obj Y) := hcomm j i Y hY
    exact (hb (((adj j).homEquiv _ _).symm f) hY').trans
      (hb (((adj j).homEquiv _ _).symm 0) hY').symm
  have hlocal : ∀ N, K.rightOrthogonal N → K'.rightOrthogonal ((l j).obj N) := fun N hN => by
    obtain ⟨F, b, d, hF⟩ := distinguished_cocone_triangle₁ ((adj j).unit.app N)
    exact (hK' _).2 (rightOrthogonal_obj₃ (P := localisationKernel l j) (Q := K)
      (hasLocalTriangles_localisationKernel adj i)
      (preservesKernel_localisationKernel adj hcomm i j) hF
      ((Triangle.isZero₁_iff_isIso₂ _ ((l j).map_distinguished _ hF)).2
        (inferInstanceAs (IsIso ((l j).map ((adj j).unit.app N)))))
      (rightOrthogonal_localisationKernel_obj adj j _) hN)
  have := isClosedUnderColimitsOfShape_localisationKernel.{w} adj i
  have : ∀ J : Type w, K'.rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J => ⟨fun N ⟨p⟩ => (hK' N).2 (K.rightOrthogonal.prop_of_isColimit
      (isColimitOfPreserves (r j) p.isColimit) fun k => (hK' _).1 (p.prop_diag_obj k))⟩
  -- the objects whose product with the image of `W` is local contain the unit, hence everything
  let P : ObjectProperty (B j) := K'.rightOrthogonal.inverseImage (tensorLeft ((l j).obj W))
  have : ∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J => ⟨fun N ⟨p⟩ => K'.rightOrthogonal.prop_of_isColimit
      (isColimitOfPreserves (tensorLeft ((l j).obj W)) p.isColimit) fun k => p.prop_diag_obj k⟩
  have hP : ∀ b, P b := fun b => by
    let G : PUnit.{w + 1} → B j := fun _ => 𝟙_ (B j)
    obtain ⟨A, Z, f, g, h, hA, hAG, hZ⟩ := exists_colocalization G (fun _ => hunit j) b
    have hZ₀ : IsZero Z := hunit' j Z fun n f =>
      (rightOrthogonal_localizing_iff G Z).1 hZ PUnit.unit n f
    have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hA).1 hZ₀
    exact P.prop_of_iso (asIso f) (localizing_le G P (fun _ =>
      K'.rightOrthogonal.prop_of_iso (ρ_ _).symm (hlocal W hWloc)) _ hAG)
  have h₂ : K'.rightOrthogonal ((l j).obj (W ⊗ X)) :=
    K'.rightOrthogonal.prop_of_iso (Functor.Monoidal.μIso (l j) W X) (hP ((l j).obj X))
  have h₃ := hlocal _ (rightOrthogonal_localisationKernel_obj adj i ((l i).obj (W ⊗ X)))
  have hjz : K' ((l j).obj z) := hcomm j i z hz
  exact (IsZero.iff_id_eq_zero _).2
    (K'.rightOrthogonal.ext_of_isTriangulatedClosed₁ _ ((l j).map_distinguished _ hT) h₂ h₃
      (𝟙 _) hjz)

end CategoryTheory.Triangulated
