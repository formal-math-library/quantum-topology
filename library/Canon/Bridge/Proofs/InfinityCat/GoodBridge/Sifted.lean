import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Factorisation
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.IteratedColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Sifted simplicial sets in a larger universe

Right anodyne maps stay right anodyne in a larger universe, and restriction along them is a
homotopy equivalence of sections of right fibrations. With the factorisation of cofinal maps this
gives that a sifted simplicial set stays sifted in a larger universe, and that colimit cylinders
restrict along its diagonal.

## Main results

* `SSet.rightAnodyne_uliftFunctor_succ_map`
* `InfinityCat.isSifted_uliftFunctor_obj`
* `SSet.IsSifted_o.uliftFunctor_obj`
* `SSet.IsSifted_o.isColimitCylinder_lift`
-/

open CategoryTheory MonoidalCategory Simplicial Limits Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- A standard simplex in the next universe. -/
def stdSimplexSuccIso (n : ℕ) :
    uliftFunctor.{u + 1}.obj (Δ[n] : SSet.{u}) ≅ (Δ[n] : SSet.{u + 1}) :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    (Equiv.ulift.trans (stdSimplex.objEquiv.trans stdSimplex.objEquiv.symm))

/-- A horn in the next universe. -/
def hornSuccIso {n : ℕ} (i : Fin (n + 1)) :
    uliftFunctor.{u + 1}.obj (Λ[n, i] : SSet.{u}) ≅ (Λ[n, i] : SSet.{u + 1}) :=
  NatIso.ofComponents fun m ↦ Equiv.toIso
    { toFun x := ⟨(stdSimplexSuccIso n).hom.app m ⟨x.down.1⟩, x.down.2⟩
      invFun x := ⟨⟨((stdSimplexSuccIso n).inv.app m x.1).down, x.2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- Right anodyne maps stay right anodyne in the next universe. -/
theorem rightAnodyne_uliftFunctor_succ_map {A B : SSet.{u}} {i : A ⟶ B} (hi : rightAnodyne i) :
    rightAnodyne.{u + 1} (uliftFunctor.{u + 1}.map i) := by
  have : PreservesColimitsOfSize.{u, u} uliftFunctor.{u + 1, u} :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u}
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u + 1, u}))
  have : PreservesColimitsOfSize.{0, 0} uliftFunctor.{u + 1, u} :=
    inferInstanceAs (PreservesColimitsOfSize.{0, 0}
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u + 1, u}))
  have horn : ∀ {X Y : SSet.{u}} {j : X ⟶ Y}, rightHornInclusions_o j →
      rightAnodyne (uliftFunctor.{u + 1}.map j) := by
    intro X Y j hj
    simp only [rightHornInclusions_o, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    exact (rightAnodyne.arrow_mk_iso_iff
      (Arrow.isoMk (hornSuccIso i.1) (stdSimplexSuccIso (n + 1)) rfl)).2
        (rightAnodyne_horn i.2.ne')
  suffices h : (MorphismProperty.coproducts.{u} rightHornInclusions_o.{u}).pushouts ≤
      rightAnodyne.{u + 1}.inverseImage uliftFunctor.{u + 1} by
    rw [rightAnodyne_eq_retracts_transfiniteCompositionsOfShape] at hi
    obtain ⟨A', B', g, r, hg⟩ := hi
    refine MorphismProperty.of_retract (r.map uliftFunctor.{u + 1}) ?_
    obtain ⟨hg⟩ := MorphismProperty.transfiniteCompositionsOfShape_monotone ℕ h _ hg
    have : PreservesWellOrderContinuousOfShape ℕ uliftFunctor.{u + 1, u} :=
      ⟨fun _ _ ↦ inferInstance⟩
    exact MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ hg.map.mem
  rintro X Y g ⟨_, _, g', a, b, hg', sq⟩
  refine MorphismProperty.of_isPushout (P := rightAnodyne.{u + 1})
    (sq.map uliftFunctor.{u + 1}) ?_
  rw [MorphismProperty.coproducts_iff] at hg'
  obtain ⟨J, ⟨X₁, X₂, c₁, c₂, h₁, h₂, f, hf⟩⟩ := hg'
  refine MorphismProperty.colimitsOfShape_le _ (MorphismProperty.colimitsOfShape.mk'
    (X₁ ⋙ uliftFunctor.{u + 1}) (X₂ ⋙ uliftFunctor.{u + 1}) _ _ (isColimitOfPreserves _ h₁)
    (isColimitOfPreserves _ h₂) (Functor.whiskerRight f _) (fun j ↦ ?_) _ fun j ↦ ?_)
  · exact horn (hf j)
  · simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← Functor.map_comp,
      IsColimit.fac, NatTrans.comp_app]

end SSet

namespace InfinityCat

open CartesianMonoidalCategory SSet

variable {S T B X : SSet.{u}}

/-- The two notions of a right fibration agree. -/
theorem IsRightFibration.isRightFibration_o {q : X ⟶ B} (hq : IsRightFibration q) :
    IsRightFibration_o q := fun n i hi ↦ ⟨fun {f g} sq ↦ by
  obtain ⟨σ, h₁, h₂⟩ := hq n i hi f g sq.w
  exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩⟩

/-- Composition with a right anodyne map is a trivial fibration of maps over the base into a
right fibration. -/
theorem hasLiftingProperty_boundary_precomp_of_rightAnodyne {q : X ⟶ B}
    (hq : IsRightFibration q) (i : S ⟶ T) (hi : rightAnodyne i) {p : S ⟶ B} {π : T ⟶ B}
    (hp : i ≫ π = p) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (mapOver.precomp i hp q) := by
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  let A : T.Subcomplex := Subcomplex.range i
  let e := Subfunctor.toRange i
  have : IsIso e := by infer_instance
  have he : e ≫ A.ι = i := Subfunctor.toRange_ι i
  have hA : rightAnodyne A.ι :=
    (rightAnodyne.cancel_left_of_respectsIso e _).1 (by rwa [he])
  refine ⟨fun {f g} sq ↦ ?_⟩
  let a₁ : T ⊗ (∂Δ[n] : SSet.{u}) ⟶ X := (T ◁ f) ≫ mapOver.ev π q
  let a₂ : (A : SSet.{u}) ⊗ Δ[n] ⟶ X := inv e ▷ _ ≫ (S ◁ g) ≫ mapOver.ev p q
  have w : A.ι ▷ _ ≫ a₁ = (A : SSet.{u}) ◁ ∂Δ[n].ι ≫ a₂ := by
    rw [← cancel_epi (e ▷ (∂Δ[n] : SSet.{u}))]
    have h₂ : e ▷ _ ≫ (A : SSet.{u}) ◁ ∂Δ[n].ι ≫ a₂ = S ◁ (f ≫ mapOver.precomp i hp q) ≫
        mapOver.ev p q := by
      rw [← whisker_exchange_assoc]
      show _ ≫ _ ≫ inv e ▷ _ ≫ _ = _
      rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← sq.w]
    rw [h₂, ← comp_whiskerRight_assoc, he, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc]
  let a := (Subcomplex.unionProd.isPushout A ∂Δ[n]).desc a₁ a₂ w
  have sq' : CommSq a (A.unionProd ∂Δ[n]).ι q (fst T Δ[n] ≫ π) := by
    refine ⟨(Subcomplex.unionProd.isPushout A ∂Δ[n]).hom_ext ?_ ?_⟩
    · rw [IsPushout.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc,
        Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
    · rw [IsPushout.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc,
        Category.assoc, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc,
        whiskerRight_fst_assoc, ← hp, ← reassoc_of% he, IsIso.inv_hom_id_assoc]
  have := rightAnodyne_unionProd hA ∂Δ[n] q hq.isRightFibration_o
  refine ⟨⟨⟨mapOver.curry π q sq'.lift sq'.fac_right, ?_, ?_⟩⟩⟩
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← Subcomplex.unionProd.ι₁_ι_assoc A ∂Δ[n], sq'.fac_left, IsPushout.inl_desc]
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, ← he, comp_whiskerRight,
      Category.assoc, ← Subcomplex.unionProd.ι₂_ι_assoc A ∂Δ[n], sq'.fac_left,
      IsPushout.inr_desc, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
      Category.id_comp]

/-- A right anodyne map followed by a map with a right anodyne section is cofinal. -/
theorem isCofinal_of_rightAnodyne_factorisation {Z : SSet.{u}} {i : S ⟶ Z} {q : Z ⟶ T}
    {t : T ⟶ Z} (hi : rightAnodyne i) (ht : rightAnodyne t) (htq : t ≫ q = 𝟙 T) {v : S ⟶ T}
    (hv : i ≫ q = v) : IsCofinal v := by
  intro X r hr
  subst hv
  let R := mapOver.restrict q r
  let Pi := mapOver.precomp i rfl r (π := q)
  let Pt := mapOver.precomp t htq r
  have hRP : R ≫ Pi = mapOver.restrict (i ≫ q) r := mapOver.restrict_comp_precomp i q r
  have hRt : R ≫ Pt = 𝟙 _ := by
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_restrict_ev, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← comp_whiskerRight_assoc, htq, id_whiskerRight, Category.id_comp]
  obtain ⟨g, hg, ⟨G⟩⟩ := exists_section_of_hasLiftingProperty_boundary Pi
    (hasLiftingProperty_boundary_precomp_of_rightAnodyne hr i hi rfl)
  have hPt : (MorphismProperty.monomorphisms SSet.{u}).rlp Pt := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hasLiftingProperty_boundary_precomp_of_rightAnodyne hr t ht htq n
  obtain ⟨K, -⟩ := exists_homotopy_of_rlp hPt (f := Pt ≫ R) (g := 𝟙 _)
    (Homotopy.constant Pt) (by rw [Category.assoc, hRt, Category.comp_id]) (Category.id_comp _)
  rw [← hRP]
  refine ⟨g ≫ Pt, ⟨homotopyMk (R ▷ Δ[1] ≫ G.h ≫ Pt) ?_ ?_⟩,
    ⟨homotopyMk (g ▷ Δ[1] ≫ K.h ≫ Pi) ?_ ?_⟩⟩
  · simp only [ι₀_comp_assoc, G.h₀_assoc, Category.assoc]
  · rw [ι₁_comp_assoc, G.h₁_assoc, Category.id_comp, hRt]
  · simp only [ι₀_comp_assoc, K.h₀_assoc, Category.assoc]
  · rw [ι₁_comp_assoc, K.h₁_assoc, Category.id_comp, hg]

end InfinityCat

namespace SSet

/-- The product in the next universe. -/
def uliftTensorIso (A B : SSet.{u}) :
    uliftFunctor.{u + 1}.obj (A ⊗ B) ≅
      uliftFunctor.{u + 1}.obj A ⊗ uliftFunctor.{u + 1}.obj B :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    { toFun x := (⟨x.down.1⟩, ⟨x.down.2⟩)
      invFun x := ⟨(x.1.down, x.2.down)⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The diagonal in the next universe. -/
theorem uliftFunctor_map_diag_comp (K : SSet.{u}) :
    uliftFunctor.{u + 1}.map (lift (𝟙 K) (𝟙 K)) ≫ (uliftTensorIso K K).hom =
      lift (𝟙 _) (𝟙 _) :=
  SSet.hom_ext fun _ ↦ rfl

/-- The diagonal of a sifted simplicial set is a right anodyne map followed by one with a right
anodyne section, also in the next universe. -/
theorem IsSifted_o.exists_diag_factorisation {K : SSet.{u}} (hK : IsSifted_o K) :
    ∃ (Z : SSet.{u + 1}) (i : uliftFunctor.{u + 1}.obj K ⟶ Z)
      (q : Z ⟶ uliftFunctor.{u + 1}.obj K ⊗ uliftFunctor.{u + 1}.obj K)
      (t : uliftFunctor.{u + 1}.obj K ⊗ uliftFunctor.{u + 1}.obj K ⟶ Z),
      rightAnodyne i ∧ rightAnodyne t ∧ i ≫ q = lift (𝟙 _) (𝟙 _) ∧ t ≫ q = 𝟙 _ := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := hK.2.exists_factorisation
  let e := uliftTensorIso K K
  refine ⟨uliftFunctor.obj Z, uliftFunctor.map i, uliftFunctor.map q ≫ e.hom,
    e.inv ≫ uliftFunctor.map t, rightAnodyne_uliftFunctor_succ_map hi,
    (rightAnodyne.cancel_left_of_respectsIso _ _).2 (rightAnodyne_uliftFunctor_succ_map ht),
    ?_, ?_⟩
  · rw [← Category.assoc, ← Functor.map_comp, hiq, uliftFunctor_map_diag_comp]
  · rw [Category.assoc, ← Functor.map_comp_assoc, htq, CategoryTheory.Functor.map_id,
      Category.id_comp,
      e.inv_hom_id]

/-- A sifted simplicial set stays sifted, with a cofinal diagonal, in the next universe. -/
theorem IsSifted_o.uliftFunctor_obj {K : SSet.{u}} (hK : IsSifted_o K) :
    IsSifted_o (uliftFunctor.{u + 1}.obj K) := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := hK.exists_diag_factorisation
  refine ⟨hK.1.map fun x ↦ ⟨x⟩, hiq ▸ (isCofinal_of_rightAnodyne hi).comp
    ((isCofinal_of_rightAnodyne ht).of_comp ?_)⟩
  rw [htq]
  exact isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _)

variable {X₀ X₁ Y : SSet.{u}} [Quasicategory Y]

/-- Over a sifted index a map in two variables takes two colimits which it preserves in each
variable to a colimit. -/
theorem IsSifted_o.isColimitCylinder_lift {K : SSet.{u}} (hK : IsSifted_o K) (μ : X₀ ⊗ X₁ ⟶ Y)
    {k₀ : K ⊗ Δ[1] ⟶ X₀} {k₁ : K ⊗ Δ[1] ⟶ X₁}
    {z₀ : X₀ _⦋0⦌} {z₁ : X₁ _⦋0⦌} (h₀ : ι₁ ≫ k₀ = const z₀) (h₁ : ι₁ ≫ k₁ = const z₁)
    (hfirst : IsColimitCylinder (k₀ ≫ lift (𝟙 _) (const z₁) ≫ μ) (μ.app _ (z₀, z₁)))
    (hsecond : ∀ a, IsColimitCylinder
      (k₁ ≫ lift (const ((ι₀ ≫ k₀).app _ a)) (𝟙 _) ≫ μ) (μ.app _ ((ι₀ ≫ k₀).app _ a, z₁))) :
    IsColimitCylinder (lift k₀ k₁ ≫ μ) (μ.app _ (z₀, z₁)) := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := hK.2.exists_factorisation
  have h := isColimitCylinder_pairCylinder μ h₀ h₁ hfirst hsecond
  obtain ⟨H, eH, -⟩ := h.exists_homotopy
  let k := q ▷ Δ[1] ≫ pairCylinder k₀ k₁ ≫ μ
  have hk : ι₁ ≫ k = const (μ.app _ (z₀, z₁)) := by
    rw [ι₁_comp_assoc, ← eH, H.h₁, comp_const]
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  have : Mono t := rightAnodyne_le_monomorphisms _ ht
  have hkZ : IsColimitCylinder k (μ.app _ (z₀, z₁)) :=
    (IsColimitCylinder.precomp_iff_rightAnodyne hk t ht).1 (by
      rwa [← comp_whiskerRight_assoc, htq, id_whiskerRight, Category.id_comp])
  have := (IsColimitCylinder.precomp_iff_rightAnodyne hk i hi).2 hkZ
  rw [← comp_whiskerRight_assoc, hiq, ← Category.assoc] at this
  convert this using 3
  exact SSet.hom_ext fun _ ↦ rfl

end SSet

namespace InfinityCat

/-- A sifted simplicial set stays sifted in the next universe. -/
theorem isSifted_uliftFunctor_obj {K : SSet.{u}} (hK : SSet.IsSifted_o K) :
    IsSifted (SSet.uliftFunctor.{u + 1}.obj K) := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := hK.exists_diag_factorisation
  exact ⟨hK.1.map fun x ↦ ⟨x⟩, isCofinal_of_rightAnodyne_factorisation hi ht htq hiq⟩

end InfinityCat
