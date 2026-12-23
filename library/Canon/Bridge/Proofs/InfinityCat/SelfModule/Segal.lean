import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# The Segal condition of a symmetric monoidal infinity-category over itself

The fibre of a symmetric monoidal infinity-category over `{*, 1, …, n + 1}` is the product of the
one over `{*, 1, …, n}` and of the underlying infinity-category, by forgetting the last point and
by keeping it alone.  As the sources of the coCartesian edges form a trivial fibration, the fibre
of `q` over itself at `{1, …, n}` is the product of the fibre of `q` there and of its underlying
infinity-category.

## Main results

* `InfinityCat.IsSymmetricMonoidal.isCategoricalEquivalence_splitLast`
* `InfinityCat.selfModule.segal`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- Keeping only the last point does not see the others. -/
theorem FinPtd.forgetKept_comp_rho (n : ℕ) (i : Fin n) :
    (fun j => (MarkedPos.forgetKept n j).bind (FinPtd.rho.{u} n i) :
      FinPtd.of.{u} (n + 1) ⟶ FinPtd.of 1) = FinPtd.rho (n + 1) i.castSucc := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [MarkedPos.forgetKept, FinPtd.rho, (Fin.castSucc_lt_last i).ne']
  | cast j => simp [MarkedPos.forgetKept, FinPtd.rho]

/-- A product with a categorical equivalence is one. -/
theorem isCategoricalEquivalence_whiskerLeft {X Y : SSet.{u}} (V : SSet.{u}) [Quasicategory V]
    [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence_o f) : IsCategoricalEquivalence_o (V ◁ f) := by
  obtain ⟨r, ⟨η, hη⟩, ε, hε⟩ := hf
  have : Quasicategory (V ⊗ X) := quasicategory_tensor
  have : Quasicategory (V ⊗ Y) := quasicategory_tensor
  refine isCategoricalEquivalence_of_areEquivalentMaps (V ◁ r)
    (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_)
    (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_)
  · simpa using AreEquivalentMaps.refl (fst V X)
  · simpa using ((AreEquivalentMaps.of_homotopy η hη).symm.precomp (snd V X))
  · simpa using AreEquivalentMaps.refl (fst V Y)
  · simpa using (AreEquivalentMaps.of_homotopy ε hε).precomp (snd V Y)

/-- The functors associated to forgetting the last point and to keeping it alone form an
equivalence. -/
theorem IsSymmetricMonoidal.isCategoricalEquivalence_splitLast {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) (n : ℕ)
    {F : (fibre q (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre q (NFin.pt n)}
    {G : (fibre q (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre q (NFin.pt 1)}
    (hF : IsAssociatedFunctor q
      (nerve.edgeMk (MarkedPos.forgetKept n : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of n)) F)
    (hG : IsAssociatedFunctor q (NFin.rho (n + 1) (Fin.last n)) G) :
    IsCategoricalEquivalence_o (lift F G) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre q (NFin.pt m)
  let Y : SSet.{u} := fibre q (NFin.pt 1)
  have : Quasicategory Y := quasicategory_fibre q _
  obtain ⟨Fm, hFm, hEm⟩ := hq.segal n
  obtain ⟨Fn, hFn, hEn⟩ := hq.segal (n + 1)
  rw [isEquivalence_iff_isCategoricalEquivalence (X := ∏ᶜ fun _ : Fin n => Y)] at hEm
  rw [isEquivalence_iff_isCategoricalEquivalence (X := ∏ᶜ fun _ : Fin (n + 1) => Y)] at hEn
  let e : Fin n ⊕ PUnit.{1} ≃ Fin (n + 1) :=
    { toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
      invFun := Fin.lastCases (.inr ⟨⟩) .inl
      left_inv := by rintro (c | ⟨⟩) <;> simp
      right_inv := fun c => by induction c using Fin.lastCases <;> simp }
  let w : (fibre q (NFin.pt n) : SSet.{u}) ⊗ Y ⟶
      (fibre q (NFin.pt n) : SSet.{u}) ⊗ ∏ᶜ fun _ : PUnit.{1} => Y :=
    _ ◁ Pi.lift fun _ => 𝟙 Y
  have : IsIso w := by
    have : IsIso (Pi.lift fun _ : PUnit.{1} => 𝟙 Y) :=
      ⟨Pi.π _ ⟨⟩, by simp, Pi.hom_ext _ _ fun _ => by simp⟩
    infer_instance
  have := quasicategory_piConst (Fin n ⊕ PUnit.{1}) Y
  have hrhs : IsCategoricalEquivalence_o (w ≫ sumLift (κ' := PUnit.{1}) Fm) :=
    (isCategoricalEquivalence_of_isIso w).comp (isCategoricalEquivalence_sumLift hEm)
  refine hrhs.of_comp ?_
  have hlhs := hEn.lift_reindex e fun _ => Iso.refl Y
  refine hlhs.congr_areEquivalentMaps (.pi fun k => ?_)
  rcases k with c | ⟨⟩
  · have hn := hFn (e (.inl c))
    rw [show NFin.rho (n + 1) (e (.inl c)) = nerve.edgeMk
        ((MarkedPos.forgetKept n : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of n) ≫ FinPtd.rho n c) from
      congrArg nerve.edgeMk (FinPtd.forgetKept_comp_rho n c).symm] at hn
    have := IsAssociatedFunctor.areEquivalentMaps_comp hc hF (hFm c) hn
    simp [w, sumLift]
    erw [Category.comp_id]
    exact this.symm
  · obtain ⟨h, hh, h₀, h₁⟩ := hFn (e (.inr ⟨⟩))
    have := hG.areEquivalentMaps_of_transformation hc hh
      (a := 𝟙 _) (h₀.trans (Category.id_comp _).symm) h₁
    simp [w, sumLift]
    erw [Category.comp_id, Category.comp_id]
    exact (Category.id_comp G) ▸ this

/-- The component of the homotopy of a natural transformation at a vertex is the component. -/
theorem lift_const_nerveHomotopy {C D : Type u} [Category.{0} C] [Category.{0} D]
    {F G : C ⥤ D} (α : F ⟶ G) (c : C) :
    lift (SSet.const (nerveEquiv.symm c)) (𝟙 (Δ[1] : SSet.{u})) ≫ nerveHomotopy α =
      SSet.yonedaEquiv.symm (nerve.edgeMk (α.app c)).edge := by
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  refine (congrArg ((nerveHomotopy α).app _) (SSet.yonedaEquiv_lift_const_id _)).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
  have key : ∀ (h : (0 : Fin 2) ⟶ 1) (d : C) (k : d ⟶ d), k = 𝟙 d →
      (transformationFunctor α).map (X := (0, d)) (Y := (1, d)) (h, k) = α.app d := by
    intro h d k hk
    subst hk
    simp only [transformationFunctor, Functor.uncurry_obj_map]
    change α.app d ≫ G.map (𝟙 d) = α.app d
    rw [G.map_id, Category.comp_id]
  exact key _ c _ rfl

namespace TransformationArrows

variable {C D : Type u} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D} {X : SSet.{u}}
  {p : X ⟶ nerve D} {α : F ⟶ G}

/-- Over one object the edges form a coCartesian transformation over the component. -/
theorem isCoCartesianTransformation_fibre (c : C) :
    IsCoCartesianTransformation p (nerve.edgeMk (α.app c)).edge
      ((fibre (toBase p α) (nerveEquiv.symm c)).ι ▷ Δ[1] ≫ homotopy p α) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [Category.assoc, homotopy_comp, ← comp_whiskerRight_assoc]
    refine (congrArg (fun z => z ▷ Δ[1] ≫ nerveHomotopy α) (fibre_ι_comp _ _)).trans ?_
    rw [← lift_const_nerveHomotopy α c, ← Category.assoc]
    exact congrArg (· ≫ nerveHomotopy α)
      (CartesianMonoidalCategory.hom_ext _ _
        (by rw [whiskerRight_fst, Category.assoc, lift_fst]; rfl) (by simp))
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact isCoCartesianEdge_homotopy p α _

/-- The sources of a coCartesian transformation form one over the image of the edge. -/
theorem isCoCartesianTransformation_start (hp : IsCoCartesianFibration p) {f : (nerve C) _⦋1⦌}
    {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ TransformationArrows p α}
    (hh : IsCoCartesianTransformation (toBase p α) f h) :
    IsCoCartesianTransformation p ((nerveMap F).app _ f) (h ≫ arrow p α ≫ arrowEnd X 0) := by
  obtain ⟨hf, hc⟩ := hh
  refine ⟨?_, fun k => ?_⟩
  · have e : (arrow p α ≫ arrowEnd X 0) ≫ p = toBase p α ≫ nerveMap F := by
      rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, arrow_comp, Category.assoc,
        transformationArrow_arrowEnd_zero]
    rw [Category.assoc, e, reassoc_of% hf, SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc _ h, SSet.yonedaEquiv_comp]
    exact (isCoCartesianEdge_toBase_iff hp _).1 (hc k)

end TransformationArrows

/-- The edge that forgets all points keeps only the marked one. -/
theorem MarkedFin.withMarked_map_forget (n : ℕ) :
    MarkedFin.withMarked.map
        (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) =
      FinPtd.rho (n + 1) (Fin.last n) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    simp only [MarkedFin.withMarked, MarkedPos.keepMap, Fin.lastCases_last, FinPtd.rho, if_pos]
    rfl
  | cast j =>
    simp only [MarkedFin.withMarked, MarkedPos.keepMap, Fin.lastCases_castSucc, FinPtd.rho,
      (Fin.castSucc_lt_last j).ne, if_false]
    rfl

namespace selfModule

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **The Segal condition of `q` over itself.** -/
theorem segal (hq : IsSymmetricMonoidal q) (n : ℕ) :
    ∃ F : (fibre (toBase q) (NMarked.pt n) : SSet.{u}) ⟶ fibre (toBase q) (NMarked.pt 0),
      IsAssociatedFunctor (toBase q) (NMarked.forgetEdge Unit n) F ∧
        IsEquivalence (lift
          (fibreMapOver NMarked.collapse (toAlgebra q) (toAlgebra_comp q) (NMarked.pt n)) F) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have hT : IsCoCartesianFibration (toBase q) :=
    TransformationArrows.isCoCartesianFibration_toBase (α := MarkedFin.forgetMarked) hc
  have := hT.1
  have : Quasicategory (nerve (MarkedFin.{u} Unit)) := inferInstance
  obtain ⟨F, hF⟩ := hT.exists_isAssociatedFunctor (NMarked.forgetEdge Unit n)
  refine ⟨F, hF, ?_⟩
  obtain ⟨G₁, hG₁⟩ := hc.exists_isAssociatedFunctor
    (nerve.edgeMk (MarkedPos.forgetKept n : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of n) :
      Edge (NFin.pt (n + 1)) (NFin.pt n))
  obtain ⟨G₂, hG₂⟩ := hc.exists_isAssociatedFunctor (NFin.rho.{u} (n + 1) (Fin.last n))
  have hw : ∀ m, (nerveMap MarkedFin.withMarked.{u}).app _ (NMarked.pt m) = NFin.pt (m + 1) :=
    fun m => ComposableArrows.ext₀ rfl
  let S : ∀ m, (fibre (toBase q) (NMarked.pt m) : SSet.{u}) ⟶ fibre q (NFin.pt (m + 1)) :=
    fun m => TransformationArrows.fibreStart (p := q) (α := MarkedFin.forgetMarked) _ _ (hw m)
  have hS : ∀ m, IsCategoricalEquivalence_o (S m) := fun m =>
    isCategoricalEquivalence_of_rlp (TransformationArrows.rlp_fibreStart hc _ _ (hw m))
  have := fun m => quasicategory_fibre (toBase q) (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre q (NFin.pt m)
  let P : (fibre (toBase q) (NMarked.pt n) : SSet.{u}) ⟶ fibre q (NFin.pt n) :=
    fibreMapOver NMarked.collapse (toAlgebra q) (toAlgebra_comp q) (NMarked.pt n)
  -- the edge of an object carries its source to its image in the algebra
  have h₁ : AreEquivalentMaps P (S n ≫ G₁) := by
    refine hG₁.areEquivalentMaps_of_transformation hc
      (G := (fibre (toBase q) (NMarked.pt n)).ι ▷ Δ[1] ≫ homotopy q)
      (TransformationArrows.isCoCartesianTransformation_fibre (α := MarkedFin.forgetMarked)
        (MarkedFin.of.{u} n)) ?_ ?_
    · rw [ι₀_comp_assoc]
      exact (congrArg ((fibre (toBase q) (NMarked.pt n)).ι ≫ ·)
        (TransformationArrows.ι₀_homotopy q _)).trans
          (TransformationArrows.fibreStart_ι _ _ _).symm
    · rw [ι₁_comp_assoc]
      exact (congrArg ((fibre (toBase q) (NMarked.pt n)).ι ≫ ·) (ι₁_homotopy q)).trans
        (Subcomplex.lift_ι _ _).symm
  -- forgetting all points keeps the marked entry of the source
  have h₂ : AreEquivalentMaps (F ≫ S 0) (S n ≫ G₂) := by
    obtain ⟨h, hh, hh₀, hh₁⟩ := hF
    refine hG₂.areEquivalentMaps_of_transformation hc (G := h ≫ arrow q ≫ arrowEnd V 0) ?_ ?_ ?_
    · have e : (nerveMap MarkedFin.withMarked.{u}).app _ (NMarked.forgetEdge.{u} Unit n).edge =
          (NFin.rho.{u} (n + 1) (Fin.last n)).edge :=
        (nerveMap_app_mk₁ _ _).trans
          (congrArg ComposableArrows.mk₁ (MarkedFin.withMarked_map_forget.{u} n))
      exact e ▸ TransformationArrows.isCoCartesianTransformation_start hc hh
    · rw [reassoc_of% hh₀]
      exact (TransformationArrows.fibreStart_ι _ _ _).symm
    · rw [reassoc_of% hh₁]
      exact congrArg (F ≫ ·) (TransformationArrows.fibreStart_ι _ _ (hw 0)).symm
  have hsplit := (hS n).comp (hq.isCategoricalEquivalence_splitLast n hG₁ hG₂)
  rw [isEquivalence_iff_isCategoricalEquivalence]
  refine (isCategoricalEquivalence_whiskerLeft (fibre q (NFin.pt n) : SSet.{u}) (hS 0)).of_comp ?_
  refine hsplit.congr_areEquivalentMaps
    (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_)
  · exact (congrArg₂ AreEquivalentMaps
      ((Category.assoc _ _ _).trans (congrArg (S n ≫ ·) (lift_fst G₁ G₂)))
      ((Category.assoc _ _ _).trans ((congrArg (lift P F ≫ ·) (whiskerLeft_fst _ _)).trans
        (lift_fst P F)))).mpr h₁.symm
  · exact (congrArg₂ AreEquivalentMaps
      ((Category.assoc _ _ _).trans (congrArg (S n ≫ ·) (lift_snd G₁ G₂)))
      ((Category.assoc _ _ _).trans ((congrArg (lift P F ≫ ·) (whiskerLeft_snd _ _)).trans
        ((lift_snd_assoc P F (S 0)))))).mpr h₂.symm

end selfModule

end InfinityCat
