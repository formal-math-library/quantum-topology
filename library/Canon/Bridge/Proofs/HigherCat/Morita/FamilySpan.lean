import Canon.Bridge.Proofs.HigherCat.Morita.EquivalenceInvariance
import Canon.Bridge.Proofs.HigherCat.Morita.FamilyTransfer
import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveFamily

/-!
# Composite algebras of families joined to relative nerves

For a family over `N((Δⁿ)ᵒᵖ)` joined by natural categorical equivalences over the base to the
relative nerves of a stable family of diagrams, composite algebras are stable under restriction
and along the maps of the family, and their uple spaces have the uple Segal and product
conditions of the space of composite algebras of the diagrams.

## Main results

* `HigherCat.Bridge.exists_predFamily_moritaSpace_span`
* `HigherCat.Bridge.exists_predFamily_of_span`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open scoped SSet.modelCategoryQuillen
open Canon (MultiSimplex moritaSpace HasStableFamilies)

namespace HigherCat.Bridge

variable {n : ℕ}

section Pieces

variable {C C' : SSet.{u}} {p : C ⟶ NDelta.{u} n} [SSet.InnerFibration p] {f : C' ⟶ C}
  {q : C' ⟶ NDelta.{u} n} [SSet.InnerFibration q]

/-- Up to natural equivalence every composite algebra comes from one along a categorical
equivalence over the base. -/
theorem exists_isComposite_preimage (hf : SSet.IsCategoricalEquivalence_o f) (hbase : f ≫ p = q)
    {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ C} (hM : M ≫ p = NDelta.overProj.{u} I)
    (hc : DeltaAlg.IsComposite p I M) :
    ∃ M' : NDelta.over.{u} I ⟶ C', M' ≫ q = NDelta.overProj.{u} I ∧
      DeltaAlg.IsComposite q I M' ∧ AreNaturallyEquivalent (M' ≫ f) M := by
  subst hbase
  have := quasicategory_of_innerFibration_nDelta p
  have := quasicategory_of_innerFibration_nDelta (f ≫ p)
  obtain ⟨L, rfl⟩ := exists_lift_over (SSet.rlp_pathEnd hf.hasHomotopyLifts) M
  obtain ⟨H, hH, -⟩ := SSet.exists_homotopy_pathSpace (f := f) L
  have he : AreNaturallyEquivalent ((L ≫ SSet.pathStart f) ≫ f) (L ≫ SSet.pathEnd f) := by
    rw [Category.assoc]
    exact areNaturallyEquivalent_iff.2 ⟨H, hH⟩
  refine ⟨L ≫ SSet.pathStart f, ?_, ?_, he⟩
  · rw [Category.assoc, ← pathEnd_comp p f, ← Category.assoc]
    exact hM
  · rw [DeltaAlg.isComposite_comp_iff_of_isCategoricalEquivalence p f hf,
      DeltaAlg.isComposite_iff_of_areNaturallyEquivalent p I he]
    exact hc

/-- A categorical equivalence over the base induces weak equivalences onto the spaces of algebras
with a property agreeing with being composite. -/
theorem isWeakEquivalence_predUpleMap_of_iff
    {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}
    (hf : SSet.IsCategoricalEquivalence_o f) (hbase : f ≫ p = q)
    (hQ : PredStable q (DeltaAlg.IsComposite q)) (hP : PredStable p P)
    (hPP : ∀ I M, M ≫ p = NDelta.overProj.{u} I → (DeltaAlg.IsComposite p I M ↔ P I M))
    (hQP : ∀ I (M : NDelta.over.{u} I ⟶ C'), M ≫ q = NDelta.overProj.{u} I →
      DeltaAlg.IsComposite q I M → P I (M ≫ f))
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((predUpleMap f hQ hP hbase hQP).app K) := by
  subst hbase
  have hc := (predStable_isComposite_iff_of_isCategoricalEquivalence hf).1 hQ
  have hQc : ∀ I (M : NDelta.over.{u} I ⟶ C'), M ≫ f ≫ p = NDelta.overProj.{u} I →
      DeltaAlg.IsComposite (f ≫ p) I M → DeltaAlg.IsComposite p I (M ≫ f) :=
    fun I M _ => (DeltaAlg.isComposite_comp_iff_of_isCategoricalEquivalence p f hf I M).1
  have hid : ∀ I (M : NDelta.over.{u} I ⟶ C), M ≫ p = NDelta.overProj.{u} I →
      DeltaAlg.IsComposite p I M → P I (M ≫ 𝟙 C) := fun I M hM h => by
    rw [Category.comp_id]
    exact (hPP I M hM).1 h
  have e : predUpleMap f hQ hc rfl hQc ≫ predUpleMap (𝟙 C) hc hP (Category.id_comp p) hid =
      predUpleMap f hQ hP rfl hQP := (cancel_mono (predUpleIncl hP)).1 <| by
    rw [Category.assoc, predUpleMap_predUpleIncl, ← Category.assoc, predUpleMap_predUpleIncl,
      Category.assoc, ← Functor.map_comp, Category.comp_id, predUpleMap_predUpleIncl]
  rw [← e, NatTrans.comp_app]
  refine (isWeakEquivalence_predUpleMap_of_isCategoricalEquivalence hf hQ hc hQc K).comp ?_
  refine (isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_rlp
    (rlp_predUpleMap (𝟙 C) hc hP (Category.id_comp p) ?_ _ (fun I M hM h => ?_) K))
  · exact fun _ _ i _ => inferInstance
  · rw [Category.comp_id] at h
    exact (hPP I M hM).2 h

end Pieces

variable {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
  (hF : ∀ j c, SSet.Quasicategory ((F.obj j).obj c)) (hst : ∀ j, HasStableFamilies F j)
  (hcomp : ∀ j I (M : NDelta.over.{u} I ⟶ (diagramFamily F).obj j),
    M ≫ diagramBase (F.obj j) = NDelta.overProj.{u} I →
      (DeltaAlg.IsComposite (diagramBase (F.obj j)) I M ↔ IsStableAlg (F.obj j) I M))
  {X W : J ⥤ SSet.{u}} {π : ∀ j, X.obj j ⟶ NDelta.{u} n}
  (hπ : ∀ {j j' : J} (f : j ⟶ j'), X.map f ≫ π j' = π j) [∀ j, SSet.InnerFibration (π j)]
  (φ : W ⟶ X) (ψ : W ⟶ diagramFamily F)
  [∀ j, SSet.InnerFibration (ψ.app j ≫ diagramBase (F.obj j))]
  (hbase : ∀ j, φ.app j ≫ π j = ψ.app j ≫ diagramBase (F.obj j))
  (eφ : ∀ j, SSet.IsCategoricalEquivalence_o (φ.app j))
  (eψ : ∀ j, SSet.IsCategoricalEquivalence_o (ψ.app j))

include hF hst hcomp hπ hbase eφ eψ

/-- The composite algebras of a family joined to relative nerves form a family of uple spaces with
Kan levels, joined to the space of composite algebras of the diagrams by a natural span of
levelwise weak equivalences, given on chains by composition with the maps to the family and to
the relative nerves. -/
theorem exists_predFamily_moritaSpace_span :
    ∃ (h : ∀ j, PredStable (π j) (DeltaAlg.IsComposite (π j)))
      (hmap : ∀ {j j' : J} (f : j ⟶ j') I (M : NDelta.over.{u} I ⟶ X.obj j),
        M ≫ π j = NDelta.overProj.{u} I → DeltaAlg.IsComposite (π j) I M →
          DeltaAlg.IsComposite (π j') I (M ≫ X.map f))
      (A : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) (θ₁ : A ⟶ predFamily hπ h hmap)
      (θ₂ : A ⟶ Functor.curry.obj (moritaSpace F)) (l : A ⟶ W ⋙ algAmbient n),
      θ₁ ≫ predFamilyIncl hπ h hmap = l ≫ Functor.whiskerRight φ (algAmbient n) ∧
      θ₂ ≫ moritaSpaceIncl F = l ≫ Functor.whiskerRight ψ (algAmbient n) ∧
      (∀ j K, SSet.KanComplex ((A.obj j).obj K)) ∧
      (∀ j K, SSet.KanComplex (((predFamily hπ h hmap).obj j).obj K)) ∧
      (∀ j K, SSet.KanComplex (((Functor.curry.obj (moritaSpace F) :
        J ⥤ NUpleSimplicialSpace.{u} (n + 1)).obj j).obj K)) ∧
      (∀ j K, IsWeakEquivalence ((θ₁.app j).app K)) ∧
      ∀ j K, IsWeakEquivalence ((θ₂.app j).app K) := by
  let R : ∀ j, (diagramFamily F).obj j ⟶ NDelta.{u} n := fun j => diagramBase (F.obj j)
  have iR : ∀ j, SSet.InnerFibration (R j) := fun j => innerFibration_diagramBase (hF j)
  let ω := fun j => ψ.app j ≫ R j
  have iW : ∀ j, SSet.InnerFibration (ψ.app j ≫ R j) :=
    fun j => ‹∀ j, SSet.InnerFibration (ψ.app j ≫ _)› j
  have iω : ∀ j, SSet.InnerFibration (ω j) := iW
  have iφ : ∀ j, SSet.InnerFibration (φ.app j ≫ π j) := fun j =>
    (congrArg (fun g => SSet.InnerFibration g) (hbase j)).mpr (iW j)
  have hω : ∀ {j j' : J} (f : j ⟶ j'), W.map f ≫ ω j' = ω j := fun {j j'} f => by
    show W.map f ≫ ψ.app j' ≫ R j' = ψ.app j ≫ R j
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R j') (ψ.naturality f)).trans
      ((Category.assoc _ _ _).trans (congrArg (ψ.app j ≫ ·) (mapNat_diagramBase (F.map f)))))
  have hR : ∀ j, PredStable (R j) (DeltaAlg.IsComposite (R j)) := fun j =>
    predStable_of_comp (Category.id_comp _) (predStable_isStableAlg (F.obj j))
      fun I M hM => by rw [Category.comp_id]; exact hcomp j I M hM
  have hW : ∀ j, PredStable (ω j) (DeltaAlg.IsComposite (ω j)) := fun j =>
    (predStable_isComposite_iff_of_isCategoricalEquivalence (eψ j)).2 (hR j)
  have hWX : ∀ j I (M : NDelta.over.{u} I ⟶ W.obj j),
      DeltaAlg.IsComposite (ω j) I M ↔ DeltaAlg.IsComposite (π j) I (M ≫ φ.app j) := by
    intro j I M
    exact (iff_of_eq (congrArg (fun g => DeltaAlg.IsComposite g I M) (hbase j).symm)).trans
      (DeltaAlg.isComposite_comp_iff_of_isCategoricalEquivalence (π j) _ (eφ j) I M)
  have h : ∀ j, PredStable (π j) (DeltaAlg.IsComposite (π j)) := fun j =>
    (predStable_isComposite_iff_of_isCategoricalEquivalence (eφ j)).1
      ((congrArg (fun g => PredStable g (DeltaAlg.IsComposite g)) (hbase j)).mpr (hW j))
  have hWst : ∀ j I (M : NDelta.over.{u} I ⟶ W.obj j), M ≫ ω j = NDelta.overProj.{u} I →
      (DeltaAlg.IsComposite (ω j) I M ↔ IsStableAlg (F.obj j) I (M ≫ ψ.app j)) :=
    fun j I M hM => (DeltaAlg.isComposite_comp_iff_of_isCategoricalEquivalence (R j) _ (eψ j)
      I M).trans (hcomp j I _ ((Category.assoc _ _ _).trans hM))
  have hWmap : ∀ {j j' : J} (f : j ⟶ j') I (M : NDelta.over.{u} I ⟶ W.obj j),
      M ≫ ω j = NDelta.overProj.{u} I → DeltaAlg.IsComposite (ω j) I M →
        DeltaAlg.IsComposite (ω j') I (M ≫ W.map f) := by
    intro j j' f I M hM hc
    have hM' : (M ≫ W.map f) ≫ ω j' = NDelta.overProj.{u} I := by
      rw [Category.assoc, hω]
      exact hM
    refine (hWst j' I _ hM').2 ((congrArg (IsStableAlg (F.obj j') I) ?_).mpr
      (isStableAlg_comp_map F hF hst f I _ ((Category.assoc _ _ _).trans hM)
        ((hWst j I M hM).1 hc)))
    exact (Category.assoc _ _ _).trans ((congrArg (M ≫ ·) (ψ.naturality f)).trans
      (Category.assoc _ _ _).symm)
  have hmap : ∀ {j j' : J} (f : j ⟶ j') I (M : NDelta.over.{u} I ⟶ X.obj j),
      M ≫ π j = NDelta.overProj.{u} I → DeltaAlg.IsComposite (π j) I M →
        DeltaAlg.IsComposite (π j') I (M ≫ X.map f) := by
    intro j j' f I M hM hc
    obtain ⟨M', hM', hc', he⟩ := exists_isComposite_preimage (eφ j) (hbase j) hM hc
    refine (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent (π j') I
      (he.comp_right (X.map f))).1 ?_
    rw [Category.assoc, ← φ.naturality, ← Category.assoc, ← hWX]
    exact hWmap f I M' hM' hc'
  let θ₁ := predFamilyMap hω hW hWmap hπ h hmap φ hbase fun j I M _ => (hWX j I M).1
  let θ₂ := predFamilyMap hω hW hWmap (fun f => mapNat_diagramBase (F.map f))
    (fun j => predStable_isStableAlg (F.obj j)) (isStableAlg_comp_map F hF hst) ψ
    (fun _ => rfl) fun j I M hM => (hWst j I M hM).1
  have w₁ : ∀ j K, IsWeakEquivalence ((θ₁.app j).app K) := fun j K =>
    isWeakEquivalence_predUpleMap_of_iff (eφ j) (hbase j) (hW j) (h j) (fun _ _ _ => Iff.rfl)
      (fun I M _ => (hWX j I M).1) K
  have w₂ : ∀ j K, IsWeakEquivalence ((θ₂.app j).app K) := fun j K =>
    isWeakEquivalence_predUpleMap_of_iff (eψ j) rfl (hW j) (predStable_isStableAlg (F.obj j))
      (hcomp j) (fun I M hM => (hWst j I M hM).1) K
  obtain ⟨e, he⟩ := exists_moritaSpace_iso_predFamily F hF hst
  have kW : ∀ j K, SSet.KanComplex (((predFamily hω hW hWmap).obj j).obj K) :=
    fun j => kanComplex_predUple_obj (hW j)
  have kX : ∀ j K, SSet.KanComplex (((predFamily hπ h hmap).obj j).obj K) :=
    fun j => kanComplex_predUple_obj (h j)
  have kS : ∀ j K, SSet.KanComplex (((predFamily (X := diagramFamily F)
      (fun f => mapNat_diagramBase (F.map f)) (fun j => predStable_isStableAlg (F.obj j))
      (isStableAlg_comp_map F hF hst)).obj j).obj K) :=
    fun j =>
      have : SSet.InnerFibration (diagramBase (F.obj j)) := iR j
      kanComplex_predUple_obj (predStable_isStableAlg (F.obj j))
  have kM : ∀ j K, SSet.KanComplex (((Functor.curry.obj (moritaSpace F) :
      J ⥤ NUpleSimplicialSpace.{u} (n + 1)).obj j).obj K) := fun j K =>
    have : HomotopicalAlgebra.IsFibrant (((predFamily (X := diagramFamily F)
      (fun f => mapNat_diagramBase (F.map f)) (fun j => predStable_isStableAlg (F.obj j))
      (isStableAlg_comp_map F hF hst)).obj j).obj K) := kS j K
    HomotopicalAlgebra.isFibrant_of_fibration ((e.app j).app K).hom
  refine ⟨h, hmap, _, θ₁, θ₂ ≫ e.inv, predFamilyIncl hω hW hWmap, ?_, ?_, kW, kX, kM, w₁,
    fun j K => (w₂ j K).comp
    ((isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso ((e.app j).app K).inv))⟩
  · refine NatTrans.ext (funext fun j => ?_)
    exact predUpleMap_predUpleIncl (φ.app j) (hW j) (h j) (hbase j) fun I M _ => (hWX j I M).1
  · rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
    refine NatTrans.ext (funext fun j => ?_)
    exact predUpleMap_predUpleIncl (ψ.app j) (hW j) (predStable_isStableAlg (F.obj j)) rfl
      fun I M hM => (hWst j I M hM).1

/-- The composite algebras of a family joined to relative nerves form a family of uple spaces,
which has the uple Segal and product conditions of the space of composite algebras. -/
theorem exists_predFamily_of_span :
    ∃ (h : ∀ j, PredStable (π j) (DeltaAlg.IsComposite (π j)))
      (hmap : ∀ {j j' : J} (f : j ⟶ j') I (M : NDelta.over.{u} I ⟶ X.obj j),
        M ≫ π j = NDelta.overProj.{u} I → DeltaAlg.IsComposite (π j) I M →
          DeltaAlg.IsComposite (π j') I (M ≫ X.map f)),
      (∀ j, IsNUpleSegal ((Functor.curry.obj (moritaSpace F) :
          J ⥤ NUpleSimplicialSpace.{u} (n + 1)).obj j) →
        IsNUpleSegal ((predFamily hπ h hmap).obj j)) ∧
      ∀ {ι : Type} [Finite ι] {a : J} {b : ι → J} (g : ∀ i, a ⟶ b i)
        (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence (Pi.lift fun i =>
          ((Functor.curry.obj (moritaSpace F) :
            J ⥤ NUpleSimplicialSpace.{u} (n + 1)).map (g i)).app K) →
        IsWeakEquivalence (Pi.lift fun i => ((predFamily hπ h hmap).map (g i)).app K) := by
  obtain ⟨h, hmap, A, θ₁, θ₂, -, -, -, kA, kX, kM, w₁, w₂⟩ :=
    exists_predFamily_moritaSpace_span hF hst hcomp hπ φ ψ hbase eφ eψ
  refine ⟨h, hmap, fun j hj => ?_, fun {ι} _ {a b} g K hg => ?_⟩
  · exact (isNUpleSegal_obj_iff_of_levelwise θ₁ kA kX w₁ j).1
      ((isNUpleSegal_obj_iff_of_levelwise θ₂ kA kM w₂ j).2 hj)
  · exact (isWeakEquivalence_piLift_iff_of_levelwise θ₁ kA kX w₁ g K).1
      ((isWeakEquivalence_piLift_iff_of_levelwise θ₂ kA kM w₂ g K).2 hg)

end HigherCat.Bridge
