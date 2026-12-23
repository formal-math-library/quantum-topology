import Canon.Bridge.Proofs.InfinityCat.Rigid.DiagramFibrations
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.PresentablyMonoidalOfValues
import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# The symmetric monoidal infinity-categories of a diagram over pointed finite sets

A diagram `F` of functors on `N(Fin_*)` whose values satisfy the Segal condition gives symmetric
monoidal infinity-categories: the fibrations of `F`.  The maps along the edges are symmetric
monoidal functors.  The tensor product at a vertex is the binary functor of the diagram, and
along a triangle with an invertible long side the composite of the short sides has a section.

## Main results

* `InfinityCat.DiagramFibrations.isSymmetricMonoidal`
* `InfinityCat.DiagramFibrations.areNaturallyEquivalent_tensor`
* `InfinityCat.DiagramFibrations.isPresentablyStableSymmetricMonoidal`
* `InfinityCat.DiagramFibrations.exists_section_of_compStruct`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite Limits
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {S K : SSet.{u}} {X Y Z : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}

/-- A composite of equivalences over the base of coCartesian fibrations is one. -/
theorem CatTransfer.isEquivalenceOver_comp (hp : IsCoCartesianFibration p)
    (hr : IsCoCartesianFibration r) {e : X ⟶ Y} {f : Y ⟶ Z} (he : IsEquivalenceOver p q e)
    (hf : IsEquivalenceOver q r f) : IsEquivalenceOver p r (e ≫ f) := by
  have := hp.1
  have := hr.1
  obtain ⟨he', g, hg, h₁, h₂⟩ := he
  obtain ⟨hf', g', hg', h₁', h₂'⟩ := hf
  refine ⟨by rw [Category.assoc, hf', he'], g' ≫ g, by rw [Category.assoc, hg, hg'], ?_, ?_⟩
  · refine CatTransfer.areNaturallyEquivalentOver_trans hp h₁ ?_
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
      CatTransfer.areNaturallyEquivalentOver_comp_left e
        (CatTransfer.areNaturallyEquivalentOver_comp_right g hg h₁')
  · refine CatTransfer.areNaturallyEquivalentOver_trans hr ?_ h₂'
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
      CatTransfer.areNaturallyEquivalentOver_comp_left g'
        (CatTransfer.areNaturallyEquivalentOver_comp_right f hf' h₂)

variable (F : SSet.uliftFunctor.{u + 1, u}.obj (NFin.{u} ⊗ K) ⟶ CatInfty.{u})

/-- The value of a diagram over pointed finite sets at a vertex and a finite set. -/
abbrev slotValue (k : K _⦋0⦌) (n : ℕ) : SSet.{u} :=
  (CatInfty.obj (F.app _ (ULift.up ((productSlice NFin.{u} k).app _ (NFin.pt n))))).obj

/-- The functor of a diagram over pointed finite sets at a vertex and an edge into the point. -/
abbrev slotFunctor (k : K _⦋0⦌) {n : ℕ} (e : Edge (NFin.pt.{u} n) (NFin.pt 1)) :
    slotValue F k n ⟶ slotValue F k 1 :=
  (CatInfty.functor ((liftedEdge (e.map (productSlice NFin.{u} k))).map F)).hom

namespace DiagramFibrations

variable {F} (D : DiagramFibrations F)

/-- The functors of the diagram at edges into the point are the associated functors. -/
theorem areNaturallyEquivalent_value (k : K _⦋0⦌) {n : ℕ}
    (e : Edge (NFin.pt.{u} n) (NFin.pt 1))
    (P : (fibre (D.proj k) (NFin.pt n) : SSet.{u}) ⟶ (fibre (D.proj k) (NFin.pt 1) : SSet.{u}))
    (hP : IsAssociatedFunctor (D.proj k) e P) :
    AreNaturallyEquivalent (D.value (NFin.pt n) k ≫ P)
      (slotFunctor F k e ≫ D.value (NFin.pt 1) k) :=
  have := (D.isEquivalence_value (NFin.pt n) k).1
  have := (D.isEquivalence_value (NFin.pt 1) k).2.1
  areNaturallyEquivalent_of_natEquiv (D.natEquiv_edge k e P hP)

/-- The Segal condition on the values makes a fibration of the diagram symmetric monoidal. -/
theorem isSymmetricMonoidal (k : K _⦋0⦌)
    (hseg : ∀ n, IsEquivalence (Pi.lift fun i => slotFunctor F k (NFin.rho n i))) :
    IsSymmetricMonoidal (D.proj k) :=
  isSymmetricMonoidal_of_values (D.isCoCartesianFibration k)
    (fun n => D.value (NFin.pt n) k) (fun n => D.isEquivalence_value (NFin.pt n) k) _
    (fun _ i P hP => D.areNaturallyEquivalent_value k (NFin.rho _ i) P hP) hseg

/-- The symmetric monoidal infinity-category at a vertex with Segal values. -/
abbrev monoidalCategory (k : K _⦋0⦌)
    (hseg : ∀ n, IsEquivalence (Pi.lift fun i => slotFunctor F k (NFin.rho n i))) :
    SymmetricMonoidalInfinityCategory.{u} :=
  ⟨D.total k, D.proj k, D.isSymmetricMonoidal k hseg⟩

/-- The two projections of Segal values form an equivalence to the product. -/
theorem isEquivalence_lift_slotFunctor {k : K _⦋0⦌}
    (hseg : ∀ n, IsEquivalence (Pi.lift fun i => slotFunctor F k (NFin.rho n i))) :
    IsEquivalence (lift (slotFunctor F k (NFin.rho 2 0)) (slotFunctor F k (NFin.rho 2 1))) := by
  let V := slotValue F k 1
  let c : (∏ᶜ fun _ : Fin 2 => V) ⟶ V ⊗ V := lift (Pi.π _ 0) (Pi.π _ 1)
  have hc : IsIso c := ⟨Pi.lift ![fst V V, snd V V], by
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp [c], by
    ext : 1 <;> simp [c]⟩
  have : Quasicategory V := (CatInfty.obj _).property
  have := (hseg 2).2.1
  have := quasicategory_tensorObj V V
  have h : Pi.lift (fun i => slotFunctor F k (NFin.rho 2 i)) ≫ c =
      lift (slotFunctor F k (NFin.rho 2 0)) (slotFunctor F k (NFin.rho 2 1)) := by
    rw [comp_lift, Pi.lift_π, Pi.lift_π]
  exact h ▸ (hseg 2).comp (isEquivalence_of_isIso_map c)

/-- **The tensor product at a vertex is the binary functor of the diagram.** -/
theorem areNaturallyEquivalent_tensor {k : K _⦋0⦌}
    (hseg : ∀ n, IsEquivalence (Pi.lift fun i => slotFunctor F k (NFin.rho n i)))
    {Λ : slotValue F k 1 ⊗ slotValue F k 1 ⟶ slotValue F k 1}
    (hΛ : AreNaturallyEquivalent
      (lift (slotFunctor F k (NFin.rho 2 0)) (slotFunctor F k (NFin.rho 2 1)) ≫ Λ)
      (slotFunctor F k (NFin.fold 2)))
    {T : (underlying (D.proj k) : SSet.{u}) ⊗ (underlying (D.proj k) : SSet.{u}) ⟶
      (underlying (D.proj k) : SSet.{u})}
    (hT : (D.monoidalCategory k hseg).IsTensorProduct T) :
    AreNaturallyEquivalent ((D.value (NFin.pt 1) k ⊗ₘ D.value (NFin.pt 1) k) ≫ T)
      (Λ ≫ D.value (NFin.pt 1) k) := by
  have := (D.isEquivalence_value (NFin.pt 1) k).2.1
  refine AreNaturallyEquivalent.cancel_isEquivalence_left
    (isEquivalence_lift_slotFunctor hseg) ?_
  have h := (D.monoidalCategory k hseg).areNaturallyEquivalent_of_isTensorProduct
    (D.value (NFin.pt 2) k) (D.value (NFin.pt 1) k)
    (fun i => slotFunctor F k (NFin.rho 2 i)) (slotFunctor F k (NFin.fold 2))
    (fun i => D.areNaturallyEquivalent_value k (NFin.rho 2 i))
    (D.areNaturallyEquivalent_value k (NFin.fold 2)) hT
  simpa only [Category.assoc] using h.trans (hΛ.comp_right (D.value (NFin.pt 1) k)).symm

/-- A vertex with a presentable stable value and a tensor product that preserves colimits in each
variable gives a presentably stable symmetric monoidal infinity-category. -/
theorem isPresentablyStableSymmetricMonoidal {k : K _⦋0⦌}
    (hseg : ∀ n, IsEquivalence (Pi.lift fun i => slotFunctor F k (NFin.rho n i)))
    {Λ : slotValue F k 1 ⊗ slotValue F k 1 ⟶ slotValue F k 1}
    (hΛ : AreNaturallyEquivalent
      (lift (slotFunctor F k (NFin.rho 2 0)) (slotFunctor F k (NFin.rho 2 1)) ≫ Λ)
      (slotFunctor F k (NFin.fold 2)))
    [Quasicategory (slotValue F k 1)] (hV : IsPresentable.{w} (slotValue F k 1))
    (hVs : SSet.IsStableCategory (slotValue F k 1))
    (hΛc : PreservesColimitsInEachVariable.{w} Λ) :
    (D.monoidalCategory k hseg).IsPresentablyStableSymmetricMonoidal.{w} := by
  have := (D.isEquivalence_value (NFin.pt 1) k).2.1
  have := (D.isEquivalence_value (NFin.pt 2) k).1
  refine ⟨(D.monoidalCategory k hseg).isPresentablySymmetricMonoidal_of_values hV
    (D.value (NFin.pt 2) k) (D.value (NFin.pt 1) k) (D.isEquivalence_value (NFin.pt 1) k)
    (fun i => slotFunctor F k (NFin.rho 2 i)) (slotFunctor F k (NFin.fold 2))
    (fun i => D.areNaturallyEquivalent_value k (NFin.rho 2 i))
    (D.areNaturallyEquivalent_value k (NFin.fold 2)) fun m hm => ?_,
    isStableCategory_of_isEquivalence (D.isEquivalence_value (NFin.pt 1) k) hVs⟩
  exact PreservesColimitsInEachVariable.of_areNaturallyEquivalent
    (fun _ hK => hV.hasColimitsOfShape hK) hΛc
    (AreNaturallyEquivalent.cancel_isEquivalence_left
      (isEquivalence_lift_slotFunctor hseg) (hΛ.trans hm.symm))

/-- The maps along edges are symmetric monoidal functors. -/
theorem isSymMonFunctor_map {k l : K _⦋0⦌} (a : Edge k l) :
    IsSymMonFunctor (D.proj k) (D.proj l) (D.map a) :=
  ⟨D.map_proj a, D.map_preserves a⟩

/-- On the underlying infinity-categories the map along an edge is the functor of the diagram. -/
theorem areNaturallyEquivalent_underlyingMap {k l : K _⦋0⦌} (a : Edge k l) :
    AreNaturallyEquivalent (D.value (NFin.pt 1) k ≫ underlyingMap (D.map a) (D.map_proj a))
      ((CatInfty.functor ((liftedEdge (productSliceEdge (NFin.pt.{u} 1) a)).map F)).hom ≫
        D.value (NFin.pt 1) l) :=
  have := (D.isEquivalence_value (NFin.pt 1) k).1
  have := (D.isEquivalence_value (NFin.pt 1) l).2.1
  areNaturallyEquivalent_of_natEquiv (D.natEquiv_map (NFin.pt 1) a)

/-- **Along a triangle with an invertible long side the composite of the short sides, followed
by a retraction of the last vertex, has a section by an equivalence.** -/
theorem exists_section_of_compStruct {A : SymmetricMonoidalInfinityCategory.{u}}
    {k l m : K _⦋0⦌} {a : Edge k l} {b : Edge l m} {c : Edge k m} (σ : Edge.CompStruct a b c)
    (hc : ∀ s, IsEquivalence
      (CatInfty.functor ((liftedEdge (productSliceEdge s c)).map F)).hom)
    {e : A.total ⟶ D.total m} (he : IsEquivalenceOver A.proj (D.proj m) e)
    {g : D.total m ⟶ A.total} (hg : g ≫ A.proj = D.proj m)
    (heg : AreNaturallyEquivalentOver A.proj (e ≫ g) (𝟙 A.total)) :
    ∃ j : A.total ⟶ D.total k, IsEquivalenceOver A.proj (D.proj k) j ∧
      IsSymMonFunctor A.proj (D.proj l) (j ≫ D.map a) ∧
      AreNaturallyEquivalentOver (D.proj m) (j ≫ D.map c) e ∧
      AreNaturallyEquivalentOver A.proj ((j ≫ D.map a) ≫ D.map b ≫ g) (𝟙 A.total) := by
  have hA := A.isSymmetricMonoidal.isCoCartesianFibration
  have := hA.1
  have hk := D.isCoCartesianFibration k
  have hm := D.isCoCartesianFibration m
  have := hm.1
  obtain ⟨-, d, hd, hd₁, hd₂⟩ := D.isEquivalenceOver_map c hc
  have hj : IsEquivalenceOver A.proj (D.proj k) (e ≫ d) :=
    CatTransfer.isEquivalenceOver_comp hA hk he ⟨hd, D.map c, D.map_proj c,
      CatTransfer.areNaturallyEquivalentOver_symm hm hd₂,
      CatTransfer.areNaturallyEquivalentOver_symm hk hd₁⟩
  obtain ⟨hj₁, hj₂, -⟩ := CatTransfer.exists_inverse_preserving hA hk hj
  have hjc : AreNaturallyEquivalentOver (D.proj m) ((e ≫ d) ≫ D.map c) e := by
    simpa only [Category.assoc, Category.comp_id] using
      CatTransfer.areNaturallyEquivalentOver_comp_left e hd₂
  refine ⟨e ≫ d, hj, ⟨by rw [Category.assoc, D.map_proj a, hj₁],
    fun x hx => D.map_preserves a _ (hj₂ x hx)⟩, hjc, ?_⟩
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right g hg
    (CatTransfer.areNaturallyEquivalentOver_comp_left (e ≫ d) (D.map_comp σ))
  simp only [Category.assoc] at h₁ ⊢
  refine CatTransfer.areNaturallyEquivalentOver_trans hA h₁
    (CatTransfer.areNaturallyEquivalentOver_trans hA ?_ heg)
  simpa only [Category.assoc] using CatTransfer.areNaturallyEquivalentOver_comp_right g hg hjc

end DiagramFibrations

end InfinityCat
