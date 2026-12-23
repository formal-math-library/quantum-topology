import Canon.Bridge.Proofs.InfinityCat.Presheaves.Limits
import Canon.Lemmas.DerivedGeometry.AnimatedDG.AlgebraLimits
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationEtale
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductCover
import Canon.Lemmas.InfinityCat.StarDiagram
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Finite products of étale coverings

A projection of a finite product of rings is étale, being the localisation at an idempotent, and
a map into a finite product is étale when its components are.  So, for algebras modelled by dg
algebras, coverings of the factors of a finite product have a product that covers the product.

## Main results

* `RingHom.etale_of_bijective_pi`, `RingHom.etale_of_bijective_pi_of_comp`.
* `DerivedGeometry.isProductDiagram_starDiagram`: products give product diagrams.
* `DerivedGeometry.exists_product_etaleCoverings`: products of coverings.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.LeftLocalization
  CommDGAlgCat

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace RingHom

/-- A projection of a finite product of rings is étale. -/
theorem etale_of_bijective_pi {ι : Type*} {R : Type u} [CommRing R] {S : ι → Type u}
    [∀ i, CommRing (S i)] (φ : ∀ i, R →+* S i) (hφ : Function.Bijective fun r i => φ i r)
    (i : ι) : (φ i).Etale := by
  classical
  obtain ⟨e, he, he'⟩ := exists_apply_eq_one φ hφ i
  let := (φ i).toAlgebra
  have hid : IsIdempotentElem e := hφ.1 (funext fun j => by
    dsimp only
    rw [map_mul]
    obtain rfl | hj := eq_or_ne j i
    · rw [he, mul_one]
    · rw [he' j hj, mul_zero])
  have : IsLocalization.Away e (S i) := IsLocalization.away_of_isIdempotentElem_of_mul hid
    (fun x y => ⟨fun h => hφ.1 (funext fun j => by
        dsimp only
        rw [map_mul, map_mul]
        obtain rfl | hj := eq_or_ne j i
        · rw [show φ j x = φ j y from h]
        · rw [he' j hj, zero_mul, zero_mul]),
      fun h => by
        have h' := congrArg (φ i) h
        rw [map_mul, map_mul, he, one_mul, one_mul] at h'
        exact h'⟩)
    (surjective_of_bijective_pi φ hφ i)
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway e)

/-- A map into a finite product of rings is étale when its components are. -/
theorem etale_of_bijective_pi_of_comp {ι : Type} [Fintype ι] {R S : Type u} [CommRing R]
    [CommRing S] {T : ι → Type u} [∀ i, CommRing (T i)] {ψ : R →+* S} {ρ : ∀ i, S →+* T i}
    {φ : ∀ i, R →+* T i} (hρ : Function.Bijective fun s i => ρ i s)
    (hc : ∀ i r, ρ i (ψ r) = φ i r) (h : ∀ i, (φ i).Etale) : ψ.Etale := by
  let e : S ≃+* ∀ i, T i := RingEquiv.ofBijective (RingHom.pi ρ) hρ
  let := fun i => (φ i).toAlgebra
  have : ∀ i, Algebra.Etale R (T i) := h
  have h₁ : (algebraMap R (∀ i, T i)).Etale := RingHom.etale_algebraMap.2 inferInstance
  have h₂ := RingHom.Etale.respectsIso.1 _ e.symm h₁
  rwa [show e.symm.toRingHom.comp (algebraMap R (∀ i, T i)) = ψ from
    RingHom.ext fun r => e.symm_apply_eq.2 (funext fun i => (hc i r).symm)] at h₂

/-- A point of the spectrum below one of a faithfully flat extension is in the image of the
composite. -/
theorem mem_range_comap_of_eq_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} {h : R →+* T} (hh : h = g.comp f) (hg : g.FaithfullyFlat)
    (y : PrimeSpectrum S) : PrimeSpectrum.comap f y ∈ Set.range (PrimeSpectrum.comap h) := by
  obtain ⟨z, rfl⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hg).2 y
  exact ⟨z, by rw [hh]; rfl⟩

end RingHom

namespace InfinityCat.DiscreteDiagram

/-- A product in the homotopy category is a limit fan there. -/
theorem IsHomotopyProduct.nonempty_isLimit_fan {S : Type u} {C : SSet.{u}} [Quasicategory C]
    {x : C _⦋0⦌} {a : S → C _⦋0⦌} {e : ∀ s, SSet.Edge x (a s)} (he : IsHomotopyProduct e) :
    Nonempty (IsLimit (Fan.mk _ fun s => homotopyHom (e s))) := by
  have key : ∀ t : Fan fun s => homotopyObj (a s),
      ∃! m, ∀ s, m ≫ homotopyHom (e s) = t.proj s := by
    rintro ⟨pt, g⟩
    obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective pt
    obtain ⟨v, hv⟩ := (he w).2 fun s => g.app ⟨s⟩
    exact ⟨v, fun s => congrFun hv s,
      fun m hm => (he w).1 (funext fun s => (hm s).trans (congrFun hv s).symm)⟩
  exact ⟨Fan.IsLimit.mk _ (fun t => (key t).choose) (fun t s => (key t).choose_spec.1 s)
    (fun t m hm => (key t).choose_spec.2 m hm)⟩

end InfinityCat.DiscreteDiagram

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Edges that are a product in the homotopy category make a product diagram. -/
theorem isProductDiagram_starDiagram {v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {A : ULift.{u + 1} (Fin n) → (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (π : ∀ i, SSet.Edge v (A i)) (h : DiscreteDiagram.IsHomotopyProduct π) :
    IsProductDiagram (starDiagram π) := by
  have := animatedAlgebras.quasicategory k
  refine isProductDiagram_of_isLimit_fan (fun q => ?_)
    (h.congr (starDiagram_star π) (starDiagram_of π)
      (e' := productLeg (starDiagram π)) fun i => starDiagram_leg π i _).nonempty_isLimit_fan
  obtain ⟨c, y, c₁, c₀, hc, -⟩ := animatedAlgebras.exists_isFinalCone
    (fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} (Fin n)))) q
  exact ⟨c, y, c₁, c₀, hc⟩

/-- Maps of one class induce one map on homology in degree zero. -/
theorem homologyZeroMap_eq_of_classOfHom_eq [Algebra ℚ k] {X Y : (semifreeAlgebras k).Obj}
    {p q : X.1 ⟶ Y.1} (h : classOfHom (homOfMap q) = classOfHom (homOfMap p)) :
    homologyZeroMap p = homologyZeroMap q :=
  RingHom.ext fun r => Subtype.ext
    (congrArg Subtype.val (homologyModuleMap_eq_of_classOfHom_eq h 0 ⟨r.1, r.2⟩) :)

section Models

variable [Algebra ℚ k] {X Y : (semifreeAlgebras k).Obj} {S : Fin n → (semifreeAlgebras k).Obj}

/-- The projections of a product in the homotopy category are étale on `H₀`. -/
theorem etale_homologyZeroMap_of_isLimit_fan (p : ∀ i, X.1 ⟶ (S i).1)
    (L : IsLimit (Fan.mk _ fun i => classOfHom (homOfMap (p i)))) (i : Fin n) :
    (homologyZeroMap (p i)).Etale :=
  @RingHom.etale_of_bijective_pi (Fin n) X.1.homologyZero inferInstance
    (fun i => ↥((S i).1.homologyZero)) (fun _ => inferInstance) (fun i => homologyZeroMap (p i))
    (bijective_homologyZeroMap_of_isLimit_fan p L) i

/-- The spectra of the factors of a product in the homotopy category cover. -/
theorem exists_mem_range_comap_homologyZeroMap (p : ∀ i, X.1 ⟶ (S i).1)
    (L : IsLimit (Fan.mk _ fun i => classOfHom (homOfMap (p i))))
    (x : PrimeSpectrum X.1.homologyZero) :
    ∃ i, x ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap (p i))) :=
  @RingHom.exists_mem_range_comap_of_bijective_pi (Fin n) X.1.homologyZero inferInstance
    (fun i => ↥((S i).1.homologyZero)) (fun _ => inferInstance) (fun i => homologyZeroMap (p i))
    (bijective_homologyZeroMap_of_isLimit_fan p L) inferInstance x

/-- A map into a product is étale on `H₀` when its components are. -/
theorem etale_homologyZeroMap_of_components (φ : X.1 ⟶ Y.1) (r : ∀ i, Y.1 ⟶ (S i).1)
    (L : IsLimit (Fan.mk _ fun i => classOfHom (homOfMap (r i))))
    (h : ∀ i, (homologyZeroMap (φ ≫ r i)).Etale) : (homologyZeroMap φ).Etale :=
  @RingHom.etale_of_bijective_pi_of_comp (Fin n) inferInstance X.1.homologyZero Y.1.homologyZero
    inferInstance inferInstance (fun i => ↥((S i).1.homologyZero)) (fun _ => inferInstance)
    (homologyZeroMap φ) (fun i => homologyZeroMap (r i)) (fun i => homologyZeroMap (φ ≫ r i))
    (bijective_homologyZeroMap_of_isLimit_fan r L)
    (fun i x => (RingHom.congr_fun (homologyZeroMap_comp φ (r i)) x).symm) h

end Models

variable [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
include hT

/-- Models of the factors of a product form a product. -/
theorem nonempty_isLimit_fan_of_models
    {P : ((SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})).HomotopyCategory}
    {Q : ULift.{u + 1} (Fin n) →
      ((SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})).HomotopyCategory}
    {l : ∀ i, P ⟶ Q i} (L : IsLimit (Fan.mk P l)) {X : (semifreeAlgebras k).Obj}
    {S : Fin n → (semifreeAlgebras k).Obj} (p : ∀ j, X.1 ⟶ (S j).1) (a : P ≅ modelled X)
    (b : ∀ j, Q ⟨j⟩ ≅ modelled (S j))
    (h : ∀ j, l ⟨j⟩ ≫ (b j).hom = a.hom ≫ modelledMap (p j)) :
    Nonempty (IsLimit (Fan.mk _ fun j => classOfHom (homOfMap (p j)))) := by
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hT
  refine ⟨isLimitOfIsLimitFanMkObj (hoToAnimated k) _
    (fun j => classOfHom (homOfMap (p j))) (Fan.IsLimit.mk _
    (fun s => L.lift (Fan.mk s.pt fun i => s.proj i.down ≫ (b i.down).inv) ≫ a.hom)
    (fun s j => ?_) fun s m hm => ?_)⟩
  · change (L.lift _ ≫ a.hom) ≫ modelledMap (p j) = _
    rw [Category.assoc, ← h j, ← Category.assoc]
    refine (congrArg (· ≫ (b j).hom) (L.fac _ ⟨⟨j⟩⟩)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (s.proj j ≫ ·) (b j).inv_hom_id).trans
      (Category.comp_id _))
  · rw [← Iso.comp_inv_eq]
    refine L.hom_ext fun ⟨i⟩ => ?_
    rw [L.fac]
    change (m ≫ a.inv) ≫ l i = s.proj i.down ≫ (b i.down).inv
    rw [← hm i.down, Category.assoc, Category.assoc]
    refine congrArg (m ≫ ·) ?_
    change a.inv ≫ l i = modelledMap (p i.down) ≫ (b i.down).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h i.down, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- **Coverings of the factors of a finite product have a product that covers it.** -/
theorem exists_product_etaleCoverings
    {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F)
    {A : ULift.{u + 1} (Fin n) → (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (f : ∀ i, SSet.Edge (F.app _ (nerveEquiv.symm
      (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape n)))) (A i))
    (hf : ∀ i, (f i).edge ∈ etaleCoverings k) :
    ∃ (v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) (π : ∀ i, SSet.Edge v (A i))
      (g : SSet.Edge (F.app _ (nerveEquiv.symm (op (WithTerminal.star : ProductShape n)))) v),
      DiscreteDiagram.IsHomotopyProduct π ∧ g.edge ∈ etaleCoverings k ∧
        ∀ i, homotopyHom g ≫ homotopyHom (π i) =
          homotopyHom (productLeg F i) ≫ homotopyHom (f i) := by
  have := animatedAlgebras.quasicategory k
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hT
  obtain ⟨L₀⟩ := nonempty_isLimit_fan_productLeg hF
  obtain ⟨c, v, c₁, c₀, hc, -⟩ := animatedAlgebras.exists_isFinalCone
    (fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} (Fin n)))) (DiscreteDiagram.hom A)
  let π : ∀ i, SSet.Edge v (A i) := fun i => DiscreteDiagram.edgeAt c i
    (by rw [c₀, SSet.const_app_vertex]) (by rw [c₁]; exact DiscreteDiagram.hom_app_zero A i)
  have hπ : DiscreteDiagram.IsHomotopyProduct π :=
    DiscreteDiagram.isHomotopyProduct_of_isFinalCone (h₀ := c₀) (h₁ := c₁) (fun _ => rfl) hc
  obtain ⟨L₁⟩ := hπ.nonempty_isLimit_fan
  choose e he using fun i => InfinityCat.exists_compStruct (productLeg F i) (f i)
  have he' : ∀ i, homotopyHom (e i) = homotopyHom (productLeg F i) ≫ homotopyHom (f i) :=
    fun i => ((TwoCells.nonempty_compStruct_iff _ _ _).1 (he i)).symm
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (L₁.lift (Fan.mk _ fun i => homotopyHom (e i)))
  have hgπ : ∀ i, homotopyHom g ≫ homotopyHom (π i) = homotopyHom (e i) := fun i =>
    (congrArg (· ≫ _) hg).trans (L₁.fac _ ⟨i⟩)
  refine ⟨v, π, g, hπ, ?_, fun i => (hgπ i).trans (he' i)⟩
  obtain ⟨R, ⟨a⟩⟩ := exists_model hT
    (F.app _ (nerveEquiv.symm (op (WithTerminal.star : ProductShape n))))
  choose S hS using fun j : Fin n => exists_model hT (F.app _ (nerveEquiv.symm
    (op (WithTerminal.incl.obj (Discrete.mk ⟨j⟩) : ProductShape n))))
  choose T hT' using fun j : Fin n => exists_model hT (A ⟨j⟩)
  obtain ⟨V, ⟨a'⟩⟩ := exists_model hT v
  let b := fun j => (hS j).some
  let t := fun j => (hT' j).some
  choose p hp using fun j =>
    exists_modelledMap_eq hT (a.inv ≫ homotopyHom (productLeg F ⟨j⟩) ≫ (b j).hom)
  choose q hq using fun j => exists_modelledMap_eq hT ((b j).inv ≫ homotopyHom (f ⟨j⟩) ≫ (t j).hom)
  choose r hr using fun j => exists_modelledMap_eq hT (a'.inv ≫ homotopyHom (π ⟨j⟩) ≫ (t j).hom)
  obtain ⟨φ, hφ⟩ := exists_modelledMap_eq hT (a.inv ≫ homotopyHom g ≫ a'.hom)
  have hp' : ∀ j, homotopyHom (productLeg F ⟨j⟩) ≫ (b j).hom = a.hom ≫ modelledMap (p j) :=
    fun j => by rw [hp, Iso.hom_inv_id_assoc]
  have hq' : ∀ j, homotopyHom (f ⟨j⟩) ≫ (t j).hom = (b j).hom ≫ modelledMap (q j) :=
    fun j => by rw [hq, Iso.hom_inv_id_assoc]
  have hr' : ∀ j, homotopyHom (π ⟨j⟩) ≫ (t j).hom = a'.hom ≫ modelledMap (r j) :=
    fun j => by rw [hr, Iso.hom_inv_id_assoc]
  have hφ' : homotopyHom g ≫ a'.hom = a.hom ≫ modelledMap φ := by
    rw [hφ, Iso.hom_inv_id_assoc]
  obtain ⟨LR⟩ := nonempty_isLimit_fan_of_models hT L₀ p a b hp'
  obtain ⟨LV⟩ := nonempty_isLimit_fan_of_models hT L₁ r a' t hr'
  have comp : ∀ {X Y Z : (semifreeAlgebras k).Obj} (x : X.1 ⟶ Y.1) (y : Y.1 ⟶ Z.1),
      modelledMap (x ≫ y) = modelledMap x ≫ modelledMap y := fun x y => by
    rw [modelledMap, homOfMap_comp, ← classOfHom_comp, Functor.map_comp]
  have heq : ∀ j, homotopyHom (e ⟨j⟩) ≫ (t j).hom = a.hom ≫ modelledMap (φ ≫ r j) := fun j => by
    rw [comp, ← hgπ, Category.assoc, hr', reassoc_of% hφ']
  have hclass : ∀ j, classOfHom (homOfMap (p j ≫ q j)) = classOfHom (homOfMap (φ ≫ r j)) :=
    fun j => (hoToAnimated k).map_injective ((cancel_epi a.hom).1 (by
      change a.hom ≫ modelledMap (p j ≫ q j) = a.hom ≫ modelledMap (φ ≫ r j)
      rw [← heq, he', Category.assoc, hq', reassoc_of% hp', comp]))
  have hleg : ∀ j, animatedAlgebras.IsEtale (productLeg F ⟨j⟩).edge := fun j =>
    (isEtale_iff_of_modelledMap (productLeg F ⟨j⟩) a (b j) (p j) (hp' j)).2
      ⟨isFlatMap_of_isLimit_fan p LR j, etale_homologyZeroMap_of_isLimit_fan p LR j⟩
  have hψ : ∀ j, IsFlatMap (φ ≫ r j) ∧ (homologyZeroMap (φ ≫ r j)).Etale := fun j =>
    (isEtale_iff_of_modelledMap (e ⟨j⟩) a (t j) _ (heq j)).1
      (animatedAlgebras.IsEtale.comp (he ⟨j⟩).some (hleg j) (hf ⟨j⟩).1)
  have hcov : ∀ x : PrimeSpectrum R.1.homologyZero,
      ∃ j, x ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap (φ ≫ r j))) := fun x => by
    obtain ⟨j, y, rfl⟩ := exists_mem_range_comap_homologyZeroMap p LR x
    exact ⟨j, RingHom.mem_range_comap_of_eq_comp
      ((homologyZeroMap_eq_of_classOfHom_eq (hclass j)).trans (homologyZeroMap_comp (p j) (q j)))
      ((isFaithfullyFlat_iff_of_modelledMap (f ⟨j⟩) (b j) (t j) (q j) (hq' j)).1 (hf ⟨j⟩).2).1 y⟩
  have hff : IsFaithfullyFlatMap φ := isFaithfullyFlatMap_of_bijective_pi φ r
    (bijective_homologyModuleMap_of_isLimit_classFan r LV) (fun j => (hψ j).1) hcov
  refine ⟨(isEtale_iff_of_modelledMap g a a' φ hφ').2 ⟨⟨hff.1.flat, hff.2⟩, ?_⟩,
    (isFaithfullyFlat_iff_of_modelledMap g a a' φ hφ').2 hff⟩
  exact etale_homologyZeroMap_of_components φ r LV fun j => (hψ j).2

end DerivedGeometry

end
