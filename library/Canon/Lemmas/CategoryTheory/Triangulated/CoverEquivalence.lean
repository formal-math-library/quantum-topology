import Canon.Lemmas.CategoryTheory.Triangulated.AdjunctionDevissage
import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence

/-!
# Equivalences of triangulated categories are local on a finite cover

Let `Φ : C ⥤ S` be a triangulated functor and, for finitely many `i`, let `L i ⊣ R i` be a
localisation of `C` and `res i : S ⥤ T i` triangulated functors, with `Φ` carrying the `L i` to
the `res i` up to equivalences `Φ i`. Suppose that both families detect zero objects, that
morphisms into the `Φ (R i M)` are their restrictions along `res i`, and that restricting these
objects to another `j` keeps what `res j` kills. Then `Φ` is an equivalence.

The case to have in mind is a functor from the derived category of a scheme with a finite affine
cover to a category of sections over its points, known to be an equivalence on each member of the
cover. No adjoints on the side of the sections and no intersections of the members are needed.

## Main results

* `CategoryTheory.Triangulated.map_bijective_of_cover`: bijectivity on maps into an extension.
* `CategoryTheory.Triangulated.isEquivalence_of_cover`: the criterion.
-/

universe v v'

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

namespace Triangulated

variable {C S : Type*} [Category* C] [Category* S]
  {ι : Type*} {D : ι → Type*} [∀ i, Category.{v} (D i)]
  {T : ι → Type*} [∀ i, Category.{v'} (T i)]
  {L : ∀ i, C ⥤ D i} {R : ∀ i, D i ⥤ C} (adj : ∀ i, L i ⊣ R i)
  [∀ i, (R i).Full] [∀ i, (R i).Faithful]
  (Φ : C ⥤ S) (res : ∀ i, S ⥤ T i) (Φ' : ∀ i, D i ⥤ T i)
  [∀ i, (Φ' i).IsEquivalence] (e : ∀ i, L i ⋙ Φ' i ≅ Φ ⋙ res i)

include adj e in
/-- The functor is bijective on morphisms into an extension from a member of the cover as soon as
these morphisms are their restrictions. -/
theorem map_bijective_of_cover (i : ι) (K : C) (M : D i)
    (hres : Function.Bijective
      ((res i).map : (Φ.obj K ⟶ Φ.obj ((R i).obj M)) → _)) :
    Function.Bijective (Φ.map : (K ⟶ (R i).obj M) → _) := by
  let E : ((L i).obj K ⟶ (L i).obj ((R i).obj M)) ≃ (K ⟶ (R i).obj M) :=
    ((Iso.refl _).homCongr (asIso ((adj i).counit.app M))).trans ((adj i).homEquiv K M)
  let G : ((L i).obj K ⟶ (L i).obj ((R i).obj M)) ≃
      ((res i).obj (Φ.obj K) ⟶ (res i).obj (Φ.obj ((R i).obj M))) :=
    (Functor.FullyFaithful.ofFullyFaithful (Φ' i)).homEquiv.trans
      (((e i).app K).homCongr ((e i).app _))
  have hE : ∀ φ, E.symm φ = (L i).map φ := fun φ => by
    simp [E, Adjunction.homEquiv_counit]
  have h : Function.Bijective ((res i).map ∘ (Φ.map : (K ⟶ (R i).obj M) → _)) := by
    convert (E.symm.trans G).bijective using 1
    funext φ
    simp only [Function.comp_apply, Equiv.trans_apply, hE, G, Iso.homCongr_apply,
      Functor.FullyFaithful.homEquiv_apply]
    exact ((e i).inv.app K ≫= (e i).hom.naturality φ).trans (Iso.inv_hom_id_app_assoc _ _ _)
      |>.symm
  exact (Function.Bijective.of_comp_iff' hres _).1 h

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject S] [HasShift S ℤ] [Preadditive S]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  [∀ i, HasZeroObject (D i)] [∀ i, HasShift (D i) ℤ] [∀ i, Preadditive (D i)]
  [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
  [∀ i, HasZeroObject (T i)] [∀ i, HasShift (T i) ℤ] [∀ i, Preadditive (T i)]
  [∀ i (n : ℤ), (shiftFunctor (T i) n).Additive] [∀ i, Pretriangulated (T i)]
  [∀ i, (L i).CommShift ℤ] [∀ i, (L i).IsTriangulated] [Φ.CommShift ℤ] [Φ.IsTriangulated]
  [∀ i, (res i).CommShift ℤ] [∀ i, (res i).IsTriangulated]

include adj e in
/-- **An exact functor is an equivalence if it is one on a finite cover.** -/
theorem isEquivalence_of_cover [Finite ι]
    (hC : ∀ X : C, (∀ i, IsZero ((L i).obj X)) → IsZero X)
    (hS : ∀ t : S, (∀ i, IsZero ((res i).obj t)) → IsZero t)
    (hres : ∀ i t M, Function.Bijective
      ((res i).map : (t ⟶ Φ.obj ((R i).obj M)) → _))
    (hker : ∀ i j t M, IsZero ((res j).obj t) →
      Nonempty ((Φ' i).obj M ≅ (res i).obj t) → IsZero ((res j).obj (Φ.obj ((R i).obj M)))) :
    Φ.IsEquivalence := by
  classical
  have hker' : ∀ i j X, IsZero ((L j).obj X) →
      IsZero ((L j).obj ((R i).obj ((L i).obj X))) := fun i j X hX => by
    have h₁ : IsZero ((res j).obj (Φ.obj X)) :=
      ((Φ' j).map_isZero hX).of_iso ((e j).app X).symm
    have h₂ := (hker i j _ _ h₁ ⟨(e i).app X⟩).of_iso ((e j).app _)
    exact IsZero.of_full_of_faithful_of_isZero (Φ' j) _ h₂
  have hfrom : ∀ K X, Φ.homBijectiveFrom K X := fun K =>
    prop_of_jointly_zero_detecting adj hker' hC (Φ.homBijectiveFrom K) fun i M n => by
      refine Φ.map_bijective_of_iso
        ((shiftFunctorCompIsoId C (-n) n (neg_add_cancel n)).app K) (Iso.refl _) ?_
      exact Φ.map_bijective_shift (map_bijective_of_cover adj Φ res Φ' e i _ M (hres i _ M)) n
  have hbij : ∀ K X, Function.Bijective (Φ.map : (K ⟶ X) → _) := fun K X =>
    Φ.map_bijective_of_iso (Iso.refl K) ((shiftFunctorZero C ℤ).app X) (hfrom K X 0)
  have : Φ.Full := ⟨fun {K X} => (hbij K X).2⟩
  have : Φ.Faithful := ⟨fun {K X} => @(hbij K X).1⟩
  have := Fintype.ofFinite ι
  suffices ∀ (s : Finset ι) (t : S), (∀ i, i ∉ s → IsZero ((res i).obj t)) → Φ.essImage t from
    { essSurj := ⟨fun t => this Finset.univ t (by simp)⟩ }
  intro s
  induction s using Finset.induction with
  | empty =>
    intro t ht
    exact ⟨0, ⟨(Φ.map_isZero (isZero_zero C)).iso (hS t fun i => ht i (Finset.notMem_empty i))⟩⟩
  | insert i s _ ih =>
    intro t ht
    let M := (Φ' i).objPreimage ((res i).obj t)
    let a : (res i).obj t ≅ (res i).obj (Φ.obj ((R i).obj M)) :=
      ((Φ' i).objObjPreimageIso _).symm ≪≫
        (Φ' i).mapIso (asIso ((adj i).counit.app M)).symm ≪≫ (e i).app _
    obtain ⟨f, hf⟩ := (hres i t M).2 a.hom
    obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
    have hi : IsZero ((res i).obj Z) := (Triangle.isZero₃_iff_isIso₁ _
      ((res i).map_distinguished _ hT)).2 (show IsIso ((res i).map f) by rw [hf]; infer_instance)
    have hZ : Φ.essImage Z := ih Z fun j hj => by
      by_cases hij : j = i
      · subst hij; exact hi
      · have htj := ht j (by simp [hij, hj])
        exact Triangle.isZero₃_of_isZero₁₂ _ ((res j).map_distinguished _ hT) htj
          (hker i j t M htj ⟨(Φ' i).objObjPreimageIso _⟩)
    exact Φ.essImage.ext_of_isTriangulatedClosed₁ _ hT (Φ.obj_mem_essImage _) hZ

end Triangulated

end CategoryTheory
