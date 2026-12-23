import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Localization.StructuredArrow

/-!
# Free groupoids of unions of components

Let `φ : A ⥤ B` be the inclusion of a full subcategory which is closed under sources and targets of
arrows. Then the free groupoid of `A` is a full subcategory of the free groupoid of `B`. An
equivalence of categories gives an equivalence of free groupoids. In the free groupoid an initial
object has no automorphisms but the identity.
-/

open CategoryTheory Limits Opposite

universe w

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

section Components

variable {A B : Type w} [SmallCategory A] [SmallCategory B] {φ : A ⥤ B}
  (hφ : ∀ {x : A} {y : B}, (φ.obj x ⟶ y) → φ.essImage y)
  (hφ' : ∀ {x : A} {y : B}, (y ⟶ φ.obj x) → φ.essImage y)

include hφ in
/-- The left Kan extension of a functor to sets is empty outside the essential image. -/
lemma essImage_of_lan {F : A ⥤ Type w} {y : B} (s : (φ.lan.obj F).obj y) : φ.essImage y :=
  have ⟨j, _, _⟩ := Types.jointly_surjective' ((φ.leftKanExtensionObjIsoColimit F y).hom s)
  hφ j.hom

variable [φ.Full] [φ.Faithful]

include hφ hφ' in
/-- The left Kan extension of a functor to sets that inverts all arrows does so too. -/
lemma isIso_lan_map {F : A ⥤ Type w} (hF : ∀ {x y : A} (f : x ⟶ y), IsIso (F.map f)) {y z : B}
    (f : y ⟶ z) : IsIso ((φ.lan.obj F).map f) := by
  by_cases hy : φ.essImage y
  · obtain ⟨x, ⟨e⟩⟩ := hy
    obtain ⟨x', ⟨e'⟩⟩ := hφ (e.hom ≫ f)
    have h : f = e.inv ≫ φ.map (φ.preimage (e.hom ≫ f ≫ e'.inv)) ≫ e'.hom := by simp
    have : IsIso ((φ.lan.obj F).map (φ.map (φ.preimage (e.hom ≫ f ≫ e'.inv)))) :=
      (NatIso.isIso_map_iff (asIso ((φ.lanAdjunction (Type w)).unit.app F)) _).1 (hF _)
    rw [h, Functor.map_comp, Functor.map_comp]
    infer_instance
  · have h₁ : IsEmpty ((φ.lan.obj F).obj y) := ⟨fun s => hy (essImage_of_lan hφ s)⟩
    have h₂ : IsEmpty ((φ.lan.obj F).obj z) := ⟨fun s => by
      obtain ⟨x, ⟨e⟩⟩ := essImage_of_lan hφ s
      exact hy (hφ' (f ≫ e.inv))⟩
    exact (isIso_iff_bijective _).2 ⟨fun s => isEmptyElim s, fun s => isEmptyElim s⟩

include hφ hφ' in
/-- The inclusion of a union of components is faithful on free groupoids. -/
lemma faithful_freeGroupoid_map : (FreeGroupoid.map φ).Faithful where
  map_injective {X Y f g} h := by
    let F := FreeGroupoid.of A ⋙ coyoneda.obj (op X)
    have hF {x y : A} (f : x ⟶ y) : IsIso (F.map f) :=
      inferInstanceAs (IsIso ((coyoneda.obj (op X)).map ((FreeGroupoid.of A).map f)))
    let T := Localization.lift (W := ⊤) (φ.lan.obj F) (fun _ _ f _ => isIso_lan_map hφ hφ' hF f)
      (FreeGroupoid.of B)
    have : Localization.Lifting (FreeGroupoid.of A) ⊤ (φ ⋙ φ.lan.obj F) (FreeGroupoid.map φ ⋙ T) :=
      ⟨Functor.isoWhiskerLeft φ (Localization.fac (W := ⊤) (φ.lan.obj F) _ (FreeGroupoid.of B))⟩
    have : Localization.Lifting (FreeGroupoid.of A) ⊤ F (coyoneda.obj (op X)) := ⟨Iso.refl _⟩
    have e : coyoneda.obj (op X) ≅ FreeGroupoid.map φ ⋙ T :=
      Localization.liftNatIso (FreeGroupoid.of A) ⊤ F (φ ⋙ φ.lan.obj F) _ _
        (asIso ((φ.lanAdjunction (Type w)).unit.app F))
    have h' : (coyoneda.obj (op X)).map f = (coyoneda.obj (op X)).map g := by
      rw [← cancel_mono (e.hom.app Y), e.hom.naturality, e.hom.naturality]
      exact congrArg (fun m => e.hom.app X ≫ T.map m) h
    simpa using congrArg (fun m => m (𝟙 X)) h'

omit [φ.Faithful] in
include hφ hφ' in
/-- Every arrow of the free groupoid that begins in a union of components comes from there. -/
lemma exists_freeGroupoid_map_comp_eq {x : A} {y : B}
    (h : FreeGroupoid.mk (φ.obj x) ⟶ FreeGroupoid.mk y) :
    ∃ (a : A) (e : φ.obj a ≅ y) (f : FreeGroupoid.mk x ⟶ FreeGroupoid.mk a),
      (FreeGroupoid.map φ).map f ≫ (FreeGroupoid.of B).map e.hom = h := by
  let L := FreeGroupoid.of B
  let m {a b : A} (f : FreeGroupoid.mk a ⟶ FreeGroupoid.mk b) :
    L.obj (φ.obj a) ⟶ L.obj (φ.obj b) := (FreeGroupoid.map φ).map f
  have hm {a b c : A} (f : FreeGroupoid.mk a ⟶ FreeGroupoid.mk b)
    (g : FreeGroupoid.mk b ⟶ FreeGroupoid.mk c) : m (f ≫ g) = m f ≫ m g := Functor.map_comp _ _ _
  have hm' {a b : A} (f : a ⟶ b) : m ((FreeGroupoid.of A).map f) = L.map (φ.map f) := rfl
  refine Localization.induction_structuredArrow L ⊤ (X := φ.obj x)
    (fun g => ∃ (a : A) (e : φ.obj a ≅ g.right) (f : FreeGroupoid.mk x ⟶ FreeGroupoid.mk a),
      m f ≫ L.map e.hom = g.hom) ?_ ?_ ?_ (StructuredArrow.mk h)
  · refine ⟨x, Iso.refl _, (FreeGroupoid.of A).map (𝟙 x), ?_⟩
    change m ((FreeGroupoid.of A).map (𝟙 x)) ≫ L.map (𝟙 _) = 𝟙 _
    rw [hm', φ.map_id, L.map_id, Category.comp_id]
  · rintro y z g h ⟨a, e : φ.obj a ≅ y, f, rfl : m f ≫ L.map e.hom = h⟩
    obtain ⟨b, ⟨e'⟩⟩ := hφ (e.hom ≫ g)
    refine ⟨b, e', f ≫ (FreeGroupoid.of A).map (φ.preimage (e.hom ≫ g ≫ e'.inv)), ?_⟩
    change _ = (m f ≫ L.map e.hom) ≫ L.map g
    rw [hm, hm', Functor.map_preimage, Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp]
    simp
  · rintro y z g hg h ⟨a, e : φ.obj a ≅ z, f, rfl : m f ≫ L.map e.hom = h⟩
    obtain ⟨b, ⟨e'⟩⟩ := hφ' (g ≫ e.inv)
    let p := φ.preimage (e'.hom ≫ g ≫ e.inv)
    have hp : m (inv ((FreeGroupoid.of A).map p)) ≫ L.map (φ.map p) = 𝟙 _ := by
      rw [← hm', ← hm, IsIso.inv_hom_id]
      exact (FreeGroupoid.map φ).map_id _
    refine ⟨b, e', f ≫ inv ((FreeGroupoid.of A).map p), ?_⟩
    change _ = (m f ≫ L.map e.hom) ≫ (Localization.isoOfHom L ⊤ g hg).inv
    have h : e'.hom ≫ g = φ.map p ≫ e.hom := by simp [p]
    simp only [← cancel_mono (L.map g), hm, Category.assoc, Localization.isoOfHom_inv_hom_id,
      ← L.map_comp, Category.comp_id, h]
    rw [L.map_comp, reassoc_of% hp]

omit [φ.Faithful] in
include hφ hφ' in
/-- The inclusion of a union of components is full on free groupoids. -/
lemma full_freeGroupoid_map : (FreeGroupoid.map φ).Full where
  map_surjective {X Y} h := by
    obtain ⟨a, e, f, hf⟩ := exists_freeGroupoid_map_comp_eq hφ hφ' (x := X.as.as)
      (y := φ.obj Y.as.as) h
    exact ⟨f ≫ (FreeGroupoid.of A).map (φ.preimage e.hom),
      ((FreeGroupoid.map φ).map_comp f _).trans <| (congrArg (fun g =>
        (FreeGroupoid.map φ).map f ≫ (FreeGroupoid.of B).map g) (φ.map_preimage e.hom)).trans hf⟩

end Components

/-- An equivalence of categories gives an equivalence of free groupoids. -/
lemma isEquivalence_freeGroupoid_map {A B : Type w} [SmallCategory A] [SmallCategory B] (φ : A ⥤ B)
    [φ.IsEquivalence] : (FreeGroupoid.map φ).IsEquivalence where
  faithful := faithful_freeGroupoid_map (fun _ => Functor.EssSurj.mem_essImage _ _)
    fun _ => Functor.EssSurj.mem_essImage _ _
  full := full_freeGroupoid_map (fun _ => Functor.EssSurj.mem_essImage _ _)
    fun _ => Functor.EssSurj.mem_essImage _ _
  essSurj := ⟨fun Y => ⟨.mk (φ.objPreimage Y.as.as),
    ⟨(FreeGroupoid.of B).mapIso (φ.objObjPreimageIso Y.as.as)⟩⟩⟩

/-- An arrow from an initial object to itself is trivial in the free groupoid. -/
lemma eq_id_of_isInitial {A : Type w} [SmallCategory A] {x : A} (hx : IsInitial x)
    (f : FreeGroupoid.mk x ⟶ FreeGroupoid.mk x) : f = 𝟙 _ := by
  let L := FreeGroupoid.of A
  let e : 𝟭 (FreeGroupoid A) ≅ (Functor.const _).obj (FreeGroupoid.mk x) :=
    FreeGroupoid.liftNatIso _ _ (NatIso.ofComponents (fun y => (asIso (L.map (hx.to y))).symm)
      fun {y z} g => by
        change L.map g ≫ inv (L.map (hx.to z)) = inv (L.map (hx.to y)) ≫ 𝟙 _
        rw [Category.comp_id, IsIso.comp_inv_eq, IsIso.eq_inv_comp, ← L.map_comp, hx.to_comp])
  rw [← cancel_mono (e.hom.app _), Category.id_comp]
  exact (e.hom.naturality f).trans (Category.comp_id _)

end ComplementaryLemmas.DerivedFunctors
