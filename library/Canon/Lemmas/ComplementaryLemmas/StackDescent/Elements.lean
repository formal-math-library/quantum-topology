/-
Descent for the category of elements of a sheaf of sets.
-/
import Canon.Lemmas.ComplementaryLemmas.StackDescent.Sieve
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Descent for the category of elements of a sheaf

Let `P` be a presheaf of sets and `p` the projection of its category of elements to the base.  A
cartesian functor to `p` from a category `𝒜` over the base is a compatible family of sections of
`P`, one for each object of `𝒜`.  So restriction to a sieve is an equivalence exactly if `P` is a
sheaf for the sieve.

## Main results

* `ComplementaryLemmas.StackDescent.isEquivalence_restrictToSieve_elements_iff`: **a presheaf of sets is a
  stack exactly if it is a sheaf.**
-/

universe v v₃ u u₃ w

open CategoryTheory Functor Opposite

namespace ComplementaryLemmas.StackDescent

variable {𝒮 : Type u} [Category.{v} 𝒮] {P : 𝒮ᵒᵖ ⥤ Type w}

/-- The section of a presheaf over `R` given by an object over `R` of its category of elements. -/
def value (a : P.Elementsᵒᵖ) {R : 𝒮} (h : (CategoryOfElements.π P).leftOp.obj a = R) :
    P.obj (op R) :=
  P.map (eqToHom (congrArg op h)) a.unop.2

variable {R S : 𝒮} {f : R ⟶ S} {a b : P.Elementsᵒᵖ} {φ : a ⟶ b}

/-- An arrow over `f` carries the section of its target to that of its source. -/
theorem map_value (hφ : (CategoryOfElements.π P).leftOp.IsHomLift f φ)
    (ha : (CategoryOfElements.π P).leftOp.obj a = R)
    (hb : (CategoryOfElements.π P).leftOp.obj b = S) :
    P.map f.op (value b hb) = value a ha := by
  cases hφ
  simp only [value, eqToHom_refl, P.map_id]
  exact φ.unop.2

/-- Objects whose sections correspond under `f` have an arrow over `f` between them. -/
theorem exists_isHomLift (ha : (CategoryOfElements.π P).leftOp.obj a = R)
    (hb : (CategoryOfElements.π P).leftOp.obj b = S) (h : P.map f.op (value b hb) = value a ha) :
    ∃ φ : a ⟶ b, (CategoryOfElements.π P).leftOp.IsHomLift f φ := by
  subst ha hb
  simp only [value, eqToHom_refl, P.map_id] at h
  let φ : a ⟶ b := (CategoryOfElements.homMk b.unop a.unop f.op h).op
  exact ⟨φ, IsHomLift.map (CategoryOfElements.π P).leftOp φ⟩

/-- There is at most one arrow over `f` between two objects. -/
theorem eq_of_isHomLift {ψ : a ⟶ b} (hφ : (CategoryOfElements.π P).leftOp.IsHomLift f φ)
    (hψ : (CategoryOfElements.π P).leftOp.IsHomLift f ψ) : φ = ψ :=
  (CategoryOfElements.π P).leftOp.map_injective
    ((IsHomLift.fac' _ f φ).trans (IsHomLift.fac' _ f ψ).symm)

/-- Every arrow of the category of elements is strongly cartesian. -/
theorem isStronglyCartesian_elements (hf : (CategoryOfElements.π P).leftOp.IsHomLift f φ) :
    (CategoryOfElements.π P).leftOp.IsStronglyCartesian f φ where
  universal_property' {c} g ψ hψ := by
    have ha := IsHomLift.domain_eq (CategoryOfElements.π P).leftOp f φ
    have hb := IsHomLift.codomain_eq (CategoryOfElements.π P).leftOp f φ
    obtain ⟨χ, hχ⟩ := exists_isHomLift (f := g) (a := c) rfl ha (by
      rw [← map_value hf ha hb, ← map_value hψ rfl hb, op_comp, P.map_comp]
      rfl)
    exact ⟨χ, ⟨hχ, eq_of_isHomLift (f := g ≫ f) inferInstance hψ⟩, fun χ' hχ' =>
      eq_of_isHomLift hχ'.1 hχ⟩

/-- The category of elements is fibred. -/
theorem isFibered_elements (P : 𝒮ᵒᵖ ⥤ Type w) : (CategoryOfElements.π P).leftOp.IsFibered :=
  IsFibered.of_exists_isStronglyCartesian fun a R f => by
    let φ : (op ⟨op R, P.map f.op a.unop.2⟩ : P.Elementsᵒᵖ) ⟶ a :=
      (CategoryOfElements.homMk _ _ f.op rfl).op
    exact ⟨_, φ, isStronglyCartesian_elements (IsHomLift.map (CategoryOfElements.π P).leftOp φ)⟩

variable {𝒜 : BasedCategory.{v₃, u₃} 𝒮}

/-- A compatible family of sections, as a cartesian functor. -/
def ofSections (s : ∀ Y : 𝒜.obj, P.obj (op (𝒜.p.obj Y)))
    (hs : ∀ {Y Z : 𝒜.obj} (φ : Y ⟶ Z), P.map (𝒜.p.map φ).op (s Z) = s Y) :
    (cartesianFunctors 𝒜 (CategoryOfElements.π P).leftOp).FullSubcategory where
  obj :=
    { obj Y := op ⟨op (𝒜.p.obj Y), s Y⟩
      map φ := (CategoryOfElements.homMk _ _ (𝒜.p.map φ).op (hs φ)).op
      map_id Y := by
        exact Quiver.Hom.unop_inj (Subtype.ext (congrArg Quiver.Hom.op (𝒜.p.map_id Y)))
      map_comp φ ψ := by
        exact Quiver.Hom.unop_inj (Subtype.ext (congrArg Quiver.Hom.op (𝒜.p.map_comp φ ψ)))
      w := rfl }
  property _ _ φ := isStronglyCartesian_elements (IsHomLift.map _ _)

variable {σ τ : (cartesianFunctors 𝒜 (CategoryOfElements.π P).leftOp).FullSubcategory}

/-- The section which a cartesian functor gives at an object. -/
def sectionAt (σ : (cartesianFunctors 𝒜 (CategoryOfElements.π P).leftOp).FullSubcategory)
    (Y : 𝒜.obj) : P.obj (op (𝒜.p.obj Y)) :=
  value ((functor σ).obj Y) (obj_functor σ Y)

/-- The sections of a cartesian functor are compatible. -/
theorem map_sectionAt {Y Z : 𝒜.obj} (φ : Y ⟶ Z) :
    P.map (𝒜.p.map φ).op (sectionAt σ Z) = sectionAt σ Y :=
  map_value (isStronglyCartesian_map σ φ).toIsHomLift _ _

/-- The sections of the functor of a compatible family. -/
theorem sectionAt_ofSections (s : ∀ Y : 𝒜.obj, P.obj (op (𝒜.p.obj Y))) (hs) (Y : 𝒜.obj) :
    sectionAt (ofSections s hs) Y = s Y := by
  show P.map (eqToHom (rfl : op (𝒜.p.obj Y) = op (𝒜.p.obj Y))) (s Y) = s Y
  simp only [eqToHom_refl, Functor.map_id_apply]

/-- A morphism of cartesian functors exists only between those with equal sections. -/
theorem sectionAt_eq (α : σ ⟶ τ) (Y : 𝒜.obj) : sectionAt σ Y = sectionAt τ Y := by
  rw [sectionAt, ← map_value (isHomLift_natTrans α Y) _ (obj_functor τ Y), op_id, P.map_id]
  rfl

/-- There is at most one morphism between cartesian functors. -/
theorem hom_eq (α β : σ ⟶ τ) : α = β :=
  hom_ext_app fun Y => eq_of_isHomLift (isHomLift_natTrans α Y) (isHomLift_natTrans β Y)

/-- Cartesian functors with equal sections are isomorphic. -/
theorem nonempty_iso (h : ∀ Y, sectionAt σ Y = sectionAt τ Y) : Nonempty (σ ≅ τ) := by
  have key {σ τ : (cartesianFunctors 𝒜 (CategoryOfElements.π P).leftOp).FullSubcategory}
      (h : ∀ Y, sectionAt σ Y = sectionAt τ Y) : Nonempty (σ ⟶ τ) := by
    choose n hn using fun Y : 𝒜.obj =>
      exists_isHomLift (f := 𝟙 (𝒜.p.obj Y)) (obj_functor σ Y) (obj_functor τ Y) (by
        rw [op_id, P.map_id]
        exact (h Y).symm)
    obtain ⟨α, -⟩ := exists_hom n hn fun {Y Z} φ => ⟨Z, 𝟙 Z, by
      have := isStronglyCartesian_map σ φ
      have := isStronglyCartesian_map τ φ
      have := hn Y
      have := hn Z
      rw [Category.comp_id, (functor τ).map_id, Category.comp_id]
      exact eq_of_isHomLift (f := 𝒜.p.map φ) inferInstance inferInstance⟩
    exact ⟨α⟩
  obtain ⟨α⟩ := key h
  obtain ⟨β⟩ := key fun Y => (h Y).symm
  exact ⟨⟨α, β, hom_eq _ _, hom_eq _ _⟩⟩

/-- The cartesian functor from all arrows to `D` given by a section over `D`. -/
def ofSection {D : 𝒮} (t : P.obj (op D)) : (cartesianFunctors (BasedCategory.ofFunctor
    (Over.forget D)) (CategoryOfElements.π P).leftOp).FullSubcategory :=
  ofSections (fun Y => P.map ((BasedCategory.ofFunctor (Over.forget D)).p.map (toApex Y)).op t)
    fun {Y Z} φ => by
      rw [← comp_toApex φ, Functor.map_comp, op_comp, P.map_comp]
      rfl

/-- The sections of the functor of a section over `D` are its restrictions. -/
theorem sectionAt_ofSection {D : 𝒮} (t : P.obj (op D))
    (Y : (BasedCategory.ofFunctor (Over.forget D)).obj) :
    sectionAt (ofSection t) Y =
      P.map ((BasedCategory.ofFunctor (Over.forget D)).p.map (toApex Y)).op t :=
  sectionAt_ofSections _ _ Y

/-- **A presheaf of sets is a sheaf for a sieve exactly if its category of elements has descent for
it**, that is, if restriction to the sieve is an equivalence. -/
theorem isEquivalence_restrictToSieve_elements_iff {D : 𝒮} {R : Sieve D} :
    (restrictToSieve (CategoryOfElements.π P).leftOp R).IsEquivalence ↔
      Presieve.IsSheafFor P R.arrows := by
  constructor
  · intro h x hx
    have hx' {Y : 𝒮} {f g : Y ⟶ D} (hfg : f = g) (hf : R f) : x f hf = x g (hfg ▸ hf) := by
      subst hfg
      rfl
    let s (Y : (sieveBasedCategory R).obj) : P.obj (op ((sieveBasedCategory R).p.obj Y)) :=
      x (hom Y) (ObjectProperty.FullSubcategory.property Y)
    have hs {Y Z : (sieveBasedCategory R).obj} (φ : Y ⟶ Z) :
        P.map ((sieveBasedCategory R).p.map φ).op (s Z) = s Y :=
      (hx.to_sieveCompatible _ _ _).symm.trans (hx' (map_comp_hom φ) _)
    obtain ⟨σ, ⟨e⟩⟩ := h.essSurj.mem_essImage (ofSections s hs)
    have ht {Y : 𝒮} (f : Y ⟶ D) (hf : R f) : P.map f.op (sectionAt σ (apex D)) = x f hf :=
      (map_sectionAt (σ := σ) (toApex (Over.mk f))).trans
        ((sectionAt_eq e.hom (arrow f hf)).trans (sectionAt_ofSections s hs (arrow f hf)))
    refine ⟨sectionAt σ (apex D), fun Y f hf => ht f hf, fun t ht' => ?_⟩
    obtain ⟨i⟩ : Nonempty ((restrictToSieve (CategoryOfElements.π P).leftOp R).obj (ofSection t) ≅
        (restrictToSieve (CategoryOfElements.π P).leftOp R).obj σ) := nonempty_iso fun Y =>
      (sectionAt_ofSection t ((sieveInclusion R).obj Y)).trans
        ((ht' (hom Y) (ObjectProperty.FullSubcategory.property Y)).trans
          ((ht (hom Y) (ObjectProperty.FullSubcategory.property Y)).symm.trans
            (map_sectionAt (σ := σ) (toApex ((sieveInclusion R).obj Y)))))
    obtain ⟨α, -⟩ := h.full.map_surjective i.hom
    have hid : P.map (𝟙 D).op t = t := by
      rw [op_id, P.map_id]
      rfl
    exact hid.symm.trans ((sectionAt_ofSection t (apex D)).symm.trans (sectionAt_eq α (apex D)))
  · intro h
    exact
      { faithful := ⟨fun _ => hom_eq _ _⟩
        full := ⟨fun {σ τ} β => by
          have h₁ : sectionAt σ (apex D) = sectionAt τ (apex D) :=
            h.isSeparatedFor.ext fun Y f hf =>
              (map_sectionAt (σ := σ) (toApex (Over.mk f))).trans
                ((sectionAt_eq β (arrow f hf)).trans
                  (map_sectionAt (σ := τ) (toApex (Over.mk f))).symm)
          obtain ⟨e⟩ : Nonempty (σ ≅ τ) := nonempty_iso fun Y => by
            rw [← map_sectionAt (toApex Y), h₁, map_sectionAt (toApex Y)]
          exact ⟨e.hom, hom_eq _ _⟩⟩
        essSurj := ⟨fun σ => by
          let x : Presieve.FamilyOfElements P R.arrows := fun Y f hf => sectionAt σ (arrow f hf)
          have hx : x.Compatible := by
            rw [Presieve.compatible_iff_sieveCompatible]
            exact fun Y Z f g hf => (map_sectionAt (σ := σ) (arrowMap g rfl)).symm
          exact ⟨ofSection (h.amalgamate x hx), nonempty_iso fun Y =>
            (sectionAt_ofSection _ ((sieveInclusion R).obj Y)).trans
              (h.valid_glue hx _ (ObjectProperty.FullSubcategory.property Y))⟩⟩ }

end ComplementaryLemmas.StackDescent
