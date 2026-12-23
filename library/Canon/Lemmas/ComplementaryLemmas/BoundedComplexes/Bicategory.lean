/-
The bicategory of bounded complexes of 1-morphisms up to homotopy.
-/
import Canon.Lemmas.ComplementaryLemmas.BoundedComplexes.Unitors
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# The bicategory of bounded complexes up to homotopy

Let `B` be a bicategory with additive categories of 1-morphisms and additive composition.  The
bounded complexes of 1-morphisms are the 1-morphisms of a bicategory with the same objects: they are
composed by the total complex, and the 2-morphisms are the homotopy classes of chain maps.
-/

open CategoryTheory Limits HomologicalComplex Bicategory FoamCat

noncomputable section

universe w v u

namespace ComplementaryLemmas.BoundedComplexes

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] {a b c d e : B}

/-- The bounded complexes of 1-morphisms with the homotopy classes of chain maps. -/
abbrev HomotopyHom (a b : B) : Type (max v w) := ObjectProperty.FullSubcategory
  fun K : HomotopyCategory (a ⟶ b) (ComplexShape.up ℤ) =>
    ∃ p q, CochainComplex.IsStrictlyGE K.as p ∧ CochainComplex.IsStrictlyLE K.as q

/-- A complex between two bounds is bounded. -/
theorem isBounded_of_isStrictly {V : Type*} [Category V] [Preadditive V] {K : CochainComplex V ℤ}
    (h : ∃ p q, K.IsStrictlyGE p ∧ K.IsStrictlyLE q) : K.IsBounded := by
  obtain ⟨p, q, hp, hq⟩ := h
  refine (Set.finite_Icc p q).subset fun i hi => ?_
  by_contra hi'
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi'
  exact hi'.elim (fun h => hi (K.isZero_of_isStrictlyGE p i h))
    fun h => hi (K.isZero_of_isStrictlyLE q i h)

/-- A bounded complex lies between two bounds. -/
theorem exists_isStrictly_of_isBounded {V : Type*} [Category V] [Preadditive V]
    {K : CochainComplex V ℤ} (h : K.IsBounded) : ∃ p q, K.IsStrictlyGE p ∧ K.IsStrictlyLE q := by
  obtain ⟨p, hp⟩ := h.bddBelow
  obtain ⟨q, hq⟩ := h.bddAbove
  refine ⟨p, q, (K.isStrictlyGE_iff p).2 fun i hi => ?_, (K.isStrictlyLE_iff q).2 fun i hi => ?_⟩
  · by_contra h'
    exact absurd (hp h') (by omega)
  · by_contra h'
    exact absurd (hq h') (by omega)

/-- The complex of a 1-morphism of the bicategory. -/
def complexOf (K : HomotopyHom a b) : BoundedHomComplex a b :=
  ⟨K.obj.as, isBounded_of_isStrictly K.property⟩

/-- A bounded complex as a 1-morphism of the bicategory. -/
def ofComplex (K : BoundedHomComplex a b) : HomotopyHom a b :=
  ⟨(HomotopyCategory.quotient _ _).obj K.1, exists_isStrictly_of_isBounded K.2⟩

/-- The homotopy class of a chain map. -/
def mk {K L : HomotopyHom a b} (f : (complexOf K).1 ⟶ (complexOf L).1) : K ⟶ L :=
  ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map f)

/-- Every 2-morphism is the class of a chain map. -/
theorem exists_mk_eq {K L : HomotopyHom a b} (η : K ⟶ L) : ∃ f, mk f = η :=
  ⟨η.hom.out, ObjectProperty.hom_ext _ (HomotopyCategory.quotient_map_out η.hom)⟩

/-- The class of a composite is the composite of the classes. -/
theorem mk_comp {K L M : HomotopyHom a b} (f : (complexOf K).1 ⟶ (complexOf L).1)
    (g : (complexOf L).1 ⟶ (complexOf M).1) : mk (f ≫ g) = mk f ≫ mk g := rfl

/-- Isomorphic complexes are isomorphic up to homotopy. -/
def mkIso {K L : HomotopyHom a b} (f : (complexOf K).1 ≅ (complexOf L).1) : K ≅ L where
  hom := mk f.hom
  inv := mk f.inv
  hom_inv_id := congrArg mk f.hom_inv_id
  inv_hom_id := congrArg mk f.inv_hom_id

variable [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

/-- The composite of two bounded complexes. -/
def comp (K : HomotopyHom a b) (L : HomotopyHom b c) : HomotopyHom a c :=
  ofComplex (hcompComplex (complexOf K) (complexOf L))

/-- The composite of two homotopy classes. -/
def hmap {K K' : HomotopyHom a b} {L L' : HomotopyHom b c} (η : K ⟶ K') (θ : L ⟶ L') :
    comp K L ⟶ comp K' L' :=
  mk (hcompComplexMap (K := complexOf K) (K' := complexOf K') (L := complexOf L)
    (L' := complexOf L') η.hom.out θ.hom.out)

/-- The composite of the classes of two chain maps is the class of their composite. -/
theorem hmap_mk {K K' : HomotopyHom a b} {L L' : HomotopyHom b c}
    (f : (complexOf K).1 ⟶ (complexOf K').1) (g : (complexOf L).1 ⟶ (complexOf L').1) :
    hmap (mk f) (mk g) = mk (K := comp K L) (L := comp K' L') (hcompComplexMap f g) :=
  ObjectProperty.hom_ext _ (HomotopyCategory.eq_of_homotopy _ _ (hcompComplexMapHomotopy
    (HomotopyCategory.homotopyOfEq _ _ (HomotopyCategory.quotient_map_out _))
    (HomotopyCategory.homotopyOfEq _ _ (HomotopyCategory.quotient_map_out _))))

/-- The composite of two identities is the identity. -/
theorem hmap_id (K : HomotopyHom a b) (L : HomotopyHom b c) : hmap (𝟙 K) (𝟙 L) = 𝟙 (comp K L) :=
  (hmap_mk (𝟙 _) (𝟙 _)).trans (congrArg mk (hcompComplexMap_id _ _))

/-- The composite of composites. -/
theorem hmap_comp {K K' K'' : HomotopyHom a b} {L L' L'' : HomotopyHom b c} (η : K ⟶ K')
    (η' : K' ⟶ K'') (θ : L ⟶ L') (θ' : L' ⟶ L'') :
    hmap (η ≫ η') (θ ≫ θ') = hmap η θ ≫ hmap η' θ' := by
  obtain ⟨f, rfl⟩ := exists_mk_eq η
  obtain ⟨f', rfl⟩ := exists_mk_eq η'
  obtain ⟨g, rfl⟩ := exists_mk_eq θ
  obtain ⟨g', rfl⟩ := exists_mk_eq θ'
  rw [← mk_comp, ← mk_comp, hmap_mk, hmap_mk, hmap_mk]
  exact congrArg mk (hcompComplexMap_comp f f' g g')

/-- The composite of three complexes is associative. -/
def assoc (K : HomotopyHom a b) (L : HomotopyHom b c) (M : HomotopyHom c d) :
    comp (comp K L) M ≅ comp K (comp L M) :=
  mkIso (hcompComplexAssociator (complexOf K) (complexOf L) (complexOf M))

/-- The associator is natural in the three complexes. -/
theorem assoc_naturality {K K' : HomotopyHom a b} {L L' : HomotopyHom b c} {M M' : HomotopyHom c d}
    (η : K ⟶ K') (θ : L ⟶ L') (ζ : M ⟶ M') :
    hmap (hmap η θ) ζ ≫ (assoc K' L' M').hom = (assoc K L M).hom ≫ hmap η (hmap θ ζ) := by
  obtain ⟨f, rfl⟩ := exists_mk_eq η
  obtain ⟨g, rfl⟩ := exists_mk_eq θ
  obtain ⟨h, rfl⟩ := exists_mk_eq ζ
  rw [hmap_mk, hmap_mk]
  refine (congrArg (· ≫ _) (hmap_mk (K := comp K L) (K' := comp K' L') _ h)).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hmap_mk (L := comp L M) (L' := comp L' M') f _).symm)
  exact congrArg mk (hcompComplexAssociator_naturality f g h)

/-- The composite of complexes satisfies the pentagon law. -/
theorem assoc_pentagon (K : HomotopyHom a b) (L : HomotopyHom b c) (M : HomotopyHom c d)
    (N : HomotopyHom d e) :
    hmap (assoc K L M).hom (𝟙 N) ≫ (assoc K (comp L M) N).hom ≫ hmap (𝟙 K) (assoc L M N).hom =
      (assoc (comp K L) M N).hom ≫ (assoc K L (comp M N)).hom := by
  have h₁ : hmap (assoc K L M).hom (𝟙 N) = mk _ := hmap_mk _ (𝟙 _)
  have h₂ : hmap (𝟙 K) (assoc L M N).hom = mk _ := hmap_mk (𝟙 _) _
  rw [h₁, h₂]
  exact congrArg mk (pentagon (complexOf K) (complexOf L) (complexOf M) (complexOf N))

variable (B) in
/-- **The bicategory of bounded complexes up to homotopy** over a bicategory with additive
categories of 1-morphisms and additive composition. -/
abbrev homotopyBicategory : Bicategory.{w, max v w} B where
  Hom := HomotopyHom
  id a := ofComplex (identityComplex a)
  comp := comp
  homCategory _ _ := inferInstance
  whiskerLeft K _ _ θ := hmap (𝟙 K) θ
  whiskerRight η L := hmap η (𝟙 L)
  associator := assoc
  leftUnitor L := mkIso (hcompComplexLeftUnitor (complexOf L))
  rightUnitor K := mkIso (rightUnitor (complexOf K))
  whiskerLeft_id _ _ := hmap_id _ _
  whiskerLeft_comp K _ _ _ θ θ' :=
    (congrArg (hmap · (θ ≫ θ')) (Category.comp_id (𝟙 K)).symm).trans (hmap_comp _ _ _ _)
  id_whiskerLeft θ := by
    obtain ⟨g, rfl⟩ := exists_mk_eq θ
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact (congrArg (· ≫ _) (hmap_mk (𝟙 _) g)).trans
      (congrArg mk (hcompComplexLeftUnitor_naturality g))
  comp_whiskerLeft K L _ _ θ := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact (congrArg (hmap · θ ≫ _) (hmap_id K L).symm).trans (assoc_naturality (𝟙 K) (𝟙 L) θ)
  id_whiskerRight _ _ := hmap_id _ _
  comp_whiskerRight η η' L :=
    (congrArg (hmap (η ≫ η') ·) (Category.comp_id (𝟙 L)).symm).trans (hmap_comp _ _ _ _)
  whiskerRight_id η := by
    obtain ⟨f, rfl⟩ := exists_mk_eq η
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact (congrArg (· ≫ _) (hmap_mk f (𝟙 _))).trans (congrArg mk (rightUnitor_naturality f))
  whiskerRight_comp η L M := by
    rw [Iso.eq_inv_comp]
    exact (congrArg (_ ≫ hmap η ·) (hmap_id L M).symm).trans (assoc_naturality η (𝟙 L) (𝟙 M)).symm
  whisker_assoc K _ _ θ M := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact assoc_naturality (𝟙 K) θ (𝟙 M)
  whisker_exchange η θ := (hmap_comp _ _ _ _).symm.trans (Eq.trans (by
    rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id])
      (hmap_comp _ _ _ _))
  pentagon := assoc_pentagon
  triangle K L :=
    (congrArg (_ ≫ ·) (hmap_mk (𝟙 _) _)).trans
      ((congrArg mk (triangle (complexOf K) (complexOf L))).trans (hmap_mk _ (𝟙 _)).symm)

end ComplementaryLemmas.BoundedComplexes
