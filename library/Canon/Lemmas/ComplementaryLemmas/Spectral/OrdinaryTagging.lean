import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Deformation
import Canon.Lemmas.ComplementaryLemmas.Spectral.OrdinaryPDivisible

/-!
# Deformations over an ordinary adic ring

A p-divisible group over an adic ring spectrum `A` has the same taggings as its ordinary p-divisible
group over `π₀A`. Over an ordinary adic ring the infinity-category of deformations is the category
of ordinary p-divisible groups with a class of taggings.

## Main results

* `ComplementaryLemmas.isLocalization_ordinaryTagged`: deformations over an ordinary adic ring.
-/

universe u

open CategoryTheory EInfinityRingSpace AdicEInfinityRing Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {A : AdicEInfinityRing P} {R₀ : Type u} [CommRing R₀]

section Tagging

variable {V : Type*} [Category* V] {G₀ : CommAlgCat.{u} R₀ ⥤ V}
  {G G' : CommAlgCat.{u} A.pi0.ring ⥤ V}

/-- The inverse of an isomorphism that carries one tagging to another carries it back. -/
theorem isCompatible_inv (i : G ≅ G') {t : Tagging A G₀ G} {t' : Tagging A G₀ G'}
    (h : t.IsCompatible i.hom t') : t'.IsCompatible i.inv t := by
  obtain ⟨J, hJ, h, h', χ, hχ, hχ', e⟩ := h
  refine ⟨J, hJ, h', h, χ, hχ', hχ, ?_⟩
  exact ((Functor.isoWhiskerLeft
    (CommAlgCat.restrictScalars (Ideal.Quotient.mk J)) i).comp_inv_eq).2 e.symm

/-- Taggings can be carried along isomorphisms. -/
theorem exists_isCompatible_of_iso (i : G ≅ G') (t : Tagging A G₀ G) :
    ∃ t' : Tagging A G₀ G', t.IsCompatible i.hom t' := by
  refine ⟨{ t with α := t.α ≪≫ Functor.isoWhiskerLeft _ i }, t.I, t.isIdealOfDefinition, le_rfl,
    le_rfl, (Ideal.Quotient.factor le_rfl).comp t.μ, fun _ => rfl, fun _ => rfl,
    NatTrans.ext (funext fun B => ?_)⟩
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (i.hom.naturality _)).trans (Category.assoc _ _ _).symm

instance {D : Type*} [Category* D] (Φ : D ⥤ CommAlgCat.{u} A.pi0.ring ⥤ V) :
    (TaggedObject.forget A Φ G₀).ReflectsIsomorphisms := by
  refine ⟨fun {X Y} f _ => ?_⟩
  obtain ⟨t, t', ht, ht', h⟩ := f.2
  have : IsIso f.1 := ‹_›
  exact ⟨⟨inv f.1, t', t, ht', ht, isCompatible_inv (Φ.mapIso (asIso f.1)) h⟩,
    Subtype.ext (IsIso.hom_inv_id f.1), Subtype.ext (IsIso.inv_hom_id f.1)⟩

end Tagging

section Torsion

variable {p : ℕ} [Fact p.Prime] {G₀ : CommAlgCat.{u} R₀ ⥤ AddCommGrpCat.{u}}
  {G G' : CommAlgCat.{u} A.pi0.ring ⥤ AddCommGrpCat.{u}} {T T' : CommAlgCat.{u} A.pi0.ring ⥤
    (AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩)ᵒᵖ ⥤ Type u}

/-- A tagging of a functor with values in groups gives one of the torsion. -/
private def torsionTagging (i : G ⋙ finiteHoms p ≅ T) (t : Tagging A G₀ G) :
    Tagging A (G₀ ⋙ finiteHoms p) T :=
  { t with
    α := torsionIso
      (Functor.isoWhiskerLeft (CommAlgCat.restrictScalars (Ideal.Quotient.mk t.I)) i) t.α }

private theorem reduce_torsionTagging (i : G ⋙ finiteHoms p ≅ T) (t : Tagging A G₀ G)
    {J : Ideal A.pi0.ring} (h : t.I ≤ J) (χ : R₀ →+* A.pi0.ring ⧸ J)
    (hχ : ∀ r, Ideal.Quotient.factor h (t.μ r) = χ r) :
    (torsionTagging i t).reduce h χ hχ = torsionIso
      (Functor.isoWhiskerLeft (CommAlgCat.restrictScalars (Ideal.Quotient.mk J)) i)
        (t.reduce h χ hχ) := by
  refine Iso.ext (NatTrans.ext (funext fun B => ?_))
  refine Eq.trans ?_ (congrArg (· ≫ _) (((finiteHoms p).map_comp _ _).trans
    (congrArg (_ ≫ ·) ((finiteHoms p).map_comp _ _))).symm)
  refine Eq.trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (i.hom.naturality _).symm))) ?_
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

variable (hG₀ : ∀ (B : CommAlgCat.{u} R₀) (x : G₀.obj B), ∃ n : ℕ, p ^ n • x = 0)
include hG₀

private theorem isCompatible_torsionTagging_iff {i : G ⋙ finiteHoms p ≅ T}
    {i' : G' ⋙ finiteHoms p ≅ T'} {f : G ⟶ G'} {φ : T ⟶ T'}
    (hf : Functor.whiskerRight f (finiteHoms p) ≫ i'.hom = i.hom ≫ φ) (t : Tagging A G₀ G)
    (t' : Tagging A G₀ G') :
    (torsionTagging i t).IsCompatible φ (torsionTagging i' t') ↔ t.IsCompatible f t' := by
  refine exists_congr fun J => exists_congr fun hJ => exists_congr fun h => exists_congr fun h' =>
    exists_congr fun χ => exists_congr fun hχ => exists_congr fun hχ' => ?_
  rw [reduce_torsionTagging i t h χ hχ, reduce_torsionTagging i' t' h' χ hχ']
  refine torsionIso_comp_eq_iff (fun B => hG₀ ((CommAlgCat.restrictScalars χ).obj B)) ?_ _ _
  exact congrArg (Functor.whiskerLeft (CommAlgCat.restrictScalars (Ideal.Quotient.mk J))) hf

variable (hG : ∀ (B : CommAlgCat.{u} A.pi0.ring) (x : G.obj B), ∃ n : ℕ, p ^ n • x = 0)
  (i : G ⋙ finiteHoms p ≅ T)
include hG

private theorem bijective_reduced (I : Ideal A.pi0.ring) (μ : R₀ →+* A.pi0.ring ⧸ I) :
    Function.Bijective (torsionIso (F := CommAlgCat.restrictScalars μ ⋙ G₀)
      (F' := CommAlgCat.restrictScalars (Ideal.Quotient.mk I) ⋙ G)
        (Functor.isoWhiskerLeft (CommAlgCat.restrictScalars (Ideal.Quotient.mk I)) i)) :=
  bijective_torsionIso (fun B => hG₀ ((CommAlgCat.restrictScalars μ).obj B))
    (fun B => hG ((CommAlgCat.restrictScalars (Ideal.Quotient.mk I)).obj B)) _

private theorem bijective_torsionTagging : Function.Bijective (torsionTagging (G₀ := G₀) i) := by
  refine ⟨fun ⟨I, h, μ, α⟩ ⟨I', h', μ', α'⟩ e => ?_, fun ⟨I, h, μ, β⟩ => ?_⟩
  · injection e with h₁ h₂ h₃
    obtain rfl : I = I' := h₁
    obtain rfl : μ = μ' := eq_of_heq h₂
    exact congrArg _ ((bijective_reduced hG₀ hG i I μ).1 (eq_of_heq h₃))
  · obtain ⟨α, rfl⟩ := (bijective_reduced hG₀ hG i I μ).2 β
    exact ⟨⟨I, h, μ, α⟩, rfl⟩

private theorem rel_torsionTagging_iff (t t' : Tagging A G₀ G) :
    (torsionTagging i t).Rel (torsionTagging i t') ↔ t.Rel t' := by
  refine exists_congr fun J => exists_congr fun hJ => exists_congr fun h => exists_congr fun h' =>
    exists_congr fun hμ => ?_
  rw [reduce_torsionTagging i t h _ fun _ => rfl, reduce_torsionTagging i t' h' _ hμ]
  exact ⟨fun e => congrArg Iso.hom ((bijective_reduced hG₀ hG i J _).1 (Iso.ext e)),
    fun e => congrArg (fun e => (torsionIso _ e).hom) (Iso.ext e)⟩

end Torsion

section Group

variable {p : ℕ} [Fact p.Prime] (A) (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p)

/-- The classes of taggings of the ordinary p-divisible group are those of its torsion. -/
private def taggingClasses (F : (ObjectProperty.FullSubcategory (IsPDivisibleGroup A.pi0 p))ᵒᵖ) :
    Quot (Tagging.Rel (A := A) (G₀ := G₀.obj) (G := ((ordinaryPart A.pi0 p).obj F).obj)) ≃
      Quot (Tagging.Rel (A := A) (G₀ := torsionPresheaf p G₀.obj)
        (G := (familyPoints A.pi0 p).obj (op F.unop.obj))) :=
  Quot.congr (Equiv.ofBijective _ (bijective_torsionTagging G₀.property.1
    ((ordinaryPart A.pi0 p).obj F).property.1 ((ordinaryPartIso A.pi0 p).app F))) fun t t' =>
      (rel_torsionTagging_iff G₀.property.1 ((ordinaryPart A.pi0 p).obj F).property.1 _ t t').symm

private theorem exists_isCompatible_iff
    {F F' : (ObjectProperty.FullSubcategory (IsPDivisibleGroup A.pi0 p))ᵒᵖ} (f : F ⟶ F') (x y) :
    (∃ t t', Quot.mk _ t = taggingClasses A G₀ F x ∧ Quot.mk _ t' = taggingClasses A G₀ F' y ∧
      Tagging.IsCompatible ((familyPoints A.pi0 p).map f.unop.hom.op) t t') ↔
    ∃ t t', Quot.mk _ t = x ∧ Quot.mk _ t' = y ∧
      Tagging.IsCompatible ((ordinaryPart A.pi0 p).map f).hom t t' := by
  have h := isCompatible_torsionTagging_iff (A := A) G₀.property.1
    ((ordinaryPartIso A.pi0 p).hom.naturality f)
  constructor
  · rintro ⟨t, t', ht, ht', hf⟩
    obtain ⟨s, rfl⟩ := (bijective_torsionTagging G₀.property.1
      ((ordinaryPart A.pi0 p).obj F).property.1 ((ordinaryPartIso A.pi0 p).app F)).2 t
    obtain ⟨s', rfl⟩ := (bijective_torsionTagging G₀.property.1
      ((ordinaryPart A.pi0 p).obj F').property.1 ((ordinaryPartIso A.pi0 p).app F')).2 t'
    exact ⟨s, s', (taggingClasses A G₀ F).injective ht, (taggingClasses A G₀ F').injective ht',
      (h s s').1 hf⟩
  · rintro ⟨s, s', rfl, rfl, hf⟩
    exact ⟨_, _, rfl, rfl, (h s s').2 hf⟩

/-- The ordinary deformation over `π₀A` of a deformation over `A`. -/
def ordinaryTagged : TaggedObject A ((ObjectProperty.ι (IsPDivisibleGroup A.pi0 p)).op ⋙
    familyPoints A.pi0 p) (torsionPresheaf p G₀.obj) ⥤ ClassicalDeformation p A G₀ where
  obj X := ⟨(ordinaryPart A.pi0 p).obj X.1, (taggingClasses A G₀ X.1).symm X.2⟩
  map f := ⟨(ordinaryPart A.pi0 p).map f.1, (exists_isCompatible_iff A G₀ f.1 _ _).1 (by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact f.2)⟩
  map_id _ := Subtype.ext ((ordinaryPart A.pi0 p).map_id _)
  map_comp _ _ := Subtype.ext ((ordinaryPart A.pi0 p).map_comp _ _)

/-- The functor has a section if this holds without taggings. -/
theorem hasZigzagSection_ordinaryTagged (h : HasZigzagSection (ordinaryPart A.pi0 p)) :
    HasZigzagSection (ordinaryTagged A G₀) := by
  refine HasZigzagSection.of_isPullback (U := TaggedObject.forget _ _ _)
    (U' := TaggedObject.forget _ _ _) (Iso.refl _) h ?_ ?_
  · intro X Y (f : X.1 ⟶ Y.1) g e
    have e' : (ordinaryPart A.pi0 p).map f = g.1 :=
      (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))
    have h := (exists_isCompatible_iff A G₀ f ((taggingClasses A G₀ X.1).symm X.2)
      ((taggingClasses A G₀ Y.1).symm Y.2)).2 (e' ▸ g.2)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact ⟨⟨f, h⟩, ⟨rfl, Subtype.ext e'⟩, fun k hk => Subtype.ext hk.1⟩
  · intro F Y (i : (ordinaryPart A.pi0 p).obj F ≅ Y.1)
    obtain ⟨t, ht⟩ := Quot.exists_rep Y.2
    obtain ⟨t', h⟩ := exists_isCompatible_of_iso ((ObjectProperty.ι _).mapIso i.symm) t
    let Z : TaggedObject A ((ObjectProperty.ι (IsPDivisibleGroup A.pi0 p)).op ⋙
      familyPoints A.pi0 p) (torsionPresheaf p G₀.obj) := ⟨F, taggingClasses A G₀ F (Quot.mk _ t')⟩
    let f : (ordinaryTagged A G₀).obj Z ⟶ Y := ⟨i.hom, t', t,
      ((taggingClasses A G₀ F).symm_apply_apply _).symm, ht, isCompatible_inv _ h⟩
    have : IsIso ((TaggedObject.forget _ _ _).map f) := i.isIso_hom
    have := isIso_of_reflects_iso f (TaggedObject.forget _ _ _)
    exact ⟨Z, Iso.refl _, asIso f, congrArg (· ≫ i.hom) ((ordinaryPart A.pi0 p).map_id F)⟩

variable {A G₀} in
/-- The ordinary deformation is an isomorphism if and only if the map is an equivalence. -/
theorem isIso_map_ordinaryTagged_iff {X Y} (f : X ⟶ Y) :
    IsIso ((ordinaryTagged A G₀).map f) ↔ pDivisibleGroupEquivalences A.pi0 p f.1 := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (isIso_map_ordinaryPart_iff A.pi0 p f.1)
  · exact inferInstanceAs (IsIso ((TaggedObject.forget _ _ _).map ((ordinaryTagged A G₀).map f)))
  · have : IsIso ((TaggedObject.forget _ _ _).map ((ordinaryTagged A G₀).map f)) := h
    exact isIso_of_reflects_iso _ (TaggedObject.forget _ _ _)

/-- **Over an ordinary adic ring the infinity-category of deformations is the category of ordinary
deformations.** -/
theorem isLocalization_ordinaryTagged (h : HasZigzagSection (ordinaryPart A.pi0 p)) :
    IsLocalization (nerveMap (ordinaryTagged A G₀))
      {e | (pDivisibleGroupEquivalences A.pi0 p).inverseImage (TaggedObject.forget _ _ _)
        (e : ComposableArrows _ 1).hom} :=
  (congrArg (IsLocalization _) (Set.ext fun _ => isIso_map_ordinaryTagged_iff _)).mp
    (hasZigzagSection_ordinaryTagged A G₀ h).isLocalization

end Group

end ComplementaryLemmas
