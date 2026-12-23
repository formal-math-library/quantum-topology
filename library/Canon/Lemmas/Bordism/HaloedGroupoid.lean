import Canon.Lemmas.Bordism.HaloedIsomorphism
import Canon.Lemmas.Bordism.IsoCategory

/-!
# The symmetric monoidal groupoid of haloed manifolds

## Main definitions

* `objectGroupoid`: haloed manifolds and their isomorphisms, with disjoint unions.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace AdditionalLemmas

section

variable {C : Type*} [Category* C] [HasBinaryCoproducts C]

/-- The associator on the first summand. -/
theorem inl_inl_associator (A B D : C) :
    ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.inl) ≫ (coprod.associator A B D).hom = coprod.inl := by
  simp [coprod.inl_desc]

/-- The associator on the second summand. -/
theorem inr_inl_associator (A B D : C) :
    ((coprod.inr : B ⟶ A ⨿ B) ≫ coprod.inl) ≫ (coprod.associator A B D).hom =
      coprod.inl ≫ coprod.inr := by
  simp [coprod.inl_desc, coprod.inr_desc]

/-- The associator on the third summand. -/
theorem inr_associator (A B D : C) :
    (coprod.inr : D ⟶ (A ⨿ B) ⨿ D) ≫ (coprod.associator A B D).hom = coprod.inr ≫ coprod.inr :=
  coprod.inr_desc _ _

end

open Set Topology Manifold Module SmoothManifoldCat
open scoped ContDiff

namespace HaloCat

variable {n : ℕ}

/-- The disjoint union is the coproduct. -/
def sumIso (A B : HaloCat n) : sum A B ≅ A ⨿ B :=
  (isColimitSum A B).coconePointUniqueUpToIso (colimit.isColimit _)

/-- The first summand of the coproduct. -/
theorem inl_sumIso (A B : HaloCat n) : inl A B ≫ (sumIso A B).hom = coprod.inl :=
  (isColimitSum A B).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨.left⟩

/-- The second summand of the coproduct. -/
theorem inr_sumIso (A B : HaloCat n) : inr A B ≫ (sumIso A B).hom = coprod.inr :=
  (isColimitSum A B).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨.right⟩

/-- The inclusion of the first summand, as a map of manifolds. -/
def inlBase (A B : HaloCat n) : A.X.M → (A ⨿ B).X.M := base coprod.inl

/-- The inclusion of the second summand, as a map of manifolds. -/
def inrBase (A B : HaloCat n) : B.X.M → (A ⨿ B).X.M := base coprod.inr

/-- The first summand of the coproduct, from that of the disjoint union. -/
theorem inlBase_eq (A B : HaloCat n) :
    inlBase A B = baseDiffeo (sumIso A B) ∘ (openObj A).inl (openObj B) := by
  rw [inlBase, ← inl_sumIso, base_comp]
  rfl

/-- The second summand of the coproduct, from that of the disjoint union. -/
theorem inrBase_eq (A B : HaloCat n) :
    inrBase A B = baseDiffeo (sumIso A B) ∘ (openObj A).inr (openObj B) := by
  rw [inrBase, ← inr_sumIso, base_comp]
  rfl

/-- The inclusion of the first summand is injective. -/
theorem injective_inlBase (A B : HaloCat n) : Function.Injective (inlBase A B) :=
  (inlBase_eq A B).symm ▸
    (baseDiffeo (sumIso A B)).injective.comp ((openObj A).isOpenEmbedding_inl _).injective

/-- The inclusion of the second summand is injective. -/
theorem injective_inrBase (A B : HaloCat n) : Function.Injective (inrBase A B) :=
  (inrBase_eq A B).symm ▸
    (baseDiffeo (sumIso A B)).injective.comp ((openObj A).isOpenEmbedding_inr _).injective

/-- Bijections keep complementary images. -/
theorem isCompl_range_comp {α β γ δ : Type*} {i : α → γ} {j : β → γ}
    (h : IsCompl (range i) (range j)) (e : γ ≃ δ) : IsCompl (range (e ∘ i)) (range (e ∘ j)) := by
  rw [Set.range_comp, Set.range_comp, ← eq_compl_iff_isCompl, ← image_compl_eq e.bijective,
    h.symm.compl_eq]

/-- An injective local diffeomorphism followed by an isomorphism is a smooth embedding. -/
theorem isSmoothEmbedding_base {A B C : HaloCat n} {i : A.X.M → C.X.M} (e : C ≅ B)
    (hi : IsLocalDiffeomorph A.X.I C.X.I ∞ i) (hi' : Function.Injective i) :
    IsSmoothEmbedding A.X.I B.X.I ∞ (baseDiffeo e ∘ i) :=
  isSmoothEmbedding_of_isLocalDiffeomorph (A.finrank_eq.trans B.finrank_eq.symm)
    (fun x => (hi x).comp B.X.I B.X.M ((baseDiffeo e).isLocalDiffeomorph _))
    ((baseDiffeo e).injective.comp hi') A.boundaryless.isInteriorPoint'
    fun _ => B.boundaryless.isInteriorPoint' _

/-- The inclusion of the first summand and its halations. -/
def inlRep (A B : HaloCat n) : A.halo.Hom (A ⨿ B).halo (inlBase A B) :=
  (exists_represents rfl (injective_inlBase A B)).choose

/-- The inclusion of the second summand and its halations. -/
def inrRep (A B : HaloCat n) : B.halo.Hom (A ⨿ B).halo (inrBase A B) :=
  (exists_represents rfl (injective_inrBase A B)).choose

/-- `inlRep` represents the inclusion of the first summand. -/
theorem represents_inlRep (A B : HaloCat n) : Represents (inlRep A B) coprod.inl :=
  (exists_represents rfl (injective_inlBase A B)).choose_spec.2

/-- `inrRep` represents the inclusion of the second summand. -/
theorem represents_inrRep (A B : HaloCat n) : Represents (inrRep A B) coprod.inr :=
  (exists_represents rfl (injective_inrBase A B)).choose_spec.2

/-- The coproduct of haloed manifolds is their disjoint union. -/
theorem isDisjointUnion_coprod (A B : HaloCat n) :
    IsSmoothEmbedding A.X.I (A ⨿ B).X.I ∞ (inlBase A B) ∧
      IsSmoothEmbedding B.X.I (A ⨿ B).X.I ∞ (inrBase A B) ∧
      IsCompl (range (inlBase A B)) (range (inrBase A B)) ∧
      (inlRep A B).PreservesCoorientation ∧ (inrRep A B).PreservesCoorientation := by
  refine ⟨?_, ?_, ?_, (exists_represents rfl (injective_inlBase A B)).choose_spec.1,
    (exists_represents rfl (injective_inrBase A B)).choose_spec.1⟩
  · exact (inlBase_eq A B).symm ▸ isSmoothEmbedding_base _
      ((openObj A).isLocalDiffeomorph_inl (openObj B)) ((openObj A).isOpenEmbedding_inl _).injective
  · exact (inrBase_eq A B).symm ▸ isSmoothEmbedding_base _
      ((openObj A).isLocalDiffeomorph_inr (openObj B)) ((openObj A).isOpenEmbedding_inr _).injective
  · have h := isCompl_range_comp ((openObj A).isCompl_range (openObj B))
      (baseDiffeo (sumIso A B)).toEquiv
    exact (inlBase_eq A B).symm ▸ (inrBase_eq A B).symm ▸ h

/-- The disjoint union of two isomorphisms, on representatives. -/
theorem exists_tensorHom {A A' B B' : HaloCat n} (f : A ≅ A') (g : B ≅ B') :
    ∃ (p : HaloedObject.HaloDiffeo A A') (q : HaloedObject.HaloDiffeo B B')
      (r : HaloedObject.HaloDiffeo (A ⨿ B : HaloCat n) (A' ⨿ B' : HaloCat n)),
      homOf p = f.hom ∧ homOf q = g.hom ∧ homOf r = coprod.map f.hom g.hom ∧
      (inlRep A B).Commutes r.hom p.hom (inlRep A' B') ∧
      (inrRep A B).Commutes r.hom q.hom (inrRep A' B') := by
  obtain ⟨p, hp⟩ := exists_homOf_eq f
  obtain ⟨q, hq⟩ := exists_homOf_eq g
  obtain ⟨r, hr⟩ := exists_homOf_eq (coprod.mapIso f g)
  refine ⟨p, q, r, hp, hq, hr, ?_, ?_⟩
  · exact (represents_inlRep A B).commutes (hr ▸ represents_homOf r) (hp ▸ represents_homOf p)
      (represents_inlRep A' B') (coprod.inl_map _ _)
  · exact (represents_inrRep A B).commutes (hr ▸ represents_homOf r) (hq ▸ represents_homOf q)
      (represents_inrRep A' B') (coprod.inr_map _ _)

/-- The associator of disjoint unions, on representatives. -/
theorem exists_associator (A B C : HaloCat n) :
    ∃ (r : HaloedObject.HaloDiffeo ((A ⨿ B) ⨿ C : HaloCat n) (A ⨿ (B ⨿ C) : HaloCat n))
      (a : A.halo.Hom ((A ⨿ B) ⨿ C).halo (inlBase (A ⨿ B) C ∘ inlBase A B))
      (b : B.halo.Hom ((A ⨿ B) ⨿ C).halo (inlBase (A ⨿ B) C ∘ inrBase A B))
      (b' : B.halo.Hom (A ⨿ (B ⨿ C)).halo (inrBase A (B ⨿ C) ∘ inlBase B C)),
      homOf r = (coprod.associator A B C).hom ∧ (inlRep A B).IsComp (inlRep (A ⨿ B) C) a ∧
      (inrRep A B).IsComp (inlRep (A ⨿ B) C) b ∧ (inlRep B C).IsComp (inrRep A (B ⨿ C)) b' ∧
      a.IsComp r.hom (inlRep A (B ⨿ C)) ∧ b.IsComp r.hom b' ∧
      (inrRep (A ⨿ B) C).Commutes r.hom (inrRep B C) (inrRep A (B ⨿ C)) := by
  obtain ⟨r, hr⟩ := exists_homOf_eq (coprod.associator A B C)
  obtain ⟨a, -, ha⟩ := exists_represents (base_comp coprod.inl coprod.inl)
    ((injective_inlBase (A ⨿ B) C).comp (injective_inlBase A B))
  obtain ⟨b, -, hb⟩ := exists_represents (base_comp coprod.inr coprod.inl)
    ((injective_inlBase (A ⨿ B) C).comp (injective_inrBase A B))
  obtain ⟨b', -, hb'⟩ := exists_represents (base_comp coprod.inl coprod.inr)
    ((injective_inrBase A (B ⨿ C)).comp (injective_inlBase B C))
  have hr' := hr ▸ represents_homOf r
  exact ⟨r, a, b, b', hr, (represents_inlRep A B).isComp (represents_inlRep _ _) ha rfl,
    (represents_inrRep A B).isComp (represents_inlRep _ _) hb rfl,
    (represents_inlRep B C).isComp (represents_inrRep _ _) hb' rfl,
    ha.isComp hr' (represents_inlRep _ _) (inl_inl_associator A B C),
    hb.isComp hr' hb' (inr_inl_associator A B C), (represents_inrRep _ C).commutes hr'
      (represents_inrRep _ _) (represents_inrRep _ _) (inr_associator A B C)⟩

/-- The left unitor of disjoint unions, on representatives. -/
theorem exists_leftUnitor (A : HaloCat n) :
    ∃ r : HaloedObject.HaloDiffeo ((⊥_ (HaloCat n)) ⨿ A : HaloCat n) A,
      homOf r = (coprod.leftUnitor A).hom ∧
      (inrRep (⊥_ (HaloCat n)) A).IsComp r.hom (HaloPair.Hom.refl A.halo) := by
  obtain ⟨r, hr⟩ := exists_homOf_eq (coprod.leftUnitor A)
  exact ⟨r, hr, (represents_inrRep _ A).isComp (hr ▸ represents_homOf r) (represents_refl A)
    (coprod.inr_desc _ _)⟩

/-- The right unitor of disjoint unions, on representatives. -/
theorem exists_rightUnitor (A : HaloCat n) :
    ∃ r : HaloedObject.HaloDiffeo (A ⨿ ⊥_ (HaloCat n) : HaloCat n) A,
      homOf r = (coprod.rightUnitor A).hom ∧
      (inlRep A (⊥_ (HaloCat n))).IsComp r.hom (HaloPair.Hom.refl A.halo) := by
  obtain ⟨r, hr⟩ := exists_homOf_eq (coprod.rightUnitor A)
  exact ⟨r, hr, (represents_inlRep A _).isComp (hr ▸ represents_homOf r) (represents_refl A)
    (coprod.inl_desc _ _)⟩

/-- The braiding of disjoint unions, on representatives. -/
theorem exists_braiding (A B : HaloCat n) :
    ∃ r : HaloedObject.HaloDiffeo (A ⨿ B : HaloCat n) (B ⨿ A : HaloCat n),
      homOf r = (coprod.braiding A B).hom ∧ (inlRep A B).IsComp r.hom (inrRep B A) ∧
      (inrRep A B).IsComp r.hom (inlRep B A) := by
  obtain ⟨r, hr⟩ := exists_homOf_eq (coprod.braiding A B)
  have hr' := hr ▸ represents_homOf r
  exact ⟨r, hr, (represents_inlRep A B).isComp hr' (represents_inrRep B A) (coprod.inl_desc _ _),
    (represents_inrRep A B).isComp hr' (represents_inlRep B A) (coprod.inr_desc _ _)⟩

instance isIso_isoCat {C : Type*} [Category* C] {A B : IsoCat C} (f : A ⟶ B) : IsIso f :=
  ⟨Iso.symm (C := C) f, Iso.self_symm_id (C := C) f, Iso.symm_self_id (C := C) f⟩

end HaloCat

open HaloCat

attribute [local instance] monoidalOfHasFiniteCoproducts symmetricOfHasFiniteCoproducts

/-- The symmetric monoidal groupoid of haloed manifolds. -/
def objectGroupoid (n : ℕ) : HaloedBordism.ObjectGroupoid n where
  category₀ := inferInstanceAs (Category (IsoCat (HaloCat n)))
  monoidal₀ := inferInstanceAs (MonoidalCategory (IsoCat (HaloCat n)))
  symmetric₀ := inferInstanceAs (SymmetricCategory (IsoCat (HaloCat n)))
  hom₀ {A B} := isoEquiv A B
  inl := inlBase
  inr := inrBase
  inlHom := inlRep
  inrHom := inrRep
  isIso f := isIso_isoCat (C := HaloCat n) f
  hom₀_id A := isoEquiv_eq ((represents_homOf (HaloedObject.HaloDiffeo.refl A)).eq
    (represents_refl A))
  hom₀_comp f g := by
    obtain ⟨p, hp⟩ := exists_homOf_eq f
    obtain ⟨q, hq⟩ := exists_homOf_eq g
    obtain ⟨r, hr⟩ := exists_homOf_eq (f ≪≫ g)
    exact ⟨p, q, r, isoEquiv_eq hp, isoEquiv_eq hq, isoEquiv_eq hr,
      homOf_comp_eq_iff.1 (by rw [hp, hq, hr]; rfl)⟩
  isEmpty_tensorUnit := ⟨fun x => Empty.elim (base (initial.to (HaloCat.empty n)) x)⟩
  isDisjointUnion_tensorObj := isDisjointUnion_coprod
  tensorHom₀ f g := by
    obtain ⟨p, q, r, hp, hq, hr, h⟩ := exists_tensorHom f g
    exact ⟨p, q, r, isoEquiv_eq hp, isoEquiv_eq hq, isoEquiv_eq hr, h⟩
  associator₀ A B C := by
    obtain ⟨r, a, b, b', hr, h⟩ := exists_associator A B C
    exact ⟨r, a, b, b', isoEquiv_eq hr, h⟩
  leftUnitor₀ A := (exists_leftUnitor A).imp fun _ => .imp_left isoEquiv_eq
  rightUnitor₀ A := (exists_rightUnitor A).imp fun _ => .imp_left isoEquiv_eq
  braiding₀ A B := (exists_braiding A B).imp fun _ => .imp_left isoEquiv_eq

end AdditionalLemmas
