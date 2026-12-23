/-
The symmetric monoidal category of extended surfaces and linked bordisms.
-/
import Canon.Lemmas.Bordism.ExtendedTheory.SymmetricFunctor
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.DGGPR.LawsHold.UnionCongr
import Canon.Lemmas.FurtherNotions.CylinderAction.MovedLink
import Canon.Published2.ExtendedSurface.Monoidal
import Canon.Published2.LinkedBordism

/-!
# The category of linked bordisms

The extended surfaces and the classes of linked bordisms form a symmetric monoidal category: the
composition is gluing, the tensor product is the disjoint union.  The extended bordisms without
links are its morphisms with the empty link, and the associativity, unit and symmetry isomorphisms
are among them.

## Main definitions

* `Published2.LinkedBordism.category`, `monoidalCategory` and `symmetricCategory`.
* `Published2.LinkedBordism.Hom.mk W`: the class of the linked bordism `W`.

## Implementation notes

The structures are definitions and not instances, like those for extended bordisms without links.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ClosedOrientedManifold CategoryTheory MonoidalCategory Set
open Published2.ExtendedSurface (IsIsomorphism)

noncomputable section

namespace Published2.LinkedBordism

variable {R S T U S' T' U' : ExtendedSurface}

/-! ### Images of unions -/

/-- The image of a union of two images. -/
private theorem image_union_image {A B C D : Type*} {f : A → C} {g : B → C} {e : C → D} {f' : A → D}
    {g' : B → D} (hf : ∀ a, e (f a) = f' a) (hg : ∀ b, e (g b) = g' b) (K : Set A) (L : Set B) :
    e '' (f '' K ∪ g '' L) = f' '' K ∪ g' '' L := by
  simp only [image_union, image_image, hf, hg]

/-- The image of a disjoint union of two sets under a map that respects the two sides. -/
private theorem image_sumMap {A B A' B' : Type*} (f : A → B) (f' : A' → B') (K : Set A)
    (K' : Set A') : Sum.map f f' '' (Sum.inl '' K ∪ Sum.inr '' K') =
      Sum.inl '' (f '' K) ∪ Sum.inr '' (f' '' K') := by
  simp only [image_union, image_image, Sum.map_inl, Sum.map_inr]

/-- The image of a disjoint union of three sets under the change of brackets. -/
private theorem image_sumAssoc {A B C : Type*} (K : Set A) (K' : Set B) (K'' : Set C) :
    Equiv.sumAssoc A B C '' (Sum.inl '' (Sum.inl '' K ∪ Sum.inr '' K') ∪ Sum.inr '' K'') =
      Sum.inl '' K ∪ Sum.inr '' (Sum.inl '' K' ∪ Sum.inr '' K'') := by
  simp only [image_union, image_image, union_assoc]
  rfl

/-- The image of a disjoint union of two sets under the exchange of the two sides. -/
private theorem image_sumComm {A B : Type*} (K : Set A) (K' : Set B) :
    Equiv.sumComm A B '' (Sum.inl '' K ∪ Sum.inr '' K') = Sum.inl '' K' ∪ Sum.inr '' K := by
  rw [image_union, image_image, image_image, union_comm]
  rfl

/-- The image of a disjoint union of two sets under the removal of an empty right side. -/
private theorem image_sumEmpty {A B : Type*} [IsEmpty B] (K : Set A) (K' : Set B) :
    Equiv.sumEmpty A B '' (Sum.inl '' K ∪ Sum.inr '' K') = K := by
  rw [K'.eq_empty_of_isEmpty, image_empty, union_empty, image_image]
  exact image_id K

/-- The image of a disjoint union of two sets under the removal of an empty left side. -/
private theorem image_emptySum {A B : Type*} [IsEmpty B] (K : Set A) (K' : Set B) :
    Equiv.emptySum B A '' (Sum.inl '' K' ∪ Sum.inr '' K) = K := by
  rw [K'.eq_empty_of_isEmpty, image_empty, empty_union, image_image]
  exact image_id K

/-! ### Composites and disjoint unions up to equivalence -/

/-- The extended bordism of a composite is a gluing of the two extended bordisms. -/
theorem isGluing_toExtendedBordismB (W₁ : LinkedBordism S T) (W₂ : LinkedBordism T U) :
    W₁.toExtendedBordismB.IsGluing W₂.toExtendedBordismB (W₁.comp W₂).toExtendedBordismB
      (W₁.toBordismB.glueInl W₂.toBordismB) (W₁.toBordismB.glueInr W₂.toBordismB) :=
  ⟨isGluing_glue _ _, _, T.isIntersectionForm_intersectionForm, rfl⟩

/-- The morphism of extended surfaces of a composite is the composite. -/
theorem of_comp (W₁ : LinkedBordism S T) (W₂ : LinkedBordism T U) :
    ExtendedSurface.Hom.of (W₁.comp W₂).toExtendedBordismB =
      (ExtendedSurface.Hom.of W₁.toExtendedBordismB).comp (.of W₂.toExtendedBordismB) :=
  (isGluing_toExtendedBordismB W₁ W₂).of_comp_of.symm

/-- A linked bordism whose 3-manifold is a gluing of those of `W₁` and `W₂`, with the union of the
links, is equivalent to the composite of `W₁` and `W₂` if the weights agree. -/
theorem isEquivalent_of_isGluing {W₁ : LinkedBordism S T} {W₂ : LinkedBordism T U}
    {X : LinkedBordism S U} {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
    (h : BordismB.IsGluing W₁.toBordismB W₂.toBordismB X.toBordismB j₁ j₂)
    (hL : (X.link : Set X.toBordismB.carrier) =
      j₁ '' (W₁.link : Set W₁.toBordismB.carrier) ∪ j₂ '' (W₂.link : Set W₂.toBordismB.carrier))
    (hw : (W₁.comp W₂).weight = X.weight) : (W₁.comp W₂).IsEquivalent X := by
  obtain ⟨ψ, ⟨ho, hin, hout⟩, h₁, h₂⟩ :=
    (isGluing_glue W₁.toBordismB W₂.toBordismB).exists_isBordismEquiv h
  exact ⟨hw, ψ, ho, hin, hout, (image_union_image h₁ h₂ _ _).trans hL.symm⟩

/-- Equivalent linked bordisms give the same morphism of extended surfaces. -/
theorem IsEquivalent.of_eq {W W' : LinkedBordism S T} (h : W.IsEquivalent W') :
    ExtendedSurface.Hom.of W.toExtendedBordismB = .of W'.toExtendedBordismB := by
  obtain ⟨hw, ψ, ho, hin, hout, -⟩ := h
  exact ExtendedSurface.Hom.ext (BordismB.Hom.mk_eq_mk ⟨ψ, ho, hin, hout⟩) hw

/-- A linked bordism is equivalent to itself. -/
private theorem isEquivalent_self (W : LinkedBordism S T) : W.IsEquivalent W :=
  ⟨rfl, Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩, image_id _⟩

/-- The composite depends on the equivalence classes alone. -/
theorem IsEquivalent.comp_congr {W W₁ : LinkedBordism S T} {W' W₁' : LinkedBordism T U}
    (h : W.IsEquivalent W₁) (h' : W'.IsEquivalent W₁') :
    (W.comp W').IsEquivalent (W₁.comp W₁') := by
  have hw : (W.comp W').weight = (W₁.comp W₁').weight := congrArg ExtendedSurface.Hom.weight
    ((of_comp W W').trans ((congrArg₂ _ h.of_eq h'.of_eq).trans (of_comp W₁ W₁').symm))
  obtain ⟨-, ψ, ho, hin, hout, hL⟩ := h
  obtain ⟨-, ψ', ho', hin', hout', hL'⟩ := h'
  refine isEquivalent_of_isGluing (((isGluing_glue W₁.toBordismB W₁'.toBordismB).congr_left
    ⟨ho, hin, hout⟩).congr_right ⟨ho', hin', hout'⟩) ?_ hw
  exact congrArg₂ (· ∪ ·) ((congrArg _ hL.symm).trans (image_comp _ ψ _).symm)
    ((congrArg _ hL'.symm).trans (image_comp _ ψ' _).symm)

/-- The disjoint union depends on the equivalence classes alone. -/
theorem IsEquivalent.sum_congr {W W₁ : LinkedBordism S T} {W' W₁' : LinkedBordism S' T'}
    (h : W.IsEquivalent W₁) (h' : W'.IsEquivalent W₁') :
    (W.sum W').IsEquivalent (W₁.sum W₁') := by
  obtain ⟨hw, ψ, ho, hin, hout, hL⟩ := h
  obtain ⟨hw', ψ', ho', hin', hout', hL'⟩ := h'
  obtain ⟨h₁, h₂, h₃⟩ := DGGPR.isBordismEquiv_sumCongr ⟨ho, hin, hout⟩ ⟨ho', hin', hout'⟩
  exact ⟨congrArg₂ (· + ·) hw hw', _, h₁, h₂, h₃, (image_sumMap ψ ψ' _ _).trans
    (congrArg₂ (fun K K' => Sum.inl '' K ∪ Sum.inr '' K') hL hL')⟩

/-! ### Classes of linked bordisms -/

variable (S T) in
/-- The classes of linked bordisms from `S` to `T`. -/
def Hom : Type 1 :=
  Quot (IsEquivalent (M := S) (N := T))

namespace Hom

/-- The class of a linked bordism. -/
def mk (W : LinkedBordism S T) : Hom S T :=
  Quot.mk _ W

/-- Every class is the class of a linked bordism. -/
theorem exists_rep (f : Hom S T) : ∃ W, mk W = f :=
  Quot.exists_rep f

/-- Equivalent linked bordisms have one class. -/
theorem mk_eq_mk {W W' : LinkedBordism S T} (h : W.IsEquivalent W') : mk W = mk W' :=
  Quot.sound h

/-- The composite of two classes, by gluing. -/
def comp (f : Hom S T) (g : Hom T U) : Hom S U :=
  Quot.map₂ LinkedBordism.comp (fun W _ _ h => (isEquivalent_self W).comp_congr h)
    (fun _ _ W h => h.comp_congr (isEquivalent_self W)) f g

/-- The disjoint union of two classes. -/
def tensor (f : Hom S T) (g : Hom S' T') : Hom (S.sum S') (T.sum T') :=
  Quot.map₂ LinkedBordism.sum (fun W _ _ h => (isEquivalent_self W).sum_congr h)
    (fun _ _ W h => h.sum_congr (isEquivalent_self W)) f g

/-- A class of extended bordisms without links, with the empty link. -/
def ofExtended (f : Published2.ExtendedSurface.Hom S T) : Hom S T :=
  Quotient.lift (fun W : BordismB S.surface T.surface => mk ⟨⟨W, f.weight⟩, ∅⟩)
    (fun W W' (h : W.Equiv W') => by
      obtain ⟨ψ, ho, hin, hout⟩ := h
      exact mk_eq_mk ⟨rfl, ψ, ho, hin, hout, image_empty ψ⟩) f.bordism

/-- Composites of classes without links have no links. -/
theorem ofExtended_comp (f : Published2.ExtendedSurface.Hom S T)
    (g : Published2.ExtendedSurface.Hom T U) :
    ofExtended (f.comp g) = (ofExtended f).comp (ofExtended g) := by
  obtain ⟨f, m⟩ := f
  obtain ⟨g, n⟩ := g
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  refine (congrArg ofExtended (of_comp ⟨⟨W, m⟩, ∅⟩ ⟨⟨W', n⟩, ∅⟩).symm).trans
    (congrArg (fun L => mk ⟨_, L⟩) (Skein.FramedLink.ext ?_))
  exact ((congrArg₂ (· ∪ ·) (image_empty _) (image_empty _)).trans (union_empty _)).symm

/-- Disjoint unions of classes without links have no links. -/
theorem ofExtended_tensor (f : Published2.ExtendedSurface.Hom S T)
    (g : Published2.ExtendedSurface.Hom S' T') :
    ofExtended (f.tensor g) = (ofExtended f).tensor (ofExtended g) := by
  obtain ⟨f, m⟩ := f
  obtain ⟨g, n⟩ := g
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  refine congrArg (fun L => mk ⟨_, L⟩) (Skein.FramedLink.ext ?_)
  exact ((congrArg₂ (· ∪ ·) (image_empty _) (image_empty _)).trans (union_empty _)).symm

/-- The composition of classes is associative. -/
theorem comp_assoc (f : Hom R S) (g : Hom S T) (h : Hom T U) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₃, rfl⟩ := h.exists_rep
  have h₁ := isGluing_glue W₁.toBordismB W₂.toBordismB
  have h₂ := isGluing_glue W₂.toBordismB W₃.toBordismB
  have h₃ := isGluing_glue (W₁.comp W₂).toBordismB W₃.toBordismB
  refine (mk_eq_mk (isEquivalent_of_isGluing (W₁ := W₁) (W₂ := W₂.comp W₃)
    (X := (W₁.comp W₂).comp W₃) (h₁.assoc h₂ h₃) ?_ ?_)).symm
  · refine (congrArg (· ∪ _) (image_union_image (fun _ => rfl) (fun _ => rfl) _ _)).trans
      ((union_assoc _ _ _).trans (congrArg (_ ∪ ·) (image_union_image ?_ ?_ _ _).symm))
    · exact h₂.desc_left _ _
    · exact IsGluing.assocMap_right h₁ h₂ h₃
  · refine congrArg ExtendedSurface.Hom.weight ((of_comp W₁ (W₂.comp W₃)).trans
      (Eq.trans ?_ (of_comp (W₁.comp W₂) W₃).symm))
    rw [of_comp, of_comp]
    exact (ExtendedSurface.category.assoc (W := R) (X := S) (Y := T) (Z := U) _ _ _).symm

/-- The interchange law. -/
theorem tensor_comp_tensor (f : Hom S T) (g : Hom T U) (f' : Hom S' T') (g' : Hom T' U') :
    (f.tensor f').comp (g.tensor g') = (f.comp g).tensor (f'.comp g') := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₁', rfl⟩ := f'.exists_rep
  obtain ⟨W₂', rfl⟩ := g'.exists_rep
  refine mk_eq_mk (isEquivalent_of_isGluing (W₁ := W₁.sum W₁') (W₂ := W₂.sum W₂')
    (X := (W₁.comp W₂).sum (W₁'.comp W₂')) ((isGluing_glue W₁.toBordismB W₂.toBordismB).sum
      (isGluing_glue W₁'.toBordismB W₂'.toBordismB)) ?_ ?_)
  · refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (image_sumMap _ _ _ _) (image_sumMap _ _ _ _)).symm
    exact (congrArg₂ (· ∪ ·) (image_union _ _ _) (image_union _ _ _)).trans
      (union_union_union_comm _ _ _ _)
  · have h := (of_comp (W₁.sum W₁') (W₂.sum W₂')).trans
      (ExtendedSurface.tensor_comp_tensor (.of W₁.toExtendedBordismB) (.of W₂.toExtendedBordismB)
        (.of W₁'.toExtendedBordismB) (.of W₂'.toExtendedBordismB))
    rw [← of_comp, ← of_comp] at h
    exact congrArg ExtendedSurface.Hom.weight h

end Hom

/-! ### Naturality of mapping cylinders -/

section Natural

/-- **A mapping cylinder composed in front of a linked bordism** changes the parametrisation of its
incoming boundary. -/
theorem mk_mappingCylinder_comp {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : IsIsomorphism R S f.toHomeomorph) (W : LinkedBordism S T) :
    (Hom.mk (mappingCylinder f hf.preserves_coe)).comp (Hom.mk W) =
      Hom.mk ⟨⟨W.toBordismB.relabelIn f hf.preserves_coe, W.weight⟩, W.link⟩ := by
  obtain ⟨j₁, j₂, hj, hjL⟩ := FurtherNotions.CylinderAction.exists_isGluing_cylinder_keep W.toBordismB
    (FurtherNotions.CylinderAction.exists_forall_inCollar_notMem W.link)
  refine Hom.mk_eq_mk (isEquivalent_of_isGluing (W₁ := mappingCylinder f hf.preserves_coe) (W₂ := W)
    (X := ⟨⟨W.toBordismB.relabelIn f hf.preserves_coe, W.weight⟩, W.link⟩)
    (hj.relabelIn f hf.preserves_coe) ?_ ?_)
  · exact hjL.symm.trans ((empty_union _).symm.trans (congrArg (· ∪ _) (image_empty j₁).symm))
  · exact congrArg ExtendedSurface.Hom.weight
      ((of_comp (mappingCylinder f hf.preserves_coe) W).trans
        (ExtendedSurface.of_mappingCylinder_comp f hf (.of W.toExtendedBordismB)))

/-- **A mapping cylinder composed behind a linked bordism** changes the parametrisation of its
outgoing boundary. -/
theorem mk_comp_mk_mappingCylinder {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier}
    (hg : IsIsomorphism T U g.toHomeomorph) (W : LinkedBordism S T) :
    (Hom.mk W).comp (Hom.mk (mappingCylinder g hg.preserves_coe)) =
      Hom.mk (W.reparamOut g hg.preserves_coe) := by
  obtain ⟨ε, hε, h⟩ := FurtherNotions.CylinderAction.exists_forall_outCollar_notMem W.link
  obtain ⟨j₁, j₂, hj, hjL⟩ := exists_isGluing_cylinder_of_product
    (W.toBordismB.relabelOut g hg.preserves_coe) (L := (W.link : Set W.toBordismB.carrier)) (C := ∅)
    ⟨ε, hε, fun q hq => iff_of_false (h (q.1, g.symm q.2) hq) id⟩
  refine Hom.mk_eq_mk (isEquivalent_of_isGluing (W₁ := W) (W₂ := mappingCylinder g hg.preserves_coe)
    (X := W.reparamOut g hg.preserves_coe) (IsGluing.relabelOut_left_iff g hg.preserves_coe |>.1 hj)
    ?_ ?_)
  · refine hjL.symm.trans (congrArg (j₁ '' (W.link : Set W.toBordismB.carrier) ∪ ·) ?_)
    exact congrArg (j₂ '' ·) (eq_empty_of_forall_notMem fun _ h => h)
  · exact congrArg ExtendedSurface.Hom.weight
      ((of_comp W (mappingCylinder g hg.preserves_coe)).trans
        (ExtendedSurface.comp_of_mappingCylinder (.of W.toExtendedBordismB) g hg))

/-- **Naturality of mapping cylinders.**  A diffeomorphism from `W` onto `W'` which carries the link
to the link, and the collars to the collars through the diffeomorphisms `f` and `g` of the ends,
gives a commutative square. -/
theorem mk_comp_mappingCylinder {W : LinkedBordism S T} {W' : LinkedBordism S' T'}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (hf : IsIsomorphism S S' f.toHomeomorph)
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    (hg : IsIsomorphism T T' g.toHomeomorph)
    (ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier)
    (hψ : W.toBordismB.orientation.Preserves W'.toBordismB.orientation ψ)
    (hin : ∀ p, ψ (W.toBordismB.inCollar p) = W'.toBordismB.inCollar (p.1, f p.2))
    (hout : ∀ p, ψ (W.toBordismB.outCollar (p.1, g.symm p.2)) = W'.toBordismB.outCollar p)
    (hw : W.weight = W'.weight)
    (hL : ψ '' (W.link : Set W.toBordismB.carrier) = W'.link) :
    (Hom.mk W).comp (Hom.mk (mappingCylinder g hg.preserves_coe)) =
      (Hom.mk (mappingCylinder f hf.preserves_coe)).comp (Hom.mk W') := by
  rw [mk_comp_mk_mappingCylinder hg, mk_mappingCylinder_comp hf]
  exact Hom.mk_eq_mk
    ⟨hw, ψ, hψ, ⟨1, one_pos, fun p _ => hin p⟩, ⟨1, one_pos, fun p _ => hout p⟩, hL⟩

/-- The associativity isomorphisms are natural. -/
theorem tensor_comp_assocHom (f : Hom S S') (g : Hom T T') (h : Hom U U') :
    ((f.tensor g).tensor h).comp (.ofExtended (ExtendedSurface.assocHom S' T' U')) =
      (Hom.ofExtended (ExtendedSurface.assocHom S T U)).comp (f.tensor (g.tensor h)) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  obtain ⟨W'', rfl⟩ := h.exists_rep
  refine mk_comp_mappingCylinder (W := (W.sum W').sum W'') (W' := W.sum (W'.sum W''))
    (ExtendedSurface.isIsomorphism_sumAssoc S T U) (ExtendedSurface.isIsomorphism_sumAssoc S' T' U')
    (Diffeomorph.sumAssoc (𝓡∂ (2 + 1)) W.toBordismB.carrier ∞ W'.toBordismB.carrier
      W''.toBordismB.carrier) (Manifold.Orientation.preserves_sumAssoc _ _ _) ?_ ?_
    (add_assoc _ _ _) (image_sumAssoc _ _ _)
  · rintro ⟨t, (x | x) | x⟩ <;> rfl
  · rintro ⟨t, y | y | y⟩ <;> rfl

/-- The exchange of the two sides of a disjoint union is natural. -/
theorem tensor_comp_commHom (f : Hom S T) (g : Hom S' T') :
    (f.tensor g).comp (.ofExtended (ExtendedSurface.commHom T T')) =
      (Hom.ofExtended (ExtendedSurface.commHom S S')).comp (g.tensor f) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  refine mk_comp_mappingCylinder (W := W.sum W') (W' := W'.sum W)
    (ExtendedSurface.isIsomorphism_sumComm S S') (ExtendedSurface.isIsomorphism_sumComm T T')
    (Diffeomorph.sumComm (𝓡∂ (2 + 1)) W.toBordismB.carrier ∞ W'.toBordismB.carrier)
    (Manifold.Orientation.preserves_sumSwap _ _) ?_ ?_ (add_comm _ _) (image_sumComm _ _)
  · rintro ⟨t, x | x⟩ <;> rfl
  · rintro ⟨t, y | y⟩ <;> rfl

/-- The right unit isomorphisms are natural. -/
theorem tensor_comp_sumEmptyHom (f : Hom S T) :
    (f.tensor (.ofExtended (ExtendedSurface.idHom ExtendedSurface.empty))).comp
        (.ofExtended (ExtendedSurface.sumEmptyHom T)) =
      (Hom.ofExtended (ExtendedSurface.sumEmptyHom S)).comp f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  let E : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty :=
    ⟨.cylinder _ ExtendedSurface.empty.isLagrangian ExtendedSurface.empty.isLagrangian, ∅⟩
  have : IsEmpty E.toBordismB.carrier := isEmpty_cylinder_empty 2
  refine mk_comp_mappingCylinder (W := W.sum E) (W' := W) (ExtendedSurface.isIsomorphism_sumEmpty S)
    (ExtendedSurface.isIsomorphism_sumEmpty T)
    (Diffeomorph.sumEmpty (𝓡∂ (2 + 1)) W.toBordismB.carrier ∞)
    (Manifold.Orientation.preserves_sumEmpty _ _) ?_ (fun _ => rfl) (add_zero _)
    (image_sumEmpty _ _)
  rintro ⟨t, x | x⟩
  · rfl
  · exact isEmptyElim x

/-- The left unit isomorphisms are natural. -/
theorem tensor_comp_emptySumHom (f : Hom S T) :
    ((Hom.ofExtended (ExtendedSurface.idHom ExtendedSurface.empty)).tensor f).comp
        (.ofExtended (ExtendedSurface.emptySumHom T)) =
      (Hom.ofExtended (ExtendedSurface.emptySumHom S)).comp f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  let E : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty :=
    ⟨.cylinder _ ExtendedSurface.empty.isLagrangian ExtendedSurface.empty.isLagrangian, ∅⟩
  have : IsEmpty E.toBordismB.carrier := isEmpty_cylinder_empty 2
  refine mk_comp_mappingCylinder (W := E.sum W) (W' := W) (ExtendedSurface.isIsomorphism_emptySum S)
    (ExtendedSurface.isIsomorphism_emptySum T)
    (Diffeomorph.emptySum (𝓡∂ (2 + 1)) W.toBordismB.carrier E.toBordismB.carrier ∞)
    (Manifold.Orientation.preserves_emptySum _ _) ?_ (fun _ => rfl) (zero_add _)
    (image_emptySum _ _)
  rintro ⟨t, x | x⟩
  · exact isEmptyElim x
  · rfl

end Natural

/-! ### The symmetric monoidal category -/

/-- The class of the cylinder is that of the mapping cylinder of the identity. -/
theorem ofExtended_idHom (S : ExtendedSurface) :
    Hom.ofExtended (ExtendedSurface.idHom S) =
      .mk (mappingCylinder (M := S) (N := S) (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
        (ExtendedSurface.isIsomorphism_refl S).preserves_coe) :=
  (congrArg Hom.ofExtended (ExtendedSurface.of_mappingCylinder_refl S)).symm

/-- The **category of linked bordisms**: the objects are the extended surfaces, the morphisms are
the classes of linked bordisms, which are composed by gluing; the identity is the class of the
cylinder with the weight zero and the empty link. -/
@[instance_reducible]
def category : Category ExtendedSurface where
  Hom := Hom
  id S := .ofExtended (ExtendedSurface.idHom S)
  comp := Hom.comp
  id_comp f := by
    obtain ⟨W, rfl⟩ := f.exists_rep
    rw [ofExtended_idHom]
    exact mk_mappingCylinder_comp (ExtendedSurface.isIsomorphism_refl _) W
  comp_id f := by
    obtain ⟨W, rfl⟩ := f.exists_rep
    rw [ofExtended_idHom]
    exact mk_comp_mk_mappingCylinder (ExtendedSurface.isIsomorphism_refl _) W
  assoc := Hom.comp_assoc

attribute [local instance] category

/-- An isomorphism in the category of extended bordisms without links, with empty links. -/
def isoOfExtended (e : @Iso ExtendedSurface ExtendedSurface.category S T) : S ≅ T where
  hom := Hom.ofExtended (@Iso.hom _ ExtendedSurface.category _ _ e)
  inv := Hom.ofExtended (@Iso.inv _ ExtendedSurface.category _ _ e)
  hom_inv_id := (Hom.ofExtended_comp _ _).symm.trans
    (congrArg Hom.ofExtended (@Iso.hom_inv_id _ ExtendedSurface.category _ _ e))
  inv_hom_id := (Hom.ofExtended_comp _ _).symm.trans
    (congrArg Hom.ofExtended (@Iso.inv_hom_id _ ExtendedSurface.category _ _ e))

/-- The disjoint union of two identities is an identity. -/
theorem id_tensor_id (S T : ExtendedSurface) :
    Hom.tensor (𝟙 S) (𝟙 T) = 𝟙 (S.sum T) :=
  (Hom.ofExtended_tensor _ _).symm.trans
    (congrArg Hom.ofExtended (ExtendedSurface.idHom_tensor_idHom S T))

/-- The **monoidal structure of the category of linked bordisms**: the disjoint union of extended
surfaces, with the direct sum of the Lagrangian subspaces, and of linked bordisms, with the sum of
the weights and the union of the links.  The associativity and unit isomorphisms are the mapping
cylinders of the canonical diffeomorphisms of disjoint unions. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory ExtendedSurface where
  tensorObj S T := S.sum T
  whiskerLeft S _ _ f := Hom.tensor (𝟙 S) f
  whiskerRight f S := Hom.tensor f (𝟙 S)
  tensorHom f g := Hom.tensor f g
  tensorUnit := ExtendedSurface.empty
  associator S T U := isoOfExtended (ExtendedSurface.isoOfDiffeo
    (sumAssoc S.surface T.surface U.surface) (ExtendedSurface.isIsomorphism_sumAssoc S T U))
  leftUnitor S := isoOfExtended (ExtendedSurface.isoOfDiffeo (emptySum S.surface)
    (ExtendedSurface.isIsomorphism_emptySum S))
  rightUnitor S := isoOfExtended (ExtendedSurface.isoOfDiffeo (sumEmpty S.surface)
    (ExtendedSurface.isIsomorphism_sumEmpty S))
  tensorHom_def {_ T S' _} f g := ((Hom.tensor_comp_tensor f (𝟙 T) (𝟙 S') g).trans
    (congrArg₂ Hom.tensor (Category.comp_id f) (Category.id_comp g))).symm
  id_tensorHom_id := id_tensor_id
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Hom.tensor_comp_tensor f₁ g₁ f₂ g₂
  whiskerLeft_id := id_tensor_id
  id_whiskerRight := id_tensor_id
  associator_naturality := tensor_comp_assocHom
  leftUnitor_naturality := tensor_comp_emptySumHom
  rightUnitor_naturality := tensor_comp_sumEmptyHom
  pentagon R S T U := by
    have h := congrArg Hom.ofExtended (ExtendedSurface.pentagon R S T U)
    simp only [Hom.ofExtended_comp, Hom.ofExtended_tensor] at h
    exact h
  triangle S T := by
    have h := congrArg Hom.ofExtended (ExtendedSurface.triangle S T)
    simp only [Hom.ofExtended_comp, Hom.ofExtended_tensor] at h
    exact h

attribute [local instance] monoidalCategory

/-- The **symmetry of the category of linked bordisms**: the exchange of the two sides of a disjoint
union. -/
@[instance_reducible]
def symmetricCategory : SymmetricCategory ExtendedSurface where
  braiding S T := isoOfExtended (ExtendedSurface.isoOfDiffeo (S := S.sum T) (T := T.sum S)
    (sumComm S.surface T.surface) (ExtendedSurface.isIsomorphism_sumComm S T))
  braiding_naturality_right S _ _ f := tensor_comp_commHom (𝟙 S) f
  braiding_naturality_left f S := tensor_comp_commHom f (𝟙 S)
  hexagon_forward S T U := by
    have h := congrArg Hom.ofExtended (ExtendedSurface.hexagon_forward S T U)
    simp only [Hom.ofExtended_comp, Hom.ofExtended_tensor] at h
    exact h
  hexagon_reverse S T U := by
    have h := congrArg Hom.ofExtended (ExtendedSurface.hexagon_reverse S T U)
    simp only [Hom.ofExtended_comp, Hom.ofExtended_tensor] at h
    exact h
  symmetry S T := (Hom.ofExtended_comp _ _).symm.trans
    (congrArg Hom.ofExtended (ExtendedSurface.commHom_comp_commHom S T))

end Published2.LinkedBordism

end
