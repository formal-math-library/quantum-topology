import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate
import Canon.HigherFusion.FusionTwo.Classification.Spec.Sanity
import Canon.Lemmas.HigherCat.Equivariant
import Canon.TensorCat.SuperVec.Sanity
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.HigherFusion.FusionTwo.PathObject
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.VecG.PushforwardComp
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.ShortProofs.HigherFusion.CentralObject
import Canon.Lemmas.ShortProofs.HigherFusion.CompatibleIso
import Canon.Lemmas.ShortProofs.HigherFusion.IsoCells
import Canon.Lemmas.ShortProofs.HigherFusion.SuperComponent
import Canon.Lemmas.ShortProofs.HigherFusion.ToricCell
import Canon.Lemmas.ShortProofs.HigherFusion.UnbraidedExchange
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Tests for nondegenerate braided fusion categories over super vector spaces

* Super vector spaces with the identity are an example, as is their product with the toric
  code, in which not every object is transparent.
* They are slightly degenerate: the only simple transparent objects are the unit and the image
  of the odd line, which squares to the unit.
* No category with trivial Müger centre is one: the image of the odd line is transparent and is
  not a sum of units; the whole image of the identification is transparent.
* In characteristic two the parity fixes every object.
* Outside characteristic two the parity fixes no object: it acts on every one by a non-trivial
  loop.  On super vector spaces this loop is the
  translate of the degenerate edge in `BMF1C^ndeg(sVect)`; an equivalence preserves the image of
  the odd line.
* Naturally isomorphic equivalences are identified in every groupoid, so their edges are
  homotopic in `BMF1C^ndeg(sVect)`.
* The groupoid presented by `BMF1C^ndeg(sVect)` is that of equivalences up to compatible
  monoidal isomorphism, in which every equivalence is invertible.
* Adding the natural isomorphisms as cells does not change the space, up to weak equivalence.
* The generator of `Bℤ/2` moves the constant edge at every point, outside characteristic two.
* At super vector spaces all loops, that of the parity too, become trivial and cells are unique;
  on their product with the three fermion category the rotation of the fermions is a loop that
  stays non-trivial.
* A monoidal equivalence of the product with the toric code, compatible with the identifications,
  need not give a morphism: exchanging `e` and `em` does not respect the braidings.
* The categories with essentially surjective identification form a union of components of
  `BMF1C^ndeg(sVect)`, whose classifying space is contractible: no homotopy group there.
* Compatibilities respect tensor products, so out of an object whose identification is
  essentially surjective equivalences are isomorphic compatibly; on the toric code there is a
  non-trivial cell from the identity to itself.
* The components of `BMF1C^ndeg(sVect)` are the classes under compatible equivalence, at least
  two outside characteristic two.
-/

namespace HigherFusion.SVectNondegenerateSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Simplicial Opposite

universe u

variable (k : Type 1) [Field k]

/-- Super vector spaces, identified with their own Müger centre. -/
noncomputable def superObj : SVectNondegenerate k where
  carrier := (SuperVec k).1
  isFusion := SuperVec.isFusion k
  embedding := 𝟭 _
  embedding_linear := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  essImage_embedding := by
    rw [SuperVecSanity.mugerCenter_eq_top]
    ext X
    exact ⟨fun _ => trivial, fun _ => ⟨X, ⟨Iso.refl X⟩⟩⟩

/-- The product of super vector spaces and the toric code, identified by the first factor. -/
noncomputable def toricObj (h2 : (2 : k) ≠ 0) : SVectNondegenerate k where
  carrier := VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecToricCocycle k))
  isFusion := VecG.isFusion
  embedding := VecG.pushforward (VecG.sVecToSVecToric k).toCocycleHom
  braided := VecG.pushforward_braided _
  embedding_linear := ⟨VecG.pushforward_additive .., VecG.pushforward_linear ..,
    VecG.pushforward_sVecToSVecToric_full k, VecG.pushforward_faithful ..⟩
  essImage_embedding := VecG.essImage_sVecToSVecToric k h2

theorem toricObj_not_transparent (h2 : (2 : k) ≠ 0) :
    ∃ X : (toricObj k h2).carrier, ¬ mugerCenter (toricObj k h2).carrier X :=
  ⟨_, VecG.not_mugerCenter_sVecToric_single k h2⟩

theorem twist_superObj_ne (h2 : (2 : k) ≠ 0) :
    SVectNondegenerate.twist (superObj k) ≠ 𝟙 (superObj k) := by
  intro h
  refine ParitySanity.parity_ne_id k h2
    ((SVectNondegenerate.twist_app (superObj k) _).symm.trans ?_)
  exact eq_of_heq (congr_arg_heq (fun f : superObj k ⟶ superObj k =>
    f.iso.hom.app (ParitySanity.line k (Multiplicative.ofAdd 1))) h)

theorem mugerCenter_embedding_obj (A : SVectNondegenerate k) (e : (SuperVec k).1) :
    mugerCenter A.carrier (A.embedding.obj e) :=
  (congrFun A.essImage_embedding _).mp ⟨e, ⟨Iso.refl _⟩⟩

theorem bmf_smul_gen :
    ComposableArrows.hom (HigherCat.smulApp BZTwo.X (bmfNondegenerate k).X
      (BZTwoSanity.edge BZTwoSanity.gen) (ComposableArrows.mk₁ (𝟙 (superObj k)))) =
      SVectNondegenerate.twist (superObj k) :=
  (Category.id_comp _).trans (SpecSanity.pow_gen _ _)

variable {k} {v : Type u} [Field v]

theorem not_hasTrivialMugerCenter (A : SVectNondegenerate v) :
    ¬ HasTrivialMugerCenter A.carrier := by
  intro h
  have := A.embedding_linear.1
  have := A.embedding_linear.2.2.1
  have := A.embedding_linear.2.2.2
  let L := A.embedding.obj (SuperVec.fermionLine v)
  have hL : mugerCenter A.carrier L :=
    (congrFun A.essImage_embedding L).mp ⟨_, ⟨Iso.refl _⟩⟩
  obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := h L hL
  have hz : 𝟙 b.pt = 0 := by
    rw [← IsBilimit.total hb]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 := SuperVec.hom_unit_map_fermionLine_eq_zero v A.embedding (b.ι j ≫ i.inv)
    rw [show b.ι j = (b.ι j ≫ i.inv) ≫ i.hom by simp, h0]
    simp
  have hL0 : 𝟙 L = 0 := by
    rw [← i.hom_inv_id, ← Category.comp_id i.hom, hz]
    simp
  have hF : 𝟙 (SuperVec.fermionLine v) = 0 := A.embedding.map_injective (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact hL0)
  have hh := congrArg (fun g => VecG.mat g PUnit.unit PUnit.unit) hF
  change VecG.mat (𝟙 (SuperVec.fermionLine v)) PUnit.unit PUnit.unit = 0 at hh
  rw [ParitySanity.id_mat_self v (SuperVec.fermionLine v) PUnit.unit] at hh
  exact one_ne_zero hh

theorem twist_ne_id (h2 : (2 : v) ≠ 0) (A : SVectNondegenerate v) :
    SVectNondegenerate.twist A ≠ 𝟙 A := by
  intro h
  have := A.embedding_linear.2.2.2
  refine ParitySanity.parity_ne_id v h2 (A.embedding.map_injective ?_)
  rw [CategoryTheory.Functor.map_id]
  exact (SVectNondegenerate.twist_app A _).symm.trans (eq_of_heq (congr_arg_heq
    (fun f : A ⟶ A => f.iso.hom.app (ParitySanity.line v (Multiplicative.ofAdd 1))) h))

theorem isSlightlyDegenerate (A : SVectNondegenerate v) :
    IsSlightlyDegenerate v A.carrier := by
  have := A.embedding_linear.1
  have := A.embedding_linear.2.1
  have := A.embedding_linear.2.2.1
  have := A.embedding_linear.2.2.2
  exact (isBraidedEquivalent_mugerCenter_of_essImage v A.embedding A.essImage_embedding).symm

theorem exists_fermion (A : SVectNondegenerate v) :
    ∃ δ : A.carrier, Nonempty (δ ⊗ δ ≅ 𝟙_ A.carrier) ∧ ¬ Nonempty (δ ≅ 𝟙_ A.carrier) ∧
      ∀ X : A.carrier, mugerCenter A.carrier X → Simple X →
        Nonempty (X ≅ 𝟙_ A.carrier) ∨ Nonempty (X ≅ δ) := by
  obtain ⟨δ, -, -, -, h₁, h₂, h₃⟩ := (isSlightlyDegenerate A).exists_simple_fermion
  exact ⟨δ, h₁, h₂, h₃⟩

theorem parityAction_app_ne (h2 : (2 : v) ≠ 0) (A : SVectNondegenerate v) :
    (SVectNondegenerate.parityAction (k := v)).app A ≠ 𝟙 A :=
  twist_ne_id h2 A

theorem hom_essSurj {A B : SVectNondegenerate v} (f : SVectNondegenerate.Hom A B) (Y : B.carrier) :
    ∃ X, Nonempty (f.functor.obj X ≅ Y) :=
  have := f.equivalence.2.2
  ⟨f.functor.objPreimage Y, ⟨f.functor.objObjPreimageIso Y⟩⟩

theorem isEmpty_superObj_toricObj {k : Type 1} [Field k] (h2 : (2 : k) ≠ 0) :
    IsEmpty (superObj k ⟶ toricObj k h2) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨X, ⟨i⟩⟩ := hom_essSurj f (VecG.single k _ (Multiplicative.ofAdd (0, (1, 0))))
  refine VecG.not_mugerCenter_sVecToric_single k h2 ?_
  exact (mugerCenter (toricObj k h2).carrier).prop_of_iso
    ((f.iso.app X).symm ≪≫ i) (mugerCenter_embedding_obj k (toricObj k h2) X)

theorem not_exists_hom_scalar {A B : SVectNondegenerate v} (c : v) (hc : c ≠ 1) :
    ¬ ∃ f : SVectNondegenerate.Hom A B,
      Functor.LaxMonoidal.ε (A.embedding ⋙ f.functor) ≫ f.iso.hom.app (𝟙_ _) =
        c • Functor.LaxMonoidal.ε B.embedding := by
  rintro ⟨f, hf⟩
  have := IsFusion.simple_unit v B.carrier
  have h := f.isMonoidal.unit
  rw [hf] at h
  refine hc (smul_left_injective v (fun h0 => id_nonzero (𝟙_ B.carrier) ?_)
    (h.trans (one_smul v _).symm))
  rw [← Functor.Monoidal.ε_η B.embedding, h0]
  simp

theorem map_eq_map_of_natural_iso {A B : SVectNondegenerate v} (f g : A ⟶ B)
    (θ : SVectNondegenerate.Hom.functor f ≅ SVectNondegenerate.Hom.functor g)
    [NatTrans.IsMonoidal θ.hom]
    (hθ : ∀ e, θ.hom.app (A.embedding.obj e) ≫ (SVectNondegenerate.Hom.iso g).hom.app e =
      (SVectNondegenerate.Hom.iso f).hom.app e)
    {H : Type*} [Groupoid H] (G : SVectNondegenerate v ⥤ H) : G.map f = G.map g :=
  SVectNondegenerate.map_eq_map_of_iso f g θ hθ G

theorem hom_map_line {A B : SVectNondegenerate v} (f : SVectNondegenerate.Hom A B)
    (e : (SuperVec v).1) :
    Nonempty (f.functor.obj (A.embedding.obj e) ≅ B.embedding.obj e) :=
  ⟨f.iso.app e⟩

theorem nonempty_hom_symm {A B : SVectNondegenerate v} (h : Nonempty (A ⟶ B)) :
    Nonempty (B ⟶ A) := by
  obtain ⟨f⟩ := h
  have := f.equivalence.1
  have := f.equivalence.2.1
  have := f.equivalence.2.2
  have := f.isMonoidal
  let e := f.functor.asEquivalence
  let _ : e.functor.Braided := f.braided
  let _ := inverseBraided e
  have := isMonoidal_inverseMonoidal e
  have : e.functor.Additive := f.equivalence.1
  have : e.functor.Linear v := f.equivalence.2.1
  exact ⟨{ functor := e.inverse
           braided := inverseBraided e
           equivalence := ⟨inferInstance, inferInstance, inferInstance⟩
           iso := Functor.isoWhiskerRight f.iso.symm e.inverse ≪≫ Functor.associator _ _ _ ≪≫
             Functor.isoWhiskerLeft A.embedding e.unitIso.symm ≪≫ A.embedding.rightUnitor
           isMonoidal := by
             change NatTrans.IsMonoidal (Functor.whiskerRight f.iso.inv e.inverse ≫
               (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft A.embedding e.unitIso.inv ≫
                 A.embedding.rightUnitor.hom)
             have h1 : NatTrans.IsMonoidal (Functor.whiskerRight f.iso.inv e.inverse) := inferInstance
             have h2 : NatTrans.IsMonoidal (Functor.whiskerLeft A.embedding e.unitIso.inv) := inferInstance
             have h3 : NatTrans.IsMonoidal (A.embedding.associator f.functor e.inverse).hom := inferInstance
             have h4 : NatTrans.IsMonoidal A.embedding.rightUnitor.hom := inferInstance
             exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1
               (@NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3
                 (@NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 h4)) }⟩

/-- The components of `BMF1C^ndeg(sVect)` are the classes under compatible equivalence. -/
theorem π₀_mk_eq_iff (x y : (bmfNondegenerate v).X _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ Nonempty (x.obj 0 ⟶ y.obj 0) := by
  constructor
  · intro h
    replace h := (SSet.π₀.mk_eq_mk_iff x y).1 h
    induction h with
    | rel a b hab =>
      obtain ⟨e⟩ := hab
      exact ⟨nerve.homEquiv e⟩
    | refl a => exact ⟨𝟙 _⟩
    | symm a b _ ih => exact nonempty_hom_symm ih
    | trans a b c _ _ h₁ h₂ => exact ⟨h₁.some ≫ h₂.some⟩
  · rintro ⟨f⟩
    exact SSet.π₀.sound (nerve.homEquiv.symm f)

theorem exists_π₀_mk_ne (k : Type 1) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ x y : (bmfNondegenerate k).X _⦋0⦌, SSet.π₀.mk x ≠ SSet.π₀.mk y :=
  ⟨ComposableArrows.mk₀ (superObj k), ComposableArrows.mk₀ (toricObj k h2), fun h =>
    (isEmpty_superObj_toricObj h2).false ((π₀_mk_eq_iff _ _).1 h).some⟩

/-- Two equivalences give one arrow in every groupoid exactly when a compatible monoidal
isomorphism joins them: the fundamental groupoid of the space is that of the 2-groupoid. -/
theorem forall_groupoid_map_eq_iff {A B : SVectNondegenerate v} (f g : A ⟶ B) :
    (∀ (H : Type (u + 1)) [Groupoid.{max 1 u} H] (G : SVectNondegenerate v ⥤ H),
        G.map f = G.map g) ↔
      ∃ θ : SVectNondegenerate.Hom.functor f ≅ SVectNondegenerate.Hom.functor g,
        NatTrans.IsMonoidal θ.hom ∧ ∀ e, θ.hom.app (A.embedding.obj e) ≫
          (SVectNondegenerate.Hom.iso g).hom.app e = (SVectNondegenerate.Hom.iso f).hom.app e :=
  SVectNondegenerate.forall_map_eq_iff f g

/-- In that groupoid every equivalence has an inverse given by an equivalence. -/
theorem exists_groupoid_inverse {A B : SVectNondegenerate v} (f : A ⟶ B) :
    ∃ g : B ⟶ A, SVectNondegenerate.IsIsomorphicCompatibly (f ≫ g) (𝟙 A) ∧
      SVectNondegenerate.IsIsomorphicCompatibly (g ≫ f) (𝟙 B) :=
  SVectNondegenerate.exists_inverse f

/-- The category whose morphisms are pairs of equivalences with an isomorphism between them has
the same classifying space: natural isomorphisms are homotopies. -/
theorem isWeakEquivalence_isoCells :
    HigherCat.IsWeakEquivalence (nerveMap (SVectNondegenerate.CellCat.inclusion v)) :=
  HigherCat.isWeakEquivalence_nerveMap_of_adjunction SVectNondegenerate.CellCat.adjunction

/-- A compatible isomorphism of equivalences is a cell between them. -/
theorem exists_isoCell {A B : SVectNondegenerate v} (f g : A ⟶ B)
    (θ : SVectNondegenerate.Hom.functor f ≅ SVectNondegenerate.Hom.functor g)
    [NatTrans.IsMonoidal θ.hom]
    (hθ : ∀ e, θ.hom.app (A.embedding.obj e) ≫ (SVectNondegenerate.Hom.iso g).hom.app e =
      (SVectNondegenerate.Hom.iso f).hom.app e) :
    ∃ c : (⟨A⟩ : SVectNondegenerate.CellCat v) ⟶ ⟨B⟩,
      SVectNondegenerate.CellCat.sourceEnd.map c = f ∧
        SVectNondegenerate.CellCat.targetEnd.map c = g :=
  SVectNondegenerate.CellCat.exists_cell f g θ hθ

/-- The non-trivial element of `Bℤ/2` moves the constant edge at every point. -/
theorem bmf_smul_ne (h2 : (2 : v) ≠ 0) (A : SVectNondegenerate v) (z : Parity.{u + 1})
    (hz : z ≠ 1) :
    ComposableArrows.hom (HigherCat.smulApp BZTwo.X (bmfNondegenerate v).X
      (show BZTwo.{u + 1}.X _⦋1⦌ from ComposableArrows.mk₁ (show SingleObj.star Parity.{u + 1} ⟶ SingleObj.star Parity.{u + 1}
        from z)) (ComposableArrows.mk₁ (𝟙 A))) ≠ 𝟙 A := by
  intro h
  refine twist_ne_id h2 A (Eq.trans ?_ h)
  symm
  exact (Category.id_comp _).trans (if_neg hz)


theorem paritySign_eq_one (h2 : (2 : v) = 0) (g : Multiplicative (ZMod 2)) :
    paritySign v g = 1 := by
  have h : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; unfold Multiplicative; decide
  rcases h with rfl | rfl
  · exact paritySign_one v
  · simp [paritySign, VecG.zsign_one]
    linear_combination -h2

/-- A compatibility respects tensor products, so when the identification is essentially
surjective two compatible equivalences are isomorphic compatibly and monoidally. -/
theorem exists_compatible_iso_of_essSurj {A B : SVectNondegenerate v} (f g : A ⟶ B)
    (hA : A.embedding.EssSurj) :
    ∃ θ : SVectNondegenerate.Hom.functor f ≅ SVectNondegenerate.Hom.functor g,
      NatTrans.IsMonoidal θ.hom ∧ ∀ e, θ.hom.app (A.embedding.obj e) ≫
        (SVectNondegenerate.Hom.iso g).hom.app e = (SVectNondegenerate.Hom.iso f).hom.app e :=
  SVectNondegenerate.isIsomorphicCompatibly_of_essSurj f g

/-- At the toric code there are cells other than the identity: a compatible monoidal automorphism
of the identity equivalence that is not the identity. -/
theorem exists_cell_toricObj (k : Type 1) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ θ : 𝟭 (toricObj k h2).carrier ≅ 𝟭 (toricObj k h2).carrier, NatTrans.IsMonoidal θ.hom ∧
      (∀ e, θ.hom.app ((toricObj k h2).embedding.obj e) = 𝟙 _) ∧ θ.hom ≠ 𝟙 _ :=
  ShortProofs.HigherFusion.exists_cell_toric k h2

/-- In characteristic two the parity fixes every object, so `Bℤ/2` acts trivially. -/
theorem twist_eq_id_of_two_eq_zero (h2 : (2 : v) = 0) (A : SVectNondegenerate v) :
    SVectNondegenerate.twist A = 𝟙 A := by
  refine SVectNondegenerate.Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun e => heq_of_eq ?_
  rw [SVectNondegenerate.twist_app]
  refine Eq.trans ?_ (A.embedding.map_id e)
  refine congrArg _ ?_
  change VecG.mono (Equiv.refl e.ι) (VecG.Obj.DegPreserving.refl e)
    (fun i => paritySign v (e.deg i)) = 𝟙 e
  exact (VecG.mono_congr (fun _ => rfl) fun i => paritySign_eq_one h2 _).trans
    (VecG.id_eq_mono e).symm

/-! ### Loops -/

/-- At super vector spaces every loop becomes trivial, the parity too, and between two loops
there is one cell. -/
theorem loops_superObj (k : Type 1) [Field k] :
    (∀ (f : superObj k ⟶ superObj k) {H : Type*} [Groupoid H]
        (G : SVectNondegenerate k ⥤ H), G.map f = 𝟙 (G.obj (superObj k))) ∧
      ∀ (f g : superObj k ⟶ superObj k)
        (θ θ' : SVectNondegenerate.Hom.functor f ⟶ SVectNondegenerate.Hom.functor g),
        (∀ e, θ.app ((superObj k).embedding.obj e) ≫ (SVectNondegenerate.Hom.iso g).hom.app e =
          (SVectNondegenerate.Hom.iso f).hom.app e) →
        (∀ e, θ'.app ((superObj k).embedding.obj e) ≫ (SVectNondegenerate.Hom.iso g).hom.app e =
          (SVectNondegenerate.Hom.iso f).hom.app e) → θ = θ' :=
  have : (superObj k).embedding.EssSurj := inferInstanceAs (𝟭 (SuperVec k).1).EssSurj
  ⟨fun f _ _ G => SVectNondegenerate.map_eq_id_of_essSurj f G,
    fun _ _ _ _ h h' => SVectNondegenerate.natTrans_eq_of_essSurj h h'⟩

section Fermions

open groupCohomology

/-- The product of super vector spaces and the three fermion category. -/
def fermionCocycle (k : Type 1) [Field k] :
    mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) kˣ :=
  VecG.signCocycle k
    (fun p q => p.1 * q.1 + (p.2.1 * q.2.1 + p.2.2 * q.2.2 + p.2.1 * q.2.2))
    (fun a b x => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun x a b => by simp only [Prod.fst_add, Prod.snd_add]; ring)

/-- Super vector spaces as the first factor. -/
def fermionIncl (k : Type 1) [Field k] :
    VecG.AbelianCocycleHom (VecG.sVecCocycle k) (fermionCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod 2) (ZMod 2 × ZMod 2))
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change VecG.zsign k (a.toAdd * b.toAdd + (0 * 0 + 0 * 0 + 0 * 0)) =
      VecG.zsign k (a.toAdd * b.toAdd)
    simp

/-- The rotation of the three fermions. -/
def fermionRotation (k : Type 1) [Field k] :
    VecG.AbelianCocycleHom (fermionCocycle k) (fermionCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative
    ((AddMonoidHom.id (ZMod 2)).prodMap
      ((AddMonoidHom.snd (ZMod 2) (ZMod 2)).prod
        (AddMonoidHom.fst (ZMod 2) (ZMod 2) + AddMonoidHom.snd (ZMod 2) (ZMod 2))))
  map_cocycle _ _ _ := rfl
  map_braid p q := by
    change VecG.zsign k (p.toAdd.1 * q.toAdd.1 + (p.toAdd.2.2 * q.toAdd.2.2 +
        (p.toAdd.2.1 + p.toAdd.2.2) * (q.toAdd.2.1 + q.toAdd.2.2) +
        p.toAdd.2.2 * (q.toAdd.2.1 + q.toAdd.2.2))) =
      VecG.zsign k (p.toAdd.1 * q.toAdd.1 + (p.toAdd.2.1 * q.toAdd.2.1 +
        p.toAdd.2.2 * q.toAdd.2.2 + p.toAdd.2.1 * q.toAdd.2.2))
    congr 1
    have h1 := CharTwo.add_self_eq_zero (p.toAdd.2.2 * q.toAdd.2.1)
    have h2 := CharTwo.add_self_eq_zero (p.toAdd.2.2 * q.toAdd.2.2)
    linear_combination h1 + h2

/-- The transparent objects of the product are those of the first factor. -/
theorem essImage_fermionIncl (k : Type 1) [Field k] (h2 : (2 : k) ≠ 0) :
    (VecG.pushforward (fermionIncl k).toCocycleHom).essImage =
      mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (fermionCocycle k))) := by
  ext X
  rw [VecG.essImage_pushforward_iff, VecG.mugerCenter_iff]
  refine forall_congr' fun i => ⟨?_, fun hg => ?_⟩
  · rintro ⟨a, ha⟩ g
    rw [← ha]
    erw [VecG.signCocycle_pairing]
    change VecG.zsign k (a.toAdd * g.toAdd.1 +
      (0 * g.toAdd.2.1 + 0 * g.toAdd.2.2 + 0 * g.toAdd.2.2) +
      (g.toAdd.1 * a.toAdd + (g.toAdd.2.1 * 0 + g.toAdd.2.2 * 0 + g.toAdd.2.1 * 0))) = 1
    simp [mul_comm g.toAdd.1, CharTwo.add_self_eq_zero, VecG.zsign_zero]
  · have h1 := hg (Multiplicative.ofAdd (0, 0, 1))
    have h3 := hg (Multiplicative.ofAdd (0, 1, 0))
    erw [VecG.signCocycle_pairing, VecG.zsign_eq_one_iff k h2] at h1 h3
    simp only [toAdd_ofAdd, mul_one, mul_zero, zero_mul, one_mul, zero_add, add_zero] at h1 h3
    refine ⟨Multiplicative.ofAdd (X.deg i).toAdd.1,
      Multiplicative.toAdd.injective (Prod.ext rfl (Prod.ext ?_ ?_))⟩
    · change 0 = (X.deg i).toAdd.2.1
      linear_combination -h1 + CharTwo.add_self_eq_zero (X.deg i).toAdd.2.2
    · change 0 = (X.deg i).toAdd.2.2
      linear_combination -h3 + CharTwo.add_self_eq_zero (X.deg i).toAdd.2.1

/-- Super vector spaces times the three fermion category, identified by the first factor. -/
noncomputable def fermionObj (k : Type 1) [Field k] (h2 : (2 : k) ≠ 0) :
    SVectNondegenerate k where
  carrier := VecG k (mulAbelianCocycles₃.toCocycle (fermionCocycle k))
  isFusion := VecG.isFusion
  embedding := VecG.pushforward (fermionIncl k).toCocycleHom
  braided := VecG.pushforward_braided _
  embedding_linear := ⟨VecG.pushforward_additive .., VecG.pushforward_linear ..,
    VecG.pushforward_full _ (fun _ _ h =>
      Multiplicative.toAdd.injective (congrArg (fun p => (Multiplicative.toAdd p).1) h)),
    VecG.pushforward_faithful ..⟩
  essImage_embedding := essImage_fermionIncl k h2

/-- The loop of the rotation at the product with the three fermion category. -/
noncomputable def rotationLoop (k : Type 1) [Field k] (h2 : (2 : k) ≠ 0) :
    fermionObj k h2 ⟶ fermionObj k h2 where
  functor := VecG.pushforward (fermionRotation k).toCocycleHom
  braided := VecG.pushforward_braided _
  equivalence := by
    have hinj : Function.Injective (fermionRotation k).toMonoidHom := by
      intro p q h
      have h1 : p.toAdd.1 = q.toAdd.1 := congrArg (fun z => (Multiplicative.toAdd z).1) h
      have h3 : p.toAdd.2.2 = q.toAdd.2.2 :=
        congrArg (fun z => (Multiplicative.toAdd z).2.1) h
      have h4 : p.toAdd.2.1 + p.toAdd.2.2 = q.toAdd.2.1 + q.toAdd.2.2 :=
        congrArg (fun z => (Multiplicative.toAdd z).2.2) h
      exact Multiplicative.toAdd.injective
        (Prod.ext h1 (Prod.ext (add_right_cancel (h3 ▸ h4)) h3))
    have hs : (VecG.pushforward (fermionRotation k).toCocycleHom).EssSurj :=
      ⟨fun X => (VecG.essImage_pushforward_iff _ X).2 fun i =>
        Finite.surjective_of_injective hinj (X.deg i)⟩
    exact ⟨VecG.pushforward_additive .., VecG.pushforward_linear ..,
      { faithful := VecG.pushforward_faithful _
        full := VecG.pushforward_full _ hinj
        essSurj := hs }⟩
  iso := VecG.pushforwardCompIso (fermionIncl k).toCocycleHom (fermionRotation k).toCocycleHom
    (fermionIncl k).toCocycleHom fun a => Multiplicative.toAdd.injective
      (Prod.ext rfl (Prod.ext rfl (add_zero (0 : ZMod 2)).symm))
  isMonoidal := VecG.isMonoidal_pushforwardCompIso _ _ _ _

/-- The rotation is a loop that no compatible isomorphism joins to the identity. -/
theorem not_isIsomorphicCompatibly_rotationLoop (k : Type 1) [Field k] (h2 : (2 : k) ≠ 0) :
    ¬ SVectNondegenerate.IsIsomorphicCompatibly (rotationLoop k h2) (𝟙 _) := by
  rintro ⟨θ, -, -⟩
  let X : (fermionObj k h2).carrier :=
    VecG.single k _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))
  have h : Nonempty (VecG.single k (mulAbelianCocycles₃.toCocycle (fermionCocycle k))
      (Multiplicative.ofAdd ((0, 0, 1) : ZMod 2 × ZMod 2 × ZMod 2)) ≅ X) :=
    ⟨eqToIso rfl ≪≫ θ.app X⟩
  exact absurd (VecG.single_iso_iff.1 h) (by decide)

/-- `BMF1C^ndeg(sVect)` has two edges with the same ends that some map to a groupoid tells
apart: it is not determined by its components. -/
theorem exists_edges_ne (k : Type 1) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (H : Type 2) (_ : Groupoid.{1} H) (G : (bmfNondegenerate k).X ⟶ nerve H)
      (e e' : (bmfNondegenerate k).X _⦋1⦌),
      (∀ i, (bmfNondegenerate k).X.δ i e = (bmfNondegenerate k).X.δ i e') ∧
        G.app (op ⦋1⦌) e ≠ G.app (op ⦋1⦌) e' := by
  by_contra hne
  refine not_isIsomorphicCompatibly_rotationLoop k h2
    ((SVectNondegenerate.forall_map_eq_iff _ _).1 fun H _ G => ?_)
  by_contra h
  refine hne ⟨H, inferInstance, nerveMap G, ComposableArrows.mk₁ (rotationLoop k h2),
    ComposableArrows.mk₁ (𝟙 (fermionObj k h2)), fun i => ?_, fun he => h ?_⟩
  · fin_cases i <;> exact ComposableArrows.ext₀ rfl
  · exact eq_of_heq (congr_arg_heq ComposableArrows.hom he)

end Fermions

/-- Morphisms are braided: some monoidal linear equivalence of the product with the toric code,
compatible with the identifications by a monoidal isomorphism, is the functor of no morphism. -/
theorem exists_unbraided_not_hom (k : Type 1) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (F : (toricObj k h2).carrier ⥤ (toricObj k h2).carrier) (_ : F.Monoidal),
      (F.Additive ∧ F.Linear k ∧ F.IsEquivalence) ∧
      (∃ i : (toricObj k h2).embedding ⋙ F ≅ (toricObj k h2).embedding,
        NatTrans.IsMonoidal i.hom) ∧
      ∀ f : SVectNondegenerate.Hom (toricObj k h2) (toricObj k h2), IsEmpty (f.functor ≅ F) := by
  obtain ⟨F, hF, hlin, hi, hno⟩ :=
    ShortProofs.HigherFusion.exists_monoidal_not_braided_toric k h2
  exact ⟨F, hF, hlin, hi, fun f => ⟨fun θ => (hno f.functor ⟨θ⟩).false f.braided⟩⟩

/-- The component of super vector spaces: the categories with essentially surjective
identification are closed under morphisms both ways and contain super vector spaces, and the
inclusion of a point in their classifying space is a weak equivalence. -/
theorem superComponent_contractible (k : Type 1) [Field k] :
    (∀ {A B : SVectNondegenerate k}, (A ⟶ B) →
        (A.embedding.EssSurj ↔ B.embedding.EssSurj)) ∧
      (superObj k).embedding.EssSurj ∧
      ∀ P : SVectNondegenerate.SuperComponent k,
        HigherCat.IsWeakEquivalence (nerveMap
          ((Functor.const SVectNondegenerate.PointCat).obj P)) :=
  ⟨fun f => SVectNondegenerate.essSurj_embedding_iff_of_hom f,
    (inferInstance : (𝟭 (SuperVec k).1).EssSurj),
    SVectNondegenerate.isWeakEquivalence_nerveMap_superComponent⟩

end HigherFusion.SVectNondegenerateSanity
