import Canon.HigherFusion.FusionTwo.Classification.Spec
import Canon.HigherFusion.FusionTwo.Classification.Parity.Sanity
import Canon.HigherFusion.FusionTwo.Classification.Superspace.Sanity
import Canon.Lemmas.ComplementaryLemmas.SuperSpectrum
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation
import Canon.Lemmas.TensorCat.WittGroup.SuperVecEmbedding
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Tests for the spectrum of a symmetric tensor category

* The identity of super vector spaces is a point of `Spec sVect`; the parity acts on it by a
  non-trivial loop when `2 ≠ 0`, and multiplication by `-1` is no morphism of the spectrum.
* The loops at that point are the identity and the parity, and over an algebraically closed field
  with `2 ≠ 0` every point is isomorphic to it: `Spec sVect = Bℤ/2`.
* A point of a spectrum does not kill the unit and sends an object with braiding `-1` to one with
  braiding `-1`.
* Restriction is composition and is equivariant.  Along the identity of super vector spaces it
  keeps the non-trivial loop, along the inclusion of the even ones it kills it: the map
  `Spec sVect ⟶ Spec Vect` is `Bℤ/2 ⟶ pt`.
* For the representations of a finite group `G`, with the exchange of tensor factors signed by a
  central element `z`, the spectrum is `BG`, and the parity acts by `z`.
* Let `E` be a symmetric multifusion category over an algebraically closed field of characteristic
  zero.  Its spectrum is empty only if `E` is zero, and connected if and only if `E` is fusion; then
  the loops form a finite group.  The spectrum determines `E`: its objects are the functors from the
  groupoid to super vector spaces in which the parity acts by the parity (Deligne).
* Restriction along a faithful dominant functor of such categories is essentially surjective and
  faithful.
-/

namespace HigherFusion.SpecSanity

open CategoryTheory MonoidalCategory TensorCat Simplicial Opposite

universe v u

variable (k : Type u) [Field k]

/-- The identity, a point of `Spec sVect`. -/
def idPoint : SuperFiberFunctor k (SuperVec k).1 where
  functor := 𝟭 _
  linear := ⟨inferInstance, inferInstance⟩

/-- The loop at the identity by which the parity acts. -/
theorem parityAction_idPoint (X : (SuperVec k).1) :
    (SuperFiberFunctor.parityAction.app (idPoint k)).iso.hom.app X =
      (parity k).toIdInvolution.app X :=
  (Category.id_comp _).trans (Category.comp_id _)

theorem parityAction_idPoint_ne (h2 : (2 : k) ≠ 0) :
    SuperFiberFunctor.parityAction.app (idPoint k) ≠ 𝟙 (idPoint k) := by
  intro h
  refine ParitySanity.parity_ne_id k h2 ((parityAction_idPoint k _).symm.trans ?_)
  rw [h]
  rfl

theorem pow_gen {C : Type*} [Category C] (θ : IdInvolution C) (X : C) :
    θ.pow BZTwoSanity.gen X = θ.app X := by
  unfold IdInvolution.pow
  exact if_neg BZTwoSanity.gen_ne_one

theorem spec_smul_gen :
    ComposableArrows.hom (HigherCat.smulApp BZTwo.X (spec k (SuperVec k).1).X
      (BZTwoSanity.edge BZTwoSanity.gen) (ComposableArrows.mk₁ (𝟙 (idPoint k)))) =
      SuperFiberFunctor.parityAction.app (idPoint k) :=
  (Category.id_comp _).trans (pow_gen _ _)

theorem hom_idPoint_ne_neg (h2 : (2 : k) ≠ 0)
    (f : idPoint k ⟶ idPoint k) :
    ∃ X, f.iso.hom.app X ≠ -𝟙 X := by
  refine ⟨𝟙_ _, fun h => ?_⟩
  have hm := f.isMonoidal.unit
  rw [h] at hm
  change Functor.LaxMonoidal.ε (𝟭 (SuperVec k).1) ≫ (-𝟙 (𝟙_ (SuperVec k).1)) =
    Functor.LaxMonoidal.ε (𝟭 (SuperVec k).1) at hm
  rw [show Functor.LaxMonoidal.ε (𝟭 (SuperVec k).1) = 𝟙 _ from rfl, Category.id_comp] at hm
  have hh := congrArg (fun g => VecG.mat g PUnit.unit PUnit.unit) hm
  change -(VecG.mat (𝟙 (𝟙_ (SuperVec k).1)) PUnit.unit PUnit.unit) =
    VecG.mat (𝟙 (𝟙_ (SuperVec k).1)) PUnit.unit PUnit.unit at hh
  rw [ParitySanity.id_mat_self k (𝟙_ (SuperVec k).1) PUnit.unit] at hh
  exact h2 (by linear_combination (-1 : k) * hh)

theorem idPoint_endo_eq (f : idPoint k ⟶ idPoint k) :
    f = 𝟙 (idPoint k) ∨ f = SuperFiberFunctor.parityAction.app (idPoint k) := by
  let a : ∀ X : ParitySanity.Model k, X ⟶ X := fun X => f.iso.hom.app X
  have ha : ∀ {X Y : ParitySanity.Model k} (g : X ⟶ Y), g ≫ a Y = a X ≫ g :=
    fun g => f.iso.hom.naturality g
  have hm := ParitySanity.natural_app_mat k a ha
  let c (g : Multiplicative (ZMod 2)) : k :=
    VecG.mat (a (ParitySanity.line k g)) PUnit.unit PUnit.unit
  have h1 : c 1 = 1 := by
    have h := f.isMonoidal.unit
    change Functor.LaxMonoidal.ε (𝟭 (SuperVec k).1) ≫ _ =
      Functor.LaxMonoidal.ε (𝟭 (SuperVec k).1) at h
    rw [show Functor.LaxMonoidal.ε (𝟭 (SuperVec k).1) = 𝟙 _ from rfl] at h
    erw [Category.id_comp] at h
    exact (congrArg (fun g : 𝟙_ (SuperVec k).1 ⟶ 𝟙_ (SuperVec k).1 =>
      VecG.mat g PUnit.unit PUnit.unit) h).trans
        (ParitySanity.id_mat_self k (𝟙_ (SuperVec k).1) PUnit.unit)
  have hsq : c (Multiplicative.ofAdd 1) * c (Multiplicative.ofAdd 1) = 1 := by
    let L : ParitySanity.Model k := ParitySanity.line k (Multiplicative.ofAdd 1)
    have h := f.isMonoidal.tensor L L
    change Functor.LaxMonoidal.μ (𝟭 (SuperVec k).1) L L ≫ a (L ⊗ L) =
      (a L ⊗ₘ a L) ≫ Functor.LaxMonoidal.μ (𝟭 (SuperVec k).1) L L at h
    rw [show Functor.LaxMonoidal.μ (𝟭 (SuperVec k).1) L L = 𝟙 _ from rfl] at h
    erw [Category.id_comp, Category.comp_id] at h
    have e := congrArg (fun g => VecG.mat g (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h
    replace e := (hm (L ⊗ L) _ _).symm.trans (e.trans (VecG.mat_tensorHom _ _ _ _))
    rw [if_pos rfl] at e
    have hd : (L ⊗ L).deg (PUnit.unit, PUnit.unit) = 1 :=
      show (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1) = 1 by decide
    rw [hd] at e
    exact (e.symm.trans h1)
  have hd : ∀ d : Multiplicative (ZMod 2), d = 1 ∨ d = Multiplicative.ofAdd 1 := by
    unfold Multiplicative; decide
  rcases mul_self_eq_one_iff.1 hsq with h | h
  · refine Or.inl (SuperFiberFunctor.Hom.ext (Iso.ext (NatTrans.ext (funext fun X =>
      VecG.hom_ext fun x y => ?_))))
    refine (hm X x y).trans ?_
    split
    next e =>
      subst e
      rcases hd (X.deg x) with e | e <;> rw [e]
      · exact h1.trans (ParitySanity.id_mat_self k X x).symm
      · exact h.trans (ParitySanity.id_mat_self k X x).symm
    next e => exact (if_neg e).symm
  · refine Or.inr (SuperFiberFunctor.Hom.ext (Iso.ext (NatTrans.ext (funext fun X =>
      (VecG.hom_ext fun x y => ?_ : a X = (parity k).toIdInvolution.app X).trans
        (parityAction_idPoint k X).symm))))
    refine (hm X x y).trans (Eq.trans ?_ (ParitySanity.parity_app_mat k X x y).symm)
    split
    next e =>
      rcases hd (X.deg x) with e | e <;> rw [e]
      · exact h1.trans (if_neg (show ¬((0 : ZMod 2) = 1) by decide)).symm
      · exact h.trans (if_pos rfl).symm
    next e => rfl

/-- `Spec sVect` is connected: over an algebraically closed field with `2 ≠ 0`, every braided linear
functor from super vector spaces to themselves is isomorphic to the identity. -/
theorem nonempty_hom_idPoint [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (F : SuperFiberFunctor k (SuperVec k).1) : Nonempty (F ⟶ idPoint k) := by
  have := F.linear.1
  have := F.linear.2
  have : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have : Simple (F.functor.obj (SuperVec.fermionLine k)) := simple_of_tensor_self_iso_unit k
    (SuperVec.nonempty_map_fermionLine_tensor_iso_unit k F.functor).some
  rcases SuperVec.iso_unit_or_fermionLine_of_simple
    (F.functor.obj (SuperVec.fermionLine k)) with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · have := IsFusion.simple_unit k (SuperVec k).1
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
    have hb : (β_ (𝟙_ (SuperVec k).1) (𝟙_ _)).hom = -𝟙 _ := braiding_self_eq_neg_id_of_iso i.symm
      ((SuperVec.braiding_map_fermionLine k F.functor).trans (neg_one_smul k _))
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, eq_neg_iff_add_eq_zero,
      ← two_smul k, smul_eq_zero] at hb
    have : Simple (𝟙_ (SuperVec k).1 ⊗ 𝟙_ _) := Simple.of_iso (λ_ _)
    exact (hb.elim h2 (id_nonzero _)).elim
  · obtain ⟨e, he⟩ := SuperVec.exists_monoidal_natIso F.functor (𝟭 (SuperVec k).1) i
    exact ⟨{ iso := e, isMonoidal := he }⟩

variable {k} {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

theorem not_isZero_map_unit (F : SuperFiberFunctor k E) :
    ¬ Limits.IsZero (F.functor.obj (𝟙_ E)) := by
  intro h
  have hz := h.of_iso (Functor.Monoidal.εIso F.functor)
  have hh := congrArg (fun g => VecG.mat g PUnit.unit PUnit.unit)
    ((Limits.IsZero.iff_id_eq_zero _).1 hz)
  change VecG.mat (𝟙 (𝟙_ (SuperVec k).1)) PUnit.unit PUnit.unit = 0 at hh
  rw [ParitySanity.id_mat_self k (𝟙_ (SuperVec k).1) PUnit.unit] at hh
  exact one_ne_zero hh

theorem map_braiding_neg (F : SuperFiberFunctor k E) (X : E)
    (hX : (β_ X X).hom = -𝟙 (X ⊗ X)) :
    (β_ (F.functor.obj X) (F.functor.obj X)).hom = -𝟙 _ := by
  have := F.linear.1
  have h := Functor.map_braiding F.functor X X
  rw [hX, Functor.map_neg, CategoryTheory.Functor.map_id] at h
  rw [← cancel_epi (Functor.OplaxMonoidal.δ F.functor X X),
    ← cancel_mono (Functor.LaxMonoidal.μ F.functor X X), Category.assoc, ← h]
  simp

section Restrict

variable {E' : Type v} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] (π : E ⥤ E') [π.Braided] [π.Additive] [π.Linear k]

theorem restrict_obj_obj (F : SuperFiberFunctor k E') (X : E) :
    ((SuperFiberFunctor.restrict π).obj F).functor.obj X = F.functor.obj (π.obj X) := rfl

theorem restrict_functor (F : SuperFiberFunctor k E') :
    ((SuperFiberFunctor.restrict π).obj F).functor = π ⋙ F.functor := rfl

theorem restrict_map_app {F G : SuperFiberFunctor k E'} (f : F ⟶ G) (X : E) :
    ((SuperFiberFunctor.restrict π).map f).iso.hom.app X = f.iso.hom.app (π.obj X) := rfl

theorem specMap_vertex (F : SuperFiberFunctor k E') :
    ((specMap π).hom.app (op ⦋0⦌) (ComposableArrows.mk₀ F)).obj 0 =
      (SuperFiberFunctor.restrict π).obj F := rfl

theorem specMap_smul (z : BZTwo.X _⦋1⦌) (x : (spec k E').X _⦋1⦌) :
    (specMap π).hom.app _ (HigherCat.smulApp BZTwo.X (spec k E').X z x) =
      HigherCat.smulApp BZTwo.X (spec k E).X z ((specMap π).hom.app _ x) :=
  (HigherCat.isModHom_iff_smulApp BZTwo.X _ _ (specMap π).hom).1 inferInstance _ z x

theorem specMap_edge {F G : SuperFiberFunctor k E'} (f : F ⟶ G) :
    (specMap π).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ ((SuperFiberFunctor.restrict π).map f) :=
  ComposableArrows.ext₁ (F := (specMap π).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem restrict_comp {E'' : Type v} [Category.{u} E''] [Preadditive E''] [Linear k E'']
    [MonoidalCategory E''] [BraidedCategory E''] (π' : E' ⥤ E'') [π'.Braided] [π'.Additive]
    [π'.Linear k] (F : SuperFiberFunctor k E'') :
    ((SuperFiberFunctor.restrict π).obj ((SuperFiberFunctor.restrict π').obj F)).functor =
      ((SuperFiberFunctor.restrict (π ⋙ π')).obj F).functor := rfl

end Restrict

section Values

variable (k : Type u) [Field k]

/-- The even super vector spaces, those fixed by the parity: the subcategory `Vect`. -/
def evenProp : ObjectProperty (SuperVec k).1 := fun X => (parity k).toIdInvolution.app X = 𝟙 X

instance evenProp_isMonoidal : (evenProp k).IsMonoidal where
  prop_unit := (parity k).unit
  prop_tensor X Y (hX : _ = _) (hY : _ = _) := by
    change _ = _
    rw [(parity k).tensor, hX, hY, id_tensorHom_id]

theorem restrict_id_parity_ne (h2 : (2 : k) ≠ 0) :
    (SuperFiberFunctor.restrict (𝟭 (SuperVec k).1)).map
        (SuperFiberFunctor.parityAction.app (idPoint k)) ≠
      𝟙 ((SuperFiberFunctor.restrict (𝟭 (SuperVec k).1)).obj (idPoint k)) := fun h =>
  ParitySanity.parity_ne_id k h2 ((parityAction_idPoint k _).symm.trans
    (congrArg (fun f => f.iso.hom.app (ParitySanity.line k (Multiplicative.ofAdd 1))) h))

theorem restrict_even_parity :
    (SuperFiberFunctor.restrict (evenProp k).ι).map
        (SuperFiberFunctor.parityAction.app (idPoint k)) =
      𝟙 ((SuperFiberFunctor.restrict (evenProp k).ι).obj (idPoint k)) :=
  SuperFiberFunctor.Hom.ext (Iso.ext (NatTrans.ext (funext fun X =>
    (parityAction_idPoint k _).trans X.property)))

/-- The induced map of the identity keeps the non-trivial loop of `Spec sVect`. -/
theorem specMap_id_parity_ne (h2 : (2 : k) ≠ 0) :
    (specMap (𝟭 (SuperVec k).1)).hom.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (SuperFiberFunctor.parityAction.app (idPoint k))) ≠
      (specMap (𝟭 (SuperVec k).1)).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 (idPoint k))) := by
  intro h
  refine restrict_id_parity_ne k h2 ?_
  have h' := CategoryTheory.Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact (h'.trans ((Category.id_comp _).trans (Category.comp_id _))).trans
    ((SuperFiberFunctor.restrict (𝟭 (SuperVec k).1)).map_id _)

/-- The map induced by `Vect ⟶ sVect` sends the non-trivial loop to the trivial one. -/
theorem specMap_even_parity :
    (specMap (evenProp k).ι).hom.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (SuperFiberFunctor.parityAction.app (idPoint k))) =
      (specMap (evenProp k).ι).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 (idPoint k))) :=
  ComposableArrows.ext₁ (F := (specMap (evenProp k).ι).hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (SuperFiberFunctor.parityAction.app (idPoint k)))) rfl rfl (by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (restrict_even_parity k).trans
      ((SuperFiberFunctor.restrict (evenProp k).ι).map_id _).symm)

end Values

section Deligne

open FurtherProofs.MultifusionClassification ComplementaryLemmas.SuperSpectrum

/-- `Spec Rep(G, z) = BG`, with the parity acting by `z`. -/
theorem exists_point_superRep (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {G : Type u}
    [Group G] [Finite G] (z : G) [Fact (z ∈ Subgroup.center G)] [Fact (z ^ 2 = 1)] :
    ∃ s : SuperFiberFunctor k (FDRep.Super k G z), (∀ t, Nonempty (s ⟶ t)) ∧
      ∃ a : G ≃* Aut s, (a z).hom = SuperFiberFunctor.parityAction.app s :=
  have ⟨s⟩ := nonempty_superFiberFunctor k z
  ⟨s, nonempty_hom_super s, exists_mulEquiv_aut s⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type v} [Category.{u} E]
  [MonoidalCategory E] [SymmetricCategory E] [Preadditive E] [Linear k E] [IsMultifusion k E]

theorem nonempty_iff : Nonempty (SuperFiberFunctor k E) ↔ ¬ Limits.IsZero (𝟙_ E) :=
  ⟨fun ⟨s⟩ h => not_isZero_map_unit s (have := s.linear.1; s.functor.map_isZero h),
    fun h => by_contra fun hs => h ((Limits.IsZero.iff_id_eq_zero _).2
      (eq_of_forall_map_eq fun t : SuperFiberFunctor k E => (hs ⟨t⟩).elim))⟩

theorem isFusion_iff_connected :
    IsFusion k E ↔ ∃ s : SuperFiberFunctor k E, ∀ t, Nonempty (s ⟶ t) :=
  isFusion_iff

theorem finite_aut_of_isFusion (hE : IsFusion k E) (s : SuperFiberFunctor k E) : Finite (Aut s) :=
  finite_aut hE s

theorem existsUnique_map_eq {X Y : E} (φ : specValue k X ⟶ specValue k Y) :
    ∃! f : X ⟶ Y, ∀ t : SuperFiberFunctor k E, t.functor.map f = φ.app t :=
  have ⟨f, hf⟩ := exists_map_eq_app φ
  ⟨f, hf, fun _ hg => eq_of_forall_map_eq fun t => (hg t).trans (hf t).symm⟩

theorem exists_iso_values (V : SuperFiberFunctor k E ⥤ (SuperVec k).1)
    (hV : ∀ t, V.map (SuperFiberFunctor.parityAction.app t) =
      (parity k).toIdInvolution.app (V.obj t)) :
    ∃ X : E, Nonempty (specValue k X ≅ V) :=
  exists_specValue_iso V hV

theorem restrict_essSurj_faithful {E' : Type v} [Category.{u} E'] [MonoidalCategory E']
    [SymmetricCategory E'] [Preadditive E'] [Linear k E'] [IsMultifusion k E'] (π : E ⥤ E')
    [π.Braided] [π.Additive] [π.Linear k] [π.Faithful] (h : IsDominant π) :
    (SuperFiberFunctor.restrict (k := k) π).EssSurj ∧
      (SuperFiberFunctor.restrict (k := k) π).Faithful :=
  ⟨essSurj_restrict k π two_ne_zero h, faithful_restrict k π h⟩

end Deligne

end HigherFusion.SpecSanity
