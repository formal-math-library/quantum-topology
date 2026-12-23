/-
Relative tensor products of finite categories are universal for all essentially small targets
with finite colimits.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellTriangle
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.ReflectEquivalences
import Canon.Lemmas.ComparisonTheorems.TCPresentation.AbelianEnvelope

/-!
# Relative tensor products and targets with finite colimits

The relative tensor product `T : M × N → P` of two finite module categories over a finite rigid
category is defined by a universal property for abelian targets. It is universal for every
essentially small linear category `E` with finite colimits: `E` embeds in an abelian category, and
one value of `T` generates `P`.

## Main results

* `ComparisonTheorems.TCPresentation.isEquivalence_postcomp_of_embedding`: a balanced functor that is
  universal for an abelian category is universal for its subcategories with finite colimits.
* `ComparisonTheorems.TCPresentation.exists_equivalence_of_universal`: universal balanced functors are
  unique up to an equivalence of their targets.
* `ComparisonTheorems.TCPresentation.isEquivalence_postcomp`: relative tensor products.
* `ComparisonTheorems.TCPresentation.isEquivalence_postcomp_balanced`: composition in a diagram of the
  Morita 3-category.
-/

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Canon

namespace ComparisonTheorems.TCPresentation

section Generator

variable {P : Type u} [Category.{v} P] [Abelian P] {g : P}

/-- In an abelian category in which every object is reached jointly epimorphically by finitely
many morphisms out of `g`, every object is the cokernel of a morphism between finite sums of
copies of `g`. -/
theorem exists_cokernel_of_generator [HasFiniteBiproducts P]
    (hg : ∀ p : P, ∃ (n : ℕ) (s : Fin n → (g ⟶ p)),
      ∀ {Z : P} (f f' : p ⟶ Z), (∀ i, s i ≫ f = s i ≫ f') → f = f') (p : P) :
    ∃ (a b : ℕ) (f : (⨁ fun _ : Fin a ↦ g) ⟶ ⨁ fun _ : Fin b ↦ g) (π : _ ⟶ p) (w : f ≫ π = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ π w)) := by
  have key : ∀ q : P, ∃ (n : ℕ) (e : (⨁ fun _ : Fin n ↦ g) ⟶ q), Epi e := fun q ↦ by
    obtain ⟨n, s, hs⟩ := hg q
    exact ⟨n, biproduct.desc s, ⟨fun f f' h ↦ hs f f' fun i ↦ by
      simpa using congrArg (biproduct.ι (fun _ : Fin n ↦ g) i ≫ ·) h⟩⟩
  obtain ⟨b, π, hπ⟩ := key p
  obtain ⟨a, e, he⟩ := key (kernel π)
  exact ⟨a, b, e ≫ kernel.ι π, π, by rw [Category.assoc, kernel.condition, comp_zero],
    ⟨isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)) e rfl⟩⟩

variable {k : Type w} [Field k] [Linear k P]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]

/-- Let `Y` be a fully faithful right exact linear functor. A right exact linear functor that
sends a generator to the essential image of `Y` has all its values there. -/
theorem essImage_of_generator
    (hg : ∀ p : P, ∃ (n : ℕ) (s : Fin n → (g ⟶ p)),
      ∀ {Z : P} (f f' : p ⟶ Z), (∀ i, s i ≫ f = s i ≫ f') → f = f')
    {G : P ⥤ L} {Y : E ⥤ L} [Y.Full] [Y.Faithful] (hY : TensorCat.IsRightExactLinear k Y)
    (hG : TensorCat.IsRightExactLinear k G) (h : Y.essImage (G.obj g)) (p : P) :
    Y.essImage (G.obj p) := by
  have := Abelian.hasFiniteBiproducts (C := P)
  have := Abelian.hasFiniteBiproducts (C := L)
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := E)
  have key : ∀ n : ℕ, Y.essImage (G.obj (⨁ fun _ : Fin n ↦ g)) := fun n ↦ by
    obtain ⟨_, _, _⟩ := hY
    obtain ⟨_, _, _⟩ := hG
    obtain ⟨b, ⟨i⟩⟩ := h
    exact ⟨⨁ fun _ : Fin n ↦ b,
      ⟨Y.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ ↦ i) ≪≫ (G.mapBiproduct _).symm⟩⟩
  obtain ⟨a, b, f, π, w, ⟨hc⟩⟩ := exists_cokernel_of_generator hg p
  exact essImage_of_cokernel hY hG hc (key a) (key b)

end Generator

section Embedding

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]

/-- Let `T : M × N → P` be a balanced functor, one value of which generates `P`, and `Y : E ⥤ L`
a fully faithful right exact linear functor to an abelian category. If `T` is universal for the
target `L` then it is universal for the target `E`. -/
theorem isEquivalence_postcomp_of_embedding {T : Canon.BalancedFunctor k C M N P}
    (hT : (T.postcomp L).IsEquivalence) {m : M} {n : N}
    (hg : ∀ p : P, ∃ (a : ℕ) (s : Fin a → ((T.toFunctor.obj m).obj n ⟶ p)),
      ∀ {Z : P} (f f' : p ⟶ Z), (∀ i, s i ≫ f = s i ≫ f') → f = f')
    (Y : RightExactLinearFunctor k E L) [Y.obj.Full] [Y.obj.Faithful] :
    (T.postcomp E).IsEquivalence := by
  have hY : TensorCat.IsRightExactLinear k Y.obj :=
    ⟨Y.property.additive, Y.property.linear, Y.property.preservesFiniteColimits⟩
  let pre : RightExactLinearFunctor k P E ⥤ RightExactLinearFunctor k P L :=
    ObjectProperty.lift _
      ((rightExactLinearFunctors k).ι ⋙ (Functor.whiskeringRight P E L).obj Y.obj)
      fun H ↦ H.property.comp Y.property
  let post : BalancedFunctor k C M N E ⥤ BalancedFunctor k C M N L :=
    BalancedFunctor.postcompFunctor Y
  have hpost : T.postcomp E ⋙ post = pre ⋙ T.postcomp L := rfl
  have : pre.Faithful := ⟨fun {_ _} f f' h ↦ ObjectProperty.hom_ext _
    (((Functor.whiskeringRight P E L).obj Y.obj).map_injective (congrArg (fun t ↦ t.hom) h :))⟩
  have : pre.Full := ⟨fun {_ _} f ↦
    ⟨ObjectProperty.homMk (((Functor.whiskeringRight P E L).obj Y.obj).preimage f.hom),
      ObjectProperty.hom_ext _ (((Functor.whiskeringRight P E L).obj Y.obj).map_preimage f.hom)⟩⟩
  have : (T.postcomp E ⋙ post).Faithful := by rw [hpost]; infer_instance
  have : (T.postcomp E ⋙ post).Full := by rw [hpost]; infer_instance
  have := Functor.Faithful.of_comp (T.postcomp E) post
  have := Functor.Full.of_comp_faithful (T.postcomp E) post
  refine { essSurj := ⟨fun F ↦ ?_⟩ }
  let H := (T.postcomp L).objPreimage (post.obj F)
  let e : (T.postcomp L).obj H ≅ post.obj F := (T.postcomp L).objObjPreimageIso _
  have hH : TensorCat.IsRightExactLinear k H.obj :=
    ⟨H.property.additive, H.property.linear, H.property.preservesFiniteColimits⟩
  have himg := essImage_of_generator hg hY hH
    ⟨(F.toFunctor.obj m).obj n, ⟨⟨(e.inv.toNatTrans.app m).app n, (e.hom.toNatTrans.app m).app n,
      congrArg (fun t ↦ (BalancedTransformation.toNatTrans t |>.app m).app n) e.inv_hom_id,
      congrArg (fun t ↦ (BalancedTransformation.toNatTrans t |>.app m).app n) e.hom_inv_id⟩⟩⟩
  let G : P ⥤ E := Functor.essImage.liftFunctor H.obj Y.obj himg
  let i : G ⋙ Y.obj ≅ H.obj := Functor.essImage.liftFunctorCompIso H.obj Y.obj himg
  obtain ⟨h₁, h₂, h₃⟩ := isRightExactLinear_of_comp hY (hH.of_iso i.symm)
  let G' : RightExactLinearFunctor k P E := ⟨G, ⟨h₁, h₂, h₃⟩⟩
  exact ⟨G', ⟨post.preimageIso ((T.postcomp L).mapIso (X := pre.obj G')
    (ObjectProperty.isoMk _ i) ≪≫ e)⟩⟩

end Embedding

section Comparison

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]

/-- Two balanced functors each of which is universal for both targets differ by an equivalence of
their targets. -/
theorem exists_equivalence_of_universal (S : Canon.BalancedFunctor k C M N P)
    (T : Canon.BalancedFunctor k C M N Q) (hS : (S.postcomp P).IsEquivalence)
    (hS' : (S.postcomp Q).IsEquivalence) (hT : (T.postcomp Q).IsEquivalence)
    (hT' : (T.postcomp P).IsEquivalence) :
    ∃ G : RightExactLinearFunctor k P Q, G.obj.IsEquivalence ∧ Nonempty (S.postcompObj G ≅ T) := by
  let G := (S.postcomp Q).objPreimage T
  let e : S.postcompObj G ≅ T := (S.postcomp Q).objObjPreimageIso T
  let H := (T.postcomp P).objPreimage S
  let e' : T.postcompObj H ≅ S := (T.postcomp P).objObjPreimageIso S
  let one : RightExactLinearFunctor k P P := ⟨𝟭 P, ⟨inferInstance, inferInstance, inferInstance⟩⟩
  let one' : RightExactLinearFunctor k Q Q := ⟨𝟭 Q, ⟨inferInstance, inferInstance, inferInstance⟩⟩
  let i : (S.postcomp P).obj ⟨G.obj ⋙ H.obj, G.property.comp H.property⟩ ≅ (S.postcomp P).obj one :=
    (BalancedFunctor.postcompFunctor H).mapIso e ≪≫ e'
  let i' : (T.postcomp Q).obj ⟨H.obj ⋙ G.obj, H.property.comp G.property⟩ ≅
      (T.postcomp Q).obj one' :=
    (BalancedFunctor.postcompFunctor G).mapIso e' ≪≫ e
  exact ⟨G, (CategoryTheory.Equivalence.mk G.obj H.obj
    ((rightExactLinearFunctors k).ι.mapIso ((S.postcomp P).preimageIso i)).symm
    ((rightExactLinearFunctors k).ι.mapIso ((T.postcomp Q).preimageIso i'))).isEquivalence_functor,
    ⟨e⟩⟩

end Comparison

section Small

variable {k : Type w} [Field k]
  {C : Type w} [Category.{w} C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [IsFiniteCategory k C]
  {M : Type w} [Category.{w} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
  [IsFiniteCategory k M]
  {N : Type w} [Category.{w} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [IsFiniteCategory k N]
  {P : Type w} [Category.{w} P] [Abelian P] [Linear k P]

/-- A relative tensor product of small finite categories over a finite rigid category is universal
for every essentially small linear category `E` with finite colimits. -/
theorem isEquivalence_postcomp {T : Canon.BalancedFunctor k C M N P} (hT : T.IsRelativeTensor)
    (hM : ∀ m : M, Canon.IsRightExactLinear k (MonoidalRightAction.actionLeft C m))
    (hM' : ∀ c : C, Canon.IsRightExactLinear k (MonoidalRightAction.actionRight M c))
    (hN : ∀ c : C, Canon.IsRightExactLinear k (MonoidalLeftAction.actionLeft N c))
    (E : Type (w + 1)) [Category.{w} E] [EssentiallySmall.{w} E] [Preadditive E] [Linear k E]
    [HasFiniteColimits E] : (T.postcomp E).IsEquivalence := by
  have : ∀ m : M, (MonoidalRightAction.actionLeft C m).Additive := fun m ↦ (hM m).additive
  have : ∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms := fun m ↦ by
    have := (hM m).preservesFiniteColimits
    infer_instance
  have : ∀ c : C, (MonoidalRightAction.actionRight M c).Additive := fun c ↦ (hM' c).additive
  have : ∀ c : C, (MonoidalRightAction.actionRight M c).Linear k := fun c ↦ (hM' c).linear
  have : ∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive := fun c ↦ (hN c).additive
  have : ∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k := fun c ↦ (hN c).linear
  obtain ⟨U, hU, hU'⟩ := exists_projective_generator k M
  obtain ⟨V, hV, hV'⟩ := exists_projective_generator k N
  let x : BalancedPair k C M N := ⟨U, V⟩
  have : Projective x.fst := hU
  have : Projective x.snd := hV
  let Φ := BalancedPair.toModulesBalanced x
  have hΦ : Φ.IsRelativeTensor := BalancedPair.isRelativeTensor_toModulesBalanced x hU' hV'
  let := TensorCat.opLinear k (SmallModel.{w} E ⥤ ModuleCat.{w} k)
  let Y : RightExactLinearFunctor k E (CopresheafOp k E) :=
    ⟨toCopresheafOp k E, ⟨inferInstance, inferInstance, inferInstance⟩⟩
  have hE : (Φ.postcomp E).IsEquivalence :=
    isEquivalence_postcomp_of_embedding (hΦ (CopresheafOp k E))
      (BalancedPair.generator_jointly_epi x) Y
  have := FiniteAlgebraModules.isFiniteCategory k (BalancedPair.EndAlgebra x)
  obtain ⟨A, e, _, _⟩ :=
    FiniteCode.exists_equivalence k (FGModuleCat.{w} (BalancedPair.EndAlgebra x))
  let G : RightExactLinearFunctor k (FGModuleCat.{w} (BalancedPair.EndAlgebra x)) A.Obj :=
    ⟨e.inverse, ⟨inferInstance, inferInstance, inferInstance⟩⟩
  have : G.obj.IsEquivalence := inferInstanceAs e.inverse.IsEquivalence
  have hS (L : Type w) [Category.{w} L] [Abelian L] [Linear k L] :
      ((Φ.postcompObj G).postcomp L).IsEquivalence :=
    Φ.postcompObj_postcomp_isEquivalence G L
      (Φ.postcomp_isEquivalence_of_universeLift L (hΦ (UniverseLift.{w + 1, 0} L)))
  obtain ⟨H, _, ⟨i⟩⟩ := exists_equivalence_of_universal (Φ.postcompObj G) T (hS A.Obj) (hS P) (hT P)
    (hT A.Obj)
  have := (Φ.postcompObj G).postcompObj_postcomp_isEquivalence H E
    (Φ.postcompObj_postcomp_isEquivalence G E hE)
  refine Functor.isEquivalence_of_iso (F := ((Φ.postcompObj G).postcompObj H).postcomp E)
    (NatIso.ofComponents (fun K ↦ (BalancedFunctor.postcompFunctor K).mapIso i) fun {K K'} f ↦ ?_)
  apply BalancedFunctor.hom_ext
  ext m n
  exact (f.hom.naturality _).symm

end Small

section Collage

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B : Collage k P}

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- In a diagram of the Morita 3-category composition is universal for every essentially small
linear category `E` with finite colimits: composition with it is an equivalence from right exact
linear functors out of the cells from `i` to `l` to balanced functors out of the cells from `i` to
`j` and those from `j` to `l`. -/
theorem isEquivalence_postcomp_balanced (hB : B.IsMoritaDiagram) {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) (E : Type (w + 1)) [Category.{w} E] [EssentiallySmall.{w} E] [Preadditive E]
    [Linear k E] [HasFiniteColimits E] : ((B.balanced h h').postcomp E).IsEquivalence := by
  obtain ⟨_⟩ := hB.rigid j
  exact isEquivalence_postcomp (hB.universal h h') (B.rightExactLinear_left h le_rfl)
    (B.rightExactLinear_right h le_rfl) (B.rightExactLinear_left le_rfl h') E

end Collage

end ComparisonTheorems.TCPresentation

end
