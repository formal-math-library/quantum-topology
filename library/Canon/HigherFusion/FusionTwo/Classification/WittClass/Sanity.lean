import Canon.HigherFusion.FusionTwo.Classification.WittClass
import Canon.HigherFusion.FusionTwo.Classification.NondegenerateSpace.Sanity
import Canon.HigherFusion.FusionTwo.Classification.Witt.Sanity
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherFusion.FusionTwo.WittClassContexts
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CondensedContext
import Canon.Lemmas.FurtherNotions.ReverseBraiding
import Canon.Lemmas.FurtherProofs.MultifusionClassification.WittClass
import Canon.Lemmas.StatementNotions.Superspace.Homotopic
import Canon.TensorCat.SuperWittGroup.Sanity
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests for the class of a braided fusion category in the Witt space

* `BMF1C^ndeg(sVect)` and `Witt(sVect)` have models with a map `[-]` between them; the maps `[-]`
  between given models are those homotopic to one of them, and there can be several.
* `[-]` is given by any functorial contexts with the categories as endomorphisms of their units, and
  it sends the endomorphisms of the unit of any context on one object to this context.
* `[-]` sends two categories to one component exactly when they are super Witt equivalent.
* `[-]` is onto the components of the Witt space, which are several, and outside characteristic two
  it identifies super vector spaces with an inequivalent category.
* The map that sends a category to the delooping of its reverse, with the inverse braiding, is not
  `[-]`, and neither is the identity of the Witt space.
-/

namespace HigherFusion.WittClassSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TensorCat
  ShortProofs.HigherFusion.WittVertices FurtherNotions.ReverseBraiding

universe u

section

variable {k : Type u} [Field k]

variable (k) in
/-- The two superspaces have models with a map `[-]` between them. -/
theorem exists_isWittClass :
    ∃ (B W : Superspace.{u + 1}) (_ : SSet.KanComplex B.X) (_ : SSet.KanComplex W.X)
      (v : nondegenerateSpace k ⟶ B) (w : witt k ⟶ W) (Br : B ⟶ W), IsWittClass v w Br := by
  obtain ⟨B, W, hB, hW, v, w, Br, hv, hw, h⟩ := FurtherProofs.exists_kanReplacement_span
    (ofStrings k) (IdInvolution.superspaceMap (delooping k) delooping_map_parity ≫ wittClass k)
    (FurtherProofs.MultifusionClassification.isWeakEquivalence_ofStrings_nondegenerateSpace k)
  exact ⟨B, W, hB, hW, v, w, Br, hv, hw, h⟩

/-- The vertex of `BMF1C^ndeg(sVect)` at a category. -/
noncomputable def vertex (A : SVectNondegenerate k) : (nondegenerateSpace k).X _⦋0⦌ :=
  (ofStrings k).hom.app (op ⦋0⦌) (ComposableArrows.mk₀ A)

/-- The vertex of the Witt space at a context on one object. -/
noncomputable def wittVertex (X : WittContext.{u, u} k 0) : (witt k).X _⦋0⦌ :=
  ComposableArrows.mk₀ X

/-- Functorial contexts give the vertices at the contexts. -/
theorem contextClass_mk₀ {F : SVectNondegenerate k ⥤ WittContext.{u, u} k 0} (hF)
    (A : SVectNondegenerate k) :
    (contextClass F hF).hom.app (op ⦋0⦌) (ComposableArrows.mk₀ A) = wittVertex (F.obj A) :=
  ComposableArrows.ext₀ (congrArg (fun f => (WittContext.reindex f).obj (F.obj A))
    (Subsingleton.elim _ (id : Fin 1 → Fin 1)))

variable {B W : Superspace.{u + 1}} [SSet.KanComplex W.X] {v : nondegenerateSpace k ⟶ B}
  {w : witt k ⟶ W} {Br Br' : B ⟶ W}

/-- Between given models `[-]` is unique up to homotopy of maps of superspaces. -/
theorem isWittClass_unique (h : IsWittClass v w Br) (h' : IsWittClass v w Br') :
    Superspace.Homotopic Br Br' :=
  FurtherProofs.MultifusionClassification.homotopic_of_isWittClass h h'

/-- Composites of homotopic maps of superspaces are homotopic. -/
theorem homotopic_comp {X' X Y Y' : Superspace.{u}} [SSet.KanComplex Y.X] [SSet.KanComplex Y'.X]
    (e : X' ⟶ X) {f g : X ⟶ Y} (h : Superspace.Homotopic f g) (i : Y ⟶ Y') :
    Superspace.Homotopic (e ≫ f ≫ i) (e ≫ g ≫ i) := by
  have key (f : X ⟶ Y) : SSet.mapπ₀ (Superspace.mapSpacePre e Y')
      (SSet.mapπ₀ (Superspace.mapSpacePost X i) (SSet.π₀.mk (Superspace.toMapSpace f))) =
        SSet.π₀.mk (Superspace.toMapSpace (e ≫ f ≫ i)) := by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    rfl
  exact (key f).symm.trans ((congrArg (fun x => SSet.mapπ₀ (Superspace.mapSpacePre e Y')
    (SSet.mapπ₀ (Superspace.mapSpacePost X i) x)) h).trans (key g))

/-- The maps `[-]` between given models are the maps homotopic to one of them. -/
theorem isWittClass_iff_homotopic (h : IsWittClass v w Br) :
    IsWittClass v w Br' ↔ Superspace.Homotopic Br Br' := by
  refine ⟨fun h' => isWittClass_unique h h', fun h' => ⟨h.1, h.2, Eq.trans ?_ h.homotopic⟩⟩
  exact (homotopic_comp (ofStrings k ≫ v) h' (𝟙 W)).symm

/-- An equivalence of models of `Witt(sVect)` carries `[-]` to `[-]`. -/
theorem isWittClass_comp (h : IsWittClass v w Br) {W' : Superspace.{u + 1}} [SSet.KanComplex W'.X]
    {i : W ⟶ W'} (hi : HigherCat.IsEquivariantWeakEquivalence i) :
    IsWittClass v (w ≫ i) (Br ≫ i) :=
  ⟨h.1, h.2.comp hi, homotopic_comp (𝟙 _) h.homotopic i⟩

/-- An equivalence of models of `BMF1C^ndeg(sVect)` carries `[-]` to `[-]`. -/
theorem isWittClass_comp_left_iff {B' : Superspace.{u + 1}} {j : B ⟶ B'} {Br : B' ⟶ W}
    (hv : HigherCat.IsEquivariantWeakEquivalence v)
    (hj : HigherCat.IsEquivariantWeakEquivalence j) :
    IsWittClass v w (j ≫ Br) ↔ IsWittClass (v ≫ j) w Br :=
  ⟨fun ⟨_, hw, e⟩ => ⟨hv.comp hj, hw, by rwa [Category.assoc]⟩,
    fun ⟨_, hw, e⟩ => ⟨hv, hw, by rwa [Category.assoc] at e⟩⟩

/-- **No choice of contexts.** `[-]` is given by any functorial contexts with the categories as
endomorphisms of their units. -/
theorem isWittClass_iff_contextClass {F : SVectNondegenerate k ⥤ WittContext.{u, u} k 0} (hF)
    (η : 𝟭 (SVectNondegenerate k) ⟶ F ⋙ WittContext.endUnitFunctor)
    (hv : HigherCat.IsEquivariantWeakEquivalence v)
    (hw : HigherCat.IsEquivariantWeakEquivalence w) :
    IsWittClass v w Br ↔ Superspace.Homotopic (ofStrings k ≫ v ≫ Br) (contextClass F hF ≫ w) := by
  rw [isWittClass_iff hF η, and_iff_right hv, and_iff_right hw]

/-- **Endomorphisms of the unit.** `[-]` is the map that sends the endomorphisms of the unit of any
context on one object to the vertex at this context. -/
theorem isWittClass_iff_omega (hv : HigherCat.IsEquivariantWeakEquivalence v)
    (hw : HigherCat.IsEquivariantWeakEquivalence w) : IsWittClass v w Br ↔
      Superspace.Homotopic (omega k ≫ ofStrings k ≫ v ≫ Br) (wittClass k ≫ w) := by
  have e := homotopic_omega_contextClass positiveDelooping_map_parity (positiveUnit k) w
  rw [isWittClass_iff_contextClass positiveDelooping_map_parity (positiveUnit k) hv hw]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (congrArg (SSet.mapπ₀ (Superspace.mapSpacePre (omega k) W)) h).trans e
  · exact FurtherProofs.homotopic_of_precomp (omega k) (isEquivariantWeakEquivalence_omega k)
      (h.trans e.symm)

/-- Equivalent contexts lie in one component of the Witt space. -/
theorem π₀_mk_wittVertex_eq {X Y : WittContext.{u, u} k 0} (Φ : X ⟶ Y) :
    SSet.π₀.mk (wittVertex X) = SSet.π₀.mk (wittVertex Y) := by
  let x (X : WittContext.{u, u} k 0) : (wittVertices k).X _⦋0⦌ := ComposableArrows.mk₀ X
  have e (X : WittContext.{u, u} k 0) : (wittClass k).hom.app (op ⦋0⦌) (x X) = wittVertex X :=
    ComposableArrows.ext₀ (congrArg (fun f => (WittContext.reindex f).obj X)
      (Subsingleton.elim _ (id : Fin 1 → Fin 1)))
  have h : SSet.π₀.mk (x X) = SSet.π₀.mk (x Y) :=
    SSet.π₀.sound (SSet.Edge.mk (X := (wittVertices k).X) (ComposableArrows.mk₁ Φ)
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))
  rw [← e, ← e]
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ h).trans (SSet.mapπ₀_mk _ _))

/-- Every context with `A` as endomorphisms of its unit represents `[A]`. -/
theorem isWittClass_vertex (h : IsWittClass v w Br) {A : SVectNondegenerate k}
    {X : WittContext.{u, u} k 0} (f : A ⟶ WittContext.endUnit X) :
    SSet.π₀.mk (Br.hom.app (op ⦋0⦌) (v.hom.app (op ⦋0⦌) (vertex A))) =
      SSet.π₀.mk (w.hom.app (op ⦋0⦌) (wittVertex X)) := by
  have e := ((isWittClass_iff positiveDelooping_map_parity (positiveUnit k)).1 h).2.2
  refine (StatementNotions.Superspace.π₀_mk_eq_of_homotopic e (ComposableArrows.mk₀ A)).trans ?_
  refine (congrArg (fun x => SSet.π₀.mk (w.hom.app (op ⦋0⦌) x)) (contextClass_mk₀ _ A)).trans ?_
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ (π₀_mk_wittVertex_eq
    (positiveExtendHom f))).trans (SSet.mapπ₀_mk _ _))

/-- The contexts at two objects of a string of Witt equivalences lie in one component of the Witt
space. -/
theorem π₀_mk_wittVertex_reindex {n : ℕ} (Z : WittContext.{u, u} k n) (i j : Fin (n + 1)) :
    SSet.π₀.mk (wittVertex ((WittContext.reindex fun _ => i).obj Z)) =
      SSet.π₀.mk (wittVertex ((WittContext.reindex fun _ => j).obj Z)) :=
  have h (f g : Fin 1 → Fin (n + 1)) (e : f 0 = g 0) : f = g := funext fun a => by
    rwa [Subsingleton.elim a 0]
  SSet.π₀.sound (SSet.Edge.mk (X := (witt k).X)
    (ComposableArrows.mk₁ (𝟙 ((WittContext.reindex ![i, j]).obj Z)))
    (ComposableArrows.ext₀ (congrArg (fun f => (WittContext.reindex f).obj Z) (h _ _ rfl)))
    (ComposableArrows.ext₀ (congrArg (fun f => (WittContext.reindex f).obj Z) (h _ _ rfl))))

/-- **Witt equivalent categories have the same class.** `[-]` takes the same value on the categories
of any two objects of a string of Witt equivalences. -/
theorem isWittClass_vertex_eq (h : IsWittClass v w Br) {n : ℕ} (Z : WittContext.{u, u} k n)
    {i j : Fin (n + 1)} {A A' : SVectNondegenerate k}
    (f : A ⟶ WittContext.endUnit ((WittContext.reindex fun _ => i).obj Z))
    (f' : A' ⟶ WittContext.endUnit ((WittContext.reindex fun _ => j).obj Z)) :
    SSet.π₀.mk (Br.hom.app (op ⦋0⦌) (v.hom.app (op ⦋0⦌) (vertex A))) =
      SSet.π₀.mk (Br.hom.app (op ⦋0⦌) (v.hom.app (op ⦋0⦌) (vertex A'))) := by
  rw [isWittClass_vertex h f, isWittClass_vertex h f', ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk,
    π₀_mk_wittVertex_reindex Z i j]

/-- **The class in the super Witt group.** `[-]` takes the same value on two categories, up to
paths, exactly when they are super Witt equivalent. -/
theorem vertex_eq_iff [IsAlgClosed k] [CharZero k] (h : IsWittClass v w Br)
    {A A' : SVectNondegenerate k} :
    SSet.π₀.mk (Br.hom.app (op ⦋0⦌) (v.hom.app (op ⦋0⦌) (vertex A))) =
      SSet.π₀.mk (Br.hom.app (op ⦋0⦌) (v.hom.app (op ⦋0⦌) (vertex A'))) ↔
        IsSuperWittEquivalent k A.embedding A'.embedding := by
  rw [isWittClass_vertex h (toPositiveUnit A), isWittClass_vertex h (toPositiveUnit A'),
    ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, ← SVectNondegenerate.superClass_eq_iff,
    SVectNondegenerate.superClass_eq_of_hom (toPositiveUnit A),
    SVectNondegenerate.superClass_eq_of_hom (toPositiveUnit A')]
  exact (HigherCat.IsWeakEquivalence.bijective_mapπ₀
    h.isWeakEquivalence_right).1.eq_iff.trans superClassOfComponent_bijective.1.eq_iff.symm

/-- `[-]` is not constant on components. -/
theorem exists_vertex_ne [IsAlgClosed k] [CharZero k] (h : IsWittClass v w Br) :
    ∃ A A' : SVectNondegenerate k,
      SSet.π₀.mk (Br.hom.app (op ⦋0⦌) (v.hom.app (op ⦋0⦌) (vertex A))) ≠
        SSet.π₀.mk (Br.hom.app (op ⦋0⦌) (v.hom.app (op ⦋0⦌) (vertex A'))) := by
  obtain ⟨A, hA⟩ := SVectNondegenerate.exists_FPdimCat_eq k Nat.prime_three (by decide)
  obtain ⟨A', hA'⟩ := SVectNondegenerate.exists_FPdimCat_eq k Nat.prime_five (by decide)
  exact ⟨A, A', fun e => absurd (SVectNondegenerate.prime_eq_of_superClass_eq
    (SVectNondegenerate.superClass_eq_iff.2 ((vertex_eq_iff h).1 e)) Nat.prime_three
      Nat.prime_five hA hA') (by decide)⟩

/-- `[-]` is onto the components of the Witt space. -/
theorem surjective_mapπ₀ (h : IsWittClass v w Br) : Function.Surjective (SSet.mapπ₀ Br.hom) := by
  intro y
  obtain ⟨x, rfl⟩ :=
    (HigherCat.IsWeakEquivalence.bijective_mapπ₀ h.isWeakEquivalence_right).2 y
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  refine ⟨SSet.π₀.mk (v.hom.app (op ⦋0⦌) (vertex (WittContext.endUnit (x.obj 0)))), ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine (isWittClass_vertex h (𝟙 (WittContext.endUnit (x.obj 0)))).trans ?_
  exact congrArg (fun x => SSet.π₀.mk (w.hom.app (op ⦋0⦌) x)) (ComposableArrows.ext₀ rfl)

end

/-- The product with the space with two points and one path, on which `Bℤ/2` acts trivially. -/
noncomputable def double (W : Superspace.{u}) : Superspace.{u} where
  X := W.X ⊗ nerve (Codiscrete (ULift.{u} Bool))
  mod :=
    { smul := (α_ _ _ _).inv ≫ ModObj.smul (M := BZTwo.{u}.X) (X := W.X) ▷ _
      one_smul := by
        ext n ⟨a, x, e⟩
        exacts [HigherCat.oneApp_smulApp BZTwo.X W.X x, rfl]
      mul_smul := by
        ext n ⟨⟨a, b⟩, x, e⟩
        exacts [HigherCat.mulApp_smulApp BZTwo.X W.X a b x, rfl] }

/-- The inclusion at one of the two points. -/
noncomputable def atPoint (W : Superspace.{u}) (b : Bool) : W ⟶ double W where
  hom := lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ ⟨⟨b⟩⟩))
  isModHom := ⟨by ext n x; rfl⟩

/-- It is an equivalence. -/
theorem isWeakEquivalence_atPoint (W : Superspace.{u}) (b : Bool) :
    HigherCat.IsEquivariantWeakEquivalence (atPoint W b) :=
  .of_comp_right (((HigherCat.isWeakEquivalence_toUnit_nerve_codiscrete _).tensor_left W.X).comp
    (HigherCat.isWeakEquivalence_of_isIso (ρ_ W.X).hom)) (HigherCat.isWeakEquivalence_id W.X)

instance kanComplex_double (W : Superspace.{u}) [SSet.KanComplex W.X] :
    SSet.KanComplex (double W).X := by
  let : Groupoid (Codiscrete (ULift.{u} Bool)) := { inv := fun _ => default }
  have := HigherCat.kanComplex_nerve_of_groupoid (Codiscrete (ULift.{u} Bool))
  exact HigherCat.kanComplex_tensor _ _

/-- The two inclusions are homotopic. -/
theorem homotopic_atPoint {V W : Superspace.{u}} [SSet.KanComplex W.X] (f : V ⟶ W) (b b' : Bool) :
    Superspace.Homotopic (f ≫ atPoint W b) (f ≫ atPoint W b') := by
  let e : (nerve (Codiscrete (ULift.{u} Bool)) : SSet.{u}) _⦋1⦌ :=
    ComposableArrows.mk₁ (default : (⟨⟨b⟩⟩ : Codiscrete (ULift.{u} Bool)) ⟶ ⟨⟨b'⟩⟩)
  refine FurtherProofs.homotopic_of_equivariant (f.hom ⊗ₘ SSet.yonedaEquiv.symm e) ?_ ?_
    fun n z x s => ?_
  · ext n x
    rfl
  · ext n x
    rfl
  · exact Prod.ext ((HigherCat.isModHom_iff_smulApp _ _ _ f.hom).1 inferInstance n z x) rfl

/-- **Homotopy and not equality.** Between some models `[-]` sends no category to the image of a
context, only to a vertex in its component. -/
theorem exists_isWittClass_ne (k : Type u) [Field k] :
    ∃ (B W : Superspace.{u + 1}) (_ : SSet.KanComplex W.X) (v : nondegenerateSpace k ⟶ B)
      (w : witt k ⟶ W) (Br : B ⟶ W), IsWittClass v w Br ∧ ∀ x y,
        Br.hom.app (op ⦋0⦌) (v.hom.app (op ⦋0⦌) x) ≠ w.hom.app (op ⦋0⦌) y := by
  obtain ⟨B, W, -, hW, v, w, Br, h⟩ := exists_isWittClass k
  refine ⟨B, double W, inferInstance, v, w ≫ atPoint W false, Br ≫ atPoint W true,
    (isWittClass_iff_homotopic (isWittClass_comp h (isWeakEquivalence_atPoint W false))).2
      (homotopic_atPoint Br _ _), fun x y e => ?_⟩
  exact Bool.false_ne_true (congrArg (fun z => (show ComposableArrows
    (Codiscrete (ULift.{u + 1} Bool)) 0 from z.2).obj 0 |>.as.down) e).symm

/-- Outside characteristic two `[-]` identifies two categories that are not equivalent. -/
theorem not_injective_mapπ₀ {k : Type 1} [Field k] (h2 : (2 : k) ≠ 0) {B W : Superspace.{2}}
    [SSet.KanComplex W.X] {v : nondegenerateSpace k ⟶ B} {w : witt k ⟶ W} {Br : B ⟶ W}
    (h : IsWittClass v w Br) : ¬ Function.Injective (SSet.mapπ₀ Br.hom) := by
  intro hinj
  obtain ⟨Z, -, -, hne⟩ := WittContextSanity.exists_inequivalent_ends k h2
  let A (i : Fin 2) : SVectNondegenerate.{1} k :=
    WittContext.endUnit ((WittContext.reindex fun _ : Fin 1 => i).obj Z)
  have hB : SSet.π₀.mk (v.hom.app (op ⦋0⦌) (vertex (A 0))) =
      SSet.π₀.mk (v.hom.app (op ⦋0⦌) (vertex (A 1))) := hinj (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact isWittClass_vertex_eq h Z (𝟙 (A 0)) (𝟙 (A 1)))
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk] at hB
  obtain ⟨f⟩ := SVectNondegenerateSanity.nonempty_hom_symm
    ((NondegenerateSpaceSanity.π₀_mk_eq_iff _ _).1
      ((HigherCat.IsWeakEquivalence.bijective_mapπ₀ h.isWeakEquivalence_left).1 hB))
  exact hne f.functor f.braided f.equivalence.2.2.essSurj

/-- **A non-example.** Outside characteristic two the identity of the Witt space is not `[-]`: the
Witt space is no model of `BMF1C^ndeg(sVect)` by `[-]`. -/
theorem not_isWittClass_id {k : Type 1} [Field k] (h2 : (2 : k) ≠ 0) {B W : Superspace.{2}}
    [SSet.KanComplex W.X] {v : nondegenerateSpace k ⟶ B} {w : witt k ⟶ W} {Br : B ⟶ W} :
    ¬ IsWittClass (v ≫ Br) w (𝟙 W) := fun h => not_injective_mapπ₀ h2 h fun a b hab => by
  rwa [show (𝟙 W : W ⟶ W).hom = 𝟙 W.X from rfl, SSet.mapπ₀_id_apply, SSet.mapπ₀_id_apply] at hab

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.isFusion
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.embAdditive
  SuperBraidedFusionCat.embLinear SuperBraidedFusionCat.embFull
  SuperBraidedFusionCat.embFaithful in
/-- Some category is not Witt equivalent over `sVect` to its reverse, with the inverse braiding. -/
theorem exists_superClass_reverse_ne :
    ∃ A : SVectNondegenerate ℂ, A.superClass ≠ (reverseObj A).superClass := by
  obtain ⟨D, hD, hne⟩ := SuperWittGroupSanity.exists_superWittClass_ne_inv
  obtain ⟨A, h⟩ := SVectNondegenerate.exists_isBraidedEquivalent
    (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D)
  have h₁ : A.superClass = SuperBraidedFusionCat.superClass D :=
    SuperBraidedFusionCat.superClass_eq_of_isBraidedEquivalent
      ((exists_isBraidedEquivalent_superBraidedFusionCat
        A.essImage_embedding).choose_spec.trans h)
  have h₂ : (reverseObj A).superClass = SuperBraidedFusionCat.superClass D.reverse :=
    SuperBraidedFusionCat.superClass_eq_of_isBraidedEquivalent
      ((exists_isBraidedEquivalent_superBraidedFusionCat
        (reverseObj A).essImage_embedding).choose_spec.trans h.reverse)
  refine ⟨A, fun e => hne ?_⟩
  rw [h₁, h₂, SuperBraidedFusionCat.superClass_eq_iff, ← SuperWittGroupSanity.cls_eq_iff,
    SuperWittGroupSanity.cls_reverse] at e
  exact e

/-- **The direction of the braiding.** The map that sends every category to the delooping of its
reverse, with the inverse braiding, is not `[-]`. -/
theorem exists_not_isWittClass_reverse :
    ∃ (B W : Superspace.{1}) (_ : SSet.KanComplex W.X) (v : nondegenerateSpace ℂ ⟶ B)
      (w : witt ℂ ⟶ W) (Br : B ⟶ W), HigherCat.IsEquivariantWeakEquivalence v ∧
        HigherCat.IsEquivariantWeakEquivalence w ∧ Superspace.Homotopic (ofStrings ℂ ≫ v ≫ Br)
          (contextClass (reverse ℂ ⋙ positiveDelooping ℂ)
            (fun A => positiveDelooping_map_parity (reverseObj A)) ≫ w) ∧
              ¬ IsWittClass v w Br := by
  obtain ⟨B, W, -, hW, v, w, Br, hv, hw, h⟩ := FurtherProofs.exists_kanReplacement_span
    (ofStrings ℂ) (contextClass (reverse ℂ ⋙ positiveDelooping ℂ) fun A =>
      positiveDelooping_map_parity (reverseObj A))
    (FurtherProofs.MultifusionClassification.isWeakEquivalence_ofStrings_nondegenerateSpace ℂ)
  refine ⟨B, W, hW, v, w, Br, hv, hw, h, fun h' => ?_⟩
  obtain ⟨A, hA⟩ := exists_superClass_reverse_ne
  have e := (isWittClass_vertex h' (toPositiveUnit A)).symm.trans
    ((StatementNotions.Superspace.π₀_mk_eq_of_homotopic h (ComposableArrows.mk₀ A)).trans
      (congrArg (fun x => SSet.π₀.mk (w.hom.app (op ⦋0⦌) x)) (contextClass_mk₀ _ A)))
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk] at e
  have e' := congrArg superClassOfComponent ((HigherCat.IsWeakEquivalence.bijective_mapπ₀ hw).1 e)
  exact hA ((SVectNondegenerate.superClass_eq_of_hom (toPositiveUnit A)).trans
    (e'.trans (SVectNondegenerate.superClass_eq_of_hom (toPositiveUnit (reverseObj A))).symm))

end HigherFusion.WittClassSanity
