import Canon.Lemmas.ComplementaryLemmas.Quasicategory.SimplicialPowers
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Lines
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Sheaves
import Canon.Lemmas.ComplementaryLemmas.Spectral.StrictTensorGroup

/-!
# The Picard spaces of finite sets

All line bundles on a finite set are trivial, so that the Picard space is the classifying space of
the group of invertible functions.

## Main definitions

* `ComplementaryLemmas.Spectral.FiniteSets.picardSpaces`: the Picard spaces.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets

variable (k : Type w) [Field k]

/-- The group of invertible functions on a finite set. -/
def functions : FintypeCat.Skeleton.{w}ᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj X := AddCommGrpCat.of (InvertibleFunctions k (ULift.{w} (Fin X.unop.len)))
  map f := AddCommGrpCat.ofHom
    { toFun a := .ofMul (a.toMul ∘ f.unop)
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The classifying spaces of the groups of invertible functions. -/
def lineGroups : FintypeCat.Skeleton.{w}ᵒᵖ ⥤ FinBasedSet.Skel ⥤ kanComplexNerve.KanCat.{w} :=
  functions k ⋙ classifyingSpace ⋙ kanPowers

/-- The sum of two simplices of the classifying space acts by the tensor product. -/
theorem actionChain_map_fold {T : Type w} {d : SimplexCategory}
    (a : Fin 2 → ClassifyingSimplex (InvertibleFunctions k T) d) :
    actionChain (lineAction k T) ((powers _).map (FinBasedSet.fold 2) a (0 : Fin 1)).1 =
      (actionChain (lineAction k T) ((powers _).map (FinBasedSet.rho 2 0) a (0 : Fin 1)).1).prod'
        (actionChain (lineAction k T) ((powers _).map (FinBasedSet.rho 2 1) a (0 : Fin 1)).1) ⋙
          VectorBundle.tensor := by
  rw [powers_map_fold, powers_map_rho, powers_map_rho, Fin.sum_univ_two, tensor_actionChain]
  rfl

/-- The classifying spaces of the groups of invertible functions are commutative groups. -/
theorem isSegalCommGroup_lineGroups (X) : IsSegalCommGroup
    (segalNerve.{w, w + 1} ((lineGroups k).obj X) ≫ CoherentNerve.ofNerve _) :=
  isSegalCommGroup_kanPowers _

variable {k} (K : ∀ X : (sheaves k).dmStacks _⦋0⦌, ((sheaves k).qcoh X).Subcomplex)
  (hK : ∀ X {d} (x : (nerve (VectorBundle k (Points X))).obj d), x ∈ (K X).obj d ↔
    ∃ c : ClassifyingSimplex (InvertibleFunctions k (Points X)) d.unop,
      actionChain (lineAction k (Points X)) c.1 = x)

include hK in
/-- Tensor products of line bundles are line bundles. -/
theorem range_tensor_le (X : (sheaves k).dmStacks _⦋0⦌) :
    Subcomplex.range (((K X).ι ⊗ₘ (K X).ι) ≫ (sheaves k).tensor X) ≤ K X := by
  rintro d _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
  obtain ⟨c, rfl⟩ := (hK X x).1 hx
  obtain ⟨c', rfl⟩ := (hK X y).1 hy
  exact (hK X _).2 ⟨c + c', (tensor_actionChain c.1 c'.1).symm⟩

include hK in
/-- Pullbacks of line bundles are line bundles. -/
theorem le_preimage_pullback {U X : (sheaves k).dmStacks _⦋0⦌} (f : Edge U X) :
    K X ≤ (K U).preimage ((sheaves k).pullback f) := fun d x hx => by
  obtain ⟨c, rfl⟩ := (hK X x).1 hx
  exact (hK U _).2 ⟨(classifyingSpace.map ((functions k).map (nerve.homEquiv f).op)).app d c, rfl⟩

variable [∀ X, KanComplex (K X : SSet.{w})]

/-- The space of line bundles on a finite set is the classifying space of the group of invertible
functions. -/
def linesIso (X : (sheaves k).dmStacks _⦋0⦌) :
    ((lineGroups k).obj (op (nerveEquiv X))).obj (show FinBasedSet.Skel from (1 : ℕ)) ≅
      ⟨K X, inferInstance⟩ :=
  ObjectProperty.isoMk _ (firstPower _ ≪≫ @asIso _ _ _ _
    (Subcomplex.lift (actionMap (lineAction k (Points X))) (by
      rintro d _ ⟨c, rfl⟩
      exact (hK X _).2 ⟨c, rfl⟩))
    (isIso_lift_actionMap (lineAction_injective k _) _ fun hx => (hK X _).1 hx))

/-- The spaces of line bundles on finite sets, with the tensor product. -/
def lineGroup : (sheaves k).TensorGroup K :=
  strictTensorGroup (C := sheaves k) (𝟙 (nerve FintypeCat.Skeleton.{w}))
    (isSegalCommGroup_lineGroups k) (linesIso K hK) (range_tensor_le K hK)
    (fun X => nonempty_homotopy_of_eq (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _
      fun (a : Fin 2 → ClassifyingSimplex (InvertibleFunctions k (Points X)) d.unop) =>
        Subtype.ext (actionChain_map_fold k a))))
    (le_preimage_pullback K hK) fun _ => rfl

/-- The edge of a morphism has an inverse exactly when the morphism is an isomorphism. -/
theorem nonempty_invStruct_iff {V : Type w} [Category.{w} V] (y : (nerve V) _⦋1⦌) :
    Nonempty (Edge.mk' y).InvStruct ↔ IsIso (ComposableArrows.hom (n := 1) y) :=
  ⟨fun ⟨I⟩ => (congrArg (fun F : ComposableArrows V 1 => IsIso F.hom)
    (nerve.mk₁_homEquiv_apply (Edge.mk' y))).mp
      ((InfinityCat.isInvertibleEdge_iff_isIso_homEquiv _).1
        (InfinityCat.CoreKan.isInvertibleEdge_of_invStruct I)),
  fun h => ((InfinityCat.isInvertibleEdge_iff_isIso_homEquiv _).2
    ((congrArg (fun F : ComposableArrows V 1 => IsIso F.hom)
      (nerve.mk₁_homEquiv_apply (Edge.mk' y))).mpr h)).nonempty_invStruct⟩

/-- The equivalences between trivial line bundles are the simplices of the classifying space. -/
theorem mem_equivalenceCore_iff {T : Type w} {S : (nerve (VectorBundle k T)) _⦋0⦌ → Prop}
    (hS : ∀ L, S L ↔ nerveEquiv L = VectorBundle.unit k T) {d : SimplexCategoryᵒᵖ}
    (x : (nerve (VectorBundle k T)).obj d) : x ∈ ((nerve _).equivalenceCore S).obj d ↔
      ∃ c : ClassifyingSimplex (InvertibleFunctions k T) d.unop,
        actionChain (lineAction k T) c.1 = x := by
  refine ⟨fun hx => exists_actionChain_eq exists_lineAction_eq (fun i => ?_) fun i => ?_, ?_⟩
  · exact (hS _).1 (hx.1 (SimplexCategory.const _ _ i))
  · exact (nonempty_invStruct_iff _).1 (hx.2 (SimplexCategory.mkOfLe 0 i (Fin.zero_le i)))
  · rintro ⟨c, rfl⟩
    exact ⟨fun f => (hS _).2 rfl, fun f => (nonempty_invStruct_iff _).2 (isIso_action _ _)⟩

/-- The line bundles have rank one. -/
theorem isLineBundle_iff {X : (sheaves k).dmStacks _⦋0⦌}
    (L : (nerve (VectorBundle k (Points X))) _⦋0⦌) :
    (sheaves k).IsLineBundle X L ↔ nerveEquiv L = VectorBundle.unit k (Points X) := by
  refine ⟨fun ⟨U, f, hf, h⟩ => VectorBundle.ext fun x => ?_, fun h => ⟨X, Edge.id X,
    (sheaves k).isEtaleSurjection_id X, areEquivalent_of_eq (nerveEquiv.injective
      (VectorBundle.ext fun x => congrArg (fun E => E.rank (pointsMap (Edge.id X) x)) h))⟩⟩
  obtain ⟨u, rfl⟩ := hf x
  exact congrArg (fun E => (nerveEquiv E).rank u) (eq_of_areEquivalent h)

/-- The invertible sheaves have rank one. -/
theorem isInvertibleSheaf_iff {X : (sheaves k).dmStacks _⦋0⦌}
    (L : (nerve (VectorBundle k (Points X))) _⦋0⦌) :
    (sheaves k).IsInvertibleSheaf X L ↔ nerveEquiv L = VectorBundle.unit k (Points X) :=
  ⟨fun ⟨_, h⟩ => VectorBundle.ext fun x => Nat.eq_one_of_mul_eq_one_right
    (congrArg (fun E => (nerveEquiv E).rank x) (eq_of_areEquivalent h)),
  fun h => ⟨(sheaves k).structureSheaf X, areEquivalent_of_eq (nerveEquiv.injective
    (VectorBundle.ext fun x => congrArg (fun E => E.rank x * 1) h))⟩⟩

variable (k) in
/-- **The Picard spaces of finite sets.** -/
def picardSpaces : (sheaves k).PicardSpaces where
  pic := lineGroup (sheaves k).lineBundles fun _ _ => mem_equivalenceCore_iff isLineBundle_iff
  picNatural := lineGroup (sheaves k).invertibleSheaves fun _ _ =>
    mem_equivalenceCore_iff isInvertibleSheaf_iff

end ComplementaryLemmas.Spectral.FiniteSets

end
