import Canon.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
import Canon.Lemmas.AlgebraicTopology.ModelCategory.SetArrows
import Canon.Lemmas.AlgebraicTopology.ModelCategory.TwoPoint
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Lattice

universe w v u v₁ u₁

open CategoryTheory Limits
open MorphismProperty HomotopicalAlgebra

namespace HomotopicalAlgebra.ModelCategory.IsCombinatorial

variable (M : Type u) [Category.{v} M]
variable [ModelCategory M] [IsCombinatorial.{w} M]

/-- Since a combinatorial model category is locally presentable, all its `w`-small colimits
exist. -/
theorem hasColimitsOfSize :
    HasColimitsOfSize.{w, w} M := by
  have lp : IsLocallyPresentable.{w} M := IsCombinatorial.isLocallyPresentable
  obtain ⟨_, _, hc⟩ := IsLocallyPresentable.exists_cardinal.{w} M
  exact hc.toHasColimitsOfSize

/-- Generating trivial cofibrations exist in any combinatorial model category: there is a set `S`
of trivial cofibrations which permits the small object argument and for which the maps with the
right lifting property against `S` are precisely the fibrations. -/
theorem exists_generatingTrivialCofibrations :
    ∃ S : MorphismProperty M, S ≤ trivialCofibrations M ∧
      HasSmallObjectArgument.{w} S ∧ S.rlp = fibrations M := by
  have cg : MorphismProperty.IsCofibrantlyGenerated.{w} (trivialCofibrations M)
      (fibrations M) := IsCombinatorial.isCofibrantlyGenerated_trivialCofibrations
  obtain ⟨S, soa, hl, hr⟩ := cg.exists_generators
  refine ⟨S, ?_, soa, hr⟩
  calc
    S ≤ S.rlp.llp := S.le_llp_rlp
    _ = trivialCofibrations M := hl

/-- Generating cofibrations exist in any combinatorial model category: there is a set `S` of
cofibrations which permits the small object argument and for which the maps with the right lifting
property against `S` are precisely the trivial fibrations. -/
theorem exists_generatingCofibrations :
    ∃ S : MorphismProperty M, S ≤ cofibrations M ∧
      HasSmallObjectArgument.{w} S ∧ S.rlp = trivialFibrations M := by
  have cg : MorphismProperty.IsCofibrantlyGenerated.{w} (cofibrations M)
      (trivialFibrations M) := IsCombinatorial.isCofibrantlyGenerated_cofibrations
  obtain ⟨S, soa, hl, hr⟩ := cg.exists_generators
  refine ⟨S, ?_, soa, hr⟩
  calc
    S ≤ S.rlp.llp := S.le_llp_rlp
    _ = cofibrations M := hl

end HomotopicalAlgebra.ModelCategory.IsCombinatorial

namespace HomotopicalAlgebra.ModelCategory

section Degenerate

/-- A degenerate model structure on `Type u`. Its cofibrations are the isomorphisms, while all
maps count both as fibrations and as weak equivalences. -/
abbrev degenerateType :
    ModelCategory (Type u) where
  categoryWithFibrations := ⟨⊤⟩
  categoryWithCofibrations := ⟨isomorphisms (Type u)⟩
  categoryWithWeakEquivalences := ⟨(⊤ : MorphismProperty (Type u))⟩
  cm2 :=
    (inferInstance : MorphismProperty.HasTwoOutOfThreeProperty (⊤ : MorphismProperty (Type u)))
  cm3a := ⟨fun _ _ ↦ trivial⟩
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := by
    dsimp [cofibrations]
    infer_instance
  cm4a k r hk _ _ := by
    have : IsIso k := hk.mem
    infer_instance
  cm4b k r hk _ _ := by
    have : IsIso k := hk.mem
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, by simp, ⟨isomorphisms.infer_property _, trivial⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, by simp, isomorphisms.infer_property _, ⟨trivial, trivial⟩⟩⟩⟩

attribute [local instance] ModelCategory.degenerateType

/-- Degenerate case: the model structure `degenerateType` is combinatorial. Indeed `Type u` is
locally `u`-presentable, and the empty class `⊥` generates both factorization systems, because
`⊥⧄ = ⊤` and `⧄⊤` consists of the isomorphisms. -/
theorem isCombinatorial_degenerateType :
    IsCombinatorial.{u} (Type u) := by
  have rlp_bot : (⊥ : MorphismProperty (Type u)).rlp = ⊤ := by
    ext _ _ p
    exact iff_of_true (fun _ _ _ e ↦ e.elim) trivial
  have llp_top : (⊤ : MorphismProperty (Type u)).llp = isomorphisms (Type u) := by
    ext A B k
    constructor
    · intro hk
      -- lifting `k` against itself produces an inverse
      have self_lift := hk k trivial
      have square : CommSq (𝟙 A) k k (𝟙 B) :=
        ⟨(Category.id_comp k).trans (Category.comp_id k).symm⟩
      have hiso : IsIso k := ⟨⟨square.lift, square.fac_left, square.fac_right⟩⟩
      exact hiso
    · intro hk _ _ r _
      have hiso : IsIso k := hk
      infer_instance
  have llp_rlp_bot : (⊥ : MorphismProperty (Type u)).rlp.llp = isomorphisms _ := by
    rw [rlp_bot, llp_top]
  have soa : HasSmallObjectArgument.{u} (⊥ : MorphismProperty (Type u)) := by
    let least := Cardinal.orderBotAleph0OrdToType.{u}
    have reg := Cardinal.fact_isRegular_aleph0
    exact ⟨⟨_, reg, inferInstance,
      { isSmall := ⟨⟨⟨PEmpty, ⟨@Equiv.equivPEmpty _ ⟨fun x ↦ x.2⟩⟩⟩⟩⟩
        preservesColimit := fun _ e ↦ e.elim }⟩⟩
  refine ⟨inferInstance, ⟨⊥, soa, llp_rlp_bot, ?_⟩, ⟨⊥, soa, ?_, rlp_bot⟩⟩
  · rw [rlp_bot]
    exact (inf_top_eq _).symm
  · rw [llp_rlp_bot]
    exact (inf_top_eq _).symm

end Degenerate

end HomotopicalAlgebra.ModelCategory

namespace CategoryTheory.MorphismProperty

variable {E : Type u} [Category.{v} E]
variable (I : Type u₁) [Category.{v₁} I]
variable [HasCoproducts.{v₁} E]

/-- Riehl's Lemma 11.1.5 for the projective generators: the maps of `E^I` lifting on the right
against all `I(x, -) · k` with `k` in `S` are those whose every component lifts on the right
against `S`. -/
theorem rlp_projectiveGenerators (S : MorphismProperty E) :
    (S.projectiveGenerators I).rlp = S.rlp.functorCategory I := by
  ext X Y ψ
  constructor
  · intro hψ x A B k hk
    have sol := hψ _ ⟨x, strictMap.map hk⟩
    exact ((evaluationAdjunctionRight E x).hasLiftingProperty_iff k ψ).mp sol
  · rintro hψ _ _ _ ⟨x, ⟨hk⟩⟩
    exact ((evaluationAdjunctionRight E x).hasLiftingProperty_iff _ ψ).mpr (hψ x _ hk)

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

section Level

variable (M : Type u) [Category.{v} M]
variable [ModelCategory M]

/-- Taking `𝟭 M` as the only level functor (that is, diagrams on the terminal category), the
projective classes recover the weak equivalences, fibrations and cofibrations of `M`. -/
theorem projective_id :
    levelWeakEquivalences (fun (_ : Unit) ↦ 𝟭 M) = weakEquivalences M ∧
      levelFibrations (fun (_ : Unit) ↦ 𝟭 M) = fibrations M ∧
        levelProjectiveCofibrations (fun (_ : Unit) ↦ 𝟭 M) = cofibrations M := by
  have hW : levelWeakEquivalences (fun (_ : Unit) ↦ 𝟭 M) = weakEquivalences M := by
    ext _ _ f
    exact ⟨fun hf ↦ hf (), fun hf _ ↦ hf⟩
  have hF : levelFibrations (fun (_ : Unit) ↦ 𝟭 M) = fibrations M := by
    ext _ _ f
    exact ⟨fun hf ↦ hf (), fun hf _ ↦ hf⟩
  refine ⟨hW, hF, ?_⟩
  rw [levelProjectiveCofibrations, hW, hF]
  exact trivialFibrations_llp (C := M)

/-- Taking `𝟭 M` as the only level functor, the injective classes recover the cofibrations and
the fibrations of `M`. -/
theorem injective_id :
    levelCofibrations (fun (_ : Unit) ↦ 𝟭 M) = cofibrations M ∧
      injectiveFibrations (fun (_ : Unit) ↦ 𝟭 M) = fibrations M := by
  have hC : levelCofibrations (fun (_ : Unit) ↦ 𝟭 M) = cofibrations M := by
    ext _ _ f
    exact ⟨fun hf ↦ hf (), fun hf _ ↦ hf⟩
  refine ⟨hC, ?_⟩
  rw [injectiveFibrations, (projective_id M).1, hC]
  exact trivialCofibrations_rlp (C := M)

variable (J : Type u₁) [Category.{v₁} J]

/-- Weak equivalences of `M^J` are detected pointwise: `φ` is one exactly when each `φ.app j` is
a weak equivalence of `M`. -/
theorem diagramWeakEquivalences_iff {X Y : J ⥤ M} (φ : X ⟶ Y) :
    diagramWeakEquivalences J φ ↔ ∀ j, weakEquivalences M (φ.app j) :=
  Iff.rfl

/-- Fibrations of `M^J` are detected pointwise: `φ` is one exactly when each `φ.app j` is a
fibration of `M`. -/
theorem diagramFibrations_iff {X Y : J ⥤ M} (φ : X ⟶ Y) :
    diagramFibrations J φ ↔ ∀ j, fibrations M (φ.app j) :=
  Iff.rfl

/-- If the level functors are the evaluations of `M^J`, a level weak equivalence is the same as a
pointwise weak equivalence. -/
theorem levelWeakEquivalences_evaluation_iff {X Y : J ⥤ M} (φ : X ⟶ Y) :
    levelWeakEquivalences (evaluation J M).obj φ ↔ ∀ j, weakEquivalences M (φ.app j) :=
  Iff.rfl

/-- If the level functors are the evaluations of `M^J`, a level fibration is the same as a
pointwise fibration. -/
theorem levelFibrations_evaluation_iff {X Y : J ⥤ M} (φ : X ⟶ Y) :
    levelFibrations (evaluation J M).obj φ ↔ ∀ j, fibrations M (φ.app j) :=
  Iff.rfl

variable [HasCoproducts.{v₁} M]

/-- The maps `J(j, -) · c`, for `c` a cofibration of `M`, generate the projective cofibrations
of `M^J`, which form the left lifting class of the maps lifting against all of them. -/
theorem projectiveCofibrations_eq_llp_rlp :
    levelProjectiveCofibrations (evaluation J M).obj =
      ((cofibrations M).projectiveGenerators J).rlp.llp := by
  rw [levelProjectiveCofibrations, rlp_projectiveGenerators, cofibrations_rlp (C := M)]
  congr 1
  ext X Y ψ
  rw [inf_iff]
  constructor
  · rintro ⟨hF, hW⟩ j
    exact (inf_iff _ _ _).2 ⟨hF j, hW j⟩
  · intro hψ
    exact ⟨fun j ↦ ((inf_iff _ _ _).1 (hψ j)).1, fun j ↦ ((inf_iff _ _ _).1 (hψ j)).2⟩

/-- For a cofibration `c` of `M`, the generator `J(j, -) · c` is itself a projective cofibration
of `M^J`. -/
theorem projectiveGenerators_le_projectiveCofibrations : (cofibrations M).projectiveGenerators J ≤
    levelProjectiveCofibrations (evaluation J M).obj := by
  rw [projectiveCofibrations_eq_llp_rlp M J]
  exact le_llp_rlp _

/-- Injective fibrations of `M^J` are in particular pointwise fibrations. -/
theorem injectiveFibrations_le_functorCategory : injectiveFibrations (evaluation J M).obj ≤
    (fibrations M).functorCategory J := by
  intro X Y ψ hψ x
  have key : (trivialCofibrations M).rlp (ψ.app x) := by
    intro A B k hk
    -- each component of `J(x, -) · k` is a coproduct of copies of `k`
    have copies : ∀ y, trivialCofibrations M (((evaluationLeftAdjoint M x).map k).app y) :=
      fun y ↦ IsStableUnderColimitsOfShape.condition
        (W := trivialCofibrations M) (J := Discrete (x ⟶ y))
        (Discrete.functor fun _ ↦ A) (Discrete.functor fun _ ↦ B) _ _
        (colimit.isColimit _) (colimit.isColimit _)
        (Discrete.natTrans fun _ ↦ k) (fun _ ↦ hk) _
        (fun ⟨a⟩ ↦ Sigma.ι_desc (fun a ↦ k ≫ Sigma.ι (fun _ : x ⟶ y ↦ B) a) a)
    refine ((evaluationAdjunctionRight M x).hasLiftingProperty_iff k ψ).1 (hψ _ ?_)
    rw [inf_iff]
    constructor
    · intro y
      exact ((inf_iff _ _ _).1 (copies y)).1
    · intro y
      exact ((inf_iff _ _ _).1 (copies y)).2
  rw [trivialCofibrations_rlp (C := M)] at key
  exact key

end Level

namespace AlgebraicModelCategory

variable {M : Type u} [Category.{v} M]
variable [ModelCategory M] (𝒜 : AlgebraicModelCategory M)

/-- For an algebraic model category, the maps underlying `F`-algebras are fibrations and those
underlying `C`-coalgebras are cofibrations. -/
theorem algebraMaps_le_fibrations :
    𝒜.trivCofFib.algebraMaps ≤ fibrations M ∧
      𝒜.cofTrivFib.cellular ≤ cofibrations M := by
  constructor
  · rw [← 𝒜.rightClass_trivCofFib]
    exact le_retracts _
  · rw [← 𝒜.leftClass_cofTrivFib]
    exact le_retracts _

/-- Compatibility of `ξ_g : E_t g ⟶ E g` with the two factorizations of `g`: on the left
`ξ_g ∘ C_t g = C g`, and on the right `F g ∘ ξ_g = F_t g`. Thus `ξ_g` is a map under the source
and over the target of `g`. -/
theorem ξ_fac (g : Arrow M) :
    𝒜.trivCofFib.fact.i.app g ≫ (𝒜.ξComonad.app g).right =
        𝒜.cofTrivFib.fact.i.app g ∧
      (𝒜.ξComonad.app g).right ≫ 𝒜.cofTrivFib.fact.p.app g =
        𝒜.trivCofFib.fact.p.app g := by
  refine ⟨?_, congrArg Arrow.Hom.right (ComonadHom.app_ε 𝒜.ξComonad g)⟩
  rw [𝒜.right_ξComonad]
  exact congrArg Arrow.Hom.left (MonadHom.app_η 𝒜.ξMonad g)

end AlgebraicModelCategory

end HomotopicalAlgebra

namespace CategoryTheory.AlgebraicWeakFactorizationSystem

/-- The functorial factorization writing `f` as `f ∘ 𝟙`: it passes through `dom f`, with the
identity on the left and `f` itself on the right. -/
@[simps]
def trivialFactorizationData (E : Type u₁) [Category.{v₁} E] :
    FunctorialFactorizationData (⊤ : MorphismProperty E) ⊤ where
  Z := Arrow.leftFunc
  i := 𝟙 _
  p := Arrow.leftToRight
  hi _ := trivial
  hp _ := trivial

/-- Discharges the equations between composites with identities (`𝟙 ≫ 𝟙 = 𝟙`,
`𝟙 ≫ f = f ≫ 𝟙` and similar) that arise for the trivial awfs. -/
local macro "idcl" : tactic =>
  `(tactic| first
    | rfl
    | refine (Category.id_comp _).trans (Category.comp_id _).symm
    | refine Category.id_comp _
    | refine Category.comp_id _
    | refine (Category.comp_id _).trans (Category.id_comp _).symm
    | refine (Category.id_comp _).trans (Category.id_comp _)
    | refine ((Category.id_comp _).trans (Category.id_comp _)).trans (Category.id_comp _).symm)

/-- The trivial algebraic weak factorization system on `E`, which factors `f` through `dom f` with
`L f = 𝟙` and `R f = f`; comultiplication and multiplication are identities. The left class is the
isomorphisms and the right class is all maps. -/
def trivialAwfs (E : Type u₁) [Category.{v₁} E] :
    AlgebraicWeakFactorizationSystem E where
  fact := trivialFactorizationData E
  δ :=
    { app := fun f ↦ Arrow.homMk (𝟙 f.left) (𝟙 f.left)
      naturality := by
        intros
        apply Arrow.hom_ext <;> idcl }
  coassoc := by
    intros
    apply Arrow.hom_ext <;> idcl
  left_counit := by
    intros
    apply Arrow.hom_ext <;> idcl
  right_counit := by
    intros
    apply Arrow.hom_ext <;> idcl
  μ :=
    { app := fun f ↦ Arrow.homMk (𝟙 f.left) (𝟙 f.right) (by idcl)
      naturality := by
        intros
        apply Arrow.hom_ext <;> idcl }
  assoc := by
    intros
    apply Arrow.hom_ext <;> idcl
  left_unit := by
    intros
    apply Arrow.hom_ext <;> idcl
  right_unit := by
    intros
    apply Arrow.hom_ext <;> idcl
  distrib := by
    intro f
    change 𝟙 f.left ≫ 𝟙 f.left = 𝟙 f.left ≫ 𝟙 f.left ≫ 𝟙 f.left
    simp

variable {C : Type u₁} [Category.{v₁} C]

/-- A map is a coalgebra for the trivial awfs exactly when it is an isomorphism, the coalgebra
structure being its inverse. -/
theorem cellular_trivialAwfs :
    (trivialAwfs C).cellular = isomorphisms C := by
  ext X Y f
  constructor
  · rintro ⟨s, hs⟩
    have square := s.a.w
    change s.a.left ≫ 𝟙 _ = s.A.hom ≫ s.a.right at square
    have retract := congrArg Arrow.Hom.left s.counit
    change s.a.left ≫ 𝟙 _ = 𝟙 _ at retract
    have sect : s.a.right ≫ s.A.hom = 𝟙 _ := congrArg Arrow.Hom.right s.counit
    have hiso : IsIso s.A.hom := ⟨⟨s.a.right, square.symm.trans retract, sect⟩⟩
    exact (MorphismProperty.arrow_mk_iso_iff (isomorphisms C) (eqToIso hs)).1 hiso
  · intro hf
    have hiso : IsIso f := hf
    refine ⟨⟨Arrow.mk f,
      Arrow.homMk (𝟙 X) (@inv _ _ _ _ f hiso)
        (by change 𝟙 X ≫ 𝟙 X = f ≫ inv f; simp),
      ?_, ?_⟩, rfl⟩
    · apply Arrow.hom_ext
      · change 𝟙 X ≫ 𝟙 X = 𝟙 X
        exact Category.comp_id _
      · change inv f ≫ f = 𝟙 Y
        exact IsIso.inv_hom_id f
    · apply Arrow.hom_ext
      · change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X
        rfl
      · change inv f ≫ 𝟙 X = inv f ≫ 𝟙 X
        rfl

/-- The maps in the left class of the trivial awfs are exactly the isomorphisms. -/
theorem leftClass_trivialAwfs :
    (trivialAwfs C).leftClass = isomorphisms C := by
  unfold leftClass
  rw [cellular_trivialAwfs]
  exact le_antisymm (retracts_le _) (le_retracts _)

/-- Every map lies in the right class of the trivial awfs, since every `g` carries an algebra
structure. -/
theorem rightClass_trivialAwfs :
    (trivialAwfs C).rightClass = ⊤ := by
  apply le_antisymm le_top
  intro X Y g _
  refine le_retracts _ _ ⟨⟨Arrow.mk g, Arrow.homMk (𝟙 X) (𝟙 Y)
    (by change 𝟙 X ≫ g = g ≫ 𝟙 Y; rw [Category.id_comp, Category.comp_id]), ?_, ?_⟩, rfl⟩
  · apply Arrow.hom_ext
    · change 𝟙 X ≫ 𝟙 X = 𝟙 X
      exact Category.id_comp _
    · change 𝟙 Y ≫ 𝟙 Y = 𝟙 Y
      exact Category.id_comp _
  · apply Arrow.hom_ext
    · exact (rfl : 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X)
    · exact (rfl : 𝟙 Y ≫ 𝟙 Y = 𝟙 Y ≫ 𝟙 Y)

end CategoryTheory.AlgebraicWeakFactorizationSystem

namespace HomotopicalAlgebra.ModelCategory

open CategoryTheory.AlgebraicWeakFactorizationSystem

attribute [local instance] ModelCategory.degenerateType

/-- Degenerate case: there is an `AlgebraicModelCategory`. Take `Type u` with the isomorphisms as
cofibrations and all maps as fibrations and as weak equivalences. The trivial awfs (`E f = dom f`,
`L f = 𝟙`, `R f = f`), whose classes are (isomorphisms, all maps), serves as both awfs, and the
comparison is `ξ = 𝟙`. -/
theorem nonempty_algebraicModelCategory_degenerateType : Nonempty
    (AlgebraicModelCategory (Type u)) := by
  refine ⟨?_⟩
  exact
    { trivCofFib := trivialAwfs (Type u)
      cofTrivFib := trivialAwfs (Type u)
      leftClass_trivCofFib := by
        refine (leftClass_trivialAwfs (C := Type u)).trans ?_
        exact (inf_top_eq _).symm
      rightClass_trivCofFib := rightClass_trivialAwfs (C := Type u)
      leftClass_cofTrivFib := leftClass_trivialAwfs (C := Type u)
      rightClass_cofTrivFib := by
        refine (rightClass_trivialAwfs (C := Type u)).trans ?_
        exact (inf_top_eq _).symm
      ξComonad := 𝟙 _
      ξMonad := 𝟙 _
      right_ξComonad _ := rfl }

end HomotopicalAlgebra.ModelCategory

namespace CategoryTheory.MorphismProperty

/-- Lemma 11.1.5 for `J_D` when `D` is the arrow category `Fin 2 = {0 → 1}`, which is not
discrete: lifting against all `D(d, -) · j` in `K^{0 → 1}` amounts to lifting against `J` in both
components. This rules out a `projectiveGenerators` that makes sense for discrete diagram
categories only (`K^(ob D)` in place of `K^D`), as that could not be applied to `Fin 2`.
Catalogue: ht-con-generating-projective-cofibrations. -/
theorem rlp_projectiveGenerators_fin2 {E : Type u} [Category.{v} E] [HasCoproducts.{0} E]
    (S : MorphismProperty E) :
    (S.projectiveGenerators (Fin 2)).rlp = S.rlp.functorCategory (Fin 2) :=
  S.rlp_projectiveGenerators (Fin 2)

end CategoryTheory.MorphismProperty

noncomputable section TruncSet

namespace HomotopicalAlgebra.TruncSet

/-- Injections of types lift on the left against surjections. -/
theorem types_hasLiftingProperty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    (hj : Function.Injective j) (hq : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {a b} square => ?_⟩
  -- Extend `a` along `j`, using a section of `q` away from the image of `j`.
  obtain ⟨l, hl, hl'⟩ : ∃ l : T → U, (∀ s : S, l (j s) = a s) ∧
      ∀ t : T, (¬ ∃ s, j s = t) → l t = Function.surjInv hq (b t) :=
    ⟨Function.extend (fun s : S => j s) (fun s : S => a s)
        (fun t : T => Function.surjInv hq (b t)),
      fun s => hj.extend_apply _ _ s, fun t h => Function.extend_apply' _ _ t h⟩
  have hr : ∀ t : T, q (l t) = b t := by
    intro t
    by_cases h : ∃ s, j s = t
    · obtain ⟨s, rfl⟩ := h
      rw [hl]
      exact ConcreteCategory.congr_hom square.w s
    · rw [hl' t h]
      exact Function.surjInv_eq hq (b t)
  exact ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom l) (by ext s; exact hl s) (by ext t; exact hr t)⟩⟩

/-- A map whose target is empty lifts on the left against any map. -/
theorem types_hasLiftingProperty_of_isEmpty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [IsEmpty T] : HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t => isEmptyElim t) ?_ ?_⟩⟩⟩
  · ext s
    exact isEmptyElim (j s)
  · ext t
    exact isEmptyElim t

/-- The weak equivalences for the (−1)-truncated model structure on `Type`: a map
`S ⟶ T` is one when `S` and `T` are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun S T _ => (Nonempty S ↔ Nonempty T)⟩

/-- The fibrations for the (−1)-truncated model structure: maps with empty source,
together with all surjections. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun S _ q => IsEmpty S ∨ Function.Surjective q⟩

/-- The cofibrations for the (−1)-truncated model structure are the monomorphisms, that
is, the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type :=
  ⟨monomorphisms Type⟩

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff {S T : Type} (k : S ⟶ T) :
    weakEquivalences Type k ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff {S T : Type} (q : S ⟶ T) :
    fibrations Type q ↔ IsEmpty S ∨ Function.Surjective q :=
  Iff.rfl

/-- A map is a (−1)-truncated cofibration iff it is injective. -/
theorem trunc_cofibrations_iff {S T : Type} (j : S ⟶ T) :
    cofibrations Type j ↔ Function.Injective j :=
  mono_iff_injective j

/-- (−1)-truncated trivial fibrations are surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (q : S ⟶ T)
    (hq : trivialFibrations Type q) :
    Function.Surjective q := by
  obtain ⟨hfib, hweq⟩ := hq
  intro t
  rcases (trunc_fibrations_iff q).1 hfib with hS | hsurj
  · obtain ⟨s⟩ := ((trunc_weakEquivalences_iff q).1 hweq).2 ⟨t⟩
    exact (hS.false s).elim
  · exact hsurj t

/-- A map is a (−1)-truncated trivial fibration iff it is surjective. -/
theorem trunc_trivialFibrations_iff {S T : Type} (q : S ⟶ T) :
    trivialFibrations Type q ↔ Function.Surjective q := by
  constructor
  · exact trunc_surjective_of_trivialFibration q
  · intro hsurj
    refine ⟨Or.inr hsurj, (trunc_weakEquivalences_iff q).2 ⟨fun ⟨s⟩ => ⟨q s⟩, ?_⟩⟩
    rintro ⟨t⟩
    obtain ⟨s, _⟩ := hsurj t
    exact ⟨s⟩

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg :=
    Iff.intro (fun h => Iff.mp hg (Iff.mp hf h)) (fun h => Iff.mpr hf (Iff.mpr hg h))
  of_postcomp _ _ hg hfg :=
    Iff.intro (fun h => Iff.mpr hg (Iff.mp hfg h)) (fun h => Iff.mpr hfg (Iff.mp hg h))
  of_precomp _ _ hf hfg :=
    Iff.intro (fun h => Iff.mp hfg (Iff.mpr hf h)) (fun h => Iff.mp hf (Iff.mpr hfg h))

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} h hg => by
    refine ⟨?_, ?_⟩
    · rintro ⟨x⟩
      obtain ⟨t⟩ := hg.1 ⟨h.i.left x⟩
      exact ⟨h.r.right t⟩
    · rintro ⟨y⟩
      obtain ⟨s⟩ := hg.2 ⟨h.i.right y⟩
      exact ⟨h.r.left s⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {X Y X' Y' f g} h hg => by
    rcases hg with hE | hS
    · exact Or.inl ⟨fun x => hE.false (h.i.left x)⟩
    · refine Or.inr fun y => ?_
      obtain ⟨s, hs⟩ := hS (h.i.right y)
      have hw : f (h.r.left s) = h.r.right (g s) := ConcreteCategory.congr_hom h.r.w s
      have hr : h.r.right (h.i.right y) = y := ConcreteCategory.congr_hom h.retract_right y
      exact ⟨h.r.left s, hw.trans ((congrArg (fun t => h.r.right t) hs).trans hr)⟩⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts : (cofibrations Type).IsStableUnderRetracts := by
  change (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  infer_instance

/-- Axiom CM4a, lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with hU | hsurj
  · refine ⟨fun {a b} square => ?_⟩
    -- The source of `q` is empty, hence so is `S`, hence so is `T`.
    have hT : IsEmpty T := by
      refine ⟨fun t => ?_⟩
      obtain ⟨s⟩ := ((trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)).2 ⟨t⟩
      exact hU.false (a s)
    exact (types_hasLiftingProperty_of_isEmpty j q).sq_hasLift square
  · exact types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) hsurj

/-- Axiom CM4b, lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q := by
  have hq : trivialFibrations Type q := ⟨mem_fibrations q, mem_weakEquivalences q⟩
  have hj : Function.Injective j := (trunc_cofibrations_iff j).1 (mem_cofibrations j)
  exact types_hasLiftingProperty j q hj (trunc_surjective_of_trivialFibration q hq)

/-- Axiom CM5a. A map `X ⟶ Y` factors through `X ⊕ (X × Y)` as a trivial cofibration and
then a fibration. -/
instance trunc_cm5a :
    MorphismProperty.HasFactorization (trivialCofibrations Type) (fibrations Type) := by
  refine ⟨fun {X Y} k => ⟨⟨X ⊕ (X × Y), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun a => k a) (fun t => t.2)), by ext; rfl,
    ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, ?_⟩, ?_⟩⟩⟩
  · refine ⟨fun ⟨x⟩ => ⟨Sum.inl x⟩, ?_⟩
    rintro ⟨x | q⟩
    · exact ⟨x⟩
    · exact ⟨q.1⟩
  · rcases isEmpty_or_nonempty X with hX | hX
    · exact Or.inl ⟨fun z => z.elim (fun x => hX.false x) (fun q => hX.false q.1)⟩
    · obtain ⟨x⟩ := hX
      exact Or.inr fun y => ⟨Sum.inr (x, y), rfl⟩

/-- Axiom CM5b. A map `X ⟶ Y` factors through `X ⊕ Y` as a cofibration and then a trivial
fibration. -/
instance trunc_cm5b :
    MorphismProperty.HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {X Y} k => ⟨⟨X ⊕ Y, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun a => k a) id), by ext; rfl,
    (trunc_cofibrations_iff _).2 Sum.inl_injective, ?_⟩⟩⟩
  exact (trunc_trivialFibrations_iff _).2 fun y => ⟨Sum.inr y, rfl⟩

/-- The (−1)-truncated model structure on `Type`. Its cofibrations are the injections, its weak
equivalences are the maps `f : X ⟶ Y` for which `Nonempty X ↔ Nonempty Y`, and its fibrations are
the surjections and the maps with empty source. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance] TruncSet.truncModelCategory

/-- The set `I` with the single generating cofibration `∅ ⟶ 1`. -/
def truncI :
    MorphismProperty Type :=
  MorphismProperty.ofHoms fun (_ : Unit) ↦
    (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ PUnit)

/-- The set `J` with the single generating trivial cofibration `1 ⟶ 2`, whose value is
`false`. -/
def truncJ :
    MorphismProperty Type :=
  MorphismProperty.ofHoms fun (_ : Unit) ↦
    (TypeCat.ofHom fun _ ↦ false : PUnit ⟶ Bool)

/-- Lifting on the right against `∅ ⟶ 1` characterizes the surjections, i.e. the trivial
fibrations. -/
theorem truncI_rlp :
    truncI.rlp = trivialFibrations Type := by
  ext S T q
  refine Iff.trans ?_ (trunc_trivialFibrations_iff q).symm
  rw [truncI, rlp_ofHoms_iff_hasLiftingProperty]
  refine ⟨fun h t ↦ ?_, fun h ↦ types_hasLiftingProperty _ q (fun a ↦ a.elim) h⟩
  have square : CommSq (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ S)
      (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ PUnit) q (TypeCat.ofHom fun _ ↦ t) :=
    ⟨by ext e; exact e.elim⟩
  exact ⟨square.lift PUnit.unit, ConcreteCategory.congr_hom square.fac_right PUnit.unit⟩

/-- Lifting on the right against `1 ⟶ 2` characterizes the fibrations. -/
theorem truncJ_rlp :
    truncJ.rlp = fibrations Type := by
  ext S T q
  refine Iff.trans ?_ (trunc_fibrations_iff q).symm
  rw [truncJ, rlp_ofHoms_iff_hasLiftingProperty]
  constructor
  · intro h
    rcases isEmpty_or_nonempty S with hS | hS
    · exact Or.inl hS
    · obtain ⟨s⟩ := hS
      refine Or.inr fun t ↦ ?_
      -- A lift in this square sends `true` to a preimage of `t`.
      have square : CommSq (TypeCat.ofHom fun _ ↦ s : PUnit ⟶ S)
          (TypeCat.ofHom fun _ ↦ false : PUnit ⟶ Bool) q
          (TypeCat.ofHom fun b ↦ if b then t else q s) :=
        ⟨by ext; rfl⟩
      exact ⟨square.lift true, ConcreteCategory.congr_hom square.fac_right true⟩
  · rintro (hS | hsurj)
    · exact ⟨fun {a _} _ ↦ (hS.false (a PUnit.unit)).elim⟩
    · exact types_hasLiftingProperty _ q (fun _ _ _ ↦ rfl) hsurj

attribute [local instance] Cardinal.orderBotAleph0OrdToType Cardinal.fact_isRegular_aleph0

/-- The small object argument applies to `∅ ⟶ 1`, because `∅` is finite. -/
instance truncI_hasSmallObjectArgument :
    HasSmallObjectArgument.{0} truncI := by
  have hκ : IsCardinalForSmallObjectArgument truncI Cardinal.aleph0.{0} :=
    { isSmall := by
        rw [truncI]
        infer_instance
      preservesColimit := fun {A _ _ _} _ hj _ _ ↦ by
        obtain ⟨_⟩ := hj
        have hfin : IsFinitelyPresentable.{0} PEmpty.{1} :=
          ((hasCardinalLT_aleph0_iff _).2 inferInstance).isCardinalPresentable
        infer_instance }
  exact ⟨⟨.aleph0, inferInstance, inferInstance, hκ⟩⟩

/-- The small object argument applies to `1 ⟶ 2`, because `1` is finite. -/
instance truncJ_hasSmallObjectArgument :
    HasSmallObjectArgument.{0} truncJ := by
  have hκ : IsCardinalForSmallObjectArgument truncJ Cardinal.aleph0.{0} :=
    { isSmall := by
        rw [truncJ]
        infer_instance
      preservesColimit := fun {A _ _ _} _ hj _ _ ↦ by
        obtain ⟨_⟩ := hj
        have hfin : IsFinitelyPresentable.{0} PUnit.{1} :=
          ((hasCardinalLT_aleph0_iff _).2 inferInstance).isCardinalPresentable
        infer_instance }
  exact ⟨⟨.aleph0, inferInstance, inferInstance, hκ⟩⟩

/-- A combinatorial model category that is not degenerate: `Type` with its (−1)-truncated model
structure. The cofibrations are the injections and the weak equivalences are the maps with
`Nonempty X ↔ Nonempty Y`; thus `∅ ⟶ 1` is not a weak equivalence, and the homotopy category is
`{∅, 1}`. The category `Type` is locally presentable, and `I = {∅ ⟶ 1}` and `J = {1 ⟶ 2}` generate
the structure.
Catalogue: ht-def-combinatorial-model-category-2. -/
theorem isCombinatorial_prepWitness :
    ModelCategory.IsCombinatorial.{0} Type where
  isLocallyPresentable := by infer_instance
  isCofibrantlyGenerated_cofibrations := ⟨truncI, truncI_hasSmallObjectArgument,
    by rw [truncI_rlp, trivialFibrations_llp], truncI_rlp⟩
  isCofibrantlyGenerated_trivialCofibrations := ⟨truncJ, truncJ_hasSmallObjectArgument,
    by rw [truncJ_rlp, fibrations_llp], truncJ_rlp⟩

end HomotopicalAlgebra.TruncSet

end TruncSet

namespace HomotopicalAlgebra

/-- Some morphism of some diagram category `C^I`, with `C` a model category, fails to be a weak
equivalence of `C^I`. -/
theorem exists_not_diagramWeq :
    ∃ (𝒞 : Type 1) (_ : Category.{0} 𝒞) (_ : ModelCategory 𝒞)
      (F G : Discrete Unit ⥤ 𝒞) (φ : F ⟶ G), ¬ diagramWeakEquivalences (Discrete Unit) φ := by
  refine ⟨Type, inferInstance, TruncSet.truncModelCategory,
    (Functor.const _).obj PEmpty, (Functor.const _).obj PUnit,
    (Functor.const _).map (TypeCat.ofHom PEmpty.elim), ?_⟩
  intro hφ
  obtain ⟨e⟩ : Nonempty PEmpty.{1} := (hφ ⟨()⟩).2 ⟨PUnit.unit⟩
  exact e.elim

/-- Some morphism of some diagram category `C^I`, with `C` a model category, fails to be a
fibration of `C^I`. -/
theorem exists_not_diagramFib :
    ∃ (𝒞 : Type 1) (_ : Category.{0} 𝒞) (_ : ModelCategory 𝒞)
      (F G : Discrete Unit ⥤ 𝒞) (φ : F ⟶ G), ¬ diagramFibrations (Discrete Unit) φ := by
  refine ⟨Type, inferInstance, TruncSet.truncModelCategory,
    (Functor.const _).obj PUnit, (Functor.const _).obj Bool,
    (Functor.const _).map (TypeCat.ofHom fun _ ↦ true), ?_⟩
  intro hφ
  rcases hφ ⟨()⟩ with hE | hS
  · exact hE.false PUnit.unit
  · obtain ⟨_, hb⟩ := hS false
    have absurdity : true = false := hb
    cases absurdity

end HomotopicalAlgebra

namespace HomotopicalAlgebra.Fin3

open AlgebraicWeakFactorizationSystem

/-- The values of source and target of a map in the poset `Fin 3` are ordered. -/
theorem val_le {S T : Fin 3} (k : S ⟶ T) : S.val ≤ T.val :=
  leOfHom k

/-- The order of `Fin 3` is read off from the underlying natural numbers. -/
theorem fin3_le_iff {S T : Fin 3} : S ≤ T ↔ S.val ≤ T.val :=
  Iff.rfl

/-- The arrow category of the poset `Fin 3` is thin. -/
theorem arrowHom_eq {k l : Arrow (Fin 3)} (s t : k ⟶ l) : s = t := by
  apply Arrow.hom_ext <;> exact Subsingleton.elim _ _

/-- Passing to a retract in `Fin 3` changes neither the source nor the target. -/
theorem retract_val {S T S' T' : Fin 3} {k : S ⟶ T} {k' : S' ⟶ T'}
    (ret : RetractArrow k k') : S.val = S'.val ∧ T.val = T'.val :=
  ⟨le_antisymm (val_le ret.i.left) (val_le ret.r.left),
    le_antisymm (val_le ret.i.right) (val_le ret.r.right)⟩

/-- If `T ≤ U` whenever there is a square from `j : S ⟶ T` to `q : U ⟶ V` in `Fin 3`,
then `j` has the left lifting property against `q`. -/
theorem hasLiftingProperty_of_le {S T U V : Fin 3} (j : S ⟶ T) (q : U ⟶ V)
    (hdiag : S.val ≤ U.val → T.val ≤ V.val → T.val ≤ U.val) :
    HasLiftingProperty j q := by
  refine ⟨fun {a b} _ ↦ ⟨⟨?_⟩⟩⟩
  exact ⟨homOfLE (hdiag (val_le a) (val_le b)), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

section Thin

variable (mid : Fin 3 → Fin 3 → Fin 3)
variable (hsrc : ∀ S T : Fin 3, S ≤ T → S ≤ mid S T)
variable (htgt : ∀ S T : Fin 3, S ≤ T → mid S T ≤ T)
variable (hmap : ∀ S T S' T' : Fin 3, S ≤ S' → T ≤ T' → mid S T ≤ mid S' T')
variable (hdup : ∀ S T : Fin 3, S ≤ T → mid S T ≤ mid S (mid S T))
variable (hmul : ∀ S T : Fin 3, S ≤ T → mid (mid S T) T ≤ mid S T)

/-- Factoring each map `S ⟶ T` of `Fin 3` through the object `mid S T`, functorially. -/
def thinFact :
    FunctorialFactorizationData (⊤ : MorphismProperty (Fin 3)) ⊤ where
  Z :=
    { obj := fun k ↦ mid k.left k.right
      map := fun t ↦ homOfLE (hmap _ _ _ _ (leOfHom t.left) (leOfHom t.right))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  i :=
    { app := fun k ↦ homOfLE (hsrc k.left k.right (leOfHom k.hom))
      naturality _ _ _ := Subsingleton.elim _ _ }
  p :=
    { app := fun k ↦ homOfLE (htgt k.left k.right (leOfHom k.hom))
      naturality _ _ _ := Subsingleton.elim _ _ }
  fac := by
    ext
    exact Subsingleton.elim _ _
  hi _ := trivial
  hp _ := trivial

/-- The algebraic weak factorization system on `Fin 3` that factors `S ⟶ T` through
`mid S T`. Thinness of `Arrow (Fin 3)` gives every axiom that is an equation. -/
def thinAwfs :
    AlgebraicWeakFactorizationSystem (Fin 3) where
  fact := thinFact mid hsrc htgt hmap
  δ :=
    { app := fun k ↦
        Arrow.homMk (𝟙 _) (homOfLE (hdup k.left k.right (leOfHom k.hom))) (Subsingleton.elim _ _)
      naturality _ _ _ := arrowHom_eq _ _ }
  coassoc _ := arrowHom_eq _ _
  left_counit _ := arrowHom_eq _ _
  right_counit _ := arrowHom_eq _ _
  μ :=
    { app := fun k ↦
        Arrow.homMk (homOfLE (hmul k.left k.right (leOfHom k.hom))) (𝟙 _) (Subsingleton.elim _ _)
      naturality _ _ _ := arrowHom_eq _ _ }
  assoc _ := arrowHom_eq _ _
  left_unit _ := arrowHom_eq _ _
  right_unit _ := arrowHom_eq _ _
  distrib _ := Subsingleton.elim _ _

/-- A map `S ⟶ T` carries a coalgebra structure for `thinAwfs mid` exactly when
`T ≤ mid S T`. -/
theorem cellular_thinAwfs {S T : Fin 3} (k : S ⟶ T) :
    (thinAwfs mid hsrc htgt hmap hdup hmul).cellular k ↔ T ≤ mid S T := by
  constructor
  · rintro ⟨coalg, hk⟩
    have hle : coalg.A.right ≤ mid coalg.A.left coalg.A.right := leOfHom coalg.a.right
    rw [hk] at hle
    exact hle
  · intro hT
    exact ⟨{
      A := Arrow.mk k
      a := Arrow.homMk (𝟙 _) (homOfLE hT) (Subsingleton.elim _ _)
      counit := arrowHom_eq _ _
      coassoc := arrowHom_eq _ _ }, rfl⟩

/-- A map `S ⟶ T` carries an algebra structure for `thinAwfs mid` exactly when
`mid S T ≤ S`. -/
theorem algebraMaps_thinAwfs {S T : Fin 3} (k : S ⟶ T) :
    (thinAwfs mid hsrc htgt hmap hdup hmul).algebraMaps k ↔ mid S T ≤ S := by
  constructor
  · rintro ⟨alg, hk⟩
    have hle : mid alg.A.left alg.A.right ≤ alg.A.left := leOfHom alg.a.left
    rw [hk] at hle
    exact hle
  · intro hS
    exact ⟨{
      A := Arrow.mk k
      a := Arrow.homMk (homOfLE hS) (𝟙 _) (Subsingleton.elim _ _)
      unit := arrowHom_eq _ _
      assoc := arrowHom_eq _ _ }, rfl⟩

/-- A map `S ⟶ T` is in the left class of `thinAwfs mid` exactly when `T ≤ mid S T`. -/
theorem leftClass_thinAwfs {S T : Fin 3} (k : S ⟶ T) :
    (thinAwfs mid hsrc htgt hmap hdup hmul).leftClass k ↔ T ≤ mid S T := by
  constructor
  · rintro ⟨S', T', k', ret, hk'⟩
    obtain ⟨hS, hT⟩ := retract_val ret
    obtain rfl : S = S' := Fin.ext hS
    obtain rfl : T = T' := Fin.ext hT
    exact (cellular_thinAwfs mid hsrc htgt hmap hdup hmul k').1 hk'
  · intro hle
    exact le_retracts _ _ ((cellular_thinAwfs mid hsrc htgt hmap hdup hmul k).2 hle)

/-- A map `S ⟶ T` is in the right class of `thinAwfs mid` exactly when `mid S T ≤ S`. -/
theorem rightClass_thinAwfs {S T : Fin 3} (k : S ⟶ T) :
    (thinAwfs mid hsrc htgt hmap hdup hmul).rightClass k ↔ mid S T ≤ S := by
  constructor
  · rintro ⟨S', T', k', ret, hk'⟩
    obtain ⟨hS, hT⟩ := retract_val ret
    obtain rfl : S = S' := Fin.ext hS
    obtain rfl : T = T' := Fin.ext hT
    exact (algebraMaps_thinAwfs mid hsrc htgt hmap hdup hmul k').1 hk'
  · intro hle
    exact le_retracts _ _ ((algebraMaps_thinAwfs mid hsrc htgt hmap hdup hmul k).2 hle)

end Thin

/-- The object through which `S ⟶ T` factors as a trivial cofibration and a fibration.
It is `1` when `S = 0` and `T > 0`, and it is `S` in all other cases. -/
def midE (S T : Fin 3) : Fin 3 :=
  ⟨if S.val = 0 then (if T.val = 0 then 0 else 1) else S.val, by
    have hS := S.isLt
    split_ifs <;> omega⟩

/-- `midE` on underlying natural numbers. -/
theorem midE_val (S T : Fin 3) :
    (midE S T).val = if S.val = 0 then (if T.val = 0 then 0 else 1) else S.val :=
  rfl

/-- The middle object lies above the source. -/
theorem le_midE (S T : Fin 3) : S ≤ midE S T := by
  rw [fin3_le_iff, midE_val]
  split_ifs <;> omega

/-- The middle object lies below the target, given `S ≤ T`. -/
theorem midE_le (S T : Fin 3) (hST : S ≤ T) : midE S T ≤ T := by
  rw [fin3_le_iff] at hST ⊢
  rw [midE_val]
  split_ifs <;> omega

/-- The middle object is monotone in source and target. -/
theorem midE_mono (S T S' T' : Fin 3) (hS : S ≤ S') (hT : T ≤ T') :
    midE S T ≤ midE S' T' := by
  rw [fin3_le_iff] at hS hT ⊢
  rw [midE_val, midE_val]
  split_ifs <;> omega

/-- The inequality that provides the comultiplication for `midE`. -/
theorem midE_δ (S T : Fin 3) (_ : S ≤ T) :
    midE S T ≤ midE S (midE S T) := by
  refine fin3_le_iff.2 ?_
  have inner := midE_val S T
  have outer := midE_val S (midE S T)
  split_ifs at inner outer <;> omega

/-- If the middle object is `0`, then so is the target. -/
theorem fib_midE (S T : Fin 3) :
    (midE S T).val = 0 → T.val = 0 := by
  intro hzero
  have hval := midE_val S T
  split_ifs at hval <;> omega

/-- The inequality that provides the multiplication for `midE`. -/
theorem midE_μ (S T : Fin 3) (_ : S ≤ T) :
    midE (midE S T) T ≤ midE S T := by
  refine fin3_le_iff.2 ?_
  have inner := midE_val S T
  have outer := midE_val (midE S T) T
  split_ifs at inner outer <;> omega

/-- The algebraic weak factorization system `(C_t, F)` on `Fin 3`, with middle object
`midE`. -/
def awfsT :
    AlgebraicWeakFactorizationSystem (Fin 3) :=
  thinAwfs midE (fun S T _ ↦ le_midE S T)
    midE_le midE_mono midE_δ midE_μ

/-- The algebraic weak factorization system `(C, F_t)` on `Fin 3`, whose middle object
is the target: `S ⟶ T ⟶ T`. -/
def awfsC :
    AlgebraicWeakFactorizationSystem (Fin 3) :=
  thinAwfs (fun _ T ↦ T) (fun _ _ hle ↦ hle)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ _ _ hle ↦ hle) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ ↦ le_rfl)

/-- On `Fin 3`, take `0 ⟶ 1` and the identities as weak equivalences. -/
abbrev fin3WeakEquivalences :
    CategoryWithWeakEquivalences (Fin 3) :=
  ⟨fun S T _ ↦ S.val = T.val ∨ T.val = 1⟩

/-- On `Fin 3`, take as fibrations the maps `S ⟶ T` for which `S = 0` forces `T = 0`. -/
abbrev fin3Fibrations :
    CategoryWithFibrations (Fin 3) :=
  ⟨fun S T _ ↦ S.val = 0 → T.val = 0⟩

/-- On `Fin 3`, take all maps as cofibrations. -/
abbrev fin3Cofibrations :
    CategoryWithCofibrations (Fin 3) :=
  ⟨⊤⟩

attribute [local instance] fin3WeakEquivalences
attribute [local instance] fin3Fibrations fin3Cofibrations

/-- What it means to be a weak equivalence of `Fin 3`. -/
theorem fin3_weq_iff {S T : Fin 3} (k : S ⟶ T) :
    weakEquivalences (Fin 3) k ↔ S.val = T.val ∨ T.val = 1 :=
  Iff.rfl

/-- What it means to be a fibration of `Fin 3`. -/
theorem fin3_fib_iff {S T : Fin 3} (k : S ⟶ T) :
    fibrations (Fin 3) k ↔ (S.val = 0 → T.val = 0) :=
  Iff.rfl

/-- Since every map of `Fin 3` is a cofibration, being a trivial cofibration amounts to
being a weak equivalence. -/
theorem fin3_trivialCofibrations_iff {S T : Fin 3} (k : S ⟶ T) :
    trivialCofibrations (Fin 3) k ↔ S.val = T.val ∨ T.val = 1 := by
  refine ⟨?_, fun hk ↦ ⟨trivial, hk⟩⟩
  rintro ⟨-, hk⟩
  exact hk

/-- What it means to be a trivial fibration of `Fin 3`. -/
theorem fin3_trivialFibrations_iff {S T : Fin 3} (k : S ⟶ T) :
    trivialFibrations (Fin 3) k ↔
      (S.val = 0 → T.val = 0) ∧ (S.val = T.val ∨ T.val = 1) :=
  Iff.rfl

/-- The weak equivalences of `Fin 3` have the two-out-of-three property. -/
instance fin3_twoOutOfThree :
    (weakEquivalences (Fin 3)).HasTwoOutOfThreeProperty where
  comp_mem k l hk hl := by
    have kle := val_le k
    have lle := val_le l
    rw [fin3_weq_iff] at hk hl ⊢
    omega
  of_postcomp k l hl hkl := by
    have kle := val_le k
    have lle := val_le l
    rw [fin3_weq_iff] at hl hkl ⊢
    omega
  of_precomp k l hk hkl := by
    have kle := val_le k
    have lle := val_le l
    rw [fin3_weq_iff] at hk hkl ⊢
    omega

/-- A retract of a weak equivalence of `Fin 3` is a weak equivalence. -/
instance fin3_weq_retracts :
    (weakEquivalences (Fin 3)).IsStableUnderRetracts :=
  ⟨fun r hk ↦ by
    obtain ⟨hsource, htarget⟩ := retract_val r
    rw [fin3_weq_iff] at hk ⊢
    omega⟩

/-- A retract of a fibration of `Fin 3` is a fibration. -/
instance fin3_fib_retracts :
    (fibrations (Fin 3)).IsStableUnderRetracts :=
  ⟨fun r hk ↦ by
    obtain ⟨hsource, htarget⟩ := retract_val r
    rw [fin3_fib_iff] at hk ⊢
    omega⟩

/-- A retract of a cofibration of `Fin 3` is a cofibration, as every map is one. -/
instance fin3_cof_retracts :
    (cofibrations (Fin 3)).IsStableUnderRetracts :=
  ⟨fun _ _ ↦ trivial⟩

/-- In `Fin 3`, trivial cofibrations lift against fibrations (CM4a). -/
theorem fin3_cm4a {S T U V : Fin 3} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  have jle := val_le j
  have hj := (fin3_weq_iff j).1 (mem_weakEquivalences j)
  have hq := (fin3_fib_iff q).1 (mem_fibrations q)
  apply hasLiftingProperty_of_le j q
  intro hSU hTV
  omega

/-- In `Fin 3`, cofibrations lift against trivial fibrations (CM4b). -/
theorem fin3_cm4b {S T U V : Fin 3} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q := by
  have qle := val_le q
  have hw := (fin3_weq_iff q).1 (mem_weakEquivalences q)
  have hq := (fin3_fib_iff q).1 (mem_fibrations q)
  apply hasLiftingProperty_of_le j q
  intro hSU hTV
  omega

/-- The factorization axiom CM5a for `Fin 3`; the middle object is `midE S T`. -/
instance fin3_cm5a :
    MorphismProperty.HasFactorization
      (trivialCofibrations (Fin 3)) (fibrations (Fin 3)) := by
  refine ⟨fun {S T} k ↦ ⟨⟨midE S T, homOfLE (le_midE S T),
    homOfLE (midE_le S T (leOfHom k)), Subsingleton.elim _ _, ?_, ?_⟩⟩⟩
  · refine (fin3_trivialCofibrations_iff _).2 ?_
    rw [midE_val]
    split_ifs <;> omega
  · exact (fin3_fib_iff _).2 (fib_midE S T)

/-- The factorization axiom CM5b for `Fin 3`; the second factor is the identity of the
target. -/
instance fin3_cm5b :
    MorphismProperty.HasFactorization
      (cofibrations (Fin 3)) (trivialFibrations (Fin 3)) := by
  refine ⟨fun {_ T} k ↦ ⟨⟨T, k, 𝟙 T, Category.comp_id k, trivial, ?_⟩⟩⟩
  exact (fin3_trivialFibrations_iff _).2 ⟨fun hT ↦ hT, Or.inl rfl⟩

/-- The resulting model structure on `Fin 3`. All maps are cofibrations, the weak
equivalences are `0 ⟶ 1` and the identities, and the fibrations are `1 ⟶ 2` and the
identities. -/
abbrev fin3ModelCategory :
    ModelCategory (Fin 3) where
  cm4a := fin3_cm4a
  cm4b := fin3_cm4b

end HomotopicalAlgebra.Fin3

namespace HomotopicalAlgebra.AlgebraicModelCategory

open Fin3 AlgebraicWeakFactorizationSystem

attribute [local instance] fin3WeakEquivalences fin3Fibrations
attribute [local instance] fin3Cofibrations fin3ModelCategory

/-- An algebraic model category which is not degenerate, on the poset `0 < 1 < 2`. Its weak
equivalences are the identities together with `0 ⟶ 1`, hence more than the isomorphisms and fewer
than all maps, and its homotopy category is `0 ≃ 1 < 2`. All maps are cofibrations; the fibrations
are the identities and `1 ⟶ 2`. The awfs `(C_t, F)` splits `0 ⟶ 2` into the trivial cofibration
`0 ⟶ 1` followed by the fibration `1 ⟶ 2`, while `(C, F_t)` splits `X ⟶ Y` as `X ⟶ Y ⟶ Y`. The
comparison `ξ_f : E_t f ⟶ E f` is given by the inequality `E_t f ≤ Y`.
Catalogue: ht-def-algebraic-model-category. -/
def fin3 :
    AlgebraicModelCategory (Fin 3) where
  trivCofFib := awfsT
  cofTrivFib := awfsC
  leftClass_trivCofFib := by
    ext S T k
    have kle := val_le k
    rw [awfsT, leftClass_thinAwfs]
    rw [fin3_trivialCofibrations_iff, fin3_le_iff, midE_val]
    split_ifs <;> constructor <;> intro hk <;> omega
  rightClass_trivCofFib := by
    ext S T k
    have kle := val_le k
    rw [awfsT, rightClass_thinAwfs]
    rw [fin3_fib_iff, fin3_le_iff, midE_val]
    split_ifs <;> constructor <;> intro hk <;> omega
  leftClass_cofTrivFib := by
    ext S T k
    rw [awfsC, leftClass_thinAwfs]
    exact ⟨fun _ ↦ trivial, fun _ ↦ le_rfl⟩
  rightClass_cofTrivFib := by
    ext S T k
    have kle := val_le k
    rw [awfsC, rightClass_thinAwfs]
    rw [fin3_trivialFibrations_iff]
    change T.val ≤ S.val ↔ _
    constructor <;> intro hk <;> omega
  ξComonad := ({
    app := fun k ↦
      Arrow.homMk (𝟙 _) (homOfLE (midE_le _ _ (leOfHom k.hom))) (Subsingleton.elim _ _)
    naturality _ _ _ := arrowHom_eq _ _
    app_ε _ := arrowHom_eq _ _
    app_δ _ := arrowHom_eq _ _
    } : ComonadHom
      awfsT.toComonad awfsC.toComonad)
  ξMonad := ({
    app := fun k ↦
      Arrow.homMk (homOfLE (midE_le _ _ (leOfHom k.hom))) (𝟙 _) (Subsingleton.elim _ _)
    naturality _ _ _ := arrowHom_eq _ _
    app_η _ := arrowHom_eq _ _
    app_μ _ := arrowHom_eq _ _
    } : MonadHom
      awfsT.toMonad awfsC.toMonad)
  right_ξComonad := fun _ ↦ Subsingleton.elim _ _

end AlgebraicModelCategory

end HomotopicalAlgebra


namespace HomotopicalAlgebra

section Closure

variable {K : Type u} [Category.{v} K] [ModelCategory K]
variable (J : Type u₁) [Category.{v₁} J]
variable {X Y Z : J ⥤ K}

/-- Isomorphisms of diagrams are weak equivalences in `C^I`. -/
theorem diagramWeakEquivalences_of_isIso (φ : X ⟶ Y) [IsIso φ] :
    diagramWeakEquivalences J φ :=
  fun i ↦ mem_weakEquivalences (φ.app i)

/-- A composite of two weak equivalences of `C^I` is again one. -/
theorem diagramWeakEquivalences_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hφ : diagramWeakEquivalences J φ) (hψ : diagramWeakEquivalences J ψ) :
    diagramWeakEquivalences J (φ ≫ ψ) :=
  fun i ↦ (weakEquivalences K).comp_mem (φ.app i) (ψ.app i) (hφ i) (hψ i)

/-- Left cancellation part of two out of three in `C^I`: `f` is a weak equivalence as soon as
`g` and `f ≫ g` are. -/
theorem diagramWeakEquivalences_of_postcomp (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hψ : diagramWeakEquivalences J ψ) (hφψ : diagramWeakEquivalences J (φ ≫ ψ)) :
    diagramWeakEquivalences J φ :=
  fun i ↦ (weakEquivalences K).of_postcomp (φ.app i) (ψ.app i) (hψ i) (hφψ i)

/-- The other cancellation part of two out of three in `C^I`: `g` is a weak equivalence as soon
as `f` and `f ≫ g` are. -/
theorem diagramWeakEquivalences_of_precomp (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hφ : diagramWeakEquivalences J φ) (hφψ : diagramWeakEquivalences J (φ ≫ ψ)) :
    diagramWeakEquivalences J ψ :=
  fun i ↦ (weakEquivalences K).of_precomp (φ.app i) (ψ.app i) (hφ i) (hφψ i)

/-- Weak equivalences of `C^I` are inherited by retracts. -/
theorem diagramWeakEquivalences_of_retract {X' Y' : J ⥤ K} {φ : X ⟶ Y} {ψ : X' ⟶ Y'}
    (ret : RetractArrow φ ψ) (hψ : diagramWeakEquivalences J ψ) :
    diagramWeakEquivalences J φ :=
  fun i ↦ (weakEquivalences K).of_retract (ret.map ((evaluation J K).obj i)) (hψ i)

/-- Isomorphisms of diagrams are fibrations in `C^I`. -/
theorem diagramFibrations_of_isIso (φ : X ⟶ Y) [IsIso φ] :
    diagramFibrations J φ :=
  fun i ↦ mem_fibrations (φ.app i)

/-- A composite of two fibrations of `C^I` is again one. -/
theorem diagramFibrations_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hφ : diagramFibrations J φ) (hψ : diagramFibrations J ψ) :
    diagramFibrations J (φ ≫ ψ) :=
  fun i ↦ (fibrations K).comp_mem (φ.app i) (ψ.app i) (hφ i) (hψ i)

/-- Fibrations of `C^I` are inherited by retracts. -/
theorem diagramFibrations_of_retract {X' Y' : J ⥤ K} {φ : X ⟶ Y} {ψ : X' ⟶ Y'}
    (ret : RetractArrow φ ψ) (hψ : diagramFibrations J ψ) :
    diagramFibrations J φ :=
  fun i ↦ (fibrations K).of_retract (ret.map ((evaluation J K).obj i)) (hψ i)

/-- Base change preserves the fibrations of `C^I`: if the right side of a pullback square of
diagrams is a fibration, then so is its left side. -/
theorem diagramFibrations_of_isPullback {A B D E : J ⥤ K}
    {top : A ⟶ B} {left : A ⟶ D} {right : B ⟶ E} {bot : D ⟶ E}
    (pb : IsPullback top left right bot) (hright : diagramFibrations J right) :
    diagramFibrations J left :=
  fun i ↦ (fibrations K).of_isPullback (pb.map ((evaluation J K).obj i)) (hright i)

end Closure

namespace TwoPoint

/-- Give the order `false ≤ true` the model structure with all morphisms weak equivalences. Then
the morphism `mixed` of two-point diagrams, which at `true` is the arrow `false ⟶ true`, is a
weak equivalence of diagrams without being an isomorphism. -/
theorem diagramWeakEquivalences_mixed_fibIso : @diagramWeakEquivalences
    Bool _ (Discrete Bool) _ fibIso.categoryWithWeakEquivalences source target mixed :=
  fun _ ↦ trivial

/-- Give the order `false ≤ true` the model structure with the isomorphisms as weak equivalences.
Then `mixed` is a weak equivalence in its component at `false`, but it is not a weak equivalence
of two-point diagrams. -/
theorem not_diagramWeakEquivalences_mixed_weqIso : @weakEquivalences Bool _
      weqIso.categoryWithWeakEquivalences _ _ (mixed.app ⟨false⟩) ∧
    ¬ @diagramWeakEquivalences Bool _ (Discrete Bool) _
      weqIso.categoryWithWeakEquivalences source target mixed :=
  ⟨isIso_mixed_false, fun hall ↦ not_isIso_mixed_true (hall ⟨true⟩)⟩

/-- Give the order `false ≤ true` the model structure with the isomorphisms as fibrations. Then
`mixed` is a fibration in its component at `false`, but it is not a fibration of two-point
diagrams. -/
theorem not_diagramFibrations_mixed_fibIso : @fibrations Bool _
      fibIso.categoryWithFibrations _ _ (mixed.app ⟨false⟩) ∧
    ¬ @diagramFibrations Bool _ (Discrete Bool) _
      fibIso.categoryWithFibrations source target mixed :=
  ⟨isIso_mixed_false, fun hall ↦ not_isIso_mixed_true (hall ⟨true⟩)⟩

/-- Again with the isomorphisms as fibrations on the order `false ≤ true`: evaluating `mixed` at
`false` gives a fibration, yet `mixed` is not a level fibration with respect to the two
evaluations taken together. -/
theorem not_levelFibrations_mixed_fibIso : @fibrations Bool _
      fibIso.categoryWithFibrations _ _ (mixed.app ⟨false⟩) ∧
    ¬ @levelFibrations Bool _ _ _ _
      (evaluation (Discrete Bool) Bool).obj fibIso.categoryWithFibrations
      source target mixed :=
  ⟨isIso_mixed_false, fun hall ↦ not_isIso_mixed_true (hall ⟨true⟩)⟩

/-- Give the order `false ≤ true` the model structure with all morphisms fibrations. Then `mixed`
is a fibration of two-point diagrams without being an isomorphism. -/
theorem diagramFibrations_mixed_weqIso : @diagramFibrations
    Bool _ (Discrete Bool) _ weqIso.categoryWithFibrations source target mixed :=
  fun _ ↦ trivial

end TwoPoint

section ProjectiveCofibration

variable {K : Type u} [Category.{v} K] [ModelCategory K]
variable {J : Type u₁} [Category.{v₁} J]

/-- Isomorphisms of diagrams are projective cofibrations. -/
theorem diagramCofibrations_of_isIso {X Y : J ⥤ K} (φ : X ⟶ Y) [IsIso φ] :
    diagramCofibrations J φ :=
  fun _ _ q _ ↦ (inferInstance : HasLiftingProperty φ q)

/-- A composite of two projective cofibrations is again one. -/
theorem diagramCofibrations_comp {X Y Z : J ⥤ K} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hφ : diagramCofibrations J φ) (hψ : diagramCofibrations J ψ) :
    diagramCofibrations J (φ ≫ ψ) :=
  MorphismProperty.comp_mem (diagramFibrations J ⊓ diagramWeakEquivalences J).llp
    φ ψ hφ hψ

/-- Taking the family of all evaluation functors, the level projective cofibrations are exactly
the projective cofibrations of diagrams. -/
theorem levelProjectiveCofibrations_evaluation : levelProjectiveCofibrations
    (evaluation J K).obj = diagramCofibrations J :=
  rfl

end ProjectiveCofibration

namespace TwoPoint

/-- Suppose that all morphisms are fibrations and only the isomorphisms are weak equivalences.
Then each morphism of pairs is a projective cofibration, even though lifting against all
componentwise fibrations is possible for isomorphisms only. -/
theorem diagramCofibrations_mixed_weqIso : @diagramCofibrations
    Bool _ (Discrete Bool) _ weqIso.categoryWithWeakEquivalences weqIso.categoryWithFibrations
    source target mixed := by
  intro U V r hr
  have levelwise : ∀ i, IsIso (r.app i) := hr.2
  have r_iso : IsIso r := NatIso.isIso_of_isIso_app r
  infer_instance

end TwoPoint

namespace SetArrows

/-- The map from the empty arrow to `Bool → PUnit` has injective components but fails to be a
projective cofibration, since the identity of its target does not lift along `cover`. -/
theorem incl_not_diagramCofibrations : letI := monoEpi;
    (∀ j, cofibrations Type (incl.app j)) ∧
      ¬ diagramCofibrations (Fin 2) incl := by
  let := monoEpi
  refine ⟨fun j ↦ (mono_iff_injective _).2 ?_, fun proj ↦ ?_⟩
  · match j with
    | ⟨0, _⟩ => exact fun z ↦ z.elim
    | ⟨1, _⟩ => exact fun z ↦ z.elim
  -- `cover` is a trivial fibration: it is onto in both components.
  have cover_triv :
      (diagramFibrations (Fin 2) ⊓ diagramWeakEquivalences (Fin 2)) cover := by
    refine ⟨fun j ↦ (epi_iff_surjective _).2 ?_, fun _ ↦ trivial⟩
    match j with
    | ⟨0, _⟩ => exact fun y ↦ ⟨y, rfl⟩
    | ⟨1, _⟩ => exact fun _ ↦ ⟨true, rfl⟩
  have lifts : HasLiftingProperty incl cover := proj cover cover_triv
  let start : empty ⟶ ComposableArrows.mk₁ (𝟙 Bool) :=
    ComposableArrows.homMk₁ (↾PEmpty.elim) (↾PEmpty.elim)
      (by ext z; exact z.elim)
  have square : CommSq start incl cover (𝟙 collapse) := by
    refine ⟨?_⟩
    apply ComposableArrows.hom_ext₁
    all_goals (ext z; exact z.elim)
  let d := square.lift
  -- The lift is the identity on `Bool`, and it also factors through the point.
  have d_id : ∀ c : Bool, (ComposableArrows.app' d 0) c = c :=
    fun c ↦ ConcreteCategory.congr_hom (congr_app square.fac_right 0) c
  have d_pt : ∀ c : Bool,
      (ComposableArrows.app' d 0) c = (ComposableArrows.app' d 1) PUnit.unit :=
    fun c ↦ (ConcreteCategory.congr_hom (ComposableArrows.naturality' d 0 1) c).symm
  have all_eq := fun c : Bool ↦ (d_id c).symm.trans (d_pt c)
  exact Bool.false_ne_true ((all_eq false).trans (all_eq true).symm)

end SetArrows

end HomotopicalAlgebra
