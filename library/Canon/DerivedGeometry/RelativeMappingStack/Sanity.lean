import Canon.DerivedGeometry.RelativeMappingStack
import Canon.DerivedGeometry.FibreProductMap.Sanity
import Canon.InfinityCat.FibrewisePower.Sanity
import Canon.Lemmas.DerivedGeometry.RelativeMappingExamples
import Canon.DerivedGeometry.PrestackFibreProduct.Sanity
import Canon.DerivedGeometry.MappingStack.Sanity
import Canon.Lemmas.FurtherTheory.RelativeMappingStack.ClassifyingCircle
import Canon.Lemmas.FurtherTheory.RelativeMapping.ClassifyingLoops
import Canon.Lemmas.FurtherTheory.RelativeMapping.Gluing
import Canon.Lemmas.FurtherTheory.RelativeMapping.KernelConjugation
import Canon.Lemmas.FoundationalLemmas.Joyal.Interval
import Canon.Lemmas.HigherCat.IntervalVertices
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Tests for mapping stacks and loop stacks over a base

* Over the point the mapping stack and the loop stack are those over the ground ring.
* Over itself a classifying space of a group has one loop for each element, not one for each pair.
* The constant maps and the constant loops give maps from `X` over the base.
* Over the point the mapping stack out of a circle is the loop stack, and the free loops of a
  classifying space of a group fall into one component for each conjugacy class.
* At every vertex of the space a family over the base is joined to its point of the base, which
  determines the structure map where paths are constant, and the structure maps of a loop read at
  its two base points are homotopic over the algebras.
* Two separated points over themselves have at most two families, whatever the space, and over
  itself any prestack is its own mapping stack and its own loop stack.
* The points over an algebra are homotopy fibre products. Out of a contractible space the mapping
  stack over `S` is `X`, out of two cells glued along a sphere it is a self-intersection over the
  one out of that sphere, and out of a circle it is the loop stack over `S`.
* For a constant stack the loops are the free loop space. For `BG` they are the groupoid of `G`
  acting on itself by conjugation, over `BH` on the kernel of `G →* H`, and out of a sphere of
  dimension at least two the families are `BG`.
* Out of the empty space the mapping stack has a section over the base, and over a prestack
  without points the mapping stack out of a space with a point has no points.
-/

noncomputable section

namespace DerivedGeometry.Prestack.RelativeMappingStackSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet Opposite
open FurtherTheory.RelativeMapping

variable {k : Type u} [CommRing k] {X S : Prestack k}

/-- Over the point the loop stack is the loop stack over the ground ring. -/
theorem loopStackOver_toPoint (X : Prestack k) : loopStackOver (toPoint X) = loopStack X :=
  rfl

/-- Constant families are natural. -/
theorem const_map (K : SSet.{u + 1}) (π : X ⟶ S) :
    mappingStack.const K X ≫ mappingStack.map K π = π ≫ mappingStack.const K S := by
  refine ObjectProperty.hom_ext _ (InfinityCat.fibrewisePower.hom_ext ?_)
  change K ◁ ((InfinityCat.fibrewisePower.const K X.obj).left ≫
      (InfinityCat.fibrewisePower.map K π.hom).left) ≫ InfinityCat.fibrewisePower.ev K S.obj =
    K ◁ (π.hom.left ≫ (InfinityCat.fibrewisePower.const K S.obj).left) ≫
      InfinityCat.fibrewisePower.ev K S.obj
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc]
  simp only [InfinityCat.fibrewisePower.map, InfinityCat.fibrewisePower.const,
    InfinityCat.fibrewisePower.lift_ev, InfinityCat.fibrewisePower.lift_ev_assoc]
  exact (whiskerLeft_snd _ _).symm

/-- The constant maps give a map from `X` to the mapping stack over `S`, over `S`. -/
theorem exists_constant (K : SSet.{u + 1}) (π : X ⟶ S) :
    ∃ c : X ⟶ mappingStackOver K π, c ≫ mappingStackOver.proj K π = π ∧
      c ≫ fibreProduct.fst _ _ = mappingStack.const K X :=
  ⟨fibreProduct.lift (mappingStack.const K X) π (const_map K π),
    (FibreProductMapSanity.lift_fst_snd _ _ _ (const_map K π)).2,
    (FibreProductMapSanity.lift_fst_snd _ _ _ (const_map K π)).1⟩

/-- The constant loops give a section of the first point of a loop. -/
theorem exists_constant_loop (π : X ⟶ S) :
    ∃ c : X ⟶ loopStackOver π, c ≫ fibreProduct.fst _ _ = 𝟙 X ∧
      c ≫ fibreProduct.snd _ _ = 𝟙 X :=
  ⟨fibreProduct.lift (𝟙 X) (𝟙 X) rfl, FibreProductMapSanity.lift_fst_snd _ _ _ rfl⟩

/-- The constant loops lie over the base. -/
theorem exists_constant_loop_proj (π : X ⟶ S) :
    ∃ c : X ⟶ loopStackOver π, c ≫ loopStackOver.proj π = π :=
  ⟨fibreProduct.lift (𝟙 X) (𝟙 X) rfl, (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ π) (FibreProductMapSanity.lift_fst_snd _ _ _ rfl).1).trans
      (Category.id_comp π))⟩

/-- Out of the empty space the mapping stack over `S` has a section. -/
theorem exists_section_of_empty {K : SSet.{u + 1}} (hK : IsInitial K) (π : X ⟶ S) :
    ∃ c : S ⟶ mappingStackOver K π, c ≫ mappingStackOver.proj K π = 𝟙 S := by
  obtain ⟨a⟩ := InfinityCat.FibrewisePowerSanity.unique_map_of_empty hK X.obj S.obj
  obtain ⟨b⟩ := InfinityCat.FibrewisePowerSanity.unique_map_of_empty hK S.obj S.obj
  let a' : S ⟶ mappingStack K X := ObjectProperty.homMk a.default
  have h : a' ≫ mappingStack.map K π = 𝟙 S ≫ mappingStack.const K S :=
    ObjectProperty.hom_ext _ ((b.uniq _).trans (b.uniq _).symm)
  exact ⟨fibreProduct.lift a' (𝟙 S) h, (FibreProductMapSanity.lift_fst_snd _ _ _ h).2⟩

/-- When `X` has no points, neither has the mapping stack over `S` out of a space with a
point. -/
theorem isEmpty_points {K : SSet.{u + 1}} (v : K _⦋0⦌) (π : X ⟶ S)
    [h : IsEmpty (X.points _⦋0⦌)] : IsEmpty ((mappingStackOver K π).points _⦋0⦌) :=
  ⟨fun z => h.false ((InfinityCat.fibrewisePower.ev K X.obj).app _
    (v, (Hom.points (fibreProduct.fst (mappingStack.map K π) (mappingStack.const K S))).app _ z))⟩

/-- Over the point the mapping stack is the absolute one. -/
theorem nonempty_homEquiv_over_point (K : SSet.{u + 1}) (X T : Prestack k) :
    Nonempty ((T ⟶ mappingStackOver K (toPoint X)) ≃ (T ⟶ mappingStack K X)) := by
  have hbij := InfinityCat.pathFibreProduct.bijective_projections
    (f := (mappingStack.map K (toPoint X)).hom) (g := (mappingStack.const K (point k)).hom)
    (T := T.obj)
    (fun T' => InfinityCat.fibrewisePower.subsingleton_hom_base K T')
    (fun T' => ⟨InfinityCat.fibrewisePower.lift (snd _ _ ≫ T'.hom) (Category.comp_id _)⟩)
  let c : T.obj ⟶ (point k).obj := Over.homMk T.proj (Category.comp_id _)
  have huniq : ∀ b : T.obj ⟶ (point k).obj, b = c := fun b =>
    Over.OverMorphism.ext ((Category.comp_id _).symm.trans (Over.w b))
  exact ⟨{ toFun := fun z => z ≫ fibreProduct.fst _ _
           invFun := fun a => ObjectProperty.homMk (hbij.2 (a.hom, c)).choose
           left_inv := fun z => ObjectProperty.hom_ext _ (hbij.1
             ((hbij.2 ((z ≫ fibreProduct.fst _ _).hom, c)).choose_spec.trans
               (Prod.ext rfl (huniq _).symm)))
           right_inv := fun a => ObjectProperty.hom_ext _
             (congrArg Prod.fst (hbij.2 (a.hom, c)).choose_spec) }⟩

/-- Over itself a classifying space has one loop for each element, where over the point it
has one for each pair of elements. -/
theorem nonempty_loops_over_self (G : Type (u + 1)) [Group G] (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty ((classifyingPrestack.vertexOver A ⟶
      (loopStackOver (𝟙 (classifyingPrestack k G))).obj) ≃ G) :=
  classifyingPrestack.nonempty_loops_over_identity A

/-- The evaluation of a mapping stack at a vertex. -/
def evalAt {K : SSet.{u + 1}} (v : (Δ[0] : SSet.{u + 1}) ⟶ K) (W : Prestack k) :
    (mappingStack K W).points ⟶ W.points :=
  lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫ InfinityCat.fibrewisePower.ev K W.obj

/-- Evaluation stays over the algebras. -/
theorem evalAt_proj {K : SSet.{u + 1}} (v : (Δ[0] : SSet.{u + 1}) ⟶ K) (W : Prestack k) :
    evalAt v W ≫ W.proj = (mappingStack K W).proj := by
  change (_ ≫ InfinityCat.fibrewisePower.ev K W.obj) ≫ W.obj.hom = _
  erw [Category.assoc, InfinityCat.fibrewisePower.ev_hom, lift_snd_assoc, Category.id_comp]
  rfl

/-- The value of a family at a vertex is read from the family. -/
theorem comp_evalAt {K : SSet.{u + 1}} (v : (Δ[0] : SSet.{u + 1}) ⟶ K) {W : Prestack k}
    {Z : SSet.{u + 1}} (a : Z ⟶ (mappingStack K W).points) :
    a ≫ evalAt v W = lift (stdSimplex.isTerminalObj₀.from Z ≫ v) (𝟙 Z) ≫
      K ◁ a ≫ InfinityCat.fibrewisePower.ev K W.obj := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ InfinityCat.fibrewisePower.ev K W.obj) ?_)
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (a ≫ stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _)]
  · simp only [Category.assoc, lift_snd, whiskerLeft_snd, Category.comp_id, lift_snd_assoc,
      Category.id_comp]

/-- Evaluation commutes with composition. -/
theorem map_evalAt {K : SSet.{u + 1}} (v : (Δ[0] : SSet.{u + 1}) ⟶ K) (π : X ⟶ S) :
    (mappingStack.map K π).hom.left ≫ evalAt v S = evalAt v X ≫ π.hom.left := by
  refine (comp_evalAt v _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  change K ◁ (InfinityCat.fibrewisePower.map K π.hom).left ≫ _ = _
  rw [InfinityCat.fibrewisePower.map, InfinityCat.fibrewisePower.lift_ev]
  rfl

/-- A constant family has its point as each of its values. -/
theorem const_evalAt {K : SSet.{u + 1}} (v : (Δ[0] : SSet.{u + 1}) ⟶ K) (W : Prestack k) :
    (mappingStack.const K W).hom.left ≫ evalAt v W = 𝟙 _ := by
  refine (comp_evalAt v _).trans ?_
  have h : K ◁ (InfinityCat.fibrewisePower.const K W.obj).left ≫
      InfinityCat.fibrewisePower.ev K W.obj = snd _ _ := by
    rw [InfinityCat.fibrewisePower.const, InfinityCat.fibrewisePower.lift_ev]
  exact (congrArg (_ ≫ ·) h).trans (lift_snd _ _)

/-- At every vertex of the space, the composite with `π` of a family over the base is joined to
the point of the base below the family, by a path over the algebra. -/
theorem exists_homotopy_proj {K : SSet.{u + 1}} (v : (Δ[0] : SSet.{u + 1}) ⟶ K) (π : X ⟶ S) :
    ∃ H : (mappingStackOver K π).points ⊗ Δ[1] ⟶ S.points,
      H ≫ S.proj = fst _ _ ≫ (mappingStackOver K π).proj ∧
        ι₀ ≫ H = (fibreProduct.fst (mappingStack.map K π) (mappingStack.const K S)).hom.left ≫
          evalAt v X ≫ π.hom.left ∧
        ι₁ ≫ H = (mappingStackOver.proj K π).hom.left := by
  let f := mappingStack.map K π
  let g := mappingStack.const K S
  refine ⟨InfinityCat.pathFibreProduct.homotopy f.hom g.hom ≫ evalAt v S, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (evalAt_proj v S)).trans (fibreProduct.homotopy_proj f g))
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ evalAt v S) (PrestackFibreProductSanity.ι₀_homotopy f g)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (map_evalAt v π))
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ evalAt v S) (PrestackFibreProductSanity.ι₁_homotopy f g)).trans ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (const_evalAt v S)).trans (Category.comp_id _))

/-- The two base points of a loop over the base are joined, over the base and over the algebra:
reading the structure map by either point gives homotopic maps. -/
theorem exists_homotopy_loop_proj (π : X ⟶ S) :
    ∃ H : (loopStackOver π).points ⊗ Δ[1] ⟶ S.points,
      H ≫ S.proj = fst _ _ ≫ (loopStackOver π).proj ∧
        ι₀ ≫ H = (loopStackOver.proj π).hom.left ∧
        ι₁ ≫ H = (fibreProduct.snd (diagonalOver π) (diagonalOver π) ≫ π).hom.left := by
  let d := diagonalOver π
  have hd : d ≫ fibreProduct.fst π π ≫ π = π := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ π) (FibreProductMapSanity.lift_fst_snd _ _ _ rfl).1).trans
      (Category.id_comp π)
  have hd' : d.hom.left ≫ (fibreProduct.fst π π).hom.left ≫ π.hom.left = π.hom.left :=
    congrArg (fun t => t.hom.left) hd
  refine ⟨InfinityCat.pathFibreProduct.homotopy d.hom d.hom ≫
    (fibreProduct.fst π π).hom.left ≫ π.hom.left, ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun t => _ ≫ t) ?_).trans (fibreProduct.homotopy_proj d d)
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (Over.w π.hom)).trans (Over.w (fibreProduct.fst π π).hom)
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (PrestackFibreProductSanity.ι₀_homotopy d d)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hd')
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (PrestackFibreProductSanity.ι₁_homotopy d d)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hd')

/-- Over two separated points every path is constant, so the value of a family at every vertex
lies over its point of the base. -/
theorem comp_evalAt_of_twoPoints {K : SSet.{u + 1}} (v : (Δ[0] : SSet.{u + 1}) ⟶ K)
    (π : X ⟶ twoPointPrestack k) :
    (fibreProduct.fst (mappingStack.map K π)
        (mappingStack.const K (twoPointPrestack k))).hom.left ≫
      evalAt v X ≫ π.hom.left = (mappingStackOver.proj K π).hom.left := by
  obtain ⟨H, hp, h₀, h₁⟩ := exists_homotopy_proj v π
  refine h₀.symm.trans (Eq.trans ?_ h₁)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) hp).trans (ι₀_fst_assoc _ _)).trans ?_)
    exact (((congrArg (_ ≫ ·) hp).trans (ι₁_fst_assoc _ _)).symm.trans (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    let Z : SSet.{u + 1} := (mappingStackOver K π).points
    let F : Z ⊗ Δ[1] ⟶ nerve (Discrete (ULift.{u + 1} Bool)) := H ≫ snd _ _
    refine MappingStackSanity.discrete_hom_ext (F := ι₀ ≫ F) (G := ι₁ ≫ F) fun x => ?_
    let e : (Z ⊗ Δ[1]) _⦋1⦌ := (Z.σ 0 x, yonedaEquiv (𝟙 Δ[1]))
    have hx₀ : (Z ⊗ Δ[1]).δ 1 e = (ι₀ : Z ⟶ Z ⊗ Δ[1]).app _ x := by
      refine Prod.ext ?_ ?_
      · exact Z.δ_comp_σ_succ_apply (i := 0) x
      · apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    have hx₁ : (Z ⊗ Δ[1]).δ 0 e = (ι₁ : Z ⟶ Z ⊗ Δ[1]).app _ x := by
      refine Prod.ext ?_ ?_
      · exact Z.δ_comp_σ_self_apply (i := 0) x
      · apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    have h := MappingStackSanity.discrete_edge F e
    rw [hx₀, hx₁] at h
    exact h

/-- Two maps to a discrete family that lie alike over the algebras and agree at every vertex are
equal. -/
theorem twoPoints_hom_ext {Y : SSet.{u + 1}}
    {P Q : Y ⟶ (twoPointPrestack k).points}
    (hp : P ≫ (twoPointPrestack k).proj =
      Q ≫ (twoPointPrestack k).proj)
    (h : ∀ y : Y _⦋0⦌, P.app _ y = Q.app _ y) : P = Q := by
  refine CartesianMonoidalCategory.hom_ext _ _ hp ?_
  let F : Y ⟶ nerve (Discrete (ULift.{u + 1} Bool)) := P ≫ snd _ _
  let F' : Y ⟶ nerve (Discrete (ULift.{u + 1} Bool)) := Q ≫ snd _ _
  refine MappingStackSanity.discrete_hom_ext (F := F) (G := F') fun y => ?_
  exact congrArg
    (fun w => ((snd (animatedAlgebras k) (nerve (Discrete (ULift.{u + 1} Bool)))).app _ w).obj 0) (h y)

/-- A map from a cylinder to a discrete family takes one value at the two ends. -/
theorem twoPoints_cylinder {Y : SSet.{u + 1}}
    (P : Y ⊗ Δ[1] ⟶ (twoPointPrestack k).points)
    (hp : ι₀ ≫ P ≫ (twoPointPrestack k).proj =
      ι₁ ≫ P ≫ (twoPointPrestack k).proj) : ι₀ ≫ P = ι₁ ≫ P := by
  refine CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans (hp.trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  let F : Y ⊗ Δ[1] ⟶ nerve (Discrete (ULift.{u + 1} Bool)) := P ≫ snd _ _
  refine MappingStackSanity.discrete_hom_ext (F := ι₀ ≫ F) (G := ι₁ ≫ F) fun x => ?_
  let e : (Y ⊗ Δ[1]) _⦋1⦌ := (Y.σ 0 x, yonedaEquiv (𝟙 Δ[1]))
  have hx₀ : (Y ⊗ Δ[1]).δ 1 e = (ι₀ : Y ⟶ Y ⊗ Δ[1]).app _ x := by
    refine Prod.ext ?_ ?_
    · exact Y.δ_comp_σ_succ_apply (i := 0) x
    · apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have hx₁ : (Y ⊗ Δ[1]).δ 0 e = (ι₁ : Y ⟶ Y ⊗ Δ[1]).app _ x := by
    refine Prod.ext ?_ ?_
    · exact Y.δ_comp_σ_self_apply (i := 0) x
    · apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have h := MappingStackSanity.discrete_edge F e
  rw [hx₀, hx₁] at h
  exact h

/-- Maps from a cylinder to a discrete family are determined by their two ends. -/
theorem twoPoints_cylinder_ext {Y : SSet.{u + 1}}
    {P Q : Y ⊗ Δ[1] ⟶ (twoPointPrestack k).points}
    (hp : P ≫ (twoPointPrestack k).proj =
      Q ≫ (twoPointPrestack k).proj)
    (h₀ : ι₀ ≫ P = ι₀ ≫ Q) (h₁ : ι₁ ≫ P = ι₁ ≫ Q) : P = Q := by
  refine twoPoints_hom_ext hp fun q => ?_
  obtain ⟨x, t⟩ := q
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, stdSimplex.obj₀Equiv.symm j = t :=
    ⟨stdSimplex.obj₀Equiv t, Equiv.symm_apply_apply _ _⟩
  match j with
  | 0 =>
    have hq : (ι₀ : Y ⟶ Y ⊗ Δ[1]).app _ x = (x, stdSimplex.obj₀Equiv.symm 0) :=
      Prod.ext rfl (by apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl)
    exact hq ▸ ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) x
  | 1 =>
    have hq : (ι₁ : Y ⟶ Y ⊗ Δ[1]).app _ x = (x, stdSimplex.obj₀Equiv.symm 1) :=
      Prod.ext rfl (by apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl)
    exact hq ▸ ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) x

/-- **A value over a base.** Two separated points over themselves have at most two families over
an algebra, whatever the space: one for each point of the base.  Over the ground ring two points
of a space would give four. -/
theorem atMostTwo_points_over_self (K : SSet.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌)
    (f g h : classifyingPrestack.vertexOver A ⟶
      (mappingStackOver K (𝟙 (twoPointPrestack k))).obj) :
    f = g ∨ g = h ∨ f = h := by
  let S := twoPointPrestack k
  let m := mappingStack.map K (𝟙 S)
  let c := mappingStack.const K S
  -- a family is determined by its point of the base
  have key : ∀ z w : classifyingPrestack.vertexOver A ⟶ (mappingStackOver K (𝟙 S)).obj,
      z.left ≫ (mappingStackOver.proj K (𝟙 S)).hom.left =
        w.left ≫ (mappingStackOver.proj K (𝟙 S)).hom.left → z = w := by
    intro z w hzw
    have hfst : ∀ (y : classifyingPrestack.vertexOver A ⟶ (mappingStackOver K (𝟙 S)).obj)
        (v : (Δ[0] : SSet.{u + 1}) ⟶ K),
        (y.left ≫ (fibreProduct.fst m c).hom.left) ≫ evalAt v S =
          y.left ≫ (mappingStackOver.proj K (𝟙 S)).hom.left := fun y v =>
      (Category.assoc _ _ _).trans (congrArg (y.left ≫ ·)
        ((congrArg (_ ≫ ·) (Category.comp_id _).symm).trans (comp_evalAt_of_twoPoints v (𝟙 S))))
    have hev : ∀ {T : SSet.{u + 1}} (P Q : T ⟶ (mappingStack K S).points),
        P ≫ (mappingStack K S).proj = Q ≫ (mappingStack K S).proj →
        (∀ v : (Δ[0] : SSet.{u + 1}) ⟶ K, P ≫ evalAt v S = Q ≫ evalAt v S) → P = Q := by
      intro T P Q hPQ hv
      have he : K ◁ P ≫ InfinityCat.fibrewisePower.ev K S.obj =
          K ◁ Q ≫ InfinityCat.fibrewisePower.ev K S.obj := by
        refine twoPoints_hom_ext ?_ fun y => ?_
        · have e : ∀ R : T ⟶ (mappingStack K S).points,
              (K ◁ R ≫ InfinityCat.fibrewisePower.ev K S.obj) ≫ S.obj.hom =
                snd _ _ ≫ R ≫ (mappingStack K S).proj := fun R =>
            (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
              (InfinityCat.fibrewisePower.ev_hom K S.obj)).trans (whiskerLeft_snd_assoc _ _ _))
          exact (e P).trans ((congrArg (_ ≫ ·) hPQ).trans (e Q).symm)
        · have h1 := hv (yonedaEquiv.symm y.1)
          rw [comp_evalAt, comp_evalAt] at h1
          have hy : (lift (stdSimplex.isTerminalObj₀.from T ≫ yonedaEquiv.symm y.1) (𝟙 T)).app _
              y.2 = y := by
            refine Prod.ext ?_ rfl
            have h0 : (stdSimplex.isTerminalObj₀.from T).app _ y.2 =
                yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) := by
              apply SSet.stdSimplex.ext
              intro i
              exact Subsingleton.elim (α := Fin 1) _ _
            exact (congrArg ((yonedaEquiv.symm y.1).app _) h0).trans
              ((yonedaEquiv_comp _ _).symm.trans (by rw [Category.id_comp, Equiv.apply_symm_apply]))
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) y.2
          rw [← hy]
          exact h2
      apply (InfinityCat.fibrewisePower.isPullback K S.obj).hom_ext ?_ hPQ
      apply MonoidalClosed.uncurry_injective
      exact (MonoidalClosed.uncurry_natural_left _ _).trans
        (he.trans (MonoidalClosed.uncurry_natural_left _ _).symm)
    have hz₁ : z.left ≫ (fibreProduct.fst m c).hom.left =
        w.left ≫ (fibreProduct.fst m c).hom.left := by
      refine hev _ _ ?_ fun v => (hfst z v).trans (hzw.trans (hfst w v).symm)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact (congrArg (z.left ≫ ·) (Over.w (fibreProduct.fst m c).hom)).trans ((Over.w z).trans
        ((Over.w w).symm.trans (congrArg (w.left ≫ ·) (Over.w (fibreProduct.fst m c).hom)).symm))
    apply Over.OverMorphism.ext
    refine InfinityCat.pathFibreProduct.hom_ext hz₁ hzw ?_
    refine hev _ _ ?_ fun v => ?_
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine (congrArg (_ ≫ ·) (fibreProduct.homotopy_proj m c)).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (fibreProduct.homotopy_proj m c)).symm)
      exact (whiskerRight_fst_assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((Over.w z).trans (Over.w w).symm)).trans
          (whiskerRight_fst_assoc _ _ _).symm)
    · let H := InfinityCat.pathFibreProduct.homotopy m.hom c.hom
      have e₀ : ∀ y : classifyingPrestack.vertexOver A ⟶ (mappingStackOver K (𝟙 S)).obj,
          ι₀ ≫ (y.left ▷ Δ[1] ≫ H) ≫ evalAt v S =
            y.left ≫ (mappingStackOver.proj K (𝟙 S)).hom.left := fun y => by
        refine (congrArg (ι₀ ≫ ·) (Category.assoc _ _ _)).trans ((ι₀_comp_assoc _ _).trans ?_)
        refine (congrArg (fun t => y.left ≫ t) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ evalAt v S) (PrestackFibreProductSanity.ι₀_homotopy m c)))).trans ?_
        refine (congrArg (y.left ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (map_evalAt v (𝟙 S))))).trans ?_
        exact congrArg (y.left ≫ ·) (comp_evalAt_of_twoPoints v (𝟙 S))
      have e₁ : ∀ y : classifyingPrestack.vertexOver A ⟶ (mappingStackOver K (𝟙 S)).obj,
          ι₁ ≫ (y.left ▷ Δ[1] ≫ H) ≫ evalAt v S =
            y.left ≫ (mappingStackOver.proj K (𝟙 S)).hom.left := fun y => by
        refine (congrArg (ι₁ ≫ ·) (Category.assoc _ _ _)).trans ((ι₁_comp_assoc _ _).trans ?_)
        refine (congrArg (fun t => y.left ≫ t) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ evalAt v S) (PrestackFibreProductSanity.ι₁_homotopy m c)))).trans ?_
        exact congrArg (y.left ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (const_evalAt v S)).trans (Category.comp_id _)))
      refine twoPoints_cylinder_ext ?_ ((e₀ z).trans (hzw.trans (e₀ w).symm))
        ((e₁ z).trans (hzw.trans (e₁ w).symm))
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine (congrArg (_ ≫ ·) (evalAt_proj v S)).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (evalAt_proj v S)).symm)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine (congrArg (_ ≫ ·) (fibreProduct.homotopy_proj m c)).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (fibreProduct.homotopy_proj m c)).symm)
      exact (whiskerRight_fst_assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((Over.w z).trans (Over.w w).symm)).trans
          (whiskerRight_fst_assoc _ _ _).symm)
  let π₂ := snd (animatedAlgebras k) (nerve (Discrete (ULift.{u + 1} Bool)))
  let value : (classifyingPrestack.vertexOver A ⟶ (mappingStackOver K (𝟙 S)).obj) → Bool := fun z =>
    ((π₂.app _ (yonedaEquiv (z.left ≫ (mappingStackOver.proj K (𝟙 S)).hom.left))).obj 0).as.down
  have hinj : Function.Injective value := fun z w h => key z w (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact (congrArg (z.left ≫ ·) (Over.w (mappingStackOver.proj K (𝟙 S)).hom)).trans
        ((Over.w z).trans ((Over.w w).symm.trans
          (congrArg (w.left ≫ ·) (Over.w (mappingStackOver.proj K (𝟙 S)).hom)).symm))
    · refine MappingStackSanity.discrete_hom_ext fun y => ?_
      obtain rfl : y = yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) := by
        apply SSet.stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
      exact Discrete.ext (ULift.ext _ _ h))
  cases hf : value f <;> cases hg : value g <;> cases hh : value h <;>
    first
      | exact Or.inl (hinj (hf.trans hg.symm))
      | exact Or.inr (Or.inl (hinj (hg.trans hh.symm)))
      | exact Or.inr (Or.inr (hinj (hf.trans hh.symm)))

/-- Over the point the first projection identifies the mapping stack with the absolute one. -/
theorem isIso_fst_over_point (K : SSet.{u + 1}) (X : Prestack k) :
    IsIso (fibreProduct.fst (mappingStack.map K (toPoint X)) (mappingStack.const K (point k))) := by
  let M := mappingStackOver K (toPoint X)
  have hbij : ∀ T : Prestack k, Function.Bijective
      (fun z : T.obj ⟶ M.obj => (z ≫ InfinityCat.pathFibreProduct.fst _ _,
        z ≫ InfinityCat.pathFibreProduct.snd _ _)) := fun T =>
    InfinityCat.pathFibreProduct.bijective_projections
      (f := (mappingStack.map K (toPoint X)).hom) (g := (mappingStack.const K (point k)).hom)
      (T := T.obj) (fun T' => InfinityCat.fibrewisePower.subsingleton_hom_base K T')
      (fun T' => ⟨InfinityCat.fibrewisePower.lift (snd _ _ ≫ T'.hom) (Category.comp_id _)⟩)
  have huniq : ∀ {T : Prestack k} (a b : T.obj ⟶ (point k).obj), a = b := fun a b =>
    Over.OverMorphism.ext ((Category.comp_id _).symm.trans ((Over.w a).trans
      ((Over.w b).symm.trans (Category.comp_id _))))
  let q := (hbij (mappingStack K X)).2
    (𝟙 _, Over.homMk (mappingStack K X).proj (Category.comp_id _))
  refine ⟨ObjectProperty.homMk q.choose, ?_, ?_⟩
  · refine ObjectProperty.hom_ext _ ((hbij M).1 (Prod.ext ?_ (huniq _ _)))
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg Prod.fst q.choose_spec)) ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact ObjectProperty.hom_ext _ (congrArg Prod.fst q.choose_spec)

/-- **The circle over a base.** Over the point the mapping stack out of a circle of two arcs is
the loop stack over the point. -/
theorem nonempty_iso_loopStackOver (X : Prestack k) :
    Nonempty (mappingStackOver MappingStackSanity.twoArcs.{u + 1} (toPoint X) ≅
      loopStackOver (toPoint X)) := by
  have := isIso_fst_over_point MappingStackSanity.twoArcs.{u + 1} X
  exact ⟨@asIso _ _ _ _ (fibreProduct.fst
    (mappingStack.map MappingStackSanity.twoArcs.{u + 1} (toPoint X))
    (mappingStack.const MappingStackSanity.twoArcs.{u + 1} (point k))) this ≪≫
      (MappingStackSanity.nonempty_iso_loopStack X).some⟩

/-- The constant interval over an algebra. -/
abbrev edgeOver (A : (animatedAlgebras k) _⦋0⦌) : Over (animatedAlgebras k) :=
  Over.mk (SSet.const A : Δ[1] ⟶ animatedAlgebras k)

/-- An end of the constant interval. -/
abbrev endAt (A : (animatedAlgebras k) _⦋0⦌) (j : Fin 2) :
    classifyingPrestack.vertexOver A ⟶ edgeOver A :=
  Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm j)) (SSet.comp_const _ _)

/-- Two points over one algebra lie in one component of the space of points. -/
def Joined {M : Over (animatedAlgebras k)} {A : (animatedAlgebras k) _⦋0⦌}
    (z z' : classifyingPrestack.vertexOver A ⟶ M) : Prop :=
  ∃ w : edgeOver A ⟶ M, endAt A 0 ≫ w = z ∧ endAt A 1 ≫ w = z'

/-- An isomorphism keeps components. -/
theorem joined_comp_iff {M N : Over (animatedAlgebras k)} (i : M ≅ N)
    {A : (animatedAlgebras k) _⦋0⦌} (z z' : classifyingPrestack.vertexOver A ⟶ M) :
    Joined (z ≫ i.hom) (z' ≫ i.hom) ↔ Joined z z' := by
  constructor
  · rintro ⟨w, h₀, h₁⟩
    refine ⟨w ≫ i.inv, ?_, ?_⟩
    · rw [← Category.assoc, h₀, Category.assoc, i.hom_inv_id, Category.comp_id]
    · rw [← Category.assoc, h₁, Category.assoc, i.hom_inv_id, Category.comp_id]
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨w ≫ i.hom, (Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm⟩

/-- Families in a constant classifying space are maps to the nerve of the group. -/
def familyEquiv (G : Type (u + 1)) [Group G] (K : SSet.{u + 1}) (T : Over (animatedAlgebras k)) :
    (T ⟶ (mappingStack K (classifyingPrestack k G)).obj) ≃ (K ⊗ T.left ⟶ nerve (SingleObj G)) where
  toFun w := K ◁ w.left ≫
    InfinityCat.fibrewisePower.ev K (classifyingPrestack k G).obj ≫ snd _ _
  invFun Φ := InfinityCat.fibrewisePower.lift (lift (snd _ _ ≫ T.hom) Φ) (lift_fst _ _)
  left_inv w := by
    apply InfinityCat.fibrewisePower.hom_ext
    refine (InfinityCat.fibrewisePower.lift_ev _ _).trans ?_
    apply CartesianMonoidalCategory.hom_ext
    · refine (lift_fst _ _).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·)
        (InfinityCat.fibrewisePower.ev_hom K (classifyingPrestack k G).obj)).symm
      exact (congrArg (_ ≫ ·) (Over.w w).symm).trans (whiskerLeft_snd_assoc _ _ _).symm
    · exact (lift_snd _ _).trans (Category.assoc _ _ _).symm
  right_inv Φ := (congrArg (· ≫ snd _ _) (InfinityCat.fibrewisePower.lift_ev _ _) |> fun e =>
    ((Category.assoc _ _ _).symm.trans e).trans (lift_snd _ _))

/-- **A value of the circle.** For the classifying space of a group the components of the
mapping stack over the point out of a circle, over any algebra, are the conjugacy classes. -/
theorem exists_components_mappingStackOver (G : Type (u + 1)) [Group G]
    (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ q : (classifyingPrestack.vertexOver A ⟶ (mappingStackOver
        MappingStackSanity.twoArcs.{u + 1} (toPoint (classifyingPrestack k G))).obj) → G,
      Function.Surjective q ∧ ∀ z z', Joined z z' ↔ IsConj (q z) (q z') := by
  let C : SSet.{u + 1} := MappingStackSanity.twoArcs.{u + 1}
  let X := classifyingPrestack k G
  have := isIso_fst_over_point C X
  let i := (ObjectProperty.ι _).mapIso (asIso (fibreProduct.fst (mappingStack.map C (toPoint X))
    (mappingStack.const C (point k))))
  let sec : C ⟶ C ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hsec : fst C Δ[0] ≫ sec = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _
    (by simp [sec]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let circle (z : classifyingPrestack.vertexOver A ⟶ (mappingStackOver C (toPoint X)).obj) :
      C ⟶ nerve (SingleObj G) := sec ≫ familyEquiv G C _ (z ≫ i.hom)
  have hcircle : Function.Bijective circle := by
    constructor
    · intro z z' h
      refine (cancel_mono i.hom).1 ((familyEquiv G C _).injective ?_)
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hsec).symm.trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hsec).trans (Category.id_comp _))))))
    · intro Φ
      refine ⟨(familyEquiv G C (classifyingPrestack.vertexOver A)).symm (fst _ _ ≫ Φ) ≫ i.inv, ?_⟩
      change sec ≫ familyEquiv G C (classifyingPrestack.vertexOver A)
        (((familyEquiv G C (classifyingPrestack.vertexOver A)).symm (fst _ _ ≫ Φ) ≫ i.inv) ≫
          i.hom) = Φ
      refine (congrArg (fun y => sec ≫ familyEquiv G C (classifyingPrestack.vertexOver A) y)
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) i.inv_hom_id).trans (Category.comp_id _)))).trans ?_
      refine (congrArg (sec ≫ ·) (Equiv.apply_symm_apply _ _)).trans ?_
      exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)
  have hend : ∀ (w : edgeOver A ⟶ (mappingStack C X).obj) (j : Fin 2),
      sec ≫ familyEquiv G C _ (endAt A j ≫ w) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ familyEquiv G C _ w := fun w j => by
    change sec ≫ C ◁ ((endAt A j).left ≫ w.left) ≫ _ = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc sec]
    congr 1
  refine ⟨fun z => FurtherTheory.RelativeMappingStack.quotient (circle z), fun g => ?_,
    fun z z' => ?_⟩
  · obtain ⟨Φ, ha, hb⟩ := FurtherTheory.RelativeMappingStack.exists_circle (1 : G) g
    obtain ⟨z, rfl⟩ := hcircle.2 Φ
    exact ⟨z, by
      change (_)⁻¹ * _ = g
      rw [ha, hb, inv_one, one_mul]⟩
  · refine (joined_comp_iff i z z').symm.trans (Iff.trans ?_
      (FurtherTheory.RelativeMappingStack.exists_homotopy_iff_isConj (circle z) (circle z')))
    constructor
    · rintro ⟨w, h₀, h₁⟩
      exact ⟨familyEquiv G C _ w,
        (hend w 0).symm.trans (congrArg (fun y => sec ≫ familyEquiv G C _ y) h₀),
        (hend w 1).symm.trans (congrArg (fun y => sec ≫ familyEquiv G C _ y) h₁)⟩
    · rintro ⟨H, h₀, h₁⟩
      have hinj : ∀ y y' : classifyingPrestack.vertexOver A ⟶ (mappingStack C X).obj,
          sec ≫ familyEquiv G C _ y = sec ≫ familyEquiv G C _ y' → y = y' := fun y y' h =>
        (familyEquiv G C _).injective ((Category.id_comp _).symm.trans
          ((congrArg (· ≫ _) hsec).symm.trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) hsec).trans (Category.id_comp _)))))))
      refine ⟨(familyEquiv G C (edgeOver A)).symm H, hinj _ _ ?_, hinj _ _ ?_⟩
      · exact (hend _ 0).trans ((congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _)).trans h₀)
      · exact (hend _ 1).trans ((congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _)).trans h₁)

/-- **A value of the loops.** For the classifying space of a group the free loops over the point
have one component over each algebra for each conjugacy class: `LBG = G/G`. -/
theorem exists_components_loopStackOver (G : Type (u + 1)) [Group G]
    (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ q : (classifyingPrestack.vertexOver A ⟶
        (loopStackOver (toPoint (classifyingPrestack k G))).obj) → G,
      Function.Surjective q ∧ ∀ z z', Joined z z' ↔ IsConj (q z) (q z') := by
  obtain ⟨q, hq, hj⟩ := exists_components_mappingStackOver G A
  obtain ⟨e⟩ := nonempty_iso_loopStackOver (classifyingPrestack k G)
  let i := (ObjectProperty.ι _).mapIso e
  refine ⟨fun z => q (z ≫ i.inv), fun g => ?_, fun z z' => ?_⟩
  · obtain ⟨y, rfl⟩ := hq g
    exact ⟨y ≫ i.hom, by simp⟩
  · exact (joined_comp_iff i.symm z z').symm.trans (hj _ _)

/-- The two base points of a loop have images in the base that are equivalent over the algebra. -/
theorem areNaturallyEquivalentOver_proj (π : X ⟶ S) :
    InfinityCat.AreNaturallyEquivalentOver S.obj.hom (loopStackOver.proj π).hom.left
      (fibreProduct.snd (diagonalOver π) (diagonalOver π) ≫ π).hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨H, hp, h₀, h₁⟩ := exists_homotopy_loop_proj π
  exact areNaturallyEquivalentOver_of_overHomotopy (T := (loopStackOver π).obj) S.property
    H h₀ h₁ hp

/-- A point of the mapping stack over `S` lies over the image of each of its values. -/
theorem areNaturallyEquivalentOver_value {K : SSet.{u + 1}} (v : (Δ[0] : SSet.{u + 1}) ⟶ K)
    (π : X ⟶ S) :
    InfinityCat.AreNaturallyEquivalentOver S.obj.hom
      ((fibreProduct.fst (mappingStack.map K π) (mappingStack.const K S)).hom.left ≫
        (lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫
          InfinityCat.fibrewisePower.ev K X.obj) ≫ π.hom.left)
      (mappingStackOver.proj K π).hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨H, hp, h₀, h₁⟩ := exists_homotopy_proj v π
  exact areNaturallyEquivalentOver_of_overHomotopy (T := (mappingStackOver K π).obj) S.property
    H h₀ h₁ hp

/-- **Points.** Over an algebra the points are the maps from `K` to the points of `X` with a path
from the composite to a constant map at the point of `S`. -/
theorem exists_iso_fibre (K : SSet.{u + 1}) (π : X ⟶ S) (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ e : fibreAt (mappingStackOver K π).obj A ≅
        HigherCat.hoPullback ((ihom K).map (fibreMapAt π.hom A))
          (MonoidalClosed.curry (snd K (fibreAt S.obj A))),
      e.hom ≫ HigherCat.hoPullback.snd _ _ = fibreMapAt (mappingStackOver.proj K π).hom A :=
  nonempty_iso_familiesFibre K π.hom A

/-- The diagonal of the points of `X` over an algebra in their homotopy fibre square. -/
abbrev fibreDiagonal (π : X ⟶ S) (A : (animatedAlgebras k) _⦋0⦌) :
    fibreAt X.obj A ⟶ HigherCat.hoPullback (fibreMapAt π.hom A) (fibreMapAt π.hom A) :=
  HigherCat.hoPullback.lift (a := 𝟙 _) (b := 𝟙 _) rfl

/-- **Points.** Over an algebra the loops over `S` are the self-intersection of the diagonal of
the points of `X` over those of `S`, and lie over their first point. -/
theorem exists_iso_fibre_loops (π : X ⟶ S) (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ e : fibreAt (loopStackOver π).obj A ≅
        HigherCat.hoPullback (fibreDiagonal π A) (fibreDiagonal π A),
      e.hom ≫ HigherCat.hoPullback.fst _ _ ≫ fibreMapAt π.hom A =
        fibreMapAt (loopStackOver.proj π).hom A := by
  obtain ⟨e, he⟩ := nonempty_iso_loopsFibre π.hom A
  refine ⟨e, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he)).trans ?_⟩
  exact (InfinityCat.pathFibreProduct.fibreMap_comp _ _ A).symm

/-- **Contractible spaces.** Out of a contractible space the constant maps are an equivalence. -/
theorem exists_equivalence_contractible {K : SSet.{u + 1}}
    (hK : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from K)) (π : X ⟶ S) :
    ∃ c : X ⟶ mappingStackOver K π, c ≫ mappingStackOver.proj K π = π ∧
      c ≫ fibreProduct.fst _ _ = mappingStack.const K X ∧
      InfinityCat.IsEquivalenceOver X.obj.hom (mappingStackOver K π).obj.hom c.hom.left :=
  ⟨fibreProduct.lift (mappingStack.const K X) π (const_map K π),
    (FibreProductMapSanity.lift_fst_snd _ _ _ (const_map K π)).2,
    (FibreProductMapSanity.lift_fst_snd _ _ _ (const_map K π)).1,
    have := animatedAlgebras.quasicategory k
    isEquivalenceOver_constFamily π.hom X.property S.property hK⟩

/-- Over itself `S` has no families but the constant ones: the mapping stack over `S` is `S`. -/
theorem isEquivalenceOver_proj_self (K : SSet.{u + 1}) (S : Prestack k) :
    InfinityCat.IsEquivalenceOver (mappingStackOver K (𝟙 S)).obj.hom S.obj.hom
      (mappingStackOver.proj K (𝟙 S)).hom.left := by
  have := animatedAlgebras.quasicategory k
  refine InfinityCat.isEquivalenceOver_of_isWeakEquivalence_fibres
    (mappingStackOver K (𝟙 S)).property S.property (mappingStackOver.proj K (𝟙 S)).hom fun A => ?_
  obtain ⟨e, he⟩ := nonempty_iso_familiesFibre K (𝟙 S : S ⟶ S).hom A
  have : IsIso ((ihom K).map (fibreMapAt (𝟙 S : S ⟶ S).hom A)) := by
    rw [show fibreMapAt (𝟙 S : S ⟶ S).hom A = 𝟙 _ from fibreMapAt_id S.obj A]
    infer_instance
  refine (congrArg HigherCat.IsWeakEquivalence he).mp ?_
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (HigherCat.isWeakEquivalence_hoPullback_snd_of_isIso _ _)

/-- The standard simplices are contractible: each contracts to its last vertex. -/
theorem isWeakEquivalence_simplex (n : ℕ) :
    HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) := by
  let P := ULift.{u} (Fin (n + 1))
  let top : P := ULift.up (Fin.last n)
  let α : (𝟭 P) ⟶ (Functor.const P).obj top :=
    { app := fun i => homOfLE (show i ≤ top from Fin.le_last i.down) }
  let e := stdSimplex.isoNerve.{u} n
  let x₀ : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const ((e.inv).app _ (nerveEquiv.symm top))
  refine HigherCat.isWeakEquivalence_of_contraction x₀ _ (HigherCat.homotopyOfEnds
    (e.hom ▷ Δ[1] ≫ HigherCat.nerveHomotopyMap α ≫ e.inv) ?_ ?_)
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀, HigherCat.nerveHomotopyMap_ι₀]
    exact e.hom_inv_id
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, HigherCat.nerveHomotopyMap_ι₁]
    refine Eq.trans ?_ (SSet.comp_const _ _).symm
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl

/-- **Two contractible pieces.** Out of two contractible pieces glued along `A₀` the mapping
stack over `S` is the self-intersection of the constant maps into the one out of `A₀`. -/
theorem exists_equivalence_glued_pieces {A₀ A₁ A₂ P : SSet.{u + 1}} {i : A₀ ⟶ A₁} {j : A₀ ⟶ A₂}
    {p : A₁ ⟶ P} {q : A₂ ⟶ P} [Mono i] (sq : IsPushout i j p q)
    (h₁ : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from A₁))
    (h₂ : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from A₂)) (π : X ⟶ S) :
    ∃ c : X ⟶ mappingStackOver A₀ π, c ≫ mappingStackOver.proj A₀ π = π ∧
      c ≫ fibreProduct.fst _ _ = mappingStack.const A₀ X ∧
      ∃ (G : Prestack k) (g : G ⟶ S) (a : mappingStackOver P π ⟶ G) (b : fibreProduct c c ⟶ G),
        a ≫ g = mappingStackOver.proj P π ∧ b ≫ g = fibreProduct.fst c c ≫ π ∧
        InfinityCat.IsEquivalenceOver (mappingStackOver P π).obj.hom G.obj.hom a.hom.left ∧
        InfinityCat.IsEquivalenceOver (fibreProduct c c).obj.hom G.obj.hom b.hom.left := by
  have := animatedAlgebras.quasicategory k
  refine ⟨fibreProduct.lift (mappingStack.const A₀ X) π (const_map A₀ π),
    (FibreProductMapSanity.lift_fst_snd _ _ _ (const_map A₀ π)).2,
    (FibreProductMapSanity.lift_fst_snd _ _ _ (const_map A₀ π)).1, ?_⟩
  obtain ⟨G, hG, g, a, b, ha, hb, ha', hb'⟩ :=
    exists_equivalence_glued π.hom X.property S.property sq h₁ h₂
  exact ⟨⟨G, hG⟩, ObjectProperty.homMk g, ObjectProperty.homMk a, ObjectProperty.homMk b,
    ObjectProperty.hom_ext _ ha, ObjectProperty.hom_ext _ hb, ha', hb'⟩

/-- **The circle.** The mapping stack over `S` out of a circle is the loop stack over `S`. -/
theorem exists_equivalence_circle (π : X ⟶ S) :
    ∃ (G : Prestack k) (g : G ⟶ S) (a : mappingStackOver MappingStackSanity.twoArcs.{u + 1} π ⟶ G)
      (b : loopStackOver π ⟶ G),
      a ≫ g = mappingStackOver.proj _ π ∧ b ≫ g = loopStackOver.proj π ∧
      InfinityCat.IsEquivalenceOver (mappingStackOver MappingStackSanity.twoArcs.{u + 1} π).obj.hom
        G.obj.hom a.hom.left ∧
      InfinityCat.IsEquivalenceOver (loopStackOver π).obj.hom G.obj.hom b.hom.left := by
  have := animatedAlgebras.quasicategory k
  have : Mono MappingStackSanity.ends.{u + 1} :=
    FoundationalLemmas.Joyal.mono_coprod_desc_points _ _ fun h => by
      have h' := congrArg stdSimplex.obj₀Equiv h
      change (0 : Fin 2) = 1 at h'
      exact absurd h' (by decide)
  let hi := Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u + 1}))
  have : Mono (hi.to (Δ[0] : SSet.{u + 1})) := by
    rw [hi.hom_ext (hi.to _) (⊥ : Subcomplex _).ι]
    infer_instance
  have sq₀ := IsPushout.of_is_coproduct' (coprodIsCoprod (Δ[0] : SSet.{u + 1}) Δ[0]) hi
  have h₁ := HigherCat.isWeakEquivalence_stdSimplex_one_from.{u + 1}
  have h₀ : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u + 1})) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _)]
    exact HigherCat.isWeakEquivalence_id _
  obtain ⟨G, hG, g, a, b, ha, hb, ha', hb'⟩ := exists_equivalence_loops π.hom X.property S.property
    (IsPushout.of_hasPushout MappingStackSanity.ends.{u + 1} MappingStackSanity.ends.{u + 1}) sq₀
    (fun c => ⟨fun x => x.2⟩) h₁ h₁ h₀ h₀
  exact ⟨⟨G, hG⟩, ObjectProperty.homMk g, ObjectProperty.homMk a, ObjectProperty.homMk b,
    ObjectProperty.hom_ext _ ha, ObjectProperty.hom_ext _ hb, ha', hb'⟩

/-- Over itself `S` has no loops but the constant ones: the loop stack over `S` is `S`. -/
theorem isEquivalenceOver_loop_proj_self (S : Prestack k) :
    InfinityCat.IsEquivalenceOver (loopStackOver (𝟙 S)).obj.hom S.obj.hom
      (loopStackOver.proj (𝟙 S)).hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨G, g, a, b, ha, hb, ha', hb'⟩ := exists_equivalence_circle (𝟙 S)
  refine InfinityCat.isEquivalenceOver_of_isWeakEquivalence_fibres
    (loopStackOver (𝟙 S)).property S.property (loopStackOver.proj (𝟙 S)).hom fun A => ?_
  have hc : ∀ {Y Y' Z : Prestack k} (f : Y ⟶ Y') (f' : Y' ⟶ Z),
      fibreMapAt (f ≫ f').hom A = fibreMapAt f.hom A ≫ fibreMapAt f'.hom A := fun f f' =>
    InfinityCat.pathFibreProduct.fibreMap_comp _ _ A
  have hg : HigherCat.IsWeakEquivalence (fibreMapAt g.hom A) :=
    HigherCat.IsWeakEquivalence.of_comp_left (isWeakEquivalence_fibreMapAt G.property a.hom ha' A)
      ((congrArg HigherCat.IsWeakEquivalence ((hc a g).symm.trans
        (congrArg (fun f : _ ⟶ S => fibreMapAt f.hom A) ha))).mpr
          (isWeakEquivalence_fibreMapAt S.property _ (isEquivalenceOver_proj_self _ S) A))
  exact (congrArg HigherCat.IsWeakEquivalence ((hc b g).symm.trans
    (congrArg (fun f : _ ⟶ S => fibreMapAt f.hom A) hb))).mp
      ((isWeakEquivalence_fibreMapAt G.property b.hom hb' A).comp hg)

/-- The map of classifying prestacks of a homomorphism. -/
abbrev classifyingMap {G H : Type (u + 1)} [Group G] [Group H] (φ : G →* H) :
    classifyingPrestack k G ⟶ classifyingPrestack k H :=
  ObjectProperty.homMk (Over.homMk
    (animatedAlgebras k ◁ nerveMap (SingleObj.mapHom G H φ)) (whiskerLeft_fst _ _))

/-- **`LBG` relative to `BH`.** Over an algebra the loops of `BG` over `BH` are, up to weak
homotopy equivalence, the groupoid of `G` acting by conjugation on the kernel. -/
theorem exists_weakEquivalence_loops_kernel {G H : Type (u + 1)} [Group G] [Group H] (φ : G →* H)
    (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ r : fibreAt (loopStackOver (classifyingMap (k := k) φ)).obj A ⟶
        nerve (ActionCategory (ConjAct G) φ.ker), HigherCat.IsWeakEquivalence r := by
  obtain ⟨r, hr⟩ := exists_isWeakEquivalence_selfIntersection φ
    (fibreMapAt (classifyingMap (k := k) φ).hom A) (constantFibreIso _ A) (constantFibreIso _ A)
    (by
      simp only [constantFibreIso]
      erw [pullbackFibreMap_fst_assoc, whiskerLeft_snd]
      exact (Category.assoc _ _ _).symm)
  obtain ⟨e, -⟩ := exists_iso_fibre_loops (classifyingMap (k := k) φ) A
  exact ⟨e.hom ≫ r, (HigherCat.isWeakEquivalence_of_isIso _).comp hr⟩

/-- **`LBG = G/G`.** Over an algebra the loops of `BG` over the point are, up to weak homotopy
equivalence, the groupoid of `G` acting on itself by conjugation. -/
theorem exists_weakEquivalence_loops_classifying (G : Type (u + 1)) [Group G]
    (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ r : fibreAt (loopStackOver (toPoint (classifyingPrestack k G))).obj A ⟶
        nerve (ActionCategory (ConjAct G) G), HigherCat.IsWeakEquivalence r :=
  exists_weakEquivalence_loopStack G A

/-- **Local systems on the circle.** Over an algebra the mapping stack out of a circle into `BG`
is, up to weak homotopy equivalence, the groupoid of `G` acting on itself by conjugation. -/
theorem exists_weakEquivalence_circle_classifying (G : Type (u + 1)) [Group G]
    (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ r : fibreAt (mappingStackOver MappingStackSanity.twoArcs.{u + 1}
        (toPoint (classifyingPrestack k G))).obj A ⟶ nerve (ActionCategory (ConjAct G) G),
      HigherCat.IsWeakEquivalence r := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨W, g, a, b, -, -, ha, hb⟩ := exists_equivalence_circle (toPoint (classifyingPrestack k G))
  obtain ⟨r, hr⟩ := exists_weakEquivalence_loops_classifying G A
  have := InfinityCat.kanComplex_fibre_of_leftFibration W.property A
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (loopStackOver (toPoint (classifyingPrestack k G))).property A
  obtain ⟨b', h₁, h₂⟩ := (isWeakEquivalence_fibreMapAt W.property b.hom hb A).exists_homotopyInverse
  exact ⟨fibreMapAt a.hom A ≫ b' ≫ r, (isWeakEquivalence_fibreMapAt W.property a.hom ha A).comp
    ((HigherCat.isWeakEquivalence_of_homotopyInverse b' _ h₂ h₁).comp hr)⟩

/-- The constant prestack of a Kan complex. -/
def constantSpace (W : SSet.{u + 1}) [SSet.KanComplex W] : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) W),
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _)
        SSet.stdSimplex.isTerminalObj₀).flip
      (InfinityFoundations.leftFibrations_toPoint _)⟩

/-- **Free loop spaces.** For a constant prestack the loops over an algebra are the free loop
space: the maps from a circle into the space. -/
theorem nonempty_iso_free_loops (W : SSet.{u + 1}) [SSet.KanComplex W]
    (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty (fibreAt (loopStackOver (toPoint (constantSpace (k := k) W))).obj A ≅
      (ihom MappingStackSanity.twoArcs.{u + 1}).obj W) := by
  obtain ⟨e⟩ := MappingStackSanity.nonempty_iso_loopStack (constantSpace (k := k) W)
  have hc : ∀ {Y Y' : Over (animatedAlgebras k)} (f : Y ⟶ Y') (f' : Y' ⟶ Y), f ≫ f' = 𝟙 Y →
      fibreMapAt f A ≫ fibreMapAt f' A = 𝟙 _ := fun f f' h => by
    rw [← InfinityCat.pathFibreProduct.fibreMap_comp, h]
    exact fibreMapAt_id _ _
  exact ⟨⟨fibreMapAt e.inv.hom A, fibreMapAt e.hom.hom A,
      hc _ _ (congrArg InducedCategory.Hom.hom e.inv_hom_id),
      hc _ _ (congrArg InducedCategory.Hom.hom e.hom_inv_id)⟩ ≪≫
    fibrePowerIso _ _ A ≪≫ (ihom _).mapIso (constantFibreIso W A)⟩

/-- **Spheres.** Two `n`-cells glued along their boundary: the mapping stack over `S` is the
self-intersection of the constant maps into the one out of the boundary sphere. -/
theorem exists_equivalence_sphere (n : ℕ) (π : X ⟶ S) :
    ∃ c : X ⟶ mappingStackOver (∂Δ[n] : SSet.{u + 1}) π,
      c ≫ mappingStackOver.proj _ π = π ∧ c ≫ fibreProduct.fst _ _ = mappingStack.const _ X ∧
      ∃ (G : Prestack k) (g : G ⟶ S)
        (a : mappingStackOver (pushout (SSet.boundary.{u + 1} n).ι (SSet.boundary.{u + 1} n).ι) π
          ⟶ G)
        (b : fibreProduct c c ⟶ G),
        a ≫ g = mappingStackOver.proj _ π ∧ b ≫ g = fibreProduct.fst c c ≫ π ∧
        InfinityCat.IsEquivalenceOver (mappingStackOver (pushout (SSet.boundary.{u + 1} n).ι
          (SSet.boundary.{u + 1} n).ι) π).obj.hom G.obj.hom a.hom.left ∧
        InfinityCat.IsEquivalenceOver (fibreProduct c c).obj.hom G.obj.hom b.hom.left :=
  exists_equivalence_glued_pieces (IsPushout.of_hasPushout _ _)
    (isWeakEquivalence_simplex n) (isWeakEquivalence_simplex n) π

/-- **Local systems on spheres.** For `n ≥ 2` the mapping stack over the point out of the
`n`-sphere into `BG` is `BG`, along the constant maps. -/
theorem exists_isIso_sphere_classifying (G : Type (u + 1)) [Group G] (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : MappingStackSanity.constantClassifying (k := k) G ⟶
        mappingStackOver (MappingStackSanity.simplexSphere.{u} n) (toPoint _),
      c ≫ fibreProduct.fst _ _ = mappingStack.const _ _ ∧ IsIso c := by
  let X : Prestack k := MappingStackSanity.constantClassifying G
  let K := MappingStackSanity.simplexSphere.{u} n
  obtain ⟨c, -, hc⟩ := exists_constant K (toPoint X)
  have hK : IsIso (mappingStack.const K X) :=
    MappingStackSanity.isIso_constantMaps_sphere (G := G) n hn
  have hfst := isIso_fst_over_point K X
  exact ⟨c, hc, @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ hfst hK hc⟩

end DerivedGeometry.Prestack.RelativeMappingStackSanity

end
