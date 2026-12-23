import Canon.AlgebraicTopology.SimplicialSpace.Segal
import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space
import Canon.Geometry.Manifold.Euclidean.Defs
import Mathlib.Geometry.Diffeology.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Widesubcategory

universe u

open CategoryTheory Limits Opposite CoordinateSpace
open scoped ContDiff

namespace Bordism

structure Parameters (n d : ℕ) (A : Type) where
  M : Set (A → ℝ)
  manifoldInterior : Set (A → ℝ)
  manifoldInterior_subset : manifoldInterior ⊆ M
  subset_closure_manifoldInterior : M ⊆ closure manifoldInterior
  m : ℕ
  isSmoothManifold : IsSmoothManifold manifoldInterior m
  Ψ : Type u
  [diffeology : DiffeologicalSpace Ψ]
  support : Ψ → Set (A ⊕ Fin n → ℝ)
  isSmoothManifold_support : ∀ s, IsSmoothManifold (support s) d
  support_subset : ∀ s, support s ⊆ {x | (fun a => x (.inl a)) ∈ manifoldInterior}
  isClosed_support : ∀ s, ∃ C, IsClosed C ∧ support s = C ∩ {x | (fun a => x (.inl a)) ∈ M}

attribute [instance] Parameters.diffeology

def orderedTuples (k : ℕ) : Set (Fin (k + 1) → ℝ) := {t | Monotone t}

def IsCylindricalOver {X X₁ X₂ : Type*} (p₁ : X → X₁) (p₂ : X → X₂) (U : Set X₁)
    (W : Set X) : Prop :=
  ∃ W₀ : Set X₂, ∀ x, p₁ x ∈ U → (x ∈ W ↔ p₂ x ∈ W₀)

def IsCylindricalNear {X X₁ X₂ : Type*} [TopologicalSpace X₁] (p₁ : X → X₁) (p₂ : X → X₂)
    (Z : Set X₁) (W : Set X) : Prop :=
  ∃ U, IsOpen U ∧ Z ⊆ U ∧ IsCylindricalOver p₁ p₂ U W

variable {n N : ℕ} {A : Type}

def IsCylindricalNearCoords (T : Set (Fin N)) (Z : Set (T → ℝ)) (W : Set (A ⊕ Fin N → ℝ)) :
    Prop :=
  IsCylindricalNear (fun x (j : T) => x (.inr j.1))
    (fun x => (fun a => x (.inl a), fun j : ↥Tᶜ => x (.inr j.1))) Z W

def slab (T : Set (Fin N)) (c : Fin N) (s : ℝ) : Set (T → ℝ) := {u | ∀ h : c ∈ T, u ⟨c, h⟩ = s}

def IsGlobular (i : Fin N) (s : ℝ) (W : Set (A ⊕ Fin N → ℝ)) : Prop :=
  IsCylindricalNearCoords (Set.Ici i) (slab _ i s) W

def IsGlobularSplit (i : Fin N) (s : ℝ) (W : Set (A ⊕ Fin N → ℝ)) : Prop :=
  (i.val + 1 < N → IsGlobular i s W) ∧ (i.val + 1 = N → IsCylindricalNear (fun x => x (.inr i))
    (fun x => (fun a => x (.inl a), fun j : {j // j ≠ i} => x (.inr j.1))) {s} W)

def IsRegularValueCoord (W : Set (A ⊕ Fin N → ℝ)) (i : Fin N) (s : ℝ) : Prop :=
  ∀ x ∈ W, x (.inr i) = s → ∃ v ∈ tangentSpace W x, v (.inr i) ≠ 0

def IsGlobularI (i : Fin N) (s : ℝ) (W : Set (A ⊕ Fin N → ℝ)) : Prop :=
  (i.val + 1 < N → IsGlobular i s W) ∧ (i.val + 1 = N → IsRegularValueCoord W i s)

def IsGlobularBelowLast (i : Fin N) (s : ℝ) (W : Set (A ⊕ Fin N → ℝ)) : Prop :=
  i.val + 1 < N → IsCylindricalNearCoords {j | i ≤ j ∧ j.val + 1 < N} (slab _ i s) W

def IsGlobularIV (i : Fin N) (s : ℝ) (W : Set (A ⊕ Fin N → ℝ)) : Prop :=
  IsGlobularBelowLast i s W ∧ (i.val + 1 = N → IsRegularValueCoord W i s)

def IsGlobularIII (i : Fin N) (s : ℝ) (W : Set (A ⊕ Fin N → ℝ)) : Prop :=
  IsGlobularBelowLast i s W ∧ (i.val + 1 = N → IsRegularValueCoord W i s) ∧
    ∀ l : Fin N, l.val + 1 = N → i.val + 1 < N → ∃ L : ℝ, IsCylindricalNearCoords (Set.Ici i)
      {u | u ∈ slab _ i s ∧ ∀ h : l ∈ Set.Ici i, u ⟨l, h⟩ ≤ L} W

abbrev Tuples (k : Fin n → SimplexCategoryᵒᵖ) : Type := ∀ i, Fin ((k i).unop.len + 1) → ℝ

abbrev Condition (n : ℕ) (B : Type) : Type :=
  ∀ k : Fin n → SimplexCategoryᵒᵖ, Tuples k → Set (B → ℝ) → Prop

def IsGlobularII : Condition N (A ⊕ Fin N) := fun _ t W =>
  ∀ i j, IsGlobularBelowLast i (t i j) W ∧ (i.val + 1 = N → IsRegularValueCoord W i (t i j)) ∧
    ∀ l : Fin N, l.val + 1 = N → i.val + 1 < N → IsCylindricalNearCoords (Set.Ici i)
      {u | u ∈ slab _ i (t i j) ∧ ∀ h : l ∈ Set.Ici i, u ⟨l, h⟩ ≤ t l 0} W

def IsRestrictionStable {B : Type} (G : Condition n B) : Prop :=
  ∀ ⦃k k'⦄ (f : k ⟶ k') t W, G k t W → G k' (fun i => t i ∘ (f i).unop.toOrderHom) W

variable {B : Type} {Ψ : Type u} [DiffeologicalSpace Ψ]

def Level (supp : Ψ → Set (B → ℝ)) (G : Condition n B) (k : Fin n → SimplexCategoryᵒᵖ) :
    Type u :=
  {x : Tuples k × Ψ // (∀ i, Monotone (x.1 i)) ∧ G k x.1 (supp x.2)}

instance {supp : Ψ → Set (B → ℝ)} {G : Condition n B} {k} : TopologicalSpace (Level supp G k) :=
  ⨆ (m : ℕ) (p : {p : EuclideanSpace ℝ (Fin m) → Level supp G k // (∀ i j, ContDiff ℝ ∞ fun u =>
    (p u).1.1 i j) ∧ Diffeology.IsPlot fun u => (p u).1.2}), .coinduced p.1 inferInstance

noncomputable def bordismTopOf (supp : Ψ → Set (B → ℝ)) (G : Condition n B)
    (hG : IsRestrictionStable G) : (Fin n → SimplexCategoryᵒᵖ) ⥤ TopCat.{u} where
  obj k := TopCat.of (Level supp G k)
  map f := TopCat.ofHom ⟨fun x => ⟨(fun i => x.1.1 i ∘ (f i).unop.toOrderHom, x.1.2), fun i =>
      (x.2.1 i).comp (f i).unop.toOrderHom.monotone, hG f _ _ x.2.2⟩,
    continuous_iSup_dom.2 fun m => continuous_iSup_dom.2 fun p => continuous_coinduced_dom.2 <|
      continuous_iSup_rng (i := m) <| continuous_iSup_rng
        (i := ⟨_, fun i _ => p.2.1 i _, p.2.2⟩) continuous_coinduced_rng⟩
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def bordismTopPointwise (supp : Ψ → Set (A ⊕ Fin N → ℝ))
    (C : Fin n → ℝ → Set (A ⊕ Fin N → ℝ) → Prop) :
    (Fin n → SimplexCategoryᵒᵖ) ⥤ TopCat.{u} :=
  bordismTopOf supp (fun _ t W => ∀ i j, C i (t i j) W) fun _ _ _ _ _ h i _ => h i _

noncomputable def bordism {d : ℕ} (P : Parameters.{u} n d A) :
    NFoldSimplicialObject n DeltaGenerated.{u} :=
  bordismTopPointwise P.support IsGlobular ⋙ TopCat.toDeltaGenerated

noncomputable def bordismI {d : ℕ} (P : Parameters.{u} n d A) :
    NFoldSimplicialObject n DeltaGenerated.{u} :=
  bordismTopPointwise P.support IsGlobularI ⋙ TopCat.toDeltaGenerated

def fixesZeroLast : MorphismProperty (Fin N → SimplexCategoryᵒᵖ) := fun _ _ f =>
  ∀ l : Fin N, l.val + 1 = N → (f l).unop.toOrderHom 0 = 0

instance : (fixesZeroLast (N := N)).IsMultiplicative where
  id_mem _ _ _ := rfl
  comp_mem f g hf hg l hl := by
    show (f l).unop.toOrderHom ((g l).unop.toOrderHom 0) = 0
    rw [hg l hl, hf l hl]

noncomputable def bordismII {d : ℕ} (P : Parameters.{u} n d A) :
    WideSubcategory (fixesZeroLast (N := n)) ⥤ DeltaGenerated.{u} :=
  { obj k := TopCat.of (Level P.support IsGlobularII k.obj)
    map {k k'} f := TopCat.ofHom ⟨fun x => ⟨(fun i => x.1.1 i ∘ (f.hom i).unop.toOrderHom,
        x.1.2), fun i => (x.2.1 i).comp (f.hom i).unop.toOrderHom.monotone, fun i j => by
          obtain ⟨h₁, h₂, h₃⟩ := x.2.2 i ((f.hom i).unop.toOrderHom j)
          refine ⟨h₁, h₂, fun l hl hi => ?_⟩
          simp only [Function.comp_apply, f.property l hl]
          exact h₃ l hl hi⟩,
      continuous_iSup_dom.2 fun m => continuous_iSup_dom.2 fun p => continuous_coinduced_dom.2 <|
        continuous_iSup_rng (i := m) <| continuous_iSup_rng
          (i := ⟨_, fun i _ => p.2.1 i _, p.2.2⟩) continuous_coinduced_rng⟩
    map_id _ := rfl
    map_comp _ _ := rfl } ⋙ TopCat.toDeltaGenerated

noncomputable def bordismIII {d : ℕ} (P : Parameters.{u} n d A) :
    NFoldSimplicialObject n DeltaGenerated.{u} :=
  bordismTopPointwise P.support IsGlobularIII ⋙ TopCat.toDeltaGenerated

noncomputable def bordismIV {d : ℕ} (P : Parameters.{u} n d A) :
    NFoldSimplicialObject n DeltaGenerated.{u} :=
  bordismTopPointwise P.support IsGlobularIV ⋙ TopCat.toDeltaGenerated

def IsGlobularShift (i : Fin n) (s : ℝ) (W : Set (A ⊕ Fin (n + 1) → ℝ)) : Prop :=
  IsCylindricalNearCoords {j | i.castSucc ≤ j ∧ j.val + 1 < n + 1} (slab _ i.castSucc s) W

abbrev forgetLastDirection :
    (Fin (n + 1) → SimplexCategoryᵒᵖ) ⥤ (Fin n → SimplexCategoryᵒᵖ) :=
  Functor.pi' fun i : Fin n => Pi.eval (fun _ => SimplexCategoryᵒᵖ) i.castSucc

noncomputable def bordismShiftTop (supp : Ψ → Set (A ⊕ Fin (n + 1) → ℝ)) :
    (Fin (n + 1) → SimplexCategoryᵒᵖ) ⥤ TopCat.{u} :=
  forgetLastDirection ⋙ bordismTopPointwise supp IsGlobularShift

end Bordism

namespace ComplementaryLemmas

open Bordism

variable {n : ℕ} {A : Type}

/-- The open embedding of `ℝ^{A ⊕ Fin (n + 1)}` into itself that replaces the last coordinate `x` by
`x / √(1 + (r x)²)`. It is the identity for `r = 0`, and otherwise a diffeomorphism onto the slab in
which the last coordinate is less than `1 / |r|` in absolute value. -/
noncomputable def shortenLast (r : ℝ) (x : A ⊕ Fin (n + 1) → ℝ) : A ⊕ Fin (n + 1) → ℝ
  | .inl a => x (.inl a)
  | .inr i => if i.val + 1 < n + 1 then x (.inr i) else x (.inr i) / √(1 + (r * x (.inr i)) ^ 2)

/-- If `W` is cylindrical near `{s} × ℝ^{{i+1,…,n}} ⊆ ℝ^{{i,…,n}}`, then its pull-back along
`shortenLast r`, for `r ≠ 0`, is cylindrical near `{s} × ℝ^{{i+1,…,n-1}} ⊆ ℝ^{{i,…,n-1}}`. For `W`
itself this may fail, as the neighbourhood may get thin where the last coordinate is large. -/
theorem isGlobularShift_shortenLast {r : ℝ} (hr : r ≠ 0) {i : Fin n} {s : ℝ}
    {W : Set (A ⊕ Fin (n + 1) → ℝ)} (h : IsGlobular i.castSucc s W) :
    IsGlobularShift i s (shortenLast r ⁻¹' W) := by
  obtain ⟨U, hU, hZ, W₀, hW⟩ := h
  let J : Set (Fin (n + 1)) := {j | i.castSucc ≤ j ∧ j.val + 1 < n + 1}
  let e (u : J → ℝ) (y : ℝ) : Set.Ici i.castSucc → ℝ := fun j =>
    if h : j.1.val + 1 < n + 1 then u ⟨j.1, j.2, h⟩ else y
  have he : Continuous fun q : (J → ℝ) × ℝ => e q.1 q.2 := by
    refine continuous_pi fun j => ?_
    by_cases hj : j.1.val + 1 < n + 1
    · simp only [e, hj, dite_true]
      fun_prop
    · simp only [e, hj, dite_false]
      fun_prop
  refine ⟨{u | ∀ y ∈ Set.Icc (-|r|⁻¹) |r|⁻¹, e u y ∈ U}, isOpen_iff_eventually.2 fun u hu =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun y hy =>
      he.continuousAt.eventually (hU.mem_nhds (hu y hy)), fun u hu y _ => hZ fun h => ?_,
    {q | (q.1, fun j => q.2 ⟨j.1, fun hj => j.2 hj.1⟩) ∈ W₀}, fun x hx => ?_⟩
  · have hi : i.castSucc.val + 1 < n + 1 := Nat.succ_lt_succ i.2
    simp only [e, hi, dite_true]
    exact hu ⟨h, hi⟩
  · have h1 : (fun j : Set.Ici i.castSucc => shortenLast r x (.inr j.1)) ∈ U := by
      have hy : x (.inr (Fin.last n)) / √(1 + (r * x (.inr (Fin.last n))) ^ 2) ∈
          Set.Icc (-|r|⁻¹) |r|⁻¹ := by
        generalize x (.inr (Fin.last n)) = y
        have h : 0 < √(1 + (r * y) ^ 2) := Real.sqrt_pos.2 (by positivity)
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos h, div_le_iff₀ h, inv_mul_eq_div,
          le_div_iff₀ (abs_pos.2 hr), mul_comm, ← abs_mul]
        exact Real.abs_le_sqrt (by linarith)
      convert hx _ hy using 1
      funext j
      by_cases hj : j.1.val + 1 < n + 1
      · simp only [e, shortenLast, hj, if_true, dite_true]
      · simp only [e, shortenLast, hj, if_false, dite_false]
        rw [show j.1 = Fin.last n from Fin.ext (by have := j.1.2; rw [Fin.val_last]; omega)]
    refine (hW _ h1).trans (iff_of_eq (congrArg (· ∈ W₀) (Prod.ext rfl (funext fun j => ?_))))
    have hj : j.1.val + 1 < n + 1 := by
      have := j.2
      rw [Set.mem_compl_iff, Set.mem_Ici, not_le, Fin.lt_def, Fin.val_castSucc] at this
      have := i.2
      omega
    simp only [shortenLast, hj, if_true]

/-- The pull-backs of the manifolds of `P` along the open embeddings `shortenLast r`, depending
smoothly on `r` and on the manifold. The spaces of manifolds of the source have pull-backs along all
open embeddings, but `Parameters` does not record them.

The structure that a manifold of `P` may carry is not described by `P`. On the pull-backs it is
determined up to homotopy, because it is the given one for `r = 0` and varies smoothly. -/
structure LastPullback {d : ℕ} (P : Parameters.{u} (n + 1) d A) where
  /-- The pull-back along `shortenLast r`. -/
  toFun : ℝ → P.Ψ → P.Ψ
  /-- Its underlying manifold. -/
  support_toFun : ∀ r s, P.support (toFun r s) = shortenLast r ⁻¹' P.support s
  /-- The pull-back along the identity. -/
  toFun_zero : ∀ s, toFun 0 s = s
  /-- Smooth families have smooth families of pull-backs. -/
  isPlot_toFun : ∀ {k : ℕ} {r : EuclideanSpace ℝ (Fin k) → ℝ} {p : EuclideanSpace ℝ (Fin k) → P.Ψ},
    ContDiff ℝ ∞ r → Diffeology.IsPlot p → Diffeology.IsPlot fun u => toFun (r u) (p u)

end ComplementaryLemmas

namespace Bordism

open ComplementaryLemmas

variable {n N : ℕ} {A : Type} {B : Type} {Ψ : Type u} [DiffeologicalSpace Ψ]

/-- The map `Bord_{d;n}(M) → Bord_{d;n-1}(M × ℝ)` that forgets the cuts in the last direction; here
`n + 1` stands for the source's `n`. It is defined on all manifolds of `P`.

The source keeps the manifold as it is. Its image then need not satisfy the condition for the
remaining cuts, as the curve `x₀ = exp (-x₁)` in the plane shows. So the part of the manifold where
the last coordinate lies in `(-1, 1)` is stretched over the whole line, by the pull-back `σ`. On the
manifolds that can be kept as they are, this is homotopic to keeping them, through `σ.toFun r` for
`r ∈ [0, 1]`. -/
noncomputable def forgetLast {d : ℕ} (P : Parameters.{u} (n + 1) d A) (σ : LastPullback P) :
    bordismTopPointwise P.support IsGlobular ⟶ bordismShiftTop P.support where
  app _ := TopCat.ofHom ⟨fun x => ⟨(fun i => x.1.1 i.castSucc, σ.toFun 1 x.1.2), fun _ => x.2.1 _,
      fun i j => by
        rw [σ.support_toFun]
        exact isGlobularShift_shortenLast one_ne_zero (x.2.2 _ j)⟩,
    continuous_iSup_dom.2 fun m => continuous_iSup_dom.2 fun p => continuous_coinduced_dom.2 <|
      continuous_iSup_rng (i := m) <| continuous_iSup_rng
        (i := ⟨_, fun i j => p.2.1 i.castSucc j, σ.isPlot_toFun contDiff_const p.2.2⟩)
        continuous_coinduced_rng⟩
  naturality _ _ _ := rfl

/-- The map `B Bord_{d;n}(M) → B Bord_{d;n-1}(M × ℝ)` of classifying spaces in the last direction
given by `forgetLast`; the target is constant in this direction. -/
noncomputable def comparisonMap {d : ℕ} (P : Parameters.{u} (n + 1) d A) (σ : LastPullback P) :
    NFoldSimplicialObject.classifyingSpace (bordism P) ⟶
      NFoldSimplicialObject.classifyingSpace
        (bordismShiftTop P.support ⋙ TopCat.toDeltaGenerated) :=
  Functor.whiskerRight ((flipFunctor _ _ _).map (Functor.curry.map (Functor.whiskerLeft _
    (Functor.whiskerRight (forgetLast P σ) TopCat.toDeltaGenerated)))) _

noncomputable def fatRealizationCollapse {C : Type*} [Category C]
    {Z : C ⥤ SimplicialObject TopCat.{u}} {T : C ⥤ TopCat.{u}}
    (α : Z ⟶ T ⋙ Functor.const SimplexCategoryᵒᵖ) :
    Z ⋙ SimplicialObject.fatGeometricRealization ⟶ T where
  app c := coend.desc (F := (SimplexCategory.realizationBifunctor
      SemiSimplexCategory.toSimplexCategory).obj (((Functor.whiskeringLeft _ _ TopCat.{u}).obj
        SemiSimplexCategory.toSimplexCategory.op).obj (Z.obj c)))
    (fun j => TopCat.ofHom ⟨fun x => (α.app c).app _ x.1, by fun_prop⟩) fun i j g => by
    have := (α.app c).naturality (SemiSimplexCategory.toSimplexCategory.map g).op
    ext x
    exact ConcreteCategory.congr_hom this x.1
  naturality c c' f := by
    refine coend.hom_ext fun j => ?_
    have := NatTrans.congr_app (α.naturality f) (op (SemiSimplexCategory.toSimplexCategory.obj j))
    dsimp only [Functor.comp_map, SimplicialObject.fatGeometricRealization, Functor.comp_obj,
      coendFunctor_map]
    erw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc]
    ext x
    exact ConcreteCategory.congr_hom this x.1

section NotationPlumbing

theorem insertCoordinate_last_comp_forgetLastDirection :
    NFoldSimplicialObject.insertCoordinate (Fin.last n) ⋙ forgetLastDirection =
      CategoryTheory.Prod.snd SimplexCategoryᵒᵖ (Fin n → SimplexCategoryᵒᵖ) := by
  show Functor.pi' (fun i => Fin.insertNth (α := fun _ => SimplexCategoryᵒᵖ ×
    (Fin n → SimplexCategoryᵒᵖ) ⥤ SimplexCategoryᵒᵖ) (Fin.last n) (CategoryTheory.Prod.fst _ _)
      (fun j' => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ j') i.castSucc) =
    Functor.pi' fun i => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ => SimplexCategoryᵒᵖ) i
  congr 1
  funext i
  rw [Fin.insertNth_last, Fin.snoc_castSucc, cast_eq]

end NotationPlumbing

noncomputable def shiftAugmentation (supp : Ψ → Set (A ⊕ Fin (n + 1) → ℝ)) :
    Functor.flip (NFoldSimplicialObject.curryAt (Fin.last n)
        (bordismShiftTop supp ⋙ TopCat.toDeltaGenerated)) ⋙
      (Functor.whiskeringRight _ _ _).obj DeltaGenerated.deltaGeneratedToTop ⟶
    bordismTopPointwise supp IsGlobularShift ⋙ Functor.const SimplexCategoryᵒᵖ where
  app k' :=
    { app k := DeltaGenerated.coreflectorAdjunction.counit.app _ ≫
        (bordismTopPointwise supp IsGlobularShift).map (eqToHom (Functor.congr_obj
          insertCoordinate_last_comp_forgetLastDirection (k, k')))
      naturality k₁ k₂ g := by
        let F := bordismTopPointwise supp IsGlobularShift
        let a := forgetLastDirection.map
          ((NFoldSimplicialObject.insertCoordinate (Fin.last n)).map
            (X := (k₁, k')) (Y := (k₂, k')) (g, 𝟙 k'))
        have hf : a ≫ eqToHom (Functor.congr_obj
            insertCoordinate_last_comp_forgetLastDirection (k₂, k')) = eqToHom (Functor.congr_obj
              insertCoordinate_last_comp_forgetLastDirection (k₁, k')) := by
          have e := Functor.congr_hom insertCoordinate_last_comp_forgetLastDirection
            (X := (k₁, k')) (Y := (k₂, k'))  (g, 𝟙 k')
          simp only [Functor.comp_map] at e
          simp only [Prod.snd_obj, e, Functor.comp_obj, Prod.snd_map, Category.id_comp,
            eqToHom_trans, a]
        have nat := DeltaGenerated.coreflectorAdjunction.counit.naturality (F.map a)
        show (TopCat.toDeltaGenerated ⋙ DeltaGenerated.deltaGeneratedToTop).map (F.map a) ≫
            (DeltaGenerated.coreflectorAdjunction.counit.app _ ≫ F.map (eqToHom _)) =
          (DeltaGenerated.coreflectorAdjunction.counit.app _ ≫ F.map (eqToHom _)) ≫ 𝟙 _
        rw [← Category.assoc, nat, Functor.id_map, Category.assoc, ← F.map_comp, hf,
          Category.comp_id]
        exact rfl }
  naturality k₁' k₂' f := by
    refine NatTrans.ext (funext fun k => ?_)
    let F := bordismTopPointwise supp IsGlobularShift
    let a := forgetLastDirection.map
      ((NFoldSimplicialObject.insertCoordinate (Fin.last n)).map
        (X := (k, k₁')) (Y := (k, k₂')) (𝟙 k, f))
    have hf : a ≫ eqToHom (Functor.congr_obj
        insertCoordinate_last_comp_forgetLastDirection (k, k₂')) = eqToHom (Functor.congr_obj
          insertCoordinate_last_comp_forgetLastDirection (k, k₁')) ≫ f := by
      have e := Functor.congr_hom insertCoordinate_last_comp_forgetLastDirection
        (X := (k, k₁')) (Y := (k, k₂')) (𝟙 k, f)
      simp only [Functor.comp_map] at e
      simp only [Prod.snd_obj, e, Functor.comp_obj, Prod.snd_map, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id, a]
    have nat := DeltaGenerated.coreflectorAdjunction.counit.naturality (F.map a)
    show (TopCat.toDeltaGenerated ⋙ DeltaGenerated.deltaGeneratedToTop).map (F.map a) ≫
        (DeltaGenerated.coreflectorAdjunction.counit.app _ ≫ F.map (eqToHom _)) =
      (DeltaGenerated.coreflectorAdjunction.counit.app _ ≫ F.map (eqToHom _)) ≫ F.map f
    rw [← Category.assoc, nat, Functor.id_map, Category.assoc, ← F.map_comp, hf, F.map_comp]
    exact (Category.assoc _ _ _).symm

noncomputable def classifyingSpaceShiftCollapse (supp : Ψ → Set (A ⊕ Fin (n + 1) → ℝ)) :
    NFoldSimplicialObject.classifyingSpace
        (bordismShiftTop supp ⋙ TopCat.toDeltaGenerated) ⟶
      bordismTopPointwise supp IsGlobularShift ⋙ TopCat.toDeltaGenerated :=
  (Functor.associator _ _ _).inv ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (fatRealizationCollapse (shiftAugmentation supp)) TopCat.toDeltaGenerated

/-- The map `u : B Bord_{d;n}(M) → Bord_{d;n-1}(M × ℝ)`: the map `comparisonMap`, followed by the
collapse of the classifying space of an object that is constant in the last direction. -/
noncomputable def comparisonMapU {d : ℕ} (P : Parameters.{u} (n + 1) d A) (σ : LastPullback P) :
    NFoldSimplicialObject.classifyingSpace (bordism P) ⟶
      bordismTopPointwise P.support IsGlobularShift ⋙ TopCat.toDeltaGenerated :=
  comparisonMap P σ ≫ classifyingSpaceShiftCollapse P.support

def discInclusion (p n : ℕ) (x : Fin p ⊕ Fin n → ℝ) : Fin (p + 1) ⊕ Fin n → ℝ :=
  Sum.elim (Fin.snoc (α := fun _ => ℝ) (fun a => x (.inl a)) 0) fun j => x (.inr j)

structure StableParameters (n d : ℕ) where
  params : ∀ p : ℕ, Parameters.{u} n d (Fin p)
  M_eq : ∀ p, (params p).M = {x | ∀ i, |x i| ≤ 1}
  manifoldInterior_eq : ∀ p, (params p).manifoldInterior = {x | ∀ i, |x i| < 1}
  incl : ∀ p, (params p).Ψ → (params (p + 1)).Ψ
  dSmooth_incl : ∀ p, Diffeology.DSmooth (incl p)
  support_incl : ∀ p s, (params (p + 1)).support (incl p s) =
    discInclusion p n '' (params p).support s

noncomputable def StableParameters.connect {d : ℕ} (D : StableParameters.{u} n d) (p : ℕ) :
    bordism (D.params p) ⟶ bordism (D.params (p + 1)) :=
  Functor.whiskerRight (G := bordismTopPointwise (D.params p).support IsGlobular)
    (H := bordismTopPointwise (D.params (p + 1)).support IsGlobular)
    { app _ := TopCat.ofHom ⟨fun x => ⟨(x.1.1, D.incl p x.1.2), x.2.1, fun i j => by
          rw [D.support_incl]
          obtain ⟨U, hU, hZ, W₀, hW⟩ := x.2.2 i j
          refine ⟨U, hU, hZ, {q | q.1 (Fin.last p) = 0 ∧ (Fin.init q.1, q.2) ∈ W₀},
            fun y hy => ?_⟩
          constructor
          · rintro ⟨z, hz, rfl⟩
            refine ⟨Fin.snoc_last (α := fun _ => ℝ) (p := fun a => z (.inl a)) (x := 0), ?_⟩
            have h' := (hW z hy).1 hz
            rwa [show Fin.init (fun a => discInclusion p n z (.inl a)) = fun a => z (.inl a)
              from Fin.init_snoc (α := fun _ => ℝ) (p := fun a => z (.inl a)) (x := 0)]
          · rintro ⟨h0, hq⟩
            refine ⟨Sum.elim (fun a => y (.inl a.castSucc)) fun j => y (.inr j), (hW _ hy).2 hq,
              ?_⟩
            funext a
            cases a with
            | inl a =>
              have := congrFun (Fin.snoc_init_self (α := fun _ => ℝ) fun a => y (.inl a)) a
              have h0' : y (.inl (Fin.last p)) = 0 := h0
              rw [← this, h0']
              rfl
            | inr j => rfl⟩,
        continuous_iSup_dom.2 fun m => continuous_iSup_dom.2 fun q =>
          continuous_coinduced_dom.2 <| continuous_iSup_rng (i := m) <| continuous_iSup_rng
            (i := ⟨_, q.2.1, D.dSmooth_incl p _ _ q.2.2⟩) continuous_coinduced_rng⟩
      naturality _ _ _ := rfl } TopCat.toDeltaGenerated

noncomputable def StableParameters.bordism {d : ℕ} (D : StableParameters.{u} n d) :
    NFoldSimplicialObject n DeltaGenerated.{u} :=
  colimit (Functor.ofSequence D.connect ⋙ (Functor.whiskeringRight _ _ _).obj
    DeltaGenerated.deltaGeneratedToTop) ⋙ TopCat.toDeltaGenerated

def Parameters.ambient {d : ℕ} (P : Parameters.{u} n d A) : Set (A ⊕ Fin n → ℝ) :=
  {x | (fun a => x (.inl a)) ∈ P.M}

open Manifold in
structure ParametersTie {d : ℕ} [Fintype A] (P : Parameters.{u} n d A) (N : ℕ) where
  dim_eq : P.m + n = N
  H : Type
  [topH : TopologicalSpace H]
  I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin N)) H
  [charted : ChartedSpace H P.ambient]
  [isManifold : IsManifold I ∞ P.ambient]
  isSmoothEmbedding : IsSmoothEmbedding I 𝓘(ℝ, A ⊕ Fin n → ℝ) ∞
    (Subtype.val : P.ambient → A ⊕ Fin n → ℝ)
  interior_eq : I.interior P.ambient = {x | (fun a => x.1 (.inl a)) ∈ P.manifoldInterior}
  X : Type u
  [topX : TopologicalSpace X]
  [action : MulAction (GL (Fin N) ℝ) X]
  [continuousSMul : ContinuousSMul (GL (Fin N) ℝ) X]
  ξ : EquivariantGrassmannMap d N X
  toEquiv : P.Ψ ≃ EquivariantStructuredSubmanifolds I (M := P.ambient) ξ
    (finrank_euclideanSpace_fin (𝕜 := ℝ))
  support_eq : ∀ s, P.support s = Subtype.val '' ((toEquiv s).1 : Set P.ambient)
  isPlot_iff : ∀ {k : ℕ} (p : EuclideanSpace ℝ (Fin k) → P.Ψ), Diffeology.IsPlot p ↔
    IsEmbeddedPlot I (k := k) (fun u => (toEquiv (p u)).1) ∧
      ∃ θ : FamilyTangentialStructure I (ξ.induced I (finrank_euclideanSpace_fin (𝕜 := ℝ)))
        {q : EuclideanSpace ℝ (Fin k) × P.ambient | q.2 ∈ ((toEquiv (p q.1)).1 : Set P.ambient)},
        ∀ q, θ.toContinuousMap q = (toEquiv (p q.1.1)).2.toContinuousMap ⟨q.1.2, q.2⟩

def snocZero (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
  LinearMap.pi fun i => Fin.lastCases (motive := fun _ => (Fin N → ℝ) →ₗ[ℝ] ℝ) 0
    (fun j => LinearMap.proj j) i

open Manifold in
structure StableParametersTie (n d : ℕ) extends StableParameters.{u} n d where
  tie : ∀ p, ParametersTie (params p) (n + p)
  f : ∀ p, (tie p).X → (tie (p + 1)).X
  continuous_f : ∀ p, letI := (tie p).topX; letI := (tie (p + 1)).topX; Continuous (f p)
  f_smul : ∀ p (g : GL (Fin (n + p)) ℝ) (g' : GL (Fin (n + p + 1)) ℝ),
    (∀ v, (Matrix.GeneralLinearGroup.toLin g' : (Fin (n + p + 1) → ℝ) →ₗ[ℝ]
        (Fin (n + p + 1) → ℝ)) (snocZero (n + p) v) = snocZero (n + p)
          ((Matrix.GeneralLinearGroup.toLin g : (Fin (n + p) → ℝ) →ₗ[ℝ] (Fin (n + p) → ℝ)) v)) →
    (Matrix.GeneralLinearGroup.toLin g' : (Fin (n + p + 1) → ℝ) →ₗ[ℝ] (Fin (n + p + 1) → ℝ))
      (Pi.single (Fin.last (n + p)) 1) = Pi.single (Fin.last (n + p)) 1 →
    ∀ χ, letI := (tie p).action; letI := (tie (p + 1)).action; f p (g • χ) = g' • f p χ
  ξ_f : ∀ p χ,
    letI := (tie p).topX; letI := (tie p).action; letI := (tie p).continuousSMul
    letI := (tie (p + 1)).topX; letI := (tie (p + 1)).action
    letI := (tie (p + 1)).continuousSMul
    ((tie (p + 1)).ξ.toFun (f p χ)).1 = ((tie p).ξ.toFun χ).1.map (snocZero _)
  incl_structure : ∀ p s (w : (params p).ambient) (w' : (params (p + 1)).ambient),
    w'.1 = discInclusion p n w.1 →
    letI := (tie p).topH; letI := (tie p).charted; letI := (tie p).isManifold
    letI := (tie p).topX; letI := (tie p).action; letI := (tie p).continuousSMul
    letI := (tie (p + 1)).topH; letI := (tie (p + 1)).charted; letI := (tie (p + 1)).isManifold
    letI := (tie (p + 1)).topX; letI := (tie (p + 1)).action
    letI := (tie (p + 1)).continuousSMul
    ∀ (hw : w ∈ (((tie p).toEquiv s).1 : Set (params p).ambient))
      (hw' : w' ∈ (((tie (p + 1)).toEquiv (incl p s)).1 : Set (params (p + 1)).ambient))
      (e : Bundle.FrameBundle.Frame (n + p) (TangentSpace (tie p).I) w) (χ : (tie p).X)
      (e' : Bundle.FrameBundle.Frame (n + p + 1) (TangentSpace (tie (p + 1)).I) w'),
      ((tie p).toEquiv s).2.toContinuousMap ⟨w, hw⟩ =
        PrincipalBundle.Associated.mk _ ((⟨w, e⟩ : Bundle.TotalSpace (GL (Fin (n + p)) ℝ)
          (Bundle.FrameBundle.Frame (n + p) (TangentSpace (tie p).I))), χ) →
      (∀ v, mfderiv (tie (p + 1)).I 𝓘(ℝ, Fin (p + 1) ⊕ Fin n → ℝ) Subtype.val w'
          (e' (snocZero _ v)) =
        discInclusion p n (mfderiv (tie p).I 𝓘(ℝ, Fin p ⊕ Fin n → ℝ) Subtype.val w (e v))) →
      mfderiv (tie (p + 1)).I 𝓘(ℝ, Fin (p + 1) ⊕ Fin n → ℝ) Subtype.val w'
          (e' (Pi.single (Fin.last _) 1)) = Pi.single (.inl (Fin.last p)) 1 →
      ((tie (p + 1)).toEquiv (incl p s)).2.toContinuousMap ⟨w', hw'⟩ =
        PrincipalBundle.Associated.mk _ ((⟨w', e'⟩ : Bundle.TotalSpace
          (GL (Fin (n + p + 1)) ℝ) (Bundle.FrameBundle.Frame (n + p + 1)
            (TangentSpace (tie (p + 1)).I))), f p χ)

noncomputable def StableParametersTie.bordism {d : ℕ} (T : StableParametersTie.{u} n d) :
    NFoldSimplicialObject n DeltaGenerated.{u} :=
  T.toStableParameters.bordism

end Bordism
