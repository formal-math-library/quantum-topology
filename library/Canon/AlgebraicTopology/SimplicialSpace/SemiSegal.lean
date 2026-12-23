/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean
  Copyright (c) 2021 Joël Riou. Authors: Joël Riou, Adam Topaz, Johan Commelin
-/
import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Topology.Category.TopCat.Monoidal


universe v u

open CategoryTheory Limits Opposite Simplicial SimplexCategory MonoidalCategory

namespace CategoryTheory.SemiSimplicialObject

noncomputable abbrev simplicialReplacement (C : Type u) [Category.{v} C]
    [∀ X : SemiSimplicialObject C,
      SemiSimplexCategory.toSimplexCategory.op.HasLeftKanExtension X] :
    SemiSimplicialObject C ⥤ SimplicialObject C :=
  SemiSimplexCategory.toSimplexCategory.op.lan

section ChainComplex

variable {C : Type u} [Category.{v} C]

def δ (A : SemiSimplicialObject C) {n : ℕ} (i : Fin (n + 2)) :
    A.obj (op ⦋n + 1⦌ₛ) ⟶ A.obj (op ⦋n⦌ₛ) :=
  A.map (@SemiSimplexCategory.homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ i)
    (inferInstanceAs (Mono (SimplexCategory.δ i)))).op

def alternatingFaceMapComplex [Preadditive C] (A : SemiSimplicialObject C) : ChainComplex C ℕ :=
  ChainComplex.of (fun n => A.obj (op ⦋n⦌ₛ))
    (fun n => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • A.δ i) fun n => by
  have hδ : ∀ {n} {i : Fin (n + 3)} {j : Fin (n + 2)} (H : i ≤ Fin.castSucc j),
      A.δ j.succ ≫ A.δ (i.castLT (Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp H) j.is_lt)) =
        A.δ i ≫ A.δ j := fun H => by
    simp only [δ, ← A.map_comp, ← op_comp]
    congr 2
    apply SemiSimplexCategory.toSimplexCategory.map_injective
    simp only [Functor.map_comp]
    exact SimplexCategory.δ_comp_δ'' H
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, ← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := Finset.univ.filter fun ij : P => (ij.2 : ℕ) ≤ (ij.1 : ℕ)
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [_root_.Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg _root_.Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg _root_.Prod.fst h)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    dsimp
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← neg_smul]
    congr 1
    · simp only [φ, Fin.val_succ, pow_add, pow_one, mul_neg, neg_neg, mul_one]
      apply mul_comm
    · rw [hδ]
      simpa [S] using! hij

def toAlternatingFaceMapComplex [Preadditive C] {A : SemiSimplicialObject C}
    {Y : SimplicialObject C} (η : A ⟶ (restriction C).obj Y) :
    A.alternatingFaceMapComplex ⟶ (AlgebraicTopology.alternatingFaceMapComplex C).obj Y where
  f n := η.app (op ⦋n⦌ₛ)
  comm' := by
    rintro i j (rfl : j + 1 = i)
    have h : ∀ k : Fin (j + 2), η.app (op ⦋j + 1⦌ₛ) ≫ Y.δ k = A.δ k ≫ η.app (op ⦋j⦌ₛ) :=
      fun k => (η.naturality (@SemiSimplexCategory.homOfMono ⦋j⦌ₛ ⦋j + 1⦌ₛ (SimplexCategory.δ k)
        (inferInstanceAs (Mono (SimplexCategory.δ k)))).op).symm.trans (by simp only [δ])
    simp only [alternatingFaceMapComplex, ChainComplex.of_d,
      AlgebraicTopology.alternatingFaceMapComplex_obj_d,
      AlgebraicTopology.AlternatingFaceMapComplex.objD]
    exact (Preadditive.comp_sum _ _ _).trans ((Finset.sum_congr rfl fun k _ =>
      ((Preadditive.comp_zsmul _ _ _).trans (congrArg _ (h k))).trans
        (Preadditive.zsmul_comp _ _ _).symm).trans (Preadditive.sum_comp _ _ _).symm)

noncomputable def toSimplicialReplacementComplex [Preadditive C]
    [∀ X : SemiSimplicialObject C,
      SemiSimplexCategory.toSimplexCategory.op.HasLeftKanExtension X]
    (A : SemiSimplicialObject C) : A.alternatingFaceMapComplex ⟶
      (AlgebraicTopology.alternatingFaceMapComplex C).obj
        (SemiSimplexCategory.toSimplexCategory.op.lan.obj A) :=
  toAlternatingFaceMapComplex (SemiSimplexCategory.toSimplexCategory.op.lanUnit.app A)

end ChainComplex

def blockInclusion (a m n : ℕ) (h : a + m ≤ n) : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono
    (fun i : Fin (m + 1) => (⟨a + i, by have := i.isLt; omega⟩ : Fin (n + 1)))
    fun _ _ hij => Nat.add_lt_add_left hij a)

variable (X : SemiSimplicialObject TopCat.{u})

def semiSegalMap (m n : ℕ) : C(X.obj (op ⦋m + n⦌ₛ), ContinuousMap.HomotopyPullback
    (X.map (blockInclusion m 0 m (by omega)).op).hom
    (X.map (blockInclusion 0 0 n (by omega)).op).hom) :=
  (ContinuousMap.toHomotopyPullback _ _).comp
    ⟨fun x => ⟨(X.map (blockInclusion 0 m (m + n) (by omega)).op x,
      X.map (blockInclusion m n (m + n) le_rfl).op x), by
        have hc : blockInclusion m 0 m (by omega) ≫ blockInclusion 0 m (m + n) (by omega) =
            blockInclusion 0 0 n (by omega) ≫ blockInclusion m n (m + n) le_rfl := by
          apply SemiSimplexCategory.hom_ext
          rw [SemiSimplexCategory.homEquiv_comp, SemiSimplexCategory.homEquiv_comp]
          exact RelEmbedding.ext fun i => Fin.ext (show 0 + (m + i.1) = m + (0 + i.1) by omega)
        change (X.map _ ≫ X.map _) x = (X.map _ ≫ X.map _) x
        rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, hc]⟩,
      Continuous.subtype_mk ((X.map _).hom.continuous.prodMk (X.map _).hom.continuous) _⟩

def IsSemiSegalSpace : Prop :=
  ∀ m n : ℕ, DeltaGenerated.weakHomotopyEquivalences
    (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.semiSegalMap m n)))

end CategoryTheory.SemiSimplicialObject

namespace CategoryTheory.SimplicialObject

section Composition

variable (X : SimplicialObject TopCat.{u})

open unitInterval in
abbrev HomotopySpine (n : ℕ) : Type u :=
  {e : (Fin (n + 1) → X _⦋1⦌) × (Fin n → C(I, X _⦋0⦌)) //
    ∀ i : Fin n, e.2 i 0 = X.δ 0 (e.1 i.castSucc) ∧ e.2 i 1 = X.δ 1 (e.1 i.succ)}

def spineEnds (n : ℕ) : C(X.HomotopySpine n, X _⦋0⦌ × X _⦋0⦌) :=
  ⟨fun e => (X.δ 1 (e.1.1 0), X.δ 0 (e.1.1 (Fin.last n))),
    ((X.δ 1).hom.continuous.comp ((continuous_apply 0).comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
    ((X.δ 0).hom.continuous.comp ((continuous_apply _).comp
      (continuous_fst.comp continuous_subtype_val)))⟩

abbrev SpineMappingSpace (n : ℕ) (x z : X _⦋0⦌) : Type u :=
  ContinuousMap.HomotopyPullback (X.spineEnds n) (ContinuousMap.const PUnit.{u + 1} (x, z))

abbrev SimplexMappingSpace (n : ℕ) (x z : X _⦋0⦌) : Type u :=
  ContinuousMap.HomotopyPullback ((X.spineEnds n).comp (X.homotopySegalMap n))
    (ContinuousMap.const PUnit.{u + 1} (x, z))

def fibrewiseSegalMap (n : ℕ) (x z : X _⦋0⦌) :
    C(X.SimplexMappingSpace n x z, X.SpineMappingSpace n x z) :=
  ⟨fun p => ⟨(p.1.1, X.homotopySegalMap n p.1.2.1, p.1.2.2), p.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (((X.homotopySegalMap n).continuous.comp (continuous_fst.comp (continuous_snd.comp
        continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _⟩

def fibrewiseInnerFace (x z : X _⦋0⦌) : C(X.SimplexMappingSpace 1 x z, X.MappingSpace x z) :=
  ⟨fun p => ⟨(p.1.1, X.δ 1 p.1.2.1, PUnit.unit), by
      have h₀ : X.δ 1 (X.δ 1 p.1.2.1) = X.δ 1 (X.map (mkOfSucc 0).op p.1.2.1) := by
        simp only [SimplicialObject.δ, ← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
        congr 4
        ext i; fin_cases i; rfl
      have h₁ : X.δ 0 (X.δ 1 p.1.2.1) = X.δ 0 (X.map (mkOfSucc 1).op p.1.2.1) := by
        simp only [SimplicialObject.δ, ← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
        congr 4
        ext i; fin_cases i; rfl
      rw [p.2.1]
      exact _root_.Prod.ext h₀.symm h₁.symm, p.2.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (((X.δ 1).hom.continuous.comp (continuous_fst.comp (continuous_snd.comp
        continuous_subtype_val))).prodMk continuous_const)).subtype_mk _⟩

def mappingSpaceTargetPath {x y : X _⦋0⦌} (a : X.MappingSpace x y) :
    Path (X.δ 0 a.1.2.1) y where
  toContinuousMap := ContinuousMap.snd.comp a.1.1
  source' := congrArg _root_.Prod.snd a.2.1
  target' := congrArg _root_.Prod.snd a.2.2

def mappingSpaceSourcePath {y z : X _⦋0⦌} (b : X.MappingSpace y z) :
    Path y (X.δ 1 b.1.2.1) :=
  Path.symm
  { toContinuousMap := ContinuousMap.fst.comp b.1.1
    source' := congrArg _root_.Prod.fst b.2.1
    target' := congrArg _root_.Prod.fst b.2.2 }

open unitInterval in
noncomputable def mappingSpaceConcat (x y z : X _⦋0⦌) :
    C(X.MappingSpace x y × X.MappingSpace y z, X.SpineMappingSpace 1 x z) :=
  ⟨fun ab => ⟨((ContinuousMap.fst.comp ab.1.1.1).prodMk (ContinuousMap.snd.comp ab.2.1.1),
      ⟨(![ab.1.1.2.1, ab.2.1.2.1], fun _ => ((X.mappingSpaceTargetPath ab.1).trans
        (X.mappingSpaceSourcePath ab.2)).toContinuousMap), fun i => by
          obtain rfl := Subsingleton.elim i 0
          exact ⟨Path.source _, Path.target _⟩⟩, PUnit.unit), by
        refine ⟨_root_.Prod.ext ?_ ?_, _root_.Prod.ext ?_ ?_⟩
        · exact (congrArg _root_.Prod.fst ab.1.2.1 :)
        · exact (congrArg _root_.Prod.snd ab.2.2.1 :)
        · exact (congrArg _root_.Prod.fst ab.1.2.2 :)
        · exact (congrArg _root_.Prod.snd ab.2.2.2 :)⟩, by
    have h₁ : Continuous ↿fun ab : X.MappingSpace x y × X.MappingSpace y z =>
        X.mappingSpaceTargetPath ab.1 := by
      change Continuous fun p : (X.MappingSpace x y × X.MappingSpace y z) × I =>
        (p.1.1.1.1 p.2).2
      fun_prop
    have h₂ : Continuous ↿fun ab : X.MappingSpace x y × X.MappingSpace y z =>
        X.mappingSpaceSourcePath ab.2 := by
      change Continuous fun p : (X.MappingSpace x y × X.MappingSpace y z) × I =>
        (p.1.2.1.1 (σ p.2)).1
      fun_prop
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk
      (Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
        (continuous_pi fun _ => ContinuousMap.continuous_of_continuous_uncurry _
          (Path.trans_continuous_family _ h₁ _ h₂))) _) continuous_const)) _
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun p : (X.MappingSpace x y × X.MappingSpace y z) × I =>
        ((p.1.1.1.1 p.2).1, (p.1.2.1.1 p.2).2)
      fun_prop
    · fin_cases i
      · exact (continuous_fst.comp continuous_snd).comp
          (continuous_subtype_val.comp continuous_fst)
      · exact (continuous_fst.comp continuous_snd).comp
          (continuous_subtype_val.comp continuous_snd)⟩

noncomputable def fibrewiseComposition (x y z : X _⦋0⦌)
    (h : DeltaGenerated.weakHomotopyEquivalences
      (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.fibrewiseSegalMap 1 x z)))) :
    DeltaGenerated.weakHomotopyEquivalences.Q.obj
        (TopCat.toDeltaGenerated.obj (TopCat.of (X.MappingSpace x y × X.MappingSpace y z))) ⟶
      DeltaGenerated.weakHomotopyEquivalences.Q.obj
        (TopCat.toDeltaGenerated.obj (TopCat.of (X.MappingSpace x z))) :=
  DeltaGenerated.weakHomotopyEquivalences.Q.map
      (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.mappingSpaceConcat x y z))) ≫
    (Localization.isoOfHom DeltaGenerated.weakHomotopyEquivalences.Q
      DeltaGenerated.weakHomotopyEquivalences _ h).inv ≫
    DeltaGenerated.weakHomotopyEquivalences.Q.map
      (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.fibrewiseInnerFace x z)))

end Composition

noncomputable def segalComposition (X : SimplicialObject TopCat.{u}) (hX : X.IsSegalSpace) :
    DeltaGenerated.weakHomotopyEquivalences.Q.obj
        (TopCat.toDeltaGenerated.obj (TopCat.of (X.HomotopySpine 1))) ⟶
      DeltaGenerated.weakHomotopyEquivalences.Q.obj (TopCat.toDeltaGenerated.obj (X _⦋1⦌)) :=
  (Localization.isoOfHom DeltaGenerated.weakHomotopyEquivalences.Q
    DeltaGenerated.weakHomotopyEquivalences _ (hX 1)).inv ≫
    DeltaGenerated.weakHomotopyEquivalences.Q.map (TopCat.toDeltaGenerated.map (X.δ (n := 1) 1))

def SimpliciallyHomotopic {C : Type u} [Category.{v} C] {X Y : SimplicialObject C}
    (f g : X ⟶ Y) : Prop :=
  Nonempty (Homotopy f g)

end CategoryTheory.SimplicialObject

namespace SSet

def invEdgeCore (X : SSet.{u}) : X.Subcomplex where
  obj n := {σ | ∀ α : ⦋1⦌ ⟶ n.unop, ∃ (x₀ x₁ : X _⦋0⦌) (e : Edge x₀ x₁),
    e.edge = X.map α.op σ ∧ Nonempty e.InvStruct}
  map i σ hσ α := by
    rw [← Functor.map_comp_apply]
    exact hσ (α ≫ i.unop)

def invEdgeCoreFunctor : SSet.{u} ⥤ SSet.{u} where
  obj X := X.invEdgeCore
  map {X Y} f := Subcomplex.lift (X.invEdgeCore.ι ≫ f) (by
    rintro n _ ⟨σ, rfl⟩ α
    obtain ⟨x₀, x₁, e, he, ⟨I⟩⟩ := σ.2 α
    exact ⟨_, _, e.map f, by rw [Edge.map_edge, he]; exact NatTrans.naturality_apply f α.op σ.1,
      ⟨I.map f⟩⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

def classifyingDiagram (C : SSet.{u}) : SimplicialObject SSet.{u} :=
  stdSimplex.{u}.op ⋙ (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u}) ⋙
    (evaluation SSet.{u} SSet.{u}).obj C ⋙ invEdgeCoreFunctor

end SSet

namespace CategoryTheory.SimplicialThickening

variable {J : Type u} [LinearOrder J]

def chainSimplex {i j : J} (hij : i ≤ j) {m : ℕ} (v : Fin m → J)
    (hv : ∀ l, i ≤ v l ∧ v l ≤ j) (σ : Equiv.Perm (Fin m)) : ComposableArrows (Path i j) m where
  obj k :=
    { I := {i, j} ∪ (v ∘ σ) '' {l | (l : ℕ) < k}
      left := Or.inl (Set.mem_insert _ _)
      right := Or.inl (Set.mem_insert_of_mem _ rfl)
      left_le := by
        rintro x ((rfl | rfl) | ⟨l, -, rfl⟩)
        exacts [le_rfl, hij, (hv _).1]
      le_right := by
        rintro x ((rfl | rfl) | ⟨l, -, rfl⟩)
        exacts [hij, le_rfl, (hv _).2] }
  map h := ⟨homOfLE (Set.union_subset_union_right _
    (Set.image_mono fun _ hl => Nat.lt_of_lt_of_le hl (leOfHom h)))⟩

open Classical in
noncomputable def gluingVertexFunctor (n : ℕ) (i : Fin (n + 1)) :
    Path (ULift.up i.castSucc : ULift (Fin (n + 2))) (.up (Fin.last (n + 1))) ⥤ Fin (n + 1) where
  obj S := (Finset.univ.filter fun k : Fin (n + 1) => ULift.up k.castSucc ∈ S.I).max'
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, S.left⟩⟩
  map f := homOfLE (Finset.max'_subset _ fun k hk =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, leOfHom f.hom (Finset.mem_filter.1 hk).2⟩)

noncomputable def gluingVertexMap (n : ℕ) (i : Fin (n + 1)) :
    nerve (Path (ULift.up i.castSucc : ULift (Fin (n + 2))) (ULift.up (Fin.last (n + 1)))) ⟶
      nerve (Fin (n + 1)) :=
  nerveMap (gluingVertexFunctor n i)

end CategoryTheory.SimplicialThickening

structure BTop (k : ℕ) : Type where
  star ::

instance (k : ℕ) : Category (BTop k) where
  Hom _ _ := {f : C(Fin k → ℝ, Fin k → ℝ) // Topology.IsOpenEmbedding f}
  id _ := ⟨ContinuousMap.id _, .id⟩
  comp f g := ⟨g.1.comp f.1, g.2.comp f.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev BTop.embeddings (k : ℕ) : TopCat.{0} :=
  TopCat.of {f : C(Fin k → ℝ, Fin k → ℝ) // Topology.IsOpenEmbedding f}

instance BTop.instEnrichedCategory (k : ℕ) : EnrichedCategory TopCat.{0} (BTop k) where
  Hom _ _ := BTop.embeddings k
  id _ := TopCat.ofHom ⟨fun _ => ⟨ContinuousMap.id _, .id⟩, continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => ⟨p.2.1.comp p.1.1, p.2.2.comp p.1.2⟩,
    (ContinuousMap.continuous_comp'.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _⟩
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := by ext; rfl
