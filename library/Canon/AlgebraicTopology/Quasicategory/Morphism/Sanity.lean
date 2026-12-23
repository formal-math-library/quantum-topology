import Canon.AlgebraicTopology.Quasicategory.Morphism
import Canon.AlgebraicTopology.SimplicialCategory.HomotopyHypothesis
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.SingularWeakEquivalence
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.KanInvertible
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SingularSet

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

namespace Edge

variable {X : SSet.{u}} {x y z : X _⦋0⦌}

/-- In the nerve of a category, `h` is a candidate composition of `g` and `f` iff `h = f ≫ g`. -/
theorem isCandidateComp_nerve_iff {C : Type u} [Category.{u} C] {x₀ x₁ x₂ : C}
    (f : x₀ ⟶ x₁) (g : x₁ ⟶ x₂) (h : x₀ ⟶ x₂) :
    (nerve.edgeMk f).IsCandidateComp (nerve.edgeMk g) (nerve.edgeMk h) ↔ f ≫ g = h :=
  nerve.nonempty_compStruct_iff f g h

/-- `f` is a candidate composition of `f` with an identity on either side. -/
theorem isCandidateComp_id (f : Edge x y) :
    (Edge.id x).IsCandidateComp f f ∧ f.IsCandidateComp (Edge.id y) f :=
  ⟨⟨CompStruct.idComp f⟩, ⟨CompStruct.compId f⟩⟩

/-- A candidate composition `h` of `g` and `f` is the composite `f ≫ g` in the homotopy
category. -/
theorem IsCandidateComp.homMk_comp {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (H : f.IsCandidateComp g h) :
    Truncated.HomotopyCategory.homMk f.toTruncated ≫
        Truncated.HomotopyCategory.homMk g.toTruncated =
      Truncated.HomotopyCategory.homMk h.toTruncated :=
  Truncated.HomotopyCategory.homMk_comp_homMk H.some.toTruncated

/-- A homotopy `σ : f → g` has boundary `(d₀σ, d₁σ, d₂σ) = (g, f, id_x)`. -/
theorem Homotopy.faces {f g : Edge x y} (σ : f.Homotopy g) :
    X.δ 0 σ.simplex = g.edge ∧ X.δ 1 σ.simplex = f.edge ∧ X.δ 2 σ.simplex = X.σ 0 x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Fin.isValue, Nat.reduceAdd, CompStruct.d₀, CompStruct.d₁, CompStruct.d₂, id_edge]

/-- In the nerve of a category, two parallel morphisms are homotopic iff they are equal. -/
theorem nonempty_homotopy_nerve_iff {C : Type u} [Category.{u} C] {x₀ x₁ : C}
    (f g : x₀ ⟶ x₁) :
    Nonempty ((nerve.edgeMk f).Homotopy (nerve.edgeMk g)) ↔ f = g := by
  change Nonempty (CompStruct (Edge.id _) _ _) ↔ _
  rw [← nerve.edgeMk_id, nerve.nonempty_compStruct_iff, Category.id_comp, eq_comm]

/-- Homotopic morphisms define the same morphism of the homotopy category. -/
theorem Homotopy.homMk_eq {f g : Edge x y} (σ : f.Homotopy g) :
    Truncated.HomotopyCategory.homMk f.toTruncated =
      Truncated.HomotopyCategory.homMk g.toTruncated := by
  have hs := Truncated.HomotopyCategory.homMk_comp_homMk σ.toTruncated
  simp only [Edge.toTruncated_id] at hs
  rw [Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) x, Category.id_comp] at hs
  exact hs.symm

/-- Groth's `f ≃ g` is Mathlib's right homotopy `HomotopicR g f` on the 2-truncation. -/
theorem nonempty_homotopy_iff_homotopicR (f g : Edge x y) :
    Nonempty (f.Homotopy g) ↔ Truncated.HomotopicR g.toTruncated f.toTruncated :=
  Iff.rfl

/-- The constant homotopy is a degenerate 2-simplex. -/
theorem constHomotopy_mem_degenerate (f : Edge x y) :
    f.constHomotopy.simplex ∈ X.degenerate 2 :=
  X.σ_mem_degenerate 0 f.edge

/-- The constant homotopy is natural: a map of simplicial sets sends `κ_f` to `κ_{φ f}`. -/
theorem constHomotopy_map {Y : SSet.{u}} (f : Edge x y) (φ : X ⟶ Y) :
    (f.constHomotopy.map φ).simplex = (f.map φ).constHomotopy.simplex := by
  simp only [CompStruct.map_simplex, constHomotopy, CompStruct.idComp_simplex, Edge.map_edge]
  exact σ_naturality_apply φ 0 f.edge

end Edge

namespace HigherMorphism

variable {X : SSet.{u}} {x y : X _⦋0⦌}

/-- The `0`-morphisms from `x` to `y` are exactly the edges from `x` to `y`. -/
theorem exists_zero_iff (s : X _⦋1⦌) :
    (∃ τ : X.HigherMorphism 0 x y, τ.simplex = s) ↔ X.δ 1 s = x ∧ X.δ 0 s = y := by
  have h0 : X.δ 0 s = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op s := by
    rw [SimplicialObject.δ_def, SimplexCategory.δ_zero_eq_const]; rfl
  constructor
  · rintro ⟨τ, rfl⟩
    refine ⟨?_, h0.trans τ.final⟩
    simpa only [Fin.isValue, Nat.reduceAdd, Fin.reduceLast, SimplexCategory.const_eq_id, op_id,
      CategoryTheory.Functor.map_id, id_apply] using τ.initial
  · rintro ⟨h1, h2⟩
    refine ⟨⟨s, ?_, h0.symm.trans h2⟩, rfl⟩
    simpa only [Nat.reduceAdd, Fin.reduceLast, Fin.isValue, SimplexCategory.const_eq_id, op_id,
      CategoryTheory.Functor.map_id, id_apply] using h1

/-- The `1`-morphisms from `x` to `y` are exactly the 2-simplices whose edge `01` is the identity
`id_x` and whose last vertex is `y`. -/
theorem exists_one_iff (s : X _⦋2⦌) :
    (∃ τ : X.HigherMorphism 1 x y, τ.simplex = s) ↔
      X.δ 2 s = X.σ 0 x ∧ X.δ 0 (X.δ 0 s) = y := by
  have hσ : X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = X.σ 0 x := by
    rw [SimplicialObject.σ_def, ← SimplexCategory.eq_const_to_zero]
  have hv : X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2)).op s = X.δ 0 (X.δ 0 s) := by
    have : SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2) =
        SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 :=
      SimplexCategory.Hom.ext_zero_left _ _
    rw [this, op_comp, Functor.map_comp_apply]; rfl
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ.initial.trans hσ, hv.symm.trans τ.final⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨s, h1.trans hσ.symm, hv.trans h2⟩, rfl⟩

end HigherMorphism

/-- A homotopy `σ : f → g` between morphisms `x → y` is a `HigherMorphism X 1 x y`: index `1`
in Groth's formula (a map `Δ²`), a 2-morphism in the usual count, where `HigherMorphism X n` is an
`(n+1)`-morphism. -/
theorem Edge.Homotopy.exists_higherMorphism {X : SSet.{u}} {x y : X _⦋0⦌} {f g : Edge x y}
    (σ : f.Homotopy g) : ∃ τ : X.HigherMorphism 1 x y, τ.simplex = σ.simplex := by
  obtain ⟨h0, -, h2⟩ := σ.faces
  refine (HigherMorphism.exists_one_iff _).2 ⟨h2, ?_⟩
  rw [h0, g.tgt_eq]

/-- The homotopy hypothesis holds (Joyal): a quasi-category is a Kan complex exactly when its
homotopy category is a groupoid. -/
theorem homotopyHypothesis : HomotopyHypothesis.{u} := by
  refine fun X _ => ⟨fun h => ⟨fun {a b} f => ?_⟩, fun h => ?_⟩
  · have key : MorphismProperty.isomorphisms
        (Truncated.HomotopyCategory ((truncation 2).obj X)) = ⊤ :=
      Truncated.HomotopyCategory.morphismProperty_eq_top fun e =>
        (InfinityCat.CoreKan.isInvertibleEdge_iff_isIso _).1
          (InfinityCat.isInvertibleEdge_of_kanComplex (X := X)
            (Edge.mk e.edge e.src_eq e.tgt_eq))
    exact show MorphismProperty.isomorphisms _ f from key ▸ MorphismProperty.top_apply f
  · have hc : InfinityCat.core X = ⊤ := by
      ext n s
      simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
      exact fun e => (InfinityCat.CoreKan.isInvertibleEdge_iff_isIso _).2 (h.all_isIso _)
    have hk : KanComplex ((⊤ : X.Subcomplex) : SSet.{u}) :=
      hc ▸ InfinityCat.kanComplex_core_of_innerHorns X
    exact HigherCat.kanComplex_of_isIso (Subcomplex.topIso X).inv

open DeltaGeneratedQuillen in
/-- The hypothesis gives the principle that spaces and ∞-groupoids are the same: the homotopy
theory of the quasi-categories whose homotopy category is a groupoid, with the maps whose
realisation is a weak homotopy equivalence, is that of all topological spaces. The singular complex
of a space is such a quasi-category by the hypothesis, and the unit and counit of realisation and
singular complex are weak equivalences. -/
theorem HomotopyHypothesis.spaces (H : HomotopyHypothesis.{u}) :
    CategoryTheory.HomotopyHypothesis.{u} ⊤
      (fun _ _ f => (toTop.map f.hom).hom.IsWeakHomotopyEquiv :
        MorphismProperty (ObjectProperty.FullSubcategory fun X : SSet.{u} =>
          X.Quasicategory ∧ IsGroupoid (hoFunctor.obj X))) := by
  have hc := FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit.{u}
  have hs (T : TopCat.{u}) : (TopCat.toSSet.obj T).Quasicategory ∧
      IsGroupoid (hoFunctor.obj (TopCat.toSSet.obj T)) := ⟨inferInstance, (H _).1 inferInstance⟩
  refine ⟨ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ toTop)
      fun _ _ hk => absurd hk (not_lt.2 le_top),
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ TopCat.toSSet)
      fun T => hs T.obj, fun _ _ _ h => h, fun X Y f hf => ?_, ?_, ?_⟩
  · have key : (sSetTopAdj.counit.app Y.obj).hom.comp
        (toTop.map (TopCat.toSSet.map f.hom)).hom =
          f.hom.hom.comp (sSetTopAdj.counit.app X.obj).hom :=
      congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality f.hom)
    exact isPiBijective_of_postcomp (hc Y.obj) (key ▸ isPiBijective_comp (hc X.obj) hf)
  · refine .symm _ _ (.rel _ _ ⟨{ app := fun X => ObjectProperty.homMk (sSetTopAdj.unit.app X.obj)
                                  naturality := fun X Y f => ?_ }, fun X => ?_⟩)
    · ext : 1
      exact sSetTopAdj.unit.naturality f.hom
    · have key : (sSetTopAdj.counit.app (toTop.obj X.obj)).hom.comp
          (toTop.map (sSetTopAdj.unit.app X.obj)).hom = ContinuousMap.id _ :=
        congrArg TopCat.Hom.hom (sSetTopAdj.left_triangle_components X.obj)
      exact isPiBijective_of_postcomp (hc _) (key ▸ Export.isWeakHomotopyEquiv_of_homotopic
        (ContinuousMap.id _) (ContinuousMap.id _) (.refl _) (.refl _))
  · refine .rel _ _ ⟨{ app := fun X => ObjectProperty.homMk (sSetTopAdj.counit.app X.obj)
                       naturality := fun X Y f => ?_ }, fun X => hc X.obj⟩
    ext : 1
    exact sSetTopAdj.counit.naturality f.hom

/-- Under the homotopy hypothesis, the nerve of a category is a Kan complex exactly when the
category is a groupoid. -/
theorem HomotopyHypothesis.kanComplex_nerve_iff (H : HomotopyHypothesis.{u})
    (C : Type u) [Category.{u} C] : KanComplex (nerve C) ↔ IsGroupoid C := by
  rw [H (nerve C)]
  let e := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.{u}.app (Cat.of C))
  exact ⟨fun h ↦ @isGroupoid_of_reflects_iso _ _ _ _ e.inverse
      e.fullyFaithfulInverse.reflectsIsomorphisms h,
    fun h ↦ @isGroupoid_of_reflects_iso _ _ _ _ e.functor
      e.fullyFaithfulFunctor.reflectsIsomorphisms h⟩

/-- Under the homotopy hypothesis, the nerve of the poset `0 < 1` (the 1-simplex) is not a Kan
complex: its homotopy category is not a groupoid. -/
theorem HomotopyHypothesis.not_kanComplex_nerve_fin_two (H : HomotopyHypothesis.{0}) :
    ¬ KanComplex (nerve (Fin 2)) := by
  rw [H.kanComplex_nerve_iff]
  intro hG
  have := inv (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact absurd (leOfHom this) (by decide)

end SSet

namespace SSet.PrepWitness

/-- The singular simplicial set `Sing ℝ` of the real line (a Kan complex, hence an
∞-groupoid). -/
noncomputable abbrev singReal : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of ℝ)

/-- The singular `n`-simplex of `ℝ` given by a continuous function on the topological simplex. -/
noncomputable def singRealSimplex {n : ℕ} (f : C(_root_.stdSimplex ℝ (Fin (n + 1)), ℝ)) :
    singReal _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋n⦌)).symm f

/-- The structure maps of `Sing ℝ` are precomposition with the affine maps of topological
simplices. -/
theorem singReal_map_apply {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) (s : singReal.obj m)
    (q : _root_.stdSimplex ℝ (Fin (n.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of ℝ) n (singReal.map g s) q =
      TopCat.toSSetObjEquiv (TopCat.of ℝ) m s (_root_.stdSimplex.map g.unop q) :=
  rfl

theorem singRealSimplex_apply {n : ℕ} (f : C(_root_.stdSimplex ℝ (Fin (n + 1)), ℝ))
    (q : _root_.stdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋n⦌) (singRealSimplex f) q = f q := by
  simp [singRealSimplex]

/-- The constant singular `0`-simplex of `ℝ` at a real number `a`. -/
noncomputable def singRealPoint (a : ℝ) : singReal _⦋0⦌ :=
  singRealSimplex (ContinuousMap.const _ a)

/-- The function `p ↦ p₂ + p₁ p₂` on the topological `2`-simplex. -/
noncomputable def homotopyFun : C(_root_.stdSimplex ℝ (Fin 3), ℝ) :=
  ⟨fun p => p 2 + p 1 * p 2, by
    have h (i : Fin 3) : Continuous fun p : _root_.stdSimplex ℝ (Fin 3) => p i :=
      (continuous_apply i).comp continuous_subtype_val
    exact (h 2).add ((h 1).mul (h 2))⟩

/-- The barycentre of the topological `1`-simplex. -/
noncomputable def midpoint₁ : _root_.stdSimplex ℝ (Fin 2) :=
  ⟨![1 / 2, 1 / 2], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- A genuine homotopy in `Sing ℝ`: the singular `2`-simplex `p ↦ p₂ + p₁ p₂` is a `1`-morphism
(in `HigherMorphism` indexing; a `2`-morphism in Groth's count) from the point `0` to the point
`1`. Its face `Δ^{0,1}` is constant at `0`, its last vertex is `1`, and its two remaining edges
`t ↦ t` and `t ↦ t + t (1 - t)` are different paths from `0` to `1`
(Groth, A short course on ∞-categories, Remark 1.16(ii)).
Catalogue: ht-def-n-morphism-in-an-category. -/
noncomputable def singRealHomotopy_prepWitness :
    SSet.HigherMorphism singReal 1 (singRealPoint 0) (singRealPoint 1) where
  simplex := singRealSimplex homotopyFun
  initial := by
    apply (TopCat.toSSetObjEquiv (TopCat.of ℝ) _).injective
    ext q
    rw [SimplicialObject.δ, singReal_map_apply, singRealPoint, singReal_map_apply,
      singRealSimplex_apply, singRealSimplex_apply]
    have d0 : SimplexCategory.δ (2 : Fin 3) 0 = 0 := rfl
    have d1 : SimplexCategory.δ (2 : Fin 3) 1 = 1 := rfl
    simp [homotopyFun, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, d0, d1]
  final := by
    apply (TopCat.toSSetObjEquiv (TopCat.of ℝ) _).injective
    ext q
    rw [singReal_map_apply, singRealPoint, singRealSimplex_apply, singRealSimplex_apply]
    have hc (x : Fin 1) : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 x = 2 := rfl
    simp [homotopyFun, FunOnFinite.linearMap_apply_apply, hc]

/-- The witness `singRealHomotopy_prepWitness` is not the constant homotopy: its two edges
`Δ^{1,2}` (`t ↦ t`) and `Δ^{0,2}` (`t ↦ t + t (1 - t)`) are different singular `1`-simplices,
as their values `1/2` and `3/4` at the barycentre show.
Catalogue: ht-def-n-morphism-in-an-category. -/
theorem singRealHomotopy_prepWitness_edges_ne :
    singReal.δ 0 singRealHomotopy_prepWitness.simplex ≠
      singReal.δ 1 singRealHomotopy_prepWitness.simplex := by
  intro h
  have h' : TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋1⦌)
      (singReal.δ 0 singRealHomotopy_prepWitness.simplex) midpoint₁ =
      TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋1⦌)
      (singReal.δ 1 singRealHomotopy_prepWitness.simplex) midpoint₁ := by
    rw [h]
  rw [SimplicialObject.δ, SimplicialObject.δ, singReal_map_apply, singReal_map_apply] at h'
  change TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋2⦌) (singRealSimplex homotopyFun) _ =
    TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋2⦌) (singRealSimplex homotopyFun) _ at h'
  rw [singRealSimplex_apply, singRealSimplex_apply] at h'
  have hm (i : Fin 2) : midpoint₁ i = 1 / 2 := by fin_cases i <;> rfl
  have a0 : SimplexCategory.δ (0 : Fin 3) 0 = 1 := rfl
  have a1 : SimplexCategory.δ (0 : Fin 3) 1 = 2 := rfl
  have b0 : SimplexCategory.δ (1 : Fin 3) 0 = 0 := rfl
  have b1 : SimplexCategory.δ (1 : Fin 3) 1 = 2 := rfl
  simp only [homotopyFun, ContinuousMap.coe_mk, _root_.stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter, Quiver.Hom.unop_op, hm] at h'
  repeat erw [Fin.sum_univ_two] at h'
  simp only [a0, a1, b0, b1] at h'
  simp +decide at h'

/-- The endpoints `0` and `1` of `singRealHomotopy_prepWitness` are different points of
`Sing ℝ`, so the witness is not an endomorphism of a point.
Catalogue: ht-def-n-morphism-in-an-category. -/
theorem singRealPoint_zero_ne_one : singRealPoint 0 ≠ singRealPoint 1 := by
  intro h
  have h' : TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋0⦌) (singRealPoint 0)
      (_root_.stdSimplex.vertex 0) =
      TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋0⦌) (singRealPoint 1)
      (_root_.stdSimplex.vertex 0) := by
    rw [h]
  rw [singRealPoint, singRealPoint, singRealSimplex_apply, singRealSimplex_apply] at h'
  norm_num at h'

end SSet.PrepWitness

namespace SSet

/-- A functor `K → C` from a simplicial set to an ∞-category is a morphism `K ⟶ C` of `SSet`
(`Quiver.Hom`) into an `SSet.Quasicategory`. This extends the classical notion: the nerve of a
category `B` is a quasi-category, and sending a functor `F : A ⥤ B` to its nerve is a bijection
onto the maps of simplicial sets `nerve A ⟶ nerve B` (the nerve functor is fully faithful).
Catalogue: ht-def-functor-of-simplicial-sets. -/
theorem functor_quasicategory_agreement (A B : Type u) [Category.{u} A] [Category.{u} B] :
    SSet.Quasicategory (nerve B) ∧
      Function.Bijective
        (fun F : A ⥤ B ↦ (nerveFunctor.map F.toCatHom : Quiver.Hom (nerve A) (nerve B))) :=
  ⟨inferInstance,
    (nerveFunctor.fullyfaithful.map_bijective (Cat.of A) (Cat.of B)).comp
      (Functor.equivCatHom A B).bijective⟩

/-- `hom_C(x, y)` is `SSet.Edge x y`: the edges from `x` to `y` are, via their underlying
`1`-simplex, exactly the pullback of `(d₁, d₀) : C₁ → C₀ × C₀` along `(x, y) : * → C₀ × C₀`.
Catalogue: ht-def-hom-set-of-an-category. -/
theorem edge_agreement {X : SSet.{u}} (x y : X _⦋0⦌) :
    ∃ e : Edge x y ≃ {s : X _⦋1⦌ // (X.δ 1 s, X.δ 0 s) = (x, y)}, ∀ f, (e f).1 = f.edge :=
  ⟨{ toFun := fun f ↦ ⟨f.edge, by rw [f.src_eq, f.tgt_eq]⟩
     invFun := fun s ↦ Edge.mk s.1 (Prod.ext_iff.1 s.2).1 (Prod.ext_iff.1 s.2).2
     left_inv := fun _ ↦ Edge.ext rfl
     right_inv := fun _ ↦ rfl }, fun _ ↦ rfl⟩

/-- The identity `id_x` is `SSet.Edge.id x`: its underlying edge is the degeneracy `s₀x`, and the
simplicial identities `d₀s₀ = d₁s₀ = id` make it an endomorphism `x → x`.
Catalogue: ht-def-identity-morphism-in-an-category. -/
theorem edge_id_agreement {X : SSet.{u}} (x : X _⦋0⦌) :
    (Edge.id x).edge = X.σ 0 x ∧ X.δ 0 (X.σ 0 x) = x ∧ X.δ 1 (X.σ 0 x) = x :=
  ⟨rfl, (Edge.id x).tgt_eq, (Edge.id x).src_eq⟩

/-- The inner horn inclusions `SSet.innerHornInclusions` are exactly the inclusions
`Λ[n, k] ⟶ Δ[n]` of the horns `SSet.horn n k` with `0 < k < n`.
Catalogue: ht-def-inner-horn. -/
theorem innerHornInclusions_agreement :
    innerHornInclusions.{u} = MorphismProperty.ofHoms
      (fun p : Σ n : ℕ, {k : Fin (n + 1) // 0 < k ∧ k < Fin.last n} ↦
        (horn.{u} p.1 p.2.1).ι) := by
  ext A B f
  constructor
  · rintro @⟨n, i, h0, hn⟩
    exact MorphismProperty.ofHoms.mk
      (⟨n + 2, i, h0, hn⟩ : Σ n : ℕ, {k : Fin (n + 1) // 0 < k ∧ k < Fin.last n})
  · rintro ⟨⟨n, k, h0, hn⟩⟩
    exact horn_ι_mem_innerHornInclusions h0 hn

end SSet

