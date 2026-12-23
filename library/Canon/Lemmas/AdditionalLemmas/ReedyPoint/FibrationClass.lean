import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Reedy
import Canon.Lemmas.FoundationalLemmas.Spectrification.FinalSquare
import Canon.Lemmas.InfinityCat.Stable.BiCartesianCriterion
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Classes of fibrations in the homotopy category

In a class of fibrations an edge that differs from a fibration by isomorphisms of fibrant objects is
a fibration.  A fibration category stays one when only its fibrations between fibrant objects and the
edges homotopic to identities are kept.

## Main results

* `AdditionalLemmas.ReedyPoint.mem_iff_of_isIso`
* `AdditionalLemmas.ReedyPoint.mem_iff_isFibrantVertex`
* `AdditionalLemmas.ReedyPoint.isFibrationCategory_betweenFibrant`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed
open SSet.Truncated.HomotopyCategory (homMk homMk_id homMk_comp_homMk)

namespace AdditionalLemmas.ReedyPoint

open SSet InfinityCat

variable {C : SSet.{u}}

/-- The map `(i, j) ↦ max i j` of the square onto an edge. -/
noncomputable def squareMax : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app _ := ↾fun st => stdSimplex.objMk
    ⟨fun l => max (stdSimplex.asOrderHom st.1 l) (stdSimplex.asOrderHom st.2 l), fun _ _ hij =>
      max_le_max ((stdSimplex.asOrderHom st.1).monotone hij)
        ((stdSimplex.asOrderHom st.2).monotone hij)⟩
  naturality _ _ _ := rfl

/-- In a quasi-category an invertible edge is a pull-back of the identity of its target: the square
with the edge twice and the identity twice is Cartesian. -/
theorem isPullbackSquare_compId [C.Quasicategory] {x y : C _⦋0⦌} (l : Edge x y)
    (hl : C.IsInvertibleEdge l.edge) :
    IsPullbackSquare (Edge.CompStruct.compId l) (Edge.CompStruct.compId l) := by
  let z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C := squareMax ≫ SSet.yonedaEquiv.symm l.edge
  have hz' : IsPullbackSquare ((unitSquareTriangle 0 1).map (SSet.const y))
      ((unitSquareTriangle 1 0).map (SSet.const y)) := by
    have := FoundationalLemmas.Spectrification.isPullbackSquare_snd (C := C) (SSet.const y)
    rwa [comp_const] at this
  let H : (Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
    squareMax ▷ Δ[1] ≫ squareMax ≫ SSet.yonedaEquiv.symm l.edge
  have hy : (SSet.yonedaEquiv.symm l.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    rw [← δ_zero_yonedaEquiv, Equiv.apply_symm_apply, l.tgt_eq]
  have h₀ : ι₀ ≫ H = z := by
    ext m st
    refine congrArg ((SSet.yonedaEquiv.symm l.edge).app m) (SSet.stdSimplex.ext _ _ fun j => ?_)
    exact max_eq_left (Fin.zero_le _)
  have h₁ : ι₁ ≫ H = SSet.const y := by
    have : ι₁ ≫ squareMax ▷ Δ[1] ≫ squareMax =
        SSet.const (Y := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) := by
      ext m st
      refine SSet.stdSimplex.ext _ _ fun j => ?_
      exact max_eq_right (Fin.le_last _)
    change ι₁ ≫ squareMax ▷ Δ[1] ≫ squareMax ≫ SSet.yonedaEquiv.symm l.edge = _
    rw [reassoc_of% this, const_comp]
    exact congrArg SSet.const hy
  have hH : AreNaturallyEquivalent z (SSet.const y) := by
    refine ⟨H, h₀, h₁, fun k => ?_⟩
    have hk : lift (SSet.const k) (𝟙 Δ[1]) ≫ squareMax ▷ Δ[1] ≫ squareMax = 𝟙 _ ∨
        lift (SSet.const k) (𝟙 Δ[1]) ≫ squareMax ▷ Δ[1] ≫ squareMax =
          SSet.const (Y := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) := by
      obtain ⟨a, ha⟩ : ∃ a : Fin 2, squareMax.app (op ⦋0⦌) k = stdSimplex.obj₀Equiv.symm a :=
        ⟨_, (Equiv.symm_apply_apply _ _).symm⟩
      have e : lift (SSet.const k) (𝟙 Δ[1]) ≫ squareMax ▷ Δ[1] =
          lift (SSet.const (squareMax.app (op ⦋0⦌) k)) (𝟙 Δ[1]) := by
        rw [lift_whiskerRight, const_comp]
      rw [← Category.assoc, e, ha]
      fin_cases a
      · left
        ext m st
        refine SSet.stdSimplex.ext _ _ fun j => ?_
        exact max_eq_right (Fin.zero_le _)
      · right
        ext m st
        refine SSet.stdSimplex.ext _ _ fun j => ?_
        exact max_eq_left (Fin.le_last _)
    refine (isInvertibleEdge_iff_edge _).2 ?_
    change C.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      squareMax ▷ Δ[1] ≫ squareMax ≫ SSet.yonedaEquiv.symm l.edge))
    rcases hk with hk | hk
    · rw [reassoc_of% hk, Equiv.apply_symm_apply]
      exact hl
    · rw [reassoc_of% hk, const_comp]
      exact isInvertibleEdge_map_const _
  obtain ⟨a, ha⟩ := hH.exists_invertible_edge
  have key : ∀ t : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌,
      squareMax.app _ t = stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)) →
        z.app _ t = C.σ 1 l.edge := fun t ht =>
    (congrArg ((SSet.yonedaEquiv.symm l.edge).app (op ⦋2⦌)) ht).trans rfl
  refine (NerveSquare.isPullbackSquare_congr ?_ ?_).1
    (isPullbackSquare_of_invertible (z := z) (z' := SSet.const y) a ha hz') <;>
  · refine key _ (SSet.stdSimplex.ext _ _ fun j => ?_)
    fin_cases j <;> rfl

section Class

variable {e : C _⦋0⦌} {F : Set (C _⦋1⦌)} (h : IsClassOfFibrations e F)

include h

/-- A class of fibrations is closed under composition in the homotopy category. -/
theorem mem_of_homMk_comp_eq {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {k : Edge x z}
    (hk : homMk f.toTruncated ≫ homMk g.toTruncated = homMk k.toTruncated) (hf : f.edge ∈ F)
    (hg : g.edge ∈ F) : k.edge ∈ F := by
  have := h.quasicategory
  exact h.comp_mem ((TwoCells.nonempty_compStruct_iff f g k).2 hk) hf hg

/-- A class of fibrations is closed under homotopy of edges. -/
theorem mem_of_homMk_eq {x y : C _⦋0⦌} {f g : Edge x y}
    (hfg : homMk f.toTruncated = homMk g.toTruncated) (hf : f.edge ∈ F) : g.edge ∈ F := by
  refine mem_of_homMk_comp_eq h (g := Edge.id y) ?_ hf (h.id_mem y)
  rw [← hfg]
  exact (congrArg (_ ≫ ·) (homMk_id _)).trans (Category.comp_id _)

/-- An invertible edge into a fibrant vertex is a fibration. -/
theorem mem_of_isInvertibleEdge {x y : C _⦋0⦌} (l : Edge x y) (hl : C.IsInvertibleEdge l.edge)
    (hy : IsFibrantVertex F e y) : l.edge ∈ F := by
  have := h.quasicategory
  exact h.mem_of_isPullbackSquare _ _ (isPullbackSquare_compId l hl) (h.id_mem y) hy hy hy

/-- The source of a fibration with fibrant target is fibrant. -/
theorem isFibrantVertex_of_mem {x y : C _⦋0⦌} (f : Edge x y) (hf : f.edge ∈ F)
    (hy : IsFibrantVertex F e y) : IsFibrantVertex F e x := by
  have := h.quasicategory
  obtain ⟨t, ht⟩ := hy
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq (homMk f.toTruncated ≫ homMk t.toTruncated)
  exact ⟨k, mem_of_homMk_comp_eq h hk.symm hf ht⟩

/-- A vertex is fibrant as soon as it is isomorphic to a fibrant one in the homotopy category. -/
theorem isFibrantVertex_of_isIso {x y : C _⦋0⦌} (f : Edge x y)
    (hf : IsIso (homMk f.toTruncated)) (hx : IsFibrantVertex F e x) : IsFibrantVertex F e y := by
  have := h.quasicategory
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (inv (homMk f.toTruncated))
  refine isFibrantVertex_of_mem h g (mem_of_isInvertibleEdge h g ?_ hx) hx
  rw [isInvertibleEdge_iff_isIso_homMk, hg]
  infer_instance

/-- **An edge that differs from another one by an isomorphism of the targets** is a fibration when
the other one is, the targets being fibrant. -/
theorem mem_iff_of_isIso {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {k : Edge x z}
    (hk : homMk f.toTruncated ≫ homMk g.toTruncated = homMk k.toTruncated)
    (hg : IsIso (homMk g.toTruncated)) (hz : IsFibrantVertex F e z) :
    f.edge ∈ F ↔ k.edge ∈ F := by
  have := h.quasicategory
  obtain ⟨g', hg'⟩ := TwoCells.exists_homMk_eq (inv (homMk g.toTruncated))
  have hgi : IsIso (homMk g'.toTruncated) := by
    rw [hg']
    infer_instance
  have hy : IsFibrantVertex F e y := isFibrantVertex_of_isIso h g' hgi hz
  refine ⟨fun hf => mem_of_homMk_comp_eq h hk hf
    (mem_of_isInvertibleEdge h g ((isInvertibleEdge_iff_isIso_homMk g).2 hg) hz), fun hf => ?_⟩
  refine mem_of_homMk_comp_eq h (f := k) (g := g') ?_ hf
    (mem_of_isInvertibleEdge h g' ((isInvertibleEdge_iff_isIso_homMk g').2 hgi) hy)
  rw [← hk, hg', Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- An edge into a terminal vertex is a fibration exactly when its source is fibrant. -/
theorem mem_iff_isFibrantVertex {x t : C _⦋0⦌} (ht : IsHomTerminal C t) (f : Edge x t) :
    f.edge ∈ F ↔ IsFibrantVertex F e x := by
  have := h.quasicategory
  have he := (isStronglyFinal_iff_isHomTerminal e).2 h.isHomTerminal
  obtain ⟨u⟩ := he.nonempty_edge t
  have hu : IsIso (homMk u.toTruncated) := by
    rw [← isInvertibleEdge_iff_isIso_homMk, ← isInvertibleEdge_iff_edge]
    exact ((isStronglyFinal_iff_isHomTerminal t).2 ht).isInvertibleEdge he u
  have key : ∀ k : Edge x e, f.edge ∈ F ↔ k.edge ∈ F := fun k =>
    mem_iff_of_isIso h ((TwoCells.nonempty_compStruct_iff f u k).1 (he.nonempty_compStruct f u k))
      hu ⟨Edge.id e, h.id_mem e⟩
  refine ⟨fun hf => ?_, fun ⟨k, hk⟩ => (key k).2 hk⟩
  obtain ⟨k⟩ := he.nonempty_edge x
  exact ⟨k, (key k).1 hf⟩

end Class

section BetweenFibrant

/-- In a quasi-category edges are homotopic exactly if they agree in the homotopy category. -/
theorem homotopic_iff [C.Quasicategory] {x y : C _⦋0⦌} (f g : Edge x y) :
    f.Homotopic g ↔ homMk f.toTruncated = homMk g.toTruncated := by
  unfold Edge.Homotopic
  simp only [TwoCells.nonempty_compStruct_iff]
  have hx : homMk (Edge.id x).toTruncated = 𝟙 _ := homMk_id _
  have hy : homMk (Edge.id y).toTruncated = 𝟙 _ := homMk_id _
  rw [hx, hy, Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]
  tauto

/-- The structure with the same weak equivalences whose fibrations are the fibrations between
fibrant objects and the edges homotopic to an identity. -/
def betweenFibrant (S : FibrationData C) : FibrationData C where
  final := S.final
  weakEquivalences := S.weakEquivalences
  fibrations := {φ | (∃ (x y : C _⦋0⦌) (f : Edge x y), S.IsFibration f ∧ f.edge = φ) ∨
    ∃ (x : C _⦋0⦌) (f : Edge x x), f.Homotopic (.id x) ∧ f.edge = φ}

variable {S : FibrationData C} (hS : IsClassOfFibrations S.final S.fibrations)

include hS

omit hS in
/-- These fibrations are the fibrations between fibrant objects and, at each object, the edges
homotopic to its identity. -/
theorem mem_betweenFibrant_cases {x y : C _⦋0⦌} {f : Edge x y}
    (h : f.edge ∈ (betweenFibrant S).fibrations) :
    S.IsFibration f ∨ ∃ e : x = y, f.Homotopic ((Edge.id y).ofEq e.symm rfl) := by
  obtain ⟨x', y', f', hf', hf⟩ | ⟨x', f', hf', hf⟩ := h
  · obtain rfl : x' = x := by rw [← f.src_eq, ← hf, f'.src_eq]
    obtain rfl : y' = y := by rw [← f.tgt_eq, ← hf, f'.tgt_eq]
    obtain rfl := Edge.ext hf
    exact .inl hf'
  · obtain rfl : x' = x := by rw [← f.src_eq, ← hf, f'.src_eq]
    obtain rfl : x' = y := by rw [← f.tgt_eq, ← hf, f'.tgt_eq]
    obtain rfl := Edge.ext hf
    exact .inr ⟨rfl, hf'⟩

/-- They are fibrations of the given structure. -/
theorem fibrations_betweenFibrant_subset : (betweenFibrant S).fibrations ⊆ S.fibrations := by
  have := hS.quasicategory
  rintro φ (⟨x, y, f, hf, rfl⟩ | ⟨x, f, hf, rfl⟩)
  · exact hf.2.2
  · exact mem_of_homMk_eq hS ((homotopic_iff _ _).1 hf).symm (hS.id_mem x)

/-- The fibrant objects stay the same. -/
theorem isFibrant_betweenFibrant_iff (x : C _⦋0⦌) :
    (betweenFibrant S).IsFibrant x ↔ S.IsFibrant x :=
  ⟨fun ⟨t, ht⟩ => ⟨t, fibrations_betweenFibrant_subset hS ht⟩, fun ⟨t, ht⟩ =>
    ⟨t, .inl ⟨_, _, t, ⟨⟨t, ht⟩, ⟨Edge.id _, hS.id_mem _⟩, ht⟩, rfl⟩⟩⟩

/-- They are closed under composition. -/
theorem comp_mem_betweenFibrant {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (τ : Nonempty (Edge.CompStruct f g h)) (hf : f.edge ∈ (betweenFibrant S).fibrations)
    (hg : g.edge ∈ (betweenFibrant S).fibrations) :
    h.edge ∈ (betweenFibrant S).fibrations := by
  have := hS.quasicategory
  have e := (TwoCells.nonempty_compStruct_iff f g h).1 τ
  obtain hf | ⟨rfl, hf⟩ := mem_betweenFibrant_cases hf <;>
    obtain hg | ⟨rfl, hg⟩ := mem_betweenFibrant_cases hg
  · exact .inl ⟨x, z, h, ⟨hf.1, hg.2.1, hS.comp_mem τ hf.2.2 hg.2.2⟩, rfl⟩
  · have hg' : homMk g.toTruncated = 𝟙 _ := ((homotopic_iff _ _).1 hg).trans (homMk_id _)
    rw [hg', Category.comp_id] at e
    exact .inl ⟨x, y, h, ⟨hf.1, hf.2.1, mem_of_homMk_eq hS e hf.2.2⟩, rfl⟩
  · have hf' : homMk f.toTruncated = 𝟙 _ := ((homotopic_iff _ _).1 hf).trans (homMk_id _)
    rw [hf', Category.id_comp] at e
    exact .inl ⟨x, z, h, ⟨hg.1, hg.2.1, mem_of_homMk_eq hS e hg.2.2⟩, rfl⟩
  · have hf' : homMk f.toTruncated = 𝟙 _ := ((homotopic_iff _ _).1 hf).trans (homMk_id _)
    have hg' : homMk g.toTruncated = 𝟙 _ := ((homotopic_iff _ _).1 hg).trans (homMk_id _)
    rw [hf', hg', Category.comp_id] at e
    exact .inr ⟨x, h, (homotopic_iff _ _).2 (e.symm.trans (homMk_id _).symm), rfl⟩

omit hS in
/-- **A fibration category stays one** when only the fibrations between fibrant objects and the
edges homotopic to identities are kept. -/
theorem isFibrationCategory_betweenFibrant (hS : S.IsFibrationCategory) :
    (betweenFibrant S).IsFibrationCategory := by
  have hC := hS.toIsClassOfFibrations
  have sub := fibrations_betweenFibrant_subset hC
  have fib := isFibrant_betweenFibrant_iff hC
  exact
    { quasicategory := hS.quasicategory
      isHomTerminal := hS.isHomTerminal
      id_mem x := .inr ⟨x, .id x, .inl ⟨.compId _⟩, rfl⟩
      comp_mem x y z f g h := comp_mem_betweenFibrant hC
      exists_isPullbackSquare x y y' f v hf hx hy hy' := hS.exists_isPullbackSquare f v (sub hf)
        ((fib _).1 hx) ((fib _).1 hy) ((fib _).1 hy')
      mem_of_isPullbackSquare x' x y' y f' v u f h τ₁ τ₂ hp hf hx hy hy' := by
        have hf' := hS.mem_of_isPullbackSquare τ₁ τ₂ hp (sub hf) ((fib _).1 hx) ((fib _).1 hy)
          ((fib _).1 hy')
        exact .inl ⟨x', y', f', ⟨isFibrantVertex_of_mem hC f' hf' ((fib _).1 hy'),
          (fib _).1 hy', hf'⟩, rfl⟩
      id_mem_weakEquivalences := hS.id_mem_weakEquivalences
      twoOutOfThree x y z f g h hτ := hS.twoOutOfThree hτ
      weakEquivalences_of_isPullbackSquare x' x y' y f' v u f h τ₁ τ₂ hp hf hw hx hy hy' :=
        hS.weakEquivalences_of_isPullbackSquare τ₁ τ₂ hp (sub hf) hw ((fib _).1 hx) ((fib _).1 hy)
          ((fib _).1 hy')
      factorization x y f hy := by
        obtain ⟨x', w, p, hw, hp, hτ⟩ := hS.factorization f ((fib _).1 hy)
        exact ⟨x', w, p, hw, .inl ⟨x', y, p, ⟨isFibrantVertex_of_mem hC p hp ((fib _).1 hy),
          (fib _).1 hy, hp⟩, rfl⟩, hτ⟩ }

end BetweenFibrant

end AdditionalLemmas.ReedyPoint
