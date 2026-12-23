/-
Cubes of surgeries along disjoint Y-graphs in interior pieces.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.Topology.FactorOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryGlue
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Cubes of Y-surgeries

A cube of classes is a cube of Y-surgeries when its members are the results of the surgeries on
one cobordism along the subfamilies of `k` disjoint Y-graphs.  Interior pieces are carried along
orientation-preserving embeddings and joined, so such cubes are carried to composites.

## Main results

* `FiniteTypeFoundations.Cobordism.InteriorPiece.comp`, `InteriorPiece.sum`.
* `FiniteTypeFoundations.IsYGraphCube.comp_left`: a cube stays one below a cobordism.
-/

open AlgebraicTopology Set Metric Topology TopManifold Clasper TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

/-! ### Pieces -/

section Pieces

variable {W W' : Type} [TopologicalSpace W] [ChartedSpace Space W] [IsManifold (𝓡 3) ∞ W]
  [TopologicalSpace W'] [ChartedSpace Space W'] [IsManifold (𝓡 3) ∞ W']
  {oW : Manifold.Orientation (𝓡 3) W} {oW' : Manifold.Orientation (𝓡 3) W'}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {o : TopManifold.Orientation 3 M} {o' : TopManifold.Orientation 3 N}
  {j : W → M} {j' : W' → M}

/-- An oriented piece inside an open set, carried by an orientation-preserving open embedding of
that set, is an oriented piece. -/
theorem IsOrientedPiece.comp (hM : IsTopologicalManifold 3 M) (hN : IsTopologicalManifold 3 N)
    (h : IsOrientedPiece oW o j) {C : Set M} (hC : IsOpen C) {φ : M → N}
    (hφ : IsOpenEmbedding (C.domRestrict φ)) (ho : o.PreservesOn o' φ C) (hj : ∀ w, j w ∈ C) :
    IsOrientedPiece oW o' (φ ∘ j) := by
  have := hM.t2Space
  have := hN.t2Space
  have hc : IsOpenEmbedding (φ ∘ j) := hφ.comp
    (IsOpenEmbedding.of_comp (fun w => (⟨j w, hj w⟩ : C)) hC.isOpenEmbedding_subtypeVal h.1)
  refine ⟨hc, fun x => ?_⟩
  obtain ⟨hg, hint, hcl⟩ := h.2 x
  have hint' : φ (j x) ∈ manifoldInterior 3 N :=
    (mem_manifoldInterior_iff_of_embedding hC hφ (hj x)).2 hint
  have hcar := (preservesOn_iff hM hN hC hφ).1 ho _ (hj x) hint
  let e := extChartAt (𝓡 3) x
  have hopen : IsOpen e.target := isOpen_extChartAt_target x
  have hcts : ContinuousOn ((φ ∘ j) ∘ e.symm) e.target :=
    hc.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)
  refine ⟨hcts, hint', ?_⟩
  have hi : InjOn (j ∘ e.symm) e.target := fun a ha b hb hab => by
    rw [← e.right_inv ha, ← e.right_inv hb, h.1.injective hab]
  have hi' : InjOn ((φ ∘ j) ∘ e.symm) e.target := fun a ha b hb hab => by
    rw [← e.right_inv ha, ← e.right_inv hb, hc.injective hab]
  set q := e x
  have hq : q ∈ e.target := e.map_source (mem_extChartAt_source _)
  have hx : e.symm q = x := e.left_inv (mem_extChartAt_source _)
  have key : ∀ (μ : ClassFamily 3 M) (ν : ClassFamily 3 N), Carries μ ν φ (j x) →
      HasSimplexClass hg (j x) spaceOrientation (μ (j x)) →
      HasSimplexClass hcts (φ (j x)) spaceOrientation (ν (φ (j x))) := by
    intro μ ν hμν hs
    rw [← congrArg j hx] at hs hμν
    show HasSimplexClass hcts ((φ ∘ j) x) spaceOrientation (ν ((φ ∘ j) x))
    rw [← congrArg (φ ∘ j) hx]
    refine (hasSimplexClass_iff_carries hcts hi' hopen Subset.rfl hq ν).2 ?_
    exact ((hasSimplexClass_iff_carries hg hi hopen Subset.rfl hq μ).1 hs).comp hμν
  rw [localClass_eq o ⟨j x, hint⟩] at hcl
  simp only [Function.comp_apply]
  rw [localClass_eq o' ⟨φ (j x), hint'⟩]
  rcases Orientation.eq_or_eq_neg
    (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) (oW.toFun x))
    spaceOrientation (by simp) with hω | hω
  · rw [hω] at hcl ⊢
    exact key _ _ hcar hcl
  · rw [hω] at hcl ⊢
    have h1 := hcl.neg finrank_euclideanSpace_fin (by norm_num) hopen hi
    rw [show -(-spaceOrientation) = spaceOrientation from
      neg_neg (spaceOrientation : Module.Ray ℝ (Space [⋀^Fin 3]→ₗ[ℝ] ℝ))] at h1
    have h2 := (key (-localClass o) (-localClass o') hcar.neg h1).neg finrank_euclideanSpace_fin
      (by norm_num) hopen hi'
    rw [Pi.neg_apply, neg_neg (localClass o' (φ (j x)))] at h2
    exact h2

/-- A class of simplices depends on the map and its domain alone. -/
theorem exists_hasSimplexClass_of_eq {F F' : Space → M} {S S' : Set Space} (e : F' = F)
    (hS : S' = S) (hF : ContinuousOn F S) {y : M} {a : Orientation ℝ Space (Fin 3)} {c}
    (h : HasSimplexClass hF y a c) :
    ∃ hF' : ContinuousOn F' S', HasSimplexClass hF' y a c := by
  subst e hS
  exact ⟨hF, h⟩

/-- Two oriented pieces with disjoint images are one. -/
theorem IsOrientedPiece.sumElim [IsManifold (𝓡 3) 1 W] [IsManifold (𝓡 3) 1 W']
    (h : IsOrientedPiece oW o j) (h' : IsOrientedPiece oW' o j')
    (hd : Disjoint (range j) (range j')) :
    IsOrientedPiece (oW.sum oW') o (Sum.elim j j') := by
  have hj : IsOpenEmbedding (Sum.elim j j') := h.1.sumElim h'.1
    (h.1.injective.sumElim h'.1.injective fun a b e =>
      disjoint_left.1 hd ⟨a, rfl⟩ (e ▸ ⟨b, rfl⟩))
  refine ⟨hj, ?_⟩
  rintro (x | x)
  · obtain ⟨hg, hint, hcl⟩ := h.2 x
    have e : Sum.elim j j' ∘ (extChartAt (𝓡 3) (Sum.inl x : W ⊕ W')).symm =
        j ∘ (extChartAt (𝓡 3) x).symm := by
      rw [Manifold.extChartAt_inl_symm]
      rfl
    have ht : (extChartAt (𝓡 3) (Sum.inl x : W ⊕ W')).target = (extChartAt (𝓡 3) x).target := by
      simp [extChartAt, ChartedSpace.sum_chartAt_inl]
    obtain ⟨hg', hcl'⟩ := exists_hasSimplexClass_of_eq e ht hg hcl
    exact ⟨hg', hint, hcl'⟩
  · obtain ⟨hg, hint, hcl⟩ := h'.2 x
    have e : Sum.elim j j' ∘ (extChartAt (𝓡 3) (Sum.inr x : W ⊕ W')).symm =
        j' ∘ (extChartAt (𝓡 3) x).symm := by
      rw [Manifold.extChartAt_inr_symm]
      rfl
    have ht : (extChartAt (𝓡 3) (Sum.inr x : W ⊕ W')).target = (extChartAt (𝓡 3) x).target := by
      simp [extChartAt, ChartedSpace.sum_chartAt_inr]
    obtain ⟨hg', hcl'⟩ := exists_hasSimplexClass_of_eq e ht hg hcl
    exact ⟨hg', hint, hcl'⟩

end Pieces

namespace Cobordism

variable {g f : ℕ} {M : Cobordism g f}

/-- A piece has no point on the boundary. -/
theorem InteriorPiece.map_mem_interior (P : M.InteriorPiece) (w : P.space.carrier) :
    P.map w ∈ manifoldInterior 3 M.carrier :=
  (P.isOrientedPiece.2 w).2.1

/-- A piece avoids the parametrised boundary. -/
theorem InteriorPiece.map_notMem_range (P : M.InteriorPiece) (w : P.space.carrier) :
    P.map w ∉ range M.param := fun h => P.map_mem_interior w (M.range_param.subset h)

/-- A piece carried by an orientation-preserving open embedding of the interior. -/
def InteriorPiece.comp {g' f' : ℕ} {N : Cobordism g' f'} (P : M.InteriorPiece)
    {φ : M.carrier → N.carrier}
    (hφ : IsOpenEmbedding ((manifoldInterior 3 M.carrier).domRestrict φ))
    (ho : M.orientation.PreservesOn N.orientation φ (manifoldInterior 3 M.carrier)) :
    N.InteriorPiece where
  space := P.space
  map := φ ∘ P.map
  isOrientedPiece := P.isOrientedPiece.comp M.isTopologicalManifold N.isTopologicalManifold
    M.isTopologicalManifold.isOpen_manifoldInterior hφ ho P.map_mem_interior

/-- Two pieces with disjoint images as one. -/
def InteriorPiece.sum (P Q : M.InteriorPiece) (hd : Disjoint (range P.map) (range Q.map)) :
    M.InteriorPiece where
  space :=
    haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    haveI : IsManifold (𝓡 3) 1 Q.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    haveI : IsManifold (𝓡 3) ∞ (P.space.carrier ⊕ Q.space.carrier) := IsManifold.disjointUnion
    { carrier := P.space.carrier ⊕ Q.space.carrier
      orientation := P.space.orientation.sum Q.space.orientation }
  map := Sum.elim P.map Q.map
  isOrientedPiece := by
    have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold (𝓡 3) 1 Q.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    exact P.isOrientedPiece.sumElim Q.isOrientedPiece hd

end Cobordism

/-! ### Cubes of surgeries -/

/-- The solid tori `κ` are those of a Y-graph in the set `U`. -/
def IsYGraphTubes {W : Type} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) 1 W] (o : Manifold.Orientation (𝓡 3) W) (U : Set W)
    (κ : Bool × Fin 3 → ℝ × ℂ → W) : Prop :=
  ∃ (G : GraphClasper o (∅ : Set W)) (σ : Fin G.numEdges × Bool ≃ Bool × Fin 3),
    G.IsYGraph ∧ G.IsSurgeryTube U fun x => κ (σ x)

/-- Smooth orientation-preserving embeddings carry the solid tori of Y-graphs to such. -/
theorem IsYGraphTubes.map {W W' : Type} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) 1 W] [TopologicalSpace W'] [ChartedSpace Space W']
    [IsManifold (𝓡 3) 1 W'] {o : Manifold.Orientation (𝓡 3) W}
    {o' : Manifold.Orientation (𝓡 3) W'} {U : Set W} {κ : Bool × Fin 3 → ℝ × ℂ → W}
    (h : IsYGraphTubes o U κ) {j : W → W'} (hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j)
    (hinj : Function.Injective j) (hor : o.Preserves o' j) :
    IsYGraphTubes o' (j '' U) fun c => j ∘ κ c := by
  obtain ⟨G, σ, ⟨h1, h2, h3, h4⟩, hκ⟩ := h
  have hint : ∀ x, j x ∈ (𝓡 3).interior W' := fun x => by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  refine ⟨G.map o' ∅ j hj hinj hor hint fun _ => Iff.rfl, σ, ⟨h1, h2, h3, ?_⟩,
    GraphClasper.IsSurgeryTube.map hj hinj hor hint (fun _ => Iff.rfl) hκ⟩
  rw [GraphClasper.carrier_map]
  exact h4.image j hj.continuous.continuousOn

/-- The classes `W` are the results of the surgeries on one cobordism, whose class is `W ∅`,
along the subfamilies of `k` disjoint Y-graphs. -/
def IsYGraphCube {g f k : ℕ} (W : Finset (Fin k) → CobordismClass g f) : Prop :=
  ∃ (M : Cobordism g f) (P : M.InteriorPiece) (U : Fin k → Set P.space.carrier)
    (κ : Fin k × (Bool × Fin 3) → ℝ × ℂ → P.space.carrier),
    haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    Quot.mk _ M = W ∅ ∧
    (∀ i, IsYGraphTubes P.space.orientation (U i) fun c => κ (i, c)) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    ∀ p, ∃ R : Cobordism g f, Quot.mk _ R = W p ∧
      M.IsSurgeryAlong P (fun x : p × (Bool × Fin 3) => κ (x.1, x.2)) R

/-- One class is a cube without Y-graphs. -/
theorem isYGraphCube_zero {g f : ℕ} (W : Finset (Fin 0) → CobordismClass g f) :
    IsYGraphCube W := by
  obtain ⟨M, hM⟩ : ∃ M, Quot.mk _ M = W ∅ := (W ∅).exists_rep
  obtain ⟨j, hj, hor⟩ := M.exists_box
  let P : M.InteriorPiece :=
    { space := { carrier := openBox, orientation := boxOrientation }
      map := j
      isOrientedPiece := ⟨hj, hor⟩ }
  refine ⟨M, P, fun i => i.elim0, fun x => x.1.elim0, hM, fun i => i.elim0,
    fun i => i.elim0, fun p => ⟨M, hM.trans (congrArg W (Subsingleton.elim _ _)),
      isSurgeryRelBoundary_self_of_isEmpty _ _⟩⟩

/-- The renumbering of one more Y-graph. -/
theorem exists_renumbering {k : ℕ} (p : Finset (Fin (k + 1))) (β : Type) :
    (Fin.last k ∉ p → ∃ e : p × β ≃
        ((Finset.univ.filter fun i : Fin k => i.castSucc ∈ p : Finset (Fin k)) × β) ⊕ Empty,
      ∀ x, Sum.elim (fun y => ((y.1 : Fin k).castSucc, y.2)) Empty.elim (e x) =
        ((x.1 : Fin (k + 1)), x.2)) ∧
    (Fin.last k ∈ p → ∃ e : p × β ≃
        ((Finset.univ.filter fun i : Fin k => i.castSucc ∈ p : Finset (Fin k)) × β) ⊕ β,
      ∀ x, Sum.elim (fun y => ((y.1 : Fin k).castSucc, y.2)) (fun b => (Fin.last k, b)) (e x) =
        ((x.1 : Fin (k + 1)), x.2)) := by
  let q := (Finset.univ.filter fun i : Fin k => i.castSucc ∈ p : Finset (Fin k))
  have hq : ∀ {i : Fin k}, i ∈ q → i.castSucc ∈ p := fun {i} hi => (Finset.mem_filter.1 hi).2
  constructor <;> intro hl
  · let u : (q × β) ⊕ Empty → p × β :=
      Sum.elim (fun y => (⟨_, hq y.1.2⟩, y.2)) Empty.elim
    have hu : Function.Bijective u := by
      refine ⟨?_, ?_⟩
      · rintro (⟨⟨i, hi⟩, b⟩ | ⟨⟨⟩⟩) (⟨⟨i', hi'⟩, b'⟩ | ⟨⟨⟩⟩) e
        simp only [u, Sum.elim_inl, Prod.mk.injEq, Subtype.mk.injEq, Fin.castSucc_inj] at e
        obtain ⟨rfl, rfl⟩ := e
        rfl
      · rintro ⟨⟨i, hi⟩, b⟩
        induction i using Fin.lastCases with
        | last => exact absurd hi hl
        | cast i => exact ⟨Sum.inl (⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, b), rfl⟩
    refine ⟨(Equiv.ofBijective u hu).symm, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := hu.2 x
    rw [Equiv.ofBijective_symm_apply_apply]
    rcases y with y | ⟨⟨⟩⟩
    rfl
  · let u : (q × β) ⊕ β → p × β :=
      Sum.elim (fun y => (⟨_, hq y.1.2⟩, y.2)) fun b => (⟨_, hl⟩, b)
    have hu : Function.Bijective u := by
      refine ⟨?_, ?_⟩
      · rintro (⟨⟨i, hi⟩, b⟩ | b) (⟨⟨i', hi'⟩, b'⟩ | b') e <;>
          simp only [u, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Subtype.mk.injEq,
            Fin.castSucc_inj] at e
        · obtain ⟨rfl, rfl⟩ := e
          rfl
        · exact absurd e.1 (Fin.castSucc_ne_last i)
        · exact absurd e.1.symm (Fin.castSucc_ne_last i')
        · exact congrArg Sum.inr e.2
      · rintro ⟨⟨i, hi⟩, b⟩
        induction i using Fin.lastCases with
        | last => exact ⟨Sum.inr b, rfl⟩
        | cast i => exact ⟨Sum.inl (⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, b), rfl⟩
    refine ⟨(Equiv.ofBijective u hu).symm, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := hu.2 x
    rw [Equiv.ofBijective_symm_apply_apply]
    rcases y with y | b <;> rfl

/-- **A cube stays one below any cobordism.** -/
theorem IsYGraphCube.comp_left {g h f k : ℕ} {W : Finset (Fin k) → CobordismClass h f}
    (hW : IsYGraphCube W) (c : CobordismClass g h) :
    IsYGraphCube fun p => CobordismClass.comp c (W p) := by
  obtain ⟨N, P, U, κ, hN, hY, hd, hR⟩ := hW
  obtain ⟨M, hM⟩ : ∃ M, Quot.mk _ M = c := c.exists_rep
  obtain ⟨X, hX⟩ := Cobordism.exists_isComposite M N
  obtain ⟨i, j, hi, hj, hcov, hm, ht, hbo, hu, hdn⟩ := id hX
  obtain ⟨hjO, hjo⟩ := Cobordism.preservesOn_lower hj hcov hm hdn
  refine ⟨X, P.comp hjO hjo, U, κ, ?_, hY, hd, fun p => ?_⟩
  · show Quot.mk _ X = CobordismClass.comp c (W ∅)
    rw [← hN, ← hM]
    exact (CobordismClass.comp_mk hX).symm
  obtain ⟨R, hRW, hRs⟩ := hR p
  obtain ⟨X', hX'⟩ := Cobordism.exists_isComposite M R
  refine ⟨X', ?_, ?_⟩
  · show Quot.mk _ X' = CobordismClass.comp c (W p)
    rw [← hRW, ← hM]
    exact (CobordismClass.comp_mk hX').symm
  have := (Cobordism.isSurgeryRelBoundary_composite hi hj hcov hm ht hbo hu hdn hX'
    (isSurgeryRelBoundary_self_of_isEmpty (Empty.elim : Empty → ℝ × ℂ → M.carrier) _) hRs
    (fun x => x.elim) fun y t _ => P.map_notMem_range _).reindex (Equiv.emptySum Empty _).symm
  exact this

end FiniteTypeFoundations

end
