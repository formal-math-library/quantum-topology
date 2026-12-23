/-
Tests of the action and composition of graphs.
-/
import Canon.LanglandsSatake.GraphComposition
import Canon.Lemmas.LanglandsSatake.Exact.LocusTranslation
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues
import Canon.Lemmas.LanglandsSatake.Graph.RightActionSmooth
import Canon.Lemmas.LanglandsSatake.GraphComposition.GmWindows
import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws

/-!
# Tests of the action and composition of graphs

On loops the action is multiplication into the lattice, the projection is `g ↦ g Λ₀`, the pair map
is `(g, h Λ₀) ↦ (g Λ₀, g h Λ₀)` and composition is the product.  Composition is associative, has
the diagonals as units and is compatible with the action and the projection.  In the multiplicative
group the loop `t` separates the projection from a constant and the action from the projection.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake.GraphCompositionTests

section Values

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {M N N' : ℕ} {K : Type u} [Field K] [Algebra k K] {g h : LoopGroup k H K}

/-- The graph of `g` carries the lattice of `h` to that of `g h`. -/
theorem graphAct_loops (hg : ρ.IsBounded N g) (hh : ρ.IsBounded M h) :
    prod.lift (graphPoint ρ M N g hg) (ρ.loopPoint M h) ≫ graphAct ρ M (M + N) =
      ρ.loopPoint (M + N) (g * h) :=
  graphPoint_loopPoint_graphAct ρ hg hh

/-- The lattice of the graph of `g` is that of `g`. -/
theorem graphLattice_loops (hg : ρ.IsBounded N g) :
    graphPoint ρ M N g hg ≫ graphLattice ρ M (M + N) = ρ.loopPoint (M + N) g :=
  graphPoint_graphLattice ρ hg

/-- The pair at `g` and `h` is `g` and `g h`. -/
theorem graphPair_loops (hg : ρ.IsBounded N g) (hh : ρ.IsBounded M h) :
    prod.lift (graphPoint ρ M N g hg) (ρ.loopPoint M h) ≫ graphPair ρ M (M + N) =
      prod.lift (ρ.loopPoint (M + N) g) (ρ.loopPoint (M + N) (g * h)) :=
  graphPoint_graphPair ρ hg hh

/-- The composite of the graphs of `g` and `h` is the graph of `g h`, in every factor. -/
theorem graphComp_loops (hg : ρ.IsBounded N' g) (hh : ρ.IsBounded N h) (j : Fin ρ.count) :
    prod.lift (graphPoint ρ (M + N) N' g hg) (graphPoint ρ M N h hh) ≫
        graphComp ρ M (M + N) (M + N + N') ≫ Pi.π _ j ≫
          graphFactorι k (ρ.Slots j M) (ρ.Slots j (M + N + N')) =
      MatrixRealisation.subspacePoint (graphWindow ρ M (M + N + N') (g * h) j)
        (finrank_graphWindow_lt ρ M (M + N + N') (g * h) j) :=
  graphPoint_graphComp_factor ρ hg hh j

end Values

section Laws

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a b c e : ℕ)

/-- Composition is associative. -/
theorem graphComp_assoc_test :
    prod.map (graphComp ρ b c e) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b e =
      (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 (graphAmbient ρ c e)) (graphComp ρ a b c) ≫
        graphComp ρ a c e :=
  graphComp_assoc ρ a b c e

/-- **The diagonals are units.**  The graph of the loop `1` on a window is the diagonal, and composing
with it on either side changes no graph. -/
theorem graphComp_diagonal :
    (∀ j v, v ∈ graphWindow ρ b b (1 : LoopGroup k H k) j ↔ v ∘ Sum.inl = v ∘ Sum.inr) ∧
      ∀ {X : Over (Spec (CommRingCat.of k))} (p : X ⟶ baseOver k k),
        (∀ Γ : X ⟶ graphAmbient ρ a b,
          prod.lift (p ≫ graphPoint ρ b 0 1 (isBounded_one ρ 0)) Γ ≫ graphComp ρ a b b = Γ) ∧
        ∀ Γ : X ⟶ graphAmbient ρ b c,
          prod.lift Γ (p ≫ graphPoint ρ b 0 1 (isBounded_one ρ 0)) ≫ graphComp ρ b b c = Γ := by
  refine ⟨fun j v => ?_, fun p => ⟨fun Γ => ?_, fun Γ => ?_⟩⟩
  · have key : ∀ w ∈ graphWindow ρ b b (1 : LoopGroup k H k) j, w ∘ Sum.inl = w ∘ Sum.inr := by
      rintro _ ⟨P, -, rfl⟩
      funext p
      simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, Sum.elim_inl,
        Sum.elim_inr, LaurentSeries.mulVecLinear_apply]
      rw [show ρ.matrix (1 : LoopGroup k H k) j = 1 from
        HopfAlgebra.map_comatrix_convOne (ρ.isComatrix _), Matrix.one_mulVec]
    refine ⟨key v, fun hv => ?_⟩
    obtain ⟨w, hw, h⟩ := exists_mem_graphWindow ρ (M := b) (g := (1 : LoopGroup k H k)) b j
      (v ∘ Sum.inl)
    rwa [show v = w from (Sum.elim_comp_inl_inr v).symm.trans
      ((congrArg₂ Sum.elim h.symm (hv.symm.trans (h.symm.trans (key w hw)))).trans
        (Sum.elim_comp_inl_inr w))]
  · have h := arcJetPoint_one_graphComp ρ p Γ
    rw [Category.assoc, jetPoint_jetGraph] at h
    simp only [map_one] at h
    exact h
  · have h := arcJetPoint_one_jetGraph ρ (b := b)
    rw [jetPoint_jetGraph] at h
    simp only [map_one] at h
    rw [h]
    refine graphAmbient_hom_ext ρ fun j => ?_
    rw [Category.assoc, graphComp_proj, prod.lift_map_assoc, Category.assoc, translationGraph_proj]
    exact lift_compHom_one_right p _ ⟨1, one_mul 1⟩

/-- The action is an action. -/
theorem graphAct_comp_test :
    prod.map (graphComp ρ a b c) (𝟙 (ρ.latticeAmbient a k)) ≫ graphAct ρ a c =
      (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 (graphAmbient ρ b c)) (graphAct ρ a b) ≫
        graphAct ρ b c :=
  graphComp_act ρ a b c

/-- The projection of a composite is the action on the projection. -/
theorem graphLattice_comp_test :
    graphComp ρ a b c ≫ graphLattice ρ a c =
      prod.map (𝟙 (graphAmbient ρ b c)) (graphLattice ρ a b) ≫ graphAct ρ b c :=
  graphComp_lattice ρ a b c

end Laws

section MultiplicativeGroup

open GmWindows

variable (k : Type) [Field k]

/-- The lattice of the graph of `t` differs from `Λ₀`. -/
theorem graphLattice_loopT :
    graphPoint (realisation k) 0 1 (loop k) (isBounded_loop k) ≫
        graphLattice (realisation k) 0 (0 + 1) ≠
      (realisation k).loopPoint (0 + 1) (1 : LoopGroup k (LaurentPolynomial k) k) := by
  rw [graphPoint_graphLattice]
  exact loopPoint_loop_ne k

/-- The action depends on the lattice: the graph of `1` carries `t Λ₀` to a lattice other than its
own. -/
theorem graphAct_loopT :
    prod.lift (graphPoint (realisation k) 1 0 1 (isBounded_one (realisation k) 0))
        ((realisation k).loopPoint 1 (loop k)) ≫ graphAct (realisation k) 1 (1 + 0) ≠
      graphPoint (realisation k) 1 0 1 (isBounded_one (realisation k) 0) ≫
        graphLattice (realisation k) 1 (1 + 0) := by
  rw [graphPoint_loopPoint_graphAct _ _ (isBounded_loop k), graphPoint_graphLattice, one_mul]
  exact loopPoint_loop_ne k

/-- The composite depends on the loops: the graphs of `t` and of `1`, each after the graph of `1`,
have different composites. -/
theorem graphComp_loopT :
    prod.lift (graphPoint (realisation k) (0 + 0) 1 (loop k) (isBounded_loop k))
        (graphPoint (realisation k) 0 0 1 (isBounded_one (realisation k) 0)) ≫
        graphComp (realisation k) 0 (0 + 0) (0 + 0 + 1) ≠
      prod.lift (graphPoint (realisation k) (0 + 0) 1 1 (isBounded_one (realisation k) 1))
        (graphPoint (realisation k) 0 0 1 (isBounded_one (realisation k) 0)) ≫
        graphComp (realisation k) 0 (0 + 0) (0 + 0 + 1) := by
  intro h
  have hl : ∀ g : LoopGroup k (LaurentPolynomial k) k, ∀ hg : (realisation k).IsBounded 1 g,
      (prod.lift (graphPoint (realisation k) (0 + 0) 1 g hg)
          (graphPoint (realisation k) 0 0 1 (isBounded_one (realisation k) 0)) ≫
          graphComp (realisation k) 0 (0 + 0) (0 + 0 + 1)) ≫
          graphLattice (realisation k) 0 (0 + 0 + 1) =
        (realisation k).loopPoint (0 + 0 + 1) g := by
    intro g hg
    rw [Category.assoc, graphComp_lattice, prod.lift_map_assoc, Category.comp_id,
      graphPoint_graphLattice, graphPoint_loopPoint_graphAct _ _ (isBounded_one (realisation k) _),
      mul_one]
  exact loopPoint_loop_ne k
    (((hl _ (isBounded_loop k)).symm.trans (congrArg (· ≫ _) h)).trans (hl 1 _))

end MultiplicativeGroup

end LanglandsSatake.GraphCompositionTests

end
