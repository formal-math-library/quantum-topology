/-
Invertible arrows of the maps to the rows of a bicategory.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CompleteSquare
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalRows
import Canon.FusionFieldTheory.Proofs.LaxCoslice.SquareComponents
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.Squares
import Canon.Lemmas.Checks.FunctorSpace.AllDirections
import Canon.Lemmas.HigherCat.AlgUpleIso

/-!
# Invertible arrows of the maps to the rows of a bicategory

The cores of the maps from a simplicial set to the rows of a bicategory form a complete Segal space:
its invertible arrows are the maps whose values are invertible 2-cells, and those are constant up to
paths.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.chainSpaces`: the cores of the maps to the rows of a bicategory.
* `ComparisonTheorems.TCPresentation.mem_range_invertibleMaps_of_isInvertible`: the invertible arrows.
* `ComparisonTheorems.TCPresentation.isCompleteSegalSpace_chainSpaces`
-/

open CategoryTheory Simplicial SSet Opposite MonoidalCategory HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen Published2.DuskinNerve

universe w v u

namespace ComparisonTheorems.TCPresentation

section

variable {C : Type u} [Category.{v} C]

/-- A chain of length one is invertible if its arrow is. -/
theorem isInvertibleChain_of_isIso {F : Fin 2 ⥤ C} (h : IsIso (F.map (homOfLE (Fin.zero_le 1)))) :
    IsInvertibleChain F := by
  intro i j f
  fin_cases i <;> fin_cases j
  · exact inferInstanceAs (IsIso (F.map (𝟙 (0 : Fin 2))))
  · exact h
  · exact absurd f.le (by decide)
  · exact inferInstanceAs (IsIso (F.map (𝟙 (1 : Fin 2))))

/-- If two chains of two arrows with invertible composites overlap, they consist of isomorphisms. -/
theorem isInvertibleChain_of_overlap {G G' : Fin 3 ⥤ C}
    (hG : IsInvertibleChain ((along (SimplexCategory.δ (n := 1) 1)).obj G))
    (hG' : IsInvertibleChain ((along (SimplexCategory.δ (n := 1) 1)).obj G'))
    (h : (along (SimplexCategory.δ (n := 1) 0)).obj G =
      (along (SimplexCategory.δ (n := 1) 2)).obj G') :
    IsInvertibleChain ((along (SimplexCategory.δ (n := 1) 2)).obj G) := by
  have h₀₂ : IsIso (G.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
      G.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) :=
    (G.map_comp _ _) ▸ hG (homOfLE (Fin.zero_le 1))
  have h₀₂' : IsIso (G'.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
      G'.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) :=
    (G'.map_comp _ _) ▸ hG' (homOfLE (Fin.zero_le 1))
  have hm : ∀ F : Fin 2 ⥤ C, F = (along (SimplexCategory.δ (n := 1) 2)).obj G' →
      Mono (F.map (homOfLE (Fin.zero_le 1))) := by
    rintro _ rfl
    exact mono_of_mono (G'.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)))
      (G'.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))
  have h₁ : Mono (G.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) := hm _ h
  have h₂ : IsSplitEpi (G.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) :=
    .mk' ⟨inv (G.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
      G.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) ≫
        G.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)), by simp⟩
  have := isIso_of_mono_of_isSplitEpi (G.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))
  exact isInvertibleChain_of_isIso (IsIso.of_isIso_comp_right
    (G.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)))
      (G.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))))

end

variable {B : Type u} [Bicategory.{w, v} B]

/-- Overlapping chains of two 2-cells with invertible composites consist of isomorphisms. -/
theorem mem_invertibleEdges_of_overlap {s t : ((chainNerve B).obj (op ⦋2⦌)) _⦋1⦌}
    (hs : ((chainNerve B).map (SimplexCategory.δ (n := 1) 1).op).app _ s ∈ invertibleEdges B 1)
    (ht : ((chainNerve B).map (SimplexCategory.δ (n := 1) 1).op).app _ t ∈ invertibleEdges B 1)
    (h : ((chainNerve B).map (SimplexCategory.δ (n := 1) 0).op).app _ s =
      ((chainNerve B).map (SimplexCategory.δ (n := 1) 2).op).app _ t) :
    ((chainNerve B).map (SimplexCategory.δ (n := 1) 2).op).app _ s ∈ invertibleEdges B 1 := by
  obtain ⟨x, y, F, rfl⟩ : ∃ (x y : Chains B ⦋2⦌) (F : x ⟶ y), cellEdge F = s :=
    ⟨_, _, _, cellEdge_map s⟩
  obtain ⟨x', y', F', rfl⟩ : ∃ (x y : Chains B ⦋2⦌) (F : x ⟶ y), cellEdge F = t :=
    ⟨_, _, _, cellEdge_map t⟩
  obtain ⟨⟨⟩, ⟨⟩, e⟩ := heq_of_cellEdge_eq
    ((chainNerve_map_cellEdge (B := B) (SimplexCategory.δ (n := 1) 0) F).symm.trans
      (h.trans (chainNerve_map_cellEdge (B := B) (SimplexCategory.δ (n := 1) 2) F')))
  refine (congrArg (· ∈ invertibleEdges B 1) (chainNerve_map_cellEdge (B := B) _ F)).mpr
    (isInvertibleChain_of_overlap (C := x.as ⟶ y.as) ?_ ?_ (eq_of_heq e))
  · exact (congrArg (· ∈ invertibleEdges B 1) (chainNerve_map_cellEdge (B := B) _ F)).mp hs
  · exact (congrArg (· ∈ invertibleEdges B 1) (chainNerve_map_cellEdge (B := B) _ F')).mp ht

variable (B) in
/-- The cores of the maps to the rows of a bicategory. -/
noncomputable abbrev chainSpaces (K : SSet.{max u v w}) : SimplicialObject SSet.{max u v w} :=
  chainNerve B ⋙ Bridge.coreMaps K

variable (B) in
/-- The cores of the maps to the rows of a bicategory form a Segal space. -/
theorem isSegalSpace_chainSpaces (K : SSet.{max u v w}) : IsSegalSpace (chainSpaces B K) :=
  ⟨fun _ => InfinityCat.kanComplex_core _, fun p q => isHomotopyPullback_coreMap_chainNerve B p q K⟩

variable (B) in
/-- The maps to a row with values in its invertible part, inside all maps. -/
noncomputable abbrev invertibleMaps (q : ℕ) (K : SSet.{max u v w}) :
    (InfinityCat.core ((ihom K).obj (invertibleRow B q : SSet.{max u v w})) : SSet.{max u v w}) ⟶
      (chainSpaces B K) _⦋q⦌ :=
  InfinityCat.coreMap ((ihom K).map (invertibleRow B q).ι)

/-- The maps to the constant chains among all maps to the invertible part. -/
theorem constantChains_comp_invertibleMaps (q : ℕ) (K : SSet.{max u v w}) :
    InfinityCat.coreMap ((ihom K).map (constantChains B q)) ≫ invertibleMaps B q K =
      (chainSpaces B K).map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op :=
  (InfinityCat.coreMap_comp _ _).symm.trans (congrArg InfinityCat.coreMap
    (((ihom K).map_comp _ _).symm.trans (congrArg _ (constantChains_ι B q))))

variable {K : SSet.{max u v w}}

/-- A map to a row has values in the invertible part if its values on edges are invertible. -/
theorem mem_range_invertibleMaps {q : ℕ} {z : ((chainSpaces B K) _⦋q⦌) _⦋0⦌} :
    z ∈ Set.range ((invertibleMaps B q K).app (op ⦋0⦌)) ↔
      ∀ e : K _⦋1⦌, ((InfinityCat.homVertexEquiv K _).symm z.1).app _ e ∈ invertibleEdges B q := by
  constructor
  · rintro ⟨y, rfl⟩ e
    refine (congrArg (fun f => f.app _ e ∈ invertibleEdges B q)
      (homVertexEquiv_symm_map (invertibleRow B q).ι y.1)).mpr ?_
    exact edge_mem_invertibleRow_iff.1 (((InfinityCat.homVertexEquiv K _).symm y.1).app _ e).2
  · intro h
    refine ⟨⟨InfinityCat.homVertexEquiv K _ (Subcomplex.lift _
      (InfinityCat.range_le_edgeSubcomplex _ _ h)), HigherCat.vertex_mem_core _ _⟩,
        Subtype.ext ((InfinityCat.homVertexEquiv K _).symm.injective ?_)⟩
    exact (homVertexEquiv_symm_map _ _).trans (congrArg (· ≫ _) (Equiv.symm_apply_apply _ _))

/-- Maps in one component with a map that has values in the invertible part have such values. -/
theorem mem_range_invertibleMaps_of_π₀ {q : ℕ} {z z' : ((chainSpaces B K) _⦋q⦌) _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk z') (hz : z ∈ Set.range ((invertibleMaps B q K).app (op ⦋0⦌))) :
    z' ∈ Set.range ((invertibleMaps B q K).app (op ⦋0⦌)) := by
  obtain ⟨y, rfl⟩ := hz
  have : Fibration (invertibleMaps B q K) := fibration_coreMap_invertibleRow B q K
  have := (isSegalSpace_chainSpaces B K).1 q
  obtain ⟨y', hy', -⟩ := FusionFieldTheory.exists_app_eq_π₀_mk_eq (invertibleMaps B q K) y z' h
  exact ⟨y', hy'⟩

variable (B K) in
/-- The restriction of two composable 2-cells to the first is a fibration of the cores of maps. -/
theorem fibration_chainSpaces_δ : Fibration ((chainSpaces B K).δ (n := 1) 2) := by
  have := fibration_coreMap_start B 1 K
  have h := InfinityCat.isPullback_coreMap ((isPullback_chainNerve B 1 1).map (ihom K))
  have e : front 1 1 = SimplexCategory.δ 2 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  have := fibration_of_isPullback h.flip
  rwa [e] at this

/-- An invertible arrow of the maps to the rows of a bicategory is the first side of a triangle with
invertible second side whose long side has values in the invertible part. -/
theorem exists_triangle_chainSpaces {α : ((chainSpaces B K) _⦋1⦌) _⦋0⦌}
    (h : IsInvertible (chainSpaces B K) α) :
    ∃ t : ((chainSpaces B K) _⦋2⦌) _⦋0⦌, ((chainSpaces B K).δ 2).app (op ⦋0⦌) t = α ∧
      IsInvertible (chainSpaces B K) (((chainSpaces B K).δ 0).app (op ⦋0⦌) t) ∧
        ((chainSpaces B K).δ 1).app (op ⦋0⦌) t ∈
          Set.range ((invertibleMaps B 1 K).app (op ⦋0⦌)) := by
  have hE := isSegalSpace_chainSpaces B K
  obtain ⟨t₀, x, h₂, h₁⟩ := Checks.FunctorSpace.exists_triangle_of_isInvertible h
  have := fibration_chainSpaces_δ B K
  have := hE.1 1
  obtain ⟨t, ht, hp⟩ :=
    FusionFieldTheory.exists_app_eq_π₀_mk_eq ((chainSpaces B K).δ (n := 1) 2) t₀ α h₂
  have h₁' : SSet.π₀.mk (((chainSpaces B K).σ 0).app (op ⦋0⦌) x) =
      SSet.π₀.mk (((chainSpaces B K).δ 1).app (op ⦋0⦌) t) :=
    h₁.symm.trans (congrArg (SSet.mapπ₀ ((chainSpaces B K).δ 1)) hp).symm
  refine ⟨t, ht, isInvertible_δ_zero_of_triangle hE t (ht ▸ h)
    ((isInvertible_congr_of_π₀_mk_eq hE.1 h₁').1 (isInvertible_degenerate _ x)),
      mem_range_invertibleMaps_of_π₀ h₁' ⟨_, (congrArg (fun f => f.app (op ⦋0⦌) x)
        (constantChains_comp_invertibleMaps 1 K)).trans
          (congrArg (fun f => ((chainSpaces B K).map (Quiver.Hom.op f)).app (op ⦋0⦌) x)
            (SimplexCategory.isTerminalZero.hom_ext _ _))⟩⟩

/-- The invertible arrows of the maps to the rows of a bicategory have values in the invertible
part. -/
theorem mem_range_invertibleMaps_of_isInvertible {α : ((chainSpaces B K) _⦋1⦌) _⦋0⦌}
    (h : IsInvertible (chainSpaces B K) α) :
    α ∈ Set.range ((invertibleMaps B 1 K).app (op ⦋0⦌)) := by
  obtain ⟨s, rfl, hs₀, hs⟩ := exists_triangle_chainSpaces h
  obtain ⟨t, ht₂, -, ht⟩ := exists_triangle_chainSpaces hs₀
  have key : ∀ (r : ((chainSpaces B K) _⦋2⦌) _⦋0⦌) (i : Fin 3) (e : K _⦋1⦌),
      ((InfinityCat.homVertexEquiv K _).symm (((chainSpaces B K).δ i).app (op ⦋0⦌) r).1).app _ e =
        ((chainNerve B).map (SimplexCategory.δ (n := 1) i).op).app _
          (((InfinityCat.homVertexEquiv K _).symm r.1).app _ e) := fun r i e =>
    congrArg (fun f : K ⟶ (chainNerve B).obj (op ⦋1⦌) => f.app (op ⦋1⦌) e)
      (homVertexEquiv_symm_map ((chainNerve B).map (SimplexCategory.δ (n := 1) i).op) r.1)
  refine mem_range_invertibleMaps.2 fun e => ?_
  rw [key]
  refine mem_invertibleEdges_of_overlap
    (t := ((InfinityCat.homVertexEquiv K _).symm t.1).app _ e) ?_ ?_ ?_
  · rw [← key]
    exact mem_range_invertibleMaps.1 hs e
  · rw [← key]
    exact mem_range_invertibleMaps.1 ht e
  · rw [← key, ← key, ht₂]

variable (B K) in
/-- The cores of the maps to the rows of a bicategory form a complete Segal space. -/
theorem isCompleteSegalSpace_chainSpaces : IsCompleteSegalSpace (chainSpaces B K) := by
  have e : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  have hd := isHomotopyPullback_diag_coreMap_const B 1 K
  have hc := constantChains_comp_invertibleMaps (B := B) 1 K
  rw [e] at hd hc
  refine Bridge.isCompleteSegalSpace_of_diag (isSegalSpace_chainSpaces B K) hd fun α h => ?_
  obtain ⟨y, rfl⟩ := mem_range_invertibleMaps_of_isInvertible h
  obtain ⟨x, hx⟩ := (isWeakEquivalence_coreMap_constantChains B 1 K).bijective_mapπ₀.2
    (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  refine ⟨x, Eq.trans ?_ (congrArg (SSet.mapπ₀ (invertibleMaps B 1 K)) hx)⟩
  exact congrArg (fun f => SSet.π₀.mk (f.app (op ⦋0⦌) x)) hc.symm

end ComparisonTheorems.TCPresentation
