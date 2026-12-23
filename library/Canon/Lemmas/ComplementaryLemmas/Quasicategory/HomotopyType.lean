import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.HomotopyType
import Canon.Lemmas.InfinityCat.HomotopicEdges
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence
import Canon.Lemmas.InfinityCat.SpacesInvertible

/-!
# Morphisms of homotopy types are homotopy classes of maps

For Kan complexes `K` and `L`, the morphisms from `K` to `L` in the homotopy category of the
∞-category of spaces are the maps `K ⟶ L` up to homotopy. The morphisms from the point to `L` are the
components of `L`.

## Main results

* `ComplementaryLemmas.exists_homotopyType_map_eq`: every morphism is the class of a map.
* `ComplementaryLemmas.homotopyType_map_eq_iff`: two maps have one class exactly when they are homotopic.
* `ComplementaryLemmas.homotopyType_map_pointMap_eq_iff`: two vertices have one class exactly when an edge
  joins them.
-/

universe w

open CategoryTheory Simplicial SimplicialCategory Opposite SSet MonoidalCategory
  CartesianMonoidalCategory

namespace ComplementaryLemmas

/-- The edge of the ∞-category of spaces given by a map of Kan complexes. -/
noncomputable abbrev spaceEdge {K L : kanComplexNerve.KanCat.{w}} (f : K ⟶ L) :
    Edge (X := kanComplexNerve.{w}) ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm K))
      ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm L)) :=
  (nerve.edgeMk f).map (CoherentNerve.ofNerve _)

theorem exists_mk₁_eq {C : Type*} [Category* C] {K L K' L' : C} (hK : K' = K) (hL : L' = L)
    (f : K' ⟶ L') : ∃ g : K ⟶ L, ComposableArrows.mk₁ g = ComposableArrows.mk₁ f := by
  subst hK hL
  exact ⟨f, rfl⟩

variable {K L : kanComplexNerve.KanCat.{w}}

/-- Every edge between Kan complexes is the edge of a map. -/
theorem exists_spaceEdge_eq (e : Edge (X := kanComplexNerve.{w})
    ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm K))
      ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm L))) : ∃ f : K ⟶ L, spaceEdge f = e := by
  let S : EnrichedFunctor SSet.{w} (SimplicialThickening (ULift.{w} (Fin 2)))
    kanComplexNerve.KanCat.{w} := e.edge
  have hK : S.obj ⟨⟨0⟩⟩ = K := congrArg (fun T : EnrichedFunctor SSet.{w}
    (SimplicialThickening (ULift.{w} (Fin 1))) kanComplexNerve.KanCat.{w} => T.obj ⟨⟨0⟩⟩) e.src_eq
  have hL : S.obj ⟨⟨1⟩⟩ = L := congrArg (fun T : EnrichedFunctor SSet.{w}
    (SimplicialThickening (ULift.{w} (Fin 1))) kanComplexNerve.KanCat.{w} => T.obj ⟨⟨0⟩⟩) e.tgt_eq
  obtain ⟨g, hg⟩ := exists_mk₁_eq hK hL ((CoherentNerve.underlying S).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{w} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))
  exact ⟨g, Edge.ext ((congrArg ((CoherentNerve.ofNerve _).app (op ⦋1⦌)) hg).trans
    (CoherentNerve.eq_ofOrderFunctor_mk₁ S).symm)⟩

/-- Every morphism of homotopy types is the class of a map of Kan complexes. -/
theorem exists_homotopyType_map_eq (m : homotopyType.obj K ⟶ homotopyType.obj L) :
    ∃ f : K ⟶ L, homotopyType.map f = m := by
  have := kanComplexNerve_isQuasicategory.{w}
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  obtain ⟨f, rfl⟩ := exists_spaceEdge_eq e
  exact ⟨f, rfl⟩

/-- Two maps of Kan complexes have one class exactly when they are homotopic. -/
theorem homotopyType_map_eq_iff (f g : K ⟶ L) :
    homotopyType.map f = homotopyType.map g ↔ Nonempty (SSet.Homotopy f.hom g.hom) := by
  have := kanComplexNerve_isQuasicategory.{w}
  have : KanComplex L.obj := L.property
  have hid : kanComplexNerve.{w}.σ 0 ((CoherentNerve.ofNerve kanComplexNerve.KanCat.{w}).app _
      (nerveEquiv.symm L)) =
      (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 L)) :=
    (SSet.σ_naturality_apply _ (0 : Fin 1) _).symm.trans
      (congrArg _ (nerve.σ_zero_nerveEquiv_symm _))
  refine (InfinityCat.nonempty_compStruct_id_iff (spaceEdge f) (spaceEdge g)).symm.trans ?_
  constructor
  · rintro ⟨t⟩
    obtain ⟨e, h₁, h₀⟩ := (CoherentNerve.exists_two_simplex_iff g f).1
      ⟨t.simplex, t.d₀.trans hid, t.d₁, t.d₂⟩
    have H := InfinityCat.nonempty_homotopy_of_edge e
    rw [h₁, h₀, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at H
    exact KanHomotopy.homotopy_symm H
  · intro H
    obtain ⟨H'⟩ := KanHomotopy.homotopy_symm H
    obtain ⟨e, h₁, h₀⟩ := InfinityCat.exists_sHomEdge_of_homotopy H'
    obtain ⟨S, s₀, s₁, s₂⟩ := (CoherentNerve.exists_two_simplex_iff g f).2 ⟨e, h₁, h₀⟩
    exact ⟨Edge.CompStruct.mk S s₂ (s₀.trans hid.symm) s₁⟩

/-- The point, as a Kan complex. -/
noncomputable abbrev pointKan : kanComplexNerve.KanCat.{w} :=
  ⟨Δ[0], kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩ |>.property⟩

/-- The map from the point given by a vertex. -/
noncomputable abbrev pointMap (x : L.obj _⦋0⦌) : pointKan ⟶ L :=
  ObjectProperty.homMk (yonedaEquiv.symm x)

/-- Two maps from the point are homotopic exactly when an edge joins their values. -/
theorem nonempty_homotopy_point_iff {Y : SSet.{w}} (x y : Y _⦋0⦌) :
    Nonempty (SSet.Homotopy (yonedaEquiv.symm x) (yonedaEquiv.symm y)) ↔ Nonempty (Edge x y) := by
  constructor
  · rintro ⟨H⟩
    have h (j : Fin 2) (ι : (Δ[0] : SSet.{w}) ⟶ Δ[0] ⊗ Δ[1])
        (hι : ι ≫ snd _ _ = stdSimplex.δ (n := 0) j) (z : Y _⦋0⦌)
        (hz : ι ≫ H.h = yonedaEquiv.symm z) :
        Y.δ j (yonedaEquiv (lift (const (yonedaEquiv (𝟙 Δ[0]))) (𝟙 Δ[1]) ≫ H.h)) = z := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply, ← hz, ← Category.assoc]
      congr 1
      exact CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [hι])
    exact ⟨Edge.mk _ (h 1 ι₀ KanHomotopy.const_zero_eq_δ_one x H.h₀)
      (h 0 ι₁ KanHomotopy.const_one_eq_δ_zero y H.h₁)⟩
  · rintro ⟨e⟩
    refine ⟨{ h := snd _ _ ≫ yonedaEquiv.symm e.edge
              h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
    · rw [ι₀_snd_assoc, KanHomotopy.const_zero_eq_δ_one, stdSimplex.δ_comp_yonedaEquiv_symm,
        e.src_eq]
      rfl
    · rw [ι₁_snd_assoc, KanHomotopy.const_one_eq_δ_zero, stdSimplex.δ_comp_yonedaEquiv_symm,
        e.tgt_eq]
      rfl
    · ext m ⟨⟨_, hx⟩, _⟩
      exact hx.elim

/-- Two vertices of a Kan complex have one class exactly when an edge joins them. -/
theorem homotopyType_map_pointMap_eq_iff (x y : L.obj _⦋0⦌) :
    homotopyType.map (pointMap x) = homotopyType.map (pointMap y) ↔ Nonempty (Edge x y) :=
  (homotopyType_map_eq_iff _ _).trans (nonempty_homotopy_point_iff x y)

/-- Every morphism from the point to a Kan complex is the class of a vertex. -/
theorem exists_homotopyType_map_pointMap_eq (m : homotopyType.obj pointKan ⟶ homotopyType.obj L) :
    ∃ x : L.obj _⦋0⦌, homotopyType.map (pointMap x) = m := by
  obtain ⟨f, rfl⟩ := exists_homotopyType_map_eq m
  exact ⟨yonedaEquiv f.hom, congrArg _ (ObjectProperty.hom_ext _ (yonedaEquiv.symm_apply_apply _))⟩

end ComplementaryLemmas
