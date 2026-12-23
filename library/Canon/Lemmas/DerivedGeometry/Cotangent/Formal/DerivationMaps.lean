import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Deform
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.DerivationArrows
import Canon.Lemmas.InfinityCat.InitialOverEdge

/-!
# Maps of derivations over squares

Out of a cotangent complex there is a map of derivations over every square: the universal
property gives an arrow into square-zero triangles over the square, which becomes rigid without
moving its ends, and rigid families are families of derivations.

## Main results

* `DerivedGeometry.Cotangent.exists_derivationFamily`: rigid diagrams are derivations.
* `DerivedGeometry.Cotangent.exists_isMapOver`: maps over squares exist.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {T T' : SSet.{u + 1}}

/-- A family of arrows of triangles as a family of diagrams on the prism. -/
def prismOfArrows (H : T ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj
    ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k))) :
    T ⟶ (ihom prism).obj (algebraPresheaves k) :=
  curry ((α_ _ _ _).hom ≫ uncurry (uncurry H))

theorem comp_prismOfArrows (i : T' ⟶ T) (H : T ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj
    ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k))) :
    prismOfArrows (i ≫ H) = i ≫ prismOfArrows H := by
  rw [prismOfArrows, prismOfArrows, ← curry_natural_left, uncurry_natural_left,
    uncurry_natural_left, associator_naturality_right_assoc]

/-- The rows of the diagrams of arrows are their ends. -/
theorem prismOfArrows_pre_row (H : T ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj
    ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k))) (i : Fin 2) :
    prismOfArrows H ≫ (pre (row i)).app _ =
      H ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) := by
  refine uncurry_injective ?_
  rw [uncurry_pre_app, prismOfArrows, uncurry_curry, InfinityCat.comp_evalAt, uncurry_natural_left]
  rfl

/-- The diagram of the arrows of a diagram. -/
theorem prismOfArrows_arrowsOfPrism (G : prism ⊗ T ⟶ algebraPresheaves k) :
    prismOfArrows (arrowsOfPrism G) = curry G := by
  rw [prismOfArrows, arrowsOfPrism, uncurry_curry, uncurry_curry, Iso.hom_inv_id_assoc]

variable (k) in
/-- Derivations are rigid: the tetrahedron and the side are those of their maps. -/
theorem derivationPrism_rigid :
    curry (derivationPrism k) ≫ (pre topSimplex).app _ =
        derivations.toMap k ≫ mapTriangle k ≫ (pre (SSet.stdSimplex.σ 2)).app _ ∧
      curry (derivationPrism k) ≫ (pre Prism.side).app _ =
        derivations.toMap k ≫ mapTriangle k := by
  have h₂ := comp_equalizer (T := (derivations k : SSet.{u + 1})) (derivations k).ι
    ((Subfunctor.range_ι _).le.trans (inf_le_right.trans inf_le_left))
  have h₃ := comp_equalizer (T := (derivations k : SSet.{u + 1})) (derivations k).ι
    ((Subfunctor.range_ι _).le.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
  simp only [derivationPrism, curry_pre_app, ← comp_whiskerRight_assoc, topSimplex_collapse,
    side_collapse]
  simp only [← uncurry_pre_app, curry_uncurry, Category.assoc]
  refine ⟨?_, h₃.trans rfl⟩
  rw [pre_map, NatTrans.comp_app]
  exact ((congrArg (· ≫ (pre (SSet.stdSimplex.σ 2)).app _) h₂).trans rfl)

/-- Families of derivations are determined by their maps, pairs and diagrams. -/
theorem derivations_ext {g g' : T ⟶ (derivations k : SSet.{u + 1})}
    (h : g ≫ derivations.toMap k = g' ≫ derivations.toMap k)
    (h' : g ≫ derivations.toPair k = g' ≫ derivations.toPair k)
    (h'' : g ≫ (derivations k).ι ≫ derivationData.diagram k =
      g' ≫ (derivations k).ι ≫ derivationData.diagram k) : g = g' := by
  rw [← cancel_mono (derivations k).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simpa only [derivations.toMap, Category.assoc] using h
  · simpa only [derivations.toPair, derivationData.pair, Category.assoc] using h'
  · simpa only [derivationData.diagram, Category.assoc] using h''

/-- **Rigid diagrams are derivations.** -/
theorem exists_derivationFamily (F : T ⟶ animatedAlgebraMaps k) (m : T ⟶ animatedModules k)
    (h : T ⟶ (ihom prism).obj (algebraPresheaves k))
    (hrow : h ≫ (pre (row 1)).app _ = m ≫ squareZeroTriangle k)
    (htop : h ≫ (pre topSimplex).app _ =
      F ≫ mapTriangle k ≫ (pre (SSet.stdSimplex.σ 2)).app _)
    (hside : h ≫ (pre Prism.side).app _ = F ≫ mapTriangle k) :
    ∃ g : T ⟶ (derivations k : SSet.{u + 1}),
      g ≫ derivations.toMap k = F ∧ g ≫ derivations.toPair k = m ∧
        g ≫ (derivations k).ι ≫ derivationData.diagram k = h ≫ (pre expand).app _ := by
  let data : T ⟶ derivationData k := lift F (lift m (h ≫ (pre expand).app _))
  have hM : data ≫ derivationData.map k =
      F ≫ (ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k) := by
    rw [derivationData.map, lift_fst_assoc]
  have hD : data ≫ derivationData.diagram k = h ≫ (pre expand).app _ := by
    simp [data, derivationData.diagram]
  have hP : data ≫ derivationData.pair k = m := by simp [data, derivationData.pair]
  have hdata : SSet.Subcomplex.range data ≤ derivations k := by
    refine le_inf (range_le_equalizer _ ?_) (le_inf (range_le_equalizer _ ?_)
      (le_inf (range_le_equalizer _ ?_) (range_le_equalizer _ ?_)))
    · have e := congrArg (· ≫ SSet.evalAt (algebraPresheaves k)
        (SSet.stdSimplex.obj₀Equiv.symm (2 : Fin 3))) hside
      simp only [Category.assoc, mapTriangle, SSet.pre_app_comp_evalAt] at e
      have e₁ : Prism.side.app _ (SSet.stdSimplex.obj₀Equiv.symm (2 : Fin 3)) =
          (row.{u + 1} 1).app _ (SSet.stdSimplex.obj₀Equiv.symm 2) :=
        Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)
      have e₂ : (SSet.stdSimplex.σ (1 : Fin 2) : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1]).app _
          (SSet.stdSimplex.obj₀Equiv.symm 2) = SSet.stdSimplex.obj₀Equiv.symm 1 :=
        SSet.stdSimplex.ext _ _ fun _ => rfl
      rw [e₁, e₂, ← SSet.pre_app_comp_evalAt, reassoc_of% hrow, squareZeroTriangle_vertex] at e
      rw [reassoc_of% hP, reassoc_of% hM]
      exact e
    · rw [reassoc_of% hD, reassoc_of% hM, ← NatTrans.comp_app, ← pre_map,
        sourceTriangle_expand, pre_map, NatTrans.comp_app, reassoc_of% htop,
        ← NatTrans.comp_app, ← pre_map, δ_two_σ_two, pre_id, NatTrans.id_app, Category.comp_id]
      rfl
    · rw [reassoc_of% hD, reassoc_of% hM, ← NatTrans.comp_app, ← pre_map,
        algebraTriangle_expand, hside]
      rfl
    · rw [reassoc_of% hD, reassoc_of% hP, ← NatTrans.comp_app, ← pre_map,
        extensionTriangle_expand, hrow]
  refine ⟨SSet.Subcomplex.lift data hdata, ?_, ?_, ?_⟩
  · rw [derivations.toMap, SSet.Subcomplex.lift_ι_assoc, lift_fst]
  · rw [derivations.toPair, SSet.Subcomplex.lift_ι_assoc, hP]
  · rw [SSet.Subcomplex.lift_ι_assoc, hD]

/-- **Maps of derivations over squares.**  Out of a cotangent complex there is a map over every
square. -/
theorem exists_isMapOver
    (hu : ∀ U, ∃ x : (underObjects (squareZeroTriangle k) U) _⦋0⦌, IsStronglyInitial x)
    (s : (animatedAlgebraMaps k) _⦋1⦌)
    (d : (derivationsOf ((animatedAlgebraMaps k).δ 1 s)) _⦋0⦌)
    (d' : (derivationsOf ((animatedAlgebraMaps k).δ 0 s)) _⦋0⦌)
    (hd : IsCotangentComplex _ d) : ∃ e, derivations.IsMapOver s d d' e := by
  have hmap : ∀ {f : (animatedAlgebraMaps k) _⦋0⦌} (d : (derivationsOf f) _⦋0⦌),
      (derivations.toMap k).app _ d.1 = f := fun d =>
    (InfinityCat.vertex_mem_fibre_iff _ _ _).1 d.2
  have hbase : ∀ {f : (animatedAlgebraMaps k) _⦋0⦌} (d : (derivationsOf f) _⦋0⦌),
      (arrowsBase k).app _ ((derivationArrows k).app _ d.1) = (mapTriangle k).app _ f := fun d => by
    rw [← NatTrans.comp_app_apply, derivationArrows_base, NatTrans.comp_app_apply, hmap d]
  -- the arrow over the square
  obtain ⟨E, hE⟩ := (isInitialOver_derivationArrows hu hd).exists_edge
    (z' := (derivationArrows k).app _ d'.1)
    (SSet.Edge.mk ((mapTriangle k).app _ s)
      (by rw [hbase d, SSet.δ_naturality_apply]) (by rw [hbase d', SSet.δ_naturality_apply]))
  let F : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebraMaps k := SSet.yonedaEquiv.symm s
  let ε : (Δ[1] : SSet.{u + 1}) ⟶ triangleArrows k := SSet.yonedaEquiv.symm E.edge
  have hεF : ε ≫ arrowsBase k = F ≫ mapTriangle k := by
    rw [SSet.yonedaEquiv_symm_comp, hE, SSet.yonedaEquiv_symm_comp]
    rfl
  -- its ends are derivations
  obtain ⟨p, hp₀, hp₁⟩ := exists_boundary_one (X := (derivations k : SSet.{u + 1})) d.1 d'.1
  have hends : p ≫ derivationArrows k = ∂Δ[1].ι ≫ ε ∧
      p ≫ derivations.toMap k = ∂Δ[1].ι ≫ F := by
    constructor <;> refine ((boundary_ι_comp_eq_iff _ _).2 fun i => ?_).symm <;>
      rw [Equiv.apply_symm_apply, yonedaEquiv_zero, NatTrans.comp_app_apply,
        boundary_ι_app_vertex, NatTrans.comp_app_apply] <;>
      fin_cases i
    · exact E.tgt_eq.trans (congrArg ((derivationArrows k).app _) hp₁).symm
    · exact E.src_eq.trans (congrArg ((derivationArrows k).app _) hp₀).symm
    · exact ((congrArg ((derivations.toMap k).app _) hp₁).trans (hmap d')).symm
    · exact ((congrArg ((derivations.toMap k).app _) hp₀).trans (hmap d)).symm
  -- make it rigid
  let h := prismOfArrows (ε ≫ pullback.snd _ _)
  let m := ε ≫ pullback.fst _ _
  have hph : p ≫ curry (derivationPrism k) = ∂Δ[1].ι ≫ h := by
    rw [← prismOfArrows_arrowsOfPrism, ← comp_prismOfArrows, ← comp_prismOfArrows]
    refine congrArg prismOfArrows ?_
    refine Eq.trans ?_ ((congrArg (· ≫ pullback.snd _ _) hends.1).trans (Category.assoc _ _ _))
    exact (congrArg (p ≫ ·) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm
  have h₀ : h ≫ (pre (row 0)).app _ = F ≫ mapTriangle k := by
    rw [prismOfArrows_pre_row, Category.assoc]
    exact hεF
  have h₁ : h ≫ (pre (row 1)).app _ = m ≫ squareZeroTriangle k := by
    rw [prismOfArrows_pre_row, Category.assoc, Category.assoc, pullback.condition]
    rfl
  obtain ⟨m', D', hr₁, hr₃, hr₂, hm, hD⟩ := exists_rigid_diagram_extension (S := ∂Δ[1]) m
    (flipHom h) (flipHom (F ≫ mapTriangle k))
    (by rw [← flipHom_comp_pre, h₀]) (by rw [← flipHom_comp_pre, h₁])
    ⟨_, by
      rw [← flipHom_comp_pre, Category.assoc, mapTriangle, Category.assoc,
        ← NatTrans.comp_app, ← pre_map, δ_zero_σ_one, ← Category.assoc, flipHom_comp_pre,
        SSet.const_comp]⟩
    (fun v => by rw [SSet.boundary_obj_eq_univ 0 1]; trivial)
    (by
      rw [← comp_flipHom, ← hph, ← flipHom_comp_pre, ← flipHom_comp_pre, ← comp_flipHom]
      refine congrArg flipHom ?_
      rw [Category.assoc, (derivationPrism_rigid k).1, reassoc_of% hends.2]
      simp only [Category.assoc])
    (by
      rw [← comp_flipHom, ← hph, ← flipHom_comp_pre, ← comp_flipHom]
      refine congrArg flipHom ?_
      rw [Category.assoc, (derivationPrism_rigid k).2, reassoc_of% hends.2])
  obtain ⟨g, hgF, hgm, hgD⟩ := exists_derivationFamily F m' (flipHom D')
    (by rw [← comp_flipHom, hr₁, flipHom_flipHom])
    (by rw [← comp_flipHom, hr₃, comp_flipHom, flipHom_flipHom]; simp only [Category.assoc])
    (by rw [← comp_flipHom, hr₂, flipHom_flipHom])
  have hgp : ∂Δ[1].ι ≫ g = p := by
    refine derivations_ext ?_ ?_ ?_
    · rw [Category.assoc, hgF, hends.2]
    · rw [Category.assoc, hgm, hm, ← derivationArrows_fst, reassoc_of% hends.1]
    · rw [Category.assoc, hgD, ← Category.assoc, ← flipHom_comp_pre, hD, flipHom_comp_pre,
        flipHom_flipHom, ← hph, Category.assoc, derivationPrism, curry_pre_app,
        ← comp_whiskerRight_assoc, expand_collapse, id_whiskerRight, Category.id_comp,
        curry_uncurry]
  refine ⟨SSet.yonedaEquiv g, ?_, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hgF]
    exact Equiv.apply_symm_apply _ _
  · rw [δ_one_yonedaEquiv, ← hp₀, ← hgp]
    rfl
  · rw [δ_zero_yonedaEquiv, ← hp₁, ← hgp]
    rfl

end DerivedGeometry.Cotangent
