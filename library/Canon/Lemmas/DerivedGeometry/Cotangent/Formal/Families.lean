import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Prism
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroTriangle
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Derivations of a map as rigid objects under a triangle

An object under the triangle `A ⟶ B ⟶ B` of a map `f` along the square-zero triangle is a pair
`(X, M)` with a diagram on the prism from `A ⟶ B ⟶ B` to `X ⟶ X ⊕ M ⟶ X`.  It is rigid when the
tetrahedron on the top row and the last vertex and the triangle on the first and last vertices
are degenerate; then `X` is `B`, and rigid families are exactly families of derivations of `f`.

## Main definitions and results

* `DerivedGeometry.Cotangent.prismFamily`, `DerivedGeometry.Cotangent.ofPrism`: a family under
  the triangle as a diagram on the prism.
* `DerivedGeometry.Cotangent.IsRigid`, with `exists_rigid_of_derivation` and
  `exists_derivation_of_rigid`: rigid families are families of derivations.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism

variable {k : Type u} [CommRing k]

/-- The map `A ⟶ B` of functors to spaces under a map of animated algebras. -/
def mapHom (f : (animatedAlgebraMaps k) _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⟶ algebraPresheaves k :=
  SSet.homOfVertex (((ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _ f)

/-- The triangle `A ⟶ B ⟶ B` of a map of animated algebras. -/
def topTriangle (f : (animatedAlgebraMaps k) _⦋0⦌) : (Δ[2] : SSet.{u + 1}) ⟶ algebraPresheaves k :=
  SSet.stdSimplex.σ 1 ≫ mapHom f

/-- The simplicial set of pairs under the triangle of a map along the square-zero triangle. -/
abbrev trianglesUnder (f : (animatedAlgebraMaps k) _⦋0⦌) : SSet.{u + 1} :=
  InfinityCat.underObjects (squareZeroTriangle k) (SSet.diagramVertex (topTriangle f))

variable {f : (animatedAlgebraMaps k) _⦋0⦌} {T T' : SSet.{u + 1}}

/-- The pair of a family under the triangle. -/
abbrev pairOf (e : T ⟶ trianglesUnder f) : T ⟶ animatedModules k :=
  e ≫ InfinityCat.underObjects.base _ _

/-- The reordering of the factors of a diagram on the prism. -/
def unshuffle (T : SSet.{u + 1}) : prism ⊗ T ⟶ (Δ[2] : SSet.{u + 1}) ⊗ (T ⊗ Δ[1]) :=
  lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _))

/-- The reordering of the factors of a homotopy of triangles. -/
def shuffle (T : SSet.{u + 1}) : (Δ[2] : SSet.{u + 1}) ⊗ (T ⊗ Δ[1]) ⟶ prism ⊗ T :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)

theorem shuffle_unshuffle (T : SSet.{u + 1}) : shuffle T ≫ unshuffle T = 𝟙 _ :=
  rfl

theorem unshuffle_shuffle (T : SSet.{u + 1}) : unshuffle T ≫ shuffle T = 𝟙 _ :=
  rfl

theorem unshuffle_natural (i : T' ⟶ T) :
    prism ◁ i ≫ unshuffle T = unshuffle T' ≫ (Δ[2] : SSet.{u + 1}) ◁ (i ▷ Δ[1]) :=
  rfl

theorem row_unshuffle (i : Fin 2) : row i ▷ T ≫ unshuffle T =
    (Δ[2] : SSet.{u + 1}) ◁ lift (𝟙 T) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) :=
  rfl

/-- The diagram on the prism of a family under the triangle. -/
def prismFamily (e : T ⟶ trianglesUnder f) : prism ⊗ T ⟶ algebraPresheaves k :=
  unshuffle T ≫ MonoidalClosed.uncurry (InfinityCat.underObjects.homotopy e)

/-- The diagram of a restricted family. -/
theorem prismFamily_comp (i : T' ⟶ T) (e : T ⟶ trianglesUnder f) :
    prismFamily (i ≫ e) = prism ◁ i ≫ prismFamily e := by
  rw [prismFamily, prismFamily, InfinityCat.underObjects.homotopy_comp, uncurry_natural_left,
    ← Category.assoc, ← unshuffle_natural, Category.assoc]

/-- A constant family of diagrams. -/
theorem uncurry_const {A X : SSet.{u + 1}} (v : ((ihom A).obj X) _⦋0⦌) :
    MonoidalClosed.uncurry (SSet.const v : T ⟶ (ihom A).obj X) = fst A T ≫ SSet.homOfVertex v := by
  have h : (SSet.const v : T ⟶ (ihom A).obj X) =
      SSet.stdSimplex.isTerminalObj₀.from T ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h, uncurry_natural_left, SSet.homOfVertex, ← Category.assoc (fst A T), comp_lift,
    Category.comp_id]
  congr 1

/-- The top row of the diagram of a family is the triangle of the map. -/
theorem row_zero_prismFamily (e : T ⟶ trianglesUnder f) :
    row 0 ▷ T ≫ prismFamily e = fst _ _ ≫ topTriangle f := by
  rw [prismFamily, ← Category.assoc, row_unshuffle, ← uncurry_natural_left]
  change MonoidalClosed.uncurry (SSet.ι₀ ≫ InfinityCat.underObjects.homotopy e) = _
  rw [(InfinityCat.underObjects.homotopy_ends _).1, uncurry_const, SSet.homOfVertex_diagramVertex_eq]

/-- The bottom row of the diagram of a family is the triangle of its pair. -/
theorem row_one_prismFamily (e : T ⟶ trianglesUnder f) :
    row 1 ▷ T ≫ prismFamily e = MonoidalClosed.uncurry (pairOf e ≫ squareZeroTriangle k) := by
  rw [prismFamily, ← Category.assoc, row_unshuffle, ← uncurry_natural_left]
  change MonoidalClosed.uncurry (SSet.ι₁ ≫ InfinityCat.underObjects.homotopy e) = _
  rw [(InfinityCat.underObjects.homotopy_ends _).2]

/-- The family of a pair and a diagram on the prism. -/
def ofPrism (m : T ⟶ animatedModules k) (G : prism ⊗ T ⟶ algebraPresheaves k)
    (h₀ : row 0 ▷ T ≫ G = fst _ _ ≫ topTriangle f)
    (h₁ : row 1 ▷ T ≫ G = MonoidalClosed.uncurry (m ≫ squareZeroTriangle k)) :
    T ⟶ trianglesUnder f :=
  InfinityCat.underObjects.mk m (MonoidalClosed.curry (shuffle T ≫ G))
    (uncurry_injective (by
      rw [uncurry_natural_left, uncurry_curry, uncurry_const, SSet.homOfVertex_diagramVertex_eq,
        ← h₀]
      rfl))
    (uncurry_injective (by
      rw [uncurry_natural_left, uncurry_curry, ← h₁]
      rfl))

theorem pairOf_ofPrism (m : T ⟶ animatedModules k) (G : prism ⊗ T ⟶ algebraPresheaves k)
    (h₀ : row 0 ▷ T ≫ G = fst _ _ ≫ topTriangle f)
    (h₁ : row 1 ▷ T ≫ G = MonoidalClosed.uncurry (m ≫ squareZeroTriangle k)) :
    pairOf (ofPrism m G h₀ h₁) = m :=
  InfinityCat.underObjects.mk_base _ _ _ _

theorem prismFamily_ofPrism (m : T ⟶ animatedModules k) (G : prism ⊗ T ⟶ algebraPresheaves k)
    (h₀ : row 0 ▷ T ≫ G = fst _ _ ≫ topTriangle f)
    (h₁ : row 1 ▷ T ≫ G = MonoidalClosed.uncurry (m ≫ squareZeroTriangle k)) :
    prismFamily (ofPrism m G h₀ h₁) = G := by
  rw [prismFamily, ofPrism, InfinityCat.underObjects.homotopy_mk, uncurry_curry,
    ← Category.assoc, unshuffle_shuffle, Category.id_comp]

/-- A family is determined by its pair and its diagram on the prism. -/
theorem trianglesUnder_ext {e e' : T ⟶ trianglesUnder f} (h : pairOf e = pairOf e')
    (h' : prismFamily e = prismFamily e') : e = e' := by
  refine InfinityCat.underObjects.hom_ext h (uncurry_injective ?_)
  have := congrArg (shuffle T ≫ ·) h'
  simpa only [prismFamily, ← Category.assoc, shuffle_unshuffle, Category.id_comp] using this

/-- A family under the triangle is rigid when the tetrahedron on the top row and the last vertex
and the triangle on the first and the last vertices are degenerate. -/
structure IsRigid (e : T ⟶ trianglesUnder f) : Prop where
  /-- The tetrahedron factors through the top row. -/
  top : topSimplex ▷ T ≫ prismFamily e = fst _ _ ≫ SSet.stdSimplex.σ 2 ≫ topTriangle f
  /-- The triangle is the triangle of the map. -/
  side : Prism.side ▷ T ≫ prismFamily e = fst _ _ ≫ topTriangle f

/-- Restrictions of rigid families are rigid. -/
theorem IsRigid.comp {e : T ⟶ trianglesUnder f} (he : IsRigid e) (i : T' ⟶ T) :
    IsRigid (i ≫ e) where
  top := by
    rw [prismFamily_comp, ← whisker_exchange_assoc, he.top, whiskerLeft_fst_assoc]
  side := by
    rw [prismFamily_comp, ← whisker_exchange_assoc, he.side, whiskerLeft_fst_assoc]

/-- The inclusion of the derivations of `f` among the data of a derivation. -/
abbrev fibreι (f : (animatedAlgebraMaps k) _⦋0⦌) :
    (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1}) ⟶ derivationData k :=
  (InfinityCat.fibre (derivations.toMap k) f).ι ≫ (derivations k).ι

/-- The pair of a family of derivations. -/
abbrev fibrePair (g : T ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1})) :
    T ⟶ animatedModules k :=
  g ≫ fibreι f ≫ derivationData.pair k

/-- The diagram of a family of derivations. -/
abbrev fibreDiagram (g : T ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1})) :
    nerve (ULift.{u + 1} DerivationShape) ⊗ T ⟶ algebraPresheaves k :=
  MonoidalClosed.uncurry (g ≫ fibreι f ≫ derivationData.diagram k)

/-- A map into an equalizer equalizes. -/
theorem comp_equalizer {X Y : SSet.{u + 1}} {a b : X ⟶ Y} (g : T ⟶ X)
    (hg : SSet.Subcomplex.range g ≤ equalizerSubcomplex a b) : g ≫ a = g ≫ b :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => hg d ⟨t, rfl⟩)

/-- A map that equalizes lands in the equalizer. -/
theorem range_le_equalizer {X Y : SSet.{u + 1}} {a b : X ⟶ Y} (g : T ⟶ X) (h : g ≫ a = g ≫ b) :
    SSet.Subcomplex.range g ≤ equalizerSubcomplex a b := by
  rintro d _ ⟨t, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) t

/-- The degenerate triangle of a constant family of maps. -/
theorem uncurry_const_pre :
    MonoidalClosed.uncurry ((SSet.const f : T ⟶ animatedAlgebraMaps k) ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k) ≫
          (pre (SSet.stdSimplex.σ 1)).app _) = fst _ _ ≫ topTriangle f := by
  rw [← Category.assoc, SSet.const_comp, uncurry_pre_app, uncurry_const, ← Category.assoc,
    whiskerRight_fst, Category.assoc, topTriangle, mapHom]

/-- The last vertex of the triangle of the map is the target. -/
theorem topTriangle_app_two :
    (topTriangle f).app _ (SSet.stdSimplex.obj₀Equiv.symm 2) =
      (SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _
        (((ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _ f) := by
  rw [SSet.evalAt_app_eq_homOfVertex_app]
  change (mapHom f).app _ _ = _
  rw [mapHom]
  congr 1

/-- A family of derivations is a rigid family under the triangle. -/
theorem exists_rigid_of_derivation
    (g : T ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1})) :
    ∃ e : T ⟶ trianglesUnder f, IsRigid e ∧ pairOf e = fibrePair g ∧
      prismFamily e = collapse ▷ T ≫ fibreDiagram g := by
  have hmap : g ≫ fibreι f ≫ fst _ _ = SSet.const f := by
    have h : (InfinityCat.fibre (derivations.toMap k) f).ι ≫ (derivations k).ι ≫ fst _ _ =
        SSet.const f := InfinityCat.fibre_ι_comp (derivations.toMap k) f
    rw [fibreι, Category.assoc, h, SSet.comp_const]
  have hrange : SSet.Subcomplex.range (g ≫ fibreι f) ≤ derivations k := by
    rintro d _ ⟨t, rfl⟩
    exact (g.app d t).1.2
  obtain ⟨⟨-, h₂, h₃, h₄⟩⟩ : PLift ((SSet.Subcomplex.range (g ≫ fibreι f) ≤ equalizerSubcomplex _ _) ∧
      (SSet.Subcomplex.range (g ≫ fibreι f) ≤ equalizerSubcomplex _ _) ∧
      (SSet.Subcomplex.range (g ≫ fibreι f) ≤ equalizerSubcomplex _ _) ∧
      (SSet.Subcomplex.range (g ≫ fibreι f) ≤ equalizerSubcomplex _ _)) :=
    ⟨hrange.trans inf_le_left, hrange.trans (inf_le_right.trans inf_le_left),
      hrange.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)),
      hrange.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))⟩
  have e₂ := comp_equalizer _ h₂
  have e₃ := comp_equalizer _ h₃
  have e₄ := comp_equalizer _ h₄
  simp only [derivationData.map, Category.assoc] at hmap e₂ e₃ e₄
  rw [reassoc_of% hmap] at e₂ e₃
  have e₂' : DerivationShape.sourceTriangle ▷ T ≫ fibreDiagram g = fst _ _ ≫ topTriangle f := by
    rw [fibreDiagram, ← uncurry_pre_app, ← uncurry_const_pre]
    congr 1
  have e₃' : DerivationShape.algebraTriangle ▷ T ≫ fibreDiagram g = fst _ _ ≫ topTriangle f := by
    rw [fibreDiagram, ← uncurry_pre_app, ← uncurry_const_pre]
    congr 1
  have e₄' : DerivationShape.extensionTriangle ▷ T ≫ fibreDiagram g =
      MonoidalClosed.uncurry (fibrePair g ≫ squareZeroTriangle k) := by
    rw [fibreDiagram, ← uncurry_pre_app]
    congr 1
  refine ⟨ofPrism (fibrePair g) (collapse ▷ T ≫ fibreDiagram g) ?_ ?_,
    ⟨?_, ?_⟩, pairOf_ofPrism _ _ _ _, prismFamily_ofPrism _ _ _ _⟩
  · rw [← comp_whiskerRight_assoc, row_zero_collapse]
    exact e₂'
  · rw [← comp_whiskerRight_assoc, row_one_collapse]
    exact e₄'
  · rw [prismFamily_ofPrism, ← comp_whiskerRight_assoc, topSimplex_collapse,
      comp_whiskerRight_assoc]
    refine (congrArg (_ ≫ ·) e₂').trans ?_
    rw [whiskerRight_fst_assoc]
  · rw [prismFamily_ofPrism, ← comp_whiskerRight_assoc, side_collapse]
    exact e₃'

/-- The long edge of the square-zero triangle of a family sits at the algebra. -/
theorem uncurry_triangle_two (m : T ⟶ animatedModules k) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (2 : Fin 3))) (𝟙 T) ≫
        MonoidalClosed.uncurry (m ≫ squareZeroTriangle k) =
      m ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k := by
  rw [← InfinityCat.comp_evalAt, Category.assoc, squareZeroTriangle_vertex]
  congr 1

/-- The face opposite to `2` is a section of the degeneracy at `2`. -/
theorem δ_two_σ_two : SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.σ (2 : Fin 3) =
    𝟙 (Δ[2] : SSet.{u + 1}) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have key : ∀ a : Fin 3, Fin.predAbove (2 : Fin 3) (Fin.succAbove 2 a) = a := by decide
  exact key _

/-- A rigid family under the triangle is a family of derivations. -/
theorem exists_derivation_of_rigid (e : T ⟶ trianglesUnder f) (he : IsRigid e) :
    ∃ g : T ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1}),
      fibrePair g = pairOf e ∧ fibreDiagram g = expand ▷ T ≫ prismFamily e := by
  let D : T ⟶ (ihom (nerve (ULift.{u + 1} DerivationShape))).obj (algebraPresheaves k) :=
    MonoidalClosed.curry (expand ▷ T ≫ prismFamily e)
  let h : T ⟶ derivationData k := lift (SSet.const f) (lift (pairOf e) D)
  have hD : h ≫ derivationData.diagram k = D := by simp [h, derivationData.diagram]
  have hP : h ≫ derivationData.pair k = pairOf e := by simp [h, derivationData.pair]
  have hM : h ≫ derivationData.map k = (SSet.const f : T ⟶ animatedAlgebraMaps k) ≫
      (ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k) := by
    rw [derivationData.map, lift_fst_assoc]
  have hh : SSet.Subcomplex.range h ≤ derivations k := by
    refine le_inf (range_le_equalizer _ ?_) (le_inf (range_le_equalizer _ (uncurry_injective ?_))
      (le_inf (range_le_equalizer _ (uncurry_injective ?_))
        (range_le_equalizer _ (uncurry_injective ?_))))
    · rw [reassoc_of% hP, reassoc_of% hM, ← Category.assoc (SSet.const f), SSet.const_comp,
        SSet.const_comp, ← Category.assoc]
      change pairOf e ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k = _
      refine Eq.trans ?_ (congrArg SSet.const (topTriangle_app_two (f := f)))
      rw [← uncurry_triangle_two, ← row_one_prismFamily]
      have h := congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (3 : Fin 4))) (𝟙 T) ≫ ·)
        he.top
      simp only [lift_whiskerRight_assoc, lift_fst_assoc, SSet.const_comp] at h ⊢
      exact h
    · rw [reassoc_of% hD, reassoc_of% hM, uncurry_const_pre, uncurry_pre_app, uncurry_curry,
        ← comp_whiskerRight_assoc, sourceTriangle_expand, comp_whiskerRight_assoc, he.top,
        whiskerRight_fst_assoc, reassoc_of% δ_two_σ_two]
    · rw [reassoc_of% hD, reassoc_of% hM, uncurry_const_pre, uncurry_pre_app, uncurry_curry,
        ← comp_whiskerRight_assoc, algebraTriangle_expand, he.side]
    · rw [reassoc_of% hD, reassoc_of% hP, uncurry_pre_app, uncurry_curry,
        ← comp_whiskerRight_assoc, extensionTriangle_expand, row_one_prismFamily]
      simp only [pairOf, Category.assoc]
  let h' : T ⟶ (derivations k : SSet.{u + 1}) := SSet.Subcomplex.lift h hh
  have hh' : h' ≫ derivations.toMap k = SSet.const f := by
    rw [derivations.toMap, SSet.Subcomplex.lift_ι_assoc, lift_fst]
  have hf : SSet.Subcomplex.range h' ≤ InfinityCat.fibre (derivations.toMap k) f := by
    rintro d _ ⟨t, rfl⟩
    change (derivations.toMap k).app d (h'.app d t) ∈ (SSet.Subcomplex.ofSimplex f).obj d
    rw [show (derivations.toMap k).app d (h'.app d t) = _ from
      ConcreteCategory.congr_hom (NatTrans.congr_app hh' d) t]
    exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩
  refine ⟨SSet.Subcomplex.lift h' hf, ?_, ?_⟩
  · simp only [fibrePair, fibreι, Category.assoc, SSet.Subcomplex.lift_ι_assoc, h']
    exact hP
  · simp only [fibreDiagram, fibreι, Category.assoc, SSet.Subcomplex.lift_ι_assoc, h']
    rw [hD, uncurry_curry]

/-- A family of derivations is determined by its pair and its diagram. -/
theorem derivation_ext {g g' : T ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1})}
    (h : fibrePair g = fibrePair g') (h' : fibreDiagram g = fibreDiagram g') : g = g' := by
  have h'' := uncurry_injective h'
  rw [← cancel_mono (fibreι f)]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · have e : (InfinityCat.fibre (derivations.toMap k) f).ι ≫ (derivations k).ι ≫ fst _ _ =
        SSet.const f := InfinityCat.fibre_ι_comp (derivations.toMap k) f
    simp only [fibreι, Category.assoc, e, SSet.comp_const]
  · simpa only [fibrePair, derivationData.pair, Category.assoc] using h
  · simpa only [derivationData.diagram, Category.assoc] using h''

end DerivedGeometry.Cotangent
