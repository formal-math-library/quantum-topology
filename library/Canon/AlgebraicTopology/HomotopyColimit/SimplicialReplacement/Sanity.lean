import Canon.AlgebraicTopology.HomotopyColimit.SimplicialReplacement
import Canon.AlgebraicTopology.HomotopyColimit.HomologyOfCategories
import Canon.AlgebraicTopology.HomotopyColimit.Pushout
import Mathlib.Topology.Category.TopCat.EpiMono

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SimplicialReplacementSanity

variable {I : Type u} [SmallCategory I] (D : I ⥤ TopCat.{u})

/-- The summand family of `srep(D)ₙ`: `D(iₙ)` over chains `i₀ ← ⋯ ← iₙ`. -/
abbrev srepFam (n : ℕ) : ComposableArrows Iᵒᵖ n → TopCat.{u} :=
  fun σ => D.obj (σ.obj (Fin.last n)).unop

/-- The summand family of `srep'(D)ₙ`: `D(i₀)` over chains `i₀ → ⋯ → iₙ`. -/
abbrev srep'Fam (n : ℕ) : ComposableArrows I n → TopCat.{u} :=
  fun σ => D.obj (σ.obj 0)

/-- The bifunctor `([m], [n]) ↦ X_m × Δⁿ` whose coend is `|X|`. -/
noncomputable abbrev realizationDiagram (X : SimplicialObject TopCat.{u}) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u} :=
  (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X

/-- Moving a summand inclusion along an equality of indices. -/
lemma comp_ι_congr {J : Type u} (F : J → TopCat.{u}) {A : TopCat.{u}} {j j' : J}
    (h : j = j') (g : A ⟶ F j) (g' : A ⟶ F j') (hg : g ≫ eqToHom (congrArg F h) = g') :
    g ≫ Sigma.ι F j = g' ≫ Sigma.ι F j' := by
  subst h; simp at hg; simp [hg]

/-- Test (Dugger §4): on the summand `D(b)` of the chain `[a ← b]`, the face `d₀` (covering up
`a`) is the identity onto the summand of `[b]`. Catches a face numbering reversed (`d₀` applying
`D`, as in the alternative replacement) and summands `D(i₀)` instead of `D(iₙ)`.
Catalogue: ht-con-simplicial-replacement-of-a-diagram. -/
@[reassoc]
theorem topSimplicialReplacement_δ_zero {a b : I} (f : b ⟶ a) :
    Sigma.ι (srepFam D 1) (ComposableArrows.mk₁ f.op) ≫ D.topSimplicialReplacement.δ 0 =
      Sigma.ι (srepFam D 0) (ComposableArrows.mk₀ (op b)) := by
  simp [SimplicialObject.δ, Functor.topSimplicialReplacement, SimplicialObject.twoSidedBar]
  erw [Sigma.ι_desc]
  refine (comp_ι_congr _ (j' := ComposableArrows.mk₀ (op b)) ?_ _ (𝟙 _) ?_).trans
    (Category.id_comp _)
  · exact ComposableArrows.ext₀ rfl
  · exact (Category.comp_id _).trans (D.map_id b)

/-- Test (Dugger §4): on the summand `D(b)` of `[a ← b]`, the last face `d₁` applies
`D(b → a)` onto the summand of `[a]`. Catches a reversed face numbering, the identity in place of
`D(σ)`, and `D` applied at the wrong end of the chain.
Catalogue: ht-con-simplicial-replacement-of-a-diagram. -/
@[reassoc]
theorem topSimplicialReplacement_δ_one {a b : I} (f : b ⟶ a) :
    Sigma.ι (srepFam D 1) (ComposableArrows.mk₁ f.op) ≫ D.topSimplicialReplacement.δ 1 =
      D.map f ≫ Sigma.ι (srepFam D 0) (ComposableArrows.mk₀ (op a)) := by
  simp [SimplicialObject.δ, Functor.topSimplicialReplacement, SimplicialObject.twoSidedBar]
  erw [Sigma.ι_desc]
  refine comp_ι_congr _ ?_ _ _ ?_
  · exact ComposableArrows.ext₀ rfl
  · exact Category.comp_id _

/-- Degenerate: over an empty index category every degree of `srep(D)` is empty. Catches a
carrier with a basepoint or a constant summand not indexed by chains of `I`.
Catalogue: ht-con-simplicial-replacement-of-a-diagram. -/
theorem topSimplicialReplacement_isEmpty [IsEmpty I] (n : SimplexCategoryᵒᵖ) :
    IsEmpty (D.topSimplicialReplacement.obj n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨σ, -⟩ := (TopCat.sigmaIsoSigma (srepFam D n.unop.len)).hom x
  exact isEmptyElim (σ.obj 0).unop

/-- Agreement (Dugger §4, §17.1): `srep(D)` is HomologyOfCategories'
`Functor.simplicialReplacement` at `C = TopCat` on the nose (objects by `rfl`, operators
summand-wise). Catches a divergence between the two definitions of Dugger's `srep(D)`.
Catalogue: ht-con-simplicial-replacement-of-a-diagram. -/
theorem topSimplicialReplacement_eq : D.topSimplicialReplacement = D.simplicialReplacement :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ θ => by
    erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    refine Sigma.hom_ext _ _ fun σ => ?_
    erw [Sigma.ι_comp_map']

/-- Agreement (Dugger (4.3), §2.5): the alternative replacement is Pushout's
`TopCat.simplicialReplacement` on the nose (objects by `rfl`, operators summand-wise). Catches a
divergence between the two definitions of the replacement over chains `i₀ → ⋯ → iₙ`.
Catalogue: ht-con-alternative-simplicial-replacement-indexed-by-chains-i0-i1-i. -/
theorem simplicialReplacement'_eq :
    D.simplicialReplacement' = TopCat.simplicialReplacement D :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ θ => by
    erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    refine Sigma.hom_ext _ _ fun σ => ?_
    erw [Limits.Sigma.ι_desc]

/-- Test (Dugger (4.3)): on the summand `D(a)` of `[a → b]`, `d₀` applies `D(a → b)` onto the
summand of `[b]`. Catches the face numbering of `srep(D)` (applying `D` at the last face).
Catalogue: ht-con-alternative-simplicial-replacement-indexed-by-chains-i0-i1-i. -/
theorem simplicialReplacement'_δ_zero {a b : I} (f : a ⟶ b) :
    Sigma.ι (srep'Fam D 1) (ComposableArrows.mk₁ f) ≫ D.simplicialReplacement'.δ 0 =
      D.map f ≫ Sigma.ι (srep'Fam D 0) (ComposableArrows.mk₀ b) := by
  simp [SimplicialObject.δ, Functor.simplicialReplacement', SimplicialObject.twoSidedBar]
  refine comp_ι_congr _ ?_ _ _ ?_
  · exact ComposableArrows.ext₀ rfl
  · exact Category.comp_id _

/-- Test (Dugger (4.3)): on the summand `D(a)` of `[a → b]`, `d₁` is the identity onto the
summand of `[a]`. Catches a reversed face numbering.
Catalogue: ht-con-alternative-simplicial-replacement-indexed-by-chains-i0-i1-i. -/
theorem simplicialReplacement'_δ_one {a b : I} (f : a ⟶ b) :
    Sigma.ι (srep'Fam D 1) (ComposableArrows.mk₁ f) ≫ D.simplicialReplacement'.δ 1 =
      Sigma.ι (srep'Fam D 0) (ComposableArrows.mk₀ a) := by
  simp [SimplicialObject.δ, Functor.simplicialReplacement', SimplicialObject.twoSidedBar]
  refine (comp_ι_congr _ (j' := ComposableArrows.mk₀ a) ?_ _ (𝟙 _) ?_).trans
    (Category.id_comp _)
  · exact ComposableArrows.ext₀ rfl
  · exact (Category.comp_id _).trans (D.map_id a)

/-- Degenerate: over an empty index category every degree of `srep'(D)` is empty.
Catalogue: ht-con-alternative-simplicial-replacement-indexed-by-chains-i0-i1-i. -/
theorem simplicialReplacement'_isEmpty [IsEmpty I] (n : SimplexCategoryᵒᵖ) :
    IsEmpty (D.simplicialReplacement'.obj n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨σ, -⟩ := (TopCat.sigmaIsoSigma (srep'Fam D n.unop.len)).hom x
  exact isEmptyElim (σ.obj 0)

/-- Test in degree `0`: on `X₀ × Δ⁰` the map `|X| → coeq(X₁ ⇒ X₀)` is the projection followed
by the quotient map. Catches a map not collapsing `Δ⁰` or not landing through `coequalizer.π`.
Catalogue: ht-con-natural-map-from-the-geometric-realization-of-a-simplicial-s. -/
theorem realizationToCoequalizer_zero (X : SimplicialObject TopCat.{u}) :
    coend.ι (realizationDiagram X) ⦋0⦌ ≫ X.realizationToCoequalizer =
      SemiCartesianMonoidalCategory.fst (X.obj (op ⦋0⦌)) (SimplexCategory.toTop.obj ⦋0⦌) ≫
        coequalizer.π (X.δ (n := 0) 0) (X.δ 1) := by
  erw [coend.ι_desc]
  rw [SimplexCategory.const_eq_id, op_id, X.map_id]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- Naturality in `X`: `|g| ≫ r_Y = r_X ≫ coeq(g)`, `coeq(g)` induced by `g₀`.
Catalogue: ht-con-natural-map-from-the-geometric-realization-of-a-simplicial-s. -/
@[reassoc]
theorem realizationToCoequalizer_natural {X Y : SimplicialObject TopCat.{u}} (g : X ⟶ Y) :
    SimplicialObject.geometricRealization.map g ≫ Y.realizationToCoequalizer =
      X.realizationToCoequalizer ≫ coequalizer.desc (g.app _ ≫ coequalizer.π (Y.δ 0) (Y.δ 1))
        (by rw [← Category.assoc, SimplicialObject.δ_naturality, Category.assoc,
              coequalizer.condition, ← Category.assoc, ← SimplicialObject.δ_naturality,
              Category.assoc]) := by
  unfold SimplicialObject.realizationToCoequalizer
  apply coend.hom_ext
  intro n
  simp [SimplicialObject.geometricRealization]
  erw [← Category.assoc, coend.ι_map, Category.assoc, coend.ι_desc, coend.ι_desc_assoc]
  simp [SimplexCategory.realizationBifunctor]

/-- Surjectivity: `|X| → coeq(X₁ ⇒ X₀)` is an epimorphism. Catches a map missing the points
of `X₀` (e.g. one through the nondegenerate part only, or to a basepoint).
Catalogue: ht-con-natural-map-from-the-geometric-realization-of-a-simplicial-s. -/
theorem realizationToCoequalizer_epi (X : SimplicialObject TopCat.{u}) :
    Epi X.realizationToCoequalizer := by
  rw [TopCat.epi_iff_surjective]
  intro y
  obtain ⟨x, rfl⟩ :=
    (TopCat.epi_iff_surjective (coequalizer.π (X.δ 0) (X.δ 1))).1 inferInstance y
  refine ⟨ConcreteCategory.hom (coend.ι ((SimplexCategory.realizationBifunctor
    (𝟭 SimplexCategory)).obj X) ⦋0⦌)
      (x, @Classical.arbitrary (SimplexCategory.toTop.{u}.obj ⦋0⦌) inferInstance), ?_⟩
  unfold SimplicialObject.realizationToCoequalizer
  erw [← ConcreteCategory.comp_apply, coend.ι_desc]
  have h : (⦋0⦌.const ⦋0⦌ 0) = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  simp only [h, op_id, X.map_id, Category.id_comp]
  rfl

/-- On the summand `D(iₙ)` of a `0`-chain, `coeq → colim D` is the colimit inclusion.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
@[reassoc]
theorem simplicialReplacementToColimit_ι (σ : ComposableArrows Iᵒᵖ 0) :
    Sigma.ι (srepFam D 0) σ ≫ coequalizer.π _ _ ≫ D.simplicialReplacementToColimit =
      colimit.ι D (σ.obj 0).unop := by
  simp [Functor.simplicialReplacementToColimit]
  erw [coequalizer.π_desc, Sigma.ι_desc]

/-- Characterisation (Dugger §4.10, `colim D = coeq(srep(D)₁ ⇒ srep(D)₀)`): the map
`coeq → colim D` is an isomorphism. Catches a wrong face pair in `srep(D)` (the coequalizer would
not identify `x ∈ D(b)` with `D(f) x`) and a map to the wrong summand of the colimit.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
theorem simplicialReplacementToColimit_isIso : IsIso D.simplicialReplacementToColimit := by
  let π := coequalizer.π (D.topSimplicialReplacement.δ (n := 0) 0)
    (D.topSimplicialReplacement.δ (n := 0) 1)
  let c : Cocone D :=
    { pt := coequalizer (D.topSimplicialReplacement.δ 0) (D.topSimplicialReplacement.δ 1)
      ι :=
        { app := fun i => Sigma.ι (srepFam D 0) (ComposableArrows.mk₀ (op i)) ≫ π
          naturality := fun i j f => by
            have e₁ := congrArg (· ≫ π) (topSimplicialReplacement_δ_one D f)
            have e₀ := congrArg (· ≫ π) (topSimplicialReplacement_δ_zero D f)
            have ec := coequalizer.condition (D.topSimplicialReplacement.δ (n := 0) 0)
              (D.topSimplicialReplacement.δ (n := 0) 1)
            exact ((Category.assoc _ _ _).symm.trans (e₁.symm.trans ((Category.assoc _ _ _).trans
              ((congrArg (Sigma.ι (srepFam D 1) (ComposableArrows.mk₁ f.op) ≫ ·) ec.symm).trans
                ((Category.assoc _ _ _).symm.trans e₀))))).trans (Category.comp_id _).symm } }
  refine ⟨⟨colimit.desc D c, ?_, ?_⟩⟩
  · refine coequalizer.hom_ext (Sigma.hom_ext (f := srepFam D 0) _ _ fun σ => ?_)
    obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective σ
    simp only [Category.comp_id]
    exact (simplicialReplacementToColimit_ι_assoc D _ _).trans (colimit.ι_desc c _)
  · refine colimit.hom_ext fun i => ?_
    rw [colimit.ι_desc_assoc, Category.comp_id]
    exact simplicialReplacementToColimit_ι D (ComposableArrows.mk₀ (op i))

/-- The point `x` of `D(i)` as the point of `|srep(D)|` given by the chain `[i]` of length zero. -/
noncomputable def zeroSimplex (i : I) :
    D.obj i ⟶ SimplicialObject.geometricRealization.obj D.topSimplicialReplacement :=
  Sigma.ι (srepFam D 0) (ComposableArrows.mk₀ (op i)) ≫
    CartesianMonoidalCategory.lift (𝟙 _) (TopCat.ofHom (ContinuousMap.const _
      (default : SimplexCategory.toTop.{u}.obj ⦋0⦌))) ≫
    coend.ι (realizationDiagram D.topSimplicialReplacement) ⦋0⦌

/-- The value on the chains of length zero (Dugger §4.10): `hocolim D → colim D` restricts on
`D(i)` to the structure map `D(i) → colim D`.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
theorem zeroSimplex_comp_hocolimToColimit (i : I) :
    zeroSimplex D i ≫ D.hocolimToColimit = colimit.ι D i := by
  have h1 : coend.ι (realizationDiagram D.topSimplicialReplacement) ⦋0⦌ ≫ D.hocolimToColimit =
      CartesianMonoidalCategory.fst _ _ ≫
        D.topSimplicialReplacement.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ≫
          coequalizer.π _ _ ≫ D.simplicialReplacementToColimit :=
    coend.ι_desc_assoc _ _ _ _
  dsimp only [zeroSimplex]
  erw [Category.assoc, Category.assoc, h1, CartesianMonoidalCategory.lift_fst_assoc,
    show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.Hom.ext_zero_left _ _,
    op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  exact simplicialReplacementToColimit_ι D (ComposableArrows.mk₀ (op i))

/-- The diagram of two separate points. -/
noncomputable def twoPoints : Discrete (ULift.{u} Bool) ⥤ TopCat.{u} :=
  Discrete.functor fun _ => TopCat.of PUnit.{u + 1}

/-- On the diagram of two separate points the two vertices of `hocolim` keep distinct images in
the colimit, the discrete space of two points.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
theorem hocolimToColimit_separates : ∃ p q,
    twoPoints.{u}.hocolimToColimit p ≠ twoPoints.{u}.hocolimToColimit q := by
  let c : Cocone twoPoints.{u} :=
    { pt := TopCat.of (ULift.{u} Bool)
      ι := Discrete.natTrans fun b => TopCat.ofHom (ContinuousMap.const _ b.as) }
  refine ⟨zeroSimplex twoPoints ⟨⟨true⟩⟩ PUnit.unit, zeroSimplex twoPoints ⟨⟨false⟩⟩ PUnit.unit,
    fun h => ?_⟩
  have e : ∀ i : Discrete (ULift.{u} Bool),
      twoPoints.{u}.hocolimToColimit (zeroSimplex twoPoints i PUnit.unit) =
        colimit.ι twoPoints i PUnit.unit :=
    fun i => ConcreteCategory.congr_hom (zeroSimplex_comp_hocolimToColimit twoPoints i) PUnit.unit
  have e' : ∀ i : Discrete (ULift.{u} Bool),
      colimit.desc twoPoints c (colimit.ι twoPoints i PUnit.unit) = i.as :=
    fun i => ConcreteCategory.congr_hom (colimit.ι_desc c i) PUnit.unit
  have h' := congrArg (colimit.desc twoPoints c) ((e _).symm.trans (h.trans (e _)))
  rw [e', e'] at h'
  exact Bool.noConfusion (congrArg ULift.down h')

/-- The segment over `x ∈ D(b)` of an arrow `f : b → a`: the points `(x, t)` of the summand of
the chain `[a ← b]`, for `t` in the standard `1`-simplex. -/
noncomputable def oneSimplex {a b : I} (f : b ⟶ a) (t : SimplexCategory.toTop.{u}.obj ⦋1⦌) :
    D.obj b ⟶ SimplicialObject.geometricRealization.obj D.topSimplicialReplacement :=
  Sigma.ι (srepFam D 1) (ComposableArrows.mk₁ f.op) ≫
    CartesianMonoidalCategory.lift (𝟙 _) (TopCat.ofHom (ContinuousMap.const _ t)) ≫
    coend.ι (realizationDiagram D.topSimplicialReplacement) ⦋1⦌

/-- The value on the chains of length one (Dugger §4.10): along the segment over `x ∈ D(b)` of an
arrow `b → a`, the map to the colimit is constantly the class of `x`, which is that of `D(f) x`.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
theorem oneSimplex_comp_hocolimToColimit {a b : I} (f : b ⟶ a)
    (t : SimplexCategory.toTop.{u}.obj ⦋1⦌) :
    oneSimplex D f t ≫ D.hocolimToColimit = colimit.ι D b ∧
      oneSimplex D f t ≫ D.hocolimToColimit = D.map f ≫ colimit.ι D a := by
  have key : oneSimplex D f t ≫ D.hocolimToColimit = D.map f ≫ colimit.ι D a := by
    have h1 : coend.ι (realizationDiagram D.topSimplicialReplacement) ⦋1⦌ ≫ D.hocolimToColimit =
        CartesianMonoidalCategory.fst _ _ ≫
          D.topSimplicialReplacement.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫
            coequalizer.π _ _ ≫ D.simplicialReplacementToColimit :=
      coend.ι_desc_assoc _ _ _ _
    have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 :=
      SimplexCategory.Hom.ext_zero_left _ _
    dsimp only [oneSimplex]
    erw [Category.assoc, Category.assoc, h1, CartesianMonoidalCategory.lift_fst_assoc, hc,
      Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans ((topSimplicialReplacement_δ_one_assoc D f _).trans ?_)
    exact congrArg (D.map f ≫ ·) (simplicialReplacementToColimit_ι D (ComposableArrows.mk₀ (op a)))
  exact ⟨key.trans (colimit.w D f), key⟩

/-- The span `∗ ← {false, true} → ∗`, with homotopy colimit a circle and colimit a point. -/
noncomputable def twoPointSpan : WalkingSpan ⥤ TopCat.{0} :=
  span (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit) : TopCat.of Bool ⟶ TopCat.of PUnit)
    (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit) : TopCat.of Bool ⟶ TopCat.of PUnit)

/-- On the span `∗ ← {false, true} → ∗` the two cylinders of the double mapping cylinder, and
with them its two ends, are collapsed to a single point of the colimit.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
theorem hocolimToColimit_twoPointSpan (b b' : Bool) (t t' : SimplexCategory.toTop.{0}.obj ⦋1⦌) :
    twoPointSpan.hocolimToColimit (oneSimplex twoPointSpan WalkingSpan.Hom.fst t b) =
        twoPointSpan.hocolimToColimit (oneSimplex twoPointSpan WalkingSpan.Hom.snd t' b') ∧
      twoPointSpan.hocolimToColimit (zeroSimplex twoPointSpan WalkingSpan.left PUnit.unit) =
        twoPointSpan.hocolimToColimit (zeroSimplex twoPointSpan WalkingSpan.right PUnit.unit) := by
  have w1 := fun x => ConcreteCategory.congr_hom
    (oneSimplex_comp_hocolimToColimit twoPointSpan WalkingSpan.Hom.fst t).2 x
  have w2 := fun x => ConcreteCategory.congr_hom
    (oneSimplex_comp_hocolimToColimit twoPointSpan WalkingSpan.Hom.snd t').2 x
  have e : colimit.ι twoPointSpan WalkingSpan.left PUnit.unit =
      colimit.ι twoPointSpan WalkingSpan.right PUnit.unit :=
    ((ConcreteCategory.congr_hom (colimit.w twoPointSpan WalkingSpan.Hom.fst) true).trans
      (ConcreteCategory.congr_hom (colimit.w twoPointSpan WalkingSpan.Hom.snd) true).symm)
  refine ⟨(w1 b).trans (e.trans (w2 b').symm), ?_⟩
  exact (ConcreteCategory.congr_hom (zeroSimplex_comp_hocolimToColimit twoPointSpan _) _).trans
    (e.trans (ConcreteCategory.congr_hom (zeroSimplex_comp_hocolimToColimit twoPointSpan _) _).symm)

/-- Surjectivity: `hocolim D → colim D` is an epimorphism (Dugger §4.10). Catches a composite
through anything but the realization map and the colimit comparison.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
theorem hocolimToColimit_epi : Epi D.hocolimToColimit := by
  have := realizationToCoequalizer_epi D.topSimplicialReplacement
  have := simplicialReplacementToColimit_isIso D
  exact epi_comp _ _

/-- Degenerate: `φ_{𝟭 I}` is the identity of `srep(D)`. Catches a map re-indexing chains.
Catalogue: ht-con-natural-map-hocolim-i-x-hocolim-j-x. -/
theorem simplicialReplacementMap_id : Functor.simplicialReplacementMap (𝟭 I) D = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply Sigma.hom_ext
  intro σ
  erw [NatTrans.id_app, Category.comp_id]
  simp [Functor.simplicialReplacementMap]
  rfl

/-- Degenerate: `φ_{𝟭 I} : hocolim D → hocolim D` is the identity.
Catalogue: ht-con-natural-map-hocolim-i-x-hocolim-j-x. -/
theorem hocolimMap_id : Functor.hocolimMap (𝟭 I) D = 𝟙 _ :=
  (congrArg SimplicialObject.geometricRealization.map (simplicialReplacementMap_id D)).trans
    (SimplicialObject.geometricRealization.map_id _)

/-- Functoriality: `φ_{α ⋙ β} = φ_α ≫ φ_β`.
Catalogue: ht-con-natural-map-hocolim-i-x-hocolim-j-x. -/
theorem simplicialReplacementMap_comp {J K : Type u} [SmallCategory J] [SmallCategory K]
    (α : I ⥤ J) (β : J ⥤ K) (X : K ⥤ TopCat.{u}) :
    Functor.simplicialReplacementMap (α ⋙ β) X =
      Functor.simplicialReplacementMap α (β ⋙ X) ≫ Functor.simplicialReplacementMap β X := by
  apply NatTrans.ext
  funext n
  apply Sigma.hom_ext
  intro σ
  simp [Functor.simplicialReplacementMap]
  erw [Sigma.ι_desc_assoc, Sigma.ι_desc]
  rfl

/-- `φ_α` in degree `0` sends the summand of `[i]` to the summand of `[α i]`. -/
lemma simplicialReplacementMap_ι {J : Type u} [SmallCategory J] (α : I ⥤ J)
    (X : J ⥤ TopCat.{u}) (σ : ComposableArrows Iᵒᵖ 0) :
    Sigma.ι (srepFam (α ⋙ X) 0) σ ≫ (Functor.simplicialReplacementMap α X).app (op ⦋0⦌) =
      Sigma.ι (srepFam X 0) (σ ⋙ α.op) := by
  simp [Functor.simplicialReplacementMap]
  erw [Sigma.ι_desc]
  rfl

/-- Characterisation: `hocolimMap α X ≫ hocolimToColimit X = hocolimToColimit (α ⋙ X) ≫
colimit.pre X α`.
Catalogue: ht-con-natural-map-hocolim-i-x-hocolim-j-x. -/
theorem hocolimMap_comp_hocolimToColimit {J : Type u} [SmallCategory J] (α : I ⥤ J)
    (X : J ⥤ TopCat.{u}) :
    Functor.hocolimMap α X ≫ X.hocolimToColimit =
      (α ⋙ X).hocolimToColimit ≫ colimit.pre X α := by
  refine (realizationToCoequalizer_natural_assoc
    (Functor.simplicialReplacementMap α X) _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  congr 1
  refine coequalizer.hom_ext (Sigma.hom_ext (f := srepFam (α ⋙ X) 0) _ _ fun σ => ?_)
  erw [coequalizer.π_desc_assoc, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (simplicialReplacementMap_ι α X σ)).trans
      ((simplicialReplacementToColimit_ι X _).trans ((colimit.ι_pre X α _).symm.trans
        ((congrArg (· ≫ colimit.pre X α) (simplicialReplacementToColimit_ι (α ⋙ X) σ).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))))

/-- A colimit over an empty category has no points. -/
lemma colimit_false [IsEmpty I] (z : ↑(colimit D)) : False := by
  have h := colimit.hom_ext (F := D) (X := TopCat.of (ULift.{u} Bool))
    (f := TopCat.ofHom (ContinuousMap.const _ (ULift.up true)))
    (f' := TopCat.ofHom (ContinuousMap.const _ (ULift.up false))) (fun i => isEmptyElim i)
  have := congrArg (fun g => (ConcreteCategory.hom g z).down) h
  simp at this

/-- Non-instance: an empty diagram is not a homotopical decomposition of a nonempty space
(`π₀` of its homotopy colimit is empty). Catches a definition dropping the weak-equivalence
condition, or asking only for injectivity on `π₀`.
Catalogue: ht-def-homotopy-decomposition. -/
theorem not_isHomotopyDecomposition_of_isEmpty [IsEmpty I] {X : TopCat.{u}} [Nonempty X]
    (f : colimit D ⟶ X) : ¬ TopCat.IsHomotopyDecomposition D f := by
  unfold TopCat.IsHomotopyDecomposition DeltaGenerated.weakHomotopyEquivalences
  rintro ⟨⟨-, hs⟩, -⟩
  obtain ⟨c, -⟩ := hs (ZerothHomotopy.mk (Classical.arbitrary X))
  obtain ⟨p, -⟩ := ZerothHomotopy.mk_surjective c
  exact colimit_false D (D.hocolimToColimit p)

/-- Degenerate: an empty diagram is a homotopical decomposition of the empty space. Catches a
definition with a hidden nonemptiness or connectedness assumption.
Catalogue: ht-def-homotopy-decomposition. -/
theorem isHomotopyDecomposition_of_isEmpty [IsEmpty I] {X : TopCat.{u}} [IsEmpty X]
    (f : colimit D ⟶ X) : TopCat.IsHomotopyDecomposition D f := by
  unfold TopCat.IsHomotopyDecomposition DeltaGenerated.weakHomotopyEquivalences
  refine ⟨⟨fun a _ _ => ?_, fun c => ?_⟩, fun n x => ?_⟩
  · obtain ⟨p, -⟩ := ZerothHomotopy.mk_surjective a
    exact (colimit_false D (D.hocolimToColimit p)).elim
  · obtain ⟨q, -⟩ := ZerothHomotopy.mk_surjective c
    exact (IsEmpty.false (α := ↑X) q).elim
  · exact (colimit_false D (D.hocolimToColimit x)).elim

/-- The span `{false, true} ← ∗ → {false, true}` that picks out `true` on both sides: its colimit
has three points. -/
noncomputable def threePointSpan : WalkingSpan ⥤ TopCat.{0} :=
  span (TopCat.ofHom (ContinuousMap.const PUnit true) : TopCat.of PUnit ⟶ TopCat.of Bool)
    (TopCat.ofHom (ContinuousMap.const PUnit true) : TopCat.of PUnit ⟶ TopCat.of Bool)

/-- A comparison with a discrete space: `(true, true)` for the glued point, `(false, false)` and
`(false, true)` for the other points of the left and of the right side. -/
noncomputable def threePointCocone : Cocone threePointSpan :=
  PushoutCocone.mk (W := TopCat.of (Bool × Bool))
    (TopCat.ofHom ⟨fun x : Bool => (x, x), continuous_of_discreteTopology⟩)
    (TopCat.ofHom ⟨fun x : Bool => (x, true), continuous_of_discreteTopology⟩) rfl

/-- Value on a span with three classes.  The two segments over `∗` and the ends `true` of both
sides go to one point of the colimit, the two ends `false` to two others, distinct from it and
from each other: the map identifies what an arrow of the diagram identifies and nothing more.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
theorem hocolimToColimit_threePointSpan (t t' : SimplexCategory.toTop.{0}.obj ⦋1⦌) :
    let q := threePointSpan.hocolimToColimit
    let l := fun b : Bool => q (zeroSimplex threePointSpan WalkingSpan.left b)
    let r := fun b : Bool => q (zeroSimplex threePointSpan WalkingSpan.right b)
    q (oneSimplex threePointSpan WalkingSpan.Hom.fst t PUnit.unit) = l true ∧
      q (oneSimplex threePointSpan WalkingSpan.Hom.snd t' PUnit.unit) = l true ∧ r true = l true ∧
      l false ≠ l true ∧ r false ≠ l true ∧ l false ≠ r false := by
  intro q l r
  have z : ∀ i x, q (zeroSimplex threePointSpan i x) = colimit.ι threePointSpan i x := fun i x =>
    ConcreteCategory.congr_hom (zeroSimplex_comp_hocolimToColimit threePointSpan i) x
  have s₁ : q (oneSimplex threePointSpan WalkingSpan.Hom.fst t PUnit.unit) =
      colimit.ι threePointSpan WalkingSpan.left true :=
    ConcreteCategory.congr_hom
      (oneSimplex_comp_hocolimToColimit threePointSpan WalkingSpan.Hom.fst t).2 PUnit.unit
  have s₂ : q (oneSimplex threePointSpan WalkingSpan.Hom.snd t' PUnit.unit) =
      colimit.ι threePointSpan WalkingSpan.right true :=
    ConcreteCategory.congr_hom
      (oneSimplex_comp_hocolimToColimit threePointSpan WalkingSpan.Hom.snd t').2 PUnit.unit
  have g : colimit.ι threePointSpan WalkingSpan.right true =
      colimit.ι threePointSpan WalkingSpan.left true :=
    (ConcreteCategory.congr_hom (colimit.w threePointSpan WalkingSpan.Hom.snd) PUnit.unit).trans
      (ConcreteCategory.congr_hom (colimit.w threePointSpan WalkingSpan.Hom.fst) PUnit.unit).symm
  let φ := colimit.desc threePointSpan threePointCocone
  have vl : ∀ b : Bool, φ (l b) = ((b, b) : Bool × Bool) := fun b => by
    rw [show l b = _ from z WalkingSpan.left b]
    exact ConcreteCategory.congr_hom (colimit.ι_desc threePointCocone WalkingSpan.left) b
  have vr : ∀ b : Bool, φ (r b) = ((b, true) : Bool × Bool) := fun b => by
    rw [show r b = _ from z WalkingSpan.right b]
    exact ConcreteCategory.congr_hom (colimit.ι_desc threePointCocone WalkingSpan.right) b
  refine ⟨s₁.trans (z WalkingSpan.left true).symm,
    s₂.trans (g.trans (z WalkingSpan.left true).symm),
    (z WalkingSpan.right true).trans (g.trans (z WalkingSpan.left true).symm), ?_, ?_, ?_⟩ <;>
    intro h <;> have h' := congrArg φ h
  · rw [vl, vl] at h'
    exact Bool.false_ne_true (congrArg Prod.fst h')
  · rw [vr, vl] at h'
    exact Bool.false_ne_true (congrArg Prod.fst h')
  · rw [vl, vr] at h'
    exact Bool.false_ne_true (congrArg Prod.snd h')

/-- Uniqueness: a map out of `hocolim D` that collapses every simplex to its vertices, that is,
factors through `|srep(D)| → coeq(srep(D)₁ ⇒ srep(D)₀)`, and is `colimit.ι` on every vertex, is
`hocolim D → colim D`.  So a slip in the choice of vertex or of end of a chain is harmless, and any
other map disagrees on a vertex.
Catalogue: ht-con-canonical-map-hocolim-d-colim-d. -/
theorem hocolimToColimit_unique
    (h : coequalizer (D.topSimplicialReplacement.δ (n := 0) 0)
      (D.topSimplicialReplacement.δ 1) ⟶ colimit D)
    (h₀ : ∀ i, zeroSimplex D i ≫ D.topSimplicialReplacement.realizationToCoequalizer ≫ h =
      colimit.ι D i) :
    D.topSimplicialReplacement.realizationToCoequalizer ≫ h = D.hocolimToColimit := by
  have key : ∀ (g : coequalizer (D.topSimplicialReplacement.δ (n := 0) 0)
      (D.topSimplicialReplacement.δ 1) ⟶ colimit D) (i : I),
      zeroSimplex D i ≫ D.topSimplicialReplacement.realizationToCoequalizer ≫ g =
        Sigma.ι (srepFam D 0) (ComposableArrows.mk₀ (op i)) ≫ coequalizer.π _ _ ≫ g := by
    intro g i
    have h1 : coend.ι (realizationDiagram D.topSimplicialReplacement) ⦋0⦌ ≫
        D.topSimplicialReplacement.realizationToCoequalizer ≫ g =
        CartesianMonoidalCategory.fst _ _ ≫
          D.topSimplicialReplacement.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ≫
            coequalizer.π _ _ ≫ g :=
      coend.ι_desc_assoc _ _ _ _
    dsimp only [zeroSimplex]
    erw [Category.assoc, Category.assoc, h1, CartesianMonoidalCategory.lift_fst_assoc,
      show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.Hom.ext_zero_left _ _,
      op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
    rfl
  refine congrArg (_ ≫ ·) (coequalizer.hom_ext (Limits.Sigma.hom_ext _ _ fun σ => ?_))
  obtain ⟨x, rfl⟩ : ∃ x : Iᵒᵖ, ComposableArrows.mk₀ x = σ :=
    ⟨σ.obj 0, (ComposableArrows.ext₀ rfl)⟩
  have hh := (key h x.unop).symm.trans ((h₀ _).trans
    ((zeroSimplex_comp_hocolimToColimit D _).symm.trans (key D.simplicialReplacementToColimit _)))
  exact hh

end SimplicialReplacementSanity
