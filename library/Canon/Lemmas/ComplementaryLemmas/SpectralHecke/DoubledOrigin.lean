import Canon.Lemmas.ComplementaryLemmas.SpectralHecke.PointComplement
import Canon.Lemmas.DerivedGeometry.ReducedPiZeroDiscrete
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.ChartValues

/-!
# The affine line with doubled origin

The affine line has two maps to the line with doubled origin, which agree off the origin and differ
at the origin. So do their de Rham prestacks.

## Main definitions

* `ComplementaryLemmas.SpectralHecke.doubledLine k`: the line with doubled origin.
* `ComplementaryLemmas.SpectralHecke.sheetDeRham k b`: the map of de Rham prestacks of its sheet `b`.

## Main results

* `ComplementaryLemmas.SpectralHecke.chartDeRhamMap_sheetDeRham`
* `ComplementaryLemmas.SpectralHecke.not_areNaturallyEquivalentOver_sheetDeRham`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Simplicial
open SSet DerivedGeometry LanglandsStatement LanglandsStatement.ProjectiveLine InfinityCat

noncomputable section

namespace ComplementaryLemmas.SpectralHecke

/-- The ends of a homotopy of maps to a nerve have an arrow between their values at a vertex. -/
theorem nonempty_hom_of_homotopy {C : Type*} [Category C] {T : SSet} (H : T ⊗ Δ[1] ⟶ nerve C)
    (x : T _⦋0⦌) : Nonempty (nerveEquiv ((ι₀ ≫ H).app _ x) ⟶ nerveEquiv ((ι₁ ≫ H).app _ x)) := by
  let P : (T ⊗ (Δ[1] : SSet)) _⦋1⦌ := (T.σ 0 x, yonedaEquiv (𝟙 Δ[1]))
  let E : ComposableArrows C 1 := H.app _ P
  have p₀ : (T ⊗ (Δ[1] : SSet)).δ 1 P = ι₀.app _ x := by
    refine Prod.ext (T.δ_comp_σ_succ_apply (0 : Fin 1) x) (SSet.stdSimplex.ext _ _ fun i => ?_)
    fin_cases i
    rfl
  have p₁ : (T ⊗ (Δ[1] : SSet)).δ 0 P = ι₁.app _ x := by
    refine Prod.ext (T.δ_comp_σ_self_apply (0 : Fin 1) x) (SSet.stdSimplex.ext _ _ fun i => ?_)
    fin_cases i
    rfl
  have e₀ : E.obj 0 = nerveEquiv ((ι₀ ≫ H).app _ x) := by
    refine Eq.trans ?_ (congrArg (fun y => nerveEquiv (H.app _ y)) p₀)
    rw [SSet.δ_naturality_apply]
    rfl
  have e₁ : E.obj 1 = nerveEquiv ((ι₁ ≫ H).app _ x) := by
    refine Eq.trans ?_ (congrArg (fun y => nerveEquiv (H.app _ y)) p₁)
    rw [SSet.δ_naturality_apply]
    rfl
  exact ⟨eqToHom e₀.symm ≫ E.map' 0 1 ≫ eqToHom e₁⟩

variable (k : Type u) [Field k]

/-- The affine line with doubled origin: a point is a coordinate with one of two sheets, which agree
where the coordinate is a unit. -/
def doubledLine : CommAlgCat.{u} k ⥤ Type u where
  obj R := Quot fun x y : R × Bool => x.1 = y.1 ∧ IsUnit x.1
  map f := ↾Quot.map (Prod.map f.hom id) fun _ _ h => ⟨congrArg f.hom h.1, h.2.map f.hom⟩
  map_id R := by ext ⟨x⟩; rfl
  map_comp f g := by ext ⟨x⟩; rfl

/-- A sheet of the line with doubled origin. -/
def sheet (b : Bool) :
    (Scheme.schemePoints (CommRingCat.of k)).obj (chartLine k) ⟶ doubledLine k where
  app R := ↾fun q => Quot.mk _ (chartCoordinateAt q, b)
  naturality R S f := by
    ext q
    exact congrArg (fun a => Quot.mk _ (a, b)) (chartCoordinateAt_map f q)

/-- The de Rham prestack of the line with doubled origin. -/
abbrev doubledLineDeRham : Prestack k :=
  (ClassicalPrestack.ofFunctor (doubledLine k)).deRham

/-- The map of de Rham prestacks of a sheet. -/
def sheetDeRham (b : Bool) : (schemeDeRham (chartLine k)).obj ⟶ (doubledLineDeRham k).obj :=
  (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap (sheet k b))).hom

/-- The sheets agree off the origin. -/
theorem chartDeRhamMap_sheetDeRham :
    chartDeRhamMap (inclusion (lineOrigin k)) ≫ sheetDeRham k false =
      chartDeRhamMap (inclusion (lineOrigin k)) ≫ sheetDeRham k true := by
  have e : ∀ b, chartDeRhamMap (inclusion (lineOrigin k)) ≫ sheetDeRham k b =
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap
        ((Scheme.schemePoints (CommRingCat.of k)).map (inclusion (lineOrigin k)) ≫
          sheet k b))).hom := fun _ => rfl
  rw [e, e]
  congr 3
  ext R q
  exact Quot.sound ⟨rfl, isUnit_chartCoordinateAt q⟩

/-- The coordinate vanishes at the origin. -/
theorem chartCoordinateAt_lineOrigin {R : CommAlgCat.{u} k}
    (q : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) :
    chartCoordinateAt (q ≫ lineOrigin k) = 0 := by
  have hq : q.left = Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
    (Category.comp_id _).symm.trans (Over.w q)
  have h : q ≫ lineOrigin k = chartPointOf 0 := by
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left, hq]
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext
      (MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_))) <;> simp
  rw [h, chartCoordinateAt_chartPointOf]

/-- The point over `A` of a map to the de Rham prestack of the line with doubled origin. -/
abbrev doubledLineValue (F : (animatedAlgebras k : SSet.{u + 1}) ⟶ (doubledLineDeRham k).points)
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) : (doubledLine k).Elements :=
  nerveEquiv ((F ≫ (fibreProduct (ClassicalPrestack.ofFunctor (doubledLine k)).pointsProjection
    (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _).app _ A)

/-- The sheets differ at the origin. -/
theorem not_areNaturallyEquivalentOver_sheetDeRham :
    ¬ AreNaturallyEquivalentOver (doubledLineDeRham k).proj
      (pointSection (lineOrigin k) ≫ sheetDeRham k false).left
      (pointSection (lineOrigin k) ≫ sheetDeRham k true).left := by
  rintro ⟨-, H, h₀, h₁, -, -⟩
  let A := animatedAlgebras.ofAlgebra (k := k) k
  have h : Nonempty (doubledLineValue k (ι₀ ≫ H) A ⟶ doubledLineValue k (ι₁ ≫ H) A) :=
    nonempty_hom_of_homotopy (H ≫ (fibreProduct
      (ClassicalPrestack.ofFunctor (doubledLine k)).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _) _
  rw [h₀, h₁] at h
  obtain ⟨f, hf⟩ := h
  have e : ∀ b, (doubledLineValue k (pointSection (lineOrigin k) ≫ sheetDeRham k b).left A).2 =
      Quot.mk _ (0, b) := fun b =>
    congrArg (fun a => Quot.mk _ (a, b)) (chartCoordinateAt_lineOrigin k _)
  rw [e, e] at hf
  have : Nontrivial (doubledLineValue k (pointSection (lineOrigin k) ≫ sheetDeRham k true).left
    A).1 := nontrivial_reducedPiZero_discrete (CommAlgCat.of k k)
  have := congrArg (Quot.lift (fun x => ¬ IsUnit x.1 ∧ x.2 = true) (by
    rintro x y ⟨h, h'⟩
    simp [h', h ▸ h'])) hf
  exact absurd (this.mpr ⟨not_isUnit_zero, rfl⟩).2 (by simp)

end ComplementaryLemmas.SpectralHecke

end
