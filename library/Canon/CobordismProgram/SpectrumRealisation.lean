import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Canon.Lemmas.CobordismProgram.Realization.ProdInterval

/-!
# Realisation and singular complex of spectra

Geometric realisation and the singular complex, applied level by level, carry spectra of pointed
simplicial sets to sequential spectra of pointed spaces and back; the circle is in both cases the
interval with its two ends collapsed, so that realisation uses the homeomorphism
`|X × Δ[1]| ≅ |X| × [0, 1]`.

## Main definitions

* `CobordismProgram.spectrumRealisation`: the levelwise geometric realisation.
* `CobordismProgram.singularSpectrum`: the levelwise singular complex.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval

namespace CobordismProgram

/-- The base point of a level of a spectrum, as a point of its realisation. -/
noncomputable def realisedBase (E : SSet.Spectrum.{u}) (n : ℕ) : |E.X n| :=
  SSet.toTopSimplexMap ((E.base n).app (op ⦋0⦌) PUnit.unit)
    (_root_.stdSimplex.vertex (S := ℝ) (0 : Fin 1))

/-- The realisation of a constant map onto the base point takes only that value. -/
theorem toTop_map_toUnit_base (E : SSet.Spectrum.{u}) (n : ℕ) {K : SSet.{u}} (q : |K|) :
    SSet.toTop.map (toUnit K ≫ E.base n) q = realisedBase E n := by
  obtain ⟨k, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq q
  rw [SSet.toTop_map_toTopSimplexMap]
  let f : k ⟶ ⦋0⦌ := SimplexCategory.const k ⦋0⦌ 0
  have hx : (toUnit K ≫ E.base n).app (op k) x =
      (E.X n).map f.op ((E.base n).app (op ⦋0⦌) PUnit.unit) :=
    NatTrans.naturality_apply (E.base n) f.op PUnit.unit
  rw [hx, SSet.toTopSimplexMap_map]
  exact congrArg _ (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _)

/-- An end of the cylinder followed by the structure map is constant at the base point. -/
theorem lift_const_σ (E : SSet.Spectrum.{u}) (n : ℕ) (i : Fin 2) :
    lift (𝟙 (E.X n)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ E.σ n =
      toUnit _ ≫ E.base (n + 1) := by
  let v : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm i, fun h => by
      obtain ⟨a, ha⟩ := h 0
      obtain ⟨b, hb⟩ := h 1
      exact absurd (ha.symm.trans ((congrArg _ (Subsingleton.elim (α := Fin 1) a b)).trans hb))
        (by decide)⟩
  have h : lift (𝟙 (E.X n)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
      lift (𝟙 (E.X n)) (SSet.const v) ≫ (E.X n ◁ (∂Δ[1]).ι) := by
    rw [lift_whiskerLeft, SSet.const_comp]
    rfl
  rw [h, Category.assoc, E.σ_boundary, ← Category.assoc, comp_toUnit]

/-- The **geometric realisation of a spectrum** of pointed simplicial sets: its `n`-th space is
`|E_n|`, and its structure map is the realisation of that of `E` after the identification
`|E_n| × [0, 1] ≅ |E_n × Δ[1]|`.  It is functorial in maps of spectra.

See more: mmss-diagram-spectra p.11
See more: mmss-diagram-spectra p.54
See more: mmss-diagram-spectra p.55
Convention: the diagram category is ℕ, whose diagram spectra are the sequential spectra; having no smash product they carry no monoidal structure; |Δ[1]/∂Δ[1]| is the circle I/{0, 1} by the affine identification, the suspension coordinate being the second simplicial factor and the first topological one; no compactly generated replacement, the interval being compact. -/
noncomputable def spectrumRealisation : SSet.Spectrum.{u} ⥤ SequentialSpectrum.{u} where
  obj E :=
    { space := fun n => |E.X n|
      base := realisedBase E
      structMap := fun n => ((SSet.toTop.map (E.σ n)).hom).comp
        (((Realization.prodInterval (E.X n)).symm : C(_, _)).comp
          ⟨Prod.swap, continuous_swap⟩)
      structMap_zero := fun n x => by
        change SSet.toTop.map (E.σ n) ((Realization.prodInterval (E.X n)).symm (x, 0)) = _
        rw [Realization.prodInterval_symm_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact (congrArg (fun φ => SSet.toTop.map φ x) (lift_const_σ E n 0)).trans
          (toTop_map_toUnit_base E (n + 1) x)
      structMap_one := fun n x => by
        change SSet.toTop.map (E.σ n) ((Realization.prodInterval (E.X n)).symm (x, 1)) = _
        rw [Realization.prodInterval_symm_one, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact (congrArg (fun φ => SSet.toTop.map φ x) (lift_const_σ E n 1)).trans
          (toTop_map_toUnit_base E (n + 1) x)
      structMap_base := fun n t => by
        let p : |𝟙_ SSet.{u}| := SSet.toTopSimplexMap
          (show (𝟙_ SSet.{u}).obj (op ⦋0⦌) from PUnit.unit) (_root_.stdSimplex.vertex (0 : Fin 1))
        have hp : realisedBase E n = SSet.toTop.map (E.base n) p :=
          (SSet.toTop_map_toTopSimplexMap _ _ _).symm
        change SSet.toTop.map (E.σ n) ((Realization.prodInterval (E.X n)).symm
          (realisedBase E n, t)) = _
        rw [hp, Realization.prodInterval_symm_naturality, ← ConcreteCategory.comp_apply,
          ← Functor.map_comp]
        exact (congrArg (fun φ => SSet.toTop.map φ _) (E.σ_base n)).trans
          (toTop_map_toUnit_base E (n + 1) _) }
  map {E E'} f :=
    { app := fun n => (SSet.toTop.map (f.app n)).hom
      app_base := fun n => by
        change SSet.toTop.map (f.app n) (SSet.toTopSimplexMap ((E.base n).app (op ⦋0⦌) PUnit.unit)
          _) = realisedBase E' n
        rw [SSet.toTop_map_toTopSimplexMap, realisedBase, ← f.base n]
        rfl
      app_structMap := fun n t x => by
        change SSet.toTop.map (f.app (n + 1)) (SSet.toTop.map (E.σ n)
          ((Realization.prodInterval (E.X n)).symm (x, t))) = SSet.toTop.map (E'.σ n)
          ((Realization.prodInterval (E'.X n)).symm (SSet.toTop.map (f.app n) x, t))
        rw [Realization.prodInterval_symm_naturality, ← ConcreteCategory.comp_apply,
          ← Functor.map_comp, f.σ, Functor.map_comp]
        rfl }
  map_id E := SequentialSpectrum.hom_ext fun n x =>
    ConcreteCategory.congr_hom (SSet.toTop.map_id (E.X n)) x
  map_comp f g := SequentialSpectrum.hom_ext fun n x =>
    ConcreteCategory.congr_hom (SSet.toTop.map_comp (f.app n) (g.app n)) x

/-- The number in `[0, 1]` that a simplex of `Δ[1]` assigns to a point of the topological
simplex: the weight of the vertices that it sends to `1`. -/
noncomputable def intervalWeight {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{u}).obj k) :
    C(_root_.stdSimplex ℝ (Fin (k.unop.len + 1)), I) :=
  (⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩ :
    C(_root_.stdSimplex ℝ (Fin 2), I)).comp
      ⟨_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom e),
        _root_.stdSimplex.continuous_map _⟩

/-- The weight is natural in the simplex. -/
theorem intervalWeight_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (e : (Δ[1] : SSet.{u}).obj k)
    (z : _root_.stdSimplex ℝ (Fin (l.unop.len + 1))) :
    intervalWeight ((Δ[1] : SSet.{u}).map θ e) z =
      intervalWeight e (_root_.stdSimplex.map θ.unop z) := by
  have h : ((SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ e) : Fin _ → Fin 2)) =
      (SSet.stdSimplex.asOrderHom e : Fin _ → Fin 2) ∘ θ.unop.toOrderHom := rfl
  simp only [intervalWeight, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [h, ← _root_.stdSimplex.map_comp_apply]
  rfl

/-- On a simplex of the boundary of `Δ[1]` the weight is constant `0` or constant `1`. -/
theorem intervalWeight_boundary {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{u}).obj k)
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    intervalWeight e z = 0 ∨ intervalWeight e z = 1 := by
  have he' : ∃ i : Fin 2, ∀ a, SSet.stdSimplex.asOrderHom e a ≠ i := by
    by_contra! h
    exact he fun i => h i
  obtain ⟨i, hi⟩ := he'
  have h0 : (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom e) z) i = 0 :=
    Realization.map_apply_eq_zero (SSet.stdSimplex.asOrderHom e) z fun a ha => absurd ha (hi a)
  have hsum := _root_.stdSimplex.sum_eq_one
    (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom e) z)
  rw [Fin.sum_univ_two] at hsum
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [h0, zero_add] at hsum
    exact Or.inr (Subtype.ext hsum)
  · exact Or.inl (Subtype.ext h0)

/-- The **singular complex of a sequential spectrum**: its `n`-th simplicial set is the singular
complex of the `n`-th space, and its structure map sends a singular simplex `x` and a simplex `e`
of `Δ[1]` to the singular simplex `z ↦ s_n (e(z), x(z))`.  It is functorial in maps of spectra.

See more: mmss-diagram-spectra p.11
See more: mmss-diagram-spectra p.54
See more: mmss-diagram-spectra p.55
Convention: the diagram category is ℕ, whose diagram spectra are the sequential spectra; having no smash product they carry no monoidal structure; the circle is I/{0, 1}, identified affinely with the realisation of Δ[1]/∂Δ[1], so that the interval coordinate of a point is its weight on the vertices sent to `1`. -/
noncomputable def singularSpectrum : SequentialSpectrum.{u} ⥤ SSet.Spectrum.{u} where
  obj X :=
    SSet.Spectrum.mk (fun n => TopCat.toSSet.obj (TopCat.of (X.space n)))
      (fun n => SSet.const (TopCat.toSSetObj₀Equiv.symm (X.base n)))
      (fun n =>
        { app := fun k => ↾fun p => (TopCat.toSSetObjEquiv _ k).symm
            ⟨fun z => X.structMap n (intervalWeight p.2 z, TopCat.toSSetObjEquiv _ k p.1 z),
              (X.structMap n).continuous.comp ((intervalWeight p.2).continuous.prodMk
                (TopCat.toSSetObjEquiv _ k p.1).continuous)⟩
          naturality := fun k l θ => ConcreteCategory.hom_ext _ _ fun p => by
            apply (TopCat.toSSetObjEquiv _ l).injective
            ext z
            exact congrArg (fun t => X.structMap n (t, _)) (intervalWeight_map θ p.2 z) })
      (fun n => by
        ext k p
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext z
        exact X.structMap_base n _)
      (fun n => by
        ext k p
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext z
        change X.structMap n (intervalWeight p.2.1 z, _) = X.base (n + 1)
        rcases intervalWeight_boundary p.2.1 p.2.2 z with h | h
        · rw [h]
          exact X.structMap_zero n _
        · rw [h]
          exact X.structMap_one n _)
  map {X Y} f :=
    SSet.Spectrum.Hom.mk (fun n => TopCat.toSSet.map (TopCat.ofHom (f.app n)))
      (fun n => by
        ext k p
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext z
        exact f.app_base n)
      (fun n => by
        ext k p
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext z
        exact f.app_structMap n _ _)
  map_id X := SSet.Spectrum.Hom.ext (funext fun n =>
    TopCat.toSSet.map_id (TopCat.of (X.space n)))
  map_comp f g := SSet.Spectrum.Hom.ext (funext fun n =>
    TopCat.toSSet.map_comp (TopCat.ofHom (f.app n)) (TopCat.ofHom (g.app n)))

end CobordismProgram
