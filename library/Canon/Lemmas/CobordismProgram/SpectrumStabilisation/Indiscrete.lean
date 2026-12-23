import Canon.CobordismProgram.SpectrumMappingSpace
import Canon.CobordismProgram.SpectrumStabilisation
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.IndiscretePair
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Omega
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Maps into a spectrum of two indiscrete points

A spectrum with injective adjoint structure maps injects into its stabilisation.  This holds for
the spectrum of two indiscrete points whose structure maps keep a point away from the ends of the
interval, and gives edges with different ends in the space of maps into its stabilisation.

## Main results

* `CobordismProgram.IndiscreteSpectrum.bumpEdge_ends_ne`
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval

noncomputable section

namespace CobordismProgram

namespace IndiscreteSpectrum

open SimplicialStabilisation

universe u

/-- The whole interval as an edge of `Δ[1]`. -/
abbrev interval : (Δ[1] : SSet.{u}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 _)

/-- A point of the `1`-simplex is weighted by its parameter on the whole interval. -/
theorem intervalWeight_interval (z : _root_.stdSimplex ℝ (Fin 2)) :
    intervalWeight interval.{u} z = stdSimplexHomeomorphUnitInterval z := by
  have h : (SSet.stdSimplex.asOrderHom interval.{u} : Fin 2 → Fin 2) = id := rfl
  simp only [intervalWeight, ContinuousMap.comp_apply, ContinuousMap.coe_mk, h]
  exact congrArg _ (_root_.stdSimplex.map_id_apply z)

/-- A map out of a realisation is on the points of a simplex the singular simplex it gives. -/
theorem homEquiv_symm_apply {K : SSet.{u}} {T : TopCat.{u}} (g : K ⟶ TopCat.toSSet.obj T)
    {k : SimplexCategory} (x : K.obj (op k)) (z : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    ((sSetTopAdj.homEquiv K T).symm g) (SSet.toTopSimplexMap x z) =
      TopCat.toSSetObjEquiv T (op k) (g.app (op k) x) z := by
  obtain ⟨f, rfl⟩ := (sSetTopAdj.homEquiv K T).surjective g
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_unit]
  rfl

/-- A simplex of the interval that is constant lies in the boundary. -/
theorem const_mem_boundary (i : Fin 2) (l : SimplexCategoryᵒᵖ) :
    (SSet.stdSimplex.const 1 i l : (Δ[1] : SSet.{0}).obj l) ∈
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj l := fun h => by
  obtain ⟨_, h⟩ := h i.rev
  change i = i.rev at h
  revert h
  clear * - i
  revert i
  decide

/-- The spectrum with two points in level `0` and one point above. -/
abbrev twoAtZero : SequentialSpectrum.{0} where
  space n := {a : Bool // n = 0 ∨ a = false}
  base _ := ⟨false, Or.inr rfl⟩
  structMap _ := ContinuousMap.const _ ⟨false, Or.inr rfl⟩
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl

/-- A map to two indiscrete points is continuous. -/
def toTwoPoints {Z : Type} [TopologicalSpace Z] (f : Z → Bool) : C(Z, TwoPoints) :=
  ⟨fun z => ⟨f z⟩, continuous_top⟩

/-- The adjoint structure maps of the singular complex of that spectrum are injective. -/
theorem mono_adjointStructureMap_indiscrete (n : ℕ) :
    Mono ((singularSpectrum.obj indiscrete).adjointStructureMap n) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun k => (CategoryTheory.mono_iff_injective _).2 ?_
  intro x y hxy
  apply (TopCat.toSSetObjEquiv _ k).injective
  refine ContinuousMap.ext fun z => ?_
  let T : TopCat.{0} := TopCat.of (indiscrete.space n)
  let pt : |SSet.stdSimplex.obj k.unop| :=
    SSet.toTopSimplexMap (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) z
  let half : I := ⟨2⁻¹, by norm_num⟩
  obtain ⟨l, ⟨θ, e⟩, w, hw⟩ := SSet.exists_toTopSimplexMap_eq
    ((Realization.prodInterval (SSet.stdSimplex.obj k.unop)).symm (pt, half))
  have hp := congrArg (Realization.prodInterval (SSet.stdSimplex.obj k.unop)) hw
  rw [Homeomorph.apply_symm_apply] at hp
  have h₁ : SSet.toTopSimplexMap θ w = pt :=
    (Realization.base_toTopSimplexMap (Y := SSet.stdSimplex.obj k.unop) (θ, e) w).symm.trans
      (congrArg Prod.fst hp)
  have h₂ : intervalWeight e w = half :=
    (Realization.height_toTopSimplexMap (Y := SSet.stdSimplex.obj k.unop) (θ, e) w).symm.trans
      (congrArg Prod.snd hp)
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective θ
  have hz : ∀ u : ((singularSpectrum.obj indiscrete).X n).obj k,
      TopCat.toSSetObjEquiv T (op l) (((singularSpectrum.obj indiscrete).X n).map θ.op u) w =
        TopCat.toSSetObjEquiv T k u z := by
    intro u
    have := congrArg ((sSetTopAdj.homEquiv _ T).symm (SSet.yonedaEquiv.symm u)) h₁
    rw [homEquiv_symm_apply, homEquiv_symm_apply] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg (fun v => TopCat.toSSetObjEquiv T (op l) v w)
        (SSet.yonedaEquiv_symm_app_objEquiv_symm u θ).symm
    · exact congrArg (fun v => TopCat.toSSetObjEquiv T k v z)
        ((SSet.yonedaEquiv_symm_app_objEquiv_symm u (𝟙 _)).trans
          (congrArg (fun φ => φ u) (((singularSpectrum.obj indiscrete).X n).map_id k)))
  have hσ : ∀ u : ((singularSpectrum.obj indiscrete).X n).obj k, (TopCat.toSSetObjEquiv _ (op l)
      (((singularSpectrum.obj indiscrete).σ n).app (op l)
        (((singularSpectrum.obj indiscrete).X n).map θ.op u, e)) w : TwoPoints) =
        TopCat.toSSetObjEquiv T k u z := by
    intro u
    change (if intervalWeight e w = 0 ∨ intervalWeight e w = 1 then (⟨false⟩ : TwoPoints) else
      TopCat.toSSetObjEquiv T (op l) (((singularSpectrum.obj indiscrete).X n).map θ.op u) w) = _
    rw [hz, h₂, if_neg]
    rintro (h | h) <;> norm_num [half, Subtype.ext_iff] at h
  change (TopCat.toSSetObjEquiv T k x z : TwoPoints) = TopCat.toSSetObjEquiv T k y z
  refine (hσ x).symm.trans (Eq.trans ?_ (hσ y))
  exact congrArg
    (fun v => (TopCat.toSSetObjEquiv (TopCat.of (indiscrete.space (n + 1))) (op l) v) w)
    ((σ_map_eq _ n θ.op x e).trans
      ((congrArg (fun v => SSet.loopEval.app (op l)
        ((SSet.SymmetricSpectrum.loopLevel _ _).map θ.op v, e)) hxy).trans
          (σ_map_eq _ n θ.op y e).symm))

/-- The unit of the stabilisation is injective on that spectrum. -/
theorem injective_unit_indiscrete (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective (((simplicialStabilisationUnit.app
      indiscrete).app n).app k) :=
  (CategoryTheory.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    (mono_unit_app mono_adjointStructureMap_indiscrete n) k)

/-- The values of a family of homotopies into the two indiscrete points. -/
noncomputable def bump (q : Bool → I → Bool) (n : ℕ) (b : Bool) (v s t : I) : Bool :=
  if n = 0 ∧ ¬(b = false ∨ (s = 0 ∨ s = 1) ∨ t = 0 ∨ t = 1) then q b v else false

/-- The homotopies with those values. -/
noncomputable def bumpHomotopy (q : Bool → I → Bool) (n : ℕ) :
    (((singularSpectrum.obj twoAtZero).X n ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶
      (singularSpectrum.obj indiscrete).X (n + 1) where
  app l := ↾fun p => (TopCat.toSSetObjEquiv _ l).symm
    (toTwoPoints fun z => bump q n (TopCat.toSSetObjEquiv _ l p.1.1.1 z).1
      (intervalWeight p.1.1.2 z) (intervalWeight p.1.2 z) (intervalWeight p.2 z))
  naturality l l' θ := by
    ext p
    apply (TopCat.toSSetObjEquiv _ l').injective
    refine ContinuousMap.ext fun z => ?_
    refine congrArg TwoPoints.mk ?_
    exact congr (congr (congrArg (bump q n _) (intervalWeight_map θ p.1.1.2 z))
      (intervalWeight_map θ p.1.2 z)) (intervalWeight_map θ p.2 z)

/-- An edge of maps from two points to two indiscrete points, with all maps of levels zero. -/
noncomputable def bumpEdge (q : Bool → I → Bool) :
    (coherentMapsSpace (singularSpectrum.obj twoAtZero)
      (simplicialStabilisation.obj indiscrete)) _⦋1⦌ where
  app n := toUnit _ ≫
    (simplicialStabilisation.obj indiscrete).base n
  app_base n := by rw [← Category.assoc, comp_toUnit]
  homotopy n := bumpHomotopy q n ≫
    (simplicialStabilisationUnit.app indiscrete).app (n + 1)
  homotopy_zero n := by
    rw [← (simplicialStabilisationUnit.app indiscrete).base (n + 1)]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    refine ContinuousMap.ext fun z => ?_
    exact congrArg TwoPoints.mk (if_neg fun h => h.2 (Or.inr (Or.inr
      (intervalWeight_boundary _ (const_mem_boundary 0 l) z))))
  homotopy_one n := by
    rw [comp_whiskerRight, Category.assoc,
      (simplicialStabilisation.obj indiscrete).σ_base,
      ← (simplicialStabilisationUnit.app indiscrete).base]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    refine ContinuousMap.ext fun z => ?_
    exact congrArg TwoPoints.mk (if_neg fun h => h.2 (Or.inr (Or.inr
      (intervalWeight_boundary _ (const_mem_boundary 1 l) z))))
  homotopy_base n := by
    rw [← (simplicialStabilisationUnit.app indiscrete).base (n + 1)]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    refine ContinuousMap.ext fun z => ?_
    exact congrArg TwoPoints.mk (if_neg fun h => h.2 (Or.inl rfl))
  homotopy_boundary n := by
    rw [← (simplicialStabilisationUnit.app indiscrete).base (n + 1)]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext l p
    apply (TopCat.toSSetObjEquiv _ l).injective
    refine ContinuousMap.ext fun z => ?_
    exact congrArg TwoPoints.mk (if_neg fun h =>
      h.2 (Or.inr (Or.inl (intervalWeight_boundary _ p.1.2.2 z))))

/-- The ends of the edge over the bump at the parameter `1` differ. -/
theorem bumpEdge_ends_ne :
    (coherentMapsSpace (singularSpectrum.obj twoAtZero)
      (simplicialStabilisation.obj indiscrete)).map
        (SimplexCategory.δ (0 : Fin 2)).op
          (bumpEdge fun b v => if b = true ∧ v = 1 then true else false) ≠
      (coherentMapsSpace (singularSpectrum.obj twoAtZero)
        (simplicialStabilisation.obj indiscrete)).map
          (SimplexCategory.δ (1 : Fin 2)).op
            (bumpEdge fun b v => if b = true ∧ v = 1 then true else false) := by
  intro h
  let c : ((((singularSpectrum.obj twoAtZero).X 0 ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] :
      SSet.{0}) _⦋1⦌ :=
    ((((TopCat.toSSetObjEquiv (TopCat.of (twoAtZero.space 0)) (op ⦋1⦌)).symm
      (ContinuousMap.const _ ⟨true, Or.inl rfl⟩), SSet.stdSimplex.const 0 0 _), interval), interval)
  have h' := congrArg (fun v : (coherentMapsSpace (singularSpectrum.obj twoAtZero)
      (simplicialStabilisation.obj indiscrete)) _⦋0⦌ =>
    (v.homotopy 0).app (op ⦋1⦌) c) h
  have h'' := congrArg (fun u : ((singularSpectrum.obj indiscrete).X 1) _⦋1⦌ =>
      (TopCat.toSSetObjEquiv _ (op ⦋1⦌) u
        (stdSimplexHomeomorphUnitInterval.symm ⟨2⁻¹, by norm_num⟩) : TwoPoints).val)
    (injective_unit_indiscrete 1 (op ⦋1⦌) h')
  let t := stdSimplexHomeomorphUnitInterval.symm (⟨2⁻¹, by norm_num⟩ : I)
  have hd : ∀ i : Fin 2, (intervalWeight ((SSet.stdSimplex.map (SimplexCategory.δ i)).app (op ⦋1⦌)
      (SSet.stdSimplex.const 0 0 (op ⦋1⦌))) t : ℝ) = if i = 0 then 1 else 0 := by
    intro i
    let d : (Δ[1] : SSet.{0}) _⦋0⦌ := (SSet.stdSimplex.map (SimplexCategory.δ i)).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    have hd' : (SSet.stdSimplex.map (SimplexCategory.δ i)).app (op ⦋1⦌)
        (SSet.stdSimplex.const 0 0 (op ⦋1⦌)) =
          (Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op d := by
      refine (congrArg ((SSet.stdSimplex.map (SimplexCategory.δ i)).app (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.injective ?_)).trans (NatTrans.naturality_apply _ _ _)
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        Subsingleton.elim (α := Fin 1) _ _))
    rw [hd', intervalWeight_map, show _root_.stdSimplex.map _ t = _root_.stdSimplex.vertex
      (0 : Fin 1) from Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _]
    simp only [d, intervalWeight, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      _root_.stdSimplex.map_vertex]
    fin_cases i
    · simp [stdSimplexHomeomorphUnitInterval]; rfl
    · simp [stdSimplexHomeomorphUnitInterval]; rfl
  let q : Bool → I → Bool := fun b v => if b = true ∧ v = 1 then true else false
  have h₃ : bump q 0 true
      (intervalWeight ((SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app (op ⦋1⦌)
        (SSet.stdSimplex.const 0 0 (op ⦋1⦌))) t) (intervalWeight interval t)
        (intervalWeight interval t) = bump q 0 true
      (intervalWeight ((SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app (op ⦋1⦌)
        (SSet.stdSimplex.const 0 0 (op ⦋1⦌))) t) (intervalWeight interval t)
        (intervalWeight interval t) := h''
  have e0 : intervalWeight ((SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app (op ⦋1⦌)
      (SSet.stdSimplex.const 0 0 (op ⦋1⦌))) t = 1 := Subtype.ext ((hd 0).trans (if_pos rfl))
  have e1 : intervalWeight ((SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app (op ⦋1⦌)
      (SSet.stdSimplex.const 0 0 (op ⦋1⦌))) t = 0 :=
    Subtype.ext ((hd 1).trans (if_neg (by decide)))
  rw [e0, e1, intervalWeight_interval] at h₃
  have ht : intervalWeight interval.{0} t ≠ 0 ∧ intervalWeight interval.{0} t ≠ 1 := by
    rw [intervalWeight_interval]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simpa [t] using congrArg Subtype.val h
  rw [← intervalWeight_interval.{0} t] at h₃
  simp [bump, q, ht.1, ht.2] at h₃

end IndiscreteSpectrum

end CobordismProgram
