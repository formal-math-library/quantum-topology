import Canon.Bridge.Proofs.DerivedGeometry.ProductPreserving.Colimits
import Canon.DerivedGeometry.Derivation
import Canon.InfinityCat.PreservesLimits
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroTriangle
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# Limits of animated modules

Limits of functors to spaces that are taken vertex by vertex keep products, so the functors that
preserve finite products are closed under them: animated modules have small limits and the
inclusion into all functors to spaces preserves them.

## Main results

* `DerivedGeometry.animatedModules.exists_isFinalCone`: small limits of animated modules, with
  their values.
* `DerivedGeometry.animatedModules.hasSmallLimits`: animated modules have small limits.
* `DerivedGeometry.preservesSmallLimits_squareZeroTriangle`: the triangle of the trivial
  square-zero extension preserves them.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat InfinityCat.DiscreteDiagram CoherentNerve.Subdiagram

noncomputable section

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- A limit taken object by object of functors that preserve finite products preserves them. -/
theorem IsProductPreservingModule.of_isFinalCone {k : Type u} [CommRing k] {K : SSet.{u + 1}}
    {h : K ⊗ Δ[1] ⟶ (ihom (opIndex (PolynomialModuleCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}}
    {x : ((ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (h₀ : ι₀ ≫ h = SSet.const x)
    (hx : ∀ i, IsFinalCone (h ≫ SSet.evalAt _ i) ((SSet.evalAt _ i).app _ x))
    (hq : ∀ l, IsProductPreservingModule k (SSet.homOfVertex ((ι₁ ≫ h).app _ l))) :
    IsProductPreservingModule k (SSet.homOfVertex x) := by
  let P : ULift.{u} (PolynomialModuleCat k × PolynomialModuleCat k) →
      ProductShape (PolynomialModuleCat k) := fun t =>
    ⟨_, _, _, PolynomialModuleCat.inl t.down.1 t.down.2, PolynomialModuleCat.inr t.down.1 t.down.2⟩
  let pt : PUnit.{u + 1} → PolynomialModuleCat k := fun _ => ⟨⟨0⟩, 0⟩
  obtain ⟨h₁, h₂⟩ := ProductPreserving.mem_functors_of_isFinalCone P pt h₀ hx fun l =>
    ⟨fun t => (hq l).2 _ _, fun _ => (hq l).1⟩
  exact ⟨h₂ PUnit.unit, fun M N => h₁ ⟨(M, N)⟩⟩

variable {k : Type u} [CommRing k]

/-- **Animated modules have small limits, taken object by object.** -/
theorem animatedModules.exists_isFinalCone {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n))
    (q : K ⟶ animatedModules k) :
    ∃ (h : K ⊗ Δ[1] ⟶ animatedModules k) (x : (animatedModules k) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = SSet.const x ∧ IsFinalCone h x ∧
        ∀ i, IsFinalCone ((h ≫ animatedModules.ι k) ≫ SSet.evalAt _ i)
          ((SSet.evalAt _ i).app _ ((animatedModules.ι k).app _ x)) := by
  obtain ⟨h, x, h₁, h₀, hh, hi⟩ :=
    exists_isFinalCone_functors_kanComplexNerve hK (q ≫ animatedModules.ι k)
  have hq : ∀ l, IsProductPreservingModule k (SSet.homOfVertex ((ι₁ ≫ h).app _ l)) := fun l => by
    rw [h₁]
    have := (q.app _ l).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at this
    exact this
  have hx := IsProductPreservingModule.of_isFinalCone h₀ hi hq
  have hfull : IsFullInclusion (animatedModules.ι k) :=
    SSet.isFullInclusion_infinityCat_fullSubcomplex _
  have hmem : ∀ v : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌,
      ∃ y : (animatedModules k) _⦋0⦌, (animatedModules.ι k).app _ y = h.app _ v := by
    rintro ⟨l, t⟩
    obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    fin_cases j
    · refine ⟨⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff x).2 hx⟩, ?_⟩
      refine (SSet.const_app_vertex x l).symm.trans ?_
      exact (congrArg (fun φ : K ⟶ _ => φ.app _ l) h₀).symm.trans (congrArg (h.app _)
          (Prod.ext rfl (SSet.const_app_vertex (Z := K)
            (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) l)))
    · refine ⟨q.app _ l, ?_⟩
      exact (congrArg (fun φ : K ⟶ _ => φ.app _ l) h₁).symm.trans (congrArg (h.app _)
        (Prod.ext rfl (SSet.const_app_vertex (Z := K)
          (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) l)))
  obtain ⟨h', rfl⟩ := hfull.exists_lift h hmem
  let x' : (animatedModules k) _⦋0⦌ := ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff x).2 hx⟩
  have := hfull.mono
  refine ⟨h', x', ?_, ?_, IsFinalCone.of_isFullInclusion hfull (x := x') hh, hi⟩
  · rw [← cancel_mono (animatedModules.ι k)]
    exact (Category.assoc _ _ _).trans h₁
  · rw [← cancel_mono (animatedModules.ι k)]
    exact (Category.assoc _ _ _).trans (h₀.trans (const_comp x' (animatedModules.ι k)).symm)

/-- Animated modules have small limits. -/
theorem animatedModules.hasSmallLimits : HasSmallLimits.{u} (animatedModules k) := by
  intro K hK p
  obtain ⟨h, x, h₁, h₀, hh, -⟩ := animatedModules.exists_isFinalCone hK p
  obtain ⟨c, rfl, rfl⟩ := exists_coneCylinder_eq h x h₀ h₁
  exact ⟨c, (isLimitCone_iff_isFinalCone c).2 hh⟩

/-- The values of the triangle of the square-zero extension are values of the pair. -/
theorem squareZeroTriangle_evalAt (i : Fin 3) (a : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌) :
    (squareZeroTriangle k ≫ SSet.evalAt _ (stdSimplex.obj₀Equiv.symm i)) ≫ SSet.evalAt _ a =
      animatedModules.ι k ≫ SSet.evalAt _ ((nerveMap ((squareZeroChain k).obj i) :
        opIndex (PolynomialAlgebraCat k) ⟶ opIndex (PolynomialModuleCat k)).app _ a) := by
  rw [squareZeroTriangle_vertex, Category.assoc, pre_app_comp_evalAt]

/-- **The triangle of the trivial square-zero extension preserves small limits.** -/
theorem preservesSmallLimits_squareZeroTriangle :
    InfinityCat.PreservesSmallLimits.{u} (squareZeroTriangle k) := by
  intro K hK p c hc
  refine ⟨(coneSpaceMap (squareZeroTriangle k) p).app _ c, coneApex_coneSpaceMap _ p c,
    coneLegs_coneSpaceMap _ p c, (isLimitCone_iff_isFinalCone _).2 ?_⟩
  rw [coneCylinder_coneSpaceMap, coneApex_coneSpaceMap]
  obtain ⟨h, x, h₁, h₀, hh, hi⟩ := animatedModules.exists_isFinalCone hK p
  refine IsFinalCone.comp_of_comp (squareZeroTriangle k) ((ι₁_coneCylinder c).trans h₁.symm)
    (ι₀_coneCylinder c) h₀ ((isLimitCone_iff_isFinalCone c).1 hc) hh
    (isFinalCone_of_evalAt fun i => isFinalCone_of_evalAt fun a => ?_)
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  have e := squareZeroTriangle_evalAt (k := k) i a
  have := hi ((nerveMap ((squareZeroChain k).obj i) :
    opIndex (PolynomialAlgebraCat k) ⟶ opIndex (PolynomialModuleCat k)).app _ a)
  rw [Category.assoc h] at this
  refine cast ?_ this
  exact congrArg₂ IsFinalCone
    (((congrArg (h ≫ ·) e).symm.trans (Category.assoc _ _ _).symm).trans
      (congrArg (· ≫ _) (Category.assoc _ _ _).symm))
    (congrArg (fun φ => φ.app _ x) e).symm

end DerivedGeometry

end
