/-
Closure properties of the bounded derived category of coherent sheaves.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Coherent
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# The bounded derived category of coherent sheaves is triangulated

Having bounded coherent cohomology is invariant under isomorphisms, shifts and twists, holds for
coherent sheaves in one degree and, over Noetherian charts with flat restrictions, passes to the
third object of a distinguished triangle.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isBoundedCoherent_singleFunctor`
* `AlgebraicGeometry.GradedRingDiagram.isBoundedCoherent_derivedTwist`
* the instance `(isBoundedCoherent X).IsTriangulated`
-/

open CategoryTheory Limits Pretriangulated ZeroObject

noncomputable section

namespace DerivedCategory

variable {C₁ : Type*} [Category C₁] [Abelian C₁] [HasDerivedCategory C₁]
  {C₂ : Type*} [Category C₂] [Abelian C₂] [HasDerivedCategory C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor commutes with cohomology. -/
theorem nonempty_homology_mapDerivedCategory_iso (K : DerivedCategory C₁) (i : ℤ) :
    Nonempty ((homologyFunctor C₂ i).obj (F.mapDerivedCategory.obj K) ≅
      F.obj ((homologyFunctor C₁ i).obj K)) :=
  let K₀ := Q.objPreimage K
  ⟨(homologyFunctor C₂ i).mapIso (F.mapDerivedCategory.mapIso (Q.objObjPreimageIso K).symm ≪≫
      F.mapDerivedCategoryFactors.app K₀) ≪≫
    (homologyFunctorFactors C₂ i).app ((F.mapHomologicalComplex _).obj K₀) ≪≫
    (K₀.sc i).mapHomologyIso F ≪≫
    F.mapIso (((homologyFunctorFactors C₁ i).app K₀).symm ≪≫
      (homologyFunctor C₁ i).mapIso (Q.objObjPreimageIso K))⟩

/-- The cohomology of an object in one degree. -/
theorem nonempty_homology_singleFunctor_iso (M : C₁) (n i : ℤ) :
    Nonempty ((homologyFunctor C₁ i).obj ((singleFunctor C₁ n).obj M) ≅
      ((HomologicalComplex.single C₁ (ComplexShape.up ℤ) n).obj M).homology i) :=
  ⟨(homologyFunctor C₁ i).mapIso ((singleFunctorIsoCompQ C₁ n).app M) ≪≫
    (homologyFunctorFactors C₁ i).app _⟩

end DerivedCategory

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

open DerivedCategory

instance : (isBoundedCoherent X).IsClosedUnderIsomorphisms where
  of_iso {K L} e h := by
    obtain ⟨⟨a, b, hab⟩, hc⟩ := h
    exact ⟨⟨a, b, fun i hi => (hab i hi).of_iso ((homologyFunctor _ i).mapIso e.symm)⟩,
      fun i => (hc i).of_iso ((homologyFunctor _ i).mapIso e)⟩

/-- A coherent sheaf in one degree has bounded coherent cohomology. -/
theorem isBoundedCoherent_singleFunctor {M : X.Modules} (hM : IsCoherent M) (n : ℤ) :
    isBoundedCoherent X ((singleFunctor X.Modules n).obj M) := by
  have h0 (i : ℤ) (hi : i ≠ n) :
      IsZero (((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) n).obj M).homology i) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (HomologicalComplex.exactAt_single_obj _ _ _ _ hi)
  refine ⟨⟨n, n, fun i hi => ?_⟩, fun i => ?_⟩
  · exact (h0 i (by omega)).of_iso (nonempty_homology_singleFunctor_iso M n i).some
  · by_cases hi : i = n
    · subst hi
      exact hM.of_iso ((nonempty_homology_singleFunctor_iso M i i).some ≪≫
        HomologicalComplex.singleObjHomologySelfIso _ i M).symm
    · exact IsCoherent.of_isZero
        ((h0 i hi).of_iso (nonempty_homology_singleFunctor_iso M n i).some)

/-- The function underlying a sum of composites out of an open. -/
theorem Site.sum_comp_coe {U : P} {u : ℤ} {ι : Type*} [Fintype ι] {v : ι → ℤ} {A : X.Site}
    (hA : U ≤ A.pos) (c : ∀ j, (⟨U, u⟩ : X.Site) ⟶ ⟨U, v j⟩)
    (g : ∀ j, (⟨U, v j⟩ : X.Site) ⟶ A) :
    (∑ j, c j ≫ g j).1 = ∑ j, X.res hA (c j).1 * (g j).1 := by
  rw [Site.sum_coe]
  exact Finset.sum_congr rfl fun j _ => Site.comp_coe_eq (c j) (g j) hA

/-- Lowering the weights does not change the underlying function. -/
theorem Site.shiftWeight_map_coe (m : ℤ) {A B : X.Site} (f : A ⟶ B) :
    ((Site.shiftWeight m).map f).1 = f.1 :=
  Subtype.coe_mk f.1 _

/-- The underlying function of a morphism out of an open. -/
theorem Site.homMk_coe {U : P} {w : ℤ} {A : X.Site} (hA : U ≤ A.pos) {a : X.ring A.pos}
    (ha : a ∈ X.piece A.pos (A.wt - w)) : (Site.homMk hA ha).1 = a :=
  Subtype.coe_mk a _

/-- Renaming the source does not change the underlying function. -/
theorem Site.eqToHom_comp_coe {B B' A : X.Site} (hB : B = B') (g : B' ⟶ A) :
    (eqToHom hB ≫ g).1 = g.1 := by
  subst hB
  rw [eqToHom_refl, Category.id_comp]

/-- Recognising a lowered morphism by its underlying function. -/
theorem Site.eqToHom_comp_shiftWeight_map {m : ℤ} {B₀ B A : X.Site} (f : B ⟶ A)
    (h : B₀ = (Site.shiftWeight m).obj B) (g : B₀ ⟶ (Site.shiftWeight m).obj A)
    (hg : g.1 = f.1) : eqToHom h ≫ (Site.shiftWeight m).map f = g :=
  Subtype.ext (((Site.eqToHom_comp_coe h ((Site.shiftWeight m).map f)).trans
    (Site.shiftWeight_map_coe m f)).trans hg.symm)

/-- The action on a twist of a function on a generator. -/
theorem twist_map_eqToHom_apply (M : X.Modules) (m : ℤ) {B₀ B A : X.Site} (f : B ⟶ A)
    (h : B₀ = (Site.shiftWeight m).obj B) (g : B₀ ⟶ (Site.shiftWeight m).obj A)
    (hg : g.1 = f.1) (x : M.obj.obj B₀) :
    ((X.twist m).obj M).obj.map f (M.obj.map (eqToHom h) x) = M.obj.map g x :=
  (map_comp_elem M _ _ _).trans
    (congrArg (fun g => M.obj.map g x) (Site.eqToHom_comp_shiftWeight_map f h g hg))

/-- The twist of a coherent sheaf is coherent. -/
theorem IsCoherent.twist {M : X.Modules} (hM : IsCoherent M) (m : ℤ) :
    IsCoherent ((X.twist m).obj M) := fun U => by
  obtain ⟨a, b, w, v, x, c, h⟩ := hM U
  let e (i : Fin a) : (⟨U, w i⟩ : X.Site) ⟶ (Site.shiftWeight m).obj ⟨U, w i + m⟩ :=
    eqToHom (by simp [Site.shiftWeight])
  let c' (i : Fin a) (j : Fin b) : (⟨U, w i + m⟩ : X.Site) ⟶ ⟨U, v j + m⟩ :=
    Site.homMk le_rfl (a := (c i j).1) (by
      have := (c i j).2.1
      rwa [show v j + m - (w i + m) = v j - w i by ring])
  refine ⟨a, b, fun i => w i + m, fun j => v j + m, fun i => M.obj.map (e i) (x i), c',
    fun A hA => ?_⟩
  let A' : X.Site := (Site.shiftWeight m).obj A
  obtain ⟨hgen, hrel⟩ := h A' hA
  let up {u : ℤ} (f : (⟨U, u⟩ : X.Site) ⟶ A') : (⟨U, u + m⟩ : X.Site) ⟶ A :=
    Site.homMk hA (a := f.1) (by
      have := f.2.1
      rwa [show A.wt - (u + m) = A.wt - m - u by ring])
  let down {u : ℤ} (f : (⟨U, u + m⟩ : X.Site) ⟶ A) : (⟨U, u⟩ : X.Site) ⟶ A' :=
    Site.homMk (A := A') hA (a := f.1) (by
      have := f.2.1
      show f.1 ∈ X.piece A.pos (A.wt - m - u)
      rwa [show A.wt - m - u = A.wt - (u + m) by ring])
  have hup {u : ℤ} (f : (⟨U, u⟩ : X.Site) ⟶ A') : (up f).1 = f.1 := Site.homMk_coe _ _
  have hdown {u : ℤ} (f : (⟨U, u + m⟩ : X.Site) ⟶ A) : (down f).1 = f.1 := Site.homMk_coe _ _
  have hc' (i : Fin a) (j : Fin b) : (c' i j).1 = (c i j).1 := Site.homMk_coe _ _
  have hmap (i : Fin a) (f : (⟨U, w i + m⟩ : X.Site) ⟶ A) :
      ((X.twist m).obj M).obj.map f (M.obj.map (e i) (x i)) = M.obj.map (down f) (x i) := by
    exact twist_map_eqToHom_apply M m f _ (down f) (hdown f) (x i)
  refine ⟨fun y => ?_, fun f => ?_⟩
  · obtain ⟨f, hf⟩ := hgen y
    refine ⟨fun i => up (f i), Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hf⟩
    rw [hmap, show down (up (f i)) = f i from Subtype.ext ((hdown _).trans (hup _))]
  · rw [Finset.sum_congr rfl fun i _ => hmap i (f i)]
    refine (hrel fun i => down (f i)).trans ?_
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨fun j => up (g j), fun i => Subtype.ext ?_⟩
      rw [← hdown (f i), congrArg Subtype.val (hg i), Site.sum_comp_coe (A := A') hA (c i) g,
        Site.sum_comp_coe hA (c' i) fun j => up (g j)]
      simp only [hc', hup]
      exact Finset.sum_congr rfl fun j _ => rfl
    · rintro ⟨g, hg⟩
      refine ⟨fun j => down (g j), fun i => Subtype.ext ?_⟩
      rw [hdown (f i), congrArg Subtype.val (hg i), Site.sum_comp_coe hA (c' i) g,
        Site.sum_comp_coe (A := A') hA (c i) fun j => down (g j)]
      simp only [hc', hdown]
      exact Finset.sum_congr rfl fun j _ => rfl

/-- The twist keeps bounded coherent cohomology. -/
theorem isBoundedCoherent_derivedTwist {K : DerivedCategory X.Modules}
    (hK : isBoundedCoherent X K) (m : ℤ) :
    isBoundedCoherent X ((X.derivedTwist m).obj K) := by
  obtain ⟨⟨a, b, hab⟩, hc⟩ := hK
  have e (i : ℤ) := (nonempty_homology_mapDerivedCategory_iso (X.twist m) K i).some
  exact ⟨⟨a, b, fun i hi => ((X.twist m).map_isZero (hab i hi)).of_iso (e i)⟩,
    fun i => ((hc i).twist m).of_iso (e i).symm⟩

instance : (isBoundedCoherent X).ContainsZero where
  exists_zero := ⟨0, isZero_zero _,
    ⟨0, 0, fun i _ => (homologyFunctor _ i).map_isZero (isZero_zero _)⟩,
    fun i => IsCoherent.of_isZero ((homologyFunctor _ i).map_isZero (isZero_zero _))⟩

/-- Shifting keeps bounded coherent cohomology. -/
theorem isBoundedCoherent_shift {K : DerivedCategory X.Modules} (hK : isBoundedCoherent X K)
    (n : ℤ) : isBoundedCoherent X (K⟦n⟧) := by
  obtain ⟨⟨a, b, hab⟩, hc⟩ := hK
  have e (i : ℤ) : (homologyFunctor X.Modules i).obj (K⟦n⟧) ≅
      (homologyFunctor X.Modules (n + i)).obj K :=
    ((homologyFunctor X.Modules 0).shiftIso n i (n + i) rfl).app K
  exact ⟨⟨a - n, b - n, fun i hi => (hab (n + i) (by omega)).of_iso (e i)⟩,
    fun i => (hc (n + i)).of_iso (e i).symm⟩

instance : (isBoundedCoherent X).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ hK => isBoundedCoherent_shift hK n⟩

/-- The middle object of a distinguished triangle has bounded coherent cohomology if the other
two have. -/
theorem isBoundedCoherent_obj₂ [IsNoetherianFlat X] {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) (h₁ : isBoundedCoherent X T.obj₁) (h₃ : isBoundedCoherent X T.obj₃) :
    isBoundedCoherent X T.obj₂ := by
  obtain ⟨⟨a₁, b₁, hab₁⟩, hc₁⟩ := h₁
  obtain ⟨⟨a₃, b₃, hab₃⟩, hc₃⟩ := h₃
  refine ⟨⟨min a₁ a₃, max b₁ b₃, fun i hi => ?_⟩, fun i => ?_⟩
  · exact (HomologySequence.exact₂ T hT i).isZero_X₂
      ((hab₁ i (by omega)).eq_of_src _ _) ((hab₃ i (by omega)).eq_of_tgt _ _)
  · exact IsCoherent.of_exact _ _ _ _ (HomologySequence.exact₁ T hT (i - 1) i (by omega))
      (HomologySequence.exact₂ T hT i) (HomologySequence.exact₃ T hT i (i + 1) rfl)
      (hc₃ (i - 1)) (hc₁ i) (hc₃ i) (hc₁ (i + 1))

instance [IsNoetherianFlat X] : (isBoundedCoherent X).IsTriangulatedClosed₂ where
  ext₂' _ hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ (isBoundedCoherent_obj₂ hT h₁ h₃)

instance [IsNoetherianFlat X] : (isBoundedCoherent X).IsTriangulated where

end AlgebraicGeometry.GradedRingDiagram
