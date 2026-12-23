/-
Pushing a larger surface into a smaller one, for classes of ribbon graphs up to motions of space
and smooth families of ribbon graphs.
-/
import Canon.Lemmas.FurtherNotions.BorderedSurface.Inward
import Canon.Published3.RibbonGraph.IsotopyCategory

/-!
# Isotopic ribbon graphs over a neighbourhood of a surface

Let an isotopy of a surface push the open set `V` into the open set `U` inside it, and `U` into
itself. Ribbon graphs over `U` that are isotopic over `V` are isotopic over `U`, where an isotopy
may be a motion of space or a smooth family of ribbon graphs, in which the ribbons slide along the
coupons.

## Main statements

* `ComplementaryLemmas.mk_map_eq_mk_map`: an embedding of surfaces carries isotopic ribbon graphs to
  isotopic ones.
* `ComplementaryLemmas.mk_eq_mk_of_inclusion`: isotopies over a neighbourhood.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace RibbonGraphB
open Published3
open FurtherNotions.RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace ComplementaryLemmas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Map

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]
  {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Ribbon graphs that a motion of space carries onto one another are isotopic. -/
theorem mk_eq_mk_of_isomorphic {E E' : SurfaceDiagram U A B} (h : E.Isomorphic E') :
    RibbonIsotopyCat.mk E = RibbonIsotopyCat.mk E' :=
  CategoryTheory.Quotient.sound _ (stackRel_iso (V := DiagramQuiver U C) (Or.inl h))

/-- The images of isotopic ribbon graphs under an embedding of surfaces are isotopic. -/
theorem mk_map_eq_mk_map [T2Space N] {E E' : SurfaceDiagram U A B}
    (h : RibbonIsotopyCat.mk E = RibbonIsotopyCat.mk E') (f : M → N) (V : Opens N)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ V) (hinj : Injective f)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    RibbonIsotopyCat.mk (E.map f V hf hV hinj.injOn fun p _ => hdet p) =
      RibbonIsotopyCat.mk (E'.map f V hf hV hinj.injOn fun p _ => hdet p) := by
  let P : Paths (DiagramQuiver U C) ⥤ RibbonIsotopyCat V C := Paths.lift
    { obj := fun X => RibbonIsotopyCat.of (SurfaceBoundary.map X f V hV hinj.injOn
        fun p _ => injective_of_det_pos (hdet p))
      map := fun T => RibbonIsotopyCat.mk
        (SurfaceDiagram.map T f V hf hV hinj.injOn fun p _ => hdet p) }
  have hP : ∀ {X Y : DiagramQuiver U C} (T : X ⟶ Y), P.map ((Paths.of _).map T) =
      RibbonIsotopyCat.mk (SurfaceDiagram.map T f V hf hV hinj.injOn fun p _ => hdet p) :=
    fun T => Paths.lift_toPath _ T
  have hrel : ∀ (X Y : Paths (DiagramQuiver U C)) (p q : X ⟶ Y),
      ribbonIsotopyRel U C p q → P.map p = P.map q := fun X Y p q r => by
    refine map_eq_of_stackRel P ?_ ?_ ?_ r
    · intro X Y D D' r
      rw [hP, hP]
      exact CategoryTheory.Quotient.sound _ (stackRel_iso (V := DiagramQuiver V C)
        (r.imp (fun r => r.map f V hf hV hinj hdet) fun r =>
          SurfaceDiagram.isDeformationStep_map r f V hf hV _ _))
    · intro X Y Z D D' D'' r
      rw [hP, hP, hP]
      exact ((Quotient.functor _).map_comp _ _).symm.trans (CategoryTheory.Quotient.sound _
        (stackRel_stack (V := DiagramQuiver V C) (SurfaceDiagram.IsStack.map f V hf hV _ _ r)))
    · intro X D r
      rw [hP]
      exact (CategoryTheory.Quotient.sound _ (stackRel_unit (V := DiagramQuiver V C)
        (SurfaceDiagram.IsVertical.map f V hf hV _ _ r))).trans ((Quotient.functor _).map_id _)
  have k := congrArg (CategoryTheory.Quotient.lift _ P hrel).map h
  exact (hP (X := A) (Y := B) E).symm.trans (k.trans (hP (X := A) (Y := B) E'))

end Map

variable [T2Space M] {U V : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Ribbon graphs with the figures of isotopic ribbon graphs over the same points are isotopic. -/
theorem mk_eq_mk_of_figures {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hA : A' = A) (hB : B' = B)
    {T T' : SurfaceDiagram U A' B'} (h : RibbonIsotopyCat.mk T = RibbonIsotopyCat.mk T')
    {D D' : SurfaceDiagram U A B} (e : D.figure = T.figure) (e' : D'.figure = T'.figure) :
    RibbonIsotopyCat.mk D = RibbonIsotopyCat.mk D' := by
  subst hA hB
  exact (mk_eq_mk_of_isomorphic (Checks.SkeinCategory.isomorphic_of_figure_eq e.symm)).trans
    (h.trans (mk_eq_mk_of_isomorphic (Checks.SkeinCategory.isomorphic_of_figure_eq e')))

/-- **Isotopies over a neighbourhood.** Let an isotopy of the surface push the open set `V` into the
open set `U` inside it, and `U` into itself. Ribbon graphs over `U` that are isotopic over `V` are
isotopic over `U`. -/
theorem mk_eq_mk_of_inclusion {F : ℝ → M → M}
    (hF : IsEmbeddingIsotopy F (⊤ : Opens M) (⊤ : Opens M)) (h0 : ∀ p, F 0 p = p)
    (hU : ∀ t, ∀ p ∈ U, F t p ∈ U) (hV : ∀ p ∈ V, F 1 p ∈ U) (hUV : U ≤ V)
    {T T' : SurfaceDiagram U A B}
    (h : RibbonIsotopyCat.mk (T.inclusion hUV) = RibbonIsotopyCat.mk (T'.inclusion hUV)) :
    RibbonIsotopyCat.mk T = RibbonIsotopyCat.mk T' := by
  have hFU : IsEmbeddingIsotopy F U U := ⟨hF.contMDiff, fun t _ => hU t,
    fun t ht => (hF.injOn t ht).mono fun _ _ => trivial, fun t ht p _ => hF.det_pos t ht p trivial⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinj : Injective (F 1) := fun p q hpq =>
    hF.injOn 1 m1 (show p ∈ ((⊤ : Opens M) : Set M) from trivial) trivial hpq
  let Q : CategoryTheory.Quotient (ribbonRel U C) ⥤ RibbonIsotopyCat U C :=
    CategoryTheory.Quotient.lift _ (Quotient.functor _) fun _ _ _ _ r => map_eq_of_stackRel _
      (fun r => CategoryTheory.Quotient.sound _ (stackRel_iso (Or.inl r)))
      (fun r => ((Quotient.functor _).map_comp _ _).symm.trans
        (CategoryTheory.Quotient.sound _ (stackRel_stack r)))
      (fun r => (CategoryTheory.Quotient.sound _ (stackRel_unit r)).trans
        ((Quotient.functor _).map_id _)) r
  let G := Free.lift ℤ (Q ⋙ Free.embedding ℤ (RibbonIsotopyCat U C))
  have hG : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (D : SurfaceDiagram U X Y),
      G.map (D.toHom ℤ) = (Free.embedding ℤ _).map (RibbonIsotopyCat.mk D) := fun D =>
    (Free.lift_map_single _ _ _ _).trans (one_smul _ _)
  have hemb : ∀ {X Y : RibbonIsotopyCat U C} {f g : X ⟶ Y},
      (Free.embedding ℤ _).map f = (Free.embedding ℤ _).map g → f = g := fun h =>
    Finsupp.single_left_injective one_ne_zero h
  have e1 : ∀ D : SurfaceDiagram U A B, (D.mapLevel hFU (isLevelChange_const m1)).figure =
      ((D.inclusion hUV).map (F 1) U (hF.contMDiff_apply 1) hV hinj.injOn
        fun p _ => hF.det_pos 1 m1 p trivial).figure := fun D => by
    rw [SurfaceDiagram.figure_mapLevel, SurfaceDiagram.figure_map]
    exact (SurfaceFigure.map_eq_across _ fun p =>
      (hF.contMDiff_apply 1).mdifferentiableAt (by simp)).symm
  have e0 : ∀ D : SurfaceDiagram U A B, D.figure =
      (D.mapLevel hFU (isLevelChange_const m0)).figure := fun D => by
    rw [SurfaceDiagram.figure_mapLevel, SurfaceFigure.across_eq_mapSpace,
      show levelMap F (fun _ => 0) id = fun y : M × ℝ => y from
        funext fun y => Prod.ext (h0 y.1) rfl]
    exact (SurfaceFigure.mapSpace_id _).symm
  have hA0 : ∀ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, hFU.image m0 X = X := fun X =>
    SurfaceBoundary.ext_pts <| by
      rw [IsEmbeddingIsotopy.image]
      simp [SurfaceBoundary.map, show F 0 = id from funext h0]
  have k1 : RibbonIsotopyCat.mk (T.mapLevel hFU (isLevelChange_const m1)) =
      RibbonIsotopyCat.mk (T'.mapLevel hFU (isLevelChange_const m1)) :=
    (mk_eq_mk_of_isomorphic (Checks.SkeinCategory.isomorphic_of_figure_eq (e1 T).symm)).trans
      ((mk_map_eq_mk_map h (F 1) U (hF.contMDiff_apply 1) hV hinj fun p =>
        hF.det_pos 1 m1 p trivial).trans
      (mk_eq_mk_of_isomorphic (Checks.SkeinCategory.isomorphic_of_figure_eq (e1 T'))))
  have nat := fun D : SurfaceDiagram U A B => (G.map_comp _ _).symm.trans
    ((congrArg G.map (SurfaceRibbonCat.toHom_mapLevel_comp_track ℤ hFU D)).trans
      (G.map_comp _ _))
  have k0 : RibbonIsotopyCat.mk (T.mapLevel hFU (isLevelChange_const m0)) =
      RibbonIsotopyCat.mk (T'.mapLevel hFU (isLevelChange_const m0)) := by
    refine hemb ?_
    rw [← hG, ← hG]
    refine (cancel_mono (G.map (SurfaceRibbonCat.trackIso ℤ hFU B).hom)).1 ((nat T).trans
      (Eq.trans ?_ (nat T').symm))
    rw [hG, hG, k1]
  exact mk_eq_mk_of_figures (hA0 A) (hA0 B) k0 (e0 T) (e0 T')

end ComplementaryLemmas

end
