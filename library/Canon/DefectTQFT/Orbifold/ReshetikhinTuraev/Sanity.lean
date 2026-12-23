import Canon.DefectTQFT.Orbifold.CrossingCategory.Sanity
import Canon.DefectTQFT.Orbifold.DualGraph.Sanity
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev
import Canon.DefectTQFT.RT.Theory.Sanity
import Canon.Lemmas.Checks.OrbifoldTheory
import Canon.Lemmas.DefectTQFT.Orbifold.EmptyFoams
import Canon.Lemmas.DefectTQFT.Orbifold.EmptyTriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.PointedRibbonisation
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Removal
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.FurtherTheory.DefectTQFT.ClosedTriangulation
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.Supplements.OrbifoldSphere.TwoDatum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.FurtherNotions.SphereFoamChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.StateSum
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.PointedTwoPow
import Canon.Models.FurtherTheorems.GeneralisedOrbifolds.SumPunctures
import Canon.Models.FurtherTheorems.GeneralisedOrbifolds.UnitDatum

/-!
# Tests for orbifolds of Reshetikhin–Turaev theories

The space of a surface is a limit, and the colimit and the image of the maps of the triangulated
cylinders as well; glued bordisms go to composites, and one triangulation of a disjoint union fixes
the monoidal structure.  So an orbifold is determined by the datum and the theory up to exactly one
monoidal isomorphism, and a scaled map breaks it.  It exists as soon as the state sums do not depend
on the triangulations inside the bordisms and respect cylinders and unions.  The number of a closed
bordism is the state sum over each of its triangulations; on bordisms without points it is the
number of the theory.  The foam dual to the boundary of the 4-simplex gives the 3-sphere its number
in the orbifold by the unit object, which is that of the theory, and in the orbifold by the group of
order two, which is half of it.  For data on lines the state sum of the 3-sphere is the inverse of
the twist, whatever the weight of a surface is.

An isomorphism to a second theory keeps the numbers of all closed bordisms, hence the anomaly.  So
an orbifold of a semion theory is isomorphic neither to the semion theory of the other square root
of `2` nor to the theory of vector spaces.  An isomorphic pair is in
`OrbifoldRTTheory.exists_isMonoidallyIsomorphic_twoDatum`: the toric code is an orbifold of the
theory of vector spaces.  There is at most one isomorphism when the plain bordisms span the spaces,
as bordisms with graphs always do.  Unions and unit fix its scale, and the exchange of the two parts
of a union is respected.
-/

noncomputable section

universe v u u'

namespace DefectTQFT.OrbifoldRTTheorySanity

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR FurtherTheory.Renumbering TensorCat
open FurtherTheory.BordismStateSum (nonempty_orderedTriangulation)
open FurtherTheory.GraphRestriction ReshetikhinTuraev.GraphTQFTTest RTTheoryTest

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r}

/-- The surface with the points dual to the triangulation `τ`, of the colour `T`. -/
abbrev dualPoints (D : SpecialOrbifoldDatum k θ) (S : BordismB.ExtendedSurface)
    (τ : OrderedTriangulation S.surface) : DecoratedSurface C :=
  surfaceWithDualPoints D S τ

/-- The graph `G` is a ribbonisation of the foam dual to the triangulation `t`. -/
abbrev IsFoam (D : SpecialOrbifoldDatum k θ) {S S' : BordismB.ExtendedSurface}
    {W : BordismB S.surface S'.surface} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} (t : BordismTriangulation W τ τ')
    (G : CobordismGraph (S := dualPoints D S τ) (S' := dualPoints D S' τ') W) : Prop :=
  D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) G

/-- A map into the space of a surface is determined by what follows in the spaces of the dual
surfaces. -/
theorem hom_ext (O : OrbifoldRTTheory D Z) {S : BordismB.ExtendedSurface} {V : ModuleCat.{v} k}
    {f g : V ⟶ O.obj S} (h : ∀ τ, f ≫ O.incl S τ = g ≫ O.incl S τ) : f = g :=
  (O.existsUnique_lift S V (fun τ => g ≫ O.incl S τ) fun τ τ' =>
    let ⟨hfoam, hincl⟩ := O.incl_transition S τ τ'
    ⟨hfoam, fun t G hG =>
      (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (hincl t G hG))⟩).unique h fun _ => rfl

/-- The space of a surface lies in that of the surface with the dual points of any triangulation. -/
theorem mono_incl (O : OrbifoldRTTheory D Z) (S : BordismB.ExtendedSurface)
    (τ : OrderedTriangulation S.surface) : Mono (O.incl S τ) := by
  refine ⟨fun f g hfg => hom_ext O fun σ => ?_⟩
  obtain ⟨⟨t, G, hG⟩, h⟩ := O.incl_transition S τ σ
  rw [← h t G hG, ← Category.assoc, hfg, Category.assoc]

/-- The maps of an orbifold are determined by the maps to the spaces for the triangulations. -/
theorem map_comp_eq (O O' : OrbifoldRTTheory D Z)
    (j : ∀ S, O.obj S ⟶ O'.obj S) (hj : ∀ S τ, j S ≫ O'.incl S τ = O.incl S τ)
    {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S') :
    O.map W ≫ j S' = j S ≫ O'.map W := by
  obtain ⟨τ⟩ := nonempty_orderedTriangulation S.surface
  refine hom_ext O' fun τ' => ?_
  obtain ⟨⟨t, G, hG⟩, h⟩ := O.map_incl W τ τ'
  rw [Category.assoc, hj, Category.assoc, h t G hG, (O'.map_incl W τ τ').2 t G hG,
    ← Category.assoc, hj]

/-- A map of an orbifold that is not zero, scaled by a number other than `1`, is the map of no
orbifold with the same inclusions. -/
theorem not_map_scaled (O O' : OrbifoldRTTheory D Z)
    (j : ∀ S, O.obj S ≅ O'.obj S) (hj : ∀ S τ, (j S).hom ≫ O'.incl S τ = O.incl S τ)
    {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S') (hW : O.map W ≠ 0) (c : k)
    (hc : c ≠ 1) : O'.map W ≠ (j S).inv ≫ (c • O.map W) ≫ (j S').hom := by
  intro h
  have e := map_comp_eq O O' (fun S => (j S).hom) hj W
  rw [h, Iso.hom_inv_id_assoc, Linear.smul_comp] at e
  have e' : (1 - c) • O.map W = 0 := by
    rw [← cancel_mono (j S').hom, Linear.smul_comp, sub_smul, one_smul, ← e, sub_self,
      Limits.zero_comp]
  exact hW ((smul_eq_zero.1 e').resolve_left (sub_ne_zero.2 hc.symm))

/-- The cylinder over every surface goes to the identity. -/
theorem map_cylinder (O : OrbifoldRTTheory D Z) (S : BordismB.ExtendedSurface) :
    O.map (⟨BordismB.cylinder S.surface, 0⟩ : ExtendedBordismB S S) = 𝟙 (O.obj S) := by
  obtain ⟨τ⟩ := nonempty_orderedTriangulation S.surface
  refine hom_ext O fun τ' => ?_
  obtain ⟨⟨t, G, hG⟩, h⟩ := O.incl_transition S τ τ'
  rw [(O.map_incl _ τ τ').2 t G hG, h t G hG, Category.id_comp]

/-- The maps `p` are a colimit of the maps `Ψ`: they are compatible with them, and compatible maps
into a space are exactly one map after `p`. -/
def IsColimitOf {ι : Type*} {X : ι → ModuleCat.{v} k} {Y : ModuleCat.{v} k}
    (Ψ : ∀ i j, X i ⟶ X j) (p : ∀ i, X i ⟶ Y) : Prop :=
  (∀ i j, Ψ i j ≫ p j = p i) ∧ ∀ (V : ModuleCat.{v} k) (f : ∀ i, X i ⟶ V),
    (∀ i j, Ψ i j ≫ f j = f i) → ∃! g : Y ⟶ V, ∀ i, p i ≫ g = f i

/-- **Limit, colimit and image agree.**  When the maps `Ψ` of the triangulated cylinders over a
surface depend on the triangulations of the ends alone and compose, as the source proves, the space
of the surface is their colimit under maps `p`, and `Ψ` is `p` followed by the inclusion of the
space.  So the space is the image of each idempotent `Ψ`. -/
theorem exists_isColimit (O : OrbifoldRTTheory D Z) (S : BordismB.ExtendedSurface)
    {Ψ : ∀ τ τ' : OrderedTriangulation S.surface,
      Z.obj (dualPoints D S τ) ⟶ Z.obj (dualPoints D S τ')}
    (hΨ : ∀ τ τ', OrbifoldRTTheory.ForStateSums Z.map D
      (⟨BordismB.cylinder S.surface, 0⟩ : ExtendedBordismB S S) τ τ' fun Φ => Φ = Ψ τ τ')
    (hcomp : ∀ τ τ' τ'', Ψ τ τ' ≫ Ψ τ' τ'' = Ψ τ τ'') :
    ∃ p : ∀ τ, Z.obj (dualPoints D S τ) ⟶ O.obj S,
      IsColimitOf Ψ p ∧ (∀ τ τ', p τ ≫ O.incl S τ' = Ψ τ τ') ∧
        ∀ τ, LinearMap.range (O.incl S τ).hom = LinearMap.range (Ψ τ τ).hom := by
  have key : ∀ τ τ', O.incl S τ ≫ Ψ τ τ' = O.incl S τ' := fun τ τ' => by
    obtain ⟨⟨t, G, hG⟩, h⟩ := hΨ τ τ'
    rw [← h t G hG]
    exact (O.incl_transition S τ τ').2 t G hG
  choose p hp _ using fun τ => O.existsUnique_lift S _ (Ψ τ) fun τ' τ'' =>
    ⟨(hΨ τ' τ'').1, fun t G hG => by
      rw [(hΨ τ' τ'').2 t G hG]
      exact hcomp τ τ' τ''⟩
  have h : ∀ τ, O.incl S τ ≫ p τ = 𝟙 _ := fun τ => hom_ext O fun τ' => by
    rw [Category.assoc, hp, key, Category.id_comp]
  obtain ⟨τ₀⟩ := nonempty_orderedTriangulation S.surface
  refine ⟨p, ⟨fun τ τ' => hom_ext O fun σ => ?_, fun V f hf => ⟨O.incl S τ₀ ≫ f τ₀, fun τ => ?_,
    fun g hg => ?_⟩⟩, hp, fun τ => le_antisymm ?_ ?_⟩
  · rw [Category.assoc, hp, hp, hcomp]
  · rw [← Category.assoc, hp, hf]
  · rw [← hg τ₀, ← Category.assoc, h, Category.id_comp]
  · rintro _ ⟨x, rfl⟩
    exact ⟨(O.incl S τ).hom x, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (key τ τ)) x⟩
  · rw [← hp τ τ]
    rintro _ ⟨x, rfl⟩
    exact ⟨(p τ).hom x, rfl⟩

/-- The graph without ribbons of a bordism between empty surfaces, read between two equal
decorated surfaces. -/
theorem eqToHom_comp_map_plain (Z : RTTheory k θ r) {X : DecoratedSurface C}
    (hX : (DecoratedSurface.empty : DecoratedSurface C) = X) (hm : X.marks = ∅)
    (W : BordismB ExtendedSurface.empty.surface ExtendedSurface.empty.surface)
    (W' : BordismB X.surface X.surface) (hW : HEq W W') (n : ℤ) :
    eqToHom (congrArg Z.obj hX) ≫ Z.map (DecoratedCobordism.plain hm hm W' n) =
      Z.map (DecoratedCobordism.plain (S := DecoratedSurface.empty)
        (S' := DecoratedSurface.empty) rfl rfl W n) ≫ eqToHom (congrArg Z.obj hX) := by
  subst hX
  obtain rfl := eq_of_heq hW
  simp

omit [BraidedCategory C] [Preadditive C] in
/-- A decorated cobordism of weight `0` without points is a mapping cylinder. -/
theorem isMappingCylinder_of_isEmpty {X Y : DecoratedSurface C} (M : DecoratedCobordism X Y)
    [IsEmpty Y.surface.carrier] [IsEmpty M.toBordismB.carrier] (hM : M.weight = 0)
    (f : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier) : M.IsMappingCylinder f := by
  have : IsEmpty X.surface.carrier := ⟨fun x => isEmptyElim (f x)⟩
  refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
            contMDiff_toFun := fun x => isEmptyElim x
            contMDiff_invFun := fun x => isEmptyElim x.2 },
    ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _,
      1, one_pos, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩, Prod.ext ?_ ?_, hM⟩
  · ext z
    exact isEmptyElim z.1
  · ext w
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)

/-- The unit law of the theory at the empty surface, read between equal decorated surfaces. -/
theorem unit_μ_map_plain (Z : RTTheory k θ r) {X Y : DecoratedSurface C}
    (hX : (DecoratedSurface.empty : DecoratedSurface C) = X) (hY : X.sum X = Y)
    (hm : X.marks = ∅) (hm' : Y.marks = ∅) (W : BordismB Y.surface X.surface)
    (hW : IsEmpty W.carrier) :
    ((Z.unit.hom ≫ eqToHom (congrArg Z.obj hX)) ▷ Z.obj X) ≫ (Z.μ X X).hom ≫
      eqToHom (congrArg Z.obj hY) ≫ Z.map (DecoratedCobordism.plain hm' hm W 0) =
        (λ_ (Z.obj X)).hom := by
  subst hX hY
  have : IsEmpty (DecoratedCobordism.plain hm' hm W 0).toBordismB.carrier := hW
  rw [Z.isGraphTQFT.1.left_unitality _ (DecoratedCobordism.plain hm' hm W 0)
    (isMappingCylinder_of_isEmpty _ rfl _)]
  simp

omit [BraidedCategory C] [Preadditive C] in
/-- A cobordism to the empty surface, glued to the empty cobordism of weight `n`, gets the weight
`n` more. -/
theorem isGluing_empty {X : DecoratedSurface C}
    (M : DecoratedCobordism X (DecoratedSurface.empty : DecoratedSurface C)) (n : ℤ) :
    M.IsGluing (DecoratedCobordism.empty n) ⟨M.toBordismB, M.graph, M.weight + n⟩ := by
  have hE : IsEmpty (DecoratedCobordism.empty (C := C) n).toBordismB.carrier :=
    DecoratedCobordism.isEmpty_carrier_empty n
  have h0 : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
    inferInstanceAs (IsEmpty Empty)
  have hg : BordismB.IsGluing M.toBordismB (DecoratedCobordism.empty (C := C) n).toBordismB
      M.toBordismB id fun w => isEmptyElim w :=
    BordismB.IsGluing.mk continuous_id (continuous_of_const fun w => isEmptyElim w)
      Function.injective_id (fun w => isEmptyElim w) (by simp) (fun _ w => isEmptyElim w)
      (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
      (fun w _ => M.toBordismB.orientation.preservesAt_id w) (fun w => isEmptyElim w)
      (fun w => isEmptyElim w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
  have hfig : (DecoratedCobordism.empty (C := C) n).graph.figure = (∅, ∅) :=
    CobordismGraph.figure_withoutRibbons rfl rfl _
  have hsup : (DecoratedCobordism.empty (C := C) n).graph.support = ∅ :=
    CobordismGraph.support_withoutRibbons rfl rfl _
  obtain ⟨β, hβ, -⟩ := (DecoratedSurface.empty : DecoratedSurface C).surface
    |>.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
  refine ⟨id, fun w => isEmptyElim w, hg, ?_, ?_, ?_, β, hβ, ?_⟩
  · rw [hsup, Set.image_empty, Set.union_empty, Set.image_id]
  · rw [BordismFigure.map_id_eq, hfig]
    ext z
    simp [BordismFigure.map]
  · rw [BordismFigure.map_id_eq, hfig]
    simp [BordismFigure.map]
  · have hsub : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
        (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) := by
      have := AlgebraicTopology.isEmpty_singularSimplex
        (X := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) 1
      unfold AlgebraicTopology.singularCohomologyB
      infer_instance
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    rfl

/-- The empty cobordism of weight `1` has the anomaly `r / Δ` of a theory as its number. -/
theorem map_empty_one [IsAlgClosed k] (Z : RTTheory k θ r) :
    Z.unit.hom ≫ Z.map (DecoratedCobordism.empty 1) ≫ Z.unit.inv =
      (r / gaussSum k θ (-1)) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  obtain ⟨⟨hθ, hS⟩, hr⟩ := isModular_of_theory Z
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hθ.premodularDim_ne_zero (k := k) (by rw [← hr]; simp)
  have h := Z.isGraphTQFT.1.map_comp _ _ _ (isGluing_empty (voidSphere C 0) 1)
  have h0 := map_voidSphere hθ hS hr Z.isGraphTQFT 0
  have h1 := map_voidSphere hθ hS hr Z.isGraphTQFT 1
  rw [zpow_zero, one_mul] at h0
  rw [zpow_one] at h1
  have e : Z.unit.hom ≫ Z.map (voidSphere C 1) ≫ Z.unit.inv =
      (Z.unit.hom ≫ Z.map (voidSphere C 0) ≫ Z.unit.inv) ≫
        Z.unit.hom ≫ Z.map (DecoratedCobordism.empty 1) ≫ Z.unit.inv := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (Z.map (voidSphere C 0))]
    exact congrArg (fun f => Z.unit.hom ≫ f ≫ Z.unit.inv) h
  rw [h0, h1, Linear.smul_comp, Category.id_comp, mul_comm, mul_smul] at e
  exact smul_right_injective _ (inv_ne_zero hr0) e.symm

variable {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
  [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k}

/-- The restriction of a theory of graphs to surfaces without marked points and bordisms without
graphs is isomorphic to the theory. -/
theorem isMonoidalIso_restriction (Z' : RTTheory k θ' r') :
    ∃ μ, OrbifoldRTTheory.IsMonoidalIso (fun W => Z'.map (plainBordism W)) μ Z'.unit Z'.map Z'.μ
      Z'.unit fun _ => Iso.refl _ := by
  have h (S S' : BordismB.ExtendedSurface) :=
    eq_ofExtended (marks_sum_eq_empty (marks_ofExtended (C := C') S) (marks_ofExtended S'))
  refine ⟨fun S S' => Z'.μ _ _ ≪≫ eqToIso (congrArg Z'.obj (h S S')), fun W => ?_,
    fun S S' => ⟨h S S', ?_⟩, ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · simp
  · exact Category.comp_id _

/-- An orbifold isomorphic to a theory has the numbers of that theory on closed bordisms. -/
theorem unit_map_of_isMonoidallyIsomorphic (O : OrbifoldRTTheory D Z) (Z' : RTTheory k θ' r')
    (hO : O.IsMonoidallyIsomorphic Z')
    (W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) :
    O.unit.hom ≫ O.map W ≫ O.unit.inv =
      Z'.unit.hom ≫ Z'.map (DecoratedCobordism.plain (S := DecoratedSurface.empty)
        (S' := DecoratedSurface.empty) rfl rfl W.toBordismB W.weight) ≫ Z'.unit.inv := by
  obtain ⟨e, hn, -, hu⟩ := hO
  let f : O.obj ExtendedSurface.empty ≅ Z'.obj DecoratedSurface.empty := e ExtendedSurface.empty
  have hu' : O.unit.hom ≫ f.hom = Z'.unit.hom := hu
  have hn' : O.map W ≫ f.hom = f.hom ≫ Z'.map (DecoratedCobordism.plain
      (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) rfl rfl W.toBordismB
      W.weight) := hn W
  have hi : O.unit.inv = f.hom ≫ Z'.unit.inv := by
    rw [← cancel_epi O.unit.hom, Iso.hom_inv_id, ← Category.assoc, hu', Iso.hom_inv_id]
  rw [hi, ← Category.assoc (O.map W), hn', Category.assoc, ← Category.assoc O.unit.hom, hu']

/-- **Uniqueness.**  There is at most one monoidal isomorphism from an orbifold to a theory whose
spaces are spanned by the vectors of the plain bordisms from the empty surface: this is the first
condition of the source's criterion for isomorphisms of monoidal functors. -/
theorem isMonoidalIso_unique (O : OrbifoldRTTheory D Z) (Z' : RTTheory k θ' r')
    (hZ' : ∀ S : BordismB.ExtendedSurface,
      Submodule.span k (Set.range fun W : ExtendedBordismB ExtendedSurface.empty S =>
        fillingVector (S := DecoratedSurface.ofExtended S) Z'.map Z'.unit (plainBordism W)) = ⊤)
    {e e' : ∀ S : BordismB.ExtendedSurface, O.obj S ≅ Z'.obj (DecoratedSurface.ofExtended S)}
    (he : OrbifoldRTTheory.IsMonoidalIso O.map O.μ O.unit Z'.map Z'.μ Z'.unit e)
    (he' : OrbifoldRTTheory.IsMonoidalIso O.map O.μ O.unit Z'.map Z'.μ Z'.unit e') : e = e' := by
  have key : ∀ {e : ∀ S : BordismB.ExtendedSurface,
      O.obj S ≅ Z'.obj (DecoratedSurface.ofExtended S)},
      OrbifoldRTTheory.IsMonoidalIso O.map O.μ O.unit Z'.map Z'.μ Z'.unit e →
      ∀ {S : BordismB.ExtendedSurface} (W : ExtendedBordismB ExtendedSurface.empty S),
        (e S).inv.hom (fillingVector (S := DecoratedSurface.ofExtended S) Z'.map Z'.unit
          (plainBordism W)) = (O.unit.hom ≫ O.map W).hom (1 : k) := by
    rintro e ⟨hn, -, hu⟩ S W
    let f : O.obj ExtendedSurface.empty ≅ Z'.obj DecoratedSurface.empty := e ExtendedSurface.empty
    let W' : DecoratedCobordism (C := C') DecoratedSurface.empty (DecoratedSurface.ofExtended S) :=
      plainBordism W
    have hu' : O.unit.hom ≫ f.hom = Z'.unit.hom := hu
    have hn' : O.map W ≫ (e S).hom = f.hom ≫ Z'.map W' := hn W
    have h : (Z'.unit.hom ≫ Z'.map W') ≫ (e S).inv = O.unit.hom ≫ O.map W := by
      rw [Iso.comp_inv_eq, Category.assoc, hn', ← hu', Category.assoc]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : k)
  funext S
  refine Iso.ext_inv (ModuleCat.hom_ext (LinearMap.ext_on_range (hZ' S) fun W => ?_))
  exact (key he W).trans (key he' W).symm

/-- `Φ` is an isomorphism of the whole graph theories: natural in the bordisms with graphs, the
product of a union going to that of the union and unit to unit. -/
def IsGraphIso {Z' Z'' : RTTheory k θ' r'} (Φ : ∀ X : DecoratedSurface C', Z'.obj X ≅ Z''.obj X) :
    Prop :=
  (∀ {X Y : DecoratedSurface C'} (M : DecoratedCobordism X Y),
    Z'.map M ≫ (Φ Y).hom = (Φ X).hom ≫ Z''.map M) ∧
  (∀ X Y : DecoratedSurface C',
    (Z'.μ X Y).hom ≫ (Φ (X.sum Y)).hom = ((Φ X).hom ⊗ₘ (Φ Y).hom) ≫ (Z''.μ X Y).hom) ∧
  Z'.unit.hom ≫ (Φ DecoratedSurface.empty).hom = Z''.unit.hom

/-- Whole graph theories are isomorphic in at most one way, as the vectors of the bordisms with
graphs span their spaces. -/
theorem isGraphIso_unique {Z' Z'' : RTTheory k θ' r'}
    {Φ Φ' : ∀ X : DecoratedSurface C', Z'.obj X ≅ Z''.obj X} (h : IsGraphIso Φ)
    (h' : IsGraphIso Φ') : Φ = Φ' := by
  have key : ∀ {Φ : ∀ X : DecoratedSurface C', Z'.obj X ≅ Z''.obj X}, IsGraphIso Φ →
      ∀ {X : DecoratedSurface C'} (M : DecoratedCobordism DecoratedSurface.empty X),
        (Φ X).hom.hom (fillingVector Z'.map Z'.unit M) = fillingVector Z''.map Z''.unit M := by
    rintro Φ ⟨hn, -, hu⟩ X M
    have e : (Z'.unit.hom ≫ Z'.map M) ≫ (Φ X).hom = Z''.unit.hom ≫ Z''.map M := by
      rw [Category.assoc, hn M, ← Category.assoc, hu]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (1 : k)
  funext X
  refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext_on_range (RTTheoryTest.span_vector Z' X)
    fun M => ?_))
  exact (key h M).trans (key h' M).symm

/-- An isomorphism of the whole graph theories carries the comparison along: if an orbifold is
isomorphic to one of them, it is to the other. -/
theorem isMonoidallyIsomorphic_of_isGraphIso (O : OrbifoldRTTheory D Z) {Z' Z'' : RTTheory k θ' r'}
    {Φ : ∀ X : DecoratedSurface C', Z'.obj X ≅ Z''.obj X} (hΦ : IsGraphIso Φ)
    (hO : O.IsMonoidallyIsomorphic Z') : O.IsMonoidallyIsomorphic Z'' := by
  obtain ⟨hn, hs, hu⟩ := hΦ
  obtain ⟨e, en, es, eu⟩ := hO
  refine ⟨fun S => e S ≪≫ Φ _, fun {S S'} W => ?_, fun S S' => ?_, ?_⟩
  · simp only [Iso.trans_hom, Category.assoc]
    rw [← hn, ← Category.assoc, en W, Category.assoc]
  · obtain ⟨h, hμ⟩ := es S S'
    have ht : ∀ {X Y : DecoratedSurface C'} (h : X = Y),
        eqToHom (congrArg Z'.obj h) ≫ (Φ Y).hom = (Φ X).hom ≫ eqToHom (congrArg Z''.obj h) := by
      rintro X _ rfl
      simp
    refine ⟨h, ?_⟩
    simp only [Iso.trans_hom]
    rw [← Category.assoc, hμ, Category.assoc, Category.assoc, ht h, ← Category.assoc (Z'.μ _ _).hom,
      hs, Category.assoc, tensorHom_comp_tensorHom_assoc]
  · simp only [Iso.trans_hom]
    rw [← Category.assoc, eu]
    exact hu

/-- `f` is natural in the plain bordisms, the space of a union going to that of the union and unit
to unit. -/
def IsPlainIso {Z' Z'' : RTTheory k θ' r'}
    (f : ∀ S, Z'.obj (DecoratedSurface.ofExtended S) ≅ Z''.obj (DecoratedSurface.ofExtended S)) :
    Prop :=
  (∀ {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S'),
    Z'.map (plainBordism W) ≫ (f S').hom = (f S).hom ≫ Z''.map (plainBordism W)) ∧
  (∀ S S' : BordismB.ExtendedSurface,
    ∃ h : (DecoratedSurface.ofExtended S).sum (DecoratedSurface.ofExtended S') =
        (DecoratedSurface.ofExtended (S.sum S') : DecoratedSurface C'),
      (Z'.μ _ _).hom ≫ eqToHom (congrArg Z'.obj h) ≫ (f (S.sum S')).hom =
        ((f S).hom ⊗ₘ (f S').hom) ≫ (Z''.μ _ _).hom ≫ eqToHom (congrArg Z''.obj h)) ∧
  Z'.unit.hom ≫ (f ExtendedSurface.empty).hom = Z''.unit.hom

/-- Two theories that are both isomorphic to one orbifold agree on plain surfaces and bordisms. -/
theorem exists_isPlainIso (O : OrbifoldRTTheory D Z) (Z' Z'' : RTTheory k θ' r')
    (h' : O.IsMonoidallyIsomorphic Z') (h'' : O.IsMonoidallyIsomorphic Z'') :
    ∃ f : ∀ S, Z'.obj (DecoratedSurface.ofExtended S) ≅ Z''.obj (DecoratedSurface.ofExtended S),
      IsPlainIso f := by
  obtain ⟨e, hn, hs, hu⟩ := h'
  obtain ⟨e', hn', hs', hu'⟩ := h''
  refine ⟨fun S => (e S).symm ≪≫ e' S, fun {S S'} W => ?_, fun S S' => ?_, ?_⟩
  · rw [← cancel_epi (e S).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc (e S).hom, ← hn W, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc, hn' W]
  · obtain ⟨h, hμ⟩ := hs S S'
    obtain ⟨_, hμ'⟩ := hs' S S'
    refine ⟨h, ?_⟩
    rw [← cancel_epi ((e S).hom ⊗ₘ (e S').hom)]
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, ← hμ',
      ← Category.assoc (Z'.μ _ _).hom, ← Category.assoc, ← hμ]
    simp
  · let g : O.obj ExtendedSurface.empty ≅ Z'.obj DecoratedSurface.empty := e ExtendedSurface.empty
    let g' : O.obj ExtendedSurface.empty ≅ Z''.obj DecoratedSurface.empty :=
      e' ExtendedSurface.empty
    have hg : O.unit.hom ≫ g.hom = Z'.unit.hom := hu
    have hg' : O.unit.hom ≫ g'.hom = Z''.unit.hom := hu'
    show Z'.unit.hom ≫ g.inv ≫ g'.hom = Z''.unit.hom
    rw [← hg, Category.assoc, Iso.hom_inv_id_assoc, hg']

/-- An isomorphic theory has spaces of the same dimensions. -/
theorem finrank_eq_of_isMonoidallyIsomorphic (O : OrbifoldRTTheory D Z) (Z' : RTTheory k θ' r')
    (hO : O.IsMonoidallyIsomorphic Z') (S : BordismB.ExtendedSurface) :
    Module.finrank k (O.obj S) = Module.finrank k (Z'.obj (DecoratedSurface.ofExtended S)) := by
  obtain ⟨e, -⟩ := hO
  exact (e S).toLinearEquiv.finrank_eq

/-- The maps `Ψ` are the state sums of the bordisms with triangulated ends, whatever the
triangulation inside and its foam; they absorb those of cylinders and respect disjoint unions. -/
structure AreStateSums (D : SpecialOrbifoldDatum k θ) (Z : RTTheory k θ r)
    (Ψ : ∀ {S S' : BordismB.ExtendedSurface}, ExtendedBordismB S S' →
      ∀ (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
        Z.obj (dualPoints D S τ) ⟶ Z.obj (dualPoints D S' τ')) : Prop where
  /-- All state sums of a bordism over the same triangulations of its ends agree. -/
  forStateSums : ∀ {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
    OrbifoldRTTheory.ForStateSums Z.map D W τ τ' fun Φ => Φ = Ψ W τ τ'
  /-- A cylinder before a bordism changes the incoming triangulation. -/
  cylinder_comp : ∀ {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S')
    (τ σ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
    Ψ (⟨BordismB.cylinder S.surface, 0⟩ : ExtendedBordismB S S) τ σ ≫ Ψ W σ τ' = Ψ W τ τ'
  /-- A cylinder after a bordism changes the outgoing triangulation. -/
  comp_cylinder : ∀ {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (σ τ' : OrderedTriangulation S'.surface),
    Ψ W τ σ ≫ Ψ (⟨BordismB.cylinder S'.surface, 0⟩ : ExtendedBordismB S' S') σ τ' = Ψ W τ τ'
  /-- The cylinder over a union has the product of the maps of the two cylinders. -/
  cylinder_sum : ∀ {S S' : BordismB.ExtendedSurface} (τ σ : OrderedTriangulation S.surface)
    (τ' σ' : OrderedTriangulation S'.surface) (τ'' σ'' : OrderedTriangulation (S.sum S').surface),
    (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
    (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) σ'' σ σ' a b) →
    ∀ (h : (dualPoints D S τ).sum (dualPoints D S' τ') = dualPoints D (S.sum S') τ'')
      (h' : (dualPoints D S σ).sum (dualPoints D S' σ') = dualPoints D (S.sum S') σ''),
      (Ψ (⟨BordismB.cylinder S.surface, 0⟩ : ExtendedBordismB S S) τ σ ⊗ₘ
          Ψ (⟨BordismB.cylinder S'.surface, 0⟩ : ExtendedBordismB S' S') τ' σ') ≫
            (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h') =
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫
          Ψ (⟨BordismB.cylinder (S.sum S').surface, 0⟩ :
            ExtendedBordismB (S.sum S') (S.sum S')) τ'' σ''

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A bordism with a triangulation whose ends have no vertex in common and with its dual foam. -/
structure DualBordism (D : SpecialOrbifoldDatum k θ) {S S' : BordismB.ExtendedSurface}
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface) where
  /-- The bordism with its weight. -/
  bordism : ExtendedBordismB S S'
  /-- The triangulation. -/
  triangulation : BordismTriangulation bordism.toBordismB τ τ'
  /-- The vertices of the source are not in the target. -/
  inVertex_ne (a b) : triangulation.inVertex a ≠ triangulation.outVertex b
  /-- A ribbonisation of the dual foam. -/
  graph : CobordismGraph (S := dualPoints D S τ) (S' := dualPoints D S' τ') bordism.toBordismB
  /-- It belongs to the foam dual to the triangulation. -/
  isFoam : IsFoam D triangulation graph

/-- `X` is glued from `X₁` and `X₂`, with its foam; the vertices of `τ'` are those that the
two triangulations have in common. -/
def DualBordism.IsGluing {S S' S'' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} {τ'' : OrderedTriangulation S''.surface}
    (X₁ : DualBordism D τ τ') (X₂ : DualBordism D τ' τ'') (X : DualBordism D τ τ'') : Prop :=
  (dualCobordism D X₁.bordism X₁.graph).IsGluing (dualCobordism D X₂.bordism X₂.graph)
      (dualCobordism D X.bordism X.graph) ∧
    X.triangulation.toTriangulation.numVertices + τ'.toTriangulation.numVertices =
      X₁.triangulation.toTriangulation.numVertices + X₂.triangulation.toTriangulation.numVertices

/-- **Glued bordisms go to composites** along triangulations and foams that are glued, too:
the Euler weights multiply. -/
theorem map_comp_of_isGluing (O : OrbifoldRTTheory D Z)
    {S S' S'' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} {τ'' : OrderedTriangulation S''.surface}
    {X₁ : DualBordism D τ τ'} {X₂ : DualBordism D τ' τ''} {X : DualBordism D τ τ''}
    (h : X₁.IsGluing X₂ X) :
    O.map X.bordism = O.map X₁.bordism ≫ O.map X₂.bordism := by
  obtain ⟨hglue, hn⟩ := h
  obtain ⟨n₁, e₁, v₁⟩ := DualGraphSanity.volumeFactor_eq D _ X₁.inVertex_ne
  obtain ⟨n₂, e₂, v₂⟩ := DualGraphSanity.volumeFactor_eq D _ X₂.inVertex_ne
  obtain ⟨n, e, v⟩ := DualGraphSanity.volumeFactor_eq D _ X.inVertex_ne
  have hv : D.volumeFactor X.triangulation =
      D.volumeFactor X₁.triangulation * D.volumeFactor X₂.triangulation := by
    rw [v₁, v₂, v, ← pow_add]
    congr 1
    omega
  have := mono_incl O S'' τ''
  rw [← cancel_mono (O.incl S'' τ''), Category.assoc, (O.map_incl _ τ τ'').2 _ _ X.isFoam,
    (O.map_incl _ τ' τ'').2 _ _ X₂.isFoam, ← Category.assoc,
    (O.map_incl _ τ τ').2 _ _ X₁.isFoam,
    hv, Z.isGraphTQFT.1.map_comp _ _ _ hglue]
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The surface with the points dual to a triangulation made of two is the disjoint union of those
of the two, however the vertices of the parts are numbered against each other.  So the law about
products speaks of all surfaces. -/
theorem sum_surfaceWithDualPoints (D : SpecialOrbifoldDatum k θ) (S S' : BordismB.ExtendedSurface)
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (σ : OrderedTriangulation (S.sum S').surface)
    (hσ : ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) σ τ τ' a b) :
    (dualPoints D S τ).sum (dualPoints D S' τ') = dualPoints D (S.sum S') σ :=
  let ⟨_, _, h⟩ := hσ
  sum_surfaceWithPunctures h (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **One triangulation fixes the product.**  A map from the product of the spaces of two surfaces
to the space of their union is the isomorphism of the orbifold as soon as it is induced by the
theory over one triangulation made of two. -/
theorem μ_unique (O : OrbifoldRTTheory D Z) {S S' : BordismB.ExtendedSurface}
    (m : O.obj S ⊗ O.obj S' ⟶ O.obj (S.sum S')) (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation S'.surface) (σ : OrderedTriangulation (S.sum S').surface)
    (hσ : ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) σ τ τ' a b)
    (hm : m ≫ O.incl (S.sum S') σ = (O.incl S τ ⊗ₘ O.incl S' τ') ≫ (Z.μ _ _).hom ≫
      eqToHom (congrArg Z.obj (sum_surfaceWithDualPoints D S S' τ τ' σ hσ))) :
    m = (O.μ S S').hom := by
  have := mono_incl O (S.sum S') σ
  exact (cancel_mono (O.incl (S.sum S') σ)).1
    (hm.trans (O.μ_incl S S' τ τ' σ hσ (sum_surfaceWithDualPoints D S S' τ τ' σ hσ)).symm)

/-- Two orbifolds of one theory are isomorphic by exactly one family of maps over the spaces of
the triangulations; it is natural in all bordisms, respects disjoint unions and takes unit to
unit. -/
theorem existsUnique_iso (O O' : OrbifoldRTTheory D Z) :
    ∃! j : ∀ S, O.obj S ≅ O'.obj S, (∀ S τ, (j S).hom ≫ O'.incl S τ = O.incl S τ) ∧
      (∀ {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S'),
        O.map W ≫ (j S').hom = (j S).hom ≫ O'.map W) ∧
      (∀ S S' : BordismB.ExtendedSurface, (O.μ S S').hom ≫ (j (S.sum S')).hom =
        ((j S).hom ⊗ₘ (j S').hom) ≫ (O'.μ S S').hom) ∧
      O.unit.hom ≫ (j ExtendedSurface.empty).hom = O'.unit.hom := by
  choose j hj _ using fun S => O'.existsUnique_lift S (O.obj S) (O.incl S) (O.incl_transition S)
  choose i hi _ using fun S => O.existsUnique_lift S (O'.obj S) (O'.incl S) (O'.incl_transition S)
  replace hj : ∀ S τ, j S ≫ O'.incl S τ = O.incl S τ := hj
  replace hi : ∀ S τ, i S ≫ O.incl S τ = O'.incl S τ := hi
  refine ⟨fun S => ⟨j S, i S, hom_ext O fun τ => ?_, hom_ext O' fun τ => ?_⟩,
    ⟨hj, map_comp_eq O O' j hj, fun S S' => ?_, hom_ext O' fun τ => ?_⟩,
    fun l hl => funext fun S => Iso.ext (hom_ext O' fun τ => (hl.1 S τ).trans (hj S τ).symm)⟩
  · rw [Category.assoc, hi, hj, Category.id_comp]
  · rw [Category.assoc, hj, hi, Category.id_comp]
  · obtain ⟨τ⟩ := nonempty_orderedTriangulation S.surface
    obtain ⟨τ'⟩ := nonempty_orderedTriangulation S'.surface
    let σ : OrderedTriangulation (S.sum S').surface :=
      SumModel.sum (X := S.surface) (Y := S'.surface) τ τ'
    have hσ : ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) σ τ τ' a b :=
      ⟨_, _, SumModel.isSum τ τ'⟩
    have h := sum_surfaceWithDualPoints D S S' τ τ' σ hσ
    have := mono_incl O' (S.sum S') σ
    show (O.μ S S').hom ≫ j (S.sum S') = (j S ⊗ₘ j S') ≫ (O'.μ S S').hom
    rw [← cancel_mono (O'.incl (S.sum S') σ), Category.assoc, hj, O.μ_incl S S' τ τ' σ hσ h,
      Category.assoc, O'.μ_incl S S' τ τ' σ hσ h, tensorHom_comp_tensorHom_assoc, hj, hj]
  · have h := (DualGraphSanity.dualSurface_empty (D := D) (τ := τ)).symm
    show (O.unit.hom ≫ j ExtendedSurface.empty) ≫ O'.incl ExtendedSurface.empty τ = _
    rw [O'.unit_incl τ h, ← O.unit_incl τ h, Category.assoc, hj]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On a bordism without points an orbifold has the map of the theory on the same bordism. -/
theorem map_incl_of_isEmpty (O : OrbifoldRTTheory D Z) {S S' : BordismB.ExtendedSurface}
    (W : ExtendedBordismB S S') [IsEmpty W.toBordismB.carrier] (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation S'.surface) :
    ∃ (hm : (dualPoints D S τ).marks = ∅) (hm' : (dualPoints D S' τ').marks = ∅),
      O.map W ≫ O.incl S' τ' =
        O.incl S τ ≫ Z.map (DecoratedCobordism.plain hm hm' W.toBordismB W.weight) := by
  obtain ⟨t, hm, hm', hG, hv⟩ := exists_isRibbonisation_of_isEmpty D W.toBordismB τ τ'
  refine ⟨hm, hm', ?_⟩
  have e := (O.map_incl W τ τ').2 t _ hG
  rw [hv, one_smul] at e
  exact e

/-- **Existence.**  When all triangulations of a bordism between given ones of its ends have one
state sum and these maps are compatible with cylinders and disjoint unions, as the source proves,
there is an orbifold; its space on a surface is the image of the idempotent of each triangulated
cylinder. -/
theorem exists_orbifold (hθ : TensorCat.IsModular k θ)
    {Ψ : ∀ {S S' : BordismB.ExtendedSurface}, ExtendedBordismB S S' →
      ∀ (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
        Z.obj (dualPoints D S τ) ⟶ Z.obj (dualPoints D S' τ')} (hΨ : AreStateSums D Z Ψ) :
    ∃ O : OrbifoldRTTheory D Z, ∀ (S : BordismB.ExtendedSurface)
      (τ : OrderedTriangulation S.surface), LinearMap.range (O.incl S τ).hom =
        LinearMap.range (Ψ (⟨BordismB.cylinder S.surface, 0⟩ : ExtendedBordismB S S) τ τ).hom := by
  have h : FieldTheoryResults.Orbifold.IsFoamSum D Z Ψ :=
    { exists_triangulation := fun S => nonempty_orderedTriangulation S.surface
      exists_foam := fun W τ τ' => (hΨ.forStateSums ⟨W, 0⟩ τ τ').1
      map_foam := fun W τ τ' => (hΨ.forStateSums W τ τ').2
      cylinder_comp := hΨ.cylinder_comp
      comp_cylinder := hΨ.comp_cylinder
      exists_sum := fun S S' τ τ' =>
        let σ := SumModel.sum (X := S.surface) (Y := S'.surface) τ τ'
        ⟨σ, ⟨_, _, SumModel.isSum τ τ'⟩,
          sum_surfaceWithDualPoints D S S' τ τ' σ ⟨_, _, SumModel.isSum τ τ'⟩⟩
      cylinder_sum := hΨ.cylinder_sum
      dualSurface_empty := fun τ => (DualGraphSanity.dualSurface_empty (D := D) (τ := τ)).symm
      cylinder_empty := fun τ σ e e' => by
        have : IsEmpty (BordismB.cylinder ExtendedSurface.empty.surface).carrier :=
          BordismB.isEmpty_cylinder_empty 2
        obtain ⟨t, hm, hm', hG, hv⟩ := exists_isRibbonisation_of_isEmpty D
          (BordismB.cylinder ExtendedSurface.empty.surface) τ σ
        rw [← (hΨ.forStateSums (⟨BordismB.cylinder ExtendedSurface.empty.surface, 0⟩ :
          ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) τ σ).2 t _ hG, hv, one_smul]
        have key : ∀ {X Y : DecoratedSurface C} (hX : DecoratedSurface.empty = X)
            (hY : DecoratedSurface.empty = Y) (M : DecoratedCobordism X Y),
            IsEmpty M.toBordismB.carrier → M.weight = 0 →
              eqToHom (congrArg Z.obj hX) ≫ Z.map M = eqToHom (congrArg Z.obj hY) := by
          rintro _ _ rfl rfl M hM hw
          have : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
            inferInstanceAs (IsEmpty Empty)
          exact (congrArg (CategoryStruct.comp _) (Z.isGraphTQFT.1.map_id _ M
            (isMappingCylinder_of_isEmpty M hw _))).trans (Category.comp_id _)
        exact key e e' _ this rfl }
  exact ⟨h.theory hθ, h.range_triangulationIncl⟩

/-- The number of a closed bordism is the state sum over the dual of each of its
triangulations. -/
theorem unit_map_closed (O : OrbifoldRTTheory D Z)
    (W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (τ τ' : OrderedTriangulation ExtendedSurface.empty.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    (G : CobordismGraph (S := dualPoints D ExtendedSurface.empty τ)
      (S' := dualPoints D ExtendedSurface.empty τ') W.toBordismB) (hG : IsFoam D t G) :
    ∃ (h : DecoratedSurface.empty = dualPoints D ExtendedSurface.empty τ)
      (h' : DecoratedSurface.empty = dualPoints D ExtendedSurface.empty τ'),
      O.unit.hom ≫ O.map W ≫ O.unit.inv = D.volumeFactor t •
        (Z.unit.hom ≫ eqToHom (congrArg Z.obj h) ≫ Z.map (dualCobordism D W G) ≫
          eqToHom (congrArg Z.obj h'.symm) ≫ Z.unit.inv) := by
  have h := (DualGraphSanity.dualSurface_empty (D := D) (τ := τ)).symm
  have h' := (DualGraphSanity.dualSurface_empty (D := D) (τ := τ')).symm
  refine ⟨h, h', ?_⟩
  have := mono_incl O ExtendedSurface.empty τ'
  rw [← cancel_mono (O.unit.hom ≫ O.incl ExtendedSurface.empty τ')]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [(O.map_incl W τ τ').2 t G hG, ← Category.assoc, O.unit_incl τ h, O.unit_incl τ' h']
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The number of the 3-sphere.** Every orbifold by the unit object gives the 3-sphere the number
`r⁻¹`, as the theory itself does: this is the value of the theory on the foam dual to the boundary
of the 4-simplex. -/
theorem unit_map_sphere (hθ : IsModular k θ) (O : OrbifoldRTTheory (unitDatum hθ) Z) :
    O.unit.hom ≫ O.map (⟨BordismB.sphere 2, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ≫ O.unit.inv = r⁻¹ • 𝟙 _ := by
  have := hθ.1.1.monoidalPreadditiveB
  have := hθ.1.1.monoidalLinear
  obtain ⟨G, hn, hG⟩ := SphereDual.exists_isRibbonisation_nhd_eq_univ (unitDatum hθ) _ _
  obtain ⟨hX, hY, h⟩ := unit_map_closed O ⟨BordismB.sphere 2, 0⟩ _ _ SphereModel.bordism G hG
  exact h.trans (map_sphere_unitDatum hθ Z hX hY HEq.rfl hn hG)

section TwoDatum

open RelationModel (HMat twoDatum)

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- **The number of the 3-sphere in a gauged theory.**  In the orbifold of a theory of vector spaces
by the group of order two the 3-sphere has the number `D⁻¹`, where `D = 2 r` is the square root of
the dimension of the category of the orbifold that the source names. -/
theorem unit_map_sphere_twoDatum {r : ℂ} {Z : RTTheory ℂ (Iso.refl (𝟭 HMat)) r}
    (O : OrbifoldRTTheory twoDatum Z) :
    O.unit.hom ≫ O.map (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ≫ O.unit.inv =
      (twoDatum.sqrtDim r)⁻¹ • 𝟙 _ ∧ twoDatum.sqrtDim r = 2 * r := by
  have h₂ := CrossingCategorySanity.sqrtDim_two r
  refine ⟨?_, h₂⟩
  obtain ⟨G, hG, hv⟩ := Supplements.exists_map_sphere_twoDatum Z _ _
  obtain ⟨hX, hY, h⟩ := unit_map_closed O ⟨BordismB.sphere 2, 0⟩ _ _ SphereModel.bordism G hG
  rw [h₂]
  exact h.trans (hv hX hY)

end TwoDatum

/-- On a bordism without points an orbifold has the number of the theory. -/
theorem unit_map_of_isEmpty (O : OrbifoldRTTheory D Z)
    (W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    [IsEmpty W.toBordismB.carrier] :
    O.unit.hom ≫ O.map W ≫ O.unit.inv =
      Z.unit.hom ≫ Z.map (DecoratedCobordism.plain (S := DecoratedSurface.empty)
        (S' := DecoratedSurface.empty) rfl rfl W.toBordismB W.weight) ≫ Z.unit.inv := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier := inferInstanceAs (IsEmpty Empty)
  let τ : OrderedTriangulation ExtendedSurface.empty.surface := EmptyModel.triangulation _
  have h : DecoratedSurface.empty = dualPoints D ExtendedSurface.empty τ :=
    (DualGraphSanity.dualSurface_empty (D := D) (τ := τ)).symm
  obtain ⟨hm, _, e⟩ := map_incl_of_isEmpty O W τ τ
  have he : O.unit.hom ≫ O.map W ≫ O.incl ExtendedSurface.empty τ =
      Z.unit.hom ≫ Z.map (DecoratedCobordism.plain (S := DecoratedSurface.empty)
        (S' := DecoratedSurface.empty) rfl rfl W.toBordismB W.weight) ≫
          eqToHom (congrArg Z.obj h) := by
    rw [e, ← Category.assoc, O.unit_incl τ h, Category.assoc]
    exact congrArg (Z.unit.hom ≫ ·)
      (eqToHom_comp_map_plain Z h hm W.toBordismB W.toBordismB HEq.rfl W.weight)
  rw [← cancel_mono (Z.unit.hom ≫ eqToHom (congrArg Z.obj h))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← O.unit_incl τ h, Iso.inv_hom_id_assoc]
  exact he

/-- The empty cylinder of weight `0` goes to the identity. -/
theorem map_empty_cylinder (O : OrbifoldRTTheory D Z) :
    O.map ⟨emptyBordism ExtendedSurface.empty.surface ExtendedSurface.empty.surface, 0⟩ =
      𝟙 (O.obj ExtendedSurface.empty) := by
  have : IsEmpty (DecoratedCobordism.empty (C := C) 0).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)
  have h := (unit_map_of_isEmpty O
    ⟨emptyBordism ExtendedSurface.empty.surface ExtendedSurface.empty.surface, 0⟩).trans
    (congrArg (fun f => Z.unit.hom ≫ f ≫ Z.unit.inv) (Z.isGraphTQFT.1.map_id _
      (DecoratedCobordism.empty 0) (isMappingCylinder_of_isEmpty _ rfl _)))
  rw [Category.id_comp, Iso.hom_inv_id] at h
  rw [← cancel_mono O.unit.inv, ← cancel_epi O.unit.hom, h, Category.id_comp, Iso.hom_inv_id]

/-- The isomorphism of the union of two empty surfaces is the unit law: with the unit put in, it
goes to the identity under the empty bordism. -/
theorem unit_μ_map_empty (O : OrbifoldRTTheory D Z) :
    (O.unit.hom ▷ O.obj ExtendedSurface.empty) ≫
      (O.μ ExtendedSurface.empty ExtendedSurface.empty).hom ≫
        O.map (⟨emptyBordism (ExtendedSurface.empty.sum ExtendedSurface.empty).surface
          ExtendedSurface.empty.surface, 0⟩ :
            ExtendedBordismB (ExtendedSurface.empty.sum ExtendedSurface.empty)
              ExtendedSurface.empty) =
      (λ_ (O.obj ExtendedSurface.empty)).hom := by
  let E := ExtendedSurface.empty
  let W : ExtendedBordismB (E.sum E) E := ⟨emptyBordism (E.sum E).surface E.surface, 0⟩
  have hW : IsEmpty W.toBordismB.carrier := inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)
  have hE : IsEmpty E.surface.carrier := inferInstanceAs (IsEmpty Empty)
  let τ : OrderedTriangulation E.surface := EmptyModel.triangulation _
  let σ : OrderedTriangulation (E.sum E).surface :=
    SumModel.sum (X := E.surface) (Y := E.surface) τ τ
  have hσ : ∃ a b, OrderedTriangulation.IsSum (X := E.surface) (Y := E.surface) σ τ τ a b :=
    ⟨_, _, SumModel.isSum τ τ⟩
  have h := sum_surfaceWithDualPoints D E E τ τ σ hσ
  have h₀ := (DualGraphSanity.dualSurface_empty (D := D) (τ := τ)).symm
  obtain ⟨hm', hm, e⟩ := map_incl_of_isEmpty O W σ τ
  have := mono_incl O E τ
  have e' : (O.unit.hom ▷ O.obj E) ≫ (O.μ E E).hom ≫ O.map W ≫ O.incl E τ =
      (λ_ (O.obj E)).hom ≫ O.incl E τ := by
    rw [e, reassoc_of% O.μ_incl E E τ τ σ hσ h, MonoidalCategory.tensorHom_def, Category.assoc,
      ← comp_whiskerRight_assoc, O.unit_incl τ h₀, ← whisker_exchange_assoc]
    refine Eq.trans ?_ (leftUnitor_naturality (O.incl E τ))
    exact congrArg (CategoryStruct.comp (𝟙_ (ModuleCat k) ◁ O.incl E τ))
      (unit_μ_map_plain Z h₀ h hm hm' W.toBordismB hW)
  rw [← cancel_mono (O.incl E τ)]
  simpa only [Category.assoc] using e'

/-- **Isomorphic theories have the same anomaly.**  Whatever the datum is, an orbifold is isomorphic
only to theories with the anomaly `r / Δ` of the theory that it is made from. -/
theorem anomaly_eq [IsAlgClosed k] (O : OrbifoldRTTheory D Z) (Z' : RTTheory k θ' r')
    (hO : O.IsMonoidallyIsomorphic Z') :
    r / gaussSum k θ (-1) = r' / gaussSum k θ' (-1) := by
  let W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty := ⟨emptyBordism _ _, 1⟩
  have : IsEmpty W.toBordismB.carrier := inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)
  have h := ((map_empty_one Z).symm.trans (unit_map_of_isEmpty O W).symm).trans
    ((unit_map_of_isMonoidallyIsomorphic O Z' hO W).trans (map_empty_one Z'))
  simpa using congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h

/-- The orbifold of a theory is determined up to isomorphism, so it does not matter which one is
compared with a second theory. -/
theorem isMonoidallyIsomorphic_congr (O O' : OrbifoldRTTheory D Z)
    (Z' : RTTheory k θ' r') :
    O.IsMonoidallyIsomorphic Z' ↔ O'.IsMonoidallyIsomorphic Z' := by
  suffices h : ∀ O O' : OrbifoldRTTheory D Z,
      O.IsMonoidallyIsomorphic Z' → O'.IsMonoidallyIsomorphic Z' from ⟨h O O', h O' O⟩
  rintro O O' ⟨e, hn, hs, hu⟩
  obtain ⟨j, ⟨-, jn, js, ju⟩, -⟩ := existsUnique_iso O' O
  refine ⟨fun S => j S ≪≫ e S, fun {S S'} W => ?_, fun S S' => ?_, ?_⟩
  · simp only [Iso.trans_hom, Category.assoc]
    rw [← hn W, ← Category.assoc, jn W, Category.assoc]
  · obtain ⟨h, hμ⟩ := hs S S'
    refine ⟨h, ?_⟩
    simp only [Iso.trans_hom]
    rw [← Category.assoc, js S S', Category.assoc, hμ, tensorHom_comp_tensorHom_assoc]
  · simp only [Iso.trans_hom]
    rw [← Category.assoc, ju]
    exact hu

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An orbifold isomorphic to a theory is a symmetric monoidal functor: the exchange of the two
parts of a disjoint union goes to the exchange of the factors of the tensor product. -/
theorem μ_map_sumComm (O : OrbifoldRTTheory D Z) (Z' : RTTheory k θ' r')
    (hO : O.IsMonoidallyIsomorphic Z') (S S' : BordismB.ExtendedSurface) :
    (O.μ S S').hom ≫ O.map (ExtendedBordismB.mappingCylinder (S := S.sum S') (S' := S'.sum S)
        (ClosedOrientedManifold.sumComm S.surface S'.surface)
        (ClosedOrientedManifold.preserves_sumComm S.surface S'.surface)) =
      (β_ (O.obj S) (O.obj S')).hom ≫ (O.μ S' S).hom :=
  hO.μ_map_sumComm S S'

/-- The unions rigidify the comparison: if an orbifold is isomorphic to a theory, then it is not
when its unit is multiplied by a number other than `1`, although the spaces with their maps are
the same. -/
theorem exists_isMonoidalIso_smul_unit_iff (O : OrbifoldRTTheory D Z) (Z' : RTTheory k θ' r')
    (hO : O.IsMonoidallyIsomorphic Z') (b : kˣ) :
    (∃ e, OrbifoldRTTheory.IsMonoidalIso O.map O.μ
      ((LinearEquiv.smulOfUnit b).toModuleIso ≪≫ O.unit) Z'.map Z'.μ Z'.unit e) ↔ b = 1 := by
  obtain ⟨e, hn, hs, hu⟩ := hO
  have hb : ((LinearEquiv.smulOfUnit b).toModuleIso ≪≫ O.unit).hom = (b : k) • O.unit.hom :=
    ModuleCat.hom_ext <| LinearMap.ext fun x => O.unit.hom.hom.map_smul (b : k) x
  constructor
  · rintro ⟨e', hn', hs', hu'⟩
    let E := ExtendedSurface.empty
    let W : ExtendedBordismB (E.sum E) E := ⟨emptyBordism (E.sum E).surface E.surface, 0⟩
    let a : O.obj E ⟶ O.obj E := (e' E).hom ≫ (e E).inv
    let a₂ : O.obj (E.sum E) ⟶ O.obj (E.sum E) := (e' (E.sum E)).hom ≫ (e (E.sum E)).inv
    have hW : O.map W ≫ a = a₂ ≫ O.map W := by
      rw [← cancel_mono (e E).hom]
      simp only [a, a₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hn' W, hn W, Iso.inv_hom_id_assoc]
    have hμ : (O.μ E E).hom ≫ a₂ = (a ⊗ₘ a) ≫ (O.μ E E).hom := by
      obtain ⟨_, h⟩ := hs E E
      obtain ⟨_, h'⟩ := hs' E E
      rw [← cancel_mono (e (E.sum E)).hom]
      simp only [a, a₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [h', h, tensorHom_comp_tensorHom_assoc]
      simp
    have ha : (b : k) • (O.unit.hom ≫ a) = O.unit.hom := by
      have h : (b : k) • (O.unit.hom ≫ (e' E).hom) = O.unit.hom ≫ (e E).hom := by
        rw [← Linear.smul_comp, ← hb]
        exact hu'.trans hu.symm
      rw [← cancel_mono (e E).hom, ← h]
      simp [a]
    have ha' : IsIso a := inferInstanceAs (IsIso ((e' E).hom ≫ (e E).inv))
    clear_value a a₂
    have hl : (O.unit.hom ▷ O.obj E) ≫ (O.μ E E).hom ≫ O.map W = (λ_ (O.obj E)).hom :=
      unit_μ_map_empty O
    have h : (b : k) • ((λ_ (O.obj E)).hom ≫ a) = (λ_ (O.obj E)).hom ≫ a := by
      calc (b : k) • ((λ_ (O.obj E)).hom ≫ a)
          = (((b : k) • (O.unit.hom ≫ a)) ▷ O.obj E) ≫ (O.obj E ◁ a) ≫ (O.μ E E).hom ≫
              O.map W := by
            rw [← hl, Category.assoc, Category.assoc, hW, reassoc_of% hμ,
              MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
              comp_whiskerRight]
            simp only [Category.assoc]
        _ = (𝟙_ (ModuleCat.{v} k) ◁ a) ≫ (O.unit.hom ▷ O.obj E) ≫ (O.μ E E).hom ≫
              O.map W := by
            rw [ha, whisker_exchange_assoc]
        _ = (λ_ (O.obj E)).hom ≫ a := by rw [hl, leftUnitor_naturality]
    have h1 : (b : k) • O.unit.hom = O.unit.hom := by
      have h2 := congrArg (fun f => O.unit.hom ≫ inv ((λ_ (O.obj E)).hom ≫ a) ≫ f) h
      simpa using h2
    have h3 : O.unit.hom.hom ((b : k) • (1 : k)) = O.unit.hom.hom (1 : k) :=
      (map_smul _ _ _).trans (congrArg (fun f => f.hom (1 : k)) h1)
    exact Units.ext ((mul_one _).symm.trans (O.unit.toLinearEquiv.injective h3))
  · rintro rfl
    refine ⟨e, hn, hs, ?_⟩
    rw [hb, Units.val_one, one_smul]
    exact hu

/-- The semion category has the Gauss sum `1 - i`. -/
theorem gaussSum_semion : gaussSum ℂ (VecG.twist VecG.semion) (-1) = 1 - Complex.I := by
  rw [VecG.gaussSum_twist, show (Finset.univ : Finset (Multiplicative (ZMod 2))) =
    {1, VecG.genTwo} by decide, Finset.sum_pair VecG.one_ne_genTwo]
  simp [VecG.semion_braid, VecG.one_ne_genTwo, VecG.imagUnit, sub_eq_add_neg]

/-- **A pair that is not isomorphic.**  No orbifold of a semion theory is isomorphic to the semion
theory for the other square root of the dimension `2`. -/
theorem not_isMonoidallyIsomorphic_semion {s : ℂ} (hs : s ^ 2 = 2)
    {Z : RTTheory ℂ (VecG.twist VecG.semion) s}
    {D : SpecialOrbifoldDatum ℂ (VecG.twist VecG.semion)} (O : OrbifoldRTTheory D Z)
    (Z' : RTTheory ℂ (VecG.twist VecG.semion) (-s)) : ¬ O.IsMonoidallyIsomorphic Z' := by
  intro hO
  have h := anomaly_eq O Z' hO
  have hg : gaussSum ℂ (VecG.twist VecG.semion) (-1) ≠ 0 := by
    rw [gaussSum_semion]
    intro h0
    simpa using congrArg Complex.re h0
  rw [div_left_inj' hg] at h
  have h0 : s = 0 := by linear_combination h / 2
  rw [h0] at hs
  norm_num at hs

/-- Nor is one isomorphic to the theory of vector spaces. -/
theorem not_isMonoidallyIsomorphic_vec {s t : ℂ} {Z : RTTheory ℂ (VecG.twist VecG.semion) s}
    {D : SpecialOrbifoldDatum ℂ (VecG.twist VecG.semion)} (O : OrbifoldRTTheory D Z)
    (Z' : RTTheory ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) t) : ¬ O.IsMonoidallyIsomorphic Z' := by
  intro hO
  have h := anomaly_eq O Z' hO
  have hs : s ^ 2 = 2 := by rw [(isModular_of_theory Z).2, VecG.premodularDim_twist]; simp
  have ht : t ^ 2 = 1 := by
    rw [(isModular_of_theory Z').2, ReshetikhinTuraev.premodularDim_fgModuleCat_refl]
  have h1 : (1 : ℂ) - Complex.I ≠ 0 := fun h0 => by simpa using congrArg Complex.re h0
  rw [gaussSum_semion, fgModuleCat_gaussSum_refl, div_one, div_eq_iff h1] at h
  have h2 : (2 : ℂ) = (1 - Complex.I) ^ 2 := by rw [← hs, h, mul_pow, ht, one_mul]
  have h3 := congrArg Complex.re h2
  simp [sq] at h3

section Values

open TensorCat TensorCat.Pointed

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The 3-sphere of weight `3`, cut into the five tetrahedra of the 4-simplex, has the state sum
`3 / 1024` if every graph is read as the weight of its bordism: the sheets have weight `2`, so the
Euler weights of the five 3-strata are `2⁻²`. -/
theorem forStateSums_sphere {P : (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) → Prop}
    (h : OrbifoldRTTheory.ForStateSums (F := fun _ => ModuleCat.of ℚ ℚ)
      (fun M => (M.weight : ℚ) • 𝟙 _)
      (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ) (Units.mk0 2 two_ne_zero))
      (⟨BordismB.sphere 2, 3⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
      (EmptyModel.triangulation _) (EmptyModel.triangulation _) P) :
    P ((3 / 1024 : ℚ) • 𝟙 _) := by
  obtain ⟨G, hG⟩ := SphereDual.exists_isRibbonisation_pointLabel
    (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ) (Units.mk0 2 two_ne_zero)) _ _
  refine (congrArg P ?_).mp (h.2 SphereModel.bordism G hG)
  refine (congrArg (fun x : ℚ => x • ((3 : ℤ) : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ))
    (SpecialDatumSanity.volumeFactor_sphere _ _ _)).trans ?_
  rw [smul_smul]
  norm_num

/-- **The number of the 3-sphere.** Where a cobordism acts on lines by the numbers on its coupons,
the 3-sphere cut into the five tetrahedra of the 4-simplex has the state sum `1 / q` for the datum
on a line `g` with the twist `q`, whatever the weight `c` of a surface is: the three positive
tetrahedra give `q⁻³ c⁻⁶`, the two negative ones `q² c⁻⁴`, the discs `c²⁰` and the vertices `c⁻¹⁰`.
-/
theorem forStateSums_sphere_coupon {G : Type*} [AddCommGroup G] (b : Bicharacter G ℚ) (g : G)
    (c : ℚˣ) {P : (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) → Prop}
    (h : OrbifoldRTTheory.ForStateSums (F := fun _ => ModuleCat.of ℚ ℚ)
      (fun M => (∏ i, scalar (M.graph.diagram.colouring.coupon i)) • 𝟙 _)
      (SpecialDatumSanity.pointedDatum b g c)
      (⟨BordismB.sphere 2, 0⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
      (EmptyModel.triangulation _) (EmptyModel.triangulation _) P) :
    P ((b.toFun g g : ℚ)⁻¹ • 𝟙 _) := by
  obtain ⟨G, hG⟩ := SphereDual.exists_isRibbonisation_pointLabel
    (SpecialDatumSanity.pointedDatum b g c) _ _
  refine (congrArg P ?_).mp (h.2 SphereModel.bordism G hG)
  refine (congrArg₂ (fun x y : ℚ => x • (y • 𝟙 (ModuleCat.of ℚ ℚ)))
    (SpecialDatumSanity.volumeFactor_sphere b g c) ((SpecialDatumSanity.prod_scalar_coupon hG).trans
      (congrArg₂ (· * ·) (SpecialDatumSanity.prod_scalar_pointLabel_sphere b g c)
        (SpecialDatumSanity.prod_scalar_discLabel_sphere b g c)))).trans ((smul_smul _ _ _).trans
          (congrArg (· • 𝟙 (ModuleCat.of ℚ ℚ)) ?_))
  have hc := c.ne_zero
  field_simp

/-- The ribbonisations of foams dual to triangulations of the 3-sphere have coupons: if a graph
is read as the number of its coupons, then no state sum is zero. -/
theorem forStateSums_sphere_ne_zero :
    OrbifoldRTTheory.ForStateSums (F := fun _ => ModuleCat.of ℚ ℚ)
      (fun M => (M.graph.diagram.graph.coupons : ℚ) • 𝟙 _)
      (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ) 1)
      (⟨BordismB.sphere 2, 0⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
      (EmptyModel.triangulation _) (EmptyModel.triangulation _) (· ≠ 0) := by
  refine ⟨⟨SphereModel.bordism, SphereDual.exists_isRibbonisation_pointLabel _ _ _⟩,
    fun t G hG h => ?_⟩
  have : BoundarylessManifold (𝓡∂ 3) (BordismB.sphere 2).carrier :=
    inferInstanceAs (BoundarylessManifold (𝓡∂ 3)
      (Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
  have hs : Nonempty (t.toTriangulation.Simplex 3) := by
    by_contra hs
    have := not_nonempty_iff.1 hs
    refine t.isFundamentalCycle.zsmul_ne_boundary one_ne_zero 0 ?_
    simp [TriangulationB.signedChain]
  have hc : G.diagram.graph.coupons ≠ 0 := fun h0 => by
    obtain ⟨_, _, -, h1⟩ := SpecialOrbifoldDatum.prod_coupon_of_isRibbonisation _ (fun _ => 2) hG
    rw [Finset.prod_const, Finset.prod_const, Finset.card_fin, h0, pow_zero] at h1
    exact (Nat.one_lt_two_pow Fintype.card_ne_zero).ne' (Nat.dvd_one.1 (Dvd.intro _ h1.symm))
  have h' : (SpecialDatumSanity.pointedDatum Bicharacter.twoPow (0 : ℤ) 1).volumeFactor t *
      ((G.diagram.graph.coupons : ℚ) * 1) = 0 := congrArg (fun φ => φ.hom (1 : ℚ)) h
  rw [mul_one] at h'
  exact mul_ne_zero (Units.ne_zero _) (Nat.cast_ne_zero.2 hc) h'

/-- The comparison in `OrbifoldRTTheory.IsMonoidallyIsomorphic`, for two theories that give the line
to every surface: the first gives the number `c ^ n` to every bordism of weight `n` and scales the
unit by `b`, the second does so with `c'` and `b'`. -/
def _root_.DefectTQFT.OrbifoldRTTheory.IsMonoidallyIsomorphic.OnLines (c c' b b' : ℚˣ) : Prop :=
  ∃ e, OrbifoldRTTheory.IsMonoidalIso (A := fun _ => ModuleCat.of ℚ ℚ)
    (fun W => (LinearEquiv.smulOfUnit (c ^ W.weight)).toModuleIso.hom)
    (fun _ _ => λ_ (𝟙_ (ModuleCat ℚ))) (LinearEquiv.smulOfUnit b).toModuleIso
    (C' := Pointed Bicharacter.twoPow) (F := fun _ => ModuleCat.of ℚ ℚ)
    (fun M => (LinearEquiv.smulOfUnit (c' ^ M.weight)).toModuleIso.hom)
    (fun _ _ => λ_ (𝟙_ (ModuleCat ℚ))) (LinearEquiv.smulOfUnit b').toModuleIso e

/-- Two theories that give the line to every surface are isomorphic only if they have the same
number on the bordisms of weight `1` and the same unit. -/
theorem exists_isMonoidalIso_iff (c c' b b' : ℚˣ) :
    OrbifoldRTTheory.IsMonoidallyIsomorphic.OnLines c c' b b' ↔ c = c' ∧ b = b' := by
  let E := ExtendedSurface.empty
  constructor
  · rintro ⟨e, hn, hs, hu⟩
    have h0 : (e E).hom.hom (1 : ℚ) ≠ 0 := fun h =>
      one_ne_zero (((e E).toLinearEquiv.map_eq_zero_iff).1 h)
    have hw (n : ℤ) : ((c ^ n : ℚˣ) : ℚ) * (e E).hom.hom (1 : ℚ) =
        (c' ^ n : ℚˣ) * (e E).hom.hom (1 : ℚ) := by
      have h := congrArg (fun φ => φ.hom (1 : ℚ))
        (hn (⟨emptyBordism E.surface E.surface, n⟩ : ExtendedBordismB E E))
      refine Eq.trans ?_ h
      exact ((e E).hom.hom.map_smul ((c ^ n : ℚˣ) : ℚ) (1 : ℚ)).symm
    have h1 : (e E).hom.hom (1 : ℚ) = (e (E.sum E)).hom.hom (1 : ℚ) := by
      have h := congrArg (fun φ => φ.hom (1 : ℚ))
        (hn (⟨emptyBordism (E.sum E).surface E.surface, 0⟩ : ExtendedBordismB (E.sum E) E))
      have h' : (e E).hom.hom ((c ^ (0 : ℤ) : ℚˣ) • (1 : ℚ)) =
        (c' ^ (0 : ℤ) : ℚˣ) • (e (E.sum E)).hom.hom (1 : ℚ) := h
      rwa [zpow_zero, zpow_zero, one_smul, one_smul] at h'
    have h2 : (e (E.sum E)).hom.hom (1 : ℚ) =
        (e E).hom.hom (1 : ℚ) * (e E).hom.hom (1 : ℚ) := by
      obtain ⟨h, hμ⟩ := hs E E
      have h' := congrArg (fun φ => φ.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) hμ
      rw [eqToHom_refl, Category.comp_id] at h'
      refine Eq.trans ?_ h'
      exact congrArg (e (E.sum E)).hom.hom (one_mul (1 : ℚ)).symm
    have h3 : (e E).hom.hom (1 : ℚ) = 1 :=
      mul_left_cancel₀ h0 ((h1.trans h2).symm.trans (mul_one _).symm)
    have h5 : (e E).hom.hom ((b : ℚ) * 1) = (b' : ℚ) * 1 := congrArg (fun φ => φ.hom (1 : ℚ)) hu
    refine ⟨Units.ext ?_, Units.ext ?_⟩
    · have := hw 1
      rwa [zpow_one, zpow_one, h3, mul_one, mul_one] at this
    · have := (e E).hom.hom.map_smul (b : ℚ) (1 : ℚ)
      rw [smul_eq_mul, smul_eq_mul, h5, h3, mul_one, mul_one] at this
      exact this.symm
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun _ => Iso.refl _, fun W => ?_, fun S S' => ⟨?_, ?_⟩, ?_⟩
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · simp only [DecoratedSurface.sum, DecoratedSurface.ofExtended]
      congr 1
      exact (congrArg₂ (· ∪ ·) (Set.image_empty _) (Set.image_empty _)).trans (Set.union_empty ∅)
    · simp
    · simp

end Values

end DefectTQFT.OrbifoldRTTheorySanity

end
