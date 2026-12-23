/-
Tests for the restriction of a theory with ribbon graphs.
-/
import Canon.FurtherTheory.RestrictedTheory
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnique
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.DGGPR.OrderedColours
import Canon.Lemmas.FurtherTheory.EmptyTheoryWeight
import Canon.Lemmas.FurtherTheory.ExtendedTheoryTwist
import Canon.Lemmas.FurtherTheory.ForgetfulGraphData
import Canon.Lemmas.FurtherTheory.RestrictedTheory
import Canon.ReshetikhinTuraev.GraphTQFT
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for the restriction to surfaces without marked points

* Every symmetric monoidal functor on decorated cobordisms has exactly one restriction.
* The choices are harmless: any cobordism without ribbons gives the map of an extended bordism, and
  any identity cylinder the isomorphism of a disjoint union.
* The source's theories: the restriction of the Reshetikhin–Turaev theory of a modular category
  gives a connected closed manifold its Reshetikhin–Turaev invariant.
* Examples: every theory on extended surfaces, read on decorated surfaces by forgetting marks and
  ribbons, has itself as restriction and no other theory; so the theory of two colours. The theory
  of the cobordisms without points with an anomaly keeps the anomaly.
* Non-examples: a theory with rescaled isomorphisms, a theory with other signs in the isomorphisms
  of disjoint unions, and data that double on the cobordisms with ribbons, which are no functor.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB DGGPR
open scoped Manifold ContDiff TensorProduct

universe v u

namespace FurtherTheory.RestrictedTheoryTest

/-- Theories with the same data are equal. -/
theorem extendedTheory_ext {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)] {Z Z' : ExtendedTQFTB V}
    (hm : ∀ (S S' : ExtendedSurface) (X : ExtendedBordismB S S'), Z.map X = Z'.map X)
    (ht : ∀ S S', (Z.tensor S S').toLinearMap = (Z'.tensor S S').toLinearMap)
    (hu : Z.unit.symm.toLinearMap = Z'.unit.symm.toLinearMap) : Z = Z' := by
  have hm' : @ExtendedTQFTB.map _ _ _ Z = @ExtendedTQFTB.map _ _ _ Z' :=
    funext fun S => funext fun S' => funext fun X => hm S S' X
  have ht' : Z.tensor = Z'.tensor :=
    funext fun S => funext fun S' => LinearEquiv.toLinearMap_injective (ht S S')
  have hu' : Z.unit = Z'.unit :=
    LinearEquiv.symm_bijective.injective (LinearEquiv.toLinearMap_injective hu)
  obtain ⟨⟩ := Z
  obtain ⟨⟩ := Z'
  dsimp only at hm' ht' hu'
  subst hm' ht' hu'
  rfl

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {f : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {Z : ExtendedTQFTB fun S => obj (DecoratedSurface.ofExtended S)}

/-- Every symmetric monoidal functor on decorated cobordisms has exactly one restriction. -/
theorem existsUnique_isRestriction (hf : IsGraphFunctor obj f μ u) :
    ∃! Z : ExtendedTQFTB fun S => obj (DecoratedSurface.ofExtended S),
      IsRestriction obj f μ u Z := by
  obtain ⟨Z, hu, hm, ht⟩ := GraphRestriction.exists_restriction hf
  have h : IsRestriction obj f μ u Z := isRestriction_of_representatives hf (fun S S' X =>
    ⟨_, rfl, rfl, CobordismGraph.figure_withoutRibbons (S := .ofExtended S) (S' := .ofExtended S')
      rfl rfl _, hm S S' X⟩) hu ht
  exact ⟨Z, h, fun Z' h' => extendedTheory_ext (fun S S' X => (h'.map_eq X).trans (h.map_eq X).symm)
    (fun S S' => (h'.tensor_eq S S').trans (h.tensor_eq S S').symm)
    (h'.unit_eq.trans h.unit_eq.symm)⟩

/-- Any cobordism without ribbons gives the map. -/
theorem map_eq_of_figure_eq_empty (h : IsRestriction obj f μ u Z) {S S' : ExtendedSurface}
    (M : DecoratedCobordism (DecoratedSurface.ofExtended (C := C) S) (.ofExtended S'))
    (hM : M.graph.figure = (∅, ∅)) :
    Z.map (S := S) (S' := S') ⟨M.toBordismB, M.weight⟩ = (f M).hom :=
  (h.map_eq (S := S) (S' := S') ⟨M.toBordismB, M.weight⟩).trans (congrArg ModuleCat.Hom.hom
    (h.isGraphFunctor.map_congr _ _ (isDiffeomorphic_of_figure_eq_empty rfl rfl
      (CobordismGraph.figure_withoutRibbons (S := .ofExtended S) (S' := .ofExtended S') rfl rfl _)
      hM)))

/-- Any identity cylinder gives the isomorphism of a disjoint union. -/
theorem tensor_eq_of_isMappingCylinder (h : IsRestriction obj f μ u Z) {S S' : ExtendedSurface}
    {M : DecoratedCobordism ((DecoratedSurface.ofExtended (C := C) S).sum (.ofExtended S'))
      (.ofExtended (S.sum S'))}
    (hM : M.IsMappingCylinder (Diffeomorph.refl _ (S.sum S').surface.carrier _)) :
    (Z.tensor S S').toLinearMap = ((μ _ _).hom ≫ f M).hom :=
  (h.tensor_eq S S').trans (congrArg (fun g => ((μ _ _).hom ≫ g).hom)
    (h.isGraphFunctor.map_congr _ _ ((isMappingCylinder_plain_sum S S' _).isDiffeomorphic hM)))

end General

open RibbonGraphB in
/-- The source's theories: the restriction of the Reshetikhin–Turaev theory of a modular category
gives a connected closed manifold with a weight its Reshetikhin–Turaev invariant. -/
theorem isGraphInvariant_closed {C : Type u} [Category.{0} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}
    {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
    {f : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
    {Z : ExtendedTQFTB fun S => obj (DecoratedSurface.ofExtended S)}
    (hf : ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj f μ u) (h : IsRestriction obj f μ u Z)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    [hX : ConnectedSpace X.toBordismB.carrier] :
    ReshetikhinTuraev.IsGraphInvariant ℂ θ D
      (InManifold.void X.toBordismB.orientation : InManifold C X.toBordismB.orientation) X.weight
      (Z.unit (Z.map X (Z.unit.symm 1))) := by
  let M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
    DecoratedCobordism.plain rfl rfl X.toBordismB X.weight
  obtain ⟨T, hT, ⟨z, hz⟩, hv⟩ := hf.2.2 M hX
  obtain rfl : T = InManifold.void X.toBordismB.orientation :=
    InManifold.ext_figure (Eq.trans hT (CobordismGraph.figure_withoutRibbons rfl rfl _))
  have hu : ∀ r : ℂ, Z.unit.symm r = u.hom.hom r := LinearMap.congr_fun h.unit_eq
  have h0 : u.inv.hom ((f M).hom (u.hom.hom (1 : ℂ))) = z :=
    (congrArg (fun g : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => g.hom (1 : ℂ))
      (hv z hz)).trans (mul_one z)
  have h1 : (f M).hom (u.hom.hom (1 : ℂ)) = u.hom.hom z :=
    (u.toLinearEquiv.apply_symm_apply _).symm.trans (congrArg u.hom.hom h0)
  have h2 : Z.unit (Z.map X (Z.unit.symm 1)) = z := by
    rw [h.map_eq, hu]
    refine (Z.unit.eq_symm_apply).1 ?_
    rw [hu]
    exact h1
  rw [h2]
  exact hz

section Forget

variable {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-- The theory `Y`, read on decorated surfaces and cobordisms by forgetting marks and ribbons, has
the restriction `Z`. -/
abbrev Restricts (Y Z : ExtendedTQFTB V) : Prop :=
  IsRestriction (C := FGModuleCat.{0} ℂ) (fun S => ModuleCat.of ℂ (V S.toExtendedSurface))
    (fun {S T} M => ModuleCat.ofHom
      (Y.map (S := S.toExtendedSurface) (S' := T.toExtendedSurface) ⟨M.toBordismB, M.weight⟩))
    (fun S T => (Y.tensor S.toExtendedSurface T.toExtendedSurface).toModuleIso)
    Y.unit.symm.toModuleIso Z

/-- Example: such a theory has itself as restriction, and no other theory. -/
theorem restricts_iff (Y Z : ExtendedTQFTB V) : Restricts Y Z ↔ Z = Y := by
  have h : Restricts Y Y :=
    { isGraphFunctor := isGraphFunctor_forget Y
      map_eq := fun _ => rfl
      unit_eq := rfl
      tensor_eq := fun S S' =>
        (congrArg (· ∘ₗ (Y.tensor S S').toLinearMap) (Y.map_cylinder (S.sum S'))).symm }
  exact ⟨fun hZ => (existsUnique_isRestriction h.isGraphFunctor).unique hZ h, fun e => e ▸ h⟩

end Forget

/-- The theory of two colours, which has planes for connected surfaces. -/
abbrev twoColours := BordismB.Colouring.extended (Fin 2)

/-- The theory of one colour, which has lines. -/
abbrev line := BordismB.Colouring.extended PUnit

/-- Example: the theory of two colours. -/
theorem restricts_twoColours : Restricts twoColours twoColours :=
  (restricts_iff _ _).2 rfl

/-- The weights are kept: if a cobordism without points has the factor `κ ^ n` for the weight `n`,
the restriction gives the empty manifold of weight `n` the number `κ ^ n`. -/
theorem number_emptyBordism (κ : ℂˣ)
    {Z : ExtendedTQFTB fun S =>
      EmptyTheory.obj (DecoratedSurface.ofExtended (C := FGModuleCat.{0} ℂ) S)}
    (h : IsRestriction EmptyTheory.obj
      (fun M => ((κ ^ M.weight : ℂˣ) : ℂ) • EmptyTheory.map M) EmptyTheory.mul EmptyTheory.unit Z)
    (n : ℤ) : Z.unit (Z.map ⟨emptyBordism _ _, n⟩ (Z.unit.symm 1)) = (κ ^ n : ℂˣ) := by
  have h0 : IsEmpty (emptyBordism ExtendedSurface.empty.surface
    ExtendedSurface.empty.surface).carrier := inferInstance
  rw [h.map_eq, emptyTheory_map_eq_id _ h0]
  change Z.unit (((κ ^ n : ℂˣ) : ℂ) • Z.unit.symm 1) = _
  rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- Non-example: a functor with the maps of the theory of one colour and doubled isomorphisms
restricts to another theory. -/
theorem not_restricts_rescale (c : ℂˣ) (hc : (c : ℂ) = 2) :
    ¬ Restricts (ExtendedTheory.rescale c line) line := by
  rw [restricts_iff]
  intro h
  have he := congrArg (fun Z => Z.unit (line.unit.symm 1)) h
  change line.unit (line.unit.symm 1) = (c : ℂ) • line.unit (line.unit.symm 1) at he
  norm_num [hc] at he

/-- The theory of two colours with the sign `-1` on the products of two vectors that change sign
when the colours are exchanged. -/
abbrev signedColours := ExtendedTheory.signTwist twoColours
  (fun S => BordismB.Colouring.recolour (Equiv.swap 0 1) S.surface)
  (fun S x => funext fun c => congrArg x (LocallyConstant.ext fun p => by simp))
  (fun W x => LinearMap.congr_fun (BordismB.Colouring.colourMap_comp_recolour _ W.toBordismB) x)
  (fun _ _ _ _ => rfl) (fun v => BordismB.Colouring.recolour_of_isEmpty _ v)

/-- Non-example: a functor with the spaces, maps and unit of the theory of two colours, and with
these signs in the isomorphisms of disjoint unions, restricts to another theory. -/
theorem not_restricts_signedColours : ¬ Restricts signedColours twoColours := by
  rw [restricts_iff]
  intro h
  obtain ⟨p⟩ : Nonempty CGP.extendedSphere.surface.carrier := CGP.connectedSpace_sphere.toNonempty
  let x : LocallyConstant CGP.extendedSphere.surface.carrier (Fin 2) → ℂ :=
    fun c => if c p = 0 then 1 else -1
  have hx : BordismB.Colouring.recolour (Equiv.swap 0 1) _ x = -x := funext fun c => by
    rcases Fin.exists_fin_two.1 ⟨c p, rfl⟩ with hc | hc <;> simp [x, hc]
  have h1 : ExtendedTheory.signMap (BordismB.Colouring.recolour (Equiv.swap 0 1) _)
      (BordismB.Colouring.recolour (Equiv.swap 0 1) _) (x ⊗ₜ[ℂ] x) = -(x ⊗ₜ[ℂ] x) := by
    simp only [ExtendedTheory.signMap_tmul, hx, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module
  have h2 : twoColours.tensor CGP.extendedSphere CGP.extendedSphere (x ⊗ₜ[ℂ] x) =
      twoColours.tensor CGP.extendedSphere CGP.extendedSphere (ExtendedTheory.signMap
        (BordismB.Colouring.recolour (Equiv.swap 0 1) _)
        (BordismB.Colouring.recolour (Equiv.swap 0 1) _) (x ⊗ₜ[ℂ] x)) :=
    congrArg (fun Z => Z.tensor CGP.extendedSphere CGP.extendedSphere (x ⊗ₜ[ℂ] x)) h
  rw [h1, map_neg] at h2
  have h3 := congrFun h2 (LocallyConstant.const _ 0)
  change x (LocallyConstant.const _ 0) * x (LocallyConstant.const _ 0) =
    -(x (LocallyConstant.const _ 0) * x (LocallyConstant.const _ 0)) at h3
  norm_num [x] at h3

open Classical in
/-- Non-example: data that double on the cobordisms with ribbons are no functor, so they have no
restriction, though without ribbons they are the data of the theory of one colour. -/
theorem not_isRestriction_of_ribbons :
    ¬ IsRestriction (C := FGModuleCat.{0} ℂ)
      (fun S => ModuleCat.of ℂ (LocallyConstant S.surface.carrier PUnit → ℂ))
      (fun {S T} M => (if M.graph.figure = (∅, ∅) then (1 : ℂ) else 2) • ModuleCat.ofHom
        (line.map (S := S.toExtendedSurface) (S' := T.toExtendedSurface) ⟨M.toBordismB, M.weight⟩))
      (fun S T => (line.tensor S.toExtendedSurface T.toExtendedSurface).toModuleIso)
      line.unit.symm.toModuleIso line := by
  intro h
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl
    (poleSphere (𝟙_ (FGModuleCat.{0} ℂ)))
  have h1 := h.isGraphFunctor.map_id _ I hI
  have hne : I.graph.figure ≠ (∅, ∅) := by
    obtain ⟨ψ, -, hfig, -⟩ := hI
    rw [hfig]
    intro he
    exact (congrArg Prod.fst he).subset
      ⟨poleMark _, rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [if_neg hne, map_of_isMappingCylinder_refl line hI] at h1
  have h2 := congrFun (congrArg (fun g => g.hom fun _ => (1 : ℂ)) h1)
    (LocallyConstant.const _ PUnit.unit)
  change (2 : ℂ) * 1 = 1 at h2
  norm_num at h2

end FurtherTheory.RestrictedTheoryTest

end
