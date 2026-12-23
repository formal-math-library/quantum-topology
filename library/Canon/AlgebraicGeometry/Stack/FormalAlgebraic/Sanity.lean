import Canon.AlgebraicGeometry.Stack.FormalAlgebraic
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

universe u u'

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry IsLocalRing
  Pseudofunctor.CoGrothendieck

namespace CategoryTheory.Pseudofunctor.FormalAlgebraicSanity

/-- The point stack over `Y`: every fibre is the one-object discrete category. -/
abbrev pointStack (Y : Scheme.{u}) : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  ((Functor.const (Over Y)ᵒᵖ).obj (Cat.of (Discrete PUnit.{u + 1}))).toPseudofunctor'

/-- The unique object of a fibre of the point stack. -/
def pointStackPt {Y : Scheme.{u}} (T : Over Y) : (pointStack Y).obj (.mk (op T)) :=
  Discrete.mk PUnit.unit

/-- The unique morphism between two objects of a fibre of the point stack. -/
def pointStackHom {Y : Scheme.{u}} {T : Over Y} (a b : (pointStack Y).obj (.mk (op T))) :
    a ⟶ b :=
  eqToHom (Discrete.ext (Subsingleton.elim _ _))

/-- Morphisms in a fibre of the point stack are unique. -/
theorem pointStackHom_ext {Y : Scheme.{u}} {T : Over Y} {a b : (pointStack Y).obj (.mk (op T))}
    (f g : a ⟶ b) : f = g := by
  rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl

/-- The point stack satisfies descent for every topology. -/
theorem pointStack_isStack (Y : Scheme.{u}) (J : GrothendieckTopology (Over Y)) :
    (pointStack Y).IsStack J where
  isSheaf M N := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro T R _ x _
    refine ⟨pointStackHom _ _, ?_, ?_⟩
    · intro _ _ _
      exact pointStackHom_ext _ _
    · intro _ _
      exact pointStackHom_ext _ _
  essSurj_of_sieve R _ := ⟨fun D => ⟨pointStackPt _, ⟨DescentData.isoMk
    (fun _ => ⟨pointStackHom _ _, pointStackHom _ _, pointStackHom_ext _ _, pointStackHom_ext _ _⟩)
    (by intros; exact pointStackHom_ext _ _)⟩⟩⟩

/-- The terminal object `Y → pt` of `∫ᶜ pt`. -/
noncomputable def pointObj (Y : Scheme.{u}) : ∫ᶜ pointStack Y :=
  ⟨Over.mk (𝟙 Y), pointStackPt _⟩

/-- The morphism `σ → (Y → pt)`. -/
noncomputable def toPointObj {Y : Scheme.{u}} (σ : ∫ᶜ pointStack Y) : σ ⟶ pointObj Y :=
  ⟨Over.mkIdTerminal.from σ.base, pointStackHom _ _⟩

/-- Morphisms to `Y → pt` are unique. -/
theorem toPointObj_ext {Y : Scheme.{u}} {σ : ∫ᶜ pointStack Y} (f g : σ ⟶ pointObj Y) : f = g :=
  Hom.ext _ _ (Over.mkIdTerminal.hom_ext _ _) (pointStackHom_ext _ _)

/-- The constant prestack `B(ℤ/2)`: one object with automorphism group `ℤ/2`. -/
abbrev classifyingStack (Y : Scheme.{0}) : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const (Over Y)ᵒᵖ).obj (Cat.of (SingleObj (Multiplicative (ZMod 2))))).toPseudofunctor'

/-- The object `Y → B(ℤ/2)` of `∫ᶜ B(ℤ/2)`. -/
noncomputable def classifyingObj (Y : Scheme.{0}) : ∫ᶜ classifyingStack Y :=
  ⟨Over.mk (𝟙 Y), SingleObj.star (Multiplicative (ZMod 2))⟩

/-- The automorphism of `Y → B(ℤ/2)` over `𝟙 Y` given by `g ∈ ℤ/2`. -/
noncomputable def classifyingAut (Y : Scheme.{0}) (g : ZMod 2) :
    classifyingObj Y ⟶ classifyingObj Y :=
  ⟨𝟙 _, (Multiplicative.ofAdd g :
    SingleObj.star (Multiplicative (ZMod 2)) ⟶ SingleObj.star (Multiplicative (ZMod 2)))⟩

/-- The two automorphisms of `Y → B(ℤ/2)` are different. -/
theorem classifyingAut_zero_ne_one (Y : Scheme.{0}) :
    classifyingAut Y 0 ≠ classifyingAut Y 1 := fun h => by
  have e : Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 1 :=
    congrArg (fun f : classifyingObj Y ⟶ classifyingObj Y => (f.fiber : Multiplicative (ZMod 2))) h
  exact absurd e (by decide)

/-- The one-level chart `Y → pt` of the point stack over an affine scheme `Y`. -/
noncomputable def pointChart (Y : Scheme.{u}) [IsAffine Y] : (pointStack Y).IndAffineChart where
  J := PUnit.{u + 1}
  diagram := (Functor.const _).obj (pointObj Y)
  isAffine _ := show IsAffine Y from inferInstance
  isClosedImmersion _ := show IsClosedImmersion (𝟙 Y) from inferInstance
  surjective _ := show Surjective (𝟙 Y) from inferInstance

/-- `(Y → pt) ×_pt T = T`: the fibre product of the one-level chart with `T → pt`. -/
noncomputable def pointFibreProduct (Y : Scheme.{u}) [IsAffine Y] (τ : ∫ᶜ pointStack Y) :
    (pointChart Y).FibreProduct τ where
  level _ := τ
  fst _ := toPointObj τ
  snd _ := 𝟙 τ
  existsUnique_lift _ _ _ b := ⟨b, ⟨toPointObj_ext _ _, Category.comp_id b⟩,
    fun k hk => (Category.comp_id k).symm.trans hk.2⟩
  W := τ.base.left
  toBase := 𝟙 _
  incl _ := 𝟙 _
  mono_incl _ := inferInstance
  incl_toBase _ := by simp
  incl_comp _ k _ hsnd := by
    rw [Category.comp_id] at hsnd
    subst hsnd
    simp
  exists_factor _ g := ⟨PUnit.unit, g, Category.comp_id g⟩

/-- The formal atlas of the point stack over an affine `Y` given by the chart `Y → pt`. -/
noncomputable def pointFormalAtlas (Y : Scheme.{u}) [IsAffine Y] : (pointStack Y).FormalAtlas where
  I := PUnit.{u + 1}
  chart _ := pointChart Y
  fibreProduct _ τ := pointFibreProduct Y τ
  smooth _ _ := show Smooth (𝟙 _) from inferInstance
  exists_mem_range _ p := ⟨PUnit.unit, p, by simp [pointFibreProduct]; rfl⟩

/-- An affine scheme `Y`, as a stack over itself, is a formal algebraic stack. -/
theorem pointStack_isFormalAlgebraicStack (Y : Scheme.{u}) [IsAffine Y] :
    (pointStack Y).IsFormalAlgebraicStack where
  toIsStack := pointStack_isStack Y _
  isGroupoid _ := ⟨fun _ => ⟨⟨pointStackHom _ _, pointStackHom_ext _ _, pointStackHom_ext _ _⟩⟩⟩
  nonempty_formalAtlas := ⟨pointFormalAtlas Y⟩

/-- At a concrete base: `Spec ℤ` is a formal algebraic stack over itself. -/
theorem pointStack_specInt_isFormalAlgebraicStack :
    (pointStack (Spec (CommRingCat.of ℤ))).IsFormalAlgebraicStack :=
  pointStack_isFormalAlgebraicStack _

/-- The one-level chart of the point stack over `Spec ℤ`. -/
noncomputable def pointChartSpecInt : (pointStack (Spec (CommRingCat.of ℤ))).IndAffineChart :=
  pointChart _

/-- The fibre product of the one-level chart over `Spec ℤ` with the identity `Spec ℤ → pt`. -/
noncomputable def pointFibreProductSpecInt :
    pointChartSpecInt.FibreProduct (pointObj (Spec (CommRingCat.of ℤ))) :=
  pointFibreProduct _ _

/-- The formal atlas of the point stack over `Spec ℤ`. -/
noncomputable def pointFormalAtlasSpecInt : (pointStack (Spec (CommRingCat.of ℤ))).FormalAtlas :=
  pointFormalAtlas _

/-- Characterisation: all levels of an affine formal algebraic space have the same underlying
space; in particular one level is empty iff all are (the transitions are thickenings). -/
theorem IndAffineChart.isEmpty_level_iff {Y : Scheme.{u}}
    {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}} (U : F.IndAffineChart) (i j : U.J) :
    IsEmpty (U.diagram.obj i).base.left ↔ IsEmpty (U.diagram.obj j).base.left := by
  have key : ∀ {a b : U.J} (h : a ≤ b),
      IsEmpty (U.diagram.obj a).base.left ↔ IsEmpty (U.diagram.obj b).base.left := by
    intro a b h
    have := U.surjective (homOfLE h)
    constructor
    · intro ha
      refine ⟨fun y => ?_⟩
      obtain ⟨x, -⟩ := (U.diagram.map (homOfLE h)).base.left.surjective y
      exact ha.elim x
    · intro hb
      exact ⟨fun x => hb.elim ((U.diagram.map (homOfLE h)).base.left x)⟩
  obtain ⟨k, hik, hjk⟩ := U.isDirected.directed i j
  exact (key hik).trans (key hjk).symm

/-- Non-instance: a formal atlas with no charts forces every object `T → X` to live over the
empty scheme (the atlas must be surjective). -/
theorem isEmpty_of_formalAtlas_isEmpty {Y : Scheme.{u}}
    {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}} (A : F.FormalAtlas) [IsEmpty A.I]
    (τ : ∫ᶜ F) : IsEmpty τ.base.left :=
  ⟨fun p => by
    obtain ⟨i, -⟩ := A.exists_mem_range τ p
    exact isEmptyElim i⟩

/-- Characterisation: every point of every `T → X` of a formal algebraic stack lifts along some
`T_λ ×_X T → T` for a level `T_λ` of an affine formal algebraic space over `X`. -/
theorem exists_level_lift {Y : Scheme.{u}} {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}}
    [F.IsFormalAlgebraicStack] (τ : ∫ᶜ F) (p : τ.base.left) :
    ∃ (U : F.IndAffineChart) (j : U.J) (σ : ∫ᶜ F) (_ : σ ⟶ U.diagram.obj j) (b : σ ⟶ τ)
      (x : σ.base.left), b.base.left x = p := by
  obtain ⟨A⟩ := IsFormalAlgebraicStack.nonempty_formalAtlas (F := F)
  obtain ⟨i, w, hw⟩ := A.exists_mem_range τ p
  obtain ⟨j, g', hg'⟩ :=
    (A.fibreProduct i τ).exists_factor _ ((A.fibreProduct i τ).W.fromSpecStalk w)
  let cp : Spec ((A.fibreProduct i τ).W.presheaf.stalk w) :=
    closedPoint ((A.fibreProduct i τ).W.presheaf.stalk w)
  have h1 : (A.fibreProduct i τ).incl j (g' cp) = w :=
    (Scheme.Hom.comp_apply g' _ cp).symm.trans
      ((congrArg (fun f => f cp) hg').trans Scheme.fromSpecStalk_closedPoint)
  refine ⟨A.chart i, j, _, (A.fibreProduct i τ).fst j, (A.fibreProduct i τ).snd j, g' cp, ?_⟩
  rw [← (A.fibreProduct i τ).incl_toBase j, Scheme.Hom.comp_apply, h1, hw]

/-- Non-instance: for `B(ℤ/2)`, `pt ×_{B(ℤ/2)} pt` is not `pt`: in any fibre product of the
one-level chart `Y → B(ℤ/2)` with itself the projection `ω → (Y → B(ℤ/2))` is not invertible,
since the spans `(1, 0)` and `(1, 1)` would lift to the same morphism. -/
theorem not_isIso_fst_classifyingStack (Y : Scheme.{0})
    (U : (classifyingStack Y).IndAffineChart) (j : U.J) (hU : U.diagram.obj j = classifyingObj Y)
    (P : U.FibreProduct (classifyingObj Y)) : ¬ IsIso (P.fst j) := by
  intro h
  obtain ⟨k₀, ⟨h₀a, h₀b⟩, -⟩ := P.existsUnique_lift j (eqToHom hU.symm) (classifyingAut Y 0)
  obtain ⟨k₁, ⟨h₁a, h₁b⟩, -⟩ := P.existsUnique_lift j (eqToHom hU.symm) (classifyingAut Y 1)
  have hk : k₀ = k₁ := by rw [← cancel_mono (P.fst j), h₀a, h₁a]
  exact classifyingAut_zero_ne_one Y (by rw [← h₀b, ← h₁b, hk])

end CategoryTheory.Pseudofunctor.FormalAlgebraicSanity
