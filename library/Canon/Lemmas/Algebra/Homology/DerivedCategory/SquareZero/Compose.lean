/-
Square-zero thickenings in two parameters.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Thickening
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Square-zero thickenings in two parameters

A thickening of `B'` whose twist extends that of a thickening `B'` of `B`, with a second action
that restricts to that of `B'`, makes its category a thickening of `B` with two actions: the
reductions are composed and the twist is the double of that of `B`.

## Main definitions

* `CategoryTheory.doubleFunctor`: the sum of two copies.
* `CategoryTheory.SquareZeroThickening.compose`
-/

universe v v' v'' u u' u''

open CategoryTheory Category Limits

noncomputable section

namespace CategoryTheory

/-- The sum of two copies of an object. -/
def doubleFunctor (C : Type u) [Category.{v} C] [Abelian C] : C ⥤ C where
  obj X := X ⊞ X
  map f := biprod.map f f

variable {C : Type u} [Category.{v} C] [Abelian C]

instance : (doubleFunctor C).Additive where
  map_add {X Y f g} := by
    show biprod.map (f + g) (f + g) = biprod.map f f + biprod.map g g
    ext <;> simp

theorem preservesFiniteLimits_and_colimits_doubleFunctor :
    PreservesFiniteLimits (doubleFunctor C) ∧ PreservesFiniteColimits (doubleFunctor C) := by
  refine ((doubleFunctor C).exact_tfae.out 0 3).1 fun S hS => ?_
  have := hS.mono_f
  have := hS.epi_g
  have : Mono (S.map (doubleFunctor C)).f := inferInstanceAs (Mono (biprod.map S.f S.f))
  have : Epi (S.map (doubleFunctor C)).g := inferInstanceAs (Epi (biprod.map S.g S.g))
  refine
    { exact := (ShortComplex.exact_iff_exact_up_to_refinements _).2
        fun A (x : A ⟶ S.X₂ ⊞ S.X₂) hx => ?_ }
  have h₁ : (x ≫ biprod.fst) ≫ S.g = 0 := by
    have := congrArg (· ≫ biprod.fst) (show x ≫ biprod.map S.g S.g = 0 from hx)
    simpa using this
  have h₂ : (x ≫ biprod.snd) ≫ S.g = 0 := by
    have := congrArg (· ≫ biprod.snd) (show x ≫ biprod.map S.g S.g = 0 from hx)
    simpa using this
  obtain ⟨y₁, hy₁⟩ := hS.exact.lift' _ h₁
  obtain ⟨y₂, hy₂⟩ := hS.exact.lift' _ h₂
  refine ⟨A, 𝟙 A, inferInstance, biprod.lift y₁ y₂, ?_⟩
  show 𝟙 A ≫ x = biprod.lift y₁ y₂ ≫ biprod.map S.f S.f
  refine biprod.hom_ext _ _ ?_ ?_ <;> simp [hy₁, hy₂]

instance : PreservesFiniteLimits (doubleFunctor C) :=
  preservesFiniteLimits_and_colimits_doubleFunctor.1

instance : PreservesFiniteColimits (doubleFunctor C) :=
  preservesFiniteLimits_and_colimits_doubleFunctor.2

/-- An additive functor commutes with sums of two copies. -/
def doubleFunctorComm {D : Type u'} [Category.{v'} D] [Abelian D] (G : C ⥤ D) [G.Additive] :
    doubleFunctor C ⋙ G ≅ G ⋙ doubleFunctor D :=
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  NatIso.ofComponents (fun X => G.mapBiprod X X) fun {X Y} f => by
    show G.map (biprod.map f f) ≫ (G.mapBiprod Y Y).hom =
      (G.mapBiprod X X).hom ≫ biprod.map (G.map f) (G.map f)
    refine biprod.hom_ext _ _ ?_ ?_ <;>
      simp only [assoc, Functor.mapBiprod_hom, biprod.map_fst, biprod.map_snd, biprod.lift_fst,
        biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, ← Functor.map_comp]

/-- Its inverse. -/
theorem doubleFunctorComm_inv_app {D : Type u'} [Category.{v'} D] [Abelian D] (G : C ⥤ D)
    [G.Additive] (X : C) :
    (doubleFunctorComm G).inv.app X = biprod.desc (G.map biprod.inl) (G.map biprod.inr) :=
  rfl

namespace SquareZeroThickening

variable {B : Type u} [Category.{v} B] [Abelian B] {B' : Type u'} [Category.{v'} B'] [Abelian B']
  {B'' : Type u''} [Category.{v''} B''] [Abelian B'']
  (𝔗₁ : SquareZeroThickening B' B'') (𝔗 : SquareZeroThickening B B') (δ : 𝔗₁.T' ⟶ 𝟭 B'')
  (q : 𝔗₁.T ≅ 𝔗.T')
  (hδ : ∀ X, 𝔗₁.twistIso.hom.app X ≫ 𝔗₁.i.map (q.hom.app X ≫ 𝔗.ε.app X) =
    δ.app (𝔗₁.i.obj X))

/-- The two twists agree on the special fibre. -/
def composeTwist (N : B) :
    𝔗₁.T'.obj (𝔗₁.i.obj (𝔗.i.obj N)) ≅ 𝔗₁.i.obj (𝔗.i.obj (𝔗.T.obj N)) :=
  𝔗₁.twistIso.app _ ≪≫ 𝔗₁.i.mapIso (q.app _ ≪≫ 𝔗.twistIso.app N)

theorem composeTwist_naturality {N N' : B} (f : N ⟶ N') :
    𝔗₁.T'.map (𝔗₁.i.map (𝔗.i.map f)) ≫ (composeTwist 𝔗₁ 𝔗 q N').hom =
      (composeTwist 𝔗₁ 𝔗 q N).hom ≫ 𝔗₁.i.map (𝔗.i.map (𝔗.T.map f)) := by
  have h₁ := 𝔗₁.twistIso.hom.naturality (𝔗.i.map f)
  have h₂ := q.hom.naturality (𝔗.i.map f)
  have h₃ := 𝔗.twistIso.hom.naturality f
  simp only [Functor.comp_map] at h₁ h₃
  simp only [composeTwist, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, assoc,
    Functor.map_comp]
  rw [reassoc_of% h₁, ← 𝔗₁.i.map_comp, ← 𝔗₁.i.map_comp, ← 𝔗₁.i.map_comp, ← 𝔗₁.i.map_comp,
    reassoc_of% h₂, h₃]

/-- Reduced after reducing, as a map. -/
def composeUnit : 𝟭 B'' ⟶ (𝔗₁.red ⋙ 𝔗.red) ⋙ 𝔗.i ⋙ 𝔗₁.i where
  app X := 𝔗₁.unit.app X ≫ 𝔗₁.i.map (𝔗.unit.app (𝔗₁.red.obj X))
  naturality X Y f := by
    have h₁ := 𝔗₁.unit.naturality f
    have h₂ := 𝔗.unit.naturality (𝔗₁.red.map f)
    simp only [Functor.id_map, Functor.comp_map] at h₁ h₂ ⊢
    rw [reassoc_of% h₁, assoc, ← 𝔗₁.i.map_comp, ← 𝔗₁.i.map_comp, h₂]

/-- Both actions. -/
def composeAct : 𝔗₁.T' ⋙ doubleFunctor B'' ⟶ 𝟭 B'' where
  app X := biprod.desc (𝔗₁.ε.app X) (δ.app X)
  naturality X Y f := by
    show biprod.map (𝔗₁.T'.map f) (𝔗₁.T'.map f) ≫ _ = biprod.desc _ _ ≫ f
    ext
    · simp
    · simp

include hδ in
theorem δ_comp_composeUnit (X : B'') : δ.app X ≫ (composeUnit 𝔗₁ 𝔗).app X = 0 := by
  have h := δ.naturality (𝔗₁.unit.app X)
  simp only [Functor.id_map, Functor.comp_obj] at h
  show δ.app X ≫ 𝔗₁.unit.app X ≫ 𝔗₁.i.map _ = 0
  rw [← reassoc_of% h, ← hδ, assoc, ← 𝔗₁.i.map_comp, assoc, 𝔗.zero, comp_zero,
    Functor.map_zero, comp_zero, comp_zero]

include hδ in
theorem exact_compose (X : B'') (h : biprod.desc (𝔗₁.ε.app X) (δ.app X) ≫
    (composeUnit 𝔗₁ 𝔗).app X = 0) :
    (ShortComplex.mk (biprod.desc (𝔗₁.ε.app X) (δ.app X)) _ h).Exact := by
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun A (x : A ⟶ X) hx => ?_
  have hx' : (x ≫ 𝔗₁.unit.app X) ≫ 𝔗₁.i.map (𝔗.unit.app (𝔗₁.red.obj X)) = 0 :=
    (assoc _ _ _).trans hx
  obtain ⟨A₁, π₁, _, (z : A₁ ⟶ 𝔗₁.i.obj (𝔗.T'.obj (𝔗₁.red.obj X))), hz⟩ :=
    ((𝔗.exact (𝔗₁.red.obj X)).map 𝔗₁.i).exact_up_to_refinements _ hx'
  replace hz : π₁ ≫ x ≫ 𝔗₁.unit.app X = z ≫ 𝔗₁.i.map (𝔗.ε.app (𝔗₁.red.obj X)) := hz
  let p : 𝔗₁.T'.obj X ⟶ 𝔗₁.i.obj (𝔗.T'.obj (𝔗₁.red.obj X)) :=
    𝔗₁.T'.map (𝔗₁.unit.app X) ≫ 𝔗₁.twistIso.hom.app _ ≫ 𝔗₁.i.map (q.hom.app _)
  have : Epi p := by
    have : Epi (𝔗₁.T'.map (𝔗₁.unit.app X)) := inferInstance
    exact epi_comp _ _
  obtain ⟨A₂, π₂, _, w, hw⟩ := surjective_up_to_refinements_of_epi p z
  have hd : (π₂ ≫ π₁ ≫ x - @CategoryStruct.comp B'' _ _ _ X w (δ.app X)) ≫ 𝔗₁.unit.app X = 0 := by
    have h : δ.app X ≫ 𝔗₁.unit.app X =
        𝔗₁.T'.map (𝔗₁.unit.app X) ≫ δ.app (𝔗₁.i.obj (𝔗₁.red.obj X)) :=
      (δ.naturality (𝔗₁.unit.app X)).symm
    rw [Preadditive.sub_comp, assoc, assoc, assoc, hz, h, ← hδ, ← assoc π₂ z, hw,
      Functor.map_comp, sub_eq_zero]
    simp only [p, assoc]
  obtain ⟨A₃, π₃, _, v, hv⟩ := (𝔗₁.exact X).exact_up_to_refinements _ hd
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance, biprod.lift v (π₃ ≫ w), ?_⟩
  show (π₃ ≫ π₂ ≫ π₁) ≫ x = biprod.lift v (π₃ ≫ w) ≫ biprod.desc (𝔗₁.ε.app X) (δ.app X)
  rw [biprod.lift_desc, ← hv, Preadditive.comp_sub, assoc, assoc, assoc, sub_add_cancel]

/-- The two twists agree on the special fibre, naturally. -/
def composeTwistIso : (𝔗.i ⋙ 𝔗₁.i) ⋙ 𝔗₁.T' ≅ 𝔗.T ⋙ 𝔗.i ⋙ 𝔗₁.i :=
  NatIso.ofComponents (composeTwist 𝔗₁ 𝔗 q) fun f => composeTwist_naturality 𝔗₁ 𝔗 q f

/-- **The thickening with both actions.** -/
def compose : SquareZeroThickening B B'' :=
  have : PreservesFiniteLimits (𝔗.i ⋙ 𝔗₁.i) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (𝔗.i ⋙ 𝔗₁.i) := comp_preservesFiniteColimits _ _
  have : PreservesFiniteLimits (𝔗₁.T' ⋙ doubleFunctor B'') := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (𝔗₁.T' ⋙ doubleFunctor B'') := comp_preservesFiniteColimits _ _
  { i := 𝔗.i ⋙ 𝔗₁.i
    red := 𝔗₁.red ⋙ 𝔗.red
    T := 𝔗.T ⋙ doubleFunctor B
    T' := 𝔗₁.T' ⋙ doubleFunctor B''
    unit := composeUnit 𝔗₁ 𝔗
    ε := composeAct 𝔗₁ δ
    twistIso := (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (composeTwistIso 𝔗₁ 𝔗 q) (doubleFunctor B'') ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft 𝔗.T (doubleFunctorComm (𝔗.i ⋙ 𝔗₁.i)).symm ≪≫
      (Functor.associator _ _ _).symm
    ε_i := fun N => by
      show biprod.desc (𝔗₁.ε.app _) (δ.app _) = 0
      refine biprod.hom_ext' _ _ ?_ ?_
      · exact (biprod.inl_desc _ _).trans ((𝔗₁.ε_i _).trans comp_zero.symm)
      · refine (biprod.inr_desc _ _).trans (Eq.trans ?_ comp_zero.symm)
        show δ.app (𝔗₁.i.obj (𝔗.i.obj N)) = 0
        rw [← hδ, 𝔗.ε_i, comp_zero, Functor.map_zero, comp_zero]
    zero := fun X => by
      show biprod.desc (𝔗₁.ε.app X) (δ.app X) ≫ (composeUnit 𝔗₁ 𝔗).app X = 0
      refine biprod.hom_ext' _ _ ?_ ?_
      · exact (biprod.inl_desc_assoc _ _ _).trans (Eq.trans ((reassoc_of% (𝔗₁.zero X)) _)
          (zero_comp.trans comp_zero.symm))
      · exact (biprod.inr_desc_assoc _ _ _).trans
          ((δ_comp_composeUnit 𝔗₁ 𝔗 δ q hδ X).trans comp_zero.symm)
    exact := fun X => exact_compose 𝔗₁ 𝔗 δ q hδ X _
    epi_unit := fun X => epi_comp _ _ }

/-- The map of twists. -/
theorem compose_twistIso_hom_app (N : B) :
    (compose 𝔗₁ 𝔗 δ q hδ).twistIso.hom.app N =
      biprod.map (composeTwist 𝔗₁ 𝔗 q N).hom (composeTwist 𝔗₁ 𝔗 q N).hom ≫
        biprod.desc ((𝔗.i ⋙ 𝔗₁.i).map biprod.inl) ((𝔗.i ⋙ 𝔗₁.i).map biprod.inr) := by
  simp [compose, composeTwistIso, doubleFunctor]
  rfl

/-- The map of twists on the first copy. -/
theorem inl_compose_twistIso_hom {N Z : B} (g : 𝔗.T.obj N ⊞ 𝔗.T.obj N ⟶ Z) :
    biprod.inl ≫ (compose 𝔗₁ 𝔗 δ q hδ).twistIso.hom.app N ≫ (𝔗.i ⋙ 𝔗₁.i).map g =
      (composeTwist 𝔗₁ 𝔗 q N).hom ≫ (𝔗.i ⋙ 𝔗₁.i).map (biprod.inl ≫ g) :=
  (congrArg (biprod.inl ≫ · ≫ _) (compose_twistIso_hom_app 𝔗₁ 𝔗 δ q hδ N)).trans
    ((congrArg (biprod.inl ≫ ·) (assoc _ _ _)).trans ((biprod.inl_map_assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((biprod.inl_desc_assoc _ _ _).trans
        ((𝔗.i ⋙ 𝔗₁.i).map_comp _ _).symm))))

/-- The map of twists on the second copy. -/
theorem inr_compose_twistIso_hom {N Z : B} (g : 𝔗.T.obj N ⊞ 𝔗.T.obj N ⟶ Z) :
    biprod.inr ≫ (compose 𝔗₁ 𝔗 δ q hδ).twistIso.hom.app N ≫ (𝔗.i ⋙ 𝔗₁.i).map g =
      (composeTwist 𝔗₁ 𝔗 q N).hom ≫ (𝔗.i ⋙ 𝔗₁.i).map (biprod.inr ≫ g) :=
  (congrArg (biprod.inr ≫ · ≫ _) (compose_twistIso_hom_app 𝔗₁ 𝔗 δ q hδ N)).trans
    ((congrArg (biprod.inr ≫ ·) (assoc _ _ _)).trans ((biprod.inr_map_assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((biprod.inr_desc_assoc _ _ _).trans
        ((𝔗.i ⋙ 𝔗₁.i).map_comp _ _).symm))))

/-- Flatness for both actions. -/
theorem isFlat_compose {X : B''}
    (h : ∀ ⦃A : B''⦄ (y y' : A ⟶ 𝔗₁.T'.obj X), y ≫ 𝔗₁.ε.app X + y' ≫ δ.app X = 0 →
      y ≫ 𝔗₁.T'.map ((composeUnit 𝔗₁ 𝔗).app X) = 0 ∧
        y' ≫ 𝔗₁.T'.map ((composeUnit 𝔗₁ 𝔗).app X) = 0) :
    (compose 𝔗₁ 𝔗 δ q hδ).IsFlat X := fun A z hz => by
  let z' : A ⟶ 𝔗₁.T'.obj X ⊞ 𝔗₁.T'.obj X := z
  have hz' : z' ≫ biprod.desc (𝔗₁.ε.app X) (δ.app X) = 0 := hz
  have e := h (z' ≫ biprod.fst) (z' ≫ biprod.snd) (by
    rw [assoc, assoc, ← Preadditive.comp_add, ← biprod.desc_eq, hz'])
  show z' ≫ biprod.map (𝔗₁.T'.map ((composeUnit 𝔗₁ 𝔗).app X))
    (𝔗₁.T'.map ((composeUnit 𝔗₁ 𝔗).app X)) = 0
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [assoc, biprod.map_fst, ← assoc, e.1, zero_comp]
  · rw [assoc, biprod.map_snd, ← assoc, e.2, zero_comp]

end SquareZeroThickening

end CategoryTheory

end
