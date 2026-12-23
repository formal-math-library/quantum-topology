import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.Connection.TangentTranslate
import Canon.Lemmas.ClassicalLanglands.Coherent.FlatSections
import Canon.Lemmas.CategoryTheory.FourierMukai.Convolution

/-!
# The bundle measuring translation invariance

For a family `L` over `T` of line bundles on a group scheme `A`, the line bundle
`μ^*L ⊗ (p^*L ⊗ q^*L)^∨` on `A × (A × T)` is trivial at a point of `A × T` when translation by
that point fixes `L` up to a constant bundle. If `L` is invariant under
infinitesimal translation, as with a connection along `A`, triviality at a point passes to its
infinitesimal translates.

## Main results

* `ClassicalLanglands.nonempty_seesawBundle_tangentTranslate`: invariance.
* `ClassicalLanglands.bijective_baseToSections_snd`: functions on `A × Spec S`.
* `AlgebraicGeometry.Scheme.Modules.isFlatOverSpec_of_isInvertible`: flatness.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry Limits

open scoped DualNumber

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y Z : Scheme.{u}}

/-- The pullback along a composite, the composite given by an equation. -/
def pullbackPullbackIso {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z} (h : a ≫ b = c) (L : Z.Modules) :
    (pullback a).obj ((pullback b).obj L) ≅ (pullback c).obj L :=
  (pullbackComp a b).app L ≪≫ (pullbackCongr h).app L

/-- An invertible module on a flat scheme over an affine base is flat over it. -/
theorem isFlatOverSpec_of_isInvertible {S : CommRingCat.{u}} (f : X ⟶ Spec S) [Flat f]
    {L : X.Modules} (hL : L.IsInvertible) : IsFlatOverSpec f L := by
  have := hL.isQuasicoherent
  refine isFlatOver_of_flat_sections f fun x => ?_
  obtain ⟨U, hx, e, he⟩ := hL.exists_isGenerator x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  refine ⟨V, hV, hxV, ?_⟩
  let := sectionsModuleOver f L V
  let φ := baseToSections f V
  let : Algebra S Γ(X, V) := φ.hom.toAlgebra
  have hflat : φ.hom.Flat := by
    rw [show φ = (Scheme.ΓSpecIso S).inv ≫ f.appLE ⊤ V le_top from rfl, CommRingCat.hom_comp]
    exact (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)).comp
      (f.flat_appLE (isAffineOpen_top _) hV _)
  have : Module.Flat S Γ(X, V) := hflat
  let g : Γ(X, V) →ₗ[S] Γ(L, V) :=
    { toFun := fun r => r • L.res hVU e
      map_add' := fun r r' => add_smul r r' _
      map_smul' := fun a r => mul_smul (φ a) r (L.res hVU e) }
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective g (he V hVU)).symm

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {A T Y Y' : Over (Spec (CommRingCat.of k))}

/-- Products with a map of the parameters form a cartesian square of schemes. -/
theorem isPullback_whiskerLeft_left (g : Y' ⟶ Y) :
    IsPullback (A ◁ g).left (snd A Y').left (snd A Y).left g.left :=
  (FourierMukai.isPullback_snd_whiskerLeft A g).flip.map (Over.forget _)

section Functions

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))}

/-- If `A` is proper with only constant functions, functions on `A × Spec S` come from `S`. -/
theorem bijective_baseToSections_snd [IsProper A.hom] (hA : Function.Bijective A.hom.appTop)
    (S : CommAlgCat.{u} k) :
    Function.Bijective (Scheme.Modules.baseToSections (A := CommRingCat.of S)
      (snd A ((algSpec (CommRingCat.of k)).obj (op S))).left ⊤) := by
  let T := (algSpec (CommRingCat.of k)).obj (op S)
  have H : IsPullback (fst A T).left (snd A T).left A.hom T.hom := IsPullback.of_hasPullback _ _
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left :=
    quasiSeparatedSpace_of_quasiSeparated A.hom
  have : CompactSpace T.left := inferInstanceAs (CompactSpace (Spec (CommRingCat.of S)))
  have : QuasiSeparatedSpace T.left :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of S)))
  have h := bijective_appTop_snd H hA
  change Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ (snd A T).left.appTop ≫
    (A ⊗ T).left.presheaf.map (homOfLE le_top).op)
  rw [show (homOfLE (le_top : (⊤ : (A ⊗ T).left.Opens) ≤ ⊤)).op = 𝟙 _ from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id, Category.comp_id]
  exact h.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of S)).inv)

end Functions

variable [GrpObj A]

variable (A T) in
/-- The map `(x, (a, t)) ↦ (x a, t)`. -/
abbrev addMap : A ⊗ (A ⊗ T) ⟶ A ⊗ T :=
  lift (fst A (A ⊗ T) * (snd A (A ⊗ T) ≫ fst A T)) (snd A (A ⊗ T) ≫ snd A T)

/-- The bundle `μ^*L ⊗ (p^*L ⊗ q^*L)^∨` on `A × (A × T)`. -/
def seesawBundle (L : (A ⊗ T).left.Modules) : (A ⊗ (A ⊗ T)).left.Modules :=
  Scheme.Modules.tensorObj ((Scheme.Modules.pullback (addMap A T).left).obj L)
    (Scheme.Modules.dual (Scheme.Modules.tensorObj
      ((Scheme.Modules.pullback (A ◁ snd A T).left).obj L)
      ((Scheme.Modules.pullback (snd A (A ⊗ T)).left).obj L)))

variable {L : (A ⊗ T).left.Modules}

/-- The bundle is invertible. -/
theorem isInvertible_seesawBundle (hL : Scheme.Modules.IsInvertible L) :
    Scheme.Modules.IsInvertible (seesawBundle L) :=
  (hL.pullback _).tensorObj ((hL.pullback _).tensorObj (hL.pullback _)).dual

/-- Triviality at a point, read on `L`. -/
theorem nonempty_seesawBundle_iso_unit_iff (hL : Scheme.Modules.IsInvertible L) (h : Y ⟶ A ⊗ T) :
    Nonempty ((Scheme.Modules.pullback (A ◁ h).left).obj (seesawBundle L) ≅
        SheafOfModules.unit (A ⊗ Y).left.ringCatSheaf) ↔
      Nonempty ((Scheme.Modules.pullback ((A ◁ h) ≫ addMap A T).left).obj L ≅
        Scheme.Modules.tensorObj
          ((Scheme.Modules.pullback ((A ◁ h) ≫ A ◁ snd A T).left).obj L)
          ((Scheme.Modules.pullback ((A ◁ h) ≫ snd A (A ⊗ T)).left).obj L)) := by
  rw [seesawBundle, Scheme.Modules.nonempty_pullback_tensorObj_dual_iso_unit_iff _ (hL.pullback _)
    ((hL.pullback _).tensorObj (hL.pullback _))]
  obtain ⟨e⟩ := Scheme.Modules.nonempty_pullback_tensorObj_iso (A ◁ h).left
    (hL.pullback (A ◁ snd A T).left) (hL.pullback (snd A (A ⊗ T)).left)
  have hc : ∀ f : A ⊗ (A ⊗ T) ⟶ A ⊗ T, (A ◁ h).left ≫ f.left = ((A ◁ h) ≫ f).left :=
    fun _ => rfl
  let e' := e ≪≫ Scheme.Modules.tensorMapIso
    (Scheme.Modules.pullbackPullbackIso (hc _) L) (Scheme.Modules.pullbackPullbackIso (hc _) L)
  let e₀ := Scheme.Modules.pullbackPullbackIso (hc (addMap A T)) L
  exact ⟨fun ⟨φ⟩ => ⟨e₀.symm ≪≫ φ ≪≫ e'⟩, fun ⟨φ⟩ => ⟨e₀ ≪≫ φ ≪≫ e'.symm⟩⟩

/-- Triviality at a point depends only on the point up to pullback. -/
theorem nonempty_seesawBundle_comp (g : Y' ⟶ Y) (h : Y ⟶ A ⊗ T)
    (htriv : Nonempty ((Scheme.Modules.pullback (A ◁ h).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ Y).left.ringCatSheaf)) :
    Nonempty ((Scheme.Modules.pullback (A ◁ (g ≫ h)).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ Y').left.ringCatSheaf) := by
  obtain ⟨e⟩ := htriv
  exact ⟨(Scheme.Modules.pullbackPullbackIso
    (show (A ◁ g).left ≫ (A ◁ h).left = (A ◁ (g ≫ h)).left by
      rw [← Over.comp_left, whiskerLeft_comp]) _).symm ≪≫
    (Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _⟩

/-- Tangent invariance carries triviality at a point to its infinitesimal translates. -/
theorem nonempty_seesawBundle_tangentTranslate (hL : Scheme.Modules.IsInvertible L)
    (hC : IsTangentInvariant L)
    (τ : Y ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[ε])))
    (v : TangentVector k A) (h : Y ⟶ A ⊗ T)
    (htriv : Nonempty ((Scheme.Modules.pullback (A ◁ h).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ Y).left.ringCatSheaf)) :
    Nonempty ((Scheme.Modules.pullback (A ◁ tangentTranslate τ v h).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ Y).left.ringCatSheaf) := by
  rw [nonempty_seesawBundle_iso_unit_iff hL] at htriv ⊢
  have hμ : (A ◁ tangentTranslate τ v h) ≫ addMap A T =
      tangentTranslate (snd A Y ≫ τ) v ((A ◁ h) ≫ addMap A T) := by
    ext1
    · simp [addMap, tangentTranslate, MonObj.comp_mul]
      exact (_root_.mul_assoc _ _ _).symm
    · simp [addMap, tangentTranslate]
  have hq : (A ◁ tangentTranslate τ v h) ≫ snd A (A ⊗ T) =
      tangentTranslate (snd A Y ≫ τ) v ((A ◁ h) ≫ snd A (A ⊗ T)) := by
    ext1
    · simp [tangentTranslate, MonObj.comp_mul]
    · simp [tangentTranslate]
  have hp : (A ◁ tangentTranslate τ v h) ≫ A ◁ snd A T = (A ◁ h) ≫ A ◁ snd A T := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, tangentTranslate, lift_snd]
  rw [hμ, hq, hp]
  obtain ⟨φ⟩ := htriv
  obtain ⟨eμ⟩ := hC _ (snd A Y ≫ τ) v ((A ◁ h) ≫ addMap A T)
  obtain ⟨eq⟩ := hC _ (snd A Y ≫ τ) v ((A ◁ h) ≫ snd A (A ⊗ T))
  exact ⟨eμ ≪≫ φ ≪≫ Scheme.Modules.tensorMapIso (Iso.refl _) eq.symm⟩

end ClassicalLanglands

end
