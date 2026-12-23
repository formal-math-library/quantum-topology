import Canon.AlgebraicTopology.Spectrum.GammaSpace.GroupCompletion
import Canon.AlgebraicTopology.Spectrum.GammaSpace.KTheory
import Mathlib.Topology.Homotopy.Path

universe u

open CategoryTheory Limits Opposite MonoidalCategory unitInterval FinBasedSet

noncomputable section

namespace GammaSpace.GroupCompletionSanity

/-- The Γ-space `HZ`. -/
abbrev hz : GammaSpace.{0} := intEilenbergMacLane

/-- `HZ(A)` is discrete. -/
instance (A : FinBasedSet) : DiscreteTopology (hz.obj.obj A) := ⟨rfl⟩

/-- The generator `[1] ∈ HZ(1₊)`. -/
def gen : hz.obj.obj (plus 1) := ReducedFreeAbelianGroup.of (none : Option (Fin 1)) (some 0)

/-- The inclusion `i₂ : 1₊ → 2₊` of the second point. -/
def incSnd : plus 1 ⟶ plus 2 := ObjectProperty.homMk ⟨Option.map fun _ => 1, rfl⟩

/-- `HZ(α)` on a class `[g]` is `[α_* g]`. -/
theorem hz_map_mk {A B : FinBasedSet} (α : A ⟶ B) (g : A.obj.X →₀ ℤ) :
    hz.obj.map α (QuotientAddGroup.mk g : ReducedFreeAbelianGroup A.obj.point) =
      (QuotientAddGroup.mk (Finsupp.mapDomain α.hom.toFun g) :
        ReducedFreeAbelianGroup B.obj.point) := rfl

/-- A class supported at the basepoint vanishes. -/
theorem mk_eq_zero_of_some {n : ℕ} (g : Option (Fin n) →₀ ℤ) (hg : ∀ i, g (some i) = 0) :
    (QuotientAddGroup.mk g : ReducedFreeAbelianGroup (none : Option (Fin n))) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2
    ⟨g none, Finsupp.ext fun o => by
      cases o with
      | none => simp
      | some i => simp [hg i]⟩)

/-- `ψ : HZ(1₊) → HZ(2₊)`, `x ↦ [1] + i₂ x`. -/
def hzψ : hz.obj.obj (plus 1) ⟶ hz.obj.obj (plus 2) :=
  TopCat.ofHom (X := hz.obj.obj (plus 1)) (Y := hz.obj.obj (plus 2))
    ⟨fun x => show ReducedFreeAbelianGroup (none : Option (Fin 2)) from
      (ReducedFreeAbelianGroup.of (none : Option (Fin 2)) (some 0) :
        ReducedFreeAbelianGroup (none : Option (Fin 2))) +
      (show ReducedFreeAbelianGroup (none : Option (Fin 2)) from hz.obj.map incSnd x),
    continuous_of_discreteTopology⟩

/-- `α_* ψ[g] = [α(1)] + [(α ∘ i₂)_* g]`. -/
theorem hz_map_hzψ_mk (α : plus 2 ⟶ plus 1) (g : Option (Fin 1) →₀ ℤ) :
    hz.obj.map α (hzψ (QuotientAddGroup.mk g)) =
      (QuotientAddGroup.mk (Finsupp.single (α.hom.toFun (some 0)) 1 +
        Finsupp.mapDomain (α.hom.toFun ∘ Option.map fun _ => (1 : Fin 2)) g) :
        ReducedFreeAbelianGroup (none : Option (Fin 1))) := by
  change (QuotientAddGroup.mk (Finsupp.mapDomain α.hom.toFun (Finsupp.single (some 0) 1 +
    Finsupp.mapDomain (Option.map fun _ => (1 : Fin 2)) g)) :
      ReducedFreeAbelianGroup (none : Option (Fin 1))) = _
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]

/-- The translation datum `ψ(x) = [1] + i₂ x` on `HZ`, with `ψ₀ = [1]`; its translation
is `x ↦ [1] + x`, Schwede's translation by the generator of `π₀ HZ(1₊) = ℤ`. -/
def hzDatum : hz.TranslationDatum where
  ψ := hzψ
  ψ₀ := gen
  fst_comp := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective
      (show ReducedFreeAbelianGroup (none : Option (Fin 1)) from x)
    change hz.obj.map (projTwo 0) (hzψ (QuotientAddGroup.mk g)) =
      (QuotientAddGroup.mk (Finsupp.single (some 0) 1) :
        ReducedFreeAbelianGroup (none : Option (Fin 1)))
    have hc : ((projTwo 0).hom.toFun ∘ Option.map fun _ : Fin 1 => (1 : Fin 2)) = fun _ => none :=
      funext fun o => by cases o <;> rfl
    rw [hz_map_hzψ_mk, hc, QuotientAddGroup.mk_add,
      mk_eq_zero_of_some _ fun i => Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    rfl
  snd_comp := by
    have hsnd : (hzψ ≫ hz.obj.map (projTwo 1)).hom = ContinuousMap.id _ := by
      ext x
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective
        (show ReducedFreeAbelianGroup (none : Option (Fin 1)) from x)
      change hz.obj.map (projTwo 1) (hzψ (QuotientAddGroup.mk g)) = QuotientAddGroup.mk g
      have hc : ((projTwo 1).hom.toFun ∘ Option.map fun _ : Fin 1 => (1 : Fin 2)) = id :=
        funext fun o => by cases o with
          | none => rfl
          | some i => exact congrArg some (Subsingleton.elim _ _)
      rw [hz_map_hzψ_mk, hc, Finsupp.mapDomain_id, QuotientAddGroup.mk_add,
        mk_eq_zero_of_some (Finsupp.single ((projTwo 1).hom.toFun (some 0)) 1)
          fun i => by simp [projTwo], zero_add]
    rw [hsnd]
    exact ContinuousMap.HomotopicWith.refl _ fun _ h => h

/-- The fold map `∇` sends both points of `2₊` to the point of `1₊`. Catches a fold that
collapses a point to the basepoint (a projection in its place).
Catalogue: ht-con-rigidified-translation-map-on-a-special-space. -/
theorem foldTwo_apply :
    foldTwo.hom.toFun (some 0) = some 0 ∧ foldTwo.hom.toFun (some 1) = some 0 := ⟨rfl, rfl⟩

/-- `projTwo 0` is Schwede's `p₁` (keeps the first point, collapses the second) and
`projTwo 1` is `p₂`. Catches swapped projections, under which `fst_comp` constrains `p₂* ψ`.
Catalogue: ht-con-rigidified-translation-map-on-a-special-space. -/
theorem projTwo_apply :
    (projTwo 0).hom.toFun (some 0) = some 0 ∧ (projTwo 0).hom.toFun (some 1) = none ∧
      (projTwo 1).hom.toFun (some 0) = none ∧ (projTwo 1).hom.toFun (some 1) = some 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Characterisation: `p₂* ψ` fixes the basepoint of `X(1₊)` (the homotopy to the identity is
based, not free). Catches a datum whose `snd_comp` is only a free homotopy.
Catalogue: ht-con-rigidified-translation-map-on-a-special-space. -/
theorem projTwo_one_ψ_basepoint {X : GammaSpace.{u}} (D : X.TranslationDatum) :
    X.obj.map (projTwo 1) (D.ψ (X.basepoint (plus 1))) = X.basepoint (plus 1) := by
  obtain ⟨H⟩ := D.snd_comp
  have h : H.toHomotopy (0, X.basepoint (plus 1)) = X.basepoint (plus 1) := H.prop 0 rfl
  rw [ContinuousMap.Homotopy.apply_zero] at h
  exact h

/-- On `HZ` with `ψ(x) = [1] + i₂ x`, the translation is `x ↦ [1] + x` (translation by
`[ψ₀]`). Catches `λ = p₂* ∘ ψ` (the identity here) or `λ = p₁* ∘ ψ` (constant).
Catalogue: ht-con-rigidified-translation-map-on-a-special-space. -/
theorem hz_translation (x : hz.obj.obj (plus 1)) :
    hzDatum.translation x = (ReducedFreeAbelianGroup.of (none : Option (Fin 1)) (some 0) :
      ReducedFreeAbelianGroup (none : Option (Fin 1))) +
        (show ReducedFreeAbelianGroup (none : Option (Fin 1)) from x) := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective
    (show ReducedFreeAbelianGroup (none : Option (Fin 1)) from x)
  change hz.obj.map foldTwo (hzψ (QuotientAddGroup.mk g)) = _
  have hc : (foldTwo.hom.toFun ∘ Option.map fun _ : Fin 1 => (1 : Fin 2)) = id :=
    funext fun o => by cases o with
      | none => rfl
      | some i => exact congrArg some (Subsingleton.elim _ _)
  rw [hz_map_hzψ_mk, hc, Finsupp.mapDomain_id]
  exact QuotientAddGroup.mk_add (AddSubgroup.zmultiples (Finsupp.single (none : Option (Fin 1)) 1))
    (Finsupp.single (some 0) 1) g

/-- The translation datum `ψ = i₂*`, `ψ₀ = ∗` on any Γ-space `X` (`p₁ i₂` factors through
`0₊`, and `p₂ i₂ = id`). -/
def incSndDatum (X : GammaSpace.{u}) : X.TranslationDatum where
  ψ := X.obj.map incSnd
  ψ₀ := X.basepoint (plus 1)
  fst_comp := by
    have h : incSnd ≫ projTwo 0 =
        (ObjectProperty.homMk ⟨fun _ => (plus 0).obj.point, rfl⟩ : plus 1 ⟶ plus 0) ≫
          ObjectProperty.homMk ⟨fun _ => (plus 1).obj.point, rfl⟩ :=
      InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by cases o <;> rfl))
    ext x
    rw [← Functor.map_comp, h, Functor.map_comp]
    change X.obj.map _ (X.obj.map _ x) = X.obj.map _ X.property.some.default
    rw [X.property.some.uniq (X.obj.map _ x)]
  snd_comp := by
    have h : incSnd ≫ projTwo 1 = 𝟙 (plus 1) :=
      InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
        cases o with
        | none => rfl
        | some i => exact congrArg some (Subsingleton.elim _ _)))
    rw [← Functor.map_comp, h, X.obj.map_id]
    exact ContinuousMap.HomotopicWith.refl _ fun _ h => h

/-- Degenerate: for `ψ = i₂*` and `ψ₀ = ∗` on any Γ-space, the translation `λ = ∇* i₂*` is the
identity (translation by the basepoint class). Catches a fold sending a point to the basepoint.
Catalogue: ht-con-rigidified-translation-map-on-a-special-space. -/
theorem incSndDatum_translation (X : GammaSpace.{u}) : (incSndDatum X).translation = 𝟙 _ := by
  have h : incSnd ≫ foldTwo = 𝟙 (plus 1) :=
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
      cases o with
      | none => rfl
      | some i => exact congrArg some (Subsingleton.elim _ _)))
  change X.obj.map incSnd ≫ X.obj.map foldTwo = _
  rw [← Functor.map_comp, h, X.obj.map_id]

/-- Characterisation: the `n`-th and `(n + 1)`-st copies of `X(1₊)` in `X∞` are glued along `λ`:
`(n, x)` and `(n + 1, λ x)` are joined by a path. Catches a telescope of another map (`p₂* ψ`)
or stage inclusions that ignore the index.
Catalogue: ht-con-mapping-telescope-x-infinity-of-iterated-translations-and-it. -/
theorem telescopeStage_joined {X : GammaSpace.{u}} (D : X.TranslationDatum) (n : ℕ)
    (x : X.obj.obj (plus 1)) :
    Joined (D.telescopeStage n x) (D.telescopeStage (n + 1) (D.translation x)) :=
  ⟨⟨⟨fun t => Quot.mk _ ⟨n, (x, t)⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id))⟩,
    rfl, Quot.sound ⟨n, x, rfl, rfl⟩⟩⟩

end GammaSpace.GroupCompletionSanity
