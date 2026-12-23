import Canon.DGGPR.Proofs.StateSpace.KernelTheory
import Canon.DGGPR.StateSpace.Proofs.Bichrome.Forms
import Canon.DGGPR.StateSpace.Proofs.Presentation.Theory

/-!
# Theories from families of forms

A family of forms on the fillings of surfaces is stable under composition and contains the values of
the composites with cofillings; on surfaces with projective points there are no others up to
scalars, and products of forms are forms. The quotients of the combinations of fillings by the
common kernels of the forms are a symmetric monoidal functor when those by the minimal kernel are
finite and multiplicative.

## Main definitions

* `DGGPR.IsFormFamily`

## Main results

* `DGGPR.IsFormFamily.pointedKernel_le`
* `DGGPR.IsFormFamily.exists_isAdmissibleTQFT`
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory Set DGGPR.Spanning DGGPR.Universal DGGPR.StateSpace Canon
  FieldTheoryResults.DGGPR Canon.SpinTQFT

universe v

noncomputable section

namespace DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] {L : CobordismLaws C}

/-- The sets `Φ S` of forms on the fillings of surfaces are a **family of forms** for the values `τ`
of closed cobordisms. -/
structure IsFormFamily (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k)
    (Φ : ∀ S : Cob L, Set ((𝟙_ (Cob L) ⟶ S) → k)) : Prop where
  /-- Forms are stable under composition. -/
  comp_mem {R S : Cob L} (f : R ⟶ S) : ∀ l ∈ Φ S, (fun x => l (x ≫ f)) ∈ Φ R
  /-- The values of the composites with a cofilling are a form. -/
  value_mem {S : Cob L} (y : S ⟶ 𝟙_ (Cob L)) : (fun x => τ (x ≫ y)) ∈ Φ S
  /-- On surfaces with projective points there are no others, up to scalars. -/
  exists_eq_value {R : Cob L} (hR : HasProjectivePoints R.surface) : ∀ l ∈ Φ R,
    ∃ (c : k) (y : R ⟶ 𝟙_ (Cob L)), ∀ x, l x = c * τ (x ≫ y)
  /-- Products of forms are forms. -/
  exists_mul {X Y : Cob L} : ∀ l ∈ Φ X, ∀ l' ∈ Φ Y,
    ∃ l'' ∈ Φ (X ⊗ Y), ∀ x y, l'' (FillingKernel.beside x y) = l x * l' y

namespace IsFormFamily

variable {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k} {Φ : ∀ S : Cob L, Set ((𝟙_ (Cob L) ⟶ S) → k)}
  (h : IsFormFamily τ Φ)

/-- The common kernel of the forms. -/
abbrev kernel : FillingKernel (Cob L) k :=
  FillingKernel.ofForms Φ h.comp_mem

include h in
/-- **The forms vanish on the minimal kernel.** -/
theorem pointedKernel_le (S : Cob L) : (pointedKernel τ).carrier S ≤ h.kernel.carrier S :=
  fun v hv => FillingKernel.mem_ofForms.2 fun l hl => by
    obtain ⟨φ, hφ⟩ := exists_map_eq (τ := τ)
      (P := fun T : Cob L => HasProjectivePoints T.surface) l fun R hR f a ha => by
        obtain ⟨c, y, hy⟩ := h.exists_eq_value hR _ (h.comp_mem f l hl)
        have e : Finsupp.linearCombination k l ∘ₗ Finsupp.lmapDomain k k (· ≫ f) =
            (c • Space.evaluate y) ∘ₗ Finsupp.linearCombination k (Space.vector τ) :=
          Finsupp.lhom_ext fun x r => by simp [Finsupp.lmapDomain_apply, hy, mul_left_comm]
        refine (LinearMap.congr_fun e a).trans ?_
        rw [LinearMap.comp_apply, LinearMap.mem_ker.1 ha, map_zero]
    have e : Finsupp.linearCombination k l = φ ∘ₗ ((pointedKernel τ).carrier S).mkQ :=
      Finsupp.lhom_ext' fun x => LinearMap.ext_ring ((by simp : _ = l x).trans (hφ x).symm)
    rw [e, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hv,
      map_zero]

variable {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X'}

/-- **The theory of a family of forms**: the quotients by the common kernels of the forms are a
symmetric monoidal functor when those by the minimal kernel are finite and multiplicative. -/
theorem exists_isAdmissibleTQFT (h : IsFormFamily (value hcongr) Φ)
    (hcomp : ∀ f g : 𝟙_ (Cob L) ⟶ 𝟙_ (Cob L),
      value hcongr (f ≫ g) = value hcongr f * value hcongr g)
    (hone : ∀ I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, I.IsAdmissible →
        I.IsMappingCylinder (SurfaceIso.refl DecoratedSurface.empty).toDiffeomorph → Z I = 1)
    (hjoin : ∀ X Y : Cob L, Function.Surjective (TensorProduct.lift
      (FillingKernel.join (K := pointedKernel (value hcongr)) (X := X) (Y := Y))))
    (hfin : ∀ T : Cob L, Module.Finite k ((pointedKernel (value hcongr)).Space T)) :
    ∃ (obj : DecoratedSurface C → FGModuleCat.{v} k)
      (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        M.IsAdmissible → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty)
      (e : ∀ S : DecoratedSurface C, h.kernel.Space (⟨S⟩ : Cob L) ≃ₗ[k] obj S),
      IsAdmissibleTQFT obj map μ u ∧
      (∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible)
        (x : h.kernel.Space (⟨S⟩ : Cob L)),
        map M hM (e S x) = e T (FillingKernel.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x)) ∧
      ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty) (hX : X.IsAdmissible),
        map X hX = Z X • 𝟙 (obj DecoratedSurface.empty) := by
  have hτ1 : value hcongr (𝟙 (𝟙_ (Cob L))) = 1 :=
    hone _ (Cob.cylinder _ _).2 (Cob.isMappingCylinder_cylinder _)
  have hempty : HasProjectivePoints (𝟙_ (Cob L)).surface := fun x => isEmptyElim
    (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x
  have hunit : h.kernel.carrier (𝟙_ (Cob L)) =
      LinearMap.ker (Finsupp.linearCombination k (value hcongr)) := by
    refine le_antisymm (fun v hv => ?_) ((minimalKernel_unit hcomp hτ1 hempty).ge.trans
      (h.pointedKernel_le _))
    have h := FillingKernel.mem_ofForms.1 hv _ (h.value_mem (𝟙 (𝟙_ (Cob L))))
    simp only [Category.comp_id] at h
    exact h
  obtain ⟨obj, map, μ, u, e, htq, hnat, -, hval⟩ := exists_isAdmissibleTQFT_of_kernel hcongr hone
    h.kernel hunit
    (fun T => have := hfin T
      Module.Finite.of_surjective (FillingKernel.ofLE h.pointedKernel_le T)
        (Submodule.factor_surjective (h.pointedKernel_le T)))
    fun X Y => FillingKernel.bijective_join_ofForms h.pointedKernel_le (hjoin X Y) h.exists_mul
  exact ⟨obj, map, μ, u, e, htq, hnat, hval⟩

end IsFormFamily

end DGGPR

end
