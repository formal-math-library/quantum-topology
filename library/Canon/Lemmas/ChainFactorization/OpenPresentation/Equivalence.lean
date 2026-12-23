/-
Extended Calabi–Yau categories are the functors on the category of open surfaces.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.CategoryRoundTrip
import Canon.Lemmas.ChainFactorization.OpenPresentation.TheoryRoundTrip

/-!
# Extended categories are functors on the category of open surfaces

Evaluating an h-split symmetric monoidal functor on `D^d_open,Λ`, the category `Open K d L` of
chains of cells of open surfaces, at the sequences of intervals and at the generating discs is an
equivalence onto the category of unital extended Calabi–Yau A∞ categories, and it neither adds nor
loses quasi-isomorphisms.

## Main results

* `ChainFactorization.isEquivalence_extendedCategory`: the equivalence.
* `ChainFactorization.quasiIso_map_extendedCategory_iff`: the quasi-isomorphisms are the same.
-/

universe w u v v₁ v₃ u₁

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory TheoryCalabiYau

section Inverse

variable {K : Type w} [CommRing K]

/-- A morphism of extended categories whose maps have inverses that keep degrees is invertible. -/
theorem UnitalExtendedCalabiYau.isIso_of_inverse {d : ℤ} {L : Type u}
    {Φ Ψ : UnitalExtendedCalabiYau.{w, u, v} K L d} (f : Φ ⟶ Ψ)
    (g : ∀ α, Ψ.obj α →ₗ[K] Φ.obj α) (hg : ∀ α p x, x ∈ Ψ.deg α p → g α x ∈ Φ.deg α p)
    (hgf : ∀ α x, g α (f.app α x) = x) (hfg : ∀ α x, f.app α (g α x) = x) : IsIso f := by
  have inj (α) : Function.Injective (f.app α) := Function.LeftInverse.injective (hgf α)
  exact ⟨{ app := g
           app_mem := fun h => hg _ _ _ h
           d_app := fun x => inj _ (by rw [f.d_app, hfg, hfg])
           app_perm := fun σ x => inj _ (by rw [hfg, f.app_perm, hfg])
           app_comparison := fun x y => inj _ (by rw [hfg, f.app_comparison, hfg, hfg])
           app_act := fun h α x => inj _ (by rw [hfg, f.app_act, hfg]) },
    Hom.ext (funext fun α => LinearMap.ext (hgf α)),
    Hom.ext (funext fun α => LinearMap.ext (hfg α))⟩

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear K A] [ChainDGCategory K A]
  [DGSymmetricMonoidalCategory K A]

/-- A morphism of modules whose components have inverses that keep degrees is invertible. -/
theorem isIso_moduleHom_of_inverse {M N : LeftModule.{w, v₁, u₁, v₃} K A} (f : M ⟶ N)
    (g : ∀ a, N.obj a →ₗ[K] M.obj a) (hg : ∀ a p x, x ∈ N.deg a p → g a x ∈ M.deg a p)
    (hgf : ∀ a x, g a (f.app a x) = x) (hfg : ∀ a x, f.app a (g a x) = x) : IsIso f := by
  have inj (a) : Function.Injective (f.app a) := Function.LeftInverse.injective (hgf a)
  exact ⟨{ app := g
           app_mem := fun h => hg _ _ _ h
           d_app := fun x => inj _ (by rw [f.d_app, hfg, hfg])
           app_act := fun φ x => inj _ (by rw [hfg, f.app_act, hfg])
           app_μ := fun x y => inj _ (by rw [hfg, f.app_μ, hfg, hfg]) },
    LeftModule.Hom.ext (funext fun a => LinearMap.ext (hgf a)),
    LeftModule.Hom.ext (funext fun a => LinearMap.ext (hfg a))⟩

end Inverse

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- Reading the intervals is invertible. -/
theorem isIso_categoryRoundTrip (Φ : UnitalExtendedCalabiYau.{u, u, u} K L d) :
    IsIso ((categoryRoundTrip K d L).app Φ) :=
  UnitalExtendedCalabiYau.isIso_of_inverse (roundTripMap Φ)
    (fun α => Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary α).symm))
    (fun _ _ _ h => Φ.perm_mem _ h) (ofEq_readIntervals Φ) (readIntervals_ofEq Φ)

/-- The map from the values of the category of a theory to the theory is invertible. -/
theorem isIso_theoryRoundTrip (Φ : OpenTCFT K d L) : IsIso ((theoryRoundTrip K d L).app Φ) := by
  have act_act {X Y : Open K d L} (e : BoundaryIso X.obj.boundary Y.obj.boundary) (x) :
      Φ.obj.act (relabelHom e.symm) (Φ.obj.act (relabelHom e) x) = x := by
    rw [← Φ.obj.act_comp, relabelHom_comp, BoundaryIso.self_trans_symm, relabelHom_refl,
      Φ.obj.act_id]
  have h : IsIso ((theoryRoundTrip K d L).app Φ).hom :=
    isIso_moduleHom_of_inverse _
      (fun X => Φ.obj.act (relabelHom (Y := openObject _) (fromIntervals X.property).symm))
      (fun _ _ _ hx => act_mem_closed Φ.obj (closedDegZero_relabelHom _) hx)
      (fun X => act_act (X := openObject _) (fromIntervals X.property))
      (fun X => act_act (Y := openObject _) (fromIntervals X.property).symm)
  have : IsIso ((ObjectProperty.ι _).map ((theoryRoundTrip K d L).app Φ)) := h
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

/-- A morphism of open theories is a quasi-isomorphism if and only if the morphism of their
extended categories is one. -/
theorem quasiIso_map_extendedCategory_iff {Φ Ψ : OpenTCFT K d L} (f : Φ ⟶ Ψ) :
    UnitalExtendedCalabiYau.quasiIso ((extendedCategory K d L).map f) ↔
      theoryQuasiIso K (Open K d L) f := by
  refine ⟨fun h X => ?_, fun h α => h (openObject α)⟩
  refine .of_comp_right (LinearMap.ext fun x => f.hom.d_app x) (isHomologyIso_theoryValueMap Φ X) ?_
  rw [show f.hom.app X ∘ₗ theoryValueMap Φ X = theoryValueMap Ψ X ∘ₗ
    ((extendedCategory K d L).map f).app _ from LinearMap.ext (theoryValueMap_naturality f X)]
  exact (h _).comp (isHomologyIso_theoryValueMap Ψ X)

variable (K d L)

/-- **Unital extended Calabi–Yau A∞ categories are the h-split symmetric monoidal functors from
`D^d_open,Λ` to complexes** (Definition 7.3.3 of Costello's paper; `D^d_open,Λ` is `Open K d L`):
evaluating a functor at the sequences of intervals and at the generating discs is an equivalence of
categories. -/
theorem isEquivalence_extendedCategory :
    (extendedCategory K d L :
      OpenTCFT K d L ⥤ UnitalExtendedCalabiYau.{u, u, u} K L d).IsEquivalence := by
  have := isIso_theoryRoundTrip (K := K) (d := d) (L := L)
  have := isIso_categoryRoundTrip (K := K) (d := d) (L := L)
  have := NatIso.isIso_of_isIso_app (theoryRoundTrip K d L)
  have := NatIso.isIso_of_isIso_app (categoryRoundTrip K d L)
  exact (CategoryTheory.Equivalence.mk _ _ (asIso (theoryRoundTrip K d L)).symm
    (asIso (categoryRoundTrip K d L))).isEquivalence_functor

end ChainFactorization

end
