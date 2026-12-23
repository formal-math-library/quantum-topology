import Canon.Lemmas.DGGPR.Bichrome.Composite
import Canon.Lemmas.DGGPR.LawsHold.GluingTarget

/-!
# The functor on admissible bichrome cobordisms

The pairing with a cofilling after a bichrome cobordism `M` is the pairing with the composite. So
`N ↦ M ∘ N` respects the radicals, and the state spaces are a functor on all admissible bichrome
cobordisms, the only one with these spaces.

## Main definitions

* `DGGPR.AdmissibleClass.comp`: the class of `M ∘ N`.
* `DGGPR.StateSpace.map`: the map of `M` on state spaces.

## Main results

* `DGGPR.isStateSpaceTQFT_map`
* `DGGPR.IsStateSpaceTQFT.exists_eq_map`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe w v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

namespace AdmissibleClass

variable {R S T : DecoratedSurface C}

/-- The class of `M ∘ N` for the class of `N`. -/
def comp (M : BichromeCobordism i S T) (hM : M.IsAdmissible) :
    AdmissibleClass i R S → AdmissibleClass i R T :=
  Quot.lift (fun N => Quot.mk _ ⟨(N.1.exists_isGluing M).choose,
      N.2.of_isGluing hM (N.1.exists_isGluing M).choose_spec⟩) fun N N' h =>
    Quot.sound ((N.1.exists_isGluing M).choose_spec.isDiffeomorphic_congr h
      (M.toDecorated.isDiffeomorphic_refl) (N'.1.exists_isGluing M).choose_spec)

theorem comp_mk {M : BichromeCobordism i S T} (hM : M.IsAdmissible)
    (N : {N : BichromeCobordism i R S // N.IsAdmissible})
    (X : {X : BichromeCobordism i R T // X.IsAdmissible})
    (h : N.1.toDecorated.IsGluing M.toDecorated X.1.toDecorated) :
    comp M hM (Quot.mk _ N) = Quot.mk _ X :=
  Quot.sound ((N.1.exists_isGluing M).choose_spec.isDiffeomorphic h)

end AdmissibleClass

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
  (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k)
  {S T : DecoratedSurface C}

/-- **The pairing after a bichrome cobordism** is the pairing with the composite. -/
theorem IsPairing.comp {M : BichromeCobordism i S T} (hM : M.IsAdmissible)
    {M' : BichromeCobordism i T DecoratedSurface.empty} {l}
    (h : IsPairing k θ hF Λ t D δ M' l) {MM' : BichromeCobordism i S DecoratedSurface.empty}
    (hMM' : M.toDecorated.IsGluing M'.toDecorated MM'.toDecorated) :
    IsPairing k θ hF Λ t D δ MM' fun N => l (AdmissibleClass.comp M hM N) := by
  intro N X hX
  obtain ⟨Y, hY⟩ := N.1.exists_isGluing M
  have hYa := N.2.of_isGluing hM hY
  simpa only [AdmissibleClass.comp_mk hM N ⟨Y, hYa⟩ hY] using
    h ⟨Y, hYa⟩ X (hY.assoc_symm hMM' hX)

/-- **The map of an admissible bichrome cobordism** on state spaces. -/
def StateSpace.map (M : BichromeCobordism i S T) (hM : M.IsAdmissible) :
    StateSpace k θ hF Λ t D δ S →ₗ[k] StateSpace k θ hF Λ t D δ T :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k (AdmissibleClass.comp M hM)) fun a ha => by
    simp only [Submodule.mem_comap, Submodule.mem_iInf, LinearMap.mem_ker] at ha ⊢
    rintro ⟨l, M', hM', hl⟩
    obtain ⟨MM', h⟩ := M.exists_isGluing M'
    exact (Finsupp.linearCombination_mapDomain k (v' := l) _ a).trans
      (ha ⟨_, MM', hM.of_isGluing hM' h, hl.comp k θ hF Λ t D δ hM h⟩)

theorem StateSpace.map_mk {M : BichromeCobordism i S T} (hM : M.IsAdmissible)
    (N : {N : BichromeCobordism i DecoratedSurface.empty S // N.IsAdmissible})
    (X : {X : BichromeCobordism i DecoratedSurface.empty T // X.IsAdmissible})
    (h : N.1.toDecorated.IsGluing M.toDecorated X.1.toDecorated) :
    StateSpace.map k θ hF Λ t D δ M hM
        (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ N) 1)) =
      Submodule.Quotient.mk (Finsupp.single (Quot.mk _ X) 1) := by
  refine (Submodule.mapQ_apply _ _ _ _).trans (congrArg _ ?_)
  exact Finsupp.mapDomain_single.trans (by rw [AdmissibleClass.comp_mk hM N X h])

/-- **The functor `V_C` exists** on any spaces isomorphic to the state spaces. -/
theorem isStateSpaceTQFT_map {V : DecoratedSurface C → Type w} [∀ S, AddCommGroup (V S)]
    [∀ S, Module k (V S)] (e : ∀ S, StateSpace k θ hF Λ t D δ S ≃ₗ[k] V S) :
    IsStateSpaceTQFT k θ hF Λ t D δ V fun {S T} M hM =>
      (e T).toLinearMap ∘ₗ StateSpace.map k θ hF Λ t D δ M hM ∘ₗ (e S).symm.toLinearMap :=
  ⟨e, fun S T M hM N X h => by
    simp [StateSpace.map_mk k θ hF Λ t D δ hM N X h]⟩

/-- **The functor `V_C` is unique** for given isomorphisms with the state spaces. -/
theorem IsStateSpaceTQFT.exists_eq_map {V : DecoratedSurface C → Type w} [∀ S, AddCommGroup (V S)]
    [∀ S, Module k (V S)]
    {map : ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T),
      M.IsAdmissible → (V S →ₗ[k] V T)}
    (h : IsStateSpaceTQFT k θ hF Λ t D δ V map) :
    ∃ e : ∀ S, StateSpace k θ hF Λ t D δ S ≃ₗ[k] V S,
      ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T) (hM : M.IsAdmissible),
        map M hM = (e T).toLinearMap ∘ₗ StateSpace.map k θ hF Λ t D δ M hM ∘ₗ
          (e S).symm.toLinearMap := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun {S T} M hM => ?_⟩
  rw [← LinearMap.comp_assoc, LinearEquiv.eq_comp_toLinearMap_symm]
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun N => LinearMap.ext_ring ?_)
  obtain ⟨N, rfl⟩ := Quot.exists_rep N
  obtain ⟨X, hX⟩ := N.1.exists_isGluing M
  have hXa := N.2.of_isGluing hM hX
  exact (he S T M hM N ⟨X, hXa⟩ hX).trans
    (congrArg (e T) (StateSpace.map_mk k θ hF Λ t D δ hM N ⟨X, hXa⟩ hX)).symm

end DGGPR

end
