import Canon.AlgebraicTopology.KTheory.StableCategory.SpectralCategory
import Canon.AlgebraicTopology.ModelCategory.QuillenEquivalence
import Canon.Lemmas.ComplementaryLemmas.KanQuillenModel

/-!
# Tests for the adjunction between spaces and spectra, and for representable modules
-/

namespace ComplementaryLemmas.SuspensionAdjunction

open CategoryTheory HomotopicalAlgebra MonoidalCategory Simplicial SpectralCategory

universe u

section

variable {V : Type (u + 2)} [Category.{u + 1} V] [MonoidalCategory V] [ModelCategory V]
  (P : SuspensionAdjunction V) {X Y : SSet.{u + 1}} (f : X ⟶ Y)

/-- `Σ∞₊` sends inclusions of simplicial sets to cofibrations. -/
theorem cofibration_sigma [Mono f] : Cofibration (P.sigma.map f) := by
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro A B p hp
  have h := P.trivialFibrations_le _ hp
  rw [MorphismProperty.inverseImage_iff, ← SSet.rlp_monomorphisms] at h
  exact (P.adj.hasLiftingProperty_iff f p).2 (h _ (.infer_property f))

/-- `Σ∞₊` sends anodyne maps, such as the inclusion of an end of the interval, to weak
equivalences. -/
theorem weakEquivalence_sigma (hf : SSet.anodyneExtensions f) :
    WeakEquivalence (P.sigma.map f) := by
  have : trivialCofibrations V (P.sigma.map f) := by
    rw [← fibrations_llp]
    exact fun A B p hp => (P.adj.hasLiftingProperty_iff f p).2 (hf _ (P.fibrations_le _ hp))
  exact ⟨this.2⟩

/-- For any model structure on simplicial sets with the inclusions as cofibrations and the Kan
fibrations as fibrations, `Σ∞₊ ⊣ Ω∞` is a Quillen adjunction. -/
theorem isQuillen [ModelCategory SSet.{u + 1}]
    (hc : cofibrations SSet.{u + 1} = .monomorphisms _)
    (hf : fibrations SSet.{u + 1} = SSet.modelCategoryQuillen.J.rlp) : P.adj.IsQuillen where
  cofibrations_le X Y f h := by
    rw [hc] at h
    have : Mono f := h
    exact (cofibration_iff _).1 (cofibration_sigma P f)
  trivialCofibrations_le X Y f h := by
    have hm : cofibrations SSet.{u + 1} f := h.1
    rw [hc] at hm
    have : Mono f := hm
    rw [← fibrations_llp, hf] at h
    exact ⟨(cofibration_iff _).1 (cofibration_sigma P f),
      (weakEquivalence_iff _).1 (weakEquivalence_sigma P f h)⟩

end

section Example

attribute [local instance] kanQuillenModelCategory

/-- An example: simplicial sets with the Kan–Quillen model structure, and the identity. -/
noncomputable def identity : SuspensionAdjunction SSet.{u + 1} where
  sigma := 𝟭 _
  omega := 𝟭 _
  adj := .id
  isMonoidal := inferInstance
  fibrations_le := le_rfl
  trivialFibrations_le := by
    change trivialFibrations SSet.{u + 1} ≤ SSet.modelCategoryQuillen.I.rlp
    rw [← SSet.rlp_monomorphisms]
    exact trivialFibrations_eq_rlp.le

end Example

end ComplementaryLemmas.SuspensionAdjunction

namespace ComplementaryLemmas.Representable

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SpectralCategory

universe w v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {A : Type w} [EnrichedCategory V A] (b : A) (M : EnrichedFunctor V Aᵒᵖ V)

/-- The action of `A` on a point of a module. -/
noncomputable def action (m : 𝟙_ V ⟶ M.obj (op b)) (x : Aᵒᵖ) : (op b ⟶[V] x) ⟶ M.obj x :=
  (λ_ _).inv ≫ m ▷ _ ≫ uncurry (M.map (op b) x)

/-- Acting is natural. -/
theorem comp_action (m : 𝟙_ V ⟶ M.obj (op b)) (x y : Aᵒᵖ) :
    eComp V (op b) x y ≫ action b M m y = action b M m x ▷ _ ≫ uncurry (M.map x y) := by
  have h := congrArg uncurry (M.map_comp (op b) x y)
  rw [uncurry_natural_left, Modules.uncurry_eComp] at h
  rw [action, action, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, h]
  simp only [comp_whiskerRight, Category.assoc, leftUnitor_tensor_inv,
    associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]

/-- A map from a representable module is the action on the value at the identity. -/
theorem eq_action (f : ∀ x, (op b ⟶[V] x) ⟶ M.obj x)
    (hf : ∀ x y, eComp V (op b) x y ≫ f y = f x ▷ _ ≫ uncurry (M.map x y)) (x : Aᵒᵖ) :
    f x = action b M (eId V b ≫ f (op b)) x := by
  rw [action, comp_whiskerRight, Category.assoc, ← hf]
  exact (e_id_comp_assoc V (op b) x (f x)).symm

/-- The identity acts trivially. -/
theorem eId_action (m : 𝟙_ V ⟶ M.obj (op b)) : eId V b ≫ action b M m (op b) = m := by
  have h := congrArg uncurry (M.map_id (op b))
  rw [uncurry_natural_left] at h
  change _ = uncurry (MonoidalClosed.id _) at h
  rw [MonoidalClosed.id, uncurry_curry] at h
  change eId V (op b) ≫ _ = _
  rw [action, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, h]
  simp only [rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- The Yoneda lemma: a map from the representable module of `b` to a module is the same as a point
of the module at `b`, the value of the map at the identity. -/
theorem bijective_eval (M : Modules V A) : Function.Bijective
    fun α : Modules.representable b ⟶ M => eId V b ≫ Modules.homApp α (op b) := by
  let R : EnrichedFunctor V Aᵒᵖ V := Modules.representable b
  let N : EnrichedFunctor V Aᵒᵖ V := M
  have key (f : ∀ x, R.obj x ⟶ N.obj x) (x y : Aᵒᵖ) :
      R.map x y ≫ (ihom _).map (f y) = N.map x y ≫ (pre (f x)).app _ ↔
        eComp V (op b) x y ≫ f y = f x ▷ _ ≫ uncurry (N.map x y) := by
    rw [← uncurry_injective.eq_iff, uncurry_natural_right, uncurry_pre_app,
      show uncurry (R.map x y) = eComp V (op b) x y from uncurry_curry _]
    rfl
  have nat (α : Modules.representable b ⟶ M) (x : Aᵒᵖ) : Modules.homApp α x =
      action b N (eId V b ≫ Modules.homApp α (op b)) x :=
    eq_action b N (Modules.homApp α) (fun x y => (key _ x y).1
      ((Modules.naturality_iff (M := R) (N := N) (Modules.homApp α) x y).1 (by
        erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact α.naturality x y))) x
  refine ⟨fun α β h => GradedNatTrans.ext (funext fun x => (eHomEquiv V).symm.injective ?_),
    fun m => ⟨Modules.homMk (action b N m) fun x y => (key _ x y).2 (comp_action b N m x y), ?_⟩⟩
  · exact (nat α x).trans ((congrArg (action b N · x) h).trans (nat β x).symm)
  · exact (congrArg (_ ≫ ·) ((eHomEquiv V).symm_apply_apply _)).trans (eId_action b N m)

end ComplementaryLemmas.Representable
