import Canon.Lemmas.CategoryTheory.FillingKernel

/-!
# The kernel of a family of forms on fillings

Sets of functions on the morphisms from the unit, one for each object and stable under composition,
have a common kernel on the combinations of these morphisms.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace Canon.FillingKernel

/-- A tensor killed by the products of two separating sets of forms is zero. -/
theorem eq_zero_of_forall_map {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {A : Set (Dual k V)} {B : Set (Dual k W)}
    (hA : ∀ v, (∀ a ∈ A, a v = 0) → v = 0) (hB : ∀ w, (∀ b ∈ B, b w = 0) → w = 0) {z : V ⊗[k] W}
    (h : ∀ a ∈ A, ∀ b ∈ B, TensorProduct.lift ((LinearMap.mul k k).compl₁₂ a b) z = 0) :
    z = 0 := by
  let e := TensorProduct.equivFinsuppOfBasisRight (M := V) (Free.chooseBasis k W)
  refine e.map_eq_zero_iff.1 (Finsupp.ext fun i => hA _ fun a ha => ?_)
  have hz : (TensorProduct.lid k W) (a.rTensor W z) = 0 := hB _ fun b hb => by
    have e₁ : b ∘ₗ (TensorProduct.lid k W).toLinearMap ∘ₗ a.rTensor W =
        TensorProduct.lift ((LinearMap.mul k k).compl₁₂ a b) := TensorProduct.ext' fun v w => by
      simp
    exact (LinearMap.congr_fun e₁ z).trans (h a ha b hb)
  have e₂ : a ∘ₗ Finsupp.lapply i ∘ₗ e.toLinearMap = (Free.chooseBasis k W).coord i ∘ₗ
      (TensorProduct.lid k W).toLinearMap ∘ₗ a.rTensor W := TensorProduct.ext' fun v w => by
    simp [e, mul_comm]
  refine (LinearMap.congr_fun e₂ z).trans ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hz, map_zero]

universe w v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {k : Type w} [Field k]

/-- The common kernel of the forms `Φ`. -/
def ofForms (Φ : ∀ X : 𝒞, Set ((𝟙_ 𝒞 ⟶ X) → k))
    (hΦ : ∀ {X Y : 𝒞} (f : X ⟶ Y), ∀ l ∈ Φ Y, (fun x => l (x ≫ f)) ∈ Φ X) :
    FillingKernel 𝒞 k where
  carrier X := ⨅ l ∈ Φ X, LinearMap.ker (Finsupp.linearCombination k l)
  comp_mem {X Y} f v hv := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
    intro l hl
    refine Eq.trans ?_ (hv _ (hΦ f l hl))
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    rfl

variable {Φ : ∀ X : 𝒞, Set ((𝟙_ 𝒞 ⟶ X) → k)}
  {hΦ : ∀ {X Y : 𝒞} (f : X ⟶ Y), ∀ l ∈ Φ Y, (fun x => l (x ≫ f)) ∈ Φ X}

theorem mem_ofForms {X : 𝒞} {v : (𝟙_ 𝒞 ⟶ X) →₀ k} :
    v ∈ (ofForms Φ hΦ).carrier X ↔ ∀ l ∈ Φ X, Finsupp.linearCombination k l v = 0 := by
  simp [ofForms, Submodule.mem_iInf]

/-- A form as a linear form on the quotient. -/
def ofForm (hΦ : ∀ {X Y : 𝒞} (f : X ⟶ Y), ∀ l ∈ Φ Y, (fun x => l (x ≫ f)) ∈ Φ X) {X : 𝒞}
    {l : (𝟙_ 𝒞 ⟶ X) → k} (hl : l ∈ Φ X) :
    (ofForms Φ hΦ).Space X →ₗ[k] k :=
  Submodule.liftQ _ (Finsupp.linearCombination k l) fun _ hv => mem_ofForms.1 hv l hl

theorem ofForm_classOf {X : 𝒞} {l : (𝟙_ 𝒞 ⟶ X) → k} (hl : l ∈ Φ X) (x : 𝟙_ 𝒞 ⟶ X) :
    ofForm hΦ hl ((ofForms Φ hΦ).classOf x) = l x := by
  show Finsupp.linearCombination k l (Finsupp.single x 1) = _
  simp

/-- The forms separate the points of the quotient. -/
theorem eq_zero_of_forall_ofForm {X : 𝒞} {v : (ofForms Φ hΦ).Space X}
    (h : ∀ l (hl : l ∈ Φ X), ofForm hΦ hl v = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_ofForms.2 h)

/-- The map from the quotient by a smaller kernel. -/
def ofLE {K₀ K : FillingKernel 𝒞 k} (h : ∀ X, K₀.carrier X ≤ K.carrier X) (X : 𝒞) :
    K₀.Space X →ₗ[k] K.Space X :=
  Submodule.factor (h X)

theorem ofLE_classOf {K₀ K : FillingKernel 𝒞 k} (h : ∀ X, K₀.carrier X ≤ K.carrier X) {X : 𝒞}
    (x : 𝟙_ 𝒞 ⟶ X) : ofLE h X (K₀.classOf x) = K.classOf x :=
  rfl

theorem ofLE_join {K₀ K : FillingKernel 𝒞 k} (h : ∀ X, K₀.carrier X ≤ K.carrier X) {X Y : 𝒞}
    (v : K₀.Space X) (w : K₀.Space Y) :
    ofLE h (X ⊗ Y) (join v w) = join (ofLE h X v) (ofLE h Y w) := by
  have e : (join (K := K₀)).compr₂ (ofLE h (X ⊗ Y)) = join.compl₁₂ (ofLE h X) (ofLE h Y) :=
    hom_ext fun x => hom_ext fun y => by simp [ofLE_classOf]
  exact LinearMap.congr_fun (LinearMap.congr_fun e v) w

/-- **Products are bijective** modulo the common kernel of forms when they are surjective modulo a
smaller kernel and the products of forms are forms. -/
theorem bijective_join_ofForms {K₀ : FillingKernel 𝒞 k}
    (h₀ : ∀ X, K₀.carrier X ≤ (ofForms Φ hΦ).carrier X) {X Y : 𝒞}
    (hs : Function.Surjective (TensorProduct.lift (join (K := K₀) (X := X) (Y := Y))))
    (hmul : ∀ l ∈ Φ X, ∀ l' ∈ Φ Y, ∃ l'' ∈ Φ (X ⊗ Y), ∀ x y, l'' (beside x y) = l x * l' y) :
    Function.Bijective (TensorProduct.lift (join (K := ofForms Φ hΦ) (X := X) (Y := Y))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun v => ?_⟩
  · refine eq_zero_of_forall_map (A := {a | ∃ l, ∃ hl : l ∈ Φ X, a = ofForm hΦ hl})
      (B := {a | ∃ l, ∃ hl : l ∈ Φ Y, a = ofForm hΦ hl})
      (fun v hv => eq_zero_of_forall_ofForm fun l hl => hv _ ⟨l, hl, rfl⟩)
      (fun v hv => eq_zero_of_forall_ofForm fun l hl => hv _ ⟨l, hl, rfl⟩) ?_
    rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩
    obtain ⟨l'', hl'', h⟩ := hmul l hl l' hl'
    have e : TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (ofForm hΦ hl) (ofForm hΦ hl')) =
        ofForm hΦ hl'' ∘ₗ TensorProduct.lift (join (K := ofForms Φ hΦ) (X := X) (Y := Y)) :=
      TensorProduct.ext (hom_ext fun x => hom_ext fun y => by
        simp [ofForm_classOf, h])
    rw [e, LinearMap.comp_apply, hz, map_zero]
  · obtain ⟨v, rfl⟩ := Submodule.factor_surjective (h₀ (X ⊗ Y)) v
    obtain ⟨z, rfl⟩ := hs v
    refine ⟨TensorProduct.map (ofLE h₀ X) (ofLE h₀ Y) z, ?_⟩
    have e : TensorProduct.lift join ∘ₗ TensorProduct.map (ofLE h₀ X) (ofLE h₀ Y) =
        ofLE h₀ (X ⊗ Y) ∘ₗ TensorProduct.lift join := TensorProduct.ext' fun v w => by
      simp [ofLE_join]
    exact LinearMap.congr_fun e z

end Canon.FillingKernel

end
