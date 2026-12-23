import Canon.Lemmas.ComplementaryLemmas.CoherentModules.TensorData
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.InfinityCat.EquivalenceOverBase

/-!
# The tensor product and the action as operations

The tensor product of a monoidal infinity-category, and the action functor of an infinity-category
tensored over it, come with an object that stands for the pair of the variables.

## Main results

* `ComplementaryLemmas.CoherentModules.nonempty_tensorData_self`: the tensor product.
* `ComplementaryLemmas.CoherentModules.nonempty_tensorData_module`: the action.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace ComplementaryLemmas

namespace CoherentModules

variable {K X : SSet.{u}} {p : X ⟶ NDelta.{u} 1} {n m : ℕ}

/-- The arrow given by an invertible homotopy is cocartesian. -/
theorem isCoOver_vert (hp : IsCoCartesianFibration p) {u v : K ⟶ (fibre p (pt n) : SSet.{u})}
    {H : K ⊗ Δ[1] ⟶ (fibre p (pt n) : SSet.{u})} (hH : IsInvertibleTransformation H)
    (h₀ : ι₀ ≫ H = u) (h₁ : ι₁ ≫ H = v) :
    IsCoOver (baseFunctor (powerProj K p)) (id : Fin (n + 1) → Fin (n + 1)) (vert H h₀ h₁) := by
  have := hp.quasicategory_nDelta
  have := (isCoCartesianFibration_powerProj K p hp).quasicategory_nDelta
  have := hp.1
  have : Quasicategory (fibre p (pt n) : SSet.{u}) := quasicategory_fibre _ _
  have h : (H ≫ (fibre p (pt n)).ι) ≫ p = snd K Δ[1] ≫
      SSet.yonedaEquiv.symm (Edge.id (pt.{u} n)).edge := by
    rw [Category.assoc, fibre_ι_comp, yonedaEquiv_symm_id]
    rfl
  exact isCoOver_arr hp.1 monotone_id (e := Edge.id (pt.{u} n))
    (Edge.ext (mk₁_id_eq (D := (DeltaN.{u} 1)ᵒᵖ) (pt n)).symm)
    ⟨h, isCoCartesianEdge_component_of_isInvertibleTransformation hp (hH.image _)⟩ _ _

/-- Naturally equivalent diagrams are related by a cocartesian arrow. -/
theorem exists_isCoOver_id (hp : IsCoCartesianFibration p)
    {u v : K ⟶ (fibre p (pt n) : SSet.{u})} (h : AreNaturallyEquivalent u v) :
    ∃ φ : ob u ⟶ ob v,
      IsCoOver (baseFunctor (powerProj K p)) (id : Fin (n + 1) → Fin (n + 1)) φ := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  exact ⟨_, isCoOver_vert hp hH h₀ h₁⟩

/-- A diagram is related to its images under associated functors by cocartesian arrows. -/
theorem exists_isCoOver_associated (hp : IsCoCartesianFibration p) {θ : Fin (m + 1) → Fin (n + 1)}
    (hθ : Monotone θ) {e : Edge (pt.{u} n) (pt m)}
    (he : e = NDelta.edgeOf (SimplexCategory.mkHom ⟨θ, hθ⟩))
    {F : (fibre p (pt n) : SSet.{u}) ⟶ (fibre p (pt m) : SSet.{u})} (hF : IsAssociatedFunctor p e F)
    {u : K ⟶ (fibre p (pt n) : SSet.{u})} {w : K ⟶ (fibre p (pt m) : SSet.{u})}
    (h : AreNaturallyEquivalent (u ≫ F) w) :
    ∃ φ : ob u ⟶ ob w, IsCoOver (baseFunctor (powerProj K p)) θ φ := by
  have := (isCoCartesianFibration_powerProj K p hp).quasicategory_nDelta
  obtain ⟨H, ⟨h₁, h₂⟩, h₃, h₄⟩ := hF
  obtain ⟨ψ, hψ⟩ := exists_isCoOver_id hp h
  have hH : IsCoCartesianTransformation p e.edge ((u ▷ Δ[1]) ≫ H) := by
    refine ⟨by rw [Category.assoc, h₁, whiskerRight_snd_assoc], fun k => ?_⟩
    rw [lift_whiskerRight_assoc, const_comp]
    exact h₂ _
  exact ⟨_, (isCoOver_arr hp.1 hθ he hH (by rw [← Category.assoc, ι₀_comp, Category.assoc, h₃])
    (by rw [← Category.assoc, ι₁_comp, Category.assoc, h₄, Category.assoc])).comp hψ fun _ => rfl⟩

/-- Two edges of the base given by maps of ordinals with the same values. -/
theorem edgeOf_eq {f : ⦋m⦌ ⟶ ⦋n⦌} {θ : Fin (m + 1) → Fin (n + 1)} (hθ : Monotone θ)
    (h : ∀ i, f i = θ i) :
    NDelta.edgeOf.{u} f = NDelta.edgeOf (SimplexCategory.mkHom ⟨θ, hθ⟩) :=
  congrArg NDelta.edgeOf (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

/-- The edge of a cell. -/
theorem cellEdge_eq {n : ℕ} {θ : Fin (1 + 1) → Fin (n + 1)} (h : Monotone θ) {i : Fin n}
    (h₀ : θ 0 = i.castSucc) (h₁ : θ 1 = i.succ) :
    NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋n⦌) (fun _ => i) =
      NDelta.edgeOf (SimplexCategory.mkHom ⟨θ, h⟩) :=
  congrArg nerve.edgeMk (ordHom_eq_cellHom.{u} h h₀ h₁).symm

/-- The identity of the total space induces the identity of the fibres. -/
theorem comp_fibreMap_id {S : SSet.{u}} {p : X ⟶ S} {s : S _⦋0⦌} (h : 𝟙 X ≫ p = p)
    (u : K ⟶ (fibre p s : SSet.{u})) : u ≫ fibreMap (𝟙 X) h s = u := by
  rw [← cancel_mono (fibre p s).ι]
  rfl

/-- The tensor product of a monoidal infinity-category. -/
theorem nonempty_tensorData_self {T : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre p (pt 1) : SSet.{u}) ⟶
    (fibre p (pt 1) : SSet.{u})} (hT : IsMonoidalProduct p T) :
    Nonempty (TensorData (selfSetting hT.1).over T) := by
  obtain ⟨hp, F₀, F₁, D, G, hF₀, hF₁, hD, -, h₁, h₂⟩ := hT
  have hl := exists_isCoOver_associated (θ := inl 1 1) (w := fst _ _) hp.isCoCartesianFibration
    (fun a b h => h) (cellEdge_eq _ rfl rfl) hF₀ (h₁.comp_right (fst _ _))
  obtain ⟨ρ, hρ⟩ := exists_isCoOver_associated (θ := inr 1 1) (w := snd _ _)
    hp.isCoCartesianFibration (fun a b h => Nat.add_le_add_left h 1) (cellEdge_eq _ rfl rfl) hF₁
    (h₁.comp_right (snd _ _))
  obtain ⟨v, hv⟩ := exists_isCoOver_associated
    (θ := (Fin.cons 0 fun i => i.succ.succ : Fin (1 + 1) → Fin (1 + 1 + 1)))
    hp.isCoCartesianFibration
    (Operation.monotone_cons (Fin.zero_le _) (by intro a b _; simp))
    (edgeOf_eq _ (by intro i; fin_cases i <;> rfl)) hD h₂
  rw [← comp_fibreMap_id (Category.id_comp p) G] at hl
  obtain ⟨l, hl⟩ := hl
  exact ⟨⟨G, l, ρ, v, hl, hρ, hv⟩⟩

/-- The action on an infinity-category tensored over a monoidal one. -/
theorem nonempty_tensorData_module {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    (h : IsLeftTensored p r) {T : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre (r ≫ p) (pt 0) : SSet.{u}) ⟶
      (fibre (r ≫ p) (pt 0) : SSet.{u})} (hT : IsActionFunctor p r T) :
    Nonempty (TensorData (moduleSetting h).over T) := by
  obtain ⟨F, D, hF, hD, h₀⟩ := hT
  obtain ⟨F', hF', -, -, G, -, h₁⟩ := h.segal 1
  have hc := h.isCoCartesianFibration
  obtain ⟨l, hl⟩ := exists_isCoOver_id h.isDeltaMonoidal.isCoCartesianFibration
    (h₁.comp_right (fst _ _))
  obtain ⟨ρ, hρ⟩ := exists_isCoOver_associated (θ := inr 1 0) (w := snd _ _) hc
    (fun a b h => Nat.add_le_add_left h 1) (edgeOf_eq _ (by intro i; fin_cases i; rfl)) hF'
    (h₁.comp_right (snd _ _))
  have := hc.1
  have : Quasicategory (fibre (r ≫ p) (pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have e : (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2))).edge =
      (NDelta.lastVertexEdge.{u} 1).edge :=
    congrArg (fun f => (NDelta.edgeOf.{u} f).edge) (by ext i; fin_cases i; rfl)
  obtain ⟨v, hv⟩ := exists_isCoOver_associated
    (θ := (Fin.cons 0 fun i => i.succ.succ : Fin (0 + 1) → Fin (0 + 1 + 1))) (w := T) hc
    (by intro a b _; fin_cases a; fin_cases b; rfl)
    (edgeOf_eq _ (by intro i; fin_cases i; rfl)) hD (((h₀.comp_left G).trans
      ((((areNaturallyEquivalent_refl _).prod_lift
        (hF.areNaturallyEquivalent hc e hF')).comp_right T).comp_left G)).trans (h₁.comp_right T))
  exact ⟨⟨G, l, ρ, v, hl, hρ, hv⟩⟩

end CoherentModules

end ComplementaryLemmas
