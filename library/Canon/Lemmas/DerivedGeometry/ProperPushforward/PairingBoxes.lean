import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangeProjection
import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Relative duality at exterior products

Let `π : K ⥤ X` be a monoidal functor with right adjoint `Γ` and let `ε : Γ E ⟶ 1` make `E`
represent `a ↦ (Γ a ⟶ 1)`.  In a square `q, p : X ⥤ T` over `π` with invertible exchange maps
and projection maps, the pairing `f ↦ p' f ≫ tr` from maps `M ⟶ q E` to maps `p' M ⟶ 1` is
bijective at `M = q a ⊗ p b` for `b` with a dual.  For `X` proper over a field and `T = X × X`
this is relative duality at exterior products (Verdier).

## Main results

* `ProperPushforward.tensorRightHomEquiv_traceRight`: pairings and duals.
* `ProperPushforward.bijective_pairing_box`: bijectivity at exterior products.
-/

noncomputable section

namespace ProperPushforward

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

section Trace

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] (adj : F ⊣ G)

/-- The projection map is natural in the first variable. -/
theorem projectionMapRight_naturality_left {Y Y' : D} (g : Y ⟶ Y') (N : C) :
    G.map g ▷ N ≫ adj.projectionMapRight Y' N =
      adj.projectionMapRight Y N ≫ G.map (g ▷ F.obj N) := by
  rw [Adjunction.projectionMapRight, Adjunction.projectionMapRight,
    ← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right, Category.assoc,
    ← δ_natural_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  exact congrArg _ (congrArg _ (congrArg (· ▷ _) (adj.counit_naturality g)))

/-- The projection map is natural in the second variable. -/
theorem projectionMapRight_naturality_right (Y : D) {N N' : C} (h : N ⟶ N') :
    G.obj Y ◁ h ≫ adj.projectionMapRight Y N' =
      adj.projectionMapRight Y N ≫ G.map (Y ◁ F.map h) := by
  rw [Adjunction.projectionMapRight, Adjunction.projectionMapRight,
    ← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right, Category.assoc,
    ← δ_natural_right_assoc, whisker_exchange]
  rfl

/-- The projection map at the unit. -/
theorem projectionMapRight_rightUnitor (Y : D) :
    adj.projectionMapRight Y (𝟙_ C) ≫ G.map (Y ◁ η F ≫ (ρ_ Y).hom) = (ρ_ (G.obj Y)).hom := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.projectionMapRight, adj.homEquiv_naturality_right_symm,
    Equiv.symm_apply_apply, adj.homEquiv_counit, Functor.Monoidal.map_rightUnitor]
  dsimp only [Functor.id_obj, Functor.comp_obj]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  simp

/-- Two projection maps in a row are the projection map at the tensor product. -/
theorem projectionMapRight_associator (Y : D) (N b : C) :
    adj.projectionMapRight Y N ▷ b ≫ adj.projectionMapRight (Y ⊗ F.obj N) b ≫
        G.map ((α_ Y (F.obj N) (F.obj b)).hom ≫ Y ◁ μ F N b) =
      (α_ (G.obj Y) N b).hom ≫ adj.projectionMapRight Y (N ⊗ b) := by
  apply (adj.homEquiv _ _).symm.injective
  have h₁ : F.map (adj.projectionMapRight Y N) ≫ adj.counit.app (Y ⊗ F.obj N) =
      δ F (G.obj Y) N ≫ adj.counit.app Y ▷ F.obj N :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have h₂ : F.map (adj.projectionMapRight Y N ▷ b) ≫ δ F (G.obj (Y ⊗ F.obj N)) b =
      δ F (G.obj Y ⊗ N) b ≫ F.map (adj.projectionMapRight Y N) ▷ F.obj b :=
    (δ_natural_left F _ b).symm
  have h₃ : ∀ Z M, (adj.homEquiv _ _).symm (adj.projectionMapRight Z M) =
      δ F (G.obj Z) M ≫ adj.counit.app Z ▷ F.obj M := fun Z M => Equiv.symm_apply_apply _ _
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm,
    adj.homEquiv_naturality_left_symm, h₃, h₃]
  dsimp only [Functor.id_obj, Functor.comp_obj] at h₁ ⊢
  simp only [Category.assoc]
  rw [reassoc_of% h₂, ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange]
  simp

variable {Y : D} (tr : G.obj Y ⟶ 𝟙_ C)

/-- A map from the direct image of `Y ⊗ F N` to `N`, from one from that of `Y` to the unit. -/
def traceRight (N : C) [IsIso (adj.projectionMapRight Y N)] : G.obj (Y ⊗ F.obj N) ⟶ N :=
  inv (adj.projectionMapRight Y N) ≫ tr ▷ N ≫ (λ_ N).hom

theorem projectionMapRight_traceRight (N : C) [IsIso (adj.projectionMapRight Y N)] :
    adj.projectionMapRight Y N ≫ traceRight adj tr N = tr ▷ N ≫ (λ_ N).hom :=
  IsIso.hom_inv_id_assoc _ _

variable (b b' : C) [ExactPairing b b'] [IsIso (adj.projectionMapRight Y b')]

/-- The pairing at `M ⊗ F b` is transposed, through the duals, to the one with values in the
dual of `b`. -/
theorem tensorRightHomEquiv_traceRight {M : D} (f : M ⟶ Y ⊗ F.obj b') :
    tensorRightHomEquiv (G.obj M) b b' (𝟙_ C) (adj.projectionMapRight M b ≫
        G.map (f ▷ F.obj b ≫ (α_ _ _ _).hom ≫
          Y ◁ (μ F b' b ≫ F.map (ε_ b b') ≫ η F) ≫ (ρ_ Y).hom) ≫ tr) =
      (G.map f ≫ traceRight adj tr b') ≫ (λ_ b').inv := by
  apply (tensorRightHomEquiv (G.obj M) b b' (𝟙_ C)).symm.injective
  rw [Equiv.symm_apply_apply]
  have key : adj.projectionMapRight (Y ⊗ F.obj b') b ≫
      G.map ((α_ _ _ _).hom ≫ Y ◁ (μ F b' b ≫ F.map (ε_ b b') ≫ η F) ≫ (ρ_ Y).hom) =
        inv (adj.projectionMapRight Y b') ▷ b ≫ (α_ _ _ _).hom ≫
          G.obj Y ◁ ε_ b b' ≫ (ρ_ (G.obj Y)).hom := by
    rw [← cancel_epi (adj.projectionMapRight Y b' ▷ b), ← comp_whiskerRight_assoc,
      IsIso.hom_inv_id, id_whiskerRight, Category.id_comp,
      ← projectionMapRight_rightUnitor adj Y, reassoc_of%
        (projectionMapRight_naturality_right adj Y (ε_ b b')), ← G.map_comp,
      ← reassoc_of% (projectionMapRight_associator adj Y b' b), ← G.map_comp]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [G.map_comp, ← Category.assoc (adj.projectionMapRight M b),
    ← Category.assoc (adj.projectionMapRight M b),
    ← projectionMapRight_naturality_left adj f b, Category.assoc, Category.assoc,
    reassoc_of% key]
  change _ = ((G.map f ≫ traceRight adj tr b') ≫ (λ_ b').inv) ▷ b ≫ (α_ _ _ _).hom ≫
    𝟙_ C ◁ ε_ b b' ≫ (ρ_ (𝟙_ C)).hom
  simp only [traceRight, Category.assoc, comp_whiskerRight]
  rw [← comp_whiskerRight_assoc ((λ_ b').hom), Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, ← rightUnitor_naturality]

/-- The pairing is bijective at `M ⊗ F b` exactly when it is so with values in the dual of
`b`. -/
theorem bijective_trace_iff (M : D) [IsIso (adj.projectionMapRight M b)] :
    (Function.Bijective fun f : M ⊗ F.obj b ⟶ Y => G.map f ≫ tr) ↔
      Function.Bijective fun f : M ⟶ Y ⊗ F.obj b' => G.map f ≫ traceRight adj tr b' := by
  let := Functor.Monoidal.mapExactPairing F b b'
  let T := tensorRightHomEquiv M (F.obj b) (F.obj b') Y
  let R := tensorRightHomEquiv (G.obj M) b b' (𝟙_ C)
  let P : (G.obj (M ⊗ F.obj b) ⟶ 𝟙_ C) ≃ (G.obj M ⊗ b ⟶ 𝟙_ C) :=
    (asIso (adj.projectionMapRight M b)).homFromEquiv.symm
  have e : (fun f : M ⟶ Y ⊗ F.obj b' => G.map f ≫ traceRight adj tr b') =
      fun f => (P.trans (R.trans (λ_ b').homToEquiv)) (G.map (T.symm f) ≫ tr) := by
    funext f
    have h := tensorRightHomEquiv_traceRight adj tr b b' f
    change G.map f ≫ traceRight adj tr b' =
      R (adj.projectionMapRight M b ≫ G.map (T.symm f) ≫ tr) ≫ (λ_ b').hom
    have hT : T.symm f = f ▷ F.obj b ≫ (α_ _ _ _).hom ≫
        Y ◁ (μ F b' b ≫ F.map (ε_ b b') ≫ η F) ≫ (ρ_ Y).hom := rfl
    rw [hT, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e]
  exact ((Function.Bijective.of_comp_iff' (P.trans (R.trans (λ_ b').homToEquiv)).bijective
    fun f => G.map (T.symm f) ≫ tr).trans (Function.Bijective.of_comp_iff
      (fun f => G.map f ≫ tr) T.symm.bijective)).symm

end Trace

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {T : Type u₂} [Category.{v₂} T]
  [MonoidalCategory T] {K : Type u₃} [Category.{v₃} K] [MonoidalCategory K]
  {q p : X ⥤ T} [q.Monoidal] [p.Monoidal] {q' p' : T ⥤ X} (adjq : q ⊣ q') (adjp : p ⊣ p')
  {π : K ⥤ X} [π.Monoidal] {Γ : X ⥤ K} (adjπ : π ⊣ Γ) (w : π ⋙ q ≅ π ⋙ p)
  [NatTrans.IsMonoidal w.hom] {E : X} (ε : Γ.obj E ⟶ 𝟙_ K)

/-- The trace on the direct image of `q E`, by base change. -/
def pushTrace [IsIso (adjπ.exchangeMap adjp w.inv E)] : p'.obj (q.obj E) ⟶ 𝟙_ X :=
  inv (adjπ.exchangeMap adjp w.inv E) ≫ π.map ε ≫ η π

/-- Exchange maps carry the projection map of `π` to that of `p`. -/
theorem map_projectionMapRight_exchangeMap (V : K) :
    μ π (Γ.obj E) V ≫ π.map (adjπ.projectionMapRight E V) ≫
        adjπ.exchangeMap adjp w.inv (E ⊗ π.obj V) ≫
          p'.map (δ q E (π.obj V) ≫ q.obj E ◁ w.hom.app V) =
      adjπ.exchangeMap adjp w.inv E ▷ π.obj V ≫
        adjp.projectionMapRight (q.obj E) (π.obj V) := by
  apply (adjp.homEquiv _ _).symm.injective
  have h₁ : π.map (adjπ.projectionMapRight E V) ≫ adjπ.counit.app (E ⊗ π.obj V) =
      δ π (Γ.obj E) V ≫ adjπ.counit.app E ▷ π.obj V :=
    (adjπ.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have h₂ : p.map (adjπ.exchangeMap adjp w.inv E) ≫ adjp.counit.app (q.obj E) =
      w.inv.app (Γ.obj E) ≫ q.map (adjπ.counit.app E) :=
    (adjp.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have h₃ : p.map (μ π (Γ.obj E) V) ≫ w.inv.app (Γ.obj E ⊗ V) ≫ q.map (δ π (Γ.obj E) V) ≫
      δ q _ _ ≫ q.obj (π.obj (Γ.obj E)) ◁ w.hom.app V =
        δ p _ _ ≫ w.inv.app (Γ.obj E) ▷ p.obj (π.obj V) := by
    have h := NatTrans.IsMonoidal.tensor (τ := w.hom) (Γ.obj E) V
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj, Category.assoc] at h
    have h' : w.inv.app (Γ.obj E ⊗ V) ≫ q.map (δ π (Γ.obj E) V) ≫ δ q _ _ =
        p.map (δ π (Γ.obj E) V) ≫ δ p _ _ ≫ (w.inv.app _ ⊗ₘ w.inv.app _) := by
      rw [← cancel_epi (w.hom.app (Γ.obj E ⊗ V)),
        ← cancel_epi (q.map (μ π (Γ.obj E) V)), ← cancel_epi (μ q _ _)]
      erw [Iso.hom_inv_id_app_assoc, reassoc_of% h]
      simp [← Functor.map_comp_assoc]
    rw [reassoc_of% h', ← p.map_comp_assoc, Functor.Monoidal.μ_δ, p.map_id, Category.id_comp,
      tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_app]
    simp
  have h₅ : (adjp.homEquiv _ _).symm (adjp.projectionMapRight (q.obj E) (π.obj V)) =
      δ p _ _ ≫ adjp.counit.app (q.obj E) ▷ p.obj (π.obj V) := Equiv.symm_apply_apply _ _
  have h₆ : (adjp.homEquiv _ _).symm (adjπ.exchangeMap adjp w.inv (E ⊗ π.obj V)) =
      w.inv.app _ ≫ q.map (adjπ.counit.app (E ⊗ π.obj V)) := Equiv.symm_apply_apply _ _
  have h₄ := w.inv.naturality (adjπ.projectionMapRight E V)
  dsimp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  rw [adjp.homEquiv_naturality_left_symm, adjp.homEquiv_naturality_left_symm,
    adjp.homEquiv_naturality_right_symm, adjp.homEquiv_naturality_left_symm, h₅, h₆]
  simp only [Category.assoc]
  rw [reassoc_of% h₄, ← q.map_comp_assoc, h₁, q.map_comp_assoc, ← δ_natural_left_assoc,
    ← whisker_exchange, reassoc_of% h₃, ← δ_natural_left_assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, h₂]

/-- **Relative duality at exterior products.** -/
theorem bijective_pairing_box [IsIso (adjπ.exchangeMap adjp w.inv E)] {a b : X} (b' : X) (V' : K)
    [ExactPairing b b'] [ExactPairing V' (Γ.obj b')] [IsIso (adjπ.exchangeMap adjp w.inv a)]
    [IsIso (adjπ.exchangeMap adjq w.hom b')] [IsIso (adjq.projectionMap E (p.obj b'))]
    [IsIso (adjp.projectionMapRight (q.obj E) b')] [IsIso (adjp.projectionMapRight (q.obj a) b)]
    [IsIso (adjπ.projectionMapRight E (Γ.obj b'))] [IsIso (adjπ.projectionMapRight a V')]
    (hε : ∀ c : X, Function.Bijective fun g : c ⟶ E => Γ.map g ≫ ε) :
    Function.Bijective fun f : q.obj a ⊗ p.obj b ⟶ q.obj E =>
      p'.map f ≫ pushTrace adjp adjπ w ε := by
  refine (bijective_trace_iff adjp _ b b' (q.obj a)).2 ?_
  let c := adjπ.counit.app b'
  let M := adjq.homEquiv _ _ (δ q E (π.obj (Γ.obj b')) ≫ q.obj E ◁ (w.hom.app _ ≫ p.map c))
  have : IsIso M := adjπ.isIso_tensor_baseChange adjq w.hom E b'
  let t : (a ⟶ E ⊗ π.obj (Γ.obj b')) ≃ (q.obj a ⟶ q.obj E ⊗ p.obj b') :=
    (asIso M).homToEquiv.trans (adjq.homEquiv _ _).symm
  have hV : Function.Bijective fun g : a ⟶ E ⊗ π.obj (Γ.obj b') =>
      Γ.map g ≫ traceRight adjπ ε (Γ.obj b') :=
    (bijective_trace_iff adjπ ε V' (Γ.obj b') a).1 (hε _)
  let d : (Γ.obj a ⟶ Γ.obj b') ≃ (p'.obj (q.obj a) ⟶ b') :=
    (adjπ.homEquiv _ _).symm.trans (asIso (adjπ.exchangeMap adjp w.inv a)).homFromEquiv
  have key : (fun f : q.obj a ⟶ q.obj E ⊗ p.obj b' =>
      p'.map f ≫ traceRight adjp (pushTrace adjp adjπ w ε) b') ∘ t =
        d ∘ fun g => Γ.map g ≫ traceRight adjπ ε (Γ.obj b') := by
    funext g
    have ht : t g = q.map g ≫ δ q E _ ≫ q.obj E ◁ (w.hom.app _ ≫ p.map c) :=
      (adjq.homEquiv_naturality_left_symm _ _).trans (congrArg _ (Equiv.symm_apply_apply _ _))
    change p'.map (t g) ≫ _ = inv (adjπ.exchangeMap adjp w.inv a) ≫
      (adjπ.homEquiv _ _).symm (Γ.map g ≫ traceRight adjπ ε (Γ.obj b'))
    rw [← cancel_epi (adjπ.exchangeMap adjp w.inv a), IsIso.hom_inv_id_assoc, ht, p'.map_comp,
      Category.assoc, ← reassoc_of% (adjπ.exchangeMap_naturality adjp w.inv g),
      adjπ.homEquiv_counit, π.map_comp, Category.assoc]
    congr 1
    rw [← cancel_epi (π.map (adjπ.projectionMapRight E (Γ.obj b'))),
      ← cancel_epi (μ π (Γ.obj E) (Γ.obj b')), ← π.map_comp_assoc,
      projectionMapRight_traceRight]
    simp only [MonoidalCategory.whiskerLeft_comp, Functor.map_comp, Category.assoc]
    have hB := map_projectionMapRight_exchangeMap adjp adjπ w (E := E) (Γ.obj b')
    simp only [Functor.map_comp] at hB
    rw [reassoc_of% hB, ← reassoc_of% (projectionMapRight_naturality_right adjp (q.obj E) c),
      projectionMapRight_traceRight, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      pushTrace, IsIso.hom_inv_id_assoc, leftUnitor_naturality, comp_whiskerRight,
      Functor.Monoidal.map_leftUnitor]
    simp [c]
  exact (Function.Bijective.of_comp_iff _ t.bijective).1 (key ▸ d.bijective.comp hV)

end ProperPushforward

end
