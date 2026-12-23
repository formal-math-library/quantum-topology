import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Mathlib.AlgebraicTopology.Quasicategory.Nerve


universe u

namespace SSet.ExcisiveWidening.Layer

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite

noncomputable def isTerminal_tensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun Y ↦ lift (hA.from Y) (hB.from Y))
    fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

noncomputable def isTerminal_pullback {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z)
    (hA : IsTerminal A) (hB : IsTerminal B) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Y ↦ pullback.lift (hA.from Y) (hB.from Y) (hZ.hom_ext _ _))
    fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _)

noncomputable def isTerminal_ihom {X : SSet.{u}} (hX : IsTerminal X) (K L : SSet.{u}) :
    IsTerminal ((ihom K).obj ((ihom L).obj X)) :=
  (hX.isTerminalObj (ihom L)).isTerminalObj (ihom K)

noncomputable def isTerminal_homSpace {X : SSet.{u}} (hX : IsTerminal X) (x y : X _⦋0⦌) :
    IsTerminal (homSpace X x y) := by
  unfold homSpace
  exact isTerminal_pullback _ _ (hX.isTerminalObj (ihom Δ[1])) stdSimplex.isTerminalObj₀
    (isTerminal_tensor hX hX)

lemma trivialFibrations_toUnit {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) := ⟨⟨hY.from _, hY.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

lemma isHomTerminal_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomTerminal X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX w v)

lemma isHomInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomInitial X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX v w)

lemma subsingleton_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (m : SimplexCategory) :
    Subsingleton (X.obj (op m)) :=
  ⟨fun _ _ ↦ yonedaEquiv.symm.injective (hX.hom_ext _ _)⟩

noncomputable def isTerminal_coneSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coneSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

noncomputable def isTerminal_coconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

noncomputable def isTerminal_toSSet {X : SSet.{u}} (hX : IsTerminal X) (A : X.Subcomplex)
    (hA : ∀ m σ, σ ∈ A.obj m) : IsTerminal (A : SSet.{u}) :=
  IsTerminal.ofUniqueHom (fun Y ↦ Subcomplex.lift (hX.from Y) fun m _ _ ↦ hA m _)
    fun _ _ ↦ by rw [← cancel_mono A.ι]; exact hX.hom_ext _ _

lemma isLimitOver_of_isTerminal {P : Type u} [Preorder P] {X : SSet.{u}} (hX : IsTerminal X)
    (q : nerve P ⟶ X) (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a) : IsLimitOver q A b hb := by
  let hC := isTerminal_coneSpace hX (nerveIncl A ≫ q)
  refine ⟨yonedaEquiv (hC.from Δ[0]), ?_, hX.hom_ext _ _, isHomTerminal_of_isTerminal hC _⟩
  exact (subsingleton_of_isTerminal hX ⦋0⦌).elim _ _

lemma isNExcisive_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (n : ℕ) (F : C ⟶ D) :
    IsNExcisive n F :=
  fun _ _ ↦ isLimitOver_of_isTerminal hD _ _ _ _

lemma isReflection_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (S : X _⦋0⦌ → Prop)
    (hS : ∀ v, S v) {x : X _⦋0⦌} (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) :
    IsReflection S c := by
  have hA : ∀ m σ, σ ∈ (fullSubcomplex (coconeSpace (yonedaEquiv.symm x))
      fun d ↦ S (coconeApex d)).obj m := fun _ _ _ ↦ hS _
  exact ⟨hA _ c, isHomInitial_of_isTerminal (isTerminal_toSSet (isTerminal_coconeSpace hX _) _ hA)
    _⟩

lemma nonempty_edge_of_homSpace (X : SSet.{u}) (x y : X _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) ⟶ X.homSpace x y) : Nonempty (Edge x y) := by
  unfold homSpace at v
  have hv : v ≫ pullback.snd _ _ = 𝟙 _ := stdSimplex.ext₀
  have h' := v ≫= pullback.condition
  rw [← Category.assoc, ← Category.assoc, hv, Category.id_comp] at h'
  obtain ⟨w, hw_def⟩ : ∃ w, w = v ≫ pullback.fst _ _ := ⟨_, rfl⟩
  rw [← hw_def] at h'
  let f : (Δ[1] : SSet.{u}) ⟶ X :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ w) ≫ (ihom.ev Δ[1]).app X
  have key (i : Fin 2) : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f =
      w ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
    simp only [f, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, lift_snd, Category.comp_id]
      have hΔ : ∀ g : (Δ[0] : SSet.{u}) ⟶ Δ[0], g = 𝟙 _ := fun _ ↦ stdSimplex.ext₀
      rw [← Category.assoc, hΔ (_ ≫ _), Category.id_comp]
  have h0 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const x := by
    have := congrArg (· ≫ fst X X) h'
    simp only [Category.assoc] at this
    exact this
  have h1 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const y := by
    have := congrArg (· ≫ snd X X) h'
    simp only [Category.assoc] at this
    exact this
  refine ⟨Edge.mk (yonedaEquiv f) ?_ ?_⟩
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_one_eq_const, key, yonedaEquiv_symm_zero]
    exact h0
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_zero_eq_const, key, yonedaEquiv_symm_zero]
    exact h1

lemma nonempty_edge_of_trivialFibrations {X : SSet.{u}} {x y : X _⦋0⦌}
    (h : trivialFibrations (toUnit (X.homSpace x y))) : Nonempty (Edge x y) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to (X.homSpace x y))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit Δ[0]) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact nonempty_edge_of_homSpace _ _ _ sq.lift

theorem not_isHomTerminal_nerveNat (v : (nerve ℕ) _⦋0⦌) : ¬ IsHomTerminal (nerve ℕ) v := by
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective v
  intro h
  obtain ⟨e⟩ := nonempty_edge_of_trivialFibrations (h (nerveEquiv.symm (k + 1)))
  have hle := leOfHom (nerve.homEquiv e)
  simp only [Equiv.apply_symm_apply] at hle
  omega

theorem nonempty_homogeneousLayer_nerveNat :
    Nonempty (HomogeneousLayer 2 (diagramVertex (stdSimplex.isTerminalObj₀.from (nerve ℕ)))) := by
  let hD : IsTerminal (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀
  let hF : IsTerminal ((ihom (nerve ℕ)).obj Δ[0]) := hD.isTerminalObj (ihom (nerve ℕ))
  let hc := isTerminal_coconeSpace hF
    (yonedaEquiv.symm (diagramVertex (stdSimplex.isTerminalObj₀.from (nerve ℕ))))
  have hE : ∀ G : ((ihom (nerve ℕ)).obj Δ[0]) _⦋0⦌, ∀ k, IsNExcisive k (homOfVertex G) :=
    fun _ _ ↦ isNExcisive_of_isTerminal hD _ _
  exact ⟨{ top := yonedaEquiv (hc.from Δ[0])
           isTop := isReflection_of_isTerminal hF _ (fun _ ↦ hE _ _) _
           bot := yonedaEquiv (hc.from Δ[0])
           isBot := isReflection_of_isTerminal hF _ (fun _ ↦ hE _ _) _
           square := hF.from _
           isFiber := ⟨isLimitOver_of_isTerminal hF _ _ _ _, isHomTerminal_of_isTerminal hF _⟩
           tri := yonedaEquiv (hF.from Δ[2])
           tri_δ₂ := (subsingleton_of_isTerminal hF _).elim _ _
           tri_δ₁ := (subsingleton_of_isTerminal hF _).elim _ _
           tri_δ₀ := (subsingleton_of_isTerminal hF _).elim _ _ }⟩

theorem not_pointed_nerveNat :
    (¬ ∃ z, IsHomInitial (nerve ℕ) z ∧ IsHomTerminal (nerve ℕ) z) ∧
      (¬ ∃ v, IsHomTerminal (nerve ℕ) v) ∧ Nonempty ((nerve ℕ) _⦋0⦌) :=
  ⟨fun ⟨z, _, hz⟩ ↦ not_isHomTerminal_nerveNat z hz,
    fun ⟨v, hv⟩ ↦ not_isHomTerminal_nerveNat v hv, ⟨nerveEquiv.symm 0⟩⟩

end SSet.ExcisiveWidening.Layer
