import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.AdjunctionPairing
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.BaseChangeInvariance

/-!
# Ambidexterity does not depend on choices

Let `q` be a Beck–Chevalley fibration over a quasicategory, and let `D` and `D'` be two choices of
adjunctions `f_! ⊣ f^*` and of kernel pairs.  There are canonical isomorphisms between the two
choices of `f^*` and of `f_!`.  They carry the counits, the units `μ_f`, the transformations `ν_f`
and the integrals of `D` to those of `D'`.

## Main definitions

* `ComplementaryLemmas.choicePull`, `ComplementaryLemmas.choicePush`: the canonical isomorphisms.

## Main results

* `ComplementaryLemmas.choice_counit`: the adjunctions.
* `ComplementaryLemmas.choice_nu`, `ComplementaryLemmas.choice_mu`: the transformations `ν_f` and `μ_f`.
* `ComplementaryLemmas.choice_integral`: integration.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatChoices (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- The composite `c ⟶ c ≫ p ≫ s ⟶ d ≫ p ≫ s ⟶ d` that a 2-morphism `c ≫ p ⟶ d ≫ p` gives does not
change along isomorphisms of `p` and `s`. -/
theorem integral_congr {B : Type*} [Bicategory B] {t a b : B} {p p' : b ⟶ a} {s s' : a ⟶ b}
    (φ : p ⟶ p') (ψ : s ⟶ s') {μ : 𝟙 b ⟶ p ≫ s} {μ' : 𝟙 b ⟶ p' ≫ s'} {ε : p ≫ s ⟶ 𝟙 b}
    {ε' : p' ≫ s' ⟶ 𝟙 b} (hμ : μ ≫ φ ▷ s ≫ p' ◁ ψ = μ') (hε : φ ▷ s ≫ p' ◁ ψ ≫ ε' = ε)
    {c d : t ⟶ b} {u : c ≫ p ⟶ d ≫ p} {u' : c ≫ p' ⟶ d ≫ p'} (hu : u ≫ d ◁ φ = c ◁ φ ≫ u') :
    (ρ_ c).inv ≫ c ◁ μ ≫ (α_ _ _ _).inv ≫ u ▷ s ≫ (α_ _ _ _).hom ≫ d ◁ ε ≫ (ρ_ d).hom =
      (ρ_ c).inv ≫ c ◁ μ' ≫ (α_ _ _ _).inv ≫ u' ▷ s' ≫ (α_ _ _ _).hom ≫ d ◁ ε' ≫ (ρ_ d).hom := by
  subst hμ hε
  calc _ = (ρ_ c).inv ≫ c ◁ μ ≫ (α_ _ _ _).inv ≫ (u ≫ d ◁ φ) ▷ s ≫ (d ≫ p') ◁ ψ ≫
        (α_ _ _ _).hom ≫ d ◁ ε' ≫ (ρ_ d).hom := by bicategory
    _ = (ρ_ c).inv ≫ c ◁ μ ≫ (α_ _ _ _).inv ≫ (c ◁ φ) ▷ s ≫ ((c ≫ p') ◁ ψ ≫ u' ▷ s') ≫
        (α_ _ _ _).hom ≫ d ◁ ε' ≫ (ρ_ d).hom := by
        rw [hu, whisker_exchange]; simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by bicategory

/-- An endomorphism of a left adjoint that is compatible with the counit is the identity. -/
theorem eq_id_of_counit {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    (A : Bicategory.Adjunction l r) {φ : r ⟶ r} {ψ : l ⟶ l} (hφ : φ = 𝟙 r)
    (h : φ ▷ l ≫ r ◁ ψ ≫ A.counit = A.counit) : ψ = 𝟙 l := by
  subst hφ
  exact eq_of_whiskerLeft_counit A (by simpa using h)

/-- Identities do not change a 2-morphism. -/
theorem eq_of_conj_id {B : Type*} [Bicategory B] {a b c : B} {l : a ⟶ b} {r : b ⟶ c} {t : a ⟶ c}
    {ψ : l ⟶ l} {φ : r ⟶ r} {n n' : l ≫ r ⟶ t} (hψ : ψ = 𝟙 l) (hφ : φ = 𝟙 r)
    (h : ψ ▷ r ≫ l ◁ φ ≫ n' = n) : n' = n := by
  subst hψ hφ
  simpa using h

/-- The constant prism on a 2-simplex. -/
theorem IsEdgePrism.const {X : SSet.{u}} {x y z : X _⦋0⦌} {f : SSet.Edge x y} {g : SSet.Edge y z}
    {h : SSet.Edge x z} (τ : SSet.Edge.CompStruct f g h) :
    IsEdgePrism τ τ (.const f) (.const g) (.const h) := by
  have lt {i : Fin 3} {j : Fin 2} (hij : i ≤ j.castSucc) :=
    δ_comp_σ_of_le_apply (S := X) hij τ.simplex
  have gt {i : Fin 3} {j : Fin 2} (hij : j.castSucc < i) :=
    δ_comp_σ_of_gt_apply (S := X) hij τ.simplex
  refine ⟨τ, τ, X.σ 0 τ.simplex, X.σ 1 τ.simplex, X.σ 2 τ.simplex,
    ⟨δ_comp_σ_self_apply 0 _, δ_comp_σ_succ_apply 0 _, (gt (i := 1) (j := 0) (by decide)).trans ?_,
      (gt (i := 2) (j := 0) (by decide)).trans ?_⟩,
    ⟨(lt (i := 0) (j := 0) (by decide)).trans ?_, δ_comp_σ_self_apply 1 _, δ_comp_σ_succ_apply 1 _,
      (gt (i := 2) (j := 1) (by decide)).trans ?_⟩,
    (lt (i := 0) (j := 1) (by decide)).trans ?_, (lt (i := 1) (j := 1) (by decide)).trans ?_,
    δ_comp_σ_self_apply 2 _, δ_comp_σ_succ_apply 2 _⟩
  exacts [congrArg (X.σ 0) τ.d₁, congrArg (X.σ 0) τ.d₂, congrArg (X.σ 0) τ.d₀,
    congrArg (X.σ 1) τ.d₂, congrArg (X.σ 1) τ.d₀, congrArg (X.σ 1) τ.d₁]

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] [Quasicategory X]
  (D D' : BaseChangeData q) {x y z : X _⦋0⦌}

/-- The canonical isomorphism between two choices of `f^*`. -/
noncomputable def choicePull (f : SSet.Edge x y) : (D.adj f).pull ≅ (D'.adj f).pull :=
  flatIso (D.pullId y) (D.pullId x) ((EdgeSquare.const f).iso D.adj (D'.adj f) (D.adj f))

/-- The square of the two choices of `f_!`. -/
noncomputable abbrev choiceSquare (f : SSet.Edge x y) :
    (D.adj f).push ≫ (D.adj (.id y)).pull ≅ (D.adj (.id x)).pull ≫ (D'.adj f).push :=
  EdgeSquare.pushIso D.adj D.isBeckChevalley (EdgeSquare.isPullbackSquare_const f) (D'.adj f)
    (D.adj f)

/-- The canonical isomorphism between two choices of `f_!`. -/
noncomputable def choicePush (f : SSet.Edge x y) : (D.adj f).push ≅ (D'.adj f).push :=
  flatIso (D.pullId x) (D.pullId y) (choiceSquare D D' f)

/-- The canonical isomorphism between two choices of `f_! f^*`. -/
noncomputable def choiceTensor (f : SSet.Edge x y) :
    (D.adj f).pull ≫ (D.adj f).push ≅ (D'.adj f).pull ≫ (D'.adj f).push :=
  whiskerRightIso (choicePull D D' f) _ ≪≫ whiskerLeftIso _ (choicePush D D' f)

/-- The canonical isomorphisms are compatible with the counits. -/
theorem choice_counit (f : SSet.Edge x y) : (choicePull D D' f).hom ▷ (D.adj f).push ≫
    (D'.adj f).pull ◁ (choicePush D D' f).hom ≫ (D'.adj f).adj.counit = (D.adj f).adj.counit :=
  (Corresponds.counit (EdgeSquare.mateEquiv_pushIso D.adj D.isBeckChevalley
    (EdgeSquare.isPullbackSquare_const f) (D'.adj f) (D.adj f))).flatIso_comp_counit (D.pullId y)
      (D.pullId x)

omit [Quasicategory X] in
/-- The comparisons of identity edges correspond. -/
theorem corresponds_pullId (x : X _⦋0⦌) :
    Corresponds ((EdgeSquare.const (.id x)).iso D.adj (D'.adj (.id x)) (D.adj (.id x)))
      (idSquare (D.adj (.id x)).pull) (D.pullId x).hom (D'.pullId x).hom := by
  have h := EdgeSquare.corresponds_refl D.adj (.id x) (D'.adj (.id x)) (D.adj (.id x))
  rw [← (D.isPullbackUnit_pullId x).unique (isPullbackUnit_pullUnit _),
    ← (D'.isPullbackUnit_pullId x).unique (isPullbackUnit_pullUnit _)] at h
  have k : SSet.Edge.CompStruct.idComp (.id x) = .compId (.id x) := by
    ext
    exact σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl x
  have e : EdgeSquare.refl (.id x) = EdgeSquare.const (.id x) := by
    rw [EdgeSquare.refl, EdgeSquare.const, k]
  rwa [e] at h

/-- The comparisons `f_! g_! ≅ h_!` correspond. -/
theorem corresponds_pushComp {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (τ : SSet.Edge.CompStruct f g h) :
    Corresponds (pasteIso (choiceSquare D D' f) (choiceSquare D D' g)) (choiceSquare D D' h)
      (D.pushComp τ).hom (D'.pushComp τ).hom :=
  Corresponds.conjugateEquiv_symm (EdgeSquare.mateEquiv_pushIso D.adj D.isBeckChevalley
    (EdgeSquare.isPullbackSquare_const h) _ _)
    (Corresponds.mateEquiv_paste (EdgeSquare.mateEquiv_pushIso D.adj D.isBeckChevalley
      (EdgeSquare.isPullbackSquare_const f) _ _) (EdgeSquare.mateEquiv_pushIso D.adj
        D.isBeckChevalley (EdgeSquare.isPullbackSquare_const g) _ _))
    ((IsEdgePrism.const τ).corresponds_of D.adj (D.isPullbackComparison_comp τ)
      (D'.isPullbackComparison_comp τ))

/-- Weak ambidexterity does not depend on choices. -/
theorem isWeaklyAmbidextrous_iff (f : SSet.Edge x y) :
    D.IsWeaklyAmbidextrous f ↔ D'.IsWeaklyAmbidextrous f :=
  ⟨isWeaklyAmbidextrous_of_isPullbackSquare _ (EdgeSquare.isPullbackSquare_const f),
    isWeaklyAmbidextrous_of_isPullbackSquare _ (EdgeSquare.isPullbackSquare_const f)⟩

/-- The canonical isomorphisms carry `ν_f` to `ν_f`. -/
theorem choice_nu {f : SSet.Edge x y} (hf : D.IsWeaklyAmbidextrous f)
    (hf' : D'.IsWeaklyAmbidextrous f) : (choicePush D D' f).hom ▷ (D.adj f).pull ≫
      (D'.adj f).push ◁ (choicePull D D' f).hom ≫ D'.nu f hf' = D.nu f hf :=
  (corresponds_nu _ (EdgeSquare.isPullbackSquare_const f) hf hf').flatIso_comp_counit (D.pullId x)
    (D.pullId y)

/-- If `ν_f` is the counit of an adjunction `f^* ⊣ f_!` for one choice, then it is for the other,
and the units agree. -/
theorem choice_adjunction {f : SSet.Edge x y} (hf : D.IsWeaklyAmbidextrous f)
    (hf' : D'.IsWeaklyAmbidextrous f) (A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push)
    (hA : A.counit = D.nu f hf) :
    ∃ A' : Bicategory.Adjunction (D'.adj f).pull (D'.adj f).push, A'.unit = A.unit ≫
      (choicePull D D' f).hom ▷ (D.adj f).push ≫ (D'.adj f).pull ◁ (choicePush D D' f).hom ∧
        A'.counit = D'.nu f hf' :=
  exists_adjunction_congr A (choicePull D D' f) (choicePush D D' f)
    ((choice_nu D D' hf hf').trans hA.symm)

section KernelPair

variable (κ : ∀ ⦃x y : X _⦋0⦌⦄ (f : SSet.Edge x y), KernelPair f)

/-- The same adjunctions with other kernel pairs. -/
abbrev withKernelPair : BaseChangeData q :=
  { D with kernelPair := κ }

omit [Quasicategory X] in
/-- For the same adjunctions, the canonical isomorphism between the functors `f^*` is the
identity. -/
theorem choicePull_withKernelPair (f : SSet.Edge x y) :
    (choicePull D (withKernelPair D κ) f).hom = 𝟙 (D.adj f).pull :=
  flatIso_of_unit (D.pullId y) (D.pullId x)
    ((isPullbackComparison_pullComp (.idComp f) (D.adj (.id x)) (D.adj f)
      (D.adj f)).comp_unit_right (D.isPullbackUnit_pullId x))
    ((isPullbackComparison_pullComp (.compId f) (D.adj f) (D.adj (.id y))
      (D.adj f)).comp_unit_left (D.isPullbackUnit_pullId y))

/-- For the same adjunctions, the canonical isomorphism between the functors `f_!` is the
identity. -/
theorem choicePush_withKernelPair (f : SSet.Edge x y) :
    (choicePush D (withKernelPair D κ) f).hom = 𝟙 (D.adj f).push :=
  eq_id_of_counit (D.adj f).adj (choicePull_withKernelPair D κ f)
    (choice_counit D (withKernelPair D κ) f)

/-- **`ν_f` does not depend on the kernel pairs.** -/
theorem nu_withKernelPair {f : SSet.Edge x y} (hf : D.IsWeaklyAmbidextrous f)
    (hf' : (withKernelPair D κ).IsWeaklyAmbidextrous f) :
    (withKernelPair D κ).nu f hf' = D.nu f hf :=
  eq_of_conj_id (choicePush_withKernelPair D κ f) (choicePull_withKernelPair D κ f)
    (choice_nu D (withKernelPair D κ) hf hf')

end KernelPair

section

variable (D D' : BaseChange q)

/-- `n`-ambidexterity does not depend on choices. -/
theorem isNAmbidextrous_iff (n : ℤ) (f : SSet.Edge x y) :
    D.IsNAmbidextrous n f ↔ D'.IsNAmbidextrous n f :=
  ⟨isNAmbidextrous_of_isPullbackSquare _ (EdgeSquare.isPullbackSquare_const f),
    isNAmbidextrous_of_isPullbackSquare _ (EdgeSquare.isPullbackSquare_const f)⟩

/-- The canonical isomorphisms carry `μ_f` to `μ_f`. -/
theorem choice_mu {f : SSet.Edge x y} (hf : D.IsAmbidextrous f) (hf' : D'.IsAmbidextrous f) :
    D.mu f hf ≫ (choicePull D.toBaseChangeData D'.toBaseChangeData f).hom ▷ (D.adj f).push ≫
      (D'.adj f).pull ◁ (choicePush D.toBaseChangeData D'.toBaseChangeData f).hom = D'.mu f hf' :=
  (corresponds_mu _ (EdgeSquare.isPullbackSquare_const f) hf hf').unit_comp_flatIso (D.pullId y)
    (D.pullId x)

/-- **Integration does not depend on choices.** -/
theorem choice_integral {f : SSet.Edge x y} (hf : D.IsAmbidextrous f) (hf' : D'.IsAmbidextrous f)
    {T : QCat.{u}} {c d : T ⟶ fiberQCat q y} {u : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull}
    {u' : c ≫ (D'.adj f).pull ⟶ d ≫ (D'.adj f).pull}
    (hu : u ≫ d ◁ (choicePull D.toBaseChangeData D'.toBaseChangeData f).hom =
      c ◁ (choicePull D.toBaseChangeData D'.toBaseChangeData f).hom ≫ u') :
    (D.adj f).integral (D.mu f hf) u = (D'.adj f).integral (D'.mu f hf') u' :=
  integral_congr _ _ (choice_mu D D' hf hf') (choice_counit _ _ f) hu

end

end ComplementaryLemmas
