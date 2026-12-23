import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

namespace SSet.ExcisiveWidening.NReduced

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite

/-- Helper for the definition cited below: a product of final simplicial sets is final.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
noncomputable def isTerminal_tensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun Y ↦ lift (hA.from Y) (hB.from Y))
    fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- Helper for the definition cited below: a pullback of final simplicial sets is final.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
noncomputable def isTerminal_pullback {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z)
    (hA : IsTerminal A) (hB : IsTerminal B) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Y ↦ pullback.lift (hA.from Y) (hB.from Y) (hZ.hom_ext _ _))
    fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- Helper for the definition cited below: `(X^L)^K` is final when `X` is.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
noncomputable def isTerminal_ihom {X : SSet.{u}} (hX : IsTerminal X) (K L : SSet.{u}) :
    IsTerminal ((ihom K).obj ((ihom L).obj X)) :=
  (hX.isTerminalObj (ihom L)).isTerminalObj (ihom K)

/-- Helper for the definition cited below: mapping spaces of a final simplicial set are final.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
noncomputable def isTerminal_homSpace {X : SSet.{u}} (hX : IsTerminal X) (x y : X _⦋0⦌) :
    IsTerminal (homSpace X x y) := by
  unfold homSpace
  exact isTerminal_pullback _ _ (hX.isTerminalObj (ihom Δ[1])) stdSimplex.isTerminalObj₀
    (isTerminal_tensor hX hX)

/-- Helper for the definition cited below: the map from a final simplicial set to the point is a
trivial fibration.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
lemma trivialFibrations_toUnit {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) := ⟨⟨hY.from _, hY.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- Helper for the definition cited below: every vertex of a final simplicial set is final.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
lemma isHomTerminal_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomTerminal X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX w v)

/-- Every vertex of a final simplicial set is initial.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
lemma isHomInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomInitial X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX v w)

/-- A final simplicial set has at most one simplex in each degree.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
lemma subsingleton_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (m : SimplexCategory) :
    Subsingleton (X.obj (op m)) :=
  ⟨fun _ _ ↦ yonedaEquiv.symm.injective (hX.hom_ext _ _)⟩

/-- The cone space of a diagram in a final simplicial set is final.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
noncomputable def isTerminal_coneSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coneSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

/-- The cocone space of a diagram in a final simplicial set is final.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
noncomputable def isTerminal_coconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

/-- A subcomplex containing every simplex of a final simplicial set is final.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
noncomputable def isTerminal_toSSet {X : SSet.{u}} (hX : IsTerminal X) (A : X.Subcomplex)
    (hA : ∀ m σ, σ ∈ A.obj m) : IsTerminal (A : SSet.{u}) :=
  IsTerminal.ofUniqueHom (fun Y ↦ Subcomplex.lift (hX.from Y) fun m _ _ ↦ hA m _)
    fun _ _ ↦ by rw [← cancel_mono A.ι]; exact hX.hom_ext _ _

/-- In a final simplicial set, every poset diagram is a limit diagram.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
lemma isLimitOver_of_isTerminal {P : Type u} [Preorder P] {X : SSet.{u}} (hX : IsTerminal X)
    (q : nerve P ⟶ X) (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a) : IsLimitOver q A b hb := by
  let hC := isTerminal_coneSpace hX (nerveIncl A ≫ q)
  refine ⟨yonedaEquiv (hC.from Δ[0]), ?_, hX.hom_ext _ _, isHomTerminal_of_isTerminal hC _⟩
  exact (subsingleton_of_isTerminal hX ⦋0⦌).elim _ _

/-- Every map into a final simplicial set is `n`-excisive.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
lemma isNExcisive_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (n : ℕ) (F : C ⟶ D) :
    IsNExcisive n F :=
  fun _ _ ↦ isLimitOver_of_isTerminal hD _ _ _ _

/-- In a final simplicial set, every cocone exhibits a reflection into a property that every
vertex has.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
lemma isReflection_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (S : X _⦋0⦌ → Prop)
    (hS : ∀ v, S v) {x : X _⦋0⦌} (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) :
    IsReflection S c := by
  have hA : ∀ m σ, σ ∈ (fullSubcomplex (coconeSpace (yonedaEquiv.symm x))
      fun d ↦ S (coconeApex d)).obj m := fun _ _ _ ↦ hS _
  exact ⟨hA _ c, isHomInitial_of_isTerminal (isTerminal_toSSet (isTerminal_coconeSpace hX _) _ hA)
    _⟩

/-- A vertex of `X^{Δ¹}` over `(x, y)` gives an edge `x ⟶ y`.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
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

/-- A contractible mapping space has a vertex, hence an edge.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
lemma nonempty_edge_of_trivialFibrations {X : SSet.{u}} {x y : X _⦋0⦌}
    (h : trivialFibrations (toUnit (X.homSpace x y))) : Nonempty (Edge x y) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to (X.homSpace x y))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit Δ[0]) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact nonempty_edge_of_homSpace _ _ _ sq.lift

/-- No vertex of `N(ℕ)` is final, since a final `v` would receive an edge from `v + 1`,
that is `v + 1 ≤ v`.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
theorem not_isHomTerminal_nerveNat (v : (nerve ℕ) _⦋0⦌) : ¬ IsHomTerminal (nerve ℕ) v := by
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective v
  intro h
  obtain ⟨e⟩ := nonempty_edge_of_trivialFibrations (h (nerveEquiv.symm (k + 1)))
  have hle := leOfHom (nerve.homEquiv e)
  simp only [Equiv.apply_symm_apply] at hle
  omega

/-- Into a final simplicial set every functor of several variables is `n⃗`-excisive.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
theorem isExcisiveInEachVariable_of_isTerminal {ι : Type u} (C : ι → SSet.{u}) {D : SSet.{u}}
    (hD : IsTerminal D) (n : ι → ℕ) (F : ∏ᶜ C ⟶ D) : IsExcisiveInEachVariable C n F :=
  fun _ _ ↦ isNExcisive_of_isTerminal hD _ _

/-- Into a final simplicial set every functor of several variables is `n⃗`-reduced:
the one cocone under each one-variable functor is an `(n_i - 1)`-excisive approximation with
final apex.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
theorem isNReducedInEachVariable_of_isTerminal {ι : Type u} (C : ι → SSet.{u}) {D : SSet.{u}}
    (hD : IsTerminal D) (n : ι → ℕ+) (F : ∏ᶜ C ⟶ D) : IsNReducedInEachVariable C n F := by
  intro i x
  let hF : IsTerminal ((ihom (C i)).obj D) := hD.isTerminalObj (ihom (C i))
  let hc := isTerminal_coconeSpace hF (yonedaEquiv.symm (diagramVertex (sliceIncl C x i ≫ F)))
  exact ⟨yonedaEquiv (hc.from Δ[0]),
    isReflection_of_isTerminal hF _ (fun _ ↦ isNExcisive_of_isTerminal hD _ _) _,
    isHomTerminal_of_isTerminal hF _⟩

/-- The one variable of the probe: `C_* = N(ℕ)`, an ∞-category with finite colimits (not proved in
this file) and no final
object.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
abbrev natVariable : PUnit.{1} → SSet.{0} := fun _ ↦ nerve ℕ

/-- The functor of the probe: `F : N(ℕ) ⟶ Δ⁰`, in one variable.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
noncomputable abbrev toPoint : ∏ᶜ natVariable ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

/-- (1) The declarations hold at the probe: `F : N(ℕ) ⟶ Δ⁰` is `2`-reduced (in its one
variable, so `IsNReduced 2` of the slice), `2`-excisive and `2`-homogeneous.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
theorem isNHomogeneous_toPoint :
    IsNReducedInEachVariable natVariable (fun _ ↦ 2) toPoint ∧
      IsExcisiveInEachVariable natVariable (fun _ ↦ 2) toPoint ∧
        IsNHomogeneous natVariable (fun _ ↦ 2) toPoint :=
  ⟨isNReducedInEachVariable_of_isTerminal _ stdSimplex.isTerminalObj₀ _ _,
    isExcisiveInEachVariable_of_isTerminal _ stdSimplex.isTerminalObj₀ _ _,
    isNReducedInEachVariable_of_isTerminal _ stdSimplex.isTerminalObj₀ _ _,
    isExcisiveInEachVariable_of_isTerminal _ stdSimplex.isTerminalObj₀ _ _⟩

/-- (2) The source's hypothesis fails at the same instance: the variable `C_* = N(ℕ)` has no final
object. The product has a vertex, so the nonemptiness requirement is met.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-n-reduced-and-n-homogeneous-functor-of-several-variables. -/
theorem not_hasFinal_natVariable :
    (∀ i, ¬ ∃ v, IsHomTerminal (natVariable i) v) ∧ Nonempty ((∏ᶜ natVariable) _⦋0⦌) :=
  ⟨fun _ ⟨v, hv⟩ ↦ not_isHomTerminal_nerveNat v hv,
    ⟨(Pi.lift fun _ ↦ const (nerveEquiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ ∏ᶜ natVariable).app _
      (stdSimplex.obj₀Equiv.symm 0)⟩⟩

end SSet.ExcisiveWidening.NReduced
