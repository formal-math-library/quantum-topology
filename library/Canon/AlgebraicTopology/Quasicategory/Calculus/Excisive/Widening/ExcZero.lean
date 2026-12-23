import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

namespace SSet.ExcisiveWidening.ExcZero

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite

/-- Auxiliary lemma for the definition below: a product of final simplicial sets is final.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
noncomputable def isTerminal_tensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun Y ↦ lift (hA.from Y) (hB.from Y))
    fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- Auxiliary lemma for the definition below: a pullback of final simplicial sets is final.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
noncomputable def isTerminal_pullback {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z)
    (hA : IsTerminal A) (hB : IsTerminal B) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Y ↦ pullback.lift (hA.from Y) (hB.from Y) (hZ.hom_ext _ _))
    fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- Auxiliary lemma for the definition below: `(X^L)^K` is final when `X` is.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
noncomputable def isTerminal_ihom {X : SSet.{u}} (hX : IsTerminal X) (K L : SSet.{u}) :
    IsTerminal ((ihom K).obj ((ihom L).obj X)) :=
  (hX.isTerminalObj (ihom L)).isTerminalObj (ihom K)

/-- Mapping spaces of a final simplicial set are final.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
noncomputable def isTerminal_homSpace {X : SSet.{u}} (hX : IsTerminal X) (x y : X _⦋0⦌) :
    IsTerminal (homSpace X x y) := by
  unfold homSpace
  exact isTerminal_pullback _ _ (hX.isTerminalObj (ihom Δ[1])) stdSimplex.isTerminalObj₀
    (isTerminal_tensor hX hX)

/-- The map from a final simplicial set to the point is a trivial fibration.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
lemma trivialFibrations_toUnit {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) := ⟨⟨hY.from _, hY.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- Every vertex of a final simplicial set is final.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
lemma isHomTerminal_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomTerminal X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX w v)

/-- A final simplicial set has at most one simplex in each degree.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
lemma subsingleton_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (m : SimplexCategory) :
    Subsingleton (X.obj (op m)) :=
  ⟨fun _ _ ↦ yonedaEquiv.symm.injective (hX.hom_ext _ _)⟩

/-- The cone space of a diagram in a final simplicial set is final.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
noncomputable def isTerminal_coneSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coneSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

/-- In a final simplicial set every poset diagram is a limit diagram.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
lemma isLimitOver_of_isTerminal {P : Type u} [Preorder P] {X : SSet.{u}} (hX : IsTerminal X)
    (q : nerve P ⟶ X) (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a) : IsLimitOver q A b hb := by
  let hC := isTerminal_coneSpace hX (nerveIncl A ≫ q)
  refine ⟨yonedaEquiv (hC.from Δ[0]), ?_, hX.hom_ext _ _, isHomTerminal_of_isTerminal hC _⟩
  exact (subsingleton_of_isTerminal hX ⦋0⦌).elim _ _

/-- Every map into a final simplicial set is `n`-excisive.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
lemma isNExcisive_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (n : ℕ) (F : C ⟶ D) :
    IsNExcisive n F :=
  fun _ _ ↦ isLimitOver_of_isTerminal hD _ _ _ _

/-- A vertex of `X^{Δ¹}` over `(x, y)` gives an edge `x ⟶ y`.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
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

/-- Helper for the definition cited below: a contractible mapping space has a vertex, hence an
edge.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
lemma nonempty_edge_of_trivialFibrations {X : SSet.{u}} {x y : X _⦋0⦌}
    (h : trivialFibrations (toUnit (X.homSpace x y))) : Nonempty (Edge x y) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to (X.homSpace x y))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit Δ[0]) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact nonempty_edge_of_homSpace _ _ _ sq.lift

/-- Helper for the definition cited below: no vertex of `N(ℕ)` is final, since a final `v` would
receive an edge from `v + 1`, that is `v + 1 ≤ v`.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
theorem not_isHomTerminal_nerveNat (v : (nerve ℕ) _⦋0⦌) : ¬ IsHomTerminal (nerve ℕ) v := by
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective v
  intro h
  obtain ⟨e⟩ := nonempty_edge_of_trivialFibrations (h (nerveEquiv.symm (k + 1)))
  have hle := leOfHom (nerve.homEquiv e)
  simp only [Equiv.apply_symm_apply] at hle
  omega

/-- (1) The declaration holds at the probe: `Exc⁰(N(ℕ), Δ⁰)` is all of `Fun(N(ℕ), Δ⁰)`: every
functor `N(ℕ) ⟶ Δ⁰` is excisive and carries initial vertices to final ones.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
theorem excZero_nerveNat_point : excZero (nerve ℕ) Δ[0] = ⊤ :=
  le_antisymm le_top fun _ _ _ _ ↦
    ⟨isNExcisive_of_isTerminal stdSimplex.isTerminalObj₀ _ _,
      fun _ _ ↦ isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _⟩

/-- (2) The source's hypothesis fails at the same instance: `C = N(ℕ)` has no final object. It
is not empty.
See more: Lurie, Higher Algebra, Lemma 1.4.2.19, unnumbered definition within statement.
Catalogue: qt-def-exc0-c-d-excisive-functors-killing-the-initial-object. -/
theorem not_hasFinal_nerveNat :
    (¬ ∃ v, IsHomTerminal (nerve ℕ) v) ∧ Nonempty ((nerve ℕ) _⦋0⦌) :=
  ⟨fun ⟨v, hv⟩ ↦ not_isHomTerminal_nerveNat v hv, ⟨nerveEquiv.symm 0⟩⟩

end SSet.ExcisiveWidening.ExcZero
