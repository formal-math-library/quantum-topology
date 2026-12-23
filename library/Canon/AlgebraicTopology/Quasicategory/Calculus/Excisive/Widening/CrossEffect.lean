import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Mathlib.AlgebraicTopology.Quasicategory.Nerve


universe u

namespace SSet.ExcisiveWidening.CrossEffect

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

noncomputable def isTerminal_coconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

lemma isColimitOver_of_isTerminal {P : Type u} [Preorder P] {X : SSet.{u}} (hX : IsTerminal X)
    (q : nerve P ⟶ X) (A : Set P) (t : P) (ht : ∀ a ∈ A, a ≤ t) : IsColimitOver q A t ht := by
  let hC := isTerminal_coconeSpace hX (nerveIncl A ≫ q)
  refine ⟨yonedaEquiv (hC.from Δ[0]), ?_, hX.hom_ext _ _, isHomInitial_of_isTerminal hC _⟩
  exact (subsingleton_of_isTerminal hX ⦋0⦌).elim _ _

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

lemma homOfVertex_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) :
    homOfVertex (diagramVertex p) = p := by
  simp only [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _)]; simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  exact key _

noncomputable def joinPoint : JoinFunctor 0 (Δ[0] : SSet.{0}) where
  obj := snd _ _
  obj_empty := by simp only [lift_snd]
  isStronglyCocartesian _ _ := isColimitOver_of_isTerminal stdSimplex.isTerminalObj₀ _ _ _ _
  isFinal _ _ := isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _

noncomputable abbrev constZero : ((ihom (Δ[0] : SSet.{0})).obj (nerve ℕ)) _⦋0⦌ :=
  diagramVertex (const (nerveEquiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ nerve ℕ)

abbrev singletonZero :
    (nerve {U : ULift.{0} (Finset (Fin (0 + 1))) | U.down.Nonempty}) _⦋0⦌ :=
  nerveEquiv.symm ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩

theorem homOfVertex_precomp_point (J : JoinFunctor 0 (Δ[0] : SSet.{0})) (E : SSet.{0})
    (F : ((ihom (Δ[0] : SSet.{0})).obj E) _⦋0⦌)
    (S : (nerve {U : ULift.{0} (Finset (Fin (0 + 1))) | U.down.Nonempty}) _⦋0⦌) :
    homOfVertex ((J.precomp E).app _ (F, S)) = homOfVertex F := by
  have hV : yonedaEquiv.symm ((J.precomp E).app _ (F, S)) =
      yonedaEquiv.symm (F, S) ≫ J.precomp E := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    exact (Equiv.apply_symm_apply _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _).symm)
  have hy : yonedaEquiv.symm (F, S) ≫ fst _ _ = yonedaEquiv.symm F := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm
  unfold homOfVertex
  rw [hV, JoinFunctor.precomp, ← curry_natural_left, uncurry_curry, uncurry_eq]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, whiskerLeft_snd, lift_snd_assoc,
      hy]

theorem homOfVertex_iteratedPrecomp_one_constZero :
    homOfVertex ((joinPoint.iteratedPrecomp (nerve ℕ) 1).app _ (constZero, singletonZero)) =
      (const (nerveEquiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ nerve ℕ) := by
  have h1 : joinPoint.iteratedPrecomp (nerve ℕ) 1 = joinPoint.precomp (nerve ℕ) := by
    simp only [JoinFunctor.iteratedPrecomp]
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [h1]
  exact (homOfVertex_precomp_point _ _ _ _).trans (homOfVertex_diagramVertex _)

theorem not_reduced_constZero :
    ¬ PreservesTerminalVertices (homOfVertex constZero) ∧
      ¬ PreservesTerminalVertices (homOfVertex
        ((joinPoint.iteratedPrecomp (nerve ℕ) 1).app _ (constZero, singletonZero))) := by
  have key : ¬ PreservesTerminalVertices
      (const (nerveEquiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ nerve ℕ) := fun h ↦
    not_isHomTerminal_nerveNat _ (h (stdSimplex.obj₀Equiv.symm 0)
      (isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _))
  rw [homOfVertex_iteratedPrecomp_one_constZero, homOfVertex_diagramVertex]
  exact ⟨key, key⟩

end SSet.ExcisiveWidening.CrossEffect
