import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Generalized
import Canon.AlgebraicTopology.Quasicategory.Operad.TensK
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.SegalObject
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Sanity
import Mathlib.CategoryTheory.Grothendieck
import Canon.QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra

section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SimplexCategory

namespace SSet.GeneralizedSanity

/-- The inert edge `[1] → [0]` of `N(Δᵒᵖ)` (the opposite of `δ⁰ : [0] → [1]`). -/
noncomputable def inertEdge : deltaOpNerve.{0} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (0 : Fin 2)).op)

/-- The edge `[0] → [1]` of `N(Δᵒᵖ)` over the degeneracy `σ⁰ : [1] → [0]`. -/
noncomputable def degEdge : deltaOpNerve.{0} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.σ (0 : Fin 1)).op)

theorem inertEdge_isInert : IsInertDeltaOpEdge inertEdge :=
  ⟨1, by decide, by ext j; fin_cases j; rfl⟩

/-- Every edge is coCartesian for an isomorphism. -/
theorem isCocartesianEdge_of_isIso {X Y : SSet.{0}} (p : X ⟶ Y) [IsIso p] (e : X _⦋1⦌) :
    IsCocartesianEdge p e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ ≫ inv p, fac_left := by rw [← Category.assoc, ← sq.w]; simp }⟩⟩

theorem innerFibrations_of_isIso {X Y : SSet.{0}} (p : X ⟶ Y) [IsIso p] : innerFibrations p :=
  fun _ _ _ _ => inferInstance

/-- `C[f] ∘ C[g] = 𝟙` whenever `f ≫ g = 𝟙`. -/
theorem rigidification_map_comp_eq_id {X Y : SSet.{0}} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : f ≫ g = 𝟙 X) (R : Rigidification X) (S : Rigidification Y) :
    (Rigidification.map f R S).comp SSet.{0} (Rigidification.map g S R) =
      EnrichedFunctor.id SSet.{0} R.carrier :=
  (R.uniq R.unit _ fun n σ => by
    change EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.comp SSet.{0} (R.unit.app n σ)
      (R.desc (f ≫ S.unit))) (Rigidification.map g S R) = _
    rw [R.fac]
    refine (S.fac _ n (f.app n σ)).trans ?_
    change R.unit.app n ((f ≫ g).app n σ) = _
    rw [h]; rfl).trans
  (R.uniq R.unit _ fun _ _ => rfl).symm

/-- Isomorphisms are categorical equivalences. -/
theorem isWeakCategoricalEquivalence_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    IsWeakCategoricalEquivalence f :=
  DwyerKanSanity.isDwyerKanEquivalence_of_inverse _ (Rigidification.map (inv f) _ _)
    (rigidification_map_comp_eq_id (IsIso.hom_inv_id f) _ _)
    (rigidification_map_comp_eq_id (IsIso.inv_hom_id f) _ _)

/-- Isomorphisms are coCartesian fibrations. -/
theorem isCocartesianFibration_of_isIso {X Y : SSet.{0}} (p : X ⟶ Y) [IsIso p] :
    IsCocartesianFibration p :=
  ⟨innerFibrations_of_isIso _, fun x g hg => ⟨(inv p).app _ g, by
    have h1 : X.δ 1 ((inv p).app _ g) = (inv p).app _ (Y.δ 1 g) :=
      (NatTrans.naturality_apply (inv p) (SimplexCategory.δ 1).op g).symm
    rw [h1, hg]
    change (p ≫ inv p).app _ x = x
    simp, by change (inv p ≫ p).app _ g = g; simp, isCocartesianEdge_of_isIso _ _⟩⟩

/-- The vertices `0 ≠ 1` of `Δ[1]`. -/
theorem stdSimplex_vertex_zero_ne_one :
    (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≠
      stdSimplex.obj₀Equiv.symm 1 :=
  fun h => absurd (stdSimplex.obj₀Equiv.symm.injective h) (by decide)

/-- `{a} × B → B` is an isomorphism (as `A × B ⊇ {a} × B`). -/
theorem isIso_pullback_fst_comp_snd {A B : SSet.{0}} (a : A _⦋0⦌) (f : A ⊗ B ⟶ A)
    (hf : f = fst A B) (s : A ⊗ B ⟶ B) (hs : s = snd A B) :
    IsIso (pullback.fst f (const (X := Δ[0]) a) ≫ s) := by
  subst hf hs
  refine ⟨⟨pullback.lift (lift (const a) (𝟙 B)) (stdSimplex.isTerminalObj₀.from _)
    (by simp [comp_const]), ?_, by erw [pullback.lift_fst_assoc, lift_snd]⟩⟩
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, lift_fst, comp_const,
        Category.id_comp, pullback.condition, comp_const]
    · erw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, lift_snd, Category.comp_id]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Isomorphisms over `N(Δᵒᵖ)` are generalized non-symmetric ∞-operads. -/
theorem isGeneralizedNonSymmetricOperad_of_isIso {M : SSet.{0}} (q : M ⟶ deltaOpNerve.{0})
    [IsIso q] : IsGeneralizedNonSymmetricOperad q := by
  refine ⟨innerFibrations_of_isIso _, fun x g _ hg => ⟨(inv q).app _ g, ?_, ?_,
      isCocartesianEdge_of_isIso _ _⟩,
    fun n d hd _ => ⟨elementaryConeNerve n ≫ inv q, ?_, by simp,
      fun _ => isCocartesianEdge_of_isIso _ _⟩,
    fun _ _ _ _ _ _ τ _ h => ⟨τ ≫ inv q, ?_, by simp⟩⟩
  · have h1 : M.δ 1 ((inv q).app _ g) = (inv q).app _ (deltaOpNerve.δ 1 g) :=
      (NatTrans.naturality_apply (inv q) (SimplexCategory.δ 1).op g).symm
    rw [h1, hg]
    change (q ≫ inv q).app _ x = x
    simp
  · change (inv q ≫ q).app _ g = g; simp
  · rw [← Category.assoc, ← hd]; simp
  · rw [← Category.assoc, h]; simp

/-- `Δ[0]` is a quasi-category. -/
theorem quasicategory_point : Quasicategory (Δ[0] : SSet.{0}) where
  hornFilling' _ _ _ _ _ :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- `Δ[0]` has one simplex in each degree. -/
theorem subsingleton_point (k : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{0}).obj k) :=
  ⟨fun _ _ => yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- `G_{[0]/}` has only objects over `[0]`: no inert map `[1] → [0]` of `Δ` exists. -/
theorem elementaryUnder_zero_len (x : SimplexCategory.ElementaryUnder 0) :
    x.right.obj.obj.unop.len = 0 := by
  obtain ⟨c, hc⟩ := x.hom.property
  have h2 := (x.hom.hom.unop.toOrderHom (Fin.last _)).isLt
  change _ < 0 + 1 at h2
  have h3 : c + x.right.obj.obj.unop.len < 0 + 1 := lt_of_eq_of_lt (hc (Fin.last _)).symm h2
  omega

/-- `G_{[1]/}` contains the identity of `[1]`. -/
theorem exists_elementaryUnder_one :
    ∃ x : SimplexCategory.ElementaryUnder 1, x.right.obj.obj.unop.len = 1 :=
  ⟨StructuredArrow.mk (Y := ⟨⟨op ⦋1⦌⟩, le_rfl⟩) (𝟙 _), rfl⟩

/-- `N(Δᵒᵖ) → N(Δᵒᵖ)` is a generalized non-symmetric ∞-operad (the terminal one). -/
theorem isGeneralizedNonSymmetricOperad_id :
    IsGeneralizedNonSymmetricOperad (𝟙 deltaOpNerve.{0}) :=
  ⟨innerFibrations_of_isIso _, fun _ g _ hg => ⟨g, by simpa using hg, by simp,
      isCocartesianEdge_of_isIso _ _⟩,
    fun n _ hd _ => ⟨elementaryConeNerve n, by simpa using hd.symm, by simp,
      fun _ => isCocartesianEdge_of_isIso _ _⟩,
    fun _ _ _ _ _ _ τ _ h => ⟨τ, by simpa using h, by simp⟩⟩

/-- `N(Δᵒᵖ)` is a double ∞-category. -/
theorem isDoubleInfinityCategory_id : IsDoubleInfinityCategory (𝟙 deltaOpNerve.{0}) :=
  ⟨isGeneralizedNonSymmetricOperad_id, innerFibrations_of_isIso _,
    fun _ g hg => ⟨g, by simpa using hg, by simp, isCocartesianEdge_of_isIso _ _⟩⟩

/-- A single object over `[1]` is not a generalized operad: its inert edge to `[0]` has no lift. -/
theorem not_isGeneralizedNonSymmetricOperad_const :
    ¬ IsGeneralizedNonSymmetricOperad (const (deltaOpVertex 1) : Δ[0] ⟶ deltaOpNerve.{0}) := by
  rintro ⟨-, h, -⟩
  obtain ⟨e, -, he, -⟩ := h (stdSimplex.obj₀Equiv.symm 0) inertEdge inertEdge_isInert
    (congrArg ULift.up (ComposableArrows.ext₀ rfl))
  have := congrArg (fun a : deltaOpNerve.{0} _⦋1⦌ => (a.down.obj 1).unop.len) he
  change (1 : ℕ) = 0 at this
  exact one_ne_zero this

/-- The identity is a morphism of generalized operads. -/
theorem isGeneralizedOperadMap_id {M : SSet.{0}} (π : M ⟶ deltaOpNerve.{0}) :
    IsGeneralizedOperadMap π π (𝟙 M) :=
  ⟨by simp, fun _ he => he.2⟩

/-- A map not over `Δᵒᵖ` (the point over `[0]` sent to `[1]`) is not a morphism. -/
theorem not_isGeneralizedOperadMap_const :
    ¬ IsGeneralizedOperadMap (const (deltaOpVertex 0) : Δ[0] ⟶ deltaOpNerve.{0}) (𝟙 _)
      (const (deltaOpVertex 1)) := by
  rintro ⟨h, -⟩
  have := congrArg (fun f : Δ[0] ⟶ deltaOpNerve.{0} =>
    ((f.app _ (stdSimplex.obj₀Equiv.symm 0)).down.obj 0).unop.len) h
  change (1 : ℕ) = 0 at this
  exact one_ne_zero this

/-- The edge over `δ¹ : [1] → [2]` (endpoint preserving) is active. -/
theorem isPlanarActiveEdge_delta_one :
    IsPlanarActiveEdge (𝟙 deltaOpNerve.{0})
      (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (1 : Fin 3)).op)) := by
  change SimplexCategory.IsActive (SimplexCategory.δ (1 : Fin 3))
  exact ⟨by decide, by decide⟩

/-- The edge over `δ² : [1] → [2]` (missing the last vertex) is not active. -/
theorem not_isPlanarActiveEdge_delta_two :
    ¬ IsPlanarActiveEdge (𝟙 deltaOpNerve.{0})
      (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (2 : Fin 3)).op)) := by
  change ¬ SimplexCategory.IsActive (SimplexCategory.δ (2 : Fin 3))
  exact fun h => absurd h.2 (by decide)

/-- The identity of `N(Δᵒᵖ)` is a fibration of generalized operads. -/
theorem isGeneralizedOperadFibration_id :
    IsGeneralizedOperadFibration (𝟙 deltaOpNerve.{0}) (𝟙 _) (𝟙 _) :=
  ⟨isGeneralizedOperadMap_id _, fun _ _ _ _ => inferInstance⟩

/-- The identity of `N(Δᵒᵖ)` is a coCartesian fibration of generalized operads. -/
theorem isGeneralizedOperadCocartesianFibration_id :
    IsGeneralizedOperadCocartesianFibration (𝟙 deltaOpNerve.{0}) (𝟙 _) (𝟙 _) :=
  ⟨isGeneralizedOperadMap_id _, isDoubleInfinityCategory_id.2⟩

/-- A map not over `Δᵒᵖ` is not a fibration of generalized operads. -/
theorem not_isGeneralizedOperadFibration_const :
    ¬ IsGeneralizedOperadFibration (const (deltaOpVertex 0) : Δ[0] ⟶ deltaOpNerve.{0}) (𝟙 _)
      (const (deltaOpVertex 1)) :=
  fun h => not_isGeneralizedOperadMap_const h.1

/-- Every edge of `M_triv` lies over an inert map. -/
theorem trivialGeneralizedOperadProj_inert {M : SSet.{0}} (π : M ⟶ deltaOpNerve.{0})
    (e : (trivialGeneralizedOperad π) _⦋1⦌) :
    inert ((trivialGeneralizedOperadProj π).app _ e).down.hom.unop :=
  ((pullback.snd π inertDeltaOpInclusion).app _ e).down.hom.property

/-- `τ_M : M_triv → M` lies over `Δᵒᵖ`. -/
theorem trivialGeneralizedOperad_over {M : SSet.{0}} (π : M ⟶ deltaOpNerve.{0}) :
    pullback.fst _ _ ≫ π = trivialGeneralizedOperadProj π :=
  pullback.condition

/-- `σ⁰ : [1] → [0]` is not inert. -/
theorem not_inert_sigma_zero : ¬ inert (SimplexCategory.σ (0 : Fin 1)) := by
  rintro ⟨c, hc⟩
  have h1 : ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 1 : ℕ) = c + 1 := hc 1
  have h2 : ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 1 : ℕ) < 1 :=
    ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 1).isLt
  omega

/-- For `π = 𝟙 N(Δᵒᵖ)`, `τ_M` sends no edge of `M_triv` to the degeneracy edge
`[0] → [1]`. -/
theorem trivialGeneralizedOperadι_ne_degEdge
    (e : (trivialGeneralizedOperad (𝟙 deltaOpNerve.{0})) _⦋1⦌) :
    (trivialGeneralizedOperadι (𝟙 deltaOpNerve.{0})).app _ e ≠ degEdge := by
  intro h
  have hi := trivialGeneralizedOperadProj_inert (𝟙 deltaOpNerve.{0}) e
  have hc : (trivialGeneralizedOperadProj (𝟙 deltaOpNerve.{0})).app _ e =
      (trivialGeneralizedOperadι (𝟙 deltaOpNerve.{0})).app _ e := by
    rw [← trivialGeneralizedOperad_over]; rfl
  rw [hc, h] at hi
  exact not_inert_sigma_zero hi

/-- A point over `[1]` is not a `Δ⁰`-family: no inert lift to `[0]` in its fibre. -/
theorem not_isGeneralizedOperadFamily_const :
    ¬ IsGeneralizedOperadFamily
      (lift (const (deltaOpVertex 1)) (𝟙 Δ[0]) : Δ[0] ⟶ deltaOpNerve.{0} ⊗ Δ[0]) := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨e, -, he, -⟩ := h (stdSimplex.obj₀Equiv.symm 0) inertEdge inertEdge_isInert
    (by rw [lift_fst]; exact congrArg ULift.up (ComposableArrows.ext₀ rfl))
  rw [lift_fst] at he
  have := congrArg (fun a : deltaOpNerve.{0} _⦋1⦌ => (a.down.obj 1).unop.len) he
  change (1 : ℕ) = 0 at this
  exact one_ne_zero this

/-- `N(Δᵒᵖ) ≅ N(Δᵒᵖ) × Δ⁰` is a `Δ⁰`-family of generalized non-symmetric
∞-operads. -/
theorem isGeneralizedOperadFamily_point :
    IsGeneralizedOperadFamily
      (lift (𝟙 deltaOpNerve.{0}) (const (stdSimplex.obj₀Equiv.symm 0)) :
        deltaOpNerve.{0} ⟶ deltaOpNerve.{0} ⊗ Δ[0]) := by
  have : IsIso (lift (𝟙 deltaOpNerve.{0}) (const (stdSimplex.obj₀Equiv.symm 0)) :
      deltaOpNerve.{0} ⟶ deltaOpNerve.{0} ⊗ Δ[0]) := ⟨⟨fst _ _, by simp, by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have hc : ∀ y : (Δ[0] : SSet.{0}) _⦋0⦌, IsIso (const (X := Δ[0]) y) := fun y => by
    rw [show const (X := Δ[0]) y = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
    infer_instance
  refine ⟨quasicategory_point, fun _ _ _ _ => inferInstance, fun x g _ hg =>
    ⟨g, ?_, ?_, (subsingleton_point _).elim _ _, isCocartesianEdge_of_isIso _ _⟩,
    fun _ _ _ _ _ _ _ τ _ h => ⟨τ ≫ inv _, ?_, by rw [Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]⟩, fun y => ?_⟩
  · simpa using hg
  · simp
  · rw [← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · have := hc y
    rw [lift_fst]
    exact isGeneralizedNonSymmetricOperad_of_isIso _

/-- For an isomorphism every cone is a discrete relative limit. -/
theorem isDiscreteRelativeLimit_of_isIso {X Y : SSet.{0}} (p : X ⟶ Y) [IsIso p] (x : X _⦋0⦌)
    {n : ℕ} (e : Fin n → X _⦋1⦌) : IsDiscreteRelativeLimit p x e := by
  intro k ω₀ σ τ₀ τ _ _ _ h0 hτ hδ
  refine ⟨τ₀ ≫ inv p, ?_, by simp, fun i => ⟨τ i ≫ inv p, ?_, by simp, ?_⟩⟩
  · rw [← Category.assoc, h0]; simp
  · rw [← Category.assoc, hτ i]; simp
  · rw [← Category.assoc, hδ i]

/-- Isomorphisms over `N(Δᵒᵖ)` are non-symmetric (planar) ∞-operads. -/
theorem isPlanarInfinityOperad_of_isIso {O : SSet.{0}} (q : O ⟶ deltaOpNerve.{0}) [IsIso q] :
    IsPlanarInfinityOperad q := by
  refine ⟨innerFibrations_of_isIso _, fun x g _ hg => ⟨(inv q).app _ g, ?_, ?_,
      isCocartesianEdge_of_isIso _ _⟩,
    fun _ x e _ _ => isDiscreteRelativeLimit_of_isIso q x e, fun n c hc =>
    ⟨(inv q).app _ (deltaOpVertex n), fun i => (inv q).app _ (deltaOpRho n i), ?_,
      fun i => ⟨?_, ?_, ?_, isCocartesianEdge_of_isIso _ _⟩⟩⟩
  · have h1 : O.δ 1 ((inv q).app _ g) = (inv q).app _ (deltaOpNerve.δ 1 g) :=
      (NatTrans.naturality_apply (inv q) (SimplexCategory.δ 1).op g).symm
    rw [h1, hg]
    change (q ≫ inv q).app _ x = x
    simp
  · change (inv q ≫ q).app _ g = g; simp
  · change (inv q ≫ q).app _ _ = _; simp
  · have h1 : O.δ 1 ((inv q).app _ (deltaOpRho n i)) =
        (inv q).app _ (deltaOpNerve.δ 1 (deltaOpRho n i)) :=
      (NatTrans.naturality_apply (inv q) (SimplexCategory.δ 1).op _).symm
    rw [h1]
    congr 1
    exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  · have h1 : O.δ 0 ((inv q).app _ (deltaOpRho n i)) =
        (inv q).app _ (deltaOpNerve.δ 0 (deltaOpRho n i)) :=
      (NatTrans.naturality_apply (inv q) (SimplexCategory.δ 0).op _).symm
    have h2 : deltaOpNerve.δ 0 (deltaOpRho n i) = q.app _ (c i) := by
      rw [hc i]; exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
    rw [h1, h2]
    change (q ≫ inv q).app _ (c i) = c i
    simp
  · change (inv q ≫ q).app _ _ = _; simp

/-- `N(Δᵒᵖ) ≅ N(Δᵒᵖ) × Δ⁰` is a `Δ⁰`-family of non-symmetric ∞-operads. -/
theorem isNonSymmetricOperadFamily_point :
    IsNonSymmetricOperadFamily
      (lift (𝟙 deltaOpNerve.{0}) (const (stdSimplex.obj₀Equiv.symm 0)) :
        deltaOpNerve.{0} ⟶ deltaOpNerve.{0} ⊗ Δ[0]) := by
  have : IsIso (lift (𝟙 deltaOpNerve.{0}) (const (stdSimplex.obj₀Equiv.symm 0)) :
      deltaOpNerve.{0} ⟶ deltaOpNerve.{0} ⊗ Δ[0]) := ⟨⟨fst _ _, by simp, by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have hc : ∀ y : (Δ[0] : SSet.{0}) _⦋0⦌, IsIso (const (X := Δ[0]) y) := fun y => by
    rw [show const (X := Δ[0]) y = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
    infer_instance
  refine ⟨quasicategory_point, fun _ _ _ _ => inferInstance, fun x g _ hg =>
    ⟨g, ?_, ?_, (subsingleton_point _).elim _ _, isCocartesianEdge_of_isIso _ _⟩,
    fun _ x e _ _ => isDiscreteRelativeLimit_of_isIso _ x e, fun y => ?_⟩
  · simpa using hg
  · simp
  · have := hc y
    rw [lift_fst]
    exact isPlanarInfinityOperad_of_isIso _

/-- The inner horn `Λ[2, 1]` is not a quasi-category: the identity of `Λ[2, 1]` would extend
to `Δ[2]`, and the image of the top simplex would have all three vertices. -/
theorem not_quasicategory_horn_two_one : ¬ (Λ[2, 1] : SSet.{0}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{0}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{0}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The identity of `N(Δᵒᵖ) × Λ[2, 1]` is not a `Λ[2, 1]`-family of non-symmetric ∞-operads:
its base `Λ[2, 1]` is not an ∞-category (every other clause holds for an isomorphism). -/
theorem not_isNonSymmetricOperadFamily_horn :
    ¬ IsNonSymmetricOperadFamily (𝟙 (deltaOpNerve.{0} ⊗ (Λ[2, 1] : SSet.{0}))) :=
  fun h => not_quasicategory_horn_two_one h.1

/-- `M_{[0]} → Δ¹` is an isomorphism for the identity correspondence. -/
theorem isIso_correspondenceZeroFibre_id :
    IsIso (correspondenceZeroFibre (𝟙 (deltaOpNerve.{0} ⊗ Δ[1]))) :=
  isIso_pullback_fst_comp_snd _ _ (Category.id_comp _) _ (Category.id_comp _)

/-- `Δ¹` is a quasi-category (it is the nerve of `[1]`). -/
theorem quasicategory_stdSimplex_one : (Δ[1] : SSet.{0}).Quasicategory where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (stdSimplex.isoNerve.{0} 1).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve.{0} 1).inv, by
      rw [← Category.assoc, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

/-- `A × {b} → A` is an isomorphism (as `A × B ⊇ A × {b}`). -/
theorem isIso_pullback_fst_comp_fst {A B : SSet.{0}} (b : B _⦋0⦌) (f : A ⊗ B ⟶ B)
    (hf : f = snd A B) (s : A ⊗ B ⟶ A) (hs : s = fst A B) :
    IsIso (pullback.fst f (const (X := Δ[0]) b) ≫ s) := by
  subst hf hs
  refine ⟨⟨pullback.lift (lift (𝟙 A) (const b)) (stdSimplex.isTerminalObj₀.from _)
    (by simp [comp_const]), ?_, by erw [pullback.lift_fst_assoc, lift_fst]⟩⟩
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, lift_fst, Category.comp_id]
    · erw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, lift_snd, comp_const,
        Category.id_comp, pullback.condition, comp_const]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The identity of `N(Δᵒᵖ) × Δ¹` is a correspondence of generalized non-symmetric ∞-operads
(from `N(Δᵒᵖ)` to itself). -/
theorem isGeneralizedOperadCorrespondence_id :
    IsGeneralizedOperadCorrespondence (𝟙 (deltaOpNerve.{0} ⊗ Δ[1])) := by
  refine ⟨quasicategory_stdSimplex_one, fun _ _ _ _ => inferInstance, fun x g _ hg =>
    ⟨(g, (Δ[1] : SSet.{0}).σ 0 x.2), ?_, rfl, rfl, isCocartesianEdge_of_isIso _ _⟩,
    fun _ _ _ _ _ _ _ τ _ h => ⟨τ, by simpa using h, by simp⟩, fun y => ?_⟩
  · refine Prod.ext ?_ ?_
    · exact hg
    · exact (Δ[1] : SSet.{0}).δ_comp_σ_succ_apply 0 x.2
  · have := isIso_pullback_fst_comp_fst y (𝟙 (deltaOpNerve.{0} ⊗ Δ[1]) ≫ snd _ _)
      (Category.id_comp _) (𝟙 (deltaOpNerve.{0} ⊗ Δ[1]) ≫ fst _ _) (Category.id_comp _)
    exact isGeneralizedNonSymmetricOperad_of_isIso _

/-- A correspondence whose restriction `M_{[0]} → Δ¹` is an isomorphism is constant
over `[0]`. -/
theorem isConstantOverZero_of_isIso {O : SSet.{0}} (π : O ⟶ deltaOpNerve.{0} ⊗ Δ[1])
    (hπ : IsGeneralizedOperadCorrespondence π)
    [IsIso (correspondenceZeroFibre π)] : IsConstantOverZero π := by
  set p := correspondenceZeroFibre π
  let v₀ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let F : fiber p v₀ ⟶ fiber p v₁ :=
    pullback.lift (pullback.snd p (const v₀) ≫ const v₁ ≫ inv p) (pullback.snd _ _)
      (by simp [comp_const])
  have hF : F = pullback.snd _ _ ≫ inv (pullback.snd p (const v₁)) := by
    rw [← cancel_mono (pullback.snd p (const v₁))]
    erw [pullback.lift_snd, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨hπ, isCocartesianFibration_of_isIso p, F, snd _ _ ≫ inv p, ⟨?_, ?_, by simp, fun _ =>
    isCocartesianEdge_of_isIso _ _⟩, ?_⟩
  · rw [← cancel_mono p, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      lift_snd]
    erw [pullback.condition, comp_const]
  · rw [← cancel_mono p, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, lift_snd]
    erw [pullback.condition, comp_const]
  · rw [hF]; exact isWeakCategoricalEquivalence_of_isIso _

/-- The identity of `N(Δᵒᵖ) × Δ¹` is constant over `[0]` (its fibres over `0` and `1`
are points; the transport is over the edge `0 → 1`). -/
theorem isConstantOverZero_id : IsConstantOverZero (𝟙 (deltaOpNerve.{0} ⊗ Δ[1])) :=
  have := isIso_correspondenceZeroFibre_id
  isConstantOverZero_of_isIso _ isGeneralizedOperadCorrespondence_id

/-- The point over `([0], 1)` of `N(Δᵒᵖ) × Δ¹`. -/
noncomputable abbrev pointOverOne : Δ[0] ⟶ deltaOpNerve.{0} ⊗ Δ[1] :=
  lift (const (deltaOpVertex 0)) (const (stdSimplex.obj₀Equiv.symm 1))

theorem correspondenceZeroFibre_pointOverOne :
    correspondenceZeroFibre pointOverOne = const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [correspondenceZeroFibre, lift_snd, comp_const]

/-- The fibre over `0` of `M_{[0]} → Δ¹` for the point over `([0], 1)` has no simplices. -/
theorem isEmpty_fiber_pointOverOne (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((fiber (correspondenceZeroFibre pointOverOne)
      (stdSimplex.obj₀Equiv.symm 0)).obj n) := by
  refine ⟨fun a => stdSimplex_vertex_zero_ne_one ?_⟩
  let t : Δ[0] ⟶ fiber (correspondenceZeroFibre pointOverOne) (stdSimplex.obj₀Equiv.symm 0) :=
    yonedaEquiv.symm ((fiber (correspondenceZeroFibre pointOverOne)
      (stdSimplex.obj₀Equiv.symm 0)).map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)
  have h2 : ∀ f : Δ[0] ⟶
      pullback (pointOverOne ≫ fst _ _) (const (X := Δ[0]) (deltaOpVertex 0)),
      f ≫ correspondenceZeroFibre pointOverOne = const (stdSimplex.obj₀Equiv.symm 1) :=
    fun f => by rw [correspondenceZeroFibre_pointOverOne, comp_const]
  have h := t ≫= pullback.condition
  rw [← Category.assoc, h2] at h
  erw [comp_const] at h
  have := congrArg yonedaEquiv h
  rw [yonedaEquiv_const, yonedaEquiv_const] at this
  exact this.symm

/-- The fibre over `1` of `M_{[0]} → Δ¹` for the point over `([0], 1)` is a point. -/
theorem isIso_fiber_pointOverOne_snd :
    IsIso (pullback.snd (correspondenceZeroFibre pointOverOne)
      (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))) := by
  have hP : ∀ {Z : SSet.{0}} (f g : Z ⟶ pullback (pointOverOne ≫ fst _ _)
      (const (X := Δ[0]) (deltaOpVertex 0))), f = g := fun f g =>
    pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨⟨pullback.lift (pullback.lift (𝟙 _) (𝟙 _) (by simp))
    (𝟙 _) ?_, pullback.hom_ext (hP _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _),
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  erw [correspondenceZeroFibre_pointOverOne, comp_const]

/-- The point over `([0], 1)` is not constant over `[0]`: its fibre over `0` is empty and its fibre
over `1` is a point, and `∅ → Δ⁰` is not a categorical equivalence. -/
theorem not_isConstantOverZero_pointOverOne : ¬ IsConstantOverZero pointOverOne := by
  rintro ⟨-, -, F, -, -, hF⟩
  have e₀ : fiber (correspondenceZeroFibre pointOverOne) (stdSimplex.obj₀Equiv.symm 0) ≅
      DwyerKanSanity.emptySSet :=
    NatIso.ofComponents (fun n =>
      have := isEmpty_fiber_pointOverOne n
      have : IsEmpty (DwyerKanSanity.emptySSet.obj n) := inferInstanceAs (IsEmpty PEmpty)
      Equiv.toIso (Equiv.equivOfIsEmpty _ _))
      (fun {n _} _ => by ext a; exact (isEmpty_fiber_pointOverOne n).elim a)
  have := isIso_fiber_pointOverOne_snd
  have h := ((DwyerKanSanity.isWeakCategoricalEquivalence_iff_forall F).1 hF
    (Rigidification.ofIso e₀ DwyerKanSanity.emptyRigidification)
    (Rigidification.ofIso (asIso (pullback.snd _ _)) (stdSimplexRigidification 0))).essSurj
  obtain ⟨a, -⟩ := Functor.EssSurj.mem_essImage
    (Rigidification.map F (Rigidification.ofIso e₀ DwyerKanSanity.emptyRigidification)
      (Rigidification.ofIso (asIso (pullback.snd _ _))
        (stdSimplexRigidification 0))).homotopyCategoryMap
    (DwyerKanSanity.ho (SimplicialThickening.mk (ULift.up 0) :
      (stdSimplexRigidification.{0} 0).carrier))
  exact PEmpty.elim a

/-- `Δ_Sᵒᵖ` has a morphism `(X₀, …, Xₙ) → (X_{φ(0)}, …, X_{φ(m)})` over each
`φ : [m] → [n]`. -/
theorem operatorsOn_hom_over (S : Type) (n m : SimplexCategory) (φ : m ⟶ n)
    (x : Fin (n.len + 1) → S) :
    ∃ f : (sequences S).elementsMk (op n) x ⟶
        (sequences S).elementsMk (op m) (x ∘ φ.toOrderHom), f.1 = φ.op :=
  ⟨⟨φ.op, rfl⟩, rfl⟩

/-- `Δ_∅ᵒᵖ` is empty (every sequence has a term `X₀`). -/
theorem isEmpty_operatorsOn_empty : IsEmpty (OperatorsOn Empty) :=
  ⟨fun ⟨_, x⟩ => (x 0).elim⟩

/-- `Δ_Sᵒᵖ` has a morphism `(false, true) → (true)` over `δ⁰ : [0] → [1]`. -/
theorem nonempty_operatorsOn_hom_delta_zero :
    Nonempty (((sequences Bool).elementsMk (op ⦋1⦌) ![false, true] : OperatorsOn Bool) ⟶
      ((sequences Bool).elementsMk (op ⦋0⦌) fun _ => true : OperatorsOn Bool)) :=
  ⟨⟨(SimplexCategory.δ (0 : Fin 2)).op, by funext i; fin_cases i; rfl⟩⟩

/-- For `S = ∅`, `Δ_Sᵒᵖ` has no vertices (`S^{n+1} = ∅` for all `n`). -/
theorem isEmpty_operatorsOnSpace_empty (q : (uliftFunctor.obj (nerve
      (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) ⟶ deltaOpNerve.{0})
    (hq : q = uliftFunctor.map (nerveMap (CategoryOfElements.π (forget SimplexCategory)).op)) :
    IsEmpty ((relativeExponential q
      ((Functor.const SimplexCategoryᵒᵖ).obj (PEmpty : Type) : SSet.{0})) _⦋0⦌) := by
  subst hq
  refine ⟨fun x => ?_⟩
  let v : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) _⦋0⦌ :=
    ULift.up (ComposableArrows.mk₀ (op ⟨(x.1.1.down.obj 0).unop,
      show Fin ((x.1.1.down.obj 0).unop.len + 1) from 0⟩))
  obtain ⟨s, -⟩ := Option.isSome_iff_exists.1 ((x.2.1 (op ⦋0⦌) (𝟙 _) v).2
    (congrArg ULift.up (ComposableArrows.ext₀ rfl)))
  exact s.elim

/-- For `S = Δ[0]`, every vertex of `N(Δᵒᵖ)` lifts to `Δ_Sᵒᵖ = q_*(V × Δ[0])`. -/
theorem exists_operatorsOnSpace_point (b : deltaOpNerve.{0} _⦋0⦌) :
    ∃ x, (operatorsOnSpace (Δ[0] : SSet.{0})).app _ x = b := by
  classical
  let q : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) ⟶
      deltaOpNerve.{0} :=
    uliftFunctor.map (nerveMap (CategoryOfElements.π (forget SimplexCategory)).op)
  refine ⟨⟨(b, fun m f v => if deltaOpNerve.map f.op b = q.app m v then
      some (stdSimplex.obj₀Equiv.symm 0 |> fun z => (Δ[0] : SSet.{0}).map
        (SimplexCategory.const m.unop ⦋0⦌ 0).op z) else none),
    fun m f v => by dsimp only [q]; split_ifs with h <;> simp [h],
    fun m m' θ f v s hs => ?_⟩, rfl⟩
  dsimp only at hs ⊢
  split_ifs at hs with h
  have h' : deltaOpNerve.map (θ.unop ≫ f).op b = q.app m' ((uliftFunctor.obj
      (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}).map θ v) := by
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply, h]
    exact (NatTrans.naturality_apply q θ v).symm
  rw [if_pos h']
  congr 1
  exact yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- `N(Δᵒᵖ_int) → N(Δᵒᵖ)` is not a double ∞-category: the degeneracy `[0] → [1]` has
no lift. -/
theorem not_isDoubleInfinityCategory_inert :
    ¬ IsDoubleInfinityCategory inertDeltaOpInclusion.{0} := by
  rintro ⟨-, -, h⟩
  obtain ⟨f, -, hf, -⟩ := h (ULift.up (ComposableArrows.mk₀ ⟨op ⦋0⦌⟩)) degEdge
    (congrArg ULift.up (ComposableArrows.ext₀ rfl))
  have hi : inert ((inertDeltaOpInclusion.app _ f).down.hom.unop) := f.down.hom.property
  rw [hf] at hi
  obtain ⟨c, hc⟩ := hi
  have h1 : ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 1 : ℕ) = c + 1 := hc 1
  have h2 : ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 1 : ℕ) < 1 :=
    ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 1).isLt
  omega

/-- `N(Δᵒᵖ_int) → N(Δᵒᵖ)` is a morphism of generalized operads (to the terminal one) but not a
coCartesian fibration of them: the degeneracy `[0] → [1]` has no lift. -/
theorem not_isGeneralizedOperadCocartesianFibration_inert :
    IsGeneralizedOperadMap inertDeltaOpInclusion.{0} (𝟙 _) inertDeltaOpInclusion ∧
    ¬ IsGeneralizedOperadCocartesianFibration inertDeltaOpInclusion.{0} (𝟙 _)
      inertDeltaOpInclusion := by
  refine ⟨⟨Category.comp_id _, fun _ _ => isCocartesianEdge_of_isIso _ _⟩, ?_⟩
  rintro ⟨-, -, h⟩
  obtain ⟨f, -, hf, -⟩ := h (ULift.up (ComposableArrows.mk₀ ⟨op ⦋0⦌⟩)) degEdge
    (congrArg ULift.up (ComposableArrows.ext₀ rfl))
  have hi : inert ((inertDeltaOpInclusion.app _ f).down.hom.unop) := f.down.hom.property
  rw [hf] at hi
  exact not_inert_sigma_zero hi

/-- A functor of small categories is an isofibration: every isomorphism out of `p(a)` lifts to an
isomorphism out of `a`. -/
def IsCatIsofibration {A B : Cat.{0, 0}} (p : A ⟶ B) : Prop :=
  ∀ (a : A) (b : B) (e : p.toFunctor.obj a ≅ b), ∃ (a' : A) (e' : a ≅ a')
    (h : p.toFunctor.obj a' = b), p.toFunctor.map e'.hom ≫ eqToHom h = e.hom

/-- Test (GH §2.4 after Definition 2.4.1, against Definition 2.2.6): a non-symmetric
(= planar, HA 4.1.3.12) ∞-operad is exactly a generalized non-symmetric ∞-operad whose fibre
`M_{[0]}` is contractible (categorically equivalent to the point). Stated, not proved: the proof
compares the Segal and mapping-space conditions of HA 4.1.3 with GH 2.2.6 / 2.4.1. -/
def PlanarOperadTest : Prop :=
  ∀ (O : SSet.{0}) (q : O ⟶ deltaOpNerve.{0}), IsPlanarInfinityOperad q ↔
    IsGeneralizedNonSymmetricOperad q ∧
      IsWeakCategoricalEquivalence (terminal.from (fiber q (deltaOpVertex 0)))

/-- Test (GH Remark 2.4.4, 1-categorical instance): the Grothendieck construction of a
Segal object `F` of `Cat` (a strict double category) whose face maps `F₁ → F₀` are
isofibrations is a double ∞-category over `N(Δᵒᵖ)`. The isofibration hypothesis makes
the strict pullbacks `F₁ ×_{F₀} ⋯ ×_{F₀} F₁` homotopy pullbacks. Stated, not proved:
the proof needs the `π`-limit lifting property for nerves of Grothendieck
constructions. -/
def SegalCatTest : Prop :=
  ∀ F : SimplicialObject Cat.{0, 0}, SimplicialObject.IsSegal F →
    (∀ i : Fin 2, IsCatIsofibration (F.δ i)) →
      IsDoubleInfinityCategory (uliftFunctor.{0}.map (nerveMap (Grothendieck.forget F)))

/-- `Δᵒᵖ` has a single morphism `[0] → [0]`. -/
theorem hom_deltaOp_zero_ext {a b : SimplexCategoryᵒᵖ} (ha : a = op ⦋0⦌) (hb : b = op ⦋0⦌)
    (f g : a ⟶ b) : f = g := by
  subst ha hb
  refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => Fin.ext ?_)))
  have h1 := (f.unop.toOrderHom i).isLt
  have h2 := (g.unop.toOrderHom i).isLt
  simp only [SimplexCategory.len_mk] at h1 h2
  omega

/-- A map to `N(Δᵒᵖ)` sending every vertex to `[0]` is constant (every hom-set between copies
of `[0]` is a singleton). -/
theorem eq_const_of_vertex_eq {X : SSet.{0}} (τ : X ⟶ deltaOpNerve.{0})
    (h : ∀ v : X _⦋0⦌, (τ.app _ v).down.obj 0 = op ⦋0⦌) : τ = const (deltaOpVertex 0) := by
  have hobj : ∀ (k : SimplexCategoryᵒᵖ) (s : X.obj k) (i : Fin (k.unop.len + 1)),
      (τ.app k s).down.obj i = op ⦋0⦌ := by
    intro k s i
    have h1 := h (X.map (SimplexCategory.const ⦋0⦌ k.unop i).op s)
    rw [NatTrans.naturality_apply] at h1
    exact h1
  ext k s
  apply ULift.ext
  exact ComposableArrows.ext (fun i => hobj k s i) fun i hi =>
    hom_deltaOp_zero_ext (hobj k s _) (hobj k s _) _ _

/-- A map that is a categorical fibration (the identity of the point) but does not lie over
`Δᵒᵖ` (`π` over `[0]`, `ρ` over `[1]`) is not a fibration of generalized operads. Catches a
fibration of operads read as a bare categorical fibration.
Catalogue: ht-def-fibration-and-cocartesian-fibration-of-generalized-non-symme. -/
theorem not_isGeneralizedOperadFibration_id_point :
    ¬ IsGeneralizedOperadFibration (const (deltaOpVertex 0) : Δ[0] ⟶ deltaOpNerve.{0})
      (const (deltaOpVertex 1)) (𝟙 _) := by
  rintro ⟨⟨h, -⟩, -⟩
  have := congrArg (fun f : Δ[0] ⟶ deltaOpNerve.{0} =>
    ((f.app _ (stdSimplex.obj₀Equiv.symm 0)).down.obj 0).unop.len) h
  change (1 : ℕ) = 0 at this
  exact one_ne_zero this

/-- `Δ_{*}ᵒᵖ ≅ Δᵒᵖ` has an initial object `(*)` over `[0]`: every hom-set out of it is a
singleton (in `Δ`, `Hom([0], [1])` has two elements). Catches `Δ_Sᵒᵖ` built as the opposite of
the category of elements.
Catalogue: ht-con-s-op-the-double-category-of-operators-on-a-set-s-with-trivia. -/
theorem exists_operatorsOn_subsingleton_hom :
    ∃ x : OperatorsOn PUnit.{1}, ∀ y : OperatorsOn PUnit.{1}, Subsingleton (x ⟶ y) := by
  refine ⟨(sequences PUnit.{1}).elementsMk (op ⦋0⦌) fun _ => PUnit.unit, fun y =>
    ⟨fun f g => Subtype.ext (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))))⟩⟩
  have h1 := (f.1.unop.toOrderHom i).isLt
  have h2 := (g.1.unop.toOrderHom i).isLt
  simp only [SimplexCategory.len_mk] at h1 h2
  omega

/-- The point over `[0]` is a generalized non-symmetric ∞-operad (inert lifts, the cone over
`p_{[0]}`, every cone a `π`-limit) but not a double ∞-category: the degeneracy `[0] → [1]` of
`Δᵒᵖ` has no lift. Catches a double ∞-category read as a bare generalized operad.
Catalogue: ht-def-double-category-2. -/
theorem isGeneralizedNonSymmetricOperad_and_not_isDoubleInfinityCategory_point :
    IsGeneralizedNonSymmetricOperad (const (deltaOpVertex 0) : Δ[0] ⟶ deltaOpNerve.{0}) ∧
      ¬ IsDoubleInfinityCategory (const (deltaOpVertex 0) : Δ[0] ⟶ deltaOpNerve.{0}) := by
  have hΔ : ∀ {X : SSet.{0}} (τ : X ⟶ deltaOpNerve.{0}),
      (∀ v : X _⦋0⦌, (τ.app _ v).down.obj 0 = op ⦋0⦌) →
      stdSimplex.isTerminalObj₀.from X ≫ const (deltaOpVertex 0) = τ := fun τ h => by
    rw [comp_const]; exact (eq_const_of_vertex_eq τ h).symm
  have hc : ∀ e, IsCocartesianEdge (const (deltaOpVertex 0) : Δ[0] ⟶ deltaOpNerve.{0}) e := by
    intro e n σ τ _ sq
    refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (hΔ τ fun v => ?_))
    have hv : v ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{0}).Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    exact (congrArg (fun f => (f.app _ (⟨v, hv⟩ : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌)).down.obj 0)
      sq.w).symm
  refine ⟨⟨?_, fun x g hg hδ => ?_, fun n d hd _ => ?_, fun n c _ _ m σ τ _ h => ?_⟩, ?_⟩
  · rintro _ _ _ ⟨i, h0, hn⟩
    refine ⟨fun {σ τ} sq => CommSq.HasLift.mk' (CommSq.LiftStruct.mk
      (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (hΔ τ fun v => ?_))⟩
    have hv : v ∈ (Λ[_ + 2, i] : (Δ[_ + 2] : SSet.{0}).Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    exact (congrArg (fun f => (f.app _ (⟨v, hv⟩ : (Λ[_ + 2, i] : SSet.{0}) _⦋0⦌)).down.obj 0)
      sq.w).symm
  · have h0 : g.down.obj 0 = op ⦋0⦌ := congrArg (fun a : deltaOpNerve.{0} _⦋0⦌ => a.down.obj 0) hδ
    obtain ⟨j, hj, -⟩ := hg
    have h0l : (g.down.obj 0).unop.len = 0 := by rw [h0]
    have h1l : (g.down.obj 1).unop.len = 0 := by
      have : j + (g.down.obj 1).unop.len ≤ (g.down.obj 0).unop.len := hj
      omega
    have h1 : g.down.obj 1 = op ⦋0⦌ := congrArg op (SimplexCategory.ext h1l)
    refine ⟨(Δ[0] : SSet.{0}).σ 0 x, (subsingleton_point _).elim _ _, ?_, hc _⟩
    apply ULift.ext
    exact ComposableArrows.ext₁ h0.symm h1.symm (hom_deltaOp_zero_ext rfl rfl _ _)
  · cases n with
    | zero =>
      refine ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
        hΔ _ fun v => ?_, fun _ => hc _⟩
      change (elementaryCone 0).obj (v.down.obj 0) = op ⦋0⦌
      generalize v.down.obj 0 = w
      cases w with
      | star => rfl
      | of x => exact congrArg op (SimplexCategory.ext (elementaryUnder_zero_len x))
    | succ m =>
      let x1 : SimplexCategory.ElementaryUnder (m + 1) :=
        StructuredArrow.mk (Y := (⟨⟨op ⦋1⦌⟩, le_rfl⟩ : SimplexCategory.ElementaryOp))
          ⟨(SimplexCategory.mkOfSucc (0 : Fin (m + 1))).op, ⟨0, fun j => by
            fin_cases j <;> rfl⟩⟩
      have := congrArg (fun f => ((f.app _ (ULift.up (ComposableArrows.mk₀ x1) :
        (uliftFunctor.obj (nerve (SimplexCategory.ElementaryUnder (m + 1))) : SSet.{0})
          _⦋0⦌)).down.obj 0).unop.len) hd
      change (0 : ℕ) = 1 at this
      exact absurd this zero_ne_one
  · classical
    refine ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      hΔ τ fun v => ?_⟩
    have hv : v ∈ (joinBoundary m _).obj _ := by
      by_cases hv : v.down.obj 0 = Join.left 0
      · refine ⟨1, fun i => ?_⟩
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        rw [hv]
        exact fun h1 => absurd (Join.left.inj h1) (by simp)
      · exact ⟨0, fun i => by
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact hv⟩
    exact congrArg (fun f => (f.app _ (⟨v, hv⟩ : (joinBoundary m _ : SSet.{0}) _⦋0⦌)).down.obj 0)
      h
  · rintro ⟨-, -, h⟩
    obtain ⟨f, -, hf, -⟩ := h (stdSimplex.obj₀Equiv.symm 0)
      (ULift.up (ComposableArrows.mk₁ (SimplexCategory.σ (0 : Fin 1)).op))
      (congrArg ULift.up (ComposableArrows.ext₀ rfl))
    have := congrArg (fun a : deltaOpNerve.{0} _⦋1⦌ => (a.down.obj 1).unop.len) hf
    change (0 : ℕ) = 1 at this
    exact absurd this zero_ne_one

/-- The cone point of `K^◁ ⊆ [m+1] ⋆ K` goes to the last vertex `m + 1` (HTT 4.3.1.1's
`{m+1} ⋆ K`), here for `m = 0`, `K = *`. Catches the cone point sent to the first vertex.
Catalogue: ht-def-generalized-non-symmetric-operad. -/
theorem joinConeIncl_obj_star :
    (joinConeIncl 0 (Discrete PUnit.{1})).obj WithInitial.star = Join.left (Fin.last 1) :=
  rfl

/-- Condition (i) is not implied by the others: the one-object category over `[1]`, `N(*) → N(Δᵒᵖ)`,
is an inner fibration admitting no diagram over `p_{[n]}|G_{[n]/}` and no cone over `p_{[n]}`
(each `G_{[n]/}` has an object over `[0]`), so (ii) and (iii) hold vacuously, yet it is not a
generalized operad: the inert edge `[1] → [0]` has no lift. Catches a definition that drops the
inert coCartesian lifts.
Catalogue: ht-def-generalized-non-symmetric-operad. -/
theorem exists_innerFibration_not_isGeneralizedNonSymmetricOperad :
    ∃ (M : SSet.{0}) (π : M ⟶ deltaOpNerve.{0}), innerFibrations π ∧
      (∀ (n : ℕ)
        (d : (uliftFunctor.obj (nerve (SimplexCategory.ElementaryUnder n)) : SSet.{0}) ⟶ M),
        d ≫ π ≠ uliftFunctor.map (nerveMap WithInitial.incl) ≫ elementaryConeNerve n) ∧
      (∀ (n : ℕ) (c : (uliftFunctor.obj (nerve (WithInitial (SimplexCategory.ElementaryUnder n))) :
        SSet.{0}) ⟶ M), c ≫ π ≠ elementaryConeNerve n) ∧
      ¬ IsGeneralizedNonSymmetricOperad π := by
  let F : Discrete PUnit.{1} ⥤ SimplexCategoryᵒᵖ := (Functor.const _).obj (op ⦋1⦌)
  let x0 : ∀ n : ℕ, SimplexCategory.ElementaryUnder n := fun n =>
    StructuredArrow.mk (Y := (⟨⟨op ⦋0⦌⟩, zero_le_one⟩ : SimplexCategory.ElementaryOp))
      ⟨(SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op, ⟨0, fun j => by fin_cases j; rfl⟩⟩
  refine ⟨nerve (Discrete PUnit.{1}), nerveMap F ≫
    QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra.NerveTools.up _,
    QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra.NerveTools.innerFibrations_nerveMap
      F,
    fun n d hd => ?_, fun n c hc => ?_, ?_⟩
  · have := congrArg (fun f => ((f.app _ (ULift.up (ComposableArrows.mk₀ (x0 n)) :
      (uliftFunctor.obj (nerve (SimplexCategory.ElementaryUnder n)) : SSet.{0})
        _⦋0⦌)).down.obj 0).unop.len) hd
    change (1 : ℕ) = 0 at this
    exact one_ne_zero this
  · have := congrArg (fun f => ((f.app _ (ULift.up (ComposableArrows.mk₀ (WithInitial.of (x0 n))) :
      (uliftFunctor.obj (nerve (WithInitial (SimplexCategory.ElementaryUnder n))) : SSet.{0})
        _⦋0⦌)).down.obj 0).unop.len) hc
    change (1 : ℕ) = 0 at this
    exact one_ne_zero this
  · rintro ⟨-, h, -⟩
    obtain ⟨e, -, he, -⟩ := h (ComposableArrows.mk₀ ⟨PUnit.unit⟩) inertEdge inertEdge_isInert
      (congrArg ULift.up (ComposableArrows.ext₀ rfl))
    have := congrArg (fun a : deltaOpNerve.{0} _⦋1⦌ => (a.down.obj 1).unop.len) he
    change (1 : ℕ) = 0 at this
    exact one_ne_zero this

/-- A map `π` whose restriction `M_{[0]} → Δ¹` has empty domain meets every clause of constancy
over `[0]` but the correspondence: the restriction is a coCartesian fibration (no vertices, no
horns), and the transport between the empty fibres is an isomorphism. -/
theorem zeroFibre_clauses_of_isEmpty {O : SSet.{0}} (π : O ⟶ deltaOpNerve.{0} ⊗ Δ[1])
    (hZ : ∀ n, IsEmpty ((pullback (π ≫ fst _ _) (const (X := Δ[0]) (deltaOpVertex 0))).obj n)) :
    IsCocartesianFibration (correspondenceZeroFibre π) ∧
    ∃ (F : fiber (correspondenceZeroFibre π) (stdSimplex.obj₀Equiv.symm 0) ⟶
        fiber (correspondenceZeroFibre π) (stdSimplex.obj₀Equiv.symm 1)) (H : _ ⊗ Δ[1] ⟶ _),
      IsCocartesianTransportOver (correspondenceZeroFibre π) (yonedaEquiv (𝟙 Δ[1]))
        (pullback.fst _ _) (F ≫ pullback.fst _ _) H ∧ IsWeakCategoricalEquivalence F := by
  have hf : ∀ (v : (Δ[1] : SSet.{0}) _⦋0⦌) n,
      IsEmpty ((fiber (correspondenceZeroFibre π) v).obj n) := fun v n =>
    ⟨fun a => (hZ n).elim ((pullback.fst (correspondenceZeroFibre π)
      (const (X := Δ[0]) v)).app n a)⟩
  have hext : ∀ {X Y : SSet.{0}} (f g : X ⟶ Y), (∀ n, IsEmpty (X.obj n)) → f = g :=
    fun f g hX => by ext n a; exact (hX n).elim a
  have emp : ∀ {X Y : SSet.{0}}, (∀ n, IsEmpty (X.obj n)) → Nonempty (X ⟶ Y) := fun hX =>
    ⟨{ app := fun n => ↾fun a => (hX n).elim a
       naturality := fun _ _ _ => by ext a; exact (hX _).elim a }⟩
  have hH : ∀ n, IsEmpty ((fiber (correspondenceZeroFibre π)
      (stdSimplex.obj₀Equiv.symm 0) ⊗ Δ[1]).obj n) := fun n => ⟨fun a => (hf _ n).elim a.1⟩
  obtain ⟨F⟩ := emp (Y := fiber (correspondenceZeroFibre π) (stdSimplex.obj₀Equiv.symm 1))
    (hf (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨G⟩ := emp (Y := fiber (correspondenceZeroFibre π) (stdSimplex.obj₀Equiv.symm 0))
    (hf (stdSimplex.obj₀Equiv.symm 1))
  obtain ⟨H⟩ := emp (Y := pullback (π ≫ fst _ _) (const (X := Δ[0]) (deltaOpVertex 0))) hH
  have : IsIso F := ⟨⟨G, hext _ _ (hf _), hext _ _ (hf _)⟩⟩
  refine ⟨⟨?_, fun x _ _ => (hZ _).elim x⟩, F, H,
    ⟨hext _ _ (hf _), hext _ _ (hf _), hext _ _ hH, fun a => (hf _ _).elim a⟩,
    isWeakCategoricalEquivalence_of_isIso F⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  have hv : stdSimplex.obj₀Equiv.symm 0 ∈ (Λ[_ + 2, i] : (Δ[_ + 2] : SSet.{0}).Subcomplex).obj _ :=
    by rw [horn_obj_zero]; trivial
  exact (hZ _).elim (σ.app _ ⟨_, hv⟩)

/-- The zero fibre `M_{[0]}` of the point over `([1], 0)` of `N(Δᵒᵖ) × Δ¹` is empty. -/
theorem isEmpty_zeroFibre_pointOverOneZero (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((pullback ((lift (const (deltaOpVertex 1)) (const (stdSimplex.obj₀Equiv.symm 0)) :
      Δ[0] ⟶ deltaOpNerve.{0} ⊗ Δ[1]) ≫ fst _ _) (const (X := Δ[0]) (deltaOpVertex 0))).obj n) := by
  refine ⟨fun a => ?_⟩
  let t : Δ[0] ⟶ pullback ((lift (const (deltaOpVertex 1)) (const (stdSimplex.obj₀Equiv.symm 0)) :
      Δ[0] ⟶ deltaOpNerve.{0} ⊗ Δ[1]) ≫ fst _ _) (const (X := Δ[0]) (deltaOpVertex 0)) :=
    yonedaEquiv.symm ((pullback ((lift (const (deltaOpVertex 1))
      (const (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ deltaOpNerve.{0} ⊗ Δ[1]) ≫ fst _ _)
      (const (X := Δ[0]) (deltaOpVertex 0))).map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)
  have h := t ≫= pullback.condition
  simp only [lift_fst, comp_const] at h
  have := congrArg (fun f : Δ[0] ⟶ deltaOpNerve.{0} =>
    ((yonedaEquiv f).down.obj 0).unop.len) h
  rw [yonedaEquiv_const, yonedaEquiv_const] at this
  change (1 : ℕ) = 0 at this
  exact one_ne_zero this

/-- The near miss of the correspondence clause: at the point over `([1], 0)` of `N(Δᵒᵖ) × Δ¹`
every other clause of constancy over `[0]` holds (`M_{[0]}` is empty).
Catalogue: ht-def-correspondence-constant-over-0. -/
theorem zeroFibre_clauses_pointOverOneZero :
    IsCocartesianFibration (correspondenceZeroFibre
      (lift (const (deltaOpVertex 1)) (const (stdSimplex.obj₀Equiv.symm 0)) :
        Δ[0] ⟶ deltaOpNerve.{0} ⊗ Δ[1])) ∧
    ∃ (F : fiber (correspondenceZeroFibre
        (lift (const (deltaOpVertex 1)) (const (stdSimplex.obj₀Equiv.symm 0)) :
          Δ[0] ⟶ deltaOpNerve.{0} ⊗ Δ[1])) (stdSimplex.obj₀Equiv.symm 0) ⟶
        fiber (correspondenceZeroFibre
          (lift (const (deltaOpVertex 1)) (const (stdSimplex.obj₀Equiv.symm 0)) :
            Δ[0] ⟶ deltaOpNerve.{0} ⊗ Δ[1])) (stdSimplex.obj₀Equiv.symm 1)) (H : _ ⊗ Δ[1] ⟶ _),
      IsCocartesianTransportOver (correspondenceZeroFibre
        (lift (const (deltaOpVertex 1)) (const (stdSimplex.obj₀Equiv.symm 0)) :
          Δ[0] ⟶ deltaOpNerve.{0} ⊗ Δ[1])) (yonedaEquiv (𝟙 Δ[1]))
        (pullback.fst _ _) (F ≫ pullback.fst _ _) H ∧ IsWeakCategoricalEquivalence F :=
  zeroFibre_clauses_of_isEmpty _ isEmpty_zeroFibre_pointOverOneZero

/-- The point over `([1], 0)` of `N(Δᵒᵖ) × Δ¹` is not constant over `[0]`: it is no
correspondence (its inert edge `[1] → [0]` has no lift), although every other clause holds there
(`zeroFibre_clauses_pointOverOneZero`). Catches constancy over `[0]` read without the
correspondence clause.
Catalogue: ht-def-correspondence-constant-over-0. -/
theorem not_isConstantOverZero_pointOverOneZero :
    ¬ IsConstantOverZero (lift (const (deltaOpVertex 1)) (const (stdSimplex.obj₀Equiv.symm 0)) :
      Δ[0] ⟶ deltaOpNerve.{0} ⊗ Δ[1]) := by
  rintro ⟨⟨-, -, h, -⟩, -⟩
  obtain ⟨e, -, he, -⟩ := h (stdSimplex.obj₀Equiv.symm 0) inertEdge inertEdge_isInert
    (by rw [lift_fst]; exact congrArg ULift.up (ComposableArrows.ext₀ rfl))
  rw [lift_fst] at he
  have := congrArg (fun a : deltaOpNerve.{0} _⦋1⦌ => (a.down.obj 1).unop.len) he
  change (1 : ℕ) = 0 at this
  exact one_ne_zero this

/-- `Δᵒᵖ_int` has the arrow `[1] → [0]` over `δ⁰ : [0] → [1]` (`j ↦ 1 + j`): inert maps are
`j ↦ c + j` with `c` added (`SimplexCategory.inert`), not `j ↦ j - c`, under which no map
`[0] → [1]` would hit `1`.
Catalogue: ht-not-op-int-g-and-g-n. -/
theorem exists_inertOp_hom_delta_zero :
    ∃ f : (⟨op ⦋1⦌⟩ : InertOp) ⟶ ⟨op ⦋0⦌⟩, f.hom = (SimplexCategory.δ (0 : Fin 2)).op :=
  ⟨⟨(SimplexCategory.δ (0 : Fin 2)).op, ⟨1, fun j => by fin_cases j; rfl⟩⟩, rfl⟩

/-- The arrows of `Δᵒᵖ_int = InertOp = WideSubcategory inert.op` over `φ : [m] → [n]` are exactly
the `φ` of the form `j ↦ c + j` for some `c : ℕ`: the body of the `MorphismProperty` used,
`SimplexCategory.inert := fun a _ f => ∃ c : ℕ, ∀ j : Fin (a.len + 1),
(f.toOrderHom j : ℕ) = c + j` (Ayala–Francis's consecutive monomorphisms). The shift `c` is
added to `j`; no arrow of `InertOp` lies over a map that is not of this form.
Catalogue: ht-not-op-int-g-and-g-n. -/
theorem inertOp_hom_over_iff (m n : SimplexCategory) (φ : m ⟶ n) :
    (∃ f : (⟨op n⟩ : InertOp) ⟶ ⟨op m⟩, f.hom = φ.op) ↔
      ∃ c : ℕ, ∀ j : Fin (m.len + 1), (φ.toOrderHom j : ℕ) = c + j :=
  ⟨fun ⟨⟨g, hg⟩, hf⟩ => by obtain rfl : g = φ.op := hf; exact hg,
    fun h => ⟨⟨φ.op, h⟩, rfl⟩⟩

/-- `δ⁰ : [0] → [1]` (`0 ↦ 1`) underlies an arrow `[1] → [0]` of `Δᵒᵖ_int`, and it is not of the
form `j ↦ j - c` for any `c : ℕ` (that reading sends `0` to `0`): the inert maps are `j ↦ c + j`,
and the reading `f j = j - c` is excluded.
Catalogue: ht-not-op-int-g-and-g-n. -/
theorem inertOp_delta_zero_not_sub :
    (∃ f : (⟨op ⦋1⦌⟩ : InertOp) ⟶ ⟨op ⦋0⦌⟩, f.hom = (SimplexCategory.δ (0 : Fin 2)).op) ∧
      ¬ ∃ c : ℕ, ∀ j : Fin 1, ((SimplexCategory.δ (0 : Fin 2)).toOrderHom j : ℕ) = j - c := by
  refine ⟨(inertOp_hom_over_iff _ _ _).2 ⟨1, fun j => by fin_cases j; rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h := hc 0
  change (1 : ℕ) = 0 - c at h
  omega

/-- In `Δ_Sᵒᵖ = OperatorsOn S` the arrows `(n, x) ⟶ (m, y)` over `φ : [m] → [n]` form a
singleton if `y = x ∘ φ` and are empty otherwise.
Catalogue: ht-con-s-op-the-double-category-of-operators-on-a-set-s-with-trivia. -/
theorem operatorsOn_hom_over_iff (S : Type) (n m : SimplexCategory) (φ : m ⟶ n)
    (x : Fin (n.len + 1) → S) (y : Fin (m.len + 1) → S) :
    ((∃ f : ((sequences S).elementsMk (op n) x : OperatorsOn S) ⟶
        (sequences S).elementsMk (op m) y, f.1 = φ.op) ↔ x ∘ φ.toOrderHom = y) ∧
    ∀ f g : ((sequences S).elementsMk (op n) x : OperatorsOn S) ⟶
        (sequences S).elementsMk (op m) y, f.1 = g.1 → f = g :=
  ⟨⟨fun ⟨⟨g, hg⟩, hf⟩ => by obtain rfl : g = φ.op := hf; exact hg,
    fun h => ⟨⟨φ.op, h⟩, rfl⟩⟩, fun _ _ h => Subtype.ext h⟩

/-- `Δ_Sᵒᵖ` has no morphism `(false, true) → (true)` over `δ¹ : [0] → [1]`:
`(false, true) ∘ δ¹ = (false) ≠ (true)`.
Catalogue: ht-con-s-op-the-double-category-of-operators-on-a-set-s-with-trivia. -/
theorem not_exists_operatorsOn_hom_delta_one :
    ¬ ∃ f : ((sequences Bool).elementsMk (op ⦋1⦌) ![false, true] : OperatorsOn Bool) ⟶
      (sequences Bool).elementsMk (op ⦋0⦌) (fun _ => true),
      f.1 = (SimplexCategory.δ (1 : Fin 2)).op := by
  rintro ⟨f, hf⟩
  have h := congrFun ((operatorsOn_hom_over_iff Bool ⦋1⦌ ⦋0⦌ (SimplexCategory.δ (1 : Fin 2))
    ![false, true] fun _ => true).1.1 ⟨f, hf⟩) 0
  exact absurd h (by decide)

end SSet.GeneralizedSanity

end
