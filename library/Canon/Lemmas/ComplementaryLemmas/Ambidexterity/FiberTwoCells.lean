import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Composite

/-!
# 2-morphisms between functors to a fibre as homotopies over a vertex

Let `q : C ⟶ X` be an inner fibration and `x` a vertex of `X`.  A 2-morphism, in the homotopy
2-category of quasicategories, between functors `T ⟶ C_x` is the class of a homotopy `T ⊗ Δ[1] ⟶ C`
over `x`, and 2-morphisms compose as these homotopies do over the constant 2-simplex at `x`.

## Main results

* `ComplementaryLemmas.isHomotopyClass_iff`: the class of a homotopy is its 2-morphism.
* `ComplementaryLemmas.comp_eq_iff_isCompositeOver`: composition of 2-morphisms.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  SimplicialCategory

namespace ComplementaryLemmas

open InfinityCat.TwoCells

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatFiber (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- The simplex of maps of a family, in the two descriptions of the simplicial set of maps. -/
theorem funSimplex_eq {K D : SSet.{u}} {n : ℕ} (w : K ⊗ Δ[n] ⟶ D) :
    funSimplex w = SSet.yonedaEquiv (MonoidalClosed.curry w) := by
  apply Functor.functorHom_ext
  intro d f
  ext x
  simp [funSimplex, MonoidalClosed.curry, SSet.yonedaEquiv, Adjunction.homEquiv, ihom.adjunction,
    Closed.adj, FunctorToTypes.adj, uliftYonedaEquiv, FunctorToTypes.rightAdj]
  refine congrArg (w.app d) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
  exact (Category.comp_id f.unop).symm

/-- The functor of a composite of morphisms of quasicategories. -/
theorem hom_comp {A B D : QCat.{u}} (P : A ⟶ B) (Q : B ⟶ D) : (P ≫ Q).hom = P.hom ≫ Q.hom := rfl

/-- The 2-morphism of a homotopy is its class. -/
theorem isHomotopyClass_iff {A B : QCat.{u}} {P Q : A ⟶ B} (φ : P ⟶ Q)
    (w : A.obj ⊗ Δ[1] ⟶ B.obj) :
    IsHomotopyClass w φ.base ↔ ∃ h₀ h₁, twoCell w h₀ h₁ = φ := by
  constructor
  · rintro ⟨e, he, hφ⟩
    have he' : e.edge = funSimplex w := he.trans (funSimplex_eq w).symm
    have key : ∀ (i : Fin 2) (k : A ⟶ B), (sHom A.obj B.obj).δ i e.edge = vertex k →
        (A.obj ◁ stdSimplex.δ i) ≫ w = fst A.obj Δ[0] ≫ k.hom := fun i k hk =>
      funSimplex_injective ((δ_funSimplex i w).symm.trans (by rw [← he']; exact hk))
    have h₀ : ι₀ ≫ w = P.hom := by
      rw [ι₀_eq, Category.assoc, key 1 P e.src_eq, lift_fst_assoc, Category.id_comp]
    have h₁ : ι₁ ≫ w = Q.hom := by
      rw [ι₁_eq, Category.assoc, key 0 Q e.tgt_eq, lift_fst_assoc, Category.id_comp]
    refine ⟨h₀, h₁, CatEnrichedOrdinary.Hom.ext _ _ ?_⟩
    rw [hφ]
    exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
      (Truncated.Edge.ext he'.symm : (edgeOf w h₀ h₁).toTruncated = e)
  · rintro ⟨h₀, h₁, rfl⟩
    exact ⟨(edgeOf w h₀ h₁).toTruncated, funSimplex_eq w, rfl⟩

section Fibre

variable {C X K : SSet.{u}} {q : C ⟶ X} {x : X _⦋0⦌}

/-- The degenerate edge at a vertex is the constant map. -/
theorem yonedaEquiv_symm_σ_zero (x : X _⦋0⦌) : SSet.yonedaEquiv.symm (X.σ 0 x) = SSet.const x := by
  rw [← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const]

/-- Homotopies of maps to a fibre compose in the fibre as they do over the constant 2-simplex. -/
theorem isCompositeOver_fiber_iff (a b c : K ⊗ Δ[1] ⟶ fiber q x) :
    IsCompositeOver q (X.σ 0 (X.σ 0 x)) (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _)
        (c ≫ pullback.fst _ _) ↔
      ∃ σ : K ⊗ Δ[2] ⟶ fiber q x, K ◁ stdSimplex.δ 2 ≫ σ = a ∧ K ◁ stdSimplex.δ 0 ≫ σ = b ∧
        K ◁ stdSimplex.δ 1 ≫ σ = c := by
  have hx : SSet.yonedaEquiv.symm (X.σ 0 (X.σ 0 x)) = SSet.const x := by
    rw [← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_σ_zero, comp_const]
  constructor
  · rintro ⟨σ, hσ, h₂, h₀, h₁⟩
    refine ⟨pullback.lift σ (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [hσ, hx, comp_const, comp_const]), ?_, ?_, ?_⟩ <;>
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        assumption
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rintro ⟨σ, rfl, rfl, rfl⟩
    refine ⟨σ ≫ pullback.fst _ _, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, pullback.condition, comp_const, comp_const, hx, comp_const]
    all_goals rw [Category.assoc]

/-- A homotopy over a vertex is one in the fibre. -/
theorem exists_fiber_comp_fst {w : K ⊗ Δ[1] ⟶ C}
    (hw : w ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.σ 0 x)) :
    ∃ v : K ⊗ Δ[1] ⟶ fiber q x, v ≫ pullback.fst _ _ = w :=
  ⟨pullback.lift w (stdSimplex.isTerminalObj₀.from _) (by
    rw [hw, yonedaEquiv_symm_σ_zero, comp_const, comp_const]), pullback.lift_fst _ _ _⟩

/-- Maps to a fibre are determined by their composites with the inclusion. -/
theorem fiber_hom_ext {L : SSet.{u}} {a b : L ⟶ fiber q x}
    (h : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a = b :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

variable [InnerFibration q] {T : QCat.{u}} {a b c : T ⟶ fiberQCat q x}

/-- The constant homotopy represents the identity. -/
theorem isHomotopyClass_id (a : T ⟶ fiberQCat q x) :
    IsHomotopyClass (fst _ _ ≫ a.hom) (𝟙 a : a ⟶ a).base :=
  (isHomotopyClass_iff _ _).2 ⟨ι₀_fst_assoc _ _, ι₁_fst_assoc _ _, twoCell_fst _ _ _⟩

/-- 2-morphisms compose as the homotopies that represent them. -/
theorem comp_eq_iff_isCompositeOver {φ : a ⟶ b} {ψ : b ⟶ c} {χ : a ⟶ c}
    {w w' w'' : T.obj ⊗ Δ[1] ⟶ fiber q x} (hw : IsHomotopyClass w φ.base)
    (hw' : IsHomotopyClass w' ψ.base) (hw'' : IsHomotopyClass w'' χ.base) :
    φ ≫ ψ = χ ↔ IsCompositeOver q (X.σ 0 (X.σ 0 x)) (w ≫ pullback.fst _ _)
      (w' ≫ pullback.fst _ _) (w'' ≫ pullback.fst _ _) := by
  obtain ⟨h₀, h₁, rfl⟩ := (isHomotopyClass_iff _ _).1 hw
  obtain ⟨h₀', h₁', rfl⟩ := (isHomotopyClass_iff _ _).1 hw'
  obtain ⟨h₀'', h₁'', rfl⟩ := (isHomotopyClass_iff _ _).1 hw''
  rw [isCompositeOver_fiber_iff, twoCell_comp_twoCell_iff]

/-- Homotopic homotopies in a fibre represent the same 2-morphism. -/
theorem eq_of_isCompositeOver {φ φ' : a ⟶ b}
    {w w' : T.obj ⊗ Δ[1] ⟶ fiber q x} (hw : IsHomotopyClass w φ.base)
    (hw' : IsHomotopyClass w' φ'.base)
    (hh : IsCompositeOver q (X.σ 0 (X.σ 0 x)) (fst _ _ ≫ a.hom ≫ pullback.fst _ _)
      (w ≫ pullback.fst _ _) (w' ≫ pullback.fst _ _)) : φ = φ' := by
  rw [← Category.assoc] at hh
  rw [← (comp_eq_iff_isCompositeOver (isHomotopyClass_id a) hw hw').2 hh, Category.id_comp]

/-- A homotopy in `C` between functors to a fibre, over the fibre, represents a 2-morphism. -/
theorem exists_isHomotopyClass {w : T.obj ⊗ Δ[1] ⟶ C}
    (hw : w ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.σ 0 x))
    (h₀ : ι₀ ≫ w = a.hom ≫ pullback.fst _ _) (h₁ : ι₁ ≫ w = b.hom ≫ pullback.fst _ _) :
    ∃ (φ : a ⟶ b) (v : T.obj ⊗ Δ[1] ⟶ fiber q x), IsHomotopyClass v φ.base ∧
      v ≫ pullback.fst _ _ = w := by
  obtain ⟨v, rfl⟩ := exists_fiber_comp_fst hw
  have h₀' : ι₀ ≫ v = a.hom := fiber_hom_ext (by rw [Category.assoc, h₀])
  have h₁' : ι₁ ≫ v = b.hom := fiber_hom_ext (by rw [Category.assoc, h₁])
  exact ⟨twoCell v h₀' h₁', v, (isHomotopyClass_iff _ _).2 ⟨h₀', h₁', rfl⟩, rfl⟩

/-- Every 2-morphism is represented by a homotopy. -/
theorem exists_isHomotopyClass_of_hom (φ : a ⟶ b) :
    ∃ v : T.obj ⊗ Δ[1] ⟶ fiber q x, IsHomotopyClass v φ.base := by
  obtain ⟨v, h₀, h₁, hv⟩ := exists_twoCell_eq φ
  exact ⟨v, (isHomotopyClass_iff _ _).2 ⟨h₀, h₁, hv⟩⟩

/-- A homotopy in a fibre that is homotopic to the constant one represents the identity. -/
theorem eq_id_of_isCompositeOver {χ : a ⟶ a} {m : T.obj ⊗ Δ[1] ⟶ fiber q x}
    (hm : IsHomotopyClass m χ.base)
    (h : IsCompositeOver q (X.σ 0 (X.σ 0 x)) (fst _ _ ≫ a.hom ≫ pullback.fst _ _)
      (fst _ _ ≫ a.hom ≫ pullback.fst _ _) (m ≫ pullback.fst _ _)) : χ = 𝟙 a := by
  refine (eq_of_isCompositeOver (isHomotopyClass_id a) hm ?_).symm
  rwa [Category.assoc]

end Fibre

end ComplementaryLemmas
