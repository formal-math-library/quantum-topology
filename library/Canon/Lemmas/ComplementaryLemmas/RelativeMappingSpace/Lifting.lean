import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.Basic
import Canon.Lemmas.InfinityCat.Representability.SquareExtension

/-!
# Lifts to a relative mapping space

A lift to the relative mapping space of `X` and `Y` extends from a part `S` of `B` as soon as the
transformation on the arrows that start in `S` extends to all arrows.  So the relative mapping
space out of an initial object, or into a final one, is trivial over the base.

## Main results

* `ComplementaryLemmas.RelativeMappingSpace.exists_lift`: the criterion.
* `ComplementaryLemmas.RelativeMappingSpace.trivialFibrations_proj_of_isStronglyInitial`,
  `ComplementaryLemmas.RelativeMappingSpace.trivialFibrations_proj_of_isStronglyFinal`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace ComplementaryLemmas.RelativeMappingSpace

variable {B C M : SSet.{u}} {X Y : C ⟶ M}

/-- The arrows that start in a part `S` of `B`. -/
abbrev arrowsFromPart (S : B.Subcomplex) (f : B ⟶ C) : (arrowsFrom f).Subcomplex :=
  S.preimage (arrowsFrom.start f)

/-- An arrow that starts in `S`, as an arrow of the restriction to `S`. -/
def toArrowsFrom (S : B.Subcomplex) (f : B ⟶ C) :
    (arrowsFromPart S f : SSet.{u}) ⟶ arrowsFrom (S.ι ≫ f) where
  app _ := ↾fun p ↦ ⟨(⟨p.1.1.1, p.2⟩, p.1.1.2), p.1.2⟩

/-- An arrow of the restriction to `S` starts in `S`. -/
def ofArrowsFrom (S : B.Subcomplex) (f : B ⟶ C) :
    arrowsFrom (S.ι ≫ f) ⟶ (arrowsFromPart S f : SSet.{u}) where
  app _ := ↾fun p ↦ ⟨⟨(p.1.1.1, p.1.2), p.2⟩, p.1.1.2⟩

/-- **Lifts to the relative mapping space extend when the transformation does.** -/
theorem exists_lift {S : B.Subcomplex} {l : (S : SSet.{u}) ⟶ relativeMappingSpace X Y} {f : B ⟶ C}
    (hl : l ≫ relativeMappingSpace.proj X Y = S.ι ≫ f)
    (h : ∀ G : (arrowsFromPart S f : SSet.{u}) ⊗ Δ[1] ⟶ M,
      ι₀ ≫ G = (arrowsFromPart S f).ι ≫ arrowsFrom.target f ≫ X →
      ι₁ ≫ G = (arrowsFromPart S f).ι ≫ arrowsFrom.target f ≫ Y →
        ∃ F : arrowsFrom f ⊗ Δ[1] ⟶ M, ι₀ ≫ F = arrowsFrom.target f ≫ X ∧
          ι₁ ≫ F = arrowsFrom.target f ≫ Y ∧ (arrowsFromPart S f).ι ▷ Δ[1] ≫ F = G) :
    ∃ l' : B ⟶ relativeMappingSpace X Y,
      S.ι ≫ l' = l ∧ l' ≫ relativeMappingSpace.proj X Y = f := by
  obtain ⟨F, h₀, h₁, hF⟩ := h (toArrowsFrom S f ▷ Δ[1] ≫ transformation hl)
    (by rw [ι₀_comp_assoc, ι₀_transformation]; rfl)
    (by rw [ι₁_comp_assoc, ι₁_transformation]; rfl)
  refine ⟨ofTransformation F h₀ h₁, comp_ofTransformation F S.ι h₀ h₁ hl ?_,
    ofTransformation_proj F h₀ h₁⟩
  have e : arrowsFrom.map S.ι f = ofArrowsFrom S f ≫ (arrowsFromPart S f).ι := rfl
  have e' : ofArrowsFrom S f ≫ toArrowsFrom S f = 𝟙 _ := rfl
  rw [e, comp_whiskerRight, Category.assoc, hF, ← Category.assoc, ← comp_whiskerRight, e',
    id_whiskerRight, Category.id_comp]

/-- The relative mapping space is trivial over the base when all transformations extend. -/
theorem trivialFibrations_proj_of_extends
    (h : ∀ {B : SSet.{u}} (S : B.Subcomplex) (g : B ⟶ C) (G : (S : SSet.{u}) ⊗ Δ[1] ⟶ M),
      ι₀ ≫ G = S.ι ≫ g ≫ X → ι₁ ≫ G = S.ι ≫ g ≫ Y →
        ∃ F : B ⊗ Δ[1] ⟶ M, ι₀ ≫ F = g ≫ X ∧ ι₁ ≫ F = g ≫ Y ∧ S.ι ▷ Δ[1] ≫ F = G) :
    trivialFibrations (relativeMappingSpace.proj X Y) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {t f} sq ↦ ?_⟩
  have e : Subcomplex.toRange i ≫ (Subcomplex.range i).ι = i := Subcomplex.toRange_ι i
  obtain ⟨l, hl, hf⟩ := exists_lift (S := Subcomplex.range i) (l := inv (Subcomplex.toRange i) ≫ t)
    (f := f) (by rw [Category.assoc, sq.w, IsIso.inv_comp_eq, ← Category.assoc, e])
    fun G h₀ h₁ ↦ h _ _ G h₀ h₁
  exact ⟨⟨l, by rw [← e, Category.assoc, hl, IsIso.hom_inv_id_assoc], hf⟩⟩

open InfinityCat

/-- A transformation from a functor with initial values extends. -/
theorem exists_extension_of_initial {S : B.Subcomplex} (G : (S : SSet.{u}) ⊗ Δ[1] ⟶ M)
    (g₀ g₁ : B ⟶ M) (h₀ : ι₀ ≫ G = S.ι ≫ g₀) (h₁ : ι₁ ≫ G = S.ι ≫ g₁)
    (h : ∀ b : B _⦋0⦌, IsStronglyInitial (g₀.app _ b)) :
    ∃ F : B ⊗ Δ[1] ⟶ M, ι₀ ≫ F = g₀ ∧ ι₁ ≫ F = g₁ ∧ S.ι ▷ Δ[1] ≫ F = G := by
  obtain ⟨f, hS, hf₀, hf₁⟩ := exists_sideAndEnds_desc G g₀ g₁ h₀ h₁
  obtain ⟨F, hF, -⟩ := SSet.EdgeExtension.exists_lift_of_boundaries (A := sideAndEnds S)
    (stdSimplex.isTerminalObj₀.from M)
    (fun b ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun n b _ hbA a _ ha ↦ by
      obtain ⟨b, t⟩ := b
      have ht : t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
        fun h ↦ hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      obtain ⟨τ, hτ⟩ := h (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b) n a (by
        refine (ha 0).trans (Eq.trans (congrArg (a₂ := (toEnd S 0).app _
          (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b)) (f.app _)
            (Subtype.ext (Prod.ext rfl ?_)))
          (ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ (op ⦋0⦌))
            (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b)))
        refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
        exact (apply_eq_of_notMem_boundary ht).1)
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨F, by rw [← toEnd_zero_ι_assoc S F, hF, hf₀],
    by rw [← toEnd_one_ι_assoc S F, hF, hf₁], by rw [← toSide_ι_assoc S F, hF, hS]⟩

/-- A transformation to a functor with final values extends. -/
theorem exists_extension_of_final {S : B.Subcomplex} (G : (S : SSet.{u}) ⊗ Δ[1] ⟶ M)
    (g₀ g₁ : B ⟶ M) (h₀ : ι₀ ≫ G = S.ι ≫ g₀) (h₁ : ι₁ ≫ G = S.ι ≫ g₁)
    (h : ∀ b : B _⦋0⦌, IsStronglyFinal (g₁.app _ b)) :
    ∃ F : B ⊗ Δ[1] ⟶ M, ι₀ ≫ F = g₀ ∧ ι₁ ≫ F = g₁ ∧ S.ι ▷ Δ[1] ≫ F = G := by
  obtain ⟨f, hS, hf₀, hf₁⟩ := exists_sideAndEnds_desc G g₀ g₁ h₀ h₁
  obtain ⟨F, hF, -⟩ := SSet.EdgeExtension.exists_lift_of_boundaries (A := sideAndEnds S)
    (stdSimplex.isTerminalObj₀.from M)
    (fun b ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun n b _ hbA a _ ha ↦ by
      obtain ⟨b, t⟩ := b
      have ht : t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
        fun h ↦ hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      obtain ⟨τ, hτ⟩ := h (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b) n a (by
        refine (ha (Fin.last _)).trans (Eq.trans (congrArg (a₂ := (toEnd S 1).app _
          (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b)) (f.app _)
            (Subtype.ext (Prod.ext rfl ?_)))
          (ConcreteCategory.congr_hom (NatTrans.congr_app hf₁ (op ⦋0⦌))
            (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b)))
        refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
        exact (apply_eq_of_notMem_boundary ht).2)
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨F, by rw [← toEnd_zero_ι_assoc S F, hF, hf₀],
    by rw [← toEnd_one_ι_assoc S F, hF, hf₁], by rw [← toSide_ι_assoc S F, hF, hS]⟩

/-- **Maps out of initial objects**: the relative mapping space is trivial over the base. -/
theorem trivialFibrations_proj_of_isStronglyInitial
    (hX : ∀ c : C _⦋0⦌, IsStronglyInitial (X.app _ c)) (Y : C ⟶ M) :
    trivialFibrations (relativeMappingSpace.proj X Y) :=
  trivialFibrations_proj_of_extends fun _ g G h₀ h₁ ↦
    exists_extension_of_initial G (g ≫ X) (g ≫ Y) h₀ h₁ fun b ↦ hX (g.app _ b)

/-- **Maps into final objects**: the relative mapping space is trivial over the base. -/
theorem trivialFibrations_proj_of_isStronglyFinal
    (hY : ∀ c : C _⦋0⦌, IsStronglyFinal (Y.app _ c)) (X : C ⟶ M) :
    trivialFibrations (relativeMappingSpace.proj X Y) :=
  trivialFibrations_proj_of_extends fun _ g G h₀ h₁ ↦
    exists_extension_of_final G (g ≫ X) (g ≫ Y) h₀ h₁ fun b ↦ hY (g.app _ b)

end ComplementaryLemmas.RelativeMappingSpace
