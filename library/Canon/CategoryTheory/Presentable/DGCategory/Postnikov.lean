import Canon.CategoryTheory.Presentable.DGCategory
import Canon.CategoryTheory.Presentable.DGCategory.TStructure
import Canon.CategoryTheory.Presentable.DGCategory.TStructure.Basic
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal.Duality

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

section Postnikov

variable {X : SSet.{u}}

/-- A *Postnikov tower* for the t-structure `t`: a diagram `q : N(ℕ∞ᵒᵈ) ⟶ X`, with `q(∞) = x` and
`q(n) = τ^{≥-n} x`. So `q(n) ∈ C^{≥-n}` and the leg `x → q(n)` sits in a fiber sequence
`τ^{≤-n-1} x → x → q(n)` with `τ^{≤-n-1} x ∈ C^{≤-n-1}`. The transition maps
`τ^{≥-n-1} x → τ^{≥-n} x` are the edges of `q`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §E.1.5, unnumbered.
Catalogue: rt-def-convergent-postnikov-tower. -/
def TStructure.IsPostnikovTower (t : X.TStructure) (q : nerve (ULift.{u} ℕ∞ᵒᵈ) ⟶ X) : Prop :=
  ∀ n : ℕ, t.ge (-n) (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨OrderDual.toDual (n : ℕ∞)⟩)) ∧
    ∃ s : cube 2 ⟶ X, IsCartesianCube s ∧ IsZeroObject X (cubeCorner s {1}) ∧
      squareEdge s = q.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE
        (show (⟨OrderDual.toDual ⊤⟩ : ULift.{u} ℕ∞ᵒᵈ) ≤ ⟨OrderDual.toDual (n : ℕ∞)⟩ from
          (le_top : (n : ℕ∞) ≤ ⊤)))) ∧
      t.le (-n - 1) (cubeCorner s ∅)

/-- `X` with the t-structure `t` has *convergent Postnikov towers*: every Postnikov tower `q` is a
limit diagram over its finite stages with cone point `q(∞) = x`, i.e. `x → lim_n τ^{≥-n} x` is an
equivalence (equivalently, `C → C^∧` is fully faithful).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §E.1.5, unnumbered.
Catalogue: rt-def-convergent-postnikov-tower. -/
def TStructure.HasConvergentPostnikovTowers (t : X.TStructure) : Prop :=
  ∀ q : nerve (ULift.{u} ℕ∞ᵒᵈ) ⟶ X, t.IsPostnikovTower q →
    IsLimitOver q {a | OrderDual.ofDual a.down ≠ ⊤} ⟨OrderDual.toDual ⊤⟩
      fun a _ ↦ (le_top : OrderDual.ofDual a.down ≤ ⊤)

end Postnikov

section Tate

/-- Whiskering a natural transformation `H : f ⟶ g` of maps `X ⟶ Y` on the left by `A`,
`A ◁ H : A ◁ f ⟶ A ◁ g`, `(a, x) ↦ (a, H_x)`.
See more: Ben-Zvi–Nadler, Betti Geometric Langlands, §3.9, prose.
Catalogue: rt-def-tate-construction-equivariant-localization. -/
noncomputable def Homotopy.whiskerLeft (A : SSet.{u}) {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) : Homotopy (A ◁ f) (A ◁ g) where
  h := (α_ A X Δ[1]).hom ≫ A ◁ H.h
  h₀ := by
    have e : (RelativeMorphism.botEquiv.symm (A ◁ f)).map = A ◁ f := rfl
    rw [e, ← congrArg (A ◁ ·) (Homotopy.h₀ H)]
    ext1
    · simp only [ι₀, Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply,
        Category.assoc, whiskerLeft_fst, associator_hom_fst, lift_fst_assoc, Category.id_comp,
        whiskerLeft_comp]
    · simp only [ι₀, Category.assoc, whiskerLeft_snd]
      simp only [← Category.assoc]
      congr 1
  h₁ := by
    have e : (RelativeMorphism.botEquiv.symm (A ◁ g)).map = A ◁ g := rfl
    rw [e, ← congrArg (A ◁ ·) (Homotopy.h₁ H)]
    ext1
    · simp only [ι₁, Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply,
        Category.assoc, whiskerLeft_fst, associator_hom_fst, lift_fst_assoc, Category.id_comp,
        whiskerLeft_comp]
    · simp only [ι₁, Category.assoc, whiskerLeft_snd]
      simp only [← Category.assoc]
      congr 1
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩ <;> exact hx.elim

/-- Precomposing a natural transformation `H : a ⟶ b` with a map `s`,
`H s : s ≫ a ⟶ s ≫ b`.
See more: Ben-Zvi–Nadler, Betti Geometric Langlands, §3.9, prose.
Catalogue: rt-def-tate-construction-equivariant-localization. -/
noncomputable def Homotopy.precomp {W X K : SSet.{u}} (s : W ⟶ X) {a b : X ⟶ K}
    (H : Homotopy a b) : Homotopy (s ≫ a) (s ≫ b) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm s)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Postcomposing a natural transformation `H : a ⟶ b` with a map `g`,
`g H : a ≫ g ⟶ b ≫ g`.
See more: Ben-Zvi–Nadler, Betti Geometric Langlands, §3.9, prose.
Catalogue: rt-def-tate-construction-equivariant-localization. -/
noncomputable def Homotopy.postcomp {X Y K : SSet.{u}} {a b : X ⟶ Y} (H : Homotopy a b)
    (g : Y ⟶ K) : Homotopy (a ≫ g) (b ≫ g) :=
  RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm g)
    (Subcomplex.isInitialBot.hom_ext _ _)

end Tate

end SSet
