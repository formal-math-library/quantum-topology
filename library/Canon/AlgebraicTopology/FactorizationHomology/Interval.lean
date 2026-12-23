import Canon.AlgebraicTopology.FactorizationHomology.DiskAlgebra
import Canon.AlgebraicTopology.FactorizationHomology.Marked
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Sigma.Order

open CategoryTheory MonoidalCategory MonObj MonoidalOpposite MonoidalLeftAction

noncomputable section

namespace SmoothMfldBd.Orientation

variable {n : ℕ} [NeZero n] {M : SmoothMfldBd n}

def neg (o : Orientation M) : Orientation M where
  sign x := -o.sign x
  sign_ne_zero x h := o.sign_ne_zero x (SignType.neg_eq_zero_iff.1 h)
  eventually_eq e he x hx := (o.eventually_eq e he x hx).mono fun y hy => by
    rw [neg_mul, neg_mul, hy]

end SmoothMfldBd.Orientation

def OrientedMfldBd.reverse {n : ℕ} [NeZero n] (M : OrientedMfldBd n) : OrientedMfldBd n :=
  ⟨M.toSmoothMfldBd, M.orientation.neg⟩

def BdDisc.reverseHalfSpace (n : ℕ) [NeZero n] : BdDisc n :=
  ⟨(OrientedMfldBd.halfSpace n).reverse, (BdDisc.halfSpace n).2⟩

namespace AssocRL

inductive Color
  | M
  | R
  | L
  deriving DecidableEq

def Admissible {I : Type} (σ : I → Color) : Color → (I → I → Prop) → Prop
  | .M, _ => ∀ i, σ i = .M
  | .R, le => ∀ i, σ i ≠ .L ∧ (σ i = .R → ∀ j, le i j)
  | .L, le => ∀ i, σ i ≠ .R ∧ (σ i = .L → ∀ j, le j i)

def Multimorphism {I : Type} [Finite I] (σ : I → Color) (c : Color) : Type :=
  {o : LinearOrder I // Admissible σ c (letI := o; fun i j => i ≤ j)}

def id (c : Color) : Multimorphism (fun _ : Unit => c) c :=
  ⟨inferInstance, by
    cases c
    · exact fun _ => rfl
    · exact fun _ => ⟨nofun, fun _ _ => le_of_eq (Subsingleton.elim _ _)⟩
    · exact fun _ => ⟨nofun, fun _ _ => le_of_eq (Subsingleton.elim _ _)⟩⟩

def comp {I : Type} [Finite I] {σ : I → Color} {c : Color} {J : I → Type} [∀ i, Finite (J i)]
    {τ : ∀ i, J i → Color} (f : Multimorphism σ c) (g : ∀ i, Multimorphism (τ i) (σ i)) :
    Multimorphism (fun p : Σ i, J i => τ p.1 p.2) c := by
  refine ⟨@Sigma.Lex.linearOrder I J f.1 (fun i => (g i).1), ?_⟩
  obtain ⟨o, hf⟩ := f
  let _ : LinearOrder I := o
  have hg : ∀ i c', σ i = c' → Admissible (τ i) c' (letI := (g i).1; fun a b => a ≤ b) :=
    fun i _ h => by subst h; exact (g i).2
  have hM : ∀ i a, σ i = .M → τ i a = .M := fun i a h => hg i _ h a
  cases c
  · exact fun ⟨i, a⟩ => hM i a (hf i)
  · rintro ⟨i, a⟩
    refine ⟨fun ha => (hf i).1 ?_, fun ha => ?_⟩ <;> cases hσ : σ i
    all_goals first | rfl | exact absurd (hM i a hσ) fun e => nomatch e.symm.trans ha | skip
    · have h := hg i _ hσ; exact absurd ha (h a).1
    · rintro ⟨j, b⟩
      have h := hg i _ hσ
      by_cases hij : i = j
      · subst hij; exact Sigma.Lex.right _ _ ((h a).2 ha b)
      · refine Sigma.Lex.left _ _ (lt_of_le_of_ne ((hf i).2 hσ j) ?_)
        first | exact hij | exact Ne.symm hij
    · exact absurd hσ (hf i).1
  · rintro ⟨i, a⟩
    refine ⟨fun ha => (hf i).1 ?_, fun ha => ?_⟩ <;> cases hσ : σ i
    all_goals first | rfl | exact absurd (hM i a hσ) fun e => nomatch e.symm.trans ha | skip
    · have h := hg i _ hσ; exact absurd ha (h a).1
    · exact absurd hσ (hf i).1
    · rintro ⟨j, b⟩
      have h := hg i _ hσ
      by_cases hij : i = j
      · subst hij; exact Sigma.Lex.right _ _ ((h a).2 ha b)
      · refine Sigma.Lex.left _ _ (lt_of_le_of_ne ((hf i).2 hσ j) ?_)
        first | exact hij | exact Ne.symm hij

variable (C : Type*) [Category C] [MonoidalCategory C]

structure Alg where
  alg : Mon C
  right : Mod Cᴹᵒᵖ (mop alg.X)
  left : Mod C alg.X
  rightUnit : 𝟙_ C ⟶ unmop right.X
  leftUnit : 𝟙_ C ⟶ left.X

variable {C}

@[ext]
structure Alg.Hom (X Y : Alg C) where
  alg : X.alg ⟶ Y.alg
  right : X.right.X ⟶ Y.right.X
  left : X.left.X ⟶ Y.left.X
  right_smul : γ[mop X.alg.X, X.right.X] ≫ right =
    (alg.hom.mop ⊗ₘ right) ≫ γ[mop Y.alg.X, Y.right.X]
  left_smul : γ[X.alg.X, X.left.X] ≫ left = (alg.hom ⊗ₘ left) ≫ γ[Y.alg.X, Y.left.X]
  rightUnit_comp : X.rightUnit ≫ right.unmop = Y.rightUnit
  leftUnit_comp : X.leftUnit ≫ left = Y.leftUnit

instance : Category (Alg C) where
  Hom := Alg.Hom
  id X := ⟨𝟙 _, 𝟙 _, 𝟙 _,
    by simp only [selfLeftAction_actionObj, Category.comp_id, Mon.id_hom', mop_id, tensorHom_id,
      id_whiskerRight, Category.id_comp],
    by simp only [selfLeftAction_actionObj, Category.comp_id, Mon.id_hom', tensorHom_id,
      id_whiskerRight, Category.id_comp],
    by simp only [unmop_id, Category.comp_id],
    by simp only [Category.comp_id]⟩
  comp f g := ⟨f.alg ≫ g.alg, f.right ≫ g.right, f.left ≫ g.left,
    by rw [← Category.assoc, f.right_smul, Category.assoc, g.right_smul, ← Category.assoc,
      tensorHom_comp_tensorHom] <;> rfl,
    by rw [← Category.assoc, f.left_smul, Category.assoc, g.left_smul, ← Category.assoc,
      tensorHom_comp_tensorHom] <;> rfl,
    by simp only [unmop_comp, reassoc_of% f.rightUnit_comp, g.rightUnit_comp],
    by simp only [reassoc_of% f.leftUnit_comp, g.leftUnit_comp]⟩
  id_comp _ := Alg.Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Alg.Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Alg.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

variable (C)

def ofAugmented : Over (Mon.trivial C) ⥤ Alg C where
  obj X :=
    { alg := X.left
      right := (Mod.comap X.hom.hom.mop).obj (Mod.regular (C := Cᴹᵒᵖ) (mop (𝟙_ C)))
      left := (Mod.comap X.hom.hom).obj (Mod.regular (C := C) (𝟙_ C))
      rightUnit := 𝟙 _
      leftUnit := 𝟙 _ }
  map {X Y} u :=
    have h : u.left.hom ≫ Y.hom.hom = X.hom.hom := congrArg Mon.Hom.hom (Over.w u)
    have h' : u.left.hom.mop ≫ Y.hom.hom.mop = X.hom.hom.mop := congrArg Quiver.Hom.mop h
    ⟨u.left, 𝟙 _, 𝟙 _,
      by
        have e : (X.hom.hom.mop ▷ mop (𝟙_ C) ≫ μ[mop (𝟙_ C)]) ≫ 𝟙 _ =
            (u.left.hom.mop ⊗ₘ 𝟙 _) ≫ Y.hom.hom.mop ▷ mop (𝟙_ C) ≫ μ[mop (𝟙_ C)] := by
          rw [← h']; simp only [comp_whiskerRight, tensorHom_id, Category.comp_id]
          exact Category.assoc _ _ _
        exact e,
      by
        have e : (X.hom.hom ▷ 𝟙_ C ≫ μ[𝟙_ C]) ≫ 𝟙 _ =
            (u.left.hom ⊗ₘ 𝟙 _) ≫ Y.hom.hom ▷ 𝟙_ C ≫ μ[𝟙_ C] := by
          rw [← h]; simp only [comp_whiskerRight, tensorHom_id, Category.comp_id]
          exact Category.assoc _ _ _
        exact e,
      Category.id_comp _, Category.id_comp _⟩
  map_id _ := Alg.Hom.ext rfl rfl rfl
  map_comp _ _ := Alg.Hom.ext rfl (Category.comp_id _).symm (Category.comp_id _).symm

end AssocRL

structure MarkedFinLinOrd where
  carrier : Type
  [linearOrder : LinearOrder carrier]
  [finite : Finite carrier]
  R : Set carrier
  L : Set carrier
  disjoint : Disjoint R L
  isBot_of_mem_R : ∀ r ∈ R, IsBot r
  isTop_of_mem_L : ∀ l ∈ L, IsTop l

attribute [instance] MarkedFinLinOrd.linearOrder MarkedFinLinOrd.finite

instance : Category MarkedFinLinOrd where
  Hom X Y := {f : X.carrier →o Y.carrier // Set.MapsTo f X.R Y.R ∧ Set.MapsTo f X.L Y.L}
  id _ := ⟨OrderHom.id, Set.mapsTo_id _, Set.mapsTo_id _⟩
  comp f g := ⟨g.1.comp f.1, g.2.1.comp f.2.1, g.2.2.comp f.2.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
