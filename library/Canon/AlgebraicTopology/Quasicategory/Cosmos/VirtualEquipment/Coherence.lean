import Canon.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment.FullSub

universe w v u

namespace CategoryTheory

namespace VirtualDoubleCategory

section Paths

variable {V : Type*} [Quiver V]

/-- Re-bracketing a concatenation of four paths: `((S A) N) B = S ((A N) B)`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem path_assoc₄ {a b c d e : V} (S : Quiver.Path a b) (A : Quiver.Path b c)
    (N : Quiver.Path c d) (B : Quiver.Path d e) :
    ((S.comp A).comp N).comp B = S.comp ((A.comp N).comp B) := by
  simp only [Quiver.Path.comp_assoc]

/-- Re-bracketing a concatenation of five paths: `(S ((A Q) B)) T = ((S A) Q) (B T)`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem path_assoc₅ {a b c d e f : V} (S : Quiver.Path a b) (A : Quiver.Path b c)
    (Q : Quiver.Path c d) (B : Quiver.Path d e) (T : Quiver.Path e f) :
    (S.comp ((A.comp Q).comp B)).comp T = ((S.comp A).comp Q).comp (B.comp T) := by
  simp only [Quiver.Path.comp_assoc]

end Paths

variable {C : Type u} [Category.{v} C] {D : VirtualDoubleCategory.{w} C}

/-- The row `(id_A, ν, id_B)` of identity cells on `A` and `B` with the cell `ν : Q ⇒ X` between
them, from `A ⨰ Q ⨰ B` to `A ⨰ X ⨰ B`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def substRow {x₀ x₁ x₂ x₃ : C} (A : HorPath D.Hor x₀ x₁) {Q : HorPath D.Hor x₁ x₂}
    {X : D.Hor x₁ x₂} (ν : D.GlobularCell Q X) (B : HorPath D.Hor x₂ x₃) :
    Row D.Cell ((A.comp (Quiver.Path.comp .nil Q)).comp B) (𝟙 x₀) (𝟙 x₃)
      ((A.comp (.cons .nil X)).comp B) :=
  ((Row.id D.id A).append ((Row.nil (𝟙 x₁)).snoc ν)).append (Row.id D.id B)

/-- The substituted cell `μ ∘ (id_A, ν, id_B) : A ⨰ Q ⨰ B ⇒ E` of `μ : A ⨰ X ⨰ B ⇒ E` and
`ν : Q ⇒ X`, as a globular cell (the cast only removes `𝟙 ≫ 𝟙` and `nil ++ Q`).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def substCell {x₀ x₁ x₂ x₃ : C} (A : HorPath D.Hor x₀ x₁) (B : HorPath D.Hor x₂ x₃)
    {Q : HorPath D.Hor x₁ x₂} {X : D.Hor x₁ x₂} {E : D.Hor x₀ x₃}
    (μ : D.GlobularCell ((A.comp (.cons .nil X)).comp B) E) (ν : D.GlobularCell Q X) :
    D.GlobularCell ((A.comp Q).comp B) E :=
  cast ((congrArg (fun P => D.Cell ((A.comp P).comp B) (𝟙 x₀ ≫ 𝟙 x₀) (𝟙 x₃ ≫ 𝟙 x₃) E)
    (Quiver.Path.nil_comp Q)).trans (by simp only [Category.comp_id]))
    (D.comp μ (substRow A ν B))

/-- The substituted cell is the composite `μ ∘ (id_A, ν, id_B)`, up to the change of indices.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem substCell_heq {x₀ x₁ x₂ x₃ : C} (A : HorPath D.Hor x₀ x₁) (B : HorPath D.Hor x₂ x₃)
    {Q : HorPath D.Hor x₁ x₂} {X : D.Hor x₁ x₂} {E : D.Hor x₀ x₃}
    (μ : D.GlobularCell ((A.comp (.cons .nil X)).comp B) E) (ν : D.GlobularCell Q X) :
    HEq (substCell A B μ ν) (D.comp μ (substRow A ν B)) :=
  cast_heq _ _

/-- A row of rows over `(id_S, μ, id_T)` whose row over `μ` is a given row `ρ`, the others
identity cells: it flattens to `(id_S, ρ, id_T)`, and composing along it gives
`(id_S, γ, id_T)` for any globular `γ` equal to `μ ∘ ρ`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Rows.exists_subst {y₀ x₀ x₃ y₁ : C} (S : HorPath D.Hor y₀ x₀)
    (T : HorPath D.Hor x₃ y₁) {P : HorPath D.Hor x₀ x₃} {E : D.Hor x₀ x₃}
    (μ : D.GlobularCell P E) {R R' : HorPath D.Hor x₀ x₃} (ρ : Row D.Cell R (𝟙 x₀) (𝟙 x₃) P)
    (γ : D.GlobularCell R' E) (hR : R = R') (hγ : HEq (D.comp μ ρ) γ) :
    ∃ σ : Rows (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ)).append (Row.id D.id T))
        ((S.comp (Quiver.Path.comp .nil R)).comp T) (𝟙 y₀) (𝟙 y₁),
      HEq σ.flatten (((Row.id D.id S).append ρ).append (Row.id D.id T)) ∧
        HEq (σ.map D.comp)
          (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc γ)).append (Row.id D.id T)) := by
  subst hR
  obtain ⟨σS, hSf, hSm⟩ := Rows.exists_idRows (D := D) S
  obtain ⟨σT, hTf, hTm⟩ := Rows.exists_idRows (D := D) T
  let σμ : Rows ((Row.nil (𝟙 x₀)).snoc μ) (Quiver.Path.comp .nil R) (𝟙 x₀) (𝟙 x₃) :=
    (Rows.nil (f := 𝟙 x₀) (𝟙 x₀)).snoc ρ
  obtain ⟨σ₁, h1f, h1m⟩ := Rows.exists_append σS σμ
  obtain ⟨σ, hf, hm⟩ := Rows.exists_append σ₁ σT
  refine ⟨σ, ?_, ?_⟩
  · refine hf.trans ?_
    refine (Row.append_heq rfl rfl h1f rfl rfl (heq_of_eq hTf)).trans ?_
    exact Row.append_heq (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp _))
      (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp _))
      (Row.append_heq rfl rfl (heq_of_eq hSf) (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp _)
        (Row.nil_append_heq (𝟙 x₀) ρ)) rfl rfl HEq.rfl
  · refine hm.trans ?_
    refine Row.append_heq_vert rfl rfl (Category.comp_id _) (Category.comp_id _) ?_ rfl rfl
      (Category.comp_id _) hTm
    refine h1m.trans ?_
    exact Row.append_heq_vert rfl rfl (Category.comp_id _) (Category.comp_id _) hSm rfl rfl
      (Category.comp_id _) (Row.nil_snoc_heq (D := D) rfl (Category.comp_id _)
        (Category.comp_id _) hγ)

/-- Identity rows on `S` and `T` around the row `(id_A, ν, id_B)` make the row
`(id_{S A}, ν, id_{B T})`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem substRow_reassoc {y₀ x₀ x₁ x₂ x₃ y₁ : C} (S : HorPath D.Hor y₀ x₀)
    (A : HorPath D.Hor x₀ x₁) {Q : HorPath D.Hor x₁ x₂} {X : D.Hor x₁ x₂}
    (ν : D.GlobularCell Q X) (B : HorPath D.Hor x₂ x₃) (T : HorPath D.Hor x₃ y₁) :
    HEq (((Row.id D.id S).append (substRow A ν B)).append (Row.id D.id T))
      (substRow (S.comp A) ν (B.comp T)) := by
  unfold substRow
  refine HEq.symm ?_
  refine (Row.append_heq rfl rfl (Row.append_heq rfl rfl
    (heq_of_eq (Row.id_append_id (D := D) S A).symm) rfl rfl HEq.rfl) rfl rfl
    (heq_of_eq (Row.id_append_id (D := D) B T).symm)).trans ?_
  refine (Row.append_assoc_heq _ _ _).symm.trans ?_
  refine Row.append_heq (path_assoc₄ S A _ B) (path_assoc₄ S A _ B) ?_ rfl rfl HEq.rfl
  refine (Row.append_heq (Quiver.Path.comp_assoc S A _) (Quiver.Path.comp_assoc S A _)
    (Row.append_assoc_heq _ _ _) rfl rfl HEq.rfl).trans ?_
  exact Row.append_assoc_heq _ _ _

/-- Lemma 8.3.3 (i), one substitution: if `ν : Q ⇒ X` and `μ : A ⨰ X ⨰ B ⇒ E` exhibit composites,
then `μ ∘ (id_A, ν, id_B) : A ⨰ Q ⨰ B ⇒ E` exhibits `E` as a composite of `A ⨰ Q ⨰ B`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem isComposite_subst {x₀ x₁ x₂ x₃ : C} (A : HorPath D.Hor x₀ x₁)
    (B : HorPath D.Hor x₂ x₃) {Q : HorPath D.Hor x₁ x₂} {X : D.Hor x₁ x₂} {E : D.Hor x₀ x₃}
    {μ : D.GlobularCell ((A.comp (.cons .nil X)).comp B) E} (hμ : D.IsComposite μ)
    {ν : D.GlobularCell Q X} (hν : D.IsComposite ν) :
    D.IsComposite (substCell A B μ ν) := by
  intro y₀ y₁ y₀' y₁' S T H f g α
  have e₁ : (S.comp ((A.comp Q).comp B)).comp T = ((S.comp A).comp Q).comp (B.comp T) :=
    path_assoc₅ S A Q B T
  have e₂ : ((S.comp A).comp (.cons .nil X)).comp (B.comp T) =
      (S.comp ((A.comp (.cons .nil X)).comp B)).comp T :=
    (path_assoc₅ S A (.cons .nil X) B T).symm
  have hR : (A.comp (Quiver.Path.comp .nil Q)).comp B = (A.comp Q).comp B :=
    congrArg (fun P => (A.comp P).comp B) (Quiver.Path.nil_comp Q)
  have pS : (S.comp (Quiver.Path.comp .nil ((A.comp (Quiver.Path.comp .nil Q)).comp B))).comp T =
      ((S.comp A).comp (Quiver.Path.comp .nil Q)).comp (B.comp T) :=
    (congrArg (fun P => (S.comp P).comp T) (Quiver.Path.nil_comp _)).trans
      (path_assoc₅ S A _ B T)
  have pT : (S.comp (Quiver.Path.comp .nil ((A.comp (.cons .nil X)).comp B))).comp T =
      ((S.comp A).comp (.cons .nil X)).comp (B.comp T) :=
    (congrArg (fun P => (S.comp P).comp T) (Quiver.Path.nil_comp _)).trans
      (path_assoc₅ S A _ B T)
  obtain ⟨β₁, hβ₁, hu₁⟩ :=
    hν (S.comp A) (B.comp T) (cast (congrArg (fun P => D.Cell P f g H) e₁) α)
  obtain ⟨β, hβ, hu⟩ := hμ S T (cast (congrArg (fun P => D.Cell P f g H) e₂) β₁)
  obtain ⟨σ, hf, hm⟩ := Rows.exists_subst S T μ (substRow A ν B) (substCell A B μ ν) hR
    (substCell_heq A B μ ν).symm
  have F1 := hf.trans (substRow_reassoc S A ν B T)
  have chain : ∀ β' : D.Cell ((S.comp (.cons .nil E)).comp T) f g H,
      HEq (D.comp (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ)).append
        (Row.id D.id T))) σ.flatten)
        (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc (substCell A B μ ν))).append
          (Row.id D.id T))) := fun β' =>
    (D.assoc β' _ σ).trans (comp_heq_vert (D := D)
      (congrArg (fun P => (S.comp (Quiver.Path.comp .nil P)).comp T) hR) rfl
      (Category.comp_id _) (Category.comp_id _) rfl rfl HEq.rfl hm)
  refine ⟨β, ?_, fun β' hβ' => ?_⟩
  · refine (chain β).symm.trans ?_
    refine (comp_heq_vert (D := D) pS pT rfl rfl (Category.id_comp f)
      (Category.id_comp g) (hβ.trans (cast_heq _ _)) F1).trans ?_
    exact hβ₁.trans (cast_heq _ _)
  · have hγ : HEq (D.comp (cast ((congrArg (fun P => D.Cell P (𝟙 y₀ ≫ f) (𝟙 y₁ ≫ g) H) pT).trans
        (by simp only [Category.id_comp])) (D.comp β' (((Row.id D.id S).append
          ((Row.nil (𝟙 x₀)).snoc μ)).append (Row.id D.id T))) :
            D.Cell (((S.comp A).comp (.cons .nil X)).comp (B.comp T)) f g H)
        (substRow (S.comp A) ν (B.comp T))) (cast (congrArg (fun P => D.Cell P f g H) e₁) α) := by
      refine (comp_heq_vert (D := D) pS.symm pT.symm rfl rfl
        (Category.id_comp f).symm (Category.id_comp g).symm (cast_heq _ _) F1.symm).trans ?_
      exact ((chain β').trans hβ').trans (cast_heq _ _).symm
    have e := hu₁ _ hγ
    refine hu β' ?_
    exact ((cast_heq _ _).symm.trans (heq_of_eq e)).trans (cast_heq _ _).symm

/-- The composite `A ⨰ Q ⨰ B ⇒ E` obtained by substituting a composite `ν` of `Q` into a
composite `c` of `A ⨰ ν ⨰ B` (Lemma 8.3.3 (i)): same arrow `E`, cell `c ∘ (id_A, ν, id_B)`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def Composite.subst {x₀ x₁ x₂ x₃ : C} (A : HorPath D.Hor x₀ x₁) (B : HorPath D.Hor x₂ x₃)
    {Q : HorPath D.Hor x₁ x₂} (ν : D.Composite Q)
    (c : D.Composite ((A.comp (.cons .nil ν.obj)).comp B)) :
    D.Composite ((A.comp Q).comp B) where
  obj := c.obj
  cell := substCell A B c.cell ν.cell
  isComposite := isComposite_subst A B c.isComposite ν.isComposite

/-- Substituting one composite `ν` into two composites `c`, `c'` of `A ⨰ ν ⨰ B` does not change
their comparison cell.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.3.2.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, after Definition
2.4; Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Composite.compare_subst {x₀ x₁ x₂ x₃ : C} (A : HorPath D.Hor x₀ x₁)
    (B : HorPath D.Hor x₂ x₃) {Q : HorPath D.Hor x₁ x₂} (ν : D.Composite Q)
    (c c' : D.Composite ((A.comp (.cons .nil ν.obj)).comp B)) :
    (Composite.subst A B ν c).compare (Composite.subst A B ν c') = c.compare c' := by
  refine (Composite.compare_unique (Composite.subst A B ν c) (Composite.subst A B ν c')
    (c.compare c') ?_).symm
  let σ : Rows ((Row.nil (𝟙 x₀)).snoc c.cell)
      (Quiver.Path.comp .nil ((A.comp (Quiver.Path.comp .nil Q)).comp B)) (𝟙 x₀) (𝟙 x₃) :=
    (Rows.nil (f := 𝟙 x₀) (𝟙 x₀)).snoc (substRow A ν.cell B)
  refine (comp_heq_vert (D := D) (congrArg (fun P => Quiver.Path.comp .nil ((A.comp P).comp B))
      (Quiver.Path.nil_comp Q).symm) rfl
    (Category.comp_id _).symm (Category.comp_id _).symm rfl rfl HEq.rfl
    (Row.nil_snoc_heq (D := D) (congrArg (fun P => (A.comp P).comp B)
      (Quiver.Path.nil_comp Q).symm) (Category.comp_id _).symm
      (Category.comp_id _).symm (substCell_heq A B c.cell ν.cell))).trans ?_
  refine (D.assoc (c.compare c') ((Row.nil (𝟙 x₀)).snoc c.cell) σ).symm.trans ?_
  refine (comp_heq_vert (D := D) (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp _) rfl rfl
    (Category.comp_id _) (Category.comp_id _) (Composite.compare_spec c c')
    (Row.nil_append_heq (𝟙 x₀) _)).trans ?_
  exact (substCell_heq A B c'.cell ν.cell).symm

/-- Two composites of one sequence with the same arrow and the same cell (up to `HEq`) are equal.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2, Observation 4.3.5; Riehl–Verity, Infinity category theory from scratch, Theorem
4.3.12; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Composite.ext_heq {a b : C} {Es : HorPath D.Hor a b} {c c' : D.Composite Es}
    (h₀ : c.obj = c'.obj) (h : HEq c.cell c'.cell) : c = c' := by
  cases c
  cases c'
  cases h₀
  cases eq_of_heq h
  rfl

/-- Comparison cells of equal composites are equal.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.3.2.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, after Definition
2.4; Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Composite.compare_congr {a b : C} {Es : HorPath D.Hor a b} {c₁ c₁' c₂ c₂' : D.Composite Es}
    (h₁ : c₁ = c₁') (h₂ : c₂ = c₂') : HEq (c₁.compare c₂) (c₁'.compare c₂') := by
  subst h₁ h₂
  rfl

/-- The identity cell `id_X` as a composite of the one-term sequence `X`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2, Observation 4.3.5; Riehl–Verity, Infinity category theory from scratch, Theorem
4.3.12; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def Composite.ofId {a b : C} (X : D.Hor a b) : D.Composite (.cons .nil X) :=
  ⟨X, D.id X, isComposite_id X⟩

/-- Substituting the identity composite of `X` into a composite of `A ⨰ X ⨰ B` gives it back.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Composite.subst_ofId {x₀ x₁ x₂ x₃ : C} (A : HorPath D.Hor x₀ x₁)
    (B : HorPath D.Hor x₂ x₃) {X : D.Hor x₁ x₂}
    (c : D.Composite ((A.comp (.cons .nil X)).comp B)) :
    Composite.subst A B (Composite.ofId X) c = c := by
  have hrow : substRow A (D.id X) B = Row.id D.id ((A.comp (.cons .nil X)).comp B) :=
    (congrArg (fun r => Row.append r (Row.id D.id B))
      (Row.id_append_id (D := D) A (.cons .nil X))).trans (Row.id_append_id _ B)
  exact Composite.ext_heq rfl ((substCell_heq A B c.cell (D.id X)).trans
    ((heq_of_eq (congrArg (D.comp c.cell) hrow)).trans (D.comp_id c.cell)))

/-- Appending a cell respects changes of all indices, the source of the cell included.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.snoc_heq_all {x y y' u v v' : C} {S S' : HorPath D.Hor x y}
    {P P' : HorPath D.Hor y y'} {T : HorPath D.Hor u v} {F : D.Hor v v'} {f f' : x ⟶ u}
    {g g' : y ⟶ v} {h h' : y' ⟶ v'} (hS : S = S') (hP : P = P') (hf : f = f') (hg : g = g')
    (hh : h = h') {ρ : Row D.Cell S f g T} {ρ' : Row D.Cell S' f' g' T} (hρ : HEq ρ ρ')
    {α : D.Cell P g h F} {α' : D.Cell P' g' h' F} (hα : HEq α α') :
    HEq (ρ.snoc α) (ρ'.snoc α') := by
  subst hS hP hf hg hh
  cases eq_of_heq hρ
  cases eq_of_heq hα
  rfl

/-- The row `(ν, id_I)` of a substitution with empty left context is the two-cell row.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem substRow_right {x₀ x₁ x₂ : C} {Q : HorPath D.Hor x₀ x₁} {X : D.Hor x₀ x₁}
    (ν : D.GlobularCell Q X) (I : D.Hor x₁ x₂) :
    HEq (substRow .nil ν (.cons .nil I)) (((Row.nil (𝟙 x₀)).snoc ν).snoc (D.id I)) :=
  (Row.append_snoc_heq ((Row.nil (𝟙 x₀)).append ((Row.nil (𝟙 x₀)).snoc ν)) (Row.nil (𝟙 x₁))
    (D.id I)).trans (Row.snoc_heq (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp _)
      (Row.nil_append_heq (𝟙 x₀) ((Row.nil (𝟙 x₀)).snoc ν)) (D.id I))

/-- The row `(id_F, ν)` of a substitution with empty right context is the two-cell row.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem substRow_left {x₀ x₁ x₂ : C} (F : D.Hor x₀ x₁) {Q : HorPath D.Hor x₁ x₂}
    {X : D.Hor x₁ x₂} (ν : D.GlobularCell Q X) :
    HEq (substRow (.cons .nil F) ν .nil) (((Row.nil (𝟙 x₀)).snoc (D.id F)).snoc ν) :=
  Row.append_snoc_heq ((Row.nil (𝟙 x₀)).snoc (D.id F)) (Row.nil (𝟙 x₁)) ν

/-- Substitution is associative: substituting `ν'` into `ν` and the result into `μ` is
substituting `ν` into `μ` and then `ν'` into the result.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem substCell_substCell {x₀ x₁ x₂ x₃ x₄ x₅ : C} (A : HorPath D.Hor x₀ x₁)
    (B : HorPath D.Hor x₄ x₅) (A' : HorPath D.Hor x₁ x₂) (B' : HorPath D.Hor x₃ x₄)
    {X : D.Hor x₁ x₄} {Y : D.Hor x₂ x₃} {Q' : HorPath D.Hor x₂ x₃} {E : D.Hor x₀ x₅}
    (μ : D.GlobularCell ((A.comp (.cons .nil X)).comp B) E)
    (ν : D.GlobularCell ((A'.comp (.cons .nil Y)).comp B') X) (ν' : D.GlobularCell Q' Y)
    (μν : D.GlobularCell (((A.comp A').comp (.cons .nil Y)).comp (B'.comp B)) E)
    (hμν : HEq μν (substCell A B μ ν)) :
    HEq (substCell A B μ (substCell A' B' ν ν')) (substCell (A.comp A') (B'.comp B) μν ν') := by
  have hR : (A'.comp (Quiver.Path.comp .nil Q')).comp B' = (A'.comp Q').comp B' :=
    congrArg (fun P => (A'.comp P).comp B') (Quiver.Path.nil_comp Q')
  obtain ⟨σ, hf, hm⟩ := Rows.exists_subst A B ν (substRow A' ν' B') (substCell A' B' ν ν') hR
    (substCell_heq A' B' ν ν').symm
  refine (substCell_heq A B μ _).trans ?_
  refine (comp_heq_vert (D := D)
    (congrArg (fun P => (A.comp (Quiver.Path.comp .nil P)).comp B) hR.symm) rfl
    (Category.comp_id _).symm (Category.comp_id _).symm rfl rfl HEq.rfl hm.symm).trans ?_
  refine (D.assoc μ (substRow A ν B) σ).symm.trans ?_
  refine (comp_heq_vert (D := D)
    ((congrArg (fun P => (A.comp P).comp B) (Quiver.Path.nil_comp _)).trans
      (path_assoc₅ A A' _ B' B))
    ((congrArg (fun P => (A.comp P).comp B) (Quiver.Path.nil_comp _)).trans
      (path_assoc₅ A A' _ B' B)) rfl rfl (Category.comp_id _) (Category.comp_id _)
    ((substCell_heq A B μ ν).symm.trans hμν.symm)
    (hf.trans (substRow_reassoc A A' ν' B' B))).trans ?_
  exact (substCell_heq _ _ μν ν').symm

/-- Substitutions into the two places of a binary cell commute: substituting `ν : Q ⇒ X` and
`ν' : Q' ⇒ Y` into `μ : X ⨰ Y ⇒ E`, in either order, gives the same cell `μ ∘ (ν, ν')`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem substCell_comm {x₀ x₁ x₂ : C} {X : D.Hor x₀ x₁} {Y : D.Hor x₁ x₂}
    {Q : HorPath D.Hor x₀ x₁} {Q' : HorPath D.Hor x₁ x₂} {E : D.Hor x₀ x₂}
    (μ : D.GlobularCell (.cons (.cons .nil X) Y) E) (ν : D.GlobularCell Q X)
    (ν' : D.GlobularCell Q' Y) (μ₁ : D.GlobularCell ((Q.comp (.cons .nil Y)).comp .nil) E)
    (h₁ : HEq μ₁ (substCell (D := D) (X := X) .nil (.cons .nil Y) μ ν))
    (μ₂ : D.GlobularCell ((Quiver.Path.comp .nil (.cons .nil X)).comp Q') E)
    (h₂ : HEq μ₂ (substCell (D := D) (X := Y) (.cons .nil X) .nil μ ν')) :
    HEq (substCell Q .nil μ₁ ν') (substCell .nil Q' μ₂ ν) := by
  let PX : HorPath D.Hor x₀ x₁ := .cons .nil X
  let PY : HorPath D.Hor x₁ x₂ := .cons .nil Y
  let ρ₁ : Row D.Cell ((Quiver.Path.comp .nil Q).comp PY) (𝟙 x₀) (𝟙 x₂)
      (.cons (.cons .nil X) Y) :=
    ((Row.nil (𝟙 x₀)).snoc ν).snoc (D.id Y)
  let ρ₂ : Row D.Cell ((Quiver.Path.comp .nil PX).comp Q') (𝟙 x₀) (𝟙 x₂)
      (.cons (.cons .nil X) Y) :=
    ((Row.nil (𝟙 x₀)).snoc (D.id X)).snoc ν'
  let σ₁ : Rows ρ₁ ((Quiver.Path.comp .nil Q).comp (Quiver.Path.comp .nil Q')) (𝟙 x₀) (𝟙 x₂) :=
    ((Rows.nil (f := 𝟙 x₀) (𝟙 x₀)).snoc (Row.id D.id Q)).snoc ((Row.nil (𝟙 x₁)).snoc ν')
  let σ₂ : Rows ρ₂ ((Quiver.Path.comp .nil (Quiver.Path.comp .nil Q)).comp Q') (𝟙 x₀) (𝟙 x₂) :=
    ((Rows.nil (f := 𝟙 x₀) (𝟙 x₀)).snoc ((Row.nil (𝟙 x₀)).snoc ν)).snoc (Row.id D.id Q')
  have hμ₁ : HEq μ₁ (D.comp μ ρ₁) :=
    h₁.trans ((substCell_heq (X := X) .nil PY μ ν).trans (comp_heq_vert (D := D)
      (congrArg (fun P => P.comp PY) (Quiver.Path.nil_comp _)) rfl rfl rfl rfl rfl HEq.rfl
      (substRow_right ν Y)))
  have hμ₂ : HEq μ₂ (D.comp μ ρ₂) :=
    h₂.trans ((substCell_heq (X := Y) PX .nil μ ν').trans (comp_heq_vert (D := D)
      (congrArg (fun P => PX.comp P) (Quiver.Path.nil_comp _)) rfl rfl rfl rfl rfl HEq.rfl
      (substRow_left X ν')))
  have hρ₁ : HEq (substRow Q ν' .nil) σ₁.flatten :=
    (HEq.rfl : HEq (substRow Q ν' .nil) ((Row.id D.id Q).append ((Row.nil (𝟙 x₁)).snoc ν'))).trans
      (Row.append_heq (Quiver.Path.nil_comp Q).symm (Quiver.Path.nil_comp Q).symm
        (Row.nil_append_heq (𝟙 x₀) (Row.id D.id Q)).symm rfl rfl HEq.rfl)
  have lhs : HEq (substCell Q .nil μ₁ ν') (D.comp μ (((Row.nil (𝟙 x₀)).snoc ν).snoc ν')) := by
    refine (substCell_heq Q .nil μ₁ ν').trans ?_
    refine (comp_heq_vert (D := D)
      (congrArg (fun P => P.comp (Quiver.Path.comp .nil Q')) (Quiver.Path.nil_comp Q).symm)
      (congrArg (fun P => P.comp PY) (Quiver.Path.nil_comp Q).symm) rfl rfl
      (Category.comp_id _).symm (Category.comp_id _).symm hμ₁ hρ₁).trans ?_
    refine (D.assoc μ ρ₁ σ₁).trans ?_
    exact comp_heq_vert (D := D)
      (congrArg (fun P => (Quiver.Path.comp .nil Q).comp P) (Quiver.Path.nil_comp Q')) rfl
      (Category.comp_id _) (Category.comp_id _) rfl rfl HEq.rfl
      (Row.snoc_heq_all (D := D) rfl (Quiver.Path.nil_comp Q') (Category.comp_id _)
        (Category.comp_id _) (Category.comp_id _)
        (Row.nil_snoc_heq (D := D) rfl (Category.comp_id _) (Category.comp_id _) (D.comp_id ν))
        (D.id_comp ν'))
  have rhs : HEq (substCell .nil Q' μ₂ ν) (D.comp μ (((Row.nil (𝟙 x₀)).snoc ν).snoc ν')) := by
    refine (substCell_heq .nil Q' μ₂ ν).trans ?_
    refine (comp_heq_vert (D := D) rfl rfl rfl rfl (Category.comp_id _).symm
      (Category.comp_id _).symm hμ₂ (HEq.rfl : HEq (substRow .nil ν Q') σ₂.flatten)).trans ?_
    refine (D.assoc μ ρ₂ σ₂).trans ?_
    exact comp_heq_vert (D := D)
      (congrArg (fun P => P.comp Q') (Quiver.Path.nil_comp _)) rfl
      (Category.comp_id _) (Category.comp_id _) rfl rfl HEq.rfl
      (Row.snoc_heq_all (D := D) (Quiver.Path.nil_comp _) rfl (Category.comp_id _)
        (Category.comp_id _) (Category.comp_id _)
        (Row.nil_snoc_heq (D := D) (Quiver.Path.nil_comp Q) (Category.comp_id _)
          (Category.comp_id _) (D.id_comp ν))
        (D.comp_id ν'))
  exact lhs.trans rhs.symm

/-- Right whiskering of a comparison cell is a comparison cell: for composites `c`, `c'` of `Es`,
`compare c c' ▷ I` compares the composites of `Es ⨰ I` obtained by substituting `c`, `c'` into
the chosen composites `c ⊗ I`, `c' ⊗ I`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whiskerRight_compare
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r : D.HorizontalBicategoryData U M} {Es : HorPath D.Hor p.as q.as}
    (c c' : D.Composite Es) (I : q ⟶ r) :
    HorizontalBicategoryData.whiskerRight (F := c.obj) (G := c'.obj) (c.compare c') I =
      (Composite.subst .nil (.cons .nil I) c (M c.obj I)).compare
        (Composite.subst .nil (.cons .nil I) c' (M c'.obj I)) := by
  let θ := c.compare c'
  let PI : HorPath D.Hor q.as r.as := .cons .nil I
  let ρ := substRow .nil c.cell PI
  let σ : Rows ((Row.nil (𝟙 p.as)).snoc (M c.obj I).cell)
      (Quiver.Path.comp .nil
        ((Quiver.Path.comp .nil (Quiver.Path.comp .nil Es)).comp PI))
      (𝟙 p.as) (𝟙 r.as) :=
    (Rows.nil (f := 𝟙 p.as) (𝟙 p.as)).snoc ρ
  let τ : Rows (((Row.nil (𝟙 p.as)).snoc θ).snoc (D.id I))
      ((Quiver.Path.comp .nil (Quiver.Path.comp .nil Es)).comp
        (Quiver.Path.comp .nil PI)) (𝟙 p.as) (𝟙 r.as) :=
    ((Rows.nil (f := 𝟙 p.as) (𝟙 p.as)).snoc ((Row.nil (𝟙 p.as)).snoc c.cell)).snoc
      ((Row.nil (𝟙 q.as)).snoc (D.id I))
  have hτ : HEq τ.flatten (((Row.nil (𝟙 p.as)).snoc c.cell).snoc (D.id I)) :=
    (Row.append_snoc_heq ((Row.nil (𝟙 p.as)).append ((Row.nil (𝟙 p.as)).snoc c.cell))
      (Row.nil (𝟙 q.as)) (D.id I)).trans (Row.snoc_heq (Quiver.Path.nil_comp _)
        (Quiver.Path.nil_comp _) (Row.nil_append_heq (𝟙 p.as) ((Row.nil (𝟙 p.as)).snoc c.cell))
        (D.id I))
  refine (Composite.compare_unique (Composite.subst .nil (.cons .nil I) c (M c.obj I))
    (Composite.subst .nil (.cons .nil I) c' (M c'.obj I))
    (HorizontalBicategoryData.whiskerRight (F := c.obj) (G := c'.obj) θ I) ?_)
  refine (comp_heq_vert (D := D)
    (congrArg (fun P => Quiver.Path.comp .nil ((Quiver.Path.comp .nil P).comp PI))
      (Quiver.Path.nil_comp Es).symm) rfl
    (Category.comp_id _).symm (Category.comp_id _).symm rfl rfl HEq.rfl
    (Row.nil_snoc_heq (D := D)
      (congrArg (fun P => (Quiver.Path.comp .nil P).comp PI) (Quiver.Path.nil_comp Es).symm)
      (Category.comp_id _).symm (Category.comp_id _).symm
      (substCell_heq (X := c.obj) .nil PI (M c.obj I).cell c.cell))).trans ?_
  refine (D.assoc _ ((Row.nil (𝟙 p.as)).snoc (M c.obj I).cell) σ).symm.trans ?_
  refine (comp_heq_vert (D := D) (Quiver.Path.nil_comp _) rfl rfl rfl rfl rfl
    (hcomp_pasting (M c.obj I) (M c'.obj I) (((Row.nil (𝟙 p.as)).snoc θ).snoc (D.id I)))
    ((Row.nil_append_heq (𝟙 p.as) ρ).trans ((substRow_right c.cell I).trans hτ.symm))).trans ?_
  refine (D.assoc (M c'.obj I).cell _ τ).trans ?_
  refine (comp_heq_vert (D := D) (congrArg (fun P => P.comp PI)
      (Quiver.Path.nil_comp _)) rfl (Category.comp_id _) (Category.comp_id _) rfl rfl HEq.rfl
    (Row.snoc_heq_all (D := D) (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp _)
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (Row.nil_snoc_heq (D := D) (Quiver.Path.nil_comp Es) (Category.comp_id _)
        (Category.comp_id _) (Composite.compare_spec c c'))
      (D.id_comp (D.id I)))).trans ?_
  refine (comp_heq_vert (D := D)
    (congrArg (fun P => (Quiver.Path.comp .nil P).comp PI)
      (Quiver.Path.nil_comp Es).symm) rfl rfl rfl rfl rfl HEq.rfl
    (substRow_right c'.cell I).symm).trans ?_
  exact (substCell_heq (X := c'.obj) .nil PI (M c'.obj I).cell c'.cell).symm

/-- Left whiskering of a comparison cell is a comparison cell: for composites `c`, `c'` of `Es`,
`F ◁ compare c c'` compares the composites of `F ⨰ Es` obtained by substituting `c`, `c'` into
the chosen composites `F ⊗ c`, `F ⊗ c'`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whiskerLeft_compare
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r : D.HorizontalBicategoryData U M} {Es : HorPath D.Hor q.as r.as} (F : p ⟶ q)
    (c c' : D.Composite Es) :
    HorizontalBicategoryData.whiskerLeft (G := c.obj) (H := c'.obj) F (c.compare c') =
      (Composite.subst (.cons .nil F) .nil c (M F c.obj)).compare
        (Composite.subst (.cons .nil F) .nil c' (M F c'.obj)) := by
  let θ := c.compare c'
  let ρ := substRow (.cons .nil F) c.cell .nil
  let PF : HorPath D.Hor p.as q.as := .cons .nil F
  let σ : Rows ((Row.nil (𝟙 p.as)).snoc (M F c.obj).cell)
      (Quiver.Path.comp .nil ((PF.comp (Quiver.Path.comp .nil Es)).comp .nil))
      (𝟙 p.as) (𝟙 r.as) :=
    (Rows.nil (f := 𝟙 p.as) (𝟙 p.as)).snoc ρ
  let τ : Rows (((Row.nil (𝟙 p.as)).snoc (D.id F)).snoc θ)
      ((Quiver.Path.comp .nil (Quiver.Path.comp .nil PF)).comp
        (Quiver.Path.comp .nil Es)) (𝟙 p.as) (𝟙 r.as) :=
    ((Rows.nil (f := 𝟙 p.as) (𝟙 p.as)).snoc ((Row.nil (𝟙 p.as)).snoc (D.id F))).snoc
      ((Row.nil (𝟙 q.as)).snoc c.cell)
  have hτ : HEq τ.flatten (((Row.nil (𝟙 p.as)).snoc (D.id F)).snoc c.cell) :=
    (Row.append_snoc_heq ((Row.nil (𝟙 p.as)).append ((Row.nil (𝟙 p.as)).snoc (D.id F)))
      (Row.nil (𝟙 q.as)) c.cell).trans (Row.snoc_heq (Quiver.Path.nil_comp _)
        (Quiver.Path.nil_comp _)
        (Row.nil_append_heq (𝟙 p.as) ((Row.nil (𝟙 p.as)).snoc (D.id F))) c.cell)
  refine (Composite.compare_unique (Composite.subst (.cons .nil F) .nil c (M F c.obj))
    (Composite.subst (.cons .nil F) .nil c' (M F c'.obj))
    (HorizontalBicategoryData.whiskerLeft (G := c.obj) (H := c'.obj) F θ) ?_)
  refine (comp_heq_vert (D := D)
    (congrArg (fun P => Quiver.Path.comp .nil ((PF.comp P).comp .nil))
      (Quiver.Path.nil_comp Es).symm) rfl
    (Category.comp_id _).symm (Category.comp_id _).symm rfl rfl HEq.rfl
    (Row.nil_snoc_heq (D := D)
      (congrArg (fun P => (PF.comp P).comp .nil) (Quiver.Path.nil_comp Es).symm)
      (Category.comp_id _).symm (Category.comp_id _).symm
      (substCell_heq (X := c.obj) PF .nil (M F c.obj).cell c.cell))).trans ?_
  refine (D.assoc _ ((Row.nil (𝟙 p.as)).snoc (M F c.obj).cell) σ).symm.trans ?_
  refine (comp_heq_vert (D := D) (Quiver.Path.nil_comp _) rfl rfl rfl rfl rfl
    (hcomp_pasting (M F c.obj) (M F c'.obj) (((Row.nil (𝟙 p.as)).snoc (D.id F)).snoc θ))
    ((Row.nil_append_heq (𝟙 p.as) ρ).trans ((substRow_left F c.cell).trans hτ.symm))).trans ?_
  refine (D.assoc (M F c'.obj).cell _ τ).trans ?_
  refine (comp_heq_vert (D := D)
    (congrArg (fun P => (Quiver.Path.comp .nil PF).comp P) (Quiver.Path.nil_comp Es))
    rfl (Category.comp_id _) (Category.comp_id _) rfl rfl HEq.rfl
    (Row.snoc_heq_all (D := D) (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp Es)
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (Row.nil_snoc_heq (D := D) (Quiver.Path.nil_comp _) (Category.comp_id _)
        (Category.comp_id _) (D.id_comp (D.id F)))
      (Composite.compare_spec c c'))).trans ?_
  refine (comp_heq_vert (D := D)
    (congrArg (fun P => PF.comp P) (Quiver.Path.nil_comp Es).symm)
    rfl rfl rfl rfl rfl HEq.rfl (substRow_left F c'.cell).symm).trans ?_
  exact (substCell_heq (X := c'.obj) PF .nil (M F c'.obj).cell c'.cell).symm

/-- The associator `(F ⊗ G) ⊗ H ≅ F ⊗ (G ⊗ H)` is the comparison between the composites of
`F, G, H` obtained by substituting `F ⊗ G` into `(F ⊗ G) ⊗ H` and `G ⊗ H` into `F ⊗ (G ⊗ H)`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.associator_hom_eq
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r s : D.HorizontalBicategoryData U M} (F : p ⟶ q) (G : q ⟶ r) (H : r ⟶ s) :
    (HorizontalBicategoryData.associator F G H).hom =
      (Composite.subst .nil (.cons .nil H) (M F G) (M (M F G).obj H)).compare
        (Composite.subst (.cons .nil F) .nil (M G H) (M F (M G H).obj)) :=
  eq_of_heq (Composite.compare_congr
    (Composite.ext_heq rfl ((cast_heq _ _).trans ((comp_heq_vert (D := D) rfl rfl rfl rfl rfl
      rfl HEq.rfl (substRow_right (M F G).cell H).symm).trans
        (substCell_heq (D := D) (X := (M F G).obj) .nil (.cons .nil H) (M (M F G).obj H).cell
          (M F G).cell).symm)))
    (Composite.ext_heq rfl ((cast_heq _ _).trans ((comp_heq_vert (D := D) rfl rfl rfl rfl rfl
      rfl HEq.rfl (substRow_left F (M G H).cell).symm).trans
        (substCell_heq (D := D) (X := (M G H).obj) (.cons .nil F) .nil (M F (M G H).obj).cell
          (M G H).cell).symm))))

/-- The left unitor `U ⊗ G ≅ G` is the comparison between the composite of `G` obtained by
substituting the unit `U` into `U ⊗ G` and the identity composite of `G`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.leftUnitor_hom_eq
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q : D.HorizontalBicategoryData U M} (G : p ⟶ q) :
    (HorizontalBicategoryData.leftUnitor G).hom =
      (Composite.subst .nil (.cons .nil G) (U p.as) (M (U p.as).obj G)).compare
        (Composite.ofId G) :=
  eq_of_heq (Composite.compare_congr
    (Composite.ext_heq rfl ((cast_heq _ _).trans ((comp_heq_vert (D := D) rfl rfl rfl rfl rfl
      rfl HEq.rfl (substRow_right (U p.as).cell G).symm).trans
        (substCell_heq (D := D) (X := (U p.as).obj) .nil (.cons .nil G) (M (U p.as).obj G).cell
          (U p.as).cell).symm)))
    rfl)

/-- The right unitor `F ⊗ U ≅ F` is the comparison between the composite of `F` obtained by
substituting the unit `U` into `F ⊗ U` and the identity composite of `F`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.rightUnitor_hom_eq
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q : D.HorizontalBicategoryData U M} (F : p ⟶ q) :
    (HorizontalBicategoryData.rightUnitor F).hom =
      (Composite.subst (.cons .nil F) .nil (U q.as) (M F (U q.as).obj)).compare
        (Composite.ofId F) :=
  eq_of_heq (Composite.compare_congr
    (Composite.ext_heq rfl ((cast_heq _ _).trans ((comp_heq_vert (D := D) rfl rfl rfl rfl rfl
      rfl HEq.rfl (substRow_left F (U q.as).cell).symm).trans
        (substCell_heq (D := D) (X := (U q.as).obj) (.cons .nil F) .nil (M F (U q.as).obj).cell
          (U q.as).cell).symm)))
    rfl)

/-- The triangle identity of the horizontal bicategory data,
`α_{F,U,G} ≫ F ◁ λ_G = ρ_F ▷ G` (Mathlib's `Bicategory.triangle`): all three 2-cells are
comparisons between composites of the sequence `F, G`, so the composite of the first two is the
third.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.triangle
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r : D.HorizontalBicategoryData U M} (F : p ⟶ q) (G : q ⟶ r) :
    (HorizontalBicategoryData.associator F (𝟙 q) G).hom ≫
        HorizontalBicategoryData.whiskerLeft F (HorizontalBicategoryData.leftUnitor G).hom =
      HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.rightUnitor F).hom G := by
  let u := U q.as
  let L := Composite.subst .nil (.cons .nil G) (M F u.obj) (M (M F u.obj).obj G)
  let R := Composite.subst (.cons .nil F) .nil (M u.obj G) (M F (M u.obj G).obj)
  let t₁ := Composite.subst .nil (.cons .nil G) (Composite.subst (.cons .nil F) .nil u (M F u.obj))
    (M (M F u.obj).obj G)
  let t₂ := Composite.subst (.cons .nil F) .nil (Composite.subst .nil (.cons .nil G) u (M u.obj G))
    (M F (M u.obj G).obj)
  let t₃ := M F G
  have n₁ : Composite.subst (.cons .nil F) (.cons .nil G) u L = t₁ :=
    Composite.ext_heq rfl (substCell_substCell (D := D) .nil (.cons .nil G) (.cons .nil F) .nil
      (X := (M F u.obj).obj) (Y := u.obj) (M (M F u.obj).obj G).cell (M F u.obj).cell u.cell
      L.cell HEq.rfl).symm
  have n₂ : Composite.subst (.cons .nil F) (.cons .nil G) u R = t₂ :=
    Composite.ext_heq rfl (substCell_substCell (D := D) (.cons .nil F) .nil .nil (.cons .nil G)
      (X := (M u.obj G).obj) (Y := u.obj) (M F (M u.obj G).obj).cell (M u.obj G).cell u.cell
      R.cell HEq.rfl).symm
  have h₁ : (HorizontalBicategoryData.associator F (𝟙 q) G).hom = t₁.compare t₂ :=
    (HorizontalBicategoryData.associator_hom_eq F (𝟙 q) G).trans
      ((Composite.compare_subst (.cons .nil F) (.cons .nil G) u L R).symm.trans
        (eq_of_heq (Composite.compare_congr n₁ n₂)))
  have h₂ : HorizontalBicategoryData.whiskerLeft F (HorizontalBicategoryData.leftUnitor G).hom =
      t₂.compare t₃ :=
    (congrArg (HorizontalBicategoryData.whiskerLeft F)
      (HorizontalBicategoryData.leftUnitor_hom_eq G)).trans
      ((HorizontalBicategoryData.whiskerLeft_compare F _ _).trans
        (eq_of_heq (Composite.compare_congr rfl
          (Composite.subst_ofId (X := G) (.cons .nil F) .nil (M F G)))))
  have h₃ : HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.rightUnitor F).hom G =
      t₁.compare t₃ :=
    (congrArg (fun θ => HorizontalBicategoryData.whiskerRight θ G)
      (HorizontalBicategoryData.rightUnitor_hom_eq F)).trans
      ((HorizontalBicategoryData.whiskerRight_compare _ _ G).trans
        (eq_of_heq (Composite.compare_congr rfl
          (Composite.subst_ofId (X := F) .nil (.cons .nil G) (M F G)))))
  rw [h₁, h₂, h₃]
  exact eq_of_heq ((cast_heq _ _).trans (Composite.compare_comp t₁ t₂ t₃))

/-- The pentagon identity of the horizontal bicategory data (Mathlib's `Bicategory.pentagon`):
`(α_{F,G,H} ▷ I) ≫ α_{F,GH,I} ≫ (F ◁ α_{G,H,I}) = α_{FG,H,I} ≫ α_{F,G,HI}`. Each of the five
2-cells is a comparison between two of five composites of the sequence `F, G, H, I` (the five
bracketings, as iterated substitutions of chosen binary composites), so both sides are the
comparison from `((FG)H)I` to `F(G(HI))`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.pentagon
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r s t : D.HorizontalBicategoryData U M} (F : p ⟶ q) (G : q ⟶ r) (H : r ⟶ s)
    (I : s ⟶ t) :
    HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.associator F G H).hom I ≫
        (HorizontalBicategoryData.associator F (G ≫ H) I).hom ≫
          HorizontalBicategoryData.whiskerLeft F (HorizontalBicategoryData.associator G H I).hom =
      (HorizontalBicategoryData.associator (F ≫ G) H I).hom ≫
        (HorizontalBicategoryData.associator F G (H ≫ I)).hom := by
  let PF : HorPath D.Hor p.as q.as := .cons .nil F
  let PG : HorPath D.Hor q.as r.as := .cons .nil G
  let PH : HorPath D.Hor r.as s.as := .cons .nil H
  let PI : HorPath D.Hor s.as t.as := .cons .nil I
  let lFGH := Composite.subst .nil PH (M F G) (M (M F G).obj H)
  let rFGH := Composite.subst PF .nil (M G H) (M F (M G H).obj)
  let lGHI := Composite.subst .nil PI (M G H) (M (M G H).obj I)
  let rGHI := Composite.subst PG .nil (M H I) (M G (M H I).obj)
  let k₁ := Composite.subst .nil PI lFGH (M lFGH.obj I)
  let k₂ := Composite.subst .nil PI rFGH (M rFGH.obj I)
  let k₃ := Composite.subst PF .nil lGHI (M F lGHI.obj)
  let k₄ := Composite.subst PF .nil rGHI (M F rGHI.obj)
  let lFG_H_I := Composite.subst .nil PI (M (M F G).obj H) (M (M (M F G).obj H).obj I)
  let rFG_H_I := Composite.subst (.cons .nil (M F G).obj) .nil (M H I)
    (M (M F G).obj (M H I).obj)
  let lF_GH_I := Composite.subst .nil PI (M F (M G H).obj) (M (M F (M G H).obj).obj I)
  let rF_GH_I := Composite.subst PF .nil (M (M G H).obj I) (M F (M (M G H).obj I).obj)
  let lF_G_HI := Composite.subst .nil (.cons .nil (M H I).obj) (M F G)
    (M (M F G).obj (M H I).obj)
  let rF_G_HI := Composite.subst PF .nil (M G (M H I).obj) (M F (M G (M H I).obj).obj)
  let k₅ := Composite.subst .nil (PH.comp PI) (M F G) rFG_H_I
  have b₁ : Composite.subst PF PI (M G H) lF_GH_I = k₂ :=
    Composite.ext_heq rfl (substCell_substCell (D := D) .nil PI PF .nil
      (X := (M F (M G H).obj).obj) (Y := (M G H).obj) (M (M F (M G H).obj).obj I).cell
      (M F (M G H).obj).cell (M G H).cell lF_GH_I.cell HEq.rfl).symm
  have b₂ : Composite.subst PF PI (M G H) rF_GH_I = k₃ :=
    Composite.ext_heq rfl (substCell_substCell (D := D) PF .nil .nil PI
      (X := (M (M G H).obj I).obj) (Y := (M G H).obj) (M F (M (M G H).obj I).obj).cell
      (M (M G H).obj I).cell (M G H).cell rF_GH_I.cell HEq.rfl).symm
  have d₁ : Composite.subst .nil (PH.comp PI) (M F G) lFG_H_I = k₁ :=
    Composite.ext_heq rfl (substCell_substCell (D := D) .nil PI .nil PH
      (X := (M (M F G).obj H).obj) (Y := (M F G).obj) (M (M (M F G).obj H).obj I).cell
      (M (M F G).obj H).cell (M F G).cell lFG_H_I.cell HEq.rfl).symm
  have e₁ : Composite.subst (PF.comp PG) .nil (M H I) lF_G_HI = k₅ :=
    Composite.ext_heq rfl (substCell_comm (D := D) (M (M F G).obj (M H I).obj).cell (M F G).cell
      (M H I).cell lF_G_HI.cell HEq.rfl rFG_H_I.cell HEq.rfl)
  have e₂ : Composite.subst (PF.comp PG) .nil (M H I) rF_G_HI = k₄ :=
    Composite.ext_heq rfl (substCell_substCell (D := D) PF .nil PG .nil
      (X := (M G (M H I).obj).obj) (Y := (M H I).obj) (M F (M G (M H I).obj).obj).cell
      (M G (M H I).obj).cell (M H I).cell rF_G_HI.cell HEq.rfl).symm
  have ha :
      HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.associator F G H).hom I =
        k₁.compare k₂ :=
    (congrArg (fun θ => HorizontalBicategoryData.whiskerRight θ I)
      (HorizontalBicategoryData.associator_hom_eq F G H)).trans
      (HorizontalBicategoryData.whiskerRight_compare lFGH rFGH I)
  have hc : HorizontalBicategoryData.whiskerLeft F (HorizontalBicategoryData.associator G H I).hom =
      k₃.compare k₄ :=
    (congrArg (HorizontalBicategoryData.whiskerLeft F)
      (HorizontalBicategoryData.associator_hom_eq G H I)).trans
      (HorizontalBicategoryData.whiskerLeft_compare F lGHI rGHI)
  have hb : (HorizontalBicategoryData.associator F (G ≫ H) I).hom = k₂.compare k₃ :=
    (HorizontalBicategoryData.associator_hom_eq F (G ≫ H) I).trans
      ((Composite.compare_subst PF PI (M G H) lF_GH_I rF_GH_I).symm.trans
        (eq_of_heq (Composite.compare_congr b₁ b₂)))
  have hd : (HorizontalBicategoryData.associator (F ≫ G) H I).hom = k₁.compare k₅ :=
    (HorizontalBicategoryData.associator_hom_eq (F ≫ G) H I).trans
      ((Composite.compare_subst .nil (PH.comp PI) (M F G) lFG_H_I rFG_H_I).symm.trans
        (eq_of_heq (Composite.compare_congr d₁ rfl)))
  have he : (HorizontalBicategoryData.associator F G (H ≫ I)).hom = k₅.compare k₄ :=
    (HorizontalBicategoryData.associator_hom_eq F G (H ≫ I)).trans
      ((Composite.compare_subst (PF.comp PG) .nil (M H I) lF_G_HI rF_G_HI).symm.trans
        (eq_of_heq (Composite.compare_congr e₁ e₂)))
  rw [ha, hb, hc, hd, he]
  exact eq_of_heq (((cast_heq _ _).trans ((comp_heq_vert (D := D) rfl rfl rfl rfl rfl rfl
    ((cast_heq _ _).trans (Composite.compare_comp k₂ k₃ k₄)) HEq.rfl).trans
      (Composite.compare_comp k₁ k₂ k₄))).trans
    ((cast_heq _ _).trans (Composite.compare_comp k₁ k₅ k₄)).symm)

end VirtualDoubleCategory

end CategoryTheory
