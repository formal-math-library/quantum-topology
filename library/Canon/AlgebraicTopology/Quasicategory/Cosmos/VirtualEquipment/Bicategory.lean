import Canon.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment.Coherence

universe w v u

namespace CategoryTheory

namespace VirtualDoubleCategory

variable {C : Type u} [Category.{v} C] {D : VirtualDoubleCategory.{w} C}

/-- Over any row `ρ`, the row of rows whose rows are the identity rows on the sources of the cells
of `ρ`: it flattens to the identity row, and composing along it gives `ρ` back.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Rows.exists_ofRow_idRows {x u : C} {k : x ⟶ u} : ∀ {y v : C} {S : HorPath D.Hor x y}
    {T : HorPath D.Hor u v} {l : y ⟶ v} (ρ : Row D.Cell S k l T),
    ∃ σ : Rows ρ S (𝟙 x) (𝟙 y), σ.flatten = Row.id D.id S ∧ HEq (σ.map D.comp) ρ
  | _, _, _, _, _, .nil _ => ⟨Rows.nil (f := k) (𝟙 x), rfl, by
      show HEq (Row.nil (Cell := D.Cell) (𝟙 x ≫ k)) (Row.nil k)
      rw [Category.id_comp]⟩
  | _, _, _, _, _, .snoc (S := S) (P := P) ρ β => by
    obtain ⟨σ, hf, hm⟩ := Rows.exists_ofRow_idRows ρ
    refine ⟨σ.snoc (Row.id D.id P), ?_, ?_⟩
    · show σ.flatten.append (Row.id D.id P) = _
      rw [hf]
      exact Row.id_append_id S P
    · show HEq ((σ.map D.comp).snoc (D.comp β (Row.id D.id P))) _
      exact Row.snoc_heq_vert rfl (Category.id_comp k) (Category.id_comp _)
        (Category.id_comp _) hm (D.comp_id β)

/-- Over the identity row on `T`, the row of rows whose rows are the single cells of a row
`ρ : S ⇒ T`: it flattens to `ρ`, and composing along it gives `ρ` back.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Rows.exists_idRow_ofRow {x u : C} {k : x ⟶ u} : ∀ {y v : C} {S : HorPath D.Hor x y}
    {T : HorPath D.Hor u v} {l : y ⟶ v} (ρ : Row D.Cell S k l T),
    ∃ σ : Rows (Row.id D.id T) S k l, HEq σ.flatten ρ ∧ HEq (σ.map D.comp) ρ
  | _, _, _, _, _, .nil _ => ⟨Rows.nil (f := 𝟙 u) k, HEq.rfl, by
      show HEq (Row.nil (Cell := D.Cell) (k ≫ 𝟙 u)) (Row.nil k)
      rw [Category.comp_id]⟩
  | _, _, _, _, _, .snoc (S := S) (P := P) (T := T) (F := F) (g := g) (h := h) ρ β => by
    obtain ⟨σ, hf, hm⟩ := Rows.exists_idRow_ofRow ρ
    have hR : S.comp (Quiver.Path.comp .nil P) = S.comp P :=
      congrArg (fun X => S.comp X) (Quiver.Path.nil_comp P)
    let σ' : Rows (Row.id D.id (T.cons F)) (S.comp (Quiver.Path.comp .nil P)) k h :=
      σ.snoc ((Row.nil g).snoc β)
    refine ⟨Rows.castRow rfl HEq.rfl hR σ', ?_, ?_⟩
    · refine (Rows.flatten_heq rfl HEq.rfl hR
        (Rows.castRow_heq rfl HEq.rfl hR σ').symm).symm.trans ?_
      show HEq (σ.flatten.append ((Row.nil g).snoc β)) _
      refine (Row.append_snoc_heq σ.flatten (Row.nil g) β).trans ?_
      exact Row.snoc_heq_all (D := D) rfl rfl rfl rfl rfl hf HEq.rfl
    · refine (Rows.map_heq D.comp rfl HEq.rfl hR
        (Rows.castRow_heq rfl HEq.rfl hR σ').symm).symm.trans ?_
      show HEq ((σ.map D.comp).snoc (D.comp (D.id F) ((Row.nil g).snoc β))) _
      exact Row.snoc_heq_all (D := D) rfl (Quiver.Path.nil_comp P) (Category.comp_id k)
        (Category.comp_id g) (Category.comp_id h) hm (D.id_comp β)

/-- The substitution law of horizontal composites: for composites `c` of `A ⨰ X ⨰ B`, `c'` of
`A' ⨰ X' ⨰ B'`, `ν` of `Q` (with arrow `X`), `ν'` of `Q'` (with arrow `X'`), and rows
`ρ_A : A ⇒ A'`, `βs : Q ⇒ Q'`, `ρ_B : B ⇒ B'`, the horizontal composite against `c`, `c'` of the
row `(ρ_A, hcomp ν ν' βs, ρ_B)` is the horizontal composite of `(ρ_A, βs, ρ_B)` against the
substituted composites `c ∘ (id_A, ν, id_B)` and `c' ∘ (id_{A'}, ν', id_{B'})`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem hcomp_subst {x₀ x₁ x₂ x₃ : C} {A A' : HorPath D.Hor x₀ x₁} {B B' : HorPath D.Hor x₂ x₃}
    {Q Q' : HorPath D.Hor x₁ x₂} (ν : D.Composite Q) (ν' : D.Composite Q')
    (c : D.Composite ((A.comp (.cons .nil ν.obj)).comp B))
    (c' : D.Composite ((A'.comp (.cons .nil ν'.obj)).comp B'))
    (ρA : Row D.Cell A (𝟙 x₀) (𝟙 x₁) A') (βs : Row D.Cell Q (𝟙 x₁) (𝟙 x₂) Q')
    (ρB : Row D.Cell B (𝟙 x₂) (𝟙 x₃) B') :
    D.hcomp c c' ((ρA.append ((Row.nil (𝟙 x₁)).snoc (D.hcomp ν ν' βs))).append ρB) =
      D.hcomp (Composite.subst A B ν c) (Composite.subst A' B' ν' c')
        ((ρA.append βs).append ρB) := by
  let θν := D.hcomp ν ν' βs
  let R := (ρA.append ((Row.nil (𝟙 x₁)).snoc θν)).append ρB
  let θ := D.hcomp c c' R
  refine eq_hcomp_of_pasting (Composite.subst A B ν c) (Composite.subst A' B' ν' c')
    ((ρA.append βs).append ρB) θ ?_
  let σ : Rows ((Row.nil (𝟙 x₀)).snoc c.cell)
      (Quiver.Path.comp .nil ((A.comp (Quiver.Path.comp .nil Q)).comp B)) (𝟙 x₀) (𝟙 x₃) :=
    (Rows.nil (f := 𝟙 x₀) (𝟙 x₀)).snoc (substRow A ν.cell B)
  refine (comp_heq_vert (D := D)
    (congrArg (fun P => Quiver.Path.comp .nil ((A.comp P).comp B))
      (Quiver.Path.nil_comp Q).symm) rfl
    (Category.comp_id _).symm (Category.comp_id _).symm rfl rfl HEq.rfl
    (Row.nil_snoc_heq (D := D) (congrArg (fun P => (A.comp P).comp B)
      (Quiver.Path.nil_comp Q).symm) (Category.comp_id _).symm (Category.comp_id _).symm
      (substCell_heq (X := ν.obj) A B c.cell ν.cell))).trans ?_
  refine (D.assoc θ ((Row.nil (𝟙 x₀)).snoc c.cell) σ).symm.trans ?_
  refine (comp_heq_vert (D := D) (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp _) rfl rfl rfl
    rfl (hcomp_pasting c c' R) (Row.nil_append_heq (𝟙 x₀) (substRow A ν.cell B))).trans ?_
  obtain ⟨σA, hAf, hAm⟩ := Rows.exists_ofRow_idRows (D := D) ρA
  obtain ⟨σB, hBf, hBm⟩ := Rows.exists_ofRow_idRows (D := D) ρB
  let σθ : Rows ((Row.nil (𝟙 x₁)).snoc θν)
      (Quiver.Path.comp .nil (Quiver.Path.comp .nil Q)) (𝟙 x₁) (𝟙 x₂) :=
    (Rows.nil (f := 𝟙 x₁) (𝟙 x₁)).snoc ((Row.nil (𝟙 x₁)).snoc ν.cell)
  obtain ⟨σ₁', h1f, h1m⟩ := Rows.exists_append σA σθ
  obtain ⟨σ₁, hf₁, hm₁⟩ := Rows.exists_append σ₁' σB
  have hflat : HEq σ₁.flatten (substRow A ν.cell B) :=
    hf₁.trans (Row.append_heq (congrArg (fun P => A.comp P) (Quiver.Path.nil_comp _)) rfl
      (h1f.trans (Row.append_heq rfl rfl (heq_of_eq hAf) (Quiver.Path.nil_comp _) rfl
        (Row.nil_append_heq (𝟙 x₁) ((Row.nil (𝟙 x₁)).snoc ν.cell)))) rfl rfl (heq_of_eq hBf))
  refine (comp_heq_vert (D := D)
    (congrArg (fun P => (A.comp P).comp B) (Quiver.Path.nil_comp _).symm) rfl rfl rfl rfl rfl
    HEq.rfl hflat.symm).trans ?_
  refine (D.assoc c'.cell R σ₁).trans ?_
  obtain ⟨τA, hτAf, hτAm⟩ := Rows.exists_idRow_ofRow (D := D) ρA
  obtain ⟨τB, hτBf, hτBm⟩ := Rows.exists_idRow_ofRow (D := D) ρB
  let τν : Rows ((Row.nil (𝟙 x₁)).snoc ν'.cell) (Quiver.Path.comp .nil Q) (𝟙 x₁) (𝟙 x₂) :=
    (Rows.nil (f := 𝟙 x₁) (𝟙 x₁)).snoc βs
  obtain ⟨τ₁, hτ1f, hτ1m⟩ := Rows.exists_append τA τν
  obtain ⟨τ, hτf, hτm⟩ := Rows.exists_append τ₁ τB
  have hτflat : HEq τ.flatten ((ρA.append βs).append ρB) :=
    hτf.trans (Row.append_heq (congrArg (fun P => A.comp P) (Quiver.Path.nil_comp Q))
      (congrArg (fun P => A'.comp P) (Quiver.Path.nil_comp Q'))
      (hτ1f.trans (Row.append_heq rfl rfl hτAf (Quiver.Path.nil_comp Q)
        (Quiver.Path.nil_comp Q') (Row.nil_append_heq (𝟙 x₁) βs))) rfl rfl hτBf)
  have hR : HEq (D.comp (Composite.subst A' B' ν' c').cell ((ρA.append βs).append ρB))
      (D.comp c'.cell (τ.map D.comp)) :=
    (comp_heq_vert (D := D)
      (congrArg (fun P => (A.comp P).comp B) (Quiver.Path.nil_comp Q).symm)
      (congrArg (fun P => (A'.comp P).comp B') (Quiver.Path.nil_comp Q').symm) rfl rfl
      (Category.comp_id _).symm (Category.comp_id _).symm
      (substCell_heq (X := ν'.obj) A' B' c'.cell ν'.cell) hτflat.symm).trans
      (D.assoc c'.cell (substRow A' ν'.cell B') τ)
  have e₁ : HEq ((σA.map D.comp).append (σθ.map D.comp)) ((τA.map D.comp).append (τν.map D.comp)) :=
    Row.append_heq rfl rfl (hAm.trans hτAm.symm) (Quiver.Path.nil_comp _) rfl
      (Row.nil_snoc_heq (D := D) (Quiver.Path.nil_comp Q) rfl rfl (hcomp_pasting ν ν' βs))
  have hmap : HEq (σ₁.map D.comp) (τ.map D.comp) :=
    hm₁.trans ((Row.append_heq (congrArg (fun P => A.comp P) (Quiver.Path.nil_comp _)) rfl
      (h1m.trans (e₁.trans hτ1m.symm)) rfl rfl (hBm.trans hτBm.symm)).trans hτm.symm)
  exact (comp_heq_vert (D := D)
    (congrArg (fun P => (A.comp P).comp B) (Quiver.Path.nil_comp _)) rfl rfl rfl rfl rfl
    HEq.rfl hmap).trans hR.symm

/-- A comparison after a horizontal composite is the horizontal composite against the other
composite: `compare d d' ∘ hcomp cE d αs = hcomp cE d' αs`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.3.2.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, after Definition
2.4; Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Riehl–Verity, Infinity category theory from scratch, Theorem 4.3.12.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem compare_comp_hcomp {x y : C} {Xs Ys : HorPath D.Hor x y} (cE : D.Composite Xs)
    (d d' : D.Composite Ys) (αs : Row D.Cell Xs (𝟙 x) (𝟙 y) Ys) :
    HEq (D.comp (d.compare d') ((Row.nil (𝟙 x)).snoc (D.hcomp cE d αs))) (D.hcomp cE d' αs) := by
  let θ : D.GlobularCell (.cons .nil cE.obj) d'.obj := cast (by
    rw [Category.comp_id, Category.comp_id]; rfl) (D.comp (d.compare d') ((Row.nil (𝟙 x)).snoc
      (D.hcomp cE d αs)))
  let σ : Rows ((Row.nil (𝟙 x)).snoc (D.hcomp cE d αs))
      (Quiver.Path.comp .nil (Quiver.Path.comp .nil Xs)) (𝟙 x) (𝟙 y) :=
    (Rows.nil (f := 𝟙 x) (𝟙 x)).snoc ((Row.nil (𝟙 x)).snoc cE.cell)
  let σ' : Rows ((Row.nil (𝟙 x)).snoc d.cell) (Quiver.Path.comp .nil Xs) (𝟙 x) (𝟙 y) :=
    (Rows.nil (f := 𝟙 x) (𝟙 x)).snoc αs
  have hθ : HEq (D.comp θ ((Row.nil (𝟙 x)).snoc cE.cell)) (D.comp d'.cell αs) := by
    refine (comp_heq_vert (D := D) (Quiver.Path.nil_comp _).symm rfl rfl rfl
      (Category.comp_id (𝟙 x)).symm (Category.comp_id (𝟙 y)).symm (cast_heq _ _)
      (Row.append_snoc_heq (Row.nil (𝟙 x)) (Row.nil (𝟙 x)) cE.cell).symm).trans ?_
    refine (D.assoc (d.compare d') ((Row.nil (𝟙 x)).snoc (D.hcomp cE d αs)) σ).trans ?_
    refine (comp_heq_vert (D := D) (Quiver.Path.nil_comp _) rfl rfl rfl rfl rfl HEq.rfl
      (Row.nil_snoc_heq (D := D) (Quiver.Path.nil_comp Xs) rfl rfl
        (hcomp_pasting cE d αs))).trans ?_
    refine (D.assoc (d.compare d') ((Row.nil (𝟙 x)).snoc d.cell) σ').symm.trans ?_
    exact comp_heq_vert (D := D) (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp _) rfl rfl
      (Category.comp_id _) (Category.comp_id _) (Composite.compare_spec d d')
      (Row.nil_append_heq (𝟙 x) αs)
  exact (cast_heq _ _).symm.trans (heq_of_eq (eq_hcomp_of_pasting cE d' αs θ hθ))

/-- A horizontal composite after a comparison is the horizontal composite against the first
composite: `hcomp c' d αs ∘ compare c c' = hcomp c d αs`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.3.2.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, after Definition
2.4; Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Riehl–Verity, Infinity category theory from scratch, Theorem 4.3.12.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem hcomp_comp_compare {x y : C} {Xs Ys : HorPath D.Hor x y} (c c' : D.Composite Xs)
    (d : D.Composite Ys) (αs : Row D.Cell Xs (𝟙 x) (𝟙 y) Ys) :
    HEq (D.comp (D.hcomp c' d αs) ((Row.nil (𝟙 x)).snoc (c.compare c'))) (D.hcomp c d αs) := by
  let θ : D.GlobularCell (.cons .nil c.obj) d.obj := cast (by
    rw [Category.comp_id, Category.comp_id]; rfl) (D.comp (D.hcomp c' d αs)
      ((Row.nil (𝟙 x)).snoc (c.compare c')))
  let σ : Rows ((Row.nil (𝟙 x)).snoc (c.compare c'))
      (Quiver.Path.comp .nil (Quiver.Path.comp .nil Xs)) (𝟙 x) (𝟙 y) :=
    (Rows.nil (f := 𝟙 x) (𝟙 x)).snoc ((Row.nil (𝟙 x)).snoc c.cell)
  have hθ : HEq (D.comp θ ((Row.nil (𝟙 x)).snoc c.cell)) (D.comp d.cell αs) := by
    refine (comp_heq_vert (D := D) (Quiver.Path.nil_comp _).symm rfl rfl rfl
      (Category.comp_id (𝟙 x)).symm (Category.comp_id (𝟙 y)).symm (cast_heq _ _)
      (Row.append_snoc_heq (Row.nil (𝟙 x)) (Row.nil (𝟙 x)) c.cell).symm).trans ?_
    refine (D.assoc (D.hcomp c' d αs) ((Row.nil (𝟙 x)).snoc (c.compare c')) σ).trans ?_
    refine (comp_heq_vert (D := D) (Quiver.Path.nil_comp _) rfl
      (Category.comp_id (𝟙 x)) (Category.comp_id (𝟙 y)) rfl rfl HEq.rfl
      (Row.nil_snoc_heq (D := D) (Quiver.Path.nil_comp _)
        (Category.comp_id (𝟙 x)) (Category.comp_id (𝟙 y))
        (Composite.compare_spec c c'))).trans ?_
    exact hcomp_pasting c' d αs
  exact (cast_heq _ _).symm.trans (heq_of_eq (eq_hcomp_of_pasting c d αs θ hθ))

/-- The horizontal composite of a one-cell row `η : F ⇒ G` against the identity composites of
`F` and `G` is `η` itself.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem hcomp_ofId {x y : C} {F G : D.Hor x y} (η : D.GlobularCell (.cons .nil F) G) :
    D.hcomp (Composite.ofId F) (Composite.ofId G) ((Row.nil (𝟙 x)).snoc η) = η :=
  (eq_hcomp_of_pasting (Composite.ofId F) (Composite.ofId G) ((Row.nil (𝟙 x)).snoc η) η
    ((D.comp_id η).trans (D.id_comp η).symm)).symm

/-- Appending a two-cell row is appending its two cells one after the other.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.append_pair_heq {x y z w u v t s : C} {S : HorPath D.Hor x y}
    {T : HorPath D.Hor u v} {f : x ⟶ u} {g : y ⟶ v} (ρ : Row D.Cell S f g T)
    {P₁ : HorPath D.Hor y z} {F₁ : D.Hor v t} {h : z ⟶ t} (α : D.Cell P₁ g h F₁)
    {P₂ : HorPath D.Hor z w} {F₂ : D.Hor t s} {k : w ⟶ s} (β : D.Cell P₂ h k F₂) :
    HEq (ρ.append (((Row.nil g).snoc α).snoc β)) ((ρ.snoc α).snoc β) :=
  (Row.append_snoc_heq ρ ((Row.nil g).snoc α) β).trans
    (Row.snoc_heq (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp P₁)) rfl
      (Row.append_snoc_heq ρ (Row.nil g) α) β)

/-- An empty row, then a row `ρ`, then a one-cell row `β`, is the row `ρ` followed by `β`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.nil_append_append_snoc_heq {x y z u v t : C} {S : HorPath D.Hor x y}
    {T : HorPath D.Hor u v} {k : x ⟶ u} {g : y ⟶ v} (ρ : Row D.Cell S k g T)
    {P : HorPath D.Hor y z} {F : D.Hor v t} {h : z ⟶ t} (β : D.Cell P g h F) :
    HEq (((Row.nil k).append ρ).append ((Row.nil g).snoc β)) (ρ.snoc β) :=
  (Row.append_snoc_heq ((Row.nil k).append ρ) (Row.nil g) β).trans
    (Row.snoc_heq (Quiver.Path.nil_comp S) (Quiver.Path.nil_comp T) (Row.nil_append_heq k ρ) β)

section Whisker

variable {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
  {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}

/-- Right whiskering of a horizontal composite: `hcomp c c' βs ▷ I` is the horizontal composite
of `(βs, id_I)` against the composites obtained by substituting `c`, `c'` into `c ⊗ I`, `c' ⊗ I`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whiskerRight_hcomp {p q r : D.HorizontalBicategoryData U M}
    {Es Fs : HorPath D.Hor p.as q.as} (c : D.Composite Es) (c' : D.Composite Fs)
    (βs : Row D.Cell Es (𝟙 p.as) (𝟙 q.as) Fs) (I : q ⟶ r) :
    HorizontalBicategoryData.whiskerRight (F := c.obj) (G := c'.obj) (D.hcomp c c' βs) I =
      D.hcomp (Composite.subst .nil (.cons .nil I) c (M c.obj I))
        (Composite.subst .nil (.cons .nil I) c' (M c'.obj I))
        (((Row.nil (𝟙 p.as)).append βs).append ((Row.nil (𝟙 q.as)).snoc (D.id I))) := by
  refine (congrArg (D.hcomp (M c.obj I) (M c'.obj I)) (eq_of_heq ?_)).trans
    (hcomp_subst (A := .nil) (A' := .nil) (B := .cons .nil I) (B' := .cons .nil I) c c'
      (M c.obj I) (M c'.obj I) (Row.nil (𝟙 p.as)) βs ((Row.nil (𝟙 q.as)).snoc (D.id I)))
  exact (Row.nil_append_append_snoc_heq (D := D) ((Row.nil (𝟙 p.as)).snoc (D.hcomp c c' βs))
    (D.id I)).symm

/-- Left whiskering of a horizontal composite: `F ◁ hcomp c c' βs` is the horizontal composite
of `(id_F, βs)` against the composites obtained by substituting `c`, `c'` into `F ⊗ c`, `F ⊗ c'`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whiskerLeft_hcomp {p q r : D.HorizontalBicategoryData U M}
    {Es Fs : HorPath D.Hor q.as r.as} (F : p ⟶ q) (c : D.Composite Es) (c' : D.Composite Fs)
    (βs : Row D.Cell Es (𝟙 q.as) (𝟙 r.as) Fs) :
    HorizontalBicategoryData.whiskerLeft (G := c.obj) (H := c'.obj) F (D.hcomp c c' βs) =
      D.hcomp (Composite.subst (.cons .nil F) .nil c (M F c.obj))
        (Composite.subst (.cons .nil F) .nil c' (M F c'.obj))
        ((((Row.nil (𝟙 p.as)).snoc (D.id F)).append βs).append (Row.nil (𝟙 r.as))) := by
  refine (congrArg (D.hcomp (M F c.obj) (M F c'.obj)) (eq_of_heq ?_)).trans
    (hcomp_subst (A := .cons .nil F) (A' := .cons .nil F) (B := .nil) (B' := .nil) c c'
      (M F c.obj) (M F c'.obj) ((Row.nil (𝟙 p.as)).snoc (D.id F)) βs (Row.nil (𝟙 r.as)))
  exact (Row.append_snoc_heq ((Row.nil (𝟙 p.as)).snoc (D.id F)) (Row.nil (𝟙 q.as))
    (D.hcomp c c' βs)).symm

/-- Right whiskering by the arrow of a composite `ν` of `Q`: `η ▷ ν` is the horizontal composite
of `(η, id_Q)` against the composites obtained by substituting `ν` into `F ⊗ ν` and `F' ⊗ ν`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whiskerRight_subst {p q r : D.HorizontalBicategoryData U M}
    {F F' : p ⟶ q} (η : F ⟶ F') {Q : HorPath D.Hor q.as r.as} (ν : D.Composite Q) :
    HorizontalBicategoryData.whiskerRight (c := r) η ν.obj =
      D.hcomp (Composite.subst (.cons .nil F) .nil ν (M F ν.obj))
        (Composite.subst (.cons .nil F') .nil ν (M F' ν.obj))
        ((((Row.nil (𝟙 p.as)).snoc η).append (Row.id D.id Q)).append (Row.nil (𝟙 r.as))) := by
  refine (congrArg (D.hcomp (M F ν.obj) (M F' ν.obj)) (eq_of_heq ?_)).trans
    (hcomp_subst (A := .cons .nil F) (A' := .cons .nil F') (B := .nil) (B' := .nil) ν ν
      (M F ν.obj) (M F' ν.obj) ((Row.nil (𝟙 p.as)).snoc η) (Row.id D.id Q) (Row.nil (𝟙 r.as)))
  exact ((Row.append_snoc_heq ((Row.nil (𝟙 p.as)).snoc η) (Row.nil (𝟙 q.as))
    (D.hcomp ν ν (Row.id D.id Q))).trans (heq_of_eq (congrArg (((Row.nil (𝟙 p.as)).snoc η).snoc ·)
      (Composite.compare_self ν)))).symm

/-- Left whiskering by the arrow of a composite `ν` of `Q`: `ν ◁ η` is the horizontal composite
of `(id_Q, η)` against the composites obtained by substituting `ν` into `ν ⊗ H` and `ν ⊗ H'`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.6; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whiskerLeft_subst {p q r : D.HorizontalBicategoryData U M}
    {Q : HorPath D.Hor p.as q.as} (ν : D.Composite Q) {H H' : q ⟶ r} (η : H ⟶ H') :
    HorizontalBicategoryData.whiskerLeft (a := p) (b := q) ν.obj η =
      D.hcomp (Composite.subst .nil (.cons .nil H) ν (M ν.obj H))
        (Composite.subst .nil (.cons .nil H') ν (M ν.obj H'))
        (((Row.nil (𝟙 p.as)).append (Row.id D.id Q)).append ((Row.nil (𝟙 q.as)).snoc η)) := by
  refine (congrArg (D.hcomp (M ν.obj H) (M ν.obj H')) (eq_of_heq ?_)).trans
    (hcomp_subst (A := .nil) (A' := .nil) (B := .cons .nil H) (B' := .cons .nil H') ν ν
      (M ν.obj H) (M ν.obj H') (Row.nil (𝟙 p.as)) (Row.id D.id Q) ((Row.nil (𝟙 q.as)).snoc η))
  exact ((Row.nil_append_append_snoc_heq (D := D)
    ((Row.nil (𝟙 p.as)).snoc (D.hcomp ν ν (Row.id D.id Q))) η).trans
    (heq_of_eq (congrArg (fun γ => ((Row.nil (𝟙 p.as)).snoc γ).snoc η)
      (Composite.compare_self ν)))).symm

/-- Naturality of the associator in the first variable:
`(η ▷ G) ▷ H ≫ α_{F',G,H} = α_{F,G,H} ≫ η ▷ (G ⊗ H)`; both sides are the horizontal composite of
the row `(η, id_G, id_H)` against `(F ⊗ G) ⊗ H` and `F' ⊗ (G ⊗ H)`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.associator_naturality_left
    {p q r s : D.HorizontalBicategoryData U M} {F F' : p ⟶ q} (η : F ⟶ F') (G : q ⟶ r)
    (H : r ⟶ s) :
    HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.whiskerRight η G) H ≫
        (HorizontalBicategoryData.associator F' G H).hom =
      (HorizontalBicategoryData.associator F G H).hom ≫
        HorizontalBicategoryData.whiskerRight η (G ≫ H) := by
  let βs : Row D.Cell (.cons (.cons .nil F) G) (𝟙 p.as) (𝟙 r.as) (.cons (.cons .nil F') G) :=
    ((Row.nil (𝟙 p.as)).snoc η).snoc (D.id G)
  let PGH : HorPath D.Hor q.as s.as := .cons (.cons .nil G) H
  let l := Composite.subst .nil (.cons .nil H) (M F G) (M (M F G).obj H)
  let l' := Composite.subst .nil (.cons .nil H) (M F' G) (M (M F' G).obj H)
  let rr := Composite.subst (.cons .nil F) .nil (M G H) (M F (M G H).obj)
  let rr' := Composite.subst (.cons .nil F') .nil (M G H) (M F' (M G H).obj)
  let R₁ := ((Row.nil (𝟙 p.as)).append βs).append ((Row.nil (𝟙 r.as)).snoc (D.id H))
  let R₂ := (((Row.nil (𝟙 p.as)).snoc η).append (Row.id D.id PGH)).append (Row.nil (𝟙 s.as))
  have h₁ : HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.whiskerRight η G) H =
      D.hcomp l l' R₁ :=
    HorizontalBicategoryData.whiskerRight_hcomp (M F G) (M F' G) βs H
  have h₂ : HorizontalBicategoryData.whiskerRight η (G ≫ H) = D.hcomp rr rr' R₂ :=
    HorizontalBicategoryData.whiskerRight_subst η (M G H)
  have hR : R₁ = R₂ := eq_of_heq ((Row.nil_append_append_snoc_heq (D := D) βs (D.id H)).trans
    (Row.append_pair_heq (D := D) ((Row.nil (𝟙 p.as)).snoc η) (D.id G) (D.id H)).symm)
  rw [h₁, h₂, HorizontalBicategoryData.associator_hom_eq F G H,
    HorizontalBicategoryData.associator_hom_eq F' G H]
  exact eq_of_heq (((cast_heq _ _).trans (compare_comp_hcomp l l' rr' R₁)).trans
    ((heq_of_eq (congrArg (D.hcomp l rr') hR)).trans
      ((cast_heq _ _).trans (hcomp_comp_compare l rr rr' R₂)).symm))

/-- Naturality of the associator in the middle variable:
`(F ◁ η) ▷ H ≫ α_{F,G',H} = α_{F,G,H} ≫ F ◁ (η ▷ H)`; both sides are the horizontal composite of
the row `(id_F, η, id_H)` against `(F ⊗ G) ⊗ H` and `F ⊗ (G' ⊗ H)`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.associator_naturality_middle
    {p q r s : D.HorizontalBicategoryData U M} (F : p ⟶ q) {G G' : q ⟶ r} (η : G ⟶ G')
    (H : r ⟶ s) :
    HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.whiskerLeft F η) H ≫
        (HorizontalBicategoryData.associator F G' H).hom =
      (HorizontalBicategoryData.associator F G H).hom ≫
        HorizontalBicategoryData.whiskerLeft F (HorizontalBicategoryData.whiskerRight η H) := by
  let βs : Row D.Cell (.cons (.cons .nil F) G) (𝟙 p.as) (𝟙 r.as) (.cons (.cons .nil F) G') :=
    ((Row.nil (𝟙 p.as)).snoc (D.id F)).snoc η
  let γs : Row D.Cell (.cons (.cons .nil G) H) (𝟙 q.as) (𝟙 s.as) (.cons (.cons .nil G') H) :=
    ((Row.nil (𝟙 q.as)).snoc η).snoc (D.id H)
  let l := Composite.subst .nil (.cons .nil H) (M F G) (M (M F G).obj H)
  let l' := Composite.subst .nil (.cons .nil H) (M F G') (M (M F G').obj H)
  let rr := Composite.subst (.cons .nil F) .nil (M G H) (M F (M G H).obj)
  let rr' := Composite.subst (.cons .nil F) .nil (M G' H) (M F (M G' H).obj)
  let R₁ := ((Row.nil (𝟙 p.as)).append βs).append ((Row.nil (𝟙 r.as)).snoc (D.id H))
  let R₂ := (((Row.nil (𝟙 p.as)).snoc (D.id F)).append γs).append (Row.nil (𝟙 s.as))
  have h₁ : HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.whiskerLeft F η) H =
      D.hcomp l l' R₁ :=
    HorizontalBicategoryData.whiskerRight_hcomp (M F G) (M F G') βs H
  have h₂ : HorizontalBicategoryData.whiskerLeft F (HorizontalBicategoryData.whiskerRight η H) =
      D.hcomp rr rr' R₂ :=
    HorizontalBicategoryData.whiskerLeft_hcomp F (M G H) (M G' H) γs
  have hR : R₁ = R₂ := eq_of_heq ((Row.nil_append_append_snoc_heq (D := D) βs (D.id H)).trans
    (Row.append_pair_heq (D := D) ((Row.nil (𝟙 p.as)).snoc (D.id F)) η (D.id H)).symm)
  rw [h₁, h₂, HorizontalBicategoryData.associator_hom_eq F G H,
    HorizontalBicategoryData.associator_hom_eq F G' H]
  exact eq_of_heq (((cast_heq _ _).trans (compare_comp_hcomp l l' rr' R₁)).trans
    ((heq_of_eq (congrArg (D.hcomp l rr') hR)).trans
      ((cast_heq _ _).trans (hcomp_comp_compare l rr rr' R₂)).symm))

/-- Naturality of the associator in the last variable:
`(F ⊗ G) ◁ η ≫ α_{F,G,H'} = α_{F,G,H} ≫ F ◁ (G ◁ η)`; both sides are the horizontal composite of
the row `(id_F, id_G, η)` against `(F ⊗ G) ⊗ H` and `F ⊗ (G ⊗ H')`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.associator_naturality_right
    {p q r s : D.HorizontalBicategoryData U M} (F : p ⟶ q) (G : q ⟶ r) {H H' : r ⟶ s}
    (η : H ⟶ H') :
    HorizontalBicategoryData.whiskerLeft (F ≫ G) η ≫
        (HorizontalBicategoryData.associator F G H').hom =
      (HorizontalBicategoryData.associator F G H).hom ≫
        HorizontalBicategoryData.whiskerLeft F (HorizontalBicategoryData.whiskerLeft G η) := by
  let γs : Row D.Cell (.cons (.cons .nil G) H) (𝟙 q.as) (𝟙 s.as) (.cons (.cons .nil G) H') :=
    ((Row.nil (𝟙 q.as)).snoc (D.id G)).snoc η
  let PFG : HorPath D.Hor p.as r.as := .cons (.cons .nil F) G
  let l := Composite.subst .nil (.cons .nil H) (M F G) (M (M F G).obj H)
  let l' := Composite.subst .nil (.cons .nil H') (M F G) (M (M F G).obj H')
  let rr := Composite.subst (.cons .nil F) .nil (M G H) (M F (M G H).obj)
  let rr' := Composite.subst (.cons .nil F) .nil (M G H') (M F (M G H').obj)
  let R₁ := ((Row.nil (𝟙 p.as)).append (Row.id D.id PFG)).append ((Row.nil (𝟙 r.as)).snoc η)
  let R₂ := (((Row.nil (𝟙 p.as)).snoc (D.id F)).append γs).append (Row.nil (𝟙 s.as))
  have h₁ : HorizontalBicategoryData.whiskerLeft (F ≫ G) η = D.hcomp l l' R₁ :=
    HorizontalBicategoryData.whiskerLeft_subst (M F G) η
  have h₂ : HorizontalBicategoryData.whiskerLeft F (HorizontalBicategoryData.whiskerLeft G η) =
      D.hcomp rr rr' R₂ :=
    HorizontalBicategoryData.whiskerLeft_hcomp F (M G H) (M G H') γs
  have hR : R₁ = R₂ := eq_of_heq
    ((Row.nil_append_append_snoc_heq (D := D) (Row.id D.id PFG) η).trans
      (Row.append_pair_heq (D := D) ((Row.nil (𝟙 p.as)).snoc (D.id F)) (D.id G) η).symm)
  rw [h₁, h₂, HorizontalBicategoryData.associator_hom_eq F G H,
    HorizontalBicategoryData.associator_hom_eq F G H']
  exact eq_of_heq (((cast_heq _ _).trans (compare_comp_hcomp l l' rr' R₁)).trans
    ((heq_of_eq (congrArg (D.hcomp l rr') hR)).trans
      ((cast_heq _ _).trans (hcomp_comp_compare l rr rr' R₂)).symm))

/-- Naturality of the left unitor: `𝟙 ◁ η ≫ λ_G = λ_F ≫ η`; both sides are the horizontal
composite of the one-cell row `η` against `U ⊗ F` and `G`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.leftUnitor_naturality {p q : D.HorizontalBicategoryData U M}
    {F G : p ⟶ q} (η : F ⟶ G) :
    HorizontalBicategoryData.whiskerLeft (𝟙 p) η ≫ (HorizontalBicategoryData.leftUnitor G).hom =
      (HorizontalBicategoryData.leftUnitor F).hom ≫ η := by
  let sF := Composite.subst .nil (.cons .nil F) (U p.as) (M (U p.as).obj F)
  let sG := Composite.subst .nil (.cons .nil G) (U p.as) (M (U p.as).obj G)
  let R₁ := ((Row.nil (𝟙 p.as)).append (Row.id D.id (.nil : HorPath D.Hor p.as p.as))).append
    ((Row.nil (𝟙 p.as)).snoc η)
  have h₁ : HorizontalBicategoryData.whiskerLeft (𝟙 p) η = D.hcomp sF sG R₁ :=
    HorizontalBicategoryData.whiskerLeft_subst (U p.as) η
  have hR : R₁ = (Row.nil (𝟙 p.as)).snoc η :=
    eq_of_heq (Row.nil_append_heq (𝟙 p.as) ((Row.nil (𝟙 p.as)).snoc η))
  rw [h₁, HorizontalBicategoryData.leftUnitor_hom_eq G,
    HorizontalBicategoryData.leftUnitor_hom_eq F]
  exact eq_of_heq (((cast_heq _ _).trans (compare_comp_hcomp sF sG (Composite.ofId G) R₁)).trans
    ((heq_of_eq (congrArg (D.hcomp sF (Composite.ofId G)) hR)).trans
      ((cast_heq _ _).trans ((heq_of_eq (congrArg
        (fun θ => D.comp θ ((Row.nil (𝟙 p.as)).snoc (sF.compare (Composite.ofId F))))
        (hcomp_ofId η).symm)).trans (hcomp_comp_compare sF (Composite.ofId F) (Composite.ofId G)
          ((Row.nil (𝟙 p.as)).snoc η)))).symm))

/-- Naturality of the right unitor: `η ▷ 𝟙 ≫ ρ_G = ρ_F ≫ η`; both sides are the horizontal
composite of the one-cell row `η` against `F ⊗ U` and `G`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.rightUnitor_naturality {p q : D.HorizontalBicategoryData U M}
    {F G : p ⟶ q} (η : F ⟶ G) :
    HorizontalBicategoryData.whiskerRight η (𝟙 q) ≫ (HorizontalBicategoryData.rightUnitor G).hom =
      (HorizontalBicategoryData.rightUnitor F).hom ≫ η := by
  let sF := Composite.subst (.cons .nil F) .nil (U q.as) (M F (U q.as).obj)
  let sG := Composite.subst (.cons .nil G) .nil (U q.as) (M G (U q.as).obj)
  let R₁ := (((Row.nil (𝟙 p.as)).snoc η).append
    (Row.id D.id (.nil : HorPath D.Hor q.as q.as))).append (Row.nil (𝟙 q.as))
  have h₁ : HorizontalBicategoryData.whiskerRight η (𝟙 q) = D.hcomp sF sG R₁ :=
    HorizontalBicategoryData.whiskerRight_subst η (U q.as)
  rw [h₁, HorizontalBicategoryData.rightUnitor_hom_eq G,
    HorizontalBicategoryData.rightUnitor_hom_eq F]
  exact eq_of_heq (((cast_heq _ _).trans (compare_comp_hcomp sF sG (Composite.ofId G) R₁)).trans
    (((cast_heq _ _).trans ((heq_of_eq (congrArg
        (fun θ => D.comp θ ((Row.nil (𝟙 p.as)).snoc (sF.compare (Composite.ofId F))))
        (hcomp_ofId η).symm)).trans (hcomp_comp_compare sF (Composite.ofId F) (Composite.ofId G)
          ((Row.nil (𝟙 p.as)).snoc η)))).symm))

/-- `𝟙 ◁ η = λ_F ≫ η ≫ λ_G⁻¹` (Mathlib's `Bicategory.id_whiskerLeft`).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.id_whiskerLeft {p q : D.HorizontalBicategoryData U M}
    {F G : p ⟶ q} (η : F ⟶ G) :
    HorizontalBicategoryData.whiskerLeft (𝟙 p) η =
      (HorizontalBicategoryData.leftUnitor F).hom ≫ η ≫
        (HorizontalBicategoryData.leftUnitor G).inv := by
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv _).2 (HorizontalBicategoryData.leftUnitor_naturality η)

/-- `(F ⊗ G) ◁ η = α ≫ F ◁ G ◁ η ≫ α⁻¹` (Mathlib's `Bicategory.comp_whiskerLeft`).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.comp_whiskerLeft {p q r s : D.HorizontalBicategoryData U M}
    (F : p ⟶ q) (G : q ⟶ r) {H H' : r ⟶ s} (η : H ⟶ H') :
    HorizontalBicategoryData.whiskerLeft (F ≫ G) η =
      (HorizontalBicategoryData.associator F G H).hom ≫
        HorizontalBicategoryData.whiskerLeft F (HorizontalBicategoryData.whiskerLeft G η) ≫
          (HorizontalBicategoryData.associator F G H').inv := by
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv _).2 (HorizontalBicategoryData.associator_naturality_right F G η)

/-- `η ▷ 𝟙 = ρ_F ≫ η ≫ ρ_G⁻¹` (Mathlib's `Bicategory.whiskerRight_id`).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whiskerRight_id {p q : D.HorizontalBicategoryData U M}
    {F G : p ⟶ q} (η : F ⟶ G) :
    HorizontalBicategoryData.whiskerRight η (𝟙 q) =
      (HorizontalBicategoryData.rightUnitor F).hom ≫ η ≫
        (HorizontalBicategoryData.rightUnitor G).inv := by
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv _).2 (HorizontalBicategoryData.rightUnitor_naturality η)

/-- `η ▷ (G ⊗ H) = α⁻¹ ≫ (η ▷ G) ▷ H ≫ α` (Mathlib's `Bicategory.whiskerRight_comp`).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whiskerRight_comp {p q r s : D.HorizontalBicategoryData U M}
    {F F' : p ⟶ q} (η : F ⟶ F') (G : q ⟶ r) (H : r ⟶ s) :
    HorizontalBicategoryData.whiskerRight η (G ≫ H) =
      (HorizontalBicategoryData.associator F G H).inv ≫
        HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.whiskerRight η G) H ≫
          (HorizontalBicategoryData.associator F' G H).hom :=
  (Iso.eq_inv_comp _).2 (HorizontalBicategoryData.associator_naturality_left η G H).symm

/-- `(F ◁ η) ▷ H = α ≫ F ◁ (η ▷ H) ≫ α⁻¹` (Mathlib's `Bicategory.whisker_assoc`).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whisker_assoc {p q r s : D.HorizontalBicategoryData U M}
    (F : p ⟶ q) {G G' : q ⟶ r} (η : G ⟶ G') (H : r ⟶ s) :
    HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.whiskerLeft F η) H =
      (HorizontalBicategoryData.associator F G H).hom ≫
        HorizontalBicategoryData.whiskerLeft F (HorizontalBicategoryData.whiskerRight η H) ≫
          (HorizontalBicategoryData.associator F G' H).inv := by
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv _).2 (HorizontalBicategoryData.associator_naturality_middle F η H)

end Whisker

/-- The horizontal bicategory of a virtual double category `D` on chosen units `U` and chosen
binary composites `M` (Remark 8.3.19): objects, 1-cells and 2-cells, composition of 1-cells and
the hom categories are those of `D.HorizontalBicategoryData U M`; whiskering is the horizontal
composition of Definition 8.3.16 with identity cells; the associator and unitors are the
comparison cells of Observation 8.3.2 between the composites of Lemma 8.3.3. Every horizontal
arrow of `D` is a 1-cell, so `M` asks a composite of every composable pair; for a class `W` of
arrows, take `D.fullSub W` with `Composite.restrictUnit`, `Composite.restrictBinary`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
noncomputable abbrev HorizontalBicategoryData.bicategory
    (U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x))
    (M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)) :
    Bicategory.{w, w} (D.HorizontalBicategoryData U M) where
  whiskerLeft := HorizontalBicategoryData.whiskerLeft
  whiskerRight := HorizontalBicategoryData.whiskerRight
  associator := HorizontalBicategoryData.associator
  leftUnitor := HorizontalBicategoryData.leftUnitor
  rightUnitor := HorizontalBicategoryData.rightUnitor
  whiskerLeft_id := HorizontalBicategoryData.whiskerLeft_id
  whiskerLeft_comp := HorizontalBicategoryData.whiskerLeft_comp
  id_whiskerLeft := HorizontalBicategoryData.id_whiskerLeft
  comp_whiskerLeft := HorizontalBicategoryData.comp_whiskerLeft
  id_whiskerRight := HorizontalBicategoryData.id_whiskerRight
  comp_whiskerRight := HorizontalBicategoryData.comp_whiskerRight
  whiskerRight_id := HorizontalBicategoryData.whiskerRight_id
  whiskerRight_comp := HorizontalBicategoryData.whiskerRight_comp
  whisker_assoc := HorizontalBicategoryData.whisker_assoc
  whisker_exchange := HorizontalBicategoryData.whisker_exchange
  pentagon := HorizontalBicategoryData.pentagon
  triangle := HorizontalBicategoryData.triangle

/-- The horizontal bicategory as an instance, scoped to this namespace (open
`CategoryTheory.VirtualDoubleCategory` to use it; instance search needs the two universe levels
of `Bicategory` fixed, written out, e.g. `Bicategory.associator.{w, w, u}`; a query with free
levels fails).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
noncomputable scoped instance instBicategoryHorizontalBicategoryData
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)} :
    Bicategory.{w, w} (D.HorizontalBicategoryData U @M) :=
  HorizontalBicategoryData.bicategory U M

end VirtualDoubleCategory

end CategoryTheory
