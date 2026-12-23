import Canon.Bridge.Proofs.HigherCat.Theta.OuterFaces
import Canon.Lemmas.HigherCat.Theta.Labelled
import Canon.Lemmas.HigherCat.Theta.Proofs.ExternalSets

/-!
# Gluing simplices with labels on their edges

Let `G` be a diagram of spaces in two variables, a Segal space in the first. Transformations out of
the simplices with labels are determined up to homotopy by those out of two overlapping intervals,
and on one edge by labels that every column of `G` sees as sufficient.

## Main results

* `HigherCat.labelledSimplices.generates_intervals`: overlapping intervals.
* `HigherCat.labelledSimplices.generates_edge`: labels of one edge.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherCat

open Canon (mapSpace)

variable {E : Type} [SmallCategory E] {G : SimplexCategoryᵒᵖ × E ⥤ SSet.{u}}

open SSet.stdSimplex in
/-- A face of a simplex and the union of its two outer facets restrict alike into a row. -/
theorem isWeakEquivalence_row_facets (hK : ∀ p, SSet.KanComplex (G.obj p)) {e : E}
    (hS : IsSegalSpace (CategoryTheory.Prod.sectL _ e ⋙ G)) {m : ℕ} {a d : Fin (m + 1)}
    (h : (a : ℕ) + 2 ≤ d) (hle : face ((Finset.Icc a d).erase a) ⊔ face ((Finset.Icc a d).erase d) ≤
      (face (Finset.Icc a d) : (Δ[m] : SSet.{u}).Subcomplex)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Functor.whiskerRight
      (SSet.Subcomplex.homOfLE hle) discrete)
        (CategoryTheory.Prod.sectL _ e ⋙ Canon.InjectiveReplacement.obj G)) :=
  (isWeakEquivalence_precomp_iff _ (fun k => hK (k, e))
    (mapSpace.isInjectivelyFibrant_row (Canon.InjectiveReplacement.isInjectivelyFibrant hK) e)
    (η := Functor.whiskerLeft (CategoryTheory.Prod.sectL _ e) (Canon.InjectiveReplacement.unit G))
    fun _ => Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _).2
      (hS.generates_outerFaces h).2

theorem LabelledSimplex.label_congr {m : ℕ} {X : Fin m → E ⥤ Type u} {p : SimplexCategoryᵒᵖ × E}
    {x y : LabelledSimplex X p} (h : x = y) {i : Fin m} (a b) :
    x.label i a b = y.label i (h ▸ a) (h ▸ b) := by
  subst h
  rfl

namespace labelledSimplices

open coherentNat (Generates)

variable {m : ℕ} {X : Fin m → E ⥤ Type u}

/-- The labels of all edges between the vertices `a` and `d`. -/
abbrev labels (a d : ℕ) (R : ∀ i, Subfunctor (X i)) : E ⥤ Type u where
  obj e := ∀ i : Fin m, a ≤ i → (i : ℕ) < d → (R i).toFunctor.obj e
  map f := ↾fun y i h h' => (R i).toFunctor.map f (y i h h')
  map_id e := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    refine funext fun i => funext fun h => funext fun h' => ?_
    exact Functor.map_id_apply (R i).toFunctor e (y i h h')
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    refine funext fun i => funext fun h => funext fun h' => ?_
    exact Functor.map_comp_apply (R i).toFunctor f g (y i h h')

open SSet.stdSimplex

theorem mem_face_iff_forall {S : Finset (Fin (m + 1))} {k : SimplexCategoryᵒᵖ}
    {x : (Δ[m] : SSet.{u}).obj k} :
    x ∈ (face S).obj k ↔ ∀ i, (objEquiv x).toOrderHom i ∈ S :=
  Finset.image_subset_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

theorem mem_face_Icc {a d : Fin (m + 1)} {k : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj k} :
    x ∈ (face (Finset.Icc a d)).obj k ↔ a ≤ (objEquiv x).toOrderHom 0 ∧
      (objEquiv x).toOrderHom (Fin.last _) ≤ d := by
  refine mem_face_iff_forall.trans ⟨fun h => ⟨(Finset.mem_Icc.1 (h 0)).1,
    (Finset.mem_Icc.1 (h (Fin.last _))).2⟩, fun h i => Finset.mem_Icc.2
      ⟨h.1.trans ((objEquiv x).toOrderHom.monotone (Fin.zero_le i)),
        ((objEquiv x).toOrderHom.monotone (Fin.le_last i)).trans h.2⟩⟩

/-- A simplex between the vertices `a` and `d` with labels given by an element of `Y`. -/
def fill {Y : E ⥤ Type u} {a d : Fin (m + 1)}
    (y : ∀ i : Fin m, (a : ℕ) ≤ i → (i : ℕ) < d → (Y ⟶ X i))
    {A : (Δ[m] : SSet.{u}).Subcomplex} (hA : A ≤ face (Finset.Icc a d)) :
    external A.toSSet Y ⟶ labelledSimplices X where
  app p := ↾fun x =>
    { simplex := objEquiv x.1.1
      label := fun i h h' => (y i ((Fin.le_def.1 (mem_face_Icc.1 (hA _ x.1.2)).1).trans h)
        (h'.trans_le (Fin.le_def.1 (mem_face_Icc.1 (hA _ x.1.2)).2))).app p.2 x.2 }
  naturality p q f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine LabelledSimplex.ext' rfl fun i _ _ _ _ => ?_
    exact NatTrans.naturality_apply (y i _ _) f.2 x.2

/-- The label of the edge `i`. -/
def labels.proj {a d : ℕ} {R : ∀ i, Subfunctor (X i)} (i : Fin m) (h : a ≤ i) (h' : (i : ℕ) < d) :
    labels a d R ⟶ X i where
  app e := ↾fun y => (y i h h').1

variable {a d : Fin (m + 1)} {R : ∀ i, Subfunctor (X i)}

theorem facets_le : face ((Finset.Icc a d).erase a) ⊔ face ((Finset.Icc a d).erase d) ≤
    (face (Finset.Icc a d) : (Δ[m] : SSet.{u}).Subcomplex) :=
  sup_le ((face_le_face_iff _ _).2 (Finset.erase_subset _ _))
    ((face_le_face_iff _ _).2 (Finset.erase_subset _ _))

theorem mem_facets {k : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj k}
    (h : x ∈ (face (Finset.Icc a d)).obj k) :
    x ∈ (face ((Finset.Icc a d).erase a) ⊔ face ((Finset.Icc a d).erase d)).obj k ↔
      a < (objEquiv x).toOrderHom 0 ∨ (objEquiv x).toOrderHom (Fin.last _) < d := by
  have h' := mem_face_iff_forall.1 h
  refine or_congr (mem_face_iff_forall.trans ⟨fun hx => ?_, fun hx i => ?_⟩)
    (mem_face_iff_forall.trans ⟨fun hx => ?_, fun hx i => ?_⟩)
  · exact lt_of_le_of_ne (Finset.mem_Icc.1 (h' 0)).1 (Finset.ne_of_mem_erase (hx 0)).symm
  · exact Finset.mem_erase.2 ⟨(hx.trans_le ((objEquiv x).toOrderHom.monotone (Fin.zero_le i))).ne',
      h' i⟩
  · exact lt_of_le_of_ne (Finset.mem_Icc.1 (h' _)).2 (Finset.ne_of_mem_erase (hx _))
  · exact Finset.mem_erase.2 ⟨(((objEquiv x).toOrderHom.monotone (Fin.le_last i)).trans_lt hx).ne,
      h' i⟩

theorem fill_mem {p : SimplexCategoryᵒᵖ × E} {A : (Δ[m] : SSet.{u}).Subcomplex}
    (hA : A ≤ face (Finset.Icc a d)) (x : (external A.toSSet (labels a d R)).obj p) :
    (fill labels.proj hA).app p x ∈ (part a d R).obj p :=
  ⟨(mem_face_Icc.1 (hA _ x.1.2)).1, (mem_face_Icc.1 (hA _ x.1.2)).2, fun i _ _ => (x.2 i _ _).2⟩

/-- Every simplex with labels is filled by one with all labels. -/
theorem exists_fill (hR : ∀ i : Fin m, (a : ℕ) ≤ i → (i : ℕ) < d → ∀ e, ((R i).obj e).Nonempty)
    {p : SimplexCategoryᵒᵖ × E} {A : (Δ[m] : SSet.{u}).Subcomplex}
    (hA : A ≤ face (Finset.Icc a d)) {x : (labelledSimplices X).obj p}
    (hx : x ∈ (part a d R).obj p) (h : objEquiv.symm x.simplex ∈ A.obj p.1) :
    ∃ y, (fill (labels.proj (R := R)) hA).app p y = x := by
  classical
  refine ⟨(⟨objEquiv.symm x.simplex, h⟩, fun i h₁ h₂ => if hi : (x.simplex.toOrderHom 0 : ℕ) ≤ i ∧
    (i : ℕ) < x.simplex.toOrderHom (Fin.last _) then ⟨x.label i hi.1 hi.2, hx.2.2 i _ _⟩
      else ⟨_, (hR i h₁ h₂ p.2).choose_spec⟩), ?_⟩
  refine LabelledSimplex.ext' (objEquiv.apply_symm_apply _) fun i _ _ h₁ h₂ => ?_
  exact congrArg Subtype.val (dif_pos ⟨h₁, h₂⟩)

/-- The two outer facets of the face between two vertices. -/
abbrev facets (a d : Fin (m + 1)) : (Δ[m] : SSet.{u}).Subcomplex :=
  face ((Finset.Icc a d).erase a) ⊔ face ((Finset.Icc a d).erase d)

/-- The inclusion of the two outer facets. -/
abbrev facetsι (a d : Fin (m + 1)) : (facets.{u} a d).toSSet ⟶ (face (Finset.Icc a d)).toSSet :=
  SSet.Subcomplex.homOfLE facets_le

theorem outer_le (a d : ℕ) (R : ∀ i, Subfunctor (X i)) :
    part a (d - 1) R ⊔ part (a + 1) d R ≤ part a d R :=
  sup_le (fun _ _ hx => ⟨hx.1, hx.2.1.trans (Nat.sub_le _ _), hx.2.2⟩)
    fun _ _ hx => ⟨a.le_succ.trans hx.1, hx.2⟩

/-- The simplices with all labels as simplices with labels. -/
def fillPart (a d : Fin (m + 1)) (R : ∀ i, Subfunctor (X i)) :
    external (face (Finset.Icc a d) : (Δ[m] : SSet.{u}).Subcomplex).toSSet (labels a d R) ⟶
      (part a d R).toFunctor :=
  Subfunctor.lift (fill labels.proj le_rfl) (by
    rintro p _ ⟨x, rfl⟩
    exact fill_mem le_rfl x)

/-- The simplices that miss an outer vertex, with all labels, as simplices with labels. -/
def fillFacets (a d : Fin (m + 1)) (R : ∀ i, Subfunctor (X i)) :
    external (facets a d).toSSet (labels a d R) ⟶
      (part a (d - 1) R ⊔ part (a + 1) d R).toFunctor :=
  Subfunctor.lift (fill labels.proj facets_le) (by
    rintro p _ ⟨x, rfl⟩
    have h₁ := fill_mem facets_le x
    obtain h₂ | h₂ := (mem_facets (facets_le _ x.1.2)).1 x.1.2
    · exact Or.inr ⟨h₂, h₁.2⟩
    · exact Or.inl ⟨h₁.1, Nat.le_sub_one_of_lt h₂, h₁.2.2⟩)

/-- The simplices between two vertices are glued from those with all labels and those that miss one
of the two vertices. -/
theorem isPullback_fillPart (h : a < d)
    (hR : ∀ i : Fin m, (a : ℕ) ≤ i → (i : ℕ) < d → ∀ e, ((R i).obj e).Nonempty) :
    IsPullback (coherentNat.res (fillPart a d R) G)
      (coherentNat.res (Subfunctor.homOfLe (outer_le a d R)) G)
      (coherentNat.res (external.map (facetsι a d) (labels a d R)) G)
      (coherentNat.res (fillFacets a d R) G) :=
  coherentNat.isPullback_precomp_of_glued _ _ _ _ rfl
    (fun p x => by
      obtain ⟨y, hy⟩ := exists_fill hR le_rfl x.2 (mem_face_Icc.2 ⟨x.2.1, x.2.2.1⟩)
      exact ⟨y, Subtype.ext hy⟩)
    (fun p x => by
      have hx := outer_le _ _ _ _ x.2
      obtain ⟨y, hy⟩ := exists_fill hR facets_le hx (by
        refine (mem_facets (mem_face_Icc.2 ⟨hx.1, hx.2.1⟩)).2 (x.2.symm.imp (fun h₁ => h₁.1)
          fun h₁ => Fin.lt_def.2 (h₁.2.1.trans_lt (by omega))))
      exact ⟨y, Subtype.ext hy⟩)
    fun p x y hxy => by
      have e : (fill labels.proj le_rfl).app p x = (fill labels.proj le_rfl).app p y :=
        congrArg Subtype.val hxy
      have e₁ : x.1.1 = y.1.1 := objEquiv.injective (congrArg LabelledSimplex.simplex e)
      by_cases hx : x.1.1 ∈ (facets a d).obj _
      · exact .inr ⟨(⟨x.1.1, hx⟩, x.2), (⟨y.1.1, e₁ ▸ hx⟩, y.2), rfl, rfl, Subtype.ext e⟩
      · rw [mem_facets x.1.2, not_or, not_lt, not_lt] at hx
        refine .inl (Prod.ext (Subtype.ext e₁) (funext fun i => funext fun h₁ => funext fun h₂ =>
          Subtype.ext ?_))
        exact LabelledSimplex.label_congr e ((Fin.le_def.1 hx.1).trans h₁)
          (h₂.trans_le (Fin.le_def.1 hx.2))

theorem injective_facets (a d : Fin (m + 1)) (Y : E ⥤ Type u) (p : SimplexCategoryᵒᵖ × E) :
    Function.Injective ((external.map (facetsι a d) Y).app p) := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) h)) (congrArg Prod.snd h :)

theorem isHomotopyPullback_fillPart (hK : ∀ p, SSet.KanComplex (G.obj p)) (h : a < d)
    (hR : ∀ i : Fin m, (a : ℕ) ≤ i → (i : ℕ) < d → ∀ e, ((R i).obj e).Nonempty) :
    IsHomotopyPullback (coherentNat.res (fillPart a d R) G)
      (coherentNat.res (Subfunctor.homOfLe (outer_le a d R)) G)
      (coherentNat.res (external.map (facetsι a d) (labels a d R)) G)
      (coherentNat.res (fillFacets a d R) G) := by
  have hKan : ∀ F : SimplexCategoryᵒᵖ × E ⥤ SSet.{u}, SSet.KanComplex (coherentNat F G) := fun _ =>
    coherentNat.kanComplex_of_kanComplex hK
  have := hKan ((external (face (Finset.Icc a d)).toSSet (labels a d R)) ⋙ discrete)
  have := hKan ((external (facets a d).toSSet (labels a d R)) ⋙ discrete)
  have := hKan ((part a (d - 1) R ⊔ part (a + 1) d R).toFunctor ⋙ discrete)
  have := coherentNat.mono_whiskerRight_discrete _ (injective_facets a d (labels a d R))
  have := coherentNat.fibration_precomp_of_mono
    (Functor.whiskerRight (external.map (facetsι a d) (labels a d R)) discrete) hK
  exact CobordismSingularities.Pullback.isHomotopyPullback_of_isPullback_of_fibration_left
    (isPullback_fillPart h hR)

/-- **The step**: the simplices between `a` and `d` are generated by those that miss `a` or `d`. -/
theorem generates_step (hK : ∀ p, SSet.KanComplex (G.obj p))
    (hS : ∀ e, IsSegalSpace (CategoryTheory.Prod.sectL _ e ⋙ G)) (h : (a : ℕ) + 2 ≤ d)
    (hR : ∀ i e, ((R i).obj e).Nonempty) :
    Generates G (part a (d - 1) R ⊔ part (a + 1) d R) (part a d R) :=
  ⟨outer_le _ _ _, isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
    (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
      (isPullback_fillPart (Fin.lt_def.2 (by omega)) fun i _ _ => hR i)
        (coherentNat.rlp_monomorphisms_res _ (injective_facets a d _) hK
          (isWeakEquivalence_res_external hK _ _ fun e =>
            isWeakEquivalence_row_facets hK (hS e) h _)))⟩

/-- Labels in smaller subdiagrams. -/
def labelsMap {a d : ℕ} {R R' : ∀ i, Subfunctor (X i)}
    (h : ∀ i : Fin m, a ≤ i → (i : ℕ) < d → R i ≤ R' i) : labels a d R ⟶ labels a d R' where
  app _ := ↾fun y i h₁ h₂ => ⟨(y i h₁ h₂).1, h i h₁ h₂ _ (y i h₁ h₂).2⟩

/-- The labels of a single edge. -/
def edgeLabel (i : Fin m) (R : ∀ i, Subfunctor (X i)) : labels i (i + 1) R ⟶ (R i).toFunctor where
  app _ := ↾fun y => y i le_rfl i.val.lt_succ_self

theorem isIso_edgeLabel (i : Fin m) (R : ∀ i, Subfunctor (X i)) : IsIso (edgeLabel i R) := by
  have (e : E) : IsIso ((edgeLabel i R).app e) := (isIso_iff_bijective _).2 ⟨fun y y' h => by
    refine funext fun j => funext fun h₁ => funext fun h₂ => ?_
    obtain rfl : i = j := Fin.ext (by omega)
    exact h, fun x => ⟨fun j h₁ h₂ => (Fin.ext (by omega) : i = j) ▸ x, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- **Labels of one edge.** -/
theorem generates_edge (hK : ∀ p, SSet.KanComplex (G.obj p)) (i : Fin m)
    {R R' : ∀ i, Subfunctor (X i)} (hR : ∀ e, ((R i).obj e).Nonempty)
    (h : ∀ k, Generates (CategoryTheory.Prod.sectR k E ⋙ G) (R i) (R' i)) :
    Generates G (part i (i + 1) R) (part i (i + 1) R') := by
  have hle : ∀ j : Fin m, (i : ℕ) ≤ j → (j : ℕ) < i + 1 → R j ≤ R' j := fun j h₁ h₂ => by
    obtain rfl : i = j := Fin.ext (by omega)
    exact (h (op ⦋0⦌)).1
  have hlab (k : SimplexCategoryᵒᵖ) : IsWeakEquivalence
      (coherentNat.res (labelsMap hle) (CategoryTheory.Prod.sectR k E ⋙ G)) := by
    have := isIso_edgeLabel i R
    have := isIso_edgeLabel i R'
    have h₁ := coherentNat.isIso_res (G := CategoryTheory.Prod.sectR k E ⋙ G) (edgeLabel i R)
    have h₂ := coherentNat.isIso_res (G := CategoryTheory.Prod.sectR k E ⋙ G) (edgeLabel i R')
    have e : coherentNat.res (edgeLabel i R') (CategoryTheory.Prod.sectR k E ⋙ G) ≫
        coherentNat.res (labelsMap hle) (CategoryTheory.Prod.sectR k E ⋙ G) =
          coherentNat.res (Subfunctor.homOfLe (h k).1) (CategoryTheory.Prod.sectR k E ⋙ G) ≫
            coherentNat.res (edgeLabel i R) (CategoryTheory.Prod.sectR k E ⋙ G) := rfl
    refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso
      (coherentNat.res (edgeLabel i R') (CategoryTheory.Prod.sectR k E ⋙ G))) ?_
    rw [e]
    exact (h k).2.comp (isWeakEquivalence_of_isIso _)
  refine ⟨fun _ _ hx => ⟨hx.1, hx.2.1, fun j h₁ h₂ => hle j (hx.1.trans h₁) (h₂.trans_le hx.2.1) _
    (hx.2.2 j h₁ h₂)⟩, ?_⟩
  have hR' : ∀ R : ∀ i, Subfunctor (X i), (∀ e, ((R i).obj e).Nonempty) → ∀ j : Fin m,
      (i.castSucc : ℕ) ≤ j → (j : ℕ) < i.succ → ∀ e, ((R j).obj e).Nonempty := by
    intro R hR j h₁ h₂
    obtain rfl : i = j := Fin.ext (by simp at h₁ h₂; omega)
    exact hR
  have sq := isHomotopyPullback_fillPart (G := G) hK i.castSucc_lt_succ (hR' R hR)
  have sq' := isHomotopyPullback_fillPart (G := G) hK i.castSucc_lt_succ (hR' R' fun e =>
    (hR e).mono ((h (op ⦋0⦌)).1 e))
  have houter : Generates G
      (part i.castSucc (i.succ - 1) R ⊔ part (i.castSucc + 1) i.succ R)
      (part i.castSucc (i.succ - 1) R' ⊔ part (i.castSucc + 1) i.succ R') := .of_eq (by
    ext p x
    have h₀ : ∀ R : ∀ i, Subfunctor (X i), (ends x).2 ≤ (ends x).1 → HasLabels R x :=
      fun _ h _ h₁ h₂ => absurd (h₁.trans_lt h₂) h.not_gt
    have h₁ := h₀ R
    have h₂ := h₀ R'
    simp only [Subfunctor.max_obj, Set.mem_union, mem_part, Fin.val_castSucc, Fin.val_succ]
    generalize (ends x).1 = x₀, (ends x).2 = x₁, HasLabels R x = L, HasLabels R' x = L' at h₁ h₂ ⊢
    clear * - h₁ h₂
    grind)
  exact sq'.isWeakEquivalence_of_map sq
    (isWeakEquivalence_res_external' hK _ (labelsMap hle) hlab) houter.2
    (isWeakEquivalence_res_external' hK _ (labelsMap hle) hlab) rfl rfl rfl rfl

theorem generates_intervals_aux (hK : ∀ p, SSet.KanComplex (G.obj p))
    (hS : ∀ e, IsSegalSpace (CategoryTheory.Prod.sectL _ e ⋙ G))
    (hR : ∀ i e, ((R i).obj e).Nonempty) : ∀ (n : ℕ) {a b c d : ℕ}, a + n = d → a ≤ b → b ≤ c →
      c ≤ d → d ≤ m → Generates G (part a c R ⊔ part b d R) (part a d R)
  | 0, a, b, c, d, hn, hab, hbc, hcd, _ => by
    obtain rfl : a = b := by omega
    obtain rfl : c = d := by omega
    exact .of_eq (sup_idem _)
  | n + 1, a, b, c, d, hn, hab, hbc, hcd, hd => by
    by_cases h : a = b ∨ c = d
    · refine .of_eq (le_antisymm (sup_le (fun _ _ hx => ⟨hx.1, hx.2.1.trans hcd, hx.2.2⟩)
        fun _ _ hx => ⟨hab.trans hx.1, hx.2⟩) ?_)
      obtain rfl | rfl := h
      exacts [le_sup_right, le_sup_left]
    have h₁ := generates_intervals_aux hK hS hR n (a := a) (b := b) (c := c) (d := a + n) rfl hab
      hbc (by omega) (by omega)
    have h₂ := generates_intervals_aux hK hS hR n (a := a + 1) (b := b) (c := a + n) (d := d)
      (by omega) (by omega) (by omega) (by omega) hd
    have h₃ := generates_step (a := ⟨a, by omega⟩) (d := ⟨d, by omega⟩) hK hS
      (by dsimp only; omega) hR
    obtain ⟨e₁, e₂, e₃, e₄⟩ :
        part a c R ⊔ part b d R = part a c R ⊔ part b (a + n) R ⊔ part b d R ∧
        (part a c R ⊔ part b (a + n) R) ⊓ part b d R = part a (a + n) R ⊓ part b d R ∧
        part a (a + n) R ⊔ part b d R =
          part a (a + n) R ⊔ (part (a + 1) (a + n) R ⊔ part b d R) ∧
        part a (a + n) R ⊓ (part (a + 1) (a + n) R ⊔ part b d R) =
          part a (a + n) R ⊓ part (a + 1) d R := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · ext p x
        have h₀ := ends_le x
        simp only [Subfunctor.max_obj, Subfunctor.min_obj, Set.mem_union, Set.mem_inter_iff,
          mem_part]
        generalize (ends x).1 = x₀, (ends x).2 = x₁, HasLabels R x = L at h₀ ⊢
        clear hK hS hR h₁ h₂ h₃
        grind
    dsimp only at h₃
    rw [show d - 1 = a + n by omega] at h₃
    exact (Generates.of_eq e₁).trans ((h₁.sup hK (.of_eq rfl) (.of_eq e₂)).trans
      ((Generates.of_eq e₃).trans ((Generates.sup hK (.of_eq rfl) h₂ (.of_eq e₄)).trans h₃)))

/-- **Overlapping intervals** generate their union. -/
theorem generates_intervals (hK : ∀ p, SSet.KanComplex (G.obj p))
    (hS : ∀ e, IsSegalSpace (CategoryTheory.Prod.sectL _ e ⋙ G))
    (hR : ∀ i e, ((R i).obj e).Nonempty) {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Generates G (part a c R ⊔ part b d R) (part a d R) := by
  have key : ∀ b, part b d R = part b (min d m) R := fun b => by
    ext p x
    have hx : (ends x).2 ≤ m := Fin.is_le _
    simp only [mem_part, le_min_iff, hx, and_true]
  by_cases hc : c ≤ m
  · rw [key a, key b]
    exact generates_intervals_aux hK hS hR (min d m - a) (by omega) hab hbc (le_min hcd hc)
      (min_le_right _ _)
  · refine .of_eq (le_antisymm (sup_le (fun _ _ hx => ⟨hx.1, hx.2.1.trans hcd, hx.2.2⟩)
      fun _ _ hx => ⟨hab.trans hx.1, hx.2⟩) fun _ x hx => Or.inl ⟨hx.1, ?_, hx.2.2⟩)
    exact (Fin.is_le _).trans (not_le.1 hc).le

/-- **Labels of one edge that lie in one of two subdiagrams.** -/
theorem generates_edge_sup (hK : ∀ p, SSet.KanComplex (G.obj p)) (i : Fin m)
    {R R' : ∀ i, Subfunctor (X i)} (hR : ∀ e, ((R i ⊔ R' i).obj e).Nonempty)
    (h : ∀ k, IsWeakEquivalence (coherentNat.res (R i ⊔ R' i).ι
      (CategoryTheory.Prod.sectR k E ⋙ G))) :
    Generates G (part i (i + 1) R ⊔ part i (i + 1) R') (part i (i + 1) fun _ => ⊤) := by
  refine (Generates.of_eq ?_).trans (generates_edge hK i (R := fun j => R j ⊔ R' j) hR fun k =>
    Generates.top_iff.2 (h k))
  refine le_antisymm (sup_le (fun _ _ hx => ⟨hx.1, hx.2.1, fun j h₁ h₂ => .inl (hx.2.2 j h₁ h₂)⟩)
    fun _ _ hx => ⟨hx.1, hx.2.1, fun j h₁ h₂ => .inr (hx.2.2 j h₁ h₂)⟩) fun p x hx => ?_
  have key : ∀ j : Fin m, (ends x).1 ≤ j → (j : ℕ) < (ends x).2 → i = j := fun j h₁ h₂ =>
    Fin.ext (le_antisymm (hx.1.trans h₁) (Nat.le_of_lt_succ (h₂.trans_le hx.2.1)))
  by_cases hi : (ends x).1 ≤ i ∧ (i : ℕ) < (ends x).2
  · refine (hx.2.2 i hi.1 hi.2).imp (fun h => ⟨hx.1, hx.2.1, fun j h₁ h₂ => ?_⟩)
      fun h => ⟨hx.1, hx.2.1, fun j h₁ h₂ => ?_⟩ <;>
    · obtain rfl := key j h₁ h₂
      exact h
  · exact .inl ⟨hx.1, hx.2.1, fun j h₁ h₂ => absurd (key j h₁ h₂ ▸ ⟨h₁, h₂⟩) hi⟩

end labelledSimplices

end HigherCat
