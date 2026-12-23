import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.OneColour

/-!
# Graphs of one colour are combinations of trees

In every model of the Soergel calculus of a Demazure surjective realization, the graphs that start
at one strand of colour `s` and use no other colour are combinations of trees with polynomials in
their regions.

## Main results

* `ComplementaryLemmas.SoergelCalculus.comp_evalWord_mem_trees`
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.SoergelCalculus

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W} (D : P.DiagrammaticHeckeModel cs)

/-- A strand of colour `s` splits, its right branch goes on as `φ`, and `f` stands at its left. -/
def grow {s : B} (f : SymmetricAlgebra k (Dual k h)) (Y : D.C) :
    (D.gens.obj s ⟶ Y) →ₗ[k] (D.gens.obj s ⟶ D.gens.obj s ⊗ Y) where
  toFun φ := D.gens.polyLeft f (D.gens.obj s) ≫ D.gens.split s ≫ D.gens.obj s ◁ φ
  map_add' φ ψ := by
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, Preadditive.comp_add]
  map_smul' t φ := by
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul]; rfl

/-- The definition of `grow`. -/
theorem grow_apply {s : B} (f : SymmetricAlgebra k (Dual k h)) {Y : D.C} (φ : D.gens.obj s ⟶ Y) :
    grow D f Y φ = D.gens.polyLeft f (D.gens.obj s) ≫ D.gens.split s ≫ D.gens.obj s ◁ φ := rfl

/-- A further polynomial at the left. -/
theorem polyLeft_grow {s : B} (f g : SymmetricAlgebra k (Dual k h)) {Y : D.C}
    (φ : D.gens.obj s ⟶ Y) :
    D.gens.polyLeft f (D.gens.obj s) ≫ grow D g Y φ = grow D (g * f) Y φ := by
  rw [grow_apply, grow_apply, polyLeft_comp_polyLeft_assoc]

/-- What happens beside the left branch happens to the right branch. -/
theorem grow_whiskerLeft {s : B} (f : SymmetricAlgebra k (Dual k h)) {Y Z : D.C}
    (φ : D.gens.obj s ⟶ Y) (ψ : Y ⟶ Z) :
    grow D f Y φ ≫ D.gens.obj s ◁ ψ = grow D f Z (φ ≫ ψ) := by
  simp only [grow_apply, Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- A new start dot at the left of everything. -/
theorem comp_startDot {s : B} {δ : Dual k h} (hδ : δ (P.coroot s) = 1) {Y : D.C}
    (φ : D.gens.obj s ⟶ Y) : φ ≫ (λ_ _).inv ≫ D.gens.startDot s ▷ Y =
      grow D (SymmetricAlgebra.ι k _ δ) Y φ - grow D 1 Y
        (D.gens.polyLeft (P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ δ)) (D.gens.obj s) ≫
          φ) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange, reassoc_of% startDot_strand D hδ,
    Preadditive.sub_comp, grow_apply, grow_apply, polyLeft_one, Category.id_comp,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

/-- The left branch ends. -/
theorem grow_endDot {s : B} (f : SymmetricAlgebra k (Dual k h)) {Y : D.C}
    (φ : D.gens.obj s ⟶ Y) : grow D f Y φ ≫ D.gens.endDot s ▷ Y ≫ (λ_ _).hom =
      D.gens.polyLeft f (D.gens.obj s) ≫ φ := by
  simp only [grow_apply, Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% D.counit s]

/-- The left branch splits. -/
theorem grow_split {s : B} (f : SymmetricAlgebra k (Dual k h)) {Y : D.C}
    (φ : D.gens.obj s ⟶ Y) : grow D f Y φ ≫ D.gens.split s ▷ Y ≫ (α_ _ _ _).hom =
      grow D f _ (grow D 1 Y φ) := by
  simp only [grow_apply, Category.assoc, polyLeft_one, Category.id_comp]
  rw [whisker_exchange_assoc, reassoc_of% D.coassoc s, associator_naturality_right,
    Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]

/-- The first two branches merge. -/
theorem grow_merge {s : B} {δ : Dual k h} (hδ : δ (P.coroot s) = 1)
    {f g d : SymmetricAlgebra k (Dual k h)}
    (hd : SymmetricAlgebra.ι k _ (P.root s) * d = g - P.polyAction cs (cs.simple s) g) {Y : D.C}
    (φ : D.gens.obj s ⟶ Y) : grow D f _ (grow D g Y φ) ≫ (α_ _ _ _).inv ≫ D.gens.merge s ▷ Y =
      grow D (d * f) Y φ := by
  simp only [grow_apply, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [associator_inv_naturality_right_assoc, whisker_exchange, reassoc_of% merge_split D hδ,
    reassoc_of% split_polyLeft_merge D hd, polyLeft_comp_polyLeft_assoc]

/-- `grow` for the object of a colour sequence. -/
def growWord {s : B} (f : SymmetricAlgebra k (Dual k h)) (y : List B) :
    (D.gens.obj s ⟶ D.gens.wordObj y) →ₗ[k] (D.gens.obj s ⟶ D.gens.wordObj (s :: y)) :=
  grow D f (D.gens.wordObj y)

/-- The trees of colour `s` that grow from one strand, with polynomials in their regions. -/
inductive IsTree (s : B) : ∀ y : List B, (D.gens.obj s ⟶ D.gens.wordObj y) → Prop
  /-- The strand ends, with a polynomial in the region at its left. -/
  | endDot (f : SymmetricAlgebra k (Dual k h)) :
      IsTree s [] (D.gens.polyLeft f (D.gens.obj s) ≫ D.gens.endDot s)
  /-- The strand splits, and a tree grows from its right branch. -/
  | split (f : SymmetricAlgebra k (Dual k h)) {y : List B} {φ : D.gens.obj s ⟶ D.gens.wordObj y}
      (hφ : IsTree s y φ) : IsTree s (s :: y) (growWord D f y φ)

/-- The combinations of trees. -/
def trees (s : B) (y : List B) : Submodule k (D.gens.obj s ⟶ D.gens.wordObj y) :=
  Submodule.span k {φ | IsTree D s y φ}

variable {D}

/-- A linear map that takes trees to combinations of trees takes combinations of trees to
combinations of trees. -/
theorem map_mem_trees {s : B} {y z : List B}
    (F : (D.gens.obj s ⟶ D.gens.wordObj y) →ₗ[k] (D.gens.obj s ⟶ D.gens.wordObj z))
    (hF : ∀ φ, IsTree D s y φ → F φ ∈ trees D s z) {φ : D.gens.obj s ⟶ D.gens.wordObj y}
    (hφ : φ ∈ trees D s y) : F φ ∈ trees D s z :=
  (Submodule.span_le (p := (trees D s z).comap F)).2 hF hφ

/-- `growWord` of a combination of trees is one. -/
theorem growWord_mem_trees {s : B} {y : List B} (f : SymmetricAlgebra k (Dual k h))
    {φ : D.gens.obj s ⟶ D.gens.wordObj y} (hφ : φ ∈ trees D s y) :
    growWord D f y φ ∈ trees D s (s :: y) :=
  map_mem_trees (growWord D f y) (fun _ hφ => Submodule.subset_span (.split f hφ)) hφ

/-- A further polynomial at the left, for colour sequences. -/
theorem polyLeft_growWord {s : B} (f g : SymmetricAlgebra k (Dual k h)) {y : List B}
    (φ : D.gens.obj s ⟶ D.gens.wordObj y) :
    D.gens.polyLeft f (D.gens.obj s) ≫ growWord D g y φ = growWord D (g * f) y φ :=
  polyLeft_grow D f g φ

/-- Polynomials at the left keep combinations of trees. -/
theorem polyLeft_comp_mem_trees {s : B} {y : List B} (f : SymmetricAlgebra k (Dual k h))
    {φ : D.gens.obj s ⟶ D.gens.wordObj y} (hφ : φ ∈ trees D s y) :
    D.gens.polyLeft f (D.gens.obj s) ≫ φ ∈ trees D s y := by
  refine map_mem_trees (Linear.leftComp k _ (D.gens.polyLeft f (D.gens.obj s))) ?_ hφ
  rintro _ (g | ⟨g, hψ⟩)
  · exact Set.mem_of_eq_of_mem (polyLeft_comp_polyLeft_assoc D.gens f g (D.gens.obj s)
      (D.gens.endDot s)) (Submodule.subset_span (.endDot (g * f)))
  · exact Set.mem_of_eq_of_mem (polyLeft_growWord f g _)
      (Submodule.subset_span (.split (g * f) hψ))

/-- A layer that leaves the left branch alone acts on the right branch. -/
theorem growWord_evalLayer {s : B} (f : SymmetricAlgebra k (Dual k h)) (l r : List B)
    (g : P.Generator) (φ : D.gens.obj s ⟶ D.gens.wordObj (l ++ (g.bottom ++ r))) :
    growWord D f _ φ ≫ D.gens.evalLayer ⟨s :: l, g, r⟩ =
      growWord D f (l ++ (g.top ++ r)) (φ ≫ D.gens.evalLayer ⟨l, g, r⟩) :=
  (congrArg (grow D f _ φ ≫ ·) (evalLayer_cons D.gens s l g r)).trans (grow_whiskerLeft D f φ _)

/-- The second colour of an alternating word occurs in it. -/
theorem mem_braidWord {s t : B} (hm : M s t ≠ 0) : t ∈ CoxeterSystem.braidWord M s t := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [CoxeterSystem.braidWord, hn, CoxeterSystem.alternatingWord_succ]
  simp

/-- Adding a layer of colour `s` to a tree gives a combination of trees. -/
theorem comp_evalLayer_mem_trees {s : B} {δ : Dual k h} (hδ : δ (P.coroot s) = 1) (l r : List B)
    (g : P.Generator) (hl : ∀ t ∈ l, t = s) (hg : ∀ t ∈ g.bottom ++ g.top, t = s)
    {φ : D.gens.obj s ⟶ D.gens.wordObj (l ++ (g.bottom ++ r))}
    (hφ : φ ∈ trees D s (l ++ (g.bottom ++ r))) :
    φ ≫ D.gens.evalLayer ⟨l, g, r⟩ ∈ trees D s (l ++ (g.top ++ r)) := by
  induction l with
  | cons t l ih =>
    obtain rfl := hl t List.mem_cons_self
    refine map_mem_trees (Linear.rightComp k _ (D.gens.evalLayer ⟨t :: l, g, r⟩)) ?_ hφ
    rintro _ (- | ⟨f, hψ⟩)
    exact Set.mem_of_eq_of_mem (growWord_evalLayer f l r g _) (growWord_mem_trees f
      (ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) (Submodule.subset_span hψ)))
  | nil =>
    cases g with
    | startDot t =>
      obtain rfl := hg t List.mem_cons_self
      exact Set.mem_of_eq_of_mem ((congrArg (φ ≫ ·) (evalLayer_startDot D.gens t r)).trans
        (comp_startDot D hδ φ)) (sub_mem (growWord_mem_trees _ hφ)
          (growWord_mem_trees 1 (polyLeft_comp_mem_trees _ hφ)))
    | endDot t =>
      obtain rfl := hg t List.mem_cons_self
      refine map_mem_trees (Linear.rightComp k _ (D.gens.evalLayer ⟨[], .endDot t, r⟩)) ?_ hφ
      rintro _ (- | ⟨f, hψ⟩)
      exact Set.mem_of_eq_of_mem ((congrArg (grow D f _ _ ≫ ·) (evalLayer_endDot D.gens t r)).trans
        (grow_endDot D f _)) (polyLeft_comp_mem_trees f (Submodule.subset_span hψ))
    | merge t =>
      obtain rfl := hg t List.mem_cons_self
      refine map_mem_trees (Linear.rightComp k _ (D.gens.evalLayer ⟨[], .merge t, r⟩)) ?_ hφ
      rintro _ (- | ⟨f, - | ⟨g, hψ⟩⟩)
      have hd := root_mul_demazure P cs t g
      exact Set.mem_of_eq_of_mem ((congrArg (grow D f _ _ ≫ ·) (evalLayer_merge D.gens t r)).trans
        (grow_merge D hδ hd _)) (growWord_mem_trees _ (Submodule.subset_span hψ))
    | split t =>
      obtain rfl := hg t List.mem_cons_self
      refine map_mem_trees (Linear.rightComp k _ (D.gens.evalLayer ⟨[], .split t, r⟩)) ?_ hφ
      rintro _ (- | ⟨f, hψ⟩)
      exact Set.mem_of_eq_of_mem ((congrArg (grow D f _ _ ≫ ·) (evalLayer_split D.gens t r)).trans
        (grow_split D f _)) (growWord_mem_trees f (growWord_mem_trees 1 (Submodule.subset_span hψ)))
    | vertex t u htu hm =>
      have ht := hg t (List.mem_append_right _ (mem_braidWord (by rwa [M.symmetric])))
      exact absurd (ht.trans (hg u (List.mem_append_left _ (mem_braidWord hm))).symm) htu
    | box i f =>
      exact Set.mem_of_eq_of_mem ((congrArg (φ ≫ ·) (evalLayer_box D.gens i f r)).trans
        (polyLeft_comp D.gens f φ).symm) (polyLeft_comp_mem_trees _ hφ)

/-- A graph whose layers use only the colour `s` takes trees to combinations of trees. -/
theorem comp_evalWord_mem_trees {s : B} {δ : Dual k h} (hδ : δ (P.coroot s) = 1)
    {ls : List P.Layer} {x y : List B} {n : ℤ} (hls : IsGraph ls x y n)
    (hs : ∀ a ∈ ls, ∀ t ∈ a.bottom ++ a.top, t = s) {φ : D.gens.obj s ⟶ D.gens.wordObj x}
    (hφ : φ ∈ trees D s x) : φ ≫ D.gens.evalWord ls x y ∈ trees D s y := by
  induction hls using IsGraph.induction with
  | nil x =>
    rwa [SoergelGenerators.evalWord, dif_pos rfl, eqToHom_refl, Category.comp_id]
  | cons a hls ih =>
    rw [SoergelGenerators.evalWord, dif_pos rfl, eqToHom_refl, Category.id_comp, ← Category.assoc]
    obtain ⟨l, g, r⟩ := a
    have ha := hs _ List.mem_cons_self
    refine ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) (comp_evalLayer_mem_trees hδ l r g
      (fun t ht => ha t (List.mem_append_left _ (List.mem_append_left _ ht))) (fun t ht => ?_) hφ)
    rcases List.mem_append.1 ht with ht | ht
    · exact ha t (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ht)))
    · exact ha t (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ht)))

end ComplementaryLemmas.SoergelCalculus
