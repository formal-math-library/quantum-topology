import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.Trees

/-!
# Morphisms of a model with one colour

In a model of the Soergel calculus with a single colour `s` in which every morphism is a combination
of graphs, every morphism that starts at one strand is a combination of trees, and every morphism
that starts at the unit is a polynomial or a combination of trees on a start dot.

## Main results

* `ComplementaryLemmas.SoergelCalculus.trees_eq_top`, `ComplementaryLemmas.SoergelCalculus.rooted_eq_top`
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.SoergelCalculus

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W} (D : P.DiagrammaticHeckeModel cs)

/-- The strand itself is a combination of trees. -/
theorem rightUnitor_inv_mem_trees (s : B) : (ρ_ (D.gens.obj s)).inv ∈ trees D s [s] := by
  have h1 : D.gens.split s ≫ D.gens.obj s ◁ D.gens.endDot s = (ρ_ _).inv := by
    rw [← cancel_mono (ρ_ _).hom, Category.assoc, D.counit', Iso.inv_hom_id]
  have h2 : grow D 1 _ (D.gens.polyLeft 1 (D.gens.obj s) ≫ D.gens.endDot s) =
      (ρ_ (D.gens.obj s)).inv := by
    rw [grow_apply, polyLeft_one, Category.id_comp, Category.id_comp, h1]
  exact Set.mem_of_eq_of_mem h2.symm (Submodule.subset_span (.split 1 (.endDot 1)))

/-- The combinations of graphs of colour `s` that start with no strand: polynomials, and trees on a
start dot. -/
def rooted (s : B) : ∀ y : List B, Submodule k (𝟙_ D.C ⟶ D.gens.wordObj y)
  | [] => LinearMap.range (show SymmetricAlgebra k (Dual k h) →ₗ[k] (𝟙_ D.C ⟶ 𝟙_ D.C) from
      D.gens.box.toLinearMap)
  | t :: y => (trees D s (t :: y)).map (Linear.leftComp k _ (D.gens.startDot s))

variable {D}

/-- A polynomial is a graph without strands. -/
theorem box_mem_rooted (s : B) (f : SymmetricAlgebra k (Dual k h)) :
    (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) ∈ rooted D s [] :=
  ⟨f, rfl⟩

/-- Boxes multiply. -/
theorem box_comp_box (f g : SymmetricAlgebra k (Dual k h)) :
    (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.box g = D.gens.box (g * f) := by
  rw [map_mul]; rfl

/-- A tree on a start dot, also if it has no top strand left. -/
theorem startDot_comp_mem_rooted {s : B} {y : List B} {φ : D.gens.obj s ⟶ D.gens.wordObj y}
    (hφ : φ ∈ trees D s y) : D.gens.startDot s ≫ φ ∈ rooted D s y := by
  cases y with
  | cons t y => exact Submodule.mem_map_of_mem hφ
  | nil =>
    refine (Submodule.span_le (p := (rooted D s []).comap (Linear.leftComp k _
      (D.gens.startDot s)))).2 ?_ hφ
    rintro _ ⟨f⟩
    have e : D.gens.startDot s ≫ D.gens.polyLeft f (D.gens.obj s) ≫ D.gens.endDot s =
        D.gens.box (SymmetricAlgebra.ι k _ (P.root s) * f) := by
      rw [← polyLeft_comp_assoc, polyLeft_unit, D.barbell, box_comp_box]
    change D.gens.startDot s ≫ D.gens.polyLeft f (D.gens.obj s) ≫ D.gens.endDot s ∈ rooted D s []
    exact Set.mem_of_eq_of_mem e (box_mem_rooted s _)

/-- Adding a layer of colour `s` to a graph without lower strands. -/
theorem comp_evalLayer_mem_rooted {s : B} {δ : Dual k h} (hδ : δ (P.coroot s) = 1) (l r : List B)
    (g : P.Generator) (hl : ∀ t ∈ l, t = s) (hg : ∀ t ∈ g.bottom ++ g.top, t = s)
    {φ : 𝟙_ D.C ⟶ D.gens.wordObj (l ++ (g.bottom ++ r))}
    (hφ : φ ∈ rooted D s (l ++ (g.bottom ++ r))) :
    φ ≫ D.gens.evalLayer ⟨l, g, r⟩ ∈ rooted D s (l ++ (g.top ++ r)) := by
  have key {φ : D.gens.obj s ⟶ D.gens.wordObj (l ++ (g.bottom ++ r))}
      (hφ : φ ∈ trees D s (l ++ (g.bottom ++ r))) :
      (D.gens.startDot s ≫ φ) ≫ D.gens.evalLayer ⟨l, g, r⟩ ∈ rooted D s (l ++ (g.top ++ r)) :=
    Set.mem_of_eq_of_mem (Category.assoc _ _ _)
      (startDot_comp_mem_rooted (comp_evalLayer_mem_trees hδ l r g hl hg hφ))
  rcases l with - | ⟨t, l⟩
  · cases g with
    | startDot t =>
      obtain rfl := hg t List.mem_cons_self
      rcases r with - | ⟨u, r⟩
      · obtain ⟨f, rfl⟩ := hφ
        have e : (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (λ_ _).inv ≫ D.gens.startDot t ▷ 𝟙_ D.C =
            D.gens.startDot t ≫ D.gens.polyLeft f (D.gens.obj t) ≫ (ρ_ _).inv := by
          rw [← polyLeft_comp_assoc, polyLeft_unit, unitors_inv_equal,
            ← rightUnitor_inv_naturality]
        exact Set.mem_of_eq_of_mem ((congrArg (_ ≫ ·) (evalLayer_startDot D.gens t [])).trans e)
          (startDot_comp_mem_rooted (polyLeft_comp_mem_trees f (rightUnitor_inv_mem_trees D t)))
      · obtain ⟨φ, hφ, rfl⟩ := hφ
        exact key hφ
    | endDot t => obtain ⟨φ, hφ, rfl⟩ := hφ; exact key hφ
    | merge t => obtain ⟨φ, hφ, rfl⟩ := hφ; exact key hφ
    | split t => obtain ⟨φ, hφ, rfl⟩ := hφ; exact key hφ
    | vertex t u htu hm =>
      have ht := hg t (List.mem_append_right _ (mem_braidWord (by rwa [M.symmetric])))
      exact absurd (ht.trans (hg u (List.mem_append_left _ (mem_braidWord hm))).symm) htu
    | box i f =>
      rcases r with - | ⟨u, r⟩
      · obtain ⟨g, rfl⟩ := hφ
        exact Set.mem_of_eq_of_mem (((congrArg (_ ≫ ·) (evalLayer_box D.gens i f [])).trans
          (congrArg (_ ≫ ·) (polyLeft_unit D.gens (f : SymmetricAlgebra k (Dual k h))))).trans
            (box_comp_box g f)) (box_mem_rooted s _)
      · obtain ⟨φ, hφ, rfl⟩ := hφ
        exact key hφ
  · obtain ⟨φ, hφ, rfl⟩ := hφ
    exact key hφ

/-- A graph of colour `s` takes graphs without lower strands to such graphs. -/
theorem comp_evalWord_mem_rooted {s : B} {δ : Dual k h} (hδ : δ (P.coroot s) = 1)
    {ls : List P.Layer} {x y : List B} {n : ℤ} (hls : IsGraph ls x y n)
    (hs : ∀ a ∈ ls, ∀ t ∈ a.bottom ++ a.top, t = s) {φ : 𝟙_ D.C ⟶ D.gens.wordObj x}
    (hφ : φ ∈ rooted D s x) : φ ≫ D.gens.evalWord ls x y ∈ rooted D s y := by
  induction hls using IsGraph.induction with
  | nil x =>
    rwa [SoergelGenerators.evalWord, dif_pos rfl, eqToHom_refl, Category.comp_id]
  | cons a hls ih =>
    rw [SoergelGenerators.evalWord, dif_pos rfl, eqToHom_refl, Category.id_comp, ← Category.assoc]
    obtain ⟨l, g, r⟩ := a
    have ha := hs _ List.mem_cons_self
    refine ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) (comp_evalLayer_mem_rooted hδ l r g
      (fun t ht => ha t (List.mem_append_left _ (List.mem_append_left _ ht))) (fun t ht => ?_) hφ)
    rcases List.mem_append.1 ht with ht | ht
    · exact ha t (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ht)))
    · exact ha t (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ht)))

variable (D) in
/-- Every morphism between the objects of two colour sequences is a combination of graphs. -/
def IsSpannedByGraphs : Prop :=
  ∀ x y : List B, Submodule.span k
    {φ | ∃ (ls : List P.Layer) (n : ℤ), IsGraph ls x y n ∧ φ = D.gens.evalWord ls x y} = ⊤

/-- With one colour, every morphism that starts at one strand is a combination of trees. -/
theorem trees_eq_top (hD : IsSpannedByGraphs D) (hd : P.IsDemazureSurjective) [Subsingleton B]
    (s : B) (y : List B) : trees D s y = ⊤ := by
  obtain ⟨δ, hδ⟩ := (hd s).2 1
  refine eq_top_iff.2 fun φ _ => ?_
  have hφ : (ρ_ _).hom ≫ φ ∈ (⊤ : Submodule k (D.gens.wordObj [s] ⟶ D.gens.wordObj y)) := trivial
  rw [← hD [s] y] at hφ
  have := (Submodule.span_le (p := (trees D s y).comap (Linear.leftComp k _
    (show D.gens.obj s ⟶ D.gens.wordObj [s] from (ρ_ _).inv)))).2 ?_ hφ
  · exact Set.mem_of_eq_of_mem (Iso.inv_hom_id_assoc _ _).symm this
  · rintro _ ⟨ls, n, hls, rfl⟩
    exact comp_evalWord_mem_trees hδ hls (fun _ _ _ _ => Subsingleton.elim _ _)
      (rightUnitor_inv_mem_trees D s)

/-- With one colour, every morphism that starts at the unit is a polynomial or a combination of
trees on a start dot. -/
theorem rooted_eq_top (hD : IsSpannedByGraphs D) (hd : P.IsDemazureSurjective) [Subsingleton B]
    (s : B) (y : List B) : rooted D s y = ⊤ := by
  obtain ⟨δ, hδ⟩ := (hd s).2 1
  refine eq_top_iff.2 ((hD [] y).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨ls, n, hls, rfl⟩
  have h1 : 𝟙 (𝟙_ D.C) ∈ rooted D s [] := ⟨1, map_one D.gens.box⟩
  exact Set.mem_of_eq_of_mem (Category.id_comp _).symm
    (comp_evalWord_mem_rooted hδ hls (fun _ _ _ _ => Subsingleton.elim _ _) h1)

end ComplementaryLemmas.SoergelCalculus
