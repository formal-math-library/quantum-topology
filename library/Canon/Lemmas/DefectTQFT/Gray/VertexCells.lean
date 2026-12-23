/-
The vertices between words of surfaces are the 2-cells of the computad of the defect data.
-/
import Canon.DefectTQFT.Gray.Diagram

/-!
# Vertices and 2-cells of the computad

The edges of the computad of defect data are the bulk labels and the oriented surfaces. A bulk
label draws no plane, so that a word of surfaces stands for all words of edges with these surfaces.

* `DefectTQFT.LineVertex.exists_label_iff`: a line label is a vertex between two words of surfaces
  exactly when it is a 2-cell of the computad between words of edges with these surfaces.
-/

universe u

open CategoryTheory

namespace DefectTQFT

attribute [local instance] DefectData₃.edgeQuiver

variable {D : DefectData₃.{u}} {a b c : D.D3}

private theorem pathWord_comp (p : Quiver.Path a b) (q : Quiver.Path b c) :
    D.pathWord (p.comp q) = D.pathWord p ++ D.pathWord q := by
  induction q with
  | nil => exact (List.append_nil _).symm
  | cons q e ih => rw [Quiver.Path.comp_cons, DefectData₃.pathWord, ih, List.append_assoc]; rfl

/-- A word of surfaces is a word of edges. -/
private theorem exists_path {l : List (D.D2 × ℤˣ)} (h : IsChainFrom D a l b) :
    ∃ p : Quiver.Path a b, D.pathWord p = l.map Sum.inr := by
  induction l generalizing a with
  | nil =>
    obtain rfl : a = b := h
    exact ⟨.nil, rfl⟩
  | cons x l ih =>
    obtain ⟨p, hp⟩ := ih h.2
    let e : a ⟶ DefectData₃.signedEnd D.target D.source x := ⟨.inr x, h.1, rfl⟩
    exact ⟨e.toPath.comp p, by rw [pathWord_comp, hp]; rfl⟩

/-- A word of edges without bulk labels is the word of its surfaces. -/
private theorem eq_map_inr {α β : Type*} {l : List (α ⊕ β)} (h : ∀ x ∈ l, ∃ y, x = .inr y) :
    (l.filterMap Sum.getRight?).map Sum.inr = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨y, rfl⟩ := h x List.mem_cons_self
    simp [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem sharp_map_inr (l : List (D.D2 × ℤˣ)) :
    D.sharp (l.map Sum.inr) = ((l.map fun x => (x.1, -x.2)).reverse).map Sum.inr := by
  simp [DefectData₃.sharp, List.map_reverse, Function.comp_def]

private theorem map_inr_eq_iff {α β : Type*} {c : Cycle β} {l : List β} :
    c.map (Sum.inr : β → α ⊕ β) = ((l.map Sum.inr : List (α ⊕ β)) : Cycle (α ⊕ β)) ↔ c = l := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  induction c using Quotient.inductionOn with
  | h m =>
    obtain ⟨n, hn⟩ := Cycle.coe_eq_coe.1 h
    exact Cycle.coe_eq_coe.2 ⟨n, List.map_injective_iff.2 Sum.inr_injective
      ((List.map_rotate _ _ _).trans hn)⟩

/-- A bulk label alone is a word of edges from itself to itself. -/
private theorem eq_of_pathWord {u : D.D3} : ∀ {b : D.D3} (p : Quiver.Path a b),
    D.pathWord p = [.inl u] → u = a
  | _, .cons .nil ⟨⟨x, hx⟩⟩, h => by
    obtain rfl : x = .inl u := List.singleton_injective h
    exact hx.1
  | _, .cons (.cons p e') e, h => by
    have := congrArg List.length h
    simp [DefectData₃.pathWord] at this

private theorem sharp_eq_singleton {l : List (D.D3 ⊕ (D.D2 × ℤˣ))} {u : D.D3}
    (h : D.sharp l = [.inl u]) : l = [.inl u] := by
  obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 (List.reverse_eq_iff.1 h)
  rcases x with v | x
  · obtain rfl : v = u := Sum.inl_injective hx
    rfl
  · exact absurd hx Sum.inr_ne_inl

/-- **The vertices are the 2-cells of the computad.** A label is a vertex from `f` to `g` exactly
when it is a 2-cell between two words of edges whose surfaces are those of `f` and `g`. -/
theorem LineVertex.exists_label_iff (f g : SurfaceWord D a b) (X : D.D1) :
    (∃ v : LineVertex f g, v.label = X) ↔
      ∃ (p q : Quiver.Path a b) (e : D.computad.Cell p q),
        Sum.elim (fun Y => Y.1 = X) (fun _ => False) e ∧
          (D.pathWord p).filterMap Sum.getRight? = f.letters ∧
          (D.pathWord q).filterMap Sum.getRight? = g.letters := by
  constructor
  · rintro ⟨⟨X, hX⟩, rfl⟩
    by_cases h : (g.comp f.reverse).letters = []
    · obtain ⟨hg, hf⟩ := List.append_eq_nil_iff.1 h
      have hf' : f.letters = [] := by simpa [SurfaceWord.reverse] using hf
      obtain ⟨f, hf₁⟩ := f
      obtain ⟨g, hg₁⟩ := g
      subst hf' hg
      obtain rfl : a = b := hf₁
      let u : a ⟶ a := ⟨.inl a, rfl, rfl⟩
      exact ⟨u.toPath, .nil, .inl ⟨X, .inr ⟨a, hX, rfl⟩⟩, rfl, rfl, rfl⟩
    · obtain ⟨p, hp⟩ := exists_path f.isChain
      obtain ⟨q, hq⟩ := exists_path g.isChain
      refine ⟨p, q, .inl ⟨X, .inl ⟨_, hX.trans (if_neg (by simpa using h)), ?_⟩⟩, rfl, ?_, ?_⟩
      · rw [hp, hq, sharp_map_inr, ← List.map_append]
        rfl
      · simp [hp, List.filterMap_map, Function.comp_def]
      · simp [hq, List.filterMap_map, Function.comp_def]
  · rintro ⟨p, q, ⟨Y, hY⟩ | e, he, hf, hg⟩
    · obtain rfl : Y = X := he
      refine ⟨⟨Y, ?_⟩, rfl⟩
      rw [SurfaceWord.around]
      rcases hY with ⟨c, hc, hw⟩ | ⟨u, hu, hw⟩
      · have hr : ∀ x ∈ D.pathWord q ++ D.sharp (D.pathWord p), ∃ y, x = Sum.inr y := fun x hx => by
          obtain ⟨y, -, rfl⟩ := Cycle.mem_map.1 (hw ▸ Cycle.mem_coe_iff.2 hx)
          exact ⟨y, rfl⟩
        have hp := eq_map_inr (l := D.pathWord p) fun x hx => by
          obtain ⟨y, hy⟩ := hr _ (List.mem_append_right _ (List.mem_reverse.2
            (List.mem_map_of_mem hx)))
          rcases x with v | x
          · exact absurd hy Sum.inl_ne_inr
          · exact ⟨x, rfl⟩
        have hq := eq_map_inr (l := D.pathWord q) fun x hx => hr x (List.mem_append_left _ hx)
        rw [← hp, ← hq, hf, hg, sharp_map_inr, ← List.map_append, map_inr_eq_iff] at hw
        have hne : ¬ (g.comp f.reverse).letters.isEmpty := fun h =>
          (D.fold_chain Y c hc).1 (hw.trans
            (congrArg (fun l : List (D.D2 × ℤˣ) => (l : Cycle (D.D2 × ℤˣ))) (List.isEmpty_iff.1 h)))
        rw [hc, if_neg hne, hw]
        rfl
      · have key : u = a ∧ f.letters = [] ∧ g.letters = [] := by
          rcases List.append_eq_singleton_iff.1 hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · have h₃ := sharp_eq_singleton h₂
            rw [h₃] at hf
            rw [h₁] at hg
            exact ⟨eq_of_pathWord p h₃, hf.symm, hg.symm⟩
          · have h₃ : D.pathWord p = [] := by simpa [DefectData₃.sharp] using h₂
            rw [h₃] at hf
            rw [h₁] at hg
            exact ⟨eq_of_pathWord q h₁, hf.symm, hg.symm⟩
        rw [hu, key.1, if_pos (by simp [SurfaceWord.comp, SurfaceWord.reverse, key.2])]
    · exact he.elim

end DefectTQFT
