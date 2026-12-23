import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Special left fillers without special right fillers

The simplices of a reflexive relation are the sequences related in the order of their indices.
For three points `a, b, c` with `a → c` and `b ⇄ c` as the relation, every special left horn has
a filler, while the special right horn `a → c ← b` has none.

## Main results

* `Export.exists_left_horn_extension_asymmetricComplex`
* `Export.exists_right_horn_without_extension_asymmetricComplex`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace Export

/-- The simplicial set of the sequences related in the order of their indices. -/
def relComplex {α : Type} (R : α → α → Prop) : SSet.{0} where
  obj n := {x : Fin (n.unop.len + 1) → α // ∀ i j, i ≤ j → R (x i) (x j)}
  map φ := ↾fun x ↦ ⟨x.1 ∘ φ.unop.toOrderHom, fun _ _ h ↦ x.2 _ _ (φ.unop.toOrderHom.monotone h)⟩

variable {α : Type} {R : α → α → Prop}

/-- The point named by a vertex. -/
def relPoint (x : (relComplex R) _⦋0⦌) : α := x.1 (0 : Fin 1)

/-- An edge goes from a point to a related one. -/
theorem relPoint_src_tgt {x y : (relComplex R) _⦋0⦌} (e : Edge x y) :
    R (relPoint x) (relPoint y) := by
  have h := e.edge.2 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)
  rw [← congrArg relPoint e.src_eq, ← congrArg relPoint e.tgt_eq]
  exact h

/-- A class of an edge is invertible only if a monotone function takes equal values at its
ends. -/
theorem apply_le_of_isIso_homMk {P : Type} [Preorder P] (β : α → P)
    (hβ : ∀ a b, R a b → β a ≤ β b) {x y : (relComplex R) _⦋0⦌} (e : Edge x y)
    (h : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated)) :
    β (relPoint y) ≤ β (relPoint x) := by
  let F : ((truncation 2).obj (relComplex R)).HomotopyCategory ⥤ P :=
    Truncated.HomotopyCategory.lift (fun v ↦ β (relPoint v))
      (fun {_ _} e ↦ homOfLE (hβ _ _ (relPoint_src_tgt (Edge.ofTruncated e))))
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
  exact leOfHom (F.map (inv (Truncated.HomotopyCategory.homMk e.toTruncated)))

/-- The value of a horn at one of its vertices. -/
def hornPoint {n : ℕ} {i : Fin (n + 3)} (f : (Λ[n + 2, i] : SSet.{0}) ⟶ relComplex R)
    (a : Fin (n + 3)) : α :=
  relPoint (f.app _ (hornVertex n i a))

/-- The entries of the image of a simplex of a horn are the values at its vertices. -/
theorem app_val_eq_hornPoint {n : ℕ} {i : Fin (n + 3)} (f : (Λ[n + 2, i] : SSet.{0}) ⟶ relComplex R)
    (m : SimplexCategoryᵒᵖ) (s : (Λ[n + 2, i] : SSet.{0}).obj m) (k : Fin (m.unop.len + 1)) :
    (f.app m s).1 k = hornPoint f (stdSimplex.asOrderHom s.1 k) := by
  have hs : (Λ[n + 2, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ m.unop k).op s =
      hornVertex n i (stdSimplex.asOrderHom s.1 k) := Subtype.ext (stdSimplex.ext _ _ fun _ ↦ rfl)
  rw [hornPoint, ← hs, NatTrans.naturality_apply]
  rfl

/-- A horn extends when its values are related in order. -/
theorem exists_horn_extension_relComplex {n : ℕ} {i : Fin (n + 3)}
    (f : (Λ[n + 2, i] : SSet.{0}) ⟶ relComplex R)
    (h : ∀ a b, a ≤ b → R (hornPoint f a) (hornPoint f b)) :
    ∃ g : Δ[n + 2] ⟶ relComplex R, Λ[n + 2, i].ι ≫ g = f := by
  let g : Δ[n + 2] ⟶ relComplex R :=
    { app := fun m ↦ ↾fun s ↦ ⟨fun k ↦ hornPoint f (stdSimplex.asOrderHom s k),
        fun _ _ hk ↦ h _ _ ((stdSimplex.asOrderHom s).monotone hk)⟩
      naturality := fun _ _ _ ↦ rfl }
  exact ⟨g, NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (funext fun k ↦ (app_val_eq_hornPoint f m s k).symm))⟩

/-- The edges of a horn relate its values. -/
theorem hornPoint_rel {n : ℕ} {i : Fin (n + 3)} (f : (Λ[n + 2, i] : SSet.{0}) ⟶ relComplex R)
    (a b : Fin (n + 3)) (hab : a ≤ b) (H : Finset.card {i, a, b} ≤ n + 2) :
    R (hornPoint f a) (hornPoint f b) := by
  have h := (f.app _ (horn.edge (n + 2) i a b hab H)).2 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)
  rw [app_val_eq_hornPoint, app_val_eq_hornPoint] at h
  exact h

/-- Invertibility of the class of an edge does not depend on how its ends are named. -/
theorem isIso_homMk_mk' {X : SSet.{0}} {x y : X _⦋0⦌} (e : Edge x y) {s : X _⦋1⦌}
    (hs : e.edge = s) (h : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated)) :
    IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated) := by
  suffices H : ∀ (t : X _⦋1⦌) {x y : X _⦋0⦌} (hx : X.δ 1 t = x) (hy : X.δ 0 t = y),
      IsIso (Truncated.HomotopyCategory.homMk (Edge.mk t hx hy).toTruncated) →
        IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' t).toTruncated) from
    hs ▸ H e.edge e.src_eq e.tgt_eq h
  intro t x y hx hy h
  subst hx hy
  exact h

/-- The relation `a → c`, `b ⇄ c` on `a = 0`, `b = 1`, `c = 2`. -/
def asymmetricRel (x y : Fin 3) : Prop :=
  x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)

instance : DecidableRel asymmetricRel := fun x y ↦ by unfold asymmetricRel; infer_instance

/-- The simplicial set of the relation `a → c`, `b ⇄ c`. -/
abbrev asymmetricComplex : SSet.{0} := relComplex asymmetricRel

/-- Every special left horn in the simplicial set of `a → c`, `b ⇄ c` has a filler. -/
theorem exists_left_horn_extension_asymmetricComplex (n : ℕ)
    (f : (Λ[n + 2, 0] : SSet.{0}) ⟶ asymmetricComplex)
    (hf : IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (f.app _
      (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (Nat.le_add_left 2 n))))).toTruncated)) :
    ∃ g : Δ[n + 2] ⟶ asymmetricComplex, Λ[n + 2, 0].ι ≫ g = f := by
  let β : Fin 3 → Bool := fun x ↦ decide (x ≠ 0)
  have h10 : β (hornPoint f 1) ≤ β (hornPoint f 0) := by
    have h : β ((f.app (op ⦋1⦌) _).1 (1 : Fin 2)) ≤ β ((f.app (op ⦋1⦌) _).1 (0 : Fin 2)) :=
      apply_le_of_isIso_homMk β (by decide) _ hf
    rw [app_val_eq_hornPoint, app_val_eq_hornPoint] at h
    exact h
  refine exists_horn_extension_relComplex f fun a b hab ↦ ?_
  have h0 : ∀ c, asymmetricRel (hornPoint f 0) (hornPoint f c) := fun c ↦
    hornPoint_rel f 0 c (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))
  obtain _ | n := n
  · have cases : ∀ a b : Fin (0 + 3), a ≤ b → a = b ∨ a = 0 ∨ (a = 1 ∧ b = 2) := by decide
    obtain rfl | rfl | ⟨rfl, rfl⟩ := cases a b hab
    · exact Or.inl rfl
    · exact h0 b
    · have key : ∀ x y z : Fin 3, asymmetricRel x y → β y ≤ β x → asymmetricRel x z →
          asymmetricRel y z := by decide
      exact key _ _ _ (h0 1) h10 (h0 2)
  · exact hornPoint_rel f a b hab (Finset.card_le_three.trans (by omega))

/-- The special right horn `a → c ← b` has no filler. -/
theorem exists_right_horn_without_extension_asymmetricComplex :
    ¬ ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{0}) ⟶ asymmetricComplex),
      IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (f.app _
        (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
          (Fin.last (n + 2)) (Fin.le_last _) (by
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
            exact Finset.card_le_two.trans (Nat.le_add_left 2 n))))).toTruncated) →
      ∃ g : Δ[n + 2] ⟶ asymmetricComplex, Λ[n + 2, Fin.last (n + 2)].ι ≫ g = f := by
  intro H
  let f : (Λ[0 + 2, Fin.last (0 + 2)] : SSet.{0}) ⟶ asymmetricComplex :=
    { app := fun m ↦ ↾fun s ↦ ⟨fun k ↦ stdSimplex.asOrderHom s.1 k, fun i j hij ↦ by
        have key : ∀ x y : Fin 3, x ≤ y → ¬ (x = 0 ∧ y = 1) → asymmetricRel x y := by decide
        refine key _ _ ((stdSimplex.asOrderHom s.1).monotone hij) ?_
        rintro ⟨h₀, h₁⟩
        refine s.2 (Set.eq_univ_iff_forall.2 fun k ↦ ?_)
        fin_cases k
        · exact Or.inl ⟨i, h₀⟩
        · exact Or.inl ⟨j, h₁⟩
        · exact Or.inr rfl⟩
      naturality := fun _ _ _ ↦ rfl }
  let vx (a : Fin 3) : asymmetricComplex _⦋0⦌ := ⟨fun _ ↦ a, fun _ _ _ ↦ Or.inl rfl⟩
  let ed (a b : Fin 3) (h : asymmetricRel a b) : Edge (vx a) (vx b) :=
    .mk ⟨![a, b], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact h | exact absurd hij (by decide)⟩
      (Subtype.ext (funext fun k : Fin 1 ↦ by fin_cases k; rfl))
      (Subtype.ext (funext fun k : Fin 1 ↦ by fin_cases k; rfl))
  have inv (a b : Fin 3) (h : asymmetricRel a b) (h' : asymmetricRel b a) :
      Truncated.HomotopyCategory.homMk (ed a b h).toTruncated ≫
        Truncated.HomotopyCategory.homMk (ed b a h').toTruncated = 𝟙 _ := by
    let tri : Edge.CompStruct (ed a b h) (ed b a h') (ed a a (Or.inl rfl)) :=
      .mk ⟨![a, b, a], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact Or.inl rfl | exact h | exact h'⟩
        (Subtype.ext (funext fun k : Fin 2 ↦ by fin_cases k <;> rfl))
        (Subtype.ext (funext fun k : Fin 2 ↦ by fin_cases k <;> rfl))
        (Subtype.ext (funext fun k : Fin 2 ↦ by fin_cases k <;> rfl))
    rw [Truncated.HomotopyCategory.homMk_comp_homMk tri.toTruncated,
      show (ed a a (Or.inl rfl)).toTruncated = Truncated.Edge.id _ from Truncated.Edge.ext
        (Subtype.ext (funext fun k : Fin 2 ↦ by fin_cases k <;> rfl))]
    exact Truncated.HomotopyCategory.homMk_id _
  have hiso : IsIso (Truncated.HomotopyCategory.homMk
      (ed 1 2 (by decide)).toTruncated) :=
    ⟨_, inv 1 2 (by decide) (by decide), inv 2 1 (by decide) (by decide)⟩
  obtain ⟨g, hg⟩ := H 0 f (isIso_homMk_mk' _
    (Subtype.ext (funext fun k : Fin 2 ↦ by fin_cases k <;> rfl)) hiso)
  have hv : ∀ a : Fin 3, relPoint (g.app _ (stdSimplex.obj₀Equiv.symm a)) = a := fun a ↦
    congrArg (fun φ ↦ relPoint (φ.app (op ⦋0⦌) (hornVertex 0 (Fin.last 2) a))) hg
  have he : ∀ k : Fin 2, (g.app _ (stdSimplex.edge 2 0 1 (by decide))).1 k = ![(0 : Fin 3), 1] k := by
    intro k
    refine (congrArg (fun z : asymmetricComplex _⦋0⦌ ↦ relPoint z)
      (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op _)).symm.trans ?_
    refine (congrArg (fun z ↦ relPoint (g.app _ z)) (stdSimplex.ext _
      (stdSimplex.obj₀Equiv.symm (![(0 : Fin 3), 1] k)) fun j : Fin 1 ↦ ?_)).trans (hv _)
    fin_cases k <;> fin_cases j <;> rfl
  have h := (g.app _ (stdSimplex.edge 2 0 1 (by decide))).2 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)
  rw [he, he] at h
  exact absurd h (by decide)

end Export
