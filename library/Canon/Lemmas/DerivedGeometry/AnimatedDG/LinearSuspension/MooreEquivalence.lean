import Canon.Lemmas.DerivedGeometry.AnimatedDG.KernelFilling

/-!
# Equivalences on the homotopy of simplicial abelian groups

In a simplicial abelian group the homotopy in dimension `n` consists of the `n`-simplices all of
whose faces vanish, modulo the faces `0` of the `(n + 1)`-simplices whose other faces vanish. A map
is a Moore equivalence if it is injective and surjective on these classes.

## Main definitions and results

* `DerivedGeometry.IsMooreNull`: the simplices of class zero.
* `DerivedGeometry.IsMooreEquivalence`, with `comp` and `of_bijective`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable {A B C : SimplicialObject AddCommGrpCat.{u}} {n : ℕ}

/-- The face `0` of a simplex whose other faces vanish. -/
def IsMooreNull (x : A _⦋n⦌) : Prop :=
  ∃ y : A _⦋n + 1⦌, A.δ 0 y = x ∧ ∀ j, j ≠ 0 → A.δ j y = 0

theorem IsMooreNull.zero : IsMooreNull (0 : A _⦋n⦌) :=
  ⟨0, map_zero _, fun _ _ => map_zero _⟩

theorem IsMooreNull.add {x x' : A _⦋n⦌} (h : IsMooreNull x) (h' : IsMooreNull x') :
    IsMooreNull (x + x') := by
  obtain ⟨y, hy₀, hy⟩ := h
  obtain ⟨y', hy₀', hy'⟩ := h'
  exact ⟨y + y', by rw [map_add, hy₀, hy₀'], fun j hj => by rw [map_add, hy j hj, hy' j hj, add_zero]⟩

theorem IsMooreNull.map (f : A ⟶ B) {x : A _⦋n⦌} (h : IsMooreNull x) :
    IsMooreNull (f.app _ x) := by
  obtain ⟨y, hy₀, hy⟩ := h
  exact ⟨f.app _ y, by rw [← app_δ_apply, hy₀],
    fun j hj => by rw [← app_δ_apply, hy j hj, map_zero]⟩

theorem HasNoFaces.map (f : A ⟶ B) : ∀ {n : ℕ} {x : A _⦋n⦌}, HasNoFaces x →
    HasNoFaces (f.app _ x)
  | 0, _, _ => trivial
  | _ + 1, _, hx => fun l => by rw [← app_δ_apply, hx l, map_zero]

theorem HasNoFaces.sub : ∀ {n : ℕ} {x x' : A _⦋n⦌}, HasNoFaces x → HasNoFaces x' →
    HasNoFaces (x - x')
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, hx, hx' => fun l => by rw [map_sub, hx l, hx' l, sub_zero]

/-- The face `0` of a simplex whose other faces vanish has no faces. -/
theorem hasNoFaces_δ_zero : ∀ {n : ℕ} {x : A _⦋n + 1⦌}, (∀ j, j ≠ 0 → A.δ j x = 0) →
    HasNoFaces (A.δ 0 x)
  | 0, _, _ => trivial
  | _ + 1, x, hx => fun l => by
    have h := isSphere_faces x 0 l (Fin.zero_le l)
    rw [Fin.castSucc_zero] at h
    simp only at h
    rw [← h, hx _ (Fin.succ_ne_zero l), map_zero]

/-- The family whose only member that may be nonzero, the first, has no faces is a sphere. -/
theorem isSphere_update_zero : ∀ {n : ℕ} {z : A _⦋n⦌}, HasNoFaces z →
    IsSphere (A := A) fun j : Fin (n + 2) => if j = 0 then z else 0
  | 0, _, _ => trivial
  | m + 1, z, hz => fun i j _ => by
    have h : ∀ (a : Fin (m + 2)) (l : Fin (m + 3)), A.δ a (if l = 0 then z else 0) = 0 := fun a l => by
      split_ifs
      exacts [hz a, map_zero _]
    exact (h i _).trans (h j _).symm

/-- If spheres fill, a simplex without faces is the face `0` of one whose other faces vanish. -/
theorem HasNoFaces.exists_faceZero_preimage {z : A _⦋n⦌} (hz : HasNoFaces z)
    (hA : ∀ x : Fin (n + 2) → A _⦋n⦌, IsSphere x → ∃ y, ∀ j, A.δ j y = x j) :
    ∃ y : A _⦋n + 1⦌, A.δ 0 y = z ∧ ∀ j, j ≠ 0 → A.δ j y = 0 := by
  obtain ⟨y, hy⟩ := hA _ (isSphere_update_zero hz)
  exact ⟨y, (hy 0).trans (if_pos rfl), fun j hj => (hy j).trans (if_neg hj)⟩

/-- A map of simplicial abelian groups that is injective and surjective on homotopy. -/
structure IsMooreEquivalence (f : A ⟶ B) : Prop where
  /-- Only classes of zero go to zero. -/
  injective : ∀ ⦃n : ℕ⦄ (a : A _⦋n⦌), HasNoFaces a → IsMooreNull (f.app _ a) → IsMooreNull a
  /-- Every class is the image of one. -/
  surjective : ∀ ⦃n : ℕ⦄ (b : B _⦋n⦌), HasNoFaces b →
    ∃ a : A _⦋n⦌, HasNoFaces a ∧ IsMooreNull (b - f.app _ a)

theorem IsMooreEquivalence.comp {f : A ⟶ B} {g : B ⟶ C} (hf : IsMooreEquivalence f)
    (hg : IsMooreEquivalence g) : IsMooreEquivalence (f ≫ g) where
  injective _ a ha h := hf.injective a ha (hg.injective _ (ha.map f) h)
  surjective n c hc := by
    obtain ⟨b, hb, hcb⟩ := hg.surjective c hc
    obtain ⟨a, ha, hba⟩ := hf.surjective b hb
    refine ⟨a, ha, ?_⟩
    have h : c - (f ≫ g).app _ a = (c - g.app _ b) + g.app _ (b - f.app _ a) := by
      rw [map_sub, sub_add_sub_cancel]
      rfl
    exact h.symm ▸ hcb.add (hba.map g)

/-- A map that is bijective in every dimension is a Moore equivalence. -/
theorem IsMooreEquivalence.of_bijective {f : A ⟶ B}
    (hf : ∀ d, Function.Bijective (f.app d)) : IsMooreEquivalence f where
  injective n a _ := fun ⟨y, hy₀, hy⟩ => by
    obtain ⟨x, rfl⟩ := (hf _).2 y
    exact ⟨x, (hf _).1 ((app_δ_apply f 0 x).trans hy₀),
      fun j hj => (hf _).1 ((app_δ_apply f j x).trans ((hy j hj).trans (map_zero _).symm))⟩
  surjective n b hb := by
    obtain ⟨a, rfl⟩ := (hf _).2 b
    refine ⟨a, ?_, by rw [sub_self]; exact IsMooreNull.zero⟩
    cases n with
    | zero => trivial
    | succ m => exact fun l => (hf _).1 ((app_δ_apply f l a).trans ((hb l).trans (map_zero _).symm))

end DerivedGeometry
