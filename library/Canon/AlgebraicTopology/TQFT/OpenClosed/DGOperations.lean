import Canon.CategoryTheory.Linear.DifferentialGraded.AInfinity

/-!
# Dg categories as A∞-categories

A graded linear quiver with a differential and an associative product of arrows, of which the
differential is a derivation, is an A∞-category without operations on three or more arrows.  The
signs are those of `CategoryTheory.AInfinityCategory`.

## Main definitions

* `ComplementaryLemmas.DGOperations.IsDG`: the laws for the differential and the product;
* `ComplementaryLemmas.DGOperations.IsDG.toAInfinityCategory`: the A∞-category.
-/

universe w u

open CategoryTheory GradedLinearQuiver Quiver

namespace ComplementaryLemmas.DGOperations

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}

/-- The operations of a dg category on a chain of arrows: the differential of one arrow, the
product of two arrows, and zero on all other chains. -/
def operation (δ : ∀ X Y : Q.Obj, Q.Hom X Y →ₗ[k] Q.Hom X Y)
    (m : ∀ X Y Z : Q.Obj, Q.Hom X Y →ₗ[k] Q.Hom Y Z →ₗ[k] Q.Hom X Z) {X : Q.Obj} :
    ∀ {Y : Q.Obj}, Path X Y → Q.Hom X Y
  | Y, .cons .nil e => δ X Y (e.2 : Q.Hom X Y)
  | Z, .cons (b := Y) (.cons .nil e) e' => m X Y Z (e.2 : Q.Hom X Y) (e'.2 : Q.Hom Y Z)
  | _, _ => 0

/-- The laws of a dg category, with the signs of an A∞-category: the differential raises degrees by
one and the product adds degrees, the differential has square zero and is a derivation of the
product, and the product is associative up to sign. -/
def IsDG (δ : ∀ X Y : Q.Obj, Q.Hom X Y →ₗ[k] Q.Hom X Y)
    (m : ∀ X Y Z : Q.Obj, Q.Hom X Y →ₗ[k] Q.Hom Y Z →ₗ[k] Q.Hom X Z) : Prop :=
  (∀ {X Y n f}, f ∈ Q.homDeg X Y n → δ X Y f ∈ Q.homDeg X Y (n + 1)) ∧
    (∀ {X Y Z n i f g}, f ∈ Q.homDeg X Y n → g ∈ Q.homDeg Y Z i →
      m X Y Z f g ∈ Q.homDeg X Z (n + i)) ∧
    (∀ {X Y n f}, f ∈ Q.homDeg X Y n → δ X Y (δ X Y f) = 0) ∧
    (∀ {X Y Z n i f g}, f ∈ Q.homDeg X Y n → g ∈ Q.homDeg Y Z i →
      δ X Z (m X Y Z f g) + m X Y Z (δ X Y f) g = (n.negOnePow : ℤ) • m X Y Z f (δ Y Z g)) ∧
    ∀ {X Y Z W n i j f g h}, f ∈ Q.homDeg X Y n → g ∈ Q.homDeg Y Z i → h ∈ Q.homDeg Z W j →
      m X Z W (m X Y Z f g) h = (n.negOnePow : ℤ) • m X Y W f (m Y Z W g h)

variable {δ : ∀ X Y : Q.Obj, Q.Hom X Y →ₗ[k] Q.Hom X Y}
  {m : ∀ X Y Z : Q.Obj, Q.Hom X Y →ₗ[k] Q.Hom Y Z →ₗ[k] Q.Hom X Z}

theorem operation_of_three_le {X Y : Q.Obj} (p : Path X Y) (h : 3 ≤ p.length) :
    operation δ m p = 0 := by
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, e''⟩, e'⟩, e⟩
  · simp at h
  · simp at h
  · simp at h
  · rfl

theorem operation_update {X Y Z W : Q.Obj} {n : ℤ} (p : Path X Y) (c : k) (f g : Q.homDeg Y Z n)
    (s : Path Z W) : operation δ m ((p.cons ⟨n, c • f + g⟩).comp s) =
      c • operation δ m ((p.cons ⟨n, f⟩).comp s) + operation δ m ((p.cons ⟨n, g⟩).comp s) := by
  by_cases h : 3 ≤ ((p.cons (⟨n, f⟩ : Y ⟶ Z)).comp s).length
  · have h' : ∀ e : Y ⟶ Z, operation δ m ((p.cons e).comp s) = 0 := fun e =>
      operation_of_three_le _ (by simpa only [Path.length_comp, Path.length_cons] using h)
    rw [h', h', h', smul_zero, add_zero]
  · have key : ∀ {U V : Q.Obj} {M : Type u} [AddCommGroup M] [Module k M] (φ : Q.Hom U V →ₗ[k] M)
        (x y : Q.Hom U V), φ (c • x + y) = c • φ x + φ y := fun φ x y => by
      rw [map_add, map_smul]
    rcases s with _ | ⟨_ | ⟨s, e'⟩, e⟩
    · rcases p with _ | ⟨_ | ⟨p, e'⟩, e⟩
      · exact key (δ _ _) f.1 g.1
      · exact key (m _ _ _ e.2.1) f.1 g.1
      · simp at h
    · rcases p with _ | ⟨p, e'⟩
      · exact key ((m _ _ _).flip e.2.1) f.1 g.1
      · simp at h
    · simp [Path.length_comp] at h

theorem operation_zero_arrow {X Y Z W : Q.Obj} {n : ℤ} (p : Path X Y) {f : Q.Hom Y Z}
    (hf : f ∈ Q.homDeg Y Z n) (h : f = 0) (s : Path Z W) :
    operation δ m ((p.cons ⟨n, f, hf⟩).comp s) = 0 := by
  subst h
  have h := operation_update (δ := δ) (m := m) p 1 (0 : Q.homDeg Y Z n) 0 s
  rw [one_smul, one_smul, add_zero, left_eq_add] at h
  exact h

theorem comp_of_mem_splits {X : Q.Obj} : ∀ {Y : Q.Obj} (t : Path X Y), ∀ a ∈ splits t,
    a.2.1.comp a.2.2 = t
  | _, .nil, a, ha => by
    rw [splits, List.mem_singleton] at ha
    subst ha
    rfl
  | _, .cons t e, a, ha => by
    rw [splits, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨b, hb, rfl⟩ | rfl
    · rw [Path.comp_cons, comp_of_mem_splits t b hb]
    · rfl

namespace IsDG

variable (H : IsDG δ m)

include H

theorem operation_mem {X Y : Q.Obj} (p : Path X Y) :
    operation δ m p ∈ Q.homDeg X Y (pathDeg p + 2 - p.length) := by
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, e''⟩, e'⟩, e⟩
  · exact zero_mem _
  · rw [pathDeg_single]
    exact H.1 e.2.2
  · rw [pathDeg_pair]
    exact H.2.1 e'.2.2 e.2.2
  · exact zero_mem _

theorem relation {X Y : Q.Obj} (t : Path X Y) :
    insertionSum (fun q => ⟨_, operation δ m q, H.operation_mem q⟩) (operation δ m) t = 0 := by
  by_cases ht : 4 ≤ t.length
  · refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have h1 := congrArg Path.length (comp_of_mem_splits t a ha)
    have h2 := congrArg Path.length (comp_of_mem_splits _ b hb)
    rw [Path.length_comp] at h1 h2
    by_cases h3 : b.2.1.length < 3
    · rw [operation_of_three_le, smul_zero]
      rw [Path.length_comp, Path.length_cons]
      omega
    · rw [operation_zero_arrow _ _ (operation_of_three_le _ (by omega)), smul_zero]
  · rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨t, e₄⟩, e₃⟩, e₂⟩, e₁⟩
    · have h : ∀ s : ℤ, s • δ X X 0 + 0 + 0 = 0 := by simp
      exact h _
    · have h : ∀ s s' s'' : ℤ, s • m _ _ _ 0 e₁.2.1 + (s' • δ _ _ (δ _ _ e₁.2.1) + 0) +
          (s'' • m _ _ _ e₁.2.1 0 + 0 + 0) = 0 := by
        simp [H.2.2.1 e₁.2.2]
      exact h _ _ _
    · have h : ∀ s s' t t' t'' : ℤ, s = 1 → t' = -(e₂.1.negOnePow : ℤ) →
          s • 0 + (s • m _ _ _ (δ _ _ e₂.2.1) e₁.2.1 + (s • δ _ _ (m _ _ _ e₂.2.1 e₁.2.1) + 0)) +
            (t • 0 + (t' • m _ _ _ e₂.2.1 (δ _ _ e₁.2.1) + 0) + (t'' • 0 + 0 + 0)) = 0 := by
        rintro s s' t t' t'' rfl rfl
        have h := H.2.2.2.1 e₂.2.2 e₁.2.2
        simp only [smul_zero, one_smul, zero_add, add_zero, neg_smul, ← h]
        abel
      refine h _ 0 _ _ _ ?_ ?_
      · simp [pathDeg]
      · simp [pathDeg, Int.negOnePow_sub]
    · have h : ∀ s t u v : ℤ, s = 1 → t = -(e₃.1.negOnePow : ℤ) →
          s • 0 + (s • 0 + (s • m _ _ _ (m _ _ _ e₃.2.1 e₂.2.1) e₁.2.1 + s • δ X Y 0)) +
            (t • 0 + (t • 0 + t • m _ _ _ e₃.2.1 (m _ _ _ e₂.2.1 e₁.2.1)) +
              (u • 0 + u • 0 + v • 0)) = 0 := by
        rintro s t u v rfl rfl
        simp [H.2.2.2.2 e₃.2.2 e₂.2.2 e₁.2.2]
      simp only [insertionSum, splits, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.sum_cons, List.sum_nil, add_zero]
      refine h _ _ _ _ ?_ ?_
      · simp [pathDeg]
      · simp [pathDeg, Int.negOnePow_sub]
    · simp at ht

/-- The A∞-category whose only operations are the differential and the product of two arrows. -/
def toAInfinityCategory : AInfinityCategory Q where
  μ := operation δ m
  μ_mem := H.operation_mem
  μ_nil _ := rfl
  μ_add p f g s := by
    have h := operation_update (δ := δ) (m := m) p 1 f g s
    rwa [one_smul, one_smul] at h
  μ_smul {X Y Z W n} p c f s := by
    have h := operation_update (δ := δ) (m := m) p c f 0 s
    have h0 : operation δ m ((p.cons (⟨n, 0⟩ : Y ⟶ Z)).comp s) = 0 :=
      operation_zero_arrow p (zero_mem _) rfl s
    rwa [h0, add_zero, add_zero] at h
  relation := H.relation

end IsDG

end ComplementaryLemmas.DGOperations
