import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# Sections commute with inverting a section

Let `F`, `F'` be exact functors, `φ`, `φ'` endomorphisms of them and `α : F ⟶ F'` compatible with
these. In the application `F N = M ⊗ P ⊗ N`, `F' N = F N ⊗ j_* 𝒪` for the open `j` where a section
`z` of the algebra `P` is invertible, and `φ` is multiplication by `z`. The objects `N` such that
`Hom (X, F N⟦n⟧) → Hom (X, F' N⟦n⟧)` is surjective up to powers of `φ'` and injective up to powers
of `φ` for all `n` form a triangulated subcategory, so by Mayer–Vietoris they contain `j_* 𝒪` of
every quasi-compact open as soon as they contain those of the affine opens.  Nothing is asked of
`φ'` itself: for `P = ⊕ₙ Lⁿ` with `n ≥ 0` multiplication by a section of positive degree is not
surjective, even where the section is invertible.
-/

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

universe v u v₂ u₂

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D] (X : D) {F F' : C ⥤ D}

/-- Compose `k` times with a natural endomorphism. -/
def iterateHom (φ : F ⟶ F) {N : C} (k : ℕ) (x : X ⟶ F.obj N) : X ⟶ F.obj N :=
  (fun y => y ≫ φ.app N)^[k] x

variable {X}

/-- Iterating `k + l` times is iterating `l` times and then `k` times. -/
lemma iterateHom_add (φ : F ⟶ F) {N : C} (k l : ℕ) (x : X ⟶ F.obj N) :
    iterateHom X φ (k + l) x = iterateHom X φ k (iterateHom X φ l x) :=
  Function.iterate_add_apply _ k l x

/-- Iteration commutes with the maps `F.map f`. -/
lemma iterateHom_map (φ : F ⟶ F) {N N' : C} (f : N ⟶ N') (k : ℕ) (x : X ⟶ F.obj N) :
    iterateHom X φ k x ≫ F.map f = iterateHom X φ k (x ≫ F.map f) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change iterateHom X φ k (x ≫ φ.app N) ≫ F.map f = iterateHom X φ k ((x ≫ F.map f) ≫ φ.app N')
    rw [ih, Category.assoc, ← φ.naturality, Category.assoc]

/-- Iteration commutes with a natural transformation compatible with the endomorphisms. -/
lemma iterateHom_comp {φ : F ⟶ F} {φ' : F' ⟶ F'} {α : F ⟶ F'} (hα : φ ≫ α = α ≫ φ') {N : C}
    (k : ℕ) (x : X ⟶ F.obj N) :
    iterateHom X φ k x ≫ α.app N = iterateHom X φ' k (x ≫ α.app N) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change iterateHom X φ k (x ≫ φ.app N) ≫ α.app N =
      iterateHom X φ' k ((x ≫ α.app N) ≫ φ'.app N)
    rw [ih, Category.assoc, Category.assoc, ← NatTrans.comp_app, hα, NatTrans.comp_app]

variable [Preadditive D]

/-- Iteration is additive. -/
lemma iterateHom_sub (φ : F ⟶ F) {N : C} (k : ℕ) (x y : X ⟶ F.obj N) :
    iterateHom X φ k (x - y) = iterateHom X φ k x - iterateHom X φ k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    change iterateHom X φ k ((x - y) ≫ φ.app N) = _
    rw [Preadditive.sub_comp, ih]
    rfl

/-- Iteration sends zero to zero. -/
@[simp]
lemma iterateHom_zero (φ : F ⟶ F) {N : C} (k : ℕ) :
    iterateHom X φ k (0 : X ⟶ F.obj N) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterateHom X φ k (0 ≫ φ.app N) = 0
    rw [zero_comp, ih]

variable (X) in
/-- `Hom (X, F N) → Hom (X, F' N)` is bijective up to powers of `φ` and `φ'`. -/
structure IsLocalisedAt (φ : F ⟶ F) (φ' : F' ⟶ F') (α : F ⟶ F') (N : C) : Prop where
  /-- Every element of the target becomes an image after multiplying by a power of `φ'`. -/
  exists_preimage : ∀ y : X ⟶ F'.obj N, ∃ k, ∃ x : X ⟶ F.obj N,
    x ≫ α.app N = iterateHom X φ' k y
  /-- An element with zero image is killed by a power of `φ`. -/
  exists_eq_zero : ∀ x : X ⟶ F.obj N, x ≫ α.app N = 0 → ∃ k, iterateHom X φ k x = 0

variable {φ : F ⟶ F} {φ' : F' ⟶ F'} {α : F ⟶ F'}

/-- If nothing maps to the source, iterating `φ'` kills every map to the target. -/
lemma IsLocalisedAt.exists_iterate_eq_zero {N : C} (h : IsLocalisedAt X φ φ' α N)
    (hN : ∀ x : X ⟶ F.obj N, x = 0) (y : X ⟶ F'.obj N) : ∃ k, iterateHom X φ' k y = 0 := by
  obtain ⟨k, x, hx⟩ := h.exists_preimage y
  exact ⟨k, by rw [← hx, hN x, zero_comp]⟩

/-- If `β` and `β'` are invertible at `N` and carry `φ`, `φ'` and `α` to `ψ`, `ψ'` and `γ`, then
one pair is localised at `N` when the other is. -/
lemma isLocalisedAt_iff_of_natTrans {G G' : C ⥤ D} {ψ : G ⟶ G} {ψ' : G' ⟶ G'} {γ : G ⟶ G'}
    (β : F ⟶ G) (β' : F' ⟶ G') (h : φ ≫ β = β ≫ ψ) (h' : φ' ≫ β' = β' ≫ ψ')
    (hαγ : α ≫ β' = β ≫ γ) (N : C) [IsIso (β.app N)] [IsIso (β'.app N)] :
    IsLocalisedAt X φ φ' α N ↔ IsLocalisedAt X ψ ψ' γ N := by
  have hit : ∀ {H K : C ⥤ D} {σ : H ⟶ H} {τ : K ⟶ K} {b : H ⟶ K}, σ ≫ b = b ≫ τ →
      ∀ (k : ℕ) (x : X ⟶ H.obj N), iterateHom X σ k x ≫ b.app N =
        iterateHom X τ k (x ≫ b.app N) := fun hb k x => iterateHom_comp hb k x
  have hsq : α.app N ≫ β'.app N = β.app N ≫ γ.app N := NatTrans.congr_app hαγ N
  constructor <;> intro hl <;> refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨k, x, hx⟩ := hl.exists_preimage (y ≫ inv (β'.app N))
    exact ⟨k, x ≫ β.app N, by
      rw [Category.assoc, ← hsq, ← Category.assoc, hx, hit h', Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]⟩
  · obtain ⟨k, hk⟩ := hl.exists_eq_zero (x ≫ inv (β.app N))
      (by rw [← cancel_mono (β'.app N), Category.assoc, Category.assoc, hsq, IsIso.inv_hom_id_assoc,
        hx, zero_comp])
    refine ⟨k, ?_⟩
    have h₀ := hit h k (x ≫ inv (β.app N))
    rw [hk, zero_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h₀
    exact h₀.symm
  · obtain ⟨k, x, hx⟩ := hl.exists_preimage (y ≫ β'.app N)
    refine ⟨k, x ≫ inv (β.app N), (cancel_mono (β'.app N)).1 ?_⟩
    rw [hit h', Category.assoc, Category.assoc, hsq, IsIso.inv_hom_id_assoc, hx]
  · obtain ⟨k, hk⟩ := hl.exists_eq_zero (x ≫ β.app N)
      (by rw [Category.assoc, ← hsq, reassoc_of% hx, zero_comp])
    exact ⟨k, (cancel_mono (β.app N)).1 (by rw [hit h, hk, zero_comp])⟩

/-- If `φ₁` is localised then so is its composite with a commuting `φ₂`. -/
lemma IsLocalisedAt.comp {φ₂ : F ⟶ F} {φ₂' : F' ⟶ F'} (h₂ : φ₂ ≫ α = α ≫ φ₂')
    (hφ : φ ≫ φ₂ = φ₂ ≫ φ) (hφ' : φ' ≫ φ₂' = φ₂' ≫ φ') {N : C}
    (h : IsLocalisedAt X φ φ' α N) : IsLocalisedAt X (φ ≫ φ₂) (φ' ≫ φ₂') α N := by
  have hit : ∀ {H : C ⥤ D} {a b : H ⟶ H}, a ≫ b = b ≫ a → ∀ (k : ℕ) (x : X ⟶ H.obj N),
      iterateHom X (a ≫ b) k x = iterateHom X b k (iterateHom X a k x) := by
    intro H a b hab k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro x
      change iterateHom X (a ≫ b) k (x ≫ (a ≫ b).app N) =
        iterateHom X b k (iterateHom X a k (x ≫ a.app N) ≫ b.app N)
      rw [ih, iterateHom_comp hab, NatTrans.comp_app, Category.assoc]
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨k, x, hx⟩ := h.exists_preimage y
    exact ⟨k, iterateHom X φ₂ k x, by rw [iterateHom_comp h₂, hx, ← hit hφ']⟩
  · obtain ⟨k, hk⟩ := h.exists_eq_zero x hx
    exact ⟨k, by rw [hit hφ, hk, iterateHom_zero]⟩

/-- Localisation passes along a map of arguments that both functors invert. -/
lemma IsLocalisedAt.of_map {N N' : C} (g : N ⟶ N') [IsIso (F.map g)] [IsIso (F'.map g)]
    (h : IsLocalisedAt X φ φ' α N') : IsLocalisedAt X φ φ' α N := by
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨k, x, hx⟩ := h.exists_preimage (y ≫ F'.map g)
    refine ⟨k, x ≫ inv (F.map g), (cancel_mono (F'.map g)).1 ?_⟩
    rw [iterateHom_map, Category.assoc, Category.assoc, ← α.naturality, IsIso.inv_hom_id_assoc,
      hx]
  · obtain ⟨k, hk⟩ := h.exists_eq_zero (x ≫ F.map g)
      (by rw [Category.assoc, α.naturality, reassoc_of% hx, zero_comp])
    exact ⟨k, (cancel_mono (F.map g)).1 (by rw [iterateHom_map, hk, zero_comp])⟩

/-- Localisation is invariant under isomorphisms of the argument. -/
lemma IsLocalisedAt.of_iso {N N' : C} (e : N ≅ N') (h : IsLocalisedAt X φ φ' α N) :
    IsLocalisedAt X φ φ' α N' :=
  h.of_map e.inv

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated] [F'.CommShift ℤ] [F'.IsTriangulated]
  (hα : φ ≫ α = α ≫ φ')

omit [F.IsTriangulated] in
/-- Exactness of `Hom (X, F' -)` on a distinguished triangle. -/
lemma exists_eq_comp_map {G : C ⥤ D} [G.CommShift ℤ] [G.IsTriangulated] {T : Triangle C}
    (hT : T ∈ distTriang C) (x : X ⟶ G.obj T.obj₂) (h : x ≫ G.map T.mor₂ = 0) :
    ∃ a : X ⟶ G.obj T.obj₁, x = a ≫ G.map T.mor₁ :=
  Triangle.coyoneda_exact₂ _ (G.map_distinguished _ hT) x h

include hα in
/-- If the four neighbours of the middle term of a distinguished triangle are localised, so is the
middle term. -/
lemma IsLocalisedAt.mid {T : Triangle C} (hT : T ∈ distTriang C)
    (h₀ : IsLocalisedAt X φ φ' α T.invRotate.obj₁) (h₁ : IsLocalisedAt X φ φ' α T.obj₁)
    (h₃ : IsLocalisedAt X φ φ' α T.obj₃) (h₄ : IsLocalisedAt X φ φ' α T.rotate.obj₃) :
    IsLocalisedAt X φ φ' α T.obj₂ := by
  let f := T.mor₁
  let g := T.mor₂
  let δ : T.invRotate.obj₁ ⟶ T.obj₁ := T.invRotate.mor₁
  let η : T.obj₃ ⟶ T.rotate.obj₃ := T.mor₃
  have hδf : δ ≫ f = 0 := comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hT)
  have hgη : g ≫ η = 0 := comp_distTriang_mor_zero₂₃ _ hT
  have ex₁ (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] (a : X ⟶ G.obj T.obj₁)
      (h : a ≫ G.map f = 0) : ∃ c : X ⟶ G.obj T.invRotate.obj₁, a = c ≫ G.map δ :=
    exists_eq_comp_map (inv_rot_of_distTriang _ hT) a h
  have ex₂ (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] (b : X ⟶ G.obj T.obj₂)
      (h : b ≫ G.map g = 0) : ∃ a : X ⟶ G.obj T.obj₁, b = a ≫ G.map f :=
    exists_eq_comp_map hT b h
  have ex₃ (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] (c : X ⟶ G.obj T.obj₃)
      (h : c ≫ G.map η = 0) : ∃ b : X ⟶ G.obj T.obj₂, c = b ≫ G.map g :=
    exists_eq_comp_map (rot_of_distTriang _ hT) c h
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨k, c, hc⟩ := h₃.exists_preimage (y ≫ F'.map g)
    obtain ⟨l, hl⟩ := h₄.exists_eq_zero (c ≫ F.map η) (by
      rw [Category.assoc, α.naturality, reassoc_of% hc, iterateHom_map, Category.assoc,
        ← F'.map_comp, hgη, F'.map_zero, comp_zero, iterateHom_zero])
    obtain ⟨b, hb⟩ := ex₃ F (iterateHom X φ l c) (by rw [iterateHom_map, hl])
    obtain ⟨a, ha⟩ := ex₂ F' (iterateHom X φ' (l + k) y - b ≫ α.app _) (by
      rw [Preadditive.sub_comp, Category.assoc, ← α.naturality, ← Category.assoc, ← hb,
        iterateHom_comp hα, hc, iterateHom_map, iterateHom_add, sub_self])
    obtain ⟨m, a₀, ha₀⟩ := h₁.exists_preimage a
    refine ⟨m + (l + k), iterateHom X φ m b + a₀ ≫ F.map f, ?_⟩
    rw [Preadditive.add_comp, Category.assoc, α.naturality, reassoc_of% ha₀, iterateHom_map,
      iterateHom_comp hα, ← ha, iterateHom_sub, ← iterateHom_add]
    abel
  · obtain ⟨k, hk⟩ := h₃.exists_eq_zero (x ≫ F.map g)
      (by rw [Category.assoc, α.naturality, reassoc_of% hx, zero_comp])
    obtain ⟨a, ha⟩ := ex₂ F (iterateHom X φ k x) (by rw [iterateHom_map, hk])
    obtain ⟨c, hc⟩ := ex₁ F' (a ≫ α.app _) (by
      rw [Category.assoc, ← α.naturality, ← Category.assoc, ← ha, iterateHom_comp hα, hx,
        iterateHom_zero])
    obtain ⟨l, c₀, hc₀⟩ := h₀.exists_preimage c
    obtain ⟨m, hm⟩ := h₁.exists_eq_zero (iterateHom X φ l a - c₀ ≫ F.map δ) (by
      rw [Preadditive.sub_comp, iterateHom_comp hα, hc, ← iterateHom_map, Category.assoc,
        α.naturality, reassoc_of% hc₀, sub_self])
    rw [iterateHom_sub, sub_eq_zero] at hm
    refine ⟨m + (l + k), ?_⟩
    rw [iterateHom_add, iterateHom_add, ha, ← iterateHom_map, ← iterateHom_map, hm,
      iterateHom_map, Category.assoc, ← F.map_comp, hδf, F.map_zero, comp_zero,
      iterateHom_zero]

/-- The objects all of whose shifts are localised. -/
def localisedObjects (X : D) (φ : F ⟶ F) (φ' : F' ⟶ F') (α : F ⟶ F') : ObjectProperty C :=
  fun N => ∀ n : ℤ, IsLocalisedAt X φ φ' α (N⟦n⟧)

omit [HasZeroObject C] [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]
  [F'.CommShift ℤ] [F'.IsTriangulated] in
instance : (localisedObjects X φ φ' α).IsClosedUnderIsomorphisms where
  of_iso i h n := (h n).of_iso ((shiftFunctor C n).mapIso i)

omit [HasZeroObject C] [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]
  [F'.CommShift ℤ] [F'.IsTriangulated] in
/-- Zero objects are localised. -/
lemma localisedObjects_of_isZero [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms] {N : C}
    (hN : IsZero N) : localisedObjects X φ φ' α N := fun n => by
  have h := (shiftFunctor C n).map_isZero hN
  exact ⟨fun _ => ⟨0, 0, (F'.map_isZero h).eq_of_tgt _ _⟩,
    fun _ _ => ⟨0, (F.map_isZero h).eq_of_tgt _ _⟩⟩

include hα in
/-- The objects all of whose shifts are localised form a triangulated subcategory. -/
theorem isTriangulated_localisedObjects : (localisedObjects X φ φ' α).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, localisedObjects_of_isZero (isZero_zero C)⟩
  isStableUnderShiftBy m := ⟨fun N h n => (h (m + n)).of_iso ((shiftFunctorAdd C m n).app N)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    IsLocalisedAt.mid hα (Triangle.shift_distinguished T hT n)
      ((h₃ (n + -1)).of_iso ((shiftFunctorAdd C n (-1)).app T.obj₃)) (h₁ n) (h₃ n)
      ((h₁ (n + 1)).of_iso ((shiftFunctorAdd C n 1).app T.obj₁))

end DerivedGeometry.PerfectStacks
