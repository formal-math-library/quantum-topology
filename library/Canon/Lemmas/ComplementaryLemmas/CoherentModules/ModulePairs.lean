import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Operation
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionRelativeAdjoint

/-!
# Segal's condition for tensored infinity-categories

Let `R` be the functor of the homotopy categories of an infinity-category tensored over a monoidal
one.  Segal's condition says that an object of the source over `[n]` is the pair of an object of the
target over `[n]` and of an object over `[0]`.

## Main result

* `ComplementaryLemmas.CoherentModules.hasPairs_of_isTensored`: the condition in terms of arrows.
-/

universe v w v' w' u

open CategoryTheory InfinityCat InfinityCat.HomotopyAction CategoryTheory.SegalAction Functor
open Simplicial

namespace ComplementaryLemmas

namespace CoherentModules

variable {𝒜 : Type w} [Category.{v} 𝒜] {𝒳 : Type w'} [Category.{v'} 𝒳]
  {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ} {R : 𝒳 ⥤ 𝒜}

/-- The inclusion of a vertex, as a map of ordinals. -/
theorem ordHom_eq_vertexHom {n : ℕ} {θ : Fin (0 + 1) → Fin (n + 1)} (h : Monotone θ)
    {i : Fin (n + 1)} (hi : θ 0 = i) : ordHom.{u} ⟨θ, h⟩ = vertexHom n i := by
  subst hi
  refine congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋n⦌ => Quiver.Hom.op
    (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋n⦌ from fun _ => f)) ?_
  ext k : 3
  fin_cases k
  rfl

/-- A cocartesian arrow over the inclusion of a vertex. -/
theorem isCoOver_vertex_iff {𝒵 : Type w} [Category.{v} 𝒵] {Q : 𝒵 ⥤ (DeltaN.{u} 1)ᵒᵖ} {x y : 𝒵}
    {φ : x ⟶ y} {n : ℕ} {θ : Fin (0 + 1) → Fin (n + 1)} {i : Fin (n + 1)} (hi : θ 0 = i) :
    IsCoOver Q θ φ ↔ Q.IsStronglyCocartesian (vertexHom n i) φ := by
  have h : Monotone θ := fun k l _ => (congrArg θ (Subsingleton.elim (α := Fin 1) k l)).le
  rw [← ordHom_eq_vertexHom h hi]
  exact ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩

/-- An arrow over the inclusion of a vertex. -/
theorem isOver_vertex_iff {𝒵 : Type w} [Category.{v} 𝒵] {Q : 𝒵 ⥤ (DeltaN.{u} 1)ᵒᵖ} {x y : 𝒵}
    {φ : x ⟶ y} {n : ℕ} {θ : Fin (0 + 1) → Fin (n + 1)} {i : Fin (n + 1)} (hi : θ 0 = i) :
    IsOver Q θ φ ↔ Q.IsHomLift (vertexHom n i) φ := by
  have h : Monotone θ := fun k l _ => (congrArg θ (Subsingleton.elim (α := Fin 1) k l)).le
  rw [← ordHom_eq_vertexHom h hi]
  exact ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩

/-- For a tensored category the pairs of Segal's condition exist. -/
theorem hasPairs_of_isTensored (h : IsTensored q R (ordinal 0) IsLastVertex) :
    HasPairs q R 0 where
  exists_pair := fun {n} w m hw hm => by
    suffices H : ∀ (N : ℕ) (e : N = n), ∃ (V : 𝒳) (l : R.obj V ⟶ w) (ρ : V ⟶ m),
        IsCoOver q (fun i : Fin (n + 1) => (⟨i, by omega⟩ : Fin (N + 1))) l ∧
          IsCoOver (R ⋙ q) (fun i : Fin (0 + 1) => (⟨n + i, by omega⟩ : Fin (N + 1))) ρ from
      H (0 + n) (Nat.zero_add n)
    rintro _ rfl
    obtain ⟨V, ρ, l, hρ, hl⟩ := h.exists_pair _ (isLastVertex_vertexHom _) w hw (Fiber.mk hm)
    exact ⟨V, l.hom, ρ, IsOver.isCoOver ⟨monotone_id, hl⟩, (isCoOver_vertex_iff rfl).2 hρ⟩
  exists_lift := fun {n b V m w l ρ} hl hρ θ hθ U f g hf hg => by
    suffices H : ∀ (N : ℕ) (e : N = n) (θ : Fin (N + 1) → Fin (b + 1)), Monotone θ →
        IsCoOver q (fun i : Fin (n + 1) => (⟨i, by omega⟩ : Fin (N + 1))) l →
        IsCoOver (R ⋙ q) (fun i : Fin (0 + 1) => (⟨n + i, by omega⟩ : Fin (N + 1))) ρ →
        IsOver q (fun i : Fin (n + 1) => θ (⟨i, by omega⟩ : Fin (N + 1))) f →
        IsOver (R ⋙ q) (fun i : Fin (0 + 1) => θ (⟨n + i, by omega⟩ : Fin (N + 1))) g →
          ∃ k : U ⟶ V, IsOver (R ⋙ q) θ k ∧ R.map k ≫ l = f ∧ k ≫ ρ = g from
      H (0 + n) (Nat.zero_add n) θ hθ hl hρ hf hg
    rintro N rfl θ hθ hl hρ hf hg
    have hl : IsCoOver q (id : Fin (N + 1) → Fin (N + 1)) l := hl
    have := hl.isIso
    have hl' : q.IsHomLift (𝟙 (ordinal.{u} N)) l := hl.isOver.2
    have hf' : q.IsHomLift (ordHom.{u} ⟨θ, hθ⟩) f := hf.2
    have hf'' : q.IsHomLift (ordHom.{u} ⟨θ, hθ⟩) (f ≫ inv l) := inferInstance
    have hρ' := (isCoOver_vertex_iff (i := Fin.last N) rfl).1 hρ
    obtain ⟨k, ⟨h₁, h₂⟩, -⟩ := h.existsUnique_lift _ (isLastVertex_vertexHom _) ρ hρ'
      (ordHom ⟨θ, hθ⟩) (f ≫ inv l) g hf''
      ((isOver_vertex_iff (i := θ (Fin.last N)) rfl).1 hg)
    exact ⟨k, ⟨hθ, by rw [← h₁] at hf''; exact SegalAction.isHomLift_of_map _ k⟩,
      by rw [h₁]; simp, h₂⟩
  hom_ext := fun {n V m w l ρ} hl hρ U k k' e₁ e₂ => by
    suffices H : ∀ (N : ℕ) (e : N = n),
        IsCoOver q (fun i : Fin (n + 1) => (⟨i, by omega⟩ : Fin (N + 1))) l →
        IsCoOver (R ⋙ q) (fun i : Fin (0 + 1) => (⟨n + i, by omega⟩ : Fin (N + 1))) ρ → k = k' from
      H (0 + n) (Nat.zero_add n) hl hρ
    rintro N rfl hl hρ
    have hl : IsCoOver q (id : Fin (N + 1) → Fin (N + 1)) l := hl
    have := hl.isIso
    have hρ' := (isCoOver_vertex_iff (i := Fin.last N) rfl).1 hρ
    have hV := hρ.isOver.source
    have hk : (R ⋙ q).IsHomLift ((R ⋙ q).map k ≫ eqToHom hV) k := inferInstance
    exact (h.existsUnique_lift _ (isLastVertex_vertexHom _) ρ hρ'
      ((R ⋙ q).map k ≫ eqToHom hV) (R.map k) (k ≫ ρ) (SegalAction.isHomLift_map _ k)
      inferInstance).unique ⟨rfl, rfl⟩ ⟨((cancel_mono l).1 e₁).symm, e₂.symm⟩
  isCoOver := fun {n b V m w l ρ} hl hρ θ U k hk h₁ h₂ => by
    suffices H : ∀ (N : ℕ) (e : N = n) (θ : Fin (N + 1) → Fin (b + 1)),
        IsCoOver q (fun i : Fin (n + 1) => (⟨i, by omega⟩ : Fin (N + 1))) l →
        IsCoOver (R ⋙ q) (fun i : Fin (0 + 1) => (⟨n + i, by omega⟩ : Fin (N + 1))) ρ →
        IsOver (R ⋙ q) θ k →
        IsCoOver q (fun i : Fin (n + 1) => θ (⟨i, by omega⟩ : Fin (N + 1))) (R.map k ≫ l) →
        IsCoOver (R ⋙ q) (fun i : Fin (0 + 1) => θ (⟨n + i, by omega⟩ : Fin (N + 1))) (k ≫ ρ) →
          IsCoOver (R ⋙ q) θ k from
      H (0 + n) (Nat.zero_add n) θ hl hρ hk h₁ h₂
    rintro N rfl θ hl hρ hk h₁ h₂
    have hl : IsCoOver q (id : Fin (N + 1) → Fin (N + 1)) l := hl
    have := hl.isIso
    have hl' : q.IsHomLift (𝟙 (ordinal.{u} N)) l := hl.isOver.2
    have hρ' := (isCoOver_vertex_iff (i := Fin.last N) rfl).1 hρ
    have hk' := hk.2
    have h₂' := (isCoOver_vertex_iff (i := θ (Fin.last N)) rfl).1 h₂
    refine ⟨hk.1, h.isStronglyCocartesian_of_comp (ordHom ⟨θ, hk.1⟩) _
      (isLastVertex_vertexHom _) k ρ ?_ h₂'⟩
    have h₁' : q.IsStronglyCocartesian (ordHom.{u} ⟨θ, hk.1⟩) (R.map k ≫ l) := h₁.2
    have := IsStronglyCocartesian.of_isIso q (𝟙 (ordinal.{u} N)) (inv l)
    have h₃ : q.IsStronglyCocartesian (ordHom.{u} ⟨θ, hk.1⟩ ≫ 𝟙 _) ((R.map k ≫ l) ≫ inv l) :=
      inferInstance
    simpa using h₃

end CoherentModules

end ComplementaryLemmas
