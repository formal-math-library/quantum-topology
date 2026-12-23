import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.FreeTorsor

/-!
# The fibre square of a torsor under tuples of functions

If `V` represents a sheaf on which `n`-tuples of functions act simply transitively, a point `s`
over `Y₀` identifies `V ×_T Y₀` with the affine space over `Y₀`, by the tuple taking `s` to the
tautological point. For `Y₀ = V` and the tautological point, the tuple vanishes on the diagonal.

## Main results

* `AlgebraicGeometry.RepresentableLocal.exists_coordinates_of_section`: coordinates from a point.
* `AlgebraicGeometry.RepresentableLocal.exists_coordinates_of_representableBy`: the fibre square.
-/

noncomputable section

open CategoryTheory Limits Opposite

universe u

set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.RepresentableLocal

variable (n : Type u) {T : Scheme.{u}} {F : (Over T)ᵒᵖ ⥤ Type u} {V : Over T}
  (e : F.RepresentableBy V)
  (act : ∀ Y : Over T, (n → Γ(Y.left, ⊤)) → F.obj (op Y) → F.obj (op Y))
  (hnat : ∀ {Y Z : Over T} (g : Y ⟶ Z) (v : n → Γ(Z.left, ⊤)) (s : F.obj (op Z)),
    F.map g.op (act Z v s) = act Y (fun i => g.left.appTop (v i)) (F.map g.op s))
  (hbij : ∀ (Y : Over T) (s : F.obj (op Y)), Function.Bijective fun v => act Y v s)

include hnat hbij in
/-- A point of a torsor under tuples of functions over `Y₀` gives coordinates on the base change
of the torsor to `Y₀`. -/
theorem exists_coordinates_of_section (Y₀ : Over T) (s : F.obj (op Y₀)) {P : Scheme.{u}}
    {p₁ : P ⟶ V.left} {p₂ : P ⟶ Y₀.left} (H : IsPullback p₁ p₂ V.hom Y₀.hom) :
    ∃ δ : n → Γ(P, ⊤), act (Over.mk (p₂ ≫ Y₀.hom)) δ
        (F.map (Over.homMk p₂ rfl : Over.mk (p₂ ≫ Y₀.hom) ⟶ Y₀).op s) =
          e.homEquiv (Over.homMk p₁ H.w) ∧
      IsIso (AffineSpace.homOfVector p₂ δ) := by
  let Y : Over T := Over.mk (p₂ ≫ Y₀.hom)
  let g₁ : Y ⟶ V := Over.homMk p₁ H.w
  let g₂ : Y ⟶ Y₀ := Over.homMk p₂ rfl
  obtain ⟨δ, hδ⟩ := (hbij Y (F.map g₂.op s)).2 (e.homEquiv g₁)
  refine ⟨δ, hδ, ?_⟩
  simp only at hδ
  let W : Over T := Over.mk ((𝔸(n; Y₀.left) ↘ Y₀.left) ≫ Y₀.hom)
  let x₂ : W ⟶ Y₀ := Over.homMk (𝔸(n; Y₀.left) ↘ Y₀.left) rfl
  let x₁ : W ⟶ V := e.homEquiv.symm (act W (AffineSpace.coord Y₀.left) (F.map x₂.op s))
  let b : W ⟶ Y := Over.homMk (H.lift x₁.left x₂.left ((Over.w x₁).trans (Over.w x₂).symm))
    (by simp [Y, x₂, W])
  let a : Y ⟶ W := Over.homMk (AffineSpace.homOfVector p₂ δ) (by simp [Y, W])
  have ha₂ : a ≫ x₂ = g₂ := Over.OverMorphism.ext (AffineSpace.homOfVector_over _ _)
  have hb₁ : b ≫ g₁ = x₁ := Over.OverMorphism.ext (H.lift_fst _ _ _)
  have hb₂ : b ≫ g₂ = x₂ := Over.OverMorphism.ext (H.lift_snd _ _ _)
  have hF : ∀ {X₁ X₂ X₃ : Over T} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (z : F.obj (op X₃)),
      F.map f.op (F.map g.op z) = F.map (f ≫ g).op z := fun f g z => by
    rw [op_comp, F.map_comp]
    rfl
  have ha₁ : a ≫ x₁ = g₁ := e.homEquiv.injective <| by
    rw [e.homEquiv_comp, Equiv.apply_symm_apply, hnat, hF, ha₂, ← hδ]
    exact congrArg (act Y · _) (funext fun i => AffineSpace.homOfVector_appTop_coord _ _ i)
  have hba : (fun i => b.left.appTop (δ i)) = AffineSpace.coord Y₀.left :=
    (hbij W (F.map x₂.op s)).1 <| by
      have h := hnat b δ (F.map g₂.op s)
      rw [hδ, ← e.homEquiv_comp, hb₁, Equiv.apply_symm_apply, hF, hb₂] at h
      exact h.symm
  refine ⟨b.left, ?_, ?_⟩
  · refine H.hom_ext ?_ ?_
    · rw [Category.assoc, Category.id_comp]
      exact (congrArg (a.left ≫ ·) congr(($hb₁).left)).trans congr(($ha₁).left)
    · rw [Category.assoc, Category.id_comp]
      exact (congrArg (a.left ≫ ·) congr(($hb₂).left)).trans congr(($ha₂).left)
  · refine AffineSpace.hom_ext ?_ fun i => ?_
    · rw [Category.assoc, AffineSpace.homOfVector_over, Category.id_comp]
      exact congr(($hb₂).left)
    · simpa using congrFun hba i

include hnat hbij in
/-- The fibre square of a torsor under tuples of functions is an affine space over either
factor. -/
theorem exists_coordinates_of_representableBy (hzero : ∀ (Y : Over T) (s : F.obj (op Y)),
    act Y 0 s = s)
    {P : Scheme.{u}} {p₁ p₂ : P ⟶ V.left} (H : IsPullback p₁ p₂ V.hom V.hom)
    {Δ : V.left ⟶ P} (h₁ : Δ ≫ p₁ = 𝟙 _) (h₂ : Δ ≫ p₂ = 𝟙 _) :
    ∃ δ : n → Γ(P, ⊤), act (Over.mk (p₂ ≫ V.hom)) δ (e.homEquiv (Over.homMk p₂ rfl)) =
        e.homEquiv (Over.homMk p₁ H.w) ∧
      (∀ i, Δ.appTop (δ i) = 0) ∧ IsIso (AffineSpace.homOfVector p₂ δ) := by
  let Y : Over T := Over.mk (p₂ ≫ V.hom)
  let g₁ : Y ⟶ V := Over.homMk p₁ H.w
  let g₂ : Y ⟶ V := Over.homMk p₂ rfl
  obtain ⟨δ, hδ, hiso⟩ :=
    exists_coordinates_of_section n e act hnat hbij V (e.homEquiv (𝟙 V)) H
  have hg₂ : F.map g₂.op (e.homEquiv (𝟙 V)) = e.homEquiv g₂ := by
    rw [← e.homEquiv_comp, Category.comp_id]
  rw [hg₂] at hδ
  let d : V ⟶ Y := Over.homMk Δ (by simp [Y, reassoc_of% h₂])
  have hd₁ : d ≫ g₁ = 𝟙 V := Over.OverMorphism.ext h₁
  have hd₂ : d ≫ g₂ = 𝟙 V := Over.OverMorphism.ext h₂
  refine ⟨δ, hδ, fun i => ?_, hiso⟩
  have h := hnat d δ (e.homEquiv g₂)
  rw [hδ, ← e.homEquiv_comp, ← e.homEquiv_comp, hd₁, hd₂] at h
  exact congrFun ((hbij V _).1 (h.symm.trans (hzero V _).symm)) i

end AlgebraicGeometry.RepresentableLocal

end
