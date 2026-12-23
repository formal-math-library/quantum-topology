import Canon.Geometry.Manifold.Bordism.UnstablyFramedDisjointUnion

open Set CategoryTheory MonoidalCategory Manifold
open scoped Manifold ContDiff

noncomputable section
universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "𝔽" n:max =>
  EuclideanSpace ℝ (Fin (n + 1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))

section Rows
variable {n : ℕ} {C : UnstablyFramedBordismCategory.{u} n} (S : C.DisjointUnionBraiding)

example : IsEmpty (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
    S.monoidal.toMonoidalCategoryStruct).carrier := S.isEmpty_tensorUnit

example (Y Y' : ClosedFramedManifold.{u} n) :
    @CategoryStruct.comp _ C.toCategory.toCategoryStruct _ _ _
      (@Iso.hom _ C.toCategory _ _ (S.symmetric.braiding Y Y'))
      (@Iso.hom _ C.toCategory _ _ (S.symmetric.braiding Y' Y)) =
    @CategoryStruct.id _ C.toCategory.toCategoryStruct _ :=
  @SymmetricCategory.symmetry _ C.toCategory S.monoidal S.symmetric Y Y'

example (Y Y' : ClosedFramedManifold.{u} n) (z : (S.monoidal.tensorObj Y Y').carrier) :
    (∃ y, S.inl Y Y' y = z) ∨ ∃ y', S.inr Y Y' y' = z := by
  have h := ((S.isDisjointUnion Y Y').2.2.2.2).sup_eq_top
  have hz : z ∈ range (S.inl Y Y') ⊔ range (S.inr Y Y') := h ▸ Set.mem_univ z
  simpa [Set.mem_union, Set.mem_range] using hz

example (Y Y' : ClosedFramedManifold.{u} n) : Function.Injective (S.inl Y Y') :=
  (S.isDisjointUnion Y Y').1.isEmbedding.injective

example (Y : ClosedFramedManifold.{u} n) :
    Function.Bijective (S.inl Y (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
      S.monoidal.toMonoidalCategoryStruct)) := by
  refine ⟨(S.isDisjointUnion _ _).1.isEmbedding.injective, fun z => ?_⟩
  have h := ((S.isDisjointUnion Y (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
      S.monoidal.toMonoidalCategoryStruct)).2.2.2.2).sup_eq_top
  have hz : z ∈ range (S.inl _ _) ⊔ range (S.inr _ _) := h ▸ Set.mem_univ z
  rcases hz with ⟨y, hy⟩ | ⟨u, _⟩
  · exact ⟨y, hy⟩
  · exact (S.isEmpty_tensorUnit.false u).elim

example (Y Y' : ClosedFramedManifold.{u} n)
    (htw : ∀ (V : ClosedFramedManifold.Cobordism (S.monoidal.tensorObj Y Y')
        (S.monoidal.tensorObj Y' Y))
      (F : Diffeomorph (𝓑 n) (𝓑 n) ((S.monoidal.tensorObj Y Y').carrier × unitInterval) V.W ∞),
      ∃ (y : _) (t : unitInterval) (a : 𝔽 n) (v : TangentSpace (𝓡 n) y),
        (V.framing.toFraming.toTrivialization ⟨F (y, t),
          (0, (∑ i, WithLp.ofLp a i) • (show TangentSpace (𝓑 n) (F (y, t)) from
              mfderivWithin 𝓘(ℝ, ℝ) (𝓑 n) (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s))
                (Icc 0 1) (t : ℝ) (1 : ℝ)) +
            mfderiv (𝓑 n) (𝓑 n) F (y, t) (v, (0 : EuclideanSpace ℝ (Fin 1))))⟩).2.2 ≠
        (((S.monoidal.tensorObj Y Y').framing.toFraming.toTrivialization ⟨y, (a, v)⟩).2.2,
          WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp
            ((S.monoidal.tensorObj Y Y').framing.toFraming.toTrivialization ⟨y, (a, v)⟩).2.1 i)) :
    False := by
  obtain ⟨V, _, F, -, -, -, hF, -⟩ := S.braiding_eq Y Y'
  obtain ⟨y, t, a, v, h⟩ := htw V F
  exact h (hF y t a v)

example (X Y Z : ClosedFramedManifold.{u} n)
    (htw : ∀ (V : ClosedFramedManifold.Cobordism
        (S.monoidal.tensorObj (S.monoidal.tensorObj X Y) Z)
        (S.monoidal.tensorObj X (S.monoidal.tensorObj Y Z)))
      (F : Diffeomorph (𝓑 n) (𝓑 n)
        ((S.monoidal.tensorObj (S.monoidal.tensorObj X Y) Z).carrier × unitInterval) V.W ∞),
      ∃ (y : _) (t : unitInterval) (a : 𝔽 n) (v : TangentSpace (𝓡 n) y),
        (V.framing.toFraming.toTrivialization ⟨F (y, t),
          (0, (∑ i, WithLp.ofLp a i) • (show TangentSpace (𝓑 n) (F (y, t)) from
              mfderivWithin 𝓘(ℝ, ℝ) (𝓑 n) (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s))
                (Icc 0 1) (t : ℝ) (1 : ℝ)) +
            mfderiv (𝓑 n) (𝓑 n) F (y, t) (v, (0 : EuclideanSpace ℝ (Fin 1))))⟩).2.2 ≠
        (((S.monoidal.tensorObj (S.monoidal.tensorObj X Y) Z).framing.toFraming.toTrivialization
            ⟨y, (a, v)⟩).2.2, WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp
            ((S.monoidal.tensorObj (S.monoidal.tensorObj X Y) Z).framing.toFraming.toTrivialization
              ⟨y, (a, v)⟩).2.1 i)) :
    False := by
  obtain ⟨V, _, F, -, -, -, hF, -⟩ := S.associator_eq X Y Z
  obtain ⟨y, t, a, v, h⟩ := htw V F
  exact h (hF y t a v)

example (X : ClosedFramedManifold.{u} n)
    (htw : ∀ (V : ClosedFramedManifold.Cobordism (@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct) X) X)
      (F : Diffeomorph (𝓑 n) (𝓑 n) ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct) X).carrier × unitInterval) V.W ∞),
      ∃ (y : _) (t : unitInterval) (a : 𝔽 n) (v : TangentSpace (𝓡 n) y),
        (V.framing.toFraming.toTrivialization ⟨F (y, t),
          (0, (∑ i, WithLp.ofLp a i) • (show TangentSpace (𝓑 n) (F (y, t)) from
              mfderivWithin 𝓘(ℝ, ℝ) (𝓑 n) (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s))
                (Icc 0 1) (t : ℝ) (1 : ℝ)) +
            mfderiv (𝓑 n) (𝓑 n) F (y, t) (v, (0 : EuclideanSpace ℝ (Fin 1))))⟩).2.2 ≠
        (((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct) X).framing.toFraming.toTrivialization
            ⟨y, (a, v)⟩).2.2, WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp
            ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct) X).framing.toFraming.toTrivialization
              ⟨y, (a, v)⟩).2.1 i)) :
    False := by
  obtain ⟨V, _, F, -, -, -, hF, -⟩ := S.leftUnitor_eq X
  obtain ⟨y, t, a, v, h⟩ := htw V F
  exact h (hF y t a v)

example (X : ClosedFramedManifold.{u} n)
    (htw : ∀ (V : ClosedFramedManifold.Cobordism (@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct)) X)
      (F : Diffeomorph (𝓑 n) (𝓑 n) ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct)).carrier × unitInterval) V.W ∞),
      ∃ (y : _) (t : unitInterval) (a : 𝔽 n) (v : TangentSpace (𝓡 n) y),
        (V.framing.toFraming.toTrivialization ⟨F (y, t),
          (0, (∑ i, WithLp.ofLp a i) • (show TangentSpace (𝓑 n) (F (y, t)) from
              mfderivWithin 𝓘(ℝ, ℝ) (𝓑 n) (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s))
                (Icc 0 1) (t : ℝ) (1 : ℝ)) +
            mfderiv (𝓑 n) (𝓑 n) F (y, t) (v, (0 : EuclideanSpace ℝ (Fin 1))))⟩).2.2 ≠
        (((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct)).framing.toFraming.toTrivialization
            ⟨y, (a, v)⟩).2.2, WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp
            ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct)).framing.toFraming.toTrivialization
              ⟨y, (a, v)⟩).2.1 i)) :
    False := by
  obtain ⟨V, _, F, -, -, -, hF, -⟩ := S.rightUnitor_eq X
  obtain ⟨y, t, a, v, h⟩ := htw V F
  exact h (hF y t a v)

example (Y Y' : ClosedFramedManifold.{u} n) :
    ∃ φ : Diffeomorph (𝓡 n) (𝓡 n) (S.monoidal.tensorObj Y Y').carrier
        (S.monoidal.tensorObj Y' Y).carrier ∞,
      (∀ y (a : 𝔽 n) v, ((S.monoidal.tensorObj Y' Y).framing.toFraming.toTrivialization
        ⟨φ y, (a, mfderiv (𝓡 n) (𝓡 n) φ y v)⟩).2 =
        ((S.monoidal.tensorObj Y Y').framing.toFraming.toTrivialization ⟨y, (a, v)⟩).2) ∧
      ∀ y, φ (S.inl Y Y' y) = S.inr Y' Y y := by
  obtain ⟨V, φ, F, -, -, hφ, -, hsw, -⟩ := S.braiding_eq Y Y'
  exact ⟨φ, hφ, fun y => congrFun hsw (Sum.inl y)⟩

example (X Y Z : ClosedFramedManifold.{u} n) :
    ∃ φ : Diffeomorph (𝓡 n) (𝓡 n) (S.monoidal.tensorObj (S.monoidal.tensorObj X Y) Z).carrier
        (S.monoidal.tensorObj X (S.monoidal.tensorObj Y Z)).carrier ∞,
      (∀ y (a : 𝔽 n) v,
        ((S.monoidal.tensorObj X (S.monoidal.tensorObj Y Z)).framing.toFraming.toTrivialization
          ⟨φ y, (a, mfderiv (𝓡 n) (𝓡 n) φ y v)⟩).2 =
        ((S.monoidal.tensorObj (S.monoidal.tensorObj X Y) Z).framing.toFraming.toTrivialization
          ⟨y, (a, v)⟩).2) ∧
      ∀ x, φ (S.inl _ _ (S.inl X Y x)) = S.inl _ _ x := by
  obtain ⟨V, φ, F, -, -, hφ, -, hx, -⟩ := S.associator_eq X Y Z
  exact ⟨φ, hφ, hx⟩

example (X : ClosedFramedManifold.{u} n) :
    ∃ φ : Diffeomorph (𝓡 n) (𝓡 n) (@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct) X).carrier X.carrier ∞,
      (∀ y (a : 𝔽 n) v, (X.framing.toFraming.toTrivialization
        ⟨φ y, (a, mfderiv (𝓡 n) (𝓡 n) φ y v)⟩).2 =
        ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct) X).framing.toFraming.toTrivialization
            ⟨y, (a, v)⟩).2) ∧
      ∀ x, φ (S.inr _ X x) = x := by
  obtain ⟨V, φ, F, -, -, hφ, -, hx, -⟩ := S.leftUnitor_eq X
  exact ⟨φ, hφ, hx⟩

example (X : ClosedFramedManifold.{u} n) :
    ∃ φ : Diffeomorph (𝓡 n) (𝓡 n) (@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct)).carrier X.carrier ∞,
      (∀ y (a : 𝔽 n) v, (X.framing.toFraming.toTrivialization
        ⟨φ y, (a, mfderiv (𝓡 n) (𝓡 n) φ y v)⟩).2 =
        ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        S.monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          S.monoidal.toMonoidalCategoryStruct)).framing.toFraming.toTrivialization
            ⟨y, (a, v)⟩).2) ∧
      ∀ x, φ (S.inl X _ x) = x := by
  obtain ⟨V, φ, F, -, -, hφ, -, hx, -⟩ := S.rightUnitor_eq X
  exact ⟨φ, hφ, hx⟩

example {Y₀ Y₁ Y₀' Y₁' : ClosedFramedManifold.{u} n} (W : ClosedFramedManifold.Cobordism Y₀ Y₁)
    (W' : ClosedFramedManifold.Cobordism Y₀' Y₁') :
    ∃ (V : ClosedFramedManifold.Cobordism (S.monoidal.tensorObj Y₀ Y₀')
      (S.monoidal.tensorObj Y₁ Y₁')) (k : W.W → V.W),
      k ∘ W.inclIn = V.inclIn ∘ S.inl Y₀ Y₀' ∧
      S.monoidal.tensorHom (Quot.mk _ W) (Quot.mk _ W') = Quot.mk _ V := by
  obtain ⟨V, ⟨k, -, -, -, -, -, -, hk, -⟩, hV⟩ := S.tensorHom_eq W W'
  exact ⟨V, k, hk, hV⟩

end Rows

end
