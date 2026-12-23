/-
Dual surfaces of disjoint unions and of the empty surface.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.IsSum
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Dual surfaces of disjoint unions

The dual surface of a triangulation made of two is the disjoint union of their dual surfaces, and
that of the empty surface is empty.

## Main results

* `FieldTheoryResults.Orbifold.union_dualPuncture`: the points dual to the triangles of a union.
* `FieldTheoryResults.Orbifold.sum_dualSurface`: the dual surface of a union.
* `FieldTheoryResults.Orbifold.dualSurface_empty`: the dual surface of the empty surface.
* `FieldTheoryResults.Orbifold.exists_union_dualSurface`: unions exist, with the union of the duals.
-/

open scoped Manifold
open CategoryTheory MonoidalCategory DGGPR DefectTQFT
open Supplements (surfaceWithPunctures)

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

/-- Marked points with the same place, sign, framing and colour are equal. -/
theorem markedPoint_ext {C : Type u} {X : BordismB.ClosedOrientedManifold 2} {p q : MarkedPoint C X}
    (hpt : p.pt = q.pt) (hsign : p.positive = q.positive) (hvec : HEq p.vec q.vec)
    (hcol : p.colour = q.colour) : p = q := by
  cases p; cases q
  simp only at hpt hsign hcol
  subst hpt hsign hcol
  cases eq_of_heq hvec
  rfl

/-- Curves into the first summand with one underlying curve frame equal marks. -/
theorem heq_mfderiv_inl {X Y : BordismB.ClosedOrientedManifold 2} {f : ℝ → (X.sum Y).carrier}
    {g : ℝ → X.carrier} (h : f = Sum.inl ∘ g) :
    HEq (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) g 0 1) := by
  subst h
  exact heq_of_eq (DFunLike.congr_fun
    (Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ)) (M' := Y.carrier) g 0) 1)

/-- Curves into the second summand with one underlying curve frame equal marks. -/
theorem heq_mfderiv_inr {X Y : BordismB.ClosedOrientedManifold 2} {f : ℝ → (X.sum Y).carrier}
    {g : ℝ → Y.carrier} (h : f = Sum.inr ∘ g) :
    HEq (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) g 0 1) := by
  subst h
  exact heq_of_eq (DFunLike.congr_fun
    (Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ)) (M := X.carrier) g 0) 1)

/-- **The points dual to the triangles of a union**, with any colours `c''`, are those of the two
parts. -/
theorem union_dualPuncture {C : Type u} {X Y : BordismB.ClosedOrientedManifold 2}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} {τ'' : OrderedTriangulation (X ⊗ Y)}
    {a : Fin τ.toTriangulation.numVertices → Fin τ''.toTriangulation.numVertices}
    {b : Fin τ'.toTriangulation.numVertices → Fin τ''.toTriangulation.numVertices}
    (h : τ''.IsSum τ τ' a b) {c : τ.toTriangulation.Simplex 2 → Set C}
    {c' : τ'.toTriangulation.Simplex 2 → Set C} {c'' : τ''.toTriangulation.Simplex 2 → Set C}
    (hl : ∀ s s', s'.1 = s.1.image a → c'' s' = c s)
    (hr : ∀ s s', s'.1 = s.1.image b → c'' s' = c' s) :
    MarkedPoint.inl '' {p | ∃ s, ∃ A ∈ c s, p = dualPuncture τ s A} ∪
        MarkedPoint.inr '' {p | ∃ s, ∃ A ∈ c' s, p = dualPuncture τ' s A} =
      {p | ∃ s, ∃ A ∈ c'' s, p = dualPuncture (S := X.sum Y) τ'' s A} := by
  have hl' : ∀ (s : τ.toTriangulation.Simplex 2) (s' : τ''.toTriangulation.Simplex 2) (A : C),
      s'.1 = s.1.image a → (dualPuncture τ s A).inl = dualPuncture (S := X.sum Y) τ'' s' A := by
    intro s s' A hs
    have hline : triangleLine s' = Sum.inl ∘ triangleLine s := funext fun u =>
      TriangulationB.toSingular_eq_comp h.strictMono_left h.left_apply s s' hs _
    exact markedPoint_ext (congrFun hline 0).symm
      (congrArg (fun e : ℤˣ => decide (e = -1)) (h.sign_left s s' hs).symm)
      (heq_mfderiv_inl hline).symm rfl
  have hr' : ∀ (s : τ'.toTriangulation.Simplex 2) (s' : τ''.toTriangulation.Simplex 2) (A : C),
      s'.1 = s.1.image b → (dualPuncture τ' s A).inr = dualPuncture (S := X.sum Y) τ'' s' A := by
    intro s s' A hs
    have hline : triangleLine s' = Sum.inr ∘ triangleLine s := funext fun u =>
      TriangulationB.toSingular_eq_comp h.strictMono_right h.right_apply s s' hs _
    exact markedPoint_ext (congrFun hline 0).symm
      (congrArg (fun e : ℤˣ => decide (e = -1)) (h.sign_right s s' hs).symm)
      (heq_mfderiv_inr hline).symm rfl
  ext p
  constructor
  · rintro (⟨_, ⟨s, A, hA, rfl⟩, rfl⟩ | ⟨_, ⟨s, A, hA, rfl⟩, rfl⟩)
    · let s' : τ''.toTriangulation.Simplex 2 := ⟨s.1.image a, h.left_mem _ s.2.1,
        (Finset.card_image_of_injective _ h.strictMono_left.injective).trans s.2.2⟩
      exact ⟨s', A, (hl s s' rfl).symm ▸ hA, hl' s s' A rfl⟩
    · let s' : τ''.toTriangulation.Simplex 2 := ⟨s.1.image b, h.right_mem _ s.2.1,
        (Finset.card_image_of_injective _ h.strictMono_right.injective).trans s.2.2⟩
      exact ⟨s', A, (hr s s' rfl).symm ▸ hA, hr' s s' A rfl⟩
  · rintro ⟨s', A, hA, rfl⟩
    rcases h.exists_of_mem s'.2.1 with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
    · let s : τ.toTriangulation.Simplex 2 := ⟨t, ht,
        (Finset.card_image_of_injective t h.strictMono_left.injective).symm.trans
          ((congrArg Finset.card hts).trans s'.2.2)⟩
      exact Or.inl ⟨_, ⟨s, A, hl s s' hts.symm ▸ hA, rfl⟩, hl' s s' A hts.symm⟩
    · let s : τ'.toTriangulation.Simplex 2 := ⟨t, ht,
        (Finset.card_image_of_injective t h.strictMono_right.injective).symm.trans
          ((congrArg Finset.card hts).trans s'.2.2)⟩
      exact Or.inr ⟨_, ⟨s, A, hr s s' hts.symm ▸ hA, rfl⟩, hr' s s' A hts.symm⟩

/-- The points dual to the triangles of a union, as punctures of the colours `m''`, are those of the
two parts. -/
theorem sum_surfaceWithPunctures {C : Type u} {S S' : BordismB.ExtendedSurface}
    {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
    {τ'' : OrderedTriangulation (S.sum S').surface}
    {a : Fin τ.toTriangulation.numVertices → Fin τ''.toTriangulation.numVertices}
    {b : Fin τ'.toTriangulation.numVertices → Fin τ''.toTriangulation.numVertices}
    (h : OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b)
    {m : τ.toTriangulation.Simplex 2 → C} {m' : τ'.toTriangulation.Simplex 2 → C}
    {m'' : τ''.toTriangulation.Simplex 2 → C} (hl : ∀ s s', s'.1 = s.1.image a → m'' s' = m s)
    (hr : ∀ s s', s'.1 = s.1.image b → m'' s' = m' s) :
    (surfaceWithPunctures S τ m).sum (surfaceWithPunctures S' τ' m') =
      surfaceWithPunctures (S.sum S') τ'' m'' := by
  have key : ∀ {X : BordismB.ClosedOrientedManifold 2} (σ : OrderedTriangulation X)
      (m : σ.toTriangulation.Simplex 2 → C), Set.range (fun s => dualPuncture σ s (m s)) =
        {p | ∃ s, ∃ A ∈ ({m s} : Set C), p = dualPuncture σ s A} := fun σ m =>
    Set.ext fun p => by simp [eq_comm]
  have h := union_dualPuncture h (c := fun s => {m s}) (c' := fun s => {m' s})
    (c'' := fun s => {m'' s}) (fun s s' hs => by rw [hl s s' hs]) fun s s' hs => by rw [hr s s' hs]
  rw [← key, ← key] at h
  change DecoratedSurface.mk _ _ _ _ = DecoratedSurface.mk _ _ _ _
  congr
  exact h.trans (key τ'' m'').symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {S S' : BordismB.ExtendedSurface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- **The dual surface of a union is the union of the dual surfaces.** -/
theorem sum_dualSurface {τ'' : OrderedTriangulation (S.sum S').surface}
    (hsum : ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) :
    (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'' := by
  obtain ⟨a, b, h⟩ := hsum
  exact sum_surfaceWithPunctures h (m := fun _ => D.T) (m' := fun _ => D.T) (m'' := fun _ => D.T)
    (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- The dual surface of the empty surface is empty. -/
theorem dualSurface_empty (τ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface) :
    DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ := by
  have h : Set.range (D.dualMark τ) = ∅ :=
    Set.eq_empty_of_forall_notMem fun p _ =>
      isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.pt
  simp only [SpecialOrbifoldDatum.dualSurface, DecoratedSurface.empty]
  congr
  exact h.symm

/-- Any two triangulations have a union, and its dual surface is the union of theirs. -/
theorem exists_union_dualSurface (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation S'.surface) :
    ∃ τ'' : OrderedTriangulation (S.sum S').surface,
      (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) ∧
        (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'' :=
  ⟨τ.sum τ', ⟨_, _, OrderedTriangulation.isSum_sum⟩,
    sum_dualSurface D ⟨_, _, OrderedTriangulation.isSum_sum⟩⟩

end FieldTheoryResults.Orbifold

end
