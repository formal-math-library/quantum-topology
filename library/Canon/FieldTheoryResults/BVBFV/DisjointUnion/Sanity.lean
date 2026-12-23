/-
Tests for residual fields and states of disjoint unions.
-/
import Canon.FieldTheoryResults.BVBFV.DisjointUnion
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Average
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalReduction
import Canon.Lemmas.FieldTheoryResults.BVBFV.ProductState
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates

/-!
# Tests for residual fields and states of disjoint unions

The forms and the propagator of a disjoint union restrict to those of each part and to zero on and
towards the other, which is the relation of a direct sum along a gluing with empty seam.  On fields
of the first part followed by fields of the second the product of two states is the product of their
values, with the Koszul sign in the other order.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.DisjointUnionSanity

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

open _root_.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.DisjointUnion
  QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P₁ P₂ : PolarisedManifold n} (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂)

/-! ### Residual fields -/

/-- **It is the direct sum of the residual fields of the two parts.** -/
theorem isUnionSpace_disjointUnion :
    IsUnionSpace (unionGluing P₁ P₂) W₁ W₂ (W₁.disjointUnion W₂)
      (Equiv.refl (W₁.Res ⊕ W₂.Res)) :=
  Union.isUnionSpace_disjointUnion W₁ W₂

/-- **The propagator** restricts to that of each part and is zero between them. -/
theorem pullback_propagator :
    Manifold.pullback (N := (P₁.disjointUnion P₂).M × (P₁.disjointUnion P₂).M)
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map Sum.inl Sum.inl) (W₁.disjointUnion W₂).propagator = W₁.propagator ∧
      Manifold.pullback (N := (P₁.disjointUnion P₂).M × (P₁.disjointUnion P₂).M)
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map Sum.inr Sum.inr) (W₁.disjointUnion W₂).propagator = W₂.propagator ∧
      Manifold.pullback (M := P₁.M × P₂.M)
        (N := (P₁.disjointUnion P₂).M × (P₁.disjointUnion P₂).M)
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map Sum.inl Sum.inr) (W₁.disjointUnion W₂).propagator = 0 ∧
      Manifold.pullback (M := P₂.M × P₁.M)
        (N := (P₁.disjointUnion P₂).M × (P₁.disjointUnion P₂).M)
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map Sum.inr Sum.inl) (W₁.disjointUnion W₂).propagator = 0 := by
  rw [disjointUnion_eq_unionSpace]
  exact ⟨pullback_left_left (unionGluing P₁ P₂) _ _, pullback_right_right (unionGluing P₁ P₂) _ _,
    pullback_left_right (unionGluing P₁ P₂) _ _, pullback_right_left (unionGluing P₁ P₂) _ _⟩

/-- A form given on each part restricts to the two. -/
theorem pullback_sumPieces {q : ℕ}
    (α : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (β : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.pullback (N := P₁.M ⊕ P₂.M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inl
        (sumPieces α β) = α ∧
      Manifold.pullback (N := P₁.M ⊕ P₂.M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inr
        (sumPieces α β) = β := by
  rw [← unionForm_unionGluing]
  exact ⟨pullback_left_unionForm (unionGluing P₁ P₂) α β,
    pullback_right_unionForm (unionGluing P₁ P₂) α β⟩

/-- **The forms of the residual fields of the first part** restrict to themselves there and to zero
on the second. -/
theorem pullback_inl (r : W₁.Res) :
    (Manifold.pullback (N := (P₁.disjointUnion P₂).M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inl
        ((W₁.disjointUnion W₂).chi (Sum.inl r)).1 = (W₁.chi r).1 ∧
      Manifold.pullback (N := (P₁.disjointUnion P₂).M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
        (Sum.inr : P₂.M → _) ((W₁.disjointUnion W₂).chi (Sum.inl r)).1 = 0) ∧
    Manifold.pullback (N := (P₁.disjointUnion P₂).M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inl
        ((W₁.disjointUnion W₂).chiDual (Sum.inl r)).1 = (W₁.chiDual r).1 ∧
      Manifold.pullback (N := (P₁.disjointUnion P₂).M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
        (Sum.inr : P₂.M → _) ((W₁.disjointUnion W₂).chiDual (Sum.inl r)).1 = 0 :=
  ⟨pullback_sumPieces _ _, pullback_sumPieces _ _⟩

/-- **The forms of the residual fields of the second part** restrict to themselves there and to zero
on the first. -/
theorem pullback_inr (r : W₂.Res) :
    (Manifold.pullback (N := (P₁.disjointUnion P₂).M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
        (Sum.inl : P₁.M → _) ((W₁.disjointUnion W₂).chi (Sum.inr r)).1 = 0 ∧
      Manifold.pullback (N := (P₁.disjointUnion P₂).M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inr
        ((W₁.disjointUnion W₂).chi (Sum.inr r)).1 = (W₂.chi r).1) ∧
    Manifold.pullback (N := (P₁.disjointUnion P₂).M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
        (Sum.inl : P₁.M → _) ((W₁.disjointUnion W₂).chiDual (Sum.inr r)).1 = 0 ∧
      Manifold.pullback (N := (P₁.disjointUnion P₂).M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inr
        ((W₁.disjointUnion W₂).chiDual (Sum.inr r)).1 = (W₂.chiDual r).1 :=
  ⟨pullback_sumPieces _ _, pullback_sumPieces _ _⟩

open IntervalModel IntervalEdge IntervalWitness in
/-- The representative of a scaled basis class of the constants is the scalar. -/
theorem repA_bases (a : ℝˣ) (j : Fin (rankA 0)) (x : (interval ∅).M)
    (v : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) :
    (gauge.repA _ ((bases a).basisA 0 j)).1.1 x v = (a : ℝ) := by
  have hb : (bases a).basisA 0 j = (a : ℝ) • IntervalModel.basisA 0 j :=
    (Module.Basis.unitsSMul_apply ..).trans rfl
  rw [hb, map_smul]
  exact (congrArg (fun t => (a : ℝ) * t)
    (congrArg (fun z : _ => z.1.1 x v) (repA_basisA_zero j))).trans (mul_one _)

open IntervalModel IntervalEdge IntervalWitness in
/-- The form of the residual field of the interval is the constant `a`. -/
theorem chi_space (a : ℝˣ) (x : (interval ∅).M) (v : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) :
    ((space a).chi (point a)).1 x v = (a : ℝ) :=
  have h : (space a).chi ⟨(0 : Fin 2), ⟨0, Nat.one_pos⟩⟩ =
      (gauge.repA _ ((bases a).basisA 0 ⟨0, Nat.one_pos⟩)).1 := rfl
  (congrArg (fun z : Manifold.relativeForms (𝓡∂ (0 + 1)) (interval ∅).M (𝓡 0) (interval ∅).incl
    (interval ∅).aPart 0 => z.1 x v) h).trans (repA_bases a _ x v)

open IntervalModel IntervalWitness in
/-- **Example:** two intervals with the constants `a` and `b` as residual fields have two residual
fields together, the function which is `a` on the first and zero on the second and that which is
zero on the first and `b` on the second. -/
theorem chi_intervals (a b : ℝˣ) :
    Nat.card ((space a).disjointUnion (space b)).Res = 2 ∧
      ∀ (x : (interval ∅).M ⊕ (interval ∅).M) (v : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))),
        (((space a).disjointUnion (space b)).chi (Sum.inl (point a))).1 x v =
            Sum.elim (fun _ => (a : ℝ)) (fun _ => 0) x ∧
          (((space a).disjointUnion (space b)).chi (Sum.inr (point b))).1 x v =
            Sum.elim (fun _ => 0) (fun _ => (b : ℝ)) x := by
  have h : ∀ a : ℝˣ, Nat.card (space a).Res = 1 := fun a =>
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨point a⟩⟩
  refine ⟨Nat.card_sum.trans (by rw [h, h]), ?_⟩
  rintro (x | x) v
  exacts [⟨chi_space a x v, rfl⟩, ⟨rfl, chi_space b x v⟩]

/-! ### States -/

variable {ι : Type} {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂}

/-- The fields and residual fields of a part. -/
abbrev PartPoint (ι : Type) (W₁ : ResidualSpace P₁) : Type :=
  (compositeSpace n P₁.N ι W₁.Res P₁.aPart W₁.deg).Point

/-- Those of the disjoint union. -/
abbrev UnionPoint (ι : Type) (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂) : Type :=
  (compositeSpace n (P₁.disjointUnion P₂).N ι (W₁.disjointUnion W₂).Res
    (P₁.disjointUnion P₂).aPart (W₁.disjointUnion W₂).deg).Point

/-- It is the product of the two states for the gluing with empty seam. -/
theorem isProductState_productState {ψ₁ : List (PartPoint ι W₁) → LaurentSeries ℂ}
    {ψ₂ : List (PartPoint ι W₂) → LaurentSeries ℂ}
    (h₁ : ψ₁ ∈ formalFunctions _ (LaurentSeries ℂ))
    (h₂ : ψ₂ ∈ formalFunctions _ (LaurentSeries ℂ)) :
    IsProductState (W := W₁.disjointUnion W₂) (unionGluing P₁ P₂) (Equiv.refl (W₁.Res ⊕ W₂.Res))
      ψ₁ ψ₂ (productState ψ₁ ψ₂) :=
  Union.isProductState_productState h₁ h₂

variable {N₁ N₂ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁] [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂]

/-- A form on the first summand, extended by zero. -/
def extendLeft {s : Set N₁} {t : Set (N₁ ⊕ N₂)} (h : Sum.inl ⁻¹' t = s) {q : ℕ}
    (α : sideForms n N₁ s q) : sideForms n (N₁ ⊕ N₂) t q :=
  ⟨fun
    | Sum.inl y => (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from α.1 y)
    | Sum.inr _ => 0,
    (Manifold.isSmoothForm_sum_iff _).2 ⟨α.2.1, Manifold.isSmoothForm_zero⟩, fun
    | Sum.inl y, hy => α.2.2 y fun h' => hy (h ▸ h' : y ∈ Sum.inl ⁻¹' t)
    | Sum.inr _, _ => rfl⟩

/-- A form on the second summand, extended by zero. -/
def extendRight {s : Set N₂} {t : Set (N₁ ⊕ N₂)} (h : Sum.inr ⁻¹' t = s) {q : ℕ}
    (α : sideForms n N₂ s q) : sideForms n (N₁ ⊕ N₂) t q :=
  ⟨fun
    | Sum.inl _ => 0
    | Sum.inr y => (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from α.1 y),
    (Manifold.isSmoothForm_sum_iff _).2 ⟨Manifold.isSmoothForm_zero, α.2.1⟩, fun
    | Sum.inl _, _ => rfl
    | Sum.inr y, hy => α.2.2 y fun h' => hy (h ▸ h' : y ∈ Sum.inr ⁻¹' t)⟩

/-- A field of the first part, extended by zero. -/
def leftPoint (W₂ : ResidualSpace P₂) : PartPoint ι W₁ → UnionPoint ι W₁ W₂
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inl r), v⟩
  | ⟨Sum.inr (b, I, q), α⟩ => ⟨Sum.inr (b, I, q),
      extendLeft (preimage_side (preimage_inl_aPart P₁ P₂).symm b).symm α⟩

/-- A field of the second part, extended by zero. -/
def rightPoint (W₁ : ResidualSpace P₁) : PartPoint ι W₂ → UnionPoint ι W₁ W₂
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inr r), v⟩
  | ⟨Sum.inr (b, I, q), α⟩ => ⟨Sum.inr (b, I, q),
      extendRight (preimage_side (preimage_inr_aPart P₁ P₂).symm b).symm α⟩

/-- The restriction of fields to the first part. -/
abbrev restrictLeft (ι : Type) (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂) :=
  restrictionParts (n := n) (ι := ι) (deg := (W₁.disjointUnion W₂).deg) (deg₁ := W₁.deg)
    (Sum.inl : P₁.N → P₁.N ⊕ P₂.N) ContMDiff.inl (preimage_inl_aPart P₁ P₂).symm
    Sum.getLeft? fun r r' h => by rw [Sum.getLeft?_eq_some_iff.1 h]; rfl

/-- The restriction of fields to the second part. -/
abbrev restrictRight (ι : Type) (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂) :=
  restrictionParts (n := n) (ι := ι) (deg := (W₁.disjointUnion W₂).deg) (deg₁ := W₂.deg)
    (Sum.inr : P₂.N → P₁.N ⊕ P₂.N) ContMDiff.inr (preimage_inr_aPart P₁ P₂).symm
    Sum.getRight? fun r r' h => by rw [Sum.getRight?_eq_some_iff.1 h]; rfl

/-- An extended field restricts to itself. -/
theorem apply_leftPoint (x : PartPoint ι W₁) :
    (restrictLeft ι W₁ W₂).apply (leftPoint W₂ x) = [x] := by
  rcases x with ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, α⟩
  · rfl
  · refine congrArg (fun y => [(⟨Sum.inr (b, I, q), y⟩ : PartPoint ι W₁)])
      (Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v => ?_))
    exact congrArg (α.1 y) (funext fun i =>
      congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T (v i))
        (mfderiv_sumInl (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (p := Sum.inl y)))

/-- An extended field restricts to itself. -/
theorem apply_rightPoint (x : PartPoint ι W₂) :
    (restrictRight ι W₁ W₂).apply (rightPoint W₁ x) = [x] := by
  rcases x with ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, α⟩
  · rfl
  · refine congrArg (fun y => [(⟨Sum.inr (b, I, q), y⟩ : PartPoint ι W₂)])
      (Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v => ?_))
    exact congrArg (α.1 y) (funext fun i =>
      congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T (v i))
        (mfderiv_sumInr (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (q' := y)))

/-- The second part sees nothing of a field of the first. -/
theorem isUnseen_leftPoint (x : PartPoint ι W₁) :
    ProductValue.IsUnseen (restrictRight ι W₁ W₂) (leftPoint W₂ x) := by
  rcases x with ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, α⟩
  · exact ProductValue.isUnseen_residual _ _ _ rfl α
  · exact ProductValue.isUnseen_field _ _ _ _ _ fun _ => rfl

/-- The first part sees nothing of a field of the second. -/
theorem isUnseen_rightPoint (x : PartPoint ι W₂) :
    ProductValue.IsUnseen (restrictLeft ι W₁ W₂) (rightPoint W₁ x) := by
  rcases x with ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, α⟩
  · exact ProductValue.isUnseen_residual _ _ _ rfl α
  · exact ProductValue.isUnseen_field _ _ _ _ _ fun _ => rfl

/-- A functional composed with a map that undoes `e`, on images under `e`. -/
theorem comap_map {A B : GradedSpace.{0}} (L : GradedMap A B 0) {e : B.Point → A.Point}
    (h : ∀ x, L.apply (e x) = [x]) (f : List B.Point → LaurentSeries ℂ) (l : List B.Point) :
    comap L f (l.map e) = f l := by
  have hl : L.choices (l.map e) = [l] := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, GradedMap.choices, h, ih]; rfl
  rw [comap, hl]
  exact add_zero (f l)

/-- The product of two formal functionals by the restrictions to the parts. -/
theorem productState_eq {ψ₁ : List (PartPoint ι W₁) → LaurentSeries ℂ}
    {ψ₂ : List (PartPoint ι W₂) → LaurentSeries ℂ}
    (h₁ : ψ₁ ∈ formalFunctionals _ (LaurentSeries ℂ))
    (h₂ : ψ₂ ∈ formalFunctionals _ (LaurentSeries ℂ)) :
    productState ψ₁ ψ₂ =
      mul (comap (restrictLeft ι W₁ W₂) ψ₁) (comap (restrictRight ι W₁ W₂) ψ₂) :=
  tensorState_restrictionMap _ _ _ _ _ _ _ _ _ _ h₁ h₂

/-- **The product of two states on fields of the first part followed by fields of the second** is
the product of their values, and in the other order it has the Koszul sign. -/
theorem productState_append {ψ₁ : List (PartPoint ι W₁) → LaurentSeries ℂ}
    {ψ₂ : List (PartPoint ι W₂) → LaurentSeries ℂ}
    (h₁ : ψ₁ ∈ formalFunctionals _ (LaurentSeries ℂ))
    (h₂ : ψ₂ ∈ formalFunctionals _ (LaurentSeries ℂ)) (l₁ : List (PartPoint ι W₁))
    (l₂ : List (PartPoint ι W₂)) :
    productState ψ₁ ψ₂ (l₁.map (leftPoint W₂) ++ l₂.map (rightPoint W₁)) = ψ₁ l₁ * ψ₂ l₂ ∧
      productState ψ₁ ψ₂ (l₂.map (rightPoint W₁) ++ l₁.map (leftPoint W₂)) =
        koszulSign (LaurentSeries ℂ) (GradedSpace.listDegree _ (l₁.map (leftPoint W₂)))
          (GradedSpace.listDegree _ (l₂.map (rightPoint W₁))) * (ψ₁ l₁ * ψ₂ l₂) := by
  rw [productState_eq h₁ h₂]
  have h := ProductValue.mul_comap_append (restrictLeft ι W₁ W₂) (restrictRight ι W₁ W₂) h₁ h₂
    (l₁ := l₁.map (leftPoint W₂)) (l₂ := l₂.map (rightPoint W₁))
    (fun _ hx => let ⟨y, _, h⟩ := List.mem_map.1 hx; h ▸ isUnseen_leftPoint y)
    fun _ hx => let ⟨y, _, h⟩ := List.mem_map.1 hx; h ▸ isUnseen_rightPoint y
  rwa [comap_map _ apply_leftPoint, comap_map _ apply_rightPoint] at h

/-- A formal functional that vanishes on a list does so on its permutations. -/
theorem eq_zero_of_perm {A : GradedSpace.{0}} {F : List A.Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals A (LaurentSeries ℂ)) {l l' : List A.Point} (h : l.Perm l') :
    ∀ pre, F (pre ++ l) = 0 → F (pre ++ l') = 0 := by
  induction h with
  | nil => exact fun _ h => h
  | cons x _ ih => exact fun pre h => by simpa using ih (pre ++ [x]) (by simpa using h)
  | swap x y l => exact fun pre h => by rw [hF.2.2, h, mul_zero]
  | trans _ _ ih ih' => exact fun pre h => ih' pre (ih pre h)

/-- A formal functional on the fields of the disjoint union that vanishes on fields of the first
part followed by fields of the second is zero. -/
theorem eq_zero_of_append {F : List (UnionPoint ι W₁ W₂) → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals _ (LaurentSeries ℂ))
    (h : ∀ (l₁ : List (PartPoint ι W₁)) (l₂ : List (PartPoint ι W₂)),
      F (l₁.map (leftPoint W₂) ++ l₂.map (rightPoint W₁)) = 0) : F = 0 := by
  have key : ∀ (l : List (UnionPoint ι W₁ W₂)) (l₁ : List (PartPoint ι W₁))
      (l₂ : List (PartPoint ι W₂)),
      F (l₁.map (leftPoint W₂) ++ l₂.map (rightPoint W₁) ++ l) = 0 := by
    intro l
    induction l with
    | nil => exact fun l₁ l₂ => by simpa using h l₁ l₂
    | cons x l ih =>
      intro l₁ l₂
      have hl : ∀ y,
          F (l₁.map (leftPoint W₂) ++ l₂.map (rightPoint W₁) ++ leftPoint W₂ y :: l) = 0 :=
        fun y => eq_zero_of_perm hF List.perm_middle.symm [] (ih (y :: l₁) l₂)
      have hr : ∀ y,
          F (l₁.map (leftPoint W₂) ++ l₂.map (rightPoint W₁) ++ rightPoint W₁ y :: l) = 0 :=
        fun y => eq_zero_of_perm hF
          ((List.perm_middle.append_right l).trans List.perm_middle.symm) [] (ih l₁ (y :: l₂))
      rcases x with ⟨⟨b, i, r | r⟩ | ⟨b, I, q⟩, α⟩
      · exact hl ⟨Sum.inl (b, i, r), α⟩
      · exact hr ⟨Sum.inl (b, i, r), α⟩
      · have h₁ := preimage_side (preimage_inl_aPart P₁ P₂).symm b
        have h₂ := preimage_side (preimage_inr_aPart P₁ P₂).symm b
        have hα : α = extendLeft h₁.symm (sidePullback Sum.inl ContMDiff.inl h₁ q α) +
            extendRight h₂.symm (sidePullback Sum.inr ContMDiff.inr h₂ q α) := by
          refine Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v => ?_)
          rcases y with y | y
          · exact (congrArg (α.1 (Sum.inl y)) (funext fun i => (congrArg
              (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T (v i))
              (mfderiv_sumInl (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (p := Sum.inl y))).symm)).trans
                (add_zero _).symm
          · exact (congrArg (α.1 (Sum.inr y)) (funext fun i => (congrArg
              (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T (v i))
              (mfderiv_sumInr (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (q' := y))).symm)).trans
                (zero_add _).symm
        exact (congrArg (fun z => F (_ ++ ⟨Sum.inr (b, I, q), z⟩ :: l)) hα).trans
          ((hF.1 _ l (Sum.inr (b, I, q)) _ _).trans ((congrArg₂ (· + ·)
            (hl ⟨Sum.inr (b, I, q), _⟩) (hr ⟨Sum.inr (b, I, q), _⟩)).trans (add_zero 0)))
  exact funext fun l => key l [] []

/-- **The product of two states is the only formal functional with these values.** -/
theorem eq_productState_iff {ψ₁ : List (PartPoint ι W₁) → LaurentSeries ℂ}
    {ψ₂ : List (PartPoint ι W₂) → LaurentSeries ℂ}
    (h₁ : ψ₁ ∈ formalFunctionals _ (LaurentSeries ℂ))
    (h₂ : ψ₂ ∈ formalFunctionals _ (LaurentSeries ℂ))
    {ψ : List (UnionPoint ι W₁ W₂) → LaurentSeries ℂ} :
    ψ = productState ψ₁ ψ₂ ↔ ψ ∈ formalFunctionals _ (LaurentSeries ℂ) ∧
      ∀ (l₁ : List (PartPoint ι W₁)) (l₂ : List (PartPoint ι W₂)),
        ψ (l₁.map (leftPoint W₂) ++ l₂.map (rightPoint W₁)) = ψ₁ l₁ * ψ₂ l₂ := by
  have h : productState ψ₁ ψ₂ ∈ formalFunctionals _ (LaurentSeries ℂ) :=
    productState_eq h₁ h₂ ▸ _root_.BVBFV.mul_mem (comap_mem _ h₁) (comap_mem _ h₂)
  refine ⟨?_, fun hψ => sub_eq_zero.1 (eq_zero_of_append (Submodule.sub_mem _ hψ.1 h)
    fun l₁ l₂ => sub_eq_zero.2 ((hψ.2 l₁ l₂).trans (productState_append h₁ h₂ l₁ l₂).1.symm))⟩
  rintro rfl
  exact ⟨h, fun l₁ l₂ => (productState_append h₁ h₂ l₁ l₂).1⟩

/-- A functional of degree `m` has it also on the images under a linear map. -/
theorem hasDegree_comap {A B : GradedSpace.{0}} (L : GradedLinearMap A B 0)
    {f : List B.Point → LaurentSeries ℂ} {m : ℤ} (hf : HasDegree m f) : HasDegree m (L.comap f) := by
  intro l
  induction l generalizing f m with
  | nil => exact fun h => hf [] h
  | cons x l ih =>
    intro hl
    refine Finset.sum_eq_zero fun i _ => ih (m := m - A.degree x.1) (fun k hk => hf _ fun h => hk ?_)
      fun h => hl ?_
    · rw [← h, listDegree_cons, i.2, add_zero, add_sub_cancel_left]
    · rw [listDegree_cons, h, add_sub_cancel]

/-- **The degrees of two states add up.** -/
theorem hasDegree_productState {ψ₁ : List (PartPoint ι W₁) → LaurentSeries ℂ}
    {ψ₂ : List (PartPoint ι W₂) → LaurentSeries ℂ} {m₁ m₂ : ℤ} (h₁ : HasDegree m₁ ψ₁)
    (h₂ : HasDegree m₂ ψ₂) : HasDegree (m₁ + m₂) (productState ψ₁ ψ₂) :=
  HasDegree.mul (hasDegree_comap _ h₁) (hasDegree_comap _ h₂)

open ResidualStates in
/-- **Example:** on each of two segments let the state be the product of a residual field and its
partner.  The product of the two states has the value two on the four residual fields, if one of
them is taken twice. -/
theorem productState_segments :
    let F := pairing (true, (), (1 : Fin 2)) (false, (), (1 : Fin 2)) 1
    productState (W₁ := IntervalWitness.residual) (W₂ := IntervalWitness.residual) F F
        [⟨Sum.inl (true, (), Sum.inl (1 : Fin 2)), (1 : ℝ)⟩,
          ⟨Sum.inl (false, (), Sum.inl (1 : Fin 2)), (1 : ℝ)⟩,
          ⟨Sum.inl (true, (), Sum.inr (1 : Fin 2)), (1 : ℝ)⟩,
          ⟨Sum.inl (false, (), Sum.inr (1 : Fin 2)), (2 : ℝ)⟩] = 2 := by
  intro F
  have hF : F ∈ formalFunctionals _ (LaurentSeries ℂ) := pairing_mem _ _ _ rfl
  have hv : ∀ x : ℝ, F [⟨Sum.inl (true, (), (1 : Fin 2)), (1 : ℝ)⟩,
      ⟨Sum.inl (false, (), (1 : Fin 2)), x⟩] = HahnSeries.C (x : ℂ) := fun x => by
    show (((1 : ℝ) : ℂ) * (x : ℂ) + 0 * 0) • (1 : LaurentSeries ℂ) = _
    ext e
    simp [HahnSeries.coeff_one, HahnSeries.coeff_single]
  have h := (productState_append (W₁ := IntervalWitness.residual) (W₂ := IntervalWitness.residual)
    hF hF
    [⟨Sum.inl (true, (), (1 : Fin 2)), (1 : ℝ)⟩, ⟨Sum.inl (false, (), (1 : Fin 2)), (1 : ℝ)⟩]
    [⟨Sum.inl (true, (), (1 : Fin 2)), (1 : ℝ)⟩,
      ⟨Sum.inl (false, (), (1 : Fin 2)), (2 : ℝ)⟩]).1
  refine h.trans ((congrArg₂ (· * ·) (hv 1) (hv 2)).trans ?_)
  rw [← map_mul, Complex.ofReal_one, one_mul]
  exact map_ofNat HahnSeries.C 2

open ResidualStates in
/-- The value of one residual field is a formal functional. -/
theorem coordinate_mem [DecidableEq ι] {N ρ : Type} [DecidableEq ρ] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {A : Set N} {deg : ρ → ℕ}
    (j : Bool × ι × ρ) :
    (fun l => if l.length = 1 then HahnSeries.single 0 (l.map (coordinate j)).sum else 0) ∈
      formalFunctionals (compositeSpace n N ι ρ A deg) (LaurentSeries ℂ) := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [List.length_append, List.length_cons, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, (coordinate_linear j i v v' 0).1]
    split_ifs with h
    · obtain rfl : pre = [] := List.length_eq_zero_iff.1 (by omega)
      obtain rfl : post = [] := List.length_eq_zero_iff.1 (by omega)
      simp
    · exact (add_zero 0).symm
  · simp only [List.length_append, List.length_cons, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, (coordinate_linear j i v v c).2]
    split_ifs with h
    · obtain rfl : pre = [] := List.length_eq_zero_iff.1 (by omega)
      obtain rfl : post = [] := List.length_eq_zero_iff.1 (by omega)
      simp only [List.map_nil, List.sum_nil, zero_add, add_zero]
      rw [single_ofReal_mul, Algebra.smul_def]
    · rw [Algebra.smul_def, mul_zero]
  · simp only [List.length_append, List.length_cons]
    rw [if_neg (by omega), if_neg (by omega), mul_zero]

open ResidualStates in
/-- **Example with a sign:** on each of two segments let the state be the value of the residual
field of degree one.  Exchanging the two fields changes the sign of the product. -/
theorem productState_odd :
    let F := fun l => if l.length = 1 then
      HahnSeries.single 0 (l.map (coordinate (true, (), (0 : Fin 2)))).sum else 0
    productState (W₁ := IntervalWitness.residual) (W₂ := IntervalWitness.residual) F F
        [⟨Sum.inl (true, (), Sum.inl (0 : Fin 2)), (1 : ℝ)⟩,
          ⟨Sum.inl (true, (), Sum.inr (0 : Fin 2)), (1 : ℝ)⟩] = 1 ∧
      productState (W₁ := IntervalWitness.residual) (W₂ := IntervalWitness.residual) F F
        [⟨Sum.inl (true, (), Sum.inr (0 : Fin 2)), (1 : ℝ)⟩,
          ⟨Sum.inl (true, (), Sum.inl (0 : Fin 2)), (1 : ℝ)⟩] = -1 := by
  intro F
  have h := productState_append (W₁ := IntervalWitness.residual) (W₂ := IntervalWitness.residual)
    (coordinate_mem (true, (), (0 : Fin 2))) (coordinate_mem (true, (), (0 : Fin 2)))
    [⟨Sum.inl (true, (), (0 : Fin 2)), (1 : ℝ)⟩] [⟨Sum.inl (true, (), (0 : Fin 2)), (1 : ℝ)⟩]
  have hv : F [⟨Sum.inl (true, (), (0 : Fin 2)), (1 : ℝ)⟩] = 1 := by
    show HahnSeries.single 0 ((if ((true, (), (0 : Fin 2)) : Bool × Unit × Fin 2) = (true, (), 0)
      then ((1 : ℝ) : ℂ) else 0) + 0) = 1
    simp
  refine ⟨h.1.trans ((congrArg₂ (· * ·) hv hv).trans (mul_one 1)), h.2.trans ?_⟩
  refine (congrArg (_ * ·) ((congrArg₂ (· * ·) hv hv).trans (mul_one 1))).trans ?_
  show koszulSign (LaurentSeries ℂ) (1 - ((0 : ℕ) : ℤ) + 0) (1 - ((0 : ℕ) : ℤ) + 0) * 1 = -1
  simp [koszulSign]

end FieldTheoryResults.BVBFV.DisjointUnionSanity

end
