import Canon.AlgebraicTopology.Operad.Colored.Tensor

universe u v

namespace ColoredOperad.Tensor

open CategoryTheory

variable {O : ColoredOperad.{u, v}}

/-- The one-point fibre `id⁻¹{k}` of the identity of `⟨n⟩` is in bijection with `PUnit`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (2), pdf p. 173.

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
def idFiberEquiv {n : ℕ} (k : Fin n) : fiber (𝟙 (FinPointed.of n)) k ≃ PUnit :=
  ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨k, rfl⟩,
    fun i ↦ Subtype.ext (Option.some_injective _ i.2).symm, fun _ ↦ rfl⟩

/-- A unary operation `φ ∈ Mul_O({X}, Y) = Hom_O(X, Y)` as the morphism `(X) → (Y)` of `O⊗` over
`id_⟨1⟩` with `φ₁ = φ`: the map on morphisms from the underlying category of `O` to the fibre
`O⊗_⟨1⟩`; the equivalence with the fibre `O⊗_⟨1⟩` is not proved.
See more: Lurie, Higher Algebra, §2.1.1, the paragraph after Construction 2.1.1.7, pdf p. 173.

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
def ofUnary {X Y : O.Color} (φ : O.Mul PUnit (fun _ ↦ X) Y) :
    (⟨1, fun _ ↦ X⟩ : Tensor O) ⟶ ⟨1, fun _ ↦ Y⟩ :=
  Hom.mk (𝟙 _) fun k ↦ O.str.relabel (idFiberEquiv k) φ

/-- Identities: `id_X` of the underlying category goes to the identity of `(X)` in `O⊗`.
See more: Lurie, Higher Algebra, §2.1.1, the paragraph after Construction 2.1.1.7, pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem ofUnary_id (X : O.Color) :
    ofUnary (O.str.id X) = 𝟙 (⟨1, fun _ ↦ X⟩ : Tensor O) := by
  refine Hom.ext' rfl fun k ↦ ?_
  exact (unitMul_heq (fun i : fiber (𝟙 (FinPointed.of 1)) k ↦ X) ⟨k, rfl⟩
    (fun i ↦ Subtype.ext (Option.some_injective _ i.2)) (idFiberEquiv k)).symm

/-- Composition: composing `φ : X → Y` and `ψ : Y → Z` in the underlying category of `O` and then
passing to `O⊗` agrees with composing their images in `O⊗`.
See more: Lurie, Higher Algebra, §2.1.1, the paragraph after Construction 2.1.1.7, pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem ofUnary_comp {X Y Z : O.Underlying} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    ofUnary (X := X) (Y := Z) (φ ≫ ψ) =
      ofUnary (X := X) (Y := Y) φ ≫ ofUnary (X := Y) (Y := Z) ψ := by
  refine Hom.ext' rfl fun k ↦ ?_
  have hR := (congrArg (O.str.relabel (compFiberEquiv (𝟙 (FinPointed.of 1)) (𝟙 _) k))
    ((O.str.comp_relabel_inner (fun j : fiber (𝟙 (FinPointed.of 1)) k ↦ idFiberEquiv j.1)
      (fun _ ↦ φ) (O.str.relabel (idFiberEquiv k) ψ)).trans
      (congrArg _ (O.str.comp_relabel_outer (idFiberEquiv k) (fun _ ↦ φ) ψ)))).trans
    ((O.str.relabel_trans _ _ _).trans (O.str.relabel_trans _ _ _))
  have hL := O.str.relabel_trans (idFiberEquiv k) (Equiv.sigmaPUnit PUnit).symm
    (O.str.comp (fun _ ↦ φ) ψ)
  exact (heq_of_eq hL).trans ((relabel_heq_of_eq (Equiv.ext fun _ ↦ rfl) _).trans
    (heq_of_eq hR.symm))

/-- The set `Mul_O({X_i}_{1≤i≤n}, Y)` is in bijection with the set of morphisms `f : X⃗ → Y` of
`O⊗` with `π(f)⁻¹{∗} = {∗}`.
See more: Lurie, Higher Algebra, §2.1.1, the paragraph after Construction 2.1.1.7, pdf pp. 173-174.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem mul_equiv_active (n : ℕ) (X : Fin n → O.Color) (Y : O.Color) :
    Nonempty (O.Mul (Fin n) X Y ≃
      {f : (⟨n, X⟩ : Tensor O) ⟶ ⟨1, fun _ ↦ Y⟩ // FinPointed.IsActive (forget.map f)}) := by
  have active_apply : ∀ (b : FinPointed.of n ⟶ FinPointed.of 1), FinPointed.IsActive b →
      ∀ i : Fin n, b.hom.toFun (some i) = some 0 := by
    intro b hb i
    cases h : b.hom.toFun (some i) with
    | none => exact absurd (hb _ h) (by simp)
    | some j => rw [Subsingleton.elim j 0]
  have active_eq_fold : ∀ (b : FinPointed.of n ⟶ FinPointed.of 1), FinPointed.IsActive b →
      b = FinPointed.fold n := by
    intro b hb
    refine InducedCategory.Hom.ext (Pointed.Hom.ext (funext fun x ↦ ?_))
    cases x with
    | none => exact (map_none b).trans (map_none _).symm
    | some i => exact (active_apply b hb i).trans rfl
  have hfold : FinPointed.IsActive (FinPointed.fold n) := by
    intro x hx
    cases x with
    | none => rfl
    | some i => exact absurd hx (by simp [FinPointed.fold, FinPointed.ofPartial])
  let eF : ∀ j : Fin 1, fiber (FinPointed.fold n) j ≃ Fin n := fun j ↦
    ⟨Subtype.val,
      fun i ↦ ⟨i, (active_apply _ hfold i).trans (congrArg some (Subsingleton.elim _ _))⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eA : ∀ b : FinPointed.of n ⟶ FinPointed.of 1, FinPointed.IsActive b →
      (Fin n ≃ fiber b 0) := fun b hb ↦
    ⟨fun i ↦ ⟨i, active_apply b hb i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨{ toFun := fun φ ↦ ⟨Hom.mk (FinPointed.fold n) fun j ↦ O.str.relabel (eF j) φ, hfold⟩
            invFun := fun f ↦ O.str.relabel (eA f.1.base f.2) (f.1.mul 0)
            left_inv := fun φ ↦ ?_
            right_inv := fun f ↦ ?_ }⟩
  · exact (O.str.relabel_trans _ _ _).trans (eq_of_heq (relabel_heq_self _ (fun _ ↦ rfl) φ))
  · obtain ⟨⟨b, m⟩, hb⟩ := f
    obtain rfl := active_eq_fold b hb
    refine Subtype.ext (Hom.ext' rfl fun j ↦ ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (heq_of_eq (O.str.relabel_trans _ _ _)).trans (relabel_heq_self _ (fun _ ↦ rfl) _)

/-- Non-example: for the colored operad of a category `C` (`Mul_C({X_i}, Y)` empty unless there is
exactly one input), no morphism `(a, b) → (c)` of `O⊗` lies over the active map `⟨2⟩ → ⟨1⟩`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7, pdf p. 173; the operad is
`ColoredOperad.ofCategory`.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem not_fold_ofCategory {C : Type u} [Category.{v} C] (a b c : C)
    (f : (⟨2, ![a, b]⟩ : Tensor (ofCategory C)) ⟶ ⟨1, ![c]⟩) :
    forget.map f ≠ FinPointed.fold 2 := by
  obtain ⟨β, m⟩ := f
  intro h
  change β = FinPointed.fold 2 at h
  subst h
  obtain ⟨u⟩ := (m 0).2
  have h0 := u.uniq ⟨0, rfl⟩
  have h1 := u.uniq ⟨1, rfl⟩
  have h01 := congrArg Subtype.val (h0.trans h1.symm)
  simp at h01

/-- The sequence of colors `(1, 5)` of the colored operad of the poset `ℕ`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (1), pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
def oneFive : Tensor (ofCategory ℕ) := ⟨2, (![1, 5] : Fin 2 → ℕ)⟩

/-- The fibre of `ρ² : ⟨2⟩ → ⟨1⟩` over `1` is the single point `2` (`1 : Fin 2`).
See more: Lurie, Higher Algebra, Notation 2.0.0.2, pdf p. 165.

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem proj_fiber_unique : Nonempty (Unique (fiber (FinPointed.proj 2 1) 0)) := by
  refine ⟨⟨⟨⟨1, rfl⟩⟩, fun i ↦ Subtype.ext ?_⟩⟩
  obtain ⟨i, hi⟩ := i
  fin_cases i
  · exact absurd hi (by decide)
  · rfl

/-- The morphism `(1, 5) → (7)` of `O⊗` for the colored operad of the poset `ℕ`, over the inert
map `ρ² : ⟨2⟩ → ⟨1⟩`, with the operation `5 ≤ 7`. Every fibre is one point.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (2), pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
def oneFiveToSeven : oneFive ⟶ (⟨1, (![7] : Fin 1 → ℕ)⟩ : Tensor (ofCategory ℕ)) :=
  Hom.mk (FinPointed.proj 2 1) fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨fun i ↦ homOfLE ((show ∀ (i : Fin 2) (j : Fin 1),
      (![1, 5] : Fin 2 → ℕ) i ≤ (![7] : Fin 1 → ℕ) j by decide) i.1 0), proj_fiber_unique⟩

/-- The inhabitant `oneFiveToSeven` is not active: `π` of it sends the first point of `⟨2⟩`
to `∗`.
See more: Lurie, Higher Algebra, Notation 2.0.0.2, pdf p. 165.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem oneFiveToSeven_not_active : ¬ FinPointed.IsActive (forget.map oneFiveToSeven) := by
  intro h
  exact Option.some_ne_none _ (h (some (0 : Fin 2)) rfl)

end ColoredOperad.Tensor
