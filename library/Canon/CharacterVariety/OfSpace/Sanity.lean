import Canon.CharacterVariety.OfSpace
import Canon.CharacterVariety.Variety
import Canon.CharacterVariety.InvariantRing.Sanity
import Canon.Lemmas.AlgebraicGeometry.SpecOver
import Canon.Lemmas.AlgebraicGeometry.SpecOverPoints
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Properties

/-!
# Tests for the `G`-character variety of a space

The functions on the variety `X_G(Y)` are the regular functions on the representations of the
fundamental group of `Y` in `G` that conjugation by `G` leaves unchanged; the trace of the image
of a class of loops is one.  The variety is affine and reduced, a representation gives a
`ℂ`-point, the same for its conjugates, and the base point does not matter.  For `G = SL₂(ℂ)`,
as a group of matrices of `GL₂(ℂ)`, the variety is the `SL₂(ℂ)`-character variety of the
fundamental group; for a commutative `G`, such as the group of the invertible diagonal matrices,
every regular function on the representations is a function on the variety, so the variety is
more than the variety of the characters; for a space with trivial fundamental group, the variety
is a point.  Non-examples on the circle, for `SL₂(ℂ)`: a matrix entry of the image of the
generating loop is not a function on the variety, as conjugation changes it, and the complex
conjugate of its trace is not one, as it is not regular.
-/

namespace CharacterVariety.OfSpaceSanity

open Matrix AlgebraicGeometry CategoryTheory

/-! ### The coordinate ring -/

section Ring

variable {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) {Γ : Type*} [Group Γ]

/-- Each matrix entry of the image of an element is a regular function. -/
theorem entry_mem_homCoordinateRing (γ : Γ) (i j : Fin n) :
    (fun ρ : Γ →* G => ((ρ γ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j) ∈
      homCoordinateRing G Γ :=
  Algebra.subset_adjoin ⟨(γ, i, j), rfl⟩

/-- The conjugate of `ρ` by `A` sends `γ` to `A * ρ γ * A⁻¹`. -/
theorem conjHom_apply (A : G) (ρ : Γ →* G) (γ : Γ) : conjHom A ρ γ = A * ρ γ * A⁻¹ :=
  rfl

/-- The trace of a conjugate of an invertible matrix is its trace. -/
theorem trace_conj (A M : GL (Fin n) ℂ) :
    Matrix.trace ((A * M * A⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.trace (M : Matrix (Fin n) (Fin n) ℂ) := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- The trace of the image of an element is an invariant regular function. -/
theorem trace_mem_homInvariantRing (γ : Γ) :
    (fun ρ : Γ →* G => Matrix.trace ((ρ γ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) ∈
      homInvariantRing G Γ := by
  refine ⟨?_, fun A ρ => trace_conj (A : GL (Fin n) ℂ) (ρ γ : GL (Fin n) ℂ)⟩
  have h : (fun ρ : Γ →* G =>
      Matrix.trace ((ρ γ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) =
      ∑ i, fun ρ : Γ →* G => ((ρ γ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i i := by
    funext ρ
    simp [Matrix.trace, Finset.sum_apply]
  rw [h]
  exact sum_mem fun i _ => entry_mem_homCoordinateRing G γ i i

/-- The pull-back of a regular function along a homomorphism of groups is regular. -/
theorem comp_mem_homCoordinateRing {Γ' : Type*} [Group Γ'] (e : Γ' →* Γ)
    {f : (Γ' →* G) → ℂ} (hf : f ∈ homCoordinateRing G Γ') :
    (fun ρ : Γ →* G => f (ρ.comp e)) ∈ homCoordinateRing G Γ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨w, a, b⟩, rfl⟩ := hf
    exact entry_mem_homCoordinateRing G (e w) a b
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add f₁ f₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul f₁ f₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂

/-- The pull-back of an invariant regular function along a homomorphism of groups is an
invariant regular function. -/
theorem comp_mem_homInvariantRing {Γ' : Type*} [Group Γ'] (e : Γ' →* Γ)
    {f : (Γ' →* G) → ℂ} (hf : f ∈ homInvariantRing G Γ') :
    (fun ρ : Γ →* G => f (ρ.comp e)) ∈ homInvariantRing G Γ :=
  ⟨comp_mem_homCoordinateRing G e hf.1, fun A ρ => hf.2 A (ρ.comp e)⟩

/-- Isomorphic groups have isomorphic rings of invariant regular functions. -/
theorem nonempty_algEquiv_homInvariantRing {Γ' : Type*} [Group Γ'] (a : Γ ≃* Γ') :
    Nonempty (homInvariantRing G Γ ≃ₐ[ℂ] homInvariantRing G Γ') :=
  ⟨{
    toFun := fun f => ⟨fun ρ => f.1 (ρ.comp a.toMonoidHom),
      comp_mem_homInvariantRing G a.toMonoidHom f.2⟩
    invFun := fun f => ⟨fun ρ => f.1 (ρ.comp a.symm.toMonoidHom),
      comp_mem_homInvariantRing G a.symm.toMonoidHom f.2⟩
    left_inv := fun f => Subtype.ext (funext fun ρ => congrArg f.1
      (MonoidHom.ext fun γ => congrArg ρ (a.symm_apply_apply γ)))
    right_inv := fun f => Subtype.ext (funext fun ρ => congrArg f.1
      (MonoidHom.ext fun γ => congrArg ρ (a.apply_symm_apply γ)))
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }⟩

/-- When `G` is commutative, conjugation does nothing: every regular function is invariant. -/
theorem homInvariantRing_eq_homCoordinateRing (hG : ∀ a b : G, a * b = b * a) :
    homInvariantRing G Γ = homCoordinateRing G Γ := by
  refine le_antisymm (fun _ hf => hf.1) fun f hf => ⟨hf, fun A ρ => ?_⟩
  have h : conjHom A ρ = ρ := MonoidHom.ext fun γ => by
    rw [conjHom_apply, hG A (ρ γ), mul_inv_cancel_right]
  rw [h]

/-- When `Γ` is trivial, every regular function is constant. -/
theorem exists_eq_const_of_mem_homCoordinateRing [Subsingleton Γ] {f : (Γ →* G) → ℂ}
    (_hf : f ∈ homCoordinateRing G Γ) : ∃ c : ℂ, ∀ ρ, f ρ = c :=
  ⟨f 1, fun ρ => congrArg f (MonoidHom.ext fun γ => by
    rw [Subsingleton.elim γ 1, map_one, map_one])⟩

end Ring

/-! ### The group `SL₂(ℂ)` of matrices -/

section SL2

variable {Γ : Type*} [Group Γ]

/-- A representation in `SL₂(ℂ)`, as a homomorphism to the group of the matrices of determinant
one of `GL₂(ℂ)`. -/
noncomputable def toRange (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) :
    Γ →* (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range :=
  (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).toMonoidHom.comp ρ

/-- A homomorphism to the group of the matrices of determinant one of `GL₂(ℂ)`, as a
representation in `SL₂(ℂ)`. -/
noncomputable def ofRange
    (ρ : Γ →* (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range) :
    Γ →* SpecialLinearGroup (Fin 2) ℂ :=
  (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).symm.toMonoidHom.comp ρ

theorem toRange_ofRange
    (ρ : Γ →* (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range) :
    toRange (ofRange ρ) = ρ :=
  MonoidHom.ext fun γ => (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).apply_symm_apply
    (ρ γ)

theorem ofRange_toRange (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) : ofRange (toRange ρ) = ρ :=
  MonoidHom.ext fun γ => (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).symm_apply_apply
    (ρ γ)

/-- The matrix of the image of an element is unchanged. -/
theorem coe_toRange_apply (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) (γ : Γ) :
    ((toRange ρ γ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = (ρ γ).1 :=
  rfl

/-- The matrix of the image of an element is unchanged. -/
theorem coe_ofRange_apply
    (ρ : Γ →* (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range)
    (γ : Γ) : (ofRange ρ γ).1 = ((ρ γ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← coe_toRange_apply, toRange_ofRange]

theorem toRange_conjRep (A : SpecialLinearGroup (Fin 2) ℂ)
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) :
    toRange (conjRep A ρ) =
      conjHom (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective A) (toRange ρ) :=
  MonoidHom.ext fun γ => by
    show MonoidHom.ofInjective SpecialLinearGroup.toGL_injective (A * ρ γ * A⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl

theorem ofRange_conjHom
    (B : (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range)
    (ρ : Γ →* (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range) :
    ofRange (conjHom B ρ) =
      conjRep ((MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).symm B) (ofRange ρ) :=
  MonoidHom.ext fun γ => by
    show (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).symm (B * ρ γ * B⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl

/-- A regular function on the homomorphisms to the group of the matrices of determinant one
gives a regular function on the representations in `SL₂(ℂ)`. -/
theorem comp_toRange_mem_coordinateRing
    {f : (Γ →* (SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range) → ℂ}
    (hf : f ∈ homCoordinateRing _ Γ) : (fun ρ => f (toRange ρ)) ∈ coordinateRing Γ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨γ, i, j⟩, rfl⟩ := hf
    exact Algebra.subset_adjoin ⟨(γ, i, j), rfl⟩
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add f₁ f₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul f₁ f₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂

/-- A regular function on the representations in `SL₂(ℂ)` gives a regular function on the
homomorphisms to the group of the matrices of determinant one. -/
theorem comp_ofRange_mem_homCoordinateRing
    {f : (Γ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ} (hf : f ∈ coordinateRing Γ) :
    (fun ρ => f (ofRange ρ)) ∈ homCoordinateRing
      (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range Γ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨γ, i, j⟩, rfl⟩ := hf
    have h : (fun ρ : Γ →* (SpecialLinearGroup.toGL :
        SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range => (ofRange ρ γ).1 i j) =
        fun ρ => ((ρ γ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j :=
      funext fun ρ => by rw [coe_ofRange_apply]
    exact h ▸ entry_mem_homCoordinateRing _ γ i j
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add f₁ f₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul f₁ f₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂

/-- An invariant regular function for the group of the matrices of determinant one gives an
invariant regular function on the representations in `SL₂(ℂ)`. -/
theorem comp_toRange_mem_invariantRing
    {f : (Γ →* (SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range) → ℂ}
    (hf : f ∈ homInvariantRing _ Γ) : (fun ρ => f (toRange ρ)) ∈ invariantRing Γ :=
  ⟨comp_toRange_mem_coordinateRing hf.1, fun A ρ => by
    show f (toRange (conjRep A ρ)) = f (toRange ρ)
    rw [toRange_conjRep, hf.2]⟩

/-- An invariant regular function on the representations in `SL₂(ℂ)` gives an invariant regular
function for the group of the matrices of determinant one. -/
theorem comp_ofRange_mem_homInvariantRing
    {f : (Γ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ} (hf : f ∈ invariantRing Γ) :
    (fun ρ => f (ofRange ρ)) ∈ homInvariantRing
      (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range Γ :=
  ⟨comp_ofRange_mem_homCoordinateRing hf.1, fun B ρ => by
    show f (ofRange (conjHom B ρ)) = f (ofRange ρ)
    rw [ofRange_conjHom, hf.2]⟩

/-- For the group of the matrices of determinant one of `GL₂(ℂ)`, the ring of the invariant
regular functions is the coordinate ring of the `SL₂(ℂ)`-character variety. -/
theorem nonempty_algEquiv_invariantRing :
    Nonempty (homInvariantRing
      (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range Γ ≃ₐ[ℂ]
        invariantRing Γ) :=
  ⟨{
    toFun := fun f => ⟨fun ρ => f.1 (toRange ρ), comp_toRange_mem_invariantRing f.2⟩
    invFun := fun f => ⟨fun ρ => f.1 (ofRange ρ), comp_ofRange_mem_homInvariantRing f.2⟩
    left_inv := fun f => Subtype.ext (funext fun ρ => congrArg f.1 (toRange_ofRange ρ))
    right_inv := fun f => Subtype.ext (funext fun ρ => congrArg f.1 (ofRange_toRange ρ))
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }⟩

/-- The upper right entry of the image of an element on which a homomorphism to the integers
takes the value one is not an invariant regular function on the representations in `SL₂(ℂ)`:
it takes the values `1` and `4` at two conjugate representations. -/
theorem entry_notMem_invariantRing_of_hom (W : Γ →* Multiplicative ℤ) {g : Γ}
    (hg : W g = Multiplicative.ofAdd 1) :
    (fun ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ => (ρ g).1 0 1) ∉ invariantRing Γ := by
  intro hf
  have hρ : ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper (1 : ℂ))).comp W) g =
      sl2Upper 1 := by
    rw [MonoidHom.comp_apply, hg, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have h : (conjRep (sl2Diag (2 : ℂ) 2⁻¹ (by norm_num))
      ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper (1 : ℂ))).comp W) g).1 0 1 =
      (((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper (1 : ℂ))).comp W) g).1 0 1 :=
    hf.2 (sl2Diag (2 : ℂ) 2⁻¹ (by norm_num)) _
  rw [conjRep_apply, hρ, sl2Diag_mul_sl2Upper_mul_inv, coe_sl2Upper, coe_sl2Upper] at h
  simp at h
  norm_num at h

/-- The complex conjugate of the trace of the image of an element on which a homomorphism to
the integers takes the value one is not a regular function on the representations in `SL₂(ℂ)`:
along the representations sending the element to the matrices `[s, -1; 1, 0]` it is not a
polynomial in `s`. -/
theorem conj_trace_notMem_coordinateRing_of_hom (W : Γ →* Multiplicative ℤ) {g : Γ}
    (hg : W g = Multiplicative.ofAdd 1) :
    (fun ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ =>
      (starRingEnd ℂ) (Matrix.trace (ρ g).1)) ∉ coordinateRing Γ := by
  intro hf
  obtain ⟨p, hp⟩ := exists_polynomial_of_mem_coordinateRing
    ((zpowersHom _ (sl2Companion (Polynomial.X : Polynomial ℂ))).comp W) hf
  refine Polynomial.not_exists_eval_eq_conj ⟨p, fun s => ?_⟩
  rw [← hp s]
  show (starRingEnd ℂ) (Matrix.trace ((SpecialLinearGroup.map (Polynomial.evalRingHom s))
    ((zpowersHom _ (sl2Companion (Polynomial.X : Polynomial ℂ))) (W g))).1) = _
  rw [hg, zpowersHom_apply, toAdd_ofAdd, zpow_one, map_sl2Companion]
  simp [trace_sl2Companion]

end SL2

/-! ### The variety and the functions on it -/

section Variety

variable {n : ℕ} {G : Subgroup (GL (Fin n) ℂ)} {Y : Type} [TopologicalSpace Y] {y : Y}

/-- The variety is an affine scheme. -/
theorem isAffine_left (G : Subgroup (GL (Fin n) ℂ)) (Y : Type) [TopologicalSpace Y] (y : Y) :
    IsAffine (ofSpace G Y y).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))))

/-- The coordinate ring: the ring of functions on the whole variety is the ring of the
conjugation-invariant regular functions on the representations of the fundamental group in
`G`, and under this identification the functions pulled back from `Spec ℂ` are the constants. -/
theorem exists_iso_global_sections (G : Subgroup (GL (Fin n) ℂ)) (Y : Type)
    [TopologicalSpace Y] (y : Y) :
    ∃ e : Γ((ofSpace G Y y).left, ⊤) ≅
        CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)),
      (ofSpace G Y y).hom.appTop ≫ e.hom =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
          CommRingCat.ofHom (algebraMap ℂ (homInvariantRing G (FundamentalGroup Y y))) :=
  ⟨Scheme.ΓSpecIso _, Scheme.ΓSpecIso_naturality _⟩

/-- The variety is reduced. -/
theorem isReduced_left (G : Subgroup (GL (Fin n) ℂ)) (Y : Type) [TopologicalSpace Y] (y : Y) :
    IsReduced (ofSpace G Y y).left := by
  have : _root_.IsReduced (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y))) :=
    isReduced_of_injective (homInvariantRing G (FundamentalGroup Y y)).val
      Subtype.val_injective
  exact inferInstanceAs
    (IsReduced (Spec (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))))

/-- The function on the variety given by an invariant regular function takes the same
values. -/
theorem eval_inv (f : homInvariantRing G (FundamentalGroup Y y))
    (ρ : FundamentalGroup Y y →* G) :
    ofSpace.eval ((Scheme.ΓSpecIso
      (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))).inv f) ρ = f.1 ρ := by
  show ((Scheme.ΓSpecIso (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))).inv f)).1 ρ =
      f.1 ρ
  rw [Iso.inv_hom_id_apply]

/-- The functions on the variety, as functions on the representations of the fundamental group
in `G`, are the functions of the algebra generated by the matrix entries `ρ ↦ (ρ γ) i j` that
take the same value at `ρ` and at its conjugates `γ ↦ A * ρ γ * A⁻¹` by the elements `A` of
`G`: the variety is the quotient of the algebraic set of the representations by conjugation. -/
theorem exists_eval_eq_iff (f : (FundamentalGroup Y y →* G) → ℂ) :
    (∃ s : Γ((ofSpace G Y y).left, ⊤), ∀ ρ, ofSpace.eval s ρ = f ρ) ↔
      f ∈ Algebra.adjoin ℂ (Set.range fun (x : FundamentalGroup Y y × Fin n × Fin n)
          (ρ : FundamentalGroup Y y →* G) =>
            ((ρ x.1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) x.2.1 x.2.2) ∧
        ∀ (A : G) (ρ : FundamentalGroup Y y →* G),
          f ((MulAut.conj A).toMonoidHom.comp ρ) = f ρ := by
  constructor
  · rintro ⟨s, hs⟩
    have h : f = ((Scheme.ΓSpecIso
        (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))).hom s).1 :=
      funext fun ρ => (hs ρ).symm
    rw [h]
    exact ((Scheme.ΓSpecIso
      (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))).hom s).2
  · intro hf
    exact ⟨(Scheme.ΓSpecIso
      (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))).inv ⟨f, hf⟩,
      fun ρ => eval_inv ⟨f, hf⟩ ρ⟩

/-- A function on the variety takes the same value at conjugate representations. -/
theorem eval_conj (s : Γ((ofSpace G Y y).left, ⊤)) (A : G) (ρ : FundamentalGroup Y y →* G) :
    ofSpace.eval s ((MulAut.conj A).toMonoidHom.comp ρ) = ofSpace.eval s ρ :=
  ((Scheme.ΓSpecIso (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))).hom s).2.2 A ρ

/-- Example: the trace of the image of a class of loops is a function on the variety. -/
theorem exists_eval_eq_trace (γ : FundamentalGroup Y y) :
    ∃ s : Γ((ofSpace G Y y).left, ⊤), ∀ ρ : FundamentalGroup Y y →* G,
      ofSpace.eval s ρ = Matrix.trace ((ρ γ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
  (exists_eval_eq_iff _).2 (trace_mem_homInvariantRing G γ)

/-- The base point is immaterial: the varieties taken at two points that a path joins are
isomorphic. -/
theorem nonempty_iso_of_joined {y' : Y} (h : Joined y y') :
    Nonempty (ofSpace G Y y ≅ ofSpace G Y y') := by
  obtain ⟨p⟩ := h
  obtain ⟨e⟩ := nonempty_algEquiv_homInvariantRing G
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p)
  exact ⟨SpecOver.isoOfAlgEquiv e⟩

/-- For a space with trivial fundamental group the variety is a point: every function on it is
constant. -/
theorem exists_eval_eq_const [Subsingleton (FundamentalGroup Y y)]
    (s : Γ((ofSpace G Y y).left, ⊤)) : ∃ c : ℂ, ∀ ρ, ofSpace.eval s ρ = c :=
  exists_eq_const_of_mem_homCoordinateRing G
    ((Scheme.ΓSpecIso (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))).hom s).2.1

/-- For the group `SL₂(ℂ)`, as the group of the matrices of determinant one of `GL₂(ℂ)`, the
variety is the `SL₂(ℂ)`-character variety of the fundamental group. -/
theorem nonempty_iso_sl2CharacterVariety (Y : Type) [TopologicalSpace Y] (y : Y) :
    Nonempty (ofSpace
      (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range Y y ≅
        sl2CharacterVariety (FundamentalGroup Y y)) := by
  obtain ⟨e⟩ := nonempty_algEquiv_invariantRing (Γ := FundamentalGroup Y y)
  exact ⟨SpecOver.isoOfAlgEquiv e⟩

/-- For a commutative group `G`, conjugation does nothing, and every regular function on the
representations is a function on the variety: the variety is the algebraic set of the
representations. -/
theorem exists_eval_eq_of_commutative (hG : ∀ a b : G, a * b = b * a)
    {f : (FundamentalGroup Y y →* G) → ℂ}
    (hf : f ∈ Algebra.adjoin ℂ (Set.range fun (x : FundamentalGroup Y y × Fin n × Fin n)
      (ρ : FundamentalGroup Y y →* G) =>
        ((ρ x.1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) x.2.1 x.2.2)) :
    ∃ s : Γ((ofSpace G Y y).left, ⊤), ∀ ρ, ofSpace.eval s ρ = f ρ := by
  have h : f ∈ homInvariantRing G (FundamentalGroup Y y) := by
    rw [homInvariantRing_eq_homCoordinateRing G hG]
    exact hf
  exact (exists_eval_eq_iff f).2 h

/-- Example: for the group of the invertible diagonal matrices of size two, each diagonal entry
of the image of a class of loops is a function on the variety, although it is not a function
of the traces: the variety is more than the variety of the characters. -/
theorem exists_eval_eq_entry_diagonal (γ : FundamentalGroup Y y) (i : Fin 2) :
    ∃ s : Γ((ofSpace (Units.map
        (Matrix.diagonalRingHom (Fin 2) ℂ).toMonoidHom).range Y y).left, ⊤),
      ∀ ρ, ofSpace.eval s ρ = ((ρ γ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i i := by
  refine exists_eval_eq_of_commutative (fun a b => Subtype.ext ?_)
    (Algebra.subset_adjoin ⟨(γ, i, i), rfl⟩)
  obtain ⟨u, hu⟩ := a.2
  obtain ⟨v, hv⟩ := b.2
  show (a : GL (Fin 2) ℂ) * (b : GL (Fin 2) ℂ) = (b : GL (Fin 2) ℂ) * (a : GL (Fin 2) ℂ)
  rw [← hu, ← hv, ← map_mul, ← map_mul, mul_comm]

end Variety

/-! ### Points -/

section Points

variable {n : ℕ} {G : Subgroup (GL (Fin n) ℂ)} {Y : Type} [TopologicalSpace Y] {y : Y}

/-- The `ℂ`-point of the variety given by a representation of the fundamental group in `G`: the
section of the structure morphism that evaluates the invariant regular functions at it. -/
noncomputable def point (ρ : FundamentalGroup Y y →* G) :
    Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ ofSpace G Y y :=
  SpecOver.sectionEquiv.symm
    ((Pi.evalAlgHom ℂ (fun _ : FundamentalGroup Y y →* G => ℂ) ρ).comp
      (homInvariantRing G (FundamentalGroup Y y)).val)

/-- Two representations give the same point exactly when no function on the variety separates
them. -/
theorem point_eq_iff (ρ η : FundamentalGroup Y y →* G) :
    (point ρ : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ ofSpace G Y y) = point η ↔
      ∀ s : Γ((ofSpace G Y y).left, ⊤), ofSpace.eval s ρ = ofSpace.eval s η := by
  refine (SpecOver.sectionEquiv.symm.apply_eq_iff_eq (x := _) (y := _)).trans ⟨fun h s => ?_,
    fun h => AlgHom.ext fun f => ?_⟩
  · exact DFunLike.congr_fun h ((Scheme.ΓSpecIso
      (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))).hom s)
  · have h1 := h ((Scheme.ΓSpecIso
      (CommRingCat.of (homInvariantRing G (FundamentalGroup Y y)))).inv f)
    rw [eval_inv, eval_inv] at h1
    exact h1

/-- A conjugate of a representation gives the same point of the variety. -/
theorem point_conj (A : G) (ρ : FundamentalGroup Y y →* G) :
    (point ((MulAut.conj A).toMonoidHom.comp ρ) :
      Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ ofSpace G Y y) = point ρ :=
  (point_eq_iff _ _).2 fun s => eval_conj s A ρ

/-- Two representations whose traces differ at some class of loops give different points. -/
theorem point_ne_of_trace_ne {ρ η : FundamentalGroup Y y →* G} (γ : FundamentalGroup Y y)
    (h : Matrix.trace ((ρ γ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ≠
      Matrix.trace ((η γ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) :
    (point ρ : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ ofSpace G Y y) ≠ point η := by
  intro h1
  obtain ⟨s, hs⟩ := exists_eval_eq_trace (G := G) γ
  exact h (by rw [← hs, ← hs, (point_eq_iff ρ η).1 h1 s])

end Points

/-! ### The circle -/

section Circle

/-- The fundamental group of the circle has a class of loops on which a homomorphism to the
integers takes the value one. -/
theorem exists_hom_eq_ofAdd_one_circle :
    ∃ (g : FundamentalGroup Circle 1) (W : FundamentalGroup Circle 1 →* Multiplicative ℤ),
      W g = Multiplicative.ofAdd 1 :=
  ⟨(Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1),
    (Circle.fundamentalGroupEquiv 1).toMonoidHom,
    (Circle.fundamentalGroupEquiv 1).apply_symm_apply _⟩

/-- Non-example: on the circle, for the group `SL₂(ℂ)` of matrices, the upper right entry of
the image of a class of loops, a regular function on the representations, is not a function on
the variety: conjugation changes it. -/
theorem exists_not_exists_eval_eq_entry_circle :
    ∃ g : FundamentalGroup Circle 1,
      ¬ ∃ s : Γ((ofSpace (SpecialLinearGroup.toGL :
          SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range Circle 1).left, ⊤),
        ∀ ρ, ofSpace.eval s ρ = ((ρ g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
  obtain ⟨g, W, hW⟩ := exists_hom_eq_ofAdd_one_circle
  refine ⟨g, fun hs => entry_notMem_invariantRing_of_hom W hW ?_⟩
  exact comp_toRange_mem_invariantRing ((exists_eval_eq_iff _).1 hs)

/-- Non-example: on the circle, for the group `SL₂(ℂ)` of matrices, the complex conjugate of
the trace of the image of a class of loops, which conjugation leaves unchanged, is not a
function on the variety: it is not regular. -/
theorem exists_not_exists_eval_eq_conj_trace_circle :
    ∃ g : FundamentalGroup Circle 1,
      ¬ ∃ s : Γ((ofSpace (SpecialLinearGroup.toGL :
          SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ).range Circle 1).left, ⊤),
        ∀ ρ, ofSpace.eval s ρ = (starRingEnd ℂ)
          (Matrix.trace ((ρ g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨g, W, hW⟩ := exists_hom_eq_ofAdd_one_circle
  refine ⟨g, fun hs => conj_trace_notMem_coordinateRing_of_hom W hW ?_⟩
  exact comp_toRange_mem_coordinateRing ((exists_eval_eq_iff _).1 hs).1

end Circle

end CharacterVariety.OfSpaceSanity
