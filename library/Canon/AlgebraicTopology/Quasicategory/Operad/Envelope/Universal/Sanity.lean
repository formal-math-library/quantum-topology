import Canon.AlgebraicTopology.Quasicategory.Operad.Envelope.Universal

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace EnvelopeUniversalSanity

/-- `ofPartial f` extends `f` by `∗ ↦ ∗`. -/
theorem toFun_ofPartial {m n : ℕ} (f : Fin m → Option (Fin n)) (x : Option (Fin m)) :
    (FinPointed.ofPartial f).hom.toFun x = x.bind f := rfl

/-- The source and target of the component at `k` of `α : K × Δ¹ → O` are `α(k, 0)` and
`α(k, 1)`. -/
theorem δ_natTransComponent {K O : SSet.{u}} (α : K ⊗ Δ[1] ⟶ O) (k : K _⦋0⦌) :
    O.δ 1 (natTransComponent α k) = (ι₀ ≫ α).app _ k ∧
      O.δ 0 (natTransComponent α k) = (ι₁ ≫ α).app _ k := by
  have key : ∀ (i : Fin 2) (v : Δ[1] _⦋0⦌),
      SSet.stdSimplex.{u}.map (SimplexCategory.δ i) = const v →
      O.δ i (natTransComponent α k) = (lift (𝟙 K) (const v) ≫ α).app _ k := by
    intro i v hv
    change O.map (SimplexCategory.δ i).op (yonedaEquiv _) = _
    rw [yonedaEquiv_naturality]
    conv_rhs => rw [← yonedaEquiv.apply_symm_apply k, ← yonedaEquiv_comp]
    congr 1
    simp only [comp_lift_assoc, comp_const, Category.comp_id, yonedaEquiv_symm_zero, hv]
  exact ⟨key 1 _ stdSimplex.δ_one_eq_const, key 0 _ stdSimplex.δ_zero_eq_const⟩

/-- `id_⟨1⟩ ⊕ ρ¹ : ⟨3⟩ → ⟨2⟩` sends `1 ↦ 1`, `2 ↦ 2`, `3 ↦ ∗`: the first block stays in place and
the second is shifted past it, in order.
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
theorem concat_map_id_proj :
    FinPointed.concat.map
        (((𝟙 _, FinPointed.proj 2 0)) :
          ((FinPointed.of 1, FinPointed.of 2) : FinPointed × FinPointed) ⟶
            (FinPointed.of 1, FinPointed.of 1)) =
      FinPointed.ofPartial (m := 3) (n := 2) ![some 0, some 1, none] := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  rcases o with _ | i
  · rfl
  · fin_cases i <;> rfl

/-- `⊕` carries a pair of active maps of `Fin∗` to an active map (it restricts to `Fin∗_act`).
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
theorem isActive_concat_map {q r : FinPointed × FinPointed} (f : q ⟶ r)
    (h₁ : FinPointed.IsActive f.1) (h₂ : FinPointed.IsActive f.2) :
    FinPointed.IsActive (FinPointed.concat.map f) := by
  rintro (_ | i) h
  · rfl
  · exfalso
    revert h
    refine Fin.addCases (m := q.1) (n := q.2) (fun i => ?_) (fun j => ?_) i
    · rcases hf : f.1.hom.toFun (some i) with _ | k
      · exact fun _ => Option.some_ne_none i (h₁ _ hf)
      · simp [FinPointed.concat, toFun_ofPartial, hf]
    · rcases hf : f.2.hom.toFun (some j) with _ | k
      · exact fun _ => Option.some_ne_none j (h₂ _ hf)
      · simp [FinPointed.concat, toFun_ofPartial, hf]

/-- On `N(Fin∗)`, `⊕` sends the edges `⟨2⟩ → ⟨1⟩` (fold) and `id_⟨1⟩` to the edge
`⟨3⟩ → ⟨2⟩`, `1, 2 ↦ 1`, `3 ↦ 2`: the factors are concatenated in order.
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
theorem finPointedConcat_fold_id :
    finPointedConcat.{u}.app _ ((finStarEdge (FinPointed.fold 2),
        finStarEdge (𝟙 (FinPointed.of 1))) : (finPointedNerve.{u} ⊗ finPointedNerve.{u}) _⦋1⦌) =
      finStarEdge (FinPointed.ofPartial (m := 3) (n := 2) ![some 0, some 0, some 1]) := by
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  rcases o with _ | i
  · rfl
  · fin_cases i <;> rfl

variable {C : SSet.{u}} {p : C ⟶ finPointedNerve.{u}}

/-- A concatenation functor sends `X` over `⟨m⟩` and `Y` over `⟨n⟩` to `X ⊕ Y` over `⟨m + n⟩`.
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
theorem ConcatenationFunctor.app_over (F : ConcatenationFunctor p)
    (x y : (activeSubcategory p : SSet.{u}) _⦋0⦌) {m n : ℕ}
    (hx : p.app _ ((activeSubcategory p).ι.app _ x) = finStarVertex m)
    (hy : p.app _ ((activeSubcategory p).ι.app _ y) = finStarVertex n) :
    p.app _ ((activeSubcategory p).ι.app _ (F.toFun.app _ (x, y))) = finStarVertex (m + n) := by
  refine (ConcreteCategory.congr_hom (congr_app F.over (op ⦋0⦌))
    ((x, y) : ((activeSubcategory p : SSet.{u}) ⊗ (activeSubcategory p : SSet.{u})) _⦋0⦌)).trans ?_
  change finPointedConcat.app _ (p.app _ ((activeSubcategory p).ι.app _ x),
    p.app _ ((activeSubcategory p).ι.app _ y)) = _
  rw [hx, hy]
  exact congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- `X ⊕ Y` has an inert edge to `X` lying over `⟨m + n⟩ → ⟨m⟩` (forget the last `n` points).
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
theorem ConcatenationFunctor.exists_inert_left (F : ConcatenationFunctor p)
    (x y : (activeSubcategory p : SSet.{u}) _⦋0⦌) :
    ∃ e : C _⦋1⦌, IsInertOver p e ∧
      C.δ 1 e = (activeSubcategory p).ι.app _ (F.toFun.app _ (x, y)) ∧
      C.δ 0 e = (activeSubcategory p).ι.app _ x ∧ ∃ m n : ℕ,
        p.app _ ((activeSubcategory p).ι.app _ x) = finStarVertex m ∧
        p.app _ ((activeSubcategory p).ι.app _ y) = finStarVertex n ∧
        p.app _ e = finStarEdge (FinPointed.collapseLeft m n) := by
  obtain ⟨hi, h⟩ := F.projLeft_inert x y
  refine ⟨_, hi, ?_, ?_, h⟩
  · exact (δ_natTransComponent _ _).1.trans
      (ConcreteCategory.congr_hom (congr_app F.projLeft_zero _) _)
  · exact (δ_natTransComponent _ _).2.trans
      (ConcreteCategory.congr_hom (congr_app F.projLeft_one _) _)

/-- `X ⊕ Y` has an inert edge to `Y` lying over `⟨m + n⟩ → ⟨n⟩` (forget the first `m` points).
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
theorem ConcatenationFunctor.exists_inert_right (F : ConcatenationFunctor p)
    (x y : (activeSubcategory p : SSet.{u}) _⦋0⦌) :
    ∃ e : C _⦋1⦌, IsInertOver p e ∧
      C.δ 1 e = (activeSubcategory p).ι.app _ (F.toFun.app _ (x, y)) ∧
      C.δ 0 e = (activeSubcategory p).ι.app _ y ∧ ∃ m n : ℕ,
        p.app _ ((activeSubcategory p).ι.app _ x) = finStarVertex m ∧
        p.app _ ((activeSubcategory p).ι.app _ y) = finStarVertex n ∧
        p.app _ e = finStarEdge (FinPointed.collapseRight m n) := by
  obtain ⟨hi, h⟩ := F.projRight_inert x y
  refine ⟨_, hi, ?_, ?_, h⟩
  · exact (δ_natTransComponent _ _).1.trans
      (ConcreteCategory.congr_hom (congr_app F.projRight_zero _) _)
  · exact (δ_natTransComponent _ _).2.trans
      (ConcreteCategory.congr_hom (congr_app F.projRight_one _) _)

/-- For `m = 0` the inert map `⟨0 + n⟩ → ⟨n⟩` keeping the last `n` points is a bijection,
with inverse `j ↦ j`. -/
theorem isIso_collapseRight_zero (n : ℕ) : IsIso (FinPointed.collapseRight 0 n) := by
  refine ⟨FinPointed.ofPartial fun j => some (Fin.natAdd 0 j), ?_, ?_⟩
  · refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
    rcases o with _ | i
    · rfl
    · refine Fin.addCases (m := 0) (n := n) (fun i => i.elim0) (fun j => ?_) i
      simp [FinPointed.ofPartial, FinPointed.collapseRight, -Fin.natAdd_zero]
  · refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
    rcases o with _ | j
    · rfl
    · simp [FinPointed.ofPartial, FinPointed.collapseRight, -Fin.natAdd_zero]

/-- The vertices `⟨m⟩` of `N(Fin∗)` are pairwise distinct. -/
theorem finStarVertex_injective : Function.Injective finStarVertex.{u} :=
  fun _ _ h => congrArg (fun s => s.down.obj 0) h

/-- Degenerate case `X` over `⟨0⟩` (the empty sequence): the inert edge `X ⊕ Y → Y` lies over
`⟨0 + n⟩ → ⟨n⟩`, which is an isomorphism of `Fin∗`, so `X ⊕ Y ≃ Y`.
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
theorem ConcatenationFunctor.isIso_over_projRight_of_zero (F : ConcatenationFunctor p)
    (x y : (activeSubcategory p : SSet.{u}) _⦋0⦌)
    (hx : p.app _ ((activeSubcategory p).ι.app _ x) = finStarVertex 0) :
    ∃ n : ℕ, p.app _ (natTransComponent F.projRight (x, y)) =
      finStarEdge (FinPointed.collapseRight 0 n) ∧ IsIso (FinPointed.collapseRight 0 n) := by
  obtain ⟨-, m, n, hm, -, he⟩ := F.projRight_inert x y
  obtain rfl : m = 0 := finStarVertex_injective (hm.symm.trans hx)
  exact ⟨n, he, isIso_collapseRight_zero n⟩

/-- Exclusion: `X ⊕ Y` is not `X` once `Y` is a non-empty sequence (over `⟨n + 1⟩`); the first
projection `(X, Y) ↦ X` is not a concatenation functor.
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
theorem ConcatenationFunctor.toFun_ne_fst (F : ConcatenationFunctor p)
    (x y : (activeSubcategory p : SSet.{u}) _⦋0⦌) {m n : ℕ}
    (hx : p.app _ ((activeSubcategory p).ι.app _ x) = finStarVertex m)
    (hy : p.app _ ((activeSubcategory p).ι.app _ y) = finStarVertex (n + 1)) :
    F.toFun.app _ (x, y) ≠ x := by
  intro h
  have h' := ConcatenationFunctor.app_over F x y hx hy
  rw [h, hx] at h'
  have := finStarVertex_injective h'
  omega

end EnvelopeUniversalSanity

