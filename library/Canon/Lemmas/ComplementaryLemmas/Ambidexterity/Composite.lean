import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Comparison
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CartesianHomotopy

/-!
# Composites of homotopies over the simplices of the base

Let `q : C ⟶ X` be an inner fibration.  Homotopies `K ⊗ Δ[1] ⟶ C` over the edges of a 3-simplex of
`X` compose associatively, and one whose components are Cartesian (coCartesian) cancels on the right
(on the left).  These are the fillers of the horns of dimension three, for maps `K ⟶ C` in place of
vertices.  The base is any simplicial set: the statements for the functor categories, whose bases are
quasicategories, are applied to the pullback of `C` to the 3-simplex.

## Main results

* `ComplementaryLemmas.exists_isCompositeOver`: a composite exists.
* `ComplementaryLemmas.IsCompositeOver.assoc`, `ComplementaryLemmas.IsCompositeOver.assoc'`: associativity.
* `ComplementaryLemmas.IsCompositeOver.cancel_right`, `ComplementaryLemmas.IsCompositeOver.cancel_left`:
  cancellation.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace ComplementaryLemmas

section Simplices

variable {M S : SSet.{u}} {p : M ⟶ S}

/-- Compatible 2-simplices on an inner horn of dimension three are faces of a 3-simplex, over a
prescribed one of the base. -/
theorem exists_three_simplex_of_isCompatible [hp : InnerFibration p] (i : Fin 4) (h0 : 0 < i)
    (h3 : i < Fin.last 3) (g : Fin 4 → M _⦋2⦌)
    (hf : horn.IsCompatible fun (j : Fin 4) (_ : j ≠ i) => SSet.yonedaEquiv.symm (g j))
    (t : S _⦋3⦌) (ht : ∀ j, j ≠ i → S.δ j t = p.app _ (g j)) :
    ∃ r : M _⦋3⦌, (∀ j, j ≠ i → M.δ j r = g j) ∧ p.app _ r = t := by
  have hcomm : hf.desc ≫ p = Λ[3, i].ι ≫ SSet.yonedaEquiv.symm t := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, horn.IsCompatible.ι_desc, horn.ι_ι_assoc,
      InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm, ht j hj]
    exact yonedaEquiv_symm_comp _ _
  have := hp.mem _ (innerHornInclusions.intro i h0 h3)
  have sq : CommSq hf.desc Λ[3, i].ι p (SSet.yonedaEquiv.symm t) := ⟨hcomm⟩
  refine ⟨SSet.yonedaEquiv sq.lift, fun j hj => ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← horn.ι_ι_assoc i j hj, sq.fac_left, horn.IsCompatible.ι_desc]
  · rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- Three 2-simplices with the vertices `123`, `013` and `012` of a 3-simplex that agree on their
edges are its faces, over a prescribed 3-simplex of the base. -/
theorem exists_three_simplex_one [InnerFibration p] (s₀ s₂ s₃ : M _⦋2⦌)
    (h₀₂ : M.δ 1 s₀ = M.δ 0 s₂) (h₀₃ : M.δ 2 s₀ = M.δ 0 s₃) (h₂₃ : M.δ 2 s₂ = M.δ 2 s₃)
    (t : S _⦋3⦌) (ht₀ : S.δ 0 t = p.app _ s₀) (ht₂ : S.δ 2 t = p.app _ s₂)
    (ht₃ : S.δ 3 t = p.app _ s₃) :
    ∃ r : M _⦋3⦌, M.δ 0 r = s₀ ∧ M.δ 2 r = s₂ ∧ M.δ 3 r = s₃ ∧ p.app _ r = t := by
  obtain ⟨r, hr, hp⟩ := exists_three_simplex_of_isCompatible (p := p) 1 (by decide) (by decide)
    ![s₀, s₀, s₂, s₃] (by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first
          | exact absurd rfl hj
          | exact absurd rfl hk
          | exact absurd hjk (by decide)
          | skip
      · exact (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).trans
          ((congrArg SSet.yonedaEquiv.symm h₀₂).trans
            (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).symm)
      · exact (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).trans
          ((congrArg SSet.yonedaEquiv.symm h₀₃).trans
            (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).symm)
      · exact (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).trans
          ((congrArg SSet.yonedaEquiv.symm h₂₃).trans
            (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).symm)) t (by
      intro j hj
      fin_cases j
      exacts [ht₀, absurd rfl hj, ht₂, ht₃])
  exact ⟨r, hr 0 (by decide), hr 2 (by decide), hr 3 (by decide), hp⟩

/-- Three 2-simplices with the vertices `123`, `023` and `012` of a 3-simplex that agree on their
edges are its faces, over a prescribed 3-simplex of the base. -/
theorem exists_three_simplex_two [InnerFibration p] (s₀ s₁ s₃ : M _⦋2⦌)
    (h₀₁ : M.δ 0 s₀ = M.δ 0 s₁) (h₀₃ : M.δ 2 s₀ = M.δ 0 s₃) (h₁₃ : M.δ 2 s₁ = M.δ 1 s₃)
    (t : S _⦋3⦌) (ht₀ : S.δ 0 t = p.app _ s₀) (ht₁ : S.δ 1 t = p.app _ s₁)
    (ht₃ : S.δ 3 t = p.app _ s₃) :
    ∃ r : M _⦋3⦌, M.δ 0 r = s₀ ∧ M.δ 1 r = s₁ ∧ M.δ 3 r = s₃ ∧ p.app _ r = t := by
  obtain ⟨r, hr, hp⟩ := exists_three_simplex_of_isCompatible (p := p) 2 (by decide) (by decide)
    ![s₀, s₁, s₀, s₃] (by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first
          | exact absurd rfl hj
          | exact absurd rfl hk
          | exact absurd hjk (by decide)
          | skip
      · exact (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).trans
          ((congrArg SSet.yonedaEquiv.symm h₀₁).trans
            (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).symm)
      · exact (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).trans
          ((congrArg SSet.yonedaEquiv.symm h₀₃).trans
            (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).symm)
      · exact (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).trans
          ((congrArg SSet.yonedaEquiv.symm h₁₃).trans
            (InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm _ _).symm)) t (by
      intro j hj
      fin_cases j
      exacts [ht₀, ht₁, absurd rfl hj, ht₃])
  exact ⟨r, hr 0 (by decide), hr 1 (by decide), hr 3 (by decide), hp⟩

end Simplices

section Families

variable {C X K : SSet.{u}} {q : C ⟶ X}

/-- The simplex of `Fun(K, X)` that is constant in `K` with value a simplex of `X`. -/
noncomputable def constFamily (K : SSet.{u}) {n : ℕ} (s : X _⦋n⦌) : ((ihom K).obj X) _⦋n⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry (snd K Δ[n] ≫ SSet.yonedaEquiv.symm s))

/-- A face of a constant family is the constant family of the face. -/
theorem δ_constFamily {n : ℕ} (i : Fin (n + 2)) (s : X _⦋n + 1⦌) :
    ((ihom K).obj X).δ i (constFamily K s) = constFamily K (X.δ i s) := by
  rw [constFamily, InfinityCat.δ_yonedaEquiv_curry, whiskerLeft_snd_assoc,
    InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm]
  rfl

/-- Composites over a 2-simplex as 2-simplices of `Fun(K, C)`. -/
theorem isCompositeOver_iff (t : X _⦋2⦌) (a b c : K ⊗ Δ[1] ⟶ C) :
    IsCompositeOver q t a b c ↔ ∃ s : ((ihom K).obj C) _⦋2⦌,
      ((ihom K).map q).app _ s = constFamily K t ∧
      ((ihom K).obj C).δ 2 s = SSet.yonedaEquiv (MonoidalClosed.curry a) ∧
      ((ihom K).obj C).δ 0 s = SSet.yonedaEquiv (MonoidalClosed.curry b) ∧
      ((ihom K).obj C).δ 1 s = SSet.yonedaEquiv (MonoidalClosed.curry c) := by
  constructor
  · rintro ⟨σ, hσ, rfl, rfl, rfl⟩
    refine ⟨SSet.yonedaEquiv (MonoidalClosed.curry σ), ?_, ?_, ?_, ?_⟩
    · rw [InfinityCat.ihom_map_yonedaEquiv_curry, hσ]
      rfl
    all_goals rw [InfinityCat.δ_yonedaEquiv_curry]
  · rintro ⟨s, hs, h₂, h₀, h₁⟩
    obtain ⟨σ, rfl⟩ : ∃ σ, SSet.yonedaEquiv (MonoidalClosed.curry σ) = s :=
      ⟨MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s), by
        rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]⟩
    rw [InfinityCat.δ_yonedaEquiv_curry] at h₀ h₁ h₂
    rw [InfinityCat.ihom_map_yonedaEquiv_curry] at hs
    exact ⟨σ, MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hs),
      MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective h₂),
      MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective h₀),
      MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective h₁)⟩

variable {a b c ab bc abc : K ⊗ Δ[1] ⟶ C}

/-- Associativity: over a 3-simplex, `(a b) c` is a composite as soon as `a (b c)` is. -/
theorem IsCompositeOver.assoc [InnerFibration q] (t : X _⦋3⦌)
    (h₃ : IsCompositeOver q (X.δ 3 t) a b ab) (h₀ : IsCompositeOver q (X.δ 0 t) b c bc)
    (h₂ : IsCompositeOver q (X.δ 2 t) a bc abc) : IsCompositeOver q (X.δ 1 t) ab c abc := by
  rw [isCompositeOver_iff] at h₀ h₂ h₃ ⊢
  obtain ⟨s₀, e₀, e₀₂, e₀₀, e₀₁⟩ := h₀
  obtain ⟨s₂, e₂, e₂₂, e₂₀, e₂₁⟩ := h₂
  obtain ⟨s₃, e₃, e₃₂, e₃₀, e₃₁⟩ := h₃
  obtain ⟨r, hr₀, hr₂, hr₃, hr⟩ := exists_three_simplex_one (p := (ihom K).map q) s₀ s₂ s₃
    (e₀₁.trans e₂₀.symm) (e₀₂.trans e₃₀.symm) (e₂₂.trans e₃₂.symm) (constFamily K t)
    ((δ_constFamily _ _).trans e₀.symm) ((δ_constFamily _ _).trans e₂.symm)
    ((δ_constFamily _ _).trans e₃.symm)
  refine ⟨((ihom K).obj C).δ 1 r, ?_, ?_, ?_, ?_⟩
  · rw [δ_naturality_apply, hr, δ_constFamily]
  · rw [← e₃₁, ← hr₃]
    exact (δ_comp_δ_apply (S := (ihom K).obj C) (i := (1 : Fin 3)) (j := (2 : Fin 3))
      (by decide) r).symm
  · rw [← e₀₀, ← hr₀]
    exact δ_comp_δ_apply (S := (ihom K).obj C) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl r
  · rw [← e₂₁, ← hr₂]
    exact (δ_comp_δ_apply (S := (ihom K).obj C) (i := (1 : Fin 3)) (j := (1 : Fin 3)) le_rfl r).symm

/-- Associativity: over a 3-simplex, `a (b c)` is a composite as soon as `(a b) c` is. -/
theorem IsCompositeOver.assoc' [InnerFibration q] (t : X _⦋3⦌)
    (h₃ : IsCompositeOver q (X.δ 3 t) a b ab) (h₀ : IsCompositeOver q (X.δ 0 t) b c bc)
    (h₁ : IsCompositeOver q (X.δ 1 t) ab c abc) : IsCompositeOver q (X.δ 2 t) a bc abc := by
  rw [isCompositeOver_iff] at h₀ h₁ h₃ ⊢
  obtain ⟨s₀, e₀, e₀₂, e₀₀, e₀₁⟩ := h₀
  obtain ⟨s₁, e₁, e₁₂, e₁₀, e₁₁⟩ := h₁
  obtain ⟨s₃, e₃, e₃₂, e₃₀, e₃₁⟩ := h₃
  obtain ⟨r, hr₀, hr₁, hr₃, hr⟩ := exists_three_simplex_two (p := (ihom K).map q) s₀ s₁ s₃
    (e₀₀.trans e₁₀.symm) (e₀₂.trans e₃₀.symm) (e₁₂.trans e₃₁.symm) (constFamily K t)
    ((δ_constFamily _ _).trans e₀.symm) ((δ_constFamily _ _).trans e₁.symm)
    ((δ_constFamily _ _).trans e₃.symm)
  refine ⟨((ihom K).obj C).δ 2 r, ?_, ?_, ?_, ?_⟩
  · rw [δ_naturality_apply, hr, δ_constFamily]
  · rw [← e₃₂, ← hr₃]
    exact (δ_comp_δ_apply (S := (ihom K).obj C) (i := (2 : Fin 3)) (j := (2 : Fin 3)) le_rfl r).symm
  · rw [← e₀₁, ← hr₀]
    exact δ_comp_δ_apply (S := (ihom K).obj C) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) r
  · rw [← e₁₁, ← hr₁]
    exact δ_comp_δ_apply (S := (ihom K).obj C) (i := (1 : Fin 3)) (j := (1 : Fin 3)) le_rfl r

/-- Two homotopies over two edges of a 2-simplex have a composite over it. -/
theorem exists_isCompositeOver [InnerFibration q] (t : X _⦋2⦌) (hab : ι₁ ≫ a = ι₀ ≫ b)
    (ha : a ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.δ 2 t))
    (hb : b ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.δ 0 t)) :
    ∃ c : K ⊗ Δ[1] ⟶ C, IsCompositeOver q t a b c := by
  obtain ⟨σ, h₂, h₀, hσ⟩ := InfinityCat.exists_prism_over a b hab
    (snd K Δ[2] ≫ SSet.yonedaEquiv.symm t)
    (by rw [whiskerLeft_snd_assoc, InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm, ha])
    (by rw [whiskerLeft_snd_assoc, InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm, hb])
  exact ⟨_, σ, hσ, h₂, h₀, rfl⟩

/-- The long edge of a composite lies over the long edge. -/
theorem IsCompositeOver.comp_eq {t : X _⦋2⦌} (h : IsCompositeOver q t a b c) :
    a ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.δ 2 t) ∧
      b ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.δ 0 t) ∧
      c ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.δ 1 t) := by
  obtain ⟨σ, hσ, rfl, rfl, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [Category.assoc, hσ, whiskerLeft_snd_assoc, InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm]

/-- Composites restrict along maps of the families. -/
theorem IsCompositeOver.whiskerRight {t : X _⦋2⦌} (h : IsCompositeOver q t a b c) {K' : SSet.{u}}
    (k : K' ⟶ K) : IsCompositeOver q t (k ▷ Δ[1] ≫ a) (k ▷ Δ[1] ≫ b) (k ▷ Δ[1] ≫ c) := by
  obtain ⟨σ, hσ, rfl, rfl, rfl⟩ := h
  refine ⟨k ▷ Δ[2] ≫ σ, by rw [Category.assoc, hσ, whiskerRight_snd_assoc], ?_, ?_, ?_⟩ <;>
    rw [whisker_exchange_assoc]

end Families

section Cancel

variable {C X K : SSet.{u}} {q : C ⟶ X} {a b c ab bc abc : K ⊗ Δ[1] ⟶ C}

/-- A homotopy with Cartesian components is a Cartesian edge of `Fun(K, C)`. -/
theorem isCartesianEdge_curry [Quasicategory X] [hq : InnerFibration q]
    (hc : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c))) :
    SSet.IsCartesianEdge ((ihom K).map q) (SSet.yonedaEquiv (MonoidalClosed.curry c)) := by
  rw [InfinityCat.isCartesianEdge_iff_isCoCartesianEdge_op]
  refine InfinityCat.isCoCartesianEdge_op_ihom_map SSet.JoyalHorn.innerFibration_op _ fun k => ?_
  rw [← InfinityCat.isCartesianEdge_iff_isCoCartesianEdge_op,
    InfinityCat.ev_app_yonedaEquiv_curry]
  exact hc k

/-- A last homotopy with Cartesian components cancels, over a quasicategory. -/
theorem IsCompositeOver.cancel_right_aux [Quasicategory X] [InnerFibration q] (t : X _⦋3⦌)
    (hc : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))
    (h₀ : IsCompositeOver q (X.δ 0 t) b c bc) (h₁ : IsCompositeOver q (X.δ 1 t) ab c abc)
    (h₂ : IsCompositeOver q (X.δ 2 t) a bc abc) : IsCompositeOver q (X.δ 3 t) a b ab := by
  rw [isCompositeOver_iff] at h₀ h₁ h₂ ⊢
  obtain ⟨s₀, e₀, e₀₂, e₀₀, e₀₁⟩ := h₀
  obtain ⟨s₁, e₁, e₁₂, e₁₀, e₁₁⟩ := h₁
  obtain ⟨s₂, e₂, e₂₂, e₂₀, e₂₁⟩ := h₂
  obtain ⟨r, hr₀, hr₁, hr₂, hr⟩ := InfinityCat.IsCartesianEdge.exists_three_simplex
    (isCartesianEdge_curry hc) s₀ s₁ s₂ e₀₀ (e₁₀.trans e₀₀.symm) (e₂₀.trans e₀₁.symm)
    (e₂₁.trans e₁₁.symm) (constFamily K t)
    ((δ_constFamily _ _).trans e₀.symm) ((δ_constFamily _ _).trans e₁.symm)
    ((δ_constFamily _ _).trans e₂.symm)
  refine ⟨((ihom K).obj C).δ 3 r, ?_, ?_, ?_, ?_⟩
  · rw [δ_naturality_apply, hr, δ_constFamily]
  · rw [← e₂₂, ← hr₂]
    exact δ_comp_δ_apply (S := (ihom K).obj C) (i := (2 : Fin 3)) (j := (2 : Fin 3)) le_rfl r
  · rw [← e₀₂, ← hr₀]
    exact δ_comp_δ_apply (S := (ihom K).obj C) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide) r
  · rw [← e₁₂, ← hr₁]
    exact δ_comp_δ_apply (S := (ihom K).obj C) (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) r

/-- A homotopy with coCartesian components is a coCartesian edge of `Fun(K, C)`. -/
theorem isCoCartesianEdge_curry [Quasicategory X] [hq : InnerFibration q]
    (ha : ∀ k : K _⦋0⦌,
      IsCocartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a))) :
    InfinityCat.IsCoCartesianEdge ((ihom K).map q)
      (SSet.yonedaEquiv (MonoidalClosed.curry a)) := by
  refine InfinityCat.isCoCartesianEdge_ihom_map hq _ fun k n σ τ hτ hσ => ?_
  rw [InfinityCat.ev_app_yonedaEquiv_curry] at hσ
  obtain ⟨⟨l⟩⟩ := ha k n σ τ hσ ⟨hτ⟩
  exact ⟨l.l, l.fac_left, l.fac_right⟩

/-- A first homotopy with coCartesian components cancels, over a quasicategory. -/
theorem IsCompositeOver.cancel_left_aux [Quasicategory X] [InnerFibration q] (t : X _⦋3⦌)
    (ha : ∀ k : K _⦋0⦌,
      IsCocartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    (h₃ : IsCompositeOver q (X.δ 3 t) a b ab) (h₁ : IsCompositeOver q (X.δ 1 t) ab c abc)
    (h₂ : IsCompositeOver q (X.δ 2 t) a bc abc) : IsCompositeOver q (X.δ 0 t) b c bc := by
  rw [isCompositeOver_iff] at h₃ h₁ h₂ ⊢
  obtain ⟨s₃, e₃, e₃₂, e₃₀, e₃₁⟩ := h₃
  obtain ⟨s₁, e₁, e₁₂, e₁₀, e₁₁⟩ := h₁
  obtain ⟨s₂, e₂, e₂₂, e₂₀, e₂₁⟩ := h₂
  obtain ⟨r, hr₁, hr₂, hr₃, hr⟩ := InfinityCat.IsCoCartesianEdge.exists_three_simplex
    (isCoCartesianEdge_curry ha) s₁ s₂ s₃ e₃₂ (e₂₂.trans e₃₂.symm) (e₁₂.trans e₃₁.symm)
    (e₁₁.trans e₂₁.symm) (constFamily K t)
    ((δ_constFamily _ _).trans e₁.symm) ((δ_constFamily _ _).trans e₂.symm)
    ((δ_constFamily _ _).trans e₃.symm)
  refine ⟨((ihom K).obj C).δ 0 r, ?_, ?_, ?_, ?_⟩
  · rw [δ_naturality_apply, hr, δ_constFamily]
  · rw [← e₃₀, ← hr₃]
    exact (δ_comp_δ_apply (S := (ihom K).obj C) (i := (0 : Fin 3)) (j := (2 : Fin 3))
      (by decide) r).symm
  · rw [← e₁₀, ← hr₁]
    exact (δ_comp_δ_apply (S := (ihom K).obj C) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl r).symm
  · rw [← e₂₀, ← hr₂]
    exact (δ_comp_δ_apply (S := (ihom K).obj C) (i := (0 : Fin 3)) (j := (1 : Fin 3))
      (by decide) r).symm

end Cancel

section BaseChange

variable {B C X K : SSet.{u}} {q : C ⟶ X} {a b c : K ⊗ Δ[1] ⟶ C}

/-- The homotopy in the pullback of `C` to `B` that a homotopy over an edge of `B` gives. -/
noncomputable def liftHomotopy (q : C ⟶ X) (s : B ⟶ X) (e : B _⦋1⦌) (a : K ⊗ Δ[1] ⟶ C)
    (ha : a ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (s.app _ e)) :
    K ⊗ Δ[1] ⟶ pullback q s :=
  pullback.lift a (snd _ _ ≫ SSet.yonedaEquiv.symm e) (by
    rw [ha, Category.assoc]
    exact congrArg (_ ≫ ·) (yonedaEquiv_symm_comp _ _).symm)

/-- A composite over a 2-simplex of `B` lifts to the pullback of `C` to `B`. -/
theorem IsCompositeOver.liftTo (s : B ⟶ X) (t : B _⦋2⦌)
    (h : IsCompositeOver q (s.app _ t) a b c) {e₂ e₀ e₁ : B _⦋1⦌} (h₂ : B.δ 2 t = e₂)
    (h₀ : B.δ 0 t = e₀) (h₁ : B.δ 1 t = e₁)
    (ha : a ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (s.app _ e₂))
    (hb : b ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (s.app _ e₀))
    (hc : c ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (s.app _ e₁)) :
    IsCompositeOver (pullback.snd q s) t (liftHomotopy q s _ a ha)
      (liftHomotopy q s _ b hb) (liftHomotopy q s _ c hc) := by
  subst h₂ h₀ h₁
  obtain ⟨σ, hσ, rfl, rfl, rfl⟩ := h
  refine ⟨pullback.lift σ (snd _ _ ≫ SSet.yonedaEquiv.symm t) (by
    rw [hσ, Category.assoc]
    exact congrArg (_ ≫ ·) (yonedaEquiv_symm_comp _ _).symm), pullback.lift_snd _ _ _, ?_, ?_, ?_⟩ <;>
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, liftHomotopy, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, liftHomotopy, pullback.lift_snd,
        whiskerLeft_snd_assoc, InfinityCat.stdSimplex_δ_comp_yonedaEquiv_symm]

/-- A composite in the pullback of `C` to `B` is one in `C`. -/
theorem IsCompositeOver.comp_fst (s : B ⟶ X) {t : B _⦋2⦌} {a b c : K ⊗ Δ[1] ⟶ pullback q s}
    (h : IsCompositeOver (pullback.snd q s) t a b c) :
    IsCompositeOver q (s.app _ t) (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _)
      (c ≫ pullback.fst _ _) := by
  obtain ⟨σ, hσ, rfl, rfl, rfl⟩ := h
  refine ⟨σ ≫ pullback.fst _ _, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hσ]
    exact congrArg (_ ≫ ·) (yonedaEquiv_symm_comp _ _)
  all_goals rw [Category.assoc]

/-- An edge of the pullback of `C` to `B` is Cartesian when its image in `C` is. -/
theorem isCartesianEdge_pullback_snd (s : B ⟶ X) {e : (pullback q s) _⦋1⦌}
    (he : SSet.IsCartesianEdge q ((pullback.fst q s).app _ e)) :
    SSet.IsCartesianEdge (pullback.snd q s) e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ pullback.fst _ _) (τ ≫ s)
    (congrArg (fun x => (pullback.fst q s).app _ x) hσ)
    ⟨by rw [Category.assoc, pullback.condition, reassoc_of% sq.w]⟩
  refine ⟨⟨⟨pullback.lift l.l τ l.fac_right, pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩⟩⟩
  · rw [Category.assoc, pullback.lift_fst, l.fac_left]
  · rw [Category.assoc, pullback.lift_snd, sq.w]

/-- An edge of the pullback of `C` to `B` is coCartesian when its image in `C` is. -/
theorem isCocartesianEdge_pullback_snd (s : B ⟶ X) {e : (pullback q s) _⦋1⦌}
    (he : IsCocartesianEdge q ((pullback.fst q s).app _ e)) :
    IsCocartesianEdge (pullback.snd q s) e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ pullback.fst _ _) (τ ≫ s)
    (congrArg (fun x => (pullback.fst q s).app _ x) hσ)
    ⟨by rw [Category.assoc, pullback.condition, reassoc_of% sq.w]⟩
  refine ⟨⟨⟨pullback.lift l.l τ l.fac_right, pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩⟩⟩
  · rw [Category.assoc, pullback.lift_fst, l.fac_left]
  · rw [Category.assoc, pullback.lift_snd, sq.w]

/-- The image in `C` of a component of a lifted homotopy. -/
theorem fst_app_component_liftHomotopy (s : B ⟶ X) (e : B _⦋1⦌)
    (ha : a ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (s.app _ e)) (k : K _⦋0⦌) :
    (pullback.fst q s).app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      liftHomotopy q s e a ha)) = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, liftHomotopy, pullback.lift_fst]

variable {ab bc abc : K ⊗ Δ[1] ⟶ C}

/-- The standard simplices are quasicategories. -/
theorem quasicategory_stdSimplex (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (stdSimplex.isoNerve.{u} n).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve.{u} n).inv, by
      rw [← Category.assoc, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

/-- A last homotopy with Cartesian components cancels: over a 3-simplex, `a b` is a composite as
soon as `(a b) c` and `a (b c)` are and agree. -/
theorem IsCompositeOver.cancel_right [InnerFibration q] (t : X _⦋3⦌)
    (hc : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))
    (h₀ : IsCompositeOver q (X.δ 0 t) b c bc) (h₁ : IsCompositeOver q (X.δ 1 t) ab c abc)
    (h₂ : IsCompositeOver q (X.δ 2 t) a bc abc) : IsCompositeOver q (X.δ 3 t) a b ab := by
  have := quasicategory_stdSimplex.{u} 3
  let s : Δ[3] ⟶ X := SSet.yonedaEquiv.symm t
  have : InnerFibration (pullback.snd q s) :=
    ⟨MorphismProperty.pullback_snd (P := innerFibrations) _ _ (mem_innerFibrations q)⟩
  let u : (Δ[3] : SSet.{u}) _⦋3⦌ := SSet.yonedaEquiv (𝟙 _)
  have hu : s.app _ u = t := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hδ (i : Fin 4) : X.δ i t = s.app _ ((Δ[3] : SSet.{u}).δ i u) := by
    rw [δ_naturality_apply, hu]
  have hδδ (i : Fin 3) (j : Fin 4) : X.δ i (X.δ j t) =
      s.app _ ((Δ[3] : SSet.{u}).δ i ((Δ[3] : SSet.{u}).δ j u)) := by
    rw [δ_naturality_apply, hδ]
  have ea := h₂.comp_eq.1
  have eb := h₀.comp_eq.1
  have ec := h₀.comp_eq.2.1
  have ebc := h₀.comp_eq.2.2
  have eab := h₁.comp_eq.1
  have eabc := h₁.comp_eq.2.2
  rw [hδδ] at ea eb ec ebc eab eabc
  rw [hδ] at h₀ h₁ h₂ ⊢
  have key := IsCompositeOver.cancel_right_aux (q := pullback.snd q s) u
    (a := liftHomotopy q s _ a ea) (b := liftHomotopy q s _ b eb)
    (c := liftHomotopy q s _ c ec) (bc := liftHomotopy q s _ bc ebc)
    (ab := liftHomotopy q s _ ab eab) (abc := liftHomotopy q s _ abc eabc)
    (fun k => isCartesianEdge_pullback_snd s (by
      rw [fst_app_component_liftHomotopy]; exact hc k))
    (h₀.liftTo s _ rfl rfl rfl eb ec ebc)
    (h₁.liftTo s _ rfl (δ_comp_δ_apply (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl u) rfl
      eab ec eabc)
    (h₂.liftTo s _ rfl (δ_comp_δ_apply (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) u)
      (δ_comp_δ_apply (i := (1 : Fin 3)) (j := (1 : Fin 3)) le_rfl u) ea ebc eabc)
  have := key.comp_fst
  simpa only [liftHomotopy, pullback.lift_fst] using this

/-- A first homotopy with coCartesian components cancels: over a 3-simplex, `b c` is a composite
as soon as `(a b) c` and `a (b c)` are and agree. -/
theorem IsCompositeOver.cancel_left [InnerFibration q] (t : X _⦋3⦌)
    (ha : ∀ k : K _⦋0⦌,
      IsCocartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    (h₃ : IsCompositeOver q (X.δ 3 t) a b ab) (h₁ : IsCompositeOver q (X.δ 1 t) ab c abc)
    (h₂ : IsCompositeOver q (X.δ 2 t) a bc abc) : IsCompositeOver q (X.δ 0 t) b c bc := by
  have := quasicategory_stdSimplex.{u} 3
  let s : Δ[3] ⟶ X := SSet.yonedaEquiv.symm t
  have : InnerFibration (pullback.snd q s) :=
    ⟨MorphismProperty.pullback_snd (P := innerFibrations) _ _ (mem_innerFibrations q)⟩
  let u : (Δ[3] : SSet.{u}) _⦋3⦌ := SSet.yonedaEquiv (𝟙 _)
  have hu : s.app _ u = t := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hδ (i : Fin 4) : X.δ i t = s.app _ ((Δ[3] : SSet.{u}).δ i u) := by
    rw [δ_naturality_apply, hu]
  have hδδ (i : Fin 3) (j : Fin 4) : X.δ i (X.δ j t) =
      s.app _ ((Δ[3] : SSet.{u}).δ i ((Δ[3] : SSet.{u}).δ j u)) := by
    rw [δ_naturality_apply, hδ]
  have ea := h₃.comp_eq.1
  have eb := h₃.comp_eq.2.1
  have eab := h₃.comp_eq.2.2
  have ec := h₁.comp_eq.2.1
  have eabc := h₁.comp_eq.2.2
  have ebc := h₂.comp_eq.2.1
  rw [hδδ] at ea eb ec ebc eab eabc
  rw [hδ] at h₃ h₁ h₂ ⊢
  have key := IsCompositeOver.cancel_left_aux (q := pullback.snd q s) u
    (a := liftHomotopy q s _ a ea) (b := liftHomotopy q s _ b eb)
    (c := liftHomotopy q s _ c ec) (bc := liftHomotopy q s _ bc ebc)
    (ab := liftHomotopy q s _ ab eab) (abc := liftHomotopy q s _ abc eabc)
    (fun k => isCocartesianEdge_pullback_snd s (by
      rw [fst_app_component_liftHomotopy]; exact ha k))
    (h₃.liftTo s _ rfl rfl rfl ea eb eab)
    (h₁.liftTo s _ (δ_comp_δ_apply (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) u).symm rfl rfl
      eab ec eabc)
    (h₂.liftTo s _ (δ_comp_δ_apply (i := (2 : Fin 3)) (j := (2 : Fin 3)) le_rfl u).symm rfl
      (δ_comp_δ_apply (i := (1 : Fin 3)) (j := (1 : Fin 3)) le_rfl u) ea ebc eabc)
  have := key.comp_fst
  simpa only [liftHomotopy, pullback.lift_fst] using this

end BaseChange

section Ends

variable {C X K : SSet.{u}} {q : C ⟶ X}

/-- The start of a cylinder as a face. -/
theorem ι₀_eq {K : SSet.{u}} : (ι₀ : K ⟶ K ⊗ Δ[1]) =
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ K ◁ stdSimplex.δ 1 := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext ⟨⟨d⟩⟩ p i
  rfl

/-- The end of a cylinder as a face. -/
theorem ι₁_eq {K : SSet.{u}} : (ι₁ : K ⟶ K ⊗ Δ[1]) =
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ K ◁ stdSimplex.δ 0 := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext ⟨⟨d⟩⟩ p i
  rfl

/-- A composite starts where its first homotopy does. -/
theorem IsCompositeOver.ι₀_comp {t : X _⦋2⦌} {a b c : K ⊗ Δ[1] ⟶ C}
    (h : IsCompositeOver q t a b c) : ι₀ ≫ c = ι₀ ≫ a := by
  obtain ⟨σ, -, rfl, rfl, rfl⟩ := h
  rw [ι₀_eq, Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    show stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.{u}.δ (2 : Fin 3) = _ from
      CosimplicialObject.δ_comp_δ stdSimplex (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl]
  rfl

/-- A composite ends where its second homotopy does. -/
theorem IsCompositeOver.ι₁_comp {t : X _⦋2⦌} {a b c : K ⊗ Δ[1] ⟶ C}
    (h : IsCompositeOver q t a b c) : ι₁ ≫ c = ι₁ ≫ b := by
  obtain ⟨σ, -, rfl, rfl, rfl⟩ := h
  rw [ι₁_eq, Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    show stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.{u}.δ (1 : Fin 3) = _ from
      CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl]
  rfl

/-- The second homotopy of a composite starts where the first one ends. -/
theorem IsCompositeOver.ι₁_eq_ι₀ {t : X _⦋2⦌} {a b c : K ⊗ Δ[1] ⟶ C}
    (h : IsCompositeOver q t a b c) : ι₁ ≫ a = ι₀ ≫ b := by
  obtain ⟨σ, -, rfl, rfl, rfl⟩ := h
  rw [ι₀_eq, ι₁_eq, Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc,
    show stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.{u}.δ (2 : Fin 3) = _ from
      CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)]
  rfl

end Ends

section Degenerate

variable {C X K : SSet.{u}} {q : C ⟶ X}

/-- A degeneracy of the simplex of maps of a prism is the simplex of the degenerate prism. -/
theorem σ_yonedaEquiv_curry {Y : SSet.{u}} {n : ℕ} (i : Fin (n + 1)) (f : K ⊗ Δ[n] ⟶ Y) :
    ((ihom K).obj Y).σ i (SSet.yonedaEquiv (MonoidalClosed.curry f)) =
      SSet.yonedaEquiv (MonoidalClosed.curry (K ◁ stdSimplex.σ i ≫ f)) := by
  rw [MonoidalClosed.curry_natural_left, ← Equiv.symm_apply_eq,
    ← stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]

/-- A degeneracy of a constant family is the constant family of the degeneracy. -/
theorem σ_constFamily {n : ℕ} (i : Fin (n + 1)) (s : X _⦋n⦌) :
    ((ihom K).obj X).σ i (constFamily K s) = constFamily K (X.σ i s) := by
  rw [constFamily, σ_yonedaEquiv_curry, whiskerLeft_snd_assoc, stdSimplex.σ_comp_yonedaEquiv_symm]
  rfl

/-- The constant homotopy at the start of `a`, followed by `a`, is `a`. -/
theorem isCompositeOver_const_left {f : X _⦋1⦌} {a : K ⊗ Δ[1] ⟶ C}
    (ha : a ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm f) :
    IsCompositeOver q (X.σ 0 f) (fst _ _ ≫ ι₀ ≫ a) a a := by
  rw [isCompositeOver_iff]
  refine ⟨((ihom K).obj C).σ 0 (SSet.yonedaEquiv (MonoidalClosed.curry a)), ?_, ?_,
    δ_comp_σ_self_apply 0 _, δ_comp_σ_succ_apply 0 _⟩
  · rw [σ_naturality_apply, InfinityCat.ihom_map_yonedaEquiv_curry, ha]
    exact σ_constFamily 0 f
  · refine (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _).trans ?_
    rw [InfinityCat.δ_yonedaEquiv_curry, σ_yonedaEquiv_curry,
      InfinityCat.whiskerLeft_δ_eq_fst_ι 1 0 (by decide), Category.assoc, whiskerLeft_fst_assoc]
    rfl

/-- The homotopy `a`, followed by the constant one at its end, is `a`. -/
theorem isCompositeOver_const_right {f : X _⦋1⦌} {a : K ⊗ Δ[1] ⟶ C}
    (ha : a ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm f) :
    IsCompositeOver q (X.σ 1 f) a (fst _ _ ≫ ι₁ ≫ a) a := by
  rw [isCompositeOver_iff]
  refine ⟨((ihom K).obj C).σ 1 (SSet.yonedaEquiv (MonoidalClosed.curry a)), ?_,
    δ_comp_σ_succ_apply 1 _, ?_, δ_comp_σ_self_apply 1 _⟩
  · rw [σ_naturality_apply, InfinityCat.ihom_map_yonedaEquiv_curry, ha]
    exact σ_constFamily 1 f
  · refine (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) (by decide) _).trans ?_
    rw [InfinityCat.δ_yonedaEquiv_curry, σ_yonedaEquiv_curry,
      InfinityCat.whiskerLeft_δ_eq_fst_ι 0 1 (by decide), Category.assoc, whiskerLeft_fst_assoc]
    rfl

/-- The face of a degenerate 2-simplex opposite to its last vertex. -/
theorem δ_two_σ_zero (e : X _⦋1⦌) : X.δ 2 (X.σ 0 e) = X.σ 0 (X.δ 1 e) :=
  δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) e

/-- The face of a degenerate 2-simplex opposite to its first vertex. -/
theorem δ_zero_σ_one (e : X _⦋1⦌) : X.δ 0 (X.σ 1 e) = X.σ 0 (X.δ 0 e) :=
  δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) (by decide) e

/-- A face of a degenerate 2-simplex is the edge itself. -/
theorem δ_zero_σ_zero (e : X _⦋1⦌) : X.δ 0 (X.σ 0 e) = e := δ_comp_σ_self_apply 0 e

/-- A face of a degenerate 2-simplex is the edge itself. -/
theorem δ_one_σ_zero (e : X _⦋1⦌) : X.δ 1 (X.σ 0 e) = e := δ_comp_σ_succ_apply 0 e

/-- A face of a degenerate 2-simplex is the edge itself. -/
theorem δ_one_σ_one (e : X _⦋1⦌) : X.δ 1 (X.σ 1 e) = e := δ_comp_σ_self_apply 1 e

/-- A face of a degenerate 2-simplex is the edge itself. -/
theorem δ_two_σ_one (e : X _⦋1⦌) : X.δ 2 (X.σ 1 e) = e := δ_comp_σ_succ_apply 1 e

/-- The faces of the first degeneracy of a 2-simplex. -/
theorem δ_σ_zero (t : X _⦋2⦌) : X.δ 0 (X.σ 0 t) = t ∧ X.δ 1 (X.σ 0 t) = t ∧
    X.δ 2 (X.σ 0 t) = X.σ 0 (X.δ 1 t) ∧ X.δ 3 (X.σ 0 t) = X.σ 0 (X.δ 2 t) :=
  ⟨δ_comp_σ_self_apply 0 t, δ_comp_σ_succ_apply 0 t,
    δ_comp_σ_of_gt_apply (n := 1) (i := 1) (j := 0) (by decide) t,
    δ_comp_σ_of_gt_apply (n := 1) (i := 2) (j := 0) (by decide) t⟩

/-- The faces of the second degeneracy of a 2-simplex. -/
theorem δ_σ_one (t : X _⦋2⦌) : X.δ 0 (X.σ 1 t) = X.σ 0 (X.δ 0 t) ∧ X.δ 1 (X.σ 1 t) = t ∧
    X.δ 2 (X.σ 1 t) = t ∧ X.δ 3 (X.σ 1 t) = X.σ 1 (X.δ 2 t) :=
  ⟨δ_comp_σ_of_le_apply (n := 1) (i := 0) (j := 0) (by decide) t, δ_comp_σ_self_apply 1 t,
    δ_comp_σ_succ_apply 1 t, δ_comp_σ_of_gt_apply (n := 1) (i := 2) (j := 1) (by decide) t⟩

/-- The faces of the third degeneracy of a 2-simplex. -/
theorem δ_σ_two (t : X _⦋2⦌) : X.δ 0 (X.σ 2 t) = X.σ 1 (X.δ 0 t) ∧
    X.δ 1 (X.σ 2 t) = X.σ 1 (X.δ 1 t) ∧ X.δ 2 (X.σ 2 t) = t ∧ X.δ 3 (X.σ 2 t) = t :=
  ⟨δ_comp_σ_of_le_apply (n := 1) (i := 0) (j := 1) (by decide) t,
    δ_comp_σ_of_le_apply (n := 1) (i := 1) (j := 1) (by decide) t,
    δ_comp_σ_self_apply 2 t, δ_comp_σ_succ_apply 2 t⟩

variable [InnerFibration q] {a b c ab bc abc : K ⊗ Δ[1] ⟶ C}

/-- Associativity when the first homotopy lies over a vertex. -/
theorem IsCompositeOver.assoc₀ (t : X _⦋2⦌) (h₃ : IsCompositeOver q (X.σ 0 (X.δ 2 t)) a b ab)
    (h₀ : IsCompositeOver q t b c bc) :
    IsCompositeOver q t ab c abc ↔ IsCompositeOver q (X.σ 0 (X.δ 1 t)) a bc abc := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := δ_σ_zero t
  rw [← e₃] at h₃
  constructor
  · intro h
    rw [← e₂]
    exact IsCompositeOver.assoc' _ h₃ (by rwa [e₀]) (by rwa [e₁])
  · intro h
    rw [← e₂] at h
    exact e₁ ▸ IsCompositeOver.assoc _ h₃ (by rwa [e₀]) h

/-- Associativity over an edge, when the first two homotopies lie over its source. -/
theorem IsCompositeOver.assoc_edge {f : X _⦋1⦌} {x : X _⦋0⦌} (hx : X.δ 1 f = x)
    (h₃ : IsCompositeOver q (X.σ 0 (X.σ 0 x)) a b ab)
    (h₀ : IsCompositeOver q (X.σ 0 f) b c bc) :
    IsCompositeOver q (X.σ 0 f) ab c abc ↔ IsCompositeOver q (X.σ 0 f) a bc abc := by
  rw [← hx, ← δ_two_σ_zero] at h₃
  have := IsCompositeOver.assoc₀ (abc := abc) (X.σ 0 f) h₃ h₀
  rwa [δ_one_σ_zero] at this

/-- Associativity when the second homotopy lies over a vertex. -/
theorem IsCompositeOver.assoc₁ (t : X _⦋2⦌) (h₃ : IsCompositeOver q (X.σ 1 (X.δ 2 t)) a b ab)
    (h₀ : IsCompositeOver q (X.σ 0 (X.δ 0 t)) b c bc) :
    IsCompositeOver q t ab c abc ↔ IsCompositeOver q t a bc abc := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := δ_σ_one t
  rw [← e₃] at h₃
  rw [← e₀] at h₀
  constructor
  · intro h
    exact e₂ ▸ IsCompositeOver.assoc' _ h₃ h₀ (by rwa [e₁])
  · intro h
    exact e₁ ▸ IsCompositeOver.assoc _ h₃ h₀ (by rwa [e₂])

/-- Associativity when the third homotopy lies over a vertex. -/
theorem IsCompositeOver.assoc₂ (t : X _⦋2⦌) (h₃ : IsCompositeOver q t a b ab)
    (h₀ : IsCompositeOver q (X.σ 1 (X.δ 0 t)) b c bc) :
    IsCompositeOver q (X.σ 1 (X.δ 1 t)) ab c abc ↔ IsCompositeOver q t a bc abc := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := δ_σ_two t
  rw [← e₀] at h₀
  constructor
  · intro h
    rw [← e₁] at h
    exact e₂ ▸ IsCompositeOver.assoc' _ (by rwa [e₃]) h₀ h
  · intro h
    rw [← e₁]
    exact IsCompositeOver.assoc _ (by rwa [e₃]) h₀ (by rwa [e₂])

/-- Cancelling a last homotopy with Cartesian components, when the first lies over a vertex. -/
theorem IsCompositeOver.cancel_right₀ (t : X _⦋2⦌)
    (hc : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))
    (h₀ : IsCompositeOver q t b c bc) (h₁ : IsCompositeOver q t ab c abc)
    (h₂ : IsCompositeOver q (X.σ 0 (X.δ 1 t)) a bc abc) :
    IsCompositeOver q (X.σ 0 (X.δ 2 t)) a b ab := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := δ_σ_zero t
  rw [← e₃]
  rw [← e₂] at h₂
  exact IsCompositeOver.cancel_right _ hc (by rwa [e₀]) (by rwa [e₁]) h₂

/-- Cancelling a first homotopy with coCartesian components, when the last lies over a vertex. -/
theorem IsCompositeOver.cancel_left₂ (t : X _⦋2⦌)
    (ha : ∀ k : K _⦋0⦌,
      IsCocartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    (h₃ : IsCompositeOver q t a b ab) (h₁ : IsCompositeOver q (X.σ 1 (X.δ 1 t)) ab c abc)
    (h₂ : IsCompositeOver q t a bc abc) : IsCompositeOver q (X.σ 1 (X.δ 0 t)) b c bc := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := δ_σ_two t
  rw [← e₀]
  rw [← e₁] at h₁
  exact IsCompositeOver.cancel_left _ ha (by rwa [e₃]) h₁ (by rwa [e₂])

end Degenerate

section Factor

variable {C X K : SSet.{u}} {q : C ⟶ X} {a b c e : K ⊗ Δ[1] ⟶ C}

/-- A homotopy factors through one with Cartesian components and the same end, over a
quasicategory. -/
theorem exists_isCompositeOver_right_aux [Quasicategory X] [InnerFibration q] (t : X _⦋2⦌)
    (hc : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))
    (hce : ι₁ ≫ e = ι₁ ≫ c) (hcq : c ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.δ 0 t))
    (heq : e ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.δ 1 t)) :
    ∃ b : K ⊗ Δ[1] ⟶ C, IsCompositeOver q t b c e := by
  obtain ⟨s, hs₀, hs₁, hs⟩ := InfinityCat.IsCartesianEdge.exists_two_simplex
    (isCartesianEdge_curry hc)
    (SSet.yonedaEquiv (MonoidalClosed.curry e)) (by
      rw [InfinityCat.δ_yonedaEquiv_curry, InfinityCat.δ_yonedaEquiv_curry,
        InfinityCat.whiskerLeft_δ_eq_fst_ι 0 1 (by decide), Category.assoc, Category.assoc]
      exact congrArg (fun φ => SSet.yonedaEquiv (MonoidalClosed.curry (fst K Δ[0] ≫ φ))) hce)
    (constFamily K t)
    (by rw [δ_constFamily, InfinityCat.ihom_map_yonedaEquiv_curry, hcq]; rfl)
    (by rw [δ_constFamily, InfinityCat.ihom_map_yonedaEquiv_curry, heq]; rfl)
  refine ⟨MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((ihom K).obj C).δ 2 s)), ?_⟩
  rw [isCompositeOver_iff]
  exact ⟨s, hs, by rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply], hs₀, hs₁⟩

/-- The end of a cylinder lies over the last vertex of an edge. -/
theorem ι₁_snd_yonedaEquiv_symm (e : X _⦋1⦌) :
    (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm e = SSet.const (X.δ 0 e) := by
  rw [ι₁_eq, Category.assoc, whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    lift_snd_assoc, yonedaEquiv_symm_zero, comp_const]

/-- The start of a cylinder lies over the first vertex of an edge. -/
theorem ι₀_snd_yonedaEquiv_symm (e : X _⦋1⦌) :
    (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm e = SSet.const (X.δ 1 e) := by
  rw [ι₀_eq, Category.assoc, whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    lift_snd_assoc, yonedaEquiv_symm_zero, comp_const]

/-- A homotopy factors through one with Cartesian components and the same end. -/
theorem exists_isCompositeOver_right [InnerFibration q] (t : X _⦋2⦌)
    (hc : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))
    (hce : ι₁ ≫ e = ι₁ ≫ c) (hcq : c ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.δ 0 t))
    (heq : e ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.δ 1 t)) :
    ∃ b : K ⊗ Δ[1] ⟶ C, IsCompositeOver q t b c e := by
  have := quasicategory_stdSimplex.{u} 2
  let s : Δ[2] ⟶ X := SSet.yonedaEquiv.symm t
  have : InnerFibration (pullback.snd q s) :=
    ⟨MorphismProperty.pullback_snd (P := innerFibrations) _ _ (mem_innerFibrations q)⟩
  let u : (Δ[2] : SSet.{u}) _⦋2⦌ := SSet.yonedaEquiv (𝟙 _)
  have hu : s.app _ u = t := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hδ (i : Fin 3) : X.δ i t = s.app _ ((Δ[2] : SSet.{u}).δ i u) := by
    rw [δ_naturality_apply, hu]
  rw [hδ] at hcq heq
  obtain ⟨b, hb⟩ := exists_isCompositeOver_right_aux (q := pullback.snd q s) u
    (c := liftHomotopy q s _ c hcq) (e := liftHomotopy q s _ e heq)
    (fun k => isCartesianEdge_pullback_snd s (by
      rw [fst_app_component_liftHomotopy]; exact hc k))
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, liftHomotopy, liftHomotopy, pullback.lift_fst,
          pullback.lift_fst, hce]
      · rw [Category.assoc, Category.assoc, liftHomotopy, liftHomotopy, pullback.lift_snd,
          pullback.lift_snd, ι₁_snd_yonedaEquiv_symm, ι₁_snd_yonedaEquiv_symm]
        exact congrArg SSet.const (δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl u))
    (by rw [liftHomotopy, pullback.lift_snd]) (by rw [liftHomotopy, pullback.lift_snd])
  have := hb.comp_fst
  rw [hu] at this
  refine ⟨b ≫ pullback.fst _ _, ?_⟩
  simpa only [liftHomotopy, pullback.lift_fst] using this

/-- The components of the restriction of a homotopy. -/
theorem component_whiskerRight {K' : SSet.{u}} (P : K' ⟶ K) (H : K ⊗ Δ[1] ⟶ C) (k : K' _⦋0⦌) :
    lift (SSet.const k) (𝟙 Δ[1]) ≫ P ▷ Δ[1] ≫ H = lift (SSet.const (P.app _ k)) (𝟙 Δ[1]) ≫ H := by
  rw [lift_whiskerRight_assoc, const_comp]

variable [InnerFibration q] {x : X _⦋0⦌}

/-- Two homotopies over the same vertex whose composites with a homotopy with Cartesian components
agree have the same class. -/
theorem isCompositeOver_of_comp_eq {f : X _⦋1⦌} (hx : X.δ 1 f = x)
    {w w' F u u' v : K ⊗ Δ[1] ⟶ C}
    (hF : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ F)))
    (h : IsCompositeOver q (X.σ 0 f) w F u) (h' : IsCompositeOver q (X.σ 0 f) w' F u')
    (huu' : IsCompositeOver q (X.σ 0 f) v u' u) :
    IsCompositeOver q (X.σ 0 (X.σ 0 x)) v w' w := by
  rw [← hx, ← δ_two_σ_zero]
  exact IsCompositeOver.cancel_right₀ (X.σ 0 f) hF h' h (by rwa [δ_one_σ_zero])

/-- A composite with `F`, then `G`, is one with the composite of `F` and `G`. -/
theorem exists_isCompositeOver_of_comp {t : X _⦋2⦌} {w F G e k : K ⊗ Δ[1] ⟶ C}
    (he : IsCompositeOver q t F G e) (hk : IsCompositeOver q (X.σ 0 (X.δ 1 t)) w e k) :
    ∃ u, IsCompositeOver q (X.σ 0 (X.δ 2 t)) w F u ∧ IsCompositeOver q t u G k := by
  have e₁ := hk.comp_eq.1
  rw [δ_two_σ_zero] at e₁
  obtain ⟨u, hu⟩ := exists_isCompositeOver (q := q) (X.σ 0 (X.δ 2 t))
    (hk.ι₁_eq_ι₀.trans he.ι₀_comp)
    (by
      rw [e₁, δ_two_σ_zero]
      exact congrArg (fun v => _ ≫ SSet.yonedaEquiv.symm (X.σ 0 v))
        (δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl t).symm)
    (by rw [he.comp_eq.1, δ_zero_σ_zero])
  exact ⟨u, hu, (IsCompositeOver.assoc₀ t hu he).2 hk⟩

/-- A homotopy over a vertex is determined by its composite with a composite of two homotopies with
Cartesian components. -/
theorem isCompositeOver_of_comp_comp_eq {t : X _⦋2⦌} (hx : X.δ 1 (X.δ 2 t) = x)
    {w w' F G e e' k : K ⊗ Δ[1] ⟶ C}
    (hF : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ F)))
    (hG : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)))
    (he : IsCompositeOver q t F G e) (he' : IsCompositeOver q t F G e')
    (hk : IsCompositeOver q (X.σ 0 (X.δ 1 t)) w e k)
    (hk' : IsCompositeOver q (X.σ 0 (X.δ 1 t)) w' e' k) :
    IsCompositeOver q (X.σ 0 (X.σ 0 x)) (fst _ _ ≫ ι₀ ≫ w) w' w := by
  obtain ⟨u, hu, huG⟩ := exists_isCompositeOver_of_comp he hk
  obtain ⟨u', hu', huG'⟩ := exists_isCompositeOver_of_comp he' hk'
  have hc := isCompositeOver_const_left (q := q) (a := k) (f := X.δ 1 t) (by
    rw [hk.comp_eq.2.2, δ_one_σ_zero])
  rw [hk.ι₀_comp] at hc
  exact isCompositeOver_of_comp_eq hx hF hu hu'
    (IsCompositeOver.cancel_right₀ t hG huG' huG hc)

end Factor

end ComplementaryLemmas
