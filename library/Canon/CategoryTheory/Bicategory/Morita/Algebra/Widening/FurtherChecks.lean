import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.DirectSum.Module

universe w u₁ u₃

namespace CategoryTheory.LinearProfunctor

open MonoidalCategory Limits Opposite TensorProduct

section Presentation

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
  {D : Type w} [Category.{w} D] [Preadditive D] [Linear k D] [DecidableEq D]
  {E : Type u₃} [Category.{w} E] [Preadditive E] [Linear k E]
  (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E)

/-- The composite `(Q ∘ P)(e, c)` is presented as a quotient: the map
`π : ⨁_d P(d, c) ⊗ Q(e, d) → ∫^d P(d, c) ⊗ Q(e, d)` given by the coend's inclusions is onto,
and its kernel is spanned by `(p·f) ⊗ q - p ⊗ (f·q)` for `f : d ⟶ d'`, `p ∈ P(d', c)`,
`q ∈ Q(e, d)`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
See more: Gunningham–Jordan–Safronov, The finiteness conjecture for skein modules, Definition 1.4.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem comp_quotient_presentation (e : E) (c : C) :
    let π := DirectSum.toModule k D _ fun d =>
      (coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d).hom
    Function.Surjective π ∧ LinearMap.ker π = Submodule.span k {x | ∃ (d d' : D) (f : d ⟶ d')
      (p : (P.functor.obj (op d')).obj c) (q : (Q.functor.obj (op e)).obj d),
      x = DirectSum.lof k D _ d (((P.functor.map f.op).app c).hom p ⊗ₜ q) -
        DirectSum.lof k D _ d' (p ⊗ₜ ((Q.functor.obj (op e)).map f).hom q)} := by
  intro π
  have gen : ∀ F : Dᵒᵖ ⥤ D ⥤ ModuleCat.{w} k,
      Function.Surjective (DirectSum.toModule k D _ fun d => (coend.ι F d).hom) ∧
      ∀ R : Submodule k (DirectSum D fun d => ((F.obj (op d)).obj d : Type w)),
        (∀ ⦃i j : D⦄ (f : i ⟶ j) (y : (F.obj (op j)).obj i),
          DirectSum.lof k D (fun d => ((F.obj (op d)).obj d : Type w)) i
              (((F.map f.op).app i).hom y) -
            DirectSum.lof k D (fun d => ((F.obj (op d)).obj d : Type w)) j
              (((F.obj (op j)).map f).hom y) ∈ R) →
        LinearMap.ker (DirectSum.toModule k D _ fun d => (coend.ι F d).hom) ≤ R := by
    intro F
    let ρ := DirectSum.toModule k D _ fun d => (coend.ι F d).hom
    have hι : ∀ (d : D) (y : (F.obj (op d)).obj d),
        ρ (DirectSum.lof k D _ d y) = (coend.ι F d).hom y := fun d y =>
      DirectSum.toModule_lof (R := k) (φ := fun d => (coend.ι F d).hom) d y
    refine ⟨?_, ?_⟩
    ·
      let g : coend F ⟶ ModuleCat.of k (↑(coend F) ⧸ LinearMap.range ρ) :=
        ModuleCat.ofHom (LinearMap.range ρ).mkQ
      have hg : g = 0 := coend.hom_ext fun d => by
        ext y
        change (LinearMap.range ρ).mkQ ((coend.ι F d).hom y) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨DirectSum.lof k D _ d y, hι d y⟩
      intro z
      have hz := congrArg (fun φ => φ.hom z) hg
      change (LinearMap.range ρ).mkQ z = 0 at hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      exact hz
    ·
      intro R hR
      let g : ∀ d : D, (F.obj (op d)).obj d ⟶
          ModuleCat.of k ((DirectSum D fun d => ((F.obj (op d)).obj d : Type w)) ⧸ R) :=
        fun d => ModuleCat.ofHom
          (R.mkQ ∘ₗ DirectSum.lof k D (fun d => ((F.obj (op d)).obj d : Type w)) d)
      have hg : ∀ ⦃i j : D⦄ (f : i ⟶ j),
          (F.map f.op).app i ≫ g i = (F.obj (op j)).map f ≫ g j := fun i j f => by
        ext y
        change R.mkQ (DirectSum.lof k D _ i (((F.map f.op).app i).hom y)) =
          R.mkQ (DirectSum.lof k D _ j (((F.obj (op j)).map f).hom y))
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact hR f y
      let φ := coend.desc g hg
      have hφ : φ.hom ∘ₗ ρ = R.mkQ := DirectSum.linearMap_ext k fun d => by
        ext y
        change φ.hom (ρ (DirectSum.lof k D _ d y)) = R.mkQ (DirectSum.lof k D _ d y)
        rw [hι]
        exact congrArg (fun ψ => ψ.hom y) (coend.ι_desc g hg d)
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have := congrArg (fun ψ => ψ x) hφ
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply] at this
      exact (Submodule.Quotient.mk_eq_zero R).1
        (this.symm.trans ((congrArg φ.hom hx).trans (map_zero _)))
  have hι : ∀ (d : D) (y : (((P.compIntegrand Q).obj (op e)).obj c |>.obj (op d)).obj d),
      π (DirectSum.lof k D _ d y) =
        (coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d).hom y := fun d y =>
    DirectSum.toModule_lof (R := k)
      (φ := fun d => (coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d).hom) d y
  refine ⟨(gen (((P.compIntegrand Q).obj (op e)).obj c)).1,
    le_antisymm ((gen (((P.compIntegrand Q).obj (op e)).obj c)).2 _ ?_) ?_⟩
  ·
    intro i j f y
    let F := ((P.compIntegrand Q).obj (op e)).obj c
    let L := DirectSum.lof k D (fun d => ((F.obj (op d)).obj d : Type w)) i ∘ₗ
        ((F.map f.op).app i).hom -
      DirectSum.lof k D (fun d => ((F.obj (op d)).obj d : Type w)) j ∘ₗ
        ((F.obj (op j)).map f).hom
    show y ∈ (Submodule.span k _).comap L
    refine TensorProduct.induction_on (R := k) (M := (P.functor.obj (op j)).obj c)
      (N := (Q.functor.obj (op e)).obj i) y (Submodule.zero_mem _) ?_
      (fun _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
    intro p q
    show L (p ⊗ₜ q) ∈ Submodule.span k _
    exact Submodule.subset_span ⟨i, j, f, p, q, rfl⟩
  ·
    rw [Submodule.span_le]
    rintro x ⟨d, d', f, p, q, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact (map_sub π _ _).trans (sub_eq_zero.mpr ((hι d _).trans
      ((congrArg (fun ψ => ψ.hom (p ⊗ₜ q))
        (coend.condition (((P.compIntegrand Q).obj (op e)).obj c) f)).trans (hι d' _).symm)))

end Presentation

section Swap

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
  {D : Type w} [Category.{w} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{w} E] [Preadditive E] [Linear k E]

/-- The cowedge of the composite read with the factors swapped: the inclusions of the coend
`∫^d P(d, c) ⊗ Q(e, d)`, precomposed with the braiding `Q(e, d) ⊗ P(d, c) ≅ P(d, c) ⊗ Q(e, d)`,
equalise `q ⊗ p·f` and `f·q ⊗ p` for `f : d ⟶ d'`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
See more: Gunningham–Jordan–Safronov, The finiteness conjecture for skein modules, Definition 1.4.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem comp_swap_cowedge (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) (e : E) (c : C)
    {d d' : D} (f : d ⟶ d') :
    (Q.functor.obj (op e)).obj d ◁ (P.functor.map f.op).app c ≫ (β_ _ _).hom ≫
        coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d =
      (Q.functor.obj (op e)).map f ▷ _ ≫ (β_ _ _).hom ≫
        coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d' := by
  have key : ∀ {A A' B B' Z : ModuleCat.{w} k} (a : A' ⟶ A) (b : B ⟶ B') (i : A ⊗ B ⟶ Z)
      (i' : A' ⊗ B' ⟶ Z), a ▷ B ≫ i = A' ◁ b ≫ i' →
        B ◁ a ≫ (β_ B A).hom ≫ i = b ▷ A' ≫ (β_ B' A').hom ≫ i' := by
    intro A A' B B' Z a b i i' h
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc, h]
  exact key ((P.functor.map f.op).app c) ((Q.functor.obj (op e)).map f)
    (coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d)
    (coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d')
    (coend.condition (((P.compIntegrand Q).obj (op e)).obj c) f)

end Swap

end CategoryTheory.LinearProfunctor
