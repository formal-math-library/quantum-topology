import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.AugmentationEdges
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.InvertibleSquares
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.PullbackComponents

/-!
# The map `B ⟶ B ⊕ M` of a derivation of an ordinary algebra

A derivation `D : A → M` of an ordinary algebra gives a map `a ↦ (a, D a)` from `A` to `A ⊕ M` over
`A`.  In a square that it forms with the zero section the maps to `A` take their values, on `π₀`, in
the kernel of `D`, so they are not onto if `D` is not zero.

## Main definitions and results

* `ComplementaryLemmas.DeformationTheory.derivationTriangle`: the triangle `A ⟶ A ⊕ M ⟶ A`.
* `ComplementaryLemmas.DeformationTheory.eq_zero_of_surjective_piZeroMap`: squares with the zero section.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet InfinityCat DerivedGeometry DerivationShape

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

section

variable {X : SSet.{u + 1}} {F : X ⟶ nerve (Type u)} {B : X _⦋0⦌}

/-- If the lower and the right edge of a square are sections of one map, then they agree where the
left edge is onto. -/
theorem map_eq_of_surjective_left {p C : X _⦋0⦌} {l t : Edge p B} {γ s : Edge B C} {a : Edge C B}
    {d : Edge p C} (h₁ : l.CompStruct s d) (h₂ : t.CompStruct γ d)
    (h₃ : s.CompStruct a (Edge.id B)) (h₄ : γ.CompStruct a (Edge.id B))
    (h : Function.Surjective (nerve.homEquiv (l.map F))) : γ.map F = s.map F := by
  have e₁ := nerve.homEquiv_comp (h₁.map F)
  have e₂ := nerve.homEquiv_comp (h₂.map F)
  have e₃ := nerve.homEquiv_comp (h₃.map F)
  have e₄ := nerve.homEquiv_comp (h₄.map F)
  have e₅ : nerve.homEquiv ((Edge.id B).map F) = 𝟙 _ :=
    (congrArg nerve.homEquiv (Edge.map_id B F)).trans (nerve.homEquiv_id _)
  have hl : Epi (nerve.homEquiv (l.map F)) := (epi_iff_surjective _).2 h
  have e : nerve.homEquiv (l.map F) = nerve.homEquiv (t.map F) := by
    rw [← Category.comp_id (nerve.homEquiv (l.map F)), ← e₅, ← e₃, reassoc_of% e₁, ← e₂,
      Category.assoc, e₄, e₅, Category.comp_id]
  refine nerve.homEquiv.injective ((cancel_epi (nerve.homEquiv (l.map F))).1 ?_)
  rw [e₁, ← e₂, e]

/-- The same for a square and two triangles. -/
theorem app_eq_of_surjective_left {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} {σ τ : X _⦋2⦌}
    (hσ : z.app _ (unitSquareEdge 1 0 1 1 le_rfl (by decide)).edge = X.δ 2 σ)
    (hτ : z.app _ (unitSquareEdge 0 1 1 1 (by decide) le_rfl).edge = X.δ 2 τ)
    (h₀ : X.δ 0 σ = X.δ 0 τ) (hσ₁ : X.δ 1 σ = X.σ 0 B) (hτ₁ : X.δ 1 τ = X.σ 0 B)
    (h : ∀ l : Edge (z.app _ (unitSquareVertex 0 0)) B,
      l.edge = z.app _ (unitSquareEdge 0 0 0 1 le_rfl (by decide)).edge →
        Function.Surjective (nerve.homEquiv (l.map F))) :
    F.app _ (X.δ 2 σ) = F.app _ (X.δ 2 τ) := by
  have src : ∀ {τ : X _⦋2⦌}, X.δ 1 τ = X.σ 0 B → X.δ 1 (X.δ 2 τ) = B := fun {τ} h =>
    (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl τ).trans
      ((congrArg _ h).trans (SSet.δ_comp_σ_succ_apply (i := 0) B))
  let γ : Edge B (z.app _ (unitSquareVertex 1 1)) := Edge.mk (X.δ 2 σ) (src hσ₁)
    (hσ ▸ ((unitSquareEdge 1 0 1 1 le_rfl (by decide)).map z).tgt_eq)
  let s : Edge B (z.app _ (unitSquareVertex 1 1)) := Edge.mk (X.δ 2 τ) (src hτ₁)
    (hτ ▸ ((unitSquareEdge 0 1 1 1 (by decide) le_rfl).map z).tgt_eq)
  let a : Edge (z.app _ (unitSquareVertex 1 1)) B := Edge.mk (X.δ 0 σ)
    ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm.trans γ.tgt_eq)
    ((SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ).symm.trans
      ((congrArg _ hσ₁).trans (SSet.δ_comp_σ_self_apply (i := 0) B)))
  let l : Edge (z.app _ (unitSquareVertex 0 0)) B :=
    Edge.mk (z.app _ (unitSquareEdge 0 0 0 1 le_rfl (by decide)).edge)
      ((unitSquareEdge 0 0 0 1 le_rfl (by decide)).map z).src_eq
      (((unitSquareEdge 0 0 0 1 le_rfl (by decide)).map z).tgt_eq.trans
        (((unitSquareEdge 0 1 1 1 (by decide) le_rfl).map z).src_eq.symm.trans
          ((congrArg _ hτ).trans (src hτ₁))))
  let t : Edge (z.app _ (unitSquareVertex 0 0)) B :=
    Edge.mk (z.app _ (unitSquareEdge 0 0 1 0 (by decide) le_rfl).edge)
      ((unitSquareEdge 0 0 1 0 (by decide) le_rfl).map z).src_eq
      (((unitSquareEdge 0 0 1 0 (by decide) le_rfl).map z).tgt_eq.trans
        (((unitSquareEdge 1 0 1 1 le_rfl (by decide)).map z).src_eq.symm.trans
          ((congrArg _ hσ).trans (src hσ₁))))
  let h₁ := (unitSquareTriangle 0 1).map z
  let h₂ := (unitSquareTriangle 1 0).map z
  exact congrArg Edge.edge (map_eq_of_surjective_left (l := l) (t := t) (γ := γ) (s := s) (a := a)
    (d := (unitSquareEdge 0 0 1 1).map z)
    (Edge.CompStruct.mk h₁.simplex h₁.d₂ (h₁.d₀.trans hτ) h₁.d₁)
    (Edge.CompStruct.mk h₂.simplex h₂.d₂ (h₂.d₀.trans hσ) h₂.d₁)
    (Edge.CompStruct.mk τ rfl h₀.symm hτ₁) (Edge.CompStruct.mk σ rfl rfl hσ₁) (h l rfl))

end

/-- The triangle `b₀ ≤ e ≤ b'` of the shape of a derivation. -/
def domainTriangle : (Δ[2] : SSet.{u}) ⟶ nerve (ULift.{u} DerivationShape) :=
  triangle ![overBase true, extension, target] (Fin.monotone_iff_le_succ.2 (by decide))

variable {k : Type u} [CommRing k] {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M]
  [Module A M] [Module k M] (D : Derivation k A M)

/-- The split extension of an ordinary algebra, as a diagram of presheaves of sets. -/
theorem splitExtension_ofModule :
    homOfVertex ((splitExtension k).app _ (animatedModules.ofModule (k := k) A M)) ≫
      animatedAlgebras.ι k = extensionTriangle ≫ DerivedGeometry.shapeDiagram D := by
  refine (InfinityCat.homOfVertex_map _ _).symm.trans ?_
  rw [← homOfVertex_diagramVertex_eq (extensionTriangle ≫ DerivedGeometry.shapeDiagram D),
    extensionTriangle_shapeDiagram, ← splitExtension_comp]
  rfl

/-- The zero section of an ordinary algebra, as a diagram of presheaves of sets. -/
theorem zeroSection_ofModule :
    homOfVertex ((zeroSection k).app _ (animatedModules.ofModule (k := k) A M)) ≫
      animatedAlgebras.ι k =
        (stdSimplex.δ 2 ≫ extensionTriangle) ≫ DerivedGeometry.shapeDiagram D := by
  refine (congrArg (· ≫ animatedAlgebras.ι k) (homOfVertex_pre_app_vertex
    (stdSimplex.δ (2 : Fin 3)) ((splitExtension k).app _ (animatedModules.ofModule A M)))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (stdSimplex.δ 2 ≫ ·)
    (splitExtension_ofModule D)).trans (Category.assoc _ _ _).symm)

/-- The triangle `b₀ ≤ e ≤ b'` has the vertices of `b ≤ e ≤ b'`. -/
theorem domainTriangle_vertex (i : Fin 3) :
    (domainTriangle ≫ DerivedGeometry.shapeDiagram (k := k) D).app _
        (stdSimplex.obj₀Equiv.symm i) =
      (extensionTriangle ≫ DerivedGeometry.shapeDiagram (k := k) D).app _
        (stdSimplex.obj₀Equiv.symm i) := by
  have h : ∀ (v : Fin 3 → DerivationShape) (hv : Monotone v),
      (triangle v hv ≫ DerivedGeometry.shapeDiagram (k := k) D).app _
          (stdSimplex.obj₀Equiv.symm i) =
        diagramVertex (spacesOfFunctor (shapeObj k A M (v i) ⋙ discreteKanComplex)) := fun v hv =>
    (congrArg ((DerivedGeometry.shapeDiagram (k := k) D).app _) (ComposableArrows.ext₀ rfl)).trans
      (shapeDiagram_vertex D ⟨v i⟩)
  refine (h _ _).trans (Eq.trans ?_ (h _ _).symm)
  fin_cases i <;> rfl

/-- The vertices of the triangle `b₀ ≤ e ≤ b'` are animated algebras. -/
theorem range_domainTriangle_le :
    Subcomplex.range (domainTriangle ≫ DerivedGeometry.shapeDiagram (k := k) D) ≤
      InfinityCat.fullSubcomplex (algebraPresheaves k)
        {F | IsProductPreservingAlgebra k (homOfVertex F)} := by
  refine InfinityCat.range_le_fullSubcomplex _ fun v => ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  rw [domainTriangle_vertex, ← splitExtension_ofModule]
  exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 ((homOfVertex ((splitExtension k).app _
    (animatedModules.ofModule (k := k) A M))).app _ (stdSimplex.obj₀Equiv.symm i)).2

/-- The triangle `A ⟶ A ⊕ M ⟶ A` of a derivation `D` of an ordinary algebra: its first map is
`a ↦ (a, D a)`. -/
def derivationTriangle : (animatedAlgebras k) _⦋2⦌ :=
  SSet.yonedaEquiv (Subcomplex.lift _ (range_domainTriangle_le D))

/-- The triangle, as a diagram of presheaves of sets. -/
theorem derivationTriangle_ι :
    SSet.yonedaEquiv.symm (derivationTriangle D) ≫ animatedAlgebras.ι k =
      domainTriangle ≫ DerivedGeometry.shapeDiagram D := by
  rw [derivationTriangle, Equiv.symm_apply_apply]
  exact Subcomplex.lift_ι _ _

/-- An edge of the triangle, as a diagram of presheaves of sets. -/
theorem δ_derivationTriangle_ι (i : Fin 3) :
    SSet.yonedaEquiv.symm ((animatedAlgebras k).δ i (derivationTriangle D)) ≫
      animatedAlgebras.ι k =
        (stdSimplex.δ i ≫ domainTriangle) ≫ DerivedGeometry.shapeDiagram D := by
  rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Category.assoc, derivationTriangle_ι,
    Category.assoc]

/-- The second map of the triangle is the augmentation. -/
theorem δ_zero_derivationTriangle :
    SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 0 (derivationTriangle D)) =
      homOfVertex ((augmentation k).app _ (animatedModules.ofModule (k := k) A M)) := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
  rw [← cancel_mono (animatedAlgebras.ι k), δ_derivationTriangle_ι, homOfVertex_augmentation,
    ← splitExtension_comp]
  refine Eq.trans ?_ (congrArg (stdSimplex.δ 0 ≫ ·) ((splitExtension_ofModule D).symm.trans
    (InfinityCat.homOfVertex_map _ _).symm))
  rw [← Category.assoc]
  refine congrArg (· ≫ DerivedGeometry.shapeDiagram D) ?_
  apply SSet.yonedaEquiv.injective
  exact ComposableArrows.ext₁ rfl rfl rfl

/-- The composite of the triangle is the identity. -/
theorem δ_one_derivationTriangle : (animatedAlgebras k).δ 1 (derivationTriangle D) =
    (animatedAlgebras k).σ 0
      ((animatedModules.toAlgebra k).app _ (animatedModules.ofModule (k := k) A M)) := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
  have h : (stdSimplex.δ 1 ≫ domainTriangle) ≫ shapeNerve (k := k) D =
      SSet.const (ComposableArrows.mk₀ (shapeObj (k := k) k A M target)) := by
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [← SSet.yonedaEquiv_const_one, ← Equiv.symm_apply_eq, ← cancel_mono (animatedAlgebras.ι k),
    δ_derivationTriangle_ι, const_comp, DerivedGeometry.shapeDiagram, ← Category.assoc, h]
  refine (const_comp _ _).trans (congrArg SSet.const (Eq.trans ?_ (shapeDiagram_target D)))
  exact congrArg ((discretePresheaves _).app _) (ComposableArrows.ext₀ rfl)

/-- The components of the elements of a diagram of presheaves of sets. -/
theorem comp_elementComponents {n : ℕ}
    {t : (Δ[n] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} DerivationShape)}
    {x : (Δ[n] : SSet.{u + 1}) ⟶ animatedAlgebras k}
    (h : x ≫ animatedAlgebras.ι k = t ≫ DerivedGeometry.shapeDiagram D) :
    x ≫ elementComponents k = t ≫ shapeNerve D ≫
      nerveMap ((Functor.whiskeringRight (PolynomialAlgebraCat k)ᵒᵖ (Type u) (Type u)).obj
        (discreteKanComplex ⋙ componentsFunctor)) ≫
          nerveMap ((evaluation (PolynomialAlgebraCat k)ᵒᵖ (Type u)).obj (op ⟨1⟩)) := by
  rw [← componentsPresheaves_evaluation, reassoc_of% h, DerivedGeometry.shapeDiagram,
    Category.assoc]
  refine congrArg (fun q => t ≫ shapeNerve D ≫ q) ?_
  exact congrArg (· ≫ nerveMap ((evaluation (PolynomialAlgebraCat k)ᵒᵖ (Type u)).obj (op ⟨1⟩)))
    (discretePresheaves_components (PolynomialAlgebraCat k))

/-- If `a ↦ (a, D a)` agrees with the zero section on elements, then `D` is zero. -/
theorem eq_zero_of_elementComponents
    (h : SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 2 (derivationTriangle D)) ≫
        elementComponents k =
      homOfVertex ((zeroSection k).app _ (animatedModules.ofModule (k := k) A M)) ≫
        elementComponents k) : D = 0 := by
  let H := discreteKanComplex.{u} ⋙ componentsFunctor
  have hF : H.Faithful := Functor.Faithful.of_iso componentsConstantIso.symm
  have h₁ := (comp_elementComponents D (δ_derivationTriangle_ι D 2)).symm.trans
    (h.trans (comp_elementComponents D (zeroSection_ofModule D)))
  have h₂ : ComposableArrows.mk₁ (H.map ((derivationMap (k := k) D).app (op ⟨1⟩))) =
      ComposableArrows.mk₁ (H.map ((DerivedGeometry.zeroSection k A M).app (op ⟨1⟩))) := by
    refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv h₁).trans ?_) <;>
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  ext a
  have h₃ := congrArg (fun x : (MvPolynomial (Fin 1) k →ₐ[k] A) × (Fin 1 → M) => x.2 0)
    (ConcreteCategory.congr_hom (H.map_injective (DerivedGeometry.mk₁_injective h₂))
      ((MvPolynomial.aeval fun _ => a, fun i => i.elim0) :
        (MvPolynomial (Fin 1) k →ₐ[k] A) × (Fin 0 → M)))
  refine Eq.trans (congrArg D ?_) (h₃.trans ?_)
  · simp
  · rfl

/-- **A square of `a ↦ (a, D a)` with the zero section** is not onto on `π₀` if `D` is not zero. -/
theorem eq_zero_of_surjective_piZeroMap {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z =
      SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 2 (derivationTriangle D)))
    (h₂ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ z =
      homOfVertex ((zeroSection k).app _ (animatedModules.ofModule (k := k) A M)))
    (h : Function.Surjective (animatedAlgebras.piZeroMap
      (z.app _ (unitSquareEdge 0 0 0 1 le_rfl (by decide)).edge))) : D = 0 := by
  let v := animatedModules.ofModule (k := k) A M
  have e := fun i => (Equiv.symm_apply_eq _).1 (yonedaEquiv_symm_δ_splitTriangle v i)
  have e' := app_eq_of_surjective_left (F := elementComponents k)
    ((square_app_right z).trans ((congrArg _ h₁).trans (Equiv.apply_symm_apply _ _)))
    ((square_app_lower z).trans ((congrArg _ h₂).trans (e 2).symm))
    (((Equiv.symm_apply_eq _).1 (δ_zero_derivationTriangle D)).trans (e 0).symm)
    (δ_one_derivationTriangle D) (δ_one_splitTriangle (animatedModules.overSelf v)) fun l hl =>
      (surjective_piZeroMap_iff l).1 (hl ▸ h)
  refine eq_zero_of_elementComponents D (SSet.yonedaEquiv.injective ?_)
  exact (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans
    (e'.trans ((congrArg _ (e 2)).trans (SSet.yonedaEquiv_comp _ _).symm)))

end ComplementaryLemmas.DeformationTheory

end
