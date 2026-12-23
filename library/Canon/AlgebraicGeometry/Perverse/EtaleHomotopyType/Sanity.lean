import Canon.AlgebraicGeometry.Perverse.EtaleHomotopyType
import Canon.Lemmas.ComplementaryLemmas.LadicFunctions.Constant
import Canon.Lemmas.ComplementaryLemmas.PolynomialForms.Constant
import Canon.Lemmas.ComplementaryLemmas.PolynomialForms.Torus
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Etale.Field

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

namespace AlgebraicGeometry.Scheme

lemma connectedSpace_widePullback_fin_one {X Y : Scheme.{u}} (f : Y ⟶ X) [ConnectedSpace Y] :
    ConnectedSpace ↥(widePullback X (fun _ : Fin 1 => Y) (fun _ => f) : Scheme.{u}) := by
  let s : Y ⟶ widePullback X (fun _ : Fin 1 => Y) fun _ => f :=
    WidePullback.lift f (fun _ => 𝟙 Y) (by simp)
  have hs : WidePullback.π (fun _ : Fin 1 => f) 0 ≫ s = 𝟙 _ := by
    apply WidePullback.hom_ext
    · intro j
      rw [Fin.fin_one_eq_zero j, Category.assoc, WidePullback.lift_π, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, WidePullback.lift_base, WidePullback.π_arrow, Category.id_comp]
  have hsurj : Function.Surjective s := fun z =>
    ⟨WidePullback.π (fun _ : Fin 1 => f) 0 z, by rw [← Scheme.Hom.comp_apply, hs]; rfl⟩
  exact hsurj.connectedSpace s.continuous

instance : IsLocallyNoetherian (∅ : Scheme.{u}) :=
  ⟨fun _ => inferInstanceAs (IsNoetherianRing PUnit)⟩

namespace EtaleCoverSystem

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The constant cover system `∅ → ∅` of the empty scheme. -/
def ofEmpty : EtaleCoverSystem (∅ : Scheme.{u}) where
  diagram := (Functor.const _).obj (Over.mk (𝟙 _))
  etale _ := inferInstanceAs (Etale (𝟙 _))
  surjective _ := inferInstanceAs (Surjective (𝟙 _))
  cofinal _ := ⟨op 0, emptyTo _, emptyIsInitial.hom_ext _ _⟩

/-- Every stage `X_a` of a cover system of a nonempty scheme is nonempty.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem nonempty_stage [Nonempty X] (E : EtaleCoverSystem X) (a : ℕᵒᵖ) :
    Nonempty (E.diagram.obj a).left := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, -⟩ := (E.surjective a).surj x
  exact ⟨y⟩

/-- The empty scheme has a cover system.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem nonempty_ofEmpty : Nonempty (EtaleCoverSystem (∅ : Scheme.{u})) := ⟨ofEmpty⟩

/-- Over an algebraically closed field `K`, every surjective morphism `U → Spec K` locally
of finite type has a section (at a closed point of `U`). -/
theorem exists_section_of_surjective (K : Type u) [Field K] [IsAlgClosed K] {U : Scheme.{u}}
    (φ : U ⟶ Spec (.of K)) [LocallyOfFiniteType φ] [Surjective φ] :
    ∃ s : Spec (.of K) ⟶ U, s ≫ φ = 𝟙 _ := by
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace φ
  obtain ⟨y, -⟩ := Surjective.surj (f := φ) (IsLocalRing.closedPoint K)
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Z := Set.univ) ⟨y, trivial⟩
    isClosed_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint φ x hx, pointOfClosedPoint_comp φ x hx⟩

/-- The constant cover system `𝟙 : Spec K → Spec K` of the point variety over an
algebraically closed field `K`, cofinal since every surjective étale cover has a section. -/
def ofAlgClosed (K : Type u) [Field K] [IsAlgClosed K] : EtaleCoverSystem (Spec (.of K)) where
  diagram := (Functor.const _).obj (Over.mk (𝟙 _))
  etale _ := inferInstanceAs (Etale (𝟙 _))
  surjective _ := inferInstanceAs (Surjective (𝟙 _))
  cofinal {_} φ _ _ := by
    obtain ⟨s, hs⟩ := exists_section_of_surjective K φ
    exact ⟨op 0, s, hs⟩

/-- Degenerate: the cover system of the point variety `Spec ℂ` over the algebraically closed field
`ℂ` (Deligne, La conjecture de Weil II, (5.2.2), with `X = Spec ℂ`): the constant system
`𝟙 : Spec ℂ → Spec ℂ`, cofinal among surjective étale covers. A point, so degenerate.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
def specComplex : EtaleCoverSystem (Spec (.of ℂ)) :=
  ofAlgClosed ℂ

/-- `Spec ℂ → Spec ℝ` is étale (`ℂ/ℝ` is finite separable). -/
instance etale_spec_complex_real : Etale (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  have : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  have : Algebra.FinitePresentation ℝ ℂ :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

/-- `Spec ℂ → Spec ℝ` is surjective (`Spec ℝ` is a point). -/
instance surjective_spec_complex_real :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) :=
  ⟨fun _ => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩

/-- Every surjective étale `φ : U → Spec ℝ` receives a map from `Spec ℂ` over `Spec ℝ`: a
section of the base change `U ×_{Spec ℝ} Spec ℂ → Spec ℂ`, followed by the projection to `U`. -/
theorem exists_lift_spec_complex_real {U : Scheme.{0}} (φ : U ⟶ Spec (.of ℝ)) [Etale φ]
    [Surjective φ] : ∃ g : Spec (.of ℂ) ⟶ U,
      g ≫ φ = Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) := by
  let ψ := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
  obtain ⟨s, hs⟩ := exists_section_of_surjective ℂ (pullback.snd φ ψ)
  refine ⟨s ≫ pullback.fst φ ψ, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]

/-- Example: the cover system of `Spec ℝ` by the Galois cover `Spec ℂ → Spec ℝ` (the constant
system). Its Čech nerve has `2ⁿ` points in degree `n` (`ℂ ⊗_ℝ ℂ ≅ ℂ × ℂ`), so `X̂(Spec ℝ)` is
`B(ℤ/2)`, not a point (Artin–Mazur: the étale homotopy type of `Spec k` is `B Gal(k^sep/k)`). -/
def specReal : EtaleCoverSystem (Spec (.of ℝ)) where
  diagram := (Functor.const _).obj (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))))
  etale _ := etale_spec_complex_real
  surjective _ := surjective_spec_complex_real
  cofinal {_} φ _ _ := by
    obtain ⟨g, hg⟩ := exists_lift_spec_complex_real φ
    exact ⟨op 0, g, hg⟩

/-- Non-instance: no cover system of `Spec ℝ` has only isomorphisms as stages (so the one-stage
system `𝟙 : Spec ℝ → Spec ℝ` is not one): the surjective étale cover `Spec ℂ → Spec ℝ` has no
section, as there is no ring map `ℂ → ℝ`.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem not_forall_isIso_stage_real (E : EtaleCoverSystem (Spec (.of ℝ))) :
    ¬ ∀ a, IsIso (E.diagram.obj a).hom := by
  intro h
  obtain ⟨a, g, -⟩ := E.cofinal (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))
  obtain ⟨t, -⟩ := Spec.map_surjective (inv (E.diagram.obj a).hom ≫ g)
  have h := congrArg t.hom Complex.I_sq
  rw [map_pow, map_neg, map_one] at h
  nlinarith [sq_nonneg (t.hom Complex.I)]

/-- The `0`-simplices of `X̂_a` are the connected components of `X_a`: one for a connected stage.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem subsingleton_zero_simplices (E : EtaleCoverSystem X) (a : ℕᵒᵖ)
    [ConnectedSpace (E.diagram.obj a).left] :
    Subsingleton ((E.homotopyType.obj a).obj (op (SimplexCategory.mk 0))) :=
  @ConnectedComponents.subsingleton _ _
    (connectedSpace_widePullback_fin_one (E.diagram.obj a).hom).toPreconnectedSpace

/-- Over the empty scheme, `X̂` has no simplices.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem isEmpty_simplices [IsEmpty X] (E : EtaleCoverSystem X) (a : ℕᵒᵖ)
    (n : SimplexCategoryᵒᵖ) : IsEmpty ((E.homotopyType.obj a).obj n) := by
  let W := widePullback X (fun _ : Fin (n.unop.len + 1) => (E.diagram.obj a).left)
    fun _ => (E.diagram.obj a).hom
  have hW : IsEmpty W := ⟨fun x => isEmptyElim
    (WidePullback.base (fun _ : Fin (n.unop.len + 1) => (E.diagram.obj a).hom) x)⟩
  exact ⟨fun c => by
    obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe (α := W) c
    exact isEmptyElim x⟩

/-- A wide pullback of isomorphisms is isomorphic to the base. -/
lemma isIso_widePullback_base {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsIso f] (m : ℕ) :
    IsIso (WidePullback.base (fun _ : Fin (m + 1) => f)) := by
  refine ⟨WidePullback.lift (𝟙 Z) (fun _ => inv f) (fun _ => IsIso.inv_hom_id f), ?_,
    WidePullback.lift_base _ _ _ _⟩
  apply WidePullback.hom_ext
  · intro j
    rw [Category.assoc, WidePullback.lift_π, Category.id_comp, ← WidePullback.π_arrow _ j,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, WidePullback.lift_base, Category.comp_id, Category.id_comp]

/-- The simplices of `X̂` of the point system over `K` form a point. -/
lemma subsingleton_simplices_ofAlgClosed (K : Type u) [Field K] [IsAlgClosed K] (a : ℕᵒᵖ)
    (n : SimplexCategoryᵒᵖ) : Subsingleton (((ofAlgClosed K).homotopyType.obj a).obj n) := by
  let W := widePullback (Spec (.of K)) (fun _ : Fin (n.unop.len + 1) => Spec (.of K))
    fun _ => 𝟙 (Spec (.of K))
  have := isIso_widePullback_base (𝟙 (Spec (.of K))) n.unop.len
  have hW : Subsingleton W :=
    (Scheme.homeoOfIso (asIso (WidePullback.base fun _ => 𝟙 (Spec (.of K))))).injective.subsingleton
  refine ⟨fun c d => ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe (α := W) c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe (α := W) d
  rw [Subsingleton.elim x y]

/-- A simplex of `X̂` of the point system over `K`. -/
def pointSimplex (K : Type u) [Field K] [IsAlgClosed K] (a : ℕᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    ((ofAlgClosed K).homotopyType.obj a).obj n :=
  let W := widePullback (Spec (.of K)) (fun _ : Fin (n.unop.len + 1) => Spec (.of K))
    fun _ => 𝟙 (Spec (.of K))
  have := isIso_widePullback_base (𝟙 (Spec (.of K))) n.unop.len
  ((inv (WidePullback.base fun _ => 𝟙 (Spec (.of K))) (IsLocalRing.closedPoint K) : W) :
    _root_.ConnectedComponents W)

end EtaleCoverSystem

/-- The algebraic numbers `ℚ̄ ⊆ ℂ`. -/
noncomputable abbrev algebraicNumbers : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield

/-- `ℚ̄` is countable. -/
lemma countable_algebraicNumbers : Countable algebraicNumbers := by
  rw [← Cardinal.mk_le_aleph0_iff]
  have := algebraicClosure.isAlgebraic ℚ ℂ
  have := @Algebra.IsAlgebraic.cardinalMk_le_max ℚ _ _ (algebraicClosure ℚ ℂ) _ _
    (algebraicClosure ℚ ℂ).algebra' _ (algebraicClosure.isAlgebraic ℚ ℂ)
  simpa using this

/-- `ℚ̄` is algebraically closed. -/
instance isAlgClosed_algebraicNumbers : IsAlgClosed algebraicNumbers :=
  (algebraicClosure.isAlgClosure (F := ℚ) (E := ℂ)).isAlgClosed

/-- Degenerate: the countable model of the point `Spec ℂ` (Deligne, La conjecture de Weil II,
(5.2.2), with `X = Spec ℂ`): `k₁ = ℚ̄`, `X₁ = Spec ℚ̄`, `Spec ℂ ≅ Spec ℚ̄ ×_{ℚ̄} Spec ℂ`, and the
point system of `Spec ℚ̄`. It forms `A(Spec ℂ)` over the uncountable field `ℂ`.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
def countableModelSpecComplex : CountableModel (Spec (.of ℂ)) (𝟙 _) where
  k₁ := algebraicNumbers
  countable := countable_algebraicNumbers
  isAlgClosed := isAlgClosed_algebraicNumbers
  X₁ := Spec (.of algebraicNumbers)
  f₁ := 𝟙 _
  locallyOfFiniteType := inferInstance
  iso := (asIso (pullback.snd (𝟙 _) (Spec.map (CommRingCat.ofHom algebraicNumbers.subtype)))).symm
  iso_hom_snd := by simp
  covers := EtaleCoverSystem.ofAlgClosed algebraicNumbers

namespace CountableModel

/-- Non-instance: no countable model of `Spec ℂ` has `k₁ = ℂ`, since `ℂ` is uncountable.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem k₁_ne_top (M : CountableModel (Spec (.of ℂ)) (𝟙 _)) : M.k₁ ≠ ⊤ := by
  intro h
  have hc := M.countable
  rw [h] at hc
  have : Countable ℂ := Subfield.topEquiv.symm.injective.countable
  exact not_countable_complex Set.countable_univ

/-- Degenerate: the empty scheme has a countable model (`X₁ = ∅`, with the empty cover system) over
every algebraically closed field `k` with a countable algebraically closed subfield `k₁`.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem nonempty_empty (k : Type u) [Field k] [IsAlgClosed k] (k₁ : Subfield k) [Countable k₁]
    [IsAlgClosed k₁] : Nonempty (CountableModel (∅ : Scheme.{u}) (emptyTo (Spec (.of k)))) := by
  let f₁ : (∅ : Scheme.{u}) ⟶ Spec (.of k₁) := emptyTo _
  let P := pullback f₁ (Spec.map (CommRingCat.ofHom k₁.subtype))
  have : IsEmpty P := ⟨fun x => IsEmpty.false
    (pullback.fst f₁ (Spec.map (CommRingCat.ofHom k₁.subtype)) x)⟩
  exact ⟨{ k₁ := k₁
           countable := inferInstance
           isAlgClosed := inferInstance
           X₁ := ∅
           f₁ := f₁
           locallyOfFiniteType := inferInstance
           iso := emptyIsInitial.uniqueUpToIso isInitialOfIsEmpty
           iso_hom_snd := emptyIsInitial.hom_ext _ _
           covers := EtaleCoverSystem.ofEmpty }⟩

/-- The model `X₁` of a nonempty scheme `X` is nonempty (through `X ≅ X₁ ×_{k₁} k`).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem nonempty_X₁ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [Nonempty X]
    {f : X ⟶ Spec (.of k)} (M : CountableModel X f) : Nonempty M.X₁ :=
  ⟨(M.iso.hom ≫ pullback.fst _ _) (Classical.arbitrary X)⟩

end CountableModel

end AlgebraicGeometry.Scheme

namespace SSet

open ComplementaryLemmas Simplicial

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Level `n = 0` of the `ℓ`-adic cochains vanishes: the coefficients are `ℤ_ℓ/ℓ⁰ = 0`.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem isZero_ladicCochains_level_zero (S : SSet.{0}) (k : ℕ) :
    IsZero ((((ladicCochains ℓ).obj (op S)).X k).obj (op 0)) := by
  change IsZero (ModuleCat.of ℤ_[ℓ] ((ModuleCat.free ℤ_[ℓ]).obj (S.obj (op (SimplexCategory.mk k)))
    ⟶ ModuleCat.of ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 0})))
  have : Subsingleton (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 0}) :=
    Submodule.Quotient.subsingleton_iff.mpr (by simp)
  exact ModuleCat.isZero_of_iff_subsingleton.mpr ⟨fun f g =>
    ModuleCat.free_hom_ext fun _ => Subsingleton.elim _ _⟩

/-- With a `0`-simplex, level `n = 1` of the degree-`0` cochains (`F_ℓ`-valued) is nonzero.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem not_isZero_ladicCochains_level_one (S : SSet.{0})
    (x : S.obj (op (SimplexCategory.mk 0))) :
    ¬ IsZero ((((ladicCochains ℓ).obj (op S)).X 0).obj (op 1)) := by
  change ¬ IsZero (ModuleCat.of ℤ_[ℓ] ((ModuleCat.free ℤ_[ℓ]).obj
    (S.obj (op (SimplexCategory.mk 0))) ⟶
      ModuleCat.of ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 1})))
  rw [ModuleCat.isZero_of_iff_subsingleton]
  intro h
  let φ : (ModuleCat.free ℤ_[ℓ]).obj (S.obj (op (SimplexCategory.mk 0))) ⟶
      ModuleCat.of ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 1}) :=
    ModuleCat.ofHom (Finsupp.linearCombination ℤ_[ℓ] fun _ => Submodule.Quotient.mk 1)
  have h1 : φ.hom (Finsupp.single x (1 : ℤ_[ℓ])) = 0 := by
    rw [Subsingleton.elim φ 0]
    rfl
  have h2 : φ.hom (Finsupp.single x (1 : ℤ_[ℓ])) = Submodule.Quotient.mk 1 := by
    change Finsupp.linearCombination ℤ_[ℓ] _ (Finsupp.single x (1 : ℤ_[ℓ])) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have h3 := h2.symm.trans h1
  rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, pow_one] at h3
  exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one h3)

/-- A pro-set whose later stages are empty has no `ℓ`-adic functions but zero. -/
lemma subsingleton_onProSet (X : ℕᵒᵖ ⥤ Type) (h : ∀ a : ℕ, IsEmpty (X.obj (op (a + 1)))) :
    Subsingleton ((LadicFunctions.onProSet ℓ).obj (op X)) := by
  have hs (n : ℕ) : (1 : LadicFunctions.StageFunctions ℓ X n) = 0 := by
    have := h 0
    rw [← map_one (LadicFunctions.ofStage ℓ X n (0 + 1)),
      Subsingleton.elim (1 : X.obj (op (0 + 1)) → LadicFunctions.Residues ℓ n) 0, map_zero]
  have hi : (1 : LadicFunctions.integral ℓ X) = 0 := Subtype.ext (funext hs)
  refine subsingleton_of_zero_eq_one ?_
  change (0 : TensorProduct ℤ_[ℓ] ℚ_[ℓ] (LadicFunctions.integral ℓ X)) = 1
  rw [Algebra.TensorProduct.one_def, hi, TensorProduct.tmul_zero]

/-- Only the tail of the pro-system matters: if every stage `P_{a+1}` has no vertices, then
`A(P) = 0` (whatever `P_0` is).
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem subsingleton_ladicRationalModel (P : ℕᵒᵖ ⥤ SSet.{0})
    (h : ∀ a : ℕ, IsEmpty ((P.obj (op (a + 1))).obj (op ⦋0⦌))) :
    Subsingleton (ladicRationalModel ℓ P).obj.carrier :=
  have : Subsingleton (((ladicFunctions ℓ).obj (op P)).obj ⦋0⦌) :=
    subsingleton_onProSet ℓ (P.flip.obj (op ⦋0⦌)) h
  PolynomialForms.subsingleton_families

/-- `A(∅) = 0`: the `ℚ_ℓ`-homotopy type of the empty scheme is the zero algebra.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem subsingleton_ladicRationalModel_empty (E : AlgebraicGeometry.Scheme.EtaleCoverSystem
    (∅ : AlgebraicGeometry.Scheme.{0})) :
    Subsingleton (ladicRationalModel ℓ E.homotopyType).obj.carrier :=
  subsingleton_ladicRationalModel ℓ _ fun _ => E.isEmpty_simplices _ _

/-- On a constant pro-simplicial set with finitely many simplices in each dimension, the
`ℓ`-adic functions are the functions with values in `ℚ_ℓ`. -/
def ladicFunctionsConst (S : SSet.{0}) [∀ k, Finite (S.obj k)] :
    (ladicFunctions ℓ).obj (op ((Functor.const ℕᵒᵖ).obj S)) ≅
      (PolynomialForms.functions ℚ_[ℓ]).obj (op S) :=
  NatIso.ofComponents (fun k => CommAlgCat.isoMk (LadicFunctions.constEquiv ℓ (S.obj (op k))))
    fun θ => by
      ext x
      exact LadicFunctions.constEquiv_map ℓ (S.map θ.op) x

/-- For a constant system at a simplicial set `S` with finitely many simplices in each dimension,
`A(S)` is the algebra of polynomial differential forms on `S` with coefficients in `ℚ_ℓ`.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem nonempty_ladicRationalModel_const_iso (S : SSet.{0}) [∀ k, Finite (S.obj k)] :
    Nonempty (ladicRationalModel ℓ ((Functor.const ℕᵒᵖ).obj S) ≅
      PolynomialForms.cosimplicialForms.obj ((PolynomialForms.functions ℚ_[ℓ]).obj (op S))) :=
  ⟨PolynomialForms.cosimplicialForms.mapIso (ladicFunctionsConst ℓ S)⟩

/-- The model of a torus has two closed one-forms whose product is not exact.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem exists_mul_ne_d_ladicRationalModel_torus :
    let A := (ladicRationalModel ℓ ((Functor.const ℕᵒᵖ).obj
      (PointedSSet.circle.{0}.right ⊗ PointedSSet.circle.right))).obj
    ∃ x ∈ A.deg (-1), ∃ y ∈ A.deg (-1), A.d x = 0 ∧ A.d y = 0 ∧ ∀ z, A.d z ≠ x * y := by
  have := PolynomialForms.finite_torus.{0}
  obtain ⟨e⟩ := nonempty_ladicRationalModel_const_iso ℓ
    (PointedSSet.circle.{0}.right ⊗ PointedSSet.circle.right)
  obtain ⟨x, hx, y, hy, hdx, hdy, h⟩ := PolynomialForms.exists_mul_ne_d_torus ℚ_[ℓ]
  refine ⟨_, e.inv.hom.map_mem hx, _, e.inv.hom.map_mem hy, by rw [← e.inv.hom.map_d, hdx, map_zero],
    by rw [← e.inv.hom.map_d, hdy, map_zero], fun z hz => h (e.hom.hom.toAlgHom z) ?_⟩
  rw [← e.hom.hom.map_d, hz, ← map_mul]
  exact congrArg (fun f => f.hom.toAlgHom (x * y)) e.inv_hom_id

/-- The model sees the product of cohomology classes: the torus and the join at a point of two
circles and a two-sphere have the same Betti numbers, but their models are not isomorphic.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem isEmpty_ladicRationalModel_torus_iso_join :
    IsEmpty (ladicRationalModel ℓ ((Functor.const ℕᵒᵖ).obj
      (PointedSSet.circle.{0}.right ⊗ PointedSSet.circle.right)) ≅
        ladicRationalModel ℓ ((Functor.const ℕᵒᵖ).obj
          (PointedSSet.circle ⨿ PointedSSet.circle ⨿ PolynomialForms.sphere 2).right)) := by
  have := PolynomialForms.finite_torus.{0}
  have := PolynomialForms.finite_join.{0}
  obtain ⟨e⟩ := nonempty_ladicRationalModel_const_iso ℓ
    (PointedSSet.circle.{0}.right ⊗ PointedSSet.circle.right)
  obtain ⟨f⟩ := nonempty_ladicRationalModel_const_iso ℓ
    (PointedSSet.circle.{0} ⨿ PointedSSet.circle ⨿ PolynomialForms.sphere 2).right
  exact ⟨fun g => (PolynomialForms.isEmpty_iso_torus_join ℚ_[ℓ]).false (e.symm ≪≫ g ≪≫ f)⟩

/-- On a pro-set whose stages are points, the `ℓ`-adic functions are constants. -/
lemma bijective_algebraMap_onProSet (X : ℕᵒᵖ ⥤ Type) (h : ∀ a, Nonempty (Unique (X.obj a))) :
    Function.Bijective (algebraMap ℚ_[ℓ] ((LadicFunctions.onProSet ℓ).obj (op X))) := by
  have hX (a : ℕᵒᵖ) : IsIso (TypeCat.ofHom fun _ : X.obj a => PUnit.unit) := by
    rw [isIso_iff_bijective]
    obtain ⟨_⟩ := h a
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, rfl⟩⟩
  let i : X ≅ LadicFunctions.constPro PUnit.{1} :=
    NatIso.ofComponents (fun a => asIso (TypeCat.ofHom fun _ : X.obj a => PUnit.unit)) fun _ => rfl
  let e : (LadicFunctions.onProSet ℓ).obj (op X) ≃ₐ[ℚ_[ℓ]] (PUnit.{1} → ℚ_[ℓ]) :=
    (CommAlgCat.algEquivOfIso ((LadicFunctions.onProSet ℓ).mapIso i.symm.op)).trans
      (LadicFunctions.constEquiv ℓ PUnit)
  have he : algebraMap ℚ_[ℓ] ((LadicFunctions.onProSet ℓ).obj (op X)) =
      (e.symm : (PUnit.{1} → ℚ_[ℓ]) →+* _).comp (algebraMap ℚ_[ℓ] (PUnit.{1} → ℚ_[ℓ])) :=
    RingHom.ext fun c => (e.symm.commutes c).symm
  rw [he]
  exact e.symm.bijective.comp ⟨fun _ _ h => congrFun h PUnit.unit,
    fun f => ⟨f PUnit.unit, funext fun _ => rfl⟩⟩

/-- If all `P_a` are points, then `A(P)` is `ℚ_ℓ` in degree `0`.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem bijective_algebraMap_ladicRationalModel (P : ℕᵒᵖ ⥤ SSet.{0})
    (h : ∀ a k, Nonempty (Unique ((P.obj a).obj k))) :
    Function.Bijective (algebraMap ℚ_[ℓ] (ladicRationalModel ℓ P).obj.carrier) :=
  PolynomialForms.bijective_algebraMap_families
    (B := (ladicFunctions ℓ).obj (op P)) fun k =>
      bijective_algebraMap_onProSet ℓ (P.flip.obj (op k)) fun a => h a (op k)

end SSet

namespace AlgebraicGeometry.Scheme

/-- `A(Spec K) = ℚ_ℓ` for an algebraically closed field `K`, computed on the point system.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem EtaleCoverSystem.bijective_algebraMap_ofAlgClosed (ℓ : ℕ) [Fact ℓ.Prime] (K : Type)
    [Field K] [IsAlgClosed K] : Function.Bijective (algebraMap ℚ_[ℓ]
      (SSet.ladicRationalModel ℓ (ofAlgClosed K).homotopyType).obj.carrier) :=
  SSet.bijective_algebraMap_ladicRationalModel ℓ _ fun a k =>
    have := EtaleCoverSystem.subsingleton_simplices_ofAlgClosed K a k
    ⟨Unique.mk' _ (h₁ := ⟨EtaleCoverSystem.pointSimplex K a k⟩)⟩

/-- `A(Spec ℂ) = ℚ_ℓ` over the uncountable field `ℂ`, through Deligne's countable model.
Catalogue: rt-con-tale-homotopy-type-l-adic-rational-refinement. -/
theorem bijective_algebraMap_countableModelSpecComplex (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Bijective (algebraMap ℚ_[ℓ]
      (SSet.ladicRationalModel ℓ countableModelSpecComplex.homotopyType).obj.carrier) :=
  EtaleCoverSystem.bijective_algebraMap_ofAlgClosed ℓ algebraicNumbers

end AlgebraicGeometry.Scheme

end
