import Canon.CategoryTheory.Monoidal.Tannakian.RealStructure
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.RepresentationTheory.FDRep

universe w v₁ v₂ v₃ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal

namespace RealStructureSanity

section Involution

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [CategoryTheory.Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- The identity involution `(𝟭, 𝟭𝟭 ≅ 𝟭)` of `C`. -/
abbrev idInvolution (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [CategoryTheory.Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    TensorInvolution k (RingHom.id k) C where
  toFunctor := 𝟭 C
  map_smul _ _ := rfl
  iso := Functor.leftUnitor _
  isMonoidal_iso := inferInstance
  iso_hom_app_obj _ := rfl

/-- Characterisation: `θ(e⁻¹_X) ≫ e_{θX} = 1`, the triangle identity making `(θ, θ, e⁻¹, e)` an
adjoint self-equivalence (it uses the canonical axiom `e_{θX} = θ(e_X)`). -/
theorem tensorInvolution_map_inv_comp {ρ : k →+* k} (θ : TensorInvolution k ρ C) (X : C) :
    θ.toFunctor.map (θ.iso.inv.app X) ≫ θ.iso.hom.app (θ.toFunctor.obj X) = 𝟙 _ := by
  rw [θ.iso_hom_app_obj, ← Functor.map_comp]
  simp

/-- `𝟙 ℂ ≠ 0` in `Vect_ℂ`. -/
lemma id_ofC_ne_zero : 𝟙 (ModuleCat.of ℂ ℂ) ≠ 0 := by
  intro h
  have h4 := congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => f.hom (1 : ℂ)) h
  simp only [ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.id_apply,
    LinearMap.zero_apply] at h4
  exact one_ne_zero h4

/-- `-f = f` forces `f = 0` in `Vect_ℂ`. -/
lemma eq_zero_of_neg_eq {X Y : ModuleCat.{0} ℂ} {f : X ⟶ Y} (h : -f = f) : f = 0 := by
  have h2 : (2 : ℂ) • f = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel f
  have h3 := congrArg (fun g => (2 : ℂ)⁻¹ • g) h2
  simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℂ)), one_smul, smul_zero] using h3

/-- Non-instance: an antilinear tensor involution of `Vect_ℂ` is never `ℂ`-linear. -/
theorem tensorInvolution_conj_not_linear
    (σ : TensorInvolution ℂ (starRingEnd ℂ) (ModuleCat.{0} ℂ)) : ¬ σ.toFunctor.Linear ℂ := by
  intro hlin
  have hI : Complex.I - starRingEnd ℂ Complex.I ≠ 0 := by
    rw [Complex.conj_I, sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have key : ∀ X : ModuleCat.{0} ℂ, 𝟙 (σ.toFunctor.obj X) = 0 := fun X => by
    have h1 := σ.map_smul Complex.I (𝟙 X)
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id] at h1
    have h2 : (Complex.I - starRingEnd ℂ Complex.I) • 𝟙 (σ.toFunctor.obj X) = 0 := by
      rw [sub_smul, h1, sub_self]
    have h3 := congrArg (fun f => (Complex.I - starRingEnd ℂ Complex.I)⁻¹ • f) h2
    simpa only [smul_smul, inv_mul_cancel₀ hI, one_smul, smul_zero] using h3
  have e : σ.iso.inv.app (ModuleCat.of ℂ ℂ) ≫
      𝟙 (σ.toFunctor.obj (σ.toFunctor.obj (ModuleCat.of ℂ ℂ))) ≫
        σ.iso.hom.app (ModuleCat.of ℂ ℂ) = 𝟙 (ModuleCat.of ℂ ℂ) := by simp
  rw [key, zero_comp, comp_zero] at e
  exact id_ofC_ne_zero e.symm

/-- Degenerate: the identity involution commutes with every involution `σ`. -/
def idCommutation {ρ : k →+* k} (σ : TensorInvolution k ρ C) :
    (idInvolution k C).Commutation σ where
  κ := Functor.rightUnitor σ.toFunctor ≪≫ (Functor.leftUnitor σ.toFunctor).symm
  isMonoidal_κ := ⟨by rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]; simp,
    fun _ _ => by rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]; simp⟩
  first_eq_middle X := by simp
  second_eq_middle X := by simp

/-- Non-instance: `κ = i · 1` does not make the identity commute with itself (the isomorphisms
`θσθσ ≅ 1` through `κ` and through `κ⁻¹` differ by `i² = -1`). -/
theorem not_commutation_smul_I :
    ¬ ∃ c : (idInvolution ℂ (ModuleCat.{0} ℂ)).Commutation (idInvolution ℂ (ModuleCat.{0} ℂ)),
      ∀ X, c.κ.hom.app X = Complex.I • 𝟙 X := by
  rintro ⟨c, hc⟩
  have hab : c.κ.hom.app (ModuleCat.of ℂ ℂ) = c.κ.inv.app (ModuleCat.of ℂ ℂ) := by
    simpa using c.first_eq_middle (ModuleCat.of ℂ ℂ)
  have h3 : c.κ.hom.app (ModuleCat.of ℂ ℂ) ≫ c.κ.hom.app (ModuleCat.of ℂ ℂ) = 𝟙 _ := by
    calc c.κ.hom.app (ModuleCat.of ℂ ℂ) ≫ c.κ.hom.app (ModuleCat.of ℂ ℂ)
        = c.κ.hom.app (ModuleCat.of ℂ ℂ) ≫ c.κ.inv.app (ModuleCat.of ℂ ℂ) := by rw [← hab]
      _ = 𝟙 _ := c.κ.hom_inv_id_app _
  rw [hc] at h3
  erw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Complex.I_mul_I,
    neg_one_smul] at h3
  exact id_ofC_ne_zero (eq_zero_of_neg_eq h3)

end Involution

section Restrict

variable {G H : Type} [Monoid G] [Monoid H]

/-- Restriction `f^* : Rep_ℂ(H) ⥤ Rep_ℂ(G)` along a monoid hom `f : G →* H` (`Action.res`,
spelled out reducibly so that `(f^* X).V` is `X.V` syntactically). -/
abbrev restrict (f : G →* H) : Action (ModuleCat.{0} ℂ) H ⥤ Action (ModuleCat.{0} ℂ) G where
  obj M := ⟨M.V, M.ρ.comp f⟩
  map p := ⟨p.hom, fun g => p.comm (f g)⟩

@[simp]
lemma restrict_map_hom (f : G →* H) {X Y : Action (ModuleCat.{0} ℂ) H} (p : X ⟶ Y) :
    ((restrict f).map p).hom = p.hom := rfl

/-- Restriction along a monoid hom is strictly monoidal. -/
noncomputable instance restrictMonoidal (f : G →* H) : (restrict f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) (fun _ => rfl)
      μIso := fun _ _ => Action.mkIso (Iso.refl _) (fun _ => rfl)
      μIso_hom_natural_left := fun _ _ => by apply Action.Hom.ext; simp
      μIso_hom_natural_right := fun _ _ => by apply Action.Hom.ext; simp
      associativity := fun _ _ _ => by apply Action.Hom.ext; simp
      left_unitality := fun _ => by apply Action.Hom.ext; simp
      right_unitality := fun _ => by apply Action.Hom.ext; simp }

@[simp]
lemma restrict_ε_hom (f : G →* H) : (Functor.LaxMonoidal.ε (restrict f)).hom = 𝟙 _ := rfl

@[simp]
lemma restrict_μ_hom (f : G →* H) (X Y : Action (ModuleCat.{0} ℂ) H) :
    (Functor.LaxMonoidal.μ (restrict f) X Y).hom = 𝟙 _ := rfl

@[simp]
lemma restrict_η_hom (f : G →* H) : (Functor.OplaxMonoidal.η (restrict f)).hom = 𝟙 _ := rfl

@[simp]
lemma restrict_δ_hom (f : G →* H) (X Y : Action (ModuleCat.{0} ℂ) H) :
    (Functor.OplaxMonoidal.δ (restrict f) X Y).hom = 𝟙 _ := rfl

/-- Restriction along a monoid hom is a symmetric (braided) tensor functor. -/
noncomputable instance restrictBraided (f : G →* H) : (restrict f).Braided where
  braided _ _ := by apply Action.Hom.ext; simp

/-- Restriction along a monoid hom is `ℂ`-linear. -/
instance restrictLinear (f : G →* H) : (restrict f).Linear ℂ :=
  inferInstanceAs ((Action.res (ModuleCat.{0} ℂ) f).Linear ℂ)

/-- Restriction along a monoid hom is additive. -/
instance restrictAdditive (f : G →* H) : (restrict f).Additive :=
  inferInstanceAs ((Action.res (ModuleCat.{0} ℂ) f).Additive)

end Restrict

section Involution

variable {G : Type} [Group G]

/-- Restriction along a monoid isomorphism is an equivalence (so it is exact). -/
instance restrictIsEquivalence (a : G ≃* G) : (restrict a.toMonoidHom).IsEquivalence :=
  (Action.resEquiv (ModuleCat.{0} ℂ) a).isEquivalence_functor

/-- `a^* a^* ≅ 1` for an involutive automorphism `a`. -/
noncomputable def resInvIso (a : G ≃* G) (ha : ∀ g, a (a g) = g) :
    restrict a.toMonoidHom ⋙ restrict a.toMonoidHom ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => Action.mkIso (Iso.refl X.V) (fun g => by simp [ha])) (by
    intros; apply Action.Hom.ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp]
lemma resInvIso_hom_app_hom (a : G ≃* G) (ha : ∀ g, a (a g) = g) (X : Action (ModuleCat ℂ) G) :
    ((resInvIso a ha).hom.app X).hom = 𝟙 _ := rfl

@[simp]
lemma resInvIso_inv_app_hom (a : G ≃* G) (ha : ∀ g, a (a g) = g) (X : Action (ModuleCat ℂ) G) :
    ((resInvIso a ha).inv.app X).hom = 𝟙 _ := rfl

/-- The `ℂ`-linear tensor involution `a^*` of `Rep_ℂ(G)` induced by an involutive automorphism
`a` of `G`. -/
noncomputable def resInvolution (a : G ≃* G) (ha : ∀ g, a (a g) = g) :
    TensorInvolution ℂ (RingHom.id ℂ) (Action (ModuleCat.{0} ℂ) G) where
  toFunctor := restrict a.toMonoidHom
  map_smul _ _ := rfl
  iso := resInvIso a ha
  isMonoidal_iso := ⟨by apply Action.Hom.ext; rfl, fun X Y => by
    apply Action.Hom.ext
    change 𝟙 (X.V ⊗ Y.V) = (𝟙 X.V ⊗ₘ 𝟙 Y.V) ≫ 𝟙 _
    simp⟩
  iso_hom_app_obj _ := rfl

end Involution

section ConjInvolution

/-- The identity `V → V̄` of underlying additive groups. -/
def _root_.ModuleCat.toConj (X : ModuleCat.{0} ℂ) : X ≃+ ModuleCat.conj.obj X := AddEquiv.refl _

/-- `V → V̄` is antilinear. -/
lemma _root_.ModuleCat.toConj_smul (X : ModuleCat.{0} ℂ) (c : ℂ) (x : X) :
    ModuleCat.toConj X (c • x) = starRingEnd ℂ c • ModuleCat.toConj X x := by
  change c • x = starRingEnd ℂ (starRingEnd ℂ c) • x
  rw [Complex.conj_conj]

/-- `x ⊗ y ↦ x ⊗ y`, `V ⊗ W → ι (ι V ⊗ ι W)` (the inverse of `μ` for `ι`, up to `ιι ≅ 1`). -/
noncomputable def _root_.ModuleCat.conjTensorHom (X Y : ModuleCat.{0} ℂ) :
    X ⊗ Y ⟶ ModuleCat.conj.obj (ModuleCat.conj.obj X ⊗ ModuleCat.conj.obj Y) :=
  ModuleCat.semilinearMapAddEquiv (starRingEnd ℂ) _ _ <| TensorProduct.lift <|
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (starRingEnd ℂ)
      (fun (x : X) (y : Y) => ModuleCat.toConj X x ⊗ₜ[ℂ] ModuleCat.toConj Y y)
      (fun _ _ _ => by rw [map_add, TensorProduct.add_tmul])
      (fun c x y => by rw [ModuleCat.toConj_smul, TensorProduct.smul_tmul'])
      (fun _ _ _ => by rw [map_add, TensorProduct.tmul_add])
      (fun c x y => by rw [ModuleCat.toConj_smul, TensorProduct.tmul_smul])

set_option backward.isDefEq.respectTransparency false in
/-- The unit map `ε : ℂ → ι ℂ` (`c ↦ c̄`) of `ι` is invertible. -/
theorem _root_.ModuleCat.isIso_conj_ε : IsIso (ε ModuleCat.conj) :=
  ⟨ModuleCat.conj.map (ε ModuleCat.conj) ≫ (ModuleCat.conjFamily.e ()).hom.app _, by
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    change (ε ModuleCat.conj).hom ((ε ModuleCat.conj).hom c) = c
    rw [ModuleCat.restrictScalars_η, ModuleCat.restrictScalars_η, Complex.conj_conj], by
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    change (ε ModuleCat.conj).hom ((ε ModuleCat.conj).hom c) = c
    rw [ModuleCat.restrictScalars_η, ModuleCat.restrictScalars_η, Complex.conj_conj]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The tensor map `μ : ι V ⊗ ι W → ι (V ⊗ W)` of `ι` is invertible. -/
theorem _root_.ModuleCat.isIso_conj_μ (X Y : ModuleCat.{0} ℂ) : IsIso (μ ModuleCat.conj X Y) :=
  ⟨ModuleCat.conj.map (ModuleCat.conjTensorHom X Y) ≫ (ModuleCat.conjFamily.e ()).hom.app _, by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.restrictScalars_μ_tmul]
    rfl, by
    ext t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact ModuleCat.restrictScalars_μ_tmul _ _ _ _ _
    | add a b ha hb => simp only [map_add, ha, hb]⟩

/-- `ι` is a symmetric (braided) tensor functor: Mathlib's lax monoidal `restrictScalars` with `ε`,
`μ` invertible. Data of `conjInvolution`, not an instance
(no second lax path on `restrictScalars`). -/
@[instance_reducible]
noncomputable def _root_.ModuleCat.conjBraided : ModuleCat.conj.Braided :=
  haveI := ModuleCat.isIso_conj_ε
  haveI := ModuleCat.isIso_conj_μ
  letI := Functor.Monoidal.ofLaxMonoidal ModuleCat.conj
  { braided := ModuleCat.conjFamily.map_braiding () }

set_option backward.isDefEq.respectTransparency false in
/-- The canonical involution `ι` of `Vect_ℂ` as an antilinear tensor involution: `ι V = V̄`,
`ι(c f) = c̄ ι(f)`, with `ιι ≅ 1` the identity of underlying spaces. -/
noncomputable def _root_.ModuleCat.conjInvolution :
    TensorInvolution ℂ (starRingEnd ℂ) (ModuleCat.{0} ℂ) :=
  letI := ModuleCat.conjBraided
  { toFunctor := ModuleCat.conj
    map_smul := fun c f => by
      ext x
      change c • f.hom x = starRingEnd ℂ (starRingEnd ℂ c) • f.hom x
      rw [Complex.conj_conj]
    iso := ModuleCat.conjFamily.e ()
    isMonoidal_iso := ModuleCat.conjFamily.isMonoidal_e ()
    iso_hom_app_obj := fun _ => rfl }

end ConjInvolution

section ConjAction

variable (G : Type) [Monoid G]

/-- Pointwise conjugation `(V, ρ) ↦ (V̄, ρ̄)` of `Rep_ℂ(G)` (Mathlib's `mapAction` of `ι`). -/
noncomputable abbrev conjAction : Action (ModuleCat.{0} ℂ) G ⥤ Action (ModuleCat.{0} ℂ) G :=
  ModuleCat.conj.mapAction G

set_option backward.isDefEq.respectTransparency false in
/-- `ι` on `Rep_ℂ(G)` is braided (from `ModuleCat.conjBraided`). -/
@[instance_reducible]
noncomputable def conjActionBraided : (conjAction G).Braided :=
  letI := ModuleCat.conjBraided
  { braided := fun X Y => Action.Hom.ext (ModuleCat.conjBraided.braided X.V Y.V) }

set_option backward.isDefEq.respectTransparency false in
/-- The antilinear tensor involution `σ = ι` (pointwise conjugation) of `Rep_ℂ(G)`. -/
noncomputable def conjActionInvolution :
    TensorInvolution ℂ (starRingEnd ℂ) (Action (ModuleCat.{0} ℂ) G) :=
  letI := ModuleCat.conjBraided
  letI := conjActionBraided G
  { toFunctor := conjAction G
    additive := ⟨fun {_ _ f g} =>
      Action.Hom.ext (ModuleCat.conj.map_add (f := f.hom) (g := g.hom))⟩
    map_smul := fun c f => Action.Hom.ext (ModuleCat.conjInvolution.map_smul c f.hom)
    preservesFiniteLimits := inferInstanceAs (PreservesFiniteLimits (ModuleCat.conj.mapAction G))
    preservesFiniteColimits :=
      inferInstanceAs (PreservesFiniteColimits (ModuleCat.conj.mapAction G))
    iso := NatIso.ofComponents
      (fun X => Action.mkIso ((ModuleCat.conjFamily.e ()).app X.V)
        (fun g => ((ModuleCat.conjFamily.e ()).hom.naturality (X.ρ g)).symm))
      (fun f => Action.Hom.ext ((ModuleCat.conjFamily.e ()).hom.naturality f.hom))
    isMonoidal_iso := ⟨Action.Hom.ext ModuleCat.conjInvolution.isMonoidal_iso.unit,
      fun X Y => Action.Hom.ext (ModuleCat.conjInvolution.isMonoidal_iso.tensor X.V Y.V)⟩
    iso_hom_app_obj := fun _ => rfl }

end ConjAction

section Model

/-- The finite torus `μ₃ × μ₃`. -/
abbrev G₀ : Type := Multiplicative (ZMod 3) × Multiplicative (ZMod 3)

/-- Model: the `ℂ`-linear Cartan involution `C^* : (V, ρ) ↦ (V, ρ ∘ inv)` of `Rep_ℂ(μ₃ × μ₃)`. -/
noncomputable def cartanInvolution :
    TensorInvolution ℂ (RingHom.id ℂ) (Action (ModuleCat.{0} ℂ) G₀) :=
  resInvolution (MulEquiv.inv G₀) inv_inv

set_option backward.isDefEq.respectTransparency false in
/-- Model: the `ℂ`-linear Cartan involution `C^*` of `Rep_ℂ(μ₃ × μ₃)` (not isomorphic to the
identity: it sends a character `χ` to `χ⁻¹ ≠ χ`) commutes, with `κ = 1`, with the ANTILINEAR
involution `σ = ι` (pointwise conjugation `(V, ρ) ↦ (V̄, ρ̄)`), so `τ = C^* σ`,
`(V, ρ) ↦ (V̄, ρ̄ ∘ inv)`, is a new real structure (Simpson §6, p. 72). -/
noncomputable def cartanConjCommutation :
    cartanInvolution.Commutation (conjActionInvolution G₀) where
  κ := NatIso.ofComponents (fun X => Action.mkIso (Iso.refl _) (fun _ => rfl))
    (fun _ => Action.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  isMonoidal_κ := ⟨by
      apply Action.Hom.ext
      simp [cartanInvolution, resInvolution, conjActionInvolution]; rfl,
    fun X Y => by
      apply Action.Hom.ext
      simp [cartanInvolution, resInvolution, conjActionInvolution]; rfl⟩
  first_eq_middle _ := by
    apply Action.Hom.ext
    simp [cartanInvolution, resInvolution, conjActionInvolution]; rfl
  second_eq_middle _ := by
    apply Action.Hom.ext
    simp [cartanInvolution, resInvolution, conjActionInvolution]; rfl

end Model

/-- Two endofunctors `T`, `S` of a category with `TT ≅ 1`, `SS ≅ 1` and `TS ≅ ST`, as for two
commuting involutions, written out objectwise. -/
structure CommutingSquares (C : Type u₁) [Category.{v₁} C] where
  T : C ⥤ C
  S : C ⥤ C
  a : ∀ X, T.obj (T.obj X) ≅ X
  b : ∀ X, S.obj (S.obj X) ≅ X
  c : ∀ X, T.obj (S.obj X) ≅ S.obj (T.obj X)
  naturality_a : ∀ {X Y : C} (f : X ⟶ Y), T.map (T.map f) ≫ (a Y).hom = (a X).hom ≫ f
  naturality_b : ∀ {X Y : C} (f : X ⟶ Y), S.map (S.map f) ≫ (b Y).hom = (b X).hom ≫ f
  naturality_c : ∀ {X Y : C} (f : X ⟶ Y),
    T.map (S.map f) ≫ (c Y).hom = (c X).hom ≫ S.map (T.map f)
  a_obj : ∀ X, (a (T.obj X)).hom = T.map (a X).hom
  b_obj : ∀ X, (b (S.obj X)).hom = S.map (b X).hom
  first_eq_middle : ∀ X, (c (T.obj (S.obj X))).hom ≫ S.map (a (S.obj X)).hom ≫ (b X).hom =
    T.map (c (S.obj X)).inv ≫ (a (S.obj (S.obj X))).hom ≫ (b X).hom
  second_eq_middle : ∀ X, T.map (S.map (c X).hom) ≫ T.map (b (T.obj X)).hom ≫ (a X).hom =
    T.map (c (S.obj X)).inv ≫ (a (S.obj (S.obj X))).hom ≫ (b X).hom

namespace CommutingSquares

variable {C : Type u₁} [Category.{v₁} C] (D : CommutingSquares C)

@[reassoc]
theorem a_nat {X Y : C} (f : X ⟶ Y) : D.T.map (D.T.map f) ≫ (D.a Y).hom = (D.a X).hom ≫ f :=
  D.naturality_a f

@[reassoc]
theorem b_nat {X Y : C} (f : X ⟶ Y) : D.S.map (D.S.map f) ≫ (D.b Y).hom = (D.b X).hom ≫ f :=
  D.naturality_b f

@[reassoc]
theorem c_nat {X Y : C} (f : X ⟶ Y) :
    D.T.map (D.S.map f) ≫ (D.c Y).hom = (D.c X).hom ≫ D.S.map (D.T.map f) :=
  D.naturality_c f

@[reassoc]
theorem c_inv_nat {X Y : C} (f : X ⟶ Y) :
    D.S.map (D.T.map f) ≫ (D.c Y).inv = (D.c X).inv ≫ D.T.map (D.S.map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, D.c_nat, Iso.inv_hom_id_assoc]

theorem T_injective {X Y : C} {f g : X ⟶ Y} (h : D.T.map f = D.T.map g) : f = g := by
  have hf := D.a_nat f
  rw [h, D.a_nat g] at hf
  exact ((cancel_epi _).1 hf).symm

/-- The two isomorphisms `TSS ≅ T` agree. -/
@[reassoc]
theorem b_square (X : C) : (D.c (D.S.obj X)).hom ≫ D.S.map (D.c X).hom ≫ (D.b (D.T.obj X)).hom =
    D.T.map (D.b X).hom := by
  have h := D.second_eq_middle X
  rw [← D.a_nat (D.b X).hom] at h
  simp only [← Functor.map_comp, ← Category.assoc] at h
  rw [D.T_injective ((cancel_mono _).1 h), Iso.hom_inv_id_assoc]

/-- The two isomorphisms `STT ≅ S` agree. -/
@[reassoc]
theorem a_square (X : C) : (D.c (D.T.obj X)).inv ≫ D.T.map (D.c X).inv ≫ (D.a (D.S.obj X)).hom =
    D.S.map (D.a X).hom := by
  have h : ∀ Z, (D.c (D.T.obj (D.S.obj Z))).inv ≫ D.T.map (D.c (D.S.obj Z)).inv ≫
      (D.a (D.S.obj (D.S.obj Z))).hom = D.S.map (D.a (D.S.obj Z)).hom := fun Z => by
    have := D.first_eq_middle Z
    simp only [← Category.assoc] at this
    rw [← (cancel_mono _).1 this, Iso.inv_hom_id_assoc]
  rw [← cancel_epi (D.S.map (D.T.map (D.T.map (D.b X).hom)))]
  rw [D.c_inv_nat_assoc, ← D.T.map_comp_assoc, D.c_inv_nat, D.T.map_comp_assoc, D.a_nat,
    ← D.S.map_comp, D.a_nat, D.S.map_comp, ← h (D.S.obj X)]
  simp

/-- The isomorphism `TSTS ≅ TTSS ≅ 1`. -/
def e (X : C) : D.T.obj (D.S.obj (D.T.obj (D.S.obj X))) ≅ X :=
  D.T.mapIso (D.c (D.S.obj X)).symm ≪≫ D.a (D.S.obj (D.S.obj X)) ≪≫ D.b X

theorem e_hom (X : C) : (D.e X).hom =
    D.T.map (D.c (D.S.obj X)).inv ≫ (D.a (D.S.obj (D.S.obj X))).hom ≫ (D.b X).hom :=
  rfl

theorem e_nat {X Y : C} (f : X ⟶ Y) : D.T.map (D.S.map (D.T.map (D.S.map f))) ≫ (D.e Y).hom =
    (D.e X).hom ≫ f := by
  rw [e_hom, e_hom, ← D.T.map_comp_assoc, D.c_inv_nat, D.T.map_comp_assoc, D.a_nat_assoc, D.b_nat]
  simp only [Category.assoc]

theorem e_obj (X : C) : (D.e (D.T.obj (D.S.obj X))).hom = D.T.map (D.S.map (D.e X).hom) := by
  have hb : (D.b (D.T.obj (D.S.obj X))).hom = D.S.map (D.c (D.S.obj X)).inv ≫
      (D.c (D.S.obj (D.S.obj X))).inv ≫ D.T.map (D.S.map (D.b X).hom) := by
    rw [← D.b_obj, ← D.b_square]
    simp [← Functor.map_comp_assoc]
  rw [e_hom, e_hom, hb, D.S.map_comp, D.S.map_comp, ← D.a_square]
  simp only [Functor.map_comp, Category.assoc]
  rw [← D.T.map_comp_assoc (D.S.map _), D.c_inv_nat, D.T.map_comp_assoc, ← D.a_obj,
    D.a_nat_assoc, D.a_nat_assoc]

/-- The two isomorphisms `(TS)TT ≅ TS` agree. -/
theorem a_square_comp (X : C) : D.T.map (D.c (D.T.obj X)).inv ≫
    D.T.map (D.T.map (D.c X).inv) ≫ (D.a (D.T.obj (D.S.obj X))).hom =
      D.T.map (D.S.map (D.a X).hom) := by
  rw [D.a_obj, ← D.a_square, Functor.map_comp, Functor.map_comp]

/-- The two isomorphisms `(TS)SS ≅ TS` agree. -/
theorem b_square_comp (X : C) : (D.c (D.S.obj (D.S.obj X))).hom ≫
    D.S.map (D.c (D.S.obj X)).hom ≫ (D.b (D.T.obj (D.S.obj X))).hom =
      D.T.map (D.S.map (D.b X).hom) := by
  rw [D.b_square, D.b_obj]

/-- The two isomorphisms `T(TS)(TS) ≅ T` agree. -/
theorem e_square_left (X : C) : D.T.map (D.c (D.T.obj (D.S.obj X))).hom ≫
    D.T.map (D.S.map (D.T.map (D.c X).hom)) ≫ (D.e (D.T.obj X)).hom = D.T.map (D.e X).hom := by
  have hb : D.S.map (D.c X).hom ≫ (D.b (D.T.obj X)).hom =
      (D.c (D.S.obj X)).inv ≫ D.T.map (D.b X).hom := by
    rw [← D.b_square, Iso.inv_hom_id_assoc]
  rw [e_hom, e_hom, ← D.T.map_comp_assoc, ← D.c_nat, ← D.T.map_comp_assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, D.a_nat_assoc, hb, Functor.map_comp, Functor.map_comp,
    ← D.a_obj, D.a_nat_assoc]

/-- The two isomorphisms `S(TS)(TS) ≅ S` agree. -/
theorem e_square_right (X : C) : (D.c (D.S.obj (D.T.obj (D.S.obj X)))).inv ≫
    D.T.map (D.S.map (D.c (D.S.obj X)).inv) ≫ (D.e (D.S.obj X)).hom = D.S.map (D.e X).hom := by
  rw [e_hom, e_hom, ← D.c_inv_nat_assoc, D.a_square_assoc, D.b_obj, Functor.map_comp,
    Functor.map_comp]

/-- The six hexagons for `T`, `S` and `TS`: the two ways to reverse a word in the three agree. -/
theorem hexagons (X : C) :
    (D.T.map (D.S.map (D.c X).inv) ≫ D.T.map (D.c (D.S.obj X)).inv ≫
        D.T.map (D.c (D.S.obj X)).hom = (D.c (D.S.obj (D.T.obj X))).hom ≫
      D.S.map (D.T.map (D.c X).inv) ≫ (D.c (D.T.obj (D.S.obj X))).inv) ∧
    (D.S.map (D.T.map (D.c X).inv) ≫ (D.c (D.T.obj (D.S.obj X))).inv ≫
        D.T.map (D.c (D.S.obj X)).inv = (D.c (D.S.obj (D.T.obj X))).inv ≫
      D.T.map (D.S.map (D.c X).inv) ≫ D.T.map (D.c (D.S.obj X)).inv) ∧
    (D.T.map (D.S.map (D.c X).hom) ≫ (D.c (D.S.obj (D.T.obj X))).hom ≫
        D.S.map (D.T.map (D.c X).inv) = D.T.map (D.c (D.S.obj X)).inv ≫
      D.T.map (D.c (D.S.obj X)).hom ≫ (D.c (D.T.obj (D.S.obj X))).hom) ∧
    (D.T.map (D.c (D.S.obj X)).hom ≫ (D.c (D.T.obj (D.S.obj X))).hom ≫
        D.S.map (D.T.map (D.c X).hom) = D.T.map (D.c (D.S.obj X)).hom ≫
      D.T.map (D.S.map (D.c X).hom) ≫ (D.c (D.S.obj (D.T.obj X))).hom) ∧
    (D.S.map (D.T.map (D.c X).hom) ≫ (D.c (D.S.obj (D.T.obj X))).inv ≫
        D.T.map (D.S.map (D.c X).inv) = (D.c (D.T.obj (D.S.obj X))).inv ≫
      D.T.map (D.c (D.S.obj X)).inv ≫ D.T.map (D.c (D.S.obj X)).hom) ∧
    (D.T.map (D.c (D.S.obj X)).inv ≫ D.T.map (D.c (D.S.obj X)).hom ≫
        D.T.map (D.S.map (D.c X).hom) = (D.c (D.T.obj (D.S.obj X))).hom ≫
      D.S.map (D.T.map (D.c X).hom) ≫ (D.c (D.S.obj (D.T.obj X))).inv) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [D.c_inv_nat, Iso.hom_inv_id_assoc]
    simp [← Functor.map_comp]
  · rw [D.c_inv_nat_assoc]
  · rw [← D.c_nat]
    simp [← Functor.map_comp, ← Functor.map_comp_assoc]
  · rw [D.c_nat]
  · rw [D.c_inv_nat_assoc]
    simp [← Functor.map_comp]
  · rw [← D.c_nat_assoc]
    simp [← Functor.map_comp_assoc]

end CommutingSquares

section Triple

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [CategoryTheory.Linear k C] [MonoidalCategory C] [BraidedCategory C] {ρ : k →+* k}
  {θ : TensorInvolution k (RingHom.id k) C} {σ : TensorInvolution k ρ C}

/-- The squares of commuting involutions. -/
def squares (c : θ.Commutation σ) : CommutingSquares C where
  T := θ.toFunctor
  S := σ.toFunctor
  a X := θ.iso.app X
  b X := σ.iso.app X
  c X := c.κ.app X
  naturality_a f := θ.iso.hom.naturality f
  naturality_b f := σ.iso.hom.naturality f
  naturality_c f := c.κ.hom.naturality f
  a_obj := θ.iso_hom_app_obj
  b_obj := σ.iso_hom_app_obj
  first_eq_middle := c.first_eq_middle
  second_eq_middle := c.second_eq_middle

/-- The functors `θ`, `σ` and `τ = θσ`. -/
abbrev tripleV (θ : TensorInvolution k (RingHom.id k) C) (σ : TensorInvolution k ρ C) :
    Fin 3 → C ⥤ C
  | 0 => θ.toFunctor
  | 1 => σ.toFunctor
  | 2 => σ.toFunctor ⋙ θ.toFunctor

/-- The isomorphism `ττ = θσθσ ≅ θθσσ ≅ 1`. -/
def tripleE (c : θ.Commutation σ) :
    (σ.toFunctor ⋙ θ.toFunctor) ⋙ (σ.toFunctor ⋙ θ.toFunctor) ≅ 𝟭 C :=
  NatIso.ofComponents (squares c).e (squares c).e_nat

/-- The isomorphism `τθ = θσθ ≅ θθσ = θτ`. -/
def tripleκ₀ (c : θ.Commutation σ) :
    θ.toFunctor ⋙ (σ.toFunctor ⋙ θ.toFunctor) ≅ (σ.toFunctor ⋙ θ.toFunctor) ⋙ θ.toFunctor :=
  NatIso.ofComponents (fun X => θ.toFunctor.mapIso (c.κ.symm.app X))
    fun f => by simpa using congrArg θ.toFunctor.map (c.κ.inv.naturality f)

/-- The isomorphism `τσ = θσσ ≅ σθσ = στ`. -/
def tripleκ₁ (c : θ.Commutation σ) :
    σ.toFunctor ⋙ (σ.toFunctor ⋙ θ.toFunctor) ≅ (σ.toFunctor ⋙ θ.toFunctor) ⋙ σ.toFunctor :=
  NatIso.ofComponents (fun X => c.κ.app (σ.toFunctor.obj X))
    fun f => c.κ.hom.naturality (σ.toFunctor.map f)

theorem isMonoidal_tripleE (c : θ.Commutation σ) : NatTrans.IsMonoidal (tripleE c).hom := by
  have := c.isMonoidal_κ
  have h : (tripleE c).hom = (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft σ.toFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight c.κ.inv θ.toFunctor ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft σ.toFunctor θ.iso.hom ≫
          (Functor.rightUnitor _).hom) ≫ σ.iso.hom := by
    ext X
    simp [tripleE, CommutingSquares.e, squares]
  rw [h]
  infer_instance

theorem isMonoidal_tripleκ₀ (c : θ.Commutation σ) : NatTrans.IsMonoidal (tripleκ₀ c).hom := by
  have := c.isMonoidal_κ
  have h : (tripleκ₀ c).hom =
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight c.κ.inv θ.toFunctor := by
    ext X
    simp [tripleκ₀]
  rw [h]
  infer_instance

theorem isMonoidal_tripleκ₁ (c : θ.Commutation σ) : NatTrans.IsMonoidal (tripleκ₁ c).hom := by
  have := c.isMonoidal_κ
  have h : (tripleκ₁ c).hom =
      Functor.whiskerLeft σ.toFunctor c.κ.hom ≫ (Functor.associator _ _ _).inv := by
    ext X
    simp [tripleκ₁]
  rw [h]
  infer_instance

/-- The triple `(θ, σ, θσ)` of commuting involutions. -/
def triple (c : θ.Commutation σ) : InvolutionFamily (Fin 3) C where
  v := tripleV θ σ
  laxMonoidal
    | 0 => inferInstanceAs θ.toFunctor.LaxMonoidal
    | 1 => inferInstanceAs σ.toFunctor.LaxMonoidal
    | 2 => inferInstanceAs (σ.toFunctor ⋙ θ.toFunctor).LaxMonoidal
  map_braiding
    | 0 => Functor.LaxBraided.braided (F := θ.toFunctor)
    | 1 => Functor.LaxBraided.braided (F := σ.toFunctor)
    | 2 => Functor.LaxBraided.braided (F := σ.toFunctor ⋙ θ.toFunctor)
  e
    | 0 => θ.iso
    | 1 => σ.iso
    | 2 => tripleE c
  isMonoidal_e
    | 0 => θ.isMonoidal_iso
    | 1 => σ.isMonoidal_iso
    | 2 => isMonoidal_tripleE c
  e_hom_app_obj
    | 0 => θ.iso_hom_app_obj
    | 1 => σ.iso_hom_app_obj
    | 2 => (squares c).e_obj
  κ
    | 0, 0 => Iso.refl _
    | 0, 1 => c.κ.symm
    | 0, 2 => tripleκ₀ c
    | 1, 0 => c.κ
    | 1, 1 => Iso.refl _
    | 1, 2 => tripleκ₁ c
    | 2, 0 => (tripleκ₀ c).symm
    | 2, 1 => (tripleκ₁ c).symm
    | 2, 2 => Iso.refl _
  isMonoidal_κ
    | 0, 0 => inferInstanceAs (NatTrans.IsMonoidal (𝟙 (θ.toFunctor ⋙ θ.toFunctor)))
    | 0, 1 => have := c.isMonoidal_κ; inferInstanceAs (NatTrans.IsMonoidal c.κ.inv)
    | 0, 2 => isMonoidal_tripleκ₀ c
    | 1, 0 => c.isMonoidal_κ
    | 1, 1 => inferInstanceAs (NatTrans.IsMonoidal (𝟙 (σ.toFunctor ⋙ σ.toFunctor)))
    | 1, 2 => isMonoidal_tripleκ₁ c
    | 2, 0 => have := isMonoidal_tripleκ₀ c; inferInstanceAs (NatTrans.IsMonoidal (tripleκ₀ c).inv)
    | 2, 1 => have := isMonoidal_tripleκ₁ c; inferInstanceAs (NatTrans.IsMonoidal (tripleκ₁ c).inv)
    | 2, 2 => inferInstanceAs (NatTrans.IsMonoidal
      (𝟙 ((σ.toFunctor ⋙ θ.toFunctor) ⋙ (σ.toFunctor ⋙ θ.toFunctor))))
  κ_self
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  κ_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  κ_e
    | 0, 1, _ => (squares c).a_square
    | 1, 0, _ => (squares c).b_square
    | 0, 2, _ => (squares c).a_square_comp
    | 2, 0, _ => (squares c).e_square_left
    | 1, 2, _ => (squares c).b_square_comp
    | 2, 1, _ => (squares c).e_square_right
    | 0, 0, h => absurd rfl h
    | 1, 1, h => absurd rfl h
    | 2, 2, h => absurd rfl h
  κ_κ i j k hij hjk hik X := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := (squares c).hexagons X
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik |
        exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆

/-- Characterisation: commuting involutions `θ`, `σ` make `(θ, σ, θσ)` a Cartan triple, with
`η = 1` (Simpson §6, p. 72: `τ = Cσ` is an involution). -/
def tripleCartan (c : θ.Commutation σ) : (triple c).Cartan where
  η := Iso.refl _
  isMonoidal_η := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (σ.toFunctor ⋙ θ.toFunctor)))
  η_e X := by
    change ((squares c).e X).hom = 𝟙 _ ≫ θ.toFunctor.map (σ.toFunctor.map (𝟙 _) ≫
      c.κ.inv.app (σ.toFunctor.obj X)) ≫ θ.iso.hom.app _ ≫ σ.iso.hom.app X
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
    rfl
  η_κ_zero X := by
    change θ.toFunctor.map (c.κ.inv.app X) ≫ θ.toFunctor.map (𝟙 _) =
      𝟙 _ ≫ θ.toFunctor.map (c.κ.inv.app X)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  η_κ_one X := by
    change c.κ.hom.app (σ.toFunctor.obj X) ≫ σ.toFunctor.map (𝟙 _) ≫
      c.κ.inv.app (σ.toFunctor.obj X) = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (c.κ.hom_inv_id_app _)

end Triple

section AntilinearCartan

/-- Model: the Cartan triple `v = (C^*, σ, τ)` of `Rep_ℂ(μ₃ × μ₃)` (Simpson p. 87, `ι = Fin 3`):
`C^* = cartanInvolution` (linear), `σ = conjActionInvolution G₀` and `τ = C^* σ` (antilinear,
real structures). -/
noncomputable def antilinearCartanFamily :
    InvolutionFamily (Fin 3) (Action (ModuleCat.{0} ℂ) G₀) :=
  triple cartanConjCommutation

/-- Model: the Cartan datum `η = 1 : τ ≅ σ ⋙ C^*` of the antilinear triple on `Rep_ℂ(μ₃ × μ₃)`
(Simpson p. 87: `τ = Cσ`). -/
noncomputable def antilinearCartanEta : antilinearCartanFamily.Cartan :=
  tripleCartan cartanConjCommutation

/-- Model: the triple `v = (1, ι, ι)` of `Vect_ℂ` (Simpson p. 87, `v` on `Vect`). -/
noncomputable def conjCartanFamily : InvolutionFamily (Fin 3) (ModuleCat.{0} ℂ) :=
  triple (idCommutation ModuleCat.conjInvolution)

/-- Model: the Cartan datum `η = 1 : ι ≅ ι ⋙ 1` of `(1, ι, ι)` on `Vect_ℂ`. -/
noncomputable def conjCartanEta : conjCartanFamily.Cartan :=
  tripleCartan (idCommutation ModuleCat.conjInvolution)

/-- The forgetful functor intertwines `(C^*, σ, τ)` with `(1, ι, ι)` on the nose. -/
lemma forget_antilinearCartanV (i : Fin 3) :
    antilinearCartanFamily.v i ⋙ Action.forget (ModuleCat.{0} ℂ) G₀ =
      Action.forget (ModuleCat.{0} ℂ) G₀ ⋙ conjCartanFamily.v i := by
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Model: the forgetful fibre functor `ω : Rep_ℂ(μ₃ × μ₃) ⥤ Vect_ℂ` with its canonical
`v`-structure `ψ_i = 1` from `(C^*, σ, τ)` to `(1, ι, ι)` (Simpson p. 87). -/
noncomputable def forgetAntilinearCartanVStructure :
    (Action.forget (ModuleCat.{0} ℂ) G₀).VStructure antilinearCartanFamily conjCartanFamily where
  ψ i := eqToIso (forget_antilinearCartanV i)
  isMonoidal_ψ i := by
    fin_cases i <;>
    exact ⟨ModuleCat.hom_ext (LinearMap.ext fun _ => rfl), fun X Y => by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro m n
      rfl⟩
  map_e i X := by
    fin_cases i <;> exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  comm i j _ X := by
    fin_cases i <;> fin_cases j <;> exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Model: the forgetful `v`-structure is Cartan along `antilinearCartanEta` and
`conjCartanEta` (`ψ^τ` is the composite of `ψ^σ` and `ψ^C`). -/
theorem forgetAntilinearCartanVStructure_isCartan :
    forgetAntilinearCartanVStructure.IsCartan antilinearCartanEta conjCartanEta := fun _ =>
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

end AntilinearCartan

section Conj

/-- Characterisation: `ι` is antilinear, `ι(c f) = c̄ ι(f)` (`ι V = V̄`, not `V`). -/
theorem conj_map_smul {V W : ModuleCat.{0} ℂ} (c : ℂ) (f : V ⟶ W) :
    ModuleCat.conj.map (c • f) = starRingEnd ℂ c • ModuleCat.conj.map f := by
  ext x
  change c • f.hom x = starRingEnd ℂ (starRingEnd ℂ c) • f.hom x
  simp

/-- Characterisation: a real structure `φ_σ : ωσ ≅ ιω` is, on underlying vector spaces, a family
of antilinear maps `ω(σX) → ω(X)`. -/
theorem realStructure_map_smul {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [CategoryTheory.Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
    {ω : FiberFunctorWithValues ℂ C (ModuleCat.{0} ℂ)} {σ : TensorInvolution ℂ (starRingEnd ℂ) C}
    (φ : ω.RealStructure σ) (X : C) (c : ℂ) (v : ω.toFunctor.obj (σ.toFunctor.obj X)) :
    ((φ.ψ ()).hom.app X).hom (c • v) =
      (starRingEnd ℂ c • (show ω.toFunctor.obj X from ((φ.ψ ()).hom.app X).hom v) :
        ω.toFunctor.obj X) :=
  ((φ.ψ ()).hom.app X).hom.map_smul c v

/-- The identity of `Vect_ℂ`, a fibre functor. -/
abbrev idFiber : FiberFunctorWithValues ℂ (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) :=
  { toFunctor := 𝟭 _ }

set_option backward.isDefEq.respectTransparency false in
/-- Degenerate: `Vect_ℂ` with `σ = ι` (real form `Vect_ℝ`, the trivial group) and the identity
fibre functor has the real structure `φ_σ = 1`. -/
theorem nonempty_realStructure_idFiber :
    Nonempty (idFiber.RealStructure ModuleCat.conjInvolution) :=
  ⟨{ ψ := fun _ => Functor.rightUnitor ModuleCat.conj ≪≫ (Functor.leftUnitor ModuleCat.conj).symm
     isMonoidal_ψ := fun _ => ⟨by
         refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
         rfl,
       fun X Y => by
         apply ModuleCat.MonoidalCategory.tensor_ext
         intro m n
         rfl⟩
     map_e := fun _ X => rfl
     comm := fun i j h => absurd (Subsingleton.elim i j) h }⟩

/-- Non-instance: there is no natural linear identification `V ≅ V̄`, so the identity functor
of vector spaces has no `v`-structure from the trivial family to conjugation. -/
theorem isEmpty_vStructure_id_trivial_conj :
    IsEmpty ((𝟭 (ModuleCat.{0} ℂ)).VStructure (InvolutionFamily.trivial Unit _)
      ModuleCat.conjFamily) := by
  refine ⟨fun S => ?_⟩
  let V := ModuleCat.of ℂ ℂ
  let one : V := (1 : ℂ)
  have hnat : (show ℂ from ((S.ψ ()).hom.app V).hom (Complex.I • one)) =
      Complex.I * (show ℂ from ((S.ψ ()).hom.app V).hom one) := by
    exact congrArg (fun g => g.hom one) ((S.ψ ()).hom.naturality (Complex.I • 𝟙 V))
  have hlin : (show ℂ from ((S.ψ ()).hom.app V).hom (Complex.I • one)) =
      starRingEnd ℂ Complex.I * (show ℂ from ((S.ψ ()).hom.app V).hom one) := by
    exact LinearMap.map_smul ((S.ψ ()).hom.app V).hom Complex.I one
  rw [hlin, Complex.conj_I] at hnat
  have hy : (show ℂ from ((S.ψ ()).hom.app V).hom one) = 0 := by
    have h2 : (2 * Complex.I) * (show ℂ from ((S.ψ ()).hom.app V).hom one) = 0 := by
      linear_combination -hnat
    rcases mul_eq_zero.1 h2 with h | h
    · simp [Complex.I_ne_zero] at h
    · exact h
  have h0 : ((S.ψ ()).hom.app V).hom one = 0 := hy
  have hinv : ((S.ψ ()).inv.app V).hom (((S.ψ ()).hom.app V).hom one) = one := by
    simp
  rw [h0, map_zero] at hinv
  exact one_ne_zero (show (1 : ℂ) = 0 from hinv.symm)

end Conj

section VStructure

/-- The identity functor with the identity `v`-structure `ψ_i = 1`. -/
def idVStructure {ι : Type u₃} {Y : Type u₁} [Category.{v₁} Y] [MonoidalCategory Y]
    [BraidedCategory Y]
    (vY : InvolutionFamily ι Y) : (𝟭 Y).VStructure vY vY where
  ψ i := Functor.rightUnitor (vY.v i) ≪≫ (Functor.leftUnitor (vY.v i)).symm
  isMonoidal_ψ i := ⟨by simp, fun _ _ => by simp⟩
  map_e i X := by simp
  comm i j _ X := by simp

/-- Degenerate: the identity functor has a `v`-structure for every `v`. -/
theorem exists_vStructure_id {ι : Type u₃} {Y : Type u₁} [Category.{v₁} Y] [MonoidalCategory Y]
    [BraidedCategory Y]
    (vY : InvolutionFamily ι Y) : Nonempty ((𝟭 Y).VStructure vY vY) :=
  ⟨idVStructure vY⟩

/-- The Cartan datum `η = 1 : v_τ = 1 ≅ 1 ⋙ 1` of the trivial `v = (1, 1, 1)`. -/
abbrev trivialCartan (Y : Type u₁) [Category.{v₁} Y] [MonoidalCategory Y] [BraidedCategory Y] :
    (InvolutionFamily.trivial (Fin 3) Y).Cartan where
  η := (Functor.leftUnitor (𝟭 Y)).symm

/-- Degenerate: the identity `v`-structure is Cartan along `η` on both sides. -/
theorem isCartan_idVStructure {Y : Type u₁} [Category.{v₁} Y] [MonoidalCategory Y]
    [BraidedCategory Y]
    (vY : InvolutionFamily (Fin 3) Y) (η : vY.Cartan) : (idVStructure vY).IsCartan η η :=
  fun X => by simp [idVStructure]

end VStructure

section Central

/-- `ρ(a) ρ(b) = ρ(a b)` for a commutative group. -/
theorem ρ_comp {V : Type*} [Category V] {G : Type} [CommGroup G] (X : Action V G) (a b : G) :
    X.ρ a ≫ X.ρ b = X.ρ (a * b) :=
  (X.ρ.map_mul b a).symm.trans (congrArg X.ρ (mul_comm b a))

variable (k : Type) [Field k] {G : Type} [CommGroup G]

/-- The tensor automorphism `ρ(g)` of the identity functor of `Rep_k(G)`, `G` commutative. -/
noncomputable def centralIso (g : G) : 𝟭 (Action (ModuleCat.{0} k) G) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => Action.mkIso
      ⟨X.ρ g, X.ρ g⁻¹, (ρ_comp X _ _).trans (by rw [mul_inv_cancel, X.ρ.map_one]; rfl),
        (ρ_comp X _ _).trans (by rw [inv_mul_cancel, X.ρ.map_one]; rfl)⟩
      (fun h => (ρ_comp X h g).trans ((congrArg X.ρ (mul_comm h g)).trans (ρ_comp X g h).symm)))
    (fun f => Action.Hom.ext (f.comm g).symm)

@[simp]
theorem centralIso_hom_app_hom (g : G) (X : Action (ModuleCat.{0} k) G) :
    ((centralIso k g).hom.app X).hom = X.ρ g := rfl

@[simp]
theorem centralIso_inv_app_hom (g : G) (X : Action (ModuleCat.{0} k) G) :
    ((centralIso k g).inv.app X).hom = X.ρ g⁻¹ := rfl

/-- The trivial functors `v_i = 1` of `Rep_k(G)` with `e_i = ρ(z_i)` and `κ_{ij} = ρ(u_{ij})`. -/
noncomputable def centralFamily {ι : Type} (z : ι → G) (u : ι → ι → G) (hu : ∀ i, u i i = 1)
    (hu' : ∀ i j, u j i = (u i j)⁻¹) (hu'' : ∀ i j, u i j * u i j = 1) :
    InvolutionFamily ι (Action (ModuleCat.{0} k) G) where
  v _ := 𝟭 _
  e i := centralIso k (z i)
  isMonoidal_e i := ⟨by apply Action.Hom.ext; simp, fun X Y => by apply Action.Hom.ext; simp⟩
  κ i j := centralIso k (u i j)
  isMonoidal_κ i j := ⟨by apply Action.Hom.ext; simp, fun X Y => by apply Action.Hom.ext; simp⟩
  κ_self i := by
    ext X : 3
    exact Action.Hom.ext ((congrArg X.ρ (hu i)).trans X.ρ.map_one)
  κ_symm i j := by
    ext X : 3
    exact Action.Hom.ext (congrArg X.ρ (hu' i j).symm)
  κ_e i j _ X := Action.Hom.ext (by
    change X.ρ (u i j) ≫ X.ρ (u i j) ≫ X.ρ (z i) = X.ρ (z i)
    rw [ρ_comp, ρ_comp, ← mul_assoc, hu'', one_mul])
  κ_κ i j k _ _ _ X := Action.Hom.ext (by
    change X.ρ (u i j) ≫ X.ρ (u i k) ≫ X.ρ (u j k) = X.ρ (u j k) ≫ X.ρ (u i k) ≫ X.ρ (u i j)
    simp only [ρ_comp]
    exact congrArg X.ρ (by rw [mul_comm (u i k), mul_left_comm, mul_comm (u i j)]))

/-- The group `ℤ/2 = {1, g}`. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The generator `g` of `ℤ/2` squares to `1`. -/
lemma ofAdd_one_mul_self :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = (1 : Z2) := by
  decide

/-- The sign character `ℤ/2 → ℚ`, `g ↦ -1`. -/
def signChar : Z2 →* ℚ where
  toFun a := if Multiplicative.toAdd a = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> simp (config := { decide := true })

/-- The sign representation of `ℤ/2` on `ℚ`. -/
noncomputable def signAction : Action (ModuleCat.{0} ℚ) Z2 where
  V := ModuleCat.of ℚ ℚ
  ρ := ((ModuleCat.endRingEquiv (ModuleCat.of ℚ ℚ)).symm : _ →* _).comp
    ((Algebra.lsmul ℚ (A := ℚ) ℚ ℚ).toMonoidHom.comp signChar)

/-- The scalar by which an endomorphism of the line `ℚ` acts. -/
def lineScalar (f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) : ℚ := f.hom (1 : ℚ)

theorem lineScalar_comp (f g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) :
    lineScalar (f ≫ g) = lineScalar f * lineScalar g := by
  have h := g.hom.map_smul (lineScalar f) (1 : ℚ)
  rwa [smul_eq_mul, mul_one] at h

theorem lineScalar_id : lineScalar (𝟙 _) = 1 := rfl

theorem lineScalar_sign : lineScalar (signAction.ρ (Multiplicative.ofAdd 1)) = -1 := by
  change signChar (Multiplicative.ofAdd 1) • (1 : ℚ) = -1
  norm_num [signChar, show Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 by decide]

theorem lineScalar_sign_one : lineScalar (signAction.ρ 1) = 1 := by
  rw [signAction.ρ.map_one]
  rfl

/-- The family `(1, …, 1)` of `Rep_ℚ(ℤ/2)` with `e_i = ρ(z_i)` and `κ = 1`. -/
noncomputable abbrev signFamily {ι : Type} (z : ι → Z2) :
    InvolutionFamily ι (Action (ModuleCat.{0} ℚ) Z2) :=
  centralFamily ℚ z (fun _ _ => 1) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The family `(1, 1)` of `Rep_ℚ(ℤ/2)` with `e = 1` and `κ_{01} = κ_{10} = ρ(g)`. -/
noncomputable abbrev signCommFamily : InvolutionFamily Bool (Action (ModuleCat.{0} ℚ) Z2) :=
  centralFamily ℚ 1 (fun i j => if i = j then 1 else Multiplicative.ofAdd 1) (by decide) (by decide)
    (by decide)

/-- Non-instance: the identity of `Rep_ℚ(ℤ/2)` has no `v`-structure from `(1, e = 1)` to
`(1, e = ρ(g))`: on the sign representation `ψ` would satisfy `ψ² = -1`. -/
theorem isEmpty_vStructure_sign :
    IsEmpty ((𝟭 (Action (ModuleCat.{0} ℚ) Z2)).VStructure (InvolutionFamily.trivial Unit _)
      (signFamily fun _ => Multiplicative.ofAdd 1)) := by
  refine ⟨fun φ => ?_⟩
  have h := congrArg lineScalar (congrArg Action.Hom.hom (φ.map_e () signAction))
  change lineScalar (𝟙 _) = lineScalar (((φ.ψ ()).hom.app signAction).hom ≫
    ((φ.ψ ()).hom.app signAction).hom ≫ signAction.ρ (Multiplicative.ofAdd 1)) at h
  erw [lineScalar_comp, lineScalar_comp] at h
  rw [lineScalar_id, lineScalar_sign] at h
  nlinarith [mul_self_nonneg (lineScalar ((φ.ψ ()).hom.app signAction).hom)]

/-- Non-instance: with `κ = 1` on the source and `κ' = ρ(g)` on the target, the identity of
`Rep_ℚ(ℤ/2)` has no `v`-structure for `v = (1, 1)`: the commutation square fails on the sign
representation. -/
theorem isEmpty_vStructure_signComm :
    IsEmpty ((𝟭 (Action (ModuleCat.{0} ℚ) Z2)).VStructure (InvolutionFamily.trivial Bool _)
      signCommFamily) := by
  refine ⟨fun φ => ?_⟩
  have hψ : ∀ i, lineScalar ((φ.ψ i).hom.app signAction).hom ≠ 0 := fun i h0 => by
    have h := congrArg lineScalar (congrArg Action.Hom.hom ((φ.ψ i).hom_inv_id_app signAction))
    change lineScalar (((φ.ψ i).hom.app signAction).hom ≫ ((φ.ψ i).inv.app signAction).hom) =
      lineScalar (𝟙 _) at h
    erw [lineScalar_comp] at h
    rw [h0, zero_mul, lineScalar_id] at h
    exact zero_ne_one h
  have h := congrArg lineScalar (congrArg Action.Hom.hom (φ.comm false true (by decide) signAction))
  change lineScalar (((φ.ψ true).hom.app signAction).hom ≫ ((φ.ψ false).hom.app signAction).hom ≫
    signAction.ρ (Multiplicative.ofAdd 1)) = lineScalar (𝟙 _ ≫
      ((φ.ψ false).hom.app signAction).hom ≫ ((φ.ψ true).hom.app signAction).hom) at h
  erw [lineScalar_comp, lineScalar_comp, lineScalar_comp, lineScalar_comp] at h
  rw [lineScalar_id, lineScalar_sign] at h
  exact mul_ne_zero (hψ true) (hψ false) (by linarith)

/-- Non-instance: in the triple `(1, 1, 1)` of `Rep_ℚ(ℤ/2)` with `e = (1, 1, ρ(g))` the third
involution is not the composite of the first two, although the functors agree. -/
theorem isEmpty_cartan_sign :
    IsEmpty (signFamily ![1, 1, Multiplicative.ofAdd 1]).Cartan := by
  refine ⟨fun D => ?_⟩
  have h := congrArg lineScalar (congrArg Action.Hom.hom (D.η_e signAction))
  change lineScalar (signAction.ρ (Multiplicative.ofAdd 1)) =
    lineScalar ((D.η.hom.app signAction).hom ≫
      ((D.η.hom.app signAction).hom ≫ signAction.ρ 1) ≫ signAction.ρ 1 ≫ signAction.ρ 1) at h
  erw [lineScalar_comp, lineScalar_comp, lineScalar_comp, lineScalar_comp] at h
  rw [lineScalar_sign, lineScalar_sign_one] at h
  nlinarith [mul_self_nonneg (lineScalar (D.η.hom.app signAction).hom)]

/-- The Cartan datum `η = ρ(g)` of the trivial `v = (1, 1, 1)` on `Rep_ℚ(ℤ/2)`. -/
noncomputable def signCartan :
    (InvolutionFamily.trivial (Fin 3) (Action (ModuleCat.{0} ℚ) Z2)).Cartan where
  η := centralIso ℚ (Multiplicative.ofAdd 1)
  isMonoidal_η := ⟨by apply Action.Hom.ext; simp, fun X Y => by apply Action.Hom.ext; simp⟩
  η_e X := Action.Hom.ext (by
    change 𝟙 X.V = X.ρ _ ≫ (X.ρ _ ≫ 𝟙 X.V) ≫ 𝟙 X.V ≫ 𝟙 X.V
    rw [Category.comp_id, Category.comp_id, Category.comp_id, ρ_comp, ofAdd_one_mul_self,
      Action.ρ_one])

/-- Non-instance: the identity `v`-structure `ψ_i = 1` of `Rep_ℚ(ℤ/2)` is not Cartan from `η = 1`
to `η' = ρ(g)`: `IsCartan` is not implied by `Functor.VStructure`. -/
theorem not_isCartan_signCartan :
    ¬ (idVStructure (InvolutionFamily.trivial (Fin 3) (Action (ModuleCat.{0} ℚ) Z2))).IsCartan
      (trivialCartan _) signCartan := by
  intro h
  have h' := congrArg lineScalar (congrArg Action.Hom.hom (h signAction))
  change lineScalar (𝟙 _) = lineScalar (𝟙 _ ≫ signAction.ρ (Multiplicative.ofAdd 1)) at h'
  erw [lineScalar_comp] at h'
  rw [lineScalar_id, lineScalar_sign] at h'
  norm_num at h'

end Central

section Family

variable {ι : Type u₃} {Y : Type u₁} [Category.{v₁} Y] [MonoidalCategory Y] [BraidedCategory Y]
  (F : InvolutionFamily ι Y)

/-- The naturality of `e_i`, written out. -/
@[reassoc]
theorem family_e_naturality (i : ι) {X Z : Y} (f : X ⟶ Z) :
    (F.v i).map ((F.v i).map f) ≫ (F.e i).hom.app Z = (F.e i).hom.app X ≫ f :=
  (F.e i).hom.naturality f

/-- Characterisation: an involution is a strong tensor functor, `1 ≅ v_i 1`. -/
theorem isIso_ε (i : ι) : IsIso (ε (F.v i)) := by
  have h : ε (F.v i) ≫ (F.v i).map (ε (F.v i)) ≫ (F.e i).hom.app (𝟙_ Y) = 𝟙 (𝟙_ Y) := by
    simpa using (F.isMonoidal_e i).unit
  refine ⟨(F.v i).map (ε (F.v i)) ≫ (F.e i).hom.app (𝟙_ Y), h, ?_⟩
  rw [Category.assoc, ← family_e_naturality F i (ε (F.v i)), F.e_hom_app_obj, ← Functor.map_comp,
    ← Functor.map_comp, h, CategoryTheory.Functor.map_id]

/-- Characterisation: an involution is a strong tensor functor, `v_i X ⊗ v_i Z ≅ v_i (X ⊗ Z)`. -/
theorem isIso_μ (i : ι) (X Z : Y) : IsIso (μ (F.v i) X Z) := by
  have h : ∀ X Z : Y, μ (F.v i) ((F.v i).obj X) ((F.v i).obj Z) ≫ (F.v i).map (μ (F.v i) X Z) ≫
      (F.e i).hom.app (X ⊗ Z) = (F.e i).hom.app X ⊗ₘ (F.e i).hom.app Z := fun X Z => by
    simpa using (F.isMonoidal_e i).tensor X Z
  have hi : ∀ X : Y, (F.v i).map ((F.e i).inv.app X) ≫ (F.e i).hom.app ((F.v i).obj X) = 𝟙 _ :=
    fun X => by rw [F.e_hom_app_obj, ← Functor.map_comp, Iso.inv_hom_id_app]; exact (F.v i).map_id X
  refine ⟨(F.v i).map ((F.e i).inv.app X ⊗ₘ (F.e i).inv.app Z) ≫
    (F.v i).map (μ (F.v i) ((F.v i).obj X) ((F.v i).obj Z)) ≫
      (F.e i).hom.app ((F.v i).obj X ⊗ (F.v i).obj Z), ?_, ?_⟩
  · rw [← Functor.LaxMonoidal.μ_natural_assoc]
    erw [h ((F.v i).obj X) ((F.v i).obj Z)]
    rw [tensorHom_comp_tensorHom]
    erw [hi, hi]
    exact id_tensorHom_id _ _
  · simp only [Category.assoc]
    rw [← family_e_naturality F i (μ (F.v i) X Z), F.e_hom_app_obj, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp]
    erw [h X Z]
    rw [tensorHom_comp_tensorHom, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
    erw [id_tensorHom_id]
    exact (F.v i).map_id _

/-- The naturality of `κ_{ij}`, written out. -/
@[reassoc]
theorem family_κ_naturality (i j : ι) {X Z : Y} (f : X ⟶ Z) :
    (F.v j).map ((F.v i).map f) ≫ (F.κ i j).hom.app Z =
      (F.κ i j).hom.app X ≫ (F.v i).map ((F.v j).map f) :=
  (F.κ i j).hom.naturality f

@[reassoc]
theorem family_κ_comp (i j : ι) (X : Y) : (F.κ i j).hom.app X ≫ (F.κ j i).hom.app X = 𝟙 _ := by
  rw [← F.κ_symm i j]
  exact (F.κ i j).hom_inv_id_app X

/-- Characterisation: two different members of a family commute in the sense of Simpson §6, p. 72:
the three isomorphisms `v_i v_j v_i v_j ≅ 1` agree. -/
theorem family_three_isomorphisms {i j : ι} (hij : i ≠ j) (X : Y) :
    (F.κ j i).hom.app ((F.v i).obj ((F.v j).obj X)) ≫
        (F.v j).map ((F.e i).hom.app ((F.v j).obj X)) ≫ (F.e j).hom.app X =
      (F.v i).map ((F.κ i j).hom.app ((F.v j).obj X)) ≫
        (F.e i).hom.app ((F.v j).obj ((F.v j).obj X)) ≫ (F.e j).hom.app X ∧
    (F.v i).map ((F.v j).map ((F.κ j i).hom.app X)) ≫
        (F.v i).map ((F.e j).hom.app ((F.v i).obj X)) ≫ (F.e i).hom.app X =
      (F.v i).map ((F.κ i j).hom.app ((F.v j).obj X)) ≫
        (F.e i).hom.app ((F.v j).obj ((F.v j).obj X)) ≫ (F.e j).hom.app X := by
  constructor
  · rw [← F.κ_e i j hij ((F.v j).obj X)]
    simp only [Category.assoc]
    rw [family_κ_comp_assoc]
  · have n : (F.v i).map ((F.v i).map ((F.e j).hom.app X)) ≫ (F.e i).hom.app X =
        (F.e i).hom.app ((F.v j).obj ((F.v j).obj X)) ≫ (F.e j).hom.app X :=
      (F.e i).hom.naturality _
    rw [← n, ← F.κ_e j i hij.symm X]
    simp only [← Functor.map_comp_assoc]
    rw [family_κ_comp_assoc]

end Family

section Vect

/-- A tensor endomorphism of the identity functor of `Vect_ℂ` is the identity. -/
theorem vect_tensorEnd_eq_id (u : 𝟭 (ModuleCat.{0} ℂ) ⟶ 𝟭 _) [NatTrans.IsMonoidal u]
    (X : ModuleCat.{0} ℂ) : u.app X = 𝟙 X := by
  have h : 𝟙 _ ≫ u.app (𝟙_ (ModuleCat.{0} ℂ)) = 𝟙 _ := NatTrans.IsMonoidal.unit (τ := u)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have n := congrArg (fun f => f.hom (1 : ℂ)) (u.naturality
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X x) : 𝟙_ (ModuleCat.{0} ℂ) ⟶ X))
  have h1 : (u.app (𝟙_ (ModuleCat.{0} ℂ))).hom (1 : ℂ) = (1 : ℂ) :=
    congrArg (fun f => f.hom (1 : ℂ)) h
  change (u.app X).hom ((1 : ℂ) • x) = (u.app (𝟙_ (ModuleCat.{0} ℂ))).hom (1 : ℂ) • x at n
  rwa [h1, one_smul] at n

/-- Characterisation: an involution of `Vect_ℂ` whose functor is tensor isomorphic to the identity
is isomorphic to the trivial involution; in particular `v = 1` with `e = -1` is no involution. -/
theorem vect_involution_eq (F : InvolutionFamily Unit (ModuleCat.{0} ℂ)) (t : F.v () ≅ 𝟭 _)
    (ht : NatTrans.IsMonoidal t.hom) (X : ModuleCat.{0} ℂ) :
    (F.e ()).hom.app X = (F.v ()).map (t.hom.app X) ≫ t.hom.app X := by
  let τ := Functor.isoWhiskerRight t (F.v ()) ≪≫ Functor.leftUnitor _ ≪≫ t
  have : NatTrans.IsMonoidal τ.hom := by
    simp only [τ, Iso.trans_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  have := F.isMonoidal_e ()
  have h := vect_tensorEnd_eq_id (τ.inv ≫ (F.e ()).hom) X
  rw [NatTrans.comp_app] at h
  calc (F.e ()).hom.app X = τ.hom.app X ≫ τ.inv.app X ≫ (F.e ()).hom.app X := by simp
    _ = (F.v ()).map (t.hom.app X) ≫ t.hom.app X := by rw [h]; simp [τ]

/-- Characterisation: the Cartan data of a trivial triple `(1, 1, 1)` have order two. -/
theorem trivial_cartan_comp_self {Y : Type u₁} [Category.{v₁} Y] [MonoidalCategory Y]
    [BraidedCategory Y] (D : (InvolutionFamily.trivial (Fin 3) Y).Cartan) (X : Y) :
    D.η.hom.app X ≫ D.η.hom.app X = 𝟙 X := by
  simpa using (D.η_e X).symm

/-- Characterisation: the trivial triple `(1, 1, 1)` of `Vect_ℂ` has the Cartan datum `η = 1`
only. -/
theorem vect_cartan_eq_id (D : (InvolutionFamily.trivial (Fin 3) (ModuleCat.{0} ℂ)).Cartan)
    (X : ModuleCat.{0} ℂ) : D.η.hom.app X = 𝟙 X := by
  have := D.isMonoidal_η
  have : NatTrans.IsMonoidal (D.η.hom ≫ (Functor.leftUnitor (𝟭 (ModuleCat.{0} ℂ))).hom) :=
    inferInstance
  simpa using vect_tensorEnd_eq_id (D.η.hom ≫ (Functor.leftUnitor (𝟭 (ModuleCat.{0} ℂ))).hom) X

end Vect

section Theta

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [CategoryTheory.Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- Degenerate: every fibre functor has the trivial `θ`-structure for the identity involution. -/
theorem exists_thetaStructure_id {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [CategoryTheory.Linear k D] [MonoidalCategory D] [BraidedCategory D]
    (ω : FiberFunctorWithValues k C D) : Nonempty (ω.ThetaStructure (idInvolution k C)) :=
  ⟨{ ψ := fun _ => Functor.leftUnitor ω.toFunctor ≪≫ (Functor.rightUnitor ω.toFunctor).symm
     isMonoidal_ψ := fun _ =>
       ⟨by rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]; simp,
        fun _ _ => by rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]; simp⟩
     map_e := fun _ X => by simp
     comm := fun i j h => absurd (Subsingleton.elim i j) h }⟩

/-- Characterisation: a `θ`-structure is a *tensor* isomorphism, so for `θ = 1` on the identity
fibre functor it is the identity on the unit object. -/
theorem thetaStructure_app_unit (φ : idFiber.ThetaStructure (idInvolution ℂ (ModuleCat.{0} ℂ))) :
    (φ.ψ ()).hom.app (𝟙_ _) = 𝟙 _ := by
  have h : 𝟙 _ ≫ (φ.ψ ()).hom.app (𝟙_ _) = 𝟙 _ := (φ.isMonoidal_ψ ()).unit
  simpa using h

end Theta

section Agreement

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The semilinear equivalence `M ≃ₛₗ[conj] N` underlying an isomorphism `M ≅ ι N`. -/
noncomputable def conjLinearEquiv {M N : ModuleCat.{0} ℂ} (e : M ≅ ModuleCat.conj.obj N) :
    M ≃ₛₗ[starRingEnd ℂ] N where
  toFun v := (ModuleCat.toConj N).symm (e.hom.hom v)
  map_add' a b := by simp only [map_add]
  map_smul' c v := congrArg (ModuleCat.toConj N).symm (e.hom.hom.map_smul c v)
  invFun w := e.inv.hom (ModuleCat.toConj N w)
  left_inv v := congrArg (fun g => g.hom v) e.hom_inv_id
  right_inv w := congrArg (fun g => g.hom w) e.inv_hom_id

/-- Agreement: a real structure `φ_σ : ωσ ≅ ιω` is a `Functor.InvolutiveStructure (starRingEnd ℂ)`
of RealForm with `inv = σ` and `φ_X` the antilinear map underlying `φ_σ`. -/
noncomputable def realStructureInvolutive
    {ω : FiberFunctorWithValues ℂ C (ModuleCat.{0} ℂ)} {σ : TensorInvolution ℂ (starRingEnd ℂ) C}
    (φ : ω.RealStructure σ) : ω.toFunctor.InvolutiveStructure (starRingEnd ℂ) where
  inv := σ.toFunctor
  invIso := σ.iso
  isMonoidal_invIso := σ.isMonoidal_iso
  φ X := conjLinearEquiv ((φ.ψ ()).app X)
  naturality f v := congrArg (fun g => g.hom v) ((φ.ψ ()).hom.naturality f)
  involutive X v := (congrArg (fun g => g.hom v) (φ.map_e () X)).symm
  tensor X Y v w := by
    have h := congrArg (fun g => g.hom (v ⊗ₜ w)) ((φ.isMonoidal_ψ ()).tensor X Y)
    simp only [Functor.LaxMonoidal.comp_μ, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.trans (congrArg (μ ω.toFunctor X Y).hom (ModuleCat.restrictScalars_μ_tmul _ _ _ _ _))
  unit c := by
    have h := congrArg (fun g => g.hom c) (φ.isMonoidal_ψ ()).unit
    simp only [Functor.LaxMonoidal.comp_ε, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.trans (congrArg (ε ω.toFunctor).hom (ModuleCat.restrictScalars_η _ c))

/-- Agreement (the map): `inv = σ` and `φ_X v = φ_σ(v)`. -/
theorem realStructureInvolutive_φ
    {ω : FiberFunctorWithValues ℂ C (ModuleCat.{0} ℂ)} {σ : TensorInvolution ℂ (starRingEnd ℂ) C}
    (φ : ω.RealStructure σ) (X : C) (v : ω.toFunctor.obj (σ.toFunctor.obj X)) :
    (realStructureInvolutive φ).inv = σ.toFunctor ∧
      (realStructureInvolutive φ).φ X v = ((φ.ψ ()).hom.app X).hom v :=
  ⟨rfl, rfl⟩

/-- Agreement: a `θ`-structure `φ_θ : ωθ ≅ ω` (`k = ℂ`, `D = Vect_ℂ`) is a
`Functor.InvolutiveStructure (RingHom.id ℂ)` of RealForm with `inv = θ`, `φ_X = φ_θ`. -/
noncomputable def thetaStructureInvolutive
    {ω : FiberFunctorWithValues ℂ C (ModuleCat.{0} ℂ)} {θ : TensorInvolution ℂ (RingHom.id ℂ) C}
    (φ : ω.ThetaStructure θ) : ω.toFunctor.InvolutiveStructure (RingHom.id ℂ) where
  inv := θ.toFunctor
  invIso := θ.iso
  isMonoidal_invIso := θ.isMonoidal_iso
  φ X := ((φ.ψ ()).app X).toLinearEquiv
  naturality f v := congrArg (fun g => g.hom v) ((φ.ψ ()).hom.naturality f)
  involutive X v := (congrArg (fun g => g.hom v) (φ.map_e () X)).symm
  tensor X Y v w := by
    have h := congrArg (fun g => g.hom (v ⊗ₜ w)) ((φ.isMonoidal_ψ ()).tensor X Y)
    simp only [Functor.LaxMonoidal.comp_μ, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  unit c := by
    have h := congrArg (fun g => g.hom c) (φ.isMonoidal_ψ ()).unit
    simp only [Functor.LaxMonoidal.comp_ε, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h

/-- Agreement (the map): `inv = θ` and `φ_X v = φ_θ(v)`. -/
theorem thetaStructureInvolutive_φ
    {ω : FiberFunctorWithValues ℂ C (ModuleCat.{0} ℂ)} {θ : TensorInvolution ℂ (RingHom.id ℂ) C}
    (φ : ω.ThetaStructure θ) (X : C) (v : ω.toFunctor.obj (θ.toFunctor.obj X)) :
    (thetaStructureInvolutive φ).inv = θ.toFunctor ∧
      (thetaStructureInvolutive φ).φ X v = ((φ.ψ ()).hom.app X).hom v :=
  ⟨rfl, rfl⟩

end Agreement

section Comp

variable {ι : Type u₄} {Y₁ : Type u₁} [Category.{v₁} Y₁] [MonoidalCategory Y₁] [BraidedCategory Y₁]
  {Y₂ : Type u₂} [Category.{v₂} Y₂] [MonoidalCategory Y₂] [BraidedCategory Y₂]
  {Y₃ : Type u₃} [Category.{v₃} Y₃] [MonoidalCategory Y₃] [BraidedCategory Y₃]

/-- `v`-structures compose: `ψ_{g f} = ψ_g f ∘ g ψ_f`. -/
def vStructureComp {f : Y₁ ⥤ Y₂} [f.LaxMonoidal] {g : Y₂ ⥤ Y₃} [g.LaxMonoidal]
    {v₁ : InvolutionFamily ι Y₁} {v₂ : InvolutionFamily ι Y₂} {v₃ : InvolutionFamily ι Y₃}
    (ψf : f.VStructure v₁ v₂) (ψg : g.VStructure v₂ v₃) : (f ⋙ g).VStructure v₁ v₃ where
  ψ i := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (ψf.ψ i) g ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft f (ψg.ψ i) ≪≫
    (Functor.associator _ _ _).symm
  isMonoidal_ψ i := by
    have := ψf.isMonoidal_ψ i
    have := ψg.isMonoidal_ψ i
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  map_e i X := by
    have h := ψg.map_e i (f.obj X)
    have n := (ψg.ψ i).hom.naturality ((ψf.ψ i).hom.app X)
    simp only [Functor.comp_obj, Functor.comp_map] at h n
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Category.id_comp, Category.comp_id, Functor.map_comp,
      ψf.map_e i X, h, Category.assoc]
    simp only [← Category.assoc, n]
  comm i j hij X := by
    have hg := ψg.comm i j hij (f.obj X)
    have hf := congrArg g.map (ψf.comm i j hij X)
    have n1 := (ψg.ψ j).hom.naturality ((ψf.ψ i).hom.app X)
    have n2 := (ψg.ψ i).hom.naturality ((ψf.ψ j).hom.app X)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp] at hg hf n1 n2
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Category.id_comp, Category.comp_id, Functor.map_comp,
      Category.assoc]
    rw [← reassoc_of% n1, hg, reassoc_of% hf, reassoc_of% n2]

end Comp

section Family

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [CategoryTheory.Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- The constant family at a fibre functor `ω_G`, with bundles `Vect` and fibres the identity. -/
abbrev constFamily (ωG : FiberFunctorWithValues k C (FGModuleCat.{w} k)) (Y : Type u₃) :
    FiberFunctorFamily k C Y (FGModuleCat.{w} k) (fun _ => 𝟭 _) where
  toFiberFunctorWithValues := ωG
  faithful_fiber _ := inferInstanceAs (ωG.toFunctor ⋙ 𝟭 _).Faithful
  preservesFiniteLimits_fiber _ := inferInstanceAs (PreservesFiniteLimits ωG.toFunctor)
  preservesFiniteColimits_fiber _ := inferInstanceAs (PreservesFiniteColimits ωG.toFunctor)

/-- Characterisation: a `v`-structure `ψ_G` on `ω_G` is a family of `v`-structures on the constant
family over any base (the family's `v` lives in `D = Vect`, not only on `C`). -/
theorem familyVStructure_const (ωG : FiberFunctorWithValues k C (FGModuleCat.{w} k))
    {ι : Type u₂} {vC : InvolutionFamily ι C} {vV : InvolutionFamily ι (FGModuleCat.{w} k)}
    (ψG : ωG.toFunctor.VStructure vC vV) (Y : Type u₃) :
    Nonempty ((constFamily ωG Y).VStructure vC vV) :=
  ⟨ψG⟩

/-- Characterisation: a family of `v`-structures `ψ` and fibre `v`-structures `φ_y` induce a
`v`-structure `ψ_y = φ_y ∘ fib_y(ψ)` on each fibre functor `ω_y = fib_y ∘ ω`. -/
theorem family_fibre_vStructure {Y : Type u₃} {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [CategoryTheory.Linear k D] [MonoidalCategory D] [BraidedCategory D]
    {fib : Y → D ⥤ FGModuleCat.{w} k} [∀ y, (fib y).Braided] [∀ y, (fib y).Additive]
    [∀ y, (fib y).Linear k] {ι : Type u₄} (ω : FiberFunctorFamily k C Y D fib)
    {vC : InvolutionFamily ι C} {vD : InvolutionFamily ι D}
    {vV : InvolutionFamily ι (FGModuleCat.{w} k)} (φ : ∀ y, (fib y).VStructure vD vV)
    (ψ : ω.VStructure vC vD) (y : Y) :
    ∃ ψy : (ω.toFunctor ⋙ fib y).VStructure vC vV, ∀ i X,
      (ψy.ψ i).hom.app X =
        (fib y).map ((ψ.ψ i).hom.app X) ≫ ((φ y).ψ i).hom.app (ω.toFunctor.obj X) :=
  ⟨vStructureComp ψ (φ y), fun i X => by
    simp only [vStructureComp, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Category.id_comp, Category.comp_id]⟩

/-- Degenerate: over the empty base every family of `v`-structures is good. -/
theorem isGood_of_isEmpty {Y : Type u₃} [IsEmpty Y] {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] [CategoryTheory.Linear k D] [MonoidalCategory D] [BraidedCategory D]
    {fib : Y → D ⥤ FGModuleCat.{w} k} [∀ y, (fib y).Braided] [∀ y, (fib y).Additive]
    [∀ y, (fib y).Linear k] {ω : FiberFunctorFamily k C Y D fib} {ι : Type u₂}
    {vC : InvolutionFamily ι C} {vD : InvolutionFamily ι D}
    {vV : InvolutionFamily ι (FGModuleCat.{w} k)} (φ : ∀ y, (fib y).VStructure vD vV)
    (ωG : FiberFunctorWithValues k C (FGModuleCat.{w} k)) (ψG : ωG.toFunctor.VStructure vC vV)
    (ψ : ω.toFunctor.VStructure vC vD) : FiberFunctorFamily.IsGood φ ωG ψG ψ :=
  fun y => isEmptyElim y

/-- The constant family at `(ω_G, ψ_G)`, with fibre identifications `1`,
is good, over every base. -/
theorem isGood_const (ωG : FiberFunctorWithValues k C (FGModuleCat.{w} k)) {ι : Type u₂}
    {vC : InvolutionFamily ι C} {vV : InvolutionFamily ι (FGModuleCat.{w} k)}
    (ψG : ωG.toFunctor.VStructure vC vV) (Y : Type u₃) :
    FiberFunctorFamily.IsGood (ω := constFamily ωG Y) (fun _ => idVStructure vV) ωG ψG ψG := by
  intro y
  refine ⟨Functor.rightUnitor ωG.toFunctor, ?_, fun i X => ?_⟩
  · infer_instance
  · simp [idVStructure]

end Family

section NotGood

/-- The sign representation of `ℤ/2` on `ℚ`. -/
noncomputable def signRep : FDRep ℚ Z2 :=
  FDRep.of ((Algebra.lsmul ℚ (A := ℚ) ℚ ℚ).toMonoidHom.comp signChar)

/-- The forgetful fibre functor `Rep_ℚ(ℤ/2) ⥤ Vect_ℚ`. -/
abbrev forgetFiber : FiberFunctorWithValues ℚ (FDRep ℚ Z2) (FGModuleCat ℚ) :=
  { toFunctor := Action.forget (FGModuleCat ℚ) Z2 }

/-- `ρ_X(g) ρ_X(g) = 1` when `g² = 1`. -/
lemma action_ρ_comp_self {V : Type*} [Category V] {G : Type} [Monoid G] (X : Action V G) {g : G}
    (hg : g * g = 1) : X.ρ g ≫ X.ρ g = 𝟙 X.V :=
  (X.ρ.map_mul g g).symm.trans (by rw [hg, Action.ρ_one])

set_option backward.isDefEq.respectTransparency false in
/-- The `v`-structure `ψ_X = ρ_X(g)` of the forgetful functor for the trivial `v` (`ι = Unit`),
when `g² = 1`; for `g = 1` it is `ψ = 1`. -/
noncomputable def actionVStructure {k : Type} [Field k] {G : Type} [Group G] (g : G)
    (hg : g * g = 1) :
    (Action.forget (FGModuleCat k) G).VStructure (InvolutionFamily.trivial Unit _)
      (InvolutionFamily.trivial Unit _) where
  ψ _ := NatIso.ofComponents
    (fun X => ⟨X.ρ g, X.ρ g, action_ρ_comp_self X hg, action_ρ_comp_self X hg⟩)
    (fun f => (f.comm g).symm)
  isMonoidal_ψ _ := ⟨by simp, fun X Y => by simp; rfl⟩
  map_e _ X := by
    simp only [NatIso.ofComponents_hom_app]
    exact (action_ρ_comp_self X hg).symm
  comm i j h := absurd (Subsingleton.elim i j) h

/-- An isomorphism `t` with `t ≫ 1 = r ≫ 1 ≫ t` forces `r = 1`. -/
lemma eq_id_of_iso_comp {V : Type*} [Category V] {A B : V} (t : A ≅ B) {r u : A ⟶ A}
    {s : B ⟶ B} (hs : s = 𝟙 B) (hu : u = 𝟙 A) (h : t.hom ≫ s = r ≫ u ≫ t.hom) : r = 𝟙 A := by
  subst hs hu
  simpa using (congrArg (· ≫ t.inv) h).symm

/-- Non-instance: over the one-point base, the constant family at the forgetful fibre functor
`ω = ω_G` of `Rep_ℚ(ℤ/2)` (all `v` trivial, `φ = 1`) with `ψ_X = ρ_X(g)` is not good for
`ψ_G = 1`, although `ω_y = ω_G`: a compatible `θ` would give `θ = ρ(g) θ`, so `ρ(g) = 1` on the
sign representation, and `-1 ≠ 1`. -/
theorem not_isGood_actionVStructure :
    ¬ FiberFunctorFamily.IsGood (ω := constFamily forgetFiber Unit)
      (fun _ => idVStructure (InvolutionFamily.trivial Unit (FGModuleCat ℚ))) forgetFiber
      (actionVStructure 1 (one_mul 1)) (actionVStructure _ ofAdd_one_mul_self) := by
  intro h
  obtain ⟨θ, -, hθ⟩ := h ()
  have h2 : Action.ρ signRep (Multiplicative.ofAdd 1) = 𝟙 _ :=
    eq_id_of_iso_comp (θ.app signRep) (Action.ρ_one _) (Category.comp_id _) (hθ () signRep)
  have h3 : ((Algebra.lsmul ℚ (A := ℚ) ℚ ℚ).toMonoidHom.comp signChar)
      (Multiplicative.ofAdd 1) 1 = 1 :=
    congrArg (fun f => f.hom.hom (1 : ℚ)) h2
  norm_num [signChar, show Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 by decide]
    at h3

end NotGood

section Group

lemma algHom_self_apply (g : ℂ →ₐ[ℂ] ℂ) (h : ℂ) : g h = h := by
  rw [Subsingleton.elim g (AlgHom.id ℂ ℂ)]
  rfl

lemma bialgEquiv_self_apply (θ : ℂ ≃ₐc[ℂ] ℂ) (h : ℂ) : θ h = h :=
  algHom_self_apply (θ : ℂ →ₐ[ℂ] ℂ) h

lemma realStructure_self_apply (σ : HopfAlgebra.RealStructure ℂ) (h : ℂ) :
    σ h = starRingEnd ℂ h := by
  have := σ.toSemilinearMap.map_smulₛₗ h 1
  rw [smul_eq_mul, mul_one, σ.map_one, smul_eq_mul, mul_one] at this
  exact this

/-- Degenerate: on the trivial group `Spec ℂ`, every `v`-structure has `G^v = G` (its one point is
real, and fixed by every involution). -/
theorem fixedPoints_trivialGroup (v : HopfAlgebra.VStructure ℂ) : v.fixedPoints = Set.univ := by
  ext g
  cases v <;>
    simp [HopfAlgebra.VStructure.fixedPoints, HopfAlgebra.realPoints, algHom_self_apply,
      bialgEquiv_self_apply, realStructure_self_apply]

/-- Characterisation: for a Cartan triple, `G^{C,σ,τ} = G^σ ∩ G^τ` (since `C = τσ`). -/
theorem fixedPoints_cartan {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (K : HopfAlgebra.CartanTriple H) :
    (HopfAlgebra.VStructure.cartan K).fixedPoints =
      HopfAlgebra.realPoints K.σ ∩ HopfAlgebra.realPoints K.τ := by
  ext g
  simp only [HopfAlgebra.VStructure.fixedPoints, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hσ⟩, hτ⟩
    exact ⟨hσ, hτ⟩
  · rintro ⟨hσ, hτ⟩
    refine ⟨⟨fun h => ?_, hσ⟩, hτ⟩
    have e1 : K.θ h = K.τ (K.σ h) := by rw [K.τ_eq, K.σ.involutive]
    simp only [HopfAlgebra.realPoints, Set.mem_ofPred_eq] at hσ hτ
    rw [e1, hτ, hσ]
    simp

end Group

end RealStructureSanity

