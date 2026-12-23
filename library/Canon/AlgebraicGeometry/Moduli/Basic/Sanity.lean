import Canon.AlgebraicGeometry.Moduli.Basic
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Topology.Category.TopCat.Basic

universe v u

open CategoryTheory Opposite Limits

namespace AlgebraicGeometry.ModuliProblem

@[simp] private lemma yoneda_map_apply {C : Type u} [Category.{v} C] (X : C) {T S : C}
    (φ : T ⟶ S) (m : S ⟶ X) : (yoneda.obj X).map φ.op m = φ ≫ m := rfl

/-- The moduli problem `T ↦ Hom(T, X)` with `≈` equality. -/
def representable {C : Type u} [Category.{v} C] (X : C) : ModuliProblem.{v} C where
  functor := yoneda.obj X
  rel _ := ⟨Eq, eq_equivalence⟩
  map_rel := by
    intro T S φ m m' h
    change m = m' at h
    subst h
    rfl

/-- `M(k)/≈ ≃ X(k)` for the representable problem. -/
def representableEquiv {C : Type u} [Category.{v} C] (pt X : C) :
    Quotient ((representable X).rel pt) ≃ (pt ⟶ X) where
  toFun := Quotient.lift id fun _ _ h => h
  invFun := Quotient.mk _
  left_inv q := by
    obtain ⟨m, rfl⟩ := Quotient.mk_surjective q
    rfl
  right_inv _ := rfl

/-- `m ≈ m'` on `Hom(T, Bool)` iff `m = m'` or `m = ¬ m'` pointwise. -/
def swapRel (T : Type) : Setoid (T ⟶ Bool) where
  r m m' := m = m' ∨ ∀ x, m x = !(m' x)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        intro m m' h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr fun x => by rw [h x, Bool.not_not]
      trans := by
        intro m m' m'' h₁ h₂
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact Or.inl (h₁.trans h₂)
        · subst h₁; exact Or.inr h₂
        · subst h₂; exact Or.inr h₁
        · exact Or.inl (ConcreteCategory.hom_ext _ _ fun x => by rw [h₁ x, h₂ x, Bool.not_not]) }

/-- The moduli problem of maps to `Bool` up to swapping the two values. -/
def swapProblem : ModuliProblem.{0} Type where
  functor := yoneda.obj Bool
  rel := swapRel
  map_rel := by
    intro T S φ m m' h
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr fun x => by simpa using h (φ x)

/-- A relation on `Hom(T, Bool)` that is equality on `T = ∅, pt` and total otherwise. -/
def badRel (T : Type) : Setoid (T ⟶ Bool) where
  r m m' := m = m' ∨ Nontrivial T
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.imp Eq.symm id
      trans := fun h₁ h₂ => by
        rcases h₁ with e | n
        · subst e; exact h₂
        · exact Or.inr n }

/-- A family of equivalence relations that is not compatible with morphisms (total on maps
`Bool → Bool`, equality on maps `pt → Bool`) is not part of any moduli problem on
`T ↦ Hom(T, Bool)`.
Catalogue: nt-def-moduli-problem. -/
theorem not_exists_moduliProblem_badRel :
    ¬ ∃ M : ModuliProblem.{0} Type, ∃ _ : M.functor = yoneda.obj Bool, HEq M.rel badRel := by
  rintro ⟨⟨F, rel, map_rel⟩, hF, h⟩
  dsimp only at hF h
  subst hF
  obtain rfl := eq_of_heq h
  rcases map_rel (TypeCat.ofHom fun _ : PUnit => true) (m := TypeCat.ofHom id)
    (m' := TypeCat.ofHom not) (Or.inr inferInstance) with e | e
  · have := congrArg (fun f : PUnit ⟶ Bool => f PUnit.unit) e
    simp at this
  · exact not_nontrivial PUnit e

/-- For the swap problem, `M(pt)/≈` has one element while `M(Bool)/≈` has more than one: the
quotient functor really divides by `≈`.
Catalogue: nt-def-moduli-problem. -/
theorem swapProblem_quotientFunctor :
    Subsingleton (swapProblem.quotientFunctor.obj (op PUnit)) ∧
      ¬ Subsingleton (swapProblem.quotientFunctor.obj (op Bool)) := by
  constructor
  · refine ⟨fun a b => ?_⟩
    obtain ⟨m, rfl⟩ := Quotient.mk_surjective (s := swapRel PUnit) a
    obtain ⟨m', rfl⟩ := Quotient.mk_surjective (s := swapRel PUnit) b
    apply Quotient.sound
    show m = m' ∨ ∀ x, m x = !(m' x)
    cases hm : m PUnit.unit <;> cases hm' : m' PUnit.unit
    · exact Or.inl (ConcreteCategory.hom_ext _ _ fun x => by cases x; simp [hm, hm'])
    · exact Or.inr fun x => by cases x; simp [hm, hm']
    · exact Or.inr fun x => by cases x; simp [hm, hm']
    · exact Or.inl (ConcreteCategory.hom_ext _ _ fun x => by cases x; simp [hm, hm'])
  · intro h
    have e := @Subsingleton.elim _ h (Quotient.mk (swapRel Bool) (TypeCat.ofHom id))
      (Quotient.mk (swapRel Bool) (TypeCat.ofHom fun _ => true))
    rcases Quotient.exact e with e | e
    · have := congrArg (fun f : Bool ⟶ Bool => f false) e
      simp at this
    · have := e true
      simp at this

/-- `≈` may identify distinct objects: some moduli problem (maps to `Bool` up to swapping, built
here in place) relates the two distinct maps `pt → Bool`.
Catalogue: nt-def-moduli-problem. -/
theorem exists_moduliProblem_rel_of_ne :
    ∃ (M : ModuliProblem.{0} Type) (m m' : M.functor.obj (op PUnit)),
      m ≠ m' ∧ (M.rel PUnit).r m m' := by
  refine ⟨⟨yoneda.obj Bool, swapRel, swapProblem.map_rel⟩, TypeCat.ofHom fun _ => true,
    TypeCat.ofHom fun _ => false, fun h => ?_, Or.inr fun _ => rfl⟩
  have := congrArg (fun f : PUnit.{1} ⟶ Bool => f PUnit.unit) h
  simp at this

/-- `X` is a coarse moduli space for the problem it represents, with `α` the identity of `X(k)`.
Catalogue: nt-def-coarse-moduli-space. -/
theorem isCoarseModuliSpace_representable {C : Type u} [Category.{v} C] (pt X : C) :
    (representable X).IsCoarseModuliSpace pt X :=
  ⟨{ α := representableEquiv pt X
     regular := fun _ m => ⟨m, fun _ => rfl⟩
     universal := fun Z β h => by
       obtain ⟨g, hg⟩ := h X (𝟙 X : X ⟶ X)
       exact ⟨g, fun v => (congrArg (fun x => β (Quotient.mk ((representable X).rel pt) x))
         (Category.comp_id v).symm).trans (hg v)⟩ }⟩

/-- The discrete two-point space. -/
abbrev discBool : TopCat.{0} := TopCat.discrete.obj Bool

/-- The indiscrete two-point space. -/
abbrev indiscBool : TopCat.{0} := TopCat.trivial.obj Bool

/-- The one-point space, whose maps out are the points. -/
abbrev topPt : TopCat.{0} := TopCat.trivial.obj PUnit

/-- The point `b` of the indiscrete two-point space. -/
def indiscPt (b : Bool) : topPt ⟶ indiscBool := TopCat.trivial.map (TypeCat.ofHom fun _ => b)

private lemma indiscPt_ne : indiscPt true ≠ indiscPt false := fun h => by
  have := congrArg (fun f : topPt ⟶ indiscBool => f PUnit.unit) h
  change true = false at this
  exact Bool.noConfusion this

private lemma const_of_indisc (g : indiscBool ⟶ discBool) : g true = g false := by
  have ho := g.hom.continuous.isOpen_preimage {g true} (isOpen_discrete _)
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h | h
  · have : true ∈ g ⁻¹' {g true} := rfl
    rw [h] at this
    exact (this : False).elim
  · have : false ∈ g ⁻¹' {g true} := by rw [h]; trivial
    exact (Set.mem_singleton_iff.1 (Set.mem_preimage.1 this)).symm

private lemma indiscPt_comp (g : indiscBool ⟶ discBool) :
    indiscPt true ≫ g = indiscPt false ≫ g :=
  TopCat.ext fun _ => const_of_indisc g

/-- Regularity is not vacuous: for the problem represented by the indiscrete two-point space, the
discrete two-point space is not a coarse moduli space, although both have two points (every
continuous map from the indiscrete to the discrete space is constant, so condition (a) fails).
Catalogue: nt-def-coarse-moduli-space. -/
theorem not_isCoarseModuliSpace_discBool :
    ¬ (representable indiscBool).IsCoarseModuliSpace topPt discBool := by
  rintro ⟨s⟩
  obtain ⟨g, hg⟩ := s.regular indiscBool (𝟙 indiscBool : indiscBool ⟶ indiscBool)
  have key : ∀ b, s.α (Quotient.mk _ (indiscPt b)) = indiscPt b ≫ g := fun b =>
    (congrArg (fun x => s.α (Quotient.mk ((representable indiscBool).rel topPt) x))
      (Category.comp_id (indiscPt b)).symm).trans (hg (indiscPt b))
  have e := s.α.injective ((key true).trans ((indiscPt_comp g).trans (key false).symm))
  exact indiscPt_ne (Quotient.exact e)

/-- Universality is not vacuous: for the problem represented by the discrete two-point space,
the indiscrete two-point space satisfies (a) for any bijection, but is not a coarse moduli
space, since `X(k) → V(k) → X(k)` would have to be induced by a continuous map `V → X`.
Catalogue: nt-def-coarse-moduli-space. -/
theorem not_isCoarseModuliSpace_indiscBool :
    ¬ (representable discBool).IsCoarseModuliSpace topPt indiscBool := by
  rintro ⟨s⟩
  obtain ⟨g, hg⟩ := s.universal discBool (representableEquiv topPt discBool)
    fun _ m => ⟨m, fun _ => rfl⟩
  have e := s.α.symm.injective ((representableEquiv topPt discBool).injective
    ((hg (indiscPt true)).trans ((indiscPt_comp g).trans (hg (indiscPt false)).symm)))
  exact indiscPt_ne e

/-- `X` is a fine moduli space for the problem it represents, with universal object `𝟙 X`.
Catalogue: nt-def-fine-moduli-space. -/
theorem isFineModuliSpace_representable {C : Type u} [Category.{v} C] (pt X : C) :
    (representable X).IsFineModuliSpace pt X := by
  refine ⟨isCoarseModuliSpace_representable pt X, (𝟙 X : X ⟶ X), fun T m => ⟨m, ?_, ?_⟩⟩
  · exact Category.comp_id (m : T ⟶ X)
  · intro φ hφ
    change φ ≫ 𝟙 X = m at hφ
    simpa using hφ

/-- A fine moduli space represents the functor `T ↦ M(T)/≈`, by `φ ↦ [M(φ)(m₀)]`.
Catalogue: nt-def-fine-moduli-space. -/
theorem IsFineModuliSpace.representableBy {C : Type u} [Category.{v} C]
    {M : ModuliProblem.{v} C} {pt V : C} (h : M.IsFineModuliSpace pt V) :
    Nonempty (M.quotientFunctor.RepresentableBy V) := by
  obtain ⟨-, m₀, hm₀⟩ := h
  have bij : ∀ T : C, Function.Bijective
      fun φ : T ⟶ V => (Quotient.mk (M.rel T) (M.functor.map φ.op m₀)) := fun T =>
    ⟨fun φ ψ e => (hm₀ T _).unique (Quotient.exact e) ((M.rel T).iseqv.refl _), fun q => by
      obtain ⟨m, rfl⟩ := Quotient.mk_surjective q
      obtain ⟨φ, hφ, -⟩ := hm₀ T m
      exact ⟨φ, Quotient.sound hφ⟩⟩
  exact ⟨{ homEquiv := fun {T} => Equiv.ofBijective _ (bij T)
           homEquiv_comp := fun f g =>
             congrArg (Quotient.mk (M.rel _)) (by rw [op_comp, Functor.map_comp_apply]) }⟩

/-- The swap problem (maps to `Bool` up to `m ≈ ¬m`) has the point as a coarse moduli space but
no fine one there: no family over the point pulls back to `id : Bool → Bool` up to swapping.
Catalogue: nt-def-fine-moduli-space. -/
theorem swapProblem_coarse_not_fine :
    swapProblem.IsCoarseModuliSpace PUnit PUnit ∧ ¬ swapProblem.IsFineModuliSpace PUnit PUnit := by
  have hpt : ∀ v w : PUnit.{1} ⟶ PUnit.{1}, v = w := fun _ _ =>
    ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _
  have hq : ∀ a b : Quotient (swapProblem.rel PUnit), a = b := fun a b =>
    @Subsingleton.elim _ swapProblem_quotientFunctor.1 a b
  let α : Quotient (swapProblem.rel PUnit) ≃ (PUnit.{1} ⟶ PUnit.{1}) :=
    { toFun := fun _ => 𝟙 _
      invFun := fun _ => Quotient.mk _ (TypeCat.ofHom fun _ => true)
      left_inv := fun _ => hq _ _
      right_inv := fun _ => hpt _ _ }
  refine ⟨⟨⟨α, fun _ _ => ⟨TypeCat.ofHom fun _ => PUnit.unit, fun _ => hpt _ _⟩,
    fun _ β _ => ⟨β (α.symm (𝟙 _)), fun v => ?_⟩⟩⟩, ?_⟩
  · rw [hpt v (𝟙 _)]
    simp
  · rintro ⟨-, m₀, hm₀⟩
    change (PUnit.{1} ⟶ Bool) at m₀
    obtain ⟨φ, hφ, -⟩ := hm₀ Bool (TypeCat.ofHom id)
    have hc : ∀ L : Bool ⟶ Bool, (swapRel Bool).r L (TypeCat.ofHom id) → L true = L false →
        False := by
      intro L hL h1
      rcases hL with e | e
      · rw [e] at h1
        simp at h1
      · have := (e true).symm.trans (h1.trans (e false))
        simp at this
    refine hc (swapProblem.functor.map φ.op m₀) hφ ?_
    show m₀ (φ true) = m₀ (φ false)
    rw [Subsingleton.elim (φ true) (φ false)]

/-- Degenerate solution: the one-point type is a coarse moduli space of the problem it
represents, with points taken out of the one-point type and `α` the identity of `PUnit ⟶ PUnit`.
Catalogue: nt-def-coarse-moduli-space. -/
def solutionPoint : (representable (PUnit.{1} : Type)).Solution PUnit PUnit where
  α := representableEquiv PUnit PUnit
  regular _ m := ⟨m, fun _ => rfl⟩
  universal Z β h := by
    obtain ⟨g, hg⟩ := h PUnit (𝟙 (PUnit.{1} : Type))
    exact ⟨g, fun v => (congrArg (fun x => β (Quotient.mk ((representable PUnit).rel PUnit) x))
      (Category.comp_id v).symm).trans (hg v)⟩

end AlgebraicGeometry.ModuliProblem

namespace AlgebraicGeometry.Scheme

section

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

private lemma spec_comp_algebraMap (σ : Ω ≃ₐ[k] Ω) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp

private lemma spec_one :
    Spec.map (CommRingCat.ofHom ((1 : Ω ≃ₐ[k] Ω) : Ω →+* Ω)) = 𝟙 (Spec (.of Ω)) := by
  rw [← Spec.map_id]
  congr 1

private lemma spec_mul (σ τ : Ω ≃ₐ[k] Ω) :
    Spec.map (CommRingCat.ofHom ((σ * τ : Ω ≃ₐ[k] Ω) : Ω →+* Ω)) =
      Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω)) := by
  rw [← Spec.map_comp]
  congr 1

variable {V₀ : Scheme.{u}} (g : V₀ ⟶ Spec (.of k))

/-- The `Ω`-points of `V₀ ×_k Ω` over `Ω`. -/
abbrev BCPoints : Type u :=
  {P : Spec (.of Ω) ⟶ pullback g (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) //
    P ≫ pullback.snd _ _ = 𝟙 _}

/-- `σP` for an `Ω`-point `P` of `V₀ ×_k Ω`: `σ` applied to the coordinates of `P`. -/
noncomputable def baseChangeAct (σ : Ω ≃ₐ[k] Ω) (P : BCPoints (Ω := Ω) g) : BCPoints (Ω := Ω) g :=
  ⟨pullback.lift (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ P.1 ≫ pullback.fst _ _) (𝟙 _) (by
      rw [Category.id_comp, Category.assoc, Category.assoc, pullback.condition,
        ← Category.assoc P.1, P.2, Category.id_comp, spec_comp_algebraMap]),
    pullback.lift_snd _ _ _⟩

private lemma baseChangeAct_fst (σ : Ω ≃ₐ[k] Ω) (P : BCPoints (Ω := Ω) g) :
    (baseChangeAct g σ P).1 ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ P.1 ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _

private lemma baseChangeAct_snd (σ : Ω ≃ₐ[k] Ω) (P : BCPoints (Ω := Ω) g) :
    (baseChangeAct g σ P).1 ≫ pullback.snd _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

private lemma baseChangeAct_one (P : BCPoints (Ω := Ω) g) : baseChangeAct g 1 P = P := by
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [baseChangeAct_fst, spec_one, Category.id_comp]
  · rw [baseChangeAct_snd, P.2]

private lemma baseChangeAct_mul (σ τ : Ω ≃ₐ[k] Ω) (P : BCPoints (Ω := Ω) g) :
    baseChangeAct g (σ * τ) P = baseChangeAct g σ (baseChangeAct g τ P) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [baseChangeAct_fst, baseChangeAct_fst, baseChangeAct_fst, spec_mul, Category.assoc]
  · rw [baseChangeAct_snd, baseChangeAct_snd]

/-- The action `σ ↦ (P ↦ σP)` of `Aut(Ω/k)` on `(V₀ ×_k Ω)(Ω)`. -/
noncomputable def baseChangeAction : (Ω ≃ₐ[k] Ω) →* Equiv.Perm (BCPoints (Ω := Ω) g) where
  toFun σ :=
    { toFun := baseChangeAct g σ
      invFun := baseChangeAct g σ⁻¹
      left_inv := fun P => by rw [← baseChangeAct_mul, inv_mul_cancel, baseChangeAct_one]
      right_inv := fun P => by rw [← baseChangeAct_mul, mul_inv_cancel, baseChangeAct_one] }
  map_one' := Equiv.ext fun P => baseChangeAct_one g P
  map_mul' σ τ := Equiv.ext fun P => baseChangeAct_mul g σ τ P

/-- If `V = V₀ ×_k Ω` comes from a `k`-scheme `V₀` and `σ` acts on `V(Ω)` through the
coordinates, then `^σV ≅ V` over `Ω` by the canonical isomorphism, which sends `^σP` to `σP`; so
the action is regular.
Catalogue: nt-def-regular-action-of-aut-k-on-v. -/
theorem isRegularAutAction_baseChange :
    IsRegularAutAction (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
      (baseChangeAction g) := by
  intro σ
  refine ⟨pullbackLeftPullbackSndIso g _ _ ≪≫ pullback.congrHom rfl (spec_comp_algebraMap σ),
    by simp [pullback.map, pullback.lift_snd], fun P => ?_⟩
  change _ = (baseChangeAct g σ P).1
  apply pullback.hom_ext
  · rw [baseChangeAct_fst]
    simp [pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]
  · rw [baseChangeAct_snd]
    simp [pullback.map, pullback.lift_snd]

end

/-- Degenerate case `V = Spec Ω`: `V(Ω)` is one point and every action is regular, the
isomorphism `^σV ≅ V` being the projection `Spec Ω ×_{Ω, σ} Spec Ω → Spec Ω`, which is `Ω`-linear.
Catalogue: nt-def-regular-action-of-aut-k-on-v. -/
theorem isRegularAutAction_spec {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    (ρ : (Ω ≃ₐ[k] Ω) →* Equiv.Perm {P : Spec (.of Ω) ⟶ Spec (.of Ω) // P ≫ 𝟙 _ = 𝟙 _}) :
    IsRegularAutAction (𝟙 (Spec (.of Ω))) ρ := by
  intro σ
  refine ⟨asIso (pullback.snd (𝟙 _) _), by simp, fun P => ?_⟩
  have h : ∀ Q : {P : Spec (.of Ω) ⟶ Spec (.of Ω) // P ≫ 𝟙 _ = 𝟙 _}, Q.1 = 𝟙 _ :=
    fun Q => by simpa using Q.2
  rw [h (ρ σ P), asIso_hom]
  exact pullback.lift_snd _ _ _

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ModuliProblem.PrepWitness

/-- `R ↦ {E / R Weierstrass with Δ invertible}`, functorial by base change. -/
noncomputable def ellipticWeierstrass : CommRingCat.{u} ⥤ Type u where
  obj R := {W : WeierstrassCurve R // W.IsElliptic}
  map f := TypeCat.ofHom fun W =>
    ⟨W.1.map f.hom, by have := W.2; infer_instance⟩
  map_id R := by
    refine ConcreteCategory.hom_ext _ _ fun W => Subtype.ext ?_
    exact W.1.map_id
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun W => Subtype.ext ?_
    exact (W.1.map_map f.hom g.hom).symm

/-- Isomorphism of Weierstrass elliptic curves over `R` (a change of variables). -/
def isoRel (R : Type u) [CommRing R] : Setoid {W : WeierstrassCurve R // W.IsElliptic} :=
  (MulAction.orbitRel (WeierstrassCurve.VariableChange R) (WeierstrassCurve R)).comap Subtype.val

/-- The affine line `𝔸¹_ℚ` as a `ℚ`-scheme. -/
noncomputable abbrev line : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝔸(PUnit; Spec (CommRingCat.of ℚ)) ↘ Spec (CommRingCat.of ℚ))

/-- The point `Spec ℚ` of the category of `ℚ`-schemes. -/
noncomputable abbrev ratPt : Over (Spec (CommRingCat.of ℚ)) := Over.mk (𝟙 _)

/-- The coordinate function `x` on `𝔸¹_ℚ`. -/
noncomputable abbrev lineCoord : Γ(line.left, ⊤) := AffineSpace.coord _ PUnit.unit

/-- The moduli problem of regular functions on `ℚ`-schemes: `M(T) = Γ(T, 𝒪_T)`, pulled
back along morphisms, with `≈` equality. Its `ℚ`-points are the rational numbers. -/
noncomputable def functions : ModuliProblem.{0} (Over (Spec (CommRingCat.of ℚ))) where
  functor := (Over.forget _).op ⋙ Scheme.Γ ⋙ forget CommRingCat
  rel _ := ⟨Eq, eq_equivalence⟩
  map_rel := by
    intro T S φ m m' h
    change m = m' at h
    subst h
    rfl

/-- `ℚ`-morphisms `T ⟶ 𝔸¹_ℚ` are the regular functions on `T`, by `f ↦ f^*(x)`. -/
noncomputable def lineEquiv (T : Over (Spec (CommRingCat.of ℚ))) :
    (T ⟶ line) ≃ Γ(T.left, ⊤) where
  toFun f := f.left.appTop lineCoord
  invFun m := Over.homMk (AffineSpace.homOfVector T.hom fun _ => m)
    (AffineSpace.homOfVector_over _ _)
  left_inv f := by
    ext1
    apply AffineSpace.hom_ext
    · simpa using (Over.w f).symm
    · intro i
      cases i
      simp
  right_inv m := by simp

/-- `lineEquiv` is compatible with pulling back along `φ : T ⟶ S`. -/
lemma lineEquiv_comp {T S : Over (Spec (CommRingCat.of ℚ))} (φ : T ⟶ S) (f : S ⟶ line) :
    lineEquiv T (φ ≫ f) = functions.functor.map φ.op (lineEquiv S f) := by
  change (φ.left ≫ f.left).appTop lineCoord = φ.left.appTop (f.left.appTop lineCoord)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- `M(ℚ)/≈ ≃ 𝔸¹(ℚ)` for the problem of regular functions, `[m] ↦` the point `x = m`. -/
noncomputable def functionsEquiv : Quotient (functions.rel ratPt) ≃ (ratPt ⟶ line) where
  toFun := Quotient.lift (lineEquiv ratPt).symm fun _ _ h => congrArg _ h
  invFun v := Quotient.mk _ (lineEquiv ratPt v)
  left_inv q := by
    obtain ⟨m, rfl⟩ := Quotient.mk_surjective q
    exact congrArg (Quotient.mk _) ((lineEquiv ratPt).apply_symm_apply m)
  right_inv v := (lineEquiv ratPt).symm_apply_apply v

end AlgebraicGeometry.ModuliProblem.PrepWitness

namespace AlgebraicGeometry.ModuliProblem

open PrepWitness

/-- The moduli problem of elliptic curves up to isomorphism on `ℚ`-schemes `T`: Weierstrass
curves over `Γ(T, 𝒪_T)` with invertible discriminant, `≈` a change of variables over `Γ(T)`.
Milne's moduli problem of elliptic curves over `k = ℚ`, with families restricted to those with a
global Weierstrass equation (every elliptic curve over a field has one).
Catalogue: nt-def-moduli-problem. -/
noncomputable def ellCurves_prepWitness :
    ModuliProblem.{0} (Over (Spec (CommRingCat.of ℚ))) where
  functor := (Over.forget _).op ⋙ Scheme.Γ ⋙ ellipticWeierstrass
  rel T := isoRel Γ(T.left, ⊤)
  map_rel := by
    rintro T S φ m m' ⟨C, hC⟩
    exact ⟨C.map (Scheme.Γ.map ((Over.forget _).op.map φ.op)).hom,
      (WeierstrassCurve.map_variableChange m'.1 C _).trans
        (congrArg (fun W : WeierstrassCurve Γ(S.left, ⊤) => W.map _) hC)⟩

/-- The affine line `𝔸¹_ℚ`, with `α : [m] ↦ (x = m)`, is a solution of the moduli problem of
regular functions on `ℚ`-schemes (Milne's setting with `k = ℚ`, `pt = Spec ℚ`): a function `m` on
`T` gives the morphism `T ⟶ 𝔸¹` with `x ↦ m`, inducing `t ↦ α(m_t)`, and universality is read off
at the family `(𝔸¹, x)`.
Catalogue: nt-def-coarse-moduli-space. -/
noncomputable def lineSolution_prepWitness : functions.Solution ratPt line where
  α := functionsEquiv
  regular T m := ⟨(lineEquiv T).symm m, fun t => by
    change (lineEquiv ratPt).symm (functions.functor.map t.op m) = _
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [lineEquiv_comp]
    exact congrArg _ ((lineEquiv T).apply_symm_apply m).symm⟩
  universal Z β h := by
    obtain ⟨g, hg⟩ := h line lineCoord
    refine ⟨g, fun v => ?_⟩
    have e : lineEquiv ratPt v = functions.functor.map v.op lineCoord := by
      rw [← Category.comp_id v, lineEquiv_comp, Category.comp_id]
      rfl
    exact (congrArg (fun m => β (Quotient.mk _ m)) e).trans (hg v)

end AlgebraicGeometry.ModuliProblem
