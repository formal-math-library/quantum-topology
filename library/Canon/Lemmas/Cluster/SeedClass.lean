import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Wellposed
import Mathlib.CategoryTheory.Groupoid.Discrete

/-!
# The seeds and the coordinate changes of a class of seeds

The groupoid of seeds is a quotient of the free groupoid on the mutations and the seed
isomorphisms, so a statement about all its morphisms is proved on the two kinds of steps and
carried through identities, composites and inverses.  This file does so for

* a property of seeds that no step changes: it holds for every seed joined to one that has it;
* monomial coordinate changes: if every step acts on the tori by a map that sends characters to
  characters, and so does its inverse, then so does every morphism.

The seed of rank one is the example: its `X`-mutation is monomial, and its `A`-mutation
`A ↦ 2 / A` is not.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Quiver.FreeGroupoid

variable {V : Type*} [Quiver V]

/-- A property of the morphisms of the free groupoid on a quiver that holds for the arrows of the
quiver and is kept by identities, composites and inverses holds for every morphism. -/
theorem hom_induction {P : ∀ {X Y : Quiver.FreeGroupoid V}, (X ⟶ Y) → Prop}
    (id : ∀ X : Quiver.FreeGroupoid V, P (𝟙 X))
    (comp : ∀ {X Y Z : Quiver.FreeGroupoid V} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (inv : ∀ {X Y : Quiver.FreeGroupoid V} (f : X ⟶ Y), P f → P (Groupoid.inv f))
    (of : ∀ {X Y : V} (e : X ⟶ Y), P ((Quiver.FreeGroupoid.of V).map e))
    {X Y : Quiver.FreeGroupoid V} (g : X ⟶ Y) : P g := by
  refine CategoryTheory.Quotient.induction (r := redStep) (P := P) ?_ g
  intro x y f
  refine Paths.induction (fun {a b} p => P ((Quotient.functor redStep).map p)) ?_ ?_ f
  · intro v
    exact id _
  · intro u v w p q ih
    refine comp ((Quotient.functor redStep).map p)
      ((Quotient.functor redStep).map ((Paths.of (Quiver.Symmetrify V)).map q)) ih ?_
    cases q with
    | inl e => exact of e
    | inr e => exact inv _ (of e)

end Quiver.FreeGroupoid

namespace AlgebraicGeometry.PositiveBirationalIso

variable {H₁ H₂ H₃ : PositiveTorus}

/-- A birational isomorphism of split tori is monomial if it pulls every character back to a
character and its inverse does so too. -/
def IsMonomial (ψ : PositiveBirationalIso H₁ H₂) : Prop :=
  (∀ v : H₂.Λ, ∃ w : H₁.Λ, ψ.pullback (algebraMap (AddMonoidAlgebra ℚ H₂.Λ)
      (torusScheme ℚ H₂.Λ).functionField (AddMonoidAlgebra.single v (1 : ℚ))) =
    algebraMap (AddMonoidAlgebra ℚ H₁.Λ) (torusScheme ℚ H₁.Λ).functionField
      (AddMonoidAlgebra.single w (1 : ℚ))) ∧
  ∀ w : H₁.Λ, ∃ v : H₂.Λ, ψ.pullback.symm (algebraMap (AddMonoidAlgebra ℚ H₁.Λ)
      (torusScheme ℚ H₁.Λ).functionField (AddMonoidAlgebra.single w (1 : ℚ))) =
    algebraMap (AddMonoidAlgebra ℚ H₂.Λ) (torusScheme ℚ H₂.Λ).functionField
      (AddMonoidAlgebra.single v (1 : ℚ))

/-- A birational isomorphism that pulls the character of `v` back to the character of `φ v`, for
a bijection `φ` of the lattices, is monomial. -/
theorem isMonomial_of_pullback_eq (ψ : PositiveBirationalIso H₁ H₂) (φ : H₂.Λ ≃ H₁.Λ)
    (h : ∀ v : H₂.Λ, ψ.pullback (algebraMap (AddMonoidAlgebra ℚ H₂.Λ)
      (torusScheme ℚ H₂.Λ).functionField (AddMonoidAlgebra.single v (1 : ℚ))) =
    algebraMap (AddMonoidAlgebra ℚ H₁.Λ) (torusScheme ℚ H₁.Λ).functionField
      (AddMonoidAlgebra.single (φ v) (1 : ℚ))) : ψ.IsMonomial := by
  refine ⟨fun v => ⟨φ v, h v⟩, fun w => ⟨φ.symm w, ?_⟩⟩
  rw [RingEquiv.symm_apply_eq, h, Equiv.apply_symm_apply]

/-- The birational isomorphism `PositiveTorus.monomialIso e` of split tori given by an isomorphism
`e` of their lattices is monomial. -/
theorem isMonomial_monomialIso (e : H₂.Λ ≃+ H₁.Λ) : (PositiveTorus.monomialIso e).IsMonomial :=
  isMonomial_of_pullback_eq _ e.toEquiv fun _ =>
    (latticeTorus.monomialPullback_algebraMap e _).trans
      (congrArg _ (AddMonoidAlgebra.domCongr_single (R := ℚ) (A := ℚ) _ _ _))

/-- The identity birational isomorphism of a split torus is monomial. -/
theorem isMonomial_id (H : PositiveTorus.Birational) :
    IsMonomial (𝟙 H : PositiveBirationalIso H H) :=
  isMonomial_of_pullback_eq _ (Equiv.refl _) fun _ => rfl

/-- The composite of two monomial birational isomorphisms is monomial. -/
theorem IsMonomial.comp {H₁ H₂ H₃ : PositiveTorus.Birational} {ψ : H₁ ⟶ H₂} {φ : H₂ ⟶ H₃}
    (hψ : IsMonomial (ψ : PositiveBirationalIso H₁ H₂))
    (hφ : IsMonomial (φ : PositiveBirationalIso H₂ H₃)) :
    IsMonomial (ψ ≫ φ : PositiveBirationalIso H₁ H₃) := by
  refine ⟨fun v => ?_, fun w => ?_⟩
  · obtain ⟨u, hu⟩ := hφ.1 v
    obtain ⟨w, hw⟩ := hψ.1 u
    exact ⟨w, (congrArg _ hu).trans hw⟩
  · obtain ⟨u, hu⟩ := hψ.2 w
    obtain ⟨v, hv⟩ := hφ.2 u
    exact ⟨v, (congrArg _ hu).trans hv⟩

/-- The inverse of a monomial birational isomorphism is monomial. -/
theorem IsMonomial.inv {H₁ H₂ : PositiveTorus.Birational} {ψ : H₁ ⟶ H₂}
    (hψ : IsMonomial (ψ : PositiveBirationalIso H₁ H₂)) :
    IsMonomial (Groupoid.inv ψ : PositiveBirationalIso H₂ H₁) :=
  ⟨hψ.2, hψ.1⟩

end AlgebraicGeometry.PositiveBirationalIso

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-! ### Properties shared by all the seeds of a class -/

/-- A property of seeds that no cluster step changes, as a functor on the groupoid of all the
seeds. -/
def invariantFunctor (Q : LatticeSeed I Λ → Prop)
    (hQ : ∀ {v w : LatticeSeed I Λ}, v.ClusterStep w → (Q v ↔ Q w)) :
    ClusterModularGroupoid I Λ ⥤ Discrete Prop :=
  CategoryTheory.Quotient.lift _
    (Quiver.FreeGroupoid.lift
      { obj := fun v => ⟨Q v⟩
        map := fun e => Discrete.eqToHom (propext (hQ e)) })
    (fun _ _ _ _ _ => Subsingleton.elim _ _)

/-- A property of seeds that no cluster step changes holds for every seed of the class of a seed
that has it. -/
theorem of_mem_component (Q : LatticeSeed I Λ → Prop)
    (hQ : ∀ {v w : LatticeSeed I Λ}, v.ClusterStep w → (Q v ↔ Q w))
    {s : LatticeSeed I Λ} (hs : Q s) (α : ClusterModularGroupoid.Component s) :
    Q α.obj.as.as := by
  have hz : Zigzag α.obj ⟨⟨s⟩⟩ := Quotient.exact' α.property
  have h : Q α.obj.as.as = Q s :=
    eq_of_zigzag _ (zigzag_obj_of_zigzag (invariantFunctor Q hQ) hz)
  exact h.symm ▸ hs

/-- No cluster step changes the statement that the multipliers at the indices that are not frozen
are all `m`. -/
theorem multiplier_iff_of_clusterStep (m : ℤ) {v w : LatticeSeed I Λ} (e : v.ClusterStep w) :
    (∀ a, a ∉ v.frozen → v.d a = m) ↔ ∀ a, a ∉ w.frozen → w.d a = m := by
  cases e with
  | mutate k hk => exact Iff.rfl
  | iso e =>
    refine ⟨fun h b hb => ?_, fun h a ha => ?_⟩
    · have h1 := h (e.σ.symm b) fun hf => hb (by
        have := (e.frozen_iff (e.σ.symm b)).2 hf
        rwa [Equiv.apply_symm_apply] at this)
      rwa [← e.d_eq, Equiv.apply_symm_apply] at h1
    · have h1 := h (e.σ a) fun hf => ha ((e.frozen_iff a).1 hf)
      rwa [e.d_eq] at h1

/-- No cluster step changes the statement that all the indices are frozen and that the entry of
the exchange matrix at an index of multiplier `2` and an index of multiplier `1` is `c`: a seed
with all its indices frozen has no mutation, and a seed isomorphism keeps the multipliers and
the form. -/
theorem frozenSign_iff_of_clusterStep (c : ℚ) {v w : LatticeSeed I Λ} (e : v.ClusterStep w) :
    (v.frozen = Set.univ ∧ ∀ a b, v.d a = 2 → v.d b = 1 → v.toSeed.ε a b = c) ↔
      (w.frozen = Set.univ ∧ ∀ a b, w.d a = 2 → w.d b = 1 → w.toSeed.ε a b = c) := by
  cases e with
  | mutate k hk =>
    exact ⟨fun h => absurd (h.1 ▸ Set.mem_univ k) hk, fun h => absurd (h.1 ▸ Set.mem_univ k) hk⟩
  | iso e =>
    have hε (a b : I) : w.toSeed.ε (e.σ a) (e.σ b) = v.toSeed.ε a b := by
      show w.form (w.basis (e.σ a)) (w.basis (e.σ b)) * w.d (e.σ b) =
        v.form (v.basis a) (v.basis b) * v.d b
      rw [e.form_eq, e.d_eq]
    refine ⟨fun h => ⟨Set.eq_univ_of_forall fun b => ?_, fun a b ha hb => ?_⟩,
      fun h => ⟨Set.eq_univ_of_forall fun a => ?_, fun a b ha hb => ?_⟩⟩
    · have := (e.frozen_iff (e.σ.symm b)).2 (h.1 ▸ Set.mem_univ _)
      rwa [Equiv.apply_symm_apply] at this
    · have h1 := h.2 (e.σ.symm a) (e.σ.symm b)
        (by rw [← e.d_eq, Equiv.apply_symm_apply]; exact ha)
        (by rw [← e.d_eq, Equiv.apply_symm_apply]; exact hb)
      rwa [← hε, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    · exact (e.frozen_iff a).1 (h.1 ▸ Set.mem_univ _)
    · have h1 := h.2 (e.σ a) (e.σ b) (by rw [e.d_eq]; exact ha) (by rw [e.d_eq]; exact hb)
      rwa [hε] at h1

/-! ### Monomial coordinate changes -/

/-- If, on the seeds with the property `Q`, which no cluster step changes, every step acts on the
tori by a monomial map, then so does every morphism of the free groupoid on the steps. -/
theorem isMonomial_lift_map (S : LatticeSeed I Λ ⥤q PositiveTorus.Birational)
    (Q : LatticeSeed I Λ → Prop)
    (hQ : ∀ {v w : LatticeSeed I Λ}, v.ClusterStep w → (Q v ↔ Q w))
    (hS : ∀ {v w : LatticeSeed I Λ} (e : v.ClusterStep w), Q v →
      PositiveBirationalIso.IsMonomial (S.map e))
    {X Y : Quiver.FreeGroupoid (LatticeSeed I Λ)} (g : X ⟶ Y) :
    (Q X.as ↔ Q Y.as) ∧
      (Q X.as → PositiveBirationalIso.IsMonomial ((Quiver.FreeGroupoid.lift S).map g)) := by
  refine Quiver.FreeGroupoid.hom_induction
    (P := fun {X Y} g => (Q X.as ↔ Q Y.as) ∧
      (Q X.as → PositiveBirationalIso.IsMonomial ((Quiver.FreeGroupoid.lift S).map g)))
    ?_ ?_ ?_ ?_ g
  · intro X
    refine ⟨Iff.rfl, fun _ => ?_⟩
    rw [CategoryTheory.Functor.map_id]
    exact PositiveBirationalIso.isMonomial_id _
  · intro X Y Z f g hf hg
    refine ⟨hf.1.trans hg.1, fun h => ?_⟩
    rw [CategoryTheory.Functor.map_comp]
    exact (hf.2 h).comp (hg.2 (hf.1.1 h))
  · intro X Y f hf
    refine ⟨hf.1.symm, fun h => ?_⟩
    rw [Groupoid.inv_eq_inv, CategoryTheory.Functor.map_inv, ← Groupoid.inv_eq_inv]
    exact (hf.2 (hf.1.2 h)).inv
  · intro v w e
    refine ⟨hQ e, fun h => ?_⟩
    have he : (Quiver.FreeGroupoid.lift S).map ((Quiver.FreeGroupoid.of _).map e) = S.map e :=
      Category.id_comp _
    rw [he]
    exact hS e h

/-- The same for a functor on the groupoid of seeds that is given on the steps. -/
theorem isMonomial_quotientLift_map (S : LatticeSeed I Λ ⥤q PositiveTorus.Birational)
    (Q : LatticeSeed I Λ → Prop)
    (hQ : ∀ {v w : LatticeSeed I Λ}, v.ClusterStep w → (Q v ↔ Q w))
    (hS : ∀ {v w : LatticeSeed I Λ} (e : v.ClusterStep w), Q v →
      PositiveBirationalIso.IsMonomial (S.map e))
    (hr : ∀ (x y : Quiver.FreeGroupoid (LatticeSeed I Λ)) (f₁ f₂ : x ⟶ y), TrivialHomRel f₁ f₂ →
      (Quiver.FreeGroupoid.lift S).map f₁ = (Quiver.FreeGroupoid.lift S).map f₂)
    {X Y : ClusterModularGroupoid I Λ} (g : X ⟶ Y) (hX : Q X.as.as) :
    PositiveBirationalIso.IsMonomial
      ((CategoryTheory.Quotient.lift TrivialHomRel (Quiver.FreeGroupoid.lift S) hr).map g) := by
  revert hX
  refine CategoryTheory.Quotient.induction (r := TrivialHomRel)
    (P := fun {X Y} g => Q X.as.as → PositiveBirationalIso.IsMonomial
      ((CategoryTheory.Quotient.lift TrivialHomRel (Quiver.FreeGroupoid.lift S) hr).map g)) ?_ g
  intro x y f hx
  exact (isMonomial_lift_map S Q hQ hS f).2 hx

/-- No cluster step changes the vanishing of the form of a seed. -/
theorem form_eq_zero_iff_of_clusterStep {v w : LatticeSeed I Λ} (e : v.ClusterStep w) :
    v.form = 0 ↔ w.form = 0 := by
  cases e with
  | mutate k hk => exact Iff.rfl
  | iso e =>
    refine ⟨fun h => w.basis.ext fun i => w.basis.ext fun j => ?_,
      fun h => v.basis.ext fun i => v.basis.ext fun j => ?_⟩
    · have h1 := e.form_eq (e.σ.symm i) (e.σ.symm j)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, h] at h1
      exact h1
    · have h1 := e.form_eq i j
      rw [h] at h1
      exact h1.symm

/-- A step from a seed whose form vanishes acts on the `X`-tori by a monomial map: the mutation
pulls every character back to itself. -/
theorem isMonomial_xStep_map {v w : LatticeSeed I Λ} (e : v.ClusterStep w) (hv : v.form = 0) :
    PositiveBirationalIso.IsMonomial (xStep.map e) := by
  cases e with
  | mutate k hk =>
    refine PositiveBirationalIso.isMonomial_of_pullback_eq _ (Equiv.refl _) fun u => ?_
    have hf : (fun i : I => if i = k then (0 : ℤ) else -⌊v.toSeed.ε i k⌋) = 0 := by
      funext i
      have hε : v.toSeed.ε i k = 0 := by
        show v.form (v.basis i) (v.basis k) * v.d k = 0
        rw [hv, LinearMap.zero_apply, LinearMap.zero_apply, zero_mul]
      rw [hε, Int.floor_zero, neg_zero, ite_self]
      rfl
    have hn : ((v.mutate k hk).basis.constr ℤ fun i => if i = k then (0 : ℤ)
        else -⌊v.toSeed.ε i k⌋) u = 0 := by
      rw [hf, map_zero]
      rfl
    have h := xMutationIso_pullback_single v k hk u
    rw [hn, zpow_zero, mul_one] at h
    exact h
  | iso e => exact PositiveBirationalIso.isMonomial_monomialIso _

/-- Every morphism from a seed whose form vanishes acts on the `X`-tori by a monomial map. -/
theorem isMonomial_xOnG_map {X Y : ClusterModularGroupoid I Λ} (g : X ⟶ Y)
    (hX : X.as.as.form = 0) : PositiveBirationalIso.IsMonomial (xOnG.map g) :=
  isMonomial_quotientLift_map xStep (fun v => v.form = 0) form_eq_zero_iff_of_clusterStep
    isMonomial_xStep_map xFree_respects g hX

end ClusterEnsemble.LatticeSeed

namespace ClusterEnsemble

/-! ### The objects and the morphisms of one step -/

namespace ClusterModularGroupoid.Component

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- The object of the seed `s` in the component of `s`. -/
def base (s : LatticeSeed I Λ) : ClusterModularGroupoid.Component s :=
  ⟨⟨⟨s⟩⟩, rfl⟩

/-- The object of the target `t` of a step `e : s → t` in the component of `s`. -/
def stepObj {s t : LatticeSeed I Λ} (e : s.ClusterStep t) : ClusterModularGroupoid.Component s :=
  ⟨⟨⟨t⟩⟩, Quotient.sound (Zigzag.of_inv ((CategoryTheory.Quotient.functor _).map
    ((Quiver.FreeGroupoid.of _).map e)))⟩

/-- The class in the component of `s` of the one-step transformation `e : s → t`. -/
def stepHom {s t : LatticeSeed I Λ} (e : s.ClusterStep t) : base s ⟶ stepObj e :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map ((Quiver.FreeGroupoid.of _).map e))

end ClusterModularGroupoid.Component

/-! ### The seed of rank one -/

/-- The seed of rank one: `I = Fin 1`, nothing frozen, `ε = 0`, `d = 1`. -/
def rankOneSeed : Seed (Fin 1) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by rw [Matrix.zero_apply, Int.cast_zero]⟩
  d := ![1]
  d_pos := by decide
  gcd_d _ := by decide
  skew _ _ := by rw [Matrix.zero_apply, Matrix.zero_apply, zero_div, zero_div, neg_zero]

/-- The index `0` of the seed of rank one is not frozen. -/
theorem zero_notMem_frozen_rankOneSeed : (0 : Fin 1) ∉ rankOneSeed.toLatticeSeed.frozen :=
  Set.notMem_empty 0

/-- The form of the seed of rank one vanishes. -/
theorem form_rankOneSeed : rankOneSeed.toLatticeSeed.form = 0 := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  show ∑ a, ∑ b, ((v a : ℚ) * w b) * (rankOneSeed.ε a b / rankOneSeed.d b) = 0
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [show rankOneSeed.ε a b = 0 from rfl, zero_div, mul_zero]

/-- The seed of rank one is its own Langlands dual. -/
theorem langlandsDual_rankOneSeed : rankOneSeed.langlandsDual = rankOneSeed := by
  have hD : Finset.univ.lcm ![(1 : ℤ)] = 1 := by decide
  ext i j
  · rfl
  · simp [Seed.langlandsDual, Seed.chiralDual, Seed.transpose, rankOneSeed]
  · fin_cases i
    show Finset.univ.lcm ![(1 : ℤ)] / 1 = 1
    rw [hD]
    rfl

/-- In the function field of a split torus, twice the inverse of a character is not a
character. -/
theorem two_div_character_ne (H : PositiveTorus) (b w : H.Λ) :
    (2 : (torusScheme ℚ H.Λ).functionField) /
        algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
          (AddMonoidAlgebra.single b (1 : ℚ)) ≠
      algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
        (AddMonoidAlgebra.single w (1 : ℚ)) := by
  intro h
  have hb : algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
      (AddMonoidAlgebra.single b (1 : ℚ)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (AddMonoidAlgebra.single_ne_zero.2 one_ne_zero)
  have h1 : (2 : (torusScheme ℚ H.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
        (AddMonoidAlgebra.single (w + b) (1 : ℚ)) := by
    rw [← mul_one (1 : ℚ), ← AddMonoidAlgebra.single_mul_single, map_mul, ← h,
      div_mul_cancel₀ _ hb]
  have h2 : algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField 2 = 2 :=
    map_ofNat _ 2
  rw [← h2] at h1
  have h3 := congrArg AddMonoidAlgebra.coeff (IsFractionRing.injective _ _ h1)
  rw [AddMonoidAlgebra.ofNat_def, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single] at h3
  rcases (Finsupp.single_eq_single_iff _ _ _ _).1 h3 with ⟨-, h21⟩ | ⟨h20, -⟩
  · norm_num at h21
  · norm_num at h20

/-- The `A`-mutation of the seed of rank one pulls the coordinate `A'` back to `2 / A`: both
exchange monomials are `1`. -/
theorem aMutationIso_rankOneSeed_pullback :
    (rankOneSeed.toLatticeSeed.aMutationIso 0 zero_notMem_frozen_rankOneSeed).pullback
      (algebraMap (AddMonoidAlgebra ℚ
          (rankOneSeed.toLatticeSeed.mutate 0 zero_notMem_frozen_rankOneSeed).aPositive.Λ)
        (torusScheme ℚ
          (rankOneSeed.toLatticeSeed.mutate 0 zero_notMem_frozen_rankOneSeed).aPositive.Λ).functionField
        (AddMonoidAlgebra.single
          ((rankOneSeed.toLatticeSeed.mutate 0 zero_notMem_frozen_rankOneSeed).quasidualBasis 0)
          (1 : ℚ))) =
    2 / algebraMap (AddMonoidAlgebra ℚ rankOneSeed.toLatticeSeed.aPositive.Λ)
      (torusScheme ℚ rankOneSeed.toLatticeSeed.aPositive.Λ).functionField
      (AddMonoidAlgebra.single (rankOneSeed.toLatticeSeed.quasidualBasis 0) (1 : ℚ)) := by
  have h0 : rankOneSeed.toLatticeSeed.toSeed.exchangeExponent 0
      (Seed.integral_row zero_notMem_frozen_rankOneSeed) 0 = 0 :=
    LatticeSeed.exchangeExponent_self_eq_zero _ 0 zero_notMem_frozen_rankOneSeed
  have hP : (rankOneSeed.toLatticeSeed.toSeed.aPlus 0 (Seed.integral_row zero_notMem_frozen_rankOneSeed) fun j =>
      (rankOneSeed.toLatticeSeed.aGeneric
        (rankOneSeed.toLatticeSeed.quasidualBasis j)).toMul) = 1 := by
    simp only [Seed.aPlus, Fin.prod_univ_one, h0, Int.toNat_zero, pow_zero]
  have hM : (rankOneSeed.toLatticeSeed.toSeed.aMinus 0 (Seed.integral_row zero_notMem_frozen_rankOneSeed) fun j =>
      (rankOneSeed.toLatticeSeed.aGeneric
        (rankOneSeed.toLatticeSeed.quasidualBasis j)).toMul) = 1 := by
    simp only [Seed.aMinus, Fin.prod_univ_one, h0, neg_zero, Int.toNat_zero, pow_zero]
  rw [LatticeSeed.aMutationIso_pullback_basis _ 0 _
    (LatticeSeed.aGeneric_isUnit _ 0 zero_notMem_frozen_rankOneSeed) 0]
  simp only [LatticeSeed.aMutation, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis,
    toMul_ofMul, hP, hM, Units.val_one]
  rw [div_eq_mul_inv, mul_comm]; norm_num
  left; rfl

/-- Every coordinate change of the `X`-tori over the class of a seed whose form vanishes pulls
every character back to a character. -/
theorem exists_pullback_xOnG_eq {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] {s : LatticeSeed I Λ} (hs : s.form = 0)
    (α β : ClusterModularGroupoid.Component s) (f : α ⟶ β)
    (v : (LatticeSeed.xOnG.obj β.obj).Λ) :
    ∃ w : (LatticeSeed.xOnG.obj α.obj).Λ,
      PositiveBirationalIso.pullback (LatticeSeed.xOnG.map f.hom)
        (algebraMap (AddMonoidAlgebra ℚ (LatticeSeed.xOnG.obj β.obj).Λ)
          (torusScheme ℚ (LatticeSeed.xOnG.obj β.obj).Λ).functionField
          (AddMonoidAlgebra.single v (1 : ℚ))) =
      algebraMap (AddMonoidAlgebra ℚ (LatticeSeed.xOnG.obj α.obj).Λ)
        (torusScheme ℚ (LatticeSeed.xOnG.obj α.obj).Λ).functionField
        (AddMonoidAlgebra.single w (1 : ℚ)) :=
  (LatticeSeed.isMonomial_xOnG_map f.hom (LatticeSeed.of_mem_component _
    LatticeSeed.form_eq_zero_iff_of_clusterStep hs α)).1 v

/-- Over the class of the seed of rank one, some coordinate change of the `A`-tori pulls a
character back to a function that is not a character: the mutation pulls `A'` back to
`2 / A`. -/
theorem exists_pullback_aOnG_ne (t : Seed (Fin 1)) (ht : t = rankOneSeed) :
    ∃ (α β : ClusterModularGroupoid.Component t.toLatticeSeed) (f : α ⟶ β)
      (v : (LatticeSeed.aOnG.obj β.obj).Λ), ∀ w : (LatticeSeed.aOnG.obj α.obj).Λ,
      PositiveBirationalIso.pullback (LatticeSeed.aOnG.map f.hom)
        (algebraMap (AddMonoidAlgebra ℚ (LatticeSeed.aOnG.obj β.obj).Λ)
          (torusScheme ℚ (LatticeSeed.aOnG.obj β.obj).Λ).functionField
          (AddMonoidAlgebra.single v (1 : ℚ))) ≠
      algebraMap (AddMonoidAlgebra ℚ (LatticeSeed.aOnG.obj α.obj).Λ)
        (torusScheme ℚ (LatticeSeed.aOnG.obj α.obj).Λ).functionField
        (AddMonoidAlgebra.single w (1 : ℚ)) := by
  subst ht
  refine ⟨ClusterModularGroupoid.Component.base _,
    ClusterModularGroupoid.Component.stepObj
      (LatticeSeed.ClusterStep.mutate 0 zero_notMem_frozen_rankOneSeed),
    ClusterModularGroupoid.Component.stepHom _,
    (rankOneSeed.toLatticeSeed.mutate 0 zero_notMem_frozen_rankOneSeed).quasidualBasis 0,
    fun w hw => ?_⟩
  have h1 : LatticeSeed.aOnG.map (ClusterModularGroupoid.Component.stepHom
      (LatticeSeed.ClusterStep.mutate 0 zero_notMem_frozen_rankOneSeed)).hom =
      rankOneSeed.toLatticeSeed.aMutationIso 0 zero_notMem_frozen_rankOneSeed :=
    Category.id_comp _
  rw [h1] at hw
  exact two_div_character_ne _ _ _ (aMutationIso_rankOneSeed_pullback.symm.trans hw)

end ClusterEnsemble
