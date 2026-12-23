import Canon.AlgebraicGeometry.FunctorOfPoints.Scheme
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap

universe v u

open CategoryTheory Opposite

namespace AlgebraicGeometry.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- The zero `R`-algebra `0`, on which every ideal is the unit ideal. -/
abbrev zeroAlg : CommAlgCat.{v} R := CommAlgCat.of R PUnit.{v + 1}

/-- The unique `R`-algebra map `B → 0`, a point of `Spec B` over the zero ring. -/
def toZeroAlg (B : CommAlgCat.{v} R) : B ⟶ zeroAlg :=
  CommAlgCat.ofHom
    { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }

section Open

variable {B : CommAlgCat.{v} R}

/-- `U_B = Spec B`: the open subfunctor of the unit ideal is all of `Spec B`. -/
theorem zariskiOpen_top : zariskiOpen (⊤ : Ideal B) = ⊤ := by
  ext A f
  exact ⟨fun _ => Set.mem_univ _, fun _ => Ideal.map_top f.hom⟩

/-- For a principal ideal, `U_(b)(A)` is the set of maps `f` with `f(b)` a unit (the basic open
`D(b)`). -/
theorem mem_zariskiOpen_span_singleton {A : CommAlgCat.{v} R} (b : B) (f : B ⟶ A) :
    f ∈ (zariskiOpen (Ideal.span {b})).obj A ↔ IsUnit (f.hom b) := by
  change Ideal.map f.hom (Ideal.span {b}) = ⊤ ↔ _
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]

/-- `U_0` is empty on every nonzero `R`-algebra `A`. -/
theorem zariskiOpen_bot_obj {A : CommAlgCat.{v} R} [Nontrivial A] :
    (zariskiOpen (⊥ : Ideal B)).obj A = ∅ := by
  ext f
  refine ⟨fun hf => ?_, fun hf => hf.elim⟩
  have hf' : Ideal.map f.hom (⊥ : Ideal B) = ⊤ := hf
  rw [Ideal.map_bot] at hf'
  have h1 : (1 : A) ∈ (⊥ : Ideal A) := by rw [hf']; exact Submodule.mem_top
  exact one_ne_zero (Ideal.mem_bot.1 h1)

end Open

section Closed

variable {B : CommAlgCat.{v} R} {I : Ideal B} {A : CommAlgCat.{v} R}

/-- `Z_I = Spec (B/I)`: a map `f : B → A` lies in `Z_I(A)` iff it factors through `B → B/I`. -/
theorem mem_zariskiClosed_iff (f : B ⟶ A) :
    f ∈ (zariskiClosed I).obj A ↔
      ∃ g : (B ⧸ I) →ₐ[R] A, f.hom = g.comp (Ideal.Quotient.mkₐ R I) := by
  constructor
  · intro hf
    exact ⟨Ideal.Quotient.liftₐ I f.hom hf, (Ideal.Quotient.liftₐ_comp I f.hom hf).symm⟩
  · rintro ⟨g, hg⟩ i hi
    rw [hg, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hi,
      map_zero]

/-- Over a field `A`, every point of `Spec B` lies in `U_I(A)` or in `Z_I(A)`. -/
theorem mem_zariskiOpen_or_mem_zariskiClosed_of_isField (hA : IsField A) (f : B ⟶ A) :
    f ∈ (zariskiOpen I).obj A ∨ f ∈ (zariskiClosed I).obj A := by
  by_cases h : ∀ i ∈ I, f.hom i = 0
  · exact Or.inr h
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    obtain ⟨j, hj⟩ := hA.mul_inv_cancel hne
    left
    change Ideal.map f.hom I = ⊤
    rw [Ideal.eq_top_iff_one, ← hj]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f.hom hi)

/-- On a nonzero `R`-algebra `A`, `U_I(A)` and `Z_I(A)` are disjoint. -/
theorem notMem_zariskiClosed_of_mem_zariskiOpen [Nontrivial A] (f : B ⟶ A)
    (hU : f ∈ (zariskiOpen I).obj A) : f ∉ (zariskiClosed I).obj A := by
  intro hZ
  have hU' : Ideal.map f.hom I = ⊤ := hU
  have hZ' : ∀ i ∈ I, f.hom i = 0 := hZ
  have hle : Ideal.map f.hom I ≤ ⊥ :=
    Ideal.map_le_iff_le_comap.2 fun i hi => Ideal.mem_comap.2 (Ideal.mem_bot.2 (hZ' i hi))
  have h1 : (1 : A) ∈ Ideal.map f.hom I := by rw [hU']; exact Submodule.mem_top
  exact one_ne_zero (Ideal.mem_bot.1 (hle h1))

end Closed

section OpenSubfunctor

/-- The whole `R`-functor is an open subfunctor of itself. -/
theorem isOpenSubfunctor_top (X : CommAlgCat.{v} R ⥤ Type v) :
    IsOpenSubfunctor (⊤ : Subfunctor X) := by
  intro B x
  refine ⟨⊤, ?_⟩
  rw [zariskiOpen_top]
  ext A f
  simp

/-- Each `U_I` is open in the general sense: its pullback along `Spec C → Spec B`, given by
`φ : B → C`, is `U_{φ(I)C}`. -/
theorem isOpenSubfunctor_zariskiOpen {B : CommAlgCat.{v} R} (I : Ideal B) :
    IsOpenSubfunctor (zariskiOpen I) := by
  intro C x
  refine ⟨Ideal.map (coyonedaEquiv x).hom I, ?_⟩
  ext A f
  have hx : x.app A f = coyonedaEquiv x ≫ f :=
    calc x.app A f = (coyonedaEquiv.symm (coyonedaEquiv x)).app A f := by
          rw [Equiv.symm_apply_apply]
      _ = coyonedaEquiv x ≫ f := rfl
  change Ideal.map (x.app A f).hom I = ⊤ ↔ Ideal.map f.hom (Ideal.map (coyonedaEquiv x).hom I) = ⊤
  rw [hx, CommAlgCat.hom_comp, ← Ideal.map_mapₐ]

/-- The empty subfunctor of `Spec B` is not open: every `U_I` contains the point `B → 0`. -/
theorem not_isOpenSubfunctor_bot (B : CommAlgCat.{v} R) :
    ¬ IsOpenSubfunctor (⊥ : Subfunctor (coyoneda.obj (op B))) := by
  intro h
  obtain ⟨I, hI⟩ := h B (𝟙 _)
  have h10 : (1 : zeroAlg.{v} (R := R)) = 0 := Subsingleton.elim _ _
  have hmem : toZeroAlg B ∈ (zariskiOpen I).obj zeroAlg := by
    change Ideal.map (toZeroAlg B).hom I = ⊤
    rw [Ideal.eq_top_iff_one, h10]
    exact Ideal.zero_mem _
  rw [← hI] at hmem
  simp at hmem

end OpenSubfunctor

section Cover

/-- `{U_I, Z_I}` covers `Spec B`: on fields every point lies in one of them. -/
theorem isCover_zariskiOpen_zariskiClosed {B : CommAlgCat.{v} R} (I : Ideal B) :
    IsCover (fun b : Bool => cond b (zariskiOpen I) (zariskiClosed I)) := by
  intro F hF f
  rcases mem_zariskiOpen_or_mem_zariskiClosed_of_isField hF f with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

/-- The empty family does not cover `Spec B` for `B ≠ 0`: `B → B/m` is a point over a field. -/
theorem not_isCover_empty {B : CommAlgCat.{v} R} [Nontrivial B] :
    ¬ IsCover (Empty.elim : Empty → Subfunctor (coyoneda.obj (op B))) := by
  intro h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  obtain ⟨i, -⟩ := h (CommAlgCat.of R (B ⧸ m))
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm)
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R m))
  exact i.elim

end Cover

section Scheme

/-- The terminal `R`-functor (the point, `Spec R`) is a Zariski sheaf. -/
theorem isZariskiSheaf_punit :
    IsZariskiSheaf ((Functor.const (CommAlgCat.{v} R)).obj PUnit.{v + 1}) := by
  intro A n a ha x _
  refine ⟨PUnit.unit, ?_, ?_⟩
  · intro Y f hf
    exact Subsingleton.elim (α := PUnit.{v + 1}) _ _
  · intro y _
    exact Subsingleton.elim (α := PUnit.{v + 1}) _ _

/-- The constantly empty `R`-functor is not a Zariski sheaf: the empty family `n = 0` covers the
zero ring, where a sheaf takes the value a point. -/
theorem not_isZariskiSheaf_pempty :
    ¬ IsZariskiSheaf ((Functor.const (CommAlgCat.{v} R)).obj PEmpty.{v + 1}) := by
  intro h
  obtain ⟨t, -⟩ := h zeroAlg 0 Fin.elim0 (Subsingleton.elim _ _)
    (by intro Y f hf; exact False.elim (by cases hf with | mk i => exact i.elim0))
    (by intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁; cases h₁ with | mk i => exact i.elim0)
  exact PEmpty.elim t

/-- Test for `B = R`: `Spec R`, the terminal `R`-functor, is a scheme over `R`. -/
theorem isScheme_punit : IsScheme ((Functor.const (CommAlgCat.{u} R)).obj PUnit.{u + 1}) := by
  refine ⟨isZariskiSheaf_punit, {⊤}, ?_, ?_⟩
  · intro U hU
    rw [Set.mem_singleton_iff] at hU
    subst hU
    refine ⟨isOpenSubfunctor_top _, CommAlgCat.of R R, ⟨asIso (⊤ : Subfunctor _).ι ≪≫ ?_⟩⟩
    exact NatIso.ofComponents (fun A => Equiv.toIso
      { toFun := fun _ => CommAlgCat.ofHom (Algebra.ofId R A), invFun := fun _ => PUnit.unit,
        left_inv := fun _ => rfl,
        right_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _) })
      (fun _ => by ext; exact CommAlgCat.hom_ext (Subsingleton.elim _ _))
  · intro F _ x
    exact ⟨⟨⊤, Set.mem_singleton _⟩, Set.mem_univ _⟩

/-- Test, affine cover part: `Spec B` has an affine open cover (by itself), so it is a scheme
as soon as it is a Zariski sheaf. -/
theorem isScheme_coyoneda_iff (B : CommAlgCat.{v} R) :
    IsScheme (coyoneda.obj (op B)) ↔ IsZariskiSheaf (coyoneda.obj (op B)) := by
  refine ⟨fun h => h.isZariskiSheaf, fun h => ⟨h, {⊤}, ?_, ?_⟩⟩
  · intro U hU
    rw [Set.mem_singleton_iff] at hU
    subst hU
    exact ⟨isOpenSubfunctor_top _, B, ⟨asIso (⊤ : Subfunctor _).ι⟩⟩
  · intro F _ x
    exact ⟨⟨⊤, Set.mem_singleton _⟩, Set.mem_univ _⟩

/-- The constantly empty `R`-functor is not a scheme (the empty scheme is `Spec 0`, which is a
point on the zero ring), although the empty family is an affine open cover of it. -/
theorem not_isScheme_pempty :
    ¬ IsScheme ((Functor.const (CommAlgCat.{v} R)).obj PEmpty.{v + 1}) :=
  fun h => not_isZariskiSheaf_pempty h.isZariskiSheaf

end Scheme

namespace PrepWitness

open IsLocalization Localization

variable {A : Type v} [CommRing A] {ι : Type*} (a : ι → A)

/-- The `A`-algebra map `A[c⁻¹] → A[d⁻¹]` for `c = d`. -/
noncomputable def castHom {c d : A} (h : c = d) : Away c →ₐ[A] Away d := by
  subst h
  exact AlgHom.id A _

/-- `A[c⁻¹] → A[(cd)⁻¹]` as an `A`-algebra map. -/
noncomputable def awayRightₐ (c d : A) : Away c →ₐ[A] Away (c * d) :=
  { Away.awayToAwayRight (P := Away (c * d)) c d with
    commutes' := fun r => Away.awayToAwayRight_eq c d r }

/-- `A[d⁻¹] → A[(cd)⁻¹]` as an `A`-algebra map. -/
noncomputable def awayLeftₐ (c d : A) : Away d →ₐ[A] Away (c * d) :=
  { Away.awayToAwayLeft (P := Away (c * d)) d c with
    commutes' := fun r => Away.awayToAwayLeft_eq d c r }

/-- The localisations `A → A[aᵢ⁻¹]` are jointly injective when the `aᵢ` generate `A`. -/
theorem eq_of_algebraMap_eq (hspan : Ideal.span (Set.range a) = ⊤) {r r' : A}
    (h : ∀ i, algebraMap A (Away (a i)) r = algebraMap A (Away (a i)) r') : r = r' := by
  apply algebraMap_injective_of_span_eq_top (Set.range a) hspan
  funext c
  obtain ⟨_, i, rfl⟩ := c
  exact h i

/-- Gluing for an indexed family of basic opens, with compatibility tested on every pair
of `A`-algebra maps out of `A[aᵢ⁻¹]` and `A[aⱼ⁻¹]` into a common `A`-algebra. -/
theorem exists_algebraMap_eq (hspan : Ideal.span (Set.range a) = ⊤) (f : ∀ i, Away (a i))
    (h : ∀ i j (C : Type v) [CommRing C] [Algebra A C] (φ : Away (a i) →ₐ[A] C)
      (ψ : Away (a j) →ₐ[A] C), φ (f i) = ψ (f j)) :
    ∃ r : A, ∀ i, algebraMap A (Away (a i)) r = f i := by
  let g : ∀ c : Set.range a, Away c.1 := fun c => castHom c.2.choose_spec (f c.2.choose)
  have hg : ∀ (c d : A) (i j : ι) (hi : a i = c) (hj : a j = d),
      Away.awayToAwayRight (P := Away (c * d)) c d (castHom hi (f i)) =
        Away.awayToAwayLeft d c (castHom hj (f j)) := by
    intro c d i j hi hj
    subst hi hj
    exact h i j _ (awayRightₐ (a i) (a j)) (awayLeftₐ (a i) (a j))
  obtain ⟨r, hr, -⟩ := existsUnique_algebraMap_eq_of_span_eq_top (Set.range a) hspan g
    (fun c d => hg _ _ _ _ _ _)
  refine ⟨r, fun i => ?_⟩
  have hi : a (Set.mem_range_self (f := a) i).choose = a i :=
    (Set.mem_range_self (f := a) i).choose_spec
  rw [hr ⟨a i, Set.mem_range_self i⟩]
  exact (h i _ _ (AlgHom.id A _) (castHom hi)).symm

end PrepWitness

section AffineScheme

open IsLocalization Localization

/-- Every affine scheme `Spec B` is a sheaf in the Zariski topology: gluing `R`-algebra maps
`B → A[aᵢ⁻¹]` elementwise by the sheaf property of the structure sheaf on basic opens. -/
theorem isZariskiSheaf_coyoneda_prepWitness (B : CommAlgCat.{v} R) :
    IsZariskiSheaf (coyoneda.obj (op B)) := by
  intro A n a ha
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  have hspan : Ideal.span (Set.range a) = ⊤ :=
    (Ideal.eq_top_iff_one _).2
      (ha ▸ Submodule.sum_mem _ fun i _ => Ideal.subset_span ⟨i, rfl⟩)
  let y : ∀ i, B →ₐ[R] Away (a i) := fun i => (x i : B ⟶ CommAlgCat.of R (Away (a i))).hom
  have hcomp : ∀ (b : B) i j (C : Type v) [CommRing C] [Algebra A C] (φ : Away (a i) →ₐ[A] C)
      (ψ : Away (a j) →ₐ[A] C), φ (y i b) = ψ (y j b) := by
    intro b i j C _ _ φ ψ
    let _ : Algebra R C := ((algebraMap A C).comp (algebraMap R A)).toAlgebra
    have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have key := hx i j (op (CommAlgCat.of R C)) (CommAlgCat.ofHom (φ.restrictScalars R)).op
      (CommAlgCat.ofHom (ψ.restrictScalars R)).op (by
        apply Quiver.Hom.unop_inj
        ext c
        change φ (algebraMap A _ c) = ψ (algebraMap A _ c)
        rw [φ.commutes, ψ.commutes])
    exact congrArg (fun g : B ⟶ CommAlgCat.of R C => g.hom b) key
  choose r hr using fun b : B =>
    PrepWitness.exists_algebraMap_eq a hspan (fun i => y i b) (hcomp b)
  have hinj : ∀ {s s' : A}, (∀ i, algebraMap A (Away (a i)) s = algebraMap A _ s') → s = s' :=
    fun h => PrepWitness.eq_of_algebraMap_eq a hspan h
  let t : B →ₐ[R] A :=
    { toFun := r
      map_one' := hinj fun i => by rw [hr, map_one, map_one]
      map_mul' := fun b b' => hinj fun i => by rw [hr, map_mul, map_mul, hr, hr]
      map_zero' := hinj fun i => by rw [hr, map_zero, map_zero]
      map_add' := fun b b' => hinj fun i => by rw [hr, map_add, map_add, hr, hr]
      commutes' := fun c => hinj fun i => by
        rw [hr, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  refine ⟨CommAlgCat.ofHom t, fun i => ?_, fun t' ht' => ?_⟩
  · change CommAlgCat.ofHom t ≫ _ = x i
    ext b
    exact hr b i
  · refine CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
    apply hinj
    intro i
    rw [show (CommAlgCat.ofHom t).hom b = r b from rfl, hr]
    exact congrArg (fun g : B ⟶ CommAlgCat.of R (Away (a i)) => g.hom b) (ht' i)

/-- Every affine scheme `Spec B` is a scheme over `R`. -/
theorem isScheme_coyoneda_prepWitness (B : CommAlgCat.{v} R) : IsScheme (coyoneda.obj (op B)) :=
  (isScheme_coyoneda_iff B).2 (isZariskiSheaf_coyoneda_prepWitness B)

/-- The affine line `𝔸¹_ℤ = Spec ℤ[X]`, whose points over `A` are the elements of `A`, is a scheme
over `ℤ`: Goerss's example for Definition 1.1 (every `Spec B` is a scheme) at `B = ℤ[X]`.
Catalogue: ht-def-scheme-2. -/
theorem isScheme_line_prepWitness :
    IsScheme (coyoneda.obj (op (CommAlgCat.of ℤ (Polynomial ℤ)))) :=
  isScheme_coyoneda_prepWitness _

end AffineScheme

section Agreement

/-- `Alg_R` is `CommAlgCat R`: `CommAlgCat.of R S` has carrier the commutative `R`-algebra `S`,
morphisms `A ⟶ B` are exactly the `R`-algebra maps `A →ₐ[R] B`, and identities and composition
are those of `R`-algebra maps.
Catalogue: ht-not-the-category-alg-r-of-r-algebras. -/
theorem commAlgCat_agreement (S : Type v) [CommRing S] [Algebra R S]
    (A B C : CommAlgCat.{v} R) :
    ((CommAlgCat.of R S : Type v) = S) ∧
      Function.Bijective (fun f : A ⟶ B => (f.hom : A →ₐ[R] B)) ∧
      (𝟙 A : A ⟶ A).hom = AlgHom.id R A ∧
      ∀ (f : A ⟶ B) (g : B ⟶ C), (f ≫ g).hom = g.hom.comp f.hom :=
  ⟨rfl, ⟨fun _ _ h => CommAlgCat.hom_ext h, fun φ => ⟨CommAlgCat.ofHom φ, rfl⟩⟩, rfl,
    fun _ _ => rfl⟩

/-- An `R`-functor is a `CategoryTheory.Functor` from `CommAlgCat R` to `Type v` (sets): every such
functor preserves identities and composition pointwise, and conversely any assignment of sets
`X(A)` and maps `X(A) → X(A')` that does is (up to the identity equivalence) such a functor.
Catalogue: ht-def-r-functor. -/
theorem functor_rFunctor_agreement (obj : CommAlgCat.{v} R → Type v)
    (map : ∀ {A A' : CommAlgCat.{v} R}, (A ⟶ A') → obj A → obj A')
    (map_id : ∀ (A : CommAlgCat.{v} R) (x : obj A), map (𝟙 A) x = x)
    (map_comp : ∀ {A A' A'' : CommAlgCat.{v} R} (f : A ⟶ A') (g : A' ⟶ A'') (x : obj A),
      map (f ≫ g) x = map g (map f x)) :
    (∀ X : CategoryTheory.Functor (CommAlgCat.{v} R) (Type v),
      (∀ (A : CommAlgCat.{v} R) (x : X.obj A), X.map (𝟙 A) x = x) ∧
        ∀ {A A' A'' : CommAlgCat.{v} R} (f : A ⟶ A') (g : A' ⟶ A'') (x : X.obj A),
          X.map (f ≫ g) x = X.map g (X.map f x)) ∧
      ∃ X : CategoryTheory.Functor (CommAlgCat.{v} R) (Type v), ∃ e : ∀ A, X.obj A ≃ obj A,
        ∀ {A A' : CommAlgCat.{v} R} (f : A ⟶ A') (x : X.obj A),
          e A' (X.map f x) = map f (e A x) := by
  refine ⟨fun X => ⟨fun A x => by simp, fun f g x => by simp⟩, ?_⟩
  refine ⟨{ obj := obj, map := fun f => TypeCat.ofHom (map f),
            map_id := fun A => by ext x; exact map_id A x,
            map_comp := fun f g => by ext x; exact map_comp f g x },
    fun A => Equiv.refl _, fun f x => rfl⟩

/-- `Spec B = coyoneda.obj (op B)` is Goerss's affine scheme: `Spec B (A)` is the set of
`R`-algebra maps `B → A` (the map `f ↦ f.hom` is a bijection), `Spec B` acts on a map `g : A → A'`
by postcomposition, and (Yoneda, `coyonedaEquiv`) a morphism `α : Spec B → X` of `R`-functors is
determined by the element `α(id_B) ∈ X(B)` via `α(f) = X(f)(α(id_B))`.
Catalogue: ht-def-affine-scheme-functor-of-points. -/
theorem coyoneda_spec_agreement (B A A' : CommAlgCat.{v} R) (g : A ⟶ A') :
    Function.Bijective
        (fun f : (coyoneda.obj (op B)).obj A => (f.hom : B →ₐ[R] A)) ∧
      (∀ f : (coyoneda.obj (op B)).obj A,
        ((coyoneda.obj (op B)).map g f).hom = g.hom.comp f.hom) ∧
      ∀ (X : CommAlgCat.{v} R ⥤ Type v) (α : coyoneda.obj (op B) ⟶ X)
        (f : (coyoneda.obj (op B)).obj A), α.app A f = X.map f (coyonedaEquiv α) := by
  refine ⟨⟨fun _ _ h => CommAlgCat.hom_ext h, fun φ => ⟨CommAlgCat.ofHom φ, rfl⟩⟩,
    fun _ => rfl, fun X α f => ?_⟩
  calc α.app A f = (coyonedaEquiv.symm (coyonedaEquiv α)).app A f := by
        rw [Equiv.symm_apply_apply]
    _ = X.map f (coyonedaEquiv α) := rfl

end Agreement

end AlgebraicGeometry.FunctorOfPoints
