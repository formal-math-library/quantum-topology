import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Hecke
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

open CategoryTheory MonoidalCategory Limits MulAction AlgebraicGeometry.Chtouca

noncomputable section

namespace ChtoucaHeckeSanity

/-- An object of the model over `X`, a degree `ofAdd d` and a trace function. -/
abbrev Model (X : Type) : Type := Multiplicative ℤ × (X → ℚ)

/-- `f^*` in the model, `(d, φ) ↦ (d, φ ∘ f)`, as a monoid map. -/
def modelPull {X Y : Type} (f : X ⟶ Y) : Model Y →* Model X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x))

/-- The shift `[n]` of the model, `(ofAdd d, φ) ↦ (ofAdd (d − n), φ)`. -/
def modelShift (X : Type) : ShiftMkCore (Discrete (Model X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by
      simp only [neg_zero, ofAdd_zero, one_mul]) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism on `Type`. -/
def model : ShriekSheafFormalism (Type) where
  D X := Discrete (Model X)
  hasShift X := hasShiftMk _ _ (modelShift X)
  pull f := Discrete.monoidalFunctor (modelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by
      simp only [id_apply, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff,
        finsum_cond_eq_left, Prod.mk.eta, Discrete.functor_obj_eq_as, Discrete.mk_as,
        Functor.id_obj])))

/-- `ℤ`, written multiplicatively, acting on itself. -/
abbrev Zt : Type := Multiplicative ℤ

/-- A fibre sum over an injective map at a point of its image. -/
lemma finsum_fibre_eq {X Y : Type} {f : X → Y} (hf : Function.Injective f) (φ : X → ℚ)
    {a : X} {y : Y} (h : f a = y) : ∑ᶠ z ∈ {z | f z = y}, φ z = φ a := by
  subst h
  rw [show {z | f z = f a} = {a} from Set.ext fun z => ⟨fun hz => hf hz, fun hz => congrArg f hz⟩]
  exact finsum_mem_singleton

/-- On `ℤ` with `K = ⊥` and `g = 1`, `pr₂ [5] = [4]`: `pr₂` is `ψ ↦ g⁻¹ψ`.
Catalogue: nt-con-hecke-correspondence-6. -/
theorem heckeCorrespondence_l_int :
    (heckeCorrespondence (Y := Zt) (⊥ : Subgroup Zt) (Multiplicative.ofAdd 1)).l
        (Quotient.mk'' (Multiplicative.ofAdd 5)) =
      (Quotient.mk'' (Multiplicative.ofAdd 4) : orbitRel.Quotient (⊥ : Subgroup Zt) Zt) :=
  rfl

/-- For `g = 1`, `pr₁ : Γ_N(1) → Cht_N` is injective (`K ∩ 1K1⁻¹ = K`): `Γ_N(1)` is the diagonal.
Catalogue: nt-con-hecke-correspondence-6. -/
theorem heckeCorrespondence_r_injective_one {G Y : Type} [Group G] [MulAction G Y]
    (K : Subgroup G) : Function.Injective (heckeCorrespondence (Y := Y) K 1).r := by
  intro a b hab
  induction a using Quotient.inductionOn' with | h a => ?_
  induction b using Quotient.inductionOn' with | h b => ?_
  change (Quotient.mk'' a : orbitRel.Quotient K Y) = Quotient.mk'' b at hab
  obtain ⟨⟨k, hkK⟩, hk⟩ := Quotient.exact' hab
  exact Quotient.sound' ⟨⟨k, Subgroup.mem_inf.mpr ⟨hkK, by rw [map_one, one_smul]; exact hkK⟩⟩, hk⟩

/-- For `K = ⊥`, `pr₁ : Γ_N(g) → Cht_N` is injective for every `g` (degree `[K : K ∩ gKg⁻¹] = 1`).
Catalogue: nt-con-hecke-correspondence-6. -/
theorem heckeCorrespondence_r_injective_bot {G Y : Type} [Group G] [MulAction G Y] (g : G) :
    Function.Injective (heckeCorrespondence (Y := Y) (⊥ : Subgroup G) g).r := by
  intro a b hab
  induction a using Quotient.inductionOn' with | h a => ?_
  induction b using Quotient.inductionOn' with | h b => ?_
  change (Quotient.mk'' a : orbitRel.Quotient (⊥ : Subgroup G) Y) = Quotient.mk'' b at hab
  obtain ⟨⟨k, hk1⟩, hk⟩ := Quotient.exact' hab
  rw [Subgroup.mem_bot] at hk1
  subst hk1
  have hba : b = a := by simpa only [Subgroup.mk_smul, one_smul] using hk
  subst hba
  rfl

/-- On `ℤ` with `K = ⊥` and the single representative `g = 1`, the left leg of `Γ^{(I)}` sends
`[5]` to `[4]`.
Catalogue: nt-con-hecke-correspondence-stack-and-cohomological-correspondence. -/
theorem heckeCorrespondenceSigma_l_int :
    (heckeCorrespondenceSigma (Y := Zt) (⊥ : Subgroup Zt)
        (fun _ : PUnit => Multiplicative.ofAdd 1)).l
        ⟨PUnit.unit, Quotient.mk'' (Multiplicative.ofAdd 5)⟩ =
      (Quotient.mk'' (Multiplicative.ofAdd 4) : orbitRel.Quotient (⊥ : Subgroup Zt) Zt) :=
  rfl

/-- With no double coset (`Orb_V = ∅`), `Γ^{(I)}` is empty.
Catalogue: nt-con-hecke-correspondence-stack-and-cohomological-correspondence. -/
theorem isEmpty_heckeCorrespondenceSigma {G Y : Type} [Group G] [MulAction G Y]
    (K : Subgroup G) : IsEmpty (heckeCorrespondenceSigma (Y := Y) K
      (Empty.elim : Empty → G)).apex :=
  ⟨fun γ => γ.1.elim⟩

/-- For `K = ⊥`, `pr_{1,!}pr_2^*` of `Γ_N(g)` is the classical Hecke operator
`φ ↦ ([y] ↦ φ([g⁻¹y]))` on trace functions.
Catalogue: nt-con-hecke-operator-7. -/
theorem heckeTransform_bot_apply {G : Type} [Group G] (g : G) (d : Multiplicative ℤ)
    (φ : orbitRel.Quotient (⊥ : Subgroup G) G → ℚ) (y : G) :
    ((heckeTransform model (heckeCorrespondence (Y := G) (⊥ : Subgroup G) g)).obj
        (⟨(d, φ)⟩ : Discrete (Model _))).as.2 (Quotient.mk'' y) =
      φ (Quotient.mk'' (g⁻¹ * y)) := by
  change ∑ᶠ γ ∈ {γ | (heckeCorrespondence (Y := G) (⊥ : Subgroup G) g).r γ = Quotient.mk'' y},
    φ ((heckeCorrespondence (Y := G) (⊥ : Subgroup G) g).l γ) = _
  exact finsum_fibre_eq (heckeCorrespondence_r_injective_bot g)
    (fun γ => φ ((heckeCorrespondence (Y := G) (⊥ : Subgroup G) g).l γ))
    (a := Quotient.mk'' y) rfl

/-- On `ℤ` with `g = 1`: `(pr_{1,!}pr_2^* φ)([5]) = φ([4])`.
Catalogue: nt-con-hecke-operator-7. -/
theorem heckeTransform_int (d : Multiplicative ℤ)
    (φ : orbitRel.Quotient (⊥ : Subgroup Zt) Zt → ℚ) :
    ((heckeTransform model (heckeCorrespondence (Y := Zt) (⊥ : Subgroup Zt)
        (Multiplicative.ofAdd 1))).obj (⟨(d, φ)⟩ : Discrete (Model _))).as.2
        (Quotient.mk'' (Multiplicative.ofAdd 5)) = φ (Quotient.mk'' (Multiplicative.ofAdd 4)) :=
  heckeTransform_bot_apply _ d φ _

section Linear

variable (F : ShriekSheafFormalism.{0} (Type)) (E : Type) [Field E]
  [∀ X, Preadditive (F.D X)] [∀ X, Linear E (F.D X)] {G Y : Type} [Group G] [MulAction G Y]
  (K : Subgroup G)

/-- For `f = c · 1_{K g_i K}`, `C_f` on the component `Γ_N(g_i)` is `c` times the canonical
isomorphism `pr_2^*F ≅ pr_1^*F`.
Catalogue: nt-con-hecke-correspondence-stack-and-cohomological-correspondence. -/
theorem heckeCohomologicalCorrespondence_single {ι : Type} (g : ι → G) (i : ι) (c : E)
    (A : F.D (orbitRel.Quotient K Y))
    (φ : ∀ i, (F.pull (heckeCorrespondence K (g i)).l).obj A ≅
      (F.pull (heckeCorrespondence K (g i)).r).obj A) :
    heckeCohomologicalCorrespondence F E K g
      (Finsupp.single (HeckeCoset.mk K K (⟨g i, Submonoid.mem_top _⟩ : (⊤ : Submonoid G))) c)
      A φ i = c • (φ i).hom := by
  change (Finsupp.single _ c : HeckeCoset _ K K →₀ E) _ • _ = _
  rw [Finsupp.single_eq_same]

/-- For `f = 0`, `C_f = 0`.
Catalogue: nt-con-hecke-correspondence-stack-and-cohomological-correspondence. -/
theorem heckeCohomologicalCorrespondence_zero {ι : Type} (g : ι → G)
    (A : F.D (orbitRel.Quotient K Y))
    (φ : ∀ i, (F.pull (heckeCorrespondence K (g i)).l).obj A ≅
      (F.pull (heckeCorrespondence K (g i)).r).obj A) (i : ι) :
    heckeCohomologicalCorrespondence F E K g 0 A φ i = 0 := by
  change (0 : HeckeCoset _ K K →₀ E) _ • _ = _
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_smul]

variable {B : Type} (p : orbitRel.Quotient K Y → B) (trunc trunc' : Set (orbitRel.Quotient K Y))
  (A : F.D (orbitRel.Quotient K Y)) (rep : HeckeCoset (⊤ : Submonoid G) K K → G)
  (hrep : ∀ d, HeckeCoset.mk K K (⟨rep d, Submonoid.mem_top _⟩ : (⊤ : Submonoid G)) = d)
  (comparison : ∀ d, (F.pull (heckeCorrespondence K (rep d)).l).obj A ≅
    (F.pull (heckeCorrespondence K (rep d)).r).obj A)
  (trace : ∀ d, (F.pushShriek (heckeCorrespondence K (rep d)).r).obj
    ((F.pull (heckeCorrespondence K (rep d)).r).obj A) ⟶ A)
  (unit : ∀ d, (cohomologySheaf F p trunc).obj A ⟶ (cohomologySheaf F p trunc').obj
    ((F.pushShriek (heckeCorrespondence K (rep d)).r).obj
      ((F.pull (heckeCorrespondence K (rep d)).l).obj A)))

/-- `T(c · 1_{KgK}) = c · pr_{1,!} g^* pr_2^*` (the action of `Γ_N(g)`, `vol(K) = 1`).
Catalogue: nt-con-hecke-operator-7. -/
theorem heckeOperator_single (d : HeckeCoset (⊤ : Submonoid G) K K) (c : E) :
    heckeOperator F E K p trunc trunc' A rep hrep comparison trace unit (Finsupp.single d c) =
      c • (unit d ≫ (cohomologySheaf F p trunc').map
        ((F.pushShriek _).map (comparison d).hom ≫ trace d)) :=
  Finsupp.linearCombination_single E c d

/-- `T(f)` is the `E`-linear extension, Mathlib's `Finsupp.linearCombination`, of the operators
of the `Γ_N(g_d)`.
Catalogue: nt-con-hecke-operator-7. -/
theorem heckeOperator_eq_linearCombination (f : HeckeRing (⊤ : Submonoid G) K E) :
    heckeOperator F E K p trunc trunc' A rep hrep comparison trace unit f =
      Finsupp.linearCombination E (fun d => unit d ≫ (cohomologySheaf F p trunc').map
        ((F.pushShriek _).map (comparison d).hom ≫ trace d)) (f : HeckeCoset _ K K →₀ E) :=
  rfl

/-- `T(f + f') = T(f) + T(f')`.
Catalogue: nt-con-hecke-operator-7. -/
theorem heckeOperator_add (f f' : HeckeRing (⊤ : Submonoid G) K E) :
    heckeOperator F E K p trunc trunc' A rep hrep comparison trace unit
        ((f : HeckeCoset _ K K →₀ E) + f') =
      heckeOperator F E K p trunc trunc' A rep hrep comparison trace unit f +
        heckeOperator F E K p trunc trunc' A rep hrep comparison trace unit f' :=
  map_add _ _ _

variable {U : Type} (j : U → B) {H H' : F.D B}
  (T : HeckeCoset (⊤ : Submonoid G) K K →
    ((F.pull (TypeCat.ofHom j)).obj H ⟶ (F.pull (TypeCat.ofHom j)).obj H'))
  (S : HeckeCoset (⊤ : Submonoid G) K K → (H ⟶ H'))
  (hS : ∀ d, (F.pull (TypeCat.ofHom j)).map (S d) = T d)

/-- The extended action of `c · 1_d` is `c · S_d`.
Catalogue: nt-con-extension-of-the-hecke-algebra-action-on-h-mu-e-n-i-alpha-w. -/
theorem extendedHeckeAction_single (d : HeckeCoset (⊤ : Submonoid G) K K) (c : E) :
    extendedHeckeAction F E j K T S hS (Finsupp.single d c) = c • S d :=
  Finsupp.linearCombination_single E c d

/-- The extended action is Mathlib's `Finsupp.linearCombination` of the extensions `S_d`.
Catalogue: nt-con-extension-of-the-hecke-algebra-action-on-h-mu-e-n-i-alpha-w. -/
theorem extendedHeckeAction_eq_linearCombination (f : HeckeRing (⊤ : Submonoid G) K E) :
    extendedHeckeAction F E j K T S hS f =
      Finsupp.linearCombination E S (f : HeckeCoset _ K K →₀ E) :=
  rfl

/-- The extended action restricts on the open `U` to `T(f) = Σ_d f(d) T(1_d)`.
Catalogue: nt-con-extension-of-the-hecke-algebra-action-on-h-mu-e-n-i-alpha-w. -/
theorem map_extendedHeckeAction [(F.pull (TypeCat.ofHom j)).Additive]
    [(F.pull (TypeCat.ofHom j)).Linear E] (f : HeckeCoset (⊤ : Submonoid G) K K →₀ E) :
    (F.pull (TypeCat.ofHom j)).map (extendedHeckeAction F E j K T S hS f) =
      Finsupp.linearCombination E T f := by
  change (F.pull (TypeCat.ofHom j)).map (Finsupp.linearCombination E S f) = _
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Functor.map_sum]
  simp only [Functor.map_smul, hS]

end Linear

/-- `Δ(v)` on `X(α(0)) = ℕ` with `ιv = id`: `(3, 7) ↦ (3, 7, 7)`.
Catalogue: nt-con-general-construction-of-the-extended-hecke-morphism-s-v-v,
nt-con-generalized-hecke-morphism-s-v-v-for-the-alpha-indexed-cohom. -/
theorem legDiagonal_fin_one :
    legDiagonal (fun _ : Fin 1 => ℕ) (id : ℕ → ℕ) (fun _ => 3, 7) (.inl 0) = (3 : ℕ) ∧
      legDiagonal (fun _ : Fin 1 => ℕ) (id : ℕ → ℕ) (fun _ => 3, 7) (.inr 0) = (7 : ℕ) ∧
      legDiagonal (fun _ : Fin 1 => ℕ) (id : ℕ → ℕ) (fun _ => 3, 7) (.inr 1) = (7 : ℕ) :=
  ⟨rfl, rfl, rfl⟩

/-- The legs `1` and `2` both go to `v`: `Δ(v)` lies on the diagonal of the last two factors.
Catalogue: nt-con-general-construction-of-the-extended-hecke-morphism-s-v-v,
nt-con-generalized-hecke-morphism-s-v-v-for-the-alpha-indexed-cohom. -/
theorem legDiagonal_inr_zero_eq_inr_one {I Xv X₁₂ : Type} (Xα : I → Type) (ιv : Xv → X₁₂)
    (xw : (∀ i, Xα i) × Xv) : legDiagonal Xα ιv xw (.inr 0) = legDiagonal Xα ιv xw (.inr 1) :=
  rfl

section Descent

variable (F : ShriekSheafFormalism.{0} (Type)) {I Xv X₁₂ : Type} (Xα : I → Type) (ιv : Xv → X₁₂)
  {H H' : F.D (∀ i, Xα i)} {H₂ H₂' : F.D (∀ j : I ⊕ Fin 2, Sum.elim Xα (fun _ => X₁₂) j)}
  [(F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).Faithful]
  (creation : (F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).obj H ⟶
    (F.pull (TypeCat.ofHom (legDiagonal Xα ιv))).obj H₂)
  (frobPow : (F.pull (TypeCat.ofHom (legDiagonal Xα ιv))).obj H₂ ⟶
    (F.pull (TypeCat.ofHom (legDiagonal Xα ιv))).obj H₂')
  (annihilation : (F.pull (TypeCat.ofHom (legDiagonal Xα ιv))).obj H₂' ⟶
    (F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).obj H')
  (h : ∃ s : H ⟶ H', (F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).map s =
    creation ≫ frobPow ≫ annihilation)

/-- `π^* S_{V,v} = C♭_{ev_V} ∘ (F_{1})^{deg v} ∘ C♯_{δ_V}` on `B × v`.
Catalogue: nt-con-general-construction-of-the-extended-hecke-morphism-s-v-v,
nt-con-generalized-hecke-morphism-s-v-v-for-the-alpha-indexed-cohom. -/
theorem map_extendedHeckeMorphism :
    (F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).map
        (extendedHeckeMorphism F Xα ιv creation frobPow annihilation h) =
      creation ≫ frobPow ≫ annihilation :=
  h.choose_spec

/-- `S_{V,v}` is the only morphism whose pullback to `B × v` is the composite: any `t` with
`π^*t = C♭ ∘ F^{deg v} ∘ C♯` equals `S_{V,v}`.
Catalogue: nt-con-general-construction-of-the-extended-hecke-morphism-s-v-v,
nt-con-generalized-hecke-morphism-s-v-v-for-the-alpha-indexed-cohom. -/
theorem extendedHeckeMorphism_eq_of_map_eq (t : H ⟶ H')
    (ht : (F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).map t =
      creation ≫ frobPow ≫ annihilation) :
    extendedHeckeMorphism F Xα ιv creation frobPow annihilation h = t :=
  (F.pull _).map_injective ((map_extendedHeckeMorphism F Xα ιv creation frobPow annihilation h)
    |>.trans ht.symm)

include h in
/-- The descent that `S_{V,v}` chooses exists and is unique (`π^*` faithful).
Catalogue: nt-con-general-construction-of-the-extended-hecke-morphism-s-v-v,
nt-con-generalized-hecke-morphism-s-v-v-for-the-alpha-indexed-cohom. -/
theorem existsUnique_extendedHeckeMorphism :
    ∃! s : H ⟶ H', (F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).map s =
      creation ≫ frobPow ≫ annihilation :=
  ⟨_, map_extendedHeckeMorphism F Xα ιv creation frobPow annihilation h,
    fun t ht => (extendedHeckeMorphism_eq_of_map_eq F Xα ιv creation frobPow annihilation h t
      ht).symm⟩

end Descent

end ChtoucaHeckeSanity

