/-
The structure of partitions is the given one when it is so up to automorphisms.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Split
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Twists
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Normalising the functors of partitions

Let the partitions of one, two and three planes be unital, commutative and associative up to
natural automorphisms of the unit, of the variables and of their pairs. Rescaling the unit makes
both unit laws hold; substituting no plane for one of the others then shows that the automorphisms
of the associativity and of the commutativity are invisible.

## Main results

* `PlanesProduct.exists_normalised`: the three laws hold on the nose after rescaling the unit.
-/

universe u v u' vE uE

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

section Aux

variable {E : Type uE} [Category.{vE} E] [MonoidalCategory E]

/-- Two partitions and their parts, along isomorphisms of the parts. -/
theorem comp_parts_eq {U T A B A' B' : E} {σ : U ⟶ T} {p : T ⟶ A' ⊗ B'} {p' : U ⟶ A ⊗ B}
    {σa : A ⟶ A'} {σb : B ⟶ B'} {ea : A' ⟶ A} {eb : B' ⟶ B} (h : σ ≫ p = p' ≫ (σa ⊗ₘ σb))
    (ha : σa ≫ ea = 𝟙 A) (hb : σb ≫ eb = 𝟙 B) : σ ≫ p ≫ (ea ⊗ₘ eb) = p' := by
  rw [reassoc_of% h, tensorHom_comp_tensorHom, ha, hb, id_tensorHom_id, Category.comp_id]

/-- Two partitions of which the first part is partitioned again. -/
theorem comp_left_eq {U T A B C A' C' : E} {σ : U ⟶ T} {p : T ⟶ A' ⊗ C'} {p' : U ⟶ A ⊗ C}
    {σa : A ⟶ A'} {σc : C ⟶ C'} {q : A' ⟶ B} {q' : A ⟶ B} {ec : C' ⟶ C}
    (h : σ ≫ p = p' ≫ (σa ⊗ₘ σc)) (ha : σa ≫ q = q') (hc : σc ≫ ec = 𝟙 C) :
    σ ≫ p ≫ (q ⊗ₘ ec) = p' ≫ (q' ▷ C) := by
  rw [reassoc_of% h, tensorHom_comp_tensorHom, ha, hc, tensorHom_id]

/-- Two partitions of which the second part is partitioned again. -/
theorem comp_right_eq {U T A B C A' C' : E} {σ : U ⟶ T} {p : T ⟶ C' ⊗ A'} {p' : U ⟶ C ⊗ A}
    {σa : A ⟶ A'} {σc : C ⟶ C'} {q : A' ⟶ B} {q' : A ⟶ B} {ec : C' ⟶ C}
    (h : σ ≫ p = p' ≫ (σc ⊗ₘ σa)) (ha : σa ≫ q = q') (hc : σc ≫ ec = 𝟙 C) :
    σ ≫ p ≫ (ec ⊗ₘ q) = p' ≫ (C ◁ q') := by
  rw [reassoc_of% h, tensorHom_comp_tensorHom, ha, hc, id_tensorHom]

/-- A twisted associativity with no first part. -/
theorem twist_left_aux {U T W V₀ V₁ V₂ p q : E} {σ : U ⟶ T} {L : T ⟶ (V₀ ⊗ V₁) ⊗ V₂}
    {R : T ⟶ V₀ ⊗ (V₁ ⊗ V₂)} {φ : V₀ ⊗ V₁ ⟶ V₀ ⊗ V₁} {ψ : V₁ ⊗ V₂ ⟶ V₁ ⊗ V₂}
    (hA : L ≫ (φ ▷ V₂) ≫ (α_ _ _ _).hom = R ≫ (V₀ ◁ ψ)) {g₀ : V₀ ⟶ 𝟙_ E} {g₁ : V₁ ⟶ p}
    {g₂ : V₂ ⟶ q} {a : 𝟙_ E ⊗ p ⟶ 𝟙_ E ⊗ p} {b : p ⊗ q ⟶ p ⊗ q}
    (nφ : (g₀ ⊗ₘ g₁) ≫ a = φ ≫ (g₀ ⊗ₘ g₁)) (nψ : (g₁ ⊗ₘ g₂) ≫ b = ψ ≫ (g₁ ⊗ₘ g₂))
    {s : U ⟶ W ⊗ V₂} {s₁ : W ⟶ V₀ ⊗ V₁} {s' : U ⟶ V₀ ⊗ U} {s₂ : U ⟶ V₁ ⊗ V₂}
    (eL : σ ≫ L = s ≫ (s₁ ▷ V₂)) (eR : σ ≫ R = s' ≫ (V₀ ◁ s₂)) {w : W ⟶ p} {S : U ⟶ p ⊗ q}
    [IsIso S] (l₁ : s₁ ≫ (g₀ ⊗ₘ g₁) = w ≫ (λ_ p).inv) (r₁ : s' ≫ (g₀ ▷ U) = (λ_ U).inv)
    (hS : s ≫ (w ⊗ₘ g₂) = S) (hS' : s₂ ≫ (g₁ ⊗ₘ g₂) = S) :
    ((λ_ p).inv ▷ q) ≫ (a ▷ q) ≫ (α_ _ _ _).hom = (λ_ (p ⊗ q)).inv ≫ (𝟙_ E ◁ b) := by
  refine (cancel_epi S).1 ?_
  calc S ≫ ((λ_ p).inv ▷ q) ≫ (a ▷ q) ≫ (α_ _ _ _).hom
      = s ≫ ((w ≫ (λ_ p).inv ≫ a) ⊗ₘ g₂) ≫ (α_ _ _ _).hom := by
        rw [← hS, ← tensorHom_id, ← tensorHom_id]
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = s ≫ ((s₁ ≫ φ ≫ (g₀ ⊗ₘ g₁)) ⊗ₘ g₂) ≫ (α_ _ _ _).hom := by
        rw [← reassoc_of% l₁, nφ]
    _ = (σ ≫ L) ≫ (φ ▷ V₂) ≫ (α_ _ _ _).hom ≫ (g₀ ⊗ₘ (g₁ ⊗ₘ g₂)) := by
        rw [eL, ← associator_naturality, ← tensorHom_id, ← tensorHom_id]
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = (σ ≫ R) ≫ (V₀ ◁ ψ) ≫ (g₀ ⊗ₘ (g₁ ⊗ₘ g₂)) := by
        rw [Category.assoc, Category.assoc, reassoc_of% hA]
    _ = s' ≫ (g₀ ⊗ₘ (s₂ ≫ (g₁ ⊗ₘ g₂) ≫ b)) := by
        rw [eR, ← id_tensorHom, ← id_tensorHom, nψ]
        simp only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
    _ = S ≫ (λ_ (p ⊗ q)).inv ≫ (𝟙_ E ◁ b) := by
        rw [reassoc_of% hS', tensorHom_def, reassoc_of% r₁, ← leftUnitor_inv_naturality,
          Category.assoc, ← leftUnitor_inv_naturality]

/-- A twisted associativity with no last part. -/
theorem twist_right_aux {U T W V₀ V₁ V₂ p q : E} {σ : U ⟶ T} {L : T ⟶ (V₀ ⊗ V₁) ⊗ V₂}
    {R : T ⟶ V₀ ⊗ (V₁ ⊗ V₂)} {φ : V₀ ⊗ V₁ ⟶ V₀ ⊗ V₁} {ψ : V₁ ⊗ V₂ ⟶ V₁ ⊗ V₂}
    (hA : L ≫ (φ ▷ V₂) ≫ (α_ _ _ _).hom = R ≫ (V₀ ◁ ψ)) {g₀ : V₀ ⟶ p} {g₁ : V₁ ⟶ q}
    {g₂ : V₂ ⟶ 𝟙_ E} {a : p ⊗ q ⟶ p ⊗ q} {b : q ⊗ 𝟙_ E ⟶ q ⊗ 𝟙_ E}
    (nφ : (g₀ ⊗ₘ g₁) ≫ a = φ ≫ (g₀ ⊗ₘ g₁)) (nψ : (g₁ ⊗ₘ g₂) ≫ b = ψ ≫ (g₁ ⊗ₘ g₂))
    {s : U ⟶ U ⊗ V₂} {s₁ : U ⟶ V₀ ⊗ V₁} {s' : U ⟶ V₀ ⊗ W} {s₂ : W ⟶ V₁ ⊗ V₂}
    (eL : σ ≫ L = s ≫ (s₁ ▷ V₂)) (eR : σ ≫ R = s' ≫ (V₀ ◁ s₂)) {w : W ⟶ q} {S : U ⟶ p ⊗ q}
    [IsIso S] (l₁ : s₂ ≫ (g₁ ⊗ₘ g₂) = w ≫ (ρ_ q).inv) (r₁ : s ≫ (U ◁ g₂) = (ρ_ U).inv)
    (hS : s' ≫ (g₀ ⊗ₘ w) = S) (hS' : s₁ ≫ (g₀ ⊗ₘ g₁) = S) :
    (ρ_ (p ⊗ q)).inv ≫ (a ▷ 𝟙_ E) ≫ (α_ _ _ _).hom = (p ◁ (ρ_ q).inv) ≫ (p ◁ b) := by
  refine (cancel_epi S).1 ?_
  calc S ≫ (ρ_ (p ⊗ q)).inv ≫ (a ▷ 𝟙_ E) ≫ (α_ _ _ _).hom
      = s ≫ ((s₁ ≫ φ ≫ (g₀ ⊗ₘ g₁)) ⊗ₘ g₂) ≫ (α_ _ _ _).hom := by
        rw [← nφ, reassoc_of% hS', tensorHom_def']
        simp only [Category.assoc]
        rw [reassoc_of% r₁, ← rightUnitor_inv_naturality_assoc, ← rightUnitor_inv_naturality_assoc,
          Category.assoc]
    _ = (σ ≫ L) ≫ (φ ▷ V₂) ≫ (α_ _ _ _).hom ≫ (g₀ ⊗ₘ (g₁ ⊗ₘ g₂)) := by
        rw [eL, ← associator_naturality, ← tensorHom_id, ← tensorHom_id]
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = (σ ≫ R) ≫ (V₀ ◁ ψ) ≫ (g₀ ⊗ₘ (g₁ ⊗ₘ g₂)) := by
        rw [Category.assoc, Category.assoc, reassoc_of% hA]
    _ = s' ≫ (g₀ ⊗ₘ (s₂ ≫ (g₁ ⊗ₘ g₂) ≫ b)) := by
        rw [eR, ← id_tensorHom, ← id_tensorHom, nψ]
        simp only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
    _ = S ≫ (p ◁ (ρ_ q).inv) ≫ (p ◁ b) := by
        rw [reassoc_of% l₁, ← hS, ← id_tensorHom, ← id_tensorHom]
        simp only [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]

/-- A twisted commutativity with no part. -/
theorem twist_braiding_aux [BraidedCategory E] {U V₀ V₁ p q r : E} {P : U ⟶ V₀ ⊗ V₁}
    {P' : U ⟶ V₁ ⊗ V₀} {s : V₁ ⟶ V₁} {t : V₀ ⟶ V₀}
    (hB : P ≫ (β_ _ _).hom ≫ (s ⊗ₘ t) = P') {g₀ : V₀ ⟶ p} {g₁ : V₁ ⟶ q} {s₀ : q ⟶ q}
    {t₀ : p ⟶ p} (ns : g₁ ≫ s₀ = s ≫ g₁) (nt : g₀ ≫ t₀ = t ≫ g₀) {w : U ⟶ r} [IsIso w]
    {e : r ⟶ p ⊗ q} {e' : r ⟶ q ⊗ p} (hl : P ≫ (g₀ ⊗ₘ g₁) = w ≫ e)
    (hr : P' ≫ (g₁ ⊗ₘ g₀) = w ≫ e') : e ≫ (β_ p q).hom ≫ (s₀ ⊗ₘ t₀) = e' := by
  refine (cancel_epi w).1 ?_
  rw [← reassoc_of% hl, ← hr, ← hB]
  simp only [Category.assoc, BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom,
    ns, nt]

/-- No part on the left, along a morphism of the other. -/
theorem unit_comp_aux {a a' c c' : E} {s : a ⟶ a'} {t : c ⟶ c'} {r : c' ⟶ 𝟙_ E} {r' : c ⟶ 𝟙_ E}
    (w : t ≫ r = r') :
    (t ⊗ₘ s) ≫ (r ▷ a') ≫ (λ_ a').hom = ((r' ▷ a) ≫ (λ_ a).hom) ≫ s := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, w, Category.comp_id, tensorHom_def,
    Category.assoc, leftUnitor_naturality, Category.assoc]

omit [MonoidalCategory E] in
/-- A morphism before an isomorphism. -/
theorem comp_eq_inv {U W V : E} {a : U ⟶ W} {b : W ⟶ V} {e : V ≅ U} (h : a ≫ b ≫ e.hom = 𝟙 U) :
    a ≫ b = e.inv := by
  rw [← cancel_mono e.hom, Category.assoc, h, e.inv_hom_id]

/-- An associativity without its single variables. -/
theorem assoc_of_singles {U W W' A B C a b c : E} {L : U ⟶ W ⊗ C} {l : W ⟶ A ⊗ B}
    {R : U ⟶ A ⊗ W'} {r : W' ⟶ B ⊗ C} {sa : A ⟶ a} {sb : B ⟶ b} {sc : C ⟶ c} [IsIso sa]
    [IsIso sb] [IsIso sc]
    (h : (L ≫ ((l ≫ (sa ⊗ₘ sb)) ⊗ₘ sc)) ≫ (α_ _ _ _).hom =
      R ≫ (sa ⊗ₘ (r ≫ (sb ⊗ₘ sc)))) :
    L ≫ (l ▷ C) ≫ (α_ _ _ _).hom = R ≫ (A ◁ r) := by
  rw [← cancel_mono (sa ⊗ₘ (sb ⊗ₘ sc)), Category.assoc, Category.assoc, Category.assoc,
    ← associator_naturality, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp]
  rwa [Category.assoc] at h

/-- A commutativity without its single variables. -/
theorem comm_of_singles [BraidedCategory E] {U A B a b : E} {P : U ⟶ A ⊗ B} {P' : U ⟶ B ⊗ A}
    {sa : A ⟶ a} {sb : B ⟶ b} [IsIso sa] [IsIso sb]
    (h : (P ≫ (sa ⊗ₘ sb)) ≫ (β_ _ _).hom = P' ≫ (sb ⊗ₘ sa)) : P ≫ (β_ _ _).hom = P' := by
  rw [← cancel_mono (sb ⊗ₘ sa), ← h, Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality]

/-- The two automorphisms of the unit that make the unit laws hold agree. -/
theorem unit_scalar_eq {U V : E} {S : U ⟶ V ⊗ V} [IsIso S] {e : V ⟶ 𝟙_ E} [IsIso e]
    {c c' : 𝟙_ E ⟶ 𝟙_ E} {f : U ⟶ V} (h : S ≫ (V ◁ (e ≫ c)) ≫ (ρ_ V).hom = f)
    (h' : S ≫ ((e ≫ c') ▷ V) ≫ (λ_ V).hom = f) : c = c' := by
  have k : S ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ E)).hom ≫ c = S ≫ (e ⊗ₘ e) ≫ (ρ_ (𝟙_ E)).hom ≫ c' := by
    rw [← rightUnitor_naturality, ← leftUnitor_naturality, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    calc S ≫ (e ⊗ₘ (e ≫ c)) ≫ (λ_ (𝟙_ E)).hom
        = (S ≫ (V ◁ (e ≫ c)) ≫ (ρ_ V).hom) ≫ e := by
          rw [unitors_equal, tensorHom_def', Category.assoc, Category.assoc, Category.assoc,
            rightUnitor_naturality]
      _ = (S ≫ ((e ≫ c') ▷ V) ≫ (λ_ V).hom) ≫ e := by rw [h, h']
      _ = S ≫ ((e ≫ c') ⊗ₘ e) ≫ (ρ_ (𝟙_ E)).hom := by
          rw [← unitors_equal, tensorHom_def, Category.assoc, Category.assoc, Category.assoc,
            leftUnitor_naturality]
  rw [cancel_epi, cancel_epi, unitors_equal, cancel_epi] at k
  exact k

/-- No part on the left of one variable. -/
theorem left_unit_single {U V p : E} {s : U ⟶ V ⊗ U} {g : V ⟶ 𝟙_ E}
    (h : s ≫ (g ▷ U) = (λ_ U).inv) (w : U ⟶ p) : s ≫ (g ⊗ₘ w) = w ≫ (λ_ p).inv := by
  rw [tensorHom_def, reassoc_of% h, leftUnitor_inv_naturality]

/-- No part on the right of one variable. -/
theorem right_unit_single {U V p : E} {s : U ⟶ U ⊗ V} {g : V ⟶ 𝟙_ E}
    (h : s ≫ (U ◁ g) = (ρ_ U).inv) (w : U ⟶ p) : s ≫ (w ⊗ₘ g) = w ≫ (ρ_ p).inv := by
  rw [tensorHom_def', reassoc_of% h, rightUnitor_inv_naturality]

end Aux

namespace PlanesProduct

variable {hC : ContinuousComp (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))}
  {P : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) → Prop}
  {F : DiskFunctor.{v, u'} hC P} {hP : ∀ n, P (planes.{u} n)}
  {E : Type uE} [Category.{vE} E] [MonoidalCategory E]
  {hF : PlanesLaws F hP} {u : F.obj (planesObj hP 1) ⥤ E} [u.IsEquivalence]
  (Q : PlanesProduct hF u) {l m : ℕ}

/-- The two isomorphisms, that of no plane followed by an automorphism of the unit. -/
def rescale (c : 𝟙_ E ≅ 𝟙_ E) : PlanesProduct hF u where
  pair := Q.pair
  unit := Q.unit ≪≫ (Functor.const _).mapIso c

theorem rescale_empty_app (c : 𝟙_ E ≅ 𝟙_ E) (R : Finset (Fin l)) (hR : R = ∅) (x : Fin l → E) :
    ((Q.rescale c).empty R hR).hom.app x = (Q.empty R hR).hom.app x ≫ c.hom := by
  rw [empty_app, empty_app]
  exact (Category.assoc _ _ _).symm

/-- A partition absorbs the empty part on the left as soon as the one of one plane does. -/
theorem split_empty_left
    (h₁ : ∀ y : Fin 1 → E,
      (Q.split {0} ∅ {0} (by decide) (by decide)).hom.app y ≫ ((Q.empty ∅ rfl).hom.app y ▷ _) ≫
        (λ_ _).hom = 𝟙 _)
    (R E₀ : Finset (Fin l)) (hE : E₀ = ∅) (h : Disjoint E₀ R) (e : E₀ ∪ R = R) (x : Fin l → E) :
    (Q.split R E₀ R h e).hom.app x ≫ ((Q.empty E₀ hE).hom.app x ▷ (hF.value u R).obj x) ≫
      (λ_ ((hF.value u R).obj x)).hom = 𝟙 _ := by
  let f : Fin l → Option (Fin 1) := fun i => if i ∈ R then some 0 else none
  let Rs : Fin 1 → Finset (Fin l) := fun _ => R
  have hRs : ∀ j i, i ∈ Rs j ↔ f i = some j := fun j i => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    by_cases hi : i ∈ R <;> simp [Rs, f, hi]
  have h0 : ∀ i, i ∈ R ↔ ∃ j ∈ ({0} : Finset (Fin 1)), f i = some j := fun i => by
    simpa [Rs] using hRs 0 i
  have hn : ∀ i, i ∈ E₀ ↔ ∃ j ∈ (∅ : Finset (Fin 1)), f i = some j := fun i => by simp [hE]
  have eL := Q.subst_split f Rs hRs {0} ∅ {0} (by decide) (by decide) R E₀ R h0 hn h0 x
  have eE := Q.subst_empty f Rs hRs ∅ rfl E₀ hn hE x
  set σ := (hF.subst u f Rs hRs {0} R h0).hom.app x
  have key := congrArg (σ ≫ ·) (h₁ ((Functor.pi' fun j => hF.value u (Rs j)).obj x))
  rw [reassoc_of% eL] at key
  exact (cancel_mono σ).1 (((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (unit_comp_aux eE (s := σ)).symm).trans key)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The pair of variables of a subset with two members. -/
def pairing (R : Finset (Fin l)) (a b : Fin l) (h : Disjoint ({a} : Finset (Fin l)) {b})
    (e : {a} ∪ {b} = R) (y : Fin l → E) : (hF.value u R).obj y ≅ y a ⊗ y b :=
  (Q.split R {a} {b} h e).app y ≪≫ ((single hF u a).app y ⊗ᵢ (single hF u b).app y)

/-- Substitution takes the pair of variables to the partition into the two fibres. -/
theorem subst_pairing (f : Fin l → Option (Fin m)) (Rs : Fin m → Finset (Fin l))
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (S : Finset (Fin m)) (a b : Fin m)
    (h : Disjoint ({a} : Finset (Fin m)) {b}) (e : {a} ∪ {b} = S) (R : Finset (Fin l))
    (hR : ∀ i, i ∈ R ↔ ∃ j ∈ S, f i = some j) (h') (e') (x : Fin l → E) :
    (hF.subst u f Rs hRs S R hR).hom.app x ≫
        (Q.pairing S a b h e ((Functor.pi' fun j => hF.value u (Rs j)).obj x)).hom =
      (Q.split R (Rs a) (Rs b) h' e').hom.app x := by
  have hs : ∀ j i, i ∈ Rs j ↔ ∃ j' ∈ ({j} : Finset (Fin m)), f i = some j' := fun j i => by
    simpa using hRs j i
  exact comp_parts_eq (Q.subst_split f Rs hRs S {a} {b} h e R _ _ hR (hs a) (hs b) x)
    (subst_single f Rs hRs a (hs a) x) (subst_single f Rs hRs b (hs b) x)

/-- The functor of three planes as the product of the first two times the third. -/
def leftTriple (y : Fin 3 → E) :
    (hF.value u (Finset.univ : Finset (Fin 3))).obj y ⟶ (y 0 ⊗ y 1) ⊗ y 2 :=
  (Q.split Finset.univ {0, 1} {2} (by decide) (by decide)).hom.app y ≫
    ((Q.pairing {0, 1} 0 1 (by decide) (by decide) y).hom ⊗ₘ (single hF u 2).hom.app y)

/-- The functor of three planes as the first times the product of the last two. -/
def rightTriple (y : Fin 3 → E) :
    (hF.value u (Finset.univ : Finset (Fin 3))).obj y ⟶ y 0 ⊗ (y 1 ⊗ y 2) :=
  (Q.split Finset.univ {0} {1, 2} (by decide) (by decide)).hom.app y ≫
    ((single hF u 0).hom.app y ⊗ₘ (Q.pairing {1, 2} 1 2 (by decide) (by decide) y).hom)

/-- Substitution takes the first product of three planes to partitions. -/
theorem subst_leftTriple (f : Fin l → Option (Fin 3)) (Rs : Fin 3 → Finset (Fin l))
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (R R' : Finset (Fin l))
    (hR : ∀ i, i ∈ R ↔ ∃ j ∈ (Finset.univ : Finset (Fin 3)), f i = some j)
    (hR' : ∀ i, i ∈ R' ↔ ∃ j ∈ ({0, 1} : Finset (Fin 3)), f i = some j) (h e h' e')
    (x : Fin l → E) :
    (hF.subst u f Rs hRs Finset.univ R hR).hom.app x ≫
        Q.leftTriple ((Functor.pi' fun j => hF.value u (Rs j)).obj x) =
      (Q.split R R' (Rs 2) h e).hom.app x ≫
        ((Q.split R' (Rs 0) (Rs 1) h' e').hom.app x ▷ (hF.value u (Rs 2)).obj x) := by
  have hs : ∀ i, i ∈ Rs 2 ↔ ∃ j' ∈ ({2} : Finset (Fin 3)), f i = some j' := fun i => by
    simpa using hRs 2 i
  exact comp_left_eq (Q.subst_split f Rs hRs _ {0, 1} {2} _ _ R _ _ hR hR' hs x)
    (Q.subst_pairing f Rs hRs _ 0 1 _ _ R' hR' h' e' x) (subst_single f Rs hRs 2 hs x)

/-- Substitution takes the second product of three planes to partitions. -/
theorem subst_rightTriple (f : Fin l → Option (Fin 3)) (Rs : Fin 3 → Finset (Fin l))
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (R R' : Finset (Fin l))
    (hR : ∀ i, i ∈ R ↔ ∃ j ∈ (Finset.univ : Finset (Fin 3)), f i = some j)
    (hR' : ∀ i, i ∈ R' ↔ ∃ j ∈ ({1, 2} : Finset (Fin 3)), f i = some j) (h e h' e')
    (x : Fin l → E) :
    (hF.subst u f Rs hRs Finset.univ R hR).hom.app x ≫
        Q.rightTriple ((Functor.pi' fun j => hF.value u (Rs j)).obj x) =
      (Q.split R (Rs 0) R' h e).hom.app x ≫
        ((hF.value u (Rs 0)).obj x ◁ (Q.split R' (Rs 1) (Rs 2) h' e').hom.app x) := by
  have hs : ∀ i, i ∈ Rs 0 ↔ ∃ j' ∈ ({0} : Finset (Fin 3)), f i = some j' := fun i => by
    simpa using hRs 0 i
  exact comp_right_eq (Q.subst_split f Rs hRs _ {0} {1, 2} _ _ R _ _ hR hs hR' x)
    (Q.subst_pairing f Rs hRs _ 1 2 _ _ R' hR' h' e' x) (subst_single f Rs hRs 0 hs x)

section Laws

variable
  (hr : ∀ y : Fin 1 → E,
    (Q.split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫ (_ ◁ (Q.empty ∅ rfl).hom.app y) ≫
      (ρ_ _).hom = 𝟙 _)
  (hl : ∀ y : Fin 1 → E,
    (Q.split {0} ∅ {0} (by decide) (by decide)).hom.app y ≫ ((Q.empty ∅ rfl).hom.app y ▷ _) ≫
      (λ_ _).hom = 𝟙 _)

include hr in
/-- No part on the right. -/
theorem split_right_unit (R E₀ : Finset (Fin l)) (hE : E₀ = ∅) (h : Disjoint R E₀)
    (e : R ∪ E₀ = R) (x : Fin l → E) :
    ((Q.split R R E₀ h e).hom.app x ≫ ((hF.value u R).obj x ◁ (Q.empty E₀ hE).hom.app x) :
      (hF.value u R).obj x ⟶ (hF.value u R).obj x ⊗ 𝟙_ E) = (ρ_ ((hF.value u R).obj x)).inv :=
  comp_eq_inv (Q.split_empty hr R E₀ hE h e x)

include hl in
/-- No part on the left. -/
theorem split_left_unit (R E₀ : Finset (Fin l)) (hE : E₀ = ∅) (h : Disjoint E₀ R)
    (e : E₀ ∪ R = R) (x : Fin l → E) :
    ((Q.split R E₀ R h e).hom.app x ≫ ((Q.empty E₀ hE).hom.app x ▷ (hF.value u R).obj x) :
      (hF.value u R).obj x ⟶ 𝟙_ E ⊗ (hF.value u R).obj x) = (λ_ ((hF.value u R).obj x)).inv :=
  comp_eq_inv (Q.split_empty_left hl R E₀ hE h e x)

variable [Limits.HasZeroMorphisms E]

include hr hl in
/-- The partitions of three planes associate when they do up to natural automorphisms of the
pairs. -/
theorem leftTriple_comp_associator
    (φ : ∀ y : Fin 3 → E, y 0 ⊗ y 1 ≅ y 0 ⊗ y 1)
    (hφ : ∀ {y z : Fin 3 → E} (g : y ⟶ z),
      (g 0 ⊗ₘ g 1) ≫ (φ z).hom = (φ y).hom ≫ (g 0 ⊗ₘ g 1))
    (ψ : ∀ y : Fin 3 → E, y 1 ⊗ y 2 ≅ y 1 ⊗ y 2)
    (hψ : ∀ {y z : Fin 3 → E} (g : y ⟶ z),
      (g 1 ⊗ₘ g 2) ≫ (ψ z).hom = (ψ y).hom ≫ (g 1 ⊗ₘ g 2))
    (hA : ∀ y, Q.leftTriple y ≫ ((φ y).hom ▷ y 2) ≫ (α_ (y 0) (y 1) (y 2)).hom =
      Q.rightTriple y ≫ (y 0 ◁ (ψ y).hom))
    (y : Fin 3 → E) : Q.leftTriple y ≫ (α_ (y 0) (y 1) (y 2)).hom = Q.rightTriple y := by
  let a : ∀ p q : E, p ⊗ q ≅ p ⊗ q := fun p q => φ ![p, q, 𝟙_ E]
  let a' : ∀ p q : E, p ⊗ q ≅ p ⊗ q := fun p q => (ψ ![𝟙_ E, p, q]).symm
  have hφa : ∀ z : Fin 3 → E, (φ z).hom = (a (z 0) (z 1)).hom := fun z => by
    let g : z ⟶ ![z 0, z 1, 𝟙_ E] := fun
      | 0 => 𝟙 (z 0) | 1 => 𝟙 (z 1) | 2 => (0 : z 2 ⟶ 𝟙_ E)
    have := hφ g
    simpa [g, a] using this.symm
  have hψa : ∀ z : Fin 3 → E, (ψ z).hom = (a' (z 1) (z 2)).inv := fun z => by
    let g : z ⟶ ![𝟙_ E, z 1, z 2] := fun
      | 0 => (0 : z 0 ⟶ 𝟙_ E) | 1 => 𝟙 (z 1) | 2 => 𝟙 (z 2)
    have := hψ g
    show (ψ z).hom = (ψ ![𝟙_ E, z 1, z 2]).hom
    simpa [g] using this.symm
  have first : ∀ p q, ((a (𝟙_ E) p).hom ▷ q) ≫ (α_ _ _ _).hom ≫ (𝟙_ E ◁ (a' p q).hom) ≫
      (λ_ (p ⊗ q)).hom = (λ_ p).hom ▷ q := fun p q => by
    let x : Fin 2 → E := ![p, q]
    let Rs : Fin 3 → Finset (Fin 2) := ![∅, {0}, {1}]
    let f : Fin 2 → Option (Fin 3) := ![some 1, some 2]
    have hRs : ∀ j i, i ∈ Rs j ↔ f i = some j := by decide
    let g : (Functor.pi' fun j => hF.value u (Rs j)).obj x ⟶ ![𝟙_ E, p, q] := fun
      | 0 => (Q.empty ∅ rfl).hom.app x
      | 1 => (single hF u (0 : Fin 2)).hom.app x
      | 2 => (single hF u (1 : Fin 2)).hom.app x
    let S : (hF.value u Finset.univ).obj x ≅ p ⊗ q := Q.pairing (Finset.univ : Finset (Fin 2)) 0 1 (by decide) (by decide) x
    have key : ((λ_ p).inv ▷ q) ≫ ((a (𝟙_ E) p).hom ▷ q) ≫ (α_ _ _ _).hom =
        (λ_ (p ⊗ q)).inv ≫ (𝟙_ E ◁ (a' p q).inv) :=
      twist_left_aux (σ := (hF.subst u f Rs hRs Finset.univ Finset.univ (by decide)).hom.app x)
        (hA _) ((congrArg (_ ≫ ·) (hφa _).symm).trans (hφ g))
        ((congrArg (_ ≫ ·) (hψa _).symm).trans (hψ g))
        (Q.subst_leftTriple f Rs hRs Finset.univ {0} (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) x)
        (Q.subst_rightTriple f Rs hRs Finset.univ Finset.univ (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) x)
        (w := (single hF u (0 : Fin 2)).hom.app x) (S := S.hom)
        (left_unit_single (Q.split_left_unit hl {0} ∅ rfl (by decide) (by decide) x) _)
        (Q.split_left_unit hl Finset.univ ∅ rfl (by decide) (by decide) x) rfl rfl
    rw [← cancel_epi ((λ_ p).inv ▷ q), reassoc_of% key]
    simp
  have last : ∀ p q, ((a p q).hom ▷ 𝟙_ E) ≫ (α_ _ _ _).hom ≫ (p ◁ (a' q (𝟙_ E)).hom) ≫
      (p ◁ ((q ◁ (Iso.refl (𝟙_ E)).hom) ≫ (ρ_ q).hom)) =
        ((p ⊗ q) ◁ (Iso.refl (𝟙_ E)).hom) ≫ (ρ_ (p ⊗ q)).hom := fun p q => by
    let x : Fin 2 → E := ![p, q]
    let Rs : Fin 3 → Finset (Fin 2) := ![{0}, {1}, ∅]
    let f : Fin 2 → Option (Fin 3) := ![some 0, some 1]
    have hRs : ∀ j i, i ∈ Rs j ↔ f i = some j := by decide
    let g : (Functor.pi' fun j => hF.value u (Rs j)).obj x ⟶ ![p, q, 𝟙_ E] := fun
      | 0 => (single hF u (0 : Fin 2)).hom.app x
      | 1 => (single hF u (1 : Fin 2)).hom.app x
      | 2 => (Q.empty ∅ rfl).hom.app x
    let S : (hF.value u Finset.univ).obj x ≅ p ⊗ q := Q.pairing (Finset.univ : Finset (Fin 2)) 0 1 (by decide) (by decide) x
    have key : (ρ_ (p ⊗ q)).inv ≫ ((a p q).hom ▷ 𝟙_ E) ≫ (α_ _ _ _).hom =
        (p ◁ (ρ_ q).inv) ≫ (p ◁ (a' q (𝟙_ E)).inv) :=
      twist_right_aux (σ := (hF.subst u f Rs hRs Finset.univ Finset.univ (by decide)).hom.app x)
        (hA _) ((congrArg (_ ≫ ·) (hφa _).symm).trans (hφ g))
        ((congrArg (_ ≫ ·) (hψa _).symm).trans (hψ g))
        (Q.subst_leftTriple f Rs hRs Finset.univ Finset.univ (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) x)
        (Q.subst_rightTriple f Rs hRs Finset.univ {1} (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) x)
        (w := (single hF u (1 : Fin 2)).hom.app x) (S := S.hom)
        (right_unit_single (Q.split_right_unit hr {1} ∅ rfl (by decide) (by decide) x) _)
        (Q.split_right_unit hr Finset.univ ∅ rfl (by decide) (by decide) x) rfl rfl
    rw [← cancel_epi (ρ_ (p ⊗ q)).inv, reassoc_of% key]
    simp
  have h := twist_associator_eq a a' (Iso.refl _) first last (y 0) (y 1) (y 2)
  rw [← h, ← hφa, reassoc_of% (hA y), hψa, whiskerLeft_inv_hom, Category.comp_id]

include hr hl in
/-- The partitions of two planes commute when they do up to natural automorphisms of the
variables. -/
theorem pairing_comp_braiding [BraidedCategory E] (s : ∀ z : Fin 2 → E, z 1 ≅ z 1)
    (hs : ∀ {y z : Fin 2 → E} (g : y ⟶ z), g 1 ≫ (s z).hom = (s y).hom ≫ g 1)
    (t : ∀ z : Fin 2 → E, z 0 ≅ z 0)
    (ht : ∀ {y z : Fin 2 → E} (g : y ⟶ z), g 0 ≫ (t z).hom = (t y).hom ≫ g 0)
    (hB : ∀ z, (Q.pairing Finset.univ 0 1 (by decide) (by decide) z).hom ≫ (β_ (z 0) (z 1)).hom ≫
      ((s z).hom ⊗ₘ (t z).hom) = (Q.pairing Finset.univ 1 0 (by decide) (by decide) z).hom)
    (z : Fin 2 → E) :
    (Q.pairing Finset.univ 0 1 (by decide) (by decide) z).hom ≫ (β_ (z 0) (z 1)).hom =
      (Q.pairing Finset.univ 1 0 (by decide) (by decide) z).hom := by
  let s' : ∀ q : E, q ≅ q := fun q => s ![𝟙_ E, q]
  let t' : ∀ p : E, p ≅ p := fun p => t ![p, 𝟙_ E]
  have hsa : ∀ z : Fin 2 → E, (s z).hom = (s' (z 1)).hom := fun z => by
    let g : z ⟶ ![𝟙_ E, z 1] := fun
      | 0 => (0 : z 0 ⟶ 𝟙_ E) | 1 => 𝟙 (z 1)
    simpa [g, s'] using (hs g).symm
  have hta : ∀ z : Fin 2 → E, (t z).hom = (t' (z 0)).hom := fun z => by
    let g : z ⟶ ![z 0, 𝟙_ E] := fun
      | 0 => 𝟙 (z 0) | 1 => (0 : z 1 ⟶ 𝟙_ E)
    simpa [g, t'] using (ht g).symm
  have first : ∀ p, (β_ p (𝟙_ E)).hom ≫ ((s' (𝟙_ E)).hom ⊗ₘ (t' p).hom) ≫ (λ_ p).hom =
      (ρ_ p).hom := fun p => by
    let x : Fin 1 → E := ![p]
    let Rs : Fin 2 → Finset (Fin 1) := ![{0}, ∅]
    let f : Fin 1 → Option (Fin 2) := ![some 0]
    have hRs : ∀ j i, i ∈ Rs j ↔ f i = some j := by decide
    let g : (Functor.pi' fun j => hF.value u (Rs j)).obj x ⟶ ![p, 𝟙_ E] := fun
      | 0 => (single hF u (0 : Fin 1)).hom.app x
      | 1 => (Q.empty ∅ rfl).hom.app x
    let σ := (hF.subst u f Rs hRs Finset.univ {0} (by decide)).hom.app x
    let w : (hF.value u {0}).obj x ≅ p := (single hF u (0 : Fin 1)).app x
    have e₀ := Q.subst_pairing f Rs hRs Finset.univ 0 1 (by decide) (by decide) {0} (by decide)
      (by decide) (by decide) x
    have e₁ := Q.subst_pairing f Rs hRs Finset.univ 1 0 (by decide) (by decide) {0} (by decide)
      (by decide) (by decide) x
    have key : (ρ_ p).inv ≫ (β_ p (𝟙_ E)).hom ≫ ((s' (𝟙_ E)).hom ⊗ₘ (t' p).hom) = (λ_ p).inv :=
      twist_braiding_aux ((Category.assoc σ _ _).trans (congrArg (σ ≫ ·) (hB _)))
        ((congrArg (_ ≫ ·) (hsa _).symm).trans (hs g))
        ((congrArg (_ ≫ ·) (hta _).symm).trans (ht g)) (w := w.hom)
        ((congrArg (· ≫ _) e₀).trans
          (right_unit_single (Q.split_right_unit hr {0} ∅ rfl (by decide) (by decide) x) _))
        ((congrArg (· ≫ _) e₁).trans
          (left_unit_single (Q.split_left_unit hl {0} ∅ rfl (by decide) (by decide) x) _))
    rw [← cancel_epi (ρ_ p).inv, reassoc_of% key]
    simp
  have last : ∀ q, (β_ (𝟙_ E) q).hom ≫ ((s' q).hom ⊗ₘ (t' (𝟙_ E)).hom) ≫ (ρ_ q).hom =
      (λ_ q).hom := fun q => by
    let x : Fin 1 → E := ![q]
    let Rs : Fin 2 → Finset (Fin 1) := ![∅, {0}]
    let f : Fin 1 → Option (Fin 2) := ![some 1]
    have hRs : ∀ j i, i ∈ Rs j ↔ f i = some j := by decide
    let g : (Functor.pi' fun j => hF.value u (Rs j)).obj x ⟶ ![𝟙_ E, q] := fun
      | 0 => (Q.empty ∅ rfl).hom.app x
      | 1 => (single hF u (0 : Fin 1)).hom.app x
    let σ := (hF.subst u f Rs hRs Finset.univ {0} (by decide)).hom.app x
    let w : (hF.value u {0}).obj x ≅ q := (single hF u (0 : Fin 1)).app x
    have e₀ := Q.subst_pairing f Rs hRs Finset.univ 0 1 (by decide) (by decide) {0} (by decide)
      (by decide) (by decide) x
    have e₁ := Q.subst_pairing f Rs hRs Finset.univ 1 0 (by decide) (by decide) {0} (by decide)
      (by decide) (by decide) x
    have key : (λ_ q).inv ≫ (β_ (𝟙_ E) q).hom ≫ ((s' q).hom ⊗ₘ (t' (𝟙_ E)).hom) = (ρ_ q).inv :=
      twist_braiding_aux ((Category.assoc σ _ _).trans (congrArg (σ ≫ ·) (hB _)))
        ((congrArg (_ ≫ ·) (hsa _).symm).trans (hs g))
        ((congrArg (_ ≫ ·) (hta _).symm).trans (ht g)) (w := w.hom)
        ((congrArg (· ≫ _) e₀).trans
          (left_unit_single (Q.split_left_unit hl {0} ∅ rfl (by decide) (by decide) x) _))
        ((congrArg (· ≫ _) e₁).trans
          (right_unit_single (Q.split_right_unit hr {0} ∅ rfl (by decide) (by decide) x) _))
    rw [← cancel_epi (λ_ q).inv, reassoc_of% key]
    simp
  rw [← braiding_twist_eq s' t' first last, ← hsa, ← hta]
  exact hB z

end Laws

/-- **Partitions are those of the tensor product as soon as they are so up to automorphisms.**
After rescaling the unit the partitions of three, two and one planes associate, commute and
absorb the empty part. -/
theorem exists_normalised [BraidedCategory E] [Limits.HasZeroMorphisms E]
    (hr : ∃ c : 𝟙_ E ≅ 𝟙_ E, ∀ y : Fin 1 → E,
      (Q.split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫
        (_ ◁ ((Q.empty ∅ rfl).hom.app y ≫ c.hom)) ≫ (ρ_ _).hom = 𝟙 _)
    (hl : ∃ c : 𝟙_ E ≅ 𝟙_ E, ∀ y : Fin 1 → E,
      (Q.split {0} ∅ {0} (by decide) (by decide)).hom.app y ≫
        (((Q.empty ∅ rfl).hom.app y ≫ c.hom) ▷ _) ≫ (λ_ _).hom = 𝟙 _)
    (φ : ∀ y : Fin 3 → E, y 0 ⊗ y 1 ≅ y 0 ⊗ y 1)
    (hφ : ∀ {y z : Fin 3 → E} (g : y ⟶ z),
      (g 0 ⊗ₘ g 1) ≫ (φ z).hom = (φ y).hom ≫ (g 0 ⊗ₘ g 1))
    (ψ : ∀ y : Fin 3 → E, y 1 ⊗ y 2 ≅ y 1 ⊗ y 2)
    (hψ : ∀ {y z : Fin 3 → E} (g : y ⟶ z),
      (g 1 ⊗ₘ g 2) ≫ (ψ z).hom = (ψ y).hom ≫ (g 1 ⊗ₘ g 2))
    (hA : ∀ y, Q.leftTriple y ≫ ((φ y).hom ▷ y 2) ≫ (α_ (y 0) (y 1) (y 2)).hom =
      Q.rightTriple y ≫ (y 0 ◁ (ψ y).hom))
    (s : ∀ z : Fin 2 → E, z 1 ≅ z 1)
    (hs : ∀ {y z : Fin 2 → E} (g : y ⟶ z), g 1 ≫ (s z).hom = (s y).hom ≫ g 1)
    (t : ∀ z : Fin 2 → E, z 0 ≅ z 0)
    (ht : ∀ {y z : Fin 2 → E} (g : y ⟶ z), g 0 ≫ (t z).hom = (t y).hom ≫ g 0)
    (hB : ∀ z, (Q.pairing Finset.univ 0 1 (by decide) (by decide) z).hom ≫ (β_ (z 0) (z 1)).hom ≫
      ((s z).hom ⊗ₘ (t z).hom) = (Q.pairing Finset.univ 1 0 (by decide) (by decide) z).hom) :
    ∃ Q' : PlanesProduct hF u,
      (∀ y : Fin 3 → E,
        (Q'.split Finset.univ {0, 1} {2} (by decide) (by decide)).hom.app y ≫
            ((Q'.split {0, 1} {0} {1} (by decide) (by decide)).hom.app y ▷ _) ≫ (α_ _ _ _).hom =
          (Q'.split Finset.univ {0} {1, 2} (by decide) (by decide)).hom.app y ≫
            (_ ◁ (Q'.split {1, 2} {1} {2} (by decide) (by decide)).hom.app y)) ∧
      (∀ y : Fin 2 → E,
        (Q'.split Finset.univ {0} {1} (by decide) (by decide)).hom.app y ≫ (β_ _ _).hom =
          (Q'.split Finset.univ {1} {0} (by decide) (by decide)).hom.app y) ∧
      ∀ y : Fin 1 → E,
        (Q'.split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫
          (_ ◁ (Q'.empty ∅ rfl).hom.app y) ≫ (ρ_ _).hom = 𝟙 _ := by
  obtain ⟨c, hc⟩ := hr
  obtain ⟨c', hc'⟩ := hl
  have hr' : ∀ y : Fin 1 → E, ((Q.rescale c).split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫
      (_ ◁ ((Q.rescale c).empty ∅ rfl).hom.app y) ≫ (ρ_ _).hom = 𝟙 _ := fun y => by
    rw [rescale_empty_app]
    exact hc y
  have hl' : ∀ y : Fin 1 → E, ((Q.rescale c').split {0} ∅ {0} (by decide) (by decide)).hom.app y ≫
      (((Q.rescale c').empty ∅ rfl).hom.app y ▷ _) ≫ (λ_ _).hom = 𝟙 _ := fun y => by
    rw [rescale_empty_app]
    exact hc' y
  have hcc : c.hom = c'.hom := by
    let x : Fin 0 → E := Fin.elim0
    have e₀ := (Q.rescale c).split_empty hr' ∅ ∅ rfl (by decide) (by decide) x
    have e₁ := (Q.rescale c').split_empty_left hl' ∅ ∅ rfl (by decide) (by decide) x
    rw [rescale_empty_app] at e₀ e₁
    let S := (Q.split (∅ : Finset (Fin 0)) ∅ ∅ (by decide) (by decide)).app x
    let e : (hF.value u (∅ : Finset (Fin 0))).obj x ≅ 𝟙_ E := (Q.empty ∅ rfl).app x
    exact unit_scalar_eq (S := S.hom) (e := e.hom) e₀ e₁
  obtain rfl : c = c' := Iso.ext hcc
  let Q' := Q.rescale c
  refine ⟨Q', fun y => ?_, fun y => ?_, hr'⟩
  · exact assoc_of_singles (sa := ((single hF u 0).app y).hom) (sb := ((single hF u 1).app y).hom)
      (sc := ((single hF u 2).app y).hom)
      (Q'.leftTriple_comp_associator hr' hl' φ hφ ψ hψ hA y)
  · exact comm_of_singles (sa := ((single hF u 0).app y).hom) (sb := ((single hF u 1).app y).hom)
      (Q'.pairing_comp_braiding hr' hl' s hs t ht hB y)

end PlanesProduct

end FactorizationHomology.Bridge
