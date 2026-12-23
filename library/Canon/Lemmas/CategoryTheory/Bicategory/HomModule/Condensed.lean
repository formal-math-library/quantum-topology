/-
Every object of a finite semisimple 2-category is a retract of one object.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Carrier
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Retract
import Canon.Lemmas.SemisimpleAbelian.Indecomposable

/-!
# An object that all objects are retracts of

In a finite semisimple 2-category the direct sum `a` of representatives of the simple objects has
every object `b` as a retract: the identity 1-morphism of `b` is a retract of some `r ≫ l` with
`l : a ⟶ b` and `r : b ⟶ a`. The identity of `b` is a direct sum of simple 1-endomorphisms; each
of these is an idempotent, hence separable, monad, and splitting it gives a simple object.

* `CategoryTheory.Bicategory.IsFiniteSemisimpleTwoCategory.exists_forall_retract`: the statement.
-/

universe w w' v u

namespace CategoryTheory.Bicategory

open Limits

variable {B : Type u} [Bicategory.{w', v} B]

section Retract

variable {b : B} {p : b ⟶ b} {i : p ⟶ 𝟙 b} {q : 𝟙 b ⟶ p}

/-- The two multiplications of a retract of an identity 1-morphism agree. -/
theorem retractId_mul_eq (hiq : i ≫ q = 𝟙 p) :
    p ◁ i ≫ (ρ_ p).hom = i ▷ p ≫ (λ_ p).hom := by
  have : Mono i := mono_of_mono_fac hiq
  rw [← cancel_mono i]
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, ← leftUnitor_naturality, whisker_exchange_assoc, unitors_equal]

/-- The multiplication of a retract of an identity 1-morphism is invertible. -/
theorem retractId_mul_hom_inv (hiq : i ≫ q = 𝟙 p) :
    (p ◁ i ≫ (ρ_ p).hom) ≫ ((ρ_ p).inv ≫ p ◁ q) = 𝟙 (p ≫ p) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp, hiq, whiskerLeft_id]

theorem retractId_mul_assoc_aux :
    (α_ p p p).inv ≫ (p ◁ i ≫ (ρ_ p).hom) ▷ p = p ◁ (i ▷ p ≫ (λ_ p).hom) := by
  bicategory

/-- A retract of an identity 1-morphism as an idempotent monad. -/
@[reducible]
def retractIdMonObj (hiq : i ≫ q = 𝟙 p) : MonObj p where
  one := q
  mul := p ◁ i ≫ (ρ_ p).hom
  one_mul := by
    change q ▷ p ≫ p ◁ i ≫ (ρ_ p).hom = (λ_ p).hom
    rw [retractId_mul_eq hiq, ← comp_whiskerRight_assoc]
    have : Mono i := mono_of_mono_fac hiq
    have h : (q ≫ i) ▷ p ≫ (λ_ p).hom ≫ i = (λ_ p).hom ≫ i := by
      rw [← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal,
        rightUnitor_naturality, ← unitors_equal, ← Category.assoc ((𝟙 b) ◁ i),
        leftUnitor_naturality, Category.assoc]
      congr 1
      rw [← Category.assoc, hiq, Category.id_comp]
    exact (cancel_mono i).1 (by simpa only [Category.assoc] using h)
  mul_one := by
    change p ◁ q ≫ p ◁ i ≫ (ρ_ p).hom = (ρ_ p).hom
    rw [← whiskerLeft_comp_assoc]
    have : Mono i := mono_of_mono_fac hiq
    have h : p ◁ (q ≫ i) ≫ (ρ_ p).hom ≫ i = (ρ_ p).hom ≫ i := by
      rw [← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_equal,
        leftUnitor_naturality, unitors_equal, ← Category.assoc (i ▷ 𝟙 b),
        rightUnitor_naturality, Category.assoc]
      congr 1
      rw [← Category.assoc, hiq, Category.id_comp]
    exact (cancel_mono i).1 (by simpa only [Category.assoc] using h)
  mul_assoc := by
    change (p ◁ i ≫ (ρ_ p).hom) ▷ p ≫ p ◁ i ≫ (ρ_ p).hom =
      (α_ p p p).hom ≫ p ◁ (p ◁ i ≫ (ρ_ p).hom) ≫ p ◁ i ≫ (ρ_ p).hom
    rw [← Iso.inv_comp_eq, reassoc_of% (retractId_mul_assoc_aux (p := p) (i := i)),
      retractId_mul_eq hiq]

/-- A retract of an identity 1-morphism is a separable monad. -/
theorem isSeparableMonad_retractId (hiq : i ≫ q = 𝟙 p) :
    letI := retractIdMonObj hiq
    IsSeparableMonad p := by
  let _ := retractIdMonObj hiq
  have h₁ := retractId_mul_hom_inv hiq
  have h₂ : ((ρ_ p).inv ≫ p ◁ q) ≫ (p ◁ i ≫ (ρ_ p).hom) = 𝟙 p := by
    rw [Category.assoc]
    erw [(retractIdMonObj hiq).mul_one]
    exact Iso.inv_hom_id _
  have h₃ : (α_ p p p).inv ≫ (p ◁ i ≫ (ρ_ p).hom) ▷ p = p ◁ (p ◁ i ≫ (ρ_ p).hom) := by
    rw [retractId_mul_assoc_aux, retractId_mul_eq hiq]
  refine ⟨(ρ_ p).inv ≫ p ◁ q, ?_, ?_, h₂⟩
  · change (p ◁ i ≫ (ρ_ p).hom) ≫ _ = _ ≫ _ ≫ (p ◁ i ≫ (ρ_ p).hom) ▷ p
    rw [h₁, h₃, ← whiskerLeft_comp, h₂, whiskerLeft_id]
  · change (p ◁ i ≫ (ρ_ p).hom) ≫ _ = _ ≫ _ ≫ p ◁ (p ◁ i ≫ (ρ_ p).hom)
    rw [h₁, ← h₃, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h₂, id_whiskerRight]

end Retract

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

section Splitting

variable {b c : B} {l : b ⟶ c} {r : c ⟶ b} (s : 𝟙 c ⟶ r ≫ l) (ε : r ≫ l ⟶ 𝟙 c)
  (hsε : s ≫ ε = 𝟙 (𝟙 c)) {p : b ⟶ b} (ψ : l ≫ r ≅ p)

include k s ε hsε ψ in
/-- When the retracting composite is a simple 1-morphism with scalar endomorphisms only, the
retract is a simple object. -/
theorem simple_id_of_splitting (hc : Linear.IsFiniteSemisimple k (c ⟶ c)) (hp : ¬ IsZero p)
    (hp' : ∀ f : p ⟶ p, ∃ t : k, f = t • 𝟙 p) : Simple (𝟙 c) := by
  let Φ (θ : 𝟙 c ⟶ 𝟙 c) : p ⟶ p :=
    ψ.inv ≫ l ◁ ((λ_ r).inv ≫ θ ▷ r ≫ (λ_ r).hom) ≫ ψ.hom
  have hid : Φ (𝟙 _) = 𝟙 p := by simp [Φ]
  have hsmul (t : k) : Φ (t • 𝟙 _) = t • 𝟙 p := by
    rw [← hid]
    simp only [Φ, LocallyLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      LocallyLinear.whiskerLeft_smul]
  have hinj {θ θ' : 𝟙 c ⟶ 𝟙 c} (h : Φ θ = Φ θ') : θ = θ' := by
    simp only [Φ, cancel_epi, cancel_mono] at h
    have h₁ := eq_of_whiskerLeft_eq_of_section s ε hsε h
    simp only [cancel_epi, cancel_mono] at h₁
    have key (t : 𝟙 c ⟶ 𝟙 c) : t = (ρ_ (𝟙 c)).inv ≫ (𝟙 c) ◁ s ≫ (α_ (𝟙 c) r l).inv ≫
        (t ▷ r) ▷ l ≫ (α_ (𝟙 c) r l).hom ≫ (𝟙 c) ◁ ε ≫ (ρ_ (𝟙 c)).hom := by
      calc t = (ρ_ (𝟙 c)).inv ≫ (𝟙 c) ◁ (s ≫ ε) ≫ t ▷ 𝟙 c ≫ (ρ_ (𝟙 c)).hom := by simp [hsε]
        _ = (ρ_ (𝟙 c)).inv ≫ (𝟙 c) ◁ s ≫ t ▷ (r ≫ l) ≫ (𝟙 c) ◁ ε ≫ (ρ_ (𝟙 c)).hom := by
          rw [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
        _ = _ := by simp only [whiskerRight_comp, Category.assoc]
    rw [key θ, key θ', h₁]
  have hscal (θ : 𝟙 c ⟶ 𝟙 c) : ∃ t : k, θ = t • 𝟙 _ := by
    obtain ⟨t, ht⟩ := hp' (Φ θ)
    exact ⟨t, hinj (ht.trans (hsmul t).symm)⟩
  have hne : 𝟙 (𝟙 c) ≠ 0 := fun h0 => hp <| (IsZero.iff_id_eq_zero p).2 <| by
    rw [← hid, show 𝟙 (𝟙 c) = (0 : k) • 𝟙 (𝟙 c) by rw [zero_smul, h0], hsmul, zero_smul]
  have := hc.1
  obtain ⟨n, S, d, hS, ⟨hd⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject (𝟙 c)
  rcases n with - | n
  · exact absurd (((IsZero.iff_id_eq_zero d.pt).2 (by
      rw [← IsBilimit.total hd, Finset.univ_eq_empty, Finset.sum_empty])).of_iso e.symm)
      fun h => hne ((IsZero.iff_id_eq_zero _).1 h)
  obtain ⟨t, ht⟩ := hscal (e.inv ≫ d.π 0 ≫ d.ι 0 ≫ e.hom)
  have := hS 0
  have h00 : (d.ι 0 ≫ e.hom) ≫ (e.inv ≫ d.π 0) = 𝟙 (S 0) := by simp
  have hid0 : 𝟙 (S 0) ≠ 0 := fun h => Simple.not_isZero (S 0) ((IsZero.iff_id_eq_zero _).2 h)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    apply hid0
    have h := congrArg (fun x => (d.ι 0 ≫ e.hom) ≫ x ≫ (e.inv ≫ d.π 0)) ht
    simpa using h
  have htid : e.inv ≫ d.π 0 ≫ d.ι 0 ≫ e.hom = 𝟙 (𝟙 c) := by
    have h : (e.inv ≫ d.π 0 ≫ d.ι 0 ≫ e.hom) ≫ (e.inv ≫ d.π 0 ≫ d.ι 0 ≫ e.hom) =
        e.inv ≫ d.π 0 ≫ d.ι 0 ≫ e.hom := by simp
    rw [ht, Linear.smul_comp, Category.id_comp, smul_smul] at h
    have h' : (t - t * t) • 𝟙 (𝟙 c) = 0 := by rw [sub_smul, ← h, sub_self]
    rcases smul_eq_zero.1 h' with h' | h'
    · rw [ht]
      rw [sub_eq_zero] at h'
      have : t = 1 := (mul_eq_left₀ ht0).1 h'.symm
      rw [this, one_smul]
    · exact absurd h' hne
  exact Simple.of_iso ⟨e.inv ≫ d.π 0, d.ι 0 ≫ e.hom, by simpa using htid, h00⟩

end Splitting

namespace IsFiniteSemisimpleTwoCategory

variable (hB : IsFiniteSemisimpleTwoCategory B k)
include hB

/-- Finitely many objects are retracts of one object. -/
theorem exists_retract_family {n : ℕ} (s : Fin n → B) :
    ∃ a : B, ∀ i, ∃ (ι : s i ⟶ a) (ρ : a ⟶ s i), Nonempty (ι ≫ ρ ≅ 𝟙 (s i)) := by
  have := hB.hasFiniteDirectSums
  induction n with
  | zero =>
    obtain ⟨Z, -⟩ := HasFiniteDirectSums.exists_isZero (B := B)
    exact ⟨Z, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih fun i => s i.succ
    obtain ⟨D⟩ := HasFiniteDirectSums.nonempty_binaryDirectSum (s 0) a
    refine ⟨D.pt, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact ⟨D.ι₁, D.π₁, ⟨D.ιπ₁⟩⟩
    | succ i =>
      obtain ⟨ι, ρ, ⟨e⟩⟩ := ha i
      exact ⟨ι ≫ D.ι₂, D.π₂ ≫ ρ, ⟨α_ ι D.ι₂ (D.π₂ ≫ ρ) ≪≫
        whiskerLeftIso ι ((α_ D.ι₂ D.π₂ ρ).symm ≪≫ whiskerRightIso D.ιπ₂ ρ ≪≫ λ_ ρ) ≪≫ e⟩⟩

/-- One object has every simple object as a retract. -/
theorem exists_forall_simple_retract :
    ∃ a : B, ∀ s : B, Simple (𝟙 s) →
      ∃ (ι : s ⟶ a) (ρ : a ⟶ s), Nonempty (ι ≫ ρ ≅ 𝟙 s) := by
  have := hB.finite_equivalenceClasses
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin
    (Quot fun X Y : {X : B // Simple (𝟙 X)} => Nonempty (Bicategory.Equivalence X.1 Y.1))
  obtain ⟨a, ha⟩ := hB.exists_retract_family fun i => (e.symm i).out.1
  refine ⟨a, fun s hs => ?_⟩
  let P (X : {X : B // Simple (𝟙 X)}) : Prop :=
    ∃ (ι : X.1 ⟶ a) (ρ : a ⟶ X.1), Nonempty (ι ≫ ρ ≅ 𝟙 X.1)
  have key {X Y : B} (f : X ⟶ Y) (g : Y ⟶ X) (u : f ≫ g ≅ 𝟙 X) :
      (∃ (ι : Y ⟶ a) (ρ : a ⟶ Y), Nonempty (ι ≫ ρ ≅ 𝟙 Y)) →
        ∃ (ι : X ⟶ a) (ρ : a ⟶ X), Nonempty (ι ≫ ρ ≅ 𝟙 X) := by
    rintro ⟨ι, ρ, ⟨d⟩⟩
    exact ⟨f ≫ ι, ρ ≫ g, ⟨α_ f ι (ρ ≫ g) ≪≫
      whiskerLeftIso f ((α_ ι ρ g).symm ≪≫ whiskerRightIso d g ≪≫ λ_ g) ≪≫ u⟩⟩
  have hgen {X Y : {X : B // Simple (𝟙 X)}} (h : Relation.EqvGen
      (fun X Y : {X : B // Simple (𝟙 X)} => Nonempty (Bicategory.Equivalence X.1 Y.1)) X Y) :
      P X ↔ P Y := by
    induction h with
    | rel X Y h =>
      obtain ⟨d⟩ := h
      exact ⟨key d.inv d.hom d.counit, key d.hom d.inv d.unit.symm⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let q := Quot.mk (fun X Y : {X : B // Simple (𝟙 X)} =>
    Nonempty (Bicategory.Equivalence X.1 Y.1)) ⟨s, hs⟩
  have hq : P q.out := by
    have := ha (e q)
    rwa [Equiv.symm_apply_apply] at this
  exact (hgen (Quot.eqvGen_exact (Quot.out_eq q))).1 hq

/-- A simple summand of an identity 1-morphism factors through an object that has every simple
object as a retract. -/
theorem exists_factorization_of_simple [IsAlgClosed k] {a : B}
    (ha : ∀ s : B, Simple (𝟙 s) → ∃ (ι : s ⟶ a) (ρ : a ⟶ s), Nonempty (ι ≫ ρ ≅ 𝟙 s))
    {b : B} {p : b ⟶ b} [Simple p] {i : p ⟶ 𝟙 b} {q : 𝟙 b ⟶ p} (hiq : i ≫ q = 𝟙 p) :
    ∃ (r : b ⟶ a) (l : a ⟶ b), Nonempty (r ≫ l ≅ p) := by
  let _ := retractIdMonObj hiq
  obtain ⟨c, l, r, S, hS⟩ :=
    hB.separableMonadsSplit b p (isSeparableMonad_retractId hiq)
  have hp : ∀ f : p ⟶ p, ∃ t : k, f = t • 𝟙 p :=
    SemisimpleAbelian.exists_smul_id_of_division k
      (fun f => (eq_or_ne f 0).imp_right (hB.isFiniteSemisimple b b).isIso_of_ne_zero)
      ((hB.isFiniteSemisimple b b).2.1 p p)
  have hc : Simple (𝟙 c) := simple_id_of_splitting (section_ S.adj.counit) S.adj.counit
    (IsSplitEpi.id _) S.ψ (hB.isFiniteSemisimple c c) (Simple.not_isZero p) hp
  obtain ⟨ι, ρ, ⟨d⟩⟩ := ha c hc
  exact ⟨l ≫ ι, ρ ≫ r, ⟨α_ l ι (ρ ≫ r) ≪≫
    whiskerLeftIso l ((α_ ι ρ r).symm ≪≫ whiskerRightIso d r ≪≫ λ_ r) ≪≫ S.ψ⟩⟩

/-- One object of a finite semisimple 2-category has every object as a retract. -/
theorem exists_forall_retract [IsAlgClosed k] :
    ∃ a : B, ∀ b : B, ∃ (l : a ⟶ b) (r : b ⟶ a) (η : 𝟙 b ⟶ r ≫ l) (ε : r ≫ l ⟶ 𝟙 b),
      η ≫ ε = 𝟙 (𝟙 b) := by
  obtain ⟨a, ha⟩ := hB.exists_forall_simple_retract
  refine ⟨a, fun b => ?_⟩
  have := (hB.isFiniteSemisimple b b).1
  have := (hB.isFiniteSemisimple b a).1
  have := (hB.isFiniteSemisimple a b).1
  obtain ⟨n, S, d, hS, ⟨hd⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject (𝟙 b)
  have hfac (j : Fin n) : ∃ (r : b ⟶ a) (l : a ⟶ b), Nonempty (r ≫ l ≅ S j) :=
    haveI := hS j
    hB.exists_factorization_of_simple ha (i := d.ι j ≫ e.hom) (q := e.inv ≫ d.π j)
      (by simp)
  choose r l f using hfac
  let η (j : Fin n) : 𝟙 b ⟶ (⨁ r) ≫ ⨁ l :=
    e.inv ≫ d.π j ≫ (f j).some.inv ≫ biproduct.ι r j ▷ l j ≫ (⨁ r) ◁ biproduct.ι l j
  let ε (j : Fin n) : (⨁ r) ≫ ⨁ l ⟶ 𝟙 b :=
    (⨁ r) ◁ biproduct.π l j ≫ biproduct.π r j ▷ l j ≫ (f j).some.hom ≫ d.ι j ≫ e.hom
  refine ⟨⨁ l, ⨁ r, ∑ j, η j, ∑ j, ε j, ?_⟩
  rw [Preadditive.sum_comp]
  have hzero {x y z : B} (g : x ⟶ y) (h h' : y ⟶ z) : g ◁ (0 : h ⟶ h') = 0 := by
    have := LocallyLinear.whiskerLeft_smul g (0 : k) (0 : h ⟶ h')
    rwa [zero_smul, zero_smul] at this
  have hne {i j : Fin n} (hij : i ≠ j) : η i ≫ ε j = 0 := by
    simp only [η, ε, Category.assoc]
    rw [← whiskerLeft_comp_assoc, biproduct.ι_π_ne _ hij, hzero, zero_comp, comp_zero,
      comp_zero, comp_zero, comp_zero]
  have hself (j : Fin n) : η j ≫ ε j = e.inv ≫ (d.π j ≫ d.ι j) ≫ e.hom := by
    simp only [η, ε, Category.assoc]
    rw [← whiskerLeft_comp_assoc, biproduct.ι_π_self, whiskerLeft_id, Category.id_comp,
      ← comp_whiskerRight_assoc, biproduct.ι_π_self, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc]
  rw [Finset.sum_congr rfl fun j _ => show η j ≫ ∑ i, ε i = e.inv ≫ (d.π j ≫ d.ι j) ≫ e.hom by
    rw [Preadditive.comp_sum, Finset.sum_eq_single j (fun i _ h => hne h.symm)
      fun h => absurd (Finset.mem_univ j) h, hself]]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hd]
  simp

end IsFiniteSemisimpleTwoCategory

end CategoryTheory.Bicategory
