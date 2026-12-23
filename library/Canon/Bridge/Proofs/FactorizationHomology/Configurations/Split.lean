/-
Partitions of the planes into two parts.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Values
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The functors of partitions

An isomorphism of the functor of two planes with a tensor product and of the functor of no plane
with the unit give every subset its partitions.  They commute with substitution, and associate,
commute and absorb the empty part as soon as they do for three, two and one planes.

## Main definitions

* `PlanesProduct`: the two isomorphisms.
* `PlanesProduct.split`, `PlanesProduct.empty`, `PlanesProduct.single`.

## Main results

* `PlanesProduct.subst_split`, `PlanesProduct.subst_empty`.
* `PlanesProduct.split_assoc`, `PlanesProduct.split_comm`, `PlanesProduct.split_empty`.
-/

universe u v u' vE uE

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

/-- The map to two indices of a pair of subsets. -/
def twoPart {l : ℕ} (A B : Finset (Fin l)) (i : Fin l) : Option (Fin 2) :=
  if i ∈ A then some 0 else if i ∈ B then some 1 else none

theorem mem_twoPart {l : ℕ} {A B : Finset (Fin l)} (h : Disjoint A B) (j : Fin 2) (i : Fin l) :
    i ∈ (![A, B] j : Finset (Fin l)) ↔ twoPart A B i = some j := by
  have hd : i ∈ B → i ∉ A := fun hb ha => Finset.disjoint_left.1 h ha hb
  fin_cases j <;> by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all [twoPart]

theorem mem_union_twoPart {l : ℕ} {A B R : Finset (Fin l)} (e : A ∪ B = R) (i : Fin l) :
    i ∈ R ↔ ∃ j ∈ (Finset.univ : Finset (Fin 2)), twoPart A B i = some j := by
  subst e
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all [twoPart]

theorem twoPart_bind {l m : ℕ} (f : Fin l → Option (Fin m)) {A B : Finset (Fin m)}
    {A' B' : Finset (Fin l)} (hA : ∀ i, i ∈ A' ↔ ∃ j ∈ A, f i = some j)
    (hB : ∀ i, i ∈ B' ↔ ∃ j ∈ B, f i = some j) (i : Fin l) :
    twoPart A' B' i = (f i).bind (twoPart A B) := by
  rcases hf : f i with _ | j
  · simp [twoPart, hA, hB, hf]
  · by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [twoPart, hA, hB, hf, ha, hb]

theorem disjoint_of_preimage {l m : ℕ} {f : Fin l → Option (Fin m)} {A B : Finset (Fin m)}
    (h : Disjoint A B) {A' B' : Finset (Fin l)} (hA : ∀ i, i ∈ A' ↔ ∃ j ∈ A, f i = some j)
    (hB : ∀ i, i ∈ B' ↔ ∃ j ∈ B, f i = some j) : Disjoint A' B' :=
  Finset.disjoint_left.2 fun i hi hi' => by
    obtain ⟨j, hj, e⟩ := (hA i).1 hi
    obtain ⟨j', hj', e'⟩ := (hB i).1 hi'
    exact Finset.disjoint_left.1 h hj ((Option.some.inj (e.symm.trans e')) ▸ hj')

theorem union_eq_of_preimage {l m : ℕ} {f : Fin l → Option (Fin m)} {A B S : Finset (Fin m)}
    (e : A ∪ B = S) {A' B' R : Finset (Fin l)} (hA : ∀ i, i ∈ A' ↔ ∃ j ∈ A, f i = some j)
    (hB : ∀ i, i ∈ B' ↔ ∃ j ∈ B, f i = some j) (hR : ∀ i, i ∈ R ↔ ∃ j ∈ S, f i = some j) :
    A' ∪ B' = R := by
  subst e
  ext i
  rw [Finset.mem_union, hA, hB, hR]
  constructor
  · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
    exacts [⟨j, Finset.mem_union_left _ hj, e⟩, ⟨j, Finset.mem_union_right _ hj, e⟩]
  · rintro ⟨j, hj, e⟩
    rcases Finset.mem_union.1 hj with hj | hj
    exacts [.inl ⟨j, hj, e⟩, .inr ⟨j, hj, e⟩]

variable {hC : ContinuousComp (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))}
  {P : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) → Prop}
  {F : DiskFunctor.{v, u'} hC P} {hP : ∀ n, P (planes.{u} n)}
  {E : Type uE} [Category.{vE} E] [MonoidalCategory E]

/-- The tensor product of two variables. -/
abbrev tensorPair (E : Type uE) [Category.{vE} E] [MonoidalCategory E] : (Fin 2 → E) ⥤ E :=
  Functor.prod' (Pi.eval _ 0) (Pi.eval _ 1) ⋙ tensor E

set_option linter.checkUnivs false in
/-- Isomorphisms of the functor of two planes with the tensor product and of the functor of no
plane with the unit. -/
structure PlanesProduct (hF : PlanesLaws F hP) (u : F.obj (planesObj hP 1) ⥤ E)
    [u.IsEquivalence] where
  /-- Two planes. -/
  pair : hF.value u (Finset.univ : Finset (Fin 2)) ≅ tensorPair E
  /-- No plane. -/
  unit : hF.value u (∅ : Finset (Fin 0)) ≅ (Functor.const _).obj (𝟙_ E)

namespace PlanesProduct

variable {hF : PlanesLaws F hP} {u : F.obj (planesObj hP 1) ⥤ E} [u.IsEquivalence]
  (Q : PlanesProduct hF u) {l m : ℕ}

omit [MonoidalCategory E] in
variable (hF u) in
/-- One variable. -/
def single (i : Fin l) : hF.value u {i} ≅ Pi.eval (fun _ => E) i :=
  haveI := hF.isEquivalence_planesCoords u l
  descendIso (planesCoords u l) (NatIso.ofComponents
    (fun y => ((hF.valueIso u (projectHom i) {i} (marks_projectHom i)).symm.app y :
      (hF.value u {i}).obj ((planesCoords u l).obj y) ≅ u.obj ((planesMap F hP (projectHom i)).obj y)))
    fun g => (hF.valueIso u (projectHom i) {i} (marks_projectHom i)).inv.naturality g)

omit [MonoidalCategory E] in
theorem single_spec (i : Fin l) (z : F.obj (planesObj hP l)) :
    (hF.valueIso u (projectHom i) {i} (marks_projectHom i)).hom.app z ≫
      (single hF u i).hom.app ((planesCoords u l).obj z) = 𝟙 _ := by
  rw [single, descendIso_app]
  exact Iso.hom_inv_id_app _ _

omit [MonoidalCategory E] in
/-- A substitution into one plane is that plane's fibre. -/
@[reassoc]
theorem subst_single (f : Fin l → Option (Fin m)) (Rs : Fin m → Finset (Fin l))
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (j : Fin m)
    (hR : ∀ i, i ∈ Rs j ↔ ∃ j' ∈ ({j} : Finset (Fin m)), f i = some j') (x : Fin l → E) :
    (hF.subst u f Rs hRs {j} (Rs j) hR).hom.app x ≫
      (single hF u j).hom.app ((Functor.pi' fun j => hF.value u (Rs j)).obj x) = 𝟙 _ :=
  hF.subst_single u f Rs hRs j hR (single hF u j) (single_spec j) x

/-- A subset without members. -/
def empty (R : Finset (Fin l)) (hR : R = ∅) :
    hF.value u R ≅ (Functor.const _).obj (𝟙_ E) :=
  hF.subst u (fun _ => none) Fin.elim0 (fun j => j.elim0) (∅ : Finset (Fin 0)) R
    (fun i => by simp [hR]) ≪≫ Functor.isoWhiskerLeft _ Q.unit

theorem empty_app (R : Finset (Fin l)) (hR : R = ∅) (x : Fin l → E) :
    (Q.empty R hR).hom.app x =
      (hF.subst u (fun _ => none) Fin.elim0 (fun j => j.elim0) (∅ : Finset (Fin 0)) R
        (fun i => by simp [hR])).hom.app x ≫ Q.unit.hom.app _ :=
  rfl

/-- A partition into two parts. -/
def split (R A B : Finset (Fin l)) (h : Disjoint A B) (e : A ∪ B = R) :
    hF.value u R ≅ Functor.prod' (hF.value u A) (hF.value u B) ⋙ tensor E :=
  NatIso.ofComponents
    (fun x => (hF.subst u (twoPart A B) ![A, B] (mem_twoPart h) Finset.univ R
      (mem_union_twoPart e)).app x ≪≫ Q.pair.app _)
    (fun {x x'} g => by
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((hF.subst u (twoPart A B) ![A, B] (mem_twoPart h) Finset.univ R
          (mem_union_twoPart e)).hom.naturality g)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Q.pair.hom.naturality _))))).trans ?_
      exact (Category.assoc _ _ _).symm)

theorem split_app (R A B : Finset (Fin l)) (h : Disjoint A B) (e : A ∪ B = R) (x : Fin l → E) :
    (Q.split R A B h e).hom.app x =
      (hF.subst u (twoPart A B) ![A, B] (mem_twoPart h) Finset.univ R
        (mem_union_twoPart e)).hom.app x ≫ Q.pair.hom.app _ :=
  rfl

/-- Partitions commute with substitution. -/
theorem subst_split (f : Fin l → Option (Fin m)) (Rs : Fin m → Finset (Fin l))
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (S A B : Finset (Fin m)) (h : Disjoint A B)
    (e : A ∪ B = S) (R A' B' : Finset (Fin l)) (hR : ∀ i, i ∈ R ↔ ∃ j ∈ S, f i = some j)
    (hA : ∀ i, i ∈ A' ↔ ∃ j ∈ A, f i = some j) (hB : ∀ i, i ∈ B' ↔ ∃ j ∈ B, f i = some j)
    (x : Fin l → E) :
    (hF.subst u f Rs hRs S R hR).hom.app x ≫
        (Q.split S A B h e).hom.app ((Functor.pi' fun j => hF.value u (Rs j)).obj x) =
      (Q.split R A' B' (disjoint_of_preimage h hA hB)
          (union_eq_of_preimage e hA hB hR)).hom.app x ≫
        ((hF.subst u f Rs hRs A A' hA).hom.app x ⊗ₘ (hF.subst u f Rs hRs B B' hB).hom.app x) := by
  have hU : ∀ q i, i ∈ (![A', B'] q : Finset (Fin l)) ↔
      ∃ j ∈ (![A, B] q : Finset (Fin m)), f i = some j := fun q i => by
    fin_cases q
    exacts [hA i, hB i]
  have hh := twoPart_bind f hA hB
  have h' := disjoint_of_preimage h hA hB
  have e' := union_eq_of_preimage e hA hB hR
  have key := hF.subst_assoc u f (twoPart A B) (twoPart A' B') hh Rs hRs ![A, B] (mem_twoPart h)
    ![A', B'] (mem_twoPart h') Finset.univ S (mem_union_twoPart e) R hR (mem_union_twoPart e') hU x
  rw [split_app, split_app]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ((Q.pair.hom.naturality _).trans ?_)
  rfl

/-- The empty subset commutes with substitution. -/
theorem subst_empty (f : Fin l → Option (Fin m)) (Rs : Fin m → Finset (Fin l))
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (S : Finset (Fin m)) (hS : S = ∅)
    (R : Finset (Fin l)) (hR : ∀ i, i ∈ R ↔ ∃ j ∈ S, f i = some j) (hR0 : R = ∅)
    (x : Fin l → E) :
    (hF.subst u f Rs hRs S R hR).hom.app x ≫
        (Q.empty S hS).hom.app ((Functor.pi' fun j => hF.value u (Rs j)).obj x) =
      (Q.empty R hR0).hom.app x := by
  have key := hF.subst_assoc u f (fun _ => (none : Option (Fin 0))) (fun _ => none)
    (fun i => by cases f i <;> rfl) Rs hRs Fin.elim0 (fun j => j.elim0) Fin.elim0
    (fun j => j.elim0) ∅ S (fun j => by simp [hS]) R hR (fun i => by simp [hR0])
    (fun q => q.elim0) x
  rw [empty_app, empty_app]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Q.unit.hom.naturality _).trans (Category.comp_id _)

/-- A partition associates as soon as the one of three planes does. -/
theorem split_assoc
    (h₃ : ∀ y : Fin 3 → E,
      (Q.split Finset.univ {0, 1} {2} (by decide) (by decide)).hom.app y ≫
          ((Q.split {0, 1} {0} {1} (by decide) (by decide)).hom.app y ▷ _) ≫ (α_ _ _ _).hom =
        (Q.split Finset.univ {0} {1, 2} (by decide) (by decide)).hom.app y ≫
          (_ ◁ (Q.split {1, 2} {1} {2} (by decide) (by decide)).hom.app y))
    (R AB BC A B C : Finset (Fin l)) (h₁ : Disjoint AB C) (e₁ : AB ∪ C = R) (h₂ : Disjoint A B)
    (e₂ : A ∪ B = AB) (h₄ : Disjoint A BC) (e₄ : A ∪ BC = R) (h₅ : Disjoint B C)
    (e₅ : B ∪ C = BC) (x : Fin l → E) :
    (Q.split R AB C h₁ e₁).hom.app x ≫ ((Q.split AB A B h₂ e₂).hom.app x ▷ _) ≫
        (α_ ((hF.value u A).obj x) ((hF.value u B).obj x) ((hF.value u C).obj x)).hom =
      (Q.split R A BC h₄ e₄).hom.app x ≫ (_ ◁ (Q.split BC B C h₅ e₅).hom.app x) := by
  subst e₂ e₅
  subst e₁
  have hAC : Disjoint A C := h₁.mono_left Finset.subset_union_left
  let f : Fin l → Option (Fin 3) := fun i =>
    if i ∈ A then some 0 else if i ∈ B then some 1 else if i ∈ C then some 2 else none
  let Rs : Fin 3 → Finset (Fin l) := ![A, B, C]
  have hRs : ∀ j i, i ∈ Rs j ↔ f i = some j := fun j i => by
    have d₁ : i ∈ B → i ∉ A := fun hb ha => Finset.disjoint_left.1 h₂ ha hb
    have d₂ : i ∈ C → i ∉ A := fun hb ha => Finset.disjoint_left.1 hAC ha hb
    have d₃ : i ∈ C → i ∉ B := fun hb ha => Finset.disjoint_left.1 h₅ ha hb
    fin_cases j <;> by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> by_cases hc : i ∈ C <;>
      simp_all [f, Rs]
  have hpre : ∀ {T : Finset (Fin 3)} {X : Finset (Fin l)},
      (∀ i, i ∈ X ↔ ∃ j ∈ T, i ∈ Rs j) → ∀ i, i ∈ X ↔ ∃ j ∈ T, f i = some j :=
    fun {T X} hX i => (hX i).trans (exists_congr fun j => and_congr_right fun _ => hRs j i)
  have hu := hpre (T := Finset.univ) (X := A ∪ B ∪ C) (fun i => by simp [Rs, Fin.exists_fin_succ])
  have h0 := hpre (T := {0}) (X := A) (fun i => by simp [Rs])
  have h1 := hpre (T := {1}) (X := B) (fun i => by simp [Rs])
  have h2 := hpre (T := {2}) (X := C) (fun i => by simp [Rs])
  have h01 := hpre (T := {0, 1}) (X := A ∪ B) (fun i => by simp [Rs])
  have h12 := hpre (T := {1, 2}) (X := B ∪ C) (fun i => by simp [Rs])
  set y := (Functor.pi' fun j => hF.value u (Rs j)).obj x
  let σ : ∀ {T : Finset (Fin 3)} {X : Finset (Fin l)}, (∀ i, i ∈ X ↔ ∃ j ∈ T, f i = some j) →
      ((hF.value u X).obj x ⟶ (hF.value u T).obj y) :=
    fun hX => (hF.subst u f Rs hRs _ _ hX).hom.app x
  have eL := Q.subst_split f Rs hRs Finset.univ {0, 1} {2} (by decide) (by decide) _ (A ∪ B) C
    hu h01 h2 x
  have eL' := Q.subst_split f Rs hRs {0, 1} {0} {1} (by decide) (by decide) (A ∪ B) A B
    h01 h0 h1 x
  have eR := Q.subst_split f Rs hRs Finset.univ {0} {1, 2} (by decide) (by decide) _ A (B ∪ C)
    hu h0 h12 x
  have eR' := Q.subst_split f Rs hRs {1, 2} {1} {2} (by decide) (by decide) (B ∪ C) B C
    h12 h1 h2 x
  have key := congrArg (σ hu ≫ ·) (h₃ y)
  simp only [σ] at key
  rw [reassoc_of% eL, reassoc_of% eR] at key
  have key' := ((congrArg ((Q.split _ _ _ h₁ rfl).hom.app x ≫ ·)
      (tensorHom_comp_whiskerRight_assoc_aux eL'
        (r := (hF.subst u f Rs hRs {2} C h2).hom.app x))).symm.trans key).trans
    (congrArg ((Q.split _ _ _ h₄ e₄).hom.app x ≫ ·) (tensorHom_comp_whiskerLeft_aux eR'
      (r := (hF.subst u f Rs hRs {0} A h0).hom.app x)))
  exact (cancel_mono ((hF.subst u f Rs hRs {0} A h0).hom.app x ⊗ₘ
    ((hF.subst u f Rs hRs {1} B h1).hom.app x ⊗ₘ (hF.subst u f Rs hRs {2} C h2).hom.app x))).1
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
      (key'.trans (Category.assoc _ _ _).symm))
where
  tensorHom_comp_whiskerRight_assoc_aux {a b c a' b' c' a'' b'' : E} {s : a ⟶ a'} {t : a' ⟶ a'' ⊗ b''}
      {p : a ⟶ b ⊗ c} {g : b ⟶ a''} {g' : c ⟶ b''} (w : s ≫ t = p ≫ (g ⊗ₘ g')) {r : b' ⟶ c'}
      : (s ⊗ₘ r) ≫ (t ▷ c') ≫ (α_ a'' b'' c').hom =
        (p ▷ b') ≫ (α_ b c b').hom ≫ (g ⊗ₘ (g' ⊗ₘ r)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, w, Category.comp_id,
      ← associator_naturality, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  tensorHom_comp_whiskerLeft_aux {a b c a' b' c' a'' b'' : E} {s : a ⟶ a'} {t : a' ⟶ a'' ⊗ b''}
      {p : a ⟶ b ⊗ c} {g : b ⟶ a''} {g' : c ⟶ b''} (w : s ≫ t = p ≫ (g ⊗ₘ g')) {r : b' ⟶ c'}
      : (r ⊗ₘ s) ≫ (c' ◁ t) = (b' ◁ p) ≫ (r ⊗ₘ (g ⊗ₘ g')) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, w, Category.comp_id, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]

/-- A partition commutes as soon as the one of two planes does. -/
theorem split_comm [BraidedCategory E]
    (h₂ : ∀ y : Fin 2 → E,
      (Q.split Finset.univ {0} {1} (by decide) (by decide)).hom.app y ≫ (β_ _ _).hom =
        (Q.split Finset.univ {1} {0} (by decide) (by decide)).hom.app y)
    (R A B : Finset (Fin l)) (h : Disjoint A B) (e : A ∪ B = R) (h' : Disjoint B A)
    (e' : B ∪ A = R) (x : Fin l → E) :
    (Q.split R A B h e).hom.app x ≫ (β_ ((hF.value u A).obj x) ((hF.value u B).obj x)).hom =
      (Q.split R B A h' e').hom.app x := by
  subst e
  have hpre : ∀ {T : Finset (Fin 2)} {X : Finset (Fin l)},
      (∀ i, i ∈ X ↔ ∃ j ∈ T, i ∈ (![A, B] j : Finset (Fin l))) →
        ∀ i, i ∈ X ↔ ∃ j ∈ T, twoPart A B i = some j :=
    fun {T X} hX i => (hX i).trans (exists_congr fun j => and_congr_right fun _ => mem_twoPart h j i)
  have hu := hpre (T := Finset.univ) (X := A ∪ B) (fun i => by simp [Fin.exists_fin_succ])
  have h0 := hpre (T := {0}) (X := A) (fun i => by simp)
  have h1 := hpre (T := {1}) (X := B) (fun i => by simp)
  set y := (Functor.pi' fun j => hF.value u (![A, B] j : Finset (Fin l))).obj x
  have eL := Q.subst_split (twoPart A B) ![A, B] (mem_twoPart h) Finset.univ {0} {1} (by decide)
    (by decide) _ A B hu h0 h1 x
  have eR := Q.subst_split (twoPart A B) ![A, B] (mem_twoPart h) Finset.univ {1} {0} (by decide)
    (by decide) _ B A hu h1 h0 x
  have key := congrArg
    ((hF.subst u (twoPart A B) ![A, B] (mem_twoPart h) Finset.univ _ hu).hom.app x ≫ ·) (h₂ y)
  rw [reassoc_of% eL, eR] at key
  exact (cancel_mono ((hF.subst u (twoPart A B) ![A, B] (mem_twoPart h) {1} B h1).hom.app x ⊗ₘ
    (hF.subst u (twoPart A B) ![A, B] (mem_twoPart h) {0} A h0).hom.app x)).1
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (BraidedCategory.braiding_naturality _ _).symm).trans key))

/-- A partition absorbs the empty part as soon as the one of one plane does. -/
theorem split_empty
    (h₁ : ∀ y : Fin 1 → E,
      (Q.split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫ (_ ◁ (Q.empty ∅ rfl).hom.app y) ≫
        (ρ_ _).hom = 𝟙 _)
    (R E₀ : Finset (Fin l)) (hE : E₀ = ∅) (h : Disjoint R E₀) (e : R ∪ E₀ = R) (x : Fin l → E) :
    (Q.split R R E₀ h e).hom.app x ≫ ((hF.value u R).obj x ◁ (Q.empty E₀ hE).hom.app x) ≫
      (ρ_ ((hF.value u R).obj x)).hom = 𝟙 _ := by
  let f : Fin l → Option (Fin 1) := fun i => if i ∈ R then some 0 else none
  let Rs : Fin 1 → Finset (Fin l) := fun _ => R
  have hRs : ∀ j i, i ∈ Rs j ↔ f i = some j := fun j i => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    by_cases hi : i ∈ R <;> simp [Rs, f, hi]
  have h0 : ∀ i, i ∈ R ↔ ∃ j ∈ ({0} : Finset (Fin 1)), f i = some j := fun i => by
    simpa [Rs] using hRs 0 i
  have hn : ∀ i, i ∈ E₀ ↔ ∃ j ∈ (∅ : Finset (Fin 1)), f i = some j := fun i => by simp [hE]
  have eL := Q.subst_split f Rs hRs {0} {0} ∅ (by decide) (by decide) R R E₀ h0 h0 hn x
  have eE := Q.subst_empty f Rs hRs ∅ rfl E₀ hn hE x
  have key := congrArg ((hF.subst u f Rs hRs {0} R h0).hom.app x ≫ ·)
    (h₁ ((Functor.pi' fun j => hF.value u (Rs j)).obj x))
  rw [reassoc_of% eL] at key
  exact (cancel_mono ((hF.subst u f Rs hRs {0} R h0).hom.app x)).1
    (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_comp_unit_aux eE
      (s := (hF.subst u f Rs hRs {0} R h0).hom.app x)).symm).trans key)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
where
  tensorHom_comp_unit_aux {a a' c c' : E} {s : a ⟶ a'} {t : c ⟶ c'} {r : c' ⟶ 𝟙_ E}
      {r' : c ⟶ 𝟙_ E} (w : t ≫ r = r') :
      (s ⊗ₘ t) ≫ (a' ◁ r) ≫ (ρ_ a').hom = ((a ◁ r') ≫ (ρ_ a).hom) ≫ s := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, w, Category.comp_id, tensorHom_def',
      Category.assoc, rightUnitor_naturality, Category.assoc]

end PlanesProduct

end FactorizationHomology.Bridge

end
