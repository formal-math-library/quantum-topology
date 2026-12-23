import Canon.Lemmas.DerivedGeometry.SymmetricPowers.Shapes
import Canon.Lemmas.InfinityCat.SectionKan.Steps
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The tensor powers as a retract of a free diagram

Over a field of characteristic zero the cocone of the tensor powers of `k ⊕ kι` to the polynomials
is a retract of the cocone induced from the sets of full words: a partial word goes to the average
of the ways to write it as an injection and a full word.

## Main definitions and results

* `DerivedGeometry.SymmetricPowers.freeDiagram`, `DerivedGeometry.SymmetricPowers.freeCocone`
* `DerivedGeometry.SymmetricPowers.exists_retract`
-/

universe u

open CategoryTheory InfinityCat InfinityCat.SectionKan

noncomputable section

namespace DerivedGeometry.SymmetricPowers

/-- The stage of the identities of the shapes. -/
abbrev ShapeStage : Type (u + 1) :=
  Stage (fun _ : Shapes.{u} => True) (identities Shapes.{u})

/-- The shapes at time `1`. -/
abbrev top : Shapes.{u} ⥤ ShapeStage.{u} := Stage.top _ _

/-- The shape with `n` points at time `0`. -/
abbrev bot (n : ℕ) : ShapeStage.{u} := ⟨shape n, 0, fun _ => trivial⟩

variable (k : Type u) [Field k] (ι : Type u)

/-- Two relabellings, at a basis element. -/
theorem lmapDomain_lmapDomain_single {α β γ : Type u} (g : β → γ) (f : α → β) (p : α) (t : k) :
    (Finsupp.lmapDomain k k g ∘ₗ Finsupp.lmapDomain k k f) (Finsupp.single p t) =
      Finsupp.single (g (f p)) t := by
  simp

/-- A relabelling and a combination, at a basis element. -/
theorem linearCombination_lmapDomain_single {α β M : Type u} [AddCommGroup M] [Module k M]
    (F : β → M) (f : α → β) (p : α) (t : k) :
    (Finsupp.linearCombination k F ∘ₗ Finsupp.lmapDomain k k f) (Finsupp.single p t) =
      t • F (f p) := by
  simp

/-- A combination and a linear map, at a basis element. -/
theorem comp_linearCombination_single {α M N : Type u} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (L : M →ₗ[k] N) (F : α → M) (p : α) (t : k) :
    (L ∘ₗ Finsupp.linearCombination k F) (Finsupp.single p t) = t • L (F p) := by
  simp

/-- The basis of the free diagram at an object of the stage. -/
abbrev Gen (w : ShapeStage.{u}) : Type u :=
  Σ n : ℕ, (bot.{u} n ⟶ w) × (Fin n → ι)

/-- Moving a basis element along an arrow. -/
abbrev genMap {w w' : ShapeStage.{u}} (h : w ⟶ w') (p : Gen ι w) : Gen ι w' :=
  ⟨p.1, p.2.1 ≫ h, p.2.2⟩

/-- The diagram free on the full words. -/
def freeDiagram : ShapeStage.{u} ⥤ ModuleCat.{u} k where
  obj w := ModuleCat.of k (Gen ι w →₀ k)
  map h := ModuleCat.ofHom (Finsupp.lmapDomain k k (genMap ι h))
  map_id w := ModuleCat.hom_ext (Finsupp.lhom_ext fun p t => by simp [genMap])
  map_comp h h' := ModuleCat.hom_ext (Finsupp.lhom_ext fun p t => by simp [genMap])

/-- The full words. -/
abbrev freeSum : ModuleCat.{u} k :=
  ModuleCat.of k ((Σ n : ℕ, Fin n → ι) →₀ k)

/-- The cocone forgetting the arrow. -/
def freeCocone : freeDiagram k ι ⟶ (Functor.const _).obj (freeSum k ι) where
  app w := ModuleCat.ofHom (Finsupp.lmapDomain k k fun p => ⟨p.1, p.2.2⟩)
  naturality w w' h := ModuleCat.hom_ext (Finsupp.lhom_ext fun p t => by
    simp [freeDiagram, genMap])

/-- The value of an element of the free diagram at a shape. -/
def freeToTensor : top ⋙ freeDiagram k ι ⟶ tensorDiagram ι k where
  app b := ModuleCat.ofHom (Finsupp.lmapDomain k k fun p : Gen ι (top.obj b) =>
    push (emb (show shape p.1 ⟶ b from p.2.1.1)) fun i => some (p.2.2 i))
  naturality b b' h := ModuleCat.hom_ext (Finsupp.lhom_ext fun p t => by
    have e : emb (show shape p.1 ⟶ b' from p.2.1.1 ≫ h) =
        (emb (show shape p.1 ⟶ b from p.2.1.1)).trans (emb h) :=
      Function.Embedding.ext fun i => emb_comp _ h i
    refine (lmapDomain_lmapDomain_single k _ _ p t).trans (Eq.trans ?_
      (lmapDomain_lmapDomain_single k _ _ p t).symm)
    exact congrArg (fun v => Finsupp.single v t) ((congrArg (push · _) e).trans (push_trans _ _ _)))

/-- The product of a full word. -/
def freeToPolynomial : freeSum k ι ⟶ ModuleCat.of k (MvPolynomial ι k) :=
  ModuleCat.ofHom (Finsupp.linearCombination k fun q : Σ n : ℕ, Fin n → ι =>
    MvPolynomial.monomial (content fun i => some (q.2 i)) (1 : k))

theorem freeToTensor_comp_tensorCocone :
    freeToTensor k ι ≫ tensorCocone ι k =
      (Functor.whiskerLeft top (freeCocone k ι) :
        top ⋙ freeDiagram k ι ⟶ (Functor.const _).obj (freeSum k ι)) ≫
          (Functor.const _).map (freeToPolynomial k ι) := by
  ext b : 2
  refine ModuleCat.hom_ext (Finsupp.lhom_ext fun p t => ?_)
  refine (linearCombination_lmapDomain_single k _ _ p t).trans (Eq.trans ?_
    (linearCombination_lmapDomain_single k _ _ p t).symm)
  exact congrArg (fun c => t • MvPolynomial.monomial c (1 : k)) (content_push _ _)

variable {ι}

/-- The ways to write a partial word as an injection and a full word. -/
def Lifts {m : ℕ} (v : Fin m → Option ι) : Type :=
  {p : Σ n : Fin (m + 1), Fin n ↪ Fin m // ∀ j, v j ≠ none ↔ j ∈ Set.range p.2}

/-- The full word of a lift. -/
def Lifts.word {m : ℕ} {v : Fin m → Option ι} (p : Lifts v) (i : Fin p.1.1) : ι :=
  (v (p.1.2 i)).get (Option.ne_none_iff_isSome.1 ((p.2 _).2 ⟨i, rfl⟩))

theorem Lifts.some_word {m : ℕ} {v : Fin m → Option ι} (p : Lifts v) (i : Fin p.1.1) :
    some (p.word i) = v (p.1.2 i) :=
  Option.some_get _

/-- A lift gives back its partial word. -/
theorem Lifts.push_word {m : ℕ} {v : Fin m → Option ι} (p : Lifts v) :
    push p.1.2 (fun i => some (p.word i)) = v := by
  funext j
  by_cases h : j ∈ Set.range p.1.2
  · obtain ⟨i, rfl⟩ := h
    rw [push_apply, p.some_word]
  · rw [push_eq_none _ _ h]
    by_contra hne
    exact h ((p.2 j).1 (Ne.symm hne))

instance {m : ℕ} (v : Fin m → Option ι) : Fintype (Lifts v) :=
  @Fintype.ofFinite _ (inferInstanceAs (Finite {p : Σ n : Fin (m + 1), Fin n ↪ Fin m //
    ∀ j, v j ≠ none ↔ j ∈ Set.range p.2}))

instance {m : ℕ} (v : Fin m → Option ι) : Nonempty (Lifts v) := by
  let e := (Fintype.equivFin {j // v j ≠ none}).symm
  refine ⟨⟨⟨⟨Fintype.card {j // v j ≠ none}, Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m))⟩,
      e.toEmbedding.trans (Function.Embedding.subtype _)⟩, fun j => ⟨fun h => ?_, ?_⟩⟩⟩
  · exact ⟨e.symm ⟨j, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨j, h⟩)⟩
  · rintro ⟨i, rfl⟩
    exact (e i).2

/-- Pushing forward a lift. -/
def Lifts.push {m m' : ℕ} {v : Fin m → Option ι} (e : Fin m ↪ Fin m') (p : Lifts v) :
    Lifts (SymmetricPowers.push e v) :=
  ⟨⟨⟨p.1.1, Nat.lt_succ_of_le ((Nat.le_of_lt_succ p.1.1.2).trans
    ((by simpa using Fintype.card_le_of_injective _ e.injective)))⟩, p.1.2.trans e⟩, fun j => by
    constructor
    · intro h
      by_cases hj : j ∈ Set.range e
      · obtain ⟨x, rfl⟩ := hj
        rw [push_apply] at h
        obtain ⟨i, hi⟩ := (p.2 x).1 h
        exact ⟨i, congrArg e hi⟩
      · exact absurd (push_eq_none _ _ hj) h
    · rintro ⟨i, rfl⟩
      change SymmetricPowers.push e v (e (p.1.2 i)) ≠ none
      rw [push_apply]
      exact (p.2 _).2 ⟨i, rfl⟩⟩

theorem Lifts.word_push {m m' : ℕ} {v : Fin m → Option ι} (e : Fin m ↪ Fin m') (p : Lifts v)
    (i : Fin p.1.1) : (p.push e).word i = p.word i :=
  Option.some_injective _ (((p.push e).some_word i).trans
    ((push_apply e v (p.1.2 i)).trans (p.some_word i).symm))

theorem Lifts.bijective_push {m m' : ℕ} {v : Fin m → Option ι} (e : Fin m ↪ Fin m') :
    Function.Bijective (Lifts.push (v := v) e) := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · obtain ⟨⟨⟨n, hn⟩, f⟩, hf⟩ := p
    obtain ⟨⟨⟨n', hn'⟩, f'⟩, hf'⟩ := q
    have hn : n = n' := congrArg (fun r : Lifts (SymmetricPowers.push e v) => (r.1.1 : ℕ)) h
    subst hn
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    have h' := eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2
    exact Function.Embedding.ext fun i => e.injective (DFunLike.congr_fun h' i)
  · obtain ⟨⟨⟨n, hn⟩, f⟩, hf⟩ := q
    have hr : ∀ i, ∃ x, e x = f i := fun i => by
      by_contra hne
      exact (hf (f i)).2 ⟨i, rfl⟩ (push_eq_none _ _ hne)
    choose g hg using hr
    have ginj : Function.Injective g := fun i i' hi =>
      f.injective ((hg i).symm.trans ((congrArg e hi).trans (hg i')))
    refine ⟨⟨⟨⟨n, Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_injective g ginj)⟩, ⟨g, ginj⟩⟩, fun x => ?_⟩,
      Subtype.ext (Sigma.ext rfl (heq_of_eq (Function.Embedding.ext hg)))⟩
    refine ((iff_of_eq (congrArg (· ≠ none) (push_apply e v x).symm)).trans (hf (e x))).trans ?_
    exact ⟨fun ⟨i, hi⟩ => ⟨i, e.injective ((hg i).trans hi)⟩,
      fun ⟨i, hi⟩ => ⟨i, (hg i).symm.trans (congrArg e hi)⟩⟩

/-- The basis element of a lift. -/
def Lifts.gen {b : Shapes.{u}} {v : Fin (size b) → Option ι} (p : Lifts v) :
    Gen ι (top.obj b) :=
  ⟨p.1.1, ⟨homOfEmb (a := shape p.1.1) p.1.2, Fin.zero_le _,
    fun h => absurd (show (1 : Fin 2) = 0 from h) (by decide)⟩, p.word⟩

theorem Lifts.gen_push {b b' : Shapes.{u}} (g : b ⟶ b') {v : Fin (size b) → Option ι}
    (p : Lifts v) : (p.push (emb g)).gen = genMap ι (top.map g) p.gen := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (hom_ext_emb fun i => ?_))
    (funext fun i => p.word_push (emb g) i)))
  exact (emb_comp (homOfEmb (a := shape p.1.1) p.1.2) g i).symm

variable (ι)

/-- A partial word goes to the average of its lifts. -/
def averageValue {b : Shapes.{u}} (v : Fin (size b) → Option ι) : Gen ι (top.obj b) →₀ k :=
  (Fintype.card (Lifts v) : k)⁻¹ • ∑ p : Lifts v, Finsupp.single p.gen 1

theorem mapDomain_averageValue {b b' : Shapes.{u}} (g : b ⟶ b')
    (v : Fin (size b) → Option ι) :
    Finsupp.mapDomain (genMap ι (top.map g)) (averageValue k ι v) =
      averageValue k ι (push (emb g) v) := by
  let E := Equiv.ofBijective _ (Lifts.bijective_push (v := v) (emb g))
  unfold averageValue
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum, ← Fintype.card_congr E,
    ← Equiv.sum_comp E]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.mapDomain_single]
  exact congrArg (Finsupp.single · 1) (p.gen_push g).symm

/-- The averaging transformation. -/
def average : tensorDiagram ι k ⟶ top ⋙ freeDiagram k ι where
  app b := ModuleCat.ofHom (Finsupp.linearCombination k (averageValue k ι (b := b)))
  naturality b b' g := ModuleCat.hom_ext (Finsupp.lhom_ext fun v t => by
    refine (linearCombination_lmapDomain_single k _ _ v t).trans (Eq.trans ?_
      (comp_linearCombination_single k (Finsupp.lmapDomain k k (genMap ι (top.map g))) _ v t).symm)
    exact congrArg (t • ·) (mapDomain_averageValue k ι g v).symm)

variable [CharZero k]

theorem average_comp_freeToTensor : average k ι ≫ freeToTensor k ι = 𝟙 _ := by
  ext b : 2
  refine ModuleCat.hom_ext (Finsupp.lhom_ext fun v t => ?_)
  have hv : Finsupp.mapDomain (fun p : Gen ι (top.obj b) =>
      push (emb (show shape p.1 ⟶ b from p.2.1.1)) fun i => some (p.2.2 i))
      (averageValue k ι v) = Finsupp.single v 1 := by
    unfold averageValue
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    have e : ∀ p : Lifts v, Finsupp.mapDomain (fun p : Gen ι (top.obj b) =>
        push (emb (show shape p.1 ⟶ b from p.2.1.1)) fun i => some (p.2.2 i))
        (Finsupp.single p.gen (1 : k)) = Finsupp.single v 1 := fun p => by
      rw [Finsupp.mapDomain_single]
      exact congrArg (Finsupp.single · 1) (p.push_word)
    rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀, one_smul]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (comp_linearCombination_single k (Finsupp.lmapDomain k k _) _ v t).trans
    ((congrArg (t • ·) hv).trans (by simp; rfl))

/-- The full words of a partial word, averaged. -/
def averageWord {b : Shapes.{u}} (v : Fin (size b) → Option ι) :
    (Σ n : ℕ, Fin n → ι) →₀ k :=
  Finsupp.mapDomain (fun p : Gen ι (top.obj b) => ⟨p.1, p.2.2⟩) (averageValue k ι v)

omit [CharZero k] in
theorem averageWord_push {b b' : Shapes.{u}} (g : b ⟶ b') (v : Fin (size b) → Option ι) :
    averageWord k ι (b := b') (push (emb g) v) = averageWord k ι v := by
  unfold averageWord
  rw [← mapDomain_averageValue k ι g v, ← Finsupp.mapDomain_comp]
  rfl

omit [CharZero k] in
/-- Partial words with the same content have the same average. -/
theorem averageWord_eq_of_content {b b' : Shapes.{u}} (v : Fin (size b) → Option ι)
    (v' : Fin (size b') → Option ι) (h : content v = content v') :
    averageWord k ι v = averageWord k ι v' := by
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty (Lifts v))
  obtain ⟨q⟩ := (inferInstance : Nonempty (Lifts v'))
  have hv : averageWord k ι v = averageWord k ι (b := shape.{u} p.1.1) fun i => some (p.word i) := by
    refine Eq.trans ?_ (averageWord_push k ι (homOfEmb (a := shape p.1.1) p.1.2) _)
    exact congrArg (averageWord k ι) p.push_word.symm
  have hv' : averageWord k ι v' =
      averageWord k ι (b := shape.{u} q.1.1) fun i => some (q.word i) := by
    refine Eq.trans ?_ (averageWord_push k ι (homOfEmb (a := shape q.1.1) q.1.2) _)
    exact congrArg (averageWord k ι) q.push_word.symm
  have hc : content (fun i => some (p.word i)) = content fun i => some (q.word i) := by
    rw [← content_push p.1.2, p.push_word, h, ← content_push q.1.2, q.push_word]
  have hcard : ∀ x, Fintype.card {i // p.word i = x} = Fintype.card {i // q.word i = x} := by
    intro x
    have key : ∀ {n : ℕ} (w : Fin n → ι),
        content (fun i => some (w i)) x = Fintype.card {i // w i = x} := fun w => by
      simp [content, Finsupp.single_apply, Fintype.card_subtype]
    rw [← key, ← key, hc]
  let σ := Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (hcard x)
  rw [hv, hv']
  refine (averageWord_push k ι (b' := shape.{u} q.1.1)
    (homOfEmb (a := shape p.1.1) (b := shape q.1.1) σ.toEmbedding) _).symm.trans
      (congrArg (averageWord k ι) (funext fun j => ?_))
  obtain ⟨i, rfl⟩ := σ.surjective j
  refine (push_apply (emb (homOfEmb (a := shape p.1.1) (b := shape q.1.1) σ.toEmbedding)) _ i).trans
    (congrArg some ?_)
  exact (Equiv.ofFiberEquiv_map _ i).symm

omit [CharZero k] in
/-- Every exponent is the content of a full word. -/
theorem exists_content_eq (d : ι →₀ ℕ) :
    ∃ (b : Shapes.{u}) (v : Fin (size b) → Option ι), content v = d := by
  classical
  let e := Fintype.equivFin (Σ x : d.support, Fin (d x))
  refine ⟨shape (Fintype.card (Σ x : d.support, Fin (d x))),
    fun i => some ((e.symm i).1 : ι), ?_⟩
  unfold content
  refine (Equiv.sum_comp e.symm fun q => Finsupp.single (q.1 : ι) (1 : ℕ)).trans ?_
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  rw [Finset.sum_coe_sort d.support fun x => Finsupp.single x (d x)]
  exact Finsupp.sum_single d

/-- **The cocone of tensor powers is a retract of the free one.** -/
theorem exists_retract : ∃ (i : tensorDiagram ι k ⟶ top ⋙ freeDiagram k ι)
    (s : ModuleCat.of k (MvPolynomial ι k) ⟶ freeSum k ι),
    i ≫ freeToTensor k ι = 𝟙 _ ∧ s ≫ freeToPolynomial k ι = 𝟙 _ ∧
      i ≫ (Functor.whiskerLeft top (freeCocone k ι) :
        top ⋙ freeDiagram k ι ⟶ (Functor.const _).obj (freeSum k ι)) =
          tensorCocone ι k ≫ (Functor.const _).map s := by
  choose bd vd hd using exists_content_eq ι
  let s : MvPolynomial ι k →ₗ[k] ((Σ n : ℕ, Fin n → ι) →₀ k) :=
    (MvPolynomial.basisMonomials ι k).constr k fun d => averageWord k ι (vd d)
  have hs : ∀ {b : Shapes.{u}} (v : Fin (size b) → Option ι),
      s (MvPolynomial.monomial (content v) 1) = averageWord k ι v := fun v => by
    refine ((MvPolynomial.basisMonomials ι k).constr_basis k _ (content v)).trans ?_
    exact averageWord_eq_of_content k ι _ v (hd _)
  refine ⟨average k ι, ModuleCat.ofHom s, average_comp_freeToTensor k ι, ?_, ?_⟩
  · refine ModuleCat.hom_ext ((MvPolynomial.basisMonomials ι k).ext fun d => ?_)
    have h1 := congr_arg (fun φ => ModuleCat.Hom.hom (φ.app (bd d)) (Finsupp.single (vd d) 1))
      (congrArg (· ≫ tensorCocone ι k) (average_comp_freeToTensor k ι))
    simp only [Category.assoc, freeToTensor_comp_tensorCocone] at h1
    have h2 : ModuleCat.Hom.hom (freeToPolynomial k ι) (averageWord k ι (vd d)) =
        MvPolynomial.monomial (content (vd d)) 1 := by
      have l1 : Finsupp.linearCombination k (averageValue k ι (b := bd d))
          (Finsupp.single (vd d) 1) = averageValue k ι (vd d) := by simp
      have l2 : Finsupp.linearCombination k (fun v : Fin (size (bd d)) → Option ι =>
          MvPolynomial.monomial (content v) (1 : k)) (Finsupp.single (vd d) 1) =
            MvPolynomial.monomial (content (vd d)) (1 : k) := by simp
      exact (congrArg (fun x => ModuleCat.Hom.hom (freeToPolynomial k ι)
        (Finsupp.mapDomain (fun p : Gen ι (top.obj (bd d)) => ⟨p.1, p.2.2⟩) x)) l1).symm.trans
          ((show _ = _ from h1).trans l2)
    rw [hd] at h2
    have h3 := hs (vd d)
    rw [hd] at h3
    simpa [MvPolynomial.coe_basisMonomials, h3] using h2
  · ext b : 2
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun v t => ?_)
    refine (comp_linearCombination_single k (Finsupp.lmapDomain k k _) _ v t).trans (Eq.trans ?_
      (comp_linearCombination_single k s _ v t).symm)
    exact congrArg (t • ·) (hs v).symm

end DerivedGeometry.SymmetricPowers
