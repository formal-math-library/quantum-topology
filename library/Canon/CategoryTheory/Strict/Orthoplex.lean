import Canon.CategoryTheory.Strict.Antijoin
import Mathlib.Algebra.Order.Monoid.Submonoid
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic.Abel

open CategoryTheory

namespace AugmentedDirectedComplex

variable (A : AugmentedDirectedComplex)

/-- The groups of `A◇̄`: `A_0 ⊕ ℤu ⊕ ℤv` in degree 0 and `A_{k+1} ⊕ A_k ⊕ A_k` in degree `k + 1`
(the cells `a`, the anticones `u ⋆̄ c` and the cones `c ⋆ v`).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def biconeX : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of (A.complex.X 0 × ℤ × ℤ)
  | k + 1 => AddCommGrpCat.of (A.complex.X (k + 1) × A.complex.X k × A.complex.X k)

/-- The differential of `A◇̄`: `∂(a, l, r) = (∂a + l - r, -ε(l), ε(r))` from degree 1 and
`∂(a, l, r) = (∂a + (-1)^(k+1) l + (-1)^k r, ∂l, ∂r)` from degree `k + 2`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def biconeD : ∀ n, biconeX A (n + 1) ⟶ biconeX A n
  | 0 => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
      (fun x : A.complex.X 1 × A.complex.X 0 × A.complex.X 0 =>
        ((A.complex.d 1 0).hom x.1 + x.2.1 - x.2.2, -A.augmentation.hom x.2.1,
          A.augmentation.hom x.2.2)) fun _ _ => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
  | k + 1 => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
      (fun x : A.complex.X (k + 2) × A.complex.X (k + 1) × A.complex.X (k + 1) =>
        ((A.complex.d (k + 2) (k + 1)).hom x.1 + (-1 : ℤ) ^ (k + 1) • x.2.1 + (-1 : ℤ) ^ k • x.2.2,
          (A.complex.d (k + 1) k).hom x.2.1, (A.complex.d (k + 1) k).hom x.2.2))
      fun _ _ => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
        abel

/-- The *antioriented bicone* `A◇̄ = (D⁰ ⋆̄ A) ⊔_A (A ⋆ D⁰)`: groups `biconeX`, differential
`biconeD`, `ε(a, p, q) = ε(a) + p + q`, `B_0 × ℕ × ℕ` and `B_{k+1} × B_k × B_k`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def antiorientedBicone : AugmentedDirectedComplex where
  complex := ChainComplex.of (biconeX A) (biconeD A) fun n => by
    have dd : ∀ i j k (x : A.complex.X i), (A.complex.d j k).hom ((A.complex.d i j).hom x) = 0 :=
      fun i j k x => congrArg (fun f => f.hom x) (A.complex.d_comp_d i j k)
    have hε : ∀ x, A.augmentation.hom ((A.complex.d 1 0).hom x) = 0 :=
      fun x => congrArg (fun f => f.hom x) A.d_comp_augmentation
    rcases n with _ | k
    · refine AddCommGrpCat.ext fun (x : A.complex.X 2 × A.complex.X 1 × A.complex.X 1) => ?_
      obtain ⟨a, l, r⟩ := x
      show (((A.complex.d 1 0).hom ((A.complex.d 2 1).hom a + (-1 : ℤ) ^ (0 + 1) • l +
          (-1 : ℤ) ^ 0 • r) + (A.complex.d 1 0).hom l - (A.complex.d 1 0).hom r,
          -A.augmentation.hom ((A.complex.d 1 0).hom l),
          A.augmentation.hom ((A.complex.d 1 0).hom r)) : A.complex.X 0 × ℤ × ℤ) = 0
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [map_add, map_neg, dd, pow_succ, pow_zero, one_mul, neg_smul, one_smul,
          zero_add, Prod.fst_zero]
        abel
      · simp only [hε, neg_zero, Prod.snd_zero, Prod.fst_zero]
      · simp only [hε, Prod.snd_zero]
    · refine AddCommGrpCat.ext
        fun (x : A.complex.X (k + 3) × A.complex.X (k + 2) × A.complex.X (k + 2)) => ?_
      obtain ⟨a, l, r⟩ := x
      show (((A.complex.d (k + 2) (k + 1)).hom ((A.complex.d (k + 3) (k + 2)).hom a +
          (-1 : ℤ) ^ (k + 1 + 1) • l + (-1 : ℤ) ^ (k + 1) • r) + (-1 : ℤ) ^ (k + 1) •
            (A.complex.d (k + 2) (k + 1)).hom l +
            (-1 : ℤ) ^ k • (A.complex.d (k + 2) (k + 1)).hom r,
          (A.complex.d (k + 1) k).hom ((A.complex.d (k + 2) (k + 1)).hom l),
          (A.complex.d (k + 1) k).hom ((A.complex.d (k + 2) (k + 1)).hom r)) :
            A.complex.X (k + 1) × A.complex.X k × A.complex.X k) = 0
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [map_add, map_neg, map_zsmul, dd, pow_succ, mul_neg, mul_one, neg_neg, neg_smul,
          zero_add, Prod.fst_zero]
        abel
      · simp only [dd, Prod.snd_zero, Prod.fst_zero]
      · simp only [dd, Prod.snd_zero]
  augmentation := AddCommGrpCat.ofHom (A.augmentation.hom.comp (AddMonoidHom.fst _ _) +
    (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd _ _) +
      (AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd _ _))
  d_comp_augmentation := by
    refine AddCommGrpCat.ext fun x => ?_
    show A.augmentation.hom ((A.complex.d 1 0).hom x.1 + x.2.1 - x.2.2) +
      -A.augmentation.hom x.2.1 + A.augmentation.hom x.2.2 = 0
    rw [map_sub, map_add, show A.augmentation.hom ((A.complex.d 1 0).hom x.1) = 0 from
      congrArg (fun f => f.hom x.1) A.d_comp_augmentation]
    abel
  submonoid
    | 0 => (A.submonoid 0).prod ((AddSubmonoid.nonneg ℤ).prod (AddSubmonoid.nonneg ℤ))
    | k + 1 => (A.submonoid (k + 1)).prod ((A.submonoid k).prod (A.submonoid k))
  augmentation_nonneg := fun _ hx => add_nonneg (add_nonneg
    (A.augmentation_nonneg _ (AddSubmonoid.mem_prod.1 hx).1)
      (AddSubmonoid.mem_prod.1 (AddSubmonoid.mem_prod.1 hx).2).1)
    (AddSubmonoid.mem_prod.1 (AddSubmonoid.mem_prod.1 hx).2).2

/-- The components `f◇̄(a, l, r) = (f a, f l, f r)` of the bicone of a map, identity on `u`, `v`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def biconeMap {A B : AugmentedDirectedComplex} (f : A ⟶ B) : ∀ n, biconeX A n ⟶ biconeX B n
  | 0 => AddCommGrpCat.ofHom ((f.hom.f 0).hom.prodMap (AddMonoidHom.id _))
  | k + 1 => AddCommGrpCat.ofHom
      ((f.hom.f (k + 1)).hom.prodMap ((f.hom.f k).hom.prodMap (f.hom.f k).hom))

/-- The antioriented bicone functor `(−)◇̄ : ADC ⥤ ADC`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def antiorientedBiconeFunctor : AugmentedDirectedComplex ⥤ AugmentedDirectedComplex where
  obj := antiorientedBicone
  map {A B} f := by
    have hc : ∀ i j x, (B.complex.d i j).hom ((f.hom.f i).hom x) =
        (f.hom.f j).hom ((A.complex.d i j).hom x) := fun i j x =>
      congrArg (fun g => g.hom x) (f.hom.comm i j)
    have hε : ∀ x, B.augmentation.hom ((f.hom.f 0).hom x) = A.augmentation.hom x := fun x =>
      congrArg (fun g => g.hom x) f.comp_augmentation
    have hd : ∀ (C : AugmentedDirectedComplex) k,
        C.antiorientedBicone.complex.d (k + 1) k = biconeD C k := fun C k => ChainComplex.of_d _ _ k
    refine ⟨ChainComplex.ofHom (biconeMap f) fun i => ?_, ?_, ?_⟩
    · rw [hd B i, hd A i]
      refine AddCommGrpCat.ext fun x => ?_
      obtain ⟨a, l, r⟩ := x
      rcases i with _ | k
      · show (((B.complex.d 1 0).hom ((f.hom.f 1).hom a) + (f.hom.f 0).hom l - (f.hom.f 0).hom r,
            -B.augmentation.hom ((f.hom.f 0).hom l), B.augmentation.hom ((f.hom.f 0).hom r)) :
              B.complex.X 0 × ℤ × ℤ) =
          ((f.hom.f 0).hom ((A.complex.d 1 0).hom a + l - r), -A.augmentation.hom l,
            A.augmentation.hom r)
        simp only [hc, hε, map_add, map_sub]
      · show (((B.complex.d (k + 2) (k + 1)).hom ((f.hom.f (k + 2)).hom a) +
            (-1 : ℤ) ^ (k + 1) • (f.hom.f (k + 1)).hom l + (-1 : ℤ) ^ k • (f.hom.f (k + 1)).hom r,
            (B.complex.d (k + 1) k).hom ((f.hom.f (k + 1)).hom l),
            (B.complex.d (k + 1) k).hom ((f.hom.f (k + 1)).hom r)) :
              B.complex.X (k + 1) × B.complex.X k × B.complex.X k) =
          ((f.hom.f (k + 1)).hom ((A.complex.d (k + 2) (k + 1)).hom a + (-1 : ℤ) ^ (k + 1) • l +
            (-1 : ℤ) ^ k • r), (f.hom.f k).hom ((A.complex.d (k + 1) k).hom l),
            (f.hom.f k).hom ((A.complex.d (k + 1) k).hom r))
        simp only [hc, map_add, map_zsmul]
    · refine AddCommGrpCat.ext fun x => ?_
      show B.augmentation.hom ((f.hom.f 0).hom x.1) + x.2.1 + x.2.2 =
        A.augmentation.hom x.1 + x.2.1 + x.2.2
      rw [hε]
    · rintro (_ | k) x hx
      · exact AddSubmonoid.mem_prod.2
          ⟨f.map_submonoid _ _ (AddSubmonoid.mem_prod.1 hx).1, (AddSubmonoid.mem_prod.1 hx).2⟩
      · have h := AddSubmonoid.mem_prod.1 (AddSubmonoid.mem_prod.1 hx).2
        exact AddSubmonoid.mem_prod.2 ⟨f.map_submonoid _ _ (AddSubmonoid.mem_prod.1 hx).1,
          AddSubmonoid.mem_prod.2 ⟨f.map_submonoid _ _ h.1, f.map_submonoid _ _ h.2⟩⟩
  map_id A := Hom.ext (HomologicalComplex.hom_ext _ _ fun n => by
    rcases n with _ | k <;> exact AddCommGrpCat.ext fun x => rfl)
  map_comp f g := Hom.ext (HomologicalComplex.hom_ext _ _ fun n => by
    rcases n with _ | k <;> exact AddCommGrpCat.ext fun x => rfl)

/-- The map `∅ ⟶ A` from the empty augmented directed complex (zero in every degree).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def fromEmpty : empty ⟶ A :=
  ⟨{ f := fun _ => 0
     comm' := fun _ _ _ => by simp only [Limits.zero_comp, Limits.comp_zero] }, Limits.zero_comp,
    fun _ _ _ => zero_mem _⟩

/-- The components `a ↦ (a, 0)` of `toConeRight`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def toConeRightF : ∀ n, A.complex.X n ⟶ coneX A n
  | 0 => AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)
  | _ + 1 => AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)

/-- The inclusion `A ⟶ A ⋆ D⁰`, `a ↦ (a, 0)`: the right leg of the span
`D⁰ ⋆̄ A ← A → A ⋆ D⁰` whose pushout is `A◇̄`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def toConeRight : A ⟶ A.coneRight where
  hom :=
    { f := toConeRightF A
      comm' := by
        rintro i j (rfl : j + 1 = i)
        rw [show A.coneRight.complex.d (j + 1) j = coneD A j from ChainComplex.of_d _ _ j]
        refine AddCommGrpCat.ext fun x => ?_
        rcases j with _ | k
        · show (((A.complex.d 1 0).hom x - 0, A.augmentation.hom 0) : A.complex.X 0 × ℤ) =
            ((A.complex.d 1 0).hom x, 0)
          rw [sub_zero, map_zero]
        · show (((A.complex.d (k + 2) (k + 1)).hom x + (-1 : ℤ) ^ k • (0 : A.complex.X (k + 1)),
            (A.complex.d (k + 1) k).hom 0) : A.complex.X (k + 1) × A.complex.X k) =
              ((A.complex.d (k + 2) (k + 1)).hom x, 0)
          rw [smul_zero, add_zero, map_zero] }
  comp_augmentation := AddCommGrpCat.ext fun x => add_zero (A.augmentation.hom x)
  map_submonoid
    | 0, _, hx => ⟨hx, le_rfl⟩
    | _ + 1, _, hx => AddSubmonoid.mem_prod.2 ⟨hx, zero_mem _⟩

/-- The components `a ↦ (a, 0, 0)` of `toAntiorientedBicone`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def toBiconeF : ∀ n, A.complex.X n ⟶ biconeX A n
  | 0 => AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)
  | _ + 1 => AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)

/-- The leg `A ⟶ A◇̄`, `a ↦ (a, 0, 0)`, of the pushout square of `A◇̄` (the common image of `A`).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def toAntiorientedBicone : A ⟶ A.antiorientedBicone where
  hom :=
    { f := toBiconeF A
      comm' := by
        rintro i j (rfl : j + 1 = i)
        rw [show A.antiorientedBicone.complex.d (j + 1) j = biconeD A j from
          ChainComplex.of_d _ _ j]
        refine AddCommGrpCat.ext fun x => ?_
        rcases j with _ | k
        · show (((A.complex.d 1 0).hom x + 0 - 0, -A.augmentation.hom 0, A.augmentation.hom 0) :
              A.complex.X 0 × ℤ × ℤ) = ((A.complex.d 1 0).hom x, 0, 0)
          rw [add_zero, sub_zero, map_zero, neg_zero]
        · show (((A.complex.d (k + 2) (k + 1)).hom x +
              (-1 : ℤ) ^ (k + 1) • (0 : A.complex.X (k + 1)) +
              (-1 : ℤ) ^ k • (0 : A.complex.X (k + 1)),
              (A.complex.d (k + 1) k).hom 0, (A.complex.d (k + 1) k).hom 0) :
                A.complex.X (k + 1) × A.complex.X k × A.complex.X k) =
              ((A.complex.d (k + 2) (k + 1)).hom x, 0, 0)
          rw [smul_zero, smul_zero, add_zero, add_zero, map_zero] }
  comp_augmentation := AddCommGrpCat.ext fun x =>
    (congrArg (· + (0 : ℤ)) (add_zero (A.augmentation.hom x))).trans (add_zero _)
  map_submonoid
    | 0, _, hx => AddSubmonoid.mem_prod.2 ⟨hx, zero_mem _⟩
    | _ + 1, _, hx => AddSubmonoid.mem_prod.2 ⟨hx, zero_mem _⟩

/-- The components `(a, c) ↦ (a, 0, c)` of `coneRightToAntiorientedBicone`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def coneRightToBiconeF : ∀ n, coneX A n ⟶ biconeX A n
  | 0 => AddCommGrpCat.ofHom ((AddMonoidHom.id _).prodMap (AddMonoidHom.inr _ _))
  | _ + 1 => AddCommGrpCat.ofHom ((AddMonoidHom.id _).prodMap (AddMonoidHom.inr _ _))

/-- The leg `A ⋆ D⁰ ⟶ A◇̄`, `(a, c) ↦ (a, 0, c)`, of the pushout square of `A◇̄`: the cone
`c ⋆ v` goes to the cone `c ⋆ v`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def coneRightToAntiorientedBicone : A.coneRight ⟶ A.antiorientedBicone := by
  refine ⟨ChainComplex.ofHom (coneRightToBiconeF A) fun i => ?_, ?_, ?_⟩
  · rw [show A.antiorientedBicone.complex.d (i + 1) i = biconeD A i from ChainComplex.of_d _ _ i,
      show A.coneRight.complex.d (i + 1) i = coneD A i from ChainComplex.of_d _ _ i]
    refine AddCommGrpCat.ext fun x => ?_
    obtain ⟨a, c⟩ := x
    rcases i with _ | k
    · show (((A.complex.d 1 0).hom a + 0 - c, -A.augmentation.hom 0, A.augmentation.hom c) :
          A.complex.X 0 × ℤ × ℤ) = ((A.complex.d 1 0).hom a - c, 0, A.augmentation.hom c)
      rw [add_zero, map_zero, neg_zero]
    · show (((A.complex.d (k + 2) (k + 1)).hom a + (-1 : ℤ) ^ (k + 1) • (0 : A.complex.X (k + 1))
          + (-1 : ℤ) ^ k • c, (A.complex.d (k + 1) k).hom 0, (A.complex.d (k + 1) k).hom c) :
            A.complex.X (k + 1) × A.complex.X k × A.complex.X k) =
          ((A.complex.d (k + 2) (k + 1)).hom a + (-1 : ℤ) ^ k • c, 0, (A.complex.d (k + 1) k).hom c)
      rw [smul_zero, add_zero, map_zero]
  · refine AddCommGrpCat.ext fun x => ?_
    show A.augmentation.hom x.1 + 0 + x.2 = A.augmentation.hom x.1 + x.2
    rw [add_zero]
  · rintro (_ | k) x hx
    · exact AddSubmonoid.mem_prod.2
        ⟨hx.1, AddSubmonoid.mem_prod.2 ⟨show (0 : ℤ) ≤ 0 from le_rfl, hx.2⟩⟩
    · exact AddSubmonoid.mem_prod.2 ⟨(AddSubmonoid.mem_prod.1 hx).1,
        AddSubmonoid.mem_prod.2 ⟨zero_mem _, (AddSubmonoid.mem_prod.1 hx).2⟩⟩

/-- The groups of the left anticone `D⁰ ⋆̄ A`: `A_0 ⊕ ℤu` in degree 0 and `A_{k+1} ⊕ A_k` in
degree `k + 1` (the cells `a` and the anticones `u ⋆̄ c`).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def anticoneX : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of (A.complex.X 0 × ℤ)
  | k + 1 => AddCommGrpCat.of (A.complex.X (k + 1) × A.complex.X k)

/-- The differential of `D⁰ ⋆̄ A`: `∂(a, l) = (∂a + l, -ε(l))` from degree 1 and
`∂(a, l) = (∂a + (-1)^(k+1) l, ∂l)` from degree `k + 2` (the anticone part of `biconeD`).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def anticoneD : ∀ n, anticoneX A (n + 1) ⟶ anticoneX A n
  | 0 => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
      (fun x : A.complex.X 1 × A.complex.X 0 =>
        ((A.complex.d 1 0).hom x.1 + x.2, -A.augmentation.hom x.2)) fun _ _ => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
  | k + 1 => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
      (fun x : A.complex.X (k + 2) × A.complex.X (k + 1) =>
        ((A.complex.d (k + 2) (k + 1)).hom x.1 + (-1 : ℤ) ^ (k + 1) • x.2,
          (A.complex.d (k + 1) k).hom x.2))
      fun _ _ => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
        abel

/-- The left anticone `D⁰ ⋆̄ A = (D⁰ ⋆ A^co)^co` of the point: groups `anticoneX`, differential
`anticoneD`, `ε(a, p) = ε(a) + p`, `B_0 × ℕ` and `B_{k+1} × B_k`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def anticoneLeft : AugmentedDirectedComplex where
  complex := ChainComplex.of (anticoneX A) (anticoneD A) fun n => by
    have dd : ∀ i j k (x : A.complex.X i), (A.complex.d j k).hom ((A.complex.d i j).hom x) = 0 :=
      fun i j k x => congrArg (fun f => f.hom x) (A.complex.d_comp_d i j k)
    have hε : ∀ x, A.augmentation.hom ((A.complex.d 1 0).hom x) = 0 :=
      fun x => congrArg (fun f => f.hom x) A.d_comp_augmentation
    refine AddCommGrpCat.ext fun x => ?_
    rcases n with _ | k
    · obtain ⟨a, l⟩ := x
      show (((A.complex.d 1 0).hom ((A.complex.d 2 1).hom a + (-1 : ℤ) ^ (0 + 1) • l) +
          (A.complex.d 1 0).hom l, -A.augmentation.hom ((A.complex.d 1 0).hom l)) :
            A.complex.X 0 × ℤ) = (0, 0)
      simp only [map_add, map_neg, dd, hε, zero_add, pow_one, neg_smul, one_smul,
        neg_add_cancel, neg_zero]
    · obtain ⟨a, l⟩ := x
      show (((A.complex.d (k + 2) (k + 1)).hom ((A.complex.d (k + 3) (k + 2)).hom a +
          (-1 : ℤ) ^ (k + 1 + 1) • l) + (-1 : ℤ) ^ (k + 1) • (A.complex.d (k + 2) (k + 1)).hom l,
          (A.complex.d (k + 1) k).hom ((A.complex.d (k + 2) (k + 1)).hom l)) :
            A.complex.X (k + 1) × A.complex.X k) = (0, 0)
      rw [map_add, map_zsmul, dd, dd, zero_add, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  augmentation := AddCommGrpCat.ofHom
    (A.augmentation.hom.comp (AddMonoidHom.fst (A.complex.X 0) ℤ) + AddMonoidHom.snd _ ℤ)
  d_comp_augmentation := by
    refine AddCommGrpCat.ext fun x => ?_
    obtain ⟨a, l⟩ := x
    show A.augmentation.hom ((A.complex.d 1 0).hom a + l) + -A.augmentation.hom l = 0
    rw [map_add, add_neg_cancel_right]
    exact congrArg (fun f => f.hom a) A.d_comp_augmentation
  submonoid
    | 0 => (A.submonoid 0).prod (AddSubmonoid.nonneg ℤ)
    | k + 1 => (A.submonoid (k + 1)).prod (A.submonoid k)
  augmentation_nonneg := fun _ hx => add_nonneg
    (A.augmentation_nonneg _ (AddSubmonoid.mem_prod.1 hx).1) (AddSubmonoid.mem_prod.1 hx).2

/-- The components `a ↦ (a, 0)` of `toAnticoneLeft`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def toAnticoneLeftF : ∀ n, A.complex.X n ⟶ anticoneX A n
  | 0 => AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)
  | _ + 1 => AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)

/-- The inclusion `A ⟶ D⁰ ⋆̄ A`, `a ↦ (a, 0)`: the left leg of the span
`D⁰ ⋆̄ A ← A → A ⋆ D⁰` whose pushout is `A◇̄`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def toAnticoneLeft : A ⟶ A.anticoneLeft where
  hom :=
    { f := toAnticoneLeftF A
      comm' := by
        rintro i j (rfl : j + 1 = i)
        rw [show A.anticoneLeft.complex.d (j + 1) j = anticoneD A j from ChainComplex.of_d _ _ j]
        refine AddCommGrpCat.ext fun x => ?_
        rcases j with _ | k
        · show (((A.complex.d 1 0).hom x + 0, -A.augmentation.hom 0) : A.complex.X 0 × ℤ) =
            ((A.complex.d 1 0).hom x, 0)
          rw [add_zero, map_zero, neg_zero]
        · show (((A.complex.d (k + 2) (k + 1)).hom x +
              (-1 : ℤ) ^ (k + 1) • (0 : A.complex.X (k + 1)),
            (A.complex.d (k + 1) k).hom 0) : A.complex.X (k + 1) × A.complex.X k) =
              ((A.complex.d (k + 2) (k + 1)).hom x, 0)
          rw [smul_zero, add_zero, map_zero] }
  comp_augmentation := AddCommGrpCat.ext fun x => add_zero (A.augmentation.hom x)
  map_submonoid
    | 0, _, hx => AddSubmonoid.mem_prod.2 ⟨hx, zero_mem _⟩
    | _ + 1, _, hx => AddSubmonoid.mem_prod.2 ⟨hx, zero_mem _⟩

/-- The components `(a, c) ↦ (a, c, 0)` of `anticoneLeftToAntiorientedBicone`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def anticoneLeftToBiconeF : ∀ n, anticoneX A n ⟶ biconeX A n
  | 0 => AddCommGrpCat.ofHom ((AddMonoidHom.id _).prodMap (AddMonoidHom.inl _ _))
  | _ + 1 => AddCommGrpCat.ofHom ((AddMonoidHom.id _).prodMap (AddMonoidHom.inl _ _))

/-- The leg `D⁰ ⋆̄ A ⟶ A◇̄`, `(a, c) ↦ (a, c, 0)`, of the pushout square of `A◇̄`: the anticone
`u ⋆̄ c` goes to the anticone `u ⋆̄ c`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
Catalogue: ht-con-antioriented-bicone. -/
def anticoneLeftToAntiorientedBicone : A.anticoneLeft ⟶ A.antiorientedBicone := by
  refine ⟨ChainComplex.ofHom (anticoneLeftToBiconeF A) fun i => ?_, ?_, ?_⟩
  · rw [show A.antiorientedBicone.complex.d (i + 1) i = biconeD A i from ChainComplex.of_d _ _ i,
      show A.anticoneLeft.complex.d (i + 1) i = anticoneD A i from ChainComplex.of_d _ _ i]
    refine AddCommGrpCat.ext fun x => ?_
    obtain ⟨a, l⟩ := x
    rcases i with _ | k
    · show (((A.complex.d 1 0).hom a + l - 0, -A.augmentation.hom l, A.augmentation.hom 0) :
          A.complex.X 0 × ℤ × ℤ) = ((A.complex.d 1 0).hom a + l, -A.augmentation.hom l, 0)
      rw [sub_zero, map_zero]
    · show (((A.complex.d (k + 2) (k + 1)).hom a + (-1 : ℤ) ^ (k + 1) • l
          + (-1 : ℤ) ^ k • (0 : A.complex.X (k + 1)), (A.complex.d (k + 1) k).hom l,
          (A.complex.d (k + 1) k).hom 0) :
            A.complex.X (k + 1) × A.complex.X k × A.complex.X k) =
          ((A.complex.d (k + 2) (k + 1)).hom a + (-1 : ℤ) ^ (k + 1) • l,
            (A.complex.d (k + 1) k).hom l, 0)
      rw [smul_zero, add_zero, map_zero]
  · refine AddCommGrpCat.ext fun x => ?_
    show A.augmentation.hom x.1 + x.2 + 0 = A.augmentation.hom x.1 + x.2
    rw [add_zero]
  · rintro (_ | k) x hx
    · exact AddSubmonoid.mem_prod.2 ⟨(AddSubmonoid.mem_prod.1 hx).1,
        AddSubmonoid.mem_prod.2 ⟨(AddSubmonoid.mem_prod.1 hx).2, show (0 : ℤ) ≤ 0 from le_rfl⟩⟩
    · exact AddSubmonoid.mem_prod.2 ⟨(AddSubmonoid.mem_prod.1 hx).1,
        AddSubmonoid.mem_prod.2 ⟨(AddSubmonoid.mem_prod.1 hx).2, zero_mem _⟩⟩

/-- A functor `F : ADC ⥤ ADC` made bipointed: `A ↦ (F ∅ ⟶ F A)`, `F` of the map from `∅`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.1.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 3.9.5.
Catalogue: ht-con-oriented-bicone-functor. -/
def bipointed (F : AugmentedDirectedComplex ⥤ AugmentedDirectedComplex) :
    AugmentedDirectedComplex ⥤ Under (F.obj empty) :=
  F.toUnder (F.obj empty) (fun A => F.map (fromEmpty A)) fun g => by
    rw [← F.map_comp]
    exact congrArg F.map (Hom.ext (HomologicalComplex.hom_ext _ _ fun n =>
      AddCommGrpCat.ext fun _ => map_zero (g.hom.f n).hom))

/-- The *oriented bicone functor* `(−)◇ = ((−)^co◇̄)^co`, the co involution of `(−)◇̄`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 3.9.5.
Catalogue: ht-con-oriented-bicone-functor. -/
def orientedBiconeFunctor : AugmentedDirectedComplex ⥤ AugmentedDirectedComplex :=
  coFunctor ⋙ antiorientedBiconeFunctor ⋙ coFunctor

/-- The bislice functor of a bicone functor `F`: `(X; s, t) ↦ (Y ↦ Hom_{F∅/}(F Y, X))`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.4.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 3.9.5.
Catalogue: ht-con-antioriented-bislice. -/
def bislice (F : AugmentedDirectedComplex ⥤ AugmentedDirectedComplex) :
    Under (F.obj empty) ⥤ AugmentedDirectedComplexᵒᵖ ⥤ Type :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (bipointed F).op

/-- The *antioriented bislice* `X_{s//oplax} ×_X X//lax t` of a bipointed `(X; s, t)`, by its
points `Y ↦ Hom_{∂D¹/}(Y◇̄, X)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.4.
Catalogue: ht-con-antioriented-bislice. -/
abbrev antiorientedBislice := bislice antiorientedBiconeFunctor

/-- The *oriented bislice functor* `(X; s, t) ↦ X_{s//lax} ×_X X//oplax t`, by its points
`Y ↦ Hom_{∂D¹/}(Y◇, X)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 3.9.5.
Catalogue: ht-con-oriented-bislice-functor. -/
abbrev orientedBislice := bislice orientedBiconeFunctor

/-- The globe boundaries `∂D⁰ = ∅`, `∂D^(n+1) = S(∂D^n)`, domains of the attaching maps.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.9.11.
Catalogue: ht-con-attaching-maps-for-the-antioriented-orthoplexes. -/
def globeBoundary : ℕ → AugmentedDirectedComplex
  | 0 => empty
  | n + 1 => (globeBoundary n).suspension

/-- The boundary `τ - σ` of the top cell of `D^(m+1)`, in `(∂D^(m+1))_m`: `⊤ - ⊥`, suspended.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.12.
Catalogue: ht-con-antioriented-orthoplex. -/
def globeTopBoundary : ∀ m, (globeBoundary (m + 1)).complex.X m
  | 0 => (((-1 : ℤ), (1 : ℤ)) : ℤ × ℤ)
  | m + 1 => globeTopBoundary m

/-- The boundary `∂◇̄^n`: `∂◇̄⁰ = ∅`, `∂◇̄^(n+1) = (∂◇̄^n)◇̄`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.9.10.
Catalogue: ht-not-boundary-of-the-antioriented-orthoplex. -/
def orthoplexBoundary : ℕ → AugmentedDirectedComplex
  | 0 => empty
  | n + 1 => (orthoplexBoundary n).antiorientedBicone

/-- The components `(p, q) ↦ (0, p, q)`, `a ↦ (0, f a, f a)` of `suspensionToBicone f`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.9.11.
Catalogue: ht-con-attaching-maps-for-the-antioriented-orthoplexes. -/
def suspensionToBiconeF {A B : AugmentedDirectedComplex} (f : A ⟶ B) :
    ∀ n, A.suspension.complex.X n ⟶ B.antiorientedBicone.complex.X n
  | 0 => AddCommGrpCat.ofHom (AddMonoidHom.inr (B.complex.X 0) (ℤ × ℤ))
  | k + 1 => AddCommGrpCat.ofHom
      ((AddMonoidHom.inr _ _).comp ((f.hom.f k).hom.prod (f.hom.f k).hom))

/-- `S(f)` followed by the map `S(B) → B◇̄` of Proposition 3.9.7: `⊥ ↦ u`, `⊤ ↦ v` and
`a ↦ u ⋆̄ f a + f a ⋆ v`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.9.11.
Catalogue: ht-con-attaching-maps-for-the-antioriented-orthoplexes. -/
def suspensionToBicone {A B : AugmentedDirectedComplex} (f : A ⟶ B) :
    A.suspension ⟶ B.antiorientedBicone := by
  have hc : ∀ i j x, (B.complex.d i j).hom ((f.hom.f i).hom x) =
      (f.hom.f j).hom ((A.complex.d i j).hom x) := fun i j x =>
    congrArg (fun g => g.hom x) (f.hom.comm i j)
  have hε : ∀ x, B.augmentation.hom ((f.hom.f 0).hom x) = A.augmentation.hom x := fun x =>
    congrArg (fun g => g.hom x) f.comp_augmentation
  refine ⟨ChainComplex.ofHom (suspensionToBiconeF f) fun i => ?_, ?_, ?_⟩
  · rw [show B.antiorientedBicone.complex.d (i + 1) i = biconeD B i from ChainComplex.of_d _ _ i]
    rcases i with _ | k
    · refine AddCommGrpCat.ext fun (x : A.complex.X 0) => ?_
      show (((B.complex.d 1 0).hom 0 + (f.hom.f 0).hom x - (f.hom.f 0).hom x,
          -B.augmentation.hom ((f.hom.f 0).hom x), B.augmentation.hom ((f.hom.f 0).hom x)) :
            B.complex.X 0 × ℤ × ℤ) = (0, -A.augmentation.hom x, A.augmentation.hom x)
      simp only [map_zero, zero_add, sub_self, hε]
    · refine AddCommGrpCat.ext fun (x : A.complex.X (k + 1)) => ?_
      show (((B.complex.d (k + 2) (k + 1)).hom 0 + (-1 : ℤ) ^ (k + 1) • (f.hom.f (k + 1)).hom x +
          (-1 : ℤ) ^ k • (f.hom.f (k + 1)).hom x,
          (B.complex.d (k + 1) k).hom ((f.hom.f (k + 1)).hom x),
          (B.complex.d (k + 1) k).hom ((f.hom.f (k + 1)).hom x)) :
            B.complex.X (k + 1) × B.complex.X k × B.complex.X k) =
        (0, (f.hom.f k).hom ((A.complex.d (k + 1) k).hom x),
          (f.hom.f k).hom ((A.complex.d (k + 1) k).hom x))
      simp only [map_zero, zero_add, hc, pow_succ, mul_neg, mul_one, neg_smul, neg_add_cancel]
  · refine AddCommGrpCat.ext fun x => ?_
    show B.augmentation.hom 0 + x.1 + x.2 = x.1 + x.2
    rw [map_zero, zero_add]
  · rintro (_ | k) x hx
    · exact AddSubmonoid.mem_prod.2 ⟨zero_mem _, AddSubmonoid.mem_prod.2 hx⟩
    · exact AddSubmonoid.mem_prod.2 ⟨zero_mem _, AddSubmonoid.mem_prod.2
        ⟨f.map_submonoid k x hx, f.map_submonoid k x hx⟩⟩

/-- The *attaching maps* `α_n : ∂D^n → ∂◇̄^n`: `α_0 : ∅ → ∅`, `α_(n+1) = S(α_n)` followed by
`S(∂◇̄^n) → (∂◇̄^n)◇̄` (Proposition 3.9.7).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 3.9.11.
Catalogue: ht-con-attaching-maps-for-the-antioriented-orthoplexes. -/
def orthoplexAttachingMap : ∀ n, globeBoundary n ⟶ orthoplexBoundary n
  | 0 => fromEmpty _
  | n + 1 => suspensionToBicone (orthoplexAttachingMap n)

variable {B : AugmentedDirectedComplex} {m : ℕ}

/-- The boundary `f ↦ f • z` of the attached `(m+1)`-cell, nonzero only into degree `m`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.12.
Catalogue: ht-con-antioriented-orthoplex. -/
def attachBoundary (z : B.complex.X m) (n : ℕ) : (PLift (n + 1 = m + 1) → ℤ) →+ B.complex.X n :=
  if h : n = m then by subst h; exact (zmultiplesHom _ z).comp (Pi.evalAddMonoidHom _ ⟨rfl⟩)
  else 0

/-- `D^(m+1) ⊔_{∂D^(m+1)} B` along `α`: `B` with `ℤ` added in degree `m + 1`, `∂e = α(τ - σ)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.12.
Catalogue: ht-con-antioriented-orthoplex. -/
def attachCell (α : globeBoundary (m + 1) ⟶ B) : AugmentedDirectedComplex where
  complex := ChainComplex.of (fun k => AddCommGrpCat.of (B.complex.X k × (PLift (k = m + 1) → ℤ)))
    (fun n => AddCommGrpCat.ofHom ((((B.complex.d (n + 1) n).hom.comp (AddMonoidHom.fst _ _)) +
      (attachBoundary ((α.hom.f m).hom (globeTopBoundary m)) n).comp
        (AddMonoidHom.snd _ _)).prod 0))
    fun n => by
      have top : ∀ n, ((globeBoundary (n + 2)).complex.d (n + 1) n).hom
          (globeTopBoundary (n + 1)) = 0 := by
        intro n; induction n with | zero => rfl | succ n ih => exact ih
      refine AddCommGrpCat.ext fun x => Prod.ext ?_ rfl
      show (B.complex.d (n + 1) n).hom ((B.complex.d (n + 2) (n + 1)).hom x.1 +
        attachBoundary _ (n + 1) x.2) + attachBoundary _ n 0 = 0
      rw [map_add, map_zero, add_zero, show (B.complex.d (n + 1) n).hom
        ((B.complex.d (n + 2) (n + 1)).hom x.1) = 0 from
          congrArg (fun f => f.hom x.1) (B.complex.d_comp_d (n + 2) (n + 1) n), zero_add]
      by_cases h : n + 1 = m
      · subst h
        rw [attachBoundary, dif_pos rfl]
        show (B.complex.d (n + 1) n).hom
          (x.2 ⟨rfl⟩ • (α.hom.f (n + 1)).hom (globeTopBoundary (n + 1))) = 0
        rw [map_zsmul, show (B.complex.d (n + 1) n).hom
          ((α.hom.f (n + 1)).hom (globeTopBoundary (n + 1))) = 0 from
            (congrArg (fun g => g.hom (globeTopBoundary (n + 1))) (α.hom.comm (n + 1) n)).trans
              ((congrArg (α.hom.f n).hom (top n)).trans (map_zero _)), smul_zero]
      · rw [attachBoundary, dif_neg h]; exact map_zero _
  augmentation := AddCommGrpCat.ofHom (B.augmentation.hom.comp (AddMonoidHom.fst _ _))
  d_comp_augmentation := by
    refine AddCommGrpCat.ext fun x => ?_
    show B.augmentation.hom ((B.complex.d 1 0).hom x.1 + attachBoundary _ 0 x.2) = 0
    rw [map_add, show B.augmentation.hom ((B.complex.d 1 0).hom x.1) = 0 from
      congrArg (fun f => f.hom x.1) B.d_comp_augmentation, zero_add]
    by_cases h : 0 = m
    · subst h
      rw [attachBoundary, dif_pos rfl]
      show B.augmentation.hom (x.2 ⟨rfl⟩ • (α.hom.f 0).hom (globeTopBoundary 0)) = 0
      rw [map_zsmul, show B.augmentation.hom ((α.hom.f 0).hom (globeTopBoundary 0)) = 0 from
        (congrArg (fun g => g.hom (globeTopBoundary 0)) α.comp_augmentation).trans rfl, smul_zero]
    · rw [attachBoundary, dif_neg h]; exact map_zero _
  submonoid k := (B.submonoid k).prod (AddSubmonoid.pi Set.univ fun _ => AddSubmonoid.nonneg ℤ)
  augmentation_nonneg x hx := B.augmentation_nonneg x.1 (AddSubmonoid.mem_prod.1 hx).1

/-- The leg `B ⟶ D^(m+1) ⊔_{∂D^(m+1)} B`, `b ↦ (b, 0)`, of the pushout square of `attachCell α`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.12.
Catalogue: ht-con-antioriented-orthoplex. -/
def toAttachCell (α : globeBoundary (m + 1) ⟶ B) : B ⟶ attachCell α where
  hom :=
    { f := fun _ => AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)
      comm' := by
        rintro i j (rfl : j + 1 = i)
        rw [show (attachCell α).complex.d (j + 1) j = AddCommGrpCat.ofHom
          ((((B.complex.d (j + 1) j).hom.comp (AddMonoidHom.fst _ _)) +
            (attachBoundary ((α.hom.f m).hom (globeTopBoundary m)) j).comp
              (AddMonoidHom.snd _ _)).prod
                (0 : B.complex.X (j + 1) × (PLift (j + 1 = m + 1) → ℤ) →+ (PLift (j = m + 1) → ℤ)))
          by simp only [attachCell, ChainComplex.of_d]]
        refine AddCommGrpCat.ext fun x => Prod.ext ?_ rfl
        show (B.complex.d (j + 1) j).hom x +
          attachBoundary ((α.hom.f m).hom (globeTopBoundary m)) j 0 = (B.complex.d (j + 1) j).hom x
        rw [map_zero, add_zero] }
  comp_augmentation := rfl
  map_submonoid _ _ hx := AddSubmonoid.mem_prod.2 ⟨hx, zero_mem _⟩

/-- The leg `D^(m+1) ⟶ D^(m+1) ⊔_{∂D^(m+1)} B`, `(x, c) ↦ (α x, c)`, of the pushout square of
`attachCell α`, with `D^(m+1)` realised as `attachCell (𝟙 (globeBoundary (m + 1)))`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.12.
Catalogue: ht-con-antioriented-orthoplex. -/
def diskToAttachCell (α : globeBoundary (m + 1) ⟶ B) :
    attachCell (𝟙 (globeBoundary (m + 1))) ⟶ attachCell α := by
  have hb : ∀ (z : (globeBoundary (m + 1)).complex.X m) i c,
      (α.hom.f i).hom (attachBoundary z i c) = attachBoundary ((α.hom.f m).hom z) i c := by
    intro z i c
    by_cases h : i = m
    · subst h
      rw [attachBoundary, attachBoundary, dif_pos rfl, dif_pos rfl]
      exact map_zsmul (α.hom.f i).hom (c ⟨rfl⟩) z
    · rw [attachBoundary, attachBoundary, dif_neg h, dif_neg h]
      exact map_zero _
  have hd : ∀ {C : AugmentedDirectedComplex} (β : globeBoundary (m + 1) ⟶ C) j,
      (attachCell β).complex.d (j + 1) j = AddCommGrpCat.ofHom
        ((((C.complex.d (j + 1) j).hom.comp (AddMonoidHom.fst _ _)) +
          (attachBoundary ((β.hom.f m).hom (globeTopBoundary m)) j).comp
            (AddMonoidHom.snd _ _)).prod
              (0 : C.complex.X (j + 1) × (PLift (j + 1 = m + 1) → ℤ) →+
                (PLift (j = m + 1) → ℤ))) := by
    intro C β j; simp only [attachCell, ChainComplex.of_d]
  refine ⟨ChainComplex.ofHom
    (fun k => AddCommGrpCat.ofHom ((α.hom.f k).hom.prodMap (AddMonoidHom.id _))) fun i => ?_,
    ?_, ?_⟩
  · rw [hd α i, hd (𝟙 _) i]
    refine AddCommGrpCat.ext fun x => Prod.ext ?_ rfl
    show (B.complex.d (i + 1) i).hom ((α.hom.f (i + 1)).hom x.1) +
        attachBoundary ((α.hom.f m).hom (globeTopBoundary m)) i x.2 =
      (α.hom.f i).hom (((globeBoundary (m + 1)).complex.d (i + 1) i).hom x.1 +
        attachBoundary (globeTopBoundary m) i x.2)
    rw [map_add, hb, show (B.complex.d (i + 1) i).hom ((α.hom.f (i + 1)).hom x.1) =
      (α.hom.f i).hom (((globeBoundary (m + 1)).complex.d (i + 1) i).hom x.1) from
        congrArg (fun g => g.hom x.1) (α.hom.comm (i + 1) i)]
  · exact AddCommGrpCat.ext fun x => congrArg (fun g => g.hom x.1) α.comp_augmentation
  · exact fun k x hx => AddSubmonoid.mem_prod.2
      ⟨α.map_submonoid k _ (AddSubmonoid.mem_prod.1 hx).1, (AddSubmonoid.mem_prod.1 hx).2⟩

/-- The *antioriented orthoplex* `◇̄^n`: `◇̄⁰ = D⁰`, `◇̄^(m+1) = D^(m+1) ⊔_{∂D^(m+1)} ∂◇̄^(m+1)`
along `α_(m+1)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.9.12.
Catalogue: ht-con-antioriented-orthoplex. -/
def antiorientedOrthoplex : ℕ → AugmentedDirectedComplex
  | 0 => oriental 0
  | m + 1 => attachCell (orthoplexAttachingMap (m + 1))

/-- The *oriented orthoplex* `◇^n = (◇̄^n)^co`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 3.9.13.
Catalogue: ht-con-oriented-orthoplex-via-the-co-involution. -/
def orientedOrthoplex (n : ℕ) : AugmentedDirectedComplex := (antiorientedOrthoplex n).co

end AugmentedDirectedComplex
