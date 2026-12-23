import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# The tower of a resolution that splits on values

Let exact functors `G j` detect isomorphisms on a triangulated category and let
`⋯ ⟶ P 1 ⟶ P 0 ⟶ x` be a complex whose values under each `G j` are split exact and whose terms
receive and send no nonzero map with zero values out of their translates.  Then `x⟦1⟧` is the
telescope of a tower `U 0 ⟶ U 1 ⟶ ⋯` with cofibres the translates of the terms, such that the
composites of the connecting maps are the differentials up to sign.  For the resolution of a
coCartesian section by free sections over the simplex category this is the skeletal tower, and
the maps out of it are the partial totalisations.

## Main definitions and results

* `CategoryTheory.Pretriangulated.IsLevelwiseResolution`: the hypothesis.
* `CategoryTheory.Pretriangulated.ResolutionTower`: the tower.
* `CategoryTheory.Pretriangulated.IsLevelwiseResolution.nonempty_resolutionTower`: it exists.
* `CategoryTheory.Pretriangulated.ResolutionTower.exists_comp_eq`,
  `CategoryTheory.Pretriangulated.ResolutionTower.eq_zero`: the Milnor sequence.
-/

universe w v v' u u'

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Pretriangulated

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  {J : Type w} {E : J → Type u'} [∀ j, Category.{v'} (E j)] [∀ j, Preadditive (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j, HasShift (E j) ℤ]
  [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive] [∀ j, Pretriangulated (E j)]
  (G : ∀ j, S ⥤ E j) [∀ j, (G j).CommShift ℤ] [∀ j, (G j).IsTriangulated]

/-- Maps into the values at the middle that die at the end lift to the start. -/
def IsExactOnValues {A B D : S} (f : A ⟶ B) (g : B ⟶ D) : Prop :=
  ∀ (j : J) (Y : E j) (a : Y ⟶ (G j).obj B), a ≫ (G j).map g = 0 → ∃ a', a' ≫ (G j).map f = a

/-- Maps into the values of the target lift to the source. -/
def IsSplitEpiOnValues {A B : S} (f : A ⟶ B) : Prop :=
  ∀ (j : J) (Y : E j) (a : Y ⟶ (G j).obj B), ∃ a', a' ≫ (G j).map f = a

/-- A complex over `x` whose values are split exact, with terms out of whose translates a map
with zero values is zero. -/
structure IsLevelwiseResolution (x : S) (P : ℕ → S) (d : ∀ n, P (n + 1) ⟶ P n) (e : P 0 ⟶ x) :
    Prop where
  /-- It is a complex. -/
  d_comp_d : ∀ n, d (n + 1) ≫ d n = 0
  /-- It lies over `x`. -/
  d_comp : d 0 ≫ e = 0
  /-- The values end in split epimorphisms. -/
  splitEpi : IsSplitEpiOnValues G e
  /-- The values are exact at the first term. -/
  exact_zero : IsExactOnValues G (d 0) e
  /-- The values are exact at the later terms. -/
  exact_succ : ∀ n, IsExactOnValues G (d (n + 1)) (d n)
  /-- Maps out of translates of the terms are detected on values. -/
  eq_zero : ∀ n (k : ℤ) (M : S) (f : (P n)⟦k⟧ ⟶ M), (∀ j, (G j).map f = 0) → f = 0

omit [HasZeroObject S] [Pretriangulated S] [∀ j, Pretriangulated (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j, (G j).IsTriangulated]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Preadditive S] in
/-- Exactness on values passes to translates. -/
theorem IsExactOnValues.shift {A B D : S} {f : A ⟶ B} {g : B ⟶ D} (h : IsExactOnValues G f g)
    (k : ℤ) : IsExactOnValues G (f⟦k⟧' ) (g⟦k⟧' ) := by
  intro j Y a ha
  obtain ⟨b, hb⟩ := (shiftFunctor (E j) k).map_surjective
    ((shiftNegShift Y k).hom ≫ a ≫ ((G j).commShiftIso k).hom.app B)
  obtain ⟨b', hb'⟩ := h j _ b ((shiftFunctor (E j) k).map_injective (by
    rw [Functor.map_comp, hb, Functor.map_zero, Category.assoc, Category.assoc,
      ← (G j).commShiftIso_hom_naturality, reassoc_of% ha, zero_comp, comp_zero]))
  refine ⟨(shiftNegShift Y k).inv ≫ b'⟦k⟧' ≫ ((G j).commShiftIso k).inv.app A, ?_⟩
  rw [Category.assoc, Category.assoc, ← (G j).commShiftIso_inv_naturality,
    ← Functor.map_comp_assoc, hb', hb]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  exact (Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _)

omit [HasZeroObject S] [Pretriangulated S] [∀ j, Pretriangulated (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j, (G j).IsTriangulated] [Preadditive S] [∀ j, Preadditive (E j)]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive] in
/-- Split epimorphisms on values pass to translates. -/
theorem IsSplitEpiOnValues.shift {A B : S} {f : A ⟶ B} (h : IsSplitEpiOnValues G f) (k : ℤ) :
    IsSplitEpiOnValues G (f⟦k⟧' ) := by
  intro j Y a
  obtain ⟨b, hb⟩ := (shiftFunctor (E j) k).map_surjective
    ((shiftNegShift Y k).hom ≫ a ≫ ((G j).commShiftIso k).hom.app B)
  obtain ⟨b', hb'⟩ := h j _ b
  refine ⟨(shiftNegShift Y k).inv ≫ b'⟦k⟧' ≫ ((G j).commShiftIso k).inv.app A, ?_⟩
  rw [Category.assoc, Category.assoc, ← (G j).commShiftIso_inv_naturality,
    ← Functor.map_comp_assoc, hb', hb]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  exact (Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _)

variable {G} in
/-- On values the third term of a distinguished triangle is exact. -/
theorem exists_lift_of_comp_map_eq_zero {A B D : S} {f : A ⟶ B} {g : B ⟶ D}
    {h : D ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang S) {j : J} {Y : E j}
    (a : Y ⟶ (G j).obj D) (ha : a ≫ (G j).map h = 0) : ∃ b, a = b ≫ (G j).map g :=
  Triangle.coyoneda_exact₃ _ ((G j).map_distinguished _ hT) a
    (((Category.assoc a ((G j).map h) (((G j).commShiftIso (1 : ℤ)).hom.app A)).symm.trans
      (congrArg (· ≫ _) ha)).trans zero_comp)

variable (P : ℕ → S)

/-- The differential from one translated term to the translate of the one before. -/
def shiftedD (d : ∀ n, P (n + 1) ⟶ P n) (s : ℕ) :
    (P (s + 1))⟦((s + 1 : ℕ) : ℤ)⟧ ⟶ (P s)⟦(s : ℤ)⟧⟦(1 : ℤ)⟧ :=
  (d s)⟦((s + 1 : ℕ) : ℤ)⟧' ≫
    (shiftFunctorAdd' S (s : ℤ) 1 ((s + 1 : ℕ) : ℤ) (Nat.cast_succ s).symm).hom.app (P s)

/-- A tower with telescope `x⟦1⟧` and cofibres the translated terms of a complex over `x`. -/
structure ResolutionTower (x : S) (d : ∀ n, P (n + 1) ⟶ P n) (e : P 0 ⟶ x) where
  /-- The stages. -/
  U : ℕ → S
  /-- The maps to the translate of `x`. -/
  γ : ∀ s, U s ⟶ x⟦(1 : ℤ)⟧
  /-- The steps. -/
  m : ∀ s, U s ⟶ U (s + 1)
  /-- The maps to the cofibres. -/
  p : ∀ s, U s ⟶ (P s)⟦(s : ℤ)⟧⟦(1 : ℤ)⟧
  /-- The connecting maps. -/
  q : ∀ s, (P (s + 1))⟦((s + 1 : ℕ) : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ (U s)⟦(1 : ℤ)⟧
  /-- The steps lie in distinguished triangles. -/
  triangle_mem : ∀ s, Triangle.mk (m s) (p (s + 1)) (q s) ∈ distTriang S
  /-- The steps commute with the maps to the translate of `x`. -/
  m_γ : ∀ s, m s ≫ γ (s + 1) = γ s
  /-- The first stage is the first term. -/
  isIso_p_zero : IsIso (p 0)
  /-- The first stage maps by the augmentation. -/
  γ_zero : γ 0 =
    p 0 ≫ (-((shiftFunctorZero' S ((0 : ℕ) : ℤ) Nat.cast_zero).hom.app (P 0) ≫ e)⟦(1 : ℤ)⟧' )
  /-- The composites of connecting maps are the differentials. -/
  q_p : ∀ s, q s ≫ (p s)⟦(1 : ℤ)⟧' = -(shiftedD P d s)⟦(1 : ℤ)⟧'
  /-- On values the maps to the translate of `x` split and the steps kill their kernels. -/
  exists_section : ∀ j, ∃ t : ∀ s, (G j).obj (x⟦(1 : ℤ)⟧) ⟶ (G j).obj (U s),
    (∀ s, t s ≫ (G j).map (γ s) = 𝟙 _) ∧ ∀ s, (G j).map (m s) = (G j).map (γ s) ≫ t (s + 1)

variable {P} {G} {x : S} {d : ∀ n, P (n + 1) ⟶ P n} {e : P 0 ⟶ x}

/-- One step: the cofibre of a map from a translated term, with the map from the next one. -/
theorem IsLevelwiseResolution.exists_step (h : IsLevelwiseResolution G x P d e) {s : ℕ} {K : S}
    {φ : (P s)⟦(s : ℤ)⟧ ⟶ K} (h₀ : (d s)⟦(s : ℤ)⟧' ≫ φ = 0) (hs : IsSplitEpiOnValues G φ)
    (he : IsExactOnValues G ((d s)⟦(s : ℤ)⟧' ) φ) :
    ∃ (K' : S) (k : K ⟶ K') (δ : K' ⟶ (P s)⟦(s : ℤ)⟧⟦(1 : ℤ)⟧)
      (φ' : (P (s + 1))⟦((s + 1 : ℕ) : ℤ)⟧ ⟶ K'),
      Triangle.mk φ k δ ∈ distTriang S ∧ φ' ≫ δ = shiftedD P d s ∧
      (d (s + 1))⟦((s + 1 : ℕ) : ℤ)⟧' ≫ φ' = 0 ∧ IsSplitEpiOnValues G φ' ∧
      IsExactOnValues G ((d (s + 1))⟦((s + 1 : ℕ) : ℤ)⟧' ) φ' := by
  obtain ⟨K', k, δ, hT⟩ := distinguished_cocone_triangle φ
  let a := shiftFunctorAdd' S (s : ℤ) 1 ((s + 1 : ℕ) : ℤ) (Nat.cast_succ s).symm
  have hD : shiftedD P d s = a.hom.app (P (s + 1)) ≫ ((d s)⟦(s : ℤ)⟧' )⟦(1 : ℤ)⟧' :=
    a.hom.naturality (d s)
  obtain ⟨φ', hφ'⟩ : ∃ φ', shiftedD P d s = φ' ≫ δ := Triangle.coyoneda_exact₁ _ hT _ (by
    change shiftedD P d s ≫ φ⟦(1 : ℤ)⟧' = 0
    rw [hD, Category.assoc, ← Functor.map_comp, h₀, Functor.map_zero, comp_zero])
  have hk : ∀ j, (G j).map k = 0 := fun j => by
    obtain ⟨b, hb⟩ := hs j _ (𝟙 _)
    rw [← Category.id_comp ((G j).map k), ← hb, Category.assoc, ← Functor.map_comp,
      show φ ≫ k = 0 from comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero, comp_zero]
  have hmono : ∀ j (Y : E j) (f : Y ⟶ (G j).obj K'), f ≫ (G j).map δ = 0 → f = 0 :=
    fun j Y f hf => by
      obtain ⟨g, rfl⟩ := exists_lift_of_comp_map_eq_zero hT f hf
      rw [hk, comp_zero]
  refine ⟨K', k, δ, φ', hT, hφ'.symm, ?_, fun j Y f => ?_, fun j Y f hf => ?_⟩
  · refine h.eq_zero _ _ _ _ fun j => hmono j _ _ ?_
    rw [← Functor.map_comp, Category.assoc, ← hφ', shiftedD, ← Category.assoc,
      ← Functor.map_comp, h.d_comp_d, Functor.map_zero, zero_comp, Functor.map_zero]
  · obtain ⟨f', hf'⟩ := (he.shift G 1) j Y (f ≫ (G j).map δ) (by
      rw [Category.assoc, ← Functor.map_comp,
        show δ ≫ φ⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT, Functor.map_zero,
        comp_zero])
    refine ⟨f' ≫ (G j).map (a.inv.app (P (s + 1))), sub_eq_zero.1 (hmono j Y _ ?_)⟩
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, ← hφ', hD, Iso.inv_hom_id_app_assoc, hf', sub_self]
  · refine ((h.exact_succ s).shift G _) j Y f ?_
    rw [← cancel_mono ((G j).map (a.hom.app (P s))), zero_comp, Category.assoc,
      ← Functor.map_comp, show _ ≫ a.hom.app (P s) = φ' ≫ δ from hφ', Functor.map_comp,
      reassoc_of% hf, zero_comp]

/-- **A levelwise resolution has a tower.** -/
theorem IsLevelwiseResolution.nonempty_resolutionTower [IsTriangulated S]
    (h : IsLevelwiseResolution G x P d e) : Nonempty (ResolutionTower G P x d e) := by
  let Stage (s : ℕ) := { K : Σ K : S, ((P s)⟦(s : ℤ)⟧ ⟶ K) // (d s)⟦(s : ℤ)⟧' ≫ K.2 = 0 ∧
    IsSplitEpiOnValues G K.2 ∧ IsExactOnValues G ((d s)⟦(s : ℤ)⟧' ) K.2 }
  let z := shiftFunctorZero' S ((0 : ℕ) : ℤ) Nat.cast_zero
  have hz : (d 0)⟦((0 : ℕ) : ℤ)⟧' ≫ z.hom.app (P 0) = z.hom.app (P 1) ≫ d 0 :=
    z.hom.naturality (d 0)
  have hzi : (z.inv.app (P 1)) ≫ (d 0)⟦((0 : ℕ) : ℤ)⟧' = d 0 ≫ z.inv.app (P 0) :=
    (z.inv.naturality (d 0)).symm
  have hst₀ : (d 0)⟦((0 : ℕ) : ℤ)⟧' ≫ z.hom.app (P 0) ≫ e = 0 ∧
      IsSplitEpiOnValues G (z.hom.app (P 0) ≫ e) ∧
      IsExactOnValues G ((d 0)⟦((0 : ℕ) : ℤ)⟧' ) (z.hom.app (P 0) ≫ e) := by
    refine ⟨by rw [reassoc_of% hz, h.d_comp, comp_zero], fun j Y f => ?_, fun j Y f hf => ?_⟩
    · obtain ⟨f', hf'⟩ := h.splitEpi j Y f
      refine ⟨f' ≫ (G j).map (z.inv.app (P 0)), ?_⟩
      rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc, hf']
    · obtain ⟨f', hf'⟩ := h.exact_zero j Y (f ≫ (G j).map (z.hom.app (P 0))) (by
        rw [Category.assoc, ← Functor.map_comp, hf])
      refine ⟨f' ≫ (G j).map (z.inv.app (P 1)), ?_⟩
      rw [Category.assoc, ← Functor.map_comp, hzi, Functor.map_comp, reassoc_of% hf',
        ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id, Category.comp_id]
  have hstep : ∀ s (K : Stage s), ∃ (K' : Stage (s + 1)) (k : K.1.1 ⟶ K'.1.1)
      (δ : K'.1.1 ⟶ (P s)⟦(s : ℤ)⟧⟦(1 : ℤ)⟧),
      Triangle.mk K.1.2 k δ ∈ distTriang S ∧ K'.1.2 ≫ δ = shiftedD P d s := fun s K => by
    obtain ⟨K', k, δ, φ', hT, hd, h'⟩ := h.exists_step K.2.1 K.2.2.1 K.2.2.2
    exact ⟨⟨⟨K', φ'⟩, h'⟩, k, δ, hT, hd⟩
  choose next k δ hT hd using hstep
  let st : ∀ s, Stage s := fun s => Nat.rec (motive := Stage) ⟨⟨x, _⟩, hst₀⟩ next s
  -- the composites of the steps, and their cofibres
  let c : ∀ s, x ⟶ (st (s + 1)).1.1 := fun s => Nat.rec
    (motive := fun s => x ⟶ (st (s + 1)).1.1) (k 0 (st 0))
    (fun s cs => cs ≫ k (s + 1) (st (s + 1))) s
  have hcone : ∀ s, ∃ (U : S) (β : (st (s + 1)).1.1 ⟶ U) (γ : U ⟶ x⟦(1 : ℤ)⟧),
      Triangle.mk (c s) β γ ∈ distTriang S := fun s => distinguished_cocone_triangle (c s)
  choose U' β' γ' hU' using hcone
  let cone : ∀ s, Σ' (U : S) (β : (st (s + 1)).1.1 ⟶ U) (γ : U ⟶ x⟦(1 : ℤ)⟧),
      Triangle.mk (c s) β γ ∈ distTriang S
    | 0 => ⟨_, δ 0 (st 0), _, rot_of_distTriang _ (hT 0 (st 0))⟩
    | s + 1 => ⟨_, β' (s + 1), γ' (s + 1), hU' (s + 1)⟩
  have o := fun s => Triangulated.someOctahedron (rfl : c s ≫ k (s + 1) (st (s + 1)) = c (s + 1))
    (cone s).2.2.2 (rot_of_distTriang _ (hT (s + 1) (st (s + 1)))) (cone (s + 1)).2.2.2
  let p : ∀ s, (cone s).1 ⟶ (P s)⟦(s : ℤ)⟧⟦(1 : ℤ)⟧
    | 0 => 𝟙 _
    | s + 1 => (o s).m₃
  have hβp : ∀ s, (cone s).2.1 ≫ p s = δ s (st s)
    | 0 => Category.comp_id _
    | s + 1 => (o s).comm₃
  refine ⟨{
    U := fun s => (cone s).1
    γ := fun s => (cone s).2.2.1
    m := fun s => (o s).m₁
    p := p
    q := fun s => (-(st (s + 1)).1.2⟦(1 : ℤ)⟧' ) ≫ (cone s).2.1⟦(1 : ℤ)⟧'
    triangle_mem := fun s => (o s).mem
    m_γ := fun s => (o s).comm₂
    isIso_p_zero := inferInstanceAs (IsIso (𝟙 _))
    γ_zero := (Category.id_comp _).symm
    q_p := fun s => by
      rw [Category.assoc, ← Functor.map_comp, hβp, Preadditive.neg_comp, ← Functor.map_comp]
      exact congrArg (fun f => -f⟦(1 : ℤ)⟧' ) (hd s (st s))
    exists_section := fun j => ?_ }⟩
  obtain ⟨b, hb⟩ := (hst₀.2.1.shift G 1) j ((G j).obj (x⟦(1 : ℤ)⟧)) (𝟙 _)
  let t : ∀ s, (G j).obj (x⟦(1 : ℤ)⟧) ⟶ (G j).obj (cone s).1 := fun s => Nat.rec
    (motive := fun s => (G j).obj (x⟦(1 : ℤ)⟧) ⟶ (G j).obj (cone s).1) (-b)
    (fun s ts => ts ≫ (G j).map (o s).m₁) s
  have ht : ∀ s, t s ≫ (G j).map (cone s).2.2.1 = 𝟙 _ := fun s => by
    induction s with
    | zero =>
      change (-b) ≫ (G j).map (-((z.hom.app (P 0) ≫ e)⟦(1 : ℤ)⟧' )) = 𝟙 _
      rw [Functor.map_neg, Preadditive.neg_comp_neg]
      exact hb
    | succ s ih =>
      change (t s ≫ (G j).map (o s).m₁) ≫ _ = _
      rw [Category.assoc, ← Functor.map_comp, (o s).comm₂]
      exact ih
  refine ⟨t, ht, fun s => ?_⟩
  obtain ⟨g, hg⟩ := exists_lift_of_comp_map_eq_zero (G := G) (cone s).2.2.2
    (𝟙 _ - (G j).map (cone s).2.2.1 ≫ t s) (by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ht, Category.comp_id, sub_self])
  have hk : (G j).map (k (s + 1) (st (s + 1))) = 0 := by
    obtain ⟨b, hb⟩ := (st (s + 1)).2.2.1 j _ (𝟙 _)
    rw [← Category.id_comp ((G j).map (k (s + 1) (st (s + 1)))), ← hb, Category.assoc,
      ← Functor.map_comp]
    have h0 : (st (s + 1)).1.2 ≫ k (s + 1) (st (s + 1)) = 0 :=
      comp_distTriang_mor_zero₁₂ _ (hT _ _)
    rw [h0, Functor.map_zero, comp_zero]
  have h0 : (𝟙 _ - (G j).map (cone s).2.2.1 ≫ t s) ≫ (G j).map (o s).m₁ = 0 := by
    rw [hg, Category.assoc, ← Functor.map_comp, (o s).comm₁, Functor.map_comp, hk, zero_comp,
      comp_zero]
  rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, Category.assoc] at h0
  exact h0

namespace ResolutionTower

variable (T : ResolutionTower G P x d e) [HasColimitsOfShape (Discrete ℕ) S]
  [∀ j, PreservesColimitsOfShape (Discrete ℕ) (G j)]

/-- One minus the steps, on the coproduct of the stages. -/
abbrev oneSubStep : ∐ T.U ⟶ ∐ T.U :=
  Sigma.desc fun s => Sigma.ι T.U s - T.m s ≫ Sigma.ι T.U (s + 1)

/-- One minus the steps has as cofibre the translate of `x`. -/
theorem exists_telescope (hG : ∀ {A B : S} (f : A ⟶ B), (∀ j, IsIso ((G j).map f)) → IsIso f) :
    ∃ δ : x⟦(1 : ℤ)⟧ ⟶ (∐ T.U)⟦(1 : ℤ)⟧,
      Triangle.mk T.oneSubStep (Sigma.desc T.γ) δ ∈ distTriang S := by
  obtain ⟨H, π, δ, hT⟩ := distinguished_cocone_triangle T.oneSubStep
  have hι : ∀ s, Sigma.ι T.U s ≫ π = T.m s ≫ Sigma.ι T.U (s + 1) ≫ π := fun s => by
    have := congrArg (Sigma.ι T.U s ≫ ·) (show T.oneSubStep ≫ π = 0 from
      comp_distTriang_mor_zero₁₂ _ hT)
    rw [comp_zero, ← Category.assoc, Sigma.ι_desc, Preadditive.sub_comp, sub_eq_zero,
      Category.assoc] at this
    exact this
  obtain ⟨v, hv⟩ : ∃ v, Sigma.desc T.γ = π ≫ v := Triangle.yoneda_exact₂ _ hT _ (by
    refine Sigma.hom_ext _ _ fun s => ?_
    change Sigma.ι T.U s ≫ T.oneSubStep ≫ Sigma.desc T.γ = Sigma.ι T.U s ≫ 0
    rw [comp_zero, ← Category.assoc, Sigma.ι_desc, Preadditive.sub_comp, Category.assoc,
      Sigma.ι_desc, Sigma.ι_desc, T.m_γ, sub_self])
  have hiso : IsIso v := hG v fun j => by
    obtain ⟨t, ht, hm⟩ := T.exists_section j
    let hc := isColimitCofanMkObjOfIsColimit (G j) T.U _ (coproductIsCoproduct T.U)
    have hext : ∀ {Y : E j} (a b : (G j).obj (∐ T.U) ⟶ Y),
        (∀ s, (G j).map (Sigma.ι T.U s) ≫ a = (G j).map (Sigma.ι T.U s) ≫ b) → a = b :=
      fun a b h => Cofan.IsColimit.hom_ext hc a b h
    have : Mono ((G j).map T.oneSubStep) := by
      let R : (G j).obj (∐ T.U) ⟶ (G j).obj (∐ T.U) := Cofan.IsColimit.desc hc fun s =>
        (G j).map (Sigma.ι T.U s) - (G j).map (T.γ s) ≫ t s ≫ (G j).map (Sigma.ι T.U s) -
          (G j).map (T.γ s) ≫ ∑ i ∈ Finset.range s, t i ≫ (G j).map (Sigma.ι T.U i)
      have hR : ∀ s, (G j).map (Sigma.ι T.U s) ≫ R =
          (G j).map (Sigma.ι T.U s) - (G j).map (T.γ s) ≫ t s ≫ (G j).map (Sigma.ι T.U s) -
            (G j).map (T.γ s) ≫ ∑ i ∈ Finset.range s, t i ≫ (G j).map (Sigma.ι T.U i) :=
        fun s => Cofan.IsColimit.fac hc _ s
      refine (SplitMono.mk R (hext _ _ fun s => ?_)).mono
      rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, Sigma.ι_desc,
        Functor.map_sub, Functor.map_comp, Preadditive.sub_comp, Category.assoc, hR, hR, hm]
      simp only [Category.assoc, Preadditive.comp_sub, reassoc_of% (ht (s + 1)),
        Finset.sum_range_succ, Preadditive.comp_add]
      abel
    have hepi : Epi ((G j).map π) := by
      refine (Triangle.mor₃_eq_zero_iff_epi₂ _ ((G j).map_distinguished _ hT)).1 ?_
      change (G j).map δ ≫ ((G j).commShiftIso (1 : ℤ)).hom.app _ = 0
      rw [← cancel_mono (((G j).map T.oneSubStep)⟦(1 : ℤ)⟧' ), zero_comp, Category.assoc,
        ← (G j).commShiftIso_hom_naturality, ← Functor.map_comp_assoc,
        show δ ≫ T.oneSubStep⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT,
        Functor.map_zero, zero_comp]
    let a : ∀ s, (G j).obj (x⟦(1 : ℤ)⟧) ⟶ (G j).obj H := fun s =>
      t s ≫ (G j).map (Sigma.ι T.U s ≫ π)
    have ha : ∀ s, a s = a 0 := fun s => by
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [← ih]
        simp only [a]
        rw [hι s, (G j).map_comp (T.m s), hm, Category.assoc, reassoc_of% (ht s)]
    have hγ : ∀ s, (G j).map (Sigma.ι T.U s) ≫ (G j).map π ≫ (G j).map v =
        (G j).map (T.γ s) := fun s => by
      rw [← Functor.map_comp, ← Functor.map_comp, ← hv, Sigma.ι_desc]
    refine ⟨a 0, ?_, ?_⟩
    · refine (cancel_epi ((G j).map π)).1 (hext _ _ fun s => ?_)
      rw [Category.comp_id, reassoc_of% (hγ s), ← ha (s + 1), ← Functor.map_comp, hι s,
        Functor.map_comp, hm, Category.assoc]
    · simp only [a]
      rw [Category.assoc, ← Functor.map_comp, Category.assoc, ← hv, Sigma.ι_desc, ht]
  refine ⟨inv v ≫ δ, isomorphic_distinguished _ hT _ ?_⟩
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso v).symm ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change Sigma.desc T.γ ≫ inv v = 𝟙 _ ≫ π
    rw [hv, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change (inv v ≫ δ) ≫ (𝟙 (∐ T.U))⟦(1 : ℤ)⟧' = inv v ≫ δ
    rw [Functor.map_id, Category.comp_id]

variable (hG : ∀ {A B : S} (f : A ⟶ B), (∀ j, IsIso ((G j).map f)) → IsIso f)
include hG

/-- Compatible maps out of the stages come from the translate of `x`. -/
theorem exists_comp_eq {M : S} (g : ∀ s, T.U s ⟶ M) (hg : ∀ s, T.m s ≫ g (s + 1) = g s) :
    ∃ f : x⟦(1 : ℤ)⟧ ⟶ M, ∀ s, T.γ s ≫ f = g s := by
  obtain ⟨δ, hT⟩ := T.exists_telescope hG
  obtain ⟨f, hf⟩ : ∃ f : x⟦(1 : ℤ)⟧ ⟶ M, Sigma.desc g = Sigma.desc T.γ ≫ f :=
    Triangle.yoneda_exact₂ _ hT (Sigma.desc g) (by
    refine Sigma.hom_ext _ _ fun s => ?_
    change Sigma.ι T.U s ≫ T.oneSubStep ≫ Sigma.desc g = Sigma.ι T.U s ≫ 0
    rw [comp_zero, ← Category.assoc, Sigma.ι_desc, Preadditive.sub_comp, Category.assoc,
      Sigma.ι_desc, Sigma.ι_desc, hg, sub_self])
  refine ⟨f, fun s => ?_⟩
  rw [← Sigma.ι_desc (p := T.γ) (b := s), Category.assoc, ← hf, Sigma.ι_desc]

/-- Without derived limit in the degree before, a map that vanishes on all stages is zero. -/
theorem eq_zero {M : S} (f : x⟦(1 : ℤ)⟧ ⟶ M⟦(1 : ℤ)⟧) (hf : ∀ s, T.γ s ≫ f = 0)
    (hM : ∀ y : ∀ s, T.U s ⟶ M, ∃ z : ∀ s, T.U s ⟶ M, ∀ s, z s - T.m s ≫ z (s + 1) = y s) :
    f = 0 := by
  obtain ⟨δ, hT⟩ := T.exists_telescope hG
  obtain ⟨b, hb⟩ : ∃ b, f = δ ≫ b := Triangle.yoneda_exact₃ _ hT f (by
    refine Sigma.hom_ext _ _ fun s => ?_
    change Sigma.ι T.U s ≫ Sigma.desc T.γ ≫ f = Sigma.ι T.U s ≫ 0
    rw [Sigma.ι_desc_assoc, hf, comp_zero])
  obtain ⟨y, rfl⟩ := (shiftFunctor S (1 : ℤ)).map_surjective b
  obtain ⟨z, hz⟩ := hM fun s => Sigma.ι T.U s ≫ y
  have hy : y = T.oneSubStep ≫ Sigma.desc z := Sigma.hom_ext _ _ fun s => by
    rw [← Category.assoc, Sigma.ι_desc, Preadditive.sub_comp, Category.assoc, Sigma.ι_desc,
      Sigma.ι_desc, hz]
  have h31 : δ ≫ T.oneSubStep⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  rw [hb, hy, Functor.map_comp, reassoc_of% h31, zero_comp]

end ResolutionTower

end CategoryTheory.Pretriangulated
