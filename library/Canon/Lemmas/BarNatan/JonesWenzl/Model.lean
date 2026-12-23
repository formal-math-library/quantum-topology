/-
Small models of complexes of formal direct sums, and the limit of a growing sequence of them.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Extension
import Canon.Lemmas.Homology.ContractibleRange

/-!
# Models with controlled summands

`BarNatan.HasModel G K` says that `K` is homotopy equivalent to a complex of finite length every
summand of which satisfies `G`.  It is preserved by homotopy equivalences, extensions and
additive functors.  `BarNatan.exists_modelLimit_of_sub` replaces the new parts of a growing
sequence of complexes by such models and takes the limit (`BarNatan.IsModelLimit`).
-/

open CategoryTheory

noncomputable section

namespace BarNatan

universe v u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] {c : ComplexShape ℤ}

open TwistedSum

/-- The functor that an additive functor induces on formal direct sums is additive. -/
theorem additive_mapMat {D : Type u'} [Category.{v} D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    F.mapMat_.Additive where
  map_add := by
    intro M N f g
    ext i j
    exact F.map_add

attribute [local instance] additive_mapMat

/-- `K` is homotopy equivalent to a complex of finite length every summand of which satisfies
`G` in its degree. -/
def HasModel (G : ℤ → C → Prop) (K : HomologicalComplex (Mat_ C) c) : Prop :=
  ∃ K' : HomologicalComplex (Mat_ C) c, Nonempty (HomotopyEquiv K K') ∧
    {i | Nonempty (K'.X i).ι}.Finite ∧ ∀ i x, G i ((K'.X i).X x)

namespace HasModel

variable {G G' : ℤ → C → Prop} {A B K L : HomologicalComplex (Mat_ C) c}

/-- A homotopy equivalent complex has the same models. -/
theorem of_homotopyEquiv (h : HasModel G K) (e : HomotopyEquiv K L) : HasModel G L := by
  obtain ⟨K', ⟨e'⟩, hfin, hG⟩ := h
  exact ⟨K', ⟨e.symm.trans e'⟩, hfin, hG⟩

/-- A weaker property of the summands. -/
theorem mono (h : HasModel G K) (hGG : ∀ i X, G i X → G' i X) : HasModel G' K := by
  obtain ⟨K', e, hfin, hG⟩ := h
  exact ⟨K', e, hfin, fun i x => hGG i _ (hG i x)⟩

/-- A complex of finite length is its own model. -/
theorem self (hfin : {i | Nonempty (K.X i).ι}.Finite) (hG : ∀ i x, G i ((K.X i).X x)) :
    HasModel G K :=
  ⟨K, ⟨HomotopyEquiv.refl K⟩, hfin, hG⟩

/-- **Models are closed under extensions.** -/
theorem of_splitting (s : Splitting A B K) (hA : HasModel G A) (hB : HasModel G B) :
    HasModel G K := by
  obtain ⟨A', ⟨eA⟩, hfA, hGA⟩ := hA
  obtain ⟨B', ⟨eB⟩, hfB, hGB⟩ := hB
  obtain ⟨t, ht⟩ := s.exists_replace eA eB
  refine ⟨twistedSum t, ht, (hfA.union hfB).subset ?_, fun i x => ?_⟩
  · rintro i ⟨x | x⟩
    · exact Or.inl ⟨x⟩
    · exact Or.inr ⟨x⟩
  · rcases x with x | x
    · exact hGA i x
    · exact hGB i x

/-- Models are carried along an additive functor on the summands. -/
theorem map {D : Type u'} [Category.{v} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {H : ℤ → D → Prop} (h : HasModel G K) (hGH : ∀ i X, G i X → H i (F.obj X)) :
    HasModel H ((F.mapMat_.mapHomologicalComplex c).obj K) := by
  obtain ⟨K', ⟨e⟩, hfin, hG⟩ := h
  exact ⟨(F.mapMat_.mapHomologicalComplex c).obj K', ⟨F.mapMat_.mapHomotopyEquiv e⟩, hfin,
    fun i x => hGH i _ (hG i x)⟩

end HasModel

/-- Two complexes are identified, differentials included, in the degrees of a set. -/
def AgreeOn (P Q : HomologicalComplex (Mat_ C) c) (U : Set ℤ) : Prop :=
  ∃ e : ∀ i ∈ U, P.X i ≅ Q.X i,
    ∀ i j (hi : i ∈ U) (hj : j ∈ U), P.d i j ≫ (e j hj).hom = (e i hi).hom ≫ Q.d i j

namespace AgreeOn

variable {P Q : HomologicalComplex (Mat_ C) c} {U V : Set ℤ}

/-- An additive functor on the summands preserves agreement. -/
theorem map {D : Type u'} [Category.{v} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (h : AgreeOn P Q U) :
    AgreeOn ((F.mapMat_.mapHomologicalComplex c).obj P)
      ((F.mapMat_.mapHomologicalComplex c).obj Q) U := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun i hi => F.mapMat_.mapIso (e i hi), fun i j hi hj => ?_⟩
  change F.mapMat_.map _ ≫ F.mapMat_.map _ = F.mapMat_.map _ ≫ F.mapMat_.map _
  rw [← Functor.map_comp, ← Functor.map_comp, he i j hi hj]

/-- **Contractibility on a range of degrees is seen on a slightly larger one.** -/
theorem isContractibleOn (h : AgreeOn P Q V) (hUV : ∀ i ∈ U, i ∈ V)
    (hnext : ∀ i ∈ U, c.Rel i (c.next i) → c.next i ∈ V)
    (hprev : ∀ i ∈ U, c.Rel (c.prev i) i → c.prev i ∈ V)
    (hQ : Q.IsContractibleOn U) : P.IsContractibleOn U := by
  classical
  obtain ⟨e, he⟩ := h
  obtain ⟨s, hs⟩ := hQ
  refine ⟨fun i j => if hij : i ∈ V ∧ j ∈ V then
    (e i hij.1).hom ≫ s i j ≫ (e j hij.2).inv else 0, fun i hi => ?_⟩
  have hiV := hUV i hi
  have h₁ : P.d i (c.next i) ≫ (if hij : c.next i ∈ V ∧ i ∈ V then
      (e _ hij.1).hom ≫ s (c.next i) i ≫ (e i hij.2).inv else 0) =
      (e i hiV).hom ≫ (Q.d i (c.next i) ≫ s (c.next i) i) ≫ (e i hiV).inv := by
    by_cases hr : c.Rel i (c.next i)
    · rw [dif_pos ⟨hnext i hi hr, hiV⟩, ← Category.assoc, he i _ hiV (hnext i hi hr)]
      simp only [Category.assoc]
    · simp [P.shape _ _ hr, Q.shape _ _ hr]
  have h₂ : (if hij : i ∈ V ∧ c.prev i ∈ V then
      (e i hij.1).hom ≫ s i (c.prev i) ≫ (e _ hij.2).inv else 0) ≫ P.d (c.prev i) i =
      (e i hiV).hom ≫ (s i (c.prev i) ≫ Q.d (c.prev i) i) ≫ (e i hiV).inv := by
    by_cases hr : c.Rel (c.prev i) i
    · have hp := hprev i hi hr
      have hd : (e _ hp).inv ≫ P.d (c.prev i) i = Q.d (c.prev i) i ≫ (e i hiV).inv := by
        rw [Iso.eq_comp_inv, Category.assoc, he _ i hp hiV, Iso.inv_hom_id_assoc]
      rw [dif_pos ⟨hiV, hp⟩]
      simp only [Category.assoc, hd]
    · simp [P.shape _ _ hr, Q.shape _ _ hr]
  rw [HomologicalComplex.nullHomotopicMap_f_apply, h₁, h₂, ← Preadditive.comp_add,
    ← Preadditive.add_comp, ← HomologicalComplex.nullHomotopicMap_f_apply, hs i hi,
    Category.id_comp, Iso.hom_inv_id]

end AgreeOn

/-- The projection of a twisted sum is invertible in a degree where the subcomplex has no
summand. -/
theorem isIso_proj_f {A B : HomologicalComplex (Mat_ C) c} (t : Twist A B) (i : ℤ)
    [IsEmpty (A.X i).ι] : IsIso ((proj t).f i) := by
  let r : B.X i ⟶ sumObj (A.X i) (B.X i) := fun x y =>
    Sum.rec (motive := fun y => (B.X i).X x ⟶ (sumObj (A.X i) (B.X i)).X y)
      (fun y => isEmptyElim y) (fun y => (𝟙 (B.X i) : Mat_.Hom _ _) x y) y
  refine ⟨r, ?_, ?_⟩
  · change _ ≫ r = 𝟙 (sumObj (A.X i) (B.X i))
    rw [← triHom_id]
    ext x y
    rcases x with x | x
    · exact isEmptyElim x
    · rcases y with y | y
      · exact isEmptyElim y
      · exact congrFun (congrFun (Category.id_comp (𝟙 (B.X i))) x) y
  · ext x y
    change ∑ w : (A.X i).ι ⊕ (B.X i).ι, _ = _
    rw [Fintype.sum_sum_type]
    refine (congrArg (· + _) (Finset.sum_eq_zero fun w _ => isEmptyElim w)).trans
      ((zero_add _).trans ?_)
    exact congrFun (congrFun (Category.id_comp (𝟙 (B.X i))) x) y

/-- A member of the sequence with every new part so far replaced. -/
structure Stage (X₀ : HomologicalComplex (Mat_ C) c) where
  /-- The replaced complex. -/
  cx : HomologicalComplex (Mat_ C) c
  /-- It is homotopy equivalent to the member of the sequence. -/
  equiv : HomotopyEquiv X₀ cx

/-- What the limit of a growing sequence `X` with new parts of types `G` provides: a property that
the new parts have only finitely often holds for finitely many summands; every summand comes from
`X 0` or has some `G k`; the summands outside a property shared by all new parts are those of
`X 0`; and on every range of degrees `≥ m` the limit agrees with a complex homotopy equivalent to
every late member of the sequence. -/
structure IsModelLimit (X : ℕ → HomologicalComplex (Mat_ C) c) (G : ℕ → ℤ → C → Prop)
    (P : HomologicalComplex (Mat_ C) c) : Prop where
  /-- The origin of every summand. -/
  summand : ∀ i x, (∃ x₀, (P.X i).X x = ((X 0).X i).X x₀) ∨ ∃ k, G k i ((P.X i).X x)
  /-- Properties of finitely many new parts hold for finitely many summands. -/
  finite : ∀ S : ℤ → C → Prop, (∃ K : ℕ, ∀ k, K ≤ k → ∀ i Y, G k i Y → ¬ S i Y) →
    {z : Σ i, (P.X i).ι | S z.1 ((P.X z.1).X z.2)}.Finite
  /-- The summands that are in no new part are those of the first member. -/
  rest : ∀ T : ℤ → C → Prop, (∀ k i Y, G k i Y → T i Y) → ∀ i,
    ∃ e : {x // ¬ T i ((P.X i).X x)} ≃ {x // ¬ T i (((X 0).X i).X x)},
      ∀ x, (P.X i).X x.1 = ((X 0).X i).X (e x).1
  /-- Agreement with the late members in the high degrees. -/
  agree : ∀ m : ℤ, ∃ K : ℕ, ∀ k, K ≤ k → ∃ X' : HomologicalComplex (Mat_ C) c,
    Nonempty (HomotopyEquiv (X k) X') ∧ AgreeOn P X' (Set.Ici m)

/-- The limit of replaced stages, each made of the one before and a new part, is a model
limit. -/
theorem isModelLimit_limit {X : ℕ → HomologicalComplex (Mat_ C) c} {G : ℕ → ℤ → C → Prop}
    (S : ∀ k, Stage (X k)) (h₀ : ∀ i (x : ((S 0).cx.X i).ι),
      ∃ x₀, ((S 0).cx.X i).X x = ((X 0).X i).X x₀)
    (e₀ : ∀ T : ℤ → C → Prop, ∀ i, ∃ e : {x // ¬ T i (((S 0).cx.X i).X x)} ≃
      {x // ¬ T i (((X 0).X i).X x)}, ∀ x, ((S 0).cx.X i).X x.1 = ((X 0).X i).X (e x).1)
    (hfin : ∀ k, {i | Nonempty ((S k).cx.X i).ι}.Finite)
    (new : ℕ → ℤ → Type) (φ : ∀ k i, ((S (k + 1)).cx.X i).ι ≃ ((S k).cx.X i).ι ⊕ new k i)
    (hold : ∀ k i x, ((S (k + 1)).cx.X i).X ((φ k i).symm (Sum.inl x)) = ((S k).cx.X i).X x)
    (hnew : ∀ k i y, G k i (((S (k + 1)).cx.X i).X ((φ k i).symm (Sum.inr y))))
    (N : ℤ → ℕ) (hN : ∀ {m i : ℤ}, m ≤ i → N i ≤ N m)
    (e : ∀ i k, N i ≤ k → ((S k).cx.X i ≅ (S (k + 1)).cx.X i))
    (he : ∀ i j k (hi : N i ≤ k) (hj : N j ≤ k),
      (S k).cx.d i j ≫ (e j k hj).hom = (e i k hi).hom ≫ (S (k + 1)).cx.d i j) :
    IsModelLimit X G (Stabilising.limit (K := fun k => (S k).cx) N e he) := by
  classical
  have step : ∀ k i (x : ((S (k + 1)).cx.X i).ι),
      (∃ y, ((S (k + 1)).cx.X i).X x = ((S k).cx.X i).X y) ∨
        G k i (((S (k + 1)).cx.X i).X x) := by
    intro k i x
    obtain ⟨y | y, rfl⟩ := (φ k i).symm.surjective x
    · exact Or.inl ⟨y, hold k i y⟩
    · exact Or.inr (hnew k i y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have key : ∀ k i (x : ((S k).cx.X i).ι),
        (∃ x₀, ((S k).cx.X i).X x = ((X 0).X i).X x₀) ∨ ∃ l, G l i (((S k).cx.X i).X x) := by
      intro k
      induction k with
      | zero => exact fun i x => Or.inl (h₀ i x)
      | succ k ih =>
        intro i x
        rcases step k i x with ⟨y, hy⟩ | h
        · rw [hy]
          exact ih i y
        · exact Or.inr ⟨k, h⟩
    exact fun i x => key (N i) i x
  · rintro P ⟨K, hK⟩
    have key : ∀ k i (x : ((S k).cx.X i).ι), P i (((S k).cx.X i).X x) →
        ∃ l ≤ K, Nonempty ((S l).cx.X i).ι := by
      intro k
      induction k with
      | zero => exact fun i x _ => ⟨0, Nat.zero_le _, ⟨x⟩⟩
      | succ k ih =>
        intro i x hx
        by_cases hk : k + 1 ≤ K
        · exact ⟨k + 1, hk, ⟨x⟩⟩
        rcases step k i x with ⟨y, hy⟩ | h
        · exact ih i y (hy ▸ hx)
        · exact absurd hx (hK k (by omega) i _ h)
    let D : Set ℤ := ⋃ l ∈ Finset.range (K + 1), {i | Nonempty ((S l).cx.X i).ι}
    have hD : D.Finite := (Finset.range (K + 1)).finite_toSet.biUnion fun l _ => hfin l
    refine (hD.biUnion fun i _ => Set.finite_range (Sigma.mk i)).subset ?_
    rintro ⟨i, x⟩ hx
    obtain ⟨l, hl, h⟩ := key (N i) i x hx
    exact Set.mem_biUnion (Set.mem_biUnion (Finset.mem_range.2 (by omega)) h) ⟨x, rfl⟩
  · intro T hT i
    have key : ∀ k, ∃ g : {x // ¬ T i (((S k).cx.X i).X x)} ≃ {x // ¬ T i (((X 0).X i).X x)},
        ∀ x, ((S k).cx.X i).X x.1 = ((X 0).X i).X (g x).1 := by
      intro k
      induction k with
      | zero => exact e₀ T i
      | succ k ih =>
        obtain ⟨g, hg⟩ := ih
        have hr : ∀ y, T i (((S (k + 1)).cx.X i).X ((φ k i).symm (Sum.inr y))) :=
          fun y => hT k i _ (hnew k i y)
        let inj : {x // ¬ T i (((S k).cx.X i).X x)} →
            {x // ¬ T i (((S (k + 1)).cx.X i).X x)} :=
          fun x => ⟨(φ k i).symm (Sum.inl x.1), by rw [hold]; exact x.2⟩
        have hbij : Function.Bijective inj := by
          refine ⟨fun x y h => Subtype.ext (Sum.inl.inj
            ((φ k i).symm.injective (congrArg Subtype.val h))), fun x => ?_⟩
          obtain ⟨y | y, hy⟩ := (φ k i).symm.surjective x.1
          · exact ⟨⟨y, by rw [← hold, hy]; exact x.2⟩, Subtype.ext hy⟩
          · exact absurd (hr y) (hy ▸ x.2)
        let E := Equiv.ofBijective inj hbij
        refine ⟨E.symm.trans g, fun x => ?_⟩
        obtain ⟨y, rfl⟩ := E.surjective x
        rw [Equiv.trans_apply, Equiv.symm_apply_apply]
        exact (hold k i y.1).trans (hg y)
    exact key (N i)
  · intro m
    refine ⟨N m, fun k hk => ⟨(S k).cx, ⟨(S k).equiv⟩,
      fun i hi => Stabilising.stageIso N e i ((hN hi).trans hk), fun i j hi hj => ?_⟩⟩
    refine (congrArg (· ≫ _)
      (Stabilising.limit_d N e he ((hN hi).trans hk) ((hN hj).trans hk))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))

section Limit

variable {X Q : ℕ → HomologicalComplex (Mat_ C) c} {G : ℕ → ℤ → C → Prop}

/-- **The model limit of a sequence that grows by subcomplexes**: every member is a quotient of
the next. -/
theorem exists_modelLimit_of_sub (s : ∀ k, Splitting (Q k) (X k) (X (k + 1)))
    (hQ : ∀ k, HasModel (G k) (Q k)) (h₀ : {i | Nonempty ((X 0).X i).ι}.Finite)
    (deep : ∀ m : ℤ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ i, m ≤ i → ∀ Y, ¬ G k i Y) :
    ∃ P, IsModelLimit X G P := by
  classical
  choose Q' eQ hQfin hQG using hQ
  let nx : ∀ k (T : Stage (X k)), ∃ t : Twist (Q' k) T.cx,
      Nonempty (HomotopyEquiv (X (k + 1)) (twistedSum t)) :=
    fun k T => (s k).exists_replace (eQ k).some T.equiv
  let S : ∀ k, Stage (X k) := fun k => Nat.rec (motive := fun k => Stage (X k))
    ⟨X 0, HomotopyEquiv.refl _⟩
    (fun k T => ⟨twistedSum (nx k T).choose, (nx k T).choose_spec.some⟩) k
  let t : ∀ k, Twist (Q' k) (S k).cx := fun k => (nx k (S k)).choose
  let N : ℤ → ℕ := fun i => Nat.find (deep i)
  have hN : ∀ {m i : ℤ}, m ≤ i → N i ≤ N m := fun {m i} h =>
    Nat.find_le fun k hk j hj => Nat.find_spec (deep m) k hk j (h.trans hj)
  have hiso : ∀ i k, N i ≤ k → IsIso ((proj (t k)).f i) := fun i k hk =>
    haveI : IsEmpty ((Q' k).X i).ι :=
      ⟨fun x => Nat.find_spec (deep i) k hk i le_rfl _ (hQG k i x)⟩
    isIso_proj_f (t k) i
  have hfin : ∀ k, {i | Nonempty ((S k).cx.X i).ι}.Finite := by
    intro k
    induction k with
    | zero => exact h₀
    | succ k ih =>
      refine ((hQfin k).union ih).subset ?_
      rintro i ⟨x | x⟩
      exacts [Or.inl ⟨x⟩, Or.inr ⟨x⟩]
  refine ⟨_, isModelLimit_limit S (fun i x => ⟨x, rfl⟩) (fun T i => ⟨Equiv.refl _, fun _ => rfl⟩)
    hfin (fun k i => ((Q' k).X i).ι) (fun k i => Equiv.sumComm _ _) (fun _ _ _ => rfl)
    (fun k i y => hQG k i y) N hN
    (fun i k h => haveI := hiso i k h; (asIso ((proj (t k)).f i)).symm) fun i j k hi hj => ?_⟩
  have := hiso i k hi
  have := hiso j k hj
  change (S k).cx.d i j ≫ inv ((proj (t k)).f j) =
    inv ((proj (t k)).f i) ≫ (twistedSum (t k)).d i j
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact (proj (t k)).comm i j

end Limit

end BarNatan

end
