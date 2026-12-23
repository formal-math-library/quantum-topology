import Canon.AlgebraicTopology.Operad.Bimodule

universe u

open CategoryTheory Topology SigmaObject

namespace ComplementaryLemmas.OperadBimodule

instance (K L : CompHaus.{u}) : IsGeneratedBy (fun K : CompHaus.{u} ↦ (K : Type u)) (K × L) :=
  inferInstanceAs (IsGeneratedBy (fun K : CompHaus.{u} ↦ (K : Type u)) (CompHaus.of (K × L)))

instance {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] :
    IsGeneratedBy (fun K : CompHaus.{u} ↦ (K : Type u)) X where
  continuous_equiv_symm := continuous_from_uCompactlyGeneratedSpace _ fun S f ↦
    (WithGeneratedByTopology.equivSymmAsContinuousMapGeneratedBy
      (fun K : CompHaus.{u} ↦ (K : Type u)) X).prop (i := S) f

section Quotient

variable {ι : Type*} {P : ι → Type u} {Q T : Type u} [∀ i, TopologicalSpace (P i)]
  [∀ i, IsGeneratedBy (fun K : CompHaus.{u} ↦ (K : Type u)) (P i)] [TopologicalSpace Q]
  [TopologicalSpace T] {q : ∀ i, P i → Q}

/-- Let `Q` be a quotient of a disjoint union of compactly generated spaces `P i`. A map on `Q × W`
is continuous for the compactly generated product when its composites on `P i × W` are. -/
theorem kContinuous_of_isQuotientMap (hq : IsQuotientMap fun z : Σ i, P i ↦ q z.1 z.2) {W : Type u}
    [TopologicalSpace W] {F : Q × W → T}
    (h : ∀ i, KContinuous.{u} fun z : P i × W ↦ F (q i z.1, z.2)) : KContinuous.{u} F := by
  let X := fun K : CompHaus.{u} ↦ (K : Type u)
  let h' (i : ι) : ContinuousMapGeneratedBy X (W × P i) T :=
    ⟨fun z ↦ F (q i z.2, z.1), (h i).comp continuous_swap.continuousGeneratedBy⟩
  have hF : ∀ y : Q, ContinuousGeneratedBy X fun w : W ↦ F (y, w) := fun y ↦ by
    obtain ⟨⟨i, p⟩, rfl⟩ := hq.surjective y
    exact (ContinuousMapGeneratedBy.curryEquiv (h' i) p).prop
  let G : Q → ContinuousMapGeneratedBy X W T := fun y ↦ ⟨_, hF y⟩
  have hG : Continuous G := by
    refine hq.continuous_iff.2 (continuous_sigma fun i ↦ ?_)
    rw [IsGeneratedBy.continuous_iff X]
    exact (ContinuousMapGeneratedBy.curryEquiv (h' i)).prop
  exact (ContinuousMapGeneratedBy.curryEquiv.symm ⟨G, hG.continuousGeneratedBy⟩).prop.comp
    continuous_swap.continuousGeneratedBy

/-- Let `Q` be a quotient of a disjoint union of compactly generated spaces `P i`. A map on `Qᵏ × W`
is continuous for the compactly generated product when its composites on all the products
`P i₁ × ⋯ × P iₖ × W` are. -/
theorem kContinuous_of_isQuotientMap_pi (hq : IsQuotientMap fun z : Σ i, P i ↦ q z.1 z.2) {k : ℕ}
    {W : Type u} [TopologicalSpace W] {F : (Fin k → Q) × W → T}
    (h : ∀ js : Fin k → ι,
      KContinuous.{u} fun z : (∀ i, P (js i)) × W ↦ F (fun i ↦ q (js i) (z.1 i), z.2)) :
    KContinuous.{u} F := by
  induction k generalizing W with
  | zero =>
    have hc : Continuous fun z : (Fin 0 → Q) × W ↦
        ((fun i ↦ i.elim0 : ∀ i : Fin 0, P (Fin.elim0 i)), z.2) := by fun_prop
    have e : F = (fun z : (∀ i : Fin 0, P (Fin.elim0 i)) × W ↦
        F (fun i ↦ q (Fin.elim0 i) (z.1 i), z.2)) ∘ fun z ↦ (fun i ↦ i.elim0, z.2) :=
      funext fun z ↦ congrArg F (Prod.ext (Subsingleton.elim _ _) rfl)
    rw [e]
    exact (h Fin.elim0).comp hc.continuousGeneratedBy
  | succ k ih =>
    have h2 : KContinuous.{u} fun z : Q × ((Fin k → Q) × W) ↦ F (Fin.cons z.1 z.2.1, z.2.2) := by
      refine kContinuous_of_isQuotientMap hq fun n ↦ ?_
      have h1 : KContinuous.{u} fun z : (Fin k → Q) × (P n × W) ↦
          F (Fin.cons (q n z.2.1) z.1, z.2.2) := by
        refine ih (F := fun z : (Fin k → Q) × (P n × W) ↦ F (Fin.cons (q n z.2.1) z.1, z.2.2))
          fun js ↦ ?_
        have hc : Continuous fun z : (∀ i, P (js i)) × (P n × W) ↦
            ((Fin.cons z.2.1 z.1 : ∀ i, P ((Fin.cons n js : Fin (k + 1) → ι) i)), z.2.2) := by
          refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (by fun_prop)
          induction i using Fin.cases with
          | zero => exact continuous_fst.comp continuous_snd
          | succ i => exact (continuous_apply i).comp continuous_fst
        have e : (fun z : (∀ i, P (js i)) × (P n × W) ↦
            F ((Fin.cons (q n z.2.1) fun i ↦ q (js i) (z.1 i) : Fin (k + 1) → Q), z.2.2)) =
            (fun z : (∀ i, P ((Fin.cons n js : Fin (k + 1) → ι) i)) × W ↦
              F (fun i ↦ q _ (z.1 i), z.2)) ∘ fun z ↦ (Fin.cons z.2.1 z.1, z.2.2) :=
          funext fun z ↦ congrArg F (Prod.ext (funext fun i ↦ Fin.cases rfl (fun i ↦ rfl) i) rfl)
        rw [e]
        exact (h _).comp hc.continuousGeneratedBy
      have hc : Continuous fun z : P n × ((Fin k → Q) × W) ↦ (z.2.1, (z.1, z.2.2)) := by fun_prop
      exact h1.comp hc.continuousGeneratedBy
    have hc : Continuous fun z : (Fin (k + 1) → Q) × W ↦ (z.1 0, (Fin.tail z.1, z.2)) := by
      unfold Fin.tail; fun_prop
    have e : F = (fun z : Q × ((Fin k → Q) × W) ↦ F (Fin.cons z.1 z.2.1, z.2.2)) ∘ fun z ↦
        (z.1 0, (Fin.tail z.1, z.2)) :=
      funext fun z ↦ congrArg F (Prod.ext (Fin.cons_self_tail z.1).symm rfl)
    rw [e]
    exact h2.comp hc.continuousGeneratedBy

end Quotient

section Induced

/-- A function of finitely many variables that does not see the relation `R` in one variable at a
time depends on the classes of the variables alone. -/
theorem eq_of_quot_mk_eq {ι α β : Type*} [Fintype ι] [DecidableEq ι] {R : α → α → Prop}
    (f : (ι → α) → β) (h : ∀ v i x y, R x y → f (Function.update v i x) = f (Function.update v i y))
    {v w : ι → α} (hv : ∀ i, Quot.mk R (v i) = Quot.mk R (w i)) : f v = f w := by
  have key : ∀ s : Finset ι, f (s.piecewise w v) = f v := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert j s hj ih =>
      rw [Finset.piecewise_insert, ← ih]
      have := congrArg (Quot.lift (fun x ↦ f (Function.update (s.piecewise w v) j x))
        fun x y ↦ h _ j x y) (hv j)
      exact this.symm.trans (congrArg f (Function.update_eq_self_iff.2 (by simp [hj])))
  rw [← key Finset.univ, Finset.piecewise_univ]

variable {A : SigmaObject.{u}} {hA : A.CompMonoid} {M : SigmaObject.{u}}

/-- `[c; y] = [c'; y']` in `F_M(X)` just when the one is the other relabelled. -/
theorem analyticMk_eq_iff {X : TopCat.{u}} {m n : ℕ} {c : M.obj m} {y : Fin m → X} {c' : M.obj n}
    {y' : Fin n → X} : analyticMk M c y = analyticMk M c' y' ↔
      ∃ e : Fin n ≃ Fin m, c = M.relabel e c' ∧ y' = y ∘ e := by
  refine ⟨fun h ↦ ?_, fun ⟨e, h, h'⟩ ↦ Quot.sound ⟨e, h, h'⟩⟩
  have h' := Quot.eqvGen_exact h
  have hr : Equivalence fun a b : Σ n, M.obj n × (Fin n → X) ↦
      ∃ e : Fin b.1 ≃ Fin a.1, a.2.1 = M.relabel e b.2.1 ∧ b.2.2 = a.2.2 ∘ e := by
    refine ⟨fun a ↦ ⟨.refl _, (M.relabel_refl _).symm, rfl⟩, ?_, ?_⟩
    · rintro a b ⟨e, h, h'⟩
      refine ⟨e.symm, ?_, ?_⟩
      · rw [h, ← M.relabel_trans, Equiv.self_trans_symm, M.relabel_refl]
      · rw [h', Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    · rintro a b c ⟨e, h, h'⟩ ⟨f, g, g'⟩
      exact ⟨f.trans e, by rw [h, g, M.relabel_trans], by rw [g', h']; rfl⟩
  exact hr.eqvGen_iff.1 h'

/-- The relabelling of the blocks of a generator `[a; d₁, …, dₖ]` of `A ∘ M`. -/
theorem compositionMk_relabel {k : ℕ} {js js' : Fin k → ℕ} (a : A.obj k) (d : ∀ i, M.obj (js' i))
    (e : ∀ i, Fin (js' i) ≃ Fin (js i)) :
    compositionMk js a (fun i ↦ M.relabel (e i) (d i)) (.refl _) =
      compositionMk js' a d (finSigmaFinEquiv.symm.trans
        ((Equiv.sigmaCongrRight e).trans finSigmaFinEquiv)) :=
  Quot.sound ⟨_, ⟨.refl _, e, rfl, (A.relabel_refl a).symm, fun _ ↦ rfl⟩, rfl⟩

/-- The tuple `(y₁, …, yₖ)` of the points of `X` in a tuple of pairs `(mᵢ, yᵢ)`. -/
def concat {X : Type u} {k : ℕ} (p : Fin k → Σ n, M.obj n × (Fin n → X)) : Fin (∑ i, (p i).1) → X :=
  fun s ↦ (p (finSigmaFinEquiv.symm s).1).2.2 (finSigmaFinEquiv.symm s).2

theorem concat_apply {X : Type u} {k : ℕ} (p : Fin k → Σ n, M.obj n × (Fin n → X)) (i : Fin k)
    (l : Fin (p i).1) : concat p (finSigmaFinEquiv ⟨i, l⟩) = (p i).2.2 l :=
  congrArg (fun s : Σ i, Fin (p i).1 ↦ (p s.1).2.2 s.2)
    (finSigmaFinEquiv.symm_apply_apply (⟨i, l⟩ : Σ i, Fin (p i).1))

variable (B : CompMonoid.Bimodule hA M) {X : TopCat.{u}} (θ : hA.Algebra X)

/-- `[ℓ(a; m₁, …, mₖ); y₁, …, yₖ]` for representatives `(mᵢ, yᵢ)` of points of `M ∘_A (X)`. -/
def inducedAct {k : ℕ} (a : A.obj k) (p : Fin k → Σ n, M.obj n × (Fin n → X)) : B.induced θ :=
  Quot.mk _ (analyticMk M (B.left.app _ (compositionMk (fun i ↦ (p i).1) a (fun i ↦ (p i).2.1)
    (.refl _))) (concat p))

theorem inducedAct_congr {k : ℕ} (a : A.obj k) {p p' : Fin k → Σ n, M.obj n × (Fin n → X)}
    (h : ∀ i, analyticMk M (p i).2.1 (p i).2.2 = analyticMk M (p' i).2.1 (p' i).2.2) :
    inducedAct B θ a p = inducedAct B θ a p' := by
  choose e h h' using fun i ↦ analyticMk_eq_iff.1 (h i)
  refine congrArg (Quot.mk _) (analyticMk_eq_iff.2 ⟨finSigmaFinEquiv.symm.trans
        ((Equiv.sigmaCongrRight e).trans finSigmaFinEquiv), ?_, ?_⟩)
  · simp only [h]
    rw [compositionMk_relabel, ← B.left.map_relabel]
    rfl
  · funext s
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective s
    simp [concat_apply, h']

/-- The relation between representatives of a point of `M ∘_A (X)` is reflexive: act by units. -/
theorem inducedRel_refl (x : (analytic.obj M).obj X) : B.inducedRel θ x x := by
  induction x using Quot.ind with | mk x => ?_
  obtain ⟨n, m, y⟩ := x
  refine ⟨n, fun _ ↦ 1, m, fun _ ↦ hA.one.app 1 ⟨⟨⟩, rfl⟩,
    y ∘ ((Equiv.sigmaUnique (Fin n) fun _ ↦ Fin 1).symm.trans finSigmaFinEquiv).symm, ?_, ?_⟩
  · rw [B.right_one]
    refine (analyticMk_eq_iff.2 ⟨(Equiv.sigmaUnique (Fin n) fun _ ↦ Fin 1).symm.trans
      finSigmaFinEquiv, rfl, ?_⟩).symm
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  · refine congrArg (analyticMk M m) (funext fun i ↦ ?_)
    rw [θ.act_one]
    simp

/-- The reindexing of the blocks in the associativity laws. -/
def assocEquiv {k : ℕ} (js : Fin k → ℕ) (ls : Fin (∑ i, js i) → ℕ) :
    Fin (∑ i, ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩)) ≃ Fin (∑ s, ls s) :=
  (finSigmaFinEquiv (n := fun i ↦ ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans
    ((Equiv.sigmaCongrRight fun i ↦
      (finSigmaFinEquiv (n := fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩))).symm).trans
      ((Equiv.sigmaAssoc fun i l ↦ Fin (ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans
      ((Equiv.sigmaCongrLeft (β := fun m ↦ Fin (ls m)) finSigmaFinEquiv).trans finSigmaFinEquiv)))

theorem assocEquiv_apply {k : ℕ} (js : Fin k → ℕ) (ls : Fin (∑ i, js i) → ℕ) (i : Fin k)
    (l : Fin (js i)) (t : Fin (ls (finSigmaFinEquiv ⟨i, l⟩))) :
    assocEquiv js ls (finSigmaFinEquiv ⟨i, finSigmaFinEquiv ⟨l, t⟩⟩) =
      finSigmaFinEquiv ⟨finSigmaFinEquiv ⟨i, l⟩, t⟩ := by
  simp [assocEquiv, Equiv.sigmaAssoc]

/-- Families indexed by pairs `(i, l)` come from families indexed by the concatenation. -/
theorem exists_eq_finSigmaFinEquiv {k : ℕ} {n : Fin k → ℕ} (F : Fin (∑ i, n i) → Type*)
    (f : ∀ i l, F (finSigmaFinEquiv ⟨i, l⟩)) :
    ∃ g : ∀ s, F s, f = fun i l ↦ g (finSigmaFinEquiv ⟨i, l⟩) :=
  ⟨Equiv.piCongrLeft F finSigmaFinEquiv fun s ↦ f s.1 s.2, funext fun i ↦ funext fun l ↦
    (Equiv.piCongrLeft_apply_apply F finSigmaFinEquiv (fun s ↦ f s.1 s.2) ⟨i, l⟩).symm⟩

/-- `[ℓ(a; m₁, …, mₖ); y₁, …, yₖ]` does not see the relation in the variables. -/
theorem inducedAct_eq {k : ℕ} (a : A.obj k) {p p' : Fin k → Σ n, M.obj n × (Fin n → X)}
    (h : ∀ i, B.inducedRel θ (analyticMk M (p i).2.1 (p i).2.2)
      (analyticMk M (p' i).2.1 (p' i).2.2)) : inducedAct B θ a p = inducedAct B θ a p' := by
  choose n js m b y hx hx' using h
  obtain ⟨ls, rfl⟩ := exists_eq_finSigmaFinEquiv (fun _ ↦ ℕ) js
  obtain ⟨b, rfl⟩ := exists_eq_finSigmaFinEquiv (fun s ↦ A.obj (ls s)) b
  rw [inducedAct_congr B θ a (p' := fun i ↦ ⟨_, _, y i⟩) hx,
    inducedAct_congr B θ a (p' := fun i ↦ ⟨n i, m i, _⟩) hx']
  have h1 : B.right.app _ (compositionMk ls (B.left.app _ (compositionMk n a m (.refl _))) b
    (.refl _)) = M.relabel (assocEquiv n ls) _ := B.left_right n ls a m b
  refine (congrArg (Quot.mk _) (analyticMk_eq_iff.2 ⟨(assocEquiv n ls).symm, ?_, rfl⟩)).trans
    ((Quot.sound ⟨_, ls, _, b, concat (fun i ↦ ⟨_, _, y i⟩) ∘ (assocEquiv n ls).symm, rfl,
      rfl⟩).trans (congrArg (Quot.mk _) (congrArg (analyticMk M _) (funext fun s ↦ ?_))))
  · rw [h1, ← M.relabel_trans, Equiv.self_trans_symm, M.relabel_refl]
  · obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective s
    rw [concat_apply]
    refine congrArg (θ.act _) (funext fun t ↦ ?_)
    rw [Function.comp_apply, ← assocEquiv_apply, Equiv.symm_apply_apply, concat_apply]

/-- `[ℓ(a; m₁, …, mₖ); y₁, …, yₖ]` depends on the points `[mᵢ; yᵢ]` of `M ∘_A (X)` alone. -/
theorem inducedAct_eq_of_mk_eq {k : ℕ} (a : A.obj k) {p p' : Fin k → Σ n, M.obj n × (Fin n → X)}
    (h : ∀ i, Quot.mk (B.inducedRel θ) (analyticMk M (p i).2.1 (p i).2.2) =
      Quot.mk (B.inducedRel θ) (analyticMk M (p' i).2.1 (p' i).2.2)) :
    inducedAct B θ a p = inducedAct B θ a p' := by
  have hout : ∀ x : (analytic.obj M).obj X, analyticMk M (Quot.out x).2.1 (Quot.out x).2.2 = x :=
    fun x ↦ Quot.out_eq x
  have key := eq_of_quot_mk_eq (R := B.inducedRel θ)
    (fun v : Fin k → (analytic.obj M).obj X ↦ inducedAct B θ a fun i ↦ Quot.out (v i))
    (fun v i x y hxy ↦ inducedAct_eq B θ a fun j ↦ by
      rw [hout, hout]
      by_cases hj : j = i
      · subst hj
        simpa using hxy
      · simpa [hj] using inducedRel_refl B θ (v j)) h
  exact (inducedAct_congr B θ a fun i ↦ (hout _).symm).trans
    (key.trans (inducedAct_congr B θ a fun i ↦ hout _))

/-- A point of `M ∘_A (X)` has a representative `(m, y)`. -/
theorem exists_induced_eq (w : B.induced θ) : ∃ p : Σ n, M.obj n × (Fin n → X),
    w = Quot.mk (B.inducedRel θ) (analyticMk M p.2.1 p.2.2) := by
  induction w using Quot.ind with | mk w => ?_
  induction w using Quot.ind with | mk w => ?_
  exact ⟨w, rfl⟩

/-- A generator `[a; d₁, …, dₖ]` of `A ∘ M` with the blocks permuted. -/
theorem compositionMk_relabel_left {k k' : ℕ} {js : Fin k → ℕ} (e : Fin k' ≃ Fin k) (a : A.obj k')
    (d : ∀ i, M.obj (js i)) :
    compositionMk js (A.relabel e a) d (.refl _) =
      compositionMk (fun i ↦ js (e i)) a (fun i ↦ d (e i)) (finSigmaFinEquiv.symm.trans
        ((Equiv.sigmaCongr (β₂ := fun i ↦ Fin (js i)) e fun _ ↦ .refl _).trans finSigmaFinEquiv)) :=
  Quot.sound ⟨_, ⟨e, fun _ ↦ .refl _, rfl, rfl, fun i ↦ (M.relabel_refl (d (e i))).symm⟩, rfl⟩

/-- A representative of a point of `M ∘_A (X)`. -/
noncomputable def inducedRep (w : B.induced θ) : Σ n, M.obj n × (Fin n → X) :=
  (exists_induced_eq B θ w).choose

theorem inducedRep_spec (w : B.induced θ) :
    w = Quot.mk (B.inducedRel θ) (analyticMk M (inducedRep B θ w).2.1 (inducedRep B θ w).2.2) :=
  (exists_induced_eq B θ w).choose_spec

theorem inducedAct_rep {k : ℕ} (a : A.obj k) {w : Fin k → B.induced θ}
    {p : Fin k → Σ n, M.obj n × (Fin n → X)}
    (h : ∀ i, w i = Quot.mk (B.inducedRel θ) (analyticMk M (p i).2.1 (p i).2.2)) :
    inducedAct B θ a (fun i ↦ inducedRep B θ (w i)) = inducedAct B θ a p :=
  inducedAct_eq_of_mk_eq B θ a fun i ↦ (inducedRep_spec B θ (w i)).symm.trans (h i)

theorem inducedAct_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (a : A.obj m)
    (p : Fin n → Σ n, M.obj n × (Fin n → X)) :
    inducedAct B θ (A.relabel e a) p = inducedAct B θ a (p ∘ e) := by
  refine congrArg (Quot.mk _) (analyticMk_eq_iff.2 ⟨finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongr (β₂ := fun i ↦ Fin (p i).1) e fun _ ↦ .refl _).trans finSigmaFinEquiv),
      ?_, ?_⟩)
  · rw [compositionMk_relabel_left, ← B.left.map_relabel]
    rfl
  · funext s
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective s
    rw [concat_apply]
    simp [concat_apply, Equiv.sigmaCongr]

theorem inducedAct_mul {k : ℕ} (js : Fin k → ℕ) (a : A.obj k) (b : ∀ i, A.obj (js i))
    (p : Fin (∑ i, js i) → Σ n, M.obj n × (Fin n → X)) :
    inducedAct B θ (hA.mul.app _ (compositionMk js a b (.refl _))) p =
      inducedAct B θ a fun i ↦ ⟨_, B.left.app _ (compositionMk
        (fun l ↦ (p (finSigmaFinEquiv ⟨i, l⟩)).1) (b i)
        (fun l ↦ (p (finSigmaFinEquiv ⟨i, l⟩)).2.1) (.refl _)),
          concat fun l ↦ p (finSigmaFinEquiv ⟨i, l⟩)⟩ := by
  refine congrArg (Quot.mk _) (analyticMk_eq_iff.2 ⟨assocEquiv js fun s ↦ (p s).1,
    B.left_assoc js (fun s ↦ (p s).1) a b fun s ↦ (p s).2.1, funext fun s ↦ ?_⟩)
  obtain ⟨⟨i, s⟩, rfl⟩ := finSigmaFinEquiv.surjective s
  obtain ⟨⟨l, t⟩, rfl⟩ := finSigmaFinEquiv.surjective s
  rw [concat_apply, Function.comp_apply, assocEquiv_apply js (fun s ↦ (p s).1), concat_apply]
  exact concat_apply (fun l ↦ p (finSigmaFinEquiv ⟨i, l⟩)) l t

/-- The class `[m; y] ∈ M ∘_A (X)`, on the compactly generated product `M[n] × Xⁿ`. -/
def inducedMk (n : ℕ)
    (z : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ (K : Type u)) (M.obj n × (Fin n → X))) :
    B.induced θ :=
  Quot.mk _ (analyticMk M (WithGeneratedByTopology.equiv z).1 (WithGeneratedByTopology.equiv z).2)

theorem isQuotientMap_inducedMk : IsQuotientMap fun z : Σ n, WithGeneratedByTopology
    (fun K : CompHaus.{u} ↦ (K : Type u)) (M.obj n × (Fin n → X)) ↦ inducedMk B θ z.1 z.2 where
  eq_coinduced := rfl
  surjective w := by
    obtain ⟨p, rfl⟩ := exists_induced_eq B θ w
    exact ⟨⟨p.1, WithGeneratedByTopology.equiv.symm p.2⟩, rfl⟩

/-- The left action is continuous in the representatives, for the compactly generated product. -/
theorem kContinuous_inducedAct {k : ℕ} (js : Fin k → ℕ) :
    KContinuous.{u} fun z : (∀ i, M.obj (js i) × (Fin (js i) → X)) × A.obj k ↦
      inducedAct B θ z.2 fun i ↦ ⟨js i, z.1 i⟩ := by
  have hm : Continuous fun z : (∀ i, M.obj (js i) × (Fin (js i) → X)) × A.obj k ↦
      B.left.app _ (compositionMk js z.2 (fun i ↦ (z.1 i).1) (.refl _)) :=
    (B.left.app _).continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp (by fun_prop)))
  have hy : Continuous fun (z : (∀ i, M.obj (js i) × (Fin (js i) → X)) × A.obj k)
      (s : Fin (∑ i, js i)) ↦ (z.1 (finSigmaFinEquiv.symm s).1).2 (finSigmaFinEquiv.symm s).2 := by
    fun_prop
  exact ((isQuotientMap_inducedMk B θ).continuous.comp
    continuous_sigmaMk).continuousGeneratedBy.comp
      ((WithGeneratedByTopology.equivSymmAsContinuousMapGeneratedBy _ _).prop.comp
        (hm.prodMk hy).continuousGeneratedBy)

/-- The space `M ∘_A (X)` is an `A`-algebra through the left action on `M`. -/
noncomputable def inducedAlgebra : B.InducedAlgebra θ where
  act a w := inducedAct B θ a fun i ↦ inducedRep B θ (w i)
  continuous_act k := by
    have h : KContinuous.{u} fun z : (Fin k → B.induced θ) × A.obj k ↦
        inducedAct B θ z.2 fun i ↦ inducedRep B θ (z.1 i) := by
      refine kContinuous_of_isQuotientMap_pi (isQuotientMap_inducedMk B θ) fun js ↦ ?_
      have hc : Continuous fun z : (∀ i, WithGeneratedByTopology
          (fun K : CompHaus.{u} ↦ (K : Type u)) (M.obj (js i) × (Fin (js i) → X))) × A.obj k ↦
          ((fun i ↦ WithGeneratedByTopology.equiv (z.1 i)), z.2) := by
        refine Continuous.prodMk (continuous_pi fun i ↦ ?_) continuous_snd
        exact WithGeneratedByTopology.continuous_equiv.comp
          ((continuous_apply i).comp continuous_fst)
      refine (congrArg (ContinuousGeneratedBy _) (funext fun z ↦ ?_)).mpr
        ((kContinuous_inducedAct B θ js).comp hc.continuousGeneratedBy)
      exact inducedAct_rep B θ z.2 fun i ↦ rfl
    exact h.comp continuous_swap.continuousGeneratedBy
  act_relabel e a w := inducedAct_relabel B θ e a _
  act_one w := by
    rw [inducedAct_rep B θ _ (p := fun _ ↦ inducedRep B θ (w 0)) fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact inducedRep_spec B θ (w 0)]
    refine Eq.trans (congrArg (Quot.mk _) (analyticMk_eq_iff.2 ⟨_, B.left_one _, ?_⟩))
      (inducedRep_spec B θ (w 0)).symm
    exact funext fun l ↦ (concat_apply (fun _ : Fin 1 ↦ inducedRep B θ (w 0)) 0 l).symm
  act_mul js a b w := by
    rw [inducedAct_mul]
    exact (inducedAct_rep B θ a fun i ↦ rfl).symm
  act_mk js a m y := by
    rw [inducedAct_rep B θ a (p := fun i ↦ ⟨js i, m i, fun l ↦ y (finSigmaFinEquiv ⟨i, l⟩)⟩)
      fun i ↦ rfl]
    refine congrArg (Quot.mk _) (congrArg (analyticMk M _) (funext fun s ↦ ?_))
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective s
    rw [concat_apply]

end Induced

section Hom

variable {A : SigmaObject.{u}} {hA : A.CompMonoid} {X Y : TopCat.{u}}

theorem kContinuous_prodMk {S T U : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace U] {f : S → T} {g : S → U} (hf : KContinuous.{u} f) (hg : KContinuous.{u} g) :
    KContinuous.{u} fun x ↦ (f x, g x) :=
  fun _ φ ↦ (hf φ).prodMk (hg φ)

theorem kContinuous_pi {S ι : Type*} {T : ι → Type*} [TopologicalSpace S]
    [∀ i, TopologicalSpace (T i)] {f : S → ∀ i, T i} (hf : ∀ i, KContinuous.{u} fun x ↦ f x i) :
    KContinuous.{u} f :=
  fun _ φ ↦ continuous_pi fun i ↦ hf i φ

/-- `x ↦ θ_Y(a; f₁(x|₁), …, fₖ(x|ₖ))`. -/
def homLeftRaw (θY : hA.Algebra Y) {n k : ℕ} (js : Fin k → ℕ) (ρ : Fin (∑ i, js i) ≃ Fin n)
    (a : A.obj k) (f : ∀ i, (hom X Y).obj (js i)) : (hom X Y).obj n :=
  ⟨fun x ↦ θY.act a fun i ↦ f i fun l ↦ x (ρ (finSigmaFinEquiv ⟨i, l⟩)),
    (θY.continuous_act k).comp (kContinuous_prodMk continuous_const.continuousGeneratedBy
      (kContinuous_pi fun i ↦ (f i).prop.comp (Continuous.continuousGeneratedBy (by fun_prop))))⟩

/-- `x ↦ f(θ_X(a₁; x|₁), …, θ_X(aₖ; x|ₖ))`. -/
def homRightRaw (θX : hA.Algebra X) {n k : ℕ} (js : Fin k → ℕ) (ρ : Fin (∑ i, js i) ≃ Fin n)
    (f : (hom X Y).obj k) (a : ∀ i, A.obj (js i)) : (hom X Y).obj n :=
  ⟨fun x ↦ f fun i ↦ θX.act (a i) fun l ↦ x (ρ (finSigmaFinEquiv ⟨i, l⟩)),
    f.prop.comp (kContinuous_pi fun i ↦ (θX.continuous_act (js i)).comp
      (Continuous.continuousGeneratedBy (g := fun x : Fin n → X ↦
        (a i, fun l ↦ x (ρ (finSigmaFinEquiv ⟨i, l⟩)))) (by fun_prop)))⟩

theorem sigmaCongr_finSigmaFinEquiv {k k' : ℕ} {js : Fin k → ℕ} {js' : Fin k' → ℕ}
    (σ : Fin k ≃ Fin k') (τ : ∀ i, Fin (js i) ≃ Fin (js' (σ i))) (i : Fin k) (l : Fin (js i)) :
    (finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongr (β₂ := fun i ↦ Fin (js' i)) σ τ).trans
      finSigmaFinEquiv)) (finSigmaFinEquiv ⟨i, l⟩) = finSigmaFinEquiv ⟨σ i, τ i l⟩ := by
  simp [Equiv.sigmaCongr]

theorem homLeftRaw_eq (θY : hA.Algebra Y) {n k k' : ℕ} {js : Fin k → ℕ} {js' : Fin k' → ℕ}
    {ρ : Fin (∑ i, js i) ≃ Fin n} {ρ' : Fin (∑ i, js' i) ≃ Fin n} {a : A.obj k} {a' : A.obj k'}
    {f : ∀ i, (hom X Y).obj (js i)} {f' : ∀ i, (hom X Y).obj (js' i)} (σ : Fin k' ≃ Fin k)
    (τ : ∀ i, Fin (js' i) ≃ Fin (js (σ i))) (ha : a = A.relabel σ a')
    (hf : ∀ i, f (σ i) = (hom X Y).relabel (τ i) (f' i))
    (hρ : ρ' = (finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongr (β₂ := fun i ↦ Fin (js i)) σ τ).trans
      finSigmaFinEquiv)).trans ρ) :
    homLeftRaw θY js ρ a f = homLeftRaw θY js' ρ' a' f' := by
  refine ContinuousMapGeneratedBy.ext (funext fun x ↦ ?_)
  change θY.act a _ = θY.act a' _
  rw [ha, θY.act_relabel]
  refine congrArg (θY.act a') (funext fun i ↦ ?_)
  rw [Function.comp_apply, hf i]
  refine congrArg (f' i) (funext fun l ↦ ?_)
  change x _ = x _
  rw [hρ, Equiv.trans_apply, sigmaCongr_finSigmaFinEquiv]

theorem homRightRaw_eq (θX : hA.Algebra X) {n k k' : ℕ} {js : Fin k → ℕ} {js' : Fin k' → ℕ}
    {ρ : Fin (∑ i, js i) ≃ Fin n} {ρ' : Fin (∑ i, js' i) ≃ Fin n} {f : (hom X Y).obj k}
    {f' : (hom X Y).obj k'} {a : ∀ i, A.obj (js i)} {a' : ∀ i, A.obj (js' i)} (σ : Fin k' ≃ Fin k)
    (τ : ∀ i, Fin (js' i) ≃ Fin (js (σ i))) (hf : f = (hom X Y).relabel σ f')
    (ha : ∀ i, a (σ i) = A.relabel (τ i) (a' i))
    (hρ : ρ' = (finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongr (β₂ := fun i ↦ Fin (js i)) σ τ).trans
      finSigmaFinEquiv)).trans ρ) :
    homRightRaw θX js ρ f a = homRightRaw θX js' ρ' f' a' := by
  refine ContinuousMapGeneratedBy.ext (funext fun x ↦ ?_)
  change f _ = f' _
  rw [hf]
  refine congrArg f' (funext fun i ↦ ?_)
  change θX.act (a (σ i)) _ = _
  rw [ha i, θX.act_relabel]
  refine congrArg (θX.act (a' i)) (funext fun l ↦ ?_)
  rw [Function.comp_apply, hρ, Equiv.trans_apply, sigmaCongr_finSigmaFinEquiv]

/-- The left action `A ∘ hom(X, Y) → hom(X, Y)` through the algebra structure of `Y`. -/
def homLeft (θY : hA.Algebra Y) :
    (discrete A).composition (discrete (hom X Y)) ⟶ discrete (hom X Y) where
  app n := ⟨Quot.lift (fun a ↦ homLeftRaw θY a.1.1.2 a.1.2 a.2.1 a.2.2)
      fun _ _ ⟨_, ⟨σ, τ, he, ha, hf⟩, hρ⟩ ↦ homLeftRaw_eq θY σ τ ha hf (he ▸ hρ),
    continuous_coinduced_dom.2 continuous_of_discreteTopology⟩
  map_relabel _ x := by induction x using Quot.ind; rfl

/-- The right action `hom(X, Y) ∘ A → hom(X, Y)` through the algebra structure of `X`. -/
def homRight (θX : hA.Algebra X) :
    (discrete (hom X Y)).composition (discrete A) ⟶ discrete (hom X Y) where
  app n := ⟨Quot.lift (fun a ↦ homRightRaw θX a.1.1.2 a.1.2 a.2.1 a.2.2)
      fun _ _ ⟨_, ⟨σ, τ, he, hf, ha⟩, hρ⟩ ↦ homRightRaw_eq θX σ τ hf ha (he ▸ hρ),
    continuous_coinduced_dom.2 continuous_of_discreteTopology⟩
  map_relabel _ x := by induction x using Quot.ind; rfl

/-- The `A`-bimodule `hom(X, Y)` of two `A`-algebras. -/
def homBimodule (θX : hA.Algebra X) (θY : hA.Algebra Y) : CompMonoid.HomBimodule θX θY where
  left := homLeft θY
  right := homRight θX
  left_one m := ContinuousMapGeneratedBy.ext (funext fun x ↦ θY.act_one _)
  right_one m := ContinuousMapGeneratedBy.ext (funext fun x ↦
    congrArg (ContinuousMapGeneratedBy.toFun m) (funext fun i ↦ θX.act_one _))
  left_assoc js ls c d e := ContinuousMapGeneratedBy.ext (funext fun x ↦
    (θY.act_mul js c d _).trans (congrArg (θY.act c) (funext fun i ↦
      congrArg (θY.act (d i)) (funext fun l ↦
        congrArg (ContinuousMapGeneratedBy.toFun (e _)) (funext fun t ↦
          congrArg x (assocEquiv_apply js ls i l t).symm)))))
  right_assoc js ls c d e := ContinuousMapGeneratedBy.ext (funext fun x ↦
    congrArg (ContinuousMapGeneratedBy.toFun c) (funext fun i ↦ by
      have h := fun l t ↦ congrArg x (assocEquiv_apply js ls i l t).symm
      exact (congrArg (θX.act (d i)) (funext fun l ↦ congrArg (θX.act (e _)) (funext (h l)))).trans
        (θX.act_mul (fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩)) (d i)
          (fun l ↦ e (finSigmaFinEquiv ⟨i, l⟩)) fun s ↦
            x (assocEquiv js ls (finSigmaFinEquiv ⟨i, s⟩))).symm))
  left_right js ls c d e := ContinuousMapGeneratedBy.ext (funext fun x ↦
    congrArg (θY.act c) (funext fun i ↦
      congrArg (ContinuousMapGeneratedBy.toFun (d i)) (funext fun l ↦
        congrArg (θX.act (e _)) (funext fun t ↦
          congrArg x (assocEquiv_apply js ls i l t).symm))))
  kContinuous_left {k} js :=
    (ContinuousMapGeneratedBy.curryEquiv
      ⟨fun z : (Fin (∑ i, js i) → X) × (A.obj k × ∀ i, (hom X Y).obj (js i)) ↦
        θY.act z.2.1 fun i ↦ z.2.2 i fun l ↦ z.1 (finSigmaFinEquiv ⟨i, l⟩),
        (θY.continuous_act k).comp (kContinuous_prodMk (Continuous.continuousGeneratedBy
          (by fun_prop)) (kContinuous_pi fun i ↦ ContinuousMapGeneratedBy.ev.prop.comp
            (Continuous.continuousGeneratedBy (g := fun z : (Fin (∑ i, js i) → X) × (A.obj k ×
              ∀ i, (hom X Y).obj (js i)) ↦ (fun l ↦ z.1 (finSigmaFinEquiv ⟨i, l⟩), z.2.2 i))
                (by fun_prop))))⟩).prop
  kContinuous_right {k} js :=
    (ContinuousMapGeneratedBy.curryEquiv
      ⟨fun z : (Fin (∑ i, js i) → X) × ((hom X Y).obj k × ∀ i, A.obj (js i)) ↦
        z.2.1 fun i ↦ θX.act (z.2.2 i) fun l ↦ z.1 (finSigmaFinEquiv ⟨i, l⟩),
        ContinuousMapGeneratedBy.ev.prop.comp (kContinuous_prodMk (kContinuous_pi fun i ↦
          (θX.continuous_act (js i)).comp (Continuous.continuousGeneratedBy
            (g := fun z : (Fin (∑ i, js i) → X) × ((hom X Y).obj k × ∀ i, A.obj (js i)) ↦
              (z.2.2 i, fun l ↦ z.1 (finSigmaFinEquiv ⟨i, l⟩))) (by fun_prop)))
          (Continuous.continuousGeneratedBy (by fun_prop)))⟩).prop
  left_apply _ _ _ _ := rfl
  right_apply _ _ _ _ := rfl

end Hom

end ComplementaryLemmas.OperadBimodule
