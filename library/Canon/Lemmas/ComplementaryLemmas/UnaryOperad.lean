import Canon.AlgebraicTopology.Operad.SymmetricSequence

/-! Operads that have operations with one input only: these are topological monoids, and their
bimodules include the spaces on which the monoid acts from both sides. -/

universe u

open CategoryTheory SigmaObject

namespace ComplementaryLemmas.UnaryOperad

/-- The Σ-object with the space `G` in arity one and nothing in the other arities. -/
def unary (G : Type u) [TopologicalSpace G] : SigmaObject.{u} where
  obj n := {_g : G // n = 1}
  relabel e g := ⟨g.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans g.2⟩
  continuous_relabel _ := continuous_subtype_val.subtype_mk _
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

variable {G N T : Type u} [TopologicalSpace G] [TopologicalSpace N] [TopologicalSpace T]

theorem unary_sum_eq {k : ℕ} {js : Fin k → ℕ} (hk : k = 1) (h : ∀ i, js i = 1) : ∑ i, js i = 1 := by
  simp [h, hk]

theorem continuous_unary_val {n : ℕ} : Continuous fun g : (unary G).obj n ↦ g.1 :=
  continuous_subtype_val

/-- The map `G ∘ N → T` of Σ-objects concentrated in arity one given by a continuous map
`G × N → T`. -/
def unaryMap (f : C(G × N, T)) : (unary G).composition (unary N) ⟶ unary T where
  app n := ⟨Quot.lift (fun z ↦ (⟨f (z.2.1.1, (z.2.2 ⟨0, by have := z.2.1.2; lia⟩).1),
      (Fin.equiv_iff_eq.mp ⟨z.1.2⟩).symm.trans (unary_sum_eq z.2.1.2 fun i ↦ (z.2.2 i).2)⟩ :
        {_t : T // n = 1})) (by
      rintro ⟨⟨⟨k, js⟩, ρ⟩, g, d⟩ ⟨⟨⟨k', js'⟩, ρ'⟩, g', d'⟩ ⟨e, ⟨σ, τ, he, hg, hd⟩, hρ⟩
      have hk : k = 1 := g.2
      have hk' : k' = 1 := g'.2
      subst hk hk'
      exact Subtype.ext (congrArg f (Prod.ext (congrArg Subtype.val hg)
        ((congrArg (fun j ↦ (d j).1) (Subsingleton.elim _ (σ 0))).trans
          (congrArg Subtype.val (hd 0)))))),
    continuous_quot_lift _ (continuous_sigma fun x ↦ by
      by_cases hk : x.1.1 = 1
      · exact (f.continuous.comp ((continuous_unary_val.comp continuous_fst).prodMk
          (continuous_unary_val.comp ((continuous_apply (A := fun i ↦ (unary N).obj (x.1.2 i))
            ⟨0, by lia⟩).comp continuous_snd)))).subtype_mk _
      · exact continuous_of_const fun z ↦ (hk z.1.2).elim)⟩
  map_relabel _ x := by induction x using Quot.ind; rfl

/-- An associativity law for maps of spaces is one for the maps of Σ-objects. -/
theorem unaryMap_assoc {P Q R S U : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace U] {α : C(P × Q, S)}
    {β : C(S × R, T)} {γ : C(Q × R, U)} {δ : C(P × U, T)}
    (h : ∀ p q r, β (α (p, q), r) = δ (p, γ (q, r))) {k : ℕ} (js : Fin k → ℕ)
    (ls : Fin (∑ i, js i) → ℕ) (c : (unary P).obj k) (d : ∀ i, (unary Q).obj (js i))
    (e : ∀ m, (unary R).obj (ls m)) :
    (unaryMap β).app _ (compositionMk ls ((unaryMap α).app _ (compositionMk js c d (.refl _))) e
      (.refl _)) =
      (unary T).relabel ((finSigmaFinEquiv (n := fun i ↦
        ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans ((Equiv.sigmaCongrRight fun i ↦
        (finSigmaFinEquiv (n := fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩))).symm).trans
        ((Equiv.sigmaAssoc fun i l ↦ Fin (ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans
        ((Equiv.sigmaCongrLeft (β := fun m ↦ Fin (ls m)) finSigmaFinEquiv).trans
        finSigmaFinEquiv))))
      ((unaryMap δ).app _ (compositionMk (fun i ↦ ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩)) c (fun i ↦
        (unaryMap γ).app _ (compositionMk (fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩)) (d i)
          (fun l ↦ e (finSigmaFinEquiv ⟨i, l⟩)) (.refl _))) (.refl _))) := by
  have hk : k = 1 := c.2
  subst hk
  have hs : ∑ i, js i = 1 := unary_sum_eq rfl fun i ↦ (d i).2
  refine Subtype.ext ((h c.1 (d 0).1 (e ⟨0, by lia⟩).1).trans (congrArg
    (fun s ↦ δ (c.1, γ ((d 0).1, (e s).1))) (Fin.ext ?_ : (⟨0, by lia⟩ : Fin (∑ i, js i)) =
      finSigmaFinEquiv ⟨0, ⟨0, by have := (d 0).2; lia⟩⟩)))
  have := (finSigmaFinEquiv (n := js) ⟨0, ⟨0, by have := (d 0).2; lia⟩⟩).2
  lia

/-- A topological monoid, as an operad that has operations with one input only. -/
def unaryMonoid (G : Type u) [TopologicalSpace G] [Monoid G] [ContinuousMul G] :
    (unary G).CompMonoid where
  one := ⟨fun _ ↦ ⟨fun x ↦ ⟨1, x.2⟩, continuous_of_const fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  mul := unaryMap ⟨fun z ↦ z.1 * z.2, continuous_mul⟩
  one_mul c := Subtype.ext (one_mul c.1)
  mul_one c := Subtype.ext (mul_one c.1)
  mul_assoc := unaryMap_assoc fun _ _ _ ↦ mul_assoc _ _ _

section Action

variable [Monoid G] {X : Type u} [MulAction G X]

/-- The action of the operations with one input on a space with an action of the monoid. -/
def unaryAct {n : ℕ} (a : (unary G).obj n) (y : Fin n → X) : X :=
  a.1 • y ⟨0, by have := a.2; lia⟩

theorem unaryAct_eq {n : ℕ} (a : (unary G).obj n) (y : Fin n → X) (i : Fin n) :
    unaryAct a y = a.1 • y i :=
  congrArg (fun i ↦ a.1 • y i) (Fin.ext (by have := a.2; have := i.2; dsimp only; lia))

theorem continuous_unaryAct [TopologicalSpace X] [ContinuousSMul G X] (n : ℕ) :
    Continuous fun z : (unary G).obj n × (Fin n → X) ↦ unaryAct z.1 z.2 := by
  by_cases hn : n = 1
  · subst hn
    exact (continuous_unary_val.comp continuous_fst).smul ((continuous_apply 0).comp continuous_snd)
  · exact continuous_of_const fun z ↦ (hn z.1.2).elim

theorem unaryAct_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (a : (unary G).obj m) (y : Fin n → X) :
    unaryAct ((unary G).relabel e a) y = unaryAct a (y ∘ e) :=
  unaryAct_eq _ y (e ⟨0, by have := a.2; lia⟩)

variable [ContinuousMul G]

theorem unaryAct_one (y : Fin 1 → X) :
    unaryAct ((unaryMonoid G).one.app 1 ⟨⟨⟩, rfl⟩) y = y 0 :=
  one_smul G (y 0)

theorem unaryAct_mul {k : ℕ} (js : Fin k → ℕ) (a : (unary G).obj k) (b : ∀ i, (unary G).obj (js i))
    (y : Fin (∑ i, js i) → X) :
    unaryAct ((unaryMonoid G).mul.app _ (compositionMk js a b (.refl _))) y =
      unaryAct a fun i ↦ unaryAct (b i) fun l ↦ y (finSigmaFinEquiv ⟨i, l⟩) :=
  (unaryAct_eq _ y (finSigmaFinEquiv ⟨⟨0, by have := a.2; lia⟩, ⟨0, by
    have := (b ⟨0, by have := a.2; lia⟩).2; lia⟩⟩)).trans (mul_smul _ _ _)

end Action

/-- The identity and the constant maps of a space `S`. -/
def Ops (S : Type u) : Type u := PUnit.{u + 1} ⊕ S

namespace Ops

variable {S : Type u}

/-- The identity. -/
def id : Ops S := Sum.inl ⟨⟩

/-- The constant map with value `s`. -/
def const (s : S) : Ops S := Sum.inr s

/-- The value of the identity, or of a constant map, in a set to which `S` is mapped. -/
def value {Z : Type*} (g : S → Z) (f : Ops S) (z : Z) : Z := Sum.elim (fun _ ↦ z) g f

instance : Monoid (Ops S) where
  one := id
  mul f g := value const f g
  one_mul _ := rfl
  mul_one f := by rcases f with f | f <;> rfl
  mul_assoc f g h := by rcases f with f | f <;> rfl

theorem const_mul (s : S) (f : Ops S) : const s * f = const s := rfl

theorem value_mul {Z : Type*} (g : S → Z) (f f' : Ops S) (z : Z) :
    value g (f * f') z = value g f (value g f' z) := by
  rcases f with f | f <;> rfl

variable [TopologicalSpace S]

instance : TopologicalSpace (Ops S) := inferInstanceAs (TopologicalSpace (PUnit.{u + 1} ⊕ S))

theorem continuous_const : Continuous (const : S → Ops S) := continuous_inr

theorem continuous_value {Z : Type*} [TopologicalSpace Z] {g : S → Z} (hg : Continuous g) :
    Continuous fun p : Ops S × Z ↦ value g p.1 p.2 := by
  have h := (Homeomorph.sumProdDistrib (X := PUnit.{u + 1}) (Y := S) (Z := Z)).symm.isQuotientMap
  exact h.continuous_iff.2 (continuous_sum_dom.2 ⟨continuous_snd, hg.comp continuous_fst⟩)

instance : ContinuousMul (Ops S) := ⟨continuous_value continuous_const⟩

end Ops

/-- A neighbourhood of zero in `ℕ^ℕ` contains, for some `n`, all sequences that vanish
outside `n`. -/
theorem exists_single_mem {V : Set (ℕ → ℕ)} (hV : V ∈ nhds (0 : ℕ → ℕ)) :
    ∃ n, ∀ m, Pi.single n m ∈ V := by
  by_contra! h
  choose m hm using h
  have : Filter.Tendsto (fun n ↦ (Pi.single n (m n) : ℕ → ℕ)) Filter.atTop (nhds 0) :=
    tendsto_pi_nhds.2 fun j ↦ tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop j).mono
      fun n hn ↦ by simp [hn.ne])
  obtain ⟨n, hn⟩ := (this.eventually hV).exists
  exact hm n hn

end ComplementaryLemmas.UnaryOperad
