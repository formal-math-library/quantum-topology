/-
Coherent families of collections of little boxes with prescribed values on some chains.
-/
import Canon.Lemmas.Burnside.CoherentExists

/-!
# Coherent families of little boxes with prescribed values

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category, and
let `Q` be a condition on the sequences of composable morphisms of `C` that is inherited by the
two parts of a sequence and by the sequence in which two consecutive morphisms are composed. A
family of collections of little boxes that satisfies the rules of a coherent family on the
chains with `Q` extends to a coherent family on all chains: the construction of a coherent
family by induction on the length goes through with the given values on the chains with `Q`.

## Main definitions

* `Burnside.PathClosed Q`: the condition `Q` is inherited by parts and by contractions.
* `Burnside.CoherentOn Q E`: the family `E` satisfies the rules of a coherent family on the
  chains with `Q`.

## Main results

* `Burnside.exists_coherent_of_coherentOn`: a family that is coherent on the chains with `Q`
  agrees on these chains with a coherent family.
* `Burnside.exists_spatialRefinement_of_coherentOn`: the spatial refinement of that family.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k n : ℕ}

/-- A condition on the sequences of composable morphisms is closed when it is inherited by the
two parts of a sequence and by the sequence in which two consecutive morphisms are
composed. -/
structure PathClosed (Q : ∀ ⦃x y : C⦄, Quiver.Path x y → Prop) : Prop where
  /-- The first part of a sequence with the condition has it. -/
  comp_left : ∀ ⦃x y z : C⦄ (p : Quiver.Path x y) (q : Quiver.Path y z), Q (p.comp q) → Q p
  /-- The second part of a sequence with the condition has it. -/
  comp_right : ∀ ⦃x y z : C⦄ (p : Quiver.Path x y) (q : Quiver.Path y z), Q (p.comp q) → Q q
  /-- The sequence in which two consecutive morphisms are composed has the condition. -/
  contract : ∀ ⦃w x y z z' : C⦄ (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z'), Q ((p.cons f).comp (g.toPath.comp q)) → Q ((p.cons (f ≫ g)).comp q)

/-- A family of collections of little boxes on the chains of length at most `n` is coherent on
the chains with the condition `Q` when, on these chains, it is continuous in the parameters,
depends only on the parameters between the morphisms, and takes the values prescribed by the
rules for a parameter `0` and for a parameter `1`. -/
structure CoherentOn (Q : ∀ ⦃x y : C⦄, Quiver.Path x y → Prop) (E : BoxFamily F k n) :
    Prop where
  /-- The collections depend continuously on the parameters. -/
  continuous : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : IsChain n p), Q p → Continuous (E p hp)
  /-- The collection of a chain of `j` morphisms depends only on the first `j - 1`
  parameters. -/
  dep : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : IsChain n p), Q p →
    ∀ t t' : ℕ → unitInterval, (∀ j, j + 1 < p.length → t j = t' j) → E p hp t = E p hp t'
  /-- The rule for a parameter `0`. -/
  zero : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain n P), Q P →
    ∀ (t : ℕ → unitInterval) (e : Config k (F.map (composePath P).toLoc).source),
      Face0 E P t e → E P hP t = e
  /-- The rule for a parameter `1`. -/
  one : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain n P), Q P →
    ∀ (t : ℕ → unitInterval) (e : Config k (F.map (composePath P).toLoc).source),
      Face1 E P t e → E P hP t = e

/-- A chain of at most `n` morphisms is a chain of at most `m` morphisms, for `n ≤ m`. -/
theorem IsChain.mono {m : ℕ} {x y : C} {p : Quiver.Path x y} (h : IsChain n p) (hn : n ≤ m) :
    IsChain m p :=
  ⟨h.1, h.2.1, h.2.2.trans hn⟩

/-- **Coherent families with prescribed values, one step.** Let the family `E₀` on the chains
of length at most `m` be coherent on the chains with a closed condition `Q`, and let `E` be a
coherent family on the chains of length at most `n < m` that agrees with `E₀` on the chains
with `Q`. If `n < k`, then `E` extends to a coherent family on the chains of length at most
`n + 1` that agrees with `E₀` on the chains with `Q`. -/
theorem exists_coherent_succ_of_coherentOn {m m' : ℕ} (hC : ChainLengthLE C m') (hk : n < k)
    (hn : n + 1 ≤ m) {Q : ∀ ⦃x y : C⦄, Quiver.Path x y → Prop} (hQ : PathClosed Q)
    {E₀ : BoxFamily F k m} (hE₀ : CoherentOn Q E₀) (E : BoxFamily F k n) (hE : Coherent F k E)
    (hEQ : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain n P), Q P → ∀ t : ℕ → unitInterval,
      E P hP t = E₀ P (hP.mono (by omega)) t) :
    ∃ E' : BoxFamily F k (n + 1), Coherent F k E' ∧
      ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain (n + 1) P), Q P →
        ∀ t : ℕ → unitInterval, E' P hP t = E₀ P (hP.mono hn) t := by
  classical
  have hG : ∀ ⦃x z : C⦄ (P : Quiver.Path x z), IsChain (n + 1) P → ¬ P.length ≤ n →
      ∃ G : C(Fin n → unitInterval, Config k (F.map (composePath P).toLoc).source),
        ∀ s e, Face0 E P (extendSeq s) e ∨ Face1 E P (extendSeq s) e → G s = e :=
    fun x z P hP hn => exists_top_face hC hE hk P hP.1 (by have := hP.2.2; omega)
  let E' : BoxFamily F k (n + 1) := fun x z P hP t =>
    if hl : P.length ≤ n then E P (hP.of_le hl) t
    else if Q P then E₀ P (hP.mono hn) t
    else Classical.choose (hG P hP hl) fun j : Fin n => t j
  have hlow : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain (n + 1) P) (hl : P.length ≤ n)
      (t : ℕ → unitInterval), E' P hP t = E P (hP.of_le hl) t :=
    fun x z P hP hl t => dif_pos hl
  have hpre : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain (n + 1) P) (_ : ¬ P.length ≤ n)
      (_ : Q P) (t : ℕ → unitInterval), E' P hP t = E₀ P (hP.mono hn) t :=
    fun x z P hP hl hq t => (dif_neg hl).trans (if_pos hq)
  have htop : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain (n + 1) P) (hl : ¬ P.length ≤ n)
      (_ : ¬ Q P) (t : ℕ → unitInterval),
      E' P hP t = Classical.choose (hG P hP hl) fun j : Fin n => t j :=
    fun x z P hP hl hq t => (dif_neg hl).trans (if_neg hq)
  have hspec : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain (n + 1) P) (hl : ¬ P.length ≤ n)
      (s : Fin n → unitInterval) (e : Config k (F.map (composePath P).toLoc).source),
      Face0 E P (extendSeq s) e ∨ Face1 E P (extendSeq s) e →
        Classical.choose (hG P hP hl) s = e :=
    fun x z P hP hl => Classical.choose_spec (hG P hP hl)
  have hagree : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain (n + 1) P), Q P →
      ∀ t : ℕ → unitInterval, E' P hP t = E₀ P (hP.mono hn) t := by
    intro x z P hP hq t
    by_cases hl : P.length ≤ n
    · rw [hlow P hP hl]
      exact hEQ P _ hq t
    · exact hpre P hP hl hq t
  refine ⟨E', ⟨?_, ?_, ?_, ?_⟩, hagree⟩
  · intro x y p hp
    by_cases hl : p.length ≤ n
    · have hfun : E' p hp = E p (hp.of_le hl) := funext fun t => hlow p hp hl t
      rw [hfun]
      exact hE.continuous _ _
    · by_cases hq : Q p
      · have hfun : E' p hp = E₀ p (hp.mono hn) := funext fun t => hpre p hp hl hq t
        rw [hfun]
        exact hE₀.continuous _ _ hq
      · have hfun : E' p hp = fun t => Classical.choose (hG p hp hl) fun j : Fin n => t j :=
          funext fun t => htop p hp hl hq t
        rw [hfun]
        exact (ContinuousMap.continuous _).comp (continuous_pi fun j => continuous_apply _)
  · intro x y p hp t t' htt'
    by_cases hl : p.length ≤ n
    · rw [hlow p hp hl, hlow p hp hl]
      exact hE.dep _ _ t t' htt'
    · by_cases hq : Q p
      · rw [hpre p hp hl hq, hpre p hp hl hq]
        exact hE₀.dep _ _ hq t t' htt'
      · rw [htop p hp hl hq, htop p hp hl hq]
        congr 1
        funext j
        have := j.2
        exact htt' j (by omega)
  · rintro x z P hP t e ⟨y, p, q, hp, hq, h, ht, rfl⟩
    have hlen := congrArg Quiver.Path.length h
    rw [Quiver.Path.length_comp] at hlen
    have hpn : p.length ≤ n := by
      have := hq.2.1
      have := hP.2.2
      omega
    have hqn : q.length ≤ n := by
      have := hp.2.1
      have := hP.2.2
      omega
    rw [hlow p hp hpn, hlow q hq hqn]
    by_cases hl : P.length ≤ n
    · rw [hlow P hP hl]
      exact hE.zero' P p q _ _ _ h t ht
    · by_cases hQP : Q P
      · have hQp : Q p := hQ.comp_left p q (h ▸ hQP)
        have hQq : Q q := hQ.comp_right p q (h ▸ hQP)
        rw [hpre P hP hl hQP, hEQ p _ hQp, hEQ q _ hQq]
        exact hE₀.zero P _ hQP t _ ⟨y, p, q, _, _, h, ht, rfl⟩
      · have hPl : P.length = n + 1 := by
          have := hP.2.2
          omega
        have hpos := hp.2.1
        have hqos := hq.2.1
        have ht₁ : extendSeq (fun j : Fin n => t j) (p.length - 1) = 0 := by
          rw [extendSeq_restrict t (by omega)]
          exact ht
        rw [htop P hP hl hQP, hspec P hP hl (fun j : Fin n => t j) _
          (Or.inl ⟨y, p, q, (hp.of_le hpn), (hq.of_le hqn), h, ht₁, rfl⟩),
          hE.dep q _ (shift p.length (extendSeq fun j : Fin n => t j)) (shift p.length t)
            (fun j hj => extendSeq_restrict t (by omega)),
          hE.dep p _ (extendSeq fun j : Fin n => t j) t
            (fun j hj => extendSeq_restrict t (by omega))]
  · rintro w z' P hP t e ⟨x, y, z, p, f, g, q, hP', h, ht, rfl⟩
    have hlen := congrArg Quiver.Path.length h
    simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
      at hlen
    have hl' : ((p.cons (f ≫ g)).comp q).length = p.length + 1 + q.length := by
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
    have hP'n : ((p.cons (f ≫ g)).comp q).length ≤ n := by
      have := hP.2.2
      omega
    rw [hlow _ hP' hP'n]
    by_cases hl : P.length ≤ n
    · rw [hlow P hP hl]
      exact hE.one' P p f g q _ _ h t ht
    · by_cases hQP : Q P
      · have hQP' : Q ((p.cons (f ≫ g)).comp q) := hQ.contract p f g q (h ▸ hQP)
        rw [hpre P hP hl hQP, hEQ _ _ hQP']
        exact hE₀.one P _ hQP t _ ⟨x, y, z, p, f, g, q, _, h, ht, rfl⟩
      · have hPl : P.length = n + 1 := by
          have := hP.2.2
          omega
        have ht₁ : extendSeq (fun j : Fin n => t j) p.length = 1 := by
          rw [extendSeq_restrict t (by omega)]
          exact ht
        rw [htop P hP hl hQP, hspec P hP hl (fun j : Fin n => t j) _
          (Or.inr ⟨x, y, z, p, f, g, q, (hP'.of_le hP'n), h, ht₁, rfl⟩),
          hE.dep _ _ (HomotopyCoherentDiagram.skip p.length (extendSeq fun j : Fin n => t j))
            (HomotopyCoherentDiagram.skip p.length t) (fun j hj => ?_)]
        by_cases hja : j < p.length
        · rw [skip_of_lt _ hja, skip_of_lt _ hja]
          exact extendSeq_restrict t (by omega)
        · rw [skip_of_le _ (not_lt.1 hja), skip_of_le _ (not_lt.1 hja)]
          exact extendSeq_restrict t (by omega)

/-- **Coherent families with prescribed values.** Let the sequences of composable non-identity
morphisms of `C` have length at most `m ≤ k`, and let the family `E₀` be coherent on the chains
with a closed condition `Q`. For every `n ≤ m` there is a coherent family on the chains of
length at most `n` that agrees with `E₀` on the chains with `Q`. -/
theorem exists_coherent_of_coherentOn {m : ℕ} (hC : ChainLengthLE C m) (hk : m ≤ k)
    {Q : ∀ ⦃x y : C⦄, Quiver.Path x y → Prop} (hQ : PathClosed Q)
    {E₀ : BoxFamily F k m} (hE₀ : CoherentOn Q E₀) :
    ∀ n (hn : n ≤ m), ∃ E : BoxFamily F k n, Coherent F k E ∧
      ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain n P), Q P → ∀ t : ℕ → unitInterval,
        E P hP t = E₀ P (hP.mono hn) t
  | 0, _ =>
    ⟨fun _ _ p hp _ => absurd hp.2.1 (by have := hp.2.2; omega),
      ⟨fun _ _ p hp => absurd hp.2.1 (by have := hp.2.2; omega),
        fun _ _ p hp => absurd hp.2.1 (by have := hp.2.2; omega),
        fun _ _ p hp => absurd hp.2.1 (by have := hp.2.2; omega),
        fun _ _ p hp => absurd hp.2.1 (by have := hp.2.2; omega)⟩,
      fun _ _ p hp => absurd hp.2.1 (by have := hp.2.2; omega)⟩
  | n + 1, hn => by
    obtain ⟨E, hE, hEQ⟩ := exists_coherent_of_coherentOn hC hk hQ hE₀ n (by omega)
    exact exists_coherent_succ_of_coherentOn hC (by omega) hn hQ hE₀ E hE hEQ

/-- **Spatial refinements with prescribed little boxes.** Let the sequences of composable
non-identity morphisms of `C` have length at most `m ≤ k`, and let the family `E₀` of
collections of `k`-dimensional little boxes be coherent on the chains with a closed condition
`Q`. There is a `k`-dimensional spatial refinement whose collections of little boxes on the
chains with `Q` are those of `E₀`. -/
theorem exists_spatialRefinement_of_coherentOn {m : ℕ} (hC : ChainLengthLE C m) (hk : m ≤ k)
    {Q : ∀ ⦃x y : C⦄, Quiver.Path x y → Prop} (hQ : PathClosed Q)
    {E₀ : BoxFamily F k m} (hE₀ : CoherentOn Q E₀) :
    ∃ R : SpatialRefinement F k, ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hc : IsChain m p), Q p →
      ∀ t : ℕ → unitInterval, R.boxes p (fun j => t j) = E₀ p hc t := by
  obtain ⟨E, hE, hEQ⟩ := exists_coherent_of_coherentOn hC hk hQ hE₀ m le_rfl
  obtain ⟨R, hR⟩ := exists_spatialRefinement_of_coherent hC hE
  exact ⟨R, fun x y p hc hq t => (hR p hc t).trans (hEQ p hc hq t)⟩

end Burnside
