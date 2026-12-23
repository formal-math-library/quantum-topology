/-
The symmetric group inside the monoid of marked braid words modulo the local relations.
-/
import Canon.Lemmas.Braid.MarkedWord.Quotient
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Coxeter.SymmetricGroup

/-!
# Permutations as classes of words without marks

Modulo the local relations the letters without marks are involutions that satisfy the Coxeter
relations of the symmetric group, so a word without marks is determined by its permutation:
there is a homomorphism `Braid.MarkedWord.permHom` from the symmetric group to the units of
`Braid.MarkedWord.Q n k` that sends the transposition of two neighbouring slots to the class of
the corresponding letter.

## Main results

* `Braid.MarkedWord.exists_permHom`, `Braid.MarkedWord.permHom`: the homomorphism from the
  symmetric group to the units of the classes of marked words.
* `Braid.MarkedWord.permHom_ext`: homomorphisms from the symmetric group are determined by their
  values on the transpositions of neighbours.
* `Braid.MarkedWord.liftHom`, `Braid.MarkedWord.renameHom`: adding a strand and renumbering the
  marks, for classes; `Braid.MarkedWord.liftHom_permHom`, `Braid.MarkedWord.renameHom_permHom`:
  their values on the classes of permutations.
* `Braid.MarkedWord.CE`: conjugation, stabilisation and renumbering of the marks, for classes;
  `Braid.MarkedWord.eqvGen_step_of_eqvGen_ce`: classes joined by them are classes of words
  joined by moves.
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-- Modulo the local relations a generator without a mark is an involution. -/
theorem mkQ_inl_true_mul_self (i : Fin (n - 1)) :
    mkQ [(i, (Sum.inl true : Bool ⊕ Fin k))] * mkQ [(i, Sum.inl true)] = 1 := by
  have h1 : mkQ [(i, (Sum.inl true : Bool ⊕ Fin k))] = mkQ [(i, Sum.inl false)] :=
    mkQ_eq_of_rel (Rel.flip i true)
  calc mkQ [(i, (Sum.inl true : Bool ⊕ Fin k))] * mkQ [(i, Sum.inl true)]
      = mkQ [(i, (Sum.inl true : Bool ⊕ Fin k))] * mkQ [(i, Sum.inl false)] := by rw [← h1]
    _ = mkQ [(i, (Sum.inl true : Bool ⊕ Fin k)), (i, Sum.inl false)] := rfl
    _ = 1 := mkQ_eq_of_rel (Rel.cancel i)

/-- The letters without marks generate a copy of the symmetric group: the transposition of two
neighbouring slots goes to the class of the corresponding generator. -/
theorem exists_permHom (n k : ℕ) : ∃ σ : Equiv.Perm (Fin n) →* (Q n k)ˣ,
    ∀ i : Fin (n - 1),
      ((σ (BraidGroup.adjSwap n i) : (Q n k)ˣ) : Q n k) = mkQ [(i, Sum.inl true)] := by
  rcases n with _ | m
  · exact ⟨1, fun i => i.elim0⟩
  · let u : Fin (m + 1 - 1) → (Q (m + 1) k)ˣ := fun i =>
      ⟨mkQ [(i, Sum.inl true)], mkQ [(i, Sum.inl true)], mkQ_inl_true_mul_self i,
        mkQ_inl_true_mul_self i⟩
    obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_lift_of_coxeter_relations (n := m) u
      (fun i => Units.ext (mkQ_inl_true_mul_self (n := m + 1) i))
      (fun i j hij => Units.ext (mkQ_eq_of_rel (Rel.far (n := m + 1) i j _ _ (by omega))))
      (fun i j hij => Units.ext (mkQ_eq_of_rel (Rel.braid (n := m + 1) i j _ hij)))
    exact ⟨φ, fun i => congrArg Units.val (hφ i)⟩

/-- The class, modulo the local relations, of the words without marks with a given
permutation. -/
noncomputable def permHom (n k : ℕ) : Equiv.Perm (Fin n) →* (Q n k)ˣ :=
  Classical.choose (exists_permHom n k)

/-- The class of the words without marks whose permutation is an adjacent transposition is the
class of the positive crossing of the two strands. -/
theorem permHom_adjSwap (i : Fin (n - 1)) :
    ((permHom n k (BraidGroup.adjSwap n i) : (Q n k)ˣ) : Q n k) = mkQ [(i, Sum.inl true)] :=
  Classical.choose_spec (exists_permHom n k) i

/-- The class of a letter without a mark, of either sign. -/
theorem mkQ_inl (i : Fin (n - 1)) (b : Bool) :
    mkQ [(i, (Sum.inl b : Bool ⊕ Fin k))] = permHom n k (BraidGroup.adjSwap n i) := by
  rw [permHom_adjSwap]
  cases b
  · exact mkQ_eq_of_rel (Rel.flip i false)
  · rfl

/-- Two homomorphisms from the symmetric group that agree on the transpositions of neighbours
are equal. -/
theorem permHom_ext {M : Type*} [Monoid M] {f g : Equiv.Perm (Fin n) →* M}
    (h : ∀ i : Fin (n - 1), f (BraidGroup.adjSwap n i) = g (BraidGroup.adjSwap n i)) : f = g :=
  MonoidHom.eq_of_eqOn_denseM (BraidGroup.mclosure_range_adjSwap n) (by
    rintro _ ⟨i, rfl⟩
    exact h i)

/-- Adding a strand preserves the local relations. -/
theorem Rel.lift {a b : MarkedWord n k} (h : Rel n k a b) : Rel (n + 1) k a.lift b.lift := by
  cases h with
  | flip i b => exact Rel.flip _ b
  | cancel i => exact Rel.cancel _
  | far i j x y h => exact Rel.far _ _ x y h
  | braid i j x h => exact Rel.braid _ _ x h
  | same i b j => exact Rel.same _ b j

/-- Renumbering the marks preserves the local relations. -/
theorem Rel.rename (σ : Fin k → Fin k) {a b : MarkedWord n k} (h : Rel n k a b) :
    Rel n k (a.rename σ) (b.rename σ) := by
  cases h with
  | flip i b => exact Rel.flip i b
  | cancel i => exact Rel.cancel i
  | far i j x y h => exact Rel.far i j _ _ h
  | braid i j x h => exact Rel.braid i j _ h
  | same i b j => exact Rel.same i b (σ j)

/-- Adding a strand is compatible with the local relations. -/
theorem exists_liftHom (n k : ℕ) : ∃ ι : Q n k →* Q (n + 1) k,
    ∀ w : MarkedWord n k, ι (mkQ w) = mkQ w.lift := by
  let f : FreeMonoid (Fin (n - 1) × (Bool ⊕ Fin k)) →* Q (n + 1) k :=
    (relCon (n + 1) k).mk'.comp
      (FreeMonoid.map fun l => (⟨l.1.val, by have := l.1.isLt; omega⟩, l.2))
  have hf : ∀ a, f a = mkQ (MarkedWord.lift (FreeMonoid.toList a)) := fun a => rfl
  have H : relCon n k ≤ Con.ker f := by
    refine Con.conGen_le.2 fun a b hab => ?_
    rw [Con.ker_rel, hf, hf]
    exact mkQ_eq_of_rel hab.lift
  exact ⟨(relCon n k).lift f H, fun w => (Con.lift_mk' H _).trans (hf _)⟩

/-- The homomorphism of the classes induced by adding a strand. -/
noncomputable def liftHom (n k : ℕ) : Q n k →* Q (n + 1) k :=
  Classical.choose (exists_liftHom n k)

/-- Adding a strand sends the class of a word to the class of the lifted word. -/
theorem liftHom_mkQ (w : MarkedWord n k) : liftHom n k (mkQ w) = mkQ w.lift :=
  Classical.choose_spec (exists_liftHom n k) w

/-- Renumbering the marks is compatible with the local relations. -/
theorem exists_renameHom (n : ℕ) {k : ℕ} (σ : Fin k → Fin k) : ∃ ρ : Q n k →* Q n k,
    ∀ w : MarkedWord n k, ρ (mkQ w) = mkQ (w.rename σ) := by
  let f : FreeMonoid (Fin (n - 1) × (Bool ⊕ Fin k)) →* Q n k :=
    (relCon n k).mk'.comp (FreeMonoid.map fun l => (l.1, Sum.map id σ l.2))
  have hf : ∀ a, f a = mkQ (MarkedWord.rename σ (FreeMonoid.toList a)) := fun a => rfl
  have H : relCon n k ≤ Con.ker f := by
    refine Con.conGen_le.2 fun a b hab => ?_
    rw [Con.ker_rel, hf, hf]
    exact mkQ_eq_of_rel (hab.rename σ)
  exact ⟨(relCon n k).lift f H, fun w => (Con.lift_mk' H _).trans (hf _)⟩

/-- The homomorphism of the classes induced by renumbering the marks. -/
noncomputable def renameHom (n : ℕ) {k : ℕ} (σ : Fin k → Fin k) : Q n k →* Q n k :=
  Classical.choose (exists_renameHom n σ)

/-- Renumbering the marks sends the class of a word to the class of the renumbered word. -/
theorem renameHom_mkQ (σ : Fin k → Fin k) (w : MarkedWord n k) :
    renameHom n σ (mkQ w) = mkQ (w.rename σ) :=
  Classical.choose_spec (exists_renameHom n σ) w

/-- Extending permutations by a fixed last slot is multiplicative. -/
theorem upPerm_mul (p q : Equiv.Perm (Fin n)) : upPerm (p * q) = upPerm p * upPerm q :=
  (Equiv.Perm.extendDomain_mul _ p q).symm

/-- The identity extends to the identity. -/
theorem upPerm_one : upPerm (1 : Equiv.Perm (Fin n)) = 1 :=
  Equiv.Perm.extendDomain_one _

/-- The transposition of two neighbouring slots extends to the transposition of the same
slots. -/
theorem upPerm_adjSwap (i : Fin (n - 1)) :
    upPerm (BraidGroup.adjSwap n i) =
      BraidGroup.adjSwap (n + 1) ⟨i.val, by have := i.isLt; omega⟩ := by
  have hi := i.isLt
  refine Equiv.ext fun x => ?_
  induction x using Fin.lastCases with
  | last =>
    have h1 : upPerm (BraidGroup.adjSwap n i) (Fin.last n) = Fin.last n := by
      apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
      rintro ⟨y, hy⟩
      exact (Fin.castSucc_lt_last y).ne hy
    rw [h1]
    refine (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm <;>
    · rw [Ne, Fin.ext_iff]
      simp only [Fin.val_last]
      omega
  | cast y =>
    have h1 : upPerm (BraidGroup.adjSwap n i) y.castSucc =
        (BraidGroup.adjSwap n i y).castSucc :=
      Equiv.Perm.viaFintypeEmbedding_apply_image _ Fin.castSuccEmb y
    rw [h1]
    exact ((Fin.castSucc_injective n).swap_apply _ _ _).symm

/-- Adding a strand sends the class of a permutation to the class of its extension by a fixed
last slot. -/
theorem liftHom_permHom (g : Equiv.Perm (Fin n)) :
    liftHom n k (permHom n k g : Q n k) = permHom (n + 1) k (upPerm g) := by
  let upHom : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) :=
    { toFun := upPerm
      map_one' := upPerm_one
      map_mul' := upPerm_mul }
  have key : (liftHom n k).comp ((Units.coeHom (Q n k)).comp (permHom n k)) =
      (Units.coeHom (Q (n + 1) k)).comp ((permHom (n + 1) k).comp upHom) := by
    refine permHom_ext fun i => ?_
    change liftHom n k (permHom n k (BraidGroup.adjSwap n i) : Q n k) =
      permHom (n + 1) k (upPerm (BraidGroup.adjSwap n i))
    rw [permHom_adjSwap, liftHom_mkQ, upPerm_adjSwap, permHom_adjSwap]
    rfl
  exact DFunLike.congr_fun key g

/-- Renumbering the marks does not change the class of a permutation. -/
theorem renameHom_permHom (σ : Fin k → Fin k) (g : Equiv.Perm (Fin n)) :
    renameHom n σ (permHom n k g : Q n k) = permHom n k g := by
  have key : (renameHom n σ).comp ((Units.coeHom (Q n k)).comp (permHom n k)) =
      (Units.coeHom (Q n k)).comp (permHom n k) := by
    refine permHom_ext fun i => ?_
    change renameHom n σ (permHom n k (BraidGroup.adjSwap n i) : Q n k) =
      permHom n k (BraidGroup.adjSwap n i)
    rw [permHom_adjSwap, renameHom_mkQ]
    rfl
  exact DFunLike.congr_fun key g

/-- Conjugation, stabilisation and renumbering of the marks, for classes of marked words. -/
inductive CE (k : ℕ) : (Σ n, Q n k) → (Σ n, Q n k) → Prop
  | conj {n : ℕ} (x y : Q n k) : CE k ⟨n, x * y⟩ ⟨n, y * x⟩
  | stab {n : ℕ} (hn : 0 < n) (x : Q n k) :
      CE k ⟨n, x⟩ ⟨n + 1, liftHom n k x * mkQ [(⟨n - 1, by omega⟩, Sum.inl true)]⟩
  | rename {n : ℕ} (σ : Equiv.Perm (Fin k)) (x : Q n k) : CE k ⟨n, x⟩ ⟨n, renameHom n σ x⟩

/-- Words joined by local relations inside words are joined by moves. -/
theorem Loc.eqvGen_step {a b : MarkedWord n k} (h : Loc a b) :
    Relation.EqvGen (Step k) ⟨n, a⟩ ⟨n, b⟩ := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (Step.loc h)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The two products of two words are joined by rotations. -/
theorem eqvGen_step_append_comm (u v : MarkedWord n k) :
    Relation.EqvGen (Step k) ⟨n, u ++ v⟩ ⟨n, v ++ u⟩ := by
  induction u generalizing v with
  | nil =>
    rw [List.nil_append, List.append_nil]
    exact Relation.EqvGen.refl _
  | cons a u ih =>
    have h1 : Relation.EqvGen (Step k) ⟨n, a :: (u ++ v)⟩ ⟨n, u ++ v ++ [a]⟩ :=
      Relation.EqvGen.rel _ _ (Step.rot a (u ++ v))
    have h2 := ih (v ++ [a])
    rw [List.append_assoc] at h1
    rw [List.append_assoc, List.singleton_append] at h2
    exact Relation.EqvGen.trans _ _ _ h1 h2

/-- Classes joined by conjugations, stabilisations and renumberings are classes of words joined
by moves. -/
theorem eqvGen_step_of_eqvGen_ce {n n' : ℕ} {w : MarkedWord n k} {w' : MarkedWord n' k}
    (h : Relation.EqvGen (CE k) ⟨n, mkQ w⟩ ⟨n', mkQ w'⟩) :
    Relation.EqvGen (Step k) ⟨n, w⟩ ⟨n', w'⟩ := by
  have key : ∀ x y : Σ n, Q n k, Relation.EqvGen (CE k) x y →
      ∀ (a : MarkedWord x.1 k) (b : MarkedWord y.1 k), mkQ a = x.2 → mkQ b = y.2 →
        Relation.EqvGen (Step k) ⟨x.1, a⟩ ⟨y.1, b⟩ := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      intro a b ha hb
      cases hxy with
      | conj p q =>
        obtain ⟨u, rfl⟩ := mkQ_surjective p
        obtain ⟨v, rfl⟩ := mkQ_surjective q
        have h1 : Loc a (u ++ v) := mkQ_eq_mkQ_iff.1 ha
        have h2 : Loc (v ++ u) b := mkQ_eq_mkQ_iff.1 hb.symm
        exact Relation.EqvGen.trans _ _ _ h1.eqvGen_step
          (Relation.EqvGen.trans _ _ _ (eqvGen_step_append_comm u v) h2.eqvGen_step)
      | @stab m hn p =>
        obtain ⟨u, rfl⟩ := mkQ_surjective p
        have h1 : Loc a u := mkQ_eq_mkQ_iff.1 ha
        have h2 : Loc (u.lift ++ [(⟨m - 1, by omega⟩, Sum.inl true)]) b :=
          mkQ_eq_mkQ_iff.1 (by rw [mkQ_append, ← liftHom_mkQ]; exact hb.symm)
        exact Relation.EqvGen.trans _ _ _ h1.eqvGen_step
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Step.stab hn u true))
            h2.eqvGen_step)
      | rename σ p =>
        obtain ⟨u, rfl⟩ := mkQ_surjective p
        have h1 : Loc a u := mkQ_eq_mkQ_iff.1 ha
        have h2 : Loc (u.rename σ) b :=
          mkQ_eq_mkQ_iff.1 (by rw [← renameHom_mkQ]; exact hb.symm)
        exact Relation.EqvGen.trans _ _ _ h1.eqvGen_step
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Step.rename σ u))
            h2.eqvGen_step)
    | refl x =>
      intro a b ha hb
      exact (mkQ_eq_mkQ_iff.1 (ha.trans hb.symm)).eqvGen_step
    | symm x y _ ih =>
      intro a b ha hb
      exact Relation.EqvGen.symm _ _ (ih b a hb ha)
    | trans x y z _ _ ih₁ ih₂ =>
      intro a b ha hb
      obtain ⟨c, hc⟩ := mkQ_surjective y.2
      exact Relation.EqvGen.trans _ _ _ (ih₁ a c ha hc) (ih₂ c b hc hb)
  exact key _ _ h w w' rfl rfl

end MarkedWord

end Braid
