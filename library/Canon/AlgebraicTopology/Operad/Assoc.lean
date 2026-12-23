/-
The operad of symmetric groups, which governs associative multiplications.
-/
import Canon.AlgebraicTopology.Operad.Basic
import Canon.GroupTheory.Perm.Word
import Mathlib.Data.Fintype.Perm

/-!
# The associative operad

The symmetric groups form a discrete operad `M`, the associative operad: `M(j)` is `Σ_j`, so `M(0)`
has a single point, and the unit is the identity in `Σ_1`.  `Σ_j` acts on `M(j)` from the right by
right multiplication.  For the composition `γ : M(k) × M(j₁) × ⋯ × M(j_k) → M(j₁ + ⋯ + j_k)` there
is exactly one choice that is compatible with the two equivariance axioms of an operad and carries
identities to the identity.  Explicitly, `γ(c; d₁, …, d_k)` rearranges the `k` blocks in the order
`c`, and moves the letter `r` of the block `i` to the letter `dᵢ r` of the block `c i`.

The identities between permutations are checked on words: a permutation is determined by the list
of values of its inverse, and on these lists `γ` is a concatenation.

## Main definitions

* `Operad.assoc`: the operad `M`.
-/

open scoped BigOperators

/-- Cutting a list indexed by `Fin (n₁ + ⋯ + n_k)` into blocks of lengths `n₁, …, n_k` and joining
the blocks again gives back the list. -/
theorem List.ofFn_eq_flatten_ofFn_finSigmaFinEquiv
    {α : Type*} {m : ℕ} (sz : Fin m → ℕ) (w : Fin (∑ b, sz b) → α) :
    List.ofFn w =
      (List.ofFn fun b => List.ofFn fun x => w (finSigmaFinEquiv ⟨b, x⟩)).flatten := by
  induction m with
  | zero =>
    rw [List.ofFn_congr (Fin.sum_univ_zero sz) w, List.ofFn_zero, List.ofFn_zero,
      List.flatten_nil]
  | succ m ih =>
    -- the last block is separated on the left, then on the right
    rw [List.ofFn_congr (Fin.sum_univ_castSucc sz) w, List.ofFn_add]
    rw [List.ofFn_succ' (n := m), List.concat_eq_append]
    rw [List.flatten_append, List.flatten_singleton]
    rw [ih (fun b => sz b.castSucc)]
    congr 2
    · refine congrArg List.ofFn (funext fun b => congrArg List.ofFn (funext fun x =>
        congrArg w (Fin.ext ?_)))
      simp only [finSigmaFinEquiv_apply, Fin.val_castLE, Fin.val_cast]
      rfl
    · refine funext fun x => congrArg w (Fin.ext ?_)
      simp only [finSigmaFinEquiv_apply, Fin.val_natAdd, Fin.val_cast]
      rfl

/-- A permutation is determined by the word of its inverse. -/
theorem Equiv.Perm.ext_ofFn_symm {m : ℕ} {p q : Equiv.Perm (Fin m)}
    (hpq : List.ofFn p.symm = List.ofFn q.symm) : p = q := by
  have inv_eq : p.symm = q.symm := Equiv.Perm.ext_ofFn hpq
  have key := congrArg Equiv.symm inv_eq
  rwa [Equiv.symm_symm, Equiv.symm_symm] at key

namespace Operad

/-- Relabelling in the associative operad, `p ↦ p ∘ f⁻¹`.  The result takes values in `Fin a`,
which is identified with `Fin b` by the bijection preserving the order. -/
def assocRelabel {a b : ℕ} (f : Fin a ≃ Fin b) (p : Equiv.Perm (Fin a)) :
    Equiv.Perm (Fin b) :=
  f.symm.trans <| p.trans <| finCongr <| Fin.equiv_iff_eq.mp ⟨f⟩

/-- Composition in the associative operad.  The `s₁ + ⋯ + s_k` letters are cut into `k` blocks of
sizes `s₁, …, s_k`; the letter `r` of the block `i` goes to the letter `hᵢ r` of the block `g i`.
In the target the same blocks appear in the order `g`, that is, the block `p` there has size
`s_{g⁻¹ p}`. -/
def assocComp {k : ℕ} (s : Fin k → ℕ) (g : Equiv.Perm (Fin k))
    (h : ∀ i, Equiv.Perm (Fin (s i))) :
    Equiv.Perm (Fin (∑ i, s i)) :=
  finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongrRight h).trans
      ((Equiv.sigmaCongrLeft' g).trans
        (finSigmaFinEquiv.trans (finCongr (Equiv.sum_comp g.symm s)))))

/-- Passing from `p` to `p ∘ f⁻¹` applies `f` to each letter in the word of the inverse. -/
theorem ofFn_symm_assocRelabel {a b : ℕ} (f : Fin a ≃ Fin b) (p : Equiv.Perm (Fin a)) :
    List.ofFn (assocRelabel f p).symm = (List.ofFn p.symm).map f := by
  obtain rfl : a = b := Fin.equiv_iff_eq.mp ⟨f⟩
  rw [List.map_ofFn]
  rfl

/-- To write the word of the inverse of `γ(g; h₁, …, h_k)`, read the word of the inverse of `g` and
replace each letter `i` by the word of the inverse of `hᵢ`, placed in the block `i`. -/
theorem ofFn_symm_assocComp {k : ℕ} (s : Fin k → ℕ) (g : Equiv.Perm (Fin k))
    (h : ∀ i, Equiv.Perm (Fin (s i))) :
    List.ofFn (assocComp s g h).symm =
      List.wordComp s (List.ofFn g.symm) fun i => List.ofFn (h i).symm := by
  have total : ∑ i, s (g.symm i) = ∑ i, s i := Equiv.sum_comp g.symm s
  have uncast : ∀ z : Fin (∑ i, s (g.symm i)),
      (finCongr total).symm (Fin.cast total z) = z := fun _ => rfl
  rw [List.ofFn_congr total.symm, List.ofFn_eq_flatten_ofFn_finSigmaFinEquiv]
  simp only [List.map_ofFn, List.flatMap_def, List.wordComp]
  congr 2
  funext b
  congr 1
  funext x
  simp only [assocComp, Function.comp_apply, Equiv.symm_trans_apply, uncast,
    Equiv.symm_apply_apply, Equiv.symm_symm]
  rfl

theorem assocRelabel_refl {n : ℕ} (p : Equiv.Perm (Fin n)) :
    assocRelabel (Equiv.refl (Fin n)) p = p :=
  Equiv.ext fun _ => rfl

theorem assocRelabel_trans {a b c : ℕ} (f : Fin a ≃ Fin b) (f' : Fin b ≃ Fin c)
    (p : Equiv.Perm (Fin a)) :
    assocRelabel (f.trans f') p = assocRelabel f' (assocRelabel f p) :=
  Equiv.ext fun _ => rfl

theorem assocComp_one_left {n : ℕ} (p : Equiv.Perm (Fin n)) :
    assocComp (fun _ : Fin 1 => n) 1 (fun _ => p) = assocRelabel
      ((Equiv.uniqueSigma fun _ : Fin 1 => Fin n).symm.trans finSigmaFinEquiv) p := by
  have inv_one : (1 : Equiv.Perm (Fin 1)).symm = 1 := rfl
  apply Equiv.Perm.ext_ofFn_symm
  rw [ofFn_symm_assocComp]
  rw [ofFn_symm_assocRelabel]
  simp only [List.wordComp, inv_one, Equiv.Perm.coe_one, Equiv.coe_trans, id_eq, Fin.isValue,
    List.map_ofFn, List.ofFn_zero, List.ofFn_succ, List.flatMap_nil, List.flatMap_cons,
    List.append_nil]
  rfl

theorem assocComp_one_right {n : ℕ} (p : Equiv.Perm (Fin n)) :
    assocComp (fun _ => 1) p (fun _ => 1) = assocRelabel
      ((Equiv.sigmaUnique (Fin n) fun _ => Fin 1).symm.trans finSigmaFinEquiv) p := by
  have inv_one : (1 : Equiv.Perm (Fin 1)).symm = 1 := rfl
  apply Equiv.Perm.ext_ofFn_symm
  rw [ofFn_symm_assocComp]
  rw [ofFn_symm_assocRelabel]
  simp only [List.wordComp, inv_one, Equiv.Perm.coe_one, Equiv.coe_trans, id_eq, Fin.isValue,
    List.ofFn_zero, List.ofFn_succ, List.map_nil, List.map_cons]
  -- all blocks have length one, which turns the concatenation into a `map`
  rw [← List.map_eq_flatMap]
  rw [List.map_ofFn, List.map_ofFn]
  rfl

theorem assocComp_assoc {k : ℕ} (s : Fin k → ℕ) (t : Fin (∑ i, s i) → ℕ)
    (g : Equiv.Perm (Fin k)) (h : ∀ i, Equiv.Perm (Fin (s i)))
    (u : ∀ x, Equiv.Perm (Fin (t x))) :
    assocComp t (assocComp s g h) u =
      assocRelabel
        ((finSigmaFinEquiv (n := fun i => ∑ r, t (finSigmaFinEquiv ⟨i, r⟩))).symm.trans
          ((Equiv.sigmaCongrRight fun i =>
              (finSigmaFinEquiv (n := fun r => t (finSigmaFinEquiv ⟨i, r⟩))).symm).trans
            ((Equiv.sigmaAssoc fun i r => Fin (t (finSigmaFinEquiv ⟨i, r⟩))).symm.trans
              ((Equiv.sigmaCongrLeft (β := fun x => Fin (t x)) finSigmaFinEquiv).trans
                finSigmaFinEquiv))))
        (assocComp (fun i => ∑ r, t (finSigmaFinEquiv ⟨i, r⟩)) g fun i =>
          assocComp (fun r => t (finSigmaFinEquiv ⟨i, r⟩)) (h i) fun r =>
            u (finSigmaFinEquiv ⟨i, r⟩)) := by
  apply Equiv.Perm.ext_ofFn_symm
  simp only [List.wordComp, ofFn_symm_assocRelabel, ofFn_symm_assocComp, List.map_map,
    List.map_flatMap, List.flatMap_map, List.flatMap_assoc]
  -- the two words are indexed by the same triples, so it is enough to compare single letters
  refine List.flatMap_congr fun i _ => ?_
  refine List.flatMap_congr fun r _ => ?_
  refine List.map_congr_left fun z _ => ?_
  simp only [Equiv.coe_trans, Function.comp_apply, Equiv.sigmaCongrLeft_apply,
    Equiv.sigmaCongrRight_apply, Equiv.symm_apply_apply]
  rfl

theorem assocComp_relabel_left {a b : ℕ} (f : Fin a ≃ Fin b) (s : Fin b → ℕ)
    (g : Equiv.Perm (Fin a)) (h : ∀ i, Equiv.Perm (Fin (s i))) :
    assocComp s (assocRelabel f g) h =
      assocRelabel
        (finSigmaFinEquiv.symm.trans
          ((Equiv.sigmaCongrLeft (β := fun i => Fin (s i)) f).trans finSigmaFinEquiv))
        (assocComp (fun i => s (f i)) g fun i => h (f i)) := by
  apply Equiv.Perm.ext_ofFn_symm
  simp only [List.wordComp, ofFn_symm_assocRelabel, ofFn_symm_assocComp, List.map_map,
    List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  refine List.map_congr_left fun z _ => ?_
  simp only [Equiv.coe_trans, Function.comp_apply, Equiv.sigmaCongrLeft_apply,
    Equiv.symm_apply_apply]

theorem assocComp_relabel_right {k : ℕ} (s s' : Fin k → ℕ)
    (f : ∀ i, Fin (s i) ≃ Fin (s' i)) (g : Equiv.Perm (Fin k))
    (h : ∀ i, Equiv.Perm (Fin (s i))) :
    assocComp s' g (fun i => assocRelabel (f i) (h i)) =
      assocRelabel
        (finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight f).trans finSigmaFinEquiv))
        (assocComp s g h) := by
  apply Equiv.Perm.ext_ofFn_symm
  simp only [List.wordComp, ofFn_symm_assocRelabel, ofFn_symm_assocComp, List.map_map,
    List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  refine List.map_congr_left fun z _ => ?_
  simp only [Equiv.coe_trans, Function.comp_apply, Equiv.sigmaCongrRight_apply,
    Equiv.symm_apply_apply]

/-- The *associative operad* `M`.  Its space `M(j)` is the symmetric group `Σ_j` with the discrete
topology (in particular `M(0)` is a point), and its unit is the identity of `Σ_1`.  `Σ_j` acts on
`M(j)` from the right by multiplication, `c · σ = c ∘ σ`.  The composite `γ(c; d₁, …, d_k)` permutes
`j₁ + ⋯ + j_k` letters, cut into `k` blocks of sizes `j₁, …, j_k`: the blocks are rearranged in the
order `c`, and the letter `r` of the block `i` becomes the letter `dᵢ r` of the block `c i`.  Among
the compositions satisfying the two equivariance axioms of an operad, this is the only one for
which a composite of identity permutations is the identity permutation.

Convention: as for every `Operad`, the right action of `σ : Σ_j` is `c · σ = relabel σ⁻¹ c` (see `Operad.permAction`); so right multiplication reads `relabel e c = c ∘ e⁻¹`.
See more: may-geometry-iterated-loop-spaces p.15; may-geometry-iterated-loop-spaces p.15 -/
def assoc : Operad.{0} :=
  { ops := fun n => Equiv.Perm (Fin n), top := fun _ => ⊥
    one := 1, relabel := assocRelabel, comp := assocComp
    continuous_relabel := fun _ => by
      let tops : ∀ n, TopologicalSpace (Equiv.Perm (Fin n)) := fun _ => ⊥
      have disc : ∀ n, DiscreteTopology (Equiv.Perm (Fin n)) := fun _ => ⟨rfl⟩
      refine continuous_of_discreteTopology
    continuous_comp := fun _ => by
      let tops : ∀ n, TopologicalSpace (Equiv.Perm (Fin n)) := fun _ => ⊥
      have disc : ∀ n, DiscreteTopology (Equiv.Perm (Fin n)) := fun _ => ⟨rfl⟩
      refine continuous_of_discreteTopology
    relabel_refl := assocRelabel_refl, relabel_trans := assocRelabel_trans
    one_comp := assocComp_one_left, comp_one := assocComp_one_right, comp_assoc := assocComp_assoc
    comp_relabel_left := assocComp_relabel_left, comp_relabel_right := assocComp_relabel_right }

end Operad
