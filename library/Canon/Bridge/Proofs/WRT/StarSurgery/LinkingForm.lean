import Canon.Other.Proofs.Lemmas.Braid.Closure.Linking
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel
import Canon.Other.Proofs.Lemmas.Braid.Word.BandGenerator
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Manifold.IntegralForm

/-!
# The linking form of the model link of a Seifert manifold

The nodes of the model are the pairs of positions that are clasped: each position of a chain with
the one before it, the first with the centre. Off the diagonal the linking matrix is one at the
nodes and zero elsewhere, so its form is the sum over the positions of the framing times the square
plus twice the products at the nodes.

## Main definitions

* `WRT.chainNodes`, `WRT.starNodes`: the nodes.

## Main results

* `WRT.realForm_linkingMatrix_of_isSeifertModel`: the form of the linking matrix.
-/

noncomputable section

open Finset Canon Canon.BraidGroup Matrix

namespace WRT

/-- The nodes of a chain at the positions from `o`, the first with the position `prev`. -/
def chainNodes : List ℤ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | _ :: cs, prev, o => (prev, o) :: chainNodes cs o (o + 1)

/-- The nodes of the chains, the first beginning after the position `o`, all at the centre `0`. -/
def starNodes : List (List ℤ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | c :: cs, o => chainNodes c 0 (o + 1) ++ starNodes cs (o + c.length)

/-- There is a node for each component of a chain. -/
@[simp]
theorem length_chainNodes : ∀ (cs : List ℤ) (prev o : ℕ), (chainNodes cs prev o).length = cs.length
  | [], _, _ => rfl
  | _ :: cs, _, o => congrArg (· + 1) (length_chainNodes cs o (o + 1))

/-- There is a node for each component of the chains. -/
@[simp]
theorem length_starNodes :
    ∀ (cs : List (List ℤ)) (o : ℕ), (starNodes cs o).length = cs.flatten.length
  | [], _ => rfl
  | c :: cs, o => by simp [starNodes, length_starNodes cs]

/-- The upper positions of the nodes of a chain are consecutive. -/
theorem map_snd_chainNodes : ∀ (cs : List ℤ) (prev o : ℕ),
    (chainNodes cs prev o).map Prod.snd = List.range' o cs.length
  | [], _, _ => rfl
  | _ :: cs, _, o => by
    simp [chainNodes, map_snd_chainNodes cs o (o + 1), List.range'_succ]

/-- The upper positions of the nodes of the chains are consecutive. -/
theorem map_snd_starNodes : ∀ (cs : List (List ℤ)) (o : ℕ),
    (starNodes cs o).map Prod.snd = List.range' (o + 1) cs.flatten.length
  | [], _ => rfl
  | c :: cs, o => by
    simp only [starNodes, List.map_append, map_snd_chainNodes, map_snd_starNodes cs,
      List.flatten_cons, List.length_append]
    rw [show o + c.length + 1 = o + 1 + c.length by omega, List.range'_append_1]

/-- A node of a chain goes up. -/
theorem fst_lt_snd_of_mem_chainNodes : ∀ {cs : List ℤ} {prev o : ℕ} {e : ℕ × ℕ},
    prev < o → e ∈ chainNodes cs prev o → e.1 < e.2
  | _ :: _, _, o, _, h, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h
    · exact fst_lt_snd_of_mem_chainNodes (Nat.lt_succ_self o) he

/-- A node of the chains goes up and stays within the strands. -/
theorem lt_of_mem_starNodes {cs : List (List ℤ)} {o : ℕ} {e : ℕ × ℕ}
    (he : e ∈ starNodes cs o) : e.1 < e.2 ∧ e.2 < o + 1 + cs.flatten.length := by
  refine ⟨?_, ?_⟩
  · induction cs generalizing o with
    | nil => simp [starNodes] at he
    | cons c cs ih =>
      rcases List.mem_append.1 he with he | he
      · exact fst_lt_snd_of_mem_chainNodes (Nat.succ_pos o) he
      · exact ih he
  · have := List.mem_map_of_mem (f := Prod.snd) he
    rw [map_snd_starNodes, List.mem_range'_1] at this
    exact this.2

/-- The braid of a chain is the product of the squared bands of its nodes. -/
theorem chainBraid_eq_prod (n : ℕ) : ∀ (cs : List ℤ) (o : ℕ), chainBraid n o cs.length =
    ((chainNodes cs 0 (o + 1)).map fun e => natBand n e.1 e.2 ^ 2).prod := by
  intro cs o
  have key : ∀ (cs : List ℤ) (prev o' : ℕ), chainNodes cs prev o' =
      (List.range cs.length).map fun j => (if j = 0 then prev else o' + j - 1, o' + j) := by
    intro cs
    induction cs with
    | nil => intros; rfl
    | cons c cs ih =>
      intro prev o'
      rw [chainNodes, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp) (List.map_congr_left fun j _ => ?_)
      rcases j with _ | j
      · simp
      · simp; omega
  rw [chainBraid, key, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp_apply]
  rcases j with _ | j
  · simp
  · simp [show o + 1 + (j + 1) = o + (j + 1) + 1 by omega, add_assoc]

/-- The braid of the chains is the product of the squared bands of the nodes. -/
theorem chainsBraid_eq_prod (n : ℕ) : ∀ (cs : List (List ℤ)) (o : ℕ), chainsBraid n cs o =
    ((starNodes cs o).map fun e => natBand n e.1 e.2 ^ 2).prod
  | [], _ => rfl
  | c :: cs, o => by
    rw [chainsBraid, chainBraid_eq_prod, chainsBraid_eq_prod n cs, starNodes, List.map_append,
      List.prod_append]

variable {n : ℕ}

/-- A squared band generator is a band element of its two positions. -/
theorem exists_isBand_natBand_sq {s t : ℕ} (hst : s < t) (ht : t < n) :
    ∃ g : pureBraidGroup n, (g : BraidGroup n) = natBand n s t ^ 2 ∧
      IsBand ⟨s, hst.trans ht⟩ ⟨t, ht⟩ g := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hst) with rfl | hlt
    · exact ⟨bandElement 1 ⟨s, by omega⟩, by
          simp [bandElement, natGen_of_lt (by omega : s < n - 1)],
        1, ⟨s, by omega⟩, rfl, by simp [left, right]⟩
    · obtain ⟨g, hg, hb⟩ := ih hlt (by omega)
      have hp : natGen n t * g * (natGen n t)⁻¹ ∈ pureBraidGroup n :=
        (MonoidHom.normal_ker _).conj_mem _ g.2 _
      refine ⟨⟨_, hp⟩, ?_, ?_⟩
      · show natGen n t * g * (natGen n t)⁻¹ = _
        rw [hg, natBand_succ hlt, conj_pow]
      · have h := hb.conj_of_eq (natGen n t) ⟨_, hp⟩ rfl
        have hperm : toPerm (natGen n t) =
            Equiv.swap (left ⟨t, by omega⟩) (right ⟨t, by omega⟩) := by
          rw [natGen_of_lt (by omega : t < n - 1), toPerm_σ]
        convert h using 1
        · rw [hperm]
          exact (Equiv.swap_apply_of_ne_of_ne (by simp [left, Fin.ext_iff]; omega)
            (by simp [right, Fin.ext_iff]; omega)).symm
        · rw [hperm]
          exact (Equiv.swap_apply_left _ _).symm

/-- The count of crossings of a product of squared bands. -/
theorem crossingCount_prod_natBand_sq {κ : Type*} (f : Fin n → κ) (z : Sym2 κ) :
    ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e.1 < e.2 ∧ e.2 < n) →
      toPerm (l.map fun e => natBand n e.1 e.2 ^ 2).prod = 1 ∧
      crossingCount (l.map fun e => natBand n e.1 e.2 ^ 2).prod f z =
        (l.map fun e => if h : e.1 < e.2 ∧ e.2 < n then
          2 * pairIndicator z (f ⟨e.1, h.1.trans h.2⟩) (f ⟨e.2, h.2⟩) else 0).sum
  | [], _ => by
    refine ⟨map_one _, ?_⟩
    rw [List.map_nil, List.prod_nil, ← ofWord_nil, crossingCount_ofWord]
    rfl
  | e :: l, h => by
    obtain ⟨hl, hl'⟩ := crossingCount_prod_natBand_sq f z l fun x hx =>
      h x (List.mem_cons_of_mem _ hx)
    obtain ⟨he₁, he₂⟩ := h e List.mem_cons_self
    obtain ⟨g, hg, hb⟩ := exists_isBand_natBand_sq he₁ he₂
    have hg1 : toPerm (natBand n e.1 e.2 ^ 2) = 1 := hg ▸ g.2
    rw [List.map_cons, List.prod_cons, map_mul, hg1, hl, one_mul]
    refine ⟨rfl, ?_⟩
    rw [crossingCount_mul, hg1, Equiv.Perm.coe_one, Function.comp_id, hl', List.map_cons,
      List.sum_cons, dif_pos ⟨he₁, he₂⟩, ← hg, crossingCount_band_labels hb]

/-- Off the diagonal the linking matrix of the model counts the nodes at the pair. -/
theorem linkingMatrix_of_isSeifertModel {L : SpatialFramedLink} {cs : List (List ℤ)}
    {e : Fin (seifertStrands cs 0) ≃ Fin L.numComponents} (hL : L.IsSeifertModel cs 0 e)
    (a b : Fin (seifertStrands cs 0)) :
    L.linkingMatrix (e a) (e b) = (if a = b then seifertFraming cs a else 0) +
      ((starNodes cs 0).map fun p => (if p.1 = (a : ℕ) ∧ p.2 = (b : ℕ) then 1 else 0) +
        if p.1 = (b : ℕ) ∧ p.2 = (a : ℕ) then (1 : ℤ) else 0).sum := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · rw [if_pos rfl, SpatialFramedLink.linkingMatrix, dif_pos rfl, hL.2, left_eq_add]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have := (lt_of_mem_starNodes hp).1
    rw [if_neg (by omega), add_zero]
  obtain ⟨φ, hφ, hcl⟩ := hL.1
  set F : SpatialFramedLink := ⟨L.toLink, φ, hφ⟩
  have hne : e a ≠ e b := e.injective.ne hab
  have hF : F.linkingMatrix (e a) (e b) = L.linkingMatrix (e a) (e b) := by
    simp only [SpatialFramedLink.linkingMatrix, dif_neg hne]
    rfl
  have hmem : ∀ p ∈ starNodes cs 0, p.1 < p.2 ∧ p.2 < seifertStrands cs 0 := fun p hp =>
    ⟨(lt_of_mem_starNodes hp).1, by
      have := (lt_of_mem_starNodes hp).2; simp only [seifertStrands]; omega⟩
  set z : Sym2 (Fin L.numComponents) := s(e a, e b)
  have hbraid : seifertBraid cs 0 =
      ((starNodes cs 0).map fun p => natBand (seifertStrands cs 0) p.1 p.2 ^ 2).prod := by
    rw [seifertBraid, handlesBraid, mul_one, chainsBraid_eq_prod]
  obtain ⟨w, hw⟩ := ofWord_surjective (seifertBraid cs 0)
  rw [← hw] at hcl
  have hsum := hcl.crossingLabelSum_eq (G := pairIndicator z) (pairIndicator_comm z) id
  rw [Function.id_comp, ← crossingCount_ofWord, hw, hbraid,
    (crossingCount_prod_natBand_sq _ z _ hmem).2] at hsum
  have hpick : ∑ j, ∑ k, F.linkingMatrix j k • pairIndicator z j k =
      2 * L.linkingMatrix (e a) (e b) := by
    rw [sum_eq_add (e a) (e b) hne (fun j _ hj => sum_eq_zero fun k _ => ?_)
      (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h)]
    · rw [sum_eq_single (e b) (fun k _ hk => ?_) (fun h => absurd (mem_univ _) h),
        sum_eq_single (e a) (fun k _ hk => ?_) (fun h => absurd (mem_univ _) h), two_mul, ← hF]
      · simp [pairIndicator, z, (F.isSymm_linkingMatrix.apply (e a) (e b))]
      · simp [pairIndicator, z, hk, hne.symm]
      · simp [pairIndicator, z, hk, hne]
    · simp [pairIndicator, z, hj.1, hj.2]
  rw [if_neg hab, zero_add]
  refine mul_left_cancel₀ two_ne_zero (hpick.symm.trans (hsum.symm.trans ?_))
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [dif_pos (hmem p hp)]
  congr 1
  have := (hmem p hp).1
  simp only [pairIndicator, z, Sym2.eq_iff, e.injective.eq_iff, Fin.ext_iff]
  split_ifs <;> omega

/-- **The form of the linking matrix of the model.** -/
theorem realForm_linkingMatrix_of_isSeifertModel {L : SpatialFramedLink} {cs : List (List ℤ)}
    {e : Fin (seifertStrands cs 0) ≃ Fin L.numComponents} (hL : L.IsSeifertModel cs 0 e)
    (x : Fin L.numComponents → ℝ) (X : ℕ → ℝ)
    (hX : ∀ a : Fin (seifertStrands cs 0), X a = x (e a)) :
    IntegralForm.realForm L.linkingMatrix x =
      (((starNodes cs 0).zip cs.flatten).map fun p =>
        (p.2 : ℝ) * X p.1.2 ^ 2 + 2 * X p.1.1 * X p.1.2).sum := by
  classical
  have hN : seifertStrands cs 0 = cs.flatten.length + 1 := by simp [seifertStrands]; omega
  have h1 : IntegralForm.realForm L.linkingMatrix x =
      ∑ a : Fin (seifertStrands cs 0), ∑ b : Fin (seifertStrands cs 0),
        X a * ((L.linkingMatrix (e a) (e b) : ℝ) * X b) := by
    simp only [IntegralForm.realForm, Matrix.toQuadraticForm', 
      LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', dotProduct, mulVec, mul_sum, Matrix.map_apply, hX,
      ← e.sum_comp (fun j => ∑ k, x j * (_ * x k))]
    exact sum_congr rfl fun a _ => (e.sum_comp _).symm
  have hnode : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 < p.2 ∧ p.2 < seifertStrands cs 0) →
      ∑ a : Fin (seifertStrands cs 0), ∑ b : Fin (seifertStrands cs 0),
        X a * (((l.map fun p => (if p.1 = (a : ℕ) ∧ p.2 = (b : ℕ) then 1 else 0) +
          if p.1 = (b : ℕ) ∧ p.2 = (a : ℕ) then (1 : ℤ) else 0).sum : ℤ) * X b) =
      (l.map fun p => 2 * X p.1 * X p.2).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨h₁, h₂⟩ := hl p List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, mul_add, sum_add_distrib]
      rw [ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      congr 1
      rw [sum_eq_single ⟨p.1, h₁.trans h₂⟩ ?_ (by simp), sum_eq_single ⟨p.2, h₂⟩ ?_ (by simp),
        sum_eq_single ⟨p.2, h₂⟩ ?_ (by simp), sum_eq_single ⟨p.1, h₁.trans h₂⟩ ?_ (by simp)]
      · simp
        ring
      all_goals
        intro c _ hc
        simp [Fin.ext_iff] at hc
        simp [Ne.symm hc]
  rw [h1]
  simp only [linkingMatrix_of_isSeifertModel hL, Int.cast_add, add_mul, mul_add, sum_add_distrib]
  rw [hnode _ fun p hp => ⟨(lt_of_mem_starNodes hp).1, by
    have := (lt_of_mem_starNodes hp).2; omega⟩]
  have hdiag : ∑ a : Fin (seifertStrands cs 0), ∑ b : Fin (seifertStrands cs 0),
      X a * (((if a = b then seifertFraming cs a else 0 : ℤ) : ℝ) * X b) =
      (((starNodes cs 0).zip cs.flatten).map fun p => (p.2 : ℝ) * X p.1.2 ^ 2).sum := by
    simp only [apply_ite (Int.cast (R := ℝ)), Int.cast_zero, ite_mul, zero_mul, mul_ite, mul_zero,
      sum_ite_eq, mem_univ, if_true]
    rw [Fin.sum_univ_eq_sum_range (fun a => X a * ((seifertFraming cs a : ℝ) * X a)), hN,
      sum_range_succ']
    simp only [seifertFraming, List.getD_cons_succ, List.getD_cons_zero, Int.cast_zero, zero_mul,
      mul_zero, add_zero]
    have := map_snd_starNodes cs 0
    rw [show (((starNodes cs 0).zip cs.flatten).map fun p => (p.2 : ℝ) * X p.1.2 ^ 2) =
        ((List.range' 1 cs.flatten.length).zip cs.flatten).map fun p => (p.2 : ℝ) * X p.1 ^ 2 by
      rw [← zero_add 1, ← this, ← List.map_id' cs.flatten, List.zip_map, List.map_map]
      simp [Function.comp_def]]
    generalize cs.flatten = f
    induction f using List.reverseRecOn with
    | nil => simp
    | append_singleton f c ih =>
      rw [List.length_append, List.length_singleton, sum_range_succ, List.range'_1_concat,
        List.zip_append (by simp), List.map_append, List.sum_append, ← ih]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
      · rw [List.getD_append _ _ _ _ (mem_range.1 hi)]
      · simp [add_comm 1]
        ring
  rw [hdiag, List.sum_map_add]
  congr 2
  conv_lhs => rw [← List.map_fst_zip (l₁ := starNodes cs 0) (l₂ := cs.flatten) (by simp)]
  rw [List.map_map]
  simp [Function.comp_def]

end WRT

end
