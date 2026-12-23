import Canon.FoamCategories.Webster.Proofs.CapBox
import Canon.Lemmas.FloerLinks.Webster.CapStrand
import Canon.Lemmas.KLR.RedStrandHom
import Canon.Lemmas.KLR.RestrictionWord
import Canon.Lemmas.KLR.StrandAddition

/-!
# Straight strands beside a cap

A black or red strand added on the right of all strands takes the box below the maximum of a cap
to the box below the maximum at the same place with one strand more above: the diagrams inserted
below the one go to those inserted below the other, times the idempotent of the new strand.

## Main definitions

* `FloerLinks.Webster.IsPictureMap`: a map of blocks that keeps pictures of generators.
* `FloerLinks.Webster.outerStrand`: a black strand added on the right, as an embedding.
* `FloerLinks.Webster.CapPlace.addStrand`, `FloerLinks.Webster.CapPlace.addRed`: the places
  with one strand more.

## Main results

* `FloerLinks.Webster.isStrandFrame_outerStrand`
* `FloerLinks.Webster.isStrandFrame_addRed`
-/

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLRAlgebra (Seq)

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

section Lift

variable {G : Type*} {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- A map that is multiplicative but not unital and takes generators to generators takes
combinations of words to the same combinations, times its value at `1`. -/
theorem map_lift_eq (φ : A →ₙₐ[k] B) {f : G → A} {f' : G → B} (h : ∀ y, φ (f y) = f' y)
    (v : FreeAlgebra k G) :
    φ (FreeAlgebra.lift k f v) = φ 1 * FreeAlgebra.lift k f' v ∧
      φ (FreeAlgebra.lift k f v) = FreeAlgebra.lift k f' v * φ 1 := by
  induction v using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_smul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
    exact ⟨rfl, rfl⟩
  | grade1 y =>
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, ← h, ← map_mul, ← map_mul, one_mul,
      mul_one]
    exact ⟨rfl, rfl⟩
  | mul a b ha hb =>
    rw [map_mul (FreeAlgebra.lift k f), map_mul (FreeAlgebra.lift k f'), map_mul φ]
    constructor
    · rw [ha.1, hb.1, ← mul_assoc, mul_assoc (φ 1) _ (φ 1), ← ha.2, ha.1, ← mul_assoc,
        ← map_mul φ, one_mul, mul_assoc]
    · rw [ha.2, hb.2, ← mul_assoc, mul_assoc (FreeAlgebra.lift k f' a), ← hb.1, hb.2,
        ← mul_assoc, mul_assoc _ (φ 1), ← map_mul φ, one_mul]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, mul_add, add_mul]
    exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩

end Lift

section Pictures

variable {n n' : ℕ} {lam : Fin n → I → ℕ} {lam' : Fin n' → I → ℕ} {μ μ' : Multiset I}

/-- A map of blocks sends the generators at an arrangement to those with the same picture at the
new arrangement, the red strands keeping the numbers that `f` gives. -/
structure IsPictureMap (φ : TensorProductAlgebra Q lam μ →ₙₐ[k] TensorProductAlgebra Q lam' μ')
    (ι : StendhalTriple lam μ → StendhalTriple lam' μ') (f : Fin n → Fin n') : Prop where
  idem : ∀ s, φ (TensorProductAlgebra.idem Q lam s) = TensorProductAlgebra.idem Q lam' (ι s)
  dot : ∀ (b : ℕ) (s : StendhalTriple lam μ), b < Multiset.card μ →
    φ (dotAt Q lam b * TensorProductAlgebra.idem Q lam s) =
      dotAt Q lam' b * TensorProductAlgebra.idem Q lam' (ι s)
  cross : ∀ (b : Fin (Multiset.card μ - 1)) (s : StendhalTriple lam μ), s.Adjacent b →
    φ (crossAt Q lam b * TensorProductAlgebra.idem Q lam s) =
      crossAt Q lam' b * TensorProductAlgebra.idem Q lam' (ι s)
  red : ∀ (m : Fin n) (s t : StendhalTriple lam μ), s.Step m t →
    φ (TensorProductAlgebra.idem Q lam t * redAt Q lam m * TensorProductAlgebra.idem Q lam s) =
        TensorProductAlgebra.idem Q lam' (ι t) * redAt Q lam' (f m) *
          TensorProductAlgebra.idem Q lam' (ι s) ∧
      φ (TensorProductAlgebra.idem Q lam s * redAt Q lam m * TensorProductAlgebra.idem Q lam t) =
        TensorProductAlgebra.idem Q lam' (ι s) * redAt Q lam' (f m) *
          TensorProductAlgebra.idem Q lam' (ι t)

/-- An embedding of strands that keeps all positions keeps pictures. -/
theorem isPictureMap_strandMap (e : StrandEmbedding lam μ μ') (he : ∀ b, (e.pos b : ℕ) = b) :
    IsPictureMap (TensorProductAlgebra.strandMap Q lam e) e.triple id := by
  refine ⟨TensorProductAlgebra.strandMap_idem Q lam e, fun b s hb => ?_, fun b s h => ?_,
    fun m s t h => ⟨?_, ?_⟩⟩
  · rw [dotAt_mul_idem_eq ⟨b, hb⟩, TensorProductAlgebra.strandMap_mk,
      StendhalAlgebra.strandMap_dot, ← dotAt_mul_idem_eq, he]
  · rw [crossAt_mul_idem_eq h, TensorProductAlgebra.strandMap_mk,
      StendhalAlgebra.strandMap_cross, ← crossAt_mul_idem_eq (e.adjacent h)]
    exact congrArg (fun c => crossAt Q lam c * _) (he (KLRAlgebra.lo b))
  · rw [(idem_mul_redAt_mul_idem_eq h).1, TensorProductAlgebra.strandMap_mk,
      StendhalAlgebra.strandMap_up, ← (idem_mul_redAt_mul_idem_eq (e.step h)).1]
    rfl
  · rw [(idem_mul_redAt_mul_idem_eq h).2, TensorProductAlgebra.strandMap_mk,
      StendhalAlgebra.strandMap_down, ← (idem_mul_redAt_mul_idem_eq (e.step h)).2]
    rfl

/-- The map that adds a red strand keeps pictures. -/
theorem isPictureMap_redStrand {m : ℕ} (lam : Fin (m + 1) → I → ℕ) (μ : Multiset I) :
    IsPictureMap (TensorProductAlgebra.redStrandFunctors.hom Q lam μ)
      (StendhalTriple.addRed lam) Fin.castSucc := by
  refine ⟨TensorProductAlgebra.redStrandFunctors.hom_idem Q lam μ, fun b s hb => ?_,
    fun b s h => ?_, fun r s t h => ⟨?_, ?_⟩⟩
  · rw [dotAt_mul_idem_eq ⟨b, hb⟩, TensorProductAlgebra.redStrandFunctors.hom_mk,
      StendhalAlgebra.addRed_dot]
    exact (dotAt_mul_idem_eq (lam := lam) ⟨b, hb⟩).symm
  · rw [crossAt_mul_idem_eq h, TensorProductAlgebra.redStrandFunctors.hom_mk,
      StendhalAlgebra.addRed_cross]
    exact (crossAt_mul_idem_eq _).symm
  · rw [(idem_mul_redAt_mul_idem_eq h).1, TensorProductAlgebra.redStrandFunctors.hom_mk,
      StendhalAlgebra.addRed_up, ← (idem_mul_redAt_mul_idem_eq (h.addRed lam)).1]
  · rw [(idem_mul_redAt_mul_idem_eq h).2, TensorProductAlgebra.redStrandFunctors.hom_mk,
      StendhalAlgebra.addRed_down, ← (idem_mul_redAt_mul_idem_eq (h.addRed lam)).2]

end Pictures

section Insert

variable {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν g : Multiset I}

/-- Neighbours in the box are neighbours below the cap. -/
theorem adjacent_insertTriple (x : CapPlace lamPlus j ν)
    {s : StendhalTriple (capPair lamPlus j) g} {a : Fin (Multiset.card g - 1)}
    (h : s.Adjacent a) {b : Fin (Multiset.card (ν + g) - 1)} (hb : (b : ℕ) = x.pos + a) :
    (insertTriple x s).Adjacent b := fun r => by
  show insertKappa x s r ≠ (b : ℕ) + 1
  have ha := a.isLt
  simp only [insertKappa]
  split_ifs with h1 h2
  · have := (x.2 ⟨r, by omega⟩).1 h1
    have : (x.triple.kappa ⟨r, by omega⟩ : ℕ) ≤ x.pos := this
    omega
  · have := h ⟨r - j, by omega⟩
    have : (s.kappa ⟨r - j, by omega⟩ : ℕ) ≠ (a : ℕ) + 1 := this
    omega
  · have := (x.2 ⟨r - 2, by omega⟩).2 (by simp only; omega)
    have : x.pos ≤ (x.triple.kappa ⟨r - 2, by omega⟩ : ℕ) := this
    omega

variable {n' : ℕ} {lam' : Fin n' → I → ℕ} {μ' : Multiset I}
  {φ : TensorProductAlgebra Q lamPlus (ν + g) →ₙₐ[k] TensorProductAlgebra Q lam' μ'}
  {ι : StendhalTriple lamPlus (ν + g) → StendhalTriple lam' μ'} {f : Fin (l + 2) → Fin n'}

/-- A map that keeps pictures takes the inserted generators to the generators with the same
pictures. -/
theorem IsPictureMap.map_insertGen (hφ : IsPictureMap φ ι f) (x : CapPlace lamPlus j ν)
    (y : StendhalAlgebra.Gen (capPair lamPlus j) g) :
    φ (insertGen x y) =
      Sum.elim (fun s => TensorProductAlgebra.idem Q lam' (ι (insertTriple x s)))
        (Sum.elim
          (fun y => dotAt Q lam' (x.pos + y.1) *
            TensorProductAlgebra.idem Q lam' (ι (insertTriple x y.2)))
          (Sum.elim
            (fun y => crossAt Q lam' (x.pos + y.1.1) *
              TensorProductAlgebra.idem Q lam' (ι (insertTriple x y.1.2)))
            (Sum.elim
              (fun y => TensorProductAlgebra.idem Q lam' (ι (insertTriple x y.1.2.2)) *
                redAt Q lam' (f ⟨j + y.1.1, by omega⟩) *
                TensorProductAlgebra.idem Q lam' (ι (insertTriple x y.1.2.1)))
              fun y => TensorProductAlgebra.idem Q lam' (ι (insertTriple x y.1.2.1)) *
                redAt Q lam' (f ⟨j + y.1.1, by omega⟩) *
                TensorProductAlgebra.idem Q lam' (ι (insertTriple x y.1.2.2))))) y := by
  have hx := x.1.2.isLt
  rcases y with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact hφ.idem _
  · refine hφ.dot _ _ ?_
    rw [Multiset.card_add]
    show (x.1.2 : ℕ) + a < _
    omega
  · refine hφ.cross ⟨x.pos + a, ?_⟩ _ (adjacent_insertTriple x h rfl)
    have := a.isLt
    rw [Multiset.card_add]
    show (x.1.2 : ℕ) + a < _
    omega
  · exact (hφ.red _ _ _ (step_insertTriple x h)).1
  · exact (hφ.red _ _ _ (step_insertTriple x h)).2

end Insert

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} [Fact (IsParameterPolynomials C Q)]
  {D : ℕ} {w : List I}

/-- The generators of what a box kills. -/
abbrev boxGens (C : CartanDatum I) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)
    {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}
    (x : CapPlace lamPlus j ν) :
    Set (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
  insert (1 - capIdem C Q w x) ((fun v => insertDiagram x v) ''
    {v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)) |
      TensorProductAlgebra.flip Q (capPair lamPlus j)
          (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) ∈
        Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
          (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
            Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)))})

section Black

variable {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

omit [Fintype I] [DecidableEq I] in
/-- A black strand added on the right, with the new content written as `μ'`. -/
def outerStrand {n : ℕ} (lam : Fin n → I → ℕ) {μ μ' : Multiset I} (i : I) (h : μ + {i} = μ') :
    StrandEmbedding lam μ μ' :=
  h ▸ StrandEmbedding.addRight i

omit [Fintype I] [DecidableEq I] in
/-- The outer strand moves no other strand. -/
theorem outerStrand_pos {n : ℕ} (lam : Fin n → I → ℕ) {μ μ' : Multiset I} (i : I)
    (h : μ + {i} = μ') (b : Fin (Multiset.card μ)) :
    ((outerStrand lam i h).pos b : ℕ) = b := by
  subst h
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The arrangement with the outer strand. -/
theorem outerStrand_spec {n : ℕ} (lam : Fin n → I → ℕ) {μ μ' : Multiset I} (i : I)
    (h : μ + {i} = μ') (s : StendhalTriple lam μ) :
    (∀ m, (((outerStrand lam i h).triple s).kappa m : ℕ) = s.kappa m) ∧
      List.ofFn ((outerStrand lam i h).triple s).seq.1 = List.ofFn s.seq.1 ++ [i] := by
  subst h
  exact ⟨fun _ => rfl, (Seq.ofFn_append _ _).trans rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- A place of the maximum, with a black strand added on the right. -/
def _root_.FoamCat.Webster.CapPlace.addStrand (x : CapPlace lamPlus j ν) (i : I) :
    CapPlace lamPlus j (ν + {i}) :=
  ⟨(x.triple.addStrand i, ⟨x.pos, by
    have := x.1.2.isLt
    rw [Multiset.card_add]
    show (x.1.2 : ℕ) < _
    omega⟩), fun m => x.2 m⟩

omit [Fintype I] [DecidableEq I] in
/-- Inserting below the maximum commutes with adding a strand on the right. -/
theorem outerStrand_insertTriple (x : CapPlace lamPlus j ν) (i : I) {g : Multiset I}
    (h : ν + g + {i} = ν + {i} + g) (s : StendhalTriple (capPair lamPlus j) g) :
    (outerStrand lamPlus i h).triple (insertTriple x s) = insertTriple (x.addStrand i) s := by
  obtain ⟨hk, hs⟩ := outerStrand_spec lamPlus i h (insertTriple x s)
  have hlist : List.ofFn (insertTriple x s).seq.1 = insertList x s.seq :=
    ofFn_seqOfList _ (coe_insertList x s.seq)
  have hlist' : List.ofFn (insertTriple (x.addStrand i) s).seq.1 =
      insertList (x.addStrand i) s.seq :=
    ofFn_seqOfList _ (coe_insertList (x.addStrand i) s.seq)
  refine StendhalTriple.ext (Subtype.ext (List.ofFn_injective ?_)) ?_
  · rw [hs, hlist, hlist', insertList, insertList]
    show _ = (List.ofFn (x.triple.seq.append (Seq.single i)).1).take x.pos ++ _ ++
      (List.ofFn (x.triple.seq.append (Seq.single i)).1).drop x.pos
    have hpos : x.pos ≤ (List.ofFn x.triple.seq.1).length := by
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ x.1.2.isLt
    rw [Seq.ofFn_append, List.take_append_of_le_length hpos,
      List.drop_append_of_le_length hpos]
    simp only [List.append_assoc]
    rfl
  · refine OrderHom.ext _ _ (funext fun r => Fin.ext ((hk r).trans ?_))
    rfl

/-- The map that adds a black strand on the right of a block of a cap. -/
noncomputable abbrev blackFrame (C : CartanDatum I) (w : List I) (lamPlus : Fin (l + 2) → I → ℕ)
    (j : Fin (l + 1)) (ν : Multiset I) (i : I) :
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) →ₙₐ[k]
      TensorProductAlgebra Q lamPlus (ν + {i} + capContent C w lamPlus j) :=
  TensorProductAlgebra.strandMap Q lamPlus (outerStrand lamPlus i (add_right_comm _ _ _))

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Adding a black strand keeps the degrees. -/
theorem blackFrame_mem_grading (i : I) (m : ℤ)
    (a : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (ha : a ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) m) :
    blackFrame C w lamPlus j ν i a ∈
      grading C Q D lamPlus (ν + {i} + capContent C w lamPlus j) m :=
  TensorProductAlgebra.strandMap_mem_grading Q lamPlus _ (form C D) (symmetrizer C D) ha

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Adding a black strand takes the idempotent of an arrangement to that of the new one. -/
theorem blackFrame_idem (i : I)
    (s : StendhalTriple lamPlus (ν + capContent C w lamPlus j)) :
    blackFrame (Q := Q) C w lamPlus j ν i (TensorProductAlgebra.idem Q lamPlus s) =
      TensorProductAlgebra.idem Q lamPlus
        ((outerStrand lamPlus i (add_right_comm _ _ _)).triple s) :=
  TensorProductAlgebra.strandMap_idem Q lamPlus _ s

end Black

section Frame

variable {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}
  {l' : ℕ} {lamPlus' : Fin (l' + 2) → I → ℕ} {j' : Fin (l' + 1)} {ν' : Multiset I}
  {x : CapPlace lamPlus j ν} {x' : CapPlace lamPlus' j' ν'}
  {φ : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) →ₙₐ[k]
    TensorProductAlgebra Q lamPlus' (ν' + capContent C w lamPlus' j')}

omit [Fintype I] [DecidableEq I] in
/-- A map is a frame if it matches the idempotents and the generators of what is killed. -/
theorem isStrandFrame_of_gens
    (hs : boxShift C w (lamPlus j.castSucc) = boxShift C w (lamPlus' j'.castSucc))
    (hcap : φ (capIdem C Q w x) = capIdem C Q w x')
    (h : ∀ y ∈ boxGens C D w x, ∃ y' ∈ boxGens C D w x', φ y = y' * φ 1)
    (h' : ∀ y' ∈ boxGens C D w x', ∃ y ∈ boxGens C D w x, φ 1 * y' = φ y) :
    IsStrandFrame x x' C D w φ := by
  refine ⟨hs, hcap, fun g hg => ?_, fun g hg => ?_⟩
  · induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y', hy', e⟩ := h y hy
      rw [e]
      exact Submodule.smul_mem _ (MulOpposite.op (φ 1)) (Submodule.subset_span hy')
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul a y _ hy =>
      rw [show φ (a • y) = MulOpposite.op (φ a.unop) • φ y from map_mul φ y a.unop]
      exact Submodule.smul_mem _ _ hy
  · induction hg using Submodule.span_induction with
    | mem y' hy' =>
      obtain ⟨y, hy, e⟩ := h' y' hy'
      rw [e]
      exact Submodule.subset_span ⟨y, Submodule.subset_span hy, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul a y _ hy =>
      rw [show φ 1 * (a • y) = a • (φ 1 * y) from (mul_assoc _ _ _).symm]
      exact Submodule.smul_mem _ _ hy

end Frame

variable {l : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- **A black strand on the right is a frame.** -/
theorem isStrandFrame_outerStrand {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
    {ν : Multiset I} (x : CapPlace lamPlus j ν) (i : I) :
    IsStrandFrame x (x.addStrand i) C D w
      (blackFrame (Q := Q) C w lamPlus j ν i) := by
  classical
  set φ := blackFrame (Q := Q) C w lamPlus j ν i
  have hP : IsPictureMap φ _ id := isPictureMap_strandMap
    (outerStrand lamPlus i (add_right_comm ν (capContent C w lamPlus j) {i}))
    (outerStrand_pos lamPlus i _)
  have hgen : ∀ y, φ (insertGen x y) = insertGen (x.addStrand i) y := fun y => by
    rw [hP.map_insertGen x y]
    simp only [outerStrand_insertTriple]
    rfl
  have hcap : φ (capIdem C Q w x) = capIdem C Q w (x.addStrand i) := by
    rw [capIdem, capIdem, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [blackFrame_idem, outerStrand_insertTriple]
  refine isStrandFrame_of_gens rfl hcap ?_ ?_
  · rintro _ (rfl | ⟨v, hv, rfl⟩)
    · refine ⟨_, Set.mem_insert _ _, ?_⟩
      rw [map_sub, sub_mul, one_mul, hcap]
      rw [← hcap, ← map_mul, mul_one]
    · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, (map_lift_eq φ hgen v).2⟩
  · rintro _ (rfl | ⟨v, hv, rfl⟩)
    · refine ⟨_, Set.mem_insert _ _, ?_⟩
      rw [map_sub, mul_sub, mul_one, ← hcap, ← map_mul, one_mul]
    · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, (map_lift_eq φ hgen v).1.symm⟩

/-- A place of the maximum, with a red strand added on the right. -/
def _root_.FoamCat.Webster.CapPlace.addRed (lamPlus : Fin (l + 3) → I → ℕ) {j : Fin (l + 1)}
    {ν : Multiset I} (x : CapPlace (Fin.init lamPlus) j ν) :
    CapPlace lamPlus j.castSucc ν :=
  ⟨(StendhalTriple.addRed (lamPlus ∘ gapSkip j.castSucc)
      (show StendhalTriple (Fin.init (lamPlus ∘ gapSkip j.castSucc)) ν from
        ⟨x.triple.seq, x.triple.kappa⟩), x.1.2), fun m => by
    induction m using Fin.lastCases with
    | last =>
      refine ⟨fun h => absurd h (by simp only [Fin.val_last, Fin.val_castSucc]; omega),
        fun _ => ?_⟩
      rw [StendhalTriple.addRed_kappa_last]
      exact Fin.le_last _
    | cast m =>
      rw [StendhalTriple.addRed_kappa_castSucc]
      exact x.2 m⟩

omit [Fintype I] [DecidableEq I] in
/-- The old red strands keep the black strands on their left. -/
theorem _root_.FoamCat.Webster.CapPlace.addRed_kappa (lamPlus : Fin (l + 3) → I → ℕ)
    {j : Fin (l + 1)} {ν : Multiset I} (x : CapPlace (Fin.init lamPlus) j ν) (m : Fin l) :
    ((CapPlace.addRed lamPlus x).triple.kappa m.castSucc : ℕ) = x.triple.kappa m :=
  congrArg Fin.val (StendhalTriple.addRed_kappa_castSucc (lamPlus ∘ gapSkip j.castSucc) _ m)

omit [Fintype I] [DecidableEq I] in
/-- Inserting below the maximum commutes with adding a red strand on the right. -/
theorem addRed_insertTriple (lamPlus : Fin (l + 3) → I → ℕ) {j : Fin (l + 1)} {ν g : Multiset I}
    (x : CapPlace (Fin.init lamPlus) j ν)
    (s : StendhalTriple (capPair (Fin.init lamPlus) j) g) :
    (insertTriple x s).addRed lamPlus = insertTriple (CapPlace.addRed lamPlus x) s := by
  refine StendhalTriple.ext rfl (OrderHom.ext _ _ (funext fun r => Fin.ext ?_))
  induction r using Fin.lastCases with
  | last =>
    rw [StendhalTriple.addRed_kappa_last]
    show Multiset.card (ν + g) = insertKappa (CapPlace.addRed lamPlus x) s (Fin.last _)
    have := j.isLt
    simp only [insertKappa]
    rw [dif_neg (by simp only [Fin.val_last, Fin.val_castSucc]; omega),
      dif_neg (by simp only [Fin.val_last, Fin.val_castSucc]; omega), Multiset.card_add]
    show _ = ((StendhalTriple.addRed _ _).kappa (Fin.last l) : ℕ) + _
    rw [StendhalTriple.addRed_kappa_last]
    rfl
  | cast r =>
    rw [StendhalTriple.addRed_kappa_castSucc]
    show insertKappa x s r = insertKappa (CapPlace.addRed lamPlus x) s r.castSucc
    simp only [insertKappa, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact (CapPlace.addRed_kappa lamPlus x ⟨r, by omega⟩).symm
    · rfl
    · exact congrArg (· + Multiset.card g)
        (CapPlace.addRed_kappa lamPlus x ⟨r - 2, by omega⟩).symm

omit [Fintype I] [DecidableEq I] in
/-- **A red strand on the right is a frame.** -/
theorem isStrandFrame_addRed (lamPlus : Fin (l + 3) → I → ℕ) {j : Fin (l + 1)}
    {ν : Multiset I} (x : CapPlace (Fin.init lamPlus) j ν) :
    IsStrandFrame x (CapPlace.addRed lamPlus x) C D w
      (show TensorProductAlgebra Q (Fin.init lamPlus)
          (ν + capContent C w (Fin.init lamPlus) j) →ₙₐ[k]
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j.castSucc) from
        TensorProductAlgebra.redStrandFunctors.hom Q lamPlus _) := by
  classical
  set φ : TensorProductAlgebra Q (Fin.init lamPlus)
      (ν + capContent C w (Fin.init lamPlus) j) →ₙₐ[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j.castSucc) :=
    TensorProductAlgebra.redStrandFunctors.hom Q lamPlus _
  have hP : IsPictureMap φ (StendhalTriple.addRed lamPlus) Fin.castSucc :=
    isPictureMap_redStrand lamPlus _
  have hgen : ∀ y, φ (insertGen x y) = insertGen (CapPlace.addRed lamPlus x) y := fun y => by
    rw [hP.map_insertGen x y]
    simp only [addRed_insertTriple]
    rfl
  have hcap : φ (capIdem C Q w x) = capIdem C Q w (CapPlace.addRed lamPlus x) := by
    rw [capIdem, capIdem, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [hP.idem, addRed_insertTriple]
      rfl
  refine isStrandFrame_of_gens rfl hcap ?_ ?_
  · rintro _ (rfl | ⟨v, hv, rfl⟩)
    · refine ⟨_, Set.mem_insert _ _, ?_⟩
      rw [map_sub, sub_mul, one_mul, ← hcap, ← map_mul, mul_one]
    · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, (map_lift_eq φ hgen v).2⟩
  · rintro _ (rfl | ⟨v, hv, rfl⟩)
    · refine ⟨_, Set.mem_insert _ _, ?_⟩
      rw [map_sub, mul_sub, mul_one, ← hcap, ← map_mul, one_mul]
    · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, (map_lift_eq φ hgen v).1.symm⟩

end FloerLinks.Webster
