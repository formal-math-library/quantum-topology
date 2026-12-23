import Canon.FoamCategories.Webster.Proofs.CapBox
import Canon.Lemmas.FloerLinks.Webster.CapModule

/-!
# The caps with straight diagrams above span the bimodule of a coevaluation

A relation lies in the left ideal of the relations, and so do the classes of what the box kills.
Two maxima over one arrangement differ by strands that pass under the cap, so a diagram above a
cap moves below it and the caps with the straight diagram above one place span the part of the
bimodule at its arrangement (Webster, Lemma 7.17).

## Main statements

* `FloerLinks.Webster.capTensor_mem_capRelations`: what the box kills goes to zero.
* `FloerLinks.Webster.exists_capTensor_sub_mem`: the part at a triple.
-/

noncomputable section

universe u v

open MulOpposite
open scoped TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

/-- Products in a tensor product of two algebras. -/
theorem tmul_mul_tmul_eq {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A]
    [Algebra R B] (a a' : A) (b b' : B) :
    (a ⊗ₜ[R] b) * (a' ⊗ₜ[R] b') = (a * a') ⊗ₜ[R] (b * b') :=
  Algebra.TensorProduct.tmul_mul_tmul a a' b b'

/-- Differences in the second factor of a tensor product of two algebras. -/
theorem tmul_sub_eq {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (a : A) (b b' : B) : a ⊗ₜ[R] (b - b') = a ⊗ₜ[R] b - a ⊗ₜ[R] b' :=
  TensorProduct.tmul_sub a b b'

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

omit [Fintype I] in
/-- The scalar of a strand under the cap is a unit. -/
theorem capScalar_ne_zero (i : I) : capScalar C Q w lamPlus j i ≠ 0 := by
  refine fun h => ?_
  obtain ⟨m, -, hm⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
  split_ifs at hm with he
  · simp at hm
  · exact ((Fact.out : IsParameterPolynomials C Q).isUnit_coeff i m (Ne.symm he)).ne_zero hm

omit [Fintype I] in
variable (D) in
/-- A relation lies in the left ideal. -/
theorem mem_capRelations {z}
    (hz : IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z) :
    z ∈ capRelations C Q D w lamPlus j ν := by
  obtain ⟨s, hs⟩ := GradedModule.exists_sum_component
    (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).isInternal z
  rw [← hs]
  exact Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨z, hz, n, rfl⟩

variable {x y : CapPlace lamPlus j ν}

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram above acts on the first factor. -/
theorem tmul_one_mul_capTensor (a b : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    (a ⊗ₜ[k] 1) * capTensor C Q w b x z = capTensor C Q w (a * b) x z := by
  exact (tmul_mul_tmul_eq _ _ _ _).trans
    (congrArg₂ (· ⊗ₜ[k] ·) (mul_assoc _ _ _).symm (one_mul _))

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram below multiplies the element below. -/
theorem one_tmul_mul_capTensor (c z : TensorProductAlgebra Q lamPlus
      (ν + capContent C w lamPlus j)) (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) :
    ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
        TensorProductAlgebra.flip Q lamPlus c) * capTensor C Q w a x z =
      capTensor C Q w a x (z * c) := by
  exact (tmul_mul_tmul_eq _ _ _ _).trans (congrArg₂ (· ⊗ₜ[k] ·) (one_mul _)
    ((TensorProductAlgebra.flip_mul Q _ _ _).symm.trans
      (congrArg (TensorProductAlgebra.flip Q lamPlus) (mul_assoc _ _ _))))

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The element below enters additively. -/
theorem capTensor_sub (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (z z' : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capTensor C Q w a x (z - z') = capTensor C Q w a x z - capTensor C Q w a x z' := by
  simp only [capTensor, mul_sub, map_sub]
  exact tmul_sub_eq _ _ _

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The element below enters linearly. -/
theorem capTensor_smul (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) (c : k)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capTensor C Q w a x (c • z) = c • capTensor C Q w a x z := by
  simp only [capTensor, mul_smul_comm, map_smul, TensorProduct.tmul_smul]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Arrangements of the box that give one arrangement below a cap are equal. -/
theorem insertTriple_injective {g : Multiset I} :
    Function.Injective (insertTriple x : StendhalTriple (capPair lamPlus j) g → _) :=
  fun s t h => by
  have h' := congrArg StendhalTriple.word h
  rw [word_insertTriple, word_insertTriple, List.append_assoc, List.append_assoc] at h'
  exact StendhalTriple.word_injective (List.append_cancel_right (List.append_cancel_left h'))

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The arrangements in the box are orthogonal idempotents. -/
theorem capIdem_mul_self : capIdem C Q w x * capIdem C Q w x = capIdem C Q w x := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
  refine (Finset.mul_sum _ _ _).trans ?_
  rw [Finset.sum_eq_single s]
  · rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.idem_mul_idem]
  · intro t _ ht
    rw [← TensorProductAlgebra.mk_idem, ← TensorProductAlgebra.mk_idem, ← map_mul,
      StendhalAlgebra.idem_mul_idem_of_ne Q _
        (fun e => ht (Subtype.ext (insertTriple_injective e).symm)), map_zero]
  · simp

omit [Fintype I] in
/-- The diagrams killed by the box below a place go to zero. -/
theorem capTensor_mem_capRelations {z} (hz : z ∈ boxKilled C Q D w x) :
    capTensor C Q w 1 x z ∈ capRelations C Q D w lamPlus j ν := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨v, hv, rfl⟩
    · rw [capTensor_sub, capTensor, capTensor, mul_one, capIdem_mul_self, sub_self]
      exact zero_mem _
    · exact mem_capRelations D (IsCapRelation.box x v hv)
  | zero => simp [capTensor]
  | add z z' _ _ h h' =>
    rw [capTensor, mul_add, map_add, TensorProduct.tmul_add]
    exact add_mem h h'
  | smul c z _ h =>
    rw [MulOpposite.smul_eq_mul_unop, ← one_tmul_mul_capTensor]
    exact Submodule.smul_mem _ _ h

omit [Fintype I] in
/-- Congruences below a cap multiply on the right. -/
theorem capTensor_congr {a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν}
    {z z' : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (h : capTensor C Q w a x 1 - capTensor C Q w 1 y z ∈ capRelations C Q D w lamPlus j ν) :
    capTensor C Q w a x z' - capTensor C Q w 1 y (z * z') ∈
      capRelations C Q D w lamPlus j ν := by
  have := Submodule.smul_mem (capRelations C Q D w lamPlus j ν)
    ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
      TensorProductAlgebra.flip Q lamPlus z') h
  rwa [smul_eq_mul, mul_sub, one_tmul_mul_capTensor, one_tmul_mul_capTensor, one_mul] at this

omit [Fintype I] in
variable (D) in
/-- The maximum moves to the left past a strand. -/
theorem exists_capTensor_of_passes (b : Fin (Multiset.card ν)) (hy : y.triple = x.triple)
    (hp : x.Passes y b) (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    (∃ z', capTensor C Q w 1 y z - capTensor C Q w 1 x z' ∈
        capRelations C Q D w lamPlus j ν) ∧
      ∃ z', capTensor C Q w 1 x z - capTensor C Q w 1 y z' ∈
        capRelations C Q D w lamPlus j ν := by
  have hR := mem_capRelations D (IsCapRelation.fromRight (C := C) (Q := Q) (w := w) x y b hy hp 1)
  have hL := mem_capRelations D
    (IsCapRelation.fromLeft (C := C) (Q := Q) (w := w) y x b hy.symm hp 1)
  rw [map_one, map_one, one_mul, ← neg_sub] at hR
  rw [map_one, map_one, one_mul, ← neg_sub] at hL
  have h := Submodule.smul_of_tower_mem (capRelations C Q D w lamPlus j ν)
    (capScalar C Q w lamPlus j (y.triple.seq b))⁻¹ (neg_mem_iff.1 hL)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ (capScalar_ne_zero _), one_smul,
    ← capTensor_smul] at h
  exact ⟨⟨_, capTensor_congr (neg_mem_iff.1 hR)⟩, _, capTensor_congr h⟩

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A maximum with `p` black strands on its left stands at every `p` between the red strands. -/
theorem exists_place (s : StendhalTriple (lamPlus ∘ gapSkip j) ν) {p : ℕ}
    (hp : p ≤ Multiset.card ν) (h₁ : ∀ m : Fin l, (m : ℕ) < j → (s.kappa m : ℕ) ≤ p)
    (h₂ : ∀ m : Fin l, (j : ℕ) ≤ m → p ≤ s.kappa m) :
    ∃ x : CapPlace lamPlus j ν, x.triple = s ∧ x.pos = p :=
  ⟨⟨(s, ⟨p, by omega⟩), fun m => ⟨fun h => Fin.le_def.2 (h₁ m h),
    fun h => Fin.le_def.2 (h₂ m h)⟩⟩, rfl, rfl⟩

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A place is its arrangement and position. -/
theorem capPlace_ext (h : x.triple = y.triple) (h' : x.pos = y.pos) : x = y :=
  Subtype.ext (Prod.ext h (Fin.ext h'))

omit [Fintype I] in
variable (D) in
/-- Any two maxima over one arrangement give one part. -/
theorem exists_capTensor_of_triple_eq :
    ∀ (x y : CapPlace lamPlus j ν), x.triple = y.triple → ∀ z, ∃ z',
      capTensor C Q w 1 y z - capTensor C Q w 1 x z' ∈ capRelations C Q D w lamPlus j ν := by
  suffices h : ∀ (d : ℕ) (x y : CapPlace lamPlus j ν), x.triple = y.triple →
      x.pos + d = y.pos → ∀ z,
      (∃ z', capTensor C Q w 1 y z - capTensor C Q w 1 x z' ∈
          capRelations C Q D w lamPlus j ν) ∧
        ∃ z', capTensor C Q w 1 x z - capTensor C Q w 1 y z' ∈
          capRelations C Q D w lamPlus j ν by
    intro x y hxy z
    rcases le_or_gt x.pos y.pos with hle | hgt
    · exact (h _ x y hxy (Nat.add_sub_of_le hle) z).1
    · exact (h _ y x hxy.symm (Nat.add_sub_of_le hgt.le) z).2
  intro d
  induction d with
  | zero =>
    intro x y hxy hd z
    obtain rfl : x = y := capPlace_ext hxy (by simpa using hd)
    exact ⟨⟨z, by simp⟩, z, by simp⟩
  | succ d ih =>
    intro x y hxy hd z
    have hy := y.1.2.isLt
    have hb : x.pos < Multiset.card ν := by simp only [CapPlace.pos] at hd ⊢; omega
    obtain ⟨u, hu, hp⟩ := exists_place x.triple (p := x.pos + 1) hb
      (fun m hm => le_trans (kappa_le_pos x hm) (Nat.le_succ _)) fun m hm => by
        have := pos_le_kappa y hm
        rw [← hxy] at this
        omega
    have step := fun z => exists_capTensor_of_passes (C := C) (Q := Q) (w := w) D
      (x := x) (y := u) ⟨x.pos, hb⟩ hu ⟨rfl, hp⟩ z
    have rest := fun z => ih u y (hu.trans hxy) (by omega) z
    constructor
    · obtain ⟨z₁, h₁⟩ := (rest z).1
      obtain ⟨z₂, h₂⟩ := (step z₁).1
      exact ⟨z₂, by simpa using add_mem h₁ h₂⟩
    · obtain ⟨z₁, h₁⟩ := (step z).2
      obtain ⟨z₂, h₂⟩ := (rest z₁).2
      exact ⟨z₂, by simpa using add_mem h₁ h₂⟩

variable (C Q D w lamPlus j ν) in
/-- The left ideal and the caps with straight diagrams above them. -/
def capSpanned : Submodule k (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
  (capRelations C Q D w lamPlus j ν).restrictScalars k ⊔
    Submodule.span k (Set.range fun p : CapPlace lamPlus j ν × _ => capTensor C Q w 1 p.1 p.2)

omit [Fintype I] in
/-- The caps with straight diagrams above are spanned. -/
theorem capTensor_mem_capSpanned (z) :
    capTensor C Q w 1 x z ∈ capSpanned C Q D w lamPlus j ν :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨(x, z), rfl⟩)

omit [Fintype I] in
/-- Congruence keeps what is spanned. -/
theorem mem_capSpanned_of_sub_mem {u u' : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (h : u - u' ∈ capRelations C Q D w lamPlus j ν)
    (h' : u' ∈ capSpanned C Q D w lamPlus j ν) : u ∈ capSpanned C Q D w lamPlus j ν := by
  rw [← sub_add_cancel u u']
  exact add_mem (Submodule.mem_sup_left h) h'

omit [Fintype I] in
/-- A diagram that moves below every cap keeps what is spanned. -/
theorem tmul_one_mul_mem_capSpanned {a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν}
    (ha : ∀ (x : CapPlace lamPlus j ν) z,
      capTensor C Q w a x z ∈ capSpanned C Q D w lamPlus j ν)
    {u} (hu : u ∈ capSpanned C Q D w lamPlus j ν) :
    (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) * u ∈
      capSpanned C Q D w lamPlus j ν := by
  obtain ⟨u₁, h₁, u₂, h₂, rfl⟩ := Submodule.mem_sup.1 hu
  rw [mul_add]
  refine add_mem (Submodule.mem_sup_left
    ((capRelations C Q D w lamPlus j ν).smul_mem _ h₁)) ?_
  clear hu
  induction h₂ using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p, rfl⟩ := hu
    rw [tmul_one_mul_capTensor, mul_one]
    exact ha p.1 p.2
  | zero => rw [mul_zero]; exact zero_mem _
  | add u u' _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul c u _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

omit [Fintype I] in
variable (D) in
/-- A generating diagram above a cap moves below it. -/
theorem capTensor_mk_ι_mem_capSpanned (e : StendhalAlgebra.Gen (lamPlus ∘ gapSkip j) ν)
    (x : CapPlace lamPlus j ν) (z) :
    capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k e))) x
        z ∈ capSpanned C Q D w lamPlus j ν := by
  classical
  have key : ∀ {a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν} {s},
      a * TensorProductAlgebra.idem Q _ s = a → s ≠ x.triple →
        capTensor C Q w a x z ∈ capSpanned C Q D w lamPlus j ν := by
    intro a s ha hs
    rw [capTensor, ← ha, mul_assoc, ← TensorProductAlgebra.mk_idem,
      ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.idem_mul_idem_of_ne Q _ hs,
      map_zero, mul_zero]
    simp
  have moved : ∀ {a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν}
      {x' y : CapPlace lamPlus j ν} {z₀}, x'.triple = x.triple →
      capTensor C Q w a x' 1 - capTensor C Q w 1 y z₀ ∈ capRelations C Q D w lamPlus j ν →
        capTensor C Q w a x z ∈ capSpanned C Q D w lamPlus j ν := by
    intro a x' y z₀ hx h
    obtain ⟨z', hz⟩ := exists_capTensor_of_triple_eq (C := C) (Q := Q) (w := w) D x' x hx z
    refine mem_capSpanned_of_sub_mem (u' := capTensor C Q w a x' z') ?_
      (mem_capSpanned_of_sub_mem (capTensor_congr h) (capTensor_mem_capSpanned _))
    have := Submodule.smul_mem (capRelations C Q D w lamPlus j ν)
      (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) hz
    rwa [smul_eq_mul, mul_sub, tmul_one_mul_capTensor, tmul_one_mul_capTensor, mul_one] at this
  rcases e with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · show capTensor C Q w (TensorProductAlgebra.idem Q _ s) x z ∈ _
    by_cases hs : s = x.triple
    · rw [show capTensor C Q w (TensorProductAlgebra.idem Q _ s) x z = capTensor C Q w 1 x z by
        rw [capTensor, capTensor, hs, one_mul, ← TensorProductAlgebra.mk_idem, ← map_mul,
          StendhalAlgebra.idem_mul_idem]]
      exact capTensor_mem_capSpanned z
    · exact key (by rw [← TensorProductAlgebra.mk_idem, ← map_mul,
        StendhalAlgebra.idem_mul_idem]) hs
  · show capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ a s)) x z ∈ _
    by_cases hs : s = x.triple
    · subst hs
      exact moved rfl (mem_capRelations D (IsCapRelation.dot x a))
    · exact key (by rw [← TensorProductAlgebra.mk_idem, ← map_mul,
        StendhalAlgebra.dot_mul_idem]) hs
  · show capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.cross Q _ a s h)) x z ∈ _
    by_cases hs : s = x.triple
    · subst hs
      obtain ⟨x', hx', hne⟩ : ∃ x' : CapPlace lamPlus j ν, x'.triple = x.triple ∧
          (a : ℕ) + 1 ≠ x'.pos := by
        by_cases he : (a : ℕ) + 1 = x.pos
        · obtain ⟨x', hx', hp⟩ := exists_place x.triple (p := a) (by omega)
            (fun m hm => by
              have h1 := kappa_le_pos x hm
              have h2 : (x.triple.kappa m : ℕ) ≠ a + 1 := h m
              omega)
            fun m hm => by have := pos_le_kappa x hm; omega
          exact ⟨x', hx', by omega⟩
        · exact ⟨x, rfl, he⟩
      obtain ⟨y, hy, hp⟩ := exists_place (x'.triple.swap a) (p := x'.pos) (pos_le_card x')
        (fun m hm => kappa_le_pos x' hm) fun m hm => pos_le_kappa x' hm
      have hr := mem_capRelations D (IsCapRelation.cross (C := C) (Q := Q) (w := w) x' y a
        (show x'.triple.Adjacent a from fun m => by rw [hx']; exact h m) hy hp hne)
      refine moved hx' (y := y) (z₀ := crossAt Q lamPlus
        (outerPlace x' (capContent C w lamPlus j) a) * capIdem C Q w x') ?_
      convert hr using 4
      rw [StendhalAlgebra.cross_cast Q _ hx'.symm]
    · exact key (by rw [← TensorProductAlgebra.mk_idem, ← map_mul,
        StendhalAlgebra.cross_mul_idem]) hs
  · show capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) x z ∈ _
    by_cases hs : s = x.triple
    · subst hs
      have ht : ∀ m', m' ≠ m → (t.kappa m' : ℕ) = x.triple.kappa m' := fun m' hm' =>
        congrArg Fin.val (h.2.2 m' hm')
      have hsucc : (t.kappa m : ℕ) = (x.triple.kappa m : ℕ) + 1 := h.2.1
      have hcard := (t.kappa m).isLt
      obtain ⟨x', hx', hp⟩ : ∃ x' : CapPlace lamPlus j ν, x'.triple = x.triple ∧
          x'.pos = if (m : ℕ) < j then max x.pos (t.kappa m) else x.pos := by
        refine exists_place x.triple ?_ (fun m' hm' => ?_) fun m' hm' => ?_
        · have := pos_le_card x
          split_ifs <;> omega
        · have := kappa_le_pos x hm'
          split_ifs <;> omega
        · have h1 := pos_le_kappa x hm'
          split_ifs with hc
          · refine max_le h1 ?_
            have : t.kappa m ≤ t.kappa m' := t.kappa.monotone (Fin.le_def.2 (by omega))
            have h2 := ht m' (fun e => by subst e; omega)
            rw [Fin.le_def] at this
            omega
          · exact h1
      obtain ⟨y, hy, hpy⟩ := exists_place t (p := x'.pos) (pos_le_card x')
        (fun m' hm' => by
          by_cases e : m' = m
          · subst e
            rw [hp, if_pos hm']
            exact le_max_right _ _
          · rw [ht m' e, ← hx']
            exact kappa_le_pos x' hm')
        fun m' hm' => by
          by_cases e : m' = m
          · subst e
            rw [hsucc, ← hx']
            exact Nat.le_succ_of_le (pos_le_kappa x' hm')
          · rw [ht m' e, ← hx']
            exact pos_le_kappa x' hm'
      have h' : x'.triple.Step m y.triple := by rw [hx', hy]; exact h
      refine moved hx' (y := y) (z₀ := redAt Q lamPlus (gapSkip j m) * capIdem C Q w x') ?_
      convert mem_capRelations D (IsCapRelation.up (C := C) (Q := Q) (w := w) x' y m h' hpy)
        using 4
      exact StendhalAlgebra.up_cast Q _ hx'.symm hy.symm h
    · exact key (by rw [← TensorProductAlgebra.mk_idem, ← map_mul,
        StendhalAlgebra.up_mul_idem]) hs
  · show capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)) x z ∈ _
    by_cases hs : t = x.triple
    · subst hs
      have ht : ∀ m', m' ≠ m → (x.triple.kappa m' : ℕ) = s.kappa m' := fun m' hm' =>
        congrArg Fin.val (h.2.2 m' hm')
      have hsucc : (x.triple.kappa m : ℕ) = (s.kappa m : ℕ) + 1 := h.2.1
      obtain ⟨y, hy, hp⟩ : ∃ y : CapPlace lamPlus j ν, y.triple = x.triple ∧
          y.pos = if (m : ℕ) < j then x.pos else min x.pos (s.kappa m) := by
        refine exists_place x.triple ?_ (fun m' hm' => ?_) fun m' hm' => ?_
        · have := pos_le_card x
          split_ifs <;> omega
        · have h1 := kappa_le_pos x hm'
          split_ifs with hc
          · exact h1
          · refine le_min h1 ?_
            have : s.kappa m' ≤ s.kappa m := s.kappa.monotone (Fin.le_def.2 (by omega))
            have h2 := ht m' (fun e => by subst e; omega)
            rw [Fin.le_def] at this
            omega
        · have := pos_le_kappa x hm'
          split_ifs <;> omega
      obtain ⟨x', hx', hpx⟩ := exists_place s (p := y.pos) (pos_le_card y)
        (fun m' hm' => by
          by_cases e : m' = m
          · subst e
            have := kappa_le_pos y hm'
            rw [hy, hsucc] at this
            omega
          · rw [← ht m' e, ← hy]
            exact kappa_le_pos y hm')
        fun m' hm' => by
          by_cases e : m' = m
          · subst e
            rw [hp, if_neg (by omega)]
            exact min_le_right _ _
          · rw [← ht m' e, ← hy]
            exact pos_le_kappa y hm'
      have h' : x'.triple.Step m y.triple := by rw [hx', hy]; exact h
      refine moved hy (y := x') (z₀ := redAt Q lamPlus (gapSkip j m) * capIdem C Q w y) ?_
      convert mem_capRelations D (IsCapRelation.down (C := C) (Q := Q) (w := w) x' y m h' hpx.symm)
        using 4
      exact StendhalAlgebra.down_cast Q _ hx'.symm hy.symm h
    · exact key (by rw [← TensorProductAlgebra.mk_idem, ← map_mul,
        StendhalAlgebra.down_mul_idem]) hs

omit [Fintype I] in
variable (D) in
/-- Every diagram above a cap moves below it. -/
theorem capTensor_mem_capSpanned_all (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (x : CapPlace lamPlus j ν) (z) :
    capTensor C Q w a x z ∈ capSpanned C Q D w lamPlus j ν := by
  obtain ⟨a', rfl⟩ := TensorProductAlgebra.mk_surjective Q (lamPlus ∘ gapSkip j) a
  obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q (lamPlus ∘ gapSkip j) a'
  induction v using FreeAlgebra.induction generalizing x z with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      show capTensor C Q w (r • (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)) x z =
        r • capTensor C Q w 1 x z by
        simp only [capTensor, smul_mul_assoc, TensorProduct.smul_tmul']]
    exact Submodule.smul_mem _ r (capTensor_mem_capSpanned z)
  | grade1 e => exact capTensor_mk_ι_mem_capSpanned D e x z
  | mul a b ha hb =>
    rw [map_mul, map_mul, ← tmul_one_mul_capTensor]
    exact tmul_one_mul_mem_capSpanned ha (hb x z)
  | add a b ha hb =>
    rw [map_add, map_add, capTensor, add_mul, TensorProduct.add_tmul]
    exact add_mem (ha x z) (hb x z)

omit [Fintype I] in
/-- The part of the bimodule at the triple of a place. -/
theorem exists_capTensor_sub_mem (x : CapPlace lamPlus j ν)
    (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    ∃ z, (TensorProductAlgebra.idem Q _ x.triple ⊗ₜ[k] 1) * a - capTensor C Q w 1 x z ∈
      capRelations C Q D w lamPlus j ν := by
  classical
  set e := TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple ⊗ₜ[k]
    (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) with he
  suffices h : a ∈ capSpanned C Q D w lamPlus j ν by
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Submodule.mem_sup.1 h
    clear h
    suffices h' : ∃ z, e * a₂ - capTensor C Q w 1 x z ∈ capRelations C Q D w lamPlus j ν by
      obtain ⟨z, hz⟩ := h'
      refine ⟨z, ?_⟩
      rw [mul_add, add_sub_assoc]
      exact add_mem (Submodule.smul_mem _ _ h₁) hz
    induction h₂ using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨y, z⟩, rfl⟩ := hu
      by_cases hy : y.triple = x.triple
      · obtain ⟨z', hz⟩ :=
          exists_capTensor_of_triple_eq (C := C) (Q := Q) (w := w) D x y hy.symm z
        refine ⟨z', ?_⟩
        convert hz using 2
        rw [he, tmul_one_mul_capTensor, capTensor, capTensor, mul_one, ← hy, one_mul,
          ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.idem_mul_idem]
      · refine ⟨0, ?_⟩
        show e * capTensor C Q w 1 y z - _ ∈ _
        have hzero : TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple *
            TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) y.triple = 0 := by
          rw [← TensorProductAlgebra.mk_idem, ← TensorProductAlgebra.mk_idem, ← map_mul,
            StendhalAlgebra.idem_mul_idem_of_ne Q _ (Ne.symm hy), map_zero]
        rw [he, tmul_one_mul_capTensor, capTensor, capTensor, mul_one, hzero]
        simp
    | zero => exact ⟨0, by simp [capTensor]⟩
    | add u u' _ _ h h' =>
      obtain ⟨⟨z, hz⟩, z', hz'⟩ := And.intro h h'
      refine ⟨z + z', ?_⟩
      convert add_mem hz hz' using 1
      rw [show capTensor C Q w 1 x (z + z') = capTensor C Q w 1 x z + capTensor C Q w 1 x z' by
        simp only [capTensor, mul_add, map_add, TensorProduct.tmul_add], mul_add]
      abel
    | smul c u _ h =>
      obtain ⟨z, hz⟩ := h
      exact ⟨c • z, by
        rw [capTensor_smul, mul_smul_comm, ← smul_sub]
        exact Submodule.smul_of_tower_mem _ c hz⟩
  induction a using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul b c =>
    let _ : Fintype (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
    refine mem_capSpanned_of_sub_mem (u' := ∑ y : CapPlace lamPlus j ν,
      capTensor C Q w b y (TensorProductAlgebra.flip Q lamPlus c)) ?_
      (sum_mem fun y _ => capTensor_mem_capSpanned_all D b y _)
    have h := Submodule.smul_mem (capRelations C Q D w lamPlus j ν) (b ⊗ₜ[k] c)
      (mem_capRelations D IsCapRelation.unit)
    rw [smul_eq_mul, mul_sub, mul_one, finsum_eq_sum_of_fintype, Finset.mul_sum] at h
    convert h using 2
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [capTensor, capTensor, one_mul, mul_one]
    refine Eq.trans ?_ (tmul_mul_tmul_eq _ _ _ _).symm
    rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip]

end FloerLinks.Webster

end
