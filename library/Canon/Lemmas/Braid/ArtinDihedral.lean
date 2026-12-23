/-
Homomorphisms from the group of a closed braid to a dihedral group.
-/
import Canon.Lemmas.Braid.ArtinWord
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Burau.NumFixed
import Canon.Lemmas.Burau.Rep
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Homomorphisms from the group of a closed braid to a dihedral group

Let `w` be a braid word on `n` strands. The group with the generators `x_0, …, x_{n-1}` and the
relators `x_k⁻¹ * w(x_k)` of `Braid.artinRelator` is the group of the closed braid of `w`. A
homomorphism from this group to a group `G` is a tuple `f : Fin n → G` that is fixed by the
action of the word on tuples, `Braid.artinTuple w f k = f̂ (w(x_k))`, where `f̂` is the
homomorphism of the free group with `f̂ (x_k) = f k`.

* `Braid.artinTuple`: the action of a braid word on the tuples of elements of a group.
* `Braid.monoidHomArtinPresentedEquiv`: homomorphisms from the group of the closed braid are the
  fixed tuples.
* `Braid.artinTuple_sr`: on tuples of reflections `sr (c k)` of a dihedral group, the word acts
  on the vector `c` by the Burau matrix of the braid at `t = -1`.
* `Braid.card_monoidHom_artinPresented_dihedralGroup`: if the permutation of the word is one
  cycle, there are `p + Burau.numFixed p β` homomorphisms to the dihedral group `D_p`: the `p`
  homomorphisms that send every generator to one rotation, and one for every vector fixed by
  the Burau matrix at `t = -1`.
-/

namespace Braid

open DihedralGroup

variable {n : ℕ} {G : Type*} [Group G]

/-- The action of a braid word `w` on the tuples of elements of a group: the tuple `f`, seen as
the homomorphism of the free group that maps `x_k` to `f k`, is composed with the Artin
automorphism of `w`. -/
def artinTuple (w : List (Fin (n - 1) × Bool)) (f : Fin n → G) : Fin n → G :=
  fun k => FreeGroup.lift f (artinWordEquiv w (FreeGroup.of k))

/-- The homomorphism of the tuple `artinTuple w f` is the homomorphism of `f` composed with the
Artin automorphism of `w`. -/
theorem lift_artinWordEquiv (w : List (Fin (n - 1) × Bool)) (f : Fin n → G)
    (g : FreeGroup (Fin n)) :
    FreeGroup.lift f (artinWordEquiv w g) = FreeGroup.lift (artinTuple w f) g := by
  have h : (FreeGroup.lift f).comp (artinWordEquiv w).toMonoidHom =
      FreeGroup.lift (artinTuple w f) := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    rw [FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h g

/-- The empty word acts trivially on tuples. -/
@[simp]
theorem artinTuple_nil (f : Fin n → G) :
    artinTuple ([] : List (Fin (n - 1) × Bool)) f = f := by
  funext k
  simp [artinTuple]

/-- The letters of a word act on tuples one after the other, the last letter first. -/
theorem artinTuple_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (f : Fin n → G) : artinTuple (a :: w) f = artinTuple [a] (artinTuple w f) := by
  funext k
  change FreeGroup.lift f (artinWordEquiv w (artinLetterEquiv a (FreeGroup.of k))) =
    FreeGroup.lift (artinTuple w f) (artinLetterEquiv a (FreeGroup.of k))
  rw [lift_artinWordEquiv]

/-- The action of a positive letter on tuples: the entries `i` and `i + 1` become
`f i * f (i + 1) * (f i)⁻¹` and `f i`. -/
theorem artinTuple_true (i : Fin (n - 1)) (f : Fin n → G) (k : Fin n) :
    artinTuple [(i, true)] f k =
      if k = Burau.lo i then f (Burau.lo i) * f (Burau.hi i) * (f (Burau.lo i))⁻¹
      else if k = Burau.hi i then f (Burau.lo i) else f k := by
  change FreeGroup.lift f (FreeGroup.artinHom (Burau.lo i) (Burau.hi i) (FreeGroup.of k)) = _
  rw [FreeGroup.artinHom, FreeGroup.lift_apply_of, FreeGroup.artinFun]
  split_ifs <;> simp

/-- The action of a negative letter on tuples: the entries `i` and `i + 1` become `f (i + 1)`
and `(f (i + 1))⁻¹ * f i * f (i + 1)`. -/
theorem artinTuple_false (i : Fin (n - 1)) (f : Fin n → G) (k : Fin n) :
    artinTuple [(i, false)] f k =
      if k = Burau.lo i then f (Burau.hi i)
      else if k = Burau.hi i then (f (Burau.hi i))⁻¹ * f (Burau.lo i) * f (Burau.hi i)
      else f k := by
  change FreeGroup.lift f (FreeGroup.artinInvHom (Burau.lo i) (Burau.hi i) (FreeGroup.of k)) = _
  rw [FreeGroup.artinInvHom, FreeGroup.lift_apply_of, FreeGroup.artinInvFun]
  split_ifs <;> simp

/-- The transposition of a letter exchanges the points `i` and `i + 1`. -/
private theorem adjSwap_eq (i : Fin (n - 1)) :
    BraidGroup.adjSwap n i = Equiv.swap (Burau.lo i) (Burau.hi i) :=
  rfl

/-- **Conjugacy along the strands, one letter.** Let `S` be a set of elements of a group that is
closed under conjugation by its members and `cl` a function that takes the same value on
conjugates, by members of `S`, of members of `S`. If all entries of a tuple `f` lie in `S`,
so do the entries of its image under a letter, and the value of `cl` at the entry `k` of the
image is its value at the entry of `f` at the other end of the strand of `k`. -/
private theorem artinTuple_singleton_class {X : Type*} (S : Set G) (cl : G → X)
    (hS : ∀ g ∈ S, ∀ h ∈ S, g * h * g⁻¹ ∈ S ∧ g⁻¹ * h * g ∈ S)
    (hcl : ∀ g ∈ S, ∀ h ∈ S, cl (g * h * g⁻¹) = cl h ∧ cl (g⁻¹ * h * g) = cl h)
    (a : Fin (n - 1) × Bool) (f : Fin n → G) (hf : ∀ k, f k ∈ S) (k : Fin n) :
    artinTuple [a] f k ∈ S ∧ cl (artinTuple [a] f k) = cl (f (BraidGroup.adjSwap n a.1 k)) := by
  obtain ⟨i, b⟩ := a
  rw [adjSwap_eq]
  have hlh := Burau.lo_ne_hi i
  cases b
  · rw [artinTuple_false]
    by_cases h1 : k = Burau.lo i
    · subst h1
      rw [if_pos rfl, Equiv.swap_apply_left]
      exact ⟨hf _, rfl⟩
    · by_cases h2 : k = Burau.hi i
      · subst h2
        rw [if_neg h1, if_pos rfl, Equiv.swap_apply_right]
        exact ⟨(hS _ (hf _) _ (hf _)).2, (hcl _ (hf _) _ (hf _)).2⟩
      · rw [if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ⟨hf _, rfl⟩
  · rw [artinTuple_true]
    by_cases h1 : k = Burau.lo i
    · subst h1
      rw [if_pos rfl, Equiv.swap_apply_left]
      exact ⟨(hS _ (hf _) _ (hf _)).1, (hcl _ (hf _) _ (hf _)).1⟩
    · by_cases h2 : k = Burau.hi i
      · subst h2
        rw [if_neg h1, if_pos rfl, Equiv.swap_apply_right]
        exact ⟨hf _, rfl⟩
      · rw [if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ⟨hf _, rfl⟩

/-- **Conjugacy along the strands.** Let `S` be a set of elements of a group that is closed
under conjugation by its members and `cl` a function that takes the same value on conjugates,
by members of `S`, of members of `S`. If all entries of a tuple `f` lie in `S`, so do the
entries of its image under a braid word `w`, and the value of `cl` at the entry `k` of the image
is its value at the entry `strandPerm w k` of `f`. -/
theorem artinTuple_class {X : Type*} (S : Set G) (cl : G → X)
    (hS : ∀ g ∈ S, ∀ h ∈ S, g * h * g⁻¹ ∈ S ∧ g⁻¹ * h * g ∈ S)
    (hcl : ∀ g ∈ S, ∀ h ∈ S, cl (g * h * g⁻¹) = cl h ∧ cl (g⁻¹ * h * g) = cl h)
    (w : List (Fin (n - 1) × Bool)) (f : Fin n → G) (hf : ∀ k, f k ∈ S) (k : Fin n) :
    artinTuple w f k ∈ S ∧ cl (artinTuple w f k) = cl (f (strandPerm w k)) := by
  induction w generalizing k with
  | nil => simpa using hf k
  | cons a w ih =>
    rw [artinTuple_cons, strandPerm_cons, Equiv.Perm.mul_apply]
    have h1 := artinTuple_singleton_class S cl hS hcl a (artinTuple w f) (fun k => (ih k).1) k
    exact ⟨h1.1, h1.2.trans (ih _).2⟩

/-- **Homomorphisms from the group of a closed braid.** The homomorphisms from the group with
the generators `x_0, …, x_{n-1}` and the relators `x_k⁻¹ * w(x_k)` to a group `G` are the tuples
of elements of `G` that the word `w` fixes. -/
def monoidHomArtinPresentedEquiv (w : List (Fin (n - 1) × Bool)) :
    (PresentedGroup (Set.range (artinRelator w)) →* G) ≃
      {f : Fin n → G // artinTuple w f = f} where
  toFun φ := ⟨fun k => φ (PresentedGroup.of k), by
    funext k
    have h1 : FreeGroup.lift (fun k => φ (PresentedGroup.of k)) =
        φ.comp (PresentedGroup.mk (Set.range (artinRelator w))) :=
      FreeGroup.ext_hom _ _ fun k => by
        rw [FreeGroup.lift_apply_of]
        rfl
    have h2 : PresentedGroup.mk (Set.range (artinRelator w))
        ((FreeGroup.of k)⁻¹ * artinWordEquiv w (FreeGroup.of k)) = 1 :=
      PresentedGroup.one_of_mem ⟨k, rfl⟩
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    change FreeGroup.lift (fun k => φ (PresentedGroup.of k))
      (artinWordEquiv w (FreeGroup.of k)) = φ (PresentedGroup.of k)
    rw [h1, MonoidHom.comp_apply, ← h2]
    rfl⟩
  invFun f := PresentedGroup.toGroup (f := f.1) (by
    rintro _ ⟨k, rfl⟩
    have h1 := congrFun f.2 k
    rw [artinRelator, map_mul, map_inv, FreeGroup.lift_apply_of, inv_mul_eq_one]
    exact h1.symm)
  left_inv φ := PresentedGroup.ext fun k => by
    rw [PresentedGroup.toGroup.of]
  right_inv f := Subtype.ext (funext fun k => by
    change PresentedGroup.toGroup _ (PresentedGroup.of k) = f.1 k
    rw [PresentedGroup.toGroup.of])

section Dihedral

variable {p : ℕ}

/-- The action of a letter on a tuple of reflections of a dihedral group: the Burau matrix of
the letter at `t = -1` acts on the vector of the reflections. -/
private theorem artinTuple_singleton_sr (a : Fin (n - 1) × Bool) (c : Fin n → ZMod p) :
    artinTuple [a] (fun k => sr (c k)) = fun k =>
      sr (((cond a.2 (Burau.gen (-1 : (ZMod p)ˣ) 1 a.1) (Burau.gen (-1 : (ZMod p)ˣ) 1 a.1)⁻¹ :
        (Matrix (Fin n) (Fin n) (ZMod p))ˣ).val.mulVec c) k) := by
  obtain ⟨i, b⟩ := a
  have hlh := Burau.lo_ne_hi i
  funext k
  cases b
  · rw [artinTuple_false, cond_false, Burau.gen_inv_val, Burau.blockMat_mulVec]
    by_cases h1 : k = Burau.lo i
    · subst h1
      rw [if_pos rfl, Burau.blockFun_lo]
      simp [Burau.blockInv]
    · by_cases h2 : k = Burau.hi i
      · subst h2
        rw [if_neg h1, if_pos rfl, Burau.blockFun_hi]
        simp only [inv_sr, sr_mul_sr, r_mul_sr, Burau.blockInv, inv_neg, inv_one, Units.val_neg,
          Units.val_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        congr 1
        ring
      · rw [if_neg h1, if_neg h2, Burau.blockFun_of_ne _ _ _ h1 h2]
  · rw [artinTuple_true, cond_true, Burau.gen_val, Burau.blockMat_mulVec]
    by_cases h1 : k = Burau.lo i
    · subst h1
      rw [if_pos rfl, Burau.blockFun_lo]
      simp only [inv_sr, sr_mul_sr, r_mul_sr, Burau.block, Units.val_neg,
        Units.val_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      congr 1
      ring
    · by_cases h2 : k = Burau.hi i
      · subst h2
        rw [if_neg h1, if_pos rfl, Burau.blockFun_hi]
        simp [Burau.block]
      · rw [if_neg h1, if_neg h2, Burau.blockFun_of_ne _ _ _ h1 h2]

/-- **The action of a braid word on tuples of reflections.** The word `w` maps the tuple of the
reflections `sr (c k)` of a dihedral group to the tuple of the reflections of the image of the
vector `c` under the Burau matrix of the braid of `w` at `t = -1`. -/
theorem artinTuple_sr (w : List (Fin (n - 1) × Bool)) (c : Fin n → ZMod p) :
    artinTuple w (fun k => sr (c k)) = fun k =>
      sr (((Burau.rep (-1 : (ZMod p)ˣ) 1 n (BraidGroup.mk n (FreeGroup.mk w))).val.mulVec c)
        k) := by
  induction w with
  | nil =>
    rw [artinTuple_nil]
    funext k
    have h1 : (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := rfl
    rw [h1, map_one, map_one, Units.val_one, Matrix.one_mulVec]
  | cons a w ih =>
    rw [artinTuple_cons, ih, artinTuple_singleton_sr, Burau.rep_mk, Burau.rep_mk, List.map_cons,
      List.prod_cons, Units.val_mul, Matrix.mulVec_mulVec]

/-- The function that tells the rotations of a dihedral group from the reflections. -/
private def isRot : DihedralGroup p → Bool
  | r _ => true
  | sr _ => false

/-- The parameter of a rotation or reflection of a dihedral group. -/
private def param : DihedralGroup p → ZMod p
  | r a => a
  | sr a => a

/-- A conjugate of a rotation is a rotation, a conjugate of a reflection is a reflection. -/
private theorem isRot_conj (g h : DihedralGroup p) :
    isRot (g * h * g⁻¹) = isRot h ∧ isRot (g⁻¹ * h * g) = isRot h := by
  cases g <;> cases h <;> simp [isRot]

/-- An element of a dihedral group that is a rotation is the rotation of its parameter. -/
private theorem eq_r_param {g : DihedralGroup p} (h : isRot g = true) : g = r (param g) := by
  cases g
  · rfl
  · simp [isRot] at h

/-- An element of a dihedral group that is a reflection is the reflection of its parameter. -/
private theorem eq_sr_param {g : DihedralGroup p} (h : isRot g = false) : g = sr (param g) := by
  cases g
  · simp [isRot] at h
  · rfl

/-- A braid word permutes the entries of a tuple of rotations of a dihedral group. -/
private theorem artinTuple_rot (w : List (Fin (n - 1) × Bool)) (f : Fin n → DihedralGroup p)
    (hf : ∀ k, isRot (f k) = true) (k : Fin n) : artinTuple w f k = f (strandPerm w k) := by
  have hS : ∀ g ∈ {g : DihedralGroup p | isRot g = true}, ∀ h ∈ {g | isRot g = true},
      (g * h * g⁻¹ ∈ {g | isRot g = true} ∧ g⁻¹ * h * g ∈ {g | isRot g = true}) ∧
        (g * h * g⁻¹ = h ∧ g⁻¹ * h * g = h) := by
    intro g hg h hh
    rw [eq_r_param hg, eq_r_param hh]
    simp [isRot]
  exact (artinTuple_class {g : DihedralGroup p | isRot g = true} id
    (fun g hg h hh => (hS g hg h hh).1) (fun g hg h hh => (hS g hg h hh).2) w f hf k).2

/-- A function on the strands that is invariant under a permutation with one cycle is
constant. -/
private theorem eq_of_sameCycle {X : Type*} {π : Equiv.Perm (Fin n)} {k₀ : Fin n}
    (h : ∀ k, π.SameCycle k₀ k) (t : Fin n → X) (ht : ∀ k, t (π k) = t k) (k : Fin n) :
    t k = t k₀ := by
  obtain ⟨i, rfl⟩ := (h k).exists_nat_pow_eq
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ht, ih]

/-- **Homomorphisms from the group of a knot to a dihedral group.** Let `w` be a braid word on
`n` strands whose permutation is one cycle. The number of homomorphisms from the group with the
generators `x_0, …, x_{n-1}` and the relators `x_k⁻¹ * w(x_k)` to the dihedral group `D_p` is
`p` plus the number of vectors of `(ℤ/p)ⁿ` fixed by the Burau matrix of the braid of `w` at
`t = -1`: the `p` homomorphisms that send every generator to one rotation, and for each fixed
vector `c` the homomorphism that sends the generators to the reflections `sr (c k)`. -/
theorem card_monoidHom_artinPresented_dihedralGroup {n : ℕ} (p : ℕ) [NeZero p]
    (w : List (Fin (n - 1) × Bool)) (k₀ : Fin n) (h : ∀ k, (strandPerm w).SameCycle k₀ k) :
    Nat.card (PresentedGroup (Set.range (artinRelator w)) →* DihedralGroup p) =
      p + Burau.numFixed p (BraidGroup.mk n (FreeGroup.mk w)) := by
  set A : Matrix (Fin n) (Fin n) (ZMod p) :=
    (Burau.rep (-1 : (ZMod p)ˣ) 1 n (BraidGroup.mk n (FreeGroup.mk w))).val with hA
  rw [Nat.card_congr (monoidHomArtinPresentedEquiv (G := DihedralGroup p) w)]
  have hcard : Nat.card (ZMod p ⊕ {c : Fin n → ZMod p // A.mulVec c = c}) =
      p + Burau.numFixed p (BraidGroup.mk n (FreeGroup.mk w)) := by
    rw [Nat.card_sum, Nat.card_zmod]
    rfl
  rw [← hcard]
  symm
  let F : ZMod p ⊕ {c : Fin n → ZMod p // A.mulVec c = c} →
      {f : Fin n → DihedralGroup p // artinTuple w f = f} := fun x =>
    match x with
    | Sum.inl a => ⟨fun _ => r a, funext fun k => artinTuple_rot w _ (fun _ => rfl) k⟩
    | Sum.inr c => ⟨fun k => sr (c.1 k), by rw [artinTuple_sr, ← hA, c.2]⟩
  refine Nat.card_eq_of_bijective F ⟨?_, ?_⟩
  · rintro (a | c) (a' | c') hx
    · have h1 := congrFun (congrArg Subtype.val hx) k₀
      exact congrArg Sum.inl (r.inj h1)
    · have h1 := congrFun (congrArg Subtype.val hx) k₀
      exact absurd h1 (by simp)
    · have h1 := congrFun (congrArg Subtype.val hx) k₀
      exact absurd h1 (by simp)
    · refine congrArg Sum.inr (Subtype.ext (funext fun k => ?_))
      have h1 := congrFun (congrArg Subtype.val hx) k
      exact sr.inj h1
  · rintro ⟨f, hf⟩
    have hcl : ∀ k, isRot (f (strandPerm w k)) = isRot (f k) := fun k => by
      have h1 := (artinTuple_class (Set.univ : Set (DihedralGroup p)) isRot
        (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun g _ h _ => isRot_conj g h) w f
        (fun _ => trivial) k).2
      rw [hf] at h1
      exact h1.symm
    have hconst : ∀ k, isRot (f k) = isRot (f k₀) :=
      eq_of_sameCycle h (fun k => isRot (f k)) hcl
    cases hk₀ : isRot (f k₀)
    · have hsr : ∀ k, f k = sr (param (f k)) := fun k =>
        eq_sr_param ((hconst k).trans hk₀)
      have hf' : f = fun k => sr (param (f k)) := funext hsr
      have h1 : artinTuple w (fun k => sr (param (f k))) = fun k => sr (param (f k)) := by
        rw [← hf']
        exact hf
      rw [artinTuple_sr] at h1
      have h2 : A.mulVec (fun k => param (f k)) = fun k => param (f k) :=
        funext fun k => sr.inj (congrFun h1 k)
      exact ⟨Sum.inr ⟨fun k => param (f k), h2⟩, Subtype.ext hf'.symm⟩
    · have hrot : ∀ k, isRot (f k) = true := fun k => (hconst k).trans hk₀
      have h1 : ∀ k, f (strandPerm w k) = f k := fun k => by
        rw [← artinTuple_rot w f hrot k, hf]
      have h2 : ∀ k, f k = f k₀ := eq_of_sameCycle h f h1
      refine ⟨Sum.inl (param (f k₀)), Subtype.ext (funext fun k => ?_)⟩
      change r (param (f k₀)) = f k
      rw [h2 k]
      exact (eq_r_param (hrot k₀)).symm

end Dihedral

end Braid
