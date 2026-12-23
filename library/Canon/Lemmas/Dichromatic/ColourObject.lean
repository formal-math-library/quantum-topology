/-
The Kirby colours of the centre of Vec_G as permutation objects, and their braids.
-/
import Canon.Lemmas.Dichromatic.FixedStates
import Canon.Lemmas.Dichromatic.Flip
import Canon.Lemmas.TensorCat.VecG.CenterPermutation
import Canon.Lemmas.TensorCat.VecG.RegularCentral

/-!
# The regular object of the centre of `Vec_G` on a closed braid

The functions on `G` tensored with the group algebra form an object of the centre with basis
`G × G`, whose braiding permutes the pairs of basis vectors.  Cutting its identity down to
`y = 1` leaves the functions on `G`, the regular representation in degree `1`.

## Main results

* `Dichromatic.endScalar_cutTrace_kirbyObj`: a closed braid coloured by this object, cut down on
  the chosen components, has value `|G|^m` times the number of colourings of the strands fixed by
  the braid, trivial on those components and killing every loop.
-/

universe u

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TensorCat TensorCat.VecG groupCohomology ReshetikhinTuraev

namespace Dichromatic

variable {k : Type u} [CommRing k] {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- The regular object of the centre of `VecG k 1`, with basis `G × G`. -/
noncomputable def kirbyObj (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)) :=
  (regCenter k G ⊗ adCenter k G : Center (VecG k (1 : mulCocycles₃ G kˣ)))

/-- The permutation of the braiding of the regular object. -/
def kirbyBraid (G : Type) [Group G] : (G × G) × (G × G) ≃ (G × G) × (G × G) where
  toFun p := (p.2, p.1.1 * p.2.2, p.2.2⁻¹ * p.1.2 * p.2.2)
  invFun q := ((q.2.1 * q.1.2⁻¹, q.1.2 * q.2.2 * q.1.2⁻¹), q.1)
  left_inv p := by
    obtain ⟨⟨g, y⟩, g', y'⟩ := p
    simp [mul_assoc]
  right_inv q := by
    obtain ⟨⟨g, y⟩, g', y'⟩ := q
    simp [mul_assoc]

/-- The braiding of the regular object permutes the pairs of basis vectors. -/
theorem isBasisMap_braiding_kirbyObj :
    IsBasisMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map
      (β_ (kirbyObj k G) (kirbyObj k G)).hom) (kirbyBraid G) := by
  have hreg : ∀ U : VecG k (1 : mulCocycles₃ G kˣ), IsBasisMap (regSwap U).hom (regEquiv U) :=
    fun U i j => by
      rw [regSwap, monoIso_hom, mat_mono_apply]
      simp
  have had : ∀ U : VecG k (1 : mulCocycles₃ G kˣ), IsBasisMap (adSwap U).hom (adEquiv U) :=
    fun U i j => by
      rw [adSwap, monoIso_hom, mat_mono_apply]
      simp
  let U : VecG k (1 : mulCocycles₃ G kˣ) := regObj k G ⊗ adObj k G
  have hα := fun A B C : VecG k (1 : mulCocycles₃ G kˣ) => isBasisMap_associator A B C
  intro p q
  refine ((hα (regObj k G) (adObj k G) U).comp (((had U).whiskerLeft (regObj k G)).comp
    ((IsBasisMap.inv (f := α_ (regObj k G) U (adObj k G)) (hα (regObj k G) U (adObj k G))).comp
      (((hreg U).whiskerRight (adObj k G)).comp (hα U (regObj k G) (adObj k G))))) p q).trans ?_
  obtain ⟨⟨(g : G), (y : G)⟩, (g' : G), (y' : G)⟩ := p
  congr 2
  change ((g', y'), g * (1 * y'), (1 * y')⁻¹ * y * (1 * y')) =
    ((g', y'), g * y', y'⁻¹ * y * y')
  simp

/-- The projection of the group algebra onto the unit element commutes with the half-braidings. -/
private theorem adUnitProj_comm (c : adObj k G ⟶ adObj k G)
    (hc : ∀ y z : G, mat c y z = if y = z ∧ y = 1 then 1 else 0)
    (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    c ▷ U ≫ (adSwap U).hom = (adSwap U).hom ≫ U ◁ c := by
  apply hom_ext
  rintro ⟨y, i⟩ ⟨j, z⟩
  rw [mat_comp_adSwap_hom, mat_adSwap_hom_comp, mat_whiskerRight, mat_whiskerLeft, hc, hc]
  by_cases hij : i = j
  · subst hij
    have hiff : (y = U.deg i * z * (U.deg i)⁻¹ ∧ y = 1) ↔
        ((U.deg i)⁻¹ * y * U.deg i = z ∧ (U.deg i)⁻¹ * y * U.deg i = 1) := by
      constructor
      · rintro ⟨h, rfl⟩
        have hz : z = 1 := by
          have := h.symm
          rwa [mul_inv_eq_one, mul_eq_left] at this
        subst hz
        simp
      · rintro ⟨h, h1⟩
        have hy : y = 1 := by
          rw [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h1
          exact h1
        subst hy
        have hz : z = 1 := by simpa using h.symm
        subst hz
        simp
    simp [hiff]
  · simp [hij]

/-- The projection of the group algebra onto the unit element, a morphism of the centre. -/
noncomputable def adUnitProj (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] : adCenter k G ⟶ adCenter k G where
  f := ofMat (X := adObj k G) (Y := adObj k G)
    (Matrix.of fun (y z : G) => if y = z ∧ y = 1 then 1 else 0)
    (fun _ _ h => if_neg fun hyz => h hyz.1)
  comm U := adUnitProj_comm _ (fun _ _ => rfl) U

/-- The colour cut down to the representations in degree `1`, or left whole. -/
noncomputable def kirbyProj (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G]
    [DecidableEq G] (whole : Bool) : kirbyObj k G ⟶ kirbyObj k G :=
  if whole then 𝟙 _ else
    (regCenter k G ◁ adUnitProj k G :
      regCenter k G ⊗ adCenter k G ⟶ regCenter k G ⊗ adCenter k G)

/-- The basis vectors kept: those with `y = 1`, or all of them. -/
def kirbyKeep (k : Type u) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (whole : Bool) (p : centerBasis (kirbyObj k G)) : Prop :=
  whole = true ∨ (show G × G from p).2 = 1

instance (whole : Bool) : DecidablePred (kirbyKeep k G whole) := fun _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- The projection keeps the basis vectors `(g, y)` with `y = 1`, or all of them. -/
theorem isProjMap_kirbyProj (whole : Bool) :
    IsProjMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map (kirbyProj k G whole))
      (kirbyKeep k G whole) := by
  intro p q
  obtain ⟨(g : G), (y : G)⟩ := p
  obtain ⟨(g' : G), (y' : G)⟩ := q
  cases whole
  · refine (mat_whiskerLeft (Y := adObj k G) (Z := adObj k G) (regObj k G) (adUnitProj k G).f
      (g, y) (g', y')).trans ?_
    have hadj : mat (adUnitProj k G).f y y' = if y = y' ∧ y = 1 then 1 else 0 := rfl
    refine Eq.trans (congrArg (fun t => if g = g' then t else 0) hadj) ?_
    by_cases hg : g = g'
    · subst hg
      by_cases hy : y = y' ∧ y = 1
      · obtain ⟨rfl, rfl⟩ := hy
        rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
        exact (if_pos ⟨rfl, Or.inr rfl⟩).symm
      · rw [if_pos rfl, if_neg hy, if_neg]
        rintro ⟨h, h1⟩
        exact hy ⟨congrArg Prod.snd h, h1.resolve_left (by simp)⟩
    · rw [if_neg hg, if_neg]
      exact fun h => hg (congrArg Prod.fst h.1)
  · refine (mat_id_apply ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).obj
      (kirbyObj k G)) (g, y) (g', y')).trans ?_
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd ⟨h1, Or.inl rfl⟩ h2
    · exact absurd h3.1 h1
    · rfl

/-- The states of the reflected word: reversed slots, `ψ` the inverse of the degree. -/
def toState {n : ℕ} (x : Fin n → G × G) (j : Fin n) : G × G :=
  ((x j.rev).1, (x j.rev).2⁻¹)

omit [Fintype G] [DecidableEq G] in
/-- A letter of the reflected word acts on states as the letter does. -/
theorem toState_letterMove {n : ℕ} (a : Fin (n - 1) × Bool) (x : Fin n → G × G) :
    toState (letterMove (kirbyBraid G) (a.1.rev, a.2) x) = stateMap [a] (toState x) := by
  obtain ⟨i, s⟩ := a
  have hi := i.isLt
  funext j
  let p : Fin n := ⟨i.val, by omega⟩
  let q : Fin n := ⟨i.val + 1, by omega⟩
  have hp : (⟨i.rev.val, by omega⟩ : Fin n) = q.rev := by
    ext
    simp [q, Fin.val_rev]
    omega
  have hq : (⟨i.rev.val + 1, by omega⟩ : Fin n) = p.rev := by
    ext
    simp [p, Fin.val_rev]
    omega
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have hswap : Braid.BraidGroup.adjSwap n i j = Equiv.swap p q j := rfl
  have hne : q.rev ≠ p.rev := fun h => hpq (Fin.rev_inj.mp h).symm
  have hL : letterMove (kirbyBraid G) (i.rev, s) x =
      bif s then pairMove (kirbyBraid G) q.rev p.rev x
      else pairMove (kirbyBraid G).symm q.rev p.rev x := by
    rw [← hp, ← hq]
    cases s <;> rfl
  simp only [toState, hL]
  rcases eq_or_ne j p with rfl | hjp
  · cases s <;>
    simp [toState, stateMap, pairMove, hne.symm, Braid.strandConjugator_cons,
      Braid.artinLetterEquiv_false, Braid.artinLetterEquiv_true, Braid.letterConjugator,
      kirbyBraid, hswap, p, q, mul_assoc, Equiv.swap_apply_left]
  rcases eq_or_ne j q with rfl | hjq
  · cases s <;>
    simp [toState, stateMap, pairMove, Braid.strandConjugator_cons,
      Braid.artinLetterEquiv_false, Braid.artinLetterEquiv_true, Braid.letterConjugator,
      kirbyBraid, hswap, p, q, mul_assoc, Equiv.swap_apply_right]
  · have h1 : j.val ≠ i.val := fun h => hjp (Fin.ext h)
    have h2 : j.val ≠ i.val + 1 := fun h => hjq (Fin.ext h)
    cases s
    · simp [toState, stateMap, pairMove, Braid.strandConjugator_cons,
        Braid.artinLetterEquiv_false, Braid.letterConjugator,
        hswap, p, q, h2, hjp, hjq, Fin.rev_inj, Equiv.swap_apply_of_ne_of_ne,
        FreeGroup.artinInvHom_of_ne]
    · simp [toState, stateMap, pairMove, Braid.strandConjugator_cons,
        Braid.artinLetterEquiv_true, Braid.letterConjugator,
        hswap, p, q, h1, hjp, hjq, Fin.rev_inj, Equiv.swap_apply_of_ne_of_ne,
        FreeGroup.artinHom_of_ne]

omit [Fintype G] [DecidableEq G] in
/-- The reflected word acts on states as the word does. -/
theorem toState_wordMove {n : ℕ} (w : List (Fin (n - 1) × Bool)) (x : Fin n → G × G) :
    toState (wordMove (kirbyBraid G) (flipWord w) x) = stateMap w (toState x) := by
  induction w with
  | nil => rw [stateMap_nil]; rfl
  | cons a w ih =>
    rw [stateMap_cons, ← ih, ← toState_letterMove]
    simp [wordMove, flipWord]

/-- **A closed braid coloured by the regular object.** With `P` the colourings `ψ` of the
strands fixed by the word, trivial on the cut components and killing the loop of every strand,
the value is `|G| ^ (number of components) * #P`. -/
theorem endScalar_cutTrace_kirbyObj {k : Type u} [Field k] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (whole : Component w → Bool) :
    endScalar k (cutTrace
        (pivotalTwist (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) pivotalIso
          pivotalIso_naturality) w fun c => kirbyProj k G (whole c)) =
      ((Nat.card G ^ Fintype.card (Component w) *
        Nat.card {ψ : Fin n → G //
          (∀ j, FreeGroup.lift ψ (Braid.artinWordEquiv w (FreeGroup.of j)) = ψ j) ∧
            (∀ j, whole (Component.mk w j) = true ∨ ψ j = 1) ∧
            ∀ j, FreeGroup.lift ψ (loopWord w j) = 1} : ℕ) : k) := by
  rw [← natCard_fixed_stateMap w fun c => whole c = true, cutTrace,
    ribbonTrace_tensorPowMap_flip]
  refine (endScalar_ribbonTrace_proj_rep isBasisMap_braiding_kirbyObj _
    (fun j => kirbyKeep k G (whole (Component.mk w j.rev)))
    (fun j => isProjMap_kirbyProj (whole (Component.mk w j.rev))) (flipWord w)).trans ?_
  congr 1
  let e : (Fin n → G × G) ≃ (Fin n → G × G) :=
    { toFun := toState
      invFun := toState
      left_inv := fun x => by funext j; simp [toState]
      right_inv := fun x => by funext j; simp [toState] }
  refine Nat.card_congr (e.subtypeEquiv fun x => ?_)
  refine and_congr ⟨fun h j => ?_, fun h j => ?_⟩ ?_
  · have := h j.rev
    rw [Fin.rev_rev] at this
    simpa [e, toState, kirbyKeep] using this
  · have := h j.rev
    simpa [e, toState, kirbyKeep] using this
  · refine Iff.trans e.apply_eq_iff_eq.symm ?_
    change toState _ = toState x ↔ _
    exact Iff.of_eq (congrArg (· = toState x) (toState_wordMove w x))

end Dichromatic
