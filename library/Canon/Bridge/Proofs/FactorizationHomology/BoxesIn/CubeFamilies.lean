import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.CubeBoxes
import Canon.Lemmas.FactorizationHomology.BoxOperad.BoxesIn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.UpperLower.Basic

/-!
# Two families of disjoint boxes as one

Two families of disjoint boxes in `ℝⁿ` are one family of disjoint boxes in two disjoint cubes of
`ℝⁿ`.

## Main definitions

* `FactorizationHomology.inTwoCubes`: the copies of a set of boxes in the two cubes.
* `FactorizationHomology.BoxesIn.inCubes`: two families as one.
* `FactorizationHomology.BoxesIn.KeepsFlats`: refinements that renumber the boxes and keep the flats
  which they meet.

## Main results

* `FactorizationHomology.BoxesIn.inCubes_le_iff`, `FactorizationHomology.BoxesIn.exists_inCubes`
* `FactorizationHomology.BoxesIn.keepsFlats_inCubes_iff`
-/

open Set

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The copies of the boxes of a set in the two cubes. -/
def inTwoCubes (M : Set (RnBox n)) : Set (RnBox n) :=
  {c | ∃ i : Fin 2, ∃ b ∈ M, cubeBox i b = c}

theorem inTwoCubes_mono {M N : Set (RnBox n)} (h : M ⊆ N) : inTwoCubes M ⊆ inTwoCubes N :=
  fun _ ⟨i, b, hb, e⟩ => ⟨i, b, h hb, e⟩

theorem isLowerSet_inTwoCubes {M : Set (RnBox n)} (hM : IsLowerSet M) :
    IsLowerSet (inTwoCubes M) := by
  rintro _ c h ⟨i, b, hb, rfl⟩
  obtain ⟨a, ha, rfl⟩ := exists_cubeBox_eq_of_le h
  exact ⟨i, a, hM ha hb, rfl⟩

namespace BoxesIn

variable {q q' : Fin 2 → BoxesIn (univ : Set (RnBox n))}

/-- The boxes of two families, in the two cubes. -/
abbrev boxInCube (q : Fin 2 → BoxesIn (univ : Set (RnBox n)))
    (p : (i : Fin 2) × Fin (q i).tuple.card) : RnBox n :=
  cubeBox p.1 ((q p.1).tuple.box p.2)

theorem eq_of_mem_boxInCube (hn : 1 ≤ n) {p p' : (i : Fin 2) × Fin (q i).tuple.card}
    {y : Fin n → ℝ} (hy : y ∈ (boxInCube q p).set) (hy' : y ∈ (boxInCube q p').set) : p = p' := by
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := p'
  obtain rfl := Fin.ext (eq_of_mem_cubeBox hn hy hy')
  rw [set_cubeBox] at hy hy'
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨x', hx', e⟩ := hy'
  obtain rfl : x' = x := funext fun d => (strictMono_slab _).injective (congrFun e d)
  by_contra h
  exact Set.disjoint_left.1 ((q i).disjoint fun e => h (congrArg (Sigma.mk i) e)) hx hx'

/-- Two families of disjoint boxes as one, in two cubes. -/
def inCubes (hn : 1 ≤ n) (q : Fin 2 → BoxesIn (univ : Set (RnBox n))) :
    BoxesIn (univ : Set (RnBox n)) where
  tuple := ⟨_, fun a => boxInCube q (finSigmaFinEquiv.symm a)⟩
  mem _ := mem_univ _
  disjoint _ _ hne := Set.disjoint_left.2 fun _ hy hy' =>
    hne (finSigmaFinEquiv.symm.injective (eq_of_mem_boxInCube hn hy hy'))

theorem inCubes_le_iff (hn : 1 ≤ n) : inCubes hn q ≤ inCubes hn q' ↔ ∀ i, q i ≤ q' i := by
  have key : inCubes hn q ≤ inCubes hn q' ↔ ∀ p, ∃ p', boxInCube q p ≤ boxInCube q' p' :=
    finSigmaFinEquiv.symm.forall_congr fun _ => finSigmaFinEquiv.symm.exists_congr fun _ => Iff.rfl
  simp only [key, boxInCube, cubeBox_le_cubeBox_iff hn, Sigma.forall, Sigma.exists]
  refine forall₂_congr fun i a => ⟨?_, fun ⟨b, hb⟩ => ⟨i, b, rfl, hb⟩⟩
  rintro ⟨j, b, e, h⟩
  obtain rfl := Fin.ext e
  exact ⟨b, h⟩

/-- Each box of `t` contains just one box of `s`, and this one meets the flats that the larger one
meets. -/
def KeepsFlats (S : Fin n → Finset ℝ) (𝒯 : Set (Set (Fin n)))
    (s t : BoxesIn (univ : Set (RnBox n))) : Prop :=
  ∀ b, ∃ a, (∀ a', s.tuple.box a' ≤ t.tuple.box b ↔ a' = a) ∧
    ∀ T ∈ 𝒯, (t.tuple.box b).Meets S T → (s.tuple.box a).Meets S T

theorem keepsFlats_inCubes_iff (hn : 1 ≤ n) {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))} :
    KeepsFlats (cubeMarks S) 𝒯 (inCubes hn q) (inCubes hn q') ↔
      ∀ i, KeepsFlats S 𝒯 (q i) (q' i) := by
  have key : KeepsFlats (cubeMarks S) 𝒯 (inCubes hn q) (inCubes hn q') ↔
      ∀ p', ∃ p, (∀ p'', boxInCube q p'' ≤ boxInCube q' p' ↔ p'' = p) ∧
        ∀ T ∈ 𝒯, (boxInCube q' p').Meets (cubeMarks S) T → (boxInCube q p).Meets (cubeMarks S) T :=
    finSigmaFinEquiv.symm.forall_congr fun _ => finSigmaFinEquiv.symm.exists_congr fun _ =>
      and_congr_left fun _ => finSigmaFinEquiv.symm.forall_congr fun _ =>
        iff_congr Iff.rfl finSigmaFinEquiv.symm.injective.eq_iff.symm
  simp only [key, boxInCube, cubeBox_le_cubeBox_iff hn, meets_cubeBox_iff (Fin.is_lt _),
    Sigma.forall, Sigma.exists]
  refine forall₂_congr fun i b => ⟨?_, ?_⟩
  · rintro ⟨j, a, h, hT⟩
    have hj := (h j a).2 rfl
    obtain rfl := Fin.ext hj.1
    exact ⟨a, fun a' => ⟨fun h' => eq_of_heq (Sigma.mk.inj_iff.1 ((h _ a').1 ⟨rfl, h'⟩)).2,
      fun e => e ▸ hj.2⟩, hT⟩
  · rintro ⟨a, h, hT⟩
    refine ⟨i, a, fun k c => ⟨fun h' => ?_, fun e => ?_⟩, hT⟩
    · obtain rfl := Fin.ext h'.1
      rw [(h c).1 h'.2]
    · cases e
      exact ⟨rfl, (h _).2 rfl⟩

/-- Up to renumbering, every family of disjoint boxes in the two cubes comes from two families. -/
theorem exists_inCubes (hn : 1 ≤ n) {M : Set (RnBox n)} {x : BoxesIn (univ : Set (RnBox n))}
    (hx : ∀ a, x.tuple.box a ∈ inTwoCubes M) :
    ∃ q : Fin 2 → BoxesIn (univ : Set (RnBox n)), (∀ i a, (q i).tuple.box a ∈ M) ∧
      inCubes hn q ≤ x ∧ x ≤ inCubes hn q := by
  let J (i : Fin 2) : Type := {a // ∃ b ∈ M, cubeBox i b = x.tuple.box a}
  have (i : Fin 2) : Finite (J i) := Subtype.finite
  let e (i : Fin 2) := Finite.equivFin (J i)
  choose b hb hbx using fun i (a : J i) => a.2
  let q (i : Fin 2) : BoxesIn (univ : Set (RnBox n)) :=
    { tuple := ⟨_, fun c => b i ((e i).symm c)⟩
      mem := fun _ => mem_univ _
      disjoint := fun c c' hne => Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1
        (x.disjoint fun h => hne ((e i).symm.injective (Subtype.ext h)))
        (hbx i _ ▸ set_cubeBox i _ ▸ mem_image_of_mem _ hy)
        (hbx i _ ▸ set_cubeBox i _ ▸ mem_image_of_mem _ hy') }
  refine ⟨q, fun i a => hb i _, fun c => ?_, fun a => ?_⟩
  · exact ⟨_, (hbx _ _).le⟩
  · obtain ⟨i, b', hb', h⟩ := hx a
    let w : J i := ⟨a, b', hb', h⟩
    let p : (i : Fin 2) × Fin (q i).tuple.card := ⟨i, e i w⟩
    have h₁ : (inCubes hn q).tuple.box (finSigmaFinEquiv p) = boxInCube q p :=
      congrArg (boxInCube q) (finSigmaFinEquiv.symm_apply_apply p)
    have h₂ : b i ((e i).symm (e i w)) = b i w := congrArg (b i) ((e i).symm_apply_apply w)
    exact ⟨_, (h₁.trans ((congrArg (cubeBox i) h₂).trans (hbx i w))).ge⟩

end BoxesIn

end FactorizationHomology
