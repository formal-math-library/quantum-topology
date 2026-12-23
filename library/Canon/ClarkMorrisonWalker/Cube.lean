/-
The cube of disoriented smoothings of an oriented diagram and its complex.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.ClarkMorrisonWalker.StateSurface
import Canon.Lemmas.ClarkMorrisonWalker.SaddleComposite
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The disoriented Khovanov complex of an oriented diagram

The states of an oriented diagram are the vertices of a cube whose edges are saddles.  The cube is
the tensor product of the complexes of the single crossings, in the order of their numbers, so an
edge carries the sign `-1` to the number of the later crossings that are resolved in the
disoriented way, which are the factors in odd height.  The states of each height form a layer,
and, as the squares of the cube anticommute, the layers form a complex.  Each summand carries the
quantum shift of its state.

## Main definitions

* `Diagram.PD.laterDisoriented`: the later crossings with the disoriented resolution.
* `Diagram.PD.edgeMap`: the entry of the differential between two states.
* `Diagram.PD.cubeDifferential_comp`: the squares of the cube anticommute.
* `Diagram.PD.disorientedComplex`: the disoriented Khovanov complex with its shifts.
-/

namespace Diagram.PD

open CategoryTheory ClarkMorrisonWalker

variable (D : PD) (o : D.Orientation)

/-- The number of the crossings after `c` that the state resolves in the disoriented way. -/
def laterDisoriented (s : D.State) (c : D.Crossing) : ℕ :=
  (Finset.univ.filter fun x => c < x ∧ D.IsDisorientedAt o s x).card

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The entry of the differential between two states: if the second is the first with the
`A`-smoothing of one crossing changed to its `B`-smoothing, the saddle there times `-1` to the
number of later crossings resolved in the disoriented way, and zero otherwise.

See more: clark-morrison-walker-functoriality p.18 ; clark-morrison-walker-functoriality p.86
Convention: the crossings are tensored in the order of their numbers by the source's rule, which negates the differential of a factor once for each later factor in odd height; these are the later disoriented crossings. -/
noncomputable def edgeMap (s t : D.State) :
    (DisCob.of (D.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (D.disorientedSmoothing o t) :=
  ∑ c, if s c = false ∧ t = Function.update s c true then
    ((-1 : R) ^ D.laterDisoriented o s c) • DisCob.ofSurface (D.saddleSurface o s t) else 0

/-- The states of a height. -/
abbrev StateLayer (r : ℤ) : Type := {s : D.State // D.stateHeight o s = r}

/-- The formal direct sum of the disoriented smoothings of the states of a height. -/
noncomputable def cubeObj (r : ℤ) : Mat_ (DisCob R ω) where
  ι := D.StateLayer o r
  X s := DisCob.of (D.disorientedSmoothing o s.1)

/-- The differential: the matrix of the signed saddles. -/
noncomputable def cubeDifferential (r : ℤ) : D.cubeObj o R ω r ⟶ D.cubeObj o R ω (r + 1) :=
  fun s t => D.edgeMap o R ω s.1 t.1

/-- Along an edge the height rises by one. -/
theorem stateHeight_update (s : D.State) (c : D.Crossing) (hc : s c = false) :
    D.stateHeight o (Function.update s c true) = D.stateHeight o s + 1 := by
  simp only [stateHeight]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · simp [hc]
  · intro b _ hb
    simp [hb]
  · simp

/-- The disoriented crossings after `a`, once the crossing `b` has been changed. -/
theorem pow_laterDisoriented_update (s : D.State) (a b : D.Crossing) (hb : s b = false) :
    (-1 : R) ^ D.laterDisoriented o (Function.update s b true) a =
      (if a < b then -1 else 1) * (-1) ^ D.laterDisoriented o s a := by
  have h : ∀ x, D.IsDisorientedAt o (Function.update s b true) x ↔
      (x = b ∧ ¬ D.IsDisorientedAt o s x) ∨ (x ≠ b ∧ D.IsDisorientedAt o s x) := fun x => by
    unfold IsDisorientedAt
    by_cases hx : x = b
    · subst hx
      rw [Function.update_self, hb]
      cases D.orientedState o x <;> simp
    · rw [Function.update_of_ne hx]
      simp [hx]
  unfold laterDisoriented
  rw [← Finset.prod_const, ← Finset.prod_const, Finset.prod_filter, Finset.prod_filter,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ b), ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun x hx => ?_)
  · by_cases hab : a < b <;> by_cases hd : D.IsDisorientedAt o s b <;> simp [h, hab, hd]
  · obtain ⟨hx, -⟩ := Finset.mem_erase.1 hx
    simp [h, hx]

/-- Two successive saddles glue to the surface between their outer states. -/
theorem ofSurface_saddle_comp (s : D.State) (c d : D.Crossing) (hcd : c ≠ d) :
    (DisCob.ofSurface (D.saddleSurface o s (Function.update s c true)) :
        (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
      DisCob.ofSurface (D.saddleSurface o (Function.update s c true)
        (Function.update (Function.update s c true) d true)) =
      DisCob.ofSurface (D.saddleSurface o s (Function.update (Function.update s c true) d true)) :=
  (DisCob.ofCobordism_comp _ _).trans <| congrArg DisCob.ofCobordism <|
    Quotient.sound <| saddleSurface_comp_isHomeomorphic fun x => by
      unfold IsDisorientedAt
      by_cases hx : x = c
      · subst hx
        exact .inr (by rw [Function.update_of_ne hcd])
      · exact .inl (by rw [Function.update_of_ne hx])

/-- The term of the two successive edges that change `a.1` and then `a.2`. -/
noncomputable def squareTerm (s u : D.State) (a : D.Crossing × D.Crossing) :
    (DisCob.of (D.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (D.disorientedSmoothing o u) :=
  if s a.1 = false ∧ s a.2 = false ∧ a.1 ≠ a.2 ∧
      u = Function.update (Function.update s a.1 true) a.2 true then
    ((-1 : R) ^ D.laterDisoriented o s a.1 *
      (-1) ^ D.laterDisoriented o (Function.update s a.1 true) a.2) •
        DisCob.ofSurface (D.saddleSurface o s u)
  else 0

/-- A composite of two entries is the sum of the terms through its middle state. -/
theorem edgeMap_comp_edgeMap (s t u : D.State) :
    D.edgeMap o R ω s t ≫ D.edgeMap o R ω t u =
      ∑ a : D.Crossing × D.Crossing,
        if t = Function.update s a.1 true then D.squareTerm o R ω s u a else 0 := by
  rw [edgeMap, edgeMap, Preadditive.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases ht : t = Function.update s c true
  · subst ht
    by_cases hc : s c = false
    · by_cases hd : d = c
      · subst hd
        simp [squareTerm]
      · rw [if_pos ⟨hc, rfl⟩, if_pos rfl, Function.update_of_ne hd, squareTerm]
        by_cases hu : s d = false ∧ u = Function.update (Function.update s c true) d true
        · rw [if_pos hu, if_pos ⟨hc, hu.1, Ne.symm hd, hu.2⟩, Linear.smul_comp, Linear.comp_smul,
            smul_smul]
          obtain ⟨-, rfl⟩ := hu
          rw [D.ofSurface_saddle_comp o R ω s c d (Ne.symm hd)]
        · rw [if_neg hu, if_neg fun h => hu ⟨h.2.1, h.2.2.2⟩, Limits.comp_zero]
    · simp [squareTerm, hc]
  · simp [ht]

/-- **The squares of the cube anticommute**, for every oriented diagram. -/
theorem cubeDifferential_comp (r : ℤ) :
    D.cubeDifferential o R ω r ≫ D.cubeDifferential o R ω (r + 1) = 0 := by
  funext s u
  rw [Mat_.comp_apply]
  show ∑ t : D.StateLayer o (r + 1), D.edgeMap o R ω s.1 t.1 ≫ D.edgeMap o R ω t.1 u.1 = 0
  simp only [D.edgeMap_comp_edgeMap o R ω s.1 _ u.1]
  rw [Finset.sum_comm]
  have hstep : ∀ a : D.Crossing × D.Crossing, (∑ t : D.StateLayer o (r + 1),
      if t.1 = Function.update s.1 a.1 true then D.squareTerm o R ω s.1 u.1 a else 0) =
        D.squareTerm o R ω s.1 u.1 a := by
    intro a
    by_cases ha : s.1 a.1 = false
    · rw [Fintype.sum_eq_single (⟨Function.update s.1 a.1 true, by
          rw [D.stateHeight_update o s.1 a.1 ha, s.2]⟩ : D.StateLayer o (r + 1)), if_pos rfl]
      exact fun t ht => if_neg fun h => ht (Subtype.ext h)
    · have h0 : D.squareTerm o R ω s.1 u.1 a = 0 := if_neg fun h => ha h.1
      simp [h0]
  simp only [hstep]
  refine Finset.sum_involution (fun a _ => (a.2, a.1)) (fun a _ => ?_) (fun a _ h0 h => ?_)
    (fun a _ => Finset.mem_univ _) (fun a _ => rfl)
  · by_cases ha : s.1 a.1 = false ∧ s.1 a.2 = false ∧ a.1 ≠ a.2 ∧
        u.1 = Function.update (Function.update s.1 a.1 true) a.2 true
    · obtain ⟨h1, h2, hne, hu⟩ := ha
      rw [squareTerm, if_pos ⟨h1, h2, hne, hu⟩, squareTerm,
        if_pos ⟨h2, h1, hne.symm, hu.trans (Function.update_comm hne _ _ _)⟩, ← add_smul,
        D.pow_laterDisoriented_update o R s.1 a.2 a.1 h1,
        D.pow_laterDisoriented_update o R s.1 a.1 a.2 h2]
      convert zero_smul R _
      rcases lt_or_gt_of_ne hne with h | h <;> simp [h, not_lt.2 h.le] <;> ring
    · rw [squareTerm, if_neg ha, squareTerm, if_neg, add_zero]
      rintro ⟨h2, h1, hne, hu⟩
      exact ha ⟨h1, h2, hne.symm, hu.trans (Function.update_comm hne _ _ _)⟩
  · refine h0 (if_neg fun h' => h'.2.2.1 ?_)
    exact (congrArg Prod.fst h).symm

/-- The **disoriented Khovanov complex** of an oriented diagram, with the quantum shifts of its
summands: in height `r` the formal sum of the disoriented smoothings of the states whose
`B`-smoothings exceed the negative crossings by `r`, the summand of a state `s` shifted by
`q` to the power `stateShift s`, and the signed saddles as differential, whose squares anticommute.

See more: clark-morrison-walker-functoriality p.18 ; clark-morrison-walker-functoriality p.14 ; clark-morrison-walker-functoriality p.86
Convention: the formal powers of `q` of the objects are the second component, one integer for each summand, since morphisms do not depend on them; the degree of an entry adds the shift of its target and subtracts that of its source. -/
noncomputable def disorientedComplex :
    (C : CochainComplex (Mat_ (DisCob R ω)) ℤ) × ∀ r, (C.X r).ι → ℤ :=
  ⟨CochainComplex.of (D.cubeObj o R ω) (D.cubeDifferential o R ω) (D.cubeDifferential_comp o R ω),
    fun _ s => D.stateShift o s.1⟩

end Diagram.PD
