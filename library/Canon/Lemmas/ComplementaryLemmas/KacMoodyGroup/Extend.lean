import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.TitsSystem

/-!
# A root datum with one more character

Every Kac–Moody root datum `D` extends to a root datum with one more character, of which all simple
coroots take the value `1`. The integrable lattices over `D` are integrable lattices over the
extended root datum, and the elements of the minimal Kac–Moody group of `D` lift to that of the
extended root datum.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice KacMoodyRootDatum

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (D : KacMoodyRootDatum I X)

/-- The root datum with one more character, of which all simple coroots take the value `1`. -/
def extend : KacMoodyRootDatum I (X × ℤ) where
  cartan := D.cartan
  root i := (D.root i, 0)
  coroot i := (D.coroot i).coprod LinearMap.id
  coroot_root i j := by
    rw [LinearMap.coprod_apply, map_zero, add_zero, D.coroot_root]
  cartan_isGeneralizedCartan := D.cartan_isGeneralizedCartan

variable {D}

/-- An integrable lattice as an integrable lattice over the extended root datum. -/
def extendLattice (M : IntegrableLattice D) : IntegrableLattice (extend D) where
  basis := M.basis
  weight b := (M.weight b, 0)
  degree := M.degree
  divPow := M.divPow
  divPow_zero := M.divPow_zero
  divPow_comp := M.divPow_comp
  weight_of_ne_zero s i n b b' h := Prod.ext (M.weight_of_ne_zero s i n b b' h) (by simp [extend])
  degree_of_ne_zero := M.degree_of_ne_zero
  bracket_self i b := by
    rw [M.bracket_self]
    exact congrArg (· • single b (1 : ℤ)) (add_zero _).symm
  bracket_of_ne := M.bracket_of_ne
  serre := M.serre
  exists_divPow_eq_zero := M.exists_divPow_eq_zero

variable {k : Type*} [Field k]

/-- An element of the group of the extended root datum and an element of the group of the root datum
that act in the same way on all integrable lattices. -/
def Lifts (g' : (extend D).MinimalKacMoodyGroup k) (g : D.MinimalKacMoodyGroup k) : Prop :=
  ∀ M : IntegrableLattice D, MinimalKacMoody.rep k (extendLattice M) g' = MinimalKacMoody.rep k M g

namespace Lifts

variable {g' h' : (extend D).MinimalKacMoodyGroup k} {g h : D.MinimalKacMoodyGroup k}

lemma one : Lifts (1 : (extend D).MinimalKacMoodyGroup k) 1 := fun M ↦ by
  rw [map_one, map_one]
  rfl

lemma mul (hg : Lifts g' g) (hh : Lifts h' h) : Lifts (g' * h') (g * h) := fun M ↦ by
  rw [map_mul, map_mul, hg, hh]
  rfl

lemma inv (hg : Lifts g' g) : Lifts g'⁻¹ g⁻¹ := fun M ↦ by
  let φ : (extend D).MinimalKacMoodyGroup k →* Module.End k (M.basis →₀ k) :=
    MinimalKacMoody.rep k (extendLattice M)
  have h0 : φ g' = MinimalKacMoody.rep k M g := hg M
  have h1 : φ g'⁻¹ * MinimalKacMoody.rep k M g = 1 := by
    rw [← h0, ← map_mul, inv_mul_cancel, map_one]
  have h2 : MinimalKacMoody.rep k M g * MinimalKacMoody.rep k M g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  exact left_inv_eq_right_inv h1 h2

variable (D) in
lemma rootHom (s : ℤˣ) (i : I) (a : Multiplicative k) :
    Lifts (MinimalKacMoody.rootHom (extend D) k s i a) (MinimalKacMoody.rootHom D k s i a) :=
  fun M ↦ by
    rw [MinimalKacMoody.rep_rootHom, MinimalKacMoody.rep_rootHom]
    rfl

lemma torus (t : Multiplicative (X × ℤ) →* kˣ) :
    Lifts (MinimalKacMoody.torus (extend D) k t) (MinimalKacMoody.torus D k
      (t.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.inl X ℤ)))) := fun M ↦ by
  rw [MinimalKacMoody.rep_torus, MinimalKacMoody.rep_torus]
  rfl

variable (D) in
lemma weylLift (w : List I) :
    Lifts (MinimalKacMoody.weylLift (extend D) k w) (MinimalKacMoody.weylLift D k w) := by
  induction w with
  | nil => exact one
  | cons i w ih =>
    rw [MinimalKacMoody.weylLift, MinimalKacMoody.weylLift, List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons]
    exact (((rootHom D _ _ _).mul (rootHom D _ _ _)).mul (rootHom D _ _ _)).mul ih

end Lifts

/-- If generators of a subgroup lift to elements of another subgroup, then so do all elements. -/
lemma exists_lifts_of_closure {S : Set (D.MinimalKacMoodyGroup k)}
    {K : Subgroup ((extend D).MinimalKacMoodyGroup k)} (h : ∀ g ∈ S, ∃ g' ∈ K, Lifts g' g)
    {g : D.MinimalKacMoodyGroup k} (hg : g ∈ Subgroup.closure S) : ∃ g' ∈ K, Lifts g' g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => exact ⟨1, one_mem K, .one⟩
  | mul g h _ _ hg hh =>
    obtain ⟨g', hg', hl⟩ := hg
    obtain ⟨h', hh', hl'⟩ := hh
    exact ⟨g' * h', mul_mem hg' hh', hl.mul hl'⟩
  | inv g _ hg =>
    obtain ⟨g', hg', hl⟩ := hg
    exact ⟨g'⁻¹, inv_mem hg', hl.inv⟩

/-- If two subgroups lift to a subgroup, then so does the subgroup that they generate. -/
lemma exists_lifts_of_sup {H H' : Subgroup (D.MinimalKacMoodyGroup k)}
    {K : Subgroup ((extend D).MinimalKacMoodyGroup k)} (h : ∀ g ∈ H, ∃ g' ∈ K, Lifts g' g)
    (h' : ∀ g ∈ H', ∃ g' ∈ K, Lifts g' g) {g : D.MinimalKacMoodyGroup k} (hg : g ∈ H ⊔ H') :
    ∃ g' ∈ K, Lifts g' g := by
  rw [← Subgroup.closure_eq H, ← Subgroup.closure_eq H', ← Subgroup.closure_union] at hg
  exact exists_lifts_of_closure (fun g hg ↦ hg.elim (h g) (h' g)) hg

variable [DecidableEq I]

/-- The elements of the Borel subgroup lift to the Borel subgroup. -/
lemma exists_lifts_borel {g : D.MinimalKacMoodyGroup k} (hg : g ∈ MinimalKacMoody.borel D k) :
    ∃ g' ∈ MinimalKacMoody.borel (extend D) k, Lifts g' g := by
  refine exists_lifts_of_sup ?_ (fun g hg ↦ exists_lifts_of_closure ?_ hg) hg
  · rintro _ ⟨t, rfl⟩
    refine ⟨_, Subgroup.mem_sup_left ⟨t.comp (AddMonoidHom.toMultiplicative
      (AddMonoidHom.fst X ℤ)), rfl⟩, Lifts.torus _⟩
  · rintro _ ⟨w, i, a, hw, rfl⟩
    exact ⟨_, Subgroup.mem_sup_right (Subgroup.subset_closure ⟨w, i, a, hw, rfl⟩),
      ((Lifts.weylLift D w).mul (Lifts.rootHom D _ _ _)).mul (Lifts.weylLift D w).inv⟩

open IntegralKacMoody in
/-- The elements of a Schubert piece lift to the Schubert piece. -/
lemma exists_lifts_schubertPiece {w : List I} {g : D.MinimalKacMoodyGroup ℚ}
    (hg : g ∈ schubertPiece D w) : ∃ g' ∈ schubertPiece (extend D) w, Lifts g' g := by
  induction w generalizing g with
  | nil => exact exists_lifts_borel hg
  | cons i w ih =>
    obtain ⟨p, hp, h, hh, rfl⟩ := hg
    obtain ⟨h', hh', hl⟩ := ih hh
    obtain ⟨p', hp', hl'⟩ := exists_lifts_of_sup (K := MinimalKacMoody.borel (extend D) ℚ ⊔
        (MinimalKacMoody.rootHom (extend D) ℚ (-1) i).range)
      (fun g hg ↦ (exists_lifts_borel hg).imp fun _ h ↦ ⟨Subgroup.mem_sup_left h.1, h.2⟩)
      (by rintro _ ⟨a, rfl⟩; exact ⟨_, Subgroup.mem_sup_right ⟨a, rfl⟩, Lifts.rootHom D _ _ _⟩) hp
    exact ⟨p' * h', ⟨p', hp', h', hh', rfl⟩, hl'.mul hl⟩

end ComplementaryLemmas.KacMoodyGroup
