import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Operators

/-!
# Base change of the generators

A homomorphism of rings carries the root groups, the torus and the elements
`x_i(u) x_{-i}(-1/u) x_i(u)` over one ring to those over the other.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice

section Moves

variable {R R' B Y : Type*} [CommRing R] [CommRing R'] {wt : B → Y} {r : Y → Y → Prop}
  {φ : Module.End R (B →₀ R)}

/-- Base change keeps the weights. -/
lemma Moves.mapEnd (h : Moves wt r φ) (f : R →+* R') : Moves wt r (mapEnd f φ) :=
  fun b b' hb ↦ h b b' fun h' ↦ hb ((mapEnd_apply f φ b b').trans (by rw [h', map_zero]))

/-- Injective base change reflects the weights. -/
lemma Moves.of_mapEnd {f : R →+* R'} (hf : Function.Injective f)
    (h : Moves wt r (KacMoodyGroup.mapEnd f φ)) : Moves wt r φ :=
  fun b b' hb ↦ h b b' fun h' ↦ hb (hf (by rw [map_zero, ← h', mapEnd_apply]))

/-- Base change of automorphisms. -/
def mapUnits (f : R →+* R') : (Module.End R (B →₀ R))ˣ →* (Module.End R' (B →₀ R'))ˣ :=
  Units.map (KacMoodyGroup.mapEnd f).toMonoidHom

/-- The difference of a base change and the identity. -/
lemma mapUnits_sub_one (f : R →+* R') (u : (Module.End R (B →₀ R))ˣ) :
    (mapUnits f u : Module.End R' (B →₀ R')) - 1 =
      KacMoodyGroup.mapEnd f ((u : Module.End R (B →₀ R)) - 1) := by
  have h := map_sub (KacMoodyGroup.mapEnd f) (u : Module.End R (B →₀ R)) 1
  rw [map_one] at h
  exact h.symm

variable [IsTrans Y r] {u : (Module.End R (B →₀ R))ˣ}

/-- Base change of unipotent automorphisms. -/
lemma mapUnits_mem_unipotentGroup (f : R →+* R') (h : u ∈ unipotentGroup R wt r) :
    mapUnits f u ∈ unipotentGroup R' wt r := by
  refine ⟨(congrArg (Moves wt r) (mapUnits_sub_one f u)).mpr (h.1.mapEnd f), ?_⟩
  rw [← map_inv]
  exact (congrArg (Moves wt r) (mapUnits_sub_one f u⁻¹)).mpr (h.2.mapEnd f)

/-- Automorphisms that are unipotent over a larger ring are unipotent. -/
lemma mem_unipotentGroup_of_mapUnits {f : R →+* R'} (hf : Function.Injective f)
    (h : mapUnits f u ∈ unipotentGroup R' wt r) : u ∈ unipotentGroup R wt r := by
  refine ⟨.of_mapEnd hf ((congrArg (Moves wt r) (mapUnits_sub_one f u)).mp h.1),
    .of_mapEnd hf ((congrArg (Moves wt r) (mapUnits_sub_one f u⁻¹)).mp ?_)⟩
  rw [map_inv]
  exact h.2

end Moves

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : KacMoodyRootDatum I X} {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')

/-- Base change of integral operators. -/
lemma mapEnd_baseChange {B : Type*} (φ : (B →₀ ℤ) →ₗ[ℤ] B →₀ ℤ) :
    mapEnd f (baseChange R φ) = baseChange R' φ :=
  lhom_ext' fun b ↦ LinearMap.ext_ring (Finsupp.ext fun b' ↦ by
    refine (mapEnd_apply f _ b b').trans ?_
    rw [baseChange_single, ofInt_apply, LinearMap.comp_apply, lsingle_apply, baseChange_single,
      ofInt_apply, map_intCast])

/-- Base change of the divided powers of the Chevalley generators. -/
lemma mapEnd_chevalley (s : ℤˣ) (i : I) (n : ℕ) :
    mapEnd f ((chevalley D R s i).op n) = (chevalley D R' s i).op n :=
  (mapEnd_sigmaEnd f _).trans (congrArg sigmaEnd (funext fun _ ↦ mapEnd_baseChange f _))

/-- The matrix entries of the divided powers are integers. -/
lemma chevalley_apply (s : ℤˣ) (i : I) (n : ℕ) (p q : Vectors D) :
    (chevalley D R s i).op n (single p 1) q = (chevalley D ℤ s i).op n (single p 1) q := by
  rw [← mapEnd_chevalley (Int.castRingHom R), mapEnd_apply, eq_intCast]

/-- Base change of the root groups. -/
lemma mapUnits_rootElt (s : ℤˣ) (i : I) (a : R) :
    mapUnits f (rootElt D R s i (.ofAdd a)) = rootElt D R' s i (.ofAdd (f a)) := by
  refine Units.ext (lhom_ext' fun p ↦ LinearMap.ext_ring (Finsupp.ext fun p' ↦ ?_))
  refine (mapEnd_apply f _ p p').trans ?_
  obtain ⟨N, hN⟩ := (chevalley D R s i).finite (single p 1)
  obtain ⟨N', hN'⟩ := (chevalley D R' s i).finite (single p 1)
  have h1 := (chevalley D R s i).expUnits_apply a (N := max N N') fun n hn ↦
    hN n (le_of_max_le_left hn)
  have h2 := (chevalley D R' s i).expUnits_apply (f a) (N := max N N') fun n hn ↦
    hN' n (le_of_max_le_right hn)
  refine (congrArg f (DFunLike.congr_fun h1 p')).trans (Eq.trans ?_ (DFunLike.congr_fun h2 p').symm)
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_pow,
    ← mapEnd_chevalley f, mapEnd_apply]

/-- Base change of the elements `x_i(1) x_{-i}(-1) x_i(1)`. -/
lemma mapUnits_weylElt (i : I) : mapUnits f (weylElt D i (1 : Rˣ)) = weylElt D i (1 : R'ˣ) := by
  simp only [weylElt, map_mul, mapUnits_rootElt, inv_one, Units.val_one, map_neg, map_one]

end ComplementaryLemmas.KacMoodyGroup
