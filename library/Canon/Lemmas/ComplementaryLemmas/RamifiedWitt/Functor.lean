import Canon.Lemmas.ComplementaryLemmas.RamifiedWitt.Ring
import Canon.RingTheory.FormalGroup.FormalAModule.DieudonneManin
import Mathlib.Algebra.CharP.Invertible
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The functor of ramified Witt vectors

The ramified Witt vector functor exists over every discrete valuation ring with finite residue
field. In every such functor the product of `V w` and `x` is `V (w * f x)`, and the multiplicative
elements `(b, 0, 0, …)` multiply the coordinates; over algebras in which `π` is zero the Frobenius
raises the coordinates to the `q`-th power; over rings of characteristic `p` the coordinates add
termwise.
-/

universe u v

open CategoryTheory MvPolynomial IsLocalRing

namespace ComplementaryLemmas.RamifiedWitt

variable {A : Type u} [CommRing A] {π : A} {q : ℕ}

theorem ghostPolynomial_eq (n : ℕ) :
    RamifiedWittVector.ghostPolynomial π q n = ghost (C π) q X n := by
  simp only [RamifiedWittVector.ghostPolynomial, ghost, C_pow]

/-- The functor of ramified Witt vectors. -/
noncomputable def functor (h : IsBase π q) : RamifiedWittVectorFunctor.{u, v} A π q :=
  haveI := Fact.mk h
  { toFunctor :=
      { obj := fun B => CommAlgCat.of A (Vec π q B)
        map := fun f => CommAlgCat.ofHom (Vec.mapHom f.hom)
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    coord := fun _ => ⟨Vec.coeff, Vec.mk, fun _ => rfl, fun _ => rfl⟩
    coord_map := fun _ _ => rfl
    ghost := fun n _ => Vec.ghostHom n
    ghost_apply := fun n B x => by
      rw [ghostPolynomial_eq]
      refine Eq.trans ?_ (Vec.aeval_ghost X x.coeff n).symm
      simp only [aeval_X]
      rfl
    frobenius :=
      { app := fun _ => CommAlgCat.ofHom Vec.frobeniusHom
        naturality := fun _ _ f => CommAlgCat.hom_ext (AlgHom.ext fun x =>
          (Vec.map_frobenius f.hom x).symm) }
    ghost_frobenius := fun n _ x => Vec.ghost_frobenius h x n }

/-- Discrete valuation rings with finite residue field satisfy the conditions. -/
theorem isBase_of_irreducible [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)]
    (hπ : Irreducible π) : IsBase π (Nat.card (ResidueField A)) := by
  have h1 (a : A) (ha : residue A a = 0) : π ∣ a := by
    rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at ha
    exact ha
  cases nonempty_fintype (ResidueField A)
  refine ⟨fun a ha => (mul_eq_zero.1 ha).resolve_left hπ.ne_zero, ?_, fun a => h1 _ ?_⟩
  · obtain ⟨p, hc, n, hp, hn⟩ := FiniteField.card' (ResidueField A)
    refine ⟨p, n - 1, hp, ?_, h1 _ (by rw [map_natCast, CharP.cast_eq_zero])⟩
    rw [Nat.card_eq_fintype_card, hn, Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.2)]
  · rw [map_sub, map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

/-- The ramified Witt vector functor over a discrete valuation ring with finite residue field. -/
theorem nonempty_ramifiedWittVectorFunctor [IsDomain A] [IsDiscreteValuationRing A]
    [Finite (ResidueField A)] (hπ : Irreducible π) (hq : Nat.card (ResidueField A) = q) :
    Nonempty (RamifiedWittVectorFunctor.{u, v} A π q) :=
  hq ▸ ⟨functor (isBase_of_irreducible hπ)⟩

section Rules

variable (W : RamifiedWittVectorFunctor.{u, u} A π q)

theorem ghost_eq (n : ℕ) (B : CommAlgCat.{u} A) (x : W.toFunctor.obj B) :
    W.ghost n B x = ghost (algebraMap A B π) q (W.coord B x) n := by
  rw [W.ghost_apply, ghostPolynomial_eq]
  refine (Vec.aeval_ghost X (W.coord B x) n).trans ?_
  simp only [aeval_X]
  rfl

/-- Over a ring of polynomials the elements are determined by their ghost components. -/
theorem ext_ghost (h : IsBase π q) {σ : Type u}
    {x y : W.toFunctor.obj (CommAlgCat.of A (MvPolynomial σ A))}
    (e : ∀ n, W.ghost n _ x = W.ghost n _ y) : x = y :=
  (W.coord _).injective (ghost_injective h.eq_zero_of_C_mul (funext fun n =>
    (ghost_eq W n _ x).symm.trans ((e n).trans (ghost_eq W n _ y))))

/-- The homomorphism from the ring of polynomials in the elements of an algebra. -/
noncomputable def evalHom (B : CommAlgCat.{u} A) : CommAlgCat.of A (MvPolynomial B A) ⟶ B :=
  CommAlgCat.ofHom (aeval id)

/-- Every element comes from a ring of polynomials. -/
theorem exists_map_eq (B : CommAlgCat.{u} A) (x : W.toFunctor.obj B) :
    ∃ y, (W.toFunctor.map (evalHom B)).hom y = x := by
  refine ⟨(W.coord _).symm fun n => X (W.coord B x n), (W.coord B).injective ?_⟩
  rw [W.coord_map, Equiv.apply_symm_apply]
  exact funext fun n => aeval_X id (W.coord B x n)

theorem map_verschiebung {B B' : CommAlgCat.{u} A} (f : B ⟶ B') (x : W.toFunctor.obj B) :
    (W.toFunctor.map f).hom (W.verschiebung B x) =
      W.verschiebung B' ((W.toFunctor.map f).hom x) := by
  refine (W.coord B').injective (funext fun k => ?_)
  rw [W.coord_map, RamifiedWittVectorFunctor.verschiebung, RamifiedWittVectorFunctor.verschiebung,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Function.comp_apply, W.coord_map]
  split_ifs
  · exact map_zero f.hom
  · rfl

theorem ghost_zero_verschiebung (B : CommAlgCat.{u} A) (x : W.toFunctor.obj B) :
    W.ghost 0 B (W.verschiebung B x) = 0 := by
  rw [ghost_eq, ghost_eq_add]
  simp [RamifiedWittVectorFunctor.verschiebung]

theorem ghost_succ_verschiebung (h : IsBase π q) (B : CommAlgCat.{u} A) (x : W.toFunctor.obj B)
    (n : ℕ) : W.ghost (n + 1) B (W.verschiebung B x) = algebraMap A B π * W.ghost n B x := by
  rw [ghost_eq, ghost_eq, ghost, ghost, Finset.sum_range_succ', Finset.mul_sum]
  simp only [RamifiedWittVectorFunctor.verschiebung, Equiv.apply_symm_apply, ↓reduceIte,
    Nat.add_one_ne_zero, Nat.add_sub_cancel, Nat.add_sub_add_right,
    zero_pow (pow_ne_zero _ h.ne_zero), mul_zero, add_zero, pow_succ', mul_assoc]

theorem map_frobenius {B B' : CommAlgCat.{u} A} (f : B ⟶ B') (x : W.toFunctor.obj B) :
    (W.toFunctor.map f).hom ((W.frobenius.app B).hom x) =
      (W.frobenius.app B').hom ((W.toFunctor.map f).hom x) :=
  (congrArg (fun g => g.hom x) (W.frobenius.naturality f)).symm

/-- `V w · x = V (w · f x)`. -/
theorem verschiebung_mul (h : IsBase π q) (B : CommAlgCat.{u} A) (w x : W.toFunctor.obj B) :
    W.verschiebung B w * x = W.verschiebung B (w * (W.frobenius.app B).hom x) := by
  obtain ⟨w, rfl⟩ := exists_map_eq W B w
  obtain ⟨x, rfl⟩ := exists_map_eq W B x
  rw [← map_frobenius, ← map_mul, ← map_verschiebung, ← map_verschiebung, ← map_mul]
  refine congrArg _ (ext_ghost W h fun n => ?_)
  cases n with
  | zero => rw [map_mul, ghost_zero_verschiebung, ghost_zero_verschiebung, zero_mul]
  | succ n => rw [map_mul, ghost_succ_verschiebung W h, ghost_succ_verschiebung W h, map_mul,
      W.ghost_frobenius, mul_assoc]

theorem ghost_coord_symm (n : ℕ) (B : CommAlgCat.{u} A) (c : ℕ → B) :
    W.ghost n B ((W.coord B).symm c) = ghost (algebraMap A B π) q c n := by
  rw [ghost_eq, Equiv.apply_symm_apply]

theorem map_coord_symm {B B' : CommAlgCat.{u} A} (f : B ⟶ B') (c : ℕ → B) :
    (W.toFunctor.map f).hom ((W.coord B).symm c) = (W.coord B').symm (f.hom ∘ c) := by
  rw [Equiv.eq_symm_apply, W.coord_map, Equiv.apply_symm_apply]

/-- The element with coordinates `(b, 0, 0, …)` multiplies the `i`-th coordinate by `b ^ q ^ i`. -/
theorem coord_teichmuller_mul (h : IsBase π q) (B : CommAlgCat.{u} A) (b : B)
    (x : W.toFunctor.obj B) (i : ℕ) :
    W.coord B ((W.coord B).symm (fun k => if k = 0 then b else 0) * x) i =
      b ^ q ^ i * W.coord B x i := by
  obtain ⟨x, rfl⟩ := exists_map_eq W B x
  have h1 : (W.coord _).symm (fun k => if k = 0 then X b else 0) * x =
      (W.coord _).symm fun i => X b ^ q ^ i * W.coord _ x i := by
    refine ext_ghost W h fun n => ?_
    rw [map_mul, ghost_coord_symm, ghost_coord_symm, ghost_eq, ghost_ite h.ne_zero, ghost_pow_mul]
  have h2 := congrArg (fun y => W.coord B ((W.toFunctor.map (evalHom B)).hom y) i) h1
  simp only [map_mul, map_coord_symm, Equiv.apply_symm_apply] at h2
  have h3 : (evalHom B).hom (X b) = b := aeval_X id b
  have h4 : (evalHom B).hom ∘ (fun k : ℕ => if k = 0 then X b else 0) =
      fun k => if k = 0 then b else 0 := by
    funext k
    rw [Function.comp_apply, apply_ite (evalHom B).hom, h3, map_zero]
  rw [h4, Function.comp_apply, map_mul (evalHom B).hom, map_pow (evalHom B).hom, h3] at h2
  rw [h2, W.coord_map, Function.comp_apply]

/-- If `π` is zero in the algebra, the Frobenius raises the coordinates to the `q`-th power. -/
theorem coord_frobenius (h : IsBase π q) (B : CommAlgCat.{u} A) (hB : algebraMap A B π = 0)
    (x : W.toFunctor.obj B) (i : ℕ) :
    W.coord B ((W.frobenius.app B).hom x) i = W.coord B x i ^ q := by
  obtain ⟨x, rfl⟩ := exists_map_eq W B x
  have h1 := dvd_sub_pow_of_ghost h.eq_zero_of_C_mul h.C_dvd_natCast
    (c := W.coord _ x) (d := W.coord _ ((W.frobenius.app _).hom x)) (fun n => by
      have h2 := W.ghost_frobenius n _ x
      rwa [ghost_eq, ghost_eq] at h2) i
  have h3 := map_dvd (evalHom B).hom h1
  have h4 : (evalHom B).hom (C π) = 0 := (aeval_C _ π).trans hB
  rw [h4, zero_dvd_iff, map_sub, map_pow, sub_eq_zero] at h3
  rw [← map_frobenius, W.coord_map, W.coord_map, Function.comp_apply, Function.comp_apply, h3]

/-- If the base has characteristic `p` and `π` is not a unit, the coordinates add termwise. -/
theorem coord_add (h : IsBase π q) (hπ : ¬IsUnit π) (p : ℕ) [Fact p.Prime] [CharP A p]
    (B : CommAlgCat.{u} A) (x y : W.toFunctor.obj B) :
    W.coord B (x + y) = W.coord B x + W.coord B y := by
  obtain ⟨x, rfl⟩ := exists_map_eq W B x
  obtain ⟨y, rfl⟩ := exists_map_eq W B y
  obtain ⟨l, f, hl, rfl, hd⟩ := h.exists_prime
  have h1 : l = p := by
    by_contra h1
    refine hπ (isUnit_of_dvd_unit hd ?_)
    rw [CharP.isUnit_natCast_iff (Fact.out : p.Prime), Nat.prime_dvd_prime_iff_eq Fact.out hl]
    exact Ne.symm h1
  subst h1
  have h2 : x + y = (W.coord _).symm (W.coord _ x + W.coord _ y) := by
    refine ext_ghost W h fun n => ?_
    rw [map_add, ghost_coord_symm, ghost_add (fun a b => add_pow_char_pow a b l (f + 1)), ghost_eq,
      ghost_eq]
  rw [← map_add, h2, map_coord_symm, Equiv.apply_symm_apply, W.coord_map, W.coord_map]
  exact funext fun i => map_add (evalHom B).hom _ _

end Rules

end ComplementaryLemmas.RamifiedWitt
