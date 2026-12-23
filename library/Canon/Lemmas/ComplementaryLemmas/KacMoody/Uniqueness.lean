import Canon.AlgebraicGeometry.Group.KacMoody.Basic
import Canon.Lemmas.ComplementaryLemmas.KacMoody.FunctionTensor

/-!
# Uniqueness of the integral Kac–Moody group

Two integral Kac–Moody groups of the same type are isomorphic, and the isomorphism is compatible
with the values of the regular functions.
-/

open ComplementaryLemmas.FunctionTensor CategoryTheory KacMoodyRootDatum TensorProduct

noncomputable section

universe u

namespace ComplementaryLemmas.IntegralKacMoody

variable {I X : Type u} [Finite I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X}

/-- The restriction of regular functions to a subset of the rational points. -/
def restrict (S : Set (D.MinimalKacMoodyGroup ℚ)) : regularFunctions D →+* S → ℚ :=
  RingHom.pi fun s ↦ (Pi.evalRingHom _ s.1).comp (regularFunctions D).subtype

/-- A homomorphism that is supported on `S` factors through the restrictions to `S`. -/
theorem exists_comp_eq {S : Set (D.MinimalKacMoodyGroup ℚ)} {R : Type*} [CommRing R]
    {χ : regularFunctions D →+* R}
    (h : ∀ f : regularFunctions D, (∀ g ∈ S, f.1 g = 0) → χ f = 0) :
    ∃ ψ : (restrict S).range →+* R, ψ.comp (restrict S).rangeRestrict = χ := by
  have hs := (restrict S).rangeRestrict_surjective
  refine ⟨(restrict S).rangeRestrict.liftOfSurjective hs ⟨χ, fun f hf ↦ ?_⟩,
    RingHom.liftOfRightInverse_comp _ _ _ _⟩
  exact h f fun g hg ↦ congrFun (congrArg Subtype.val hf) ⟨g, hg⟩

variable [DecidableEq I] (G : IntegralKacMoodyGroup.{u} D)

/-- The universal point of a Schubert piece. -/
theorem exists_value_eq (w : List I) :
    ∃ g : G.functor.obj (.of (restrict (schubertPiece D w)).range),
      G.value g = (restrict (schubertPiece D w)).rangeRestrict := by
  refine (G.mem_range_value _).2 ⟨w, fun f hf ↦ Subtype.ext (funext fun g ↦ hf g.1 g.2)⟩

variable {G} {S T : Set (D.MinimalKacMoodyGroup ℚ)}

/-- A point over the functions on `S`, as a point over functions of two variables. -/
def first (T : Set (D.MinimalKacMoodyGroup ℚ)) (x : G.functor.obj (.of (restrict S).range)) :
    G.functor.obj (.of ((restrict S).range ⊗[ℤ] (restrict T).range)) :=
  (G.functor.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).hom x

/-- A point over the functions on `T`, as a point over functions of two variables. -/
def second (S : Set (D.MinimalKacMoodyGroup ℚ)) (y : G.functor.obj (.of (restrict T).range)) :
    G.functor.obj (.of ((restrict S).range ⊗[ℤ] (restrict T).range)) :=
  (G.functor.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)).hom y

/-- The values of the product of two universal points at pairs of rational points. -/
theorem evalPair_value_mul
    {x : G.functor.obj (.of (restrict S).range)} {y : G.functor.obj (.of (restrict T).range)}
    (hx : G.value x = (restrict S).rangeRestrict) (hy : G.value y = (restrict T).rangeRestrict)
    (f : regularFunctions D) (s : S) (t : T) :
    evalPair _ _ s t (G.value (first T x * second S y) f) = f.1 (s * t) := by
  let ε : (restrict S).range ⊗[ℤ] (restrict T).range →+* ULift.{u} ℚ :=
    (ULift.ringEquiv.{0, u} (R := ℚ)).symm.toRingHom.comp (evalPair _ _ s t)
  have h1 : (G.functor.map (CommRingCat.ofHom ε)).hom (first T x) = G.ofMinimal s := by
    refine G.value_injective _ (RingHom.ext fun f ↦ ?_)
    rw [first, G.value_map, G.value_map, G.value_ofMinimal, hx]
    exact congrArg ULift.up ((evalPair_tmul s t _ _).trans (mul_one _))
  have h2 : (G.functor.map (CommRingCat.ofHom ε)).hom (second S y) = G.ofMinimal t := by
    refine G.value_injective _ (RingHom.ext fun f ↦ ?_)
    rw [second, G.value_map, G.value_map, G.value_ofMinimal, hy]
    exact congrArg ULift.up ((evalPair_tmul s t _ _).trans (one_mul _))
  have h3 := DFunLike.congr_fun
    (G.value_map (CommRingCat.ofHom ε) (first T x * second S y)) f
  rw [map_mul, h1, h2, ← map_mul, G.value_ofMinimal] at h3
  exact (congrArg ULift.down h3).symm

variable {G' : IntegralKacMoodyGroup.{u} D} {R : CommRingCat.{u}}

/-- Every pair of points comes from a pair of universal points. -/
theorem value_mul {x : G.functor.obj (.of (restrict S).range)}
    {y : G.functor.obj (.of (restrict T).range)} (hx : G.value x = (restrict S).rangeRestrict)
    (hy : G.value y = (restrict T).rangeRestrict) {g h : G.functor.obj R}
    {χ : (restrict S).range →+* R} {ψ : (restrict T).range →+* R}
    (hg : χ.comp (restrict S).rangeRestrict = G.value g)
    (hh : ψ.comp (restrict T).rangeRestrict = G.value h) :
    G.value (g * h) = (Algebra.TensorProduct.productMap χ.toIntAlgHom ψ.toIntAlgHom).toRingHom.comp
      (G.value (first T x * second S y)) := by
  let φ : (restrict S).range ⊗[ℤ] (restrict T).range →+* R :=
    (Algebra.TensorProduct.productMap χ.toIntAlgHom ψ.toIntAlgHom).toRingHom
  have h1 : (G.functor.map (CommRingCat.ofHom φ)).hom (first T x) = g := by
    refine G.value_injective _ (RingHom.ext fun f ↦ ?_)
    rw [first, G.value_map, G.value_map, hx, ← hg]
    exact (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (χ _ * ·) (map_one ψ)).trans (mul_one _))
  have h2 : (G.functor.map (CommRingCat.ofHom φ)).hom (second S y) = h := by
    refine G.value_injective _ (RingHom.ext fun f ↦ ?_)
    rw [second, G.value_map, G.value_map, hy, ← hh]
    exact (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (· * ψ _) (map_one χ)).trans (one_mul _))
  rw [← h1, ← h2, ← map_mul, G.value_map, CommRingCat.hom_ofHom]

/-- The values of the regular functions at a product depend only on their values at the factors. -/
theorem value_mul_eq {g h : G.functor.obj R} {g' h' : G'.functor.obj R}
    (hg : G'.value g' = G.value g) (hh : G'.value h' = G.value h) :
    G'.value (g' * h') = G.value (g * h) := by
  obtain ⟨v, hv⟩ := (G.mem_range_value _).1 ⟨g, rfl⟩
  obtain ⟨w, hw⟩ := (G.mem_range_value _).1 ⟨h, rfl⟩
  obtain ⟨χ, hχ⟩ := exists_comp_eq hv
  obtain ⟨ψ, hψ⟩ := exists_comp_eq hw
  obtain ⟨x, hx⟩ := exists_value_eq G v
  obtain ⟨y, hy⟩ := exists_value_eq G w
  obtain ⟨x', hx'⟩ := exists_value_eq G' v
  obtain ⟨y', hy'⟩ := exists_value_eq G' w
  rw [value_mul hx hy hχ hψ, value_mul hx' hy' (hχ.trans hg.symm) (hψ.trans hh.symm)]
  congr 1
  refine RingHom.ext fun f ↦ sub_eq_zero.1 (eq_zero_of_evalPair fun s t ↦ ?_)
  rw [map_sub, evalPair_value_mul hx hy, evalPair_value_mul hx' hy', sub_self]

variable (G G' R)

/-- The bijection between the points of two integral Kac–Moody groups of the same type. -/
def pointEquiv : G.functor.obj R ≃ G'.functor.obj R :=
  (Equiv.ofInjective _ (G.value_injective R)).trans ((Equiv.setCongr (Set.ext fun χ ↦
    (G.mem_range_value χ).trans (G'.mem_range_value χ).symm)).trans
      (Equiv.ofInjective _ (G'.value_injective R)).symm)

variable {R} in
theorem value_pointEquiv (g : G.functor.obj R) : G'.value (pointEquiv G G' R g) = G.value g :=
  Equiv.apply_ofInjective_symm (G'.value_injective R) _

/-- **Uniqueness.** Two integral Kac–Moody groups of the same type have isomorphic groups of points,
by an isomorphism that preserves the values of the regular functions. -/
def equiv : G.functor.obj R ≃* G'.functor.obj R :=
  MulEquiv.mk' (pointEquiv G G' R) fun g h ↦ G'.value_injective R <| by
    rw [value_pointEquiv, value_mul_eq (value_pointEquiv G G' g) (value_pointEquiv G G' h)]

variable {R} in
theorem value_equiv (g : G.functor.obj R) : G'.value (equiv G G' R g) = G.value g :=
  value_pointEquiv G G' g

/-- The isomorphism is natural. -/
theorem equiv_map {S : CommRingCat.{u}} (φ : R ⟶ S) (g : G.functor.obj R) :
    equiv G G' S ((G.functor.map φ).hom g) = (G'.functor.map φ).hom (equiv G G' R g) :=
  G'.value_injective S <| by
    rw [value_equiv, G.value_map, G'.value_map, value_equiv]

/-- The isomorphism carries the Borel subgroups to one another. -/
theorem equiv_mem_borel (g : G.functor.obj R) : equiv G G' R g ∈ G'.borel R ↔ g ∈ G.borel R := by
  rw [G'.mem_borel, G.mem_borel, value_equiv]

/-- The isomorphism carries the unipotent radicals to one another. -/
theorem equiv_mem_unipotentRadical (g : G.functor.obj R) :
    equiv G G' R g ∈ G'.unipotentRadical R ↔ g ∈ G.unipotentRadical R := by
  rw [G'.mem_unipotentRadical, G.mem_unipotentRadical, value_equiv]

end ComplementaryLemmas.IntegralKacMoody
