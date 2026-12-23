/-
The Artin–Schreier cover and the Frobenius classes on the affine line.
-/
import Canon.AlgebraicGeometry.EtaleCohomology.ArtinSchreier
import Canon.Lemmas.ComplementaryLemmas.FibrePaths.Frobenius
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Frobenius classes and the Artin–Schreier cover

Let `A` be a ring of characteristic `p` and `a` an element of it.  The cover `y ^ p - y = a` of
`Spec A` is finite étale, and its fibre at a geometric point is the set of solutions there.  The
Frobenius element at a point with values in a finite field acts trivially on the fibre if `a`
vanishes at the point.  If the field has `p` elements and `a` does not vanish, it has no fixed
point.  So on the affine line over `F_p` the Frobenius classes at the points `0` and `1`, both of
degree one, are different.

## Main results

All names are in `ComplementaryLemmas.FibrePaths`.

* `artinSchreierCover`: the cover.
* `frobeniusClass_ne`: the Frobenius classes at two points differ if `a` vanishes at one of them.
* `frobeniusClass_zero_ne_one`: the example on the affine line.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Polynomial

universe u

noncomputable section

namespace ComplementaryLemmas.FibrePaths

/-- Adjoining the root of a monic polynomial whose derivative is invertible modulo it is étale. -/
theorem etale_adjoinRoot {A : Type u} [CommRing A] {f a b : A[X]} (hf : f.Monic)
    (h : derivative f * a + f * b = 1) : Algebra.Etale A (AdjoinRoot f) := by
  let P : StandardEtalePair A := ⟨f, hf, 1, a, b, 1, by rw [h, one_pow]⟩
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
    rw [show P.g = 1 from rfl, map_one]
    exact isUnit_one
  exact .of_equiv (P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit (AdjoinRoot f) (Localization.Away (AdjoinRoot.mk P.f P.g)) _
      hu).restrictScalars A).symm)

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] (a : A)

/-- The lower terms of the polynomial `y ^ p - y - a`. -/
theorem degree_X_add_C_lt : (X + C a : A[X]).degree < (p : WithBot ℕ) :=
  (degree_add_le _ _).trans_lt (max_lt
    (degree_X_le.trans_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    (degree_C_le.trans_lt (by exact_mod_cast (Fact.out : p.Prime).pos)))

/-- The polynomial `y ^ p - y - a` is monic. -/
theorem monic_artinSchreier : (artinSchreier p a).Monic := by
  rw [artinSchreier, sub_sub]
  exact monic_X_pow_sub (degree_X_add_C_lt p a)

/-- The equation `y ^ p - y = a` has a solution in an algebraically closed field. -/
theorem exists_pow_sub_eq {K : Type*} [Field K] [IsAlgClosed K] (c : K) : ∃ r, r ^ p - r = c := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ p - (X + C c)) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_X_add_C_lt p c),
      degree_X_pow]
    exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨r, ?_⟩
  simpa [sub_eq_zero, sub_eq_iff_eq_add'] using hr

variable [CharP A p]

/-- The Artin–Schreier cover is étale. -/
theorem etale_coverRing : Algebra.Etale A (ArtinSchreier.CoverRing p a) :=
  etale_adjoinRoot (a := -1) (b := 0) (monic_artinSchreier p a) (by
    simp [artinSchreier, derivative_X_pow])

/-- The Artin–Schreier cover `y ^ p - y = a`, as a finite étale cover. -/
def artinSchreierCover : (Spec (.of A)).FiniteEtale :=
  MorphismProperty.Over.mk ⊤ (ArtinSchreier.cover p a) (by
    have := (monic_artinSchreier p a).finite_adjoinRoot
    have := etale_coverRing p a
    have : IsFinite (ArtinSchreier.cover p a) := by
      rw [ArtinSchreier.cover, IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.mpr inferInstance
    have : Etale (ArtinSchreier.cover p a) := by
      rw [ArtinSchreier.cover, HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.mpr inferInstance
    exact ⟨inferInstance, inferInstance⟩)

variable {p a} {x : (Spec (.of A)).GeometricPoint}

/-- The value of functions at a geometric point. -/
def valueAt (x : (Spec (.of A)).GeometricPoint) : A →+* x.field := (Spec.preimage x.hom).hom

/-- The functions on the Artin–Schreier cover at a point of the fibre. -/
def coverEval (t : Fib x (artinSchreierCover p a)) : ArtinSchreier.CoverRing p a →+* x.field :=
  (Spec.preimage (toHom t)).hom

/-- The evaluation on spectra. -/
theorem SpecMap_coverEval (t : Fib x (artinSchreierCover p a)) :
    Spec.map (CommRingCat.ofHom (coverEval t)) = toHom t :=
  Spec.map_preimage _

/-- Functions on the base have their values at the geometric point. -/
theorem coverEval_algebraMap (t : Fib x (artinSchreierCover p a)) (b : A) :
    coverEval t (algebraMap A _ b) = valueAt x b := by
  have h : CommRingCat.ofHom (algebraMap A (ArtinSchreier.CoverRing p a)) ≫
      CommRingCat.ofHom (coverEval t) = Spec.preimage x.hom := Spec.map_injective (by
    rw [Spec.map_comp, SpecMap_coverEval, Spec.map_preimage]
    exact toHom_proj t)
  exact congr($h b)

/-- The root `y` of `y ^ p - y = a` given by a point of the fibre. -/
def coverRoot (t : Fib x (artinSchreierCover p a)) : x.field := coverEval t (AdjoinRoot.root _)

/-- The root solves the equation. -/
theorem coverRoot_pow_sub (t : Fib x (artinSchreierCover p a)) :
    coverRoot t ^ p - coverRoot t = valueAt x a := by
  have h := AdjoinRoot.eval₂_root (artinSchreier p a)
  rw [show artinSchreier p a = X ^ p - X - C a from rfl, eval₂_sub, eval₂_sub, eval₂_X_pow,
    eval₂_X, eval₂_C, sub_eq_zero] at h
  rw [coverRoot, ← map_pow, ← map_sub]
  exact (congrArg (coverEval t) h).trans (coverEval_algebraMap t a)

/-- A point of the fibre is determined by its root. -/
theorem coverRoot_injective :
    Function.Injective (coverRoot : Fib x (artinSchreierCover p a) → _) := by
  intro s t h
  apply toHom_injective
  have e : coverEval s = coverEval t := AdjoinRoot.ringHom_ext
    (RingHom.ext fun b ↦ (coverEval_algebraMap s b).trans (coverEval_algebraMap t b).symm) h
  rw [← SpecMap_coverEval, ← SpecMap_coverEval, e]

/-- Every solution of the equation is the root of a point of the fibre. -/
theorem exists_coverRoot_eq (y : x.field) (hy : y ^ p - y = valueAt x a) :
    ∃ t : Fib x (artinSchreierCover p a), coverRoot t = y := by
  have h : eval₂ (valueAt x) y (artinSchreier p a) = 0 := by simp [artinSchreier, hy]
  let φ : ArtinSchreier.CoverRing p a →+* x.field := AdjoinRoot.lift (valueAt x) y h
  refine ⟨ofHom (Spec.map (CommRingCat.ofHom φ)) ?_, ?_⟩
  · change _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_comp_of]
    simp [valueAt]
  · change (Spec.preimage (Spec.map (CommRingCat.ofHom φ))).hom _ = y
    rw [Spec.preimage_map]
    exact AdjoinRoot.lift_root h

section Frobenius

variable {k : Type u} [Field k] [Fintype k] {y : Spec (.of k) ⟶ Spec (.of A)}

/-- The Frobenius element at a point with values in a finite field `k` acts on the roots by the
inverse of `y ↦ y ^ #k`. -/
theorem coverRoot_act_frobeniusElement (t : Fib ⟨AlgebraicClosure k, Spec.map (CommRingCat.ofHom
    (algebraMap k (AlgebraicClosure k))) ≫ y⟩ (artinSchreierCover p a)) :
    coverRoot (act (frobeniusElement y) t) ^ Fintype.card k = coverRoot t := by
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  have h : CommRingCat.ofHom (coverEval (act (frobeniusElement y) t)) =
      CommRingCat.ofHom ((F⁻¹).toRingEquiv.toRingHom.comp (coverEval t)) := Spec.map_injective (by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, SpecMap_coverEval, SpecMap_coverEval]
    rfl)
  have h' : coverRoot (act (frobeniusElement y) t) = F⁻¹ (coverRoot t) := congr($h _)
  rw [h']
  exact F.apply_symm_apply (coverRoot t)

/-- The value of a function at the geometric point over a point with values in a field. -/
theorem valueAt_eq {k : Type u} [Field k] (y : Spec (.of k) ⟶ Spec (.of A)) (b : A) :
    valueAt ⟨AlgebraicClosure k, Spec.map (CommRingCat.ofHom
      (algebraMap k (AlgebraicClosure k))) ≫ y⟩ b =
        algebraMap k (AlgebraicClosure k) ((Spec.preimage y).hom b) := by
  have h : Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ y) =
      Spec.preimage y ≫ CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)) :=
    Spec.map_injective (by simp)
  exact congr($h b)

/-- Where `a` vanishes the Frobenius element acts trivially on the fibre of `y ^ p - y = a`. -/
theorem act_frobeniusElement_eq (t : Fib ⟨AlgebraicClosure k, Spec.map (CommRingCat.ofHom
    (algebraMap k (AlgebraicClosure k))) ≫ y⟩ (artinSchreierCover p a))
    (ha : (Spec.preimage y).hom a = 0) : act (frobeniusElement y) t = t := by
  refine coverRoot_injective ((?_ : _ = _).trans (coverRoot_act_frobeniusElement t))
  have h := coverRoot_pow_sub (act (frobeniusElement y) t)
  rw [valueAt_eq, ha, map_zero, sub_eq_zero] at h
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Spec.preimage y).hom, CharP.cast_eq_zero, map_zero])
  obtain ⟨n, -, hn⟩ := FiniteField.card k p
  rw [hn]
  induction (n : ℕ) with
  | zero => rw [pow_zero, pow_one]
  | succ n ih => rw [pow_succ, pow_mul, ← ih, h]

/-- Where `a` does not vanish, the Frobenius element at a point with values in a field of `p`
elements has no fixed point in the fibre of `y ^ p - y = a`. -/
theorem act_frobeniusElement_ne (t : Fib ⟨AlgebraicClosure k, Spec.map (CommRingCat.ofHom
    (algebraMap k (AlgebraicClosure k))) ≫ y⟩ (artinSchreierCover p a))
    (ha : (Spec.preimage y).hom a ≠ 0) (hk : Fintype.card k = p) :
    act (frobeniusElement y) t ≠ t := fun h ↦ ha (by
  have h₁ := coverRoot_pow_sub t
  have h₂ := coverRoot_act_frobeniusElement t
  rw [h, hk] at h₂
  rw [h₂, sub_self, valueAt_eq] at h₁
  exact (map_eq_zero _).1 h₁.symm)

end Frobenius

/-- An element of the fundamental group that acts trivially on a fibre does so after conjugation. -/
theorem act_eq_of_mk_eq {X : Scheme.{u}} {x : X.GeometricPoint} {σ τ : EtaleFundamentalGroup X x}
    (h : ConjClasses.mk σ = ConjClasses.mk τ) {Y : X.FiniteEtale} (hσ : ∀ t : Fib x Y, act σ t = t)
    (t : Fib x Y) : act τ t = t := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h
  obtain ⟨c, rfl⟩ := h
  change c.hom.app Y (act σ (c.inv.app Y t)) = t
  rw [hσ]
  exact congr(NatTrans.app $c.inv_hom_id Y t)

/-- **Frobenius classes differ**: the Frobenius class at a point where `a` vanishes is not that at a
point with values in a field of `p` elements where `a` does not vanish. -/
theorem frobeniusClass_ne {k l : Type u} [Field k] [Fintype k] [Field l] [Fintype l]
    (y : Spec (.of k) ⟶ Spec (.of A)) (z : Spec (.of l) ⟶ Spec (.of A))
    (hy : (Spec.preimage y).hom a = 0) (hz : (Spec.preimage z).hom a ≠ 0)
    (hl : Fintype.card l = p) (x : (Spec (.of A)).GeometricPoint) (γ) (δ) :
    ConjClasses.mk (along (y := x) γ (frobeniusElement y)) ≠
      ConjClasses.mk (along (y := x) δ (frobeniusElement z)) := fun h ↦ by
  have h₀ : ∀ t : Fib x (artinSchreierCover p a), act (along γ (frobeniusElement y)) t = t := by
    intro t
    obtain ⟨s, rfl⟩ : ∃ s, γ.hom.app _ s = t :=
      ⟨γ.inv.app _ t, congr(NatTrans.app $γ.inv_hom_id _ t)⟩
    rw [act_along, act_frobeniusElement_eq s hy]
  obtain ⟨r, hr⟩ := exists_pow_sub_eq p (valueAt ⟨AlgebraicClosure l, Spec.map
    (CommRingCat.ofHom (algebraMap l (AlgebraicClosure l))) ≫ z⟩ a)
  obtain ⟨t, -⟩ := exists_coverRoot_eq (a := a) r hr
  refine act_frobeniusElement_ne t hz hl ?_
  have h₁ := act_eq_of_mk_eq h h₀ (δ.hom.app _ t)
  rw [act_along] at h₁
  have h₂ := congrArg (δ.inv.app _) h₁
  have e (s) : δ.inv.app (artinSchreierCover p a) (δ.hom.app _ s) = s :=
    congr(NatTrans.app $δ.hom_inv_id _ s)
  rwa [e, e] at h₂

/-! ### The affine line over a prime field -/

/-- The point `t = c` of the affine line over `F_p` with values in `F_p`. -/
def lineSection (c : ZMod p) : Spec (.of (ZMod p)) ⟶ Spec (.of (ZMod p)[X]) :=
  Spec.map (CommRingCat.ofHom (evalRingHom c))

/-- The closed point `t = c` of the affine line over `F_p`. -/
def linePoint (c : ZMod p) : closedPoints (Spec (.of (ZMod p)[X])) :=
  ⟨lineSection c (IsLocalRing.closedPoint (ZMod p)), by
    have : IsClosedImmersion (lineSection c) :=
      IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (evalRingHom c))
        fun b ↦ ⟨C b, eval_C⟩
    have h := (lineSection c).isClosedEmbedding.isClosedMap _
      (IsLocalRing.isClosed_singleton_closedPoint (ZMod p))
    exact (congrArg IsClosed Set.image_singleton).mp h⟩

/-- The residue field at `t = c` maps to `F_p`, and `t` to `c`. -/
theorem exists_residueField_hom (c : ZMod p) :
    ∃ φ : (Spec (.of (ZMod p)[X])).residueField (linePoint c).1 →+* ZMod p,
      φ ((Spec.preimage ((Spec (.of (ZMod p)[X])).fromSpecResidueField (linePoint c).1)).hom X) =
        c := by
  let φ : (Spec (.of (ZMod p)[X])).residueField (linePoint c).1 ⟶ .of (ZMod p) :=
    descResidueField (stalkClosedPointTo (lineSection c))
  refine ⟨φ.hom, ?_⟩
  have h : Spec.preimage ((Spec (.of (ZMod p)[X])).fromSpecResidueField (linePoint c).1) ≫ φ =
      CommRingCat.ofHom (evalRingHom c) := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage]
    exact descResidueField_stalkClosedPointTo_fromSpecResidueField (ZMod p) _ (lineSection c))
  exact congr($h X).trans eval_X

/-- The residue field at `t = c` has `p` elements. -/
theorem card_residueField_linePoint (c : ZMod p) :
    Nat.card ((Spec (.of (ZMod p)[X])).residueField (linePoint c).1) = p := by
  obtain ⟨φ, -⟩ := exists_residueField_hom c
  exact (Nat.card_congr (Equiv.ofBijective φ ⟨φ.injective, ZMod.ringHom_surjective φ⟩)).trans
    (Nat.card_zmod p)

/-- **The Frobenius classes at `t = 0` and `t = 1` on the affine line over `F_p` are different**, at
any geometric point and along any paths, though both points have degree one. -/
theorem frobeniusClass_zero_ne_one (p : ℕ) [Fact p.Prime]
    [Fintype ((Spec (.of (ZMod p)[X])).residueField (linePoint (0 : ZMod p)).1)]
    [Fintype ((Spec (.of (ZMod p)[X])).residueField (linePoint (1 : ZMod p)).1)]
    (x : (Spec (.of (ZMod p)[X])).GeometricPoint) (γ) (δ) :
    ConjClasses.mk (along (y := x) γ (frobeniusElement
        (k := (Spec (.of (ZMod p)[X])).residueField (linePoint (0 : ZMod p)).1)
        ((Spec (.of (ZMod p)[X])).fromSpecResidueField (linePoint (0 : ZMod p)).1))) ≠
      ConjClasses.mk (along (y := x) δ (frobeniusElement
        (k := (Spec (.of (ZMod p)[X])).residueField (linePoint (1 : ZMod p)).1)
        ((Spec (.of (ZMod p)[X])).fromSpecResidueField (linePoint (1 : ZMod p)).1))) := by
  obtain ⟨φ, hφ⟩ := exists_residueField_hom (0 : ZMod p)
  obtain ⟨ψ, hψ⟩ := exists_residueField_hom (1 : ZMod p)
  refine frobeniusClass_ne (p := p) (a := X)
    (k := (Spec (.of (ZMod p)[X])).residueField (linePoint (0 : ZMod p)).1)
    (l := (Spec (.of (ZMod p)[X])).residueField (linePoint (1 : ZMod p)).1) _ _
    ((map_eq_zero φ).1 hφ) (fun h ↦ ?_) ?_ x γ δ
  · rw [h, map_zero] at hψ
    exact zero_ne_one hψ
  · rw [← Nat.card_eq_fintype_card]
    exact card_residueField_linePoint 1

end ComplementaryLemmas.FibrePaths

end
