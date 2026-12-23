/-
The Artin–Schreier cover is a torsor, and the Frobenius of the affine line lifts to it.
-/
import Canon.Lemmas.ComplementaryLemmas.FibrePaths.ArtinSchreier
import Canon.Lemmas.ComplementaryLemmas.FibrePaths.Torsor

/-!
# The Artin–Schreier torsor on the affine line

The group of order `p` acts on the cover `y ^ p - y = a` by `y ↦ y + i`, simply transitively on
every fibre.  On the affine line over a field `κ` of characteristic `p`, with coordinate `t`, the
cover `y ^ p - y = t` is connected, and `y ↦ y ^ p` is a lift to it of the Frobenius morphism
`t ↦ t ^ p` that commutes with the action.

## Main results

All names are in `ComplementaryLemmas.FibrePaths`.

* `isTorsor_coverDeck`: the cover is a torsor.
* `isDomain_coverRing`: the cover of the line is connected.
* `coverFrobenius_proj`, `coverFrobenius_coverDeck`: the lift of the Frobenius.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Polynomial

universe u

noncomputable section

namespace ComplementaryLemmas.FibrePaths

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [CharP A p] [Algebra (ZMod p) A] (a : A)

/-- The deck transformation `y ↦ y + i` of the cover `y ^ p - y = a`. -/
def coverDeck (i : Multiplicative (ZMod p)) : artinSchreierCover p a ⟶ artinSchreierCover p a :=
  MorphismProperty.Over.homMk (ArtinSchreier.deck p a i.toAdd) (by
    change ArtinSchreier.deck p a i.toAdd ≫ ArtinSchreier.cover p a = ArtinSchreier.cover p a
    rw [ArtinSchreier.deck, ArtinSchreier.cover, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
      (_root_.ArtinSchreier.translate p a i).toAlgHom.comp_algebraMap) trivial

variable {p a} {x : (Spec (.of A)).GeometricPoint}

omit [Algebra (ZMod p) A] in
variable (p) in
/-- The fields of the geometric points have the characteristic `p`. -/
theorem charP_field (x : (Spec (.of A)).GeometricPoint) : CharP x.field p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (valueAt x), CharP.cast_eq_zero, map_zero])

omit [CharP A p] in
variable (p a) in
/-- The deck transformations at the root. -/
theorem translate_root (i : Multiplicative (ZMod p)) :
    _root_.ArtinSchreier.translate p a i (AdjoinRoot.root _) =
      AdjoinRoot.root _ + algebraMap A _ (algebraMap (ZMod p) A i.toAdd) := by
  rw [← IsScalarTower.algebraMap_apply]
  change _root_.ArtinSchreier.translateHom p a i.toAdd (AdjoinRoot.root _) = _
  rw [_root_.ArtinSchreier.translateHom, AdjoinRoot.liftAlgHom_root]

/-- The deck transformations move the roots. -/
theorem coverRoot_fib_coverDeck (i : Multiplicative (ZMod p)) (t : Fib x (artinSchreierCover p a)) :
    coverRoot (fib x (coverDeck p a i) t) =
      coverRoot t + valueAt x (algebraMap (ZMod p) A i.toAdd) := by
  have h : CommRingCat.ofHom (coverEval (fib x (coverDeck p a i) t)) = CommRingCat.ofHom
      ((coverEval t).comp (_root_.ArtinSchreier.translate p a i).toAlgHom.toRingHom) :=
    Spec.map_injective (by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, SpecMap_coverEval, SpecMap_coverEval]
      rfl)
  refine congr($h (AdjoinRoot.root _)).trans ?_
  change coverEval t (_root_.ArtinSchreier.translate p a i (AdjoinRoot.root _)) = _
  rw [translate_root, map_add, coverEval_algebraMap]
  rfl

variable (p a) in
/-- **The cover `y ^ p - y = a` is a torsor** under the group of order `p`. -/
theorem isTorsor_coverDeck : IsTorsor (coverDeck p a) where
  map_mul i j := by
    refine (MorphismProperty.Over.forget _ ⊤ _).map_injective (Over.OverMorphism.ext ?_)
    change ArtinSchreier.deck p a (i * j).toAdd =
      ArtinSchreier.deck p a i.toAdd ≫ ArtinSchreier.deck p a j.toAdd
    rw [ArtinSchreier.deck, ArtinSchreier.deck, ArtinSchreier.deck, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    refine congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun x ↦ ?_)
    exact congr($(map_mul (_root_.ArtinSchreier.translate p a) i j) x)
  existsUnique {x} s t := by
    have := charP_field p x
    have h : (coverRoot t - coverRoot s) ^ p = coverRoot t - coverRoot s := by
      rw [sub_pow_char, ← sub_eq_zero, ← sub_eq_zero.2 ((coverRoot_pow_sub t).trans
        (coverRoot_pow_sub s).symm)]
      ring
    rw [← Subfield.mem_bot_iff_pow_eq_self, ← ZMod.fieldRange_castHom_eq_bot p] at h
    obtain ⟨i, hi⟩ := h
    have e (j : ZMod p) : valueAt x (algebraMap (ZMod p) A j) = ZMod.castHom dvd_rfl x.field j :=
      congr($(Subsingleton.elim ((valueAt x).comp (algebraMap (ZMod p) A))
        (ZMod.castHom dvd_rfl x.field)) j)
    refine ⟨.ofAdd i, coverRoot_injective ?_, fun j hj ↦ ?_⟩
    · rw [coverRoot_fib_coverDeck, e]
      exact (congrArg _ hi).trans (add_sub_cancel _ _)
    · have h := coverRoot_fib_coverDeck j s
      rw [hj, e, ← sub_eq_iff_eq_add', ← hi] at h
      exact congrArg Multiplicative.ofAdd ((ZMod.castHom dvd_rfl x.field).injective h.symm)

/-! ### The affine line over a field of characteristic `p` -/

section Line

variable (p) (κ : Type u) [Field κ] [CharP κ p]

omit [Fact p.Prime] [CharP A p] [Algebra (ZMod p) A] in
/-- The values of the polynomial `y ^ p - y - a`. -/
theorem eval₂_artinSchreier {B : Type*} [CommRing B] (g : A →+* B) (y : B) (a : A) :
    eval₂ g y (artinSchreier p a) = y ^ p - y - g a := by
  simp [artinSchreier]

omit [Fact p.Prime] [CharP A p] [Algebra (ZMod p) A] in
/-- The equation of the cover in its coordinate ring. -/
theorem root_pow_sub (a : A) : (AdjoinRoot.root (artinSchreier p a)) ^ p - AdjoinRoot.root _ =
    algebraMap A (ArtinSchreier.CoverRing p a) a := by
  have h := AdjoinRoot.eval₂_root (artinSchreier p a)
  rwa [eval₂_artinSchreier, sub_eq_zero] at h

omit [Fact p.Prime] [CharP κ p] in
/-- The coordinate ring of the cover `y ^ p - y = t` of the line is a domain: it is the ring of
polynomials in `y`. -/
theorem isDomain_coverRing : IsDomain (ArtinSchreier.CoverRing p (X : κ[X])) := by
  let φ : ArtinSchreier.CoverRing p (X : κ[X]) →+* κ[X] :=
    AdjoinRoot.lift (aeval (X ^ p - X : κ[X])).toRingHom X (by simp [artinSchreier])
  let ψ : κ[X] →+* ArtinSchreier.CoverRing p (X : κ[X]) :=
    (aeval (R := κ) (AdjoinRoot.root (artinSchreier p (X : κ[X])))).toRingHom
  have h : ψ.comp φ = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun c ↦ ?_) ?_) ?_
    · simp only [φ, ψ, RingHom.comp_apply, AdjoinRoot.lift_of, RingHom.id_apply]
      simp
      rfl
    · simp only [φ, ψ, RingHom.comp_apply, AdjoinRoot.lift_of, RingHom.id_apply]
      simpa using root_pow_sub p (X : κ[X])
    · simp [φ, ψ]
  exact Function.Injective.isDomain φ (Function.LeftInverse.injective fun x ↦ congr($h x))

/-- The coordinate ring of the cover has the characteristic `p`. -/
theorem charP_coverRing : CharP (ArtinSchreier.CoverRing p (X : κ[X])) p :=
  have := isDomain_coverRing p κ
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (algebraMap κ[X] _), CharP.cast_eq_zero, map_zero])

/-- The Frobenius morphism `t ↦ t ^ p` of the affine line over `κ`. -/
def lineFrobenius : Spec (.of κ[X]) ⟶ Spec (.of κ[X]) :=
  Spec.map (CommRingCat.ofHom (expand κ p).toRingHom)

/-- The lift `y ↦ y ^ p` of the Frobenius to the cover, on functions. -/
def coverFrobeniusHom :
    ArtinSchreier.CoverRing p (X : κ[X]) →+* ArtinSchreier.CoverRing p (X : κ[X]) :=
  AdjoinRoot.lift ((algebraMap κ[X] _).comp (expand κ p).toRingHom) (AdjoinRoot.root _ ^ p) (by
    have := charP_coverRing p κ
    have e := congrArg (· ^ p) (root_pow_sub p (X : κ[X]))
    simp only [sub_pow_char] at e
    rw [eval₂_artinSchreier, e]
    simp)

/-- The lift of the Frobenius to the cover is compatible with the functions on the line. -/
theorem coverFrobeniusHom_comp : (coverFrobeniusHom p κ).comp (algebraMap κ[X] _) =
    (algebraMap κ[X] _).comp (expand κ p).toRingHom :=
  AdjoinRoot.lift_comp_of _

/-- The lift of the Frobenius at the root. -/
theorem coverFrobeniusHom_root :
    coverFrobeniusHom p κ (AdjoinRoot.root _) = AdjoinRoot.root _ ^ p :=
  AdjoinRoot.lift_root _

/-- The lift `y ↦ y ^ p` of the Frobenius to the cover. -/
def coverFrobenius :
    (artinSchreierCover p (X : κ[X])).left ⟶ (artinSchreierCover p (X : κ[X])).left :=
  Spec.map (CommRingCat.ofHom (coverFrobeniusHom p κ))

/-- The lift lies over the Frobenius of the line. -/
theorem coverFrobenius_proj : coverFrobenius p κ ≫ proj (artinSchreierCover p (X : κ[X])) =
    proj (artinSchreierCover p (X : κ[X])) ≫ lineFrobenius p κ := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    coverFrobeniusHom_comp]

/-- The lift commutes with the deck transformations. -/
theorem coverFrobenius_coverDeck [Algebra (ZMod p) κ] (i : Multiplicative (ZMod p)) :
    coverFrobenius p κ ≫ (coverDeck p (X : κ[X]) i).left =
      (coverDeck p (X : κ[X]) i).left ≫ coverFrobenius p κ := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  let φ := coverFrobeniusHom p κ
  let τ := _root_.ArtinSchreier.translate p (X : κ[X]) i
  have hφ (b : κ[X]) : φ (algebraMap κ[X] _ b) = algebraMap κ[X] _ (expand κ p b) :=
    congr($(coverFrobeniusHom_comp p κ) b)
  have hc : CharP (ArtinSchreier.CoverRing p (X : κ[X])) p := charP_coverRing p κ
  have h₁ (b : κ[X]) : φ (τ (algebraMap κ[X] _ b)) = τ (φ (algebraMap κ[X] _ b)) := by
    rw [τ.commutes, hφ, τ.commutes]
  have h₂ : φ (τ (AdjoinRoot.root _)) = τ (φ (AdjoinRoot.root _)) := by
    rw [coverFrobeniusHom_root, map_pow, translate_root, map_add, hφ, coverFrobeniusHom_root,
      add_pow_char, ← map_pow, ← map_pow, ZMod.pow_card,
      IsScalarTower.algebraMap_apply (ZMod p) κ κ[X], AlgHom.commutes]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
    (AdjoinRoot.ringHom_ext (RingHom.ext h₁) h₂)

end Line

end ComplementaryLemmas.FibrePaths

end
