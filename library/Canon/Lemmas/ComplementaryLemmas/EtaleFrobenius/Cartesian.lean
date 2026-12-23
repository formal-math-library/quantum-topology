import Canon.Lemmas.ComplementaryLemmas.EtaleFrobenius.Natural
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# The Frobenius of an étale scheme is cartesian

Over a scheme `X` of characteristic `p` let `f : U ⟶ X` be étale.  The square of the absolute
Frobenius morphisms of `U` and `X` over `f` is cartesian, and so are its iterates.  This is the
source of the canonical isomorphism `Fr^* K ≅ K` for étale sheaves `K`.

## Main results

* `ComplementaryLemmas.EtaleFrobenius.isIso_of_etale`: an étale universally injective surjection is an
  isomorphism.
* `ComplementaryLemmas.EtaleFrobenius.isPullback_absoluteFrobenius`: the square for the Frobenius.
* `ComplementaryLemmas.EtaleFrobenius.isPullback_frobeniusOver`: the square for the `q`-power Frobenius
  over a finite field.
-/

open CategoryTheory Limits

universe u

namespace ComplementaryLemmas.EtaleFrobenius

open AlgebraicGeometry

/-- An étale universally injective surjection is an isomorphism. -/
theorem isIso_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [UniversallyInjective f]
    [Surjective f] : IsIso f := by
  have h : Mono f := (pullback.isIso_diagonal_iff f).1
    ((isIso_iff_isOpenImmersion_and_surjective _).2
      ⟨inferInstance, (UniversallyInjective.iff_diagonal f).1 inferInstance⟩)
  exact (isIso_iff_isOpenImmersion_and_surjective _).2
    ⟨IsOpenImmersion.of_flat_of_mono f, inferInstance⟩

variable (p : ℕ) [Fact p.Prime]

/-- Morphisms from a reduced scheme are determined by their composites with the Frobenius. -/
theorem eq_of_comp_absoluteFrobenius {T X : Scheme.{u}} [IsReduced T] (hX : (p : Γ(X, ⊤)) = 0)
    {g g' : T ⟶ X} (h : g ≫ X.absoluteFrobenius p hX = g' ≫ X.absoluteFrobenius p hX) :
    g = g' := by
  have hT : (p : Γ(T, ⊤)) = 0 := by rw [← map_natCast g.appTop.hom, hX, map_zero]
  have hU (U : T.Opens) : (p : Γ(T, U)) = 0 := by
    rw [← map_natCast (T.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom, hT, map_zero]
  have hb : (g ≫ X.absoluteFrobenius p hX).base = (g' ≫ X.absoluteFrobenius p hX).base := by
    rw [h]
  replace hb : g.base = g'.base := hb
  refine Scheme.Hom.ext hb fun U => ?_
  ext s
  have key (k : T ⟶ X) : ((k ≫ X.absoluteFrobenius p hX).app U).hom s = (k.app U).hom s ^ p := by
    rw [Scheme.Hom.comp_app]
    exact map_pow (k.app U).hom s p
  have h2 : (g'.app U).hom s ^ p =
      (T.presheaf.map (eqToHom (by rw [hb])).op).hom ((g.app U).hom s ^ p) := by
    rw [← key, ← key]
    exact congrArg (fun k : Γ(X, U) ⟶ _ => k.hom s) (Scheme.Hom.congr_app h.symm U)
  rw [map_pow] at h2
  exact sub_eq_zero.1 ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).1
    ((map_sub (frobeniusOfCastEqZero p _ (hU (g' ⁻¹ᵁ U))) _ _).trans (sub_eq_zero.2 h2.symm)))

/-- The absolute Frobenius is universally injective. -/
theorem universallyInjective_absoluteFrobenius (X : Scheme.{u}) (hX : (p : Γ(X, ⊤)) = 0) :
    UniversallyInjective (X.absoluteFrobenius p hX) :=
  ((tfae_universallyInjective _).out 0 1).2 fun _ _ _ _ h => eq_of_comp_absoluteFrobenius p hX h

/-- A morphism followed by another to a universally injective one is universally injective. -/
theorem universallyInjective_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : UniversallyInjective (f ≫ g)) : UniversallyInjective f := by
  have h' : ∀ (K : Type u) [Field K],
      Function.Injective (fun k : Spec (.of K) ⟶ X => k ≫ f ≫ g) :=
    ((tfae_universallyInjective (f ≫ g)).out 0 1).1 h
  refine ((tfae_universallyInjective f).out 0 1).2 ?_
  intro K _ a b hab
  refine h' K ?_
  change a ≫ f = b ≫ f at hab
  change a ≫ f ≫ g = b ≫ f ≫ g
  rw [← Category.assoc, hab, Category.assoc]

/-- The Frobenius of a scheme étale over `X` is cartesian over the Frobenius of `X`. -/
theorem isPullback_absoluteFrobenius {U X : Scheme.{u}} (f : U ⟶ X) [Etale f]
    (hU : (p : Γ(U, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) :
    IsPullback (U.absoluteFrobenius p hU) f f (X.absoluteFrobenius p hX) := by
  have hr : pullback.lift (U.absoluteFrobenius p hU) f (absoluteFrobenius_comp p f hU hX) ≫
      pullback.fst f (X.absoluteFrobenius p hX) = U.absoluteFrobenius p hU :=
    pullback.lift_fst _ _ _
  set r := pullback.lift (U.absoluteFrobenius p hU) f (absoluteFrobenius_comp p f hU hX)
  have h1 : Etale r := by
    have : Etale (r ≫ pullback.snd f (X.absoluteFrobenius p hX)) := by
      rw [pullback.lift_snd]; infer_instance
    exact Etale.of_comp r (pullback.snd f (X.absoluteFrobenius p hX))
  have h2 : UniversallyInjective r := universallyInjective_of_comp r (pullback.fst f _)
    (hr ▸ universallyInjective_absoluteFrobenius p U hU)
  have h3 : Surjective r := ⟨fun y => by
    have : UniversallyInjective (pullback.fst f (X.absoluteFrobenius p hX)) :=
      UniversallyInjective.isStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback f (X.absoluteFrobenius p hX)).flip
        (universallyInjective_absoluteFrobenius p X hX)
    refine ⟨pullback.fst f (X.absoluteFrobenius p hX) y, ?_⟩
    apply (pullback.fst f (X.absoluteFrobenius p hX)).injective
    rw [← Scheme.Hom.comp_apply, hr]
    rfl⟩
  have h4 : IsIso r := isIso_of_etale r
  exact IsPullback.of_iso_pullback ⟨absoluteFrobenius_comp p f hU hX⟩ (asIso r)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- The iterated Frobenius of a scheme étale over `X` is cartesian over that of `X`. -/
theorem isPullback_iterateFrobenius {U X : Scheme.{u}} (f : U ⟶ X) [Etale f]
    (hU : (p : Γ(U, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    IsPullback (U.iterateFrobenius p hU n) f f (X.iterateFrobenius p hX n) := by
  induction n with
  | zero =>
    change IsPullback (End.of (U.absoluteFrobenius p hU) ^ 0) f f
      (End.of (X.absoluteFrobenius p hX) ^ 0)
    rw [pow_zero, pow_zero]
    exact IsPullback.of_id_fst.flip.flip
  | succ n ih =>
    change IsPullback (End.of (U.absoluteFrobenius p hU) ^ (n + 1)) f f
      (End.of (X.absoluteFrobenius p hX) ^ (n + 1))
    rw [pow_succ, pow_succ]
    exact (isPullback_absoluteFrobenius p f hU hX).paste_horiz ih

variable {F : Type u} [Field F] [Fintype F] [CharP F p]

/-- **The `q`-power Frobenius of a scheme étale over `X` is cartesian over that of `X`.** -/
theorem isPullback_frobeniusOver {U X : Scheme.{u}} (f : U ⟶ X) [Etale f]
    (s : X ⟶ Spec (.of F)) :
    IsPullback (Scheme.frobeniusOver p (f ≫ s)) f f (Scheme.frobeniusOver p s) :=
  isPullback_iterateFrobenius p f _ _ _

end ComplementaryLemmas.EtaleFrobenius
