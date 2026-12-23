import Canon.DerivedGeometry.SchemePoints
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.RingTheory.ZMod

/-!
# Two lines glued along more and more primes

Two copies of `Spec ℤ` are glued along the primes up to `n`, for growing `n`.  The colimit is one of
finite schemes along finite maps, but no filtered union of separated schemes along closed
immersions, not even on reduced algebras of finite type: the two copies agree over all prime fields
and are different.

## Main definitions and results

* `DerivedGeometry.gluedLines`: the diagram, with `DerivedGeometry.isProper_gluedLines`.
* `DerivedGeometry.eq_of_forall_primeReduction`: the points over `ℤ` of a filtered union are
  determined by their reductions.
* `DerivedGeometry.false_of_iso_gluedLines`: the colimit of `gluedLines` is no such union.
-/

open CategoryTheory Opposite Limits AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

/-- The prime numbers are dense in `Spec ℤ`. -/
theorem dense_primes : Dense (⋃ p : Nat.Primes, Set.range
    (PrimeSpectrum.comap (Int.castRingHom (ZMod p)))) := by
  refine dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset fun x _ => ?_)
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  intro n hn
  suffices n = 0 from this ▸ x.asIdeal.zero_mem
  by_contra h0
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
  have : Fact p.Prime := ⟨hp'⟩
  have h : (n : ZMod p) = 0 := (PrimeSpectrum.mem_vanishingIdeal _ _).1 hn _
    (Set.mem_iUnion.2 ⟨⟨p, hp'⟩, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ZMod p)), rfl⟩)
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 h0)
    (Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 h))).not_gt hp

/-- Maps from `Spec ℤ` to a separated scheme agree if they agree on all prime fields. -/
theorem ext_of_forall_zmod {Y Z : Scheme.{0}} (s : Y ⟶ Z) [IsSeparated s]
    {f g : Spec (CommRingCat.of ℤ) ⟶ Y} (h : f ≫ s = g ≫ s)
    (hp : ∀ p : Nat.Primes, Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p))) ≫ f =
      Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p))) ≫ g) : f = g := by
  have : IsDominant (equalizer.ι f g) := ⟨dense_primes.mono (Set.iUnion_subset fun p => by
    rintro _ ⟨x, rfl⟩
    exact ⟨equalizer.lift _ (hp p) x, (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun m : Spec (CommRingCat.of (ZMod p)) ⟶ _ => m x) (equalizer.lift_ι _ (hp p)))⟩)⟩
  exact ext_of_isDominant_of_isSeparated s h (equalizer.ι f g) (equalizer.condition _ _)

/-- The reduction modulo `p`. -/
abbrev primeReduction (p : ℕ) : CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ (ZMod p) :=
  CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod p))

/-- Two points over `ℤ` of a filtered union of separated schemes along closed immersions agree if
they agree over all prime fields. -/
theorem eq_of_forall_primeReduction {J : Type} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Over (Spec (CommRingCat.of ℤ)))
    (hD : ∀ {a b : J} (t : a ⟶ b), IsClosedImmersion (D.map t).left)
    (hs : ∀ a, IsSeparated (D.obj a).hom)
    {x y : (colimit (D ⋙ Scheme.schemePoints (CommRingCat.of ℤ))).obj (CommAlgCat.of ℤ ℤ)}
    (h : ∀ p : Nat.Primes,
      (colimit (D ⋙ Scheme.schemePoints (CommRingCat.of ℤ))).map (primeReduction p) x =
        (colimit (D ⋙ Scheme.schemePoints (CommRingCat.of ℤ))).map (primeReduction p) y) :
    x = y := by
  let F := D ⋙ Scheme.schemePoints (CommRingCat.of ℤ)
  have hF (B : CommAlgCat.{0} ℤ) := isColimitOfPreserves
    ((CategoryTheory.evaluation (CommAlgCat.{0} ℤ) (Type 0)).obj B) (colimit.isColimit F)
  obtain ⟨a, x, y, rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ (hF _) x y
  refine congrArg ((colimit.ι F a).app (CommAlgCat.of ℤ ℤ)) (Over.OverMorphism.ext ?_)
  have := hs a
  refine ext_of_forall_zmod (D.obj a).hom ((Over.w x).trans (Over.w y).symm) fun p => ?_
  have hp := h p
  obtain ⟨b, t, ht⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hF (CommAlgCat.of ℤ (ZMod p)))
    ((F.obj a).map (primeReduction p) x) ((F.obj a).map (primeReduction p) y)).1
    ((NatTrans.naturality_apply (colimit.ι F a) (primeReduction p) x).trans (hp.trans
      (NatTrans.naturality_apply (colimit.ι F a) (primeReduction p) y).symm))
  have := hD t
  exact (cancel_mono (D.map t).left).1 (congrArg CommaMorphism.left ht)

/-- The pairs of integers that are congruent modulo `n!`: the functions on two copies of `Spec ℤ`
glued along the primes up to `n`. -/
def congruentPairs (n : ℕ) : Subalgebra ℤ (ℤ × ℤ) :=
  AlgHom.equalizer ((Algebra.ofId ℤ (ZMod n.factorial)).comp (AlgHom.fst ℤ ℤ ℤ))
    ((Algebra.ofId ℤ (ZMod n.factorial)).comp (AlgHom.snd ℤ ℤ ℤ))

/-- Membership is a congruence. -/
theorem mem_congruentPairs {n : ℕ} {x : ℤ × ℤ} :
    x ∈ congruentPairs n ↔ (n.factorial : ℤ) ∣ x.2 - x.1 :=
  ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _

/-- The congruences become stronger. -/
theorem antitone_congruentPairs : Antitone congruentPairs := fun _ _ h _ hx =>
  mem_congruentPairs.2 ((Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial h)).trans
    (mem_congruentPairs.1 hx))

/-- The functions on the two copies, as the gluing grows. -/
def congruentPairsFunctor : ℕ ⥤ (CommAlgCat.{0} ℤ)ᵒᵖ where
  obj n := op (CommAlgCat.of ℤ (congruentPairs n))
  map h := (CommAlgCat.ofHom (Subalgebra.inclusion (antitone_congruentPairs (leOfHom h)))).op

/-- Two copies of `Spec ℤ` glued along more and more primes. -/
def gluedLines : ℕ ⥤ Over (Spec (CommRingCat.of ℤ)) :=
  congruentPairsFunctor ⋙ algSpec (CommRingCat.of ℤ)

/-- They are finite over `Spec ℤ`. -/
theorem isProper_gluedLines (n : ℕ) : IsProper (gluedLines.obj n).hom :=
  have : Module.Finite ℤ (congruentPairs n) :=
    inferInstanceAs (Module.Finite ℤ (Subalgebra.toSubmodule (congruentPairs n)))
  have : IsFinite (gluedLines.obj n).hom :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap ℤ (congruentPairs n)))).2
      (RingHom.finite_algebraMap.2 this)
  inferInstance

/-- The point of the glued lines that a map of algebras from `ℤ × ℤ` gives. -/
def gluedLines.point {B : CommAlgCat.{0} ℤ} (f : ℤ × ℤ →ₐ[ℤ] B) :
    (colimit (gluedLines ⋙ Scheme.schemePoints (CommRingCat.of ℤ))).obj B :=
  (colimit.ι (gluedLines ⋙ Scheme.schemePoints (CommRingCat.of ℤ)) 0).app B
    ((algSpec (CommRingCat.of ℤ)).map (CommAlgCat.ofHom (f.comp (congruentPairs 0).val)).op)

/-- Two of them agree if the maps agree on the pairs of numbers congruent modulo some `n!`. -/
theorem gluedLines.point_eq_iff {B : CommAlgCat.{0} ℤ} {f g : ℤ × ℤ →ₐ[ℤ] B} :
    point f = point g ↔ ∃ n, ∀ x ∈ congruentPairs n, f x = g x := by
  refine (Types.FilteredColimit.isColimit_eq_iff' (isColimitOfPreserves
    ((CategoryTheory.evaluation (CommAlgCat.{0} ℤ) (Type 0)).obj B)
      (colimit.isColimit (gluedLines ⋙ Scheme.schemePoints (CommRingCat.of ℤ)))) _ _).trans
    ⟨fun ⟨n, t, h⟩ => ⟨n, fun x hx => ?_⟩, fun ⟨n, h⟩ => ⟨n, homOfLE n.zero_le, ?_⟩⟩
  · have h' : (CommAlgCat.ofHom (f.comp (congruentPairs 0).val)).op ≫ congruentPairsFunctor.map t =
        (CommAlgCat.ofHom (g.comp (congruentPairs 0).val)).op ≫ congruentPairsFunctor.map t :=
      (algSpec.fullyFaithful (R := CommRingCat.of ℤ)).map_injective
        (((algSpec (CommRingCat.of ℤ)).map_comp _ _).trans
          (h.trans ((algSpec (CommRingCat.of ℤ)).map_comp _ _).symm))
    exact DFunLike.congr_fun (congrArg (fun z => z.unop.hom) h') ⟨x, hx⟩
  · have h' : (CommAlgCat.ofHom (f.comp (congruentPairs 0).val)).op ≫
          congruentPairsFunctor.map (homOfLE n.zero_le) =
        (CommAlgCat.ofHom (g.comp (congruentPairs 0).val)).op ≫
          congruentPairsFunctor.map (homOfLE n.zero_le) :=
      Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun x => h x.1 x.2))
    exact ((algSpec (CommRingCat.of ℤ)).map_comp _ _).symm.trans
      ((congrArg (algSpec (CommRingCat.of ℤ)).map h').trans
        ((algSpec (CommRingCat.of ℤ)).map_comp _ _))

/-- The two lines are different. -/
theorem gluedLines.point_fst_ne :
    point (B := CommAlgCat.of ℤ ℤ) (AlgHom.fst ℤ ℤ ℤ) ≠ point (AlgHom.snd ℤ ℤ ℤ) := fun h => by
  obtain ⟨n, h⟩ := point_eq_iff.1 h
  exact n.factorial_ne_zero (Int.natCast_eq_zero.1 (h ((n.factorial : ℤ), 0)
    (mem_congruentPairs.2 (by simp))))

/-- They agree over every prime field. -/
theorem gluedLines.map_primeReduction_point (p : Nat.Primes) :
    (colimit (gluedLines ⋙ Scheme.schemePoints (CommRingCat.of ℤ))).map (primeReduction p)
        (point (B := CommAlgCat.of ℤ ℤ) (AlgHom.fst ℤ ℤ ℤ)) =
      (colimit (gluedLines ⋙ Scheme.schemePoints (CommRingCat.of ℤ))).map (primeReduction p)
        (point (B := CommAlgCat.of ℤ ℤ) (AlgHom.snd ℤ ℤ ℤ)) := by
  have h (f : ℤ × ℤ →ₐ[ℤ] ℤ) : (colimit (gluedLines ⋙ Scheme.schemePoints
      (CommRingCat.of ℤ))).map (primeReduction p) (point (B := CommAlgCat.of ℤ ℤ) f) =
        point (B := CommAlgCat.of ℤ (ZMod p)) ((Algebra.ofId ℤ (ZMod p)).comp f) :=
    (NatTrans.naturality_apply (colimit.ι (gluedLines ⋙ Scheme.schemePoints (CommRingCat.of ℤ)) 0)
      (primeReduction p) _).symm.trans (congrArg ((colimit.ι (gluedLines ⋙ Scheme.schemePoints
        (CommRingCat.of ℤ)) 0).app (CommAlgCat.of ℤ (ZMod p)))
          ((algSpec (CommRingCat.of ℤ)).map_comp (primeReduction p).op _).symm)
  rw [h, h, point_eq_iff]
  refine ⟨p, fun x hx => ?_⟩
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
    ((Int.natCast_dvd_natCast.2 (Nat.dvd_factorial p.2.pos le_rfl)).trans (mem_congruentPairs.1 hx))

/-- **The glued lines are no union along closed immersions** of separated schemes, not even on
reduced algebras of finite type. -/
theorem false_of_iso_gluedLines {P : ObjectProperty (CommAlgCat.{0} ℤ)}
    (hP : ∀ B : CommAlgCat.{0} ℤ, Algebra.FiniteType ℤ B ∧ IsReduced B → P B)
    {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ Over (Spec (CommRingCat.of ℤ)))
    (hD : ∀ {a b : J} (t : a ⟶ b), IsClosedImmersion (D.map t).left)
    (hs : ∀ a, IsSeparated (D.obj a).hom)
    (τ : P.ι ⋙ colimit (D ⋙ Scheme.schemePoints (CommRingCat.of ℤ)) ⟶
      P.ι ⋙ colimit (gluedLines ⋙ Scheme.schemePoints (CommRingCat.of ℤ)))
    (hτ : ∀ B, Function.Bijective (τ.app B)) : False := by
  let R : P.FullSubcategory := ⟨CommAlgCat.of ℤ ℤ,
    hP _ ⟨(inferInstance : Algebra.FiniteType ℤ ℤ), (inferInstance : IsReduced ℤ)⟩⟩
  obtain ⟨x, hx⟩ := (hτ R).2 (gluedLines.point (B := CommAlgCat.of ℤ ℤ) (AlgHom.fst ℤ ℤ ℤ))
  obtain ⟨y, hy⟩ := (hτ R).2 (gluedLines.point (B := CommAlgCat.of ℤ ℤ) (AlgHom.snd ℤ ℤ ℤ))
  refine gluedLines.point_fst_ne (hx.symm.trans ((congrArg (τ.app R) ?_).trans hy))
  refine eq_of_forall_primeReduction D hD hs fun p => ?_
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  let Q : P.FullSubcategory := ⟨CommAlgCat.of ℤ (ZMod p),
    hP _ ⟨(inferInstance : Algebra.FiniteType ℤ (ZMod p)), (inferInstance : IsReduced (ZMod p))⟩⟩
  let r : R ⟶ Q := ObjectProperty.homMk (primeReduction p)
  refine (hτ Q).1 ((NatTrans.naturality_apply τ r x).trans (Eq.trans ?_
    (NatTrans.naturality_apply τ r y).symm))
  rw [hx, hy]
  exact gluedLines.map_primeReduction_point p

end DerivedGeometry

end
