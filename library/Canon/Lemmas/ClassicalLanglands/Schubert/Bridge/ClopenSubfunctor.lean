/-
Closed subfunctors of a functor exhausted by proper schemes.
-/
import Canon.Lemmas.ClassicalLanglands.IndScheme.OfExhaustion
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.RationalImage
import Mathlib.Topology.JacobsonSpace

/-!
# Closed subfunctors from an exhaustion

Let a functor on algebras over an algebraically closed field be exhausted by an increasing sequence
of proper schemes.  Each of them is a closed subfunctor, and a set of rational points that is open
and closed in each of them is the set of rational points of a closed subfunctor.

## Main results

* `AlgebraicGeometry.isClosedSubfunctor_of_exhaustion`: the members are closed.
* `AlgebraicGeometry.exists_isClosedSubfunctor_of_isClopen`: clopen sets of points.
-/

noncomputable section

universe u w

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {F : CommAlgCat.{u} k ⥤ Type (max u w)}
  {Z : ℕ → Over (Spec (CommRingCat.of k))} (ι : ∀ m, schemePointsUlift.{u, w} (Z m) ⟶ F)
  (hinj : ∀ m R, Function.Injective ((ι m).app R))
  (hmono : ∀ m R z, ∃ z', (ι (m + 1)).app R z' = (ι m).app R z)
  (hex : ∀ R x, ∃ m z, (ι m).app R z = x)

include hinj hmono

/-- Later members contain the earlier ones through maps of schemes. -/
theorem exists_transition_of_exhaustion {m n : ℕ} (h : m ≤ n) :
    ∃ f : Z m ⟶ Z n, ∀ R z,
      (ι n).app R ((schemePointsMap.{u, w} f).app R z) = (ι m).app R z := by
  have hle : ∀ R z, ∃ z', (ι n).app R z' = (ι m).app R z := by
    induction h with
    | refl => exact fun R z => ⟨z, rfl⟩
    | step _ ih =>
      intro R z
      obtain ⟨z', hz'⟩ := ih R z
      obtain ⟨z'', hz''⟩ := hmono _ R z'
      exact ⟨z'', hz''.trans hz'⟩
  obtain ⟨f, hf⟩ := exists_hom_of_subfunctor (ι m) (ι n) (hinj n) hle
  exact ⟨f, fun R z => ConcreteCategory.congr_hom (NatTrans.congr_app hf R) z⟩

include hex

/-- A member of an exhaustion by proper schemes is a closed subfunctor. -/
theorem isClosedSubfunctor_of_exhaustion [∀ m, IsProper (Z m).hom] (m : ℕ) {B : Subfunctor F}
    (hB : ∀ R, B.obj R = Set.range ((ι m).app R)) : IsClosedSubfunctor B := by
  intro R x
  obtain ⟨n, y, rfl⟩ := hex R x
  obtain ⟨g, hg⟩ := exists_transition_of_exhaustion ι hinj hmono (Nat.le_add_left n m)
  obtain ⟨f, hf⟩ := exists_transition_of_exhaustion ι hinj hmono (Nat.le_add_right m n)
  have : IsProper (f.left ≫ (Z (m + n)).hom) := (Over.w f).symm ▸ inferInstance
  have : IsClosedImmersion f.left := by
    refine isClosedImmersion_of_injective_points _ (Z (m + n)).hom fun A a b hab => ?_
    obtain ⟨alg, s, rfl⟩ := Scheme.exists_point_left_eq a
    let R₀ : CommAlgCat.{u} k := @CommAlgCat.of k _ A _ alg
    let t : (algSpec (CommRingCat.of k)).obj (op R₀) ⟶ Z m := Over.homMk b (by
      exact ((congrArg (b ≫ ·) (Over.w f).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (Z (m + n)).hom) hab.symm).trans ((Category.assoc _ _ _).trans
          (congrArg (s.left ≫ ·) (Over.w f)))))).trans (Over.w s))
    exact congrArg (fun r => (ULift.down r).left) (hinj m R₀ (a₁ := ⟨s⟩) (a₂ := ⟨t⟩)
      ((hf R₀ _).symm.trans ((congrArg ((ι (m + n)).app R₀)
        (ULift.down_injective (Over.OverMorphism.ext hab) :
          (schemePointsMap.{u, w} f).app R₀ ⟨s⟩ = (schemePointsMap.{u, w} f).app R₀ ⟨t⟩)).trans
        (hf R₀ _))))
  obtain ⟨I, hI⟩ := exists_ideal_factors_iff f.left (A := CommRingCat.of R)
    ((schemePointsMap.{u, w} g).app R y).down.left
  refine ⟨I, fun S φ => Iff.trans ?_ ((hI (CommRingCat.of S)
    (CommRingCat.ofHom φ.hom.toRingHom)).trans ⟨fun h a ha => h ha, fun h a ha => h a ha⟩)⟩
  have hφ : F.map φ ((ι n).app R y) = (ι (m + n)).app S
      ((schemePointsUlift.{u, w} (Z (m + n))).map φ ((schemePointsMap.{u, w} g).app R y)) :=
    (congrArg (F.map φ) (hg R y)).symm.trans (NatTrans.naturality_apply (ι (m + n)) φ _).symm
  rw [hB, hφ]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.down.left, congrArg (fun r => r.down.left) (hinj (m + n) S ((hf S z).trans hz))⟩
  · rintro ⟨h, hh⟩
    refine ⟨schemePoint h ?_, (hf S _).symm.trans (congrArg _ (ULift.down_injective
      (Over.OverMorphism.ext hh)))⟩
    exact ((congrArg (h ≫ ·) (Over.w f)).symm.trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ (Z (m + n)).hom) hh).trans ((Over.w ((schemePointsUlift.{u, w}
        (Z (m + n))).map φ ((schemePointsMap.{u, w} g).app R y)).down).trans (algSpecObj_hom S)))

/-- **A set of rational points that is open and closed in every member is closed.** -/
theorem exists_isClosedSubfunctor_of_isClopen [IsAlgClosed k]
    [∀ m, LocallyOfFiniteType (Z m).hom] {s : Set (F.obj (CommAlgCat.of k k))}
    (hs : ∀ m, ∃ C : Set (Z m).left, IsClopen C ∧
      ∀ y, (ι m).app (CommAlgCat.of k k) y ∈ s ↔ rationalImage y ∈ C) :
    ∃ W : Subfunctor F, IsClosedSubfunctor W ∧ W.obj (CommAlgCat.of k k) = s := by
  choose C hC hCs using hs
  -- the clopen sets match along the transition maps
  have hcompat : ∀ {i j : ℕ}, i ≤ j → ∃ f : Z i ⟶ Z j, f.left ⁻¹' C j = C i ∧
      ∀ R z, (ι j).app R ((schemePointsMap.{u, w} f).app R z) = (ι i).app R z := by
    intro i j hij
    obtain ⟨f, hf⟩ := exists_transition_of_exhaustion ι hinj hmono hij
    refine ⟨f, ?_, hf⟩
    have : JacobsonSpace (Z i).left := LocallyOfFiniteType.jacobsonSpace (Z i).hom
    have key : ∀ z ∈ closedPoints (Z i).left, f.left z ∈ C j ↔ z ∈ C i := fun z hz => by
      obtain ⟨z, rfl⟩ := range_rationalImage.{u, w}.ge hz
      rw [← rationalImage_map, ← hCs, ← hCs, hf]
    have hf' : IsClopen (f.left ⁻¹' C j) := (hC j).preimage f.left.continuous
    rw [← closure_eq_iff_isClosed.2 hf'.1, ← closure_eq_iff_isClosed.2 (hC i).1,
      ← JacobsonSpace.closure_inter_closedPoints_eq_closure hf'.1.isLocallyClosed,
      ← JacobsonSpace.closure_inter_closedPoints_eq_closure (hC i).1.isLocallyClosed]
    exact congrArg closure (Set.ext fun z => and_congr_left fun hz => key z hz)
  have hindep : ∀ {R : CommAlgCat.{u} k} {i j : ℕ} (y : (schemePointsUlift.{u, w} (Z i)).obj R)
      (y' : (schemePointsUlift.{u, w} (Z j)).obj R), (ι i).app R y = (ι j).app R y' →
      Set.range y.down.left ⊆ C i → Set.range y'.down.left ⊆ C j := by
    intro R i j y y' h hy
    obtain ⟨f, hfC, hf⟩ := hcompat (Nat.le_add_right i j)
    obtain ⟨g, hgC, hg⟩ := hcompat (Nat.le_add_left j i)
    have he : (schemePointsMap.{u, w} f).app R y = (schemePointsMap.{u, w} g).app R y' :=
      hinj _ R ((hf R y).trans (h.trans (hg R y').symm))
    rintro _ ⟨p, rfl⟩
    rw [← hgC, Set.mem_preimage,
      show g.left (y'.down.left p) = f.left (y.down.left p) from
        (congrArg (fun r => r.down.left p) he).symm, ← Set.mem_preimage, hfC]
    exact hy ⟨p, rfl⟩
  let W : Subfunctor F :=
    { obj := fun R => {x | ∃ i y, (ι i).app R y = x ∧ Set.range y.down.left ⊆ C i}
      map := fun {R S} φ => by
        rintro _ ⟨i, y, rfl, hy⟩
        refine ⟨i, (schemePointsUlift.{u, w} (Z i)).map φ y,
          NatTrans.naturality_apply (ι i) φ y, ?_⟩
        rintro _ ⟨p, rfl⟩
        exact hy ⟨_, rfl⟩ }
  refine ⟨W, fun R x => ?_, ?_⟩
  · obtain ⟨i, y, rfl⟩ := hex R x
    obtain ⟨ε, hε, hεC⟩ : ∃ ε : R, IsIdempotentElem ε ∧
        (y.down.left ⁻¹' C i : Set (PrimeSpectrum R)) = PrimeSpectrum.basicOpen ε :=
      PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
        ((hC i).preimage y.down.left.continuous)
    refine ⟨Ideal.span {1 - ε}, fun S φ => ?_⟩
    have hmem : F.map φ ((ι i).app R y) ∈ W.obj S ↔
        ∀ p : PrimeSpectrum S, PrimeSpectrum.comap φ.hom.toRingHom p ∈
          (y.down.left ⁻¹' C i : Set (PrimeSpectrum R)) := by
      refine ⟨fun ⟨j, y', hy', hC'⟩ p => ?_, fun h => ⟨i, _,
        NatTrans.naturality_apply (ι i) φ y, ?_⟩⟩
      · exact hindep y' ((schemePointsUlift.{u, w} (Z i)).map φ y)
          (hy'.trans (NatTrans.naturality_apply (ι i) φ y).symm) hC' ⟨p, rfl⟩
      · rintro _ ⟨p, rfl⟩
        exact h p
    refine hmem.trans ⟨fun h' a ha => ?_, fun h p => ?_⟩
    · have h : ∀ p : PrimeSpectrum S,
          PrimeSpectrum.comap φ.hom.toRingHom p ∈ PrimeSpectrum.basicOpen ε :=
        fun p => (Set.ext_iff.1 hεC _).1 (h' p)
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have hu : IsUnit (φ ε) := by
        by_contra hn
        obtain ⟨M, hM, hεM⟩ := exists_max_ideal_of_mem_nonunits hn
        exact h ⟨M, hM.isPrime⟩ hεM
      rw [map_mul, map_sub, map_one,
        hu.mul_left_cancel (((hε.map φ.hom).eq).trans (mul_one _).symm), sub_self, mul_zero]
    · refine (Set.ext_iff.1 hεC _).2 fun hp => ?_
      have h1 := h _ (Ideal.mem_span_singleton_self _)
      rw [map_sub, map_one, sub_eq_zero] at h1
      exact p.2.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ hp))
  · ext x
    refine ⟨fun ⟨i, y, hy, hC'⟩ => hy ▸ (hCs i y).2 (hC' ⟨_, rfl⟩), fun hx => ?_⟩
    obtain ⟨i, y, rfl⟩ := hex _ x
    refine ⟨i, y, rfl, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (congrArg (fun a => y.down.left a) (Subsingleton.elim (α := PrimeSpectrum k) p
      (IsLocalRing.closedPoint k))).symm ▸ (hCs i y).1 hx

end AlgebraicGeometry
