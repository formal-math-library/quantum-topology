/-
Tests for the smooth completion of a curve.
-/
import Canon.AlgebraicSet.SmoothCompletion
import Canon.Lemmas.AlgebraicSet.FunctionFieldPlaces
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.Topology.Irreducible

/-!
# Tests for `AlgebraicSet.smoothCompletion`

* The points of the smooth completion of a field `K` over `k` are exactly the discrete valuation
  rings of `K` that contain `k` and have field of fractions `K`; the closed sets are the whole
  space and the finite sets. A closed point of a regular affine curve with field of rational
  functions `K` is the point given by its local ring.
* The values of the sections that are constant on `U` are the elements of the intersection of
  the rings of the points of `U`; the only section over the empty set is zero; restriction maps
  restrict functions.
* When there are infinitely many places, the space is connected, every section is constant, and
  the restriction maps to nonempty open sets are injective. A function field in one variable, a
  field finitely generated and of transcendence degree one over `k`, or a finite extension of
  `k(T)` with `T` transcendental over `k`, has infinitely many places. When there are finitely
  many places, every function with values in the rings of the points is a section.
* For `K = k(X)`: the global sections are the constants, `X` is a section away from the point at
  infinity and is not a global section, every function regular at a point is a section on a
  neighbourhood of it, and the constants are not the ring of a point.
* A field has an empty smooth completion over itself.
* For an integral scheme `U` over `k`: the space of its smooth completion is that of its field
  of rational functions; the ring of the image of a point `u` is the ring of the rational
  functions that are regular on a neighbourhood of `u`, and such a function is invertible in it
  exactly when it does not vanish at `u`; the map is injective on every affine open subscheme.
  For the spectrum of a Dedekind domain `A` over `k`, such as the affine line, every closed
  point `p` has an image, with ring the fractions with denominator outside `p`, and the images
  are the points at which every element of `A` is regular. The image of the affine line is the
  complement of one point, at which the coordinate has a pole.
-/

namespace AlgebraicSet.SmoothCompletionSanity

open CategoryTheory TopologicalSpace Opposite Place

universe u v

section General

variable (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]

/-! ### The space -/
/-- The closed sets of the smooth completion are the whole space and its finite subsets. -/
theorem isClosed_iff_eq_univ_or_finite (Z : Set (smoothCompletion.ofField k K).carrier) :
    IsClosed Z ↔ Z = Set.univ ∨ Z.Finite :=
  CofiniteTopology.isClosed_iff

/-- Every point of the smooth completion is closed. -/
theorem isClosed_singleton (x : (smoothCompletion.ofField k K).carrier) : IsClosed ({x} : Set _) :=
  (isClosed_iff_eq_univ_or_finite k K _).2 (Or.inr (Set.finite_singleton x))

/-- The points of the smooth completion are the places: each place is one point. -/
theorem toPoint_bijective :
    Function.Bijective (toPoint : Place k K → (smoothCompletion.ofField k K).carrier) :=
  ⟨fun _ _ h => congrArg ofPoint h, fun x => ⟨ofPoint x, rfl⟩⟩

/-- The ring of a point is a discrete valuation ring of `K` that contains `k` and has field of
fractions `K`. -/
theorem isDiscreteValuationRing_ring (x : (smoothCompletion.ofField k K).carrier) :
    IsDiscreteValuationRing (ofPoint x).ring ∧
      (∀ c : k, algebraMap k K c ∈ (ofPoint x).ring) ∧ IsFractionRing (ofPoint x).ring K :=
  ⟨(ofPoint x).isDiscreteValuationRing, (ofPoint x).algebraMap_mem, inferInstance⟩

/-- Every subalgebra of `K` over `k` that is a discrete valuation ring with field of fractions
`K` is the ring of exactly one point of the smooth completion. -/
theorem existsUnique_point_of_subalgebra (R : Subalgebra k K) [IsDiscreteValuationRing R]
    [IsFractionRing R K] :
    ∃! x : (smoothCompletion.ofField k K).carrier, ∀ z : K, z ∈ (ofPoint x).ring ↔ z ∈ R := by
  have hmem : ∀ z : K, z ∈ R ∨ z⁻¹ ∈ R := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hb0 : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (nonZeroDivisors.ne_zero hb)
    rcases ValuationRing.dvd_total a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · right
      by_cases ha0 : algebraMap R K a = 0
      · simp [ha0]
      · have : (algebraMap R K a / algebraMap R K (a * c))⁻¹ = algebraMap R K c := by
          rw [map_mul]
          field_simp
        rw [this]
        exact c.2
    · left
      have : algebraMap R K (b * c) / algebraMap R K b = algebraMap R K c := by
        rw [map_mul]
        field_simp
      rw [this]
      exact c.2
  let O : ValuationSubring K := { R.toSubring with mem_or_inv_mem' := hmem }
  have hO : ∀ z : K, z ∈ O ↔ z ∈ R := fun z => Iff.rfl
  have hdvr : IsDiscreteValuationRing O := ‹IsDiscreteValuationRing R›
  let P : Place k K := ⟨O, fun c => R.algebraMap_mem c, hdvr⟩
  refine ⟨toPoint P, hO, fun y hy => ?_⟩
  have : ofPoint y = P := Place.ext_ring (SetLike.ext fun z => (hy z).trans (hO z).symm)
  rw [← this]
  rfl

/-- The points of a regular affine curve are points of its smooth completion. Let `A ⊆ K` be a
subalgebra over `k` that is a Dedekind domain with field of fractions `K`, as is the coordinate
ring of a regular affine curve with field of rational functions `K`, and let `m` be a nonzero
prime ideal of `A`, a closed point of the curve. Then exactly one point of the smooth
completion has for ring the local ring `A_m`, the fractions `a / s` with `a, s ∈ A` and
`s ∉ m`. -/
theorem existsUnique_point_of_prime (A : Subalgebra k K) [IsDedekindDomain A]
    [IsFractionRing A K] (m : Ideal A) [m.IsPrime] (hm : m ≠ ⊥) :
    ∃! x : (smoothCompletion.ofField k K).carrier, ∀ z : K,
      z ∈ (ofPoint x).ring ↔ ∃ a s : A, s ∉ m ∧ z = (a : K) / (s : K) := by
  let R₀ : Subalgebra A K :=
    Localization.subalgebra.ofField K m.primeCompl m.primeCompl_le_nonZeroDivisors
  have h₀ : IsDiscreteValuationRing R₀ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hm R₀
  let R : Subalgebra k K := R₀.restrictScalars k
  have : IsDiscreteValuationRing R := h₀
  have : IsFractionRing R K := inferInstanceAs (IsFractionRing R₀ K)
  have hR : ∀ z : K, z ∈ R ↔ ∃ a s : A, s ∉ m ∧ z = (a : K) / (s : K) := by
    intro z
    constructor
    · rintro ⟨a, s, hs, rfl⟩
      exact ⟨a, s, hs, (div_eq_mul_inv _ _).symm⟩
    · rintro ⟨a, s, hs, rfl⟩
      exact ⟨a, s, hs, div_eq_mul_inv _ _⟩
  obtain ⟨x, hx, huniq⟩ := existsUnique_point_of_subalgebra k K R
  exact ⟨x, fun z => (hx z).trans (hR z), fun y hy => huniq y fun z => (hy z).trans (hR z).symm⟩

/-- No point has the whole field as its ring. -/
theorem exists_notMem_ring (x : (smoothCompletion.ofField k K).carrier) :
    ∃ z : K, z ∉ (ofPoint x).ring :=
  (ofPoint x).exists_notMem_ring

/-- A field has an empty smooth completion over itself. -/
theorem isEmpty_carrier_self : IsEmpty (smoothCompletion.ofField K K).carrier :=
  ⟨fun x => by
    obtain ⟨z, hz⟩ := exists_notMem_ring K K x
    exact hz (by simpa using (ofPoint x).algebraMap_mem z)⟩

/-! ### The sections -/

/-- The only section over the empty set is zero: the ring of sections is the zero ring. -/
theorem subsingleton_sections_bot :
    Subsingleton ((smoothCompletion.ofField k K).presheaf.obj (op ⊥)) :=
  ⟨fun _ _ => Subtype.ext (funext fun x => (Set.notMem_empty _ x.2).elim)⟩

/-- The value of a section at a point lies in the ring of the point. -/
theorem section_apply_mem {U : Opens (smoothCompletion.ofField k K).carrier}
    (s : (smoothCompletion.ofField k K).presheaf.obj (op U)) (x : U) :
    s.1 x ∈ (ofPoint x.1).ring :=
  s.2.2 x

/-- The values of the sections that are constant on an open set `U` are the elements of the
intersection of the rings of the points of `U`. -/
theorem exists_section_iff {U : Opens (smoothCompletion.ofField k K).carrier} (f : K) :
    (∃ s : (smoothCompletion.ofField k K).presheaf.obj (op U), ∀ x : U, s.1 x = f) ↔
      ∀ x : U, f ∈ (ofPoint x.1).ring := by
  constructor
  · rintro ⟨s, hs⟩ x
    rw [← hs x]
    exact s.2.2 x
  · intro h
    exact ⟨⟨fun _ => f, IsLocallyConstant.const f, h⟩, fun _ => rfl⟩

/-- The restriction maps restrict functions. -/
theorem map_apply {U V : Opens (smoothCompletion.ofField k K).carrier} (h : V ≤ U)
    (s : (smoothCompletion.ofField k K).presheaf.obj (op U)) (x : V) :
    (((smoothCompletion.ofField k K).presheaf.map (homOfLE h).op).hom s).1 x =
      s.1 ⟨x.1, h x.2⟩ :=
  rfl

/-- The constants are sections over every open set. -/
theorem exists_section_algebraMap (U : Opens (smoothCompletion.ofField k K).carrier) (c : k) :
    ∃ s : (smoothCompletion.ofField k K).presheaf.obj (op U),
      ∀ x : U, s.1 x = algebraMap k K c :=
  (exists_section_iff k K (algebraMap k K c)).2 fun x => (ofPoint x.1).algebraMap_mem c

/-! ### Infinitely many places: sections are constant -/

/-- When there are infinitely many places, two nonempty open sets of the smooth completion
meet. -/
theorem inter_nonempty_of_infinite [Infinite (Place k K)]
    {U V : Set (smoothCompletion.ofField k K).carrier} (hU : IsOpen U) (hV : IsOpen V)
    (hUne : U.Nonempty) (hVne : V.Nonempty) : (U ∩ V).Nonempty := by
  have : Infinite (smoothCompletion.ofField k K).carrier :=
    Infinite.of_injective _ (toPoint_bijective k K).1
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hU' : Uᶜ.Finite := by
    rcases (isClosed_iff_eq_univ_or_finite k K _).1 hU.isClosed_compl with h | h
    · exact absurd (Set.compl_univ_iff.1 h) hUne.ne_empty
    · exact h
  have hV' : Vᶜ.Finite := by
    rcases (isClosed_iff_eq_univ_or_finite k K _).1 hV.isClosed_compl with h | h
    · exact absurd (Set.compl_univ_iff.1 h) hVne.ne_empty
    · exact h
  have huniv : (Set.univ : Set (smoothCompletion.ofField k K).carrier) = Uᶜ ∪ Vᶜ := by
    rw [← Set.compl_inter, hne, Set.compl_empty]
  exact Set.infinite_univ (huniv ▸ hU'.union hV')

/-- When there are infinitely many places, the smooth completion is irreducible, hence
connected. -/
theorem connectedSpace_of_infinite [Infinite (Place k K)] :
    ConnectedSpace (smoothCompletion.ofField k K).carrier := by
  have : Nonempty (smoothCompletion.ofField k K).carrier :=
    ⟨toPoint (Classical.arbitrary (Place k K))⟩
  have : PreirreducibleSpace (smoothCompletion.ofField k K).carrier :=
    ⟨fun U V hU hV hUne hVne => by
      rw [Set.univ_inter] at hUne hVne ⊢
      exact inter_nonempty_of_infinite k K hU hV hUne hVne⟩
  have : IrreducibleSpace (smoothCompletion.ofField k K).carrier := ⟨‹_›⟩
  infer_instance

/-- When there are infinitely many places, a section is a constant function: the sections over
a nonempty open set `U` are a copy of the intersection of the rings of the points of `U`. -/
theorem section_apply_eq [Infinite (Place k K)]
    {U : Opens (smoothCompletion.ofField k K).carrier}
    (s : (smoothCompletion.ofField k K).presheaf.obj (op U)) (x y : U) : s.1 x = s.1 y := by
  have hirr : IsPreirreducible (U : Set (smoothCompletion.ofField k K).carrier) := by
    intro V W hV hW hVne hWne
    obtain ⟨z, hz⟩ := inter_nonempty_of_infinite k K (U.2.inter hV) (U.2.inter hW) hVne hWne
    exact ⟨z, hz.1.1, hz.1.2, hz.2.2⟩
  have : PreconnectedSpace U := Subtype.preconnectedSpace hirr.isPreconnected
  have hs : IsLocallyConstant (s.1 : U → K) := s.2.1
  exact @IsLocallyConstant.apply_eq_of_preconnectedSpace U K _ this _ hs x y

/-- When there are infinitely many places, a section is determined by its value at one
point. -/
theorem section_ext [Infinite (Place k K)] {U : Opens (smoothCompletion.ofField k K).carrier}
    (s t : (smoothCompletion.ofField k K).presheaf.obj (op U)) (x : U) (h : s.1 x = t.1 x) :
    s = t :=
  Subtype.ext (funext fun y => by
    rw [section_apply_eq k K s y x, section_apply_eq k K t y x, h])

/-- When there are infinitely many places, the restriction map to a nonempty open set is
injective: it is the inclusion of the intersection of the rings over the larger open set into
the intersection over the smaller. -/
theorem map_injective [Infinite (Place k K)] {U V : Opens (smoothCompletion.ofField k K).carrier}
    (h : V ≤ U) (x : V) :
    Function.Injective ((smoothCompletion.ofField k K).presheaf.map (homOfLE h).op).hom := by
  intro s t hst
  exact section_ext k K s t ⟨x.1, h x.2⟩ (congrArg (fun r => r.1 x) hst)

/-! ### Finitely many places -/

/-- When there are only finitely many places, which does not happen for a function field in one
variable, every function on an open set whose value at each point lies in the ring of the point
is a section. -/
theorem exists_section_of_finite [Finite (Place k K)]
    {U : Opens (smoothCompletion.ofField k K).carrier} (g : U → K)
    (hg : ∀ x : U, g x ∈ (ofPoint x.1).ring) :
    ∃ s : (smoothCompletion.ofField k K).presheaf.obj (op U), ∀ x : U, s.1 x = g x := by
  have hfin : Finite (smoothCompletion.ofField k K).carrier :=
    Finite.of_surjective _ (toPoint_bijective k K).2
  have hopen : ∀ S : Set (smoothCompletion.ofField k K).carrier, IsOpen S := fun S =>
    isClosed_compl_iff.1 ((isClosed_iff_eq_univ_or_finite k K _).2 (Or.inr (Set.toFinite _)))
  refine ⟨⟨g, fun S => ?_, hg⟩, fun _ => rfl⟩
  exact isOpen_induced_iff.2
    ⟨Subtype.val '' (g ⁻¹' S), hopen _, Set.preimage_image_eq _ Subtype.val_injective⟩

/-! ### Function fields in one variable -/

/-- The smooth completion of a function field in one variable has infinitely many points: so it
is for a field `K` that is finitely generated over `k`, as a field, and of transcendence degree
one over `k`. -/
theorem infinite_carrier_of_trdeg_eq_one (hfg : (⊤ : IntermediateField k K).FG)
    (htr : Algebra.trdeg k K = 1) : Infinite (smoothCompletion.ofField k K).carrier :=
  have := infinite_place_of_trdeg_eq_one hfg htr
  Infinite.of_injective _ (toPoint_bijective k K).1

open IntermediateField in
/-- So it is for a field `K` that is a finite extension of `k(T)`, for an element `T` of `K`
transcendental over `k`. -/
theorem infinite_carrier_of_transcendental (T : K) (hT : Transcendental k T)
    [FiniteDimensional k⟮T⟯ K] : Infinite (smoothCompletion.ofField k K).carrier :=
  have := infinite_place_of_transcendental T hT
  Infinite.of_injective _ (toPoint_bijective k K).1

/-- On the smooth completion of a function field in one variable, a section over an open set
`U` is a constant function, with value in the intersection of the rings of the points of `U`:
for a nonempty open set `U` the sections are a copy of this intersection. -/
theorem section_apply_eq_of_trdeg_eq_one (hfg : (⊤ : IntermediateField k K).FG)
    (htr : Algebra.trdeg k K = 1) {U : Opens (smoothCompletion.ofField k K).carrier}
    (s : (smoothCompletion.ofField k K).presheaf.obj (op U)) (x y : U) :
    s.1 x = s.1 y ∧ s.1 x ∈ (ofPoint y.1).ring :=
  have := infinite_place_of_trdeg_eq_one hfg htr
  ⟨section_apply_eq k K s x y, section_apply_eq k K s x y ▸ section_apply_mem k K s y⟩

end General

/-! ### The smooth completion of the field of rational functions -/

section RatFunc

variable (k : Type u) [Field k]

/-- The field `k(X)` is a function field in one variable over `k`, as the source asks: it is
generated over `k`, as a field, by `X`, and its transcendence degree over `k` is one. -/
theorem adjoin_X_eq_top_and_trdeg_ratFunc :
    IntermediateField.adjoin k {(RatFunc.X : RatFunc k)} = ⊤ ∧
      Algebra.trdeg k (RatFunc k) = 1 := by
  refine ⟨RatFunc.adjoin_X, ?_⟩
  have h := trdeg_add_eq k (Polynomial k) (A := RatFunc k)
  have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) :=
    IsLocalization.isAlgebraic (R := Polynomial k) (S := RatFunc k)
      (nonZeroDivisors (Polynomial k))
  rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at h
  exact h.symm

/-- The smooth completion of `k(X)` has infinitely many points. -/
theorem infinite_carrier_ratFunc :
    Infinite (smoothCompletion.ofField k (RatFunc k)).carrier :=
  Infinite.of_injective _ (toPoint_bijective k (RatFunc k)).1

/-- The global sections of the smooth completion of `k(X)` are constants. -/
theorem exists_eq_algebraMap_of_global_section
    (s : (smoothCompletion.ofField k (RatFunc k)).presheaf.obj (op ⊤)) :
    ∃ c : k, ∀ x : (⊤ : Opens (smoothCompletion.ofField k (RatFunc k)).carrier),
      s.1 x = algebraMap k (RatFunc k) c := by
  let x₀ : (⊤ : Opens (smoothCompletion.ofField k (RatFunc k)).carrier) :=
    ⟨toPoint (placeInfty k), trivial⟩
  have h : ∀ P : Place k (RatFunc k), s.1 x₀ ∈ P.ring := fun P => by
    have h1 := section_apply_mem k (RatFunc k) s ⟨toPoint P, trivial⟩
    rwa [section_apply_eq k (RatFunc k) s ⟨toPoint P, trivial⟩ x₀] at h1
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_forall_mem_ring _ h
  exact ⟨c, fun x => by rw [section_apply_eq k (RatFunc k) s x x₀, hc]⟩

/-- The variable `X` is a section of the smooth completion of `k(X)` over the complement of the
point at infinity. -/
theorem exists_section_X :
    ∃ U : Opens (smoothCompletion.ofField k (RatFunc k)).carrier,
      (∀ x, x ∈ U ↔ x ≠ toPoint (placeInfty k)) ∧
        ∃ s : (smoothCompletion.ofField k (RatFunc k)).presheaf.obj (op U),
          ∀ x : U, s.1 x = RatFunc.X := by
  refine ⟨⟨{toPoint (placeInfty k)}ᶜ, (isClosed_singleton k (RatFunc k) _).isOpen_compl⟩,
    fun x => Iff.rfl, ?_⟩
  refine (exists_section_iff k (RatFunc k) RatFunc.X).2 fun x => ?_
  exact X_mem_ring_of_ne_placeInfty fun h => x.2 (congrArg toPoint h)

/-- The variable `X` is not a global section of the smooth completion of `k(X)`: it has a pole
at infinity. -/
theorem not_exists_global_section_X :
    ¬ ∃ s : (smoothCompletion.ofField k (RatFunc k)).presheaf.obj (op ⊤),
      ∀ x : (⊤ : Opens (smoothCompletion.ofField k (RatFunc k)).carrier), s.1 x = RatFunc.X := by
  rintro ⟨s, hs⟩
  have h := section_apply_mem k (RatFunc k) s ⟨toPoint (placeInfty k), trivial⟩
  rw [hs] at h
  exact X_notMem_ring_placeInfty h

/-- The local ring at a point of the smooth completion of `k(X)` is the ring of the point: every
rational function in the ring of a point is a section over an open neighbourhood of it. -/
theorem exists_section_of_mem_ring (x : (smoothCompletion.ofField k (RatFunc k)).carrier)
    (f : RatFunc k) (hf : f ∈ (ofPoint x).ring) :
    ∃ U : Opens (smoothCompletion.ofField k (RatFunc k)).carrier, x ∈ U ∧
      ∃ s : (smoothCompletion.ofField k (RatFunc k)).presheaf.obj (op U), ∀ y : U, s.1 y = f := by
  have hfin :
      {y : (smoothCompletion.ofField k (RatFunc k)).carrier | f ∉ (ofPoint y).ring}.Finite :=
    ((finite_setOf_notMem_ring f).image toPoint).subset fun y hy => ⟨ofPoint y, hy, rfl⟩
  have hopen :
      IsOpen {y : (smoothCompletion.ofField k (RatFunc k)).carrier | f ∈ (ofPoint y).ring} :=
    isClosed_compl_iff.1 ((isClosed_iff_eq_univ_or_finite k (RatFunc k) _).2 (Or.inr hfin))
  exact ⟨⟨_, hopen⟩, hf, (exists_section_iff k (RatFunc k) f).2 fun y => y.2⟩

/-- The ring of a point of the smooth completion of `k(X)` is larger than the constants. -/
theorem exists_mem_ring_notMem_range (x : (smoothCompletion.ofField k (RatFunc k)).carrier) :
    ∃ f ∈ (ofPoint x).ring, f ∉ Set.range (algebraMap k (RatFunc k)) := by
  have hX : ∀ c : k, (RatFunc.X : RatFunc k) ≠ algebraMap k (RatFunc k) c := by
    intro c h
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X] at h
    exact Polynomial.X_ne_C c (IsFractionRing.injective (Polynomial k) (RatFunc k) h)
  rcases (ofPoint x).ring.mem_or_inv_mem RatFunc.X with h | h
  · exact ⟨_, h, fun ⟨c, hc⟩ => hX c hc.symm⟩
  · refine ⟨_, h, fun ⟨c, hc⟩ => ?_⟩
    have h1 : (RatFunc.X : RatFunc k) * algebraMap k (RatFunc k) c = 1 := by
      rw [hc, mul_inv_cancel₀ RatFunc.X_ne_zero]
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_mul,
      ← map_one (algebraMap (Polynomial k) (RatFunc k))] at h1
    exact Polynomial.not_isUnit_X
      (IsUnit.of_mul_eq_one _ (IsFractionRing.injective (Polynomial k) (RatFunc k) h1))

/-- The smooth completion of `k(X)` is connected. -/
theorem connectedSpace_ratFunc :
    ConnectedSpace (smoothCompletion.ofField k (RatFunc k)).carrier :=
  connectedSpace_of_infinite k (RatFunc k)

end RatFunc

/-! ### The smooth completion of an integral scheme over a field -/

section Curve

open AlgebraicGeometry

variable {k : Type u} [Field k] {U : Scheme.{u}} [IsIntegral U]
  (f : U ⟶ Spec (CommRingCat.of k))

/-- The space of the smooth completion of `U` is the smooth completion of the field of rational
functions of `U`, in which a constant `c` of `k` is the germ at the generic point of the
function on `U` that the structure morphism makes of `c`. -/
theorem exists_algebra_smoothCompletion_fst_eq :
    ∃ inst : Algebra k U.functionField,
      (∀ c : k, @algebraMap k U.functionField _ _ inst c =
        U.presheaf.germ ⊤ (genericPoint U) (Opens.mem_top _)
          (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) ∧
      (smoothCompletion f).1 = @smoothCompletion.ofField k U.functionField _ _ inst :=
  ⟨functionFieldAlgebra f, fun _ => rfl, rfl⟩

/-- The ring of the image of a point `u` in the smooth completion is the ring of the rational
functions that are regular at `u`: the germs of the functions on the open neighbourhoods
of `u`. -/
theorem mem_ring_smoothCompletion_snd_iff
    (u : {u : U // IsDiscreteValuationRing (U.presheaf.stalk u)}) (x : U.functionField) :
    letI := functionFieldAlgebra f
    x ∈ (ofPoint ((smoothCompletion f).2 u)).ring ↔
      ∃ (V : U.Opens) (hu : u.1 ∈ V) (s : Γ(U, V)),
        @Scheme.germToFunctionField U _ V ⟨⟨u.1, hu⟩⟩ s = x := by
  have := u.2
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨V, hu, s, rfl⟩ := U.presheaf.exists_germ_eq a
    have : Nonempty V := ⟨⟨u.1, hu⟩⟩
    exact ⟨V, hu, s, (Scheme.algebraMap_germ_eq_germToFunctionField U hu s).symm⟩
  · rintro ⟨V, hu, s, rfl⟩
    have : Nonempty V := ⟨⟨u.1, hu⟩⟩
    exact ⟨U.presheaf.germ V u.1 hu s, Scheme.algebraMap_germ_eq_germToFunctionField U hu s⟩

/-- The image of a point `u` in the smooth completion is centred at `u`: a function regular on
a neighbourhood of `u` is invertible in the ring of the image of `u` exactly when it does not
vanish at `u`. -/
theorem mem_basicOpen_iff_exists_mem_ring
    (u : {u : U // IsDiscreteValuationRing (U.presheaf.stalk u)}) (V : U.Opens)
    (hu : u.1 ∈ V) (s : Γ(U, V)) :
    letI := functionFieldAlgebra f
    u.1 ∈ U.basicOpen s ↔
      ∃ y ∈ (ofPoint ((smoothCompletion f).2 u)).ring,
        y * @Scheme.germToFunctionField U _ V ⟨⟨u.1, hu⟩⟩ s = 1 := by
  have := u.2
  have : Nonempty V := ⟨⟨u.1, hu⟩⟩
  rw [Scheme.mem_basicOpen _ s u.1 hu]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_left_inv
    refine ⟨algebraMap (U.presheaf.stalk u.1) U.functionField b, ⟨b, rfl⟩, ?_⟩
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField U hu s, ← map_mul, hb, map_one]
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField U hu s, ← map_mul] at h
    have h1 : a * U.presheaf.germ V u.1 hu s = 1 :=
      IsFractionRing.injective (U.presheaf.stalk u.1) U.functionField (by rw [h, map_one])
    exact IsUnit.of_mul_eq_one a (by rw [mul_comm]; exact h1)

/-- The map from `U` to its smooth completion is injective on every affine open subscheme. -/
theorem smoothCompletion_snd_injOn {V : U.Opens} (hV : IsAffineOpen V)
    (u u' : {u : U // IsDiscreteValuationRing (U.presheaf.stalk u)}) (hu : u.1 ∈ V)
    (hu' : u'.1 ∈ V) (h : (smoothCompletion f).2 u = (smoothCompletion f).2 u') : u = u' := by
  have key : ∀ v v' : {u : U // IsDiscreteValuationRing (U.presheaf.stalk u)}, v.1 ∈ V →
      v'.1 ∈ V → (smoothCompletion f).2 v = (smoothCompletion f).2 v' →
        ∀ W : Set U, IsOpen W → v.1 ∈ W → v'.1 ∈ W := by
    intro v v' hv hv' hvv W hW hvW
    obtain ⟨s, hsW, hvs⟩ := hV.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨v.1, hvW⟩ hv
    obtain ⟨y, hy, hys⟩ := (mem_basicOpen_iff_exists_mem_ring f v V hv s).1 hvs
    rw [hvv] at hy
    exact hsW ((mem_basicOpen_iff_exists_mem_ring f v' V hv' s).2 ⟨y, hy, hys⟩)
  exact Subtype.ext ((inseparable_iff_forall_isOpen.2 fun W hW =>
    ⟨key u u' hu hu' h W hW, key u' u hu' hu h.symm W hW⟩).eq)

end Curve

/-! ### A regular affine curve -/

section Dedekind

open AlgebraicGeometry

variable (k : Type u) [Field k] (A : Type u) [CommRing A]

/-- The rational function on the spectrum of a domain `A` that an element of `A` is: the germ at
the generic point of the function that it gives on the spectrum. -/
noncomputable def coordinate [IsDomain A] : A →+* (Spec (CommRingCat.of A)).functionField :=
  ((Spec (CommRingCat.of A)).presheaf.germ ⊤ (genericPoint _) (Opens.mem_top _)).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

/-- Distinct elements of a domain are distinct rational functions on its spectrum. -/
theorem coordinate_injective [IsDomain A] : Function.Injective (coordinate A) :=
  (germ_injective_of_isIntegral _ _ _).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv).1

set_option backward.isDefEq.respectTransparency.types false in
/-- Every rational function on the spectrum of a domain is a fraction of elements of the
domain. -/
theorem exists_mul_coordinate_eq [IsDomain A] (x : (Spec (CommRingCat.of A)).functionField) :
    ∃ a s : A, s ≠ 0 ∧ x * coordinate A s = coordinate A a := by
  let _ : Algebra A (Spec (CommRingCat.of A)).functionField := (coordinate A).toAlgebra
  have hfrac : IsFractionRing A (Spec (CommRingCat.of A)).functionField :=
    functionField_isFractionRing_of_affine (CommRingCat.of A)
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
  exact ⟨a, s.1, nonZeroDivisors.ne_zero s.2, IsLocalization.mk'_spec _ a s⟩

variable [IsDedekindDomain A] [Algebra k A]

set_option backward.isDefEq.respectTransparency.types false in
/-- A regular affine curve and its smooth completion. Let `A` be a Dedekind domain over `k`, as
is the coordinate ring `k[X]` of the affine line, and `p` a closed point of its spectrum, a
nonzero prime ideal. Then the local ring at `p` is a discrete valuation ring, so that `p` has an
image in the smooth completion, and the ring of this image is the ring of the fractions `a / s`
with `a, s ∈ A` and `s ∉ p`. -/
theorem exists_smoothCompletion_snd_of_isDedekindDomain (p : PrimeSpectrum A) (hp : p.asIdeal ≠ ⊥) :
    letI := functionFieldAlgebra (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    ∃ u : {u : ↥(Spec (CommRingCat.of A)) //
        IsDiscreteValuationRing ((Spec (CommRingCat.of A)).presheaf.stalk u)},
      u.1 = p ∧ ∀ x : (Spec (CommRingCat.of A)).functionField,
        x ∈ (ofPoint
            ((smoothCompletion (Spec.map (CommRingCat.ofHom (algebraMap k A)))).2 u)).ring ↔
          ∃ a s : A, s ∉ p.asIdeal ∧ x * coordinate A s = coordinate A a := by
  let R : CommRingCat.{u} := CommRingCat.of A
  let q : ↥(Spec R) := p
  let _ : Algebra A ((Spec R).presheaf.stalk q) := StructureSheaf.stalkAlgebra A p
  have hloc : IsLocalization.AtPrime ((Spec R).presheaf.stalk q) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A p
  have hdvr : IsDiscreteValuationRing ((Spec R).presheaf.stalk q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp _
  have htower : ∀ a : A, algebraMap ((Spec R).presheaf.stalk q) (Spec R).functionField
      (algebraMap A ((Spec R).presheaf.stalk q) a) = coordinate A a := by
    intro a
    change ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ q (Opens.mem_top _) ≫
      (Spec R).presheaf.stalkSpecializes _).hom a = _
    rw [TopCat.Presheaf.germ_stalkSpecializes]
    rfl
  refine ⟨⟨q, hdvr⟩, rfl, fun x => ?_⟩
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl y
    refine ⟨a, s.1, s.2, ?_⟩
    rw [← htower, ← htower, ← map_mul, IsLocalization.mk'_spec]
  · rintro ⟨a, s, hs, h⟩
    refine ⟨IsLocalization.mk' _ a (⟨s, hs⟩ : p.asIdeal.primeCompl), ?_⟩
    have hs0 : coordinate A s ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (coordinate_injective A)]
      rintro rfl
      exact hs (zero_mem _)
    apply mul_right_cancel₀ hs0
    rw [h, ← htower, ← htower, ← map_mul, IsLocalization.mk'_spec]

set_option backward.isDefEq.respectTransparency.types false in
/-- The image of a regular affine curve in its smooth completion. For a Dedekind domain `A`
over `k`, the points of the smooth completion that are images of points of the spectrum of `A`
are those at which every element of `A` is regular. -/
theorem exists_smoothCompletion_snd_eq_iff
    (P : (smoothCompletion (Spec.map (CommRingCat.ofHom (algebraMap k A)))).1) :
    letI := functionFieldAlgebra (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (∃ u, (smoothCompletion (Spec.map (CommRingCat.ofHom (algebraMap k A)))).2 u = P) ↔
      ∀ a : A, coordinate A a ∈ (ofPoint P).ring := by
  let _ := functionFieldAlgebra (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  constructor
  · rintro ⟨u, rfl⟩ a
    exact (mem_ring_smoothCompletion_snd_iff _ u _).2
      ⟨⊤, Opens.mem_top _, (Scheme.ΓSpecIso (CommRingCat.of A)).inv a, rfl⟩
  · intro hA
    -- the centre of the place on the spectrum
    let φ : A →+* (ofPoint P).ring := (coordinate A).codRestrict (ofPoint P).ring.toSubring hA
    let p : PrimeSpectrum A := ⟨Ideal.comap φ (IsLocalRing.maximalIdeal (ofPoint P).ring),
      Ideal.comap_isPrime _ _⟩
    have hunit : ∀ s : A, s ∉ p.asIdeal → (coordinate A s)⁻¹ ∈ (ofPoint P).ring := by
      intro s hs
      have h1 : IsUnit (φ s) := by
        by_contra h
        exact hs ((IsLocalRing.mem_maximalIdeal _).2 h)
      obtain ⟨b, hb⟩ := h1.exists_right_inv
      have h2 : coordinate A s * (b : (Spec (CommRingCat.of A)).functionField) = 1 :=
        congrArg Subtype.val hb
      rw [inv_eq_of_mul_eq_one_right h2]
      exact b.2
    have hfrac : ∀ (x : (Spec (CommRingCat.of A)).functionField) (a s : A), s ∉ p.asIdeal →
        x * coordinate A s = coordinate A a → x ∈ (ofPoint P).ring := by
      intro x a s hs h
      have hs0 : coordinate A s ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (coordinate_injective A)]
        rintro rfl
        exact hs (zero_mem _)
      have hx : x = coordinate A a * (coordinate A s)⁻¹ := by
        rw [← h, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
      rw [hx]
      exact mul_mem (hA a) (hunit s hs)
    have hp : p.asIdeal ≠ ⊥ := by
      intro hbot
      obtain ⟨z, hz⟩ := (ofPoint P).exists_notMem_ring
      obtain ⟨a, s, hs, h⟩ := exists_mul_coordinate_eq A z
      exact hz (hfrac z a s (by rw [hbot]; exact hs) h)
    obtain ⟨u, hu, hring⟩ := exists_smoothCompletion_snd_of_isDedekindDomain k A p hp
    refine ⟨u, ?_⟩
    have hle : (ofPoint ((smoothCompletion
        (Spec.map (CommRingCat.ofHom (algebraMap k A)))).2 u)).ring ≤ (ofPoint P).ring := by
      intro x hx
      obtain ⟨a, s, hs, h⟩ := (hring x).1 hx
      exact hfrac x a s hs h
    exact congrArg toPoint (Place.eq_of_ring_le hle)

end Dedekind

/-! ### The affine line -/

section Line

open AlgebraicGeometry Polynomial

variable (k : Type u) [Field k]

set_option backward.isDefEq.respectTransparency.types false in
/-- In the field of rational functions of the spectrum of a `k`-algebra `A` that is a domain, a
constant of `k` is the rational function of its image in `A`. -/
theorem algebraMap_functionField_eq_coordinate (A : Type u) [CommRing A] [IsDomain A]
    [Algebra k A] (c : k) :
    @algebraMap k (Spec (CommRingCat.of A)).functionField _ _
      (functionFieldAlgebra (Spec.map (CommRingCat.ofHom (algebraMap k A)))) c =
      coordinate A (algebraMap k A c) := by
  change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop ≫
      (Spec (CommRingCat.of A)).presheaf.germ ⊤ (genericPoint _) (Opens.mem_top _)).hom c = _
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The affine line in its smooth completion: exactly one point of the smooth completion of the
spectrum of `k[X]` is not the image of a point of the line, the point at infinity, at which
the coordinate `X` has a pole. So the image of the line is the complement of a point, an open
set. -/
theorem existsUnique_forall_smoothCompletion_snd_ne :
    ∃! P : (smoothCompletion (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))).1,
      ∀ u, (smoothCompletion (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))).2 u ≠ P := by
  let _ := functionFieldAlgebra (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
  -- the field of rational functions of the line is a copy of `k(X)`
  let φ : RatFunc k →+* (Spec (CommRingCat.of k[X])).functionField :=
    IsFractionRing.lift (coordinate_injective k[X])
  have hφ : ∀ a : k[X], φ (algebraMap k[X] (RatFunc k) a) = coordinate k[X] a := fun a =>
    IsFractionRing.lift_algebraMap _ a
  let _ : Algebra (RatFunc k) (Spec (CommRingCat.of k[X])).functionField := φ.toAlgebra
  have : IsScalarTower k (RatFunc k) (Spec (CommRingCat.of k[X])).functionField :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [algebraMap_functionField_eq_coordinate, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
      exact (hφ _).symm
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨a, s, hs, h⟩ := exists_mul_coordinate_eq k[X] x
    have hs0 : coordinate k[X] s ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (coordinate_injective k[X])]
    refine ⟨algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) s, ?_⟩
    rw [map_div₀, hφ, hφ, ← h, mul_div_assoc, div_self hs0, mul_one]
  have : Module.Finite (RatFunc k) (Spec (CommRingCat.of k[X])).functionField :=
    Module.Finite.of_surjective
      (Algebra.linearMap (RatFunc k) (Spec (CommRingCat.of k[X])).functionField) hsurj
  -- a point is outside the image exactly when `X` has a pole at it
  have hiff : ∀ P : (smoothCompletion (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))).1,
      (∀ u, (smoothCompletion (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))).2 u ≠ P) ↔
        coordinate k[X] X ∉ (ofPoint P).ring := by
    intro P
    rw [← not_exists, exists_smoothCompletion_snd_eq_iff k k[X] P]
    refine not_congr ⟨fun h => h X, fun h a => ?_⟩
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine mul_mem ?_ (pow_mem h n)
      have hc := (ofPoint P).algebraMap_mem c
      rwa [algebraMap_functionField_eq_coordinate] at hc
  -- such a point lies over the place at infinity of `k(X)`
  have hinfty : ∀ Q : Place k (Spec (CommRingCat.of k[X])).functionField,
      coordinate k[X] X ∉ Q.ring → Q.ring.comap φ = (placeInfty k).ring := by
    intro Q hQ
    obtain ⟨R, hR⟩ := Q.exists_ring_eq_comap_of_surjective (F := RatFunc k) hsurj
    have hX : (RatFunc.X : RatFunc k) ∉ R.ring := by
      rw [hR, ValuationSubring.mem_comap]
      change ¬ φ RatFunc.X ∈ Q.ring
      rwa [← RatFunc.algebraMap_X, hφ]
    have hRinf : R = placeInfty k := by
      by_contra hne
      exact hX (X_mem_ring_of_ne_placeInfty hne)
    exact hR.symm.trans (congrArg Place.ring hRinf)
  obtain ⟨Q, hQ⟩ := (placeInfty k).exists_comap_eq
    (K := (Spec (CommRingCat.of k[X])).functionField)
  have hQX : coordinate k[X] X ∉ Q.ring := by
    intro h1
    rw [← hφ, RatFunc.algebraMap_X] at h1
    have h2 : (RatFunc.X : RatFunc k) ∈ (placeInfty k).ring := by
      rw [← hQ]
      exact h1
    exact X_notMem_ring_placeInfty h2
  refine ⟨toPoint Q, (hiff (toPoint Q)).2 hQX, fun P hP => ?_⟩
  have h1 := hinfty (ofPoint P) ((hiff P).1 hP)
  have h2 : (ofPoint P).ring = Q.ring := by
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, h1]
    exact (hQ ▸ Iff.rfl : x ∈ (placeInfty k).ring ↔ x ∈ Q.ring.comap φ)
  exact congrArg toPoint (Place.ext_ring h2)

end Line

end AlgebraicSet.SmoothCompletionSanity
