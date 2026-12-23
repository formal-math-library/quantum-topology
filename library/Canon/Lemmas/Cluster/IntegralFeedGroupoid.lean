/-
The saturated coordinate groupoid of a feed with integral multipliers.
-/
import Canon.Cluster.QuantumXVariety
import Canon.Lemmas.CategoryTheory.PresentedSubcategory
import Canon.Lemmas.Cluster.RepresentativeFeeds

/-!
# The groupoid of the feeds with integral multipliers

The feeds of Fock and Goncharov have positive integers as multipliers, those of
`Cluster.SaturatedCoordinateGroupoid` positive rational numbers.  For a feed `i` with integral
multipliers this makes no difference: the groupoid of `i` is presented by the mutations and the
isomorphisms between the feeds with integral multipliers that are equivalent to `i`.

## Main results

* `Cluster.SaturatedCoordinateGroupoid.exists_isEquivalence_integral`
-/

universe u

open CategoryTheory

namespace Cluster.SaturatedCoordinateGroupoid

/-- The feeds with integral multipliers that are equivalent to `i`. -/
def IntegralFeed (i : Σ I : FintypeCat.{u}, Feed I) : Type (u + 1) :=
  {f : Σ I : FintypeCat.{u}, Feed I //
    IsEquivalent ⟨i.1, i.2.toRationalFeed⟩ ⟨f.1, f.2.toRationalFeed⟩}

variable {i : Σ I : FintypeCat.{u}, Feed I}

/-- The arrows between the feeds with integral multipliers that are equivalent to `i`: the feed
isomorphisms and the mutations. -/
instance : Quiver (IntegralFeed i) :=
  ⟨fun f g => FeedStep ⟨f.1.1, f.1.2.toRationalFeed⟩ ⟨g.1.1, g.1.2.toRationalFeed⟩⟩

namespace IntegralFeed

/-- The feeds with integral multipliers that are equivalent to `i`, among all feeds. -/
def inclusion : IntegralFeed i ⥤q IndexedFeed.{u} where
  obj f := ⟨f.1.1, f.1.2.toRationalFeed⟩
  map f := f

variable (i) in
/-- The relations between the mutations and the isomorphisms of the feeds with integral multipliers
that are equivalent to `i`. -/
def Rel : HomRel (Paths (IntegralFeed i)) := fun _ _ p q =>
  SaturatedRel ((Cat.freeMap inclusion).map p) ((Cat.freeMap inclusion).map q)

/-- A feed with integral multipliers is determined by its matrix and its multipliers as rational
numbers. -/
theorem inclusion_injective : Function.Injective (inclusion (i := i)).obj := by
  rintro ⟨⟨I, f⟩, hf⟩ ⟨⟨J, g⟩, hg⟩ h
  obtain rfl : I = J := congrArg Sigma.fst h
  have h : f.toRationalFeed = g.toRationalFeed := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨ε, d, h₁, h₂⟩ := f
  obtain ⟨ε', d', h₁', h₂'⟩ := g
  obtain rfl : ε = ε' := congrArg RationalFeed.ε h
  obtain rfl : d = d' := funext fun k => Nat.cast_injective (congrFun (congrArg RationalFeed.d h) k)
  rfl

/-- The mutations of a feed with integral multipliers, and the feeds isomorphic to it, have integral
multipliers. -/
theorem star_inclusion_bijective (x : IntegralFeed i) :
    Function.Bijective (inclusion.star x) := by
  constructor
  · rintro ⟨y, e⟩ ⟨z, e'⟩ h
    obtain rfl : y = z := inclusion_injective (congrArg Sigma.fst h)
    exact congrArg (Sigma.mk y) (eq_of_heq (Sigma.mk.inj h).2)
  · rintro ⟨g, e⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : x.1.1 ≃ g.1, ∀ a, g.2.d (σ a) = x.1.2.d a := by
      obtain ⟨σ, h⟩ | ⟨⟨k, μ⟩, h⟩ := e
      exacts [⟨σ, h.2⟩, ⟨μ, h.1⟩]
    have hd (b : g.1) : ((x.1.2.d (σ.symm b) : ℕ) : ℚ) = g.2.d b := by
      rw [← hσ, σ.apply_symm_apply]
    let f : Feed g.1 :=
      ⟨g.2.ε, fun b => x.1.2.d (σ.symm b), fun _ => x.1.2.d_pos _, fun a b => by
        rw [hd, hd]; exact g.2.skew a b⟩
    obtain ⟨y, rfl⟩ : ∃ y : IntegralFeed i, inclusion.obj y = g := by
      have hf : (⟨g.1, f.toRationalFeed⟩ : IndexedFeed.{u}) = g :=
        Sigma.ext rfl (heq_of_eq (RationalFeed.ext rfl (funext hd)))
      refine ⟨⟨⟨g.1, f⟩, ?_⟩, hf⟩
      change IsEquivalent _ ⟨g.1, f.toRationalFeed⟩
      rw [hf]
      exact x.2.map (· ≫ (Paths.of IndexedFeed.{u}).map e)
    exact ⟨⟨y, e⟩, rfl⟩

end IntegralFeed

open IntegralFeed

/-- **The saturated coordinate groupoid of a feed `i` with integral multipliers.**  Let `Ĝ'` be the
groupoid presented by the mutations and the isomorphisms between the feeds with integral multipliers
that are equivalent to `i`.  The functor that sends a class of feeds to its representative is an
equivalence from the saturated coordinate groupoid of `i` to `Ĝ'`. -/
theorem exists_isEquivalence_integral (i : Σ I : FintypeCat.{u}, Feed I) :
    ∃ F : SaturatedCoordinateGroupoid ⟨i.1, i.2.toRationalFeed⟩ ⥤ Quotient (IntegralFeed.Rel i),
      F.IsEquivalence ∧ ∀ c, inclusion.obj (F.obj c).as = representative c := by
  obtain ⟨G, _, _, hG⟩ := Quotient.exists_full_faithful_paths (r := IntegralFeed.Rel i)
    inclusion inclusion_injective star_inclusion_bijective fun _ _ _ _ => Iff.rfl
  -- the representative of a class has integral multipliers
  have hr (c : SaturatedCoordinateGroupoid ⟨i.1, i.2.toRationalFeed⟩) :
      ∃ x : IntegralFeed i, inclusion.obj x = representative c := by
    obtain ⟨p⟩ := (Quotient.out (s := isomorphic _) c).2
    obtain ⟨⟨y, _⟩, h⟩ :=
      (inclusion.pathStar_bijective star_inclusion_bijective ⟨i, ⟨𝟙 _⟩⟩).2 ⟨_, p⟩
    exact ⟨y, congrArg Sigma.fst h⟩
  choose s hs using hr
  let T : SaturatedCoordinateGroupoid ⟨i.1, i.2.toRationalFeed⟩ ⥤ SaturatedModularGroupoid.{u} :=
    inducedFunctor _
  have hT : T.FullyFaithful := fullyFaithfulInducedFunctor _
  have hG (x : IntegralFeed i) : G.obj ⟨x⟩ = SaturatedModularGroupoid.of (inclusion.obj x) :=
    Functor.congr_obj hG x
  have hs' (c) : G.obj ⟨s c⟩ = T.obj c := (hG _).trans (congrArg SaturatedModularGroupoid.of (hs c))
  let F : SaturatedCoordinateGroupoid ⟨i.1, i.2.toRationalFeed⟩ ⥤ Quotient (IntegralFeed.Rel i) :=
    { obj := fun c => ⟨s c⟩
      map := fun {c c'} φ => G.preimage (eqToHom (hs' c) ≫ T.map φ ≫ eqToHom (hs' c').symm)
      map_id := fun c => G.map_injective (by simp)
      map_comp := fun φ ψ => G.map_injective (by simp) }
  have : F.Faithful := by
    refine ⟨fun {c c'} φ ψ h => ?_⟩
    have := congrArg G.map h
    simp only [F, Functor.map_preimage] at this
    exact hT.map_injective ((cancel_mono _).1 ((cancel_epi _).1 this))
  have : F.Full := ⟨fun {c c'} ψ =>
    ⟨hT.preimage (eqToHom (hs' c).symm ≫ G.map ψ ≫ eqToHom (hs' c')),
      G.map_injective (by simp [F])⟩⟩
  have : F.EssSurj := by
    refine ⟨fun ⟨x⟩ => ?_⟩
    let c : SaturatedCoordinateGroupoid ⟨i.1, i.2.toRationalFeed⟩ :=
      Quotient.mk (isomorphic _) ⟨inclusion.obj x, x.2⟩
    obtain ⟨σ, h⟩ := Quotient.exact (Quotient.out_eq c)
    obtain ⟨e⟩ := SaturatedModularGroupoid.nonempty_iso h
    exact ⟨c, ⟨G.preimageIso (eqToIso (hs' c) ≪≫ e ≪≫ eqToIso (hG x).symm)⟩⟩
  exact ⟨F, {}, hs⟩

end Cluster.SaturatedCoordinateGroupoid
