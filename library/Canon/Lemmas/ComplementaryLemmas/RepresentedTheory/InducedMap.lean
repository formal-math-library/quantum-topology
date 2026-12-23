import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.Suspension

/-!
# The map of theories that a map of ring spectra induces

* `ComplementaryLemmas.RepresentedTheory.exists_map_cls`: a map `A → B` of ring spectra that represent
  cohomology theories induces a map `A* → B*`, which sends the class of a map `X → Aₙ` to the class
  of the composite `X → Aₙ → Bₙ`.
-/

universe u

open CategoryTheory Opposite TopPair

namespace ComplementaryLemmas.RepresentedTheory

open MapsOfTheories

variable {A B : RepresentedTheory.{u}} {n : ℕ} {k : ℤ}

/-- The composite with a map of ring spectra. -/
def mapPair (φ : A.spectrum ⟶ B.spectrum) {P : TopPair.{u}} (f : PairMap A.spectrum n P) :
    PairMap B.spectrum n P :=
  ⟨(⟨φ.hom.f n, φ.hom.continuous_f n⟩ : C(_, _)).comp f.1,
    fun y => (congrArg (φ.hom.f n) (f.2 y)).trans (φ.hom.f_base n)⟩

/-- The classes of the composites with a map of ring spectra. -/
def mapClasses (φ : A.spectrum ⟶ B.spectrum) (h : (n : ℤ) = k) :
    Classes B.theory.toCohomologyTheory k (A.spectrum.obj.X n) (A.spectrum.obj.base n) :=
  ⟨fun f => B.cls h (mapPair φ f), fun g _ _ e => B.map_cls h g _ _ fun x =>
    congrArg (φ.hom.f n) (e x)⟩

/-- Suspension commutes with maps of ring spectra. -/
theorem mapPair_suspend (φ : A.spectrum ⟶ B.spectrum) {X : TopCat.{u}}
    (f : PairMap A.spectrum n (incl.obj X)) :
    mapPair φ (A.suspend f) = B.suspend (mapPair φ f) :=
  Subtype.ext (ContinuousMap.ext fun q =>
    (FurtherTheory.underlyingSpectrum.map φ).app_structMap n q.2 (f.1 q.1))

/-- A map of ring spectra induces natural maps in positive degrees. -/
theorem exists_natural_cls (φ : A.spectrum ⟶ B.spectrum) (k : ℤ) :
    ∃ s : Natural A.theory.toCohomologyTheory B.theory.toCohomologyTheory k,
      ∀ {n : ℕ} (h : (n : ℤ) = k), 1 ≤ n → ∀ {P : TopPair.{u}} (f : PairMap A.spectrum n P),
        s.app P (A.cls h f) = B.cls h (mapPair φ f) := by
  by_cases hk : 1 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hk)
    have hn : 1 ≤ n := by exact_mod_cast hk
    obtain ⟨s, hs⟩ := (A.classes rfl).exists_natural (mapClasses φ rfl) (A.exists_cls rfl hn)
      (A.homotopic rfl hn)
    exact ⟨s, fun {m} h _ _ f => by
      obtain rfl : m = n := by exact_mod_cast h
      exact hs f⟩
  · exact ⟨⟨fun _ _ => 0, fun _ _ => (map_zero _).symm, fun _ => rfl⟩, fun h hn => by omega⟩

/-- A map of ring spectra induces a map of the cohomology theories that they represent. -/
theorem exists_map_cls (φ : A.spectrum ⟶ B.spectrum) :
    ∃ t : A.theory.toCohomologyTheory ⟶ B.theory.toCohomologyTheory,
      ∀ {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) {P : TopPair.{u}} (f : PairMap A.spectrum n P)
        (g : PairMap B.spectrum n P), (∀ x, g.1 x = φ.hom.f n (f.1 x)) →
          ((CohomologyTheory.Hom.τ t k).app (op P)).hom (A.cls h f) = B.cls h g := by
  choose s hs using exists_natural_cls φ
  obtain ⟨t, ht, ht'⟩ := Natural.exists_maps 1 s fun k hk => (s k).app_bd (s (k + 1))
    (Natural.app_sus_of_cw fun X hX x => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hk)
      have hn : 1 ≤ n := by exact_mod_cast hk
      obtain ⟨f, rfl⟩ := A.exists_cls rfl hn X hX x
      rw [← A.cls_suspend rfl (by push_cast; rfl), hs _ _ (by omega), hs _ _ hn, mapPair_suspend,
        B.cls_suspend rfl])
  have key {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) {X : TopCat.{u}}
      (f : PairMap A.spectrum n (incl.obj X)) :
      (Natural.ofMaps t k).app (incl.obj X) (A.cls h f) = B.cls h (mapPair φ f) := by
    have h' : ((n + 1 : ℕ) : ℤ) = k + 1 := by omega
    refine (bijective_sus B.theory.toCohomologyTheory k X).1 ?_
    rw [← B.cls_suspend h h', ← mapPair_suspend, ← hs _ h' (by omega), ← ht' _ (by omega),
      A.cls_suspend h h']
    exact (Natural.app_sus (s' := Natural.ofMaps t (k + 1)) (fun P y =>
      congrArg (fun q => q.hom y) (NatTrans.congr_app (ht k) (op P))) X _).symm
  refine ⟨⟨t, ht⟩, fun {n k} h P f g e => ?_⟩
  obtain rfl : mapPair φ f = g := Subtype.ext (ContinuousMap.ext fun x => (e x).symm)
  refine toDouble_injective _ k P (((Natural.ofMaps t k).app_toDouble P _).symm.trans ?_)
  exact (congrArg _ ((A.classes h).toDouble_cls f)).trans ((key h (Classes.extend f)).trans
    ((mapClasses φ h).toDouble_cls f).symm)

end ComplementaryLemmas.RepresentedTheory
