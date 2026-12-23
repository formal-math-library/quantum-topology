import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.LanglandsStatement.Hecke.PuncturedAt
import Canon.Lemmas.LanglandsTheory.CartanPosition.Functions
import Canon.Lemmas.LanglandsTheory.PuncturedDiscGraphs
import Canon.Lemmas.LanglandsTheory.PuncturedDiscLaurent
import Canon.Lemmas.LanglandsTheory.PuncturedDiscMaps
import Canon.Lemmas.LanglandsTheory.PuncturedDiscTwoPoints
import Mathlib.Algebra.Field.Rat

/-!
# Tests for functions on punctured discs

With nothing punctured one has the disc, with everything punctured the punctured disc around the
tuple, restrictions extend those of discs, and a puncture cannot be filled in by a restriction.
The open removed is the inverse image of the union of the graphs of the punctured points.
Every part of the points may be punctured, and different points may meet.
Every map is a change of algebra followed by an inclusion of discs, and over a field the maps are
all the inclusions of punctured discs.
For a point in place of the curve, puncturing the only point leaves nothing; of two separate
points, puncturing one removes something and leaves something.  At a point of a smooth projective
curve one finds the power series, and the Laurent series once the point is punctured.

The algebra of the test scheme maps to the functions along the canonical map of the disc to `X_R`.
It injects when nothing is punctured, maps to zero when nothing is left, and consists of the
constants among the power and the Laurent series.
-/

namespace LanglandsStatement.PuncturedDiscData.Sanity

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (D : PuncturedDiscData X)

/-- With nothing punctured the open is the whole disc. -/
theorem puncturedAt_eq_top (h : D.punctured = ∅) :
    puncturedAt D.tuple D.puncturedLabels = ⊤ := by
  refine eq_top_iff.2 fun q _ hq => ?_
  obtain ⟨p, hp, -⟩ := Set.mem_iUnion₂.1 hq
  change p.1 ∈ D.punctured at hp
  rw [h] at hp
  cases hp

/-- With everything punctured the open is the punctured disc around the tuple. -/
theorem puncturedAt_eq_puncturedDisc (h : D.punctured = D.points) :
    (puncturedAt D.tuple D.puncturedLabels : Set (Spec (discRing D.tuple))) =
      (puncturedDisc D.tuple : Set (affineDisc D.tuple)) := by
  refine congrArg compl (Set.ext fun q => ?_)
  change PrimeSpectrum (discRing D.tuple) at q
  change q ∈ _ ↔ (discKer D.tuple 0 : Set (discRing D.tuple)) ⊆ (q.asIdeal : Set _)
  constructor
  · intro hq
    obtain ⟨p, -, hz⟩ := Set.mem_iUnion₂.1 hq
    refine Set.Subset.trans (fun r hr => ?_) hz
    change r ∈ pointDiscIdeal D.tuple p
    rw [pointDiscIdeal, Ideal.mem_comap, (mem_discKer D.tuple).1 hr]
    exact zero_mem _
  · intro hq
    obtain ⟨p, -, hp⟩ := q.isPrime.prod_le.1 ((prod_pointDiscIdeal_le D.tuple).trans hq)
    exact Set.mem_iUnion₂.2 ⟨p, (show p.1 ∈ D.punctured by rw [h]; exact p.2), hp⟩

/-- **The punctured open is the part of the disc over the complement of the union of the graphs of
the punctured points** in `X_R`, for the canonical map of the disc to `X_R`. -/
theorem puncturedAt_eq_preimage
    {i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom}
    (hi : IsDiscInclusion D.tuple i) :
    puncturedAt D.tuple D.puncturedLabels =
      i ⁻¹ᵁ graphsComplementOpens (fun p : {p // p ∈ D.punctured} => p.1) := by
  let φ : {p // p ∈ D.punctured} → {p // p ∈ D.points} :=
    fun p => ⟨p.1, D.punctured_subset p.2⟩
  have h : Set.range φ = D.puncturedLabels := Set.ext fun p => by
    refine ⟨?_, fun hp => ⟨⟨p.1, hp⟩, rfl⟩⟩
    rintro ⟨q, rfl⟩
    exact q.2
  rw [← h]
  exact (hi.preimage_graphsComplementOpens φ).symm

omit [IsProper X.hom] in
/-- With everything punctured a change of algebra that carries the tuple onto the other is a map,
and just one: the functoriality in `R` of the source's punctured disc. -/
theorem existsUnique_baseChange {D D' : PuncturedDiscData X} (f : D.algebra ⟶ D'.algebra)
    (hD : D.punctured = D.points) (hD' : D'.punctured = D'.points)
    (h : ∀ q, q ∈ D'.points ↔ ∃ p ∈ D.points, testHom f ≫ p = q) :
    ∃! g : D ⟶ D', g.map = f :=
  ⟨⟨f, fun q hq => (h q).1 hq, fun p hp => Or.inl (hD'.symm ▸ (h _).2 ⟨p, hD ▸ hp, rfl⟩)⟩, rfl,
    fun _ hg => Hom.ext hg⟩

/-- Restrictions of punctured discs extend restrictions of discs. -/
theorem functionsMap_toPuncturedAt {D D' : PuncturedDiscData X} (f : D ⟶ D') :
    toPuncturedAt D.tuple D.puncturedLabels ≫ functionsMap f =
      (isSubtuple f).discMap ≫ toPuncturedAt D'.tuple D'.puncturedLabels :=
  ΓSpecIso_inv_appLE (isSubtuple f).discMap (puncturedAt_le f)

/-- The functor has the functions on the punctured disc as its values. -/
theorem functionsFunctor_map {D D' : PuncturedDiscData X} (f : D ⟶ D')
    (r : puncturedAtFunctions D.tuple D.puncturedLabels) :
    (functionsFunctor.map f).hom r = (functionsMap f).hom r :=
  rfl

/-- The punctured disc around the tuple, as an open of the disc. -/
noncomputable abbrev puncturedDiscOpen : (Spec (discRing D.tuple)).Opens :=
  puncturedDisc D.tuple

/-- The restriction from the disc to the punctured disc. -/
noncomputable abbrev restrictDisc :
    Γ(Spec (discRing D.tuple), ⊤) ⟶ Γ(Spec (discRing D.tuple), puncturedDiscOpen D) :=
  (Spec (discRing D.tuple)).presheaf.map (homOfLE (le_top : puncturedDiscOpen D ≤ ⊤)).op

/-- With everything punctured the functions are those on the punctured disc around the union of
the graphs, under the functions on the disc and under the ground ring. -/
theorem functions_all_punctured (h : D.punctured = D.points) :
    ∃ e : puncturedAtFunctions D.tuple D.puncturedLabels ≅
        Γ(Spec (discRing D.tuple), puncturedDiscOpen D),
      toPuncturedAt D.tuple D.puncturedLabels ≫ e.hom =
          (Scheme.ΓSpecIso _).inv ≫ restrictDisc D ∧
        D.functionsStructureMap ≫ e.hom =
          (Scheme.ΓSpecIso _).inv ≫ discBaseMap D.tuple ≫ (Scheme.ΓSpecIso _).inv ≫
            restrictDisc D :=
  LanglandsTheory.exists_iso_functions_puncturedDisc D h

/-- With nothing punctured the value of the functor is the ring of functions on the disc. -/
theorem functionsFunctor_none_punctured (h : D.punctured = ∅) :
    ∃ e : discRing D.tuple ≃+* (functionsFunctor.obj D : Type u),
      ∀ r, e r = (toPuncturedAt D.tuple D.puncturedLabels).hom r := by
  have hm : IsIso ((Spec (discRing D.tuple)).presheaf.map
      (homOfLE (le_top : puncturedAt D.tuple D.puncturedLabels ≤ ⊤)).op) := by
    refine ⟨(Spec (discRing D.tuple)).presheaf.map (homOfLE (puncturedAt_eq_top D h).ge).op, ?_, ?_⟩
      <;> rw [← Functor.map_comp, ← (Spec (discRing D.tuple)).presheaf.map_id] <;>
        exact congrArg _ (Subsingleton.elim _ _)
  have : IsIso (toPuncturedAt D.tuple D.puncturedLabels) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hm
  exact ⟨(asIso (toPuncturedAt D.tuple D.puncturedLabels)).commRingCatIsoToRingEquiv, fun _ => rfl⟩

/-- With all punctured the value of the functor is the ring of functions on the punctured disc,
under the functions on the disc. -/
theorem functionsFunctor_all_punctured (h : D.punctured = D.points) :
    ∃ e : (functionsFunctor.obj D : Type u) ≃+*
        (Γ(Spec (discRing D.tuple), puncturedDiscOpen D) : Type u),
      ∀ r, e ((toPuncturedAt D.tuple D.puncturedLabels).hom r) =
        (restrictDisc D).hom ((Scheme.ΓSpecIso _).inv.hom r) := by
  obtain ⟨e, he, -⟩ := functions_all_punctured D h
  exact ⟨e.commRingCatIsoToRingEquiv, fun r => congrArg (fun φ => φ.hom r) he⟩

/-- On functions of the disc the functor restricts as discs restrict along the map. -/
theorem functionsFunctor_map_disc {D D' : PuncturedDiscData X} (f : D ⟶ D')
    (r : discRing D.tuple) :
    (functionsFunctor.map f).hom ((toPuncturedAt D.tuple D.puncturedLabels).hom r) =
      (toPuncturedAt D'.tuple D'.puncturedLabels).hom ((isSubtuple f).discMap.hom r) :=
  congrArg (fun φ => φ.hom r) (functionsMap_toPuncturedAt f)

/-- Scalars are the constant functions of the disc, restricted. -/
theorem functionsFunctor_algebraMap (c : k) :
    algebraMap k (functionsFunctor.obj D) c = D.functionsStructureMap.hom c :=
  rfl

/-- **The algebra `R` maps to the functions along the canonical map of the disc to `X_R`**: on
spectra, the map is the composite of the punctured disc to the disc, the disc to `X_R` and `X_R` to
`Spec R`. -/
theorem specMap_baseHom {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {D : PuncturedDiscData X}
    {i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom}
    (hi : IsDiscInclusion D.tuple i) :
    Spec.map (CommRingCat.ofHom D.baseHom) =
      Spec.map (toPuncturedAt D.tuple D.puncturedLabels) ≫ i ≫
        pullback.snd X.hom (testScheme D.algebra).hom := by
  rw [LanglandsSpectral.baseHom_eq hi]
  exact (Spec.map_comp (CommRingCat.ofHom (discParamMap (R := D.algebra) i)) _).trans
    (congrArg (_ ≫ ·) (SpecMap_discParamMap (R := D.algebra) i))

/-- Restriction keeps the functions of the test scheme. -/
theorem functionsFunctor_map_baseHom {D D' : PuncturedDiscData X} (f : D ⟶ D') (r : D.algebra) :
    (functionsFunctor.map f).hom (D.baseHom r) = D'.baseHom (f.map.hom r) :=
  functionsFunctor_baseHom f r

/-- The scalars of the ground field act on the functions through the algebra of the test scheme. -/
theorem baseHom_algebraMap {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] (D : PuncturedDiscData X) (c : k) :
    D.baseHom (algebraMap k D.algebra c) = algebraMap k (functionsFunctor.obj D) c :=
  (LanglandsTheory.algebraMap_functions D c).symm

omit [IsProper X.hom] in
/-- A function on the disc has a value along the graph of each of its points, and the functions on
the test scheme have themselves as values. -/
theorem exists_evaluation (i : {p // p ∈ D.points}) :
    ∃ ev : discRing D.tuple ⟶ Γ((testScheme D.algebra).left, ⊤),
      discTestMap D.tuple ≫ ev = 𝟙 _ := by
  let σ : (testScheme D.algebra).left ⟶ pullback X.hom (testScheme D.algebra).hom :=
    pullback.lift (D.tuple i).left (𝟙 _) ((Over.w (D.tuple i)).trans (Category.id_comp _).symm)
  have hle : graphsIdeal D.tuple ^ (0 + 1) ≤ σ.ker := by
    rw [zero_add, pow_one]
    exact graphsIdeal_le_ker D.tuple i
  let g : (testScheme D.algebra).left ⟶ (graphsNeighbourhood D.tuple).obj 0 :=
    σ.toImage ≫ Scheme.IdealSheafData.inclusion hle
  refine ⟨limit.π ((graphsNeighbourhood D.tuple).op ⋙ Scheme.Γ) (op 0) ≫ g.appTop, ?_⟩
  have h : g ≫ neighbourhoodToTest D.tuple 0 = 𝟙 _ := by
    have hσ : g ≫ (graphsIdeal D.tuple ^ (0 + 1)).subschemeι = σ := by
      change (σ.toImage ≫ Scheme.IdealSheafData.inclusion hle) ≫ _ = σ
      rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
      exact σ.toImage_imageι
    change g ≫ (_ ≫ _) = _
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hσ)).trans (pullback.lift_snd _ _ _)
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ g.appTop) (discTestMap_π D.tuple (op 0)))).trans ?_
  exact (Scheme.Hom.comp_appTop g _).symm.trans ((congrArg Scheme.Hom.appTop h).trans rfl)

/-- With no puncture and at least one point the algebra of the test scheme injects into the
functions on the disc. -/
theorem baseHom_injective (h : D.punctured = ∅) (hp : D.points.Nonempty) :
    Function.Injective D.baseHom := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨ev, hev⟩ := exists_evaluation D ⟨p, hp⟩
  obtain ⟨φ, hφ⟩ := functionsFunctor_none_punctured D h
  intro r r' e
  refine (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv).1 ?_
  have e' := congrArg ev.hom (φ.injective ((hφ _).trans (e.trans (hφ _).symm)))
  have key : ∀ x, ev.hom ((discTestMap D.tuple).hom x) = x := fun x => congrArg (fun φ => φ.hom x) hev
  exact (key _).symm.trans (e'.trans (key _))

/-- In between, the open lies between the punctured disc of all the points and the disc. -/
theorem puncturedDisc_le :
    (puncturedDisc D.tuple : (Spec (discRing D.tuple)).Opens) ≤
      puncturedAt D.tuple D.puncturedLabels :=
  LanglandsTheory.puncturedDisc_le_puncturedAt D.tuple _

omit [IsProper X.hom] in
/-- A map of punctured discs is its map of algebras. -/
theorem hom_eq {D D' : PuncturedDiscData X} {f g : D ⟶ D'} (h : f.map = g.map) : f = g :=
  Hom.ext h

omit [IsProper X.hom] in
/-- A change of algebras takes the points, and the punctured ones among them, to a punctured
disc with a map to it. -/
theorem exists_baseChange (D : PuncturedDiscData X) {R : CommAlgCat.{u} k} (a : D.algebra ⟶ R)
    [DecidableEq (testScheme R ⟶ X)] :
    ∃ f : D ⟶ ⟨R, D.points.image (testHom a ≫ ·), D.punctured.image (testHom a ≫ ·),
      Finset.image_subset_image D.punctured_subset⟩, f.map = a :=
  ⟨⟨a, fun q hq => by
      obtain ⟨p, hp, h⟩ := Finset.mem_image.1 hq
      exact ⟨p, hp, h⟩,
    fun p hp => Or.inl (Finset.mem_image_of_mem _ hp)⟩, rfl⟩

omit [IsProper X.hom] in
/-- Every map is a change of algebras followed by an inclusion of discs over one algebra. -/
theorem exists_baseChange_comp {D D' : PuncturedDiscData X} (g : D ⟶ D')
    [DecidableEq (testScheme D'.algebra ⟶ X)] :
    ∃ (b : D ⟶ ⟨D'.algebra, D.points.image (testHom g.map ≫ ·),
        D.punctured.image (testHom g.map ≫ ·), Finset.image_subset_image D.punctured_subset⟩)
      (i : (⟨D'.algebra, D.points.image (testHom g.map ≫ ·),
        D.punctured.image (testHom g.map ≫ ·), Finset.image_subset_image D.punctured_subset⟩ :
          PuncturedDiscData X) ⟶ D'), b.map = g.map ∧ i.map = 𝟙 _ ∧ b ≫ i = g :=
  LanglandsTheory.exists_baseChange_comp g

/-- The disc around the points of `D` moved along a change of algebras, punctured at the moved
punctures. -/
noncomputable abbrev baseChange {X : Over (Spec (CommRingCat.of k))} (D : PuncturedDiscData X)
    {R : CommAlgCat.{u} k} (a : D.algebra ⟶ R) [DecidableEq (testScheme R ⟶ X)] :
    PuncturedDiscData X where
  algebra := R
  points := D.points.image (testHom a ≫ ·)
  punctured := D.punctured.image (testHom a ≫ ·)
  punctured_subset := Finset.image_subset_image D.punctured_subset

omit [IsProper X.hom] in
/-- So every map is its change of algebras followed by an inclusion of discs. -/
theorem exists_comp_inclusion {D D' : PuncturedDiscData X} (g : D ⟶ D')
    [DecidableEq (testScheme D'.algebra ⟶ X)] :
    ∃ (b : D ⟶ baseChange D g.map) (i : baseChange D g.map ⟶ D'),
      b.map = g.map ∧ i.map = 𝟙 D'.algebra ∧ b ≫ i = g :=
  exists_baseChange_comp g

/-- **Over a field the maps are the inclusions of punctured discs**: a change of algebras is a map
exactly when the disc around the new points maps to the disc around the old ones and its punctured
part to the punctured part. -/
theorem exists_hom_iff_le {K : Type u} [Field K] [Algebra k K]
    {s t : Finset (testScheme (CommAlgCat.of k K) ⟶ X)} (hts : t ⊆ s)
    (f : D.algebra ⟶ CommAlgCat.of k K) :
    (∃ g : D ⟶ ⟨CommAlgCat.of k K, s, t, hts⟩, g.map = f) ↔
      ∃ h : IsSubtuple (testHom f) D.tuple (Subtype.val : {q // q ∈ s} → _),
        puncturedAt (Subtype.val : {q // q ∈ s} → _) {q | q.1 ∈ t} ≤
          Spec.map h.discMap ⁻¹ᵁ puncturedAt D.tuple D.puncturedLabels :=
  LanglandsTheory.exists_hom_iff_le D hts f

omit [IsProper X.hom] in
/-- Among points of one field the discs around `s` punctured at `t` and around `s'` punctured at
`t'` have a map exactly when `s'` lies in `s` and `t'` holds the points of `t` in `s'`. -/
theorem nonempty_hom_iff {K : Type u} [Field K] [Algebra k K]
    {s t s' t' : Finset (testScheme (CommAlgCat.of k K) ⟶ X)} (h : t ⊆ s) (h' : t' ⊆ s') :
    (∃ g : (⟨CommAlgCat.of k K, s, t, h⟩ : PuncturedDiscData X) ⟶ ⟨CommAlgCat.of k K, s', t', h'⟩,
      g.map = 𝟙 _) ↔ s' ⊆ s ∧ ∀ p ∈ t, p ∈ s' → p ∈ t' := by
  rw [LanglandsTheory.exists_hom_iff_mem]
  simp [testHom_id, Finset.subset_iff]

omit [IsProper X.hom] in
/-- **Points may be left out wherever their graphs lie**, also where they meet those that stay: the
disc around fewer points, with the same punctures, lies in the disc around more. -/
theorem leave_out (R : CommAlgCat.{u} k) {t x x' : Finset (testScheme R ⟶ X)} (ht : t ⊆ x)
    (hx : x ⊆ x') :
    ∃ f : (⟨R, x', t, ht.trans hx⟩ : PuncturedDiscData X) ⟶ ⟨R, x, t, ht⟩, f.map = 𝟙 R :=
  ⟨⟨𝟙 R, fun q hq => ⟨q, hx hq, by simp [testHom_id]⟩,
    fun p hp => Or.inl (by simpa [testHom_id] using hp)⟩, rfl⟩

omit [IsProper X.hom] in
/-- **More points may be punctured**, whichever they are. -/
theorem puncture_more (R : CommAlgCat.{u} k) {t t' x : Finset (testScheme R ⟶ X)} (ht : t ⊆ t')
    (hx : t' ⊆ x) :
    ∃ f : (⟨R, x, t, ht.trans hx⟩ : PuncturedDiscData X) ⟶ ⟨R, x, t', hx⟩, f.map = 𝟙 R :=
  ⟨⟨𝟙 R, fun q hq => ⟨q, hq, by simp [testHom_id]⟩,
    fun p hp => Or.inl (by simpa [testHom_id] using ht hp)⟩, rfl⟩

omit [IsProper X.hom] in
/-- Puncturing is a restriction. -/
theorem puncture (R : CommAlgCat.{u} k) (p : testScheme R ⟶ X) :
    Nonempty ((⟨R, {p}, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
      ⟨R, {p}, {p}, Finset.Subset.refl _⟩) :=
  ⟨⟨𝟙 R, fun q hq => ⟨q, hq, by simp [testHom_id]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩⟩

omit [IsProper X.hom] in
/-- All the points may be punctured: around every point there is a punctured disc. -/
theorem exists_all_punctured (R : CommAlgCat.{u} k) (p : testScheme R ⟶ X) :
    ∃ D : PuncturedDiscData X, D.algebra = R ∧ D.points.Nonempty ∧ D.punctured = D.points :=
  ⟨⟨R, {p}, {p}, Finset.Subset.refl _⟩, rfl, Finset.singleton_nonempty _, rfl⟩

omit [IsProper X.hom] in
/-- Every part of the points may be punctured: around `n` points there are `2 ^ n` discs, with
their punctures. -/
theorem card_eq_two_pow (R : CommAlgCat.{u} k) (s : Finset (testScheme R ⟶ X)) :
    Nat.card {D : PuncturedDiscData X // D.algebra = R ∧ HEq D.points s} = 2 ^ s.card := by
  let e : {D : PuncturedDiscData X // D.algebra = R ∧ HEq D.points s} ≃ {t // t ∈ s.powerset} :=
    { toFun := fun D => ⟨cast (congrArg (fun S : CommAlgCat.{u} k => Finset (testScheme S ⟶ X))
          D.2.1) D.1.punctured, by
        obtain ⟨⟨S, s', t, h⟩, e₁, e₂⟩ := D
        obtain rfl : S = R := e₁
        obtain rfl : s' = s := eq_of_heq e₂
        exact Finset.mem_powerset.2 h⟩
      invFun := fun t => ⟨⟨R, s, t.1, Finset.mem_powerset.1 t.2⟩, rfl, HEq.rfl⟩
      left_inv := fun D => by
        obtain ⟨⟨S, s', t, h⟩, e₁, e₂⟩ := D
        obtain rfl : S = R := e₁
        obtain rfl : s' = s := eq_of_heq e₂
        rfl
      right_inv := fun t => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]

/-- Different points may meet: over the functions on two points there is a disc around two
families that agree at the first point and differ at the second. -/
theorem exists_meeting_points :
    ∃ D : PuncturedDiscData (testScheme (CommAlgCat.of ℚ (ℚ × ℚ))),
      ∃ p ∈ D.points, ∃ q ∈ D.points,
        p ≠ q ∧ ¬ LiesOffGraphs (fun _ : Unit => q.left) (𝟙 _) p.left := by
  classical
  let R : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (ℚ × ℚ)
  let f : R ⟶ R := CommAlgCat.ofHom ((AlgHom.fst ℚ ℚ ℚ).prod (AlgHom.fst ℚ ℚ ℚ))
  refine ⟨⟨R, {𝟙 _, testHom f}, ∅, Finset.empty_subset _⟩, 𝟙 _, Finset.mem_insert_self _ _,
    testHom f, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun h => ?_, fun h => ?_⟩
  · have h' : CommRingCat.ofHom f.hom.toRingHom = 𝟙 (CommRingCat.of (ℚ × ℚ)) :=
      Spec.map_injective ((congrArg (fun z => z.left) h).symm.trans (Spec.map_id _).symm)
    exact zero_ne_one (congrArg (fun φ => (φ.hom ((0, 1) : ℚ × ℚ)).2) h')
  · let g : R ⟶ CommAlgCat.of ℚ ℚ := CommAlgCat.ofHom (AlgHom.fst ℚ ℚ ℚ)
    have hg : testHom g ≫ testHom f = testHom g :=
      (PuncturedDiscData.testHom_comp f g).symm.trans (congrArg testHom rfl)
    refine off_comp g (x' := fun _ : Unit => testHom f) (x'' := fun _ : Unit => testHom g)
      (fun _ => ⟨(), hg⟩) h (⊥ : PrimeSpectrum ℚ) () ?_
    exact congrArg (_ ≫ ·) ((congrArg (fun z => z.left) (Category.comp_id (testHom g))).trans
      (Category.id_comp _).symm)

omit [IsProper X.hom] in
/-- A puncture in the disc is never filled in. -/
theorem not_fill (R : CommAlgCat.{u} k) [Nontrivial R] (p : testScheme R ⟶ X) :
    IsEmpty ((⟨R, {p}, {p}, Finset.Subset.refl _⟩ : PuncturedDiscData X) ⟶
      ⟨R, {p}, ∅, Finset.empty_subset _⟩) :=
  ⟨fun f => (f.mem_punctured p (Finset.mem_singleton_self p)).elim
    (fun h => absurd h (Finset.notMem_empty _)) fun h => by
      obtain ⟨t⟩ := (inferInstanceAs (Nonempty (PrimeSpectrum R)) : Nonempty (testScheme R).left)
      obtain ⟨q, hq, e⟩ := f.exists_eq p (Finset.mem_singleton_self p)
      rw [Finset.mem_singleton.1 hq] at e
      refine h t ⟨p, Finset.mem_singleton_self p⟩ ?_
      rw [Category.id_comp]
      exact congrArg (fun z => Scheme.fromSpecResidueField _ t ≫ z.left) e⟩

omit [IsProper X.hom] in
/-- A puncture that misses the smaller disc may be forgotten. -/
theorem forget (R : CommAlgCat.{u} k) [DecidableEq (testScheme R ⟶ X)] (p q : testScheme R ⟶ X)
    (h : LiesOffGraphs (fun _ : Unit => q.left) (𝟙 _) p.left) :
    Nonempty ((⟨R, {p, q}, {p}, by simp⟩ : PuncturedDiscData X) ⟶
      ⟨R, {q}, ∅, Finset.empty_subset _⟩) :=
  ⟨⟨𝟙 R, fun r hr => ⟨r, Finset.mem_insert_of_mem hr, by simp [testHom_id]⟩, fun r hr => by
    refine Or.inr fun t w => ?_
    have hw : w.1 = q := Finset.mem_singleton.1 w.2
    simpa [Finset.mem_singleton.1 hr, testHom_id, hw] using h t ()⟩⟩

omit [IsProper X.hom] in
/-- A restriction never adds a point. -/
theorem not_add (R : CommAlgCat.{u} k) (p : testScheme R ⟶ X) :
    IsEmpty ((⟨R, ∅, ∅, Finset.Subset.refl _⟩ : PuncturedDiscData X) ⟶
      ⟨R, {p}, ∅, Finset.empty_subset _⟩) :=
  ⟨fun f => by
    obtain ⟨q, hq, -⟩ := f.exists_eq p (Finset.mem_singleton_self p)
    exact absurd hq (Finset.notMem_empty q)⟩

local instance : IsProper (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))).hom :=
  inferInstanceAs (IsProper (𝟙 (Spec (CommRingCat.of ℚ))))

/-- The point over `ℚ` with its only point, punctured. -/
noncomputable def rationalPoint : PuncturedDiscData (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))) where
  algebra := CommAlgCat.of ℚ ℚ
  points := {Over.homMk (testScheme (CommAlgCat.of ℚ ℚ)).hom (Category.comp_id _)}
  punctured := {Over.homMk (testScheme (CommAlgCat.of ℚ ℚ)).hom (Category.comp_id _)}
  punctured_subset := Finset.Subset.refl _

/-- Puncturing the only point of a point leaves the empty open. -/
theorem rationalPoint_empty :
    puncturedAt rationalPoint.tuple rationalPoint.puncturedLabels = ⊥ := by
  refine eq_bot_iff.2 fun q hq => (hq ?_).elim
  refine Set.mem_iUnion₂.2 ⟨⟨_, Finset.mem_singleton_self _⟩, Finset.mem_singleton_self _, ?_⟩
  intro r hr
  have hiso : IsIso (pullback.snd (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))).hom
      (testScheme rationalPoint.algebra).hom) := by
    change IsIso (pullback.snd (𝟙 (Spec (CommRingCat.of ℚ))) _)
    infer_instance
  have hker : ∀ {T : Over (Spec (CommRingCat.of ℚ))}
      (p : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℚ))))
      [IsIso (pullback.snd (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))).hom T.hom)],
      (pullback.lift p.left (𝟙 T.left) (by simpa using Over.w p) :
        T.left ⟶ pullback (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))).hom T.hom).ker = ⊥ := by
    intro T p _
    have : IsIso (pullback.lift p.left (𝟙 T.left) (by simpa using Over.w p) :
        T.left ⟶ pullback (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))).hom T.hom) :=
      IsIso.of_isIso_fac_right (pullback.lift_snd p.left (𝟙 T.left) (by simpa using Over.w p))
    exact Scheme.Hom.ker_eq_bot_of_isIso _
  have hbot : ∀ {Z : Scheme.{0}} [IsAffine Z] (f : Z ⟶ pullback
      (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))).hom (testScheme rationalPoint.algebra).hom),
      ((⊥ : Scheme.IdealSheafData _).comap f).ideal ⟨⊤, isAffineOpen_top Z⟩ = ⊥ := fun f => by
    rw [(Scheme.IdealSheafData.map_gc f).l_bot]
    exact congrFun Scheme.IdealSheafData.ideal_bot _
  change r ∈ pointDiscIdeal _ _ at hr
  rw [pointDiscIdeal, Ideal.mem_comap, pointNbhdIdeal, hker] at hr
  erw [hbot] at hr
  have : r = 0 := by
    refine eq_zero_of_forall_mem_discKer _ r fun n => ?_
    have h0 : graphsIdeal rationalPoint.tuple = ⊥ := by
      have : Subsingleton {p // p ∈ rationalPoint.points} :=
        ⟨fun a b => Subtype.ext ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩
      exact (Fintype.prod_subsingleton _ (⟨_, Finset.mem_singleton_self _⟩ :
        {p // p ∈ rationalPoint.points})).trans (hker _)
    have hn : nbhdIdeal rationalPoint.tuple n = ⊥ :=
      (congrArg (fun I : Scheme.IdealSheafData _ => Scheme.IdealSheafData.ideal
        (X := (graphsNeighbourhood rationalPoint.tuple).obj n)
        (I.comap (graphsIdeal rationalPoint.tuple ^ (n + 1)).subschemeι) ⟨⊤, isAffineOpen_top
          ((graphsNeighbourhood rationalPoint.tuple).obj n)⟩) h0).trans
        (hbot (Z := (graphsNeighbourhood rationalPoint.tuple).obj n) _)
    have hk := discKer_le_pow_sup rationalPoint.tuple (Nat.zero_le n)
    refine (sup_le ?_ le_rfl : _ ≤ discKer rationalPoint.tuple n) (hk ((mem_discKer _).2 hr))
    rw [pow_one]
    intro s hs
    rw [mem_discKer]
    have hm := Ideal.mem_map_of_mem (discRestrict rationalPoint.tuple n) hs
    rw [map_discKer_zero, hn] at hm
    exact hm
  exact this ▸ zero_mem _

/-- On the rational point, punctured at itself, the algebra maps to zero: no function is left. -/
theorem baseHom_rationalPoint (r : rationalPoint.algebra) : baseHom rationalPoint r = 0 := by
  have : Subsingleton (Γ(Spec (discRing rationalPoint.tuple),
      puncturedAt rationalPoint.tuple rationalPoint.puncturedLabels)) := by
    rw [rationalPoint_empty]
    infer_instance
  exact Subsingleton.elim (α := Γ(Spec (discRing rationalPoint.tuple),
    puncturedAt rationalPoint.tuple rationalPoint.puncturedLabels)) _ _

/-! ### Puncturing part of a tuple

A pair of points with different values, of which one chosen point is removed. -/

/-- The scheme with two rational points, in place of the curve. -/
noncomputable abbrev pairScheme : Over (Spec (CommRingCat.of ℚ)) :=
  testScheme (CommAlgCat.of ℚ (ℚ × ℚ))

local instance : IsProper pairScheme.hom := LanglandsTheory.isProper_twoPoints

/-- The rational point of the scheme of two points at one of the two coordinates. -/
noncomputable def coordPoint (b : Bool) : testScheme (CommAlgCat.of ℚ ℚ) ⟶ pairScheme :=
  testHom (CommAlgCat.ofHom (bif b then AlgHom.fst ℚ ℚ ℚ else AlgHom.snd ℚ ℚ ℚ))

open Classical in
/-- Both rational points, the one at `b` punctured. -/
noncomputable def punctureOne (b : Bool) : PuncturedDiscData pairScheme where
  algebra := CommAlgCat.of ℚ ℚ
  points := {coordPoint b, coordPoint !b}
  punctured := {coordPoint b}
  punctured_subset := Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)

/-- The two points take different values. -/
theorem coordPoint_left_ne (b : Bool) (t : (testScheme (CommAlgCat.of ℚ ℚ)).left) :
    (coordPoint b).left t ≠ (coordPoint !b).left t := fun h => by
  let e : ℚ × ℚ := bif b then (1, 0) else (0, 1)
  have he : e ∈ ((coordPoint !b).left t : PrimeSpectrum (ℚ × ℚ)).asIdeal := by
    cases b <;> exact zero_mem (t : PrimeSpectrum ℚ).asIdeal
  rw [← h] at he
  cases b <;> exact (t : PrimeSpectrum ℚ).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 he)

/-- Puncturing at one of two separate points removes something of the disc. -/
theorem punctureOne_removes (b : Bool) :
    puncturedAt (punctureOne b).tuple (punctureOne b).puncturedLabels ≠ ⊤ :=
  have : Nonempty (testScheme (punctureOne b).algebra).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum ℚ))
  LanglandsTheory.puncturedAt_ne_top _ (coordPoint b) (Finset.mem_singleton_self _)

/-- Puncturing at one of two separate points keeps the disc around the other: only the graphs of
the chosen points are taken away. -/
theorem punctureOne_keeps (b : Bool) :
    puncturedAt (punctureOne b).tuple (punctureOne b).puncturedLabels ≠ ⊥ := by
  classical
  exact LanglandsTheory.puncturedAt_ne_bot _ (coordPoint !b)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (⊥ : PrimeSpectrum ℚ)
    fun r hr => by rw [Finset.mem_singleton.1 hr]; exact coordPoint_left_ne b _

section Curve

variable {k R : Type u} [Field k] [IsAlgClosed k] [Field R] [Algebra k R]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (p : testScheme (CommAlgCat.of k R) ⟶ X)

/-- The functions on the disc of a point of a curve and on its punctured disc are the power and
the Laurent series, with the constants as the algebra of the test scheme and with inclusion as
restriction. -/
theorem baseHom_series :
    ∃ (φ : (functionsFunctor.obj (⟨CommAlgCat.of k R, {p}, ∅, Finset.empty_subset _⟩ :
          PuncturedDiscData X) : Type u) ≃+* PowerSeries R)
      (ψ : (functionsFunctor.obj (⟨CommAlgCat.of k R, {p}, {p}, Finset.Subset.refl _⟩ :
          PuncturedDiscData X) : Type u) ≃+* LaurentSeries R),
      (∀ r, φ (baseHom _ r) = PowerSeries.C r) ∧ (∀ r, ψ (baseHom _ r) = HahnSeries.C r) ∧
        ∀ f : (⟨CommAlgCat.of k R, {p}, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
            ⟨CommAlgCat.of k R, {p}, {p}, Finset.Subset.refl _⟩,
          f.map = 𝟙 _ → ∀ s, ψ ((functionsFunctor.map f).hom s) =
            HahnSeries.ofPowerSeries ℤ R (φ s) :=
  LanglandsTheory.exists_functions_laurentSeries p

/-- On the disc of a point of a curve the algebra of the test scheme is that of the constants among
the power series. -/
theorem baseHom_powerSeries :
    ∃ φ : (functionsFunctor.obj (⟨CommAlgCat.of k R, {p}, ∅, Finset.empty_subset _⟩ :
        PuncturedDiscData X) : Type u) ≃+* PowerSeries R,
      ∀ r : R, φ (baseHom _ r) = PowerSeries.C r := by
  obtain ⟨φ, -, h, -⟩ := baseHom_series p
  exact ⟨φ, h⟩

/-- On its punctured disc it is that of the constants among the Laurent series. -/
theorem baseHom_laurentSeries :
    ∃ ψ : (functionsFunctor.obj (⟨CommAlgCat.of k R, {p}, {p}, Finset.Subset.refl _⟩ :
        PuncturedDiscData X) : Type u) ≃+* LaurentSeries R,
      ∀ r : R, ψ (baseHom _ r) = HahnSeries.C r := by
  obtain ⟨-, ψ, -, h, -⟩ := baseHom_series p
  exact ⟨ψ, h⟩

/-- At a point of a curve the functions on the disc are the power series, those on the punctured
disc the Laurent series, and puncturing is the inclusion of the one in the other. -/
theorem functionsFunctor_series :
    ∃ (φ : (functionsFunctor.obj (⟨CommAlgCat.of k R, {p}, ∅, Finset.empty_subset _⟩ :
          PuncturedDiscData X) : Type u) ≃+* PowerSeries R)
      (ψ : (functionsFunctor.obj (⟨CommAlgCat.of k R, {p}, {p}, Finset.Subset.refl _⟩ :
          PuncturedDiscData X) : Type u) ≃+* LaurentSeries R),
      ∀ f : (⟨CommAlgCat.of k R, {p}, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
          ⟨CommAlgCat.of k R, {p}, {p}, Finset.Subset.refl _⟩,
        f.map = 𝟙 _ → ∀ s, ψ ((functionsFunctor.map f).hom s) =
          HahnSeries.ofPowerSeries ℤ R (φ s) := by
  obtain ⟨φ, ψ, -, -, h⟩ := baseHom_series p
  exact ⟨φ, ψ, h⟩

/-- The functions on the punctured disc of a point are no localisation of the scalars. -/
theorem baseHom_not_isLocalization (M : Submonoid R) :
    ¬ @IsLocalization _ _ M (functionsFunctor.obj
        (⟨CommAlgCat.of k R, {p}, {p}, Finset.Subset.refl _⟩ : PuncturedDiscData X) : Type u) _
      (baseHom (⟨CommAlgCat.of k R, {p}, {p}, Finset.Subset.refl _⟩ :
        PuncturedDiscData X)).toAlgebra :=
  LanglandsTheory.not_isLocalization_baseHom p M

variable (X) in
/-- Every smooth projective curve over an algebraically closed field has a point whose disc and
punctured disc have the power series and the Laurent series over the field as functions. -/
theorem functionsFunctor_curve :
    ∃ q : testScheme (CommAlgCat.of k k) ⟶ X,
      Nonempty ((functionsFunctor.obj (⟨CommAlgCat.of k k, {q}, ∅, Finset.empty_subset _⟩ :
          PuncturedDiscData X) : Type u) ≃+* PowerSeries k) ∧
      Nonempty ((functionsFunctor.obj (⟨CommAlgCat.of k k, {q}, {q}, Finset.Subset.refl _⟩ :
          PuncturedDiscData X) : Type u) ≃+* LaurentSeries k) := by
  obtain ⟨q⟩ := LanglandsTheory.nonempty_rationalPoint X
  obtain ⟨φ, ψ, -⟩ := functionsFunctor_series q
  exact ⟨q, ⟨φ⟩, ⟨ψ⟩⟩

end Curve

end LanglandsStatement.PuncturedDiscData.Sanity
