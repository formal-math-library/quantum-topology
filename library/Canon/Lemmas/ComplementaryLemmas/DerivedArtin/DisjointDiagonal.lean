import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Levels
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration

/-!
# The diagonal of a disjoint union of affine schemes

Let a prestack be the disjoint union of affine schemes.  Over any affine scheme each of them is open
and closed, so it is the locus where one function is invertible.  So the base changes of the
diagonal to affine schemes are disjoint unions of affine schemes as well, and each `m`-Artin stack
is `(m + 1)`-Artin.

## Main results

* `ComplementaryLemmas.DerivedArtin.IsDisjointAtlas.exists_isUnit_iff`: the functions.
* `ComplementaryLemmas.DerivedArtin.IsDisjointAtlas.exists_baseChange_diagonal`: the diagonal.
* `ComplementaryLemmas.DerivedArtin.IsArtin.succ`, `ComplementaryLemmas.DerivedArtin.IsArtin.mono`: the levels of
  Artin stacks are cumulative.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat ComplementaryLemmas.DerivedScheme

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k]

/-- The points that lie in an affine open are those with an edge from its point. -/
theorem mem_iff_nonempty_edge {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B}
    {P : Set (X _⦋0⦌)} (hP : IsZariskiOpen π p P)
    {y : (InfinityCat.fullSubcomplex X P : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (x : X _⦋0⦌) : x ∈ P ↔ Nonempty (Edge y.1 x) :=
  ⟨fun hx => ⟨(hy.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩).some.map
    (InfinityCat.fullSubcomplex X P).ι⟩, fun ⟨e⟩ =>
      hP.mem_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 y.2)⟩

/-- Loci where a function is invertible pull back along maps of prestacks. -/
theorem exists_isUnit_iff_comp {B X Z : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
    {p : X ⟶ B} {q : Z ⟶ B} (f : Z ⟶ X) (h : f ≫ p = q) {P : Set (X _⦋0⦌)} {z : Z _⦋0⦌}
    (ha : ∃ a : pointRing π p (f.app _ z), ∀ (x : X _⦋0⦌) (e : Edge (f.app _ z) x),
      x ∈ P ↔ IsUnit ((pointMap π p e).hom a)) :
    ∃ a : pointRing π q z, ∀ (w : Z _⦋0⦌) (e : Edge z w),
      f.app _ w ∈ P ↔ IsUnit ((pointMap π q e).hom a) := by
  subst h
  obtain ⟨a, ha⟩ := ha
  exact ⟨a, fun w e => ha _ (e.map f)⟩

/-- The base change of a map to an affine scheme `z` is affine over the locus of a function on `z`
if the base changes to affine schemes over this locus are affine. -/
theorem isAffineSubprestack_isUnit {B X Z : SSet.{u + 1}} [Quasicategory B] [Quasicategory X]
    {π : B ⟶ nerve (CommAlgCat.{u} k)} (hπ : HasLocalisations π) {f : X ⟶ Z} {q : Z ⟶ B}
    (hq : SSet.leftFibrations q) {z : Z _⦋0⦌} {a : pointRing π q z}
    (haff : ∀ (w : Z _⦋0⦌) (e : Edge z w), IsUnit ((pointMap π q e).hom a) →
      ∃ c : (pointFibreProduct f w : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c) :
    IsAffineSubprestack (X := (pointFibreProduct f z : SSet.{u + 1}))
      {c | IsUnit ((pointMap π q (slicePointEdge c.1.2)).hom a)} := by
  obtain ⟨z', l, hl⟩ := exists_localisation hπ hq z a
  obtain ⟨c', hc'⟩ := haff z' l hl.isUnit
  obtain ⟨c, hm, -, hc, -⟩ := pointFibreProduct.exists_isStronglyInitial_locus hq l hl hc'
  exact ⟨_, hc⟩

/-- The part of the base change of a map to an affine scheme `z` that lies over an open part of the
target is affine, if the open part is the locus on `z` of a function and the base changes to affine
schemes over the open part are affine. -/
theorem isAffineSubprestack_of_isUnit_iff {B X Z : SSet.{u + 1}} [Quasicategory B] [Quasicategory X]
    {π : B ⟶ nerve (CommAlgCat.{u} k)} (hπ : HasLocalisations π) {f : X ⟶ Z} {q : Z ⟶ B}
    (hq : SSet.leftFibrations q) {z : Z _⦋0⦌} {R : Set (Z _⦋0⦌)} {a : pointRing π q z}
    (ha : ∀ (w : Z _⦋0⦌) (e : Edge z w), w ∈ R ↔ IsUnit ((pointMap π q e).hom a))
    (haff : ∀ w ∈ R, ∃ c : (pointFibreProduct f w : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c) :
    IsAffineSubprestack (X := (pointFibreProduct f z : SSet.{u + 1})) {c | f.app _ c.1.1 ∈ R} := by
  have hU : ({c | f.app _ c.1.1 ∈ R} : Set ((pointFibreProduct f z : SSet.{u + 1}) _⦋0⦌)) =
      {c | IsUnit ((pointMap π q (slicePointEdge c.1.2)).hom a)} := by
    ext c
    rw [Set.mem_ofPred_eq, show f.app (op ⦋0⦌) c.1.1 = _ from c.2]
    exact ha _ (slicePointEdge c.1.2)
  rw [hU]
  exact isAffineSubprestack_isUnit hπ hq fun w e he => haff w ((ha w e).2 he)

variable {Y : Prestack k} {ι : Type u} {y : ι → AffineOver Y.obj}

/-- **The parts of a disjoint union are open and closed**: over an affine scheme each of them is the
locus where an idempotent function is invertible. -/
theorem IsDisjointAtlas.exists_isUnit_iff (h : IsDisjointAtlas Y y) (i : ι) (x : AffineOver Y.obj) :
    ∃ a : pointRing (animatedAlgebras.piZero k) Y.proj x, IsIdempotentElem a ∧
      ∀ (z : AffineOver Y.obj) (e : Edge x z), Nonempty (Edge (y i) z) ↔
        IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom a) := by
  choose P hP hy using h.1.1
  choose W hW using fun j => hP j x
  have hcl : IsClopen (W i : Set (PrimeSpectrum
      (pointRing (animatedAlgebras.piZero k) Y.proj x))) := by
    refine ⟨⟨?_⟩, (W i).isOpen⟩
    have hc : (W i : Set (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj x)))ᶜ =
        ⋃ (j : ι) (_ : i ≠ j), W j := by
      ext p
      obtain ⟨z, e, hz, he⟩ := Prestack.exists_edge_field_point x p
      have hmem : ∀ j, p ∈ W j ↔ Nonempty (Edge (y j) z) := fun j => by
        rw [← mem_iff_nonempty_edge (hP j) (hy j).choose_spec, hW j z e, he,
          Set.singleton_subset_iff]
        rfl
      simp only [Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe, hmem]
      refine ⟨fun hi => ?_, fun ⟨j, hij, hj⟩ hi => ?_⟩
      · obtain ⟨j, hj⟩ := h.1.2 z hz
        exact ⟨j, fun hij => hi (hij ▸ hj), hj⟩
      · exact not_subsingleton_iff_nontrivial.2 hz.nontrivial ((h.2 i j z hi hj).resolve_left hij)
    rw [hc]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => (W j).isOpen
  obtain ⟨a, hai, ha⟩ := PrimeSpectrum.isClopen_iff.1 hcl
  refine ⟨a, hai, fun z e => ?_⟩
  rw [← mem_iff_nonempty_edge (hP i) (hy i).choose_spec, hW i z e, ha]
  exact range_comap_subset_basicOpen_iff _ _

/-- The base change of the diagonal to a pair of points in one affine part is affine. -/
theorem exists_isStronglyInitial_baseChange_diagonal {P : Set (AffineOver Y.obj)}
    (hP : ∀ a b : AffineOver Y.obj, Edge a b → a ∈ P → b ∈ P) (haff : IsAffineSubprestack P)
    {w : AffineOver (prod Y Y).obj} (h₁ : (pullback.fst Y.proj Y.proj).app _ w ∈ P)
    (h₂ : (pullback.snd Y.proj Y.proj).app _ w ∈ P) :
    ∃ c : AffineOver (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) w).obj, IsStronglyInitial c := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨p, rfl⟩ : ∃ p, (pairsIso Y).hom.app _ p = w :=
    ⟨(pairsIso Y).inv.app _ w, ConcreteCategory.congr_hom
      (NatTrans.congr_app (pairsIso Y).inv_hom_id (op ⦋0⦌)) w⟩
  obtain ⟨Φ, hΦ⟩ := exists_isEquivalence_baseChange_diagonal Y p
  refine (exists_isStronglyInitial_iff_of_isEquivalence hΦ).1
    (exists_isStronglyInitial_diagonal_of_mem Y.property hP
      (IsArtinOfLevel.hasAffineDiagonal
        (Y := Over.mk ((InfinityCat.fullSubcomplex Y.points P).ι ≫ Y.proj))
        (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
          (leftFibrations_fullSubcomplex_ι P hP) Y.property) haff) ?_ ?_)
  · exact Eq.subst (motive := (· ∈ P)) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsPullback.isoPullback_hom_fst _ : (pairsIso Y).hom ≫ pullback.fst _ _ = _) (op ⦋0⦌)) p) h₁
  · exact Eq.subst (motive := (· ∈ P)) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsPullback.isoPullback_hom_snd _ : (pairsIso Y).hom ≫ pullback.snd _ _ = _) (op ⦋0⦌)) p) h₂

variable [Algebra ℚ k]

/-- **The diagonal of a disjoint union of affine schemes**: its base changes to affine schemes are
disjoint unions of affine schemes. -/
theorem IsDisjointAtlas.exists_baseChange_diagonal (h : IsDisjointAtlas Y y)
    (z : AffineOver (prod Y Y).obj) :
    ∃ v : ι → AffineOver (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z).obj,
      IsDisjointAtlas (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z) v := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  choose P hP hy using id h.1.1
  have hmem := fun i => mem_iff_nonempty_edge (hP i) (hy i).choose_spec
  have hup : ∀ i (a b : Y.points _⦋0⦌), Edge a b → a ∈ P i → b ∈ P i := fun i _ _ e =>
    (hP i).mem_of_edge e
  have hloc : ∀ i (x : AffineOver Y.obj), ∃ a : pointRing (animatedAlgebras.piZero k) Y.proj x,
      ∀ (w : AffineOver Y.obj) (e : Edge x w),
        w ∈ P i ↔ IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom a) := fun i x =>
    (h.exists_isUnit_iff i x).imp fun _ ha w e => (hmem i w).trans (ha.2 w e)
  let R : ι → Set ((prod Y Y).points _⦋0⦌) := fun i => {w |
    (pullback.fst Y.proj Y.proj).app _ w ∈ P i ∧ (pullback.snd Y.proj Y.proj).app _ w ∈ P i}
  have haff : ∀ i, IsAffineSubprestack
      (X := (pointFibreProduct (Hom.points (prod.lift (𝟙 Y) (𝟙 Y))) z : SSet.{u + 1}))
      {c | (Hom.points (prod.lift (𝟙 Y) (𝟙 Y))).app _ c.1.1 ∈ R i} := fun i => by
    obtain ⟨a₁, h₁⟩ := exists_isUnit_iff_comp (pullback.fst Y.proj Y.proj) (q := (prod Y Y).proj)
      pullback.condition (z := z) (hloc i _)
    obtain ⟨a₂, h₂⟩ := exists_isUnit_iff_comp (pullback.snd Y.proj Y.proj) (q := (prod Y Y).proj)
      rfl (z := z) (hloc i _)
    refine isAffineSubprestack_of_isUnit_iff (π := animatedAlgebras.piZero k)
      (q := (prod Y Y).proj) (a := a₁ * a₂)
      (hasLocalisations_piZero (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k))
      (prod Y Y).property (fun w e => ?_) fun w hw => ?_
    · rw [map_mul, IsUnit.mul_iff, ← h₁ w e, ← h₂ w e]
      rfl
    · exact exists_isStronglyInitial_baseChange_diagonal (hup i) ⟨_, (hy i).choose_spec⟩ hw.1 hw.2
  have hR : ∀ i (c : AffineOver (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z).obj),
      (Hom.points (prod.lift (𝟙 Y) (𝟙 Y))).app _ c.1.1 ∈ R i ↔ c.1.1 ∈ P i := fun i c => by
    have h₁ : Hom.points (prod.lift (𝟙 Y) (𝟙 Y)) ≫ pullback.fst Y.proj Y.proj = 𝟙 _ :=
      pullback.lift_fst _ _ _
    have h₂ : Hom.points (prod.lift (𝟙 Y) (𝟙 Y)) ≫ pullback.snd Y.proj Y.proj = 𝟙 _ :=
      pullback.lift_snd _ _ _
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) c.1.1
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) c.1.1
    exact ⟨fun hc => Eq.subst (motive := (· ∈ P i)) e₁ hc.1, fun hc =>
      ⟨Eq.subst (motive := (· ∈ P i)) e₁.symm hc, Eq.subst (motive := (· ∈ P i)) e₂.symm hc⟩⟩
  -- the parts
  have hQ : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k)
      (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z).proj {c | c.1.1 ∈ P i} := fun i =>
    IsZariskiOpen.preimage (animatedAlgebras.piZero k) (hP i)
      ((pointFibreProduct (Hom.points (prod.lift (𝟙 Y) (𝟙 Y))) z).ι ≫ fst _ _)
  have haff' : ∀ i, IsAffineSubprestack (X := (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z).points)
      {c | c.1.1 ∈ P i} := fun i => by
    have hs : ({c | c.1.1 ∈ P i} : Set (AffineOver (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z).obj)) =
        {c | (Hom.points (prod.lift (𝟙 Y) (𝟙 Y))).app _ c.1.1 ∈ R i} :=
      Set.ext fun c => (hR i c).symm
    rw [hs]
    exact haff i
  choose v hv using haff'
  have hvm := fun i => mem_iff_nonempty_edge (hQ i) (hv i)
  exact ⟨fun i => (v i).1, ⟨fun i => ⟨_, hQ i, (v i).2, hv i⟩, fun x hx =>
    (h.1.2 x.1.1 hx).imp fun i hi => (hvm i x).1 ((hmem i _).2 hi)⟩, fun i j x hi hj =>
      h.2 i j x.1.1 ((hmem i _).1 ((hvm i x).2 hi)) ((hmem j _).1 ((hvm j x).2 hj))⟩

/-- **Each `m`-Artin stack is `(m + 1)`-Artin.** -/
theorem IsArtin.succ (m : ℕ) : ∀ {Y : Prestack k}, IsArtin m Y → IsArtin (m + 1) Y := by
  induction m with
  | zero =>
    intro Y h
    obtain ⟨-, ι, hι, v, hv, hs⟩ := h.isArtinOfLevel
    obtain ⟨hY, _, y, hy⟩ := id h
    exact ⟨hY, fun z => ⟨FurtherNotions.isDerivedStack_baseChange hY (isDerivedStack_pairs hY) _ z, _,
      hy.exists_baseChange_diagonal z⟩, ι, hι, v,
        fun i => (Prestack.isSmoothOver_iff hY h.isArtinOfLevel).2 (hv i), hs⟩
  | succ m ih => exact fun ⟨hY, hd, ha⟩ => ⟨hY, fun z => ih (hd z), ha⟩

/-- **The levels of Artin stacks are cumulative.** -/
theorem IsArtin.mono {m n : ℕ} (h : IsArtin m Y) (hmn : m ≤ n) : IsArtin n Y :=
  Nat.le_induction h (fun i _ => IsArtin.succ i) n hmn

end ComplementaryLemmas.DerivedArtin
