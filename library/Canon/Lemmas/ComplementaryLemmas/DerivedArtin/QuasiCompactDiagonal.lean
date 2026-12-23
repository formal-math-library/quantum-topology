import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.FiniteUnion

/-!
# Quasi-compact diagonals

The diagonal of a `1`-Artin stack is representable by disjoint unions of affine schemes.  If it is
quasi-compact, then these are affine.  So a scheme with quasi-compact diagonal that is not affine is
not `1`-Artin.

## Main results

* `ComplementaryLemmas.DerivedArtin.IsArtin.hasAffineDiagonal`: `1`-Artin stacks.
* `ComplementaryLemmas.DerivedArtin.exists_isJointlySurjective_baseChange_diagonal`: affine opens that meet
  in quasi-compact opens.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ComplementaryLemmas.DerivedScheme

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k]

/-- Functions pull back along maps of prestacks. -/
theorem exists_isNaturalElement_comp {B X Z : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
    {p : X ⟶ B} {q : Z ⟶ B} (f : Z ⟶ X) (h : f ≫ p = q) {r : ∀ x, pointRing π p x}
    (hr : IsNaturalElement π p r) :
    ∃ s : ∀ z, pointRing π q z, IsNaturalElement π q s ∧
      ∀ z, IsUnit (s z) ↔ IsUnit (r (f.app _ z)) := by
  subst h
  exact ⟨fun z => r (f.app _ z), fun e => hr (e.map f), fun _ => Iff.rfl⟩

variable [Algebra ℚ k] {Y : Prestack k}

/-- **A `1`-Artin stack with quasi-compact diagonal** has affine diagonal. -/
theorem IsArtin.hasAffineDiagonal (h : IsArtin 1 Y)
    (hq : ∀ z, ∃ (κ : Type (u + 1)) (_ : Finite κ)
      (v : κ → AffineOver (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z).obj),
        IsJointlySurjective (animatedAlgebras.piZero k)
          (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z).proj v) : HasAffineDiagonal Y.proj := fun p => by
  obtain ⟨Φ, hΦ⟩ := exists_isEquivalence_baseChange_diagonal Y p
  obtain ⟨hd, ι, y, hy⟩ := h.2.1 ((pairsIso Y).hom.app _ p)
  obtain ⟨κ, _, v, hv⟩ := hq ((pairsIso Y).hom.app _ p)
  exact (exists_isStronglyInitial_iff_of_isEquivalence hΦ).2
    (hy.exists_isStronglyInitial_of_isJointlySurjective hd hv)

/-- **Quasi-compact diagonals.**  Let affine opens cover `Y`, and let any two of them meet in the
locus where one of finitely many functions is invertible.  Then the base changes of the diagonal to
affine schemes are quasi-compact. -/
theorem exists_isJointlySurjective_baseChange_diagonal {ι κ : Type u} [Finite κ]
    {P : ι → Set (AffineOver Y.obj)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P i))
    (haff : ∀ i, IsAffineSubprestack (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → ∃ i, x ∈ P i)
    {r : ι → ι → κ → ∀ x, pointRing (animatedAlgebras.piZero k) Y.proj x}
    (hr : ∀ i j t, IsNaturalElement (animatedAlgebras.piZero k) Y.proj (r i j t))
    (h₁ : ∀ i j t, ∀ x ∈ P j, IsUnit (r i j t x) → x ∈ P i)
    (h₂ : ∀ i j x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → x ∈ P i → x ∈ P j →
      ∃ t, IsUnit (r i j t x)) (z : AffineOver (prod Y Y).obj) :
    ∃ (κ' : Type (u + 1)) (_ : Finite κ')
      (v : κ' → AffineOver (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z).obj),
        IsJointlySurjective (animatedAlgebras.piZero k)
          (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z).proj v := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have hloc := hasLocalisations_piZero (k := k)
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
  have hup : ∀ i (a b : Y.points _⦋0⦌), Edge a b → a ∈ P i → b ∈ P i := fun i _ _ e =>
    (hP i).mem_of_edge e
  -- the two entries of a pair
  have key : ∀ (s : (prod Y Y).points ⟶ Y.points) (d : (prod Y Y).points ⟶ animatedAlgebras k),
      s ≫ Y.proj = d → (∀ i, IsZariskiOpen (animatedAlgebras.piZero k) d {w | s.app _ w ∈ P i}) ∧
        ∀ w, IsField (pointRing (animatedAlgebras.piZero k) d w) → ∃ i, s.app _ w ∈ P i := by
    rintro s _ rfl
    exact ⟨fun i => IsZariskiOpen.preimage _ (hP i) s, fun w hw => hcov _ hw⟩
  obtain ⟨ho₁, hc₁⟩ := key (pullback.fst Y.proj Y.proj) (prod Y Y).proj pullback.condition
  obtain ⟨ho₂, hc₂⟩ := key (pullback.snd Y.proj Y.proj) (prod Y Y).proj rfl
  choose W₁ hW₁ using fun i => ho₁ i z
  choose W₂ hW₂ using fun i => ho₂ i z
  choose R hR hRu using fun i j t =>
    exists_isNaturalElement_comp (pullback.snd Y.proj Y.proj) (q := (prod Y Y).proj) rfl (hr i j t)
  -- finitely many functions on `z`, each invertible only at pairs in two of the opens
  let S := {τ : pointRing (animatedAlgebras.piZero k) (prod Y Y).proj z × ι × ι //
    PrimeSpectrum.basicOpen τ.1 ≤ W₁ τ.2.1 ⊓ W₂ τ.2.2}
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun τ : S => (PrimeSpectrum.basicOpen τ.1.1 : Set (PrimeSpectrum
      (pointRing (animatedAlgebras.piZero k) (prod Y Y).proj z))))
    (fun τ => (PrimeSpectrum.basicOpen τ.1.1).isOpen) fun p _ => by
      obtain ⟨w, e, hw, he⟩ := exists_edge_field_point (Y := prod Y Y) z p
      obtain ⟨i, hi⟩ := hc₁ w hw
      obtain ⟨j, hj⟩ := hc₂ w hw
      obtain ⟨_, ⟨f, rfl⟩, hpf, hf⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
          (show p ∈ ((W₁ i ⊓ W₂ j : TopologicalSpace.Opens _) : Set _) from
            ⟨(hW₁ i w e).1 hi (he ▸ rfl), (hW₂ j w e).1 hj (he ▸ rfl)⟩) (W₁ i ⊓ W₂ j).isOpen
      exact Set.mem_iUnion.2 ⟨⟨(f, i, j), hf⟩, hpf⟩
  have hS : ∀ (τ : S) (w : (prod Y Y).points _⦋0⦌) (e : Edge z w),
      IsUnit ((pointMap (animatedAlgebras.piZero k) (prod Y Y).proj e).hom τ.1.1) →
        (pullback.fst Y.proj Y.proj).app _ w ∈ P τ.1.2.1 ∧
          (pullback.snd Y.proj Y.proj).app _ w ∈ P τ.1.2.2 := fun τ w e he => by
    have := (range_comap_subset_basicOpen_iff _ _).2 he
    exact ⟨(hW₁ _ w e).2 fun _ h => (τ.2 (this h)).1, (hW₂ _ w e).2 fun _ h => (τ.2 (this h)).2⟩
  let g : S → κ → pointRing (animatedAlgebras.piZero k) (prod Y Y).proj z := fun τ t =>
    τ.1.1 * R τ.1.2.1 τ.1.2.2 t z
  have hg : ∀ (τ : S) (t : κ) (w : (prod Y Y).points _⦋0⦌) (e : Edge z w),
      IsUnit ((pointMap (animatedAlgebras.piZero k) (prod Y Y).proj e).hom (g τ t)) ↔
        IsUnit ((pointMap (animatedAlgebras.piZero k) (prod Y Y).proj e).hom τ.1.1) ∧
          IsUnit (r τ.1.2.1 τ.1.2.2 t ((pullback.snd Y.proj Y.proj).app _ w)) := fun τ t w e => by
    rw [map_mul, IsUnit.mul_iff, hR _ _ t e]
    exact and_congr_right fun _ => hRu _ _ t w
  choose v hv using fun a : ULift.{u + 1} (T × κ) =>
    isAffineSubprestack_isUnit (π := animatedAlgebras.piZero k) (X := Y.points)
      (q := (prod Y Y).proj) (f := Hom.points (prod.lift (𝟙 Y) (𝟙 Y))) (a := g a.down.1 a.down.2)
      hloc (prod Y Y).property fun w e he => by
        obtain ⟨h, h'⟩ := (hg _ _ w e).1 he
        obtain ⟨hi, hj⟩ := hS _ w e h
        exact exists_isStronglyInitial_baseChange_diagonal (hup _) (haff _) hi (h₁ _ _ _ _ hj h')
  -- they cover the points of the base change with values in fields
  have hcov' : ∀ (c : Y.points _⦋0⦌) (w : (prod Y Y).points _⦋0⦌) (e : Edge z w),
      (Hom.points (prod.lift (𝟙 Y) (𝟙 Y))).app _ c = w →
        IsField (pointRing (animatedAlgebras.piZero k) Y.proj c) → ∃ τ ∈ T, ∃ t,
          IsUnit ((pointMap (animatedAlgebras.piZero k) (prod Y Y).proj e).hom (g τ t)) := by
    intro c w e hw hc
    have e₁ : (pullback.fst Y.proj Y.proj).app _ w = c := hw ▸ ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.lift_fst _ _ _ :
        Hom.points (prod.lift (𝟙 Y) (𝟙 Y)) ≫ pullback.fst Y.proj Y.proj = 𝟙 _) (op ⦋0⦌)) c
    have e₂ : (pullback.snd Y.proj Y.proj).app _ w = c := hw ▸ ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.lift_snd _ _ _ :
        Hom.points (prod.lift (𝟙 Y) (𝟙 Y)) ≫ pullback.snd Y.proj Y.proj = 𝟙 _) (op ⦋0⦌)) c
    have hwf : IsField (pointRing (animatedAlgebras.piZero k) (prod Y Y).proj w) := Eq.subst
      (motive := fun y => IsField (pointRing (animatedAlgebras.piZero k) Y.proj y)) e₂.symm hc
    obtain ⟨τ, hτ, hu⟩ : ∃ τ ∈ T,
        IsUnit ((pointMap (animatedAlgebras.piZero k) (prod Y Y).proj e).hom τ.1.1) := by
      let := hwf.toField
      obtain ⟨τ, hτ, hp⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) (prod Y Y).proj e).hom.toRingHom ⊥)))
      exact ⟨τ, hτ, isUnit_iff_ne_zero.2 hp⟩
    obtain ⟨hi, hj⟩ := hS τ w e hu
    obtain ⟨t, ht⟩ := h₂ _ _ _ hwf (Eq.subst (motive := (· ∈ P τ.1.2.1)) (e₁.trans e₂.symm) hi) hj
    exact ⟨τ, hτ, t, (hg τ t w e).2 ⟨hu, ht⟩⟩
  exact ⟨_, inferInstance, fun a => (v a).1, isJointlySurjective_of_opens hv fun x hx =>
    have ⟨τ, hτ, t, h⟩ := hcov' x.1.1 _ (slicePointEdge x.1.2) x.2 hx
    ⟨⟨⟨⟨τ, hτ⟩, t⟩⟩, h⟩⟩

end ComplementaryLemmas.DerivedArtin
