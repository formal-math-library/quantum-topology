import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Coproducts
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.DisjointDiagonal
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.PartLocality
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex

/-!
# Disjoint unions of affine schemes

Let disjoint Zariski opens cover a prestack, where points over the zero ring may lie in several of
them.  Maps into a derived stack are determined by their values on the points over nonzero rings,
and among these points the prestack is the coproduct of the opens.  So maps from the prestack into a
derived stack are families of maps out of the opens.  In particular a derived stack with a disjoint
atlas of affine schemes is their disjoint union, formed in derived stacks.

## Main results

* `ComplementaryLemmas.DerivedArtin.restricts_nontrivial`: points over nonzero rings suffice.
* `ComplementaryLemmas.DerivedArtin.isLocalAlong_sigmaDesc`: maps out of a union of disjoint opens.
* `ComplementaryLemmas.DerivedArtin.IsDisjointAtlas.isUniversalMapTo`: the disjoint union of the affine
  schemes of a disjoint atlas.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.LeftLocalization
  ComplementaryLemmas.DerivedScheme

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k] {W : Over (animatedAlgebras k)}

/-- Maps into a derived stack are determined by their values on the points over nonzero rings. -/
theorem restricts_nontrivial (hW : IsDerivedStack W) {X : SSet.{u + 1}}
    {p : X ⟶ animatedAlgebras k} (hp : SSet.leftFibrations p) :
    Restricts (subι p (InfinityCat.fullSubcomplex X
      {x | Nontrivial (pointRing (animatedAlgebras.piZero k) p x)})) W := by
  have := animatedAlgebras.quasicategory k
  refine restricts_of_slices hp _ hW.1 fun x => ⟨InfinityCat.fullSubcomplex _
    {a | Nontrivial (pointRing (animatedAlgebras.piZero k) (sliceEnd _) a)},
      preimage_fullSubcomplex_eq _ _ fun a => ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sliceMap_sliceEnd p x) (op ⦋0⦌)) a
    change Nontrivial (pointRing (animatedAlgebras.piZero k) (𝟙 _)
      ((sliceMap p x ≫ sliceEnd (p.app _ x)).app _ a)) ↔ _
    rw [h]
    rfl
  · obtain ⟨c, hc, -, hci⟩ := exists_isStronglyInitial_slice (animatedAlgebras.piZero k) (p.app _ x)
    rcases subsingleton_or_nontrivial
      (pointRing (animatedAlgebras.piZero k) (𝟙 _) (p.app _ x)) with hs | hs
    · have hN : ({a | Nontrivial (pointRing (animatedAlgebras.piZero k) (sliceEnd (p.app _ x)) a)} :
          Set ((slice (p.app _ x)) _⦋0⦌)) = ∅ := Set.eq_empty_of_forall_notMem fun a ha => by
        have : Nontrivial (pointRing (animatedAlgebras.piZero k) (𝟙 _)
          ((sliceEnd (p.app _ x)).app _ a)) := ha
        exact not_subsingleton_iff_nontrivial.2 (RingHom.domain_nontrivial
          (edgeMap (animatedAlgebras.piZero k) (sliceEdge a)).hom.toRingHom) hs
      rw [hN]
      exact restricts_empty_of_subsingleton hW _ hs
    · have hcN : c ∈ ({a | Nontrivial
          (pointRing (animatedAlgebras.piZero k) (sliceEnd (p.app _ x)) a)} :
            Set ((slice (p.app _ x)) _⦋0⦌)) := by
        change Nontrivial (pointRing (animatedAlgebras.piZero k) (𝟙 _)
          ((sliceEnd (p.app _ x)).app _ c))
        rwa [hc]
      let R := InfinityCat.fullSubcomplex (slice (p.app _ x))
        {a | Nontrivial (pointRing (animatedAlgebras.piZero k) (sliceEnd (p.app _ x)) a)}
      let v : (R : SSet.{u + 1}) _⦋0⦌ := ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hcN⟩
      let j : Over.mk (SSet.yonedaEquiv.symm v ≫ R.ι ≫ sliceEnd (p.app _ x)) ⟶
          sub (sliceEnd (p.app _ x)) R := Over.homMk (SSet.yonedaEquiv.symm v) rfl
      have : Mono (subι (sliceEnd (p.app _ x)) R).left := inferInstanceAs (Mono R.ι)
      refine Restricts.of_comp_fst hW.1
        (restricts_of_leftAnodyne j (hci.fullSubcomplex v.2).leftAnodyne hW.1)
        (restricts_of_leftAnodyne _ ?_ hW.1)
      have h : (j ≫ subι (sliceEnd (p.app _ x)) R).left = SSet.yonedaEquiv.symm c :=
        SSet.yonedaEquiv_symm_comp v R.ι
      rw [h]
      exact hci.leftAnodyne

section

variable {X : SSet.{u + 1}} {p : X ⟶ animatedAlgebras k} {ι : Type u} {P : ι → Set (X _⦋0⦌)}

/-- **Maps out of a union of disjoint opens** into a derived stack are families of maps out of the
opens. -/
theorem isLocalAlong_sigmaDesc [Algebra ℚ k] (hW : IsDerivedStack W) (hp : SSet.leftFibrations p)
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) p (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) p x) → ∃ i, x ∈ P i)
    (hdis : ∀ i j, ∀ x ∈ P i, x ∈ P j → i = j ∨
      Subsingleton (pointRing (animatedAlgebras.piZero k) p x)) :
    IsLocalAlong (Over.homMk (Sigma.desc fun i => (InfinityCat.fullSubcomplex X (P i)).ι) :
      Over.mk ((Sigma.desc fun i => (InfinityCat.fullSubcomplex X (P i)).ι) ≫ p) ⟶
        Over.mk p) W := by
  have hup : ∀ i (a b : X _⦋0⦌), Edge a b → a ∈ P i → b ∈ P i := fun i _ _ e =>
    (hP i).mem_of_edge e
  let U := InfinityCat.fullSubcomplex X (⋃ i, P i)
  have hU : SSet.leftFibrations (U.ι ≫ p) := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (leftFibrations_fullSubcomplex_ι _ fun a b e h => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      exact Set.mem_iUnion.2 ⟨i, hup i a b e hi⟩) hp
  have hU' : ∀ i, SSet.leftFibrations ((InfinityCat.fullSubcomplex X (P i)).ι ≫ p) := fun i =>
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ (hup i)) hp
  -- the points over nonzero rings
  let L := InfinityCat.fullSubcomplex (U : SSet.{u + 1})
    {x | Nontrivial (pointRing (animatedAlgebras.piZero k) (U.ι ≫ p) x)}
  let L' := fun i => InfinityCat.fullSubcomplex (InfinityCat.fullSubcomplex X (P i) : SSet.{u + 1})
    {x | Nontrivial (pointRing (animatedAlgebras.piZero k)
      ((InfinityCat.fullSubcomplex X (P i)).ι ≫ p) x)}
  have hle : ∀ i, InfinityCat.fullSubcomplex X (P i) ≤ U := fun i _ _ h v =>
    Set.mem_iUnion.2 ⟨i, h v⟩
  let a : ∀ i, (L' i : SSet.{u + 1}) ⟶ (L : SSet.{u + 1}) := fun i =>
    InfinityCat.fullMap (Subcomplex.homOfLE (hle i)) fun _ hx => hx
  have ha : ∀ n, Function.Bijective fun q : Σ i, (L' i : SSet.{u + 1}).obj n =>
      (a q.1).app n q.2 := fun n => by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      have hxy : x.1.1 = y.1.1 := congrArg (fun z => z.1.1) h
      have hx := x.1.2 (SimplexCategory.const ⦋0⦌ n.unop 0)
      have hy := y.1.2 (SimplexCategory.const ⦋0⦌ n.unop 0)
      have hN := x.2 (SimplexCategory.const ⦋0⦌ n.unop 0)
      obtain rfl := (hdis i j _ hx (hxy ▸ hy)).resolve_right (not_subsingleton_iff_nontrivial.2 hN)
      obtain rfl : x = y := Subtype.ext (Subtype.ext hxy)
      rfl
    · have h : x.1.1 ∈ (InfinityCat.fullSubcomplex X (⋃₀ Set.range P)).obj n := by
        rw [Set.sUnion_range]
        exact x.1.2
      rw [fullSubcomplex_sUnion (by rintro _ ⟨i, rfl⟩; exact hup i), Subfunctor.sSup_obj] at h
      obtain ⟨_, ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩, hi⟩ := h
      exact ⟨⟨i, ⟨x.1.1, hi⟩, x.2⟩, rfl⟩
  obtain ⟨θ, hθ⟩ := exists_desc_of_bijective ha fun i => (L' i).ι ≫
    Sigma.ι (fun i => (InfinityCat.fullSubcomplex X (P i) : SSet.{u + 1})) i
  have hθp : θ ≫ Sigma.desc (fun i => (InfinityCat.fullSubcomplex X (P i)).ι) = L.ι ≫ U.ι :=
    hom_ext_of_surjective (fun n => (ha n).2) fun i => by
      rw [reassoc_of% (hθ i), Sigma.ι_desc]
      rfl
  let φ : Over.mk ((Sigma.desc fun i => (InfinityCat.fullSubcomplex X (P i)).ι) ≫ p) ⟶ Over.mk p :=
    Over.homMk (Sigma.desc fun i => (InfinityCat.fullSubcomplex X (P i)).ι)
  let θ' : sub (U.ι ≫ p) L ⟶
      Over.mk ((Sigma.desc fun i => (InfinityCat.fullSubcomplex X (P i)).ι) ≫ p) :=
    Over.homMk θ (by
      change θ ≫ Sigma.desc _ ≫ p = L.ι ≫ U.ι ≫ p
      rw [reassoc_of% hθp])
  have h₁ : Restricts θ' W := restricts_of_bijective
    (A := fun i => sub ((InfinityCat.fullSubcomplex X (P i)).ι ≫ p) (L' i))
    (A' := fun i => Over.mk ((InfinityCat.fullSubcomplex X (P i)).ι ≫ p))
    (f := fun i => subι _ (L' i)) (fun i => Over.homMk (a i) rfl)
    (fun i => Over.homMk (Sigma.ι (fun i =>
      (InfinityCat.fullSubcomplex X (P i) : SSet.{u + 1})) i) (Sigma.ι_desc_assoc _ _ _))
    (fun i => Over.OverMorphism.ext (hθ i).symm) (fun n => (ha n).2) (bijective_sigma_ι _)
    fun i => restricts_nontrivial hW (hU' i)
  have h₂ : Restricts (subι (U.ι ≫ p) L ≫ subι p U) W := by
    have := animatedAlgebras.quasicategory k
    exact (restricts_nontrivial hW hU).comp (restricts_iUnion_of_isZariskiOpen _ hW.1
      (restricts_unitArrows_of_isDerivedStack
        (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hW) exists_edge_field hp P hP
          hcov)
  refine IsLocalAlong.of_comp_left (g := θ') (isLocalAlong_of_restricts hW.1 h₁) ?_
  have e : θ' ≫ φ = subι (U.ι ≫ p) L ≫ subι p U := Over.OverMorphism.ext hθp
  exact e ▸ isLocalAlong_of_restricts hW.1 h₂

/-- The inclusion of strongly initial vertices in a coproduct is left anodyne. -/
theorem leftAnodyne_sigmaMap {S : ι → SSet.{u + 1}} {c : ∀ i, S i _⦋0⦌}
    (hc : ∀ i, IsStronglyInitial (c i)) :
    leftAnodyne (Limits.Sigma.map fun i => SSet.yonedaEquiv.symm (c i)) :=
  MorphismProperty.colimMap _ fun i => (hc i.as).leftAnodyne

/-- **Maps out of a disjoint union of affine schemes** into a derived stack are families of maps out
of the affine schemes. -/
theorem isLocalAlong_sigmaDesc_of_isStronglyInitial [Algebra ℚ k] (hW : IsDerivedStack W)
    (hp : SSet.leftFibrations p) (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) p (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) p x) → ∃ i, x ∈ P i)
    (hdis : ∀ i j, ∀ x ∈ P i, x ∈ P j → i = j ∨
      Subsingleton (pointRing (animatedAlgebras.piZero k) p x))
    {v : ∀ i, (InfinityCat.fullSubcomplex X (P i) : SSet.{u + 1}) _⦋0⦌}
    (hv : ∀ i, IsStronglyInitial (v i)) {S : ι → SSet.{u + 1}} {s : ∀ i, S i ⟶ X}
    {c : ∀ i, S i _⦋0⦌} (hc : ∀ i, IsStronglyInitial (c i))
    (h : ∀ i, (s i).app _ (c i) = (v i).1) :
    IsLocalAlong (Over.homMk (Sigma.desc s) : Over.mk (Sigma.desc s ≫ p) ⟶ Over.mk p) W := by
  let t := Sigma.desc fun i => (InfinityCat.fullSubcomplex X (P i)).ι
  let κ := Limits.Sigma.map fun i => SSet.yonedaEquiv.symm (v i)
  let l := Limits.Sigma.map fun i => SSet.yonedaEquiv.symm (c i)
  have hl : l ≫ Sigma.desc s = κ ≫ t := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_map_assoc, Sigma.ι_map_assoc, Sigma.ι_desc, Sigma.ι_desc]
    exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm (h i)).trans
      (SSet.yonedaEquiv_symm_comp (v i) (InfinityCat.fullSubcomplex X (P i)).ι).symm)
  let κ' : Over.mk (κ ≫ t ≫ p) ⟶ Over.mk (t ≫ p) := Over.homMk κ
  let l' : Over.mk (κ ≫ t ≫ p) ⟶ Over.mk (Sigma.desc s ≫ p) :=
    Over.homMk l (by
      change l ≫ Sigma.desc s ≫ p = κ ≫ t ≫ p
      rw [reassoc_of% hl])
  have hl' : Restricts l' W := restricts_of_leftAnodyne l' (leftAnodyne_sigmaMap hc) hW.1
  have hκ' : Restricts κ' W := restricts_of_leftAnodyne κ' (leftAnodyne_sigmaMap hv) hW.1
  refine IsLocalAlong.of_comp_left (g := l') (isLocalAlong_of_restricts hW.1 hl') ?_
  have e : l' ≫ (Over.homMk (Sigma.desc s) : Over.mk (Sigma.desc s ≫ p) ⟶ Over.mk p) =
      κ' ≫ (Over.homMk t : Over.mk (t ≫ p) ⟶ Over.mk p) := Over.OverMorphism.ext hl
  rw [e]
  exact (isLocalAlong_of_restricts hW.1 hκ').comp (isLocalAlong_sigmaDesc hW hp hP hcov hdis)

end

/-- **The disjoint union of affine schemes**: a derived stack with a disjoint atlas is the universal
derived stack under the coproduct of the affine schemes of the atlas. -/
theorem IsDisjointAtlas.isUniversalMapTo [Algebra ℚ k] {Y : Prestack k} {ι : Type u}
    {y : ι → AffineOver Y.obj} (h : IsDisjointAtlas Y y) (hY : IsDerivedStack Y.obj) :
    IsUniversalMapTo IsDerivedStack (Over.homMk (Sigma.desc fun i => (y i).toStack) :
      Over.mk ((Sigma.desc fun i => (y i).toStack) ≫ Y.proj) ⟶ Y.obj) := by
  refine ⟨Y.property, hY, fun W _ hW => ?_⟩
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  choose P hP hy using id h.1.1
  have hmem := fun i => mem_iff_nonempty_edge (hP i) (hy i).choose_spec
  exact isLocalAlong_sigmaDesc_of_isStronglyInitial hW Y.property hP
    (fun x hx => (h.1.2 x hx).imp fun i => (hmem i x).2)
    (fun i j x hi hj => h.2 i j x ((hmem i x).1 hi) ((hmem j x).1 hj))
    (fun i => (hy i).choose_spec) (fun i => HomInitial.isStronglyInitial_identity (y i))
    fun i => SSet.yonedaEquiv_const (y i)

end ComplementaryLemmas.DerivedArtin
