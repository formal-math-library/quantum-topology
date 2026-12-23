import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorPairs
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceEdges
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Canon.Lemmas.DerivedGeometry.Sieves.SliceIdentity

/-!
# Arrows into the locus of invertibility of a function

For a function on a prestack, an arrow out of a point into the locus where the function is
invertible whose ring map is the localisation at the value of the function is initial over its
source among all arrows into the locus.

## Main results

* `InfinityCat.LeftLocalization.isInitialOver_slicePairsTo_app`: initial among the arrows out of
  a point is initial over the source.
* `DerivedGeometry.isInitialOver_slicePairsTo_of_factor`: coCartesian arrows through which all
  others factor on rings.
* `DerivedGeometry.isInitialOver_slicePairsTo_unitLocus`: localisations.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat.mappingFibration

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S X : SSet.{u}}

/-- An arrow out of `s` into a value of `G`, as an arrow into a value of `G`. -/
abbrev slicePairsTo (G : X ⟶ S) (s : S _⦋0⦌) :
    pullback G (sliceEnd s) ⟶ pullback G (arrowTarget S) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- **Initial among the arrows out of a point is initial over the source.** -/
theorem isInitialOver_slicePairsTo_app [SSet.Quasicategory S] (G : X ⟶ S) (s : S _⦋0⦌)
    {u : (pullback G (sliceEnd s)) _⦋0⦌} (h : IsStronglyInitial u) :
    IsInitialOver (pullback.snd G (arrowTarget S) ≫ arrowSource S)
      ((slicePairsTo G s).app _ u) := by
  let Φ : pullback G (sliceEnd s) ⟶ underObjects G s :=
    pullback.lift (pullback.snd _ _ ≫ pullback.snd _ _) (pullback.fst _ _) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst]
        change _ ≫ _ ≫ arrowSource S = _
        rw [← pullback.condition]
        simp only [SSet.comp_const]
      · simp only [Category.assoc, lift_snd]
        exact pullback.condition.symm)
  let Ψ : underObjects G s ⟶ pullback G (sliceEnd s) :=
    pullback.lift (pullback.snd _ _)
      (pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (pullback.fst _ _) (by
        have e := (pullback.condition (f := lift (arrowEnd S 0) (arrowEnd S 1))
          (g := lift (SSet.const s) G)) =≫ CartesianMonoidalCategory.fst S S
        simp only [Category.assoc, lift_fst, SSet.comp_const] at e
        rw [SSet.comp_const]
        exact e.symm)) (by
        have e := (pullback.condition (f := lift (arrowEnd S 0) (arrowEnd S 1))
          (g := lift (SSet.const s) G)) =≫ CartesianMonoidalCategory.snd S S
        simp only [Category.assoc, lift_snd] at e
        rw [pullback.lift_snd_assoc]
        exact e.symm)
  have Φ₁ : Φ ≫ pullback.fst _ _ = pullback.snd _ _ ≫ pullback.snd _ _ := pullback.lift_fst _ _ _
  have Φ₂ : Φ ≫ pullback.snd _ _ = pullback.fst _ _ := pullback.lift_snd _ _ _
  have Ψ₁ : Ψ ≫ pullback.fst _ _ = pullback.snd _ _ := pullback.lift_fst _ _ _
  have Ψ₂ : Ψ ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pullback.fst _ _ :=
    (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have : IsIso Φ := ⟨Ψ,
    pullback.hom_ext (((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) Ψ₁)).trans
        (Φ₂.trans (Category.id_comp _).symm))
      (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) Ψ₂))).trans
          (Φ₁.trans (((Category.assoc _ _ _).trans (Category.id_comp _)).symm)))),
    pullback.hom_ext (((Category.assoc _ _ _).trans (congrArg (Ψ ≫ ·) Φ₁)).trans
        (Ψ₂.trans (Category.id_comp _).symm))
      (((Category.assoc _ _ _).trans (congrArg (Ψ ≫ ·) Φ₂)).trans
        (Ψ₁.trans (Category.id_comp _).symm))⟩
  have e : Φ ≫ underToArrowsInto G s = slicePairsTo G s :=
    pullback.hom_ext (((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·)
        (pullback.lift_fst _ _ _))).trans (Φ₂.trans (pullback.lift_fst _ _ _).symm))
      (((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) (pullback.lift_snd _ _ _))).trans
        (Φ₁.trans (pullback.lift_snd _ _ _).symm))
  rw [← e]
  exact isInitialOver_source_of_isStronglyInitial G ((isStronglyInitial_app_iff_of_isIso Φ u).2 h)

/-- A point of the preimage of a full simplicial subset that is initial there is initial in the
pullback of the subset. -/
theorem isStronglyInitial_pullback_fullSubcomplex {L : SSet.{u}} (p : L ⟶ X) (P : Set (X _⦋0⦌))
    {u : (pullback (fullSubcomplex X P).ι p) _⦋0⦌}
    (hu : (pullback.snd (fullSubcomplex X P).ι p).app _ u ∈ {l | p.app _ l ∈ P})
    (h : IsStronglyInitial (X := (fullSubcomplex L {l | p.app _ l ∈ P} : SSet.{u}))
      ⟨(pullback.snd (fullSubcomplex X P).ι p).app _ u, (vertex_mem_fullSubcomplex_iff _).2 hu⟩) :
    IsStronglyInitial u := by
  intro n σ hσ
  let g := σ ≫ pullback.snd (fullSubcomplex X P).ι p
  have hg : ∀ b, g.app (op ⦋0⦌) b ∈ {l | p.app _ l ∈ P} := fun b => by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := (fullSubcomplex X P).ι) (g := p)) (op ⦋0⦌)) (σ.app _ b)
    change p.app _ (g.app _ b) ∈ P
    refine Set.mem_of_eq_of_mem e.symm ?_
    exact (vertex_mem_fullSubcomplex_iff _).1
      ((pullback.fst (fullSubcomplex X P).ι p).app _ (σ.app _ b)).2
  obtain ⟨η, hη⟩ := h n (SSet.Subcomplex.lift g (range_le_fullSubcomplex _ hg))
    (Subtype.ext (congrArg ((pullback.snd (fullSubcomplex X P).ι p).app _) hσ))
  have hmem : ∀ b, ((η ≫ (fullSubcomplex L _).ι) ≫ p).app (op ⦋0⦌) b ∈ P := fun b =>
    (vertex_mem_fullSubcomplex_iff (P := {l | p.app _ l ∈ P}) _).1 (η.app _ b).2
  refine ⟨pullback.lift (SSet.Subcomplex.lift _ (range_le_fullSubcomplex _ hmem))
    (η ≫ (fullSubcomplex L _).ι) (SSet.Subcomplex.lift_ι _ _), ?_⟩
  have hs : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ η) ≫
      (fullSubcomplex L {l | p.app _ l ∈ P}).ι = g := by
    rw [hη, SSet.Subcomplex.lift_ι]
  refine pullback.hom_ext ?_ ?_
  · rw [← cancel_mono (fullSubcomplex X P).ι]
    simp only [Category.assoc, pullback.lift_fst, SSet.Subcomplex.lift_ι, pullback.condition]
    rw [← Category.assoc, ← Category.assoc, hs, Category.assoc]
  · simp only [Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, hs]

end InfinityCat.LeftLocalization

namespace DerivedGeometry

open InfinityCat InfinityCat.LeftLocalization

variable {k : Type u} [CommRing k] {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : X ⟶ B}

/-- The edge of the degenerate arrow is degenerate. -/
theorem sliceEdge_identityArrow_edge (x : X _⦋0⦌) :
    (sliceEdge (identityArrow x)).edge = X.σ 0 x := by
  let l := sliceLift (Z := (Δ[0] : SSet.{u + 1})) (SSet.const x) (SSet.comp_const _ _)
  have hσ : (slice x).σ 0 (identityArrow x) =
      l.app _ ((Δ[0] : SSet.{u + 1}).σ 0 (SSet.yonedaEquiv (𝟙 Δ[0]))) :=
    (NatTrans.naturality_apply l (SimplexCategory.σ 0).op _).symm
  change (sliceEval x).app _ (cyl arrow ((slice x).σ 0 (identityArrow x))) = _
  rw [hσ]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (whiskerLeft_sliceLift_sliceEval (Z := (Δ[0] : SSet.{u + 1})) (SSet.const x)
      (SSet.comp_const _ _)) (op ⦋1⦌))
    ((arrow, (Δ[0] : SSet.{u + 1}).σ 0 (SSet.yonedaEquiv (𝟙 Δ[0]))) :
      ((Δ[1] : SSet.{u + 1}) ⊗ Δ[0] : SSet.{u + 1}) _⦋1⦌)).trans ?_
  exact congrArg (fun g => X.map g x) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

/-- **A coCartesian arrow into a set of points through which all arrows into it factor on rings
is initial over its source** among the arrows into that set. -/
theorem isInitialOver_slicePairsTo_of_factor [SSet.Quasicategory B] (hq : SSet.leftFibrations q)
    (P : Set (X _⦋0⦌)) (x : X _⦋0⦌)
    (w : (pullback (InfinityCat.fullSubcomplex X P).ι (sliceEnd x)) _⦋0⦌)
    (hco : IsCoCartesianEdge π (q.app _ (sliceEdge ((pullback.snd _ _ : _ ⟶ slice x).app _ w)).edge))
    (hepi : Epi (pointMap π q (sliceEdge ((pullback.snd _ _ : _ ⟶ slice x).app _ w))))
    (hfac : ∀ (z : X _⦋0⦌) (h : SSet.Edge x z), z ∈ P → ∃ g,
      pointMap π q (sliceEdge ((pullback.snd _ _ : _ ⟶ slice x).app _ w)) ≫ g = pointMap π q h) :
    IsInitialOver (pullback.snd (InfinityCat.fullSubcomplex X P).ι (arrowTarget X) ≫
        arrowSource X)
      ((slicePairsTo (InfinityCat.fullSubcomplex X P).ι x).app _ w) := by
  have := quasicategory_of_leftFibrations hq
  have hπ := innerFibration_of_quasicategory_nerve π
  refine isInitialOver_slicePairsTo_app _ x ?_
  let a : (slice x) _⦋0⦌ :=
    (pullback.snd (InfinityCat.fullSubcomplex X P).ι (sliceEnd x)).app _ w
  have hmem : (sliceEnd x).app _ a ∈ P :=
    Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := (InfinityCat.fullSubcomplex X P).ι)
        (g := sliceEnd x)) (op ⦋0⦌)) w).symm
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1
        ((pullback.fst (InfinityCat.fullSubcomplex X P).ι (sliceEnd x)).app _ w).2)
  have hσ : SSet.leftFibrations (sliceEnd x ≫ q) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd x) hq
  obtain ⟨E⟩ := (isStronglyInitial_identityArrow x).nonempty_edge a
  -- the end of that edge has the class of the arrow
  have key : ∀ (z : X _⦋0⦌) (d : SSet.Edge x z) (_ : d.edge = X.σ 0 x)
      (E' : SSet.Edge z ((sliceEnd x).app _ a)) (c : SSet.Edge x ((sliceEnd x).app _ a)),
      SSet.Edge.CompStruct d E' c → SSet.Edge.CompStruct (SSet.Edge.id x) (sliceEdge a) c →
      IsCoCartesianEdge π (q.app _ E'.edge) ∧ Epi (pointMap π q E') ∧
        ∀ (y : X _⦋0⦌) (h : SSet.Edge z y), y ∈ P →
          ∃ g, pointMap π q E' ≫ g = pointMap π q h := by
    intro z d hd E' c t₁ t₂
    obtain rfl : z = x := d.tgt_eq.symm.trans ((congrArg (X.δ 0) hd).trans
      (SSet.δ_comp_σ_self'_apply (by rfl) x))
    obtain rfl : d = SSet.Edge.id z := SSet.Edge.ext hd
    have h₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t₁⟩
    have h₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t₂⟩
    have h₁' : SSet.Truncated.HomotopyCategory.homMk E'.toTruncated =
        SSet.Truncated.HomotopyCategory.homMk c.toTruncated :=
      ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _).symm)).trans h₁
    have h₂' : SSet.Truncated.HomotopyCategory.homMk (sliceEdge a).toTruncated =
        SSet.Truncated.HomotopyCategory.homMk c.toTruncated :=
      ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _).symm)).trans h₂
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (sliceEdge a) (SSet.Edge.id _) E').2
      ((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
        ((Category.comp_id _).trans (h₂'.trans h₁'.symm)))
    have hid : InfinityCat.IsInvertibleEdge (SSet.Edge.id ((sliceEnd z).app _ a)) :=
      ⟨SSet.Edge.id _, SSet.Edge.id _, ⟨SSet.Edge.CompStruct.idComp _⟩,
        ⟨SSet.Edge.CompStruct.idComp _⟩⟩
    have hmap : pointMap π q (sliceEdge a) = pointMap π q E' := by
      have h := nerve.homEquiv_comp (s.map (q ≫ π))
      rw [SSet.Edge.map_id] at h
      exact ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (nerve.homEquiv_id _).symm)).trans h
    refine ⟨?_, hmap ▸ hepi, fun y h hy => ?_⟩
    · rw [show q.app _ E'.edge = B.δ 1 (s.map q).simplex from (s.map q).d₁.symm]
      refine IsCoCartesianEdge.long_of_triangle hπ (s.map q).simplex ?_ ?_
      · rw [(s.map q).d₂]
        exact hco
      · rw [(s.map q).d₀]
        exact isCoCartesianEdge_of_isInvertibleEdge hπ _
          ((InfinityCat.isInvertibleEdge_iff_edge _).1 (hid.map q))
    · obtain ⟨g, hg⟩ := hfac y h hy
      exact ⟨g, (congrArg (· ≫ g) hmap.symm).trans hg⟩
  obtain ⟨t₁⟩ := nonempty_compStruct_upper E
  obtain ⟨t₂⟩ := nonempty_compStruct_lower E
  obtain ⟨hc, he, hf⟩ := key _ _ (sliceEdge_identityArrow_edge x) _ _ t₁ t₂
  refine isStronglyInitial_pullback_fullSubcomplex (sliceEnd x) _ hmem ?_
  have : Epi (nerve.homEquiv (E.map ((sliceEnd x ≫ q) ≫ π))) := he
  exact IsStronglyInitial.push_nerve (π := π) hσ (Set.subset_univ _)
    (Q := {l | (sliceEnd x).app _ l ∈ P})
    (isStronglyInitial_univ (isStronglyInitial_identityArrow x))
    (z := ⟨a, (vertex_mem_fullSubcomplex_iff _).2 hmem⟩) E hc
    fun l hl h => hf _ (h.map (sliceEnd x)) hl

/-- **An arrow that localises at the value of a function is initial over its source** among the
arrows into the locus where the function is invertible. -/
theorem isInitialOver_slicePairsTo_unitLocus [SSet.Quasicategory B] (hq : SSet.leftFibrations q)
    {r : ∀ x : X _⦋0⦌, pointRing π q x} (hr : IsNaturalElement π q r) (x : X _⦋0⦌)
    (w : (pullback (InfinityCat.fullSubcomplex X (unitLocus π q r)).ι (sliceEnd x)) _⦋0⦌)
    (hw : IsLocalisationAt π ((sliceEdge ((pullback.snd _ _ : _ ⟶ slice x).app _ w)).map q)
      (r x)) :
    IsInitialOver (pullback.snd (InfinityCat.fullSubcomplex X (unitLocus π q r)).ι (arrowTarget X) ≫
        arrowSource X)
      ((slicePairsTo (InfinityCat.fullSubcomplex X (unitLocus π q r)).ι x).app _ w) :=
  isInitialOver_slicePairsTo_of_factor hq _ x w hw.isCoCartesian hw.epi fun z h hz => by
    obtain ⟨g, hg, -⟩ := hw.existsUnique _ (pointMap π q h) (by
      have hz' : IsUnit (r z) := hz
      rwa [← hr h] at hz')
    exact ⟨g, hg⟩

end DerivedGeometry
