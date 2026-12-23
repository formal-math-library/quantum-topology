import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AffineLocal
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.ZeroCover
import Canon.Lemmas.InfinityCat.MonoLocal
import Canon.Lemmas.InfinityCat.RestrictsPullback

/-!
# Affine diagonals from covers of the pairs of points

Let `q : Y ⟶ B` be left fibred over an infinity-category of algebras with localisations, pushouts
and an initial object, in which algebras glue, and let maps into `q` and into representables
descend along basic covers.  Suppose that on the ring of every pair of points there are functions,
each inverted only at pairs whose entries lie in two affine parts of `Y` with affine intersection,
with a combination equal to one at every point of the diagonal.  Then the diagonal of `q`
is affine: its base change to a pair is
locally affine over an affine.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.1.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_of_subsingleton`: only zero rings.
* `DerivedGeometry.hasAffineDiagonal_of_pairs_loci`: the criterion, for pairs in two affine
  parts meeting in an affine one, with refinements on the diagonal.
* `DerivedGeometry.hasAffineDiagonal_of_refinedLoci`: the case of one affine part.
* `DerivedGeometry.hasAffineDiagonal_of_loci`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} [SSet.Quasicategory B]
  {π : B ⟶ nerve (CommAlgCat.{u} k)} {q : Y ⟶ B}
  (hπ : HasLocalisations π) (hq : SSet.leftFibrations q) (hd : HasBasicDescent π q)

/-- A left fibration with a map into another and back, homotopic to the identity over the base,
inherits descent; in particular one with an initial vertex inherits it from the slices. -/
theorem hasBasicDescent_of_isStronglyInitial
    (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s)) {L : SSet.{u + 1}} {p : L ⟶ B}
    (hp : SSet.leftFibrations p) {l : L _⦋0⦌} (hl : IsStronglyInitial l) :
    HasBasicDescent π p := by
  intro s n f hf
  obtain ⟨c, hc, -, hci⟩ := exists_isStronglyInitial_slice π (p.app _ l)
  obtain ⟨F, hF, hFl⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (leftFibrations_sliceEnd _) p hl c hc
  obtain ⟨G, hG, hGc⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hp (sliceEnd _) hci l
    hc.symm
  obtain ⟨H, h₀, h₁, hH⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hp hl (𝟙 L)
    (F ≫ G)
    (by rw [Category.id_comp, Category.assoc, hG, hF])
    ((congrArg (G.app _) hFl).trans hGc).symm
  rw [Category.id_comp] at hH
  exact Restricts.of_homotopyRetract hp
    (Over.homMk F hF : Over.mk p ⟶ Over.mk (sliceEnd (p.app _ l)))
    (Over.homMk G hG : Over.mk (sliceEnd (p.app _ l)) ⟶ Over.mk p) H hH h₀ h₁
    (hrep _ s n f hf)

/-- A strongly initial vertex is one of the full simplicial subset of all vertices. -/
theorem isStronglyInitial_univ {X : SSet.{u + 1}} {x : X _⦋0⦌} (hx : IsStronglyInitial x) :
    IsStronglyInitial (X := (fullSubcomplex X Set.univ : SSet.{u + 1}))
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 (Set.mem_univ _)⟩ := fun n σ hσ => by
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ (fullSubcomplex X Set.univ).ι) (congrArg Subtype.val hσ)
  refine ⟨SSet.Subcomplex.lift τ (range_le_fullSubcomplex _ fun _ => Set.mem_univ _), ?_⟩
  rw [← cancel_mono (fullSubcomplex X Set.univ).ι, Category.assoc, SSet.Subcomplex.lift_ι, hτ]

include hπ hq hd in
/-- A left fibration with descent all whose rings of points are zero has an initial point. -/
theorem exists_isStronglyInitial_of_subsingleton (hinit : ∃ o : B _⦋0⦌, IsStronglyInitial o)
    (hall : ∀ y, Subsingleton (pointRing π q y)) : ∃ y : Y _⦋0⦌, IsStronglyInitial y := by
  obtain ⟨o, ho⟩ := hinit
  -- the zero algebras have an initial one
  let r : ∀ s : B _⦋0⦌, pointRing π (𝟙 B) s := fun _ => 0
  have hr : IsNaturalElement π (𝟙 B) r := fun _ => map_zero _
  have hid : SSet.leftFibrations (𝟙 B) :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have hou := isStronglyInitial_univ ho
  obtain ⟨z, -, hz, -, hzinit⟩ :=
    exists_isStronglyInitial_inter_unitLocus hπ hid hr (fun _ => id) (hx := Set.mem_univ _) hou
  let Z : Set (B _⦋0⦌) := Set.univ ∩ unitLocus π (𝟙 B) r
  have hsub : ∀ {s : B _⦋0⦌}, s ∈ Z → Subsingleton (pointRing π (𝟙 B) s) := fun h =>
    subsingleton_of_zero_eq_one (isUnit_zero_iff.1 h.2)
  have hrange : ∀ y : Y _⦋0⦌, q.app _ y ∈ Z := fun y =>
    ⟨Set.mem_univ _, have := hall y; isUnit_of_subsingleton (0 : pointRing π q y)⟩
  -- over them the left fibration is trivial
  let ι := (fullSubcomplex B Z).ι
  let q₀ : Y ⟶ (fullSubcomplex B Z : SSet.{u + 1}) :=
    SSet.Subcomplex.lift q (range_le_fullSubcomplex _ hrange)
  have hι : SSet.leftFibrations ι := leftFibrations_fullSubcomplex_ι _
    fun e h => ⟨Set.mem_univ _, hr.mem_unitLocus_of_edge e h.2⟩
  have hq₀ : SSet.leftFibrations q₀ := by
    intro A C i hi
    refine ⟨fun {a b} sq => ?_⟩
    have := hq i hi
    have sq' : CommSq a i q (b ≫ ι) := ⟨(sq.w =≫ ι).trans (Category.assoc _ _ _)⟩
    exact ⟨⟨⟨sq'.lift, sq'.fac_left, (cancel_mono ι).1 sq'.fac_right⟩⟩⟩
  have : Mono (Over.mk ι).hom := inferInstanceAs (Mono ι)
  have htriv : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp q₀ := by
    refine SSet.leftFibrations.rlp_monomorphisms_of_locally (W := Over.mk q) (M := Over.mk ι)
      hq hι (Over.homMk q₀ (SSet.Subcomplex.lift_ι _ _)) hq₀ fun x => ?_
    have hx : x.1 ∈ Z := (vertex_mem_fullSubcomplex_iff _).1 x.2
    obtain ⟨c, hc, -, hci⟩ := exists_isStronglyInitial_slice π x.1
    obtain ⟨b, hb, hbc⟩ :=
      SSet.leftFibrations.exists_map_of_isStronglyInitial hι (sliceEnd x.1) hci x hc.symm
    let f : Fin 0 → pointRing π (𝟙 B) x.1 := Fin.elim0
    have hf : Ideal.span (Set.range f) = ⊤ :=
      have := hsub hx
      Subsingleton.elim _ _
    refine ⟨_, _, subι (sliceEnd x.1) (fullSubcomplex _ (unitArrows π f)), inferInstance,
      Over.homMk b hb, c, hd x.1 0 f hf,
      (SSet.restricts_iff_isLocalAlong hι _).2
        (SSet.isLocalAlong_of_mono _ hι fun _ => ⟨Over.homMk b hb⟩), ?_, hbc, fun s => ?_⟩
    · rw [← SSet.yonedaEquiv_symm_zero c]
      exact hci.leftAnodyne
    · exact ((vertex_mem_fullSubcomplex_iff _).1 s.2).choose.elim0
  exact (exists_isStronglyInitial_iff_of_trivialFibration htriv).2 ⟨_, hzinit⟩

include hq in
/-- Let `σ : L ⟶ Y ×_B Y` be a left fibration that carries an upward closed set of points with an
initial one into the pairs in `P` and `Q`, two affine parts of `Y` with affine intersection.  The
points of its base change along the diagonal that lie over this set have an initial one. -/
theorem exists_isStronglyInitial_pairs_locus
    (hpush : InfinityCat.HasColimitsOfShape
      (Limits.pushout InfinityCat.intervalZero.{u + 1} InfinityCat.intervalZero.{u + 1}) B)
    (hinit : ∃ o : B _⦋0⦌, IsStronglyInitial o) {L : SSet.{u + 1}} (σ : L ⟶ pullback q q)
    (hσ : SSet.leftFibrations σ) {U : Set (L _⦋0⦌)}
    (hUc : ∀ {x y : L _⦋0⦌}, SSet.Edge x y → x ∈ U → y ∈ U)
    (hUinit : ∃ o : (fullSubcomplex L U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o)
    {P Q : Set (Y _⦋0⦌)} (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
    (hQ : ∀ x y, SSet.Edge x y → x ∈ Q → y ∈ Q)
    (hPinit : ∃ o : (fullSubcomplex Y P : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o)
    (hQinit : ∃ o : (fullSubcomplex Y Q : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o)
    (hPQinit : ∃ o : (fullSubcomplex Y (P ∩ Q) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o)
    (hU : ∀ x ∈ U, (pullback.fst q q).app _ (σ.app _ x) ∈ P ∧
      (pullback.snd q q).app _ (σ.app _ x) ∈ Q) :
    ∃ v : (fullSubcomplex (pullback σ (pullback.diagonal q))
      {x | (pullback.fst σ (pullback.diagonal q)).app _ x ∈ U} : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial v := by
  let δ : Y ⟶ pullback q q := pullback.diagonal q
  -- the affine parts and the map from their intersection to their pairs
  let ιP := (fullSubcomplex Y P).ι
  let ιQ := (fullSubcomplex Y Q).ι
  let ιI := (fullSubcomplex Y (P ∩ Q)).ι
  have hqP : SSet.leftFibrations (ιP ≫ q) := MorphismProperty.comp_mem
    SSet.leftHornInclusions.rlp _ _ (leftFibrations_fullSubcomplex_ι _ fun e h => hP _ _ e h) hq
  have hqQ : SSet.leftFibrations (ιQ ≫ q) := MorphismProperty.comp_mem
    SSet.leftHornInclusions.rlp _ _ (leftFibrations_fullSubcomplex_ι _ fun e h => hQ _ _ e h) hq
  have hpairs := SSet.leftFibrations.fst_comp_pullback hqP hqQ
  have : SSet.Quasicategory (pullback (ιP ≫ q) (ιQ ≫ q)) := quasicategory_of_leftFibrations hpairs
  have hid : SSet.leftFibrations (𝟙 B) :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  let δI : (fullSubcomplex Y (P ∩ Q) : SSet.{u + 1}) ⟶ pullback (ιP ≫ q) (ιQ ≫ q) :=
    pullback.lift
      (SSet.Subcomplex.lift ιI (range_le_fullSubcomplex _ fun y =>
        ((vertex_mem_fullSubcomplex_iff _).1 y.2).1))
      (SSet.Subcomplex.lift ιI (range_le_fullSubcomplex _ fun y =>
        ((vertex_mem_fullSubcomplex_iff _).1 y.2).2))
      (by simp only [ιP, ιQ, SSet.Subcomplex.lift_ι_assoc])
  have hδI : IsAffineMorphism δI := by
    refine isAffineMorphism_of_isStronglyInitial hpush δI hpairs ?_ hPQinit ?_
    · simp only [δI, ιP, pullback.lift_fst_assoc, SSet.Subcomplex.lift_ι_assoc]
      exact MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
        (leftFibrations_fullSubcomplex_ι _ fun e h => ⟨hP _ _ e h.1, hQ _ _ e h.2⟩) hq
    · exact (isAffineMorphism_of_isStronglyInitial hpush (ιQ ≫ q) hid
        (by rwa [Category.comp_id]) hQinit hinit).exists_isStronglyInitial_pullback hqP
          hPinit.choose_spec
  let M : pullback (ιP ≫ q) (ιQ ≫ q) ⟶ pullback q q := pullback.map _ _ q q ιP ιQ (𝟙 B)
    (Category.comp_id _) (Category.comp_id _)
  have : Mono M := ⟨fun a b h => pullback.hom_ext
    ((cancel_mono ιP).1 (by
      simpa only [M, Category.assoc, pullback.lift_fst] using h =≫ pullback.fst q q))
    ((cancel_mono ιQ).1 (by
      simpa only [M, Category.assoc, pullback.lift_snd] using h =≫ pullback.snd q q))⟩
  let ιU := (fullSubcomplex L U).ι
  let σP : (fullSubcomplex L U : SSet.{u + 1}) ⟶ pullback (ιP ≫ q) (ιQ ≫ q) := pullback.lift
    (SSet.Subcomplex.lift (ιU ≫ σ ≫ pullback.fst q q) (range_le_fullSubcomplex _ fun y =>
      (hU y.1 ((vertex_mem_fullSubcomplex_iff _).1 y.2)).1))
    (SSet.Subcomplex.lift (ιU ≫ σ ≫ pullback.snd q q) (range_le_fullSubcomplex _ fun y =>
      (hU y.1 ((vertex_mem_fullSubcomplex_iff _).1 y.2)).2))
    (by simp only [ιP, ιQ, SSet.Subcomplex.lift_ι_assoc, Category.assoc, pullback.condition])
  have hσM : σP ≫ M = ιU ≫ σ := by
    refine pullback.hom_ext ?_ ?_ <;> rw [Category.assoc]
    · rw [pullback.lift_fst, pullback.lift_fst_assoc, SSet.Subcomplex.lift_ι, Category.assoc]
    · rw [pullback.lift_snd, pullback.lift_snd_assoc, SSet.Subcomplex.lift_ι, Category.assoc]
  have hs : SSet.leftFibrations (ιU ≫ σ) := MorphismProperty.comp_mem
    SSet.leftHornInclusions.rlp _ _ (leftFibrations_fullSubcomplex_ι _ hUc) hσ
  have hσP : SSet.leftFibrations σP := by
    intro A C i hi
    refine ⟨fun {a b} sq => ?_⟩
    have := hs i hi
    have sq' : CommSq a i (ιU ≫ σ) (b ≫ M) :=
      ⟨by rw [← hσM, ← Category.assoc, sq.w, Category.assoc]⟩
    exact ⟨⟨⟨sq'.lift, sq'.fac_left, (cancel_mono M).1 (by
      rw [Category.assoc, hσM, sq'.fac_right])⟩⟩⟩
  obtain ⟨o₁, ho₁⟩ := hUinit
  obtain ⟨v, hv⟩ := hδI.exists_isStronglyInitial_pullback hσP ho₁
  -- the points over the set are their fibre product
  have hδM : δI ≫ M = ιI ≫ δ := by
    refine pullback.hom_ext ?_ ?_ <;> rw [Category.assoc, Category.assoc]
    · rw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.diagonal_fst,
        SSet.Subcomplex.lift_ι, Category.comp_id]
    · rw [pullback.lift_snd, pullback.lift_snd_assoc, pullback.diagonal_snd,
        SSet.Subcomplex.lift_ι, Category.comp_id]
  let R : Set ((pullback σ δ) _⦋0⦌) := {x | (pullback.fst σ δ).app _ x ∈ U}
  let forth₀ : pullback σP δI ⟶ pullback σ δ :=
    pullback.lift (pullback.fst _ _ ≫ ιU) (pullback.snd _ _ ≫ ιI)
      (by rw [Category.assoc, Category.assoc, ← hσM, ← hδM, pullback.condition_assoc])
  have hfst : forth₀ ≫ pullback.fst σ δ = pullback.fst _ _ ≫ ιU := pullback.lift_fst _ _ _
  let forth : pullback σP δI ⟶ (fullSubcomplex (pullback σ δ) R : SSet.{u + 1}) :=
    SSet.Subcomplex.lift forth₀ (range_le_fullSubcomplex _ fun y => by
      change (forth₀ ≫ pullback.fst σ δ).app _ y ∈ U
      rw [hfst]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((pullback.fst σP _).app _ y).2)
  let ιR := (fullSubcomplex (pullback σ δ) R).ι
  have hfd : pullback.fst σ δ ≫ σ ≫ pullback.fst q q = pullback.snd σ δ := by
    rw [pullback.condition_assoc, pullback.diagonal_fst, Category.comp_id]
  have hsd : pullback.fst σ δ ≫ σ ≫ pullback.snd q q = pullback.snd σ δ := by
    rw [pullback.condition_assoc, pullback.diagonal_snd, Category.comp_id]
  let back : (fullSubcomplex (pullback σ δ) R : SSet.{u + 1}) ⟶ pullback σP δI :=
    pullback.lift
      (SSet.Subcomplex.lift (ιR ≫ pullback.fst σ δ) (range_le_fullSubcomplex _ fun y =>
        ((vertex_mem_fullSubcomplex_iff (P := R) y.1).1 y.2 :)))
      (SSet.Subcomplex.lift (ιR ≫ pullback.snd σ δ) (range_le_fullSubcomplex _ fun y => by
        have h := hU _ ((vertex_mem_fullSubcomplex_iff (P := R) y.1).1 y.2)
        exact ⟨Eq.subst (motive := (· ∈ P))
            (congrArg (fun m : pullback σ δ ⟶ Y => m.app _ y.1) hfd) h.1,
          Eq.subst (motive := (· ∈ Q))
            (congrArg (fun m : pullback σ δ ⟶ Y => m.app _ y.1) hsd) h.2⟩))
      ((cancel_mono M).1 (by
        simp only [Category.assoc, hσM, hδM, ιI, ιU, SSet.Subcomplex.lift_ι_assoc]
        exact congrArg (ιR ≫ ·) pullback.condition))
  refine (exists_isStronglyInitial_iff_of_iso ⟨forth, back, ?_, ?_⟩).1 ⟨v, hv⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono ιU]
      simp only [back, forth, forth₀, ιU, ιR, Category.assoc, pullback.lift_fst,
        SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc, Category.id_comp]
    · rw [← cancel_mono ιI]
      simp only [back, forth, forth₀, ιI, ιR, Category.assoc, pullback.lift_snd,
        SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc, Category.id_comp]
  · rw [← cancel_mono ιR]
    refine pullback.hom_ext ?_ ?_
    · simp only [back, forth, forth₀, ιU, ιR, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, SSet.Subcomplex.lift_ι, Category.id_comp]
    · simp only [back, forth, forth₀, ιI, ιR, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, SSet.Subcomplex.lift_ι, Category.id_comp]

variable (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s)) (hglue : HasGluedAlgebras π)
  (hpush : InfinityCat.HasColimitsOfShape
    (Limits.pushout InfinityCat.intervalZero.{u + 1}
      InfinityCat.intervalZero.{u + 1}) B)
  (hinit : ∃ o : B _⦋0⦌, IsStronglyInitial o)

include hπ hq hd hrep hglue hpush hinit in
/-- The diagonal is affine when the ring of each pair of points has functions with a combination
equal to one at each point of the diagonal, each with a refinement that is inverted only at pairs
in two affine parts with affine intersection, one for each entry, and, on the diagonal, wherever
the function is. -/
theorem hasAffineDiagonal_of_pairs_loci
    (hcover : ∀ z : (pullback q q) _⦋0⦌,
      ∃ (n : ℕ) (f c : Fin (n + 1) → pointRing π (pullback.snd q q ≫ q) z),
        (∀ j, ∃ (P Q : Set (Y _⦋0⦌)) (g : pointRing π (pullback.snd q q ≫ q) z),
          (∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) ∧ (∀ x y, SSet.Edge x y → x ∈ Q → y ∈ Q) ∧
          (∃ o : (fullSubcomplex Y P : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o) ∧
          (∃ o : (fullSubcomplex Y Q : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o) ∧
          (∃ o : (fullSubcomplex Y (P ∩ Q) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o) ∧
          (∀ z' (e : SSet.Edge z z'),
            IsUnit ((pointMap π (pullback.snd q q ≫ q) e).hom g) →
              (pullback.fst q q).app _ z' ∈ P ∧ (pullback.snd q q).app _ z' ∈ Q) ∧
          ∀ (y : Y _⦋0⦌) (e : SSet.Edge z ((pullback.diagonal q).app _ y)),
            IsUnit ((pointMap π (pullback.snd q q ≫ q) e).hom (f j)) →
              IsUnit ((pointMap π (pullback.snd q q ≫ q) e).hom g)) ∧
        ∀ (y : Y _⦋0⦌) (e : SSet.Edge z ((pullback.diagonal q).app _ y)),
          (pointMap π (pullback.snd q q ≫ q) e).hom (∑ j, c j * f j) = 1) :
    HasAffineDiagonal q := by
  refine (hasAffineDiagonal_iff hq).2 ?_
  let D : SSet.{u + 1} := pullback q q
  let d : D ⟶ B := pullback.snd q q ≫ q
  let δ : Y ⟶ D := pullback.diagonal q
  have hδd : δ ≫ d = q := by rw [← Category.assoc, pullback.diagonal_snd, Category.id_comp]
  have hsnd : SSet.leftFibrations (pullback.snd q q) :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) q q hq
  have hdl : SSet.leftFibrations d :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hsnd hq
  have : SSet.Quasicategory D := quasicategory_of_leftFibrations hdl
  refine isAffineMorphism_iff_forall_underObjects.2 fun z₀ => ?_
  obtain ⟨l₀, hl₀, hl₀z⟩ := exists_slice_vertex z₀
  rw [← hl₀z, ← exists_isStronglyInitial_pullback_iff (altSlice.leftFibrations_forget _) hl₀]
  suffices key : ∀ {L : SSet.{u + 1}} (σ : L ⟶ D), SSet.leftFibrations σ → ∀ l : L _⦋0⦌,
      IsStronglyInitial l → σ.app _ l = z₀ →
        ∃ w : (pullback σ δ) _⦋0⦌, IsStronglyInitial w from
    key (altSlice.forget (SSet.const z₀ : Δ[0] ⟶ D)) (altSlice.leftFibrations_forget _) l₀ hl₀ hl₀z
  intro L σ hσ l hl hlz
  subst hlz
  obtain ⟨n, f, c, hf, hsum⟩ := hcover (σ.app _ l)
  let f₁ : Fin (n + 1) → pointRing π (σ ≫ d) l := f
  let c₁ : Fin (n + 1) → pointRing π (σ ≫ d) l := c
  have hσd : SSet.leftFibrations (σ ≫ d) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hσ hdl
  let p : pullback σ δ ⟶ B := pullback.fst σ δ ≫ σ ≫ d
  have hpe : pullback.snd σ δ ≫ δ ≫ d = p := (pullback.condition_assoc d).symm
  have hp : SSet.leftFibrations p := by
    rw [← hpe, hδd]
    exact MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) σ δ hσ) hq
  -- descent
  have hpd : HasBasicDescent π p := fun s m g hg => by
    have hB : Restricts (subι (sliceEnd s) (fullSubcomplex _ (unitArrows π g)))
        (Over.mk (𝟙 B)) := restricts_of_rlp _ (MorphismProperty.rlp_of_isIso _ (𝟙 B))
    have hY := hd s m g hg
    have hD := Restricts.pullback (Over.homMk q (Category.comp_id q) :
      Over.mk q ⟶ Over.mk (𝟙 B)) hq hq
        (MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _) q hY hB
      (by change Restricts _ (Over.mk (q ≫ 𝟙 B)); rw [Category.comp_id]; exact hY)
    change Restricts _ (Over.mk (pullback.snd q q ≫ q ≫ 𝟙 B)) at hD
    rw [Category.comp_id] at hD
    have hW := Restricts.pullback (Over.homMk σ rfl : Over.mk (σ ≫ d) ⟶ Over.mk d) hσ hσd hdl δ
      (hasBasicDescent_of_isStronglyInitial hrep hσd hl s m g hg) hD
      (by change Restricts _ (Over.mk (δ ≫ d)); rw [hδd]; exact hY)
    change Restricts _ (Over.mk (pullback.snd σ δ ≫ δ ≫ d)) at hW
    rwa [hpe] at hW
  -- the functions
  let φ : ∀ x : L _⦋0⦌, pointRing π (σ ≫ d) l ⟶ pointRing π (σ ≫ d) x := fun x =>
    pointMap π (σ ≫ d) (hl.nonempty_edge x).some
  have hφ : ∀ {x y : L _⦋0⦌} (e : SSet.Edge x y), φ x ≫ pointMap π (σ ≫ d) e = φ y :=
      fun {x y} e => by
    obtain ⟨t⟩ := hl.nonempty_compStruct (hl.nonempty_edge x).some e (hl.nonempty_edge y).some
    exact nerve.homEquiv_comp (t.map ((σ ≫ d) ≫ π))
  let fun' : pointRing π (σ ≫ d) l → ∀ x : L _⦋0⦌, pointRing π (σ ≫ d) x := fun a x => (φ x).hom a
  have hfun' : ∀ a, IsNaturalElement π (σ ≫ d) (fun' a) := fun a {x y} e =>
    congrArg (fun m => m.hom a) (hφ e)
  let fn : pointRing π (σ ≫ d) l → ∀ x : (pullback σ δ) _⦋0⦌, pointRing π p x :=
    fun a x => fun' a ((pullback.fst σ δ).app _ x)
  have hfn : ∀ a, IsNaturalElement π p (fn a) := fun a {x y} e =>
    hfun' a (e.map (pullback.fst σ δ))
  refine exists_isStronglyInitial_of_loci hπ hrep hglue n p hp hpd (fun j => fn (f₁ j))
    (fun j => fn (c₁ j)) (fun j => hfn _) (fun j => hfn _) (fun x => ?_) fun j => ?_
  · let x' : L _⦋0⦌ := (pullback.fst σ δ).app _ x
    have hx : σ.app _ x' = δ.app _ ((pullback.snd σ δ).app _ x) :=
      congrArg (fun m : pullback σ δ ⟶ D => m.app _ x) pullback.condition
    have key : ∀ w, σ.app _ x' = w → (∀ e : SSet.Edge (σ.app _ l) w,
        (pointMap π d e).hom (∑ j, c j * f j) = 1) →
          (pointMap π d ((hl.nonempty_edge x').some.map σ)).hom (∑ j, c j * f j) = 1 := by
      rintro w rfl h
      exact h _
    have h := key _ hx (hsum ((pullback.snd σ δ).app _ x))
    have h' : (φ x').hom (∑ j, c₁ j * f₁ j) = 1 := h
    rw [map_sum] at h'
    simp only [map_mul] at h'
    exact h'
  -- the locus of one function
  obtain ⟨P, Q, g, hP, hQ, hPinit, hQinit, hPQinit, hPmem, hfg⟩ := hf j
  let g₁ : pointRing π (σ ≫ d) l := g
  have hU : ∀ x ∈ unitLocus π (σ ≫ d) (fun' g₁), (pullback.fst q q).app _ (σ.app _ x) ∈ P ∧
      (pullback.snd q q).app _ (σ.app _ x) ∈ Q := fun x hx =>
    hPmem _ ((hl.nonempty_edge x).some.map σ) hx
  obtain ⟨x₁, -, hx₁, -, hx₁init⟩ := exists_isStronglyInitial_inter_unitLocus hπ hσd
    (hfun' g₁) (P := Set.univ) (fun _ => id) (x := l) (hx := Set.mem_univ _)
    (isStronglyInitial_univ hl)
  obtain ⟨v, hv⟩ := exists_isStronglyInitial_pairs_locus hq hpush hinit σ hσ
    (fun {x y} e h => IsNaturalElement.mem_unitLocus_of_edge (hfun' g₁) e h)
    ((Set.univ_inter (unitLocus π (σ ≫ d) (fun' g₁))) ▸ ⟨_, hx₁init⟩) hP hQ hPinit hQinit hPQinit hU
  -- on the diagonal the refinement is inverted with the function inside the locus
  let R : Set ((pullback σ δ) _⦋0⦌) :=
    {x | (pullback.fst σ δ).app _ x ∈ unitLocus π (σ ≫ d) (fun' g₁)}
  obtain ⟨x₂, -, hx₂, -, hx₂init⟩ := exists_isStronglyInitial_inter_unitLocus hπ hp (hfn (f₁ j))
    (P := R)
    (fun e h => IsNaturalElement.mem_unitLocus_of_edge (hfun' g₁) (e.map (pullback.fst σ δ)) h)
    (x := v.1) (hx := (vertex_mem_fullSubcomplex_iff (P := R) v.1).1 v.2) hv
  have hset : R ∩ unitLocus π p (fn (f₁ j)) = unitLocus π p (fn (f₁ j)) := by
    refine Set.inter_eq_right.2 fun x hx => ?_
    let x' : L _⦋0⦌ := (pullback.fst σ δ).app _ x
    have hx' : σ.app _ x' = δ.app _ ((pullback.snd σ δ).app _ x) :=
      congrArg (fun m : pullback σ δ ⟶ D => m.app _ x) pullback.condition
    have key : ∀ w, σ.app _ x' = w → (∀ e : SSet.Edge (σ.app _ l) w,
        IsUnit ((pointMap π d e).hom (f j)) → IsUnit ((pointMap π d e).hom g)) →
          IsUnit ((pointMap π d ((hl.nonempty_edge x').some.map σ)).hom (f j)) →
          IsUnit ((pointMap π d ((hl.nonempty_edge x').some.map σ)).hom g) := by
      rintro w rfl h
      exact h _
    exact key _ hx' (hfg _) hx
  exact hset ▸ ⟨_, hx₂init⟩

include hπ hq hd hrep hglue hpush hinit in
/-- The criterion with refinements and both entries of a pair in one affine part. -/
theorem hasAffineDiagonal_of_refinedLoci
    (hcover : ∀ z : (pullback q q) _⦋0⦌,
      ∃ (n : ℕ) (f c : Fin (n + 1) → pointRing π (pullback.snd q q ≫ q) z),
        (∀ j, ∃ (P : Set (Y _⦋0⦌)) (g : pointRing π (pullback.snd q q ≫ q) z),
          (∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) ∧
          (∃ o : (fullSubcomplex Y P : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o) ∧
          (∀ z' (e : SSet.Edge z z'),
            IsUnit ((pointMap π (pullback.snd q q ≫ q) e).hom g) →
              (pullback.fst q q).app _ z' ∈ P ∧ (pullback.snd q q).app _ z' ∈ P) ∧
          ∀ (y : Y _⦋0⦌) (e : SSet.Edge z ((pullback.diagonal q).app _ y)),
            IsUnit ((pointMap π (pullback.snd q q ≫ q) e).hom (f j)) →
              IsUnit ((pointMap π (pullback.snd q q ≫ q) e).hom g)) ∧
        ∀ (y : Y _⦋0⦌) (e : SSet.Edge z ((pullback.diagonal q).app _ y)),
          (pointMap π (pullback.snd q q ≫ q) e).hom (∑ j, c j * f j) = 1) :
    HasAffineDiagonal q := by
  refine hasAffineDiagonal_of_pairs_loci hπ hq hd hrep hglue hpush hinit fun z => ?_
  obtain ⟨n, f, c, hf, hsum⟩ := hcover z
  refine ⟨n, f, c, fun j => ?_, hsum⟩
  obtain ⟨P, g, hP, hPinit, hPmem, hfg⟩ := hf j
  exact ⟨P, P, g, hP, hP, hPinit, hPinit, by rwa [Set.inter_self], hPmem, hfg⟩

include hπ hq hd hrep hglue hpush hinit in
/-- **A criterion for affine diagonal.** The diagonal is affine when the ring of each pair of
points has functions, each inverted only at pairs in one affine part, with a combination equal to
one at each point of the diagonal. -/
theorem hasAffineDiagonal_of_loci
    (hcover : ∀ z : (pullback q q) _⦋0⦌,
      ∃ (n : ℕ) (f c : Fin (n + 1) → pointRing π (pullback.snd q q ≫ q) z),
        (∀ j, ∃ P : Set (Y _⦋0⦌), (∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) ∧
          (∃ o : (fullSubcomplex Y P : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial o) ∧
          ∀ z' (e : SSet.Edge z z'),
            IsUnit ((pointMap π (pullback.snd q q ≫ q) e).hom (f j)) →
              (pullback.fst q q).app _ z' ∈ P ∧ (pullback.snd q q).app _ z' ∈ P) ∧
        ∀ (y : Y _⦋0⦌) (e : SSet.Edge z ((pullback.diagonal q).app _ y)),
          (pointMap π (pullback.snd q q ≫ q) e).hom (∑ j, c j * f j) = 1) :
    HasAffineDiagonal q := by
  refine hasAffineDiagonal_of_refinedLoci hπ hq hd hrep hglue hpush hinit fun z => ?_
  obtain ⟨n, f, c, hf, hsum⟩ := hcover z
  exact ⟨n, f, c, fun j => (hf j).imp fun P hP => ⟨f j, hP.1, hP.2.1, hP.2.2, fun _ _ h => h⟩,
    hsum⟩

end DerivedGeometry

end
