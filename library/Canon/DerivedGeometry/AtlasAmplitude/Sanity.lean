import Canon.DerivedGeometry.AtlasAmplitude
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.FreeSheaf
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ZeroHomologyIso
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Algebra
import Canon.Lemmas.DerivedGeometry.SheafSuspensions
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DegreeZeroPullbackEquivalent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DegreeZeroPullbackExists
import Canon.Lemmas.DerivedGeometry.SmoothDescent.GroundPullback
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ModuleAtPoint
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SignSheaf
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SignTwistedDatum
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.InfinityCat.TStructureDegrees
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts
import Canon.Lemmas.SatakeTheory.DerivedFoundations.TStructures

/-!
# Tests for the degrees of the homology of a sheaf on an atlas

On the atlas of the point by the ground ring the shift `O[l]` of the structure sheaf is connective
exactly for `l ≥ 0` and lies in degrees at most `d` exactly for `l ≤ d`.  On every family `O` lies
in degrees at most `n` exactly when the members are `n`-truncated, so it is coconnective exactly
when they are classical.  The conditions are asked at every member of the atlas and depend on the
members only up to equivalence of points.  Each member is equivalent to a dg point, and it does not
matter at which one the module is read.  A pullback along a map of prestacks satisfies them exactly
when the sheaf does on the images of the members.  On a smooth atlas the connective sheaves are
those that are connective on every affine, and the other condition is the same for all smooth
atlases.  Degrees at most `d` are the shifts by `d` of the coconnective part.  When this is the
coconnective half of a t-structure, the sheaves in degrees at most `-1`, so in cohomological degrees
`> 0`, are those that receive only zero maps from the connective ones.

A sheaf with connective pullback to a family has exactly one degree-zero pullback up to isomorphism,
whose module at a member is the homology in degree zero of the sheaf there, and equivalent sheaves
have the same.  On the affine scheme of the ground ring this is the natural descent datum of the
module `H₀`: its base changes, glued by the canonical isomorphisms.  The structure sheaf has on
every family the descent datum of the rings, on the point not the zero datum; the positive shifts
have the zero datum.  On the classifying space of the signs the datum of the rings glued by the
signs of the loops is not that of the structure sheaf but that of the sheaf of the non-trivial
character, which has the same modules.
-/

namespace DerivedGeometry.AtlasAmplitudeSanity

universe u

open CategoryTheory Simplicial Opposite SSet Prestack MonoidalCategory CartesianMonoidalCategory
  InfinityCat

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A group identified with the base change of a module along a bijective map of rings, compatibly
with the classes of scalars, is that module over the identification of the rings. -/
theorem exists_addEquiv_of_semilinear {R S B V E H Z : Type u} [CommRing R] [CommRing S]
    [CommRing B] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module S E] [AddCommGroup H]
    [Module B H] {p : R →+* S} (hp : Function.Bijective p) (η : V →ₛₗ[p] E)
    (hη : Function.Bijective η) (φ : E ≃+ H) (e : B ≃+* S) (cls : Z → B) (comp : Z → S)
    (hcomp : Function.Surjective comp) (he : ∀ c, e (cls c) = comp c)
    (hs : ∀ c m, φ (comp c • m) = cls c • φ m) :
    ∃ (ρ : R ≃+* B) (f : V ≃+ H), ∀ r m, f (r • m) = ρ r • f m := by
  refine ⟨(RingEquiv.ofBijective p hp).trans e.symm,
    (AddEquiv.ofBijective η hη).trans φ, fun r m => ?_⟩
  obtain ⟨c, hc⟩ := hcomp (p r)
  change φ (η (r • m)) = e.symm (p r) • φ (η m)
  rw [map_smulₛₗ, ← hc, hs, ← he, RingEquiv.symm_apply_apply]

section General

variable (Y : Prestack k) {ι : Type (u + 1)} (v : ι → Y.points _⦋0⦌)

/-- At a dg point a quasi-coherent sheaf has exactly one module. -/
theorem card_valueTuple (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : (valueTuple Y F y).index.card = 1 := by
  have hN : (qcohProj Y).app _ F.1 = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 F.2
  have he := congrArg (fun φ => φ ≫ snd _ _) (coCartesianSectionsEval_comp
    (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y)
  simp only [Category.assoc, moduleFamilyProj, lift_snd, whiskerRight_snd] at he
  have h := (congrArg (fun φ => φ.app (op ⦋0⦌) F.1) he).trans hN
  exact congrArg (fun Φ : ComposableArrows FinPtd.{u + 1} 0 => (Φ.obj 0).card) h

/-- On the empty atlas every sheaf is connective and coconnective. -/
theorem eq_univ_of_isEmpty [IsEmpty ι] (d : ℤ) :
    atlasConnective Y v = Set.univ ∧ atlasCoconnective Y v d = Set.univ :=
  ⟨Set.eq_univ_of_forall fun _ i => isEmptyElim i, Set.eq_univ_of_forall fun _ i => isEmptyElim i⟩

/-- Fewer members impose fewer conditions. -/
theorem subset_comp {κ : Type (u + 1)} (f : κ → ι) (d : ℤ) :
    atlasConnective Y v ⊆ atlasConnective Y (v ∘ f) ∧
      atlasCoconnective Y v d ⊆ atlasCoconnective Y (v ∘ f) d :=
  ⟨fun _ hF i => hF (f i), fun _ hF i => hF (f i)⟩

/-- The conditions on two atlases with equivalent members agree. -/
theorem eq_of_equivalent (v' : ι → Y.points _⦋0⦌)
    (h : ∀ i, Nonempty (hoObj (v i) ≅ hoObj (v' i))) (d : ℤ) :
    atlasConnective Y v = atlasConnective Y v' ∧
      atlasCoconnective Y v d = atlasCoconnective Y v' d := by
  refine ⟨Set.ext fun F => ⟨fun hF i => ?_, fun hF i => ?_⟩,
    Set.ext fun F => ⟨fun hF i => ?_, fun hF i => ?_⟩⟩ <;>
  obtain ⟨w, ⟨a⟩, hw⟩ := hF i <;> obtain ⟨b⟩ := h i
  exacts [⟨w, ⟨a ≪≫ b⟩, hw⟩, ⟨w, ⟨a ≪≫ b.symm⟩, hw⟩, ⟨w, ⟨a ≪≫ b⟩, hw⟩, ⟨w, ⟨a ≪≫ b.symm⟩, hw⟩]

/-- Between dg points with equivalent points there is a map, and it is smooth. -/
theorem exists_smooth_edge {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (h : Nonempty (hoObj w.1.1 ≅ hoObj w'.1.1)) :
    ∃ e : SSet.Edge w w',
      animatedAlgebras.IsSmooth (Y.proj.app _ (e.map (dgPoints.point Y)).edge) := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨a, ha⟩ := exists_isInvertibleEdge_of_iso h
  obtain ⟨e, ⟨s⟩⟩ := (SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y).exists_edge_lift
    a (SSet.Edge.id _)
  refine ⟨e, ?_⟩
  have h := animatedAlgebras.IsSmooth.comp (s.map Y.proj)
    (animatedAlgebras.isSmooth_of_isInvertibleEdge _ (ha.map Y.proj))
    (animatedAlgebras.isSmooth_of_isInvertibleEdge _ ((isInvertibleEdge_id _).map Y.proj))
  rw [SSet.Edge.map_edge] at h
  exact h

/-- Connectivity may be read at every dg point equivalent to the member, and there is one. -/
theorem mem_atlasConnective_iff (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    F ∈ atlasConnective Y v ↔ ∀ i, ∀ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      Nonempty (hoObj w.1.1 ≅ hoObj (v i)) → ∀ a, ∀ n : ℤ, n < 0 →
        ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n := by
  refine ⟨fun hF i w ⟨m⟩ => connective_valueTuple_of_iso hF m, fun h i => ?_⟩
  obtain ⟨w, j, hj⟩ := exists_dgPoint_model
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (v i)
  have hw := nonempty_iso_of_isInvertibleEdge j hj
  exact ⟨w, hw, h i w hw⟩

/-- Degrees at most `d` may be read at every dg point equivalent to the member, and there is
one. -/
theorem mem_atlasCoconnective_iff (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (d : ℤ) :
    F ∈ atlasCoconnective Y v d ↔ ∀ i, ∀ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      Nonempty (hoObj w.1.1 ≅ hoObj (v i)) → ∀ a, ∀ n : ℤ, d < n →
        ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n := by
  have := pointSlice.quasicategory_base Y
  refine ⟨fun hF i w ⟨m⟩ a n hn => ?_, fun h i => ?_⟩
  · obtain ⟨w', ⟨m'⟩, hw'⟩ := hF i
    obtain ⟨e, he⟩ := exists_smooth_edge Y ⟨m' ≪≫ m.symm⟩
    exact homologyVanishes_valueTuple_of_flat_edge F e he.1 (fun b => hw' b n hn) a
  · obtain ⟨w, j, hj⟩ := exists_dgPoint_model
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (v i)
    have hw := nonempty_iso_of_isInvertibleEdge j hj
    exact ⟨w, hw, h i w hw⟩

/-- The pullback of a sheaf along a map of prestacks satisfies the conditions on a family of points
exactly when the sheaf satisfies them on the images of the points. -/
theorem pullback_mem_iff {X : Prestack k} (f : X ⟶ Y) (x : ι → X.points _⦋0⦌)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (d : ℤ) :
    ((underlyingPullback f).app _ F ∈ atlasConnective X x ↔
        F ∈ atlasConnective Y fun i => (Hom.points f).app _ (x i)) ∧
      ((underlyingPullback f).app _ F ∈ atlasCoconnective X x d ↔
        F ∈ atlasCoconnective Y (fun i => (Hom.points f).app _ (x i)) d) := by
  have key (i : ι) (w : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
      Nonempty (hoObj w.1.1 ≅ hoObj (x i)) →
        Nonempty (hoObj ((dgPointsMap f).app _ w).1.1 ≅ hoObj ((Hom.points f).app _ (x i))) :=
    fun ⟨e⟩ => ⟨(hoFunctor.map (Hom.points f)).toFunctor.mapIso e⟩
  refine ⟨⟨fun h i => ?_, fun h => (mem_atlasConnective_iff X x _).2 fun i w hw => ?_⟩,
    fun h i => ?_, fun h => (mem_atlasCoconnective_iff X x _ d).2 fun i w hw => ?_⟩
  · obtain ⟨w, hw, h⟩ := h i
    exact ⟨_, key i w hw, by rwa [← valueTuple_pullback]⟩
  · rw [valueTuple_pullback]
    exact (mem_atlasConnective_iff Y _ F).1 h i _ (key i w hw)
  · obtain ⟨w, hw, h⟩ := h i
    exact ⟨_, key i w hw, by rwa [← valueTuple_pullback]⟩
  · rw [valueTuple_pullback]
    exact (mem_atlasCoconnective_iff Y _ F d).1 h i _ (key i w hw)

variable {v} in
/-- A sheaf has connective pullback to a smooth atlas exactly when its pullback to every affine is
connective. -/
theorem atlasConnective_eq_connectiveSheaves (hv : IsSmoothAtlas Y v) :
    atlasConnective Y v = connectiveSheaves Y :=
  Set.ext fun F => ⟨fun hF => connective_valueTuple_of_mem_atlasConnective
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hv hF,
    fun hF => (mem_atlasConnective_iff Y v F).2 fun _ w _ => hF w⟩

/-- The condition is invariant under equivalence of sheaves. -/
theorem mem_atlasCoconnective_of_iso {F F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (e : Nonempty (hoObj F ≅ hoObj F')) {d : ℤ} (h : F ∈ atlasCoconnective Y v d) :
    F' ∈ atlasCoconnective Y v d := by
  obtain ⟨e⟩ := e
  exact fun i => (h i).imp fun w hw => hw.imp_right fun H a n hn =>
    forall_valueTuple_of_retract (Retract.ofIso e.symm) w (fun M => M.HomologyVanishes n)
      (fun g g' hg hN => hN.of_maps g g' hg) (fun a => H a n hn) a

/-- A suspension raises the bound by one. -/
theorem mem_atlasCoconnective_add_one_iff {F F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : InfinityCat.IsSuspension (QCoh Y : SSet.{u + 1}) F F') (d : ℤ) :
    F' ∈ atlasCoconnective Y v (d + 1) ↔ F ∈ atlasCoconnective Y v d := by
  have key (w) := SheafSuspensions.homologyVanishes_iff_of_isSuspension
    (SheafSuspensions.isSuspension_underlyingEvaluation w h)
  refine forall_congr' fun i => exists_congr fun w => and_congr_right fun _ =>
    ⟨fun H a n hn => (key w n).1 (fun a => H a (n + 1) (by omega)) a, fun H a n hn => ?_⟩
  have := (key w (n - 1)).2 (fun a => H a (n - 1) (by omega)) a
  rwa [sub_add_cancel] at this

/-- A shift by `n` raises the bound by `n`. -/
theorem mem_atlasCoconnective_iff_of_isShift {F F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (h : IsShift (QCoh Y : SSet.{u + 1}) n F F') (d : ℤ) :
    F' ∈ atlasCoconnective Y v (d + n) ↔ F ∈ atlasCoconnective Y v d := by
  have key (m : ℕ) : ∀ {F F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (d : ℤ),
      IsIteratedSuspension (QCoh Y : SSet.{u + 1}) m F F' →
        (F' ∈ atlasCoconnective Y v (d + m) ↔ F ∈ atlasCoconnective Y v d) := by
    induction m with
    | zero =>
      intro F F' d ⟨e⟩
      rw [Nat.cast_zero, add_zero]
      exact ⟨mem_atlasCoconnective_of_iso Y v ⟨e.symm⟩, mem_atlasCoconnective_of_iso Y v ⟨e⟩⟩
    | succ m ih =>
      intro F F' d ⟨G, hG, h⟩
      rw [← mem_atlasCoconnective_add_one_iff Y v hG, ← ih _ h]
      push_cast
      ring_nf
  cases n with
  | ofNat m => exact key m d h
  | negSucc m =>
    rw [← key (m + 1) _ h, Int.negSucc_eq]
    push_cast
    ring_nf

/-- The bound `d` describes the shifts by `d` of the coconnective part. -/
theorem coconnectiveUpTo_atlasCoconnective (d : ℤ) :
    coconnectiveUpTo (QCoh Y : SSet.{u + 1}) (atlasCoconnective Y v) d =
      atlasCoconnective Y v d := by
  refine Set.ext fun F => ⟨fun ⟨G, hG, h⟩ => ?_, fun hF => ?_⟩
  · simpa using (mem_atlasCoconnective_iff_of_isShift Y v h 0).2 hG
  · obtain ⟨G, hG⟩ := SatakeTheory.DerivedFoundations.exists_isShift
      (SheafSuspensions.qcoh_stable_colimits Y).1 (-d) F
    have h := (hG G).2 ⟨Iso.refl _⟩
    refine ⟨G, ?_, (isShift_neg_iff d).1 h⟩
    simpa using (mem_atlasCoconnective_iff_of_isShift Y v h d).2 hF

variable {v} in
/-- Two smooth atlases have the same sheaves in degrees at most `d`. -/
theorem atlasCoconnective_eq_of_isSmoothAtlas (hv : IsSmoothAtlas Y v) {κ : Type (u + 1)}
    {v' : κ → Y.points _⦋0⦌} (hv' : IsSmoothAtlas Y v') (d : ℤ) :
    atlasCoconnective Y v d = atlasCoconnective Y v' d := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  rw [← coconnectiveUpTo_atlasCoconnective, ← coconnectiveUpTo_atlasCoconnective Y v',
    atlasCoconnective_eq hT hv, atlasCoconnective_eq hT hv']

/-- **The part in cohomological degrees `> 0`.**  If the connective sheaves and those with
coconnective pullback form a t-structure, as they do for a smooth atlas of an Artin stack, a sheaf
lies in degrees at most `-1` exactly when all maps to it from connective sheaves are zero. -/
theorem mem_atlasCoconnective_neg_one_iff
    (h : IsTStructure (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y) (atlasCoconnective Y v))
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    F ∈ atlasCoconnective Y v (-1) ↔
      ∀ G ∈ connectiveSheaves Y, Subsingleton (hoObj G ⟶ hoObj F) := by
  rw [← coconnectiveUpTo_atlasCoconnective,
    SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff h, neg_add_cancel]
  exact ⟨fun H G hG => H G ⟨G, hG, ⟨Iso.refl _⟩⟩,
    fun H G ⟨G', hG', e⟩ => H G (h.connective_of_iso e hG')⟩

/-- The structure sheaf has no homology above degree `n` at a dg point exactly when the algebra of
the point is `n`-truncated. -/
theorem homologyVanishes_structureSheaf_iff (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (n : ℕ) :
    (∀ a, ∀ m : ℤ, n < m → ((valueTuple Y (structureSheaf Y) w).obj a).toDGModule.HomologyVanishes
      m) ↔ animatedAlgebras.IsTruncated n (Y.proj.app _ w.1.1) := by
  refine ⟨fun h m hm => ?_, fun h a m hm => ?_⟩
  · have h' : ∀ a, ((unitTuple (simplexAlgebra ((dgPoints.algebra Y).app _ w) 0)).obj
        a).toDGModule.HomologyVanishes (m : ℤ) := by
      rw [← tupleOf_structureSheaf]
      exact fun a => h a m (by exact_mod_cast hm)
    rw [show Y.proj.app _ w.1.1 = (toAnimated k).app _ ((dgPoints.algebra Y).app _ w) from w.2]
    refine (homotopyGroupEquiv ((dgPoints.algebra Y).app _ w) (0 : Fin 1) m).subsingleton_congr.1
      (subsingleton_of_forall_eq 0 fun c => ?_)
    obtain ⟨c, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ c
    exact (CommDGAlgCat.toHomologyModule_eq_zero_iff c).2
      ((SemifreeModule.homologyVanishes_unit_iff _).1 (h' (0 : Fin 1)) c.1 c.2.1 c.2.2)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
    exact homologyVanishes_structureSheaf_of_subsingleton Y w (h m (by exact_mod_cast hm)) a

/-- The structure sheaf lies in degrees at most `n` exactly when the members of the atlas are
`n`-truncated; so it is coconnective exactly when they are classical. -/
theorem structureSheaf_mem_atlasCoconnective_iff (n : ℕ) :
    structureSheaf Y ∈ atlasCoconnective Y v n ↔
      ∀ i, animatedAlgebras.IsTruncated n (Y.proj.app _ (v i)) := by
  have := pointSlice.quasicategory_base Y
  have key {y y' : Y.points _⦋0⦌} (h : Nonempty (hoObj y ≅ hoObj y')) :
      animatedAlgebras.IsTruncated n (Y.proj.app _ y) ↔
        animatedAlgebras.IsTruncated n (Y.proj.app _ y') := by
    obtain ⟨a, ha⟩ := exists_isInvertibleEdge_of_iso h
    exact animatedAlgebras.isTruncated_iff_of_isInvertibleEdge (a.map Y.proj) (ha.map Y.proj)
  refine (mem_atlasCoconnective_iff Y v _ n).trans (forall_congr' fun i => ⟨fun h => ?_,
    fun h w hw => (homologyVanishes_structureSheaf_iff Y w n).2 ((key hw).2 h)⟩)
  obtain ⟨w, j, hj⟩ := exists_dgPoint_model
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (v i)
  have hw := nonempty_iso_of_isInvertibleEdge j hj
  exact (key hw).1 ((homologyVanishes_structureSheaf_iff Y w n).1 (h w hw))

/-- A connective sheaf is connective on every atlas. -/
theorem connectiveSheaves_subset : connectiveSheaves Y ⊆ atlasConnective Y v := fun F hF =>
  (mem_atlasConnective_iff Y v F).2 fun _ w _ => hF w

/-- The shifts `O[l]`, `l ≥ 0`, are connective on every atlas. -/
theorem freeSheaf_mem_connective {l : ℤ} (hl : 0 ≤ l) : freeSheaf Y l ∈ atlasConnective Y v :=
  connectiveSheaves_subset Y v fun y a _ hn =>
    homologyVanishes_freeSheaf_of_lt Y l y (lt_of_lt_of_le hn hl) a

/-- On the empty atlas every descent datum is that of every sheaf. -/
theorem isDegreeZeroPullback_of_isEmpty [IsEmpty ι] (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v) :
    IsDegreeZeroPullback Y v F D := by
  choose M hM using exists_module_eq F
  choose f hf using fun w w' E => exists_isMapAlong E (hM w) (hM w')
  exact ⟨M, f, fun i => isEmptyElim i, hM, hf, fun i => isEmptyElim i, fun i => isEmptyElim i,
    fun i => isEmptyElim i⟩

/-- Isomorphic descent data belong to the same sheaves. -/
theorem isDegreeZeroPullback_of_iso {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {D D' : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v} (e : D ≅ D')
    (h : IsDegreeZeroPullback Y v F D) : IsDegreeZeroPullback Y v F D' := by
  obtain ⟨M, f, φ, hM, hf, hs, hg, hn⟩ := h
  let ei : ∀ i, D'.obj i ≅ D.obj i := fun i =>
    { hom := e.inv.hom i
      inv := e.hom.hom i
      hom_inv_id := congrFun (congrArg ModuleDescentDatum.Hom.hom e.inv_hom_id) i
      inv_hom_id := congrFun (congrArg ModuleDescentDatum.Hom.hom e.hom_inv_id) i }
  refine ⟨M, f, fun i w x => ((ModuleCat.extendScalars _).mapIso
      (ei i)).toLinearEquiv.toAddEquiv.trans (φ i w x), hM, hf, fun i w x r m =>
    (congrArg (φ i w x) (((ModuleCat.extendScalars _).mapIso (ei i)).toLinearEquiv.map_smul
      _ m)).trans (hs i w x r _), fun i j w x y m => (AddEquiv.eq_symm_apply _).2 ?_, ?_⟩
  · exact (congrArg (φ j w y)
      (ConcreteCategory.congr_hom (e.inv.comm i j ⟨(_, x.1, y.1), x.2, y.2⟩) m).symm).trans
        ((AddEquiv.eq_symm_apply _).1 (hg i j w x y _))
  · intro i w w' E x x' ω hω m
    exact hn i w w' E x x' ω hω ((ei i).hom m)

/-- Equivalent sheaves have the same degree-zero pullbacks. -/
theorem isDegreeZeroPullback_congr {F F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (e : Nonempty (hoObj F ≅ hoObj F'))
    (D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v) :
    IsDegreeZeroPullback Y v F D ↔ IsDegreeZeroPullback Y v F' D := by
  obtain ⟨e⟩ := e
  exact ⟨.of_iso e, .of_iso e.symm⟩

/-- A sheaf has one degree-zero pullback up to isomorphism: with one descent datum that is a
pullback of it, the others are exactly those isomorphic to that one. -/
theorem isDegreeZeroPullback_iff_nonempty_iso {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {D D' : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v}
    (h : IsDegreeZeroPullback Y v F D) :
    IsDegreeZeroPullback Y v F D' ↔ Nonempty (D ≅ D') :=
  ⟨nonempty_iso_of_isDegreeZeroPullback h, fun ⟨e⟩ => isDegreeZeroPullback_of_iso Y v e h⟩

variable {Y v} in
/-- At a member the module of a degree-zero pullback is the homology in degree zero of the sheaf,
read at any dg point that is equivalent to the member. -/
theorem exists_homologyEquiv {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v}
    (h : IsDegreeZeroPullback Y v F D) (i : ι) (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hw : Nonempty (hoObj (v i) ≅ hoObj w.1.1))
    (M : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj)
    (hM : valueTuple Y F w = oneTuple (algebraOf ((dgPoints.algebra Y).app _ w)) M) :
    ∃ (ρ : pointRing (animatedAlgebras.piZero k) Y.proj (v i) ≃+*
        (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology)
      (f : D.obj i ≃+ M.toDGModule.homology 0), ∀ r m, f (r • m) = ρ r • f m := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨a, ha⟩ := exists_isInvertibleEdge_of_iso hw
  obtain ⟨x₀, h₀, he₀⟩ := exists_slicePointEdge_eq a
  let x : PointOver v i ((dgPoints.point Y).app _ w) := ⟨x₀, h₀⟩
  have hx : Function.Bijective (projectionMap (animatedAlgebras.piZero k) Y.proj v x) :=
    Eq.mpr (congrArg (fun e => Function.Bijective
      (pointMap (animatedAlgebras.piZero k) Y.proj e).hom) (SSet.Edge.ext he₀))
        (bijective_pointMap (animatedAlgebras.piZero k) Y.proj ha)
  obtain ⟨M', -, φ, hM', -, hs, -, -⟩ := h
  obtain rfl := module_eq_of_underlyingEvaluation (hM' w)
    ((underlyingEvaluation_eq_iff Y F w M).2 hM)
  exact exists_addEquiv_of_semilinear hx (ModuleCat.oneTmul _ (D.obj i))
    ((ModuleCat.isSemilinearBaseChange_oneTmul _ _).bijective hx) (φ i w x)
    (dgPoints.pointRingEquiv w).toRingEquiv (CommDGAlgCat.toZeroHomology _)
    (dgPoints.cycleComponent w) (surjective_cycleComponent w)
    (dgPoints.pointRingEquiv_toZeroHomology w) (hs i w x)

variable {Y} in
/-- The algebra of a dg point. -/
noncomputable abbrev algebraAt (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  algebraOf ((dgPoints.algebra Y).app _ w)

variable {Y v} in
/-- So the module of the datum at a member is semilinearly isomorphic to that homology. -/
theorem exists_semilinear_equiv {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v}
    (h : IsDegreeZeroPullback Y v F D) (i : ι) (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hw : Nonempty (hoObj (v i) ≅ hoObj w.1.1)) (M : SemifreeModule (algebraAt w).1.obj)
    (hM : valueTuple Y F w = oneTuple (algebraAt w) M) :
    ∃ (ρ : pointRing (animatedAlgebras.piZero k) Y.proj (v i) ≃+* (algebraAt w).1.zeroHomology)
      (f : D.obj i ≃+ M.toDGModule.homology 0), ∀ r m, f (r • m) = ρ r • f m :=
  exists_homologyEquiv h i w hw M hM

/-- **A sheaf with connective pullback to the family has exactly one degree-zero pullback**, up to
isomorphism of descent data. -/
theorem exists_isDegreeZeroPullback_iff {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ atlasConnective Y v) :
    ∃ D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v,
      ∀ D', IsDegreeZeroPullback Y v F D' ↔ Nonempty (D ≅ D') :=
  (exists_isDegreeZeroPullback hF).imp fun _ h _ => isDegreeZeroPullback_iff_nonempty_iso Y v h

end General

omit [Algebra ℚ k] in
/-- Over identified rings a group semilinearly identified with a free module of rank one is one. -/
theorem nonempty_linearEquiv_of_semilinear {S B V H Z : Type u} [CommRing S] [CommRing B]
    [AddCommGroup V] [Module S V] [AddCommGroup H] [Module B H] (ρ : B ≃+* S) (F : B ≃ₗ[B] H)
    (φ : V ≃+ H) (cls : Z → B) (hcls : Function.Surjective cls) (comp : Z → S)
    (hρ : ∀ a, ρ (cls a) = comp a) (hs : ∀ a m, φ (comp a • m) = cls a • φ m) :
    Nonempty (V ≃ₗ[S] S) := by
  refine ⟨{ φ.trans (F.symm.toAddEquiv.trans ρ.toAddEquiv) with map_smul' := fun r m => ?_ }⟩
  obtain ⟨b, rfl⟩ := ρ.surjective r
  obtain ⟨a, rfl⟩ := hcls b
  change ρ (F.symm (φ (ρ (cls a) • m))) = ρ (cls a) • ρ (F.symm (φ m))
  rw [hρ, hs, map_smul, smul_eq_mul, map_mul, hρ, smul_eq_mul]

section Data

variable (Y : Prestack k) {ι : Type (u + 1)} (v : ι → Y.points _⦋0⦌)

/-- The descent datum of the structure sheaf: the rings themselves. -/
noncomputable def unitDatum : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v :=
  signedDatum (animatedAlgebras.piZero k) Y.proj v (fun _ _ _ => 1) fun _ _ _ _ _ => rfl

/-- The zero descent datum. -/
noncomputable def zeroDatum : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v where
  obj i := ModuleCat.of (pointRing (animatedAlgebras.piZero k) Y.proj (v i)) PUnit
  glue _ _ _ := (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _)).iso
    (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _))
  natural _ _ _ _ _ :=
    (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _)).eq_of_src _ _
  cocycle _ _ _ _ :=
    (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _)).eq_of_src _ _

/-- On every prestack and family of points the degree-zero homology of the structure sheaf is the
datum of the rings. -/
theorem isDegreeZeroPullback_unitDatum :
    IsDegreeZeroPullback Y v (freeSheaf Y 0) (unitDatum Y v) :=
  isDegreeZeroPullback_signedDatum _ _ (valueTuple_freeSheaf Y 0)
    fun _ _ _ _ _ _ _ _ _ _ f g hf hg => ⟨1, rfl, fun c => by
      obtain rfl : f = g := Arrow.mk_injective _ _
        (SemifreePair.arrowMk_eq_of_edge_eq f g (hf.trans hg.symm))
      exact (one_smul ℤ _).symm⟩

/-- The shifts `O[l]` with `l` positive have the zero datum as degree-zero homology. -/
theorem isDegreeZeroPullback_zeroDatum {l : ℤ} (hl : 0 < l) :
    IsDegreeZeroPullback Y v (freeSheaf Y l) (zeroDatum Y v) := by
  choose M hM using exists_module_eq (freeSheaf Y l)
  choose f hf using fun w w' E => exists_isMapAlong E (hM w) (hM w')
  have hH : ∀ w, Subsingleton ((M w).toDGModule.homology 0) := fun w => by
    have h := homologyVanishes_freeSheaf_of_lt Y l w hl
    rw [(underlyingEvaluation_eq_iff Y _ w (M w)).1 (hM w)] at h
    exact QuotientAddGroup.subsingleton_iff.2 (AddSubgroup.addSubgroupOf_eq_top.2 (h (0 : Fin 1)))
  have hZ : ∀ (i : ι) (z : Y.points _⦋0⦌) (x : PointOver v i z),
      Subsingleton ((ModuleCat.extendScalars
        (projectionMap (animatedAlgebras.piZero k) Y.proj v x)).obj
          ((zeroDatum Y v).obj i)) := fun i z x =>
    have : Subsingleton ((zeroDatum Y v).obj i) := inferInstanceAs (Subsingleton PUnit)
    ModuleCat.subsingleton_of_isZero (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _))
  exact ⟨M, f, fun i w x =>
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => (hZ i _ x).elim _ _
        right_inv := fun _ => (hH w).elim _ _
        map_add' := fun _ _ => (hH w).elim _ _ }, hM, hf,
    fun i w x r m => (hH w).elim _ _,
    fun i j w x y m => (hZ j _ y).elim _ _,
    fun i w w' E x x' ω hω m => (hH w').elim _ _⟩

/-- A datum that is the degree-zero homology of the structure sheaf has, at every leg at a dg
point, the ring of the point as base change, linearly. -/
theorem nonempty_linearEquiv_of_isDegreeZeroPullback
    {D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v}
    (h : IsDegreeZeroPullback Y v (freeSheaf Y 0) D) (i : ι)
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (x : PointOver v i ((dgPoints.point Y).app _ w)) :
    Nonempty ((ModuleCat.extendScalars (projectionMap (animatedAlgebras.piZero k) Y.proj v x)).obj
        (D.obj i) ≃ₗ[pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w)]
      pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w)) := by
  obtain ⟨M, -, φ, hM, -, hs, -, -⟩ := h
  have hw : SemifreeModule.unit _ = M w := module_eq_of_underlyingEvaluation
    ((underlyingEvaluation_eq_iff Y _ w _).2 (valueTuple_freeSheaf Y 0 w)) (hM w)
  obtain ⟨ψ⟩ : Nonempty ((algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology
      ≃ₗ[(algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology]
        (M w).toDGModule.homology 0) := hw ▸ ⟨freeZeroEquiv _⟩
  exact nonempty_linearEquiv_of_semilinear (dgPoints.pointRingEquiv w).toRingEquiv ψ (φ i w x)
    (CommDGAlgCat.toZeroHomology _) Ideal.Quotient.mk_surjective (dgPoints.cycleComponent w)
    (dgPoints.pointRingEquiv_toZeroHomology w) (hs i w x)

end Data

omit [Algebra ℚ k] in
/-- In `H₀` of the ground ring one is not zero. -/
theorem one_ne_zero_ground [Nontrivial k] :
    (1 : (groundSemifree k).1.zeroHomology) ≠ 0 := fun h => by
  obtain ⟨b, hb, e⟩ := Ideal.Quotient.eq_zero_iff_mem.1 h
  have hb0 := eq_zero_of_mem_groundDeg k one_ne_zero hb
  rw [hb0, map_zero] at e
  exact zero_ne_one e

omit [Algebra ℚ k] in
/-- The identity acts as the identity on homology. -/
theorem homologyMapAlong_id (P : SemifreePair k) (c : P.module.toDGModule.homology 0) :
    DGModule.homologyMapAlong (SemifreePair.algMap (𝟙 P)) (DGModuleOver.Hom.map (𝟙 P)) 0 c = c := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  rfl

omit [Algebra ℚ k] in
/-- If two is not zero after identification, `1 ⊗ 1` is not its own negative. -/
theorem oneTmul_ne_neg {R S B : Type u} [CommRing R] [CommRing S] [CommRing B] (f : R →+* S)
    (ρ : B ≃+* S) (h₂ : (1 : B) + 1 ≠ 0)
    (h : ModuleCat.oneTmul f (ModuleCat.of R R) 1 = -ModuleCat.oneTmul f (ModuleCat.of R R) 1) :
    False := by
  have e₁ : extendUnitHom f (ModuleCat.oneTmul f (ModuleCat.of R R) 1) = (1 : S) :=
    (extendUnitHom_oneTmul f 1).trans (map_one f)
  have h₁ : (1 : S) = -1 := e₁.symm.trans ((congrArg (extendUnitHom f) h).trans
    ((map_neg (extendUnitHom f).hom _).trans (congrArg Neg.neg e₁)))
  refine h₂ (ρ.injective ?_)
  rw [map_add, map_one, map_zero]
  exact (congrArg (· + (1 : S)) h₁).trans (neg_add_cancel 1)

/-- In `H₀` of the ground ring two is not zero. -/
theorem two_ne_zero_ground (k : Type u) [CommRing k] [Algebra ℚ k] [Nontrivial k] :
    (1 : (groundSemifree k).1.zeroHomology) + 1 ≠ 0 := fun h => by
  refine one_ne_zero_ground (k := k) ?_
  have h₅ : IsUnit (2 : k) := by
    have h₆ := (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ k)
    rwa [map_ofNat] at h₆
  refine h₅.smul_left_cancel.1 (((two_smul k _).trans h).trans (smul_zero _).symm)

/-- A loop of dg points that acts on the sheaf by the identity glues the datum by the
identity. -/
theorem iso_apply_of_loop (Y : Prestack k) {ι : Type (u + 1)} (v : ι → Y.points _⦋0⦌)
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v}
    (h : IsDegreeZeroPullback Y v F D) {i : ι} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) w w)
    (x y : PointOver v i ((dgPoints.point Y).app _ w)) (e : SSet.Edge x.1 y.1)
    (he : (e.map (atlasMap v i)).edge = (E.map (dgPoints.point Y)).edge)
    (M : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj)
    (hM : valueTuple Y F w = oneTuple (algebraOf ((dgPoints.algebra Y).app _ w)) M)
    (hE : IsMapAlong Y F E (𝟙 (⟨algebraOf ((dgPoints.algebra Y).app _ w), M⟩ : SemifreePair k)))
    (m : D.obj i) :
    (D.iso i i _ x y).hom
        (ModuleCat.oneTmul (projectionMap (animatedAlgebras.piZero k) Y.proj v x) (D.obj i) m) =
      ModuleCat.oneTmul (projectionMap (animatedAlgebras.piZero k) Y.proj v y) (D.obj i) m := by
  obtain ⟨M', f, φ, hM', hf, -, hg, hn⟩ := h
  obtain rfl := module_eq_of_underlyingEvaluation (hM' w)
    ((underlyingEvaluation_eq_iff Y F w M).2 hM)
  have hE' : f w w E = 𝟙 _ := Arrow.mk_injective _ _
    (SemifreePair.arrowMk_eq_of_edge_eq _ _ ((hf w w E).trans hE.symm))
  have h := hn i w w E x y e he m
  rw [hE', homologyMapAlong_id] at h
  exact (hg i i w x y _).trans ((AddEquiv.symm_apply_eq _).2 h.symm)

variable (k)

/-- The point of the ground ring, the smooth atlas of the point. -/
noncomputable abbrev groundAtlas : PUnit.{u + 2} → (Prestack.point k).points _⦋0⦌ :=
  fun _ => (toAnimated k).app _ (algebraVertex (groundSemifree k))

/-- Its dg model. -/
noncomputable abbrev groundDGPoint : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)), rfl⟩

/-- On the ground ring `O[l]` has no homology outside degree `l`. -/
theorem homologyVanishes_ground {l n : ℤ} (hn : n ≠ l) :
    ∀ a, ((valueTuple _ (freeSheaf (Prestack.point k) l) (groundDGPoint k)).obj
      a).toDGModule.HomologyVanishes n := by
  rw [valueTuple_freeSheaf]
  intro a
  exact homologyVanishes_free fun r hr => eq_zero_of_mem_groundDeg k (sub_ne_zero.2 hn) hr

variable {k} in
/-- **The natural descent datum.**  Sheaves on the point, the affine scheme of the ground ring, are
complexes `N` of `k`-modules.  The degree-zero pullbacks of a connective one to a family of algebras
are the descent data isomorphic to the natural one of the module `H₀(N)`: its base changes to the
algebras, glued by the canonical isomorphisms. -/
theorem isDegreeZeroPullback_point_iff {F : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ connectiveSheaves (Prestack.point k)) {N : SemifreeModule (groundSemifree k).1.obj}
    (hN : valueTuple (Prestack.point k) F (groundDGPoint k) = oneTuple (groundSemifree k) N)
    {ι : Type (u + 1)} (v : ι → (Prestack.point k).points _⦋0⦌)
    (D : ModuleDescentDatum (animatedAlgebras.piZero k) (Prestack.point k).proj v) :
    IsDegreeZeroPullback (Prestack.point k) v F D ↔
      Nonempty (groundDatum (animatedAlgebras.piZero k) (Prestack.point k).proj v
        (groundHomology N) ≅ D) := by
  have hk : Function.Bijective (algebraMap k (groundSemifree k).1.zeroHomology) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun r => ?_⟩
    · obtain ⟨b, -, hb⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hc
      exact hb.symm
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨a.1, congrArg (Ideal.Quotient.mk _) (Subtype.ext rfl)⟩
  exact isDegreeZeroPullback_iff_nonempty_iso _ v (isDegreeZeroPullback_groundDatum
    (g := groundDGPoint k) ((isStronglyInitial_dgPoint_iff (Prestack.point k)
      trivialFibrations_point _).1 (isStronglyInitial_groundSemifree k)) hk hF hN v)

variable [Nontrivial k]

/-- At a model of the ground ring `O[l]` has homology in degree `l`. -/
theorem not_homologyVanishes_model (l : ℤ) (w : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
    (hw : Nonempty (hoObj w.1.1 ≅ hoObj (groundAtlas k PUnit.unit))) :
    ¬ ∀ a, ((valueTuple _ (freeSheaf (Prestack.point k) l) w).obj a).toDGModule.HomologyVanishes
      l := by
  have h : w.1.1 = (toAnimated k).app _ w.1.2 := w.2
  rw [h] at hw
  exact not_homologyVanishes_freeSheaf _ l w (d_ne_one_of_iso_ground hw)

/-- On the atlas of the point `O[l]` is connective exactly for `l ≥ 0`; so `O` and `O[1]` are,
and `O[-1]` is not. -/
theorem freeSheaf_mem_atlasConnective_iff (l : ℤ) :
    freeSheaf (Prestack.point k) l ∈ atlasConnective (Prestack.point k) (groundAtlas k) ↔
      0 ≤ l := by
  refine ⟨fun h => ?_, freeSheaf_mem_connective _ _⟩
  obtain ⟨w, hw, hv⟩ := h PUnit.unit
  by_contra hl
  exact not_homologyVanishes_model k l w hw fun a => hv a l (not_le.1 hl)

/-- On the atlas of the point `O[l]` lies in degrees at most `d` exactly for `l ≤ d`; so `O[-1]` is
in the source's degrees `> 0`, where `d = -1`, and `O` is not. -/
theorem freeSheaf_mem_atlasCoconnective_bound_iff (l d : ℤ) :
    freeSheaf (Prestack.point k) l ∈ atlasCoconnective (Prestack.point k) (groundAtlas k) d ↔
      l ≤ d := by
  refine ⟨fun h => ?_, fun hl _ => ⟨groundDGPoint k, ⟨Iso.refl _⟩, fun a n hn =>
    homologyVanishes_ground k (by omega) a⟩⟩
  obtain ⟨w, hw, hv⟩ := h PUnit.unit
  by_contra hl
  exact not_homologyVanishes_model k l w hw fun a => hv a l (not_le.1 hl)

/-- On the atlas of the point `O[l]` is coconnective exactly for `l ≤ 0`; so `O` and `O[-1]` are,
and `O[1]` is not. -/
theorem freeSheaf_mem_atlasCoconnective_iff (l : ℤ) :
    freeSheaf (Prestack.point k) l ∈ atlasCoconnective (Prestack.point k) (groundAtlas k) ↔
      l ≤ 0 :=
  freeSheaf_mem_atlasCoconnective_bound_iff k l 0

/-- On the point no datum of zero modules is the degree-zero homology of `O`. -/
theorem not_isDegreeZeroPullback_of_subsingleton
    (D : ModuleDescentDatum (animatedAlgebras.piZero k) (Prestack.point k).proj (groundAtlas k))
    (hD : ∀ i, Subsingleton (D.obj i)) :
    ¬ IsDegreeZeroPullback (Prestack.point k) (groundAtlas k) (freeSheaf (Prestack.point k) 0)
      D := by
  intro h
  obtain ⟨s, -, -, hs, -⟩ := exists_loopLegs (SSet.Edge.id (groundAtlas k PUnit.unit))
  let x : PointOver (groundAtlas k) PUnit.unit
      ((dgPoints.point (Prestack.point k)).app _ (groundDGPoint k)) := ⟨s, hs⟩
  obtain ⟨φ⟩ := nonempty_linearEquiv_of_isDegreeZeroPullback _ _ h PUnit.unit (groundDGPoint k) x
  have : Subsingleton (D.obj PUnit.unit) := hD _
  have := ModuleCat.subsingleton_of_isZero (Functor.map_isZero (ModuleCat.extendScalars
    (projectionMap (animatedAlgebras.piZero k) (Prestack.point k).proj (groundAtlas k) x))
      (ModuleCat.isZero_of_subsingleton (D.obj PUnit.unit)))
  exact one_ne_zero_ground ((dgPoints.pointRingEquiv (groundDGPoint k)).injective
    (φ.symm.injective (Subsingleton.elim _ _)))

/-- The datum glued by the signs of loops has free modules of rank one and is not the degree-zero
homology of `O`, on which the loop acts trivially. -/
theorem not_isDegreeZeroPullback_signTwistedDatum :
    ¬ IsDegreeZeroPullback (signSpace k) (signPoint k) (freeSheaf (signSpace k) 0)
      (signTwistedDatum k) := by
  intro h
  obtain ⟨x, y, e, he, hx, hy⟩ := exists_signLoopLegs k
  refine oneTmul_ne_neg
    (projectionMap (animatedAlgebras.piZero k) (signSpace k).proj (signPoint k) y)
    (dgPoints.pointRingEquiv (signLoopPoint k)).toRingEquiv (two_ne_zero_ground k) ?_
  exact (iso_apply_of_loop (signSpace k) (signPoint k) h (signLoop k) x y e he _
    (valueTuple_freeSheaf (signSpace k) 0 (signLoopPoint k)) (sectionMap_signLoop k) _).symm.trans
      (signTwistedDatum_iso_apply k x y hx hy)

omit [Nontrivial k] in
/-- **A sheaf glued by signs.**  On the classifying space of the signs the sheaf of the non-trivial
character has the same modules as `O` at all points.  Its degree-zero pullbacks are the data
isomorphic to that of the rings glued by the signs of loops. -/
theorem isDegreeZeroPullback_signSheaf_iff
    (D : ModuleDescentDatum (animatedAlgebras.piZero k) (signSpace k).proj (signPoint k)) :
    IsDegreeZeroPullback (signSpace k) (signPoint k) (signSheaf k) D ↔
      Nonempty (signTwistedDatum k ≅ D) :=
  isDegreeZeroPullback_iff_nonempty_iso _ _ (isDegreeZeroPullback_signedDatum _ _
    (valueTuple_signSheaf k) fun _ _ _ E x _ e he _ _ _ _ hf hg =>
      ⟨_, (edgeSign_slicePointEdge k e).trans (congrArg
        (fun e => edgeSign k e * edgeSign k (slicePointEdge x.1).edge) he),
        homologyMapAlong_signSheaf E hf hg 0⟩)

end DerivedGeometry.AtlasAmplitudeSanity
