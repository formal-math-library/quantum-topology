import Canon.Lemmas.Coxeter.ArtinKPiOne.Cover
import Canon.Lemmas.Topology.CompactlyNullTree
import Mathlib.Analysis.Convex.Contractible

/-!
# The part of the covering space over a subsystem

For a set `T` of indices the points `(a, q)` of the covering space with `a` in the Artin group of
the subsystem and the vanishing real coordinates of `q` in `T` form an open set. If that Artin
group embeds, the set is homeomorphic to the covering space of the subsystem times a convex set,
by the folded real and the developed imaginary coordinates outside `T`.

* `CoxeterMatrix.tubePiece`, `CoxeterMatrix.isOpen_tubePiece`: the open set.
* `CoxeterMatrix.isCompactlyNull_tubePiece`: it is compactly null when the covering space of the
  subsystem is.
-/

open Filter Topology

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B) (T : Set B)

open Classical in
/-- The form with given coordinates in `T` and outside `T`. -/
noncomputable def glueCoords (f : T → ℝ) (g : ↥Tᶜ → ℝ) (s : B) : ℝ :=
  if h : s ∈ T then f ⟨s, h⟩ else g ⟨s, h⟩

/-- The coordinates in `T` of a glued form. -/
theorem glueCoords_mem (f : T → ℝ) (g : ↥Tᶜ → ℝ) (s : T) : glueCoords T f g s = f s := by
  simp [glueCoords]

/-- The coordinates outside `T` of a glued form. -/
theorem glueCoords_notMem (f : T → ℝ) (g : ↥Tᶜ → ℝ) (s : ↥Tᶜ) : glueCoords T f g s = g s := by
  simp [glueCoords, show (s : B) ∉ T from s.2]

/-- Gluing is continuous. -/
theorem continuous_glueCoords {Z : Type*} [TopologicalSpace Z] {f : Z → T → ℝ}
    {g : Z → ↥Tᶜ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => glueCoords T (f z) (g z) := by
  refine continuous_pi fun s => ?_
  by_cases h : s ∈ T
  · simpa [glueCoords, h] using (continuous_apply (⟨s, h⟩ : T)).comp' hf
  · simpa [glueCoords, h] using (continuous_apply (⟨s, h⟩ : ↥Tᶜ)).comp' hg

/-- The embedding carries parabolic subgroups to parabolic subgroups. -/
theorem map_parabolicSubgroup (S : Set T) :
    ((M.restrict T).toCoxeterSystem.parabolicSubgroup S).map (M.toCoxeterSystem.restrictHom T) =
      M.toCoxeterSystem.parabolicSubgroup (Subtype.val '' S) := by
  rw [CoxeterSystem.parabolicSubgroup, MonoidHom.map_closure, CoxeterSystem.parabolicSubgroup,
    Set.image_image, Set.image_image]
  simp [toCoxeterSystem_simple, restrictHom_simple]

variable [Fintype B]

omit [Fintype B] in
/-- A glued form moves, outside `T`, by a translation. -/
theorem dualTitsRepresentation_glueCoords (w : (M.restrict T).Group) (f : T → ℝ)
    (g : ↥Tᶜ → ℝ) (s : ↥Tᶜ) :
    M.dualTitsRepresentation (M.toCoxeterSystem.restrictHom T w) (glueCoords T f g) s =
      M.dualTitsRepresentation (M.toCoxeterSystem.restrictHom T w) (glueCoords T f 0) s + g s := by
  have h : glueCoords T f g = glueCoords T f 0 + glueCoords T 0 g := by
    funext r
    by_cases hr : r ∈ T <;> simp [glueCoords, hr]
  rw [h, map_add, Pi.add_apply, M.dualTitsRepresentation_restrictHom_eq_self T w
    (f := glueCoords T 0 g) fun r hr => by simp [glueCoords, hr], glueCoords_notMem]

variable [DecidableEq B] [Fintype T]

/-- The positive lifts agree. -/
theorem restrictBraidHom_positiveLift (v : (M.restrict T).Group) :
    M.restrictBraidHom T ((M.restrict T).positiveLift v) =
      M.positiveLift (M.toCoxeterSystem.restrictHom T v) := by
  induction hn : (M.restrict T).toCoxeterSystem.length v using Nat.strong_induction_on
    generalizing v with
  | _ n ih =>
    by_cases hv : v = 1
    · subst hv; simp [positiveLift_one]
    obtain ⟨s, hs⟩ := (M.restrict T).toCoxeterSystem.exists_leftDescent_of_ne_one hv
    have h1 := (M.restrict T).toCoxeterSystem.isLeftDescent_iff.1 hs
    rw [toCoxeterSystem_simple] at h1
    rw [positiveLift, (M.restrict T).liftElement_of_isLeftDescent
        (M.restrict T).braidGenerator_braidRelationsHold hs, map_mul,
      restrictBraidHom_braidGenerator, ← positiveLift, ih _ (by omega) _ rfl, positiveLift,
      positiveLift, M.liftElement_of_isLeftDescent M.braidGenerator_braidRelationsHold
        ((M.isLeftDescent_restrictHom_iff T v s).2 hs), map_mul, restrictHom_simple]

/-- The coordinates in `T` of a pair. -/
def restrictPair (p : (B → ℝ) × (B → ℝ)) : (T → ℝ) × (T → ℝ) :=
  (fun s => p.1 s, fun s => p.2 s)

omit [DecidableEq B] [Fintype B] [Fintype T] in
/-- The coordinates in `T` depend continuously on the pair. -/
theorem continuous_restrictPair : Continuous (restrictPair T) := by
  unfold restrictPair; fun_prop

omit [DecidableEq B] [Fintype B] [Fintype T] in
/-- The coordinates in `T` of a pair moved by the subsystem. -/
theorem restrictPair_pairAct (v : (M.restrict T).Group) (p : (B → ℝ) × (B → ℝ)) :
    restrictPair T (M.pairAct (M.toCoxeterSystem.restrictHom T v) p) =
      (M.restrict T).pairAct v (restrictPair T p) := by
  refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;>
    simp [restrictPair, pairAct, dualTitsRepresentation_restrictHom]

omit [Fintype T] in
/-- The coordinates in `T` of a point of the fundamental domain. -/
theorem restrictPair_mem_sphericalPairs {q : (B → ℝ) × (B → ℝ)} (hq : q ∈ M.sphericalPairs) :
    restrictPair T q ∈ (M.restrict T).sphericalPairs := by
  refine ⟨fun s => hq.1 s, ?_⟩
  have := hq.2
  have hle : ((M.restrict T).toCoxeterSystem.parabolicSubgroup
      (zeroSet (restrictPair T q).1)).map (M.toCoxeterSystem.restrictHom T) ≤
        M.toCoxeterSystem.parabolicSubgroup (zeroSet q.1) := by
    rw [map_parabolicSubgroup]
    exact M.parabolicSubgroup_mono (by rintro _ ⟨s, hs, rfl⟩; exact hs)
  exact Finite.of_injective
    (fun v => (⟨_, hle ⟨v.1, v.2, rfl⟩⟩ : M.toCoxeterSystem.parabolicSubgroup (zeroSet q.1)))
    fun v v' h => Subtype.ext (M.restrictHom_injective T (congrArg Subtype.val h))

/-- The part of the covering space over `T`. -/
def tubePiece : Set M.TubeCover :=
  {e | e.deck ∈ (M.restrictBraidHom T).range ∧ zeroSet e.base.1.1 ⊆ T}

omit [Fintype T] in
/-- Near a point of the part over `T` the element lies in the subsystem. -/
theorem eventually_chamberIndex_restrict {q : (B → ℝ) × (B → ℝ)} (hq : q ∈ M.sphericalPairs)
    (hT : zeroSet q.1 ⊆ T) :
    ∀ᶠ p : M.tubeStar in 𝓝 ⟨q, M.sphericalPairs_subset_tubeStar hq⟩,
      ∃ v, M.chamberIndex p.1 = M.toCoxeterSystem.restrictHom T v ∧
        zeroSet (M.pairAct (M.chamberIndex p.1)⁻¹ p.1).1 ⊆ T := by
  refine ((continuous_subtype_val.continuousAt
    (x := (⟨q, M.sphericalPairs_subset_tubeStar hq⟩ : M.tubeStar))).eventually
    (M.eventually_chamberIndex_of_mem hq)).mono fun p h => ?_
  obtain ⟨h1, h2, -⟩ := h p.2.1
  obtain ⟨v, hv⟩ : M.chamberIndex p.1 ∈ (M.toCoxeterSystem.restrictHom T).range := by
    rw [range_restrictHom]; exact M.parabolicSubgroup_mono hT h1
  exact ⟨v, hv.symm, h2.trans hT⟩

/-- Near a point the neighbourhoods are the images of those in its sheet. -/
theorem map_tubeSheet_nhds (e : M.TubeCover) :
    map (M.tubeSheet e.deck) (𝓝 ⟨e.base.1, M.sphericalPairs_subset_tubeStar e.base.2⟩) = 𝓝 e :=
  ((IsOpenEmbedding.of_continuous_injective_isOpenMap (M.continuous_tubeSheet _)
    (M.tubeSheet_injective _) (M.isOpenMap_tubeSheet _)).map_nhds_eq _).trans
      (congrArg 𝓝 (M.tubeSheet_deck_base e))

/-- The part over `T` is open. -/
theorem isOpen_tubePiece : IsOpen (M.tubePiece T) := by
  refine isOpen_iff_mem_nhds.2 fun e he => ?_
  rw [← M.map_tubeSheet_nhds e, mem_map]
  refine (M.eventually_chamberIndex_restrict T e.base.2 he.2).mono fun p ⟨v, hv, hz⟩ => ⟨?_, hz⟩
  obtain ⟨a, ha⟩ := he.1
  exact ⟨a * (M.restrict T).positiveLift v,
    by rw [map_mul, ha, M.restrictBraidHom_positiveLift, ← hv]; rfl⟩

/-- The convex factor: positive real and arbitrary imaginary coordinates outside `T`. -/
def outerCoords : Set ((↥Tᶜ → ℝ) × (↥Tᶜ → ℝ)) := {c | ∀ s, 0 < c.1 s}

omit [Fintype B] [DecidableEq B] [Fintype T] in
/-- The convex factor is contractible. -/
theorem contractibleSpace_outerCoords : ContractibleSpace (outerCoords T) :=
  Convex.contractibleSpace
    (fun x hx y hy a b ha hb hab s => by
      rcases ha.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hx s)) (mul_nonneg hb (hy s).le)
      · simpa [← h, show b = 1 by linarith] using hy s)
    ⟨(fun _ => 1, 0), fun _ => one_pos⟩

/-- The imaginary coordinates in `V*` with given coordinates in `T` and given developed
coordinates outside `T`. -/
noncomputable def imagLift (w : (M.restrict T).Group) (f : T → ℝ) (b : ↥Tᶜ → ℝ) : B → ℝ :=
  glueCoords T f fun s =>
    b s - M.dualTitsRepresentation (M.toCoxeterSystem.restrictHom T w) (glueCoords T f 0) s

omit [Fintype B] [DecidableEq B] [Fintype T] in
/-- The developed coordinates outside `T` of `imagLift`. -/
theorem dual_imagLift (w : (M.restrict T).Group) (f : T → ℝ) (b : ↥Tᶜ → ℝ) (s : ↥Tᶜ) :
    M.dualTitsRepresentation (M.toCoxeterSystem.restrictHom T w) (M.imagLift T w f b) s = b s := by
  rw [imagLift, dualTitsRepresentation_glueCoords, add_sub_cancel]

omit [Fintype B] [DecidableEq B] [Fintype T] in
/-- An imaginary part is determined by its coordinates in `T` and the developed ones outside. -/
theorem eq_imagLift {w : (M.restrict T).Group} {y : B → ℝ} {f : T → ℝ} {b : ↥Tᶜ → ℝ}
    (h1 : ∀ s : T, y s = f s)
    (h2 : ∀ s : ↥Tᶜ, M.dualTitsRepresentation (M.toCoxeterSystem.restrictHom T w) y s = b s) :
    y = M.imagLift T w f b := by
  have hy : y = glueCoords T f fun s => y s := by
    funext r
    by_cases hr : r ∈ T
    · simpa [glueCoords, hr] using h1 ⟨r, hr⟩
    · simp [glueCoords, hr]
  rw [hy, imagLift]
  congr 1
  funext s
  have h := h2 s
  rw [hy, dualTitsRepresentation_glueCoords] at h
  rw [← h]
  ring

omit [Fintype B] [DecidableEq B] [Fintype T] in
/-- The pair with given coordinates in `T`, folded real and developed imaginary ones outside. -/
theorem lift_mem_sphericalPairs (w : (M.restrict T).Group) (q : (M.restrict T).sphericalPairs)
    (c : outerCoords T) :
    (glueCoords T q.1.1 c.1.1, M.imagLift T w q.1.2 c.1.2) ∈ M.sphericalPairs := by
  refine ⟨fun s => ?_, ?_⟩
  · by_cases hs : s ∈ T
    · simpa [glueCoords, imagLift, hs] using q.2.1 ⟨s, hs⟩
    · exact Or.inl (by simpa [glueCoords, hs] using c.2 ⟨s, hs⟩)
  · have := q.2.2
    have hz : zeroSet (glueCoords T q.1.1 c.1.1) ⊆ Subtype.val '' zeroSet q.1.1 := fun s hs => by
      by_cases h : s ∈ T
      · exact ⟨⟨s, h⟩, by simpa [zeroSet, glueCoords, h] using hs, rfl⟩
      · exact absurd (by simpa [zeroSet, glueCoords, h] using hs) (c.2 ⟨s, h⟩).ne'
    refine M.finite_parabolicSubgroup_of_subset hz ?_
    rw [← map_parabolicSubgroup]
    exact ((Set.toFinite ((M.restrict T).toCoxeterSystem.parabolicSubgroup (zeroSet q.1.1) :
      Set (M.restrict T).Group)).image (M.toCoxeterSystem.restrictHom T)).to_subtype

/-- The point over a point of the covering space of the subsystem with given outer coordinates. -/
noncomputable def pieceMap (z : (M.restrict T).TubeCover × outerCoords T) : M.TubeCover :=
  ⟨M.restrictBraidHom T z.1.deck, _,
    M.lift_mem_sphericalPairs T (BraidGroup.toCoxeterGroup (M.restrict T) z.1.deck) z.1.base z.2⟩

omit [Fintype B] [DecidableEq B] [Fintype T] in
/-- The map lands in the part over `T`. -/
theorem pieceMap_mem (z : (M.restrict T).TubeCover × outerCoords T) :
    M.pieceMap T z ∈ M.tubePiece T :=
  ⟨⟨_, rfl⟩, fun s hs => by
    by_contra h
    exact (z.2.2 ⟨s, h⟩).ne' (by simpa [pieceMap, zeroSet, glueCoords, h] using hs)⟩

/-- The point of the sheet over a point near that of a piece, for an element `v` of the
subsystem. -/
noncomputable def pieceChart (w v : (M.restrict T).Group) (p : (T → ℝ) × (T → ℝ))
    (c : (↥Tᶜ → ℝ) × (↥Tᶜ → ℝ)) : (B → ℝ) × (B → ℝ) :=
  (M.dualTitsRepresentation (M.toCoxeterSystem.restrictHom T v)
    (glueCoords T ((M.restrict T).dualTitsRepresentation v⁻¹ p.1) c.1),
    M.imagLift T w p.2 c.2)

omit [DecidableEq B] in
/-- The chart is continuous. -/
theorem continuous_pieceChart (w v : (M.restrict T).Group) :
    Continuous fun z : ((T → ℝ) × (T → ℝ)) × ((↥Tᶜ → ℝ) × (↥Tᶜ → ℝ)) =>
      M.pieceChart T w v z.1 z.2 := by
  refine ((M.continuous_dualTitsRepresentation _).comp (continuous_glueCoords T
      (((M.restrict T).continuous_dualTitsRepresentation v⁻¹).comp (continuous_fst.comp
        continuous_fst)) (continuous_fst.comp continuous_snd))).prodMk
    (continuous_glueCoords T (continuous_snd.comp continuous_fst) (continuous_pi fun s => ?_))
  exact ((continuous_apply s).comp (continuous_snd.comp continuous_snd)).sub
    ((continuous_apply (s : B)).comp ((M.continuous_dualTitsRepresentation _).comp
      (continuous_glueCoords T (continuous_snd.comp continuous_fst) continuous_const)))

omit [Fintype B] [DecidableEq B] [Fintype T] in
/-- At the base point all the charts agree. -/
theorem pieceChart_eq_self (w : (M.restrict T).Group) (q : (M.restrict T).sphericalPairs)
    (c : outerCoords T) {v : (M.restrict T).Group}
    (hv : v ∈ (M.restrict T).toCoxeterSystem.parabolicSubgroup (zeroSet q.1.1)) :
    M.pieceChart T w v q.1 c.1 = (glueCoords T q.1.1 c.1.1, M.imagLift T w q.1.2 c.1.2) := by
  refine Prod.ext ?_ rfl
  simp only [pieceChart]
  rw [(M.restrict T).dualTitsRepresentation_eq_self (inv_mem hv)]
  refine M.dualTitsRepresentation_eq_self ?_
  have hmem : M.toCoxeterSystem.restrictHom T v ∈
      M.toCoxeterSystem.parabolicSubgroup (Subtype.val '' zeroSet q.1.1) := by
    rw [← M.map_parabolicSubgroup T]
    exact Subgroup.mem_map_of_mem _ hv
  refine M.parabolicSubgroup_mono ?_ hmem
  rintro _ ⟨s, hs, rfl⟩
  simpa [zeroSet, glueCoords_mem] using hs

omit [Fintype B] in
/-- A lifted point is the chart of its position in the sheet. -/
theorem pairAct_pieceMap (g : (M.restrict T).BraidGroup) (p : (M.restrict T).tubeStar)
    (d : outerCoords T) :
    M.pairAct (M.toCoxeterSystem.restrictHom T ((M.restrict T).chamberIndex p.1))
        (M.pieceMap T ((M.restrict T).tubeSheet g p, d)).base.1 =
      M.pieceChart T (BraidGroup.toCoxeterGroup (M.restrict T) g)
        ((M.restrict T).chamberIndex p.1) p.1 d.1 := by
  refine Prod.ext rfl (M.eq_imagLift T (fun s => ?_) fun s => ?_)
  · have h := congrFun (congrArg Prod.snd (M.restrictPair_pairAct T ((M.restrict T).chamberIndex p.1)
      (M.pieceMap T ((M.restrict T).tubeSheet g p, d)).base.1)) s
    refine h.trans ?_
    have he : restrictPair T (M.pieceMap T ((M.restrict T).tubeSheet g p, d)).base.1 =
        ((M.restrict T).tubeSheet g p).base.1 :=
      Prod.ext (funext fun r => glueCoords_mem ..) (funext fun r => by
        simp [restrictPair, pieceMap, imagLift, glueCoords_mem])
    rw [he]
    simp [tubeSheet, ← pairAct_mul, pairAct_one]
  · have h := M.dual_imagLift T (BraidGroup.toCoxeterGroup (M.restrict T)
      ((M.restrict T).tubeSheet g p).deck) ((M.restrict T).tubeSheet g p).base.1.2 d.1.2 s
    simp only [tubeSheet, map_mul, (M.restrict T).toCoxeterGroup_positiveLift,
      Module.End.mul_apply] at h
    simp only [pairAct, pieceMap, tubeSheet, map_mul, (M.restrict T).toCoxeterGroup_positiveLift]
    exact h

/-- The map is continuous. -/
theorem continuous_pieceMap : Continuous (M.pieceMap T) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨e, c⟩ := z
  have hopen := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((M.restrict T).continuous_tubeSheet e.deck) ((M.restrict T).tubeSheet_injective e.deck)
    ((M.restrict T).isOpenMap_tubeSheet e.deck)).prodMap
      (IsOpenEmbedding.id (X := outerCoords T))
  have hz : Prod.map ((M.restrict T).tubeSheet e.deck) id
      (⟨e.base.1, (M.restrict T).sphericalPairs_subset_tubeStar e.base.2⟩, c) = (e, c) :=
    Prod.ext ((M.restrict T).tubeSheet_deck_base e) rfl
  rw [ContinuousAt, ← hz, ← hopen.map_nhds_eq, tendsto_map'_iff, hz,
    ← M.map_tubeSheet_nhds (M.pieceMap T (e, c))]
  set w₀ := BraidGroup.toCoxeterGroup (M.restrict T) e.deck
  intro U hU
  rw [mem_map] at hU ⊢
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
  have hQ := M.lift_mem_sphericalPairs T w₀ e.base c
  have := e.base.2.2
  have hev : ∀ᶠ z in 𝓝 ((e.base.1, c.1) : ((T → ℝ) × (T → ℝ)) × _),
      ∀ v : (M.restrict T).toCoxeterSystem.parabolicSubgroup (zeroSet e.base.1.1),
        M.pieceChart T w₀ v.1 z.1 z.2 ∈ V ∧
          (M.pieceChart T w₀ v.1 z.1 z.2 ∈ M.tubeComplement →
            M.pieceChart T w₀ v.1 z.1 z.2 ∈ M.tubeStar) :=
    eventually_all.2 fun v => ((M.continuous_pieceChart T w₀ v.1).continuousAt
      (x := (e.base.1, c.1))).eventually <| by
      simp only [M.pieceChart_eq_self T w₀ e.base c v.2]
      exact (show ∀ᶠ x in 𝓝 _, x ∈ V from hV).and
        (M.eventually_mem_tubeStar (M.sphericalPairs_subset_tubeStar hQ))
  have hcont : Continuous fun z : (M.restrict T).tubeStar × outerCoords T => (z.1.1, z.2.1) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hidx := (hcont.continuousAt
    (x := (⟨e.base.1, (M.restrict T).sphericalPairs_subset_tubeStar e.base.2⟩, c))).eventually
    (hev.and (continuous_fst.continuousAt.eventually
      ((M.restrict T).eventually_chamberIndex_of_mem e.base.2)))
  filter_upwards [hidx] with ⟨p, d⟩ ⟨hz', hi⟩
  obtain ⟨hv, -, -⟩ := hi p.2.1
  obtain ⟨hPV, hPS⟩ := hz' ⟨_, hv⟩
  have hP := M.pairAct_pieceMap T e.deck p d
  set v := (M.restrict T).chamberIndex p.1
  set x := M.pieceMap T ((M.restrict T).tubeSheet e.deck p, d) with hx
  set P := M.pieceChart T w₀ v p.1 d.1
  have hPmem : P ∈ M.tubeComplement :=
    hP ▸ M.pairAct_mem_tubeComplement _ (M.sphericalPairs_subset x.base.2)
  have hc : M.chamberIndex P = M.toCoxeterSystem.restrictHom T v :=
    M.chamberIndex_eq hPmem (by rw [← hP, pairAct_inv_self]; exact x.base.2.1)
  have hsheet : M.tubeSheet (M.restrictBraidHom T e.deck) ⟨P, hPS hPmem⟩ = x := by
    simp only [tubeSheet, hc]
    refine congrArg₂ TubeCover.mk ?_ (Subtype.ext
      ((congrArg (M.pairAct _) hP.symm).trans (M.pairAct_inv_self _ _)))
    simp only [v, tubeSheet, map_mul, M.restrictBraidHom_positiveLift]
  change x ∈ U
  rw [← hsheet]
  exact hVU (show (⟨P, hPS hPmem⟩ : M.tubeStar).1 ∈ V from hPV)

variable (hinj : Function.Injective (M.restrictBraidHom T))

/-- The coordinates of a point of the part over `T`. -/
noncomputable def pieceCoords (e : M.tubePiece T) : (M.restrict T).TubeCover × outerCoords T :=
  (⟨e.2.1.choose, restrictPair T e.1.base.1, M.restrictPair_mem_sphericalPairs T e.1.base.2⟩,
    ⟨(fun s => e.1.base.1.1 s, fun s => (M.developed e.1).2 s), fun s => by
      rcases e.1.base.2.1 (s : B) with h | ⟨h, -⟩
      · exact h
      · exact absurd (e.2.2 h) s.2⟩)

include hinj in
/-- The coordinates are continuous. -/
theorem continuous_pieceCoords : Continuous (M.pieceCoords T) := by
  refine Continuous.prodMk ?_ ((Continuous.prodMk (continuous_pi fun s => ?_)
    (continuous_pi fun s => ?_)).subtype_mk _)
  · refine continuous_iff_continuousAt.2 fun ⟨e, he⟩ => ?_
    rw [ContinuousAt, nhds_subtype, ← M.map_tubeSheet_nhds e]
    intro U hU
    rw [mem_map, mem_comap]
    set e₀ := (M.pieceCoords T ⟨e, he⟩).1
    have hU' : U ∈ map ((M.restrict T).tubeSheet e₀.deck)
        (𝓝 ⟨e₀.base.1, (M.restrict T).sphericalPairs_subset_tubeStar e₀.base.2⟩) := by
      rwa [(M.restrict T).map_tubeSheet_nhds]
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 (mem_map.1 hU')
    have hev : ∀ᶠ p : M.tubeStar in 𝓝 ⟨e.base.1, M.sphericalPairs_subset_tubeStar e.base.2⟩,
        restrictPair T p.1 ∈ V ∧ (restrictPair T p.1 ∈ (M.restrict T).tubeComplement →
          restrictPair T p.1 ∈ (M.restrict T).tubeStar) :=
      (show Continuous fun p : M.tubeStar => restrictPair T p.1 from
        (continuous_restrictPair T).comp continuous_subtype_val).continuousAt
          (x := ⟨e.base.1, M.sphericalPairs_subset_tubeStar e.base.2⟩) |>.eventually
        ((show ∀ᶠ x in 𝓝 e₀.base.1, x ∈ V from hV).and
          ((M.restrict T).eventually_mem_tubeStar
            ((M.restrict T).sphericalPairs_subset_tubeStar e₀.base.2)))
    refine ⟨_, image_mem_map (hev.and (M.eventually_chamberIndex_restrict T e.base.2 he.2)), ?_⟩
    rintro ⟨x, hx⟩ ⟨p, ⟨⟨hpV, hpS⟩, v, hv, -⟩, rfl : M.tubeSheet e.deck p = x⟩
    have hq : restrictPair T p.1 = (M.restrict T).pairAct v
        (restrictPair T (M.tubeSheet e.deck p).base.1) := by
      rw [← M.restrictPair_pairAct, ← hv]
      simp [tubeSheet, ← pairAct_mul, pairAct_one]
    have hmem : restrictPair T p.1 ∈ (M.restrict T).tubeComplement := hq ▸
      (M.restrict T).pairAct_mem_tubeComplement v ((M.restrict T).sphericalPairs_subset
        (M.restrictPair_mem_sphericalPairs T (M.tubeSheet e.deck p).base.2))
    have hc : (M.restrict T).chamberIndex (restrictPair T p.1) = v :=
      (M.restrict T).chamberIndex_eq hmem (by
        rw [hq, pairAct_inv_self]
        exact (M.restrictPair_mem_sphericalPairs T (M.tubeSheet e.deck p).base.2).1)
    have hsheet : (M.restrict T).tubeSheet e₀.deck ⟨_, hpS hmem⟩ =
        (M.pieceCoords T ⟨_, hx⟩).1 := by
      simp only [tubeSheet, hc]
      refine congrArg₂ TubeCover.mk (hinj ?_) (Subtype.ext ?_)
      · rw [map_mul, M.restrictBraidHom_positiveLift, ← hv]
        exact (congrArg (· * M.positiveLift (M.chamberIndex p.1)) he.1.choose_spec).trans
          hx.1.choose_spec.symm
      · exact (congrArg ((M.restrict T).pairAct v⁻¹) hq).trans
          ((M.restrict T).pairAct_inv_self _ _)
    change (M.pieceCoords T ⟨_, hx⟩).1 ∈ U
    rw [← hsheet]
    exact hVU (show (⟨_, hpS hmem⟩ : (M.restrict T).tubeStar).1 ∈ V from hpV)
  · exact (continuous_apply (s : B)).comp (M.continuous_folded.comp continuous_subtype_val)
  · exact (continuous_apply (s : B)).comp
      (continuous_snd.comp (M.continuous_developed.comp continuous_subtype_val))

include hinj in
/-- **The part over `T`** is compactly null when the covering space of the subsystem is. -/
theorem isCompactlyNull_tubePiece
    (h : IsCompactlyNull (Set.univ : Set (M.restrict T).TubeCover)) :
    IsCompactlyNull (M.tubePiece T) := by
  have := contractibleSpace_outerCoords T
  refine (h.univ_prod (C := outerCoords T)).of_homeomorph
    ((Homeomorph.Set.univ _).trans
      { toFun := fun z => ⟨_, M.pieceMap_mem T z⟩
        invFun := M.pieceCoords T
        left_inv := fun z => ?_
        right_inv := fun e => ?_
        continuous_toFun := (M.continuous_pieceMap T).subtype_mk _
        continuous_invFun := M.continuous_pieceCoords T hinj })
  · obtain ⟨⟨g, q⟩, c⟩ := z
    refine Prod.ext (congrArg₂ TubeCover.mk (hinj ?_) (Subtype.ext ?_)) (Subtype.ext ?_)
    · exact (M.pieceMap_mem T (⟨g, q⟩, c)).1.choose_spec
    · exact Prod.ext (funext fun r => glueCoords_mem ..) (funext fun r => by
        simp [restrictPair, pieceMap, imagLift, glueCoords_mem])
    · refine Prod.ext (funext fun r => glueCoords_notMem ..) (funext fun r => ?_)
      simp only [pieceCoords, developed, pieceMap, pairAct, toCoxeterGroup_restrictBraidHom]
      exact M.dual_imagLift T _ _ _ r
  · obtain ⟨⟨g, q⟩, hg, hz⟩ := e
    refine Subtype.ext (congrArg₂ TubeCover.mk hg.choose_spec (Subtype.ext (Prod.ext ?_ ?_)))
    · funext r
      by_cases hr : r ∈ T <;> simp [pieceCoords, glueCoords, restrictPair, hr]
    · refine (M.eq_imagLift T (fun s => rfl) fun s => ?_).symm
      refine (DFunLike.congr_fun (congrArg M.dualTitsRepresentation
        ((M.toCoxeterGroup_restrictBraidHom T _).symm.trans
          (congrArg (BraidGroup.toCoxeterGroup M) hg.choose_spec))) q.1.2 |> congrFun) s |>.trans ?_
      rfl

end CoxeterMatrix
