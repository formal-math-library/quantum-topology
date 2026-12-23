/-
Maximal cut systems of smooth curves as vertices of the complex of cut systems.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.SingleCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OddFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.TransverseIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.MeetsOnce
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Surface.CutSystem.MoveGraph
import Canon.Surface.CutSystem.Action.Proofs.Smoothing

/-!
# Smooth vertices of the complex of cut systems

A maximal system of smooth curves has a cut system, the set of its classes.  Two systems with one
cut system differ by an isotopy step, and every edge is the image of a simple step.

## Main results

* `Canon.CutVertex.toCutSystem`: the cut system of a vertex.
* `Canon.CutVertex.isIsotopyStep_of_toCutSystem_eq`: one cut system, one vertex up to isotopy.
* `Canon.CutVertex.exists_toCutSystem_eq`: every cut system has a vertex.
* `Canon.CutVertex.exists_isSimpleStep_of_adj`: every edge has a simple step.
-/

noncomputable section

open Set Function Surface
open scoped Manifold ContDiff Topology

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

/-- The complement of the curves in the places other than one. -/
def off (x : CutVertex n F) (i : Fin n) : Set F := (⋃ k ∈ {k | k ≠ i}, (x.curve k).range)ᶜ

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A point is in the complement when it is on none of the other curves. -/
theorem mem_off {x : CutVertex n F} {i : Fin n} {z : F} :
    z ∈ x.off i ↔ ∀ k, k ≠ i → z ∉ (x.curve k).range := by
  simp [off]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The complement of the other curves is open. -/
theorem isOpen_off (x : CutVertex n F) (i : Fin n) : IsOpen (x.off i) :=
  ((Set.toFinite _).isClosed_biUnion fun k _ => (x.curve k).isCompact_range.isClosed).isOpen_compl

omit [T2Space F] in
/-- The complement of the other curves is connected. -/
theorem isPreconnected_off (x : CutVertex n F) (i : Fin n) : IsPreconnected (x.off i) :=
  x.isCutSystem.isPreconnected_compl _

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve lies in the complement of the others. -/
theorem range_subset_off (x : CutVertex n F) (i : Fin n) : (x.curve i).range ⊆ x.off i :=
  subset_compl_iff_disjoint_right.2 <|
    disjoint_iUnion₂_right.2 fun _ hk => x.isCutSystem.1 (Ne.symm hk)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve does not separate the complement of the others. -/
theorem isPreconnected_off_diff (x : CutVertex n F) (i : Fin n) :
    IsPreconnected (x.off i \ (x.curve i).range) := by
  convert x.isCutSystem.2.isPreconnected using 1
  ext z
  simp only [mem_sdiff, mem_off, mem_compl_iff, mem_iUnion, not_exists]
  exact ⟨fun h k => by
    rcases eq_or_ne k i with rfl | hk
    exacts [h.2, h.1 k hk], fun h => ⟨fun k _ => h k, h i⟩⟩

omit [T2Space F] in
/-- A curve of a vertex does not separate. -/
theorem isPreconnected_compl_curve (x : CutVertex n F) (i : Fin n) :
    IsPreconnected (x.curve i).rangeᶜ := by
  simpa using x.isCutSystem.isPreconnected_compl {i}

/-- A curve in the complement of the other places, not separating it, takes the place. -/
theorem exists_replace (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) (i : Fin n)
    {d : SimpleClosedCurve (𝓡 2) F} (hd : d.range ⊆ x.off i)
    (hnd : IsPreconnected (x.off i \ d.range)) :
    ∃ z : CutVertex n F, z.curve i = d ∧ ∀ k, k ≠ i → z.curve k = x.curve k := by
  let e : Fin 1 ≃ {j : Fin n // j ∉ {j | j ≠ i}} :=
    { toFun := fun _ => ⟨i, fun h => h rfl⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun j => Subtype.ext (not_not.1 j.2).symm }
  obtain ⟨z, hzs, hze⟩ := exists_eq_of_isSystemIn o x {j | j ≠ i} e (w := fun _ => d)
    ⟨fun _ => hd, fun l l' h => absurd (Subsingleton.elim l l') h, by
      rw [iUnion_const]; exact hnd⟩
  exact ⟨z, hze 0, hzs⟩

variable [CompactSpace F] [ConnectedSpace F]

/-- The curves of a vertex are pairwise not isotopic. -/
theorem injective_curveClass (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) :
    Injective fun i => (x.curve i).curveClass := by
  intro i j hij
  by_contra hne
  obtain ⟨d, hd, hid, hid1⟩ :=
    exists_dual o (x.isOpen_off i) (x.range_subset_off i) (x.isPreconnected_off_diff i)
  have h1 := intersection_curveClass_eq_one o hid hid1 (x.isPreconnected_compl_curve i)
  have h0 : (x.curve j).curveClass.intersection d.curveClass = 0 :=
    intersection_curveClass_eq_zero <| disjoint_left.2 fun z hz hzd =>
      mem_off.1 (hd hzd) j (Ne.symm hne) hz
  rw [show (x.curve i).curveClass = (x.curve j).curveClass from hij, h0] at h1
  exact zero_ne_one h1

/-- A surface with a vertex has the genus counted by the curves of the vertex. -/
theorem isOfType_of_cutVertex (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) :
    Surface.IsOfType F n 0 0 := by
  obtain ⟨e, -⟩ := exists_diffeomorph_standardSurface (S := { carrier := F, orientation := o }) x
  obtain ⟨d⟩ := nonempty_homeomorph_closedModel_standard n
  exact isOfType_of_homeomorph_standard (e.toHomeomorph.trans d)

/-- The cut system of a vertex: the classes of its curves. -/
def toCutSystem (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) : CutSystem F n where
  curves := Set.range fun i => (x.curve i).curveClass
  isOfType := x.isOfType_of_cutVertex o
  ncard_curves := by
    rw [← Set.image_univ, ncard_image_of_injective _ (x.injective_curveClass o), ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  exists_curves := ⟨fun i => (x.curve i).range, fun i => (x.curve i).isSimpleClosedCurve_range,
    x.isCutSystem.1, x.isCutSystem.2, rfl⟩

/-- The classes in the places other than one. -/
def classesOff (x : CutVertex n F) (i : Fin n) : Set (CurveClass F) :=
  (fun k => (x.curve k).curveClass) '' {k | k ≠ i}

omit [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- The cut system is one class with the others. -/
theorem range_curveClass (x : CutVertex n F) (i : Fin n) :
    (Set.range fun k => (x.curve k).curveClass) =
      insert (x.curve i).curveClass (x.classesOff i) := by
  ext c
  simp only [classesOff, mem_range, mem_insert_iff, mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ?_⟩
  · rcases eq_or_ne k i with rfl | hne
    exacts [.inl hk.symm, .inr ⟨k, hne, hk⟩]
  · rcases h with rfl | ⟨k, -, hk⟩
    exacts [⟨i, rfl⟩, ⟨k, hk⟩]

omit [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- Curves with the same points in the other places give the same classes there. -/
theorem classesOff_congr {x y : CutVertex n F} {i : Fin n}
    (h : ∀ k, k ≠ i → (x.curve k).range = (y.curve k).range) :
    x.classesOff i = y.classesOff i :=
  image_congr fun k hk => SimpleClosedCurve.curveClass_eq_of_range_eq (h k hk)

/-- The class in one place is none of the others. -/
theorem notMem_classesOff (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) (i : Fin n) :
    (x.curve i).curveClass ∉ x.classesOff i :=
  fun ⟨_, hk, e⟩ => hk (x.injective_curveClass o e)

/-- There is one class fewer in the other places. -/
theorem ncard_classesOff (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) (i : Fin n) :
    (x.classesOff i).ncard + 1 = n := by
  have h : (x.toCutSystem o).curves = insert (x.curve i).curveClass (x.classesOff i) :=
    x.range_curveClass i
  rw [← ncard_insert_of_notMem (x.notMem_classesOff o i) ((Set.toFinite _).image _), ← h,
    (x.toCutSystem o).ncard_curves]

/-- An isotopy step keeps the cut system. -/
theorem toCutSystem_eq_of_isIsotopyStep (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F}
    (h : x.IsIsotopyStep y) :
    x.toCutSystem o = y.toCutSystem o := by
  obtain ⟨f, σ, hf, hσ⟩ := h
  refine CutSystem.ext ?_
  show (Set.range fun i => (x.curve i).curveClass) = Set.range fun i => (y.curve i).curveClass
  rw [show (fun i => (x.curve i).curveClass) = (fun i => (y.curve i).curveClass) ∘ σ from
    funext fun i => SimpleClosedCurve.curveClass_eq_of_image hf (hσ i),
    σ.surjective.range_comp (fun i => (y.curve i).curveClass)]

/-- Vertices of one cut system differ by an isotopy step. -/
theorem isIsotopyStep_of_toCutSystem_eq (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F}
    (h : x.toCutSystem o = y.toCutSystem o) : x.IsIsotopyStep y := by
  have hc : (Set.range fun i => (x.curve i).curveClass) =
      Set.range fun i => (y.curve i).curveClass := congrArg CutSystem.curves h
  choose σ hσ using fun i => hc.subset ⟨i, rfl⟩
  have hinj : Injective σ := fun i j hij => x.injective_curveClass o <|
    (hσ i).symm.trans ((congrArg (fun k => (y.curve k).curveClass) hij).trans (hσ j))
  set τ : Equiv.Perm (Fin n) := Equiv.ofBijective σ hinj.bijective_of_finite
  obtain ⟨f, hf, him⟩ := exists_isCompactlyIsotopicToId_forall_image_eq o (x := x.curve)
    (y := fun i => y.curve (σ i)) x.isCutSystem.1 x.isPreconnected_compl_curve
    (fun i j hij => y.isCutSystem.1 fun h => hij (hinj h))
    (fun i j hij => hinj (y.injective_curveClass o hij)) fun i => (hσ i).symm
  exact ⟨f, τ, hf, him⟩

/-- A simple step changes one class for one of intersection number one with it. -/
theorem adj_of_isSimpleStepAt (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F} {i : Fin n}
    (h : IsSimpleStepAt i x y) :
    (CutSystem.moveGraph F n).Adj (x.toCutSystem o) (y.toCutSystem o) := by
  have h1 := intersection_curveClass_eq_one o h.1.1 h.1.2 (x.isPreconnected_compl_curve i)
  refine ⟨x.classesOff i, (x.curve i).curveClass, (y.curve i).curveClass, x.notMem_classesOff o i,
    classesOff_congr h.2 ▸ y.notMem_classesOff o i, fun e => ?_, x.range_curveClass i,
    (y.range_curveClass i).trans (by rw [classesOff_congr h.2]), h1⟩
  obtain ⟨e', he', hcore, -⟩ := exists_annularBand_subset o isOpen_univ
    (subset_univ (x.curve i).range)
  have h0 : (x.curve i).curveClass.intersection (x.curve i).curveClass = 0 := by
    obtain ⟨f, hf, hmove⟩ := exists_isIsotopicToIdIn_parallel o isOpen_univ he' (subset_univ _) 0 1
    have : (x.curve i).curveClass = (he'.parallel 1).curveClass :=
      SimpleClosedCurve.curveClass_eq_of_image hf.isCompactlyIsotopicToId (by
        rw [← hcore, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
        exact congrArg Set.range (funext hmove))
    conv_lhs => arg 2; rw [this]
    exact intersection_curveClass_eq_zero (hcore ▸ he'.disjoint_parallel zero_ne_one)
  rw [← e, h0] at h1
  exact zero_ne_one h1

/-- If there is a vertex at all, every cut system has one. -/
theorem exists_toCutSystem_eq (o : ManifoldOrientation (𝓡 2) F) (x₀ : CutVertex n F)
    (s : CutSystem F n) : ∃ x : CutVertex n F, x.toCutSystem o = s := by
  obtain ⟨c, hci, hc, hs⟩ := s.exists_smooth
  obtain ⟨x, rfl⟩ := exists_curve_eq o x₀ hc
  exact ⟨x, CutSystem.ext hs.symm⟩

/-- Every edge is the image of a simple step. -/
theorem exists_isSimpleStep_of_adj (o : ManifoldOrientation (𝓡 2) F) (x₀ : CutVertex n F)
    {s t : CutSystem F n} (h : (CutSystem.moveGraph F n).Adj s t) :
    ∃ x y : CutVertex n F, x.IsSimpleStep y ∧ x.toCutSystem o = s ∧ y.toCutSystem o = t := by
  classical
  obtain ⟨A, ca, cb, haA, hbA, -, hs, ht, h1⟩ := h
  obtain ⟨x, rfl⟩ := exists_toCutSystem_eq o x₀ s
  obtain ⟨y, rfl⟩ := exists_toCutSystem_eq o x₀ t
  have hs' : (Set.range fun k => (x.curve k).curveClass) = insert ca A := hs
  have ht' : (Set.range fun k => (y.curve k).curveClass) = insert cb A := ht
  obtain ⟨i, hi⟩ := hs'.symm.subset (mem_insert ca A)
  obtain ⟨j, hj⟩ := ht'.symm.subset (mem_insert cb A)
  replace hi : (x.curve i).curveClass = ca := hi
  replace hj : (y.curve j).curveClass = cb := hj
  have hA : x.classesOff i = A := by
    refine subset_antisymm (fun c hc => ((hs'.subset ?_).resolve_left fun e => ?_)) fun c hc => ?_
    · exact image_subset_range _ _ hc
    · exact x.notMem_classesOff o i (hi ▸ e ▸ hc)
    · have := (x.range_curveClass i).subset (hs'.symm.subset (mem_insert_of_mem _ hc))
      exact this.resolve_left fun e => haA (hi ▸ e ▸ hc)
  -- move the common curves of the second onto those of the first
  let e : Fin (Fintype.card {k // k ≠ i}) ≃ {k // k ≠ i} := (Fintype.equivFin _).symm
  have hl : ∀ k, ∃ l, l ≠ j ∧ (y.curve l).curveClass = (x.curve (e k)).curveClass := fun k => by
    have hk : (x.curve (e k)).curveClass ∈ A := hA.subset ⟨_, (e k).2, rfl⟩
    obtain ⟨l, hl⟩ := ht'.symm.subset (mem_insert_of_mem _ hk)
    exact ⟨l, fun e' => hbA (by rwa [← hj, ← e', show (y.curve l).curveClass = _ from hl]), hl⟩
  choose l hlj hl using hl
  have hlinj : Injective l := fun k k' hk =>
    e.injective <| Subtype.ext <| x.injective_curveClass o <|
      (hl k).symm.trans ((congrArg (fun m => (y.curve m).curveClass) hk).trans (hl k'))
  obtain ⟨f, hf, him⟩ := exists_isCompactlyIsotopicToId_forall_image_eq o
    (x := fun k => y.curve (l k)) (y := fun k => x.curve (e k))
    (fun k k' hk => y.isCutSystem.1 fun h => hk (hlinj h))
    (fun k => y.isPreconnected_compl_curve _)
    (fun k k' hk => x.isCutSystem.1 fun h => hk (e.injective (Subtype.ext h)))
    (fun k k' hk => e.injective (Subtype.ext (x.injective_curveClass o hk))) hl
  have hT : IsTwistGenerated (𝓡 2) f := .of_isotopy hf
  obtain ⟨b₀, hb₀, -⟩ := (y.curve j).exists_map hT
  have hb₀r : b₀.range = f '' (y.curve j).range := by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hb₀, range_comp]
  have hb₀U : b₀.range ⊆ x.off i := fun z hz => mem_off.2 fun k hk hzk => by
    obtain ⟨m, hm⟩ := e.surjective ⟨k, hk⟩
    rw [hb₀r] at hz
    rw [show k = (e m : Fin n) by rw [hm], ← him m] at hzk
    exact disjoint_left.1 ((disjoint_image_iff hT.bijective.1).2
      (y.isCutSystem.1 (hlj m).symm)) hz hzk
  have hb₀c : b₀.curveClass = cb :=
    (SimpleClosedCurve.curveClass_eq_of_image hf hb₀r.symm).symm.trans hj
  -- make it transverse, then reach one crossing
  obtain ⟨φ, hφ, htr⟩ := exists_isIsotopicToIdIn_isTransverse o (fun _ : Unit => x.curve i)
    (fun _ : Fin 1 => b₀) (fun a b hab => absurd (Subsingleton.elim a b) hab) (x.isOpen_off i)
    fun _ => hb₀U
  set b₁ := b₀.mapDiffeomorph φ
  have hb₁U : b₁.range ⊆ x.off i := by
    rw [SimpleClosedCurve.range_mapDiffeomorph]
    exact (image_mono hb₀U).trans hφ.mapsTo.image_subset
  have hb₁c : b₁.curveClass = cb := (SimpleClosedCurve.curveClass_eq_of_image
    hφ.isCompactlyIsotopicToId (SimpleClosedCurve.range_mapDiffeomorph _ _).symm).symm.trans hb₀c
  obtain ⟨a, haU, hac, -, hat, hle⟩ := exists_curveClass_eq_ncard_le o (x.isOpen_off i) hb₁U
    (x.curve i) (x.range_subset_off i) (htr () 0) (x.isPreconnected_compl_curve i)
  rw [hb₁c, hi, h1] at hle
  have hone : (a.range ∩ b₁.range).ncard = 1 := by
    refine le_antisymm (by exact_mod_cast hle) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    have := intersection_curveClass_eq_zero
      (disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (finite_inter_range o hat)).1 h0))
    rw [hac, hb₁c, hi, h1] at this
    exact one_ne_zero this
  obtain ⟨x', hx'i, hx'o⟩ := exists_replace o x i haU
    (isPreconnected_diff_of_odd o (x.isOpen_off i) (x.isPreconnected_off i) haU hb₁U hat
      (by rw [hone]; exact odd_one))
  obtain ⟨y', hy'i, hy'o⟩ := exists_replace o x i hb₁U
    (isPreconnected_diff_of_odd o (x.isOpen_off i) (x.isPreconnected_off i) hb₁U haU hat.symm
      (by rw [inter_comm, hone]; exact odd_one))
  refine ⟨x', y', ⟨i, ?_, fun k hk => by rw [hx'o k hk, hy'o k hk]⟩, CutSystem.ext ?_,
    CutSystem.ext ?_⟩
  · rw [hx'i, hy'i]
    exact ⟨hat, hone⟩
  · show (Set.range fun k => (x'.curve k).curveClass) = Set.range fun k => (x.curve k).curveClass
    have hoff : x'.classesOff i = x.classesOff i := classesOff_congr fun k hk => by rw [hx'o k hk]
    rw [x'.range_curveClass i, x.range_curveClass i, hx'i, hac, hoff]
  · show (Set.range fun k => (y'.curve k).curveClass) = Set.range fun k => (y.curve k).curveClass
    have hoff : y'.classesOff i = x.classesOff i := classesOff_congr fun k hk => by rw [hy'o k hk]
    rw [y'.range_curveClass i, hy'i, hb₁c, hoff, hA, ht']

end Canon.CutVertex
