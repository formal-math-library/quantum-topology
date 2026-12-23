/-
The sides of a collar: the first side with the collar below a height, the second above one.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerCritical
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SplittingGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The sides of a collar

The first side with the collar below a positive height is open and connected.  So is what is left
of the manifold when the first side and the collar up to a height are taken away, and the loops
of the surface at a greater height generate its fundamental group as soon as they generate that
of the second side.

## Main definitions

* `FarTopology.InstantonClosed.Casson.CollarLayers.below`, `CollarLayers.above`: the two sets.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.surjective_map_below`: the loops below.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_raise`: the second side pushed up.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_levelLoops`: the loops of a level.
-/

noncomputable section

open Set Filter Function InstantonFloer.Closed
open scoped Manifold ContDiff Topology unitInterval

namespace FarTopology.InstantonClosed.Casson.CollarLayers

open CategoryTheory in
/-- A map with a homotopy inverse on the right is onto on fundamental groups, by the naturality of
the transformation of the homotopy. -/
theorem surjective_map_of_rightHomotopyInverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] {ι : C(Y, X)} {r : C(X, Y)}
    (F : (ι.comp r).Homotopy (ContinuousMap.id X)) (y : Y) :
    Surjective (FundamentalGroup.map ι y) := fun b => by
  let Φ := FundamentalGroupoid.map ι
  let T : Φ.obj ⟨r (ι y)⟩ ⟶ ⟨ι y⟩ :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso F).app ⟨ι y⟩
  let Q : FundamentalGroupoid.mk y ⟶ ⟨r (ι y)⟩ :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y (r (ι y)))
  let U : Φ.obj ⟨y⟩ ⟶ ⟨ι y⟩ := Φ.map Q ≫ T
  let a : FundamentalGroupoid.mk (ι y) ⟶ ⟨ι y⟩ := CategoryTheory.inv U ≫ b ≫ U
  let c : FundamentalGroupoid.mk (r (ι y)) ⟶ ⟨r (ι y)⟩ := (FundamentalGroupoid.map r).map a
  have hid : (FundamentalGroupoid.map (ContinuousMap.id X)).map a = a :=
    Quotient.inductionOn a fun p => congrArg Quotient.mk'' (Path.map_id p)
  have hcomp : (FundamentalGroupoid.map (ι.comp r)).map a = Φ.map c :=
    Quotient.inductionOn (motive := fun a => (FundamentalGroupoid.map (ι.comp r)).map a =
      Φ.map ((FundamentalGroupoid.map r).map a)) a fun _ => rfl
  have nat : Φ.map c ≫ T = T ≫ a := by
    have h := (FundamentalGroupoidFunctor.homotopicMapsNatIso F).naturality a
    rw [hid, hcomp] at h
    exact h
  refine ⟨Q ≫ c ≫ CategoryTheory.inv Q, ?_⟩
  show Φ.map (Q ≫ c ≫ CategoryTheory.inv Q) = b
  have key : ∀ {A B : FundamentalGroupoid X} (q : A ⟶ B) (t : B ⟶ A) (b : A ⟶ A),
      q ≫ ((t ≫ (CategoryTheory.inv (q ≫ t) ≫ b ≫ q ≫ t)) ≫ CategoryTheory.inv t) ≫
        CategoryTheory.inv q = b := fun q t b => by simp
  rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, (IsIso.eq_comp_inv T).2 nat]
  exact key (Φ.map Q) T b

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g)

/-- The first side with the collar below the height `a`. -/
def below (a : ℝ) : Set M :=
  C.U ∪ C.heights (Iio a)

/-- The manifold less the first side and the collar up to the height `a`. -/
def above (a : ℝ) : Set M :=
  (C.U ∪ C.heights (Icc 0 a))ᶜ

/-- A point of the collar is below a height when its own is. -/
theorem collar_mem_below {a : ℝ} (ha : 0 < a) {p : C.surface} {h : ℝ} :
    C.collar (p, h) ∈ C.below a ↔ h < a := by
  refine ⟨fun hx => ?_, fun hh => Or.inr (C.collar_mem_heights.2 hh)⟩
  rcases hx with hx | hx
  · exact ((C.collar_mem_left p h).1 hx).trans_lt ha
  · exact mem_Iio.1 (C.collar_mem_heights.1 hx)

/-- A point of the collar is above a height when its own is. -/
theorem collar_mem_above {a : ℝ} (ha : 0 ≤ a) {p : C.surface} {h : ℝ} :
    C.collar (p, h) ∈ C.above a ↔ a < h := by
  constructor
  · intro hx
    by_contra hh
    rcases le_total h 0 with h0 | h0
    · exact hx (Or.inl ((C.collar_mem_left p h).2 h0))
    · exact hx (Or.inr (C.collar_mem_heights.2 ⟨h0, not_lt.1 hh⟩))
  · rintro hh (hx | hx)
    · linarith [(C.collar_mem_left p h).1 hx]
    · linarith [(C.collar_mem_heights.1 hx).2]

/-- What is above a height is in the second side. -/
theorem above_subset_right (a : ℝ) : C.above a ⊆ C.V := fun x hx =>
  (mem_union x C.U C.V).1 (C.splitting.union_eq_univ ▸ mem_univ x)
    |>.resolve_left fun h => hx (Or.inl h)

/-- The collar over an open set of heights is open. -/
theorem isOpen_heights {J : Set ℝ} (hJ : IsOpen J) : IsOpen (C.heights J) :=
  C.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (isOpen_univ.prod hJ)

/-- The collar over a connected set of heights is connected. -/
theorem isConnected_heights {J : Set ℝ} (hJ : IsConnected J) : IsConnected (C.heights J) :=
  (isConnected_univ.prod hJ).image _ C.isLocalDiffeomorph.contMDiff.continuous.continuousOn

/-- The set below a positive height is open. -/
theorem isOpen_below {a : ℝ} (ha : 0 < a) : IsOpen (C.below a) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  rcases hx with hx | hx
  · by_cases hr : x ∈ range C.collar
    · obtain ⟨⟨p, h⟩, rfl⟩ := hr
      exact mem_of_superset ((C.isOpen_heights isOpen_Iio).mem_nhds (C.collar_mem_heights.2
        (((C.collar_mem_left p h).1 hx).trans_lt ha))) subset_union_right
    · have hV : x ∉ C.V := fun hV => hr (image_subset_range _ _ (C.inter_subset ⟨hx, hV⟩))
      exact mem_of_superset (C.splitting.isClosed_right.isOpen_compl.mem_nhds hV) fun y hy =>
        Or.inl (((mem_union y C.U C.V).1 (C.splitting.union_eq_univ ▸ mem_univ y)).resolve_right hy)
  · exact mem_of_superset ((C.isOpen_heights isOpen_Iio).mem_nhds hx) subset_union_right

/-- The set below a positive height is connected. -/
theorem isConnected_below {a : ℝ} (ha : 0 < a) : IsConnected (C.below a) :=
  IsConnected.union ⟨C.collar (C.base, 0), (C.collar_mem_left _ _).2 le_rfl,
    C.collar_mem_heights.2 ha⟩ C.splitting.isPathConnected_left.isConnected
    (C.isConnected_heights isConnected_Iio)

variable [T2Space M]

/-- The set above a height is open. -/
theorem isOpen_above (a : ℝ) : IsOpen (C.above a) :=
  (C.splitting.isClosed_left.union ((isCompact_univ.prod isCompact_Icc).image
    C.isLocalDiffeomorph.contMDiff.continuous).isClosed).isOpen_compl

include C in
omit [T2Space M] in
/-- A manifold with a collar splitting is connected. -/
theorem preconnectedSpace : PreconnectedSpace M := by
  refine ⟨C.splitting.union_eq_univ ▸ IsPreconnected.union (C.collar (C.base, 0))
    ((C.collar_mem_left _ _).2 le_rfl) ((C.collar_mem_right _ _).2 le_rfl) ?_ ?_⟩
  · exact C.splitting.isPathConnected_left.isConnected.isPreconnected
  · exact C.splitting.symm.isPathConnected_left.isConnected.isPreconnected

open scoped Classical in
/-- The collar below a height pushed into the first side, by the amount `1 - t`. -/
private def lower (a : ℝ) (q : ℝ × M) : M :=
  if q.2 ∈ C.heights (Icc 0 a) then
    C.collar ((Function.invFun C.collar q.2).1, q.1 * (Function.invFun C.collar q.2).2)
  else q.2

omit [T2Space M] in
private theorem lower_collar {a t h : ℝ} {p : C.surface} (hh : h ∈ Icc 0 a) :
    C.lower a (t, C.collar (p, h)) = C.collar (p, t * h) := by
  classical
  rw [lower, if_pos (C.collar_mem_heights.2 hh)]
  dsimp only
  rw [Function.leftInverse_invFun C.injective (p, h)]

omit [T2Space M] in
private theorem lower_of_mem_left {a t : ℝ} {x : M} (hx : x ∈ C.U) : C.lower a (t, x) = x := by
  classical
  by_cases h : x ∈ C.heights (Icc 0 a)
  · obtain ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩ := h
    obtain rfl : h = 0 := le_antisymm ((C.collar_mem_left p h).1 hx) hh.1
    rw [C.lower_collar hh, mul_zero]
  · exact if_neg h

omit [T2Space M] in
private theorem below_subset_cover {a : ℝ} {x : M} (hx : x ∈ C.below a) :
    x ∈ C.U ∪ C.heights (Icc 0 a) := by
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩ := hx
    rcases le_total h 0 with h0 | h0
    · exact Or.inl ((C.collar_mem_left p h).2 h0)
    · exact Or.inr (C.collar_mem_heights.2 ⟨h0, (mem_Iio.1 hh).le⟩)

/-- The loops of the first side generate what is below a positive height. -/
theorem surjective_map_below {a : ℝ} (x : ↥C.U) :
    Surjective (FundamentalGroup.map (⟨Set.inclusion subset_union_left,
      continuous_inclusion subset_union_left⟩ : C(↥C.U, ↥(C.below a))) x) := by
  have : PathConnectedSpace ↥C.U :=
    isPathConnected_iff_pathConnectedSpace.1 C.splitting.isPathConnected_left
  have : Nonempty (C.surface × ℝ) := ⟨(C.base, 0)⟩
  set K := C.heights (Icc 0 a)
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image
    C.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hinv : ContinuousOn (Function.invFun C.collar) (range C.collar) := by
    rintro y ⟨z, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← (C.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      C.injective).continuousAt_iff]
    simp only [Function.comp_def, Function.leftInverse_invFun C.injective _]
    exact continuousAt_id
  have hc : ContinuousOn (C.lower a) (univ ×ˢ C.below a) := by
    classical
    refine ContinuousOn.mono (s := univ ×ˢ C.U ∪ univ ×ˢ K) ?_ fun q hq =>
      (C.below_subset_cover hq.2).imp (fun h => ⟨trivial, h⟩) fun h => ⟨trivial, h⟩
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod C.splitting.isClosed_left) (isClosed_univ.prod hK)
    · exact continuousOn_snd.congr fun q hq => C.lower_of_mem_left hq.2
    · have hfst : ContinuousOn (fun q : ℝ × M => Function.invFun C.collar q.2) (univ ×ˢ K) :=
        hinv.comp continuousOn_snd fun q hq => image_subset_range _ _ hq.2
      exact (C.isLocalDiffeomorph.contMDiff.continuous.comp_continuousOn
        (hfst.fst.prodMk (continuousOn_fst.mul hfst.snd))).congr fun q hq => if_pos hq.2
  have hmem : ∀ (t : I) (y : ↥(C.below a)), C.lower a ((t : ℝ), (y : M)) ∈ C.below a ∧
      C.lower a (0, (y : M)) ∈ C.U := fun t y => by
    rcases y.2 with hy | hy
    · exact ⟨by rw [C.lower_of_mem_left hy]; exact y.2, by rwa [C.lower_of_mem_left hy]⟩
    · obtain ⟨⟨p, h⟩, ⟨-, hh⟩, he⟩ := hy
      rw [← he]
      rcases le_total h 0 with h0 | h0
      · have hl := (C.collar_mem_left p h).2 h0
        exact ⟨by rw [C.lower_of_mem_left hl]; exact Or.inl hl, by rwa [C.lower_of_mem_left hl]⟩
      · have hh' : h < a := hh
        rw [C.lower_collar ⟨h0, hh'.le⟩, C.lower_collar ⟨h0, hh'.le⟩]
        exact ⟨Or.inr (C.collar_mem_heights.2 (mem_Iio.2
          (lt_of_le_of_lt (mul_le_of_le_one_left h0 t.2.2) hh'))),
            (C.collar_mem_left _ _).2 (by simp)⟩
  let r : C(↥(C.below a), ↥C.U) :=
    ⟨fun y => ⟨C.lower a (0, y), (hmem 0 y).2⟩,
      (hc.comp_continuous (by fun_prop) fun y : ↥(C.below a) => ⟨trivial, y.2⟩).subtype_mk _⟩
  exact surjective_map_of_rightHomotopyInverse (r := r)
    { toFun := fun q => ⟨C.lower a (q.1, q.2), (hmem q.1 q.2).1⟩
      continuous_toFun := (hc.comp_continuous (by fun_prop)
        fun q : I × ↥(C.below a) => ⟨trivial, q.2.2⟩).subtype_mk _
      map_zero_left := fun y => rfl
      map_one_left := fun y => Subtype.ext <| by
        show C.lower a (((1 : I) : ℝ), (y : M)) = y
        rcases C.below_subset_cover y.2 with hy | ⟨⟨p, h⟩, ⟨-, hh⟩, he⟩
        · exact C.lower_of_mem_left hy
        · rw [← he, C.lower_collar hh]
          simp } x

open scoped Classical in
/-- The second side pushed up to the height `b`, by the amount `1 - t`. -/
private def raise (b : ℝ) (q : ℝ × M) : M :=
  if q.2 ∈ C.heights (Icc 0 b) then
    C.collar ((Function.invFun C.collar q.2).1,
      (1 - q.1) * b + q.1 * (Function.invFun C.collar q.2).2)
  else q.2

omit [T2Space M] in
private theorem raise_collar {b t h : ℝ} {p : C.surface} (hh : h ∈ Icc 0 b) :
    C.raise b (t, C.collar (p, h)) = C.collar (p, (1 - t) * b + t * h) := by
  classical
  rw [raise, if_pos (C.collar_mem_heights.2 hh)]
  dsimp only
  rw [Function.leftInverse_invFun C.injective (p, h)]

omit [T2Space M] in
private theorem raise_of_notMem {b t : ℝ} {x : M} (hx : x ∉ C.heights (Ico 0 b)) :
    C.raise b (t, x) = x := by
  classical
  by_cases h : x ∈ C.heights (Icc 0 b)
  · obtain ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩ := h
    obtain rfl : h = b := by
      by_contra hne
      exact hx (C.collar_mem_heights.2 ⟨hh.1, lt_of_le_of_ne hh.2 hne⟩)
    rw [C.raise_collar hh, ← add_mul, sub_add_cancel, one_mul]
  · exact if_neg h

private theorem continuousOn_raise (b : ℝ) :
    ContinuousOn (C.raise b) (univ ×ˢ C.V) := by
  classical
  set K := C.heights (Icc 0 b)
  set L := C.V ∩ (C.heights (Iio b))ᶜ
  have hcover : univ ×ˢ C.V ⊆ univ ×ˢ K ∪ (univ : Set ℝ) ×ˢ L := by
    rintro ⟨t, x⟩ ⟨-, hx⟩
    by_cases h : x ∈ C.heights (Iio b)
    · obtain ⟨⟨p, h'⟩, ⟨-, hh⟩, rfl⟩ := h
      exact Or.inl ⟨trivial, C.collar_mem_heights.2
        ⟨(C.collar_mem_right p h').1 hx, (mem_Iio.1 hh).le⟩⟩
    · exact Or.inr ⟨trivial, hx, h⟩
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image
    C.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hL : IsClosed L :=
    C.splitting.isClosed_right.inter (C.isOpen_heights isOpen_Iio).isClosed_compl
  refine ContinuousOn.mono ?_ hcover
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hK) (isClosed_univ.prod hL)
  · have hinv : ContinuousOn (Function.invFun C.collar) (range C.collar) := by
      rintro x ⟨z, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      rw [← (C.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
        C.injective).continuousAt_iff]
      simp only [Function.comp_def, Function.leftInverse_invFun C.injective _]
      exact continuousAt_id
    have hfst : ContinuousOn (fun q : ℝ × M => Function.invFun C.collar q.2) (univ ×ˢ K) :=
      hinv.comp continuousOn_snd fun q hq => image_subset_range _ _ hq.2
    have hc : ContinuousOn (fun q : ℝ × M => C.collar ((Function.invFun C.collar q.2).1,
        (1 - q.1) * b + q.1 * (Function.invFun C.collar q.2).2)) (univ ×ˢ K) :=
      C.isLocalDiffeomorph.contMDiff.continuous.comp_continuousOn
        (hfst.fst.prodMk (((continuousOn_const.sub continuousOn_fst).mul continuousOn_const).add
          (continuousOn_fst.mul hfst.snd)))
    exact hc.congr fun q hq => if_pos hq.2
  · exact continuousOn_snd.congr fun q hq => C.raise_of_notMem fun h =>
      hq.2.2 (image_mono (prod_mono subset_rfl Ico_subset_Iio_self) h)

omit [T2Space M] in
private theorem raise_mem {a b t : ℝ} {x : M} (ha : 0 ≤ a) (hab : a < b)
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ C.V) (h : t = 0 ∨ x ∈ C.above a) :
    C.raise b (t, x) ∈ C.above a := by
  by_cases hm : x ∈ C.heights (Icc 0 b)
  · obtain ⟨⟨p, h'⟩, ⟨-, hh⟩, rfl⟩ := hm
    rw [C.raise_collar hh, C.collar_mem_above ha]
    rcases h with rfl | h
    · simpa using hab
    · have h1 := (C.collar_mem_above ha).1 h
      have h2 : 0 ≤ (1 - t) * (b - h') := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hh.2)
      dsimp only
      linarith
  · rw [C.raise_of_notMem fun h' => hm (image_mono (prod_mono subset_rfl Ico_subset_Icc_self) h')]
    rintro (hU | hU)
    · exact hm (image_mono (prod_mono subset_rfl fun r hr => by
        obtain rfl : r = 0 := hr
        exact ⟨le_rfl, ha.trans hab.le⟩) (C.inter_subset ⟨hU, hx⟩))
    · exact hm (image_mono (prod_mono subset_rfl (Icc_subset_Icc_right hab.le)) hU)

/-- The set above a height is connected. -/
theorem isConnected_above {a : ℝ} (ha : 0 ≤ a) : IsConnected (C.above a) := by
  have hab : a < a + 1 := lt_add_one a
  set R := (fun x => C.raise (a + 1) ((0 : ℝ), x)) '' C.V
  have hR : IsConnected R :=
    C.splitting.symm.isPathConnected_left.isConnected.image _
      ((C.continuousOn_raise (a + 1)).comp (by fun_prop) fun x hx => ⟨trivial, hx⟩)
  have hbase : C.collar (C.base, a + 1) ∈ R :=
    ⟨C.collar (C.base, a + 1), (C.collar_mem_right _ _).2 (by linarith),
      (C.raise_collar ⟨by linarith, le_rfl⟩).trans (by simp)⟩
  suffices C.above a = R ∪ C.heights (Ioi a) by
    rw [this]
    exact IsConnected.union ⟨_, hbase, C.collar_mem_heights.2 hab⟩ hR
      (C.isConnected_heights isConnected_Ioi)
  refine subset_antisymm (fun x hx => ?_) (union_subset ?_ ?_)
  · by_cases h : x ∈ C.heights (Ioi a)
    · exact Or.inr h
    · refine Or.inl ⟨x, C.above_subset_right a hx, C.raise_of_notMem fun hm => h ?_⟩
      obtain ⟨⟨p, h'⟩, -, rfl⟩ := hm
      exact C.collar_mem_heights.2 ((C.collar_mem_above ha).1 hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact C.raise_mem ha hab ⟨le_rfl, zero_le_one⟩ hx (Or.inl rfl)
  · rintro _ ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩
    exact (C.collar_mem_above ha).2 hh

/-- The inclusion of the surface in the second side. -/
def rightInclusion : C(C.surface, ↥C.V) :=
  (⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩ :
    C(↥(C.U ∩ C.V), ↥C.V)).comp C.inclusion

omit [T2Space M] in
/-- The loops of the surface generate the group of the second side when the words of its
generators do. -/
theorem surjective_map_rightInclusion (hV : Subgroup.closure (range C.rightWord) = ⊤) :
    Surjective (FundamentalGroup.map C.rightInclusion C.base) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  intro z _
  have hz : C.freeRight.symm z ∈ Subgroup.closure (range C.rightWord) := hV ▸ Subgroup.mem_top _
  have key : ∀ w ∈ Subgroup.closure (range C.rightWord),
      C.freeRight w ∈ (FundamentalGroup.map C.rightInclusion C.base).range := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      exact ⟨C.generators j, (C.freeRight.apply_symm_apply _).symm⟩
    | one => rw [map_one]; exact one_mem _
    | mul u w _ _ hu hw => rw [map_mul]; exact mul_mem hu hw
    | inv u _ hu => rw [map_inv]; exact inv_mem hu
  exact C.freeRight.apply_symm_apply z ▸ key _ hz

/-- **Pushing the second side up**: a map to what is above a height which takes the surface to
a greater height and is inverse up to homotopy to the inclusion. -/
theorem exists_raise {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ r : C(↥C.V, ↥(C.above a)), (∀ p, (r (C.rightInclusion p) : M) = C.collar (p, b)) ∧
      (r.comp ⟨Set.inclusion (C.above_subset_right a), continuous_inclusion _⟩).Homotopic
        (ContinuousMap.id ↥(C.above a)) := by
  have hc := C.continuousOn_raise b
  let r : C(↥C.V, ↥(C.above a)) :=
    ⟨fun x => ⟨C.raise b (0, x), C.raise_mem ha hab ⟨le_rfl, zero_le_one⟩ x.2 (Or.inl rfl)⟩,
      (hc.comp_continuous (by fun_prop) fun x : ↥C.V => ⟨trivial, x.2⟩).subtype_mk _⟩
  refine ⟨r, fun p => ?_, ⟨
    { toFun := fun q => ⟨C.raise b (q.1, q.2),
        C.raise_mem ha hab q.1.2 (C.above_subset_right a q.2.2) (Or.inr q.2.2)⟩
      continuous_toFun := (hc.comp_continuous (by fun_prop)
        fun q : I × ↥(C.above a) => ⟨trivial, C.above_subset_right a q.2.2⟩).subtype_mk _
      map_zero_left := fun x => rfl
      map_one_left := fun x => Subtype.ext <| by
        show C.raise b (((1 : I) : ℝ), (x : M)) = x
        by_cases hm : (x : M) ∈ C.heights (Icc 0 b)
        · obtain ⟨⟨p, h⟩, ⟨-, hh⟩, he⟩ := hm
          rw [← he, C.raise_collar hh]
          simp
        · exact C.raise_of_notMem fun h' =>
            hm (image_mono (prod_mono subset_rfl Ico_subset_Icc_self) h') }⟩⟩
  show C.raise b (0, (C.inclusion p : M)) = _
  rw [C.coe_inclusion, C.raise_collar ⟨le_rfl, ha.trans hab.le⟩]
  simp

/-- **The loops of a level above a height generate** what is above it, when those of the surface
generate the second side. -/
theorem exists_levelLoops {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hV : Subgroup.closure (range C.rightWord) = ⊤) :
    ∃ l : C(C.surface, ↥(C.above a)), (∀ p, (l p : M) = C.collar (p, b)) ∧
      Surjective (FundamentalGroup.map l C.base) := by
  have : PathConnectedSpace ↥C.V :=
    isPathConnected_iff_pathConnectedSpace.1 C.splitting.symm.isPathConnected_left
  obtain ⟨r, hr, ⟨F⟩⟩ := C.exists_raise ha hab
  refine ⟨r.comp C.rightInclusion, hr, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := surjective_map_of_rightHomotopyInverse F _ z
  obtain ⟨v, rfl⟩ := C.surjective_map_rightInclusion hV w
  exact ⟨v, by induction v using Quotient.inductionOn with | _ q => rfl⟩

end FarTopology.InstantonClosed.Casson.CollarLayers

end
