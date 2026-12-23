/-
A smooth disoriented surface beside a local picture.
-/
import Canon.ClarkMorrisonWalker.Insertion
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.HasType
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Surface
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Topology.SumPartComponents

/-!
# A surface beside a local picture

A local picture is a smooth disoriented surface from the curves `C` on the boundary of a ball to
nothing.  Set beside a surface from `S` to `T`, it gives a surface from `S` and `C` together to `T`,
their disjoint union.

## Main definition

* `ClarkMorrisonWalker.SmoothCobordism.beside`: the disjoint union.

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.HasType.beside`: beside a product the type of a picture of
  type `P` is `P.insertPicture T`.
-/

open Set Function Topology Manifold Sum Filter Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T C : DisorientedSmoothing} (M : SmoothCobordism S T)
  (Q : SmoothCobordism C DisorientedSmoothing.empty)

/-! ### The disorientation -/

/-- The seams of the disjoint union. -/
abbrev besideSeam : Set (M.carrier ⊕ Q.carrier) := inl '' M.seam ∪ inr '' Q.seam

theorem inl_mem_besideSeam (x : M.carrier) :
    (inl x : M.carrier ⊕ Q.carrier) ∈ M.besideSeam Q ↔ x ∈ M.seam := by simp [besideSeam]

theorem inr_mem_besideSeam (x : Q.carrier) :
    (inr x : M.carrier ⊕ Q.carrier) ∈ M.besideSeam Q ↔ x ∈ Q.seam := by simp [besideSeam]

open scoped Classical in
/-- The orientations of the disjoint union, with a default on the seams. -/
def besideOrient : M.carrier ⊕ Q.carrier → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  Sum.elim
    (fun x => if h : x ∉ M.seam then M.disorientation.orient x h else (finBasis ℝ _).orientation)
    fun x => if h : x ∉ Q.seam then Q.disorientation.orient x h else (finBasis ℝ _).orientation

/-- The fringes of the disjoint union. -/
def besideFringe : M.carrier ⊕ Q.carrier → Set (EuclideanSpace ℝ (Fin 2)) :=
  Sum.elim (fun x => {v | ∃ h : x ∈ M.seam, v ∈ M.disorientation.fringe x h})
    fun x => {v | ∃ h : x ∈ Q.seam, v ∈ Q.disorientation.fringe x h}

theorem isPiece_inl : M.disorientation.IsPiece (inl : M.carrier → M.carrier ⊕ Q.carrier)
    (M.besideSeam Q) (M.besideOrient Q) (M.besideFringe Q) where
  contMDiff := ContMDiff.inl
  isClosedEmbedding := .inl
  bijective x := by
    rw [hasMFDerivAt_inl.mfderiv]
    exact bijective_id
  mem_seam_iff := M.inl_mem_besideSeam Q
  orient x h := by
    rw [hasMFDerivAt_inl.mfderiv, show M.besideOrient Q (inl x) = _ from dif_pos h]
    exact CarriesOrientation.id _
  fringe x h v := by
    rw [hasMFDerivAt_inl.mfderiv]
    exact ⟨fun h => h.2, fun hv => ⟨h, hv⟩⟩

theorem isPiece_inr : Q.disorientation.IsPiece (inr : Q.carrier → M.carrier ⊕ Q.carrier)
    (M.besideSeam Q) (M.besideOrient Q) (M.besideFringe Q) where
  contMDiff := ContMDiff.inr
  isClosedEmbedding := .inr
  bijective x := by
    rw [hasMFDerivAt_inr.mfderiv]
    exact bijective_id
  mem_seam_iff := M.inr_mem_besideSeam Q
  orient x h := by
    rw [hasMFDerivAt_inr.mfderiv, show M.besideOrient Q (inr x) = _ from dif_pos h]
    exact CarriesOrientation.id _
  fringe x h v := by
    rw [hasMFDerivAt_inr.mfderiv]
    exact ⟨fun h => h.2, fun hv => ⟨h, hv⟩⟩

/-- The disorientation of the disjoint union. -/
def besideDisorientation : Khovanov.DisorientedManifold (𝓡∂ 2) (M.carrier ⊕ Q.carrier) :=
  (M.isPiece_inl Q).paste (M.isPiece_inr Q) range_inl_union_range_inr
    (fun _ _ h => (inl_ne_inr h).elim) <| by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨ψ, hψ, h⟩ := exists_defines_of_ne (X := M.carrier ⊕ Q.carrier) hx
          (isLocalDiffeomorphAt_inl x)
        exact ⟨ψ, hψ, fun a ha => inl_injective ha ▸ h, fun b hb => (inr_ne_inl hb).elim⟩
      · obtain ⟨ψ, hψ, h⟩ := exists_defines_of_ne (X := M.carrier ⊕ Q.carrier) hx
          (isLocalDiffeomorphAt_inr x)
        exact ⟨ψ, hψ, fun a ha => (inl_ne_inr ha).elim, fun b hb => inr_injective hb ▸ h⟩

/-! ### The ends -/

/-- The marks of the disjoint union. -/
def besideMark : EndMark (S.disjointUnion C) T → M.carrier ⊕ Q.carrier
  | inl (inl (inl m)) => inl (M.mark (inl (inl m)))
  | inl (inl (inr m)) => inr (Q.mark (inl (inl m)))
  | inl (inr (inl m)) => inl (M.mark (inl (inr m)))
  | inl (inr (inr m)) => inr (Q.mark (inl (inr m)))
  | inr m => inl (M.mark (inr m))

/-- The circles at the ends of the disjoint union. -/
def besideCircle : (S.disjointUnion C).Circle ⊕ T.Circle → Circle → M.carrier ⊕ Q.carrier
  | inl (inl c) => inl ∘ M.circle (inl c)
  | inl (inr c) => inr ∘ Q.circle (inl c)
  | inr c => inl ∘ M.circle (inr c)

/-- The intervals at the ends of the disjoint union. -/
def besideInterval : EndInterval (S.disjointUnion C) T → ℝ → M.carrier ⊕ Q.carrier
  | inl (inl m, b) => inl ∘ M.interval (inl (m, b))
  | inl (inr m, b) => inr ∘ Q.interval (inl (m, b))
  | inr i => inl ∘ M.interval (inr i)

variable (S T C) in
/-- The places on the ends of a disjoint union are those on the ends of the summands. -/
def besidePlace : EndMark (S.disjointUnion C) T ⊕ ((S.disjointUnion C).Circle ⊕ T.Circle) × Circle ⊕
      EndInterval (S.disjointUnion C) T × Ioo (0 : ℝ) 1 ≃
    (EndMark S T ⊕ (S.Circle ⊕ T.Circle) × Circle ⊕ EndInterval S T × Ioo (0 : ℝ) 1) ⊕
      (EndMark C DisorientedSmoothing.empty ⊕
        (C.Circle ⊕ DisorientedSmoothing.empty.Circle) × Circle ⊕
          EndInterval C DisorientedSmoothing.empty × Ioo (0 : ℝ) 1) where
  toFun
    | inl (inl (inl (inl m))) => inl (inl (inl (inl m)))
    | inl (inl (inl (inr m))) => inr (inl (inl (inl m)))
    | inl (inl (inr (inl m))) => inl (inl (inl (inr m)))
    | inl (inl (inr (inr m))) => inr (inl (inl (inr m)))
    | inl (inr m) => inl (inl (inr m))
    | inr (inl (inl (inl c), z)) => inl (inr (inl (inl c, z)))
    | inr (inl (inl (inr c), z)) => inr (inr (inl (inl c, z)))
    | inr (inl (inr c, z)) => inl (inr (inl (inr c, z)))
    | inr (inr (inl (inl i, b), t)) => inl (inr (inr (inl (i, b), t)))
    | inr (inr (inl (inr i, b), t)) => inr (inr (inr (inl (i, b), t)))
    | inr (inr (inr i, t)) => inl (inr (inr (inr i, t)))
  invFun
    | inl (inl (inl (inl m))) => inl (inl (inl (inl m)))
    | inl (inl (inl (inr m))) => inl (inl (inr (inl m)))
    | inl (inl (inr m)) => inl (inr m)
    | inl (inr (inl (inl c, z))) => inr (inl (inl (inl c), z))
    | inl (inr (inl (inr c, z))) => inr (inl (inr c, z))
    | inl (inr (inr (inl (i, b), t))) => inr (inr (inl (inl i, b), t))
    | inl (inr (inr (inr i, t))) => inr (inr (inr i, t))
    | inr (inl (inl (inl m))) => inl (inl (inl (inr m)))
    | inr (inl (inl (inr m))) => inl (inl (inr (inr m)))
    | inr (inl (inr m)) => Sum.elim PEmpty.elim PEmpty.elim m
    | inr (inr (inl (inl c, z))) => inr (inl (inl (inr c), z))
    | inr (inr (inl (inr c, _))) => c.elim
    | inr (inr (inr (inl (i, b), t))) => inr (inr (inl (inr i, b), t))
    | inr (inr (inr (inr i, _))) => i.1.elim
  left_inv := by
    rintro ((((m | m) | (m | m)) | m) | ⟨(c | c) | c, z⟩ | ⟨⟨i | i, b⟩ | i, t⟩) <;> rfl
  right_inv := by
    rintro ((((m | m) | m) | ⟨c | c, z⟩ | ⟨i | i, t⟩) |
      (((m | m) | (m | m)) | ⟨c | c, z⟩ | ⟨i | i, t⟩))
    all_goals first | rfl | exact m.elim | exact c.elim | exact i.1.elim

theorem _root_.Set.BijOn.sumMap {α β A B : Type*} {f : α → A} {g : β → B} {s : Set A} {t : Set B}
    (hf : BijOn f univ s) (hg : BijOn g univ t) :
    BijOn (Sum.map f g) univ (inl '' s ∪ inr '' t) := by
  refine ⟨?_, ((injOn_univ.1 hf.injOn).sumMap (injOn_univ.1 hg.injOn)).injOn, ?_⟩
  · rintro (a | b) -
    exacts [.inl ⟨_, hf.mapsTo (mem_univ a), rfl⟩, .inr ⟨_, hg.mapsTo (mem_univ b), rfl⟩]
  · rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · obtain ⟨x, -, rfl⟩ := hf.surjOn ha
      exact ⟨inl x, mem_univ _, rfl⟩
    · obtain ⟨x, -, rfl⟩ := hg.surjOn hb
      exact ⟨inr x, mem_univ _, rfl⟩

/-! ### The surface -/

/-- The seams of the disjoint union are those of both. -/
def besideSeamEquiv : ConnectedComponents (M.besideSeam Q) ≃
    ConnectedComponents M.seam ⊕ ConnectedComponents Q.seam :=
  ConnectedComponents.partsEquiv (M.inl_mem_besideSeam Q) (M.inr_mem_besideSeam Q)

/-- The regions of the disjoint union are those of both. -/
def besideRegionEquiv : ConnectedComponents ↥(M.besideSeam Q)ᶜ ≃ M.Region ⊕ Q.Region :=
  ConnectedComponents.partsEquiv (fun x => (M.inl_mem_besideSeam Q x).not)
    fun x => (M.inr_mem_besideSeam Q x).not

/-- **The disjoint union** of a smooth disoriented surface from `S` to `T` and one from `C` to
nothing, as a surface from `S` and `C` together to `T`. -/
def beside : SmoothCobordism (S.disjointUnion C) T where
  carrier := M.carrier ⊕ Q.carrier
  disorientation := M.besideDisorientation Q
  dots := Sum.elim M.dots Q.dots ∘ M.besideRegionEquiv Q
  mark := M.besideMark Q
  circle := M.besideCircle Q
  interval := M.besideInterval Q
  contMDiff_circle := by
    rintro ((c | c) | c)
    exacts [ContMDiff.inl.comp (M.contMDiff_circle _), ContMDiff.inr.comp (Q.contMDiff_circle _),
      ContMDiff.inl.comp (M.contMDiff_circle _)]
  contMDiffOn_interval := by
    rintro (⟨i | i, b⟩ | i)
    exacts [ContMDiff.inl.comp_contMDiffOn (M.contMDiffOn_interval _),
      ContMDiff.inr.comp_contMDiffOn (Q.contMDiffOn_interval _),
      ContMDiff.inl.comp_contMDiffOn (M.contMDiffOn_interval _)]
  interval_zero := by
    rintro (⟨i | i, b⟩ | i)
    exacts [congrArg inl (M.interval_zero _), congrArg inr (Q.interval_zero _),
      congrArg inl (M.interval_zero _)]
  interval_one := by
    rintro (⟨i | i, b⟩ | i)
    exacts [congrArg inl (M.interval_one _), congrArg inr (Q.interval_one _),
      congrArg inl (M.interval_one _)]
  bijOn_boundary := by
    rw [ModelWithCorners.boundary_disjointUnion]
    refine ((M.bijOn_boundary.sumMap Q.bijOn_boundary).comp
      (bijOn_univ.2 (besidePlace S T C).bijective)).congr fun p _ => ?_
    obtain ((((m | m) | (m | m)) | m) | ⟨(c | c) | c, z⟩ | ⟨⟨i | i, b⟩ | i, t⟩) := p <;> rfl
  directedAlong_circle := by
    have h c t := directedAlong_circle_of_isPiece (D := M.besideDisorientation Q) (M.isPiece_inl Q)
      (fun _ _ => rfl) (M.contMDiff_circle c)
      (ModelWithCorners.boundaryPoint_inl _ (M.isBoundaryPoint_circle _ _))
      (M.directedAlong_circle c t)
    have h' c t := directedAlong_circle_of_isPiece (D := M.besideDisorientation Q) (M.isPiece_inr Q)
      (fun _ _ => rfl) (Q.contMDiff_circle c)
      (ModelWithCorners.boundaryPoint_inr _ (Q.isBoundaryPoint_circle _ _))
      (Q.directedAlong_circle c t)
    rintro ((c | c) | c) t
    exacts [h _ t, h' _ t, h _ t]
  directedAlong_interval := by
    have h i t (ht : t ∈ Ioo (0 : ℝ) 1) := directedAlong_curve_of_isPiece
      (D := M.besideDisorientation Q) (M.isPiece_inl Q) (fun _ _ => rfl) (M.contMDiffOn_interval i)
      (Ioo_subset_Icc_self ht) (ModelWithCorners.boundaryPoint_inl _
        (M.isBoundaryPoint_interval _ (Ioo_subset_Icc_self ht))) (M.directedAlong_interval i t ht)
    have h' i t (ht : t ∈ Ioo (0 : ℝ) 1) := directedAlong_curve_of_isPiece
      (D := M.besideDisorientation Q) (M.isPiece_inr Q) (fun _ _ => rfl) (Q.contMDiffOn_interval i)
      (Ioo_subset_Icc_self ht) (ModelWithCorners.boundaryPoint_inr _
        (Q.isBoundaryPoint_interval _ (Ioo_subset_Icc_self ht))) (Q.directedAlong_interval i t ht)
    rintro (⟨i | i, b⟩ | i) t ht
    exacts [h _ t ht, h' _ t ht, h _ t ht]
  pointsToSide_start := by
    have h i := (pointsToSide_curve_of_isPiece (D := M.besideDisorientation Q) (M.isPiece_inl Q)
      (fun _ _ => rfl) (M.contMDiffOn_interval i) (left_mem_Icc.2 zero_le_one)).1
      (M.pointsToSide_start i)
    have h' i := (pointsToSide_curve_of_isPiece (D := M.besideDisorientation Q) (M.isPiece_inr Q)
      (fun _ _ => rfl) (Q.contMDiffOn_interval i) (left_mem_Icc.2 zero_le_one)).1
      (Q.pointsToSide_start i)
    rintro (⟨i | i, b⟩ | i)
    exacts [h _, h' _, h _]
  pointsToSide_finish := by
    have h i := (pointsToSide_curve_of_isPiece (D := M.besideDisorientation Q) (M.isPiece_inl Q)
      (fun _ _ => rfl) (M.contMDiffOn_interval i) (right_mem_Icc.2 zero_le_one)).2
      (M.pointsToSide_finish i)
    have h' i := (pointsToSide_curve_of_isPiece (D := M.besideDisorientation Q) (M.isPiece_inr Q)
      (fun _ _ => rfl) (Q.contMDiffOn_interval i) (right_mem_Icc.2 zero_le_one)).2
      (Q.pointsToSide_finish i)
    rintro (⟨i | i, b⟩ | i)
    exacts [h _, h' _, h _]

variable {M Q}

/-! ### The type -/

/-- The regions of the surface are regions of the disjoint union. -/
theorem regionSet_beside_inl (r : M.Region) :
    (M.beside Q).regionSet ((M.besideRegionEquiv Q).symm (inl r)) = inl '' M.regionSet r := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    have h := (Equiv.eq_symm_apply _).1 h
    rcases y with y | y
    · exact ⟨y, ⟨_, inl_injective ((ConnectedComponents.partsEquiv_inl _ _ hy).symm.trans h)⟩, rfl⟩
    · exact (inr_ne_inl ((ConnectedComponents.partsEquiv_inr _ _ hy).symm.trans h)).elim
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨(M.inl_mem_besideSeam Q y).not.2 hy, (Equiv.eq_symm_apply _).2
      ((ConnectedComponents.partsEquiv_inl _ _ _).trans (congrArg inl h))⟩

/-- The regions of the picture are regions of the disjoint union. -/
theorem regionSet_beside_inr (r : Q.Region) :
    (M.beside Q).regionSet ((M.besideRegionEquiv Q).symm (inr r)) = inr '' Q.regionSet r := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    have h := (Equiv.eq_symm_apply _).1 h
    rcases y with y | y
    · exact (inl_ne_inr ((ConnectedComponents.partsEquiv_inl _ _ hy).symm.trans h)).elim
    · exact ⟨y, ⟨_, inr_injective ((ConnectedComponents.partsEquiv_inr _ _ hy).symm.trans h)⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨(M.inr_mem_besideSeam Q y).not.2 hy, (Equiv.eq_symm_apply _).2
      ((ConnectedComponents.partsEquiv_inr _ _ _).trans (congrArg inr h))⟩

/-- **The disjoint union of a product with a picture** of type `P` has the type
`P.insertPicture T`. -/
theorem HasType.beside {M : SmoothCobordism T T}
    {P : DisorientedSurface C DisorientedSmoothing.empty} (hM : M.HasType (.product T))
    (hQ : Q.HasType P) : (M.beside Q).HasType (.insertPicture T P) := by
  obtain ⟨s, r, hm, hc, hs, hr⟩ := hM
  obtain ⟨s', r', hm', hc', hs', hr'⟩ := hQ
  refine ⟨(M.besideSeamEquiv Q).trans (s.sumCongr s'), (M.besideRegionEquiv Q).trans
    (r.sumCongr r'), ?_, ?_, ?_, ?_⟩
  · rintro (((m | m) | (m | m)) | m) h
    · exact (congrArg (Sum.map s s') (ConnectedComponents.partsEquiv_inl _ _ h)).trans
        (congrArg inl (hm _ _))
    · exact (congrArg (Sum.map s s') (ConnectedComponents.partsEquiv_inr _ _ h)).trans
        (congrArg inr (hm' _ _))
    · exact (congrArg (Sum.map s s') (ConnectedComponents.partsEquiv_inl _ _ h)).trans
        (congrArg inl (hm _ _))
    · exact (congrArg (Sum.map s s') (ConnectedComponents.partsEquiv_inr _ _ h)).trans
        (congrArg inr (hm' _ _))
    · exact (congrArg (Sum.map s s') (ConnectedComponents.partsEquiv_inl _ _ h)).trans
        (congrArg inl (hm _ _))
  · rintro ((c | c) | c) z h
    · exact (congrArg (Sum.map r r') (ConnectedComponents.partsEquiv_inl _ _ h)).trans
        (congrArg inl (hc _ _ _))
    · exact (congrArg (Sum.map r r') (ConnectedComponents.partsEquiv_inr _ _ h)).trans
        (congrArg inr (hc' _ _ _))
    · exact (congrArg (Sum.map r r') (ConnectedComponents.partsEquiv_inl _ _ h)).trans
        (congrArg inl (hc _ _ _))
  · rintro ⟨x, hx⟩
    obtain ⟨ψ, hψ⟩ := exists_isDefiningFunction hx
    refine ⟨ψ, hψ, ?_⟩
    rcases x with x | x
    · obtain ⟨φ, hφ, h1⟩ := hs ⟨x, (M.inl_mem_besideSeam Q x).1 hx⟩
      have h2 := eventually_pos_iff (isDefiningFunction_of_isPiece (M.isPiece_inl Q)
        (fun _ _ => rfl) hψ) hφ
      refine (iff_of_eq (congrArg (Filter.Eventually _) (nhds_inl x))).2 (eventually_map.2 ?_)
      filter_upwards [h1, h2] with y h1 h2 h
      refine (congrArg (Sum.map r r') (ConnectedComponents.partsEquiv_inl _ _ h)).trans
        ((congrArg inl (h1 ((M.inl_mem_besideSeam Q y).not.1 h))).trans ?_)
      refine Eq.trans ?_ (congrArg (fun z => DisorientedSurface.insertRegionOf T P
        (inr (inr (Sum.map s s' z, decide (0 < ψ (inl y))))))
          (ConnectedComponents.partsEquiv_inl _ _ hx).symm)
      rw [decide_eq_decide.2 h2.symm]
      rfl
    · obtain ⟨φ, hφ, h1⟩ := hs' ⟨x, (M.inr_mem_besideSeam Q x).1 hx⟩
      have h2 := eventually_pos_iff (isDefiningFunction_of_isPiece (M.isPiece_inr Q)
        (fun _ _ => rfl) hψ) hφ
      refine (iff_of_eq (congrArg (Filter.Eventually _) (nhds_inr x))).2 (eventually_map.2 ?_)
      filter_upwards [h1, h2] with y h1 h2 h
      refine (congrArg (Sum.map r r') (ConnectedComponents.partsEquiv_inr _ _ h)).trans
        ((congrArg inr (h1 ((M.inr_mem_besideSeam Q y).not.1 h))).trans ?_)
      refine Eq.trans ?_ (congrArg (fun z => DisorientedSurface.insertRegionOf T P
        (inr (inr (Sum.map s s' z, decide (0 < ψ (inr y))))))
          (ConnectedComponents.partsEquiv_inr _ _ hx).symm)
      rw [decide_eq_decide.2 h2.symm]
      rfl
  · intro R
    obtain ⟨q | q, rfl⟩ := (M.besideRegionEquiv Q).symm.surjective R
    · have e := (M.besideRegionEquiv Q).apply_symm_apply (inl q)
      rw [regionSet_beside_inl]
      exact ⟨(congrArg (Sum.elim (DisorientedSurface.product T).euler P.euler ∘ Sum.map r r')
        e).trans ((hr q).1.trans
          (eulerCharacteristic_eq_of_homeomorph (IsEmbedding.inl.homeomorphImage _))),
        (congrArg (Sum.elim (DisorientedSurface.product T).dots P.dots ∘ Sum.map r r')
          e).trans ((hr q).2.trans (congrArg (Sum.elim M.dots Q.dots) e).symm)⟩
    · have e := (M.besideRegionEquiv Q).apply_symm_apply (inr q)
      rw [regionSet_beside_inr]
      exact ⟨(congrArg (Sum.elim (DisorientedSurface.product T).euler P.euler ∘ Sum.map r r')
        e).trans ((hr' q).1.trans
          (eulerCharacteristic_eq_of_homeomorph (IsEmbedding.inr.homeomorphImage _))),
        (congrArg (Sum.elim (DisorientedSurface.product T).dots P.dots ∘ Sum.map r r')
          e).trans ((hr' q).2.trans (congrArg (Sum.elim M.dots Q.dots) e).symm)⟩

end ClarkMorrisonWalker.SmoothCobordism
