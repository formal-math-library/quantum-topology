import Canon.CobordismSingularities.Collar.Proofs.SliceLink
import Canon.CobordismSingularities.Structured.Datum
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Stratum
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedWalls
import Canon.Lemmas.CobordismSingularities.Structured.ProductStrata
import Canon.Lemmas.Manifold.TotalSpaceHomeomorph
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# The strata of the fibres of structured data

At every label a stratum of a fibre consists, through a frame, of the cylinder on compact points
with a closed linear family of vectors: every radial component and every vector of the bundle at
the label occur with every vector of the fibre, and the values at a point lie in one fibre.

## Main definitions

* `CobordismSingularities.Extend.IsRegularLink X i j`: these properties of the links.

## Main results

* `CobordismSingularities.Extend.isRegularLink_of_isLinkFibre`: they hold when every fibre is a
  link fibre.
-/

open Bundle Filter HigherBord HigherCat Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {n k : ℕ}

/-- The stratum `j` of the links of codimension `i + 1` is regular: full in the radial component
and in the bundle, one fibre at a point, and over each label in finitely many coordinates with
compact points and a closed linear family of vectors. -/
structure IsRegularLink (X : StructuredShape n k) (i : Fin k) (j : Fin ((i : ℕ) + 1)) : Prop where
  full : ∀ z ∈ X.link i j, ∀ (b : ℝ) (w : (X.bundle i.succ).Total), w.proj = z.1.2.2.proj →
    ∃ v, ((z.1.1, (b, w)), v) ∈ X.link i j
  proj_eq : ∀ z ∈ X.link i j, ∀ z' ∈ X.link i j, z.1.2.2.proj = z'.1.2.2.proj →
    z.1.1.1 = z'.1.1.1 → z.2.proj = z'.2.proj
  bound : ∀ x, ∃ R, ∀ q, (x, q) ∈ X.linkVectors i j → ∀ p, R ≤ p → q.1 p = 0 ∧ q.2 p = 0
  isCompact_points : ∀ x, IsCompact (Prod.fst '' {q | (x, q) ∈ X.linkVectors i j})
  isClosed_vectors : ∀ x, IsClosed {q | (x, q) ∈ X.linkVectors i j}
  smul_add : ∀ x e u u', (x, (e, u)) ∈ X.linkVectors i j → (x, (e, u')) ∈ X.linkVectors i j →
    ∀ a a' : ℝ, (x, (e, a • u + a' • u')) ∈ X.linkVectors i j

/-- The zero vector at a point of a regular link. -/
theorem IsRegularLink.zero_mem {X : StructuredShape n k} {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    (h : IsRegularLink X i j) {x e u} (hu : (x, (e, u)) ∈ X.linkVectors i j) :
    (x, (e, 0)) ∈ X.linkVectors i j := by
  simpa using h.smul_add x e u u hu hu 0 0

/-- The box component at a radial component and a vector of the bundle is linear. -/
theorem linkDirection_smul_add (i : ℕ) (a a' b b' : ℝ)
    (v v' : EuclideanSpace ℝ (Fin (n - (i + 1)))) :
    linkDirection n i (a * b + a' * b') (a • v + a' • v') =
      a • linkDirection n i b v + a' • linkDirection n i b' v' := by
  funext d
  simp only [linkDirection, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

variable {X : StructuredShape n k} {i : Fin k}
  {α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber}

/-- The frame coordinates of a vector at the base point of a frame give it back. -/
theorem mk_repr_symm_repr {w : (X.bundle i.succ).Total} (hw : w.proj = α.proj) :
    ∃ v, w = ⟨α.proj, α.basis.repr.symm v⟩ := by
  obtain ⟨x, w⟩ := w
  obtain rfl : x = α.proj := hw
  exact ⟨α.basis.repr w, by rw [LinearIsometryEquiv.symm_apply_apply]⟩

/-- The box directions from the radial one on are tangent to the cylinder on a fibre. -/
theorem mem_frameCylinder_translate {j : Fin ((i : ℕ) + 1)}
    (h : X.IsLinkFibre i α) {z : (X.truncate i i.isLt.le).Graph j 0}
    (hz : z ∈ X.frameCylinder i α j) {δ : Fin n → ℝ} (hδ : ∀ d : Fin n, (d : ℕ) < i → δ d = 0) :
    ((z.1.1, ((0 : ℕ → ℝ), δ)) : TotalInf n 0 × ((ℕ → ℝ) × (Fin n → ℝ))) ∈
      Prod.fst '' X.frameCylinder i α j := by
  obtain ⟨hb, hh, b, v, hv, hlink⟩ := hz
  obtain ⟨r, σ, -, hσ⟩ := h.1 j
  obtain ⟨hI, -, F, -, -, hG⟩ := hσ 0
  have hmem : ∀ t : Fin n → ℝ, (t, z.1.1.2.2) ∈ boxFamily (linkIntervals n i) →
      (∀ d : Fin n, (d : ℕ) < i → t d = 1 / 2) →
      ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) : (X.truncate i i.isLt.le).Graph j 0) ∈
        X.frameCylinder i α j := fun t ht hth => ⟨ht, hth, b, v, hv, hlink⟩
  have hz' : z ∈ X.frameCylinder i α j := ⟨hb, hh, b, v, hv, hlink⟩
  change X.frameCylinder i α j = _ at hG
  rw [hG] at hz'
  obtain ⟨q, rfl⟩ := hz'
  have hbox : IsOpen {t : Fin n → ℝ | (t, q.1.1.2.2) ∈ boxFamily (linkIntervals n i)} :=
    (isOpen_boxes _).preimage (continuous_id.prodMk continuous_const)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
      ((q.1.1.1, (q.1.1.2.1 + s • δ, q.1.1.2.2)) : Total r n 0) ∈ (σ 0).M := by
    have hc : Continuous fun s : ℝ => q.1.1.2.1 + s • δ :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (hbox.mem_nhds (show (q.1.1.2.1 + (0 : ℝ) • δ, q.1.1.2.2) ∈ _ by
        simpa [Total.toInf] using hb))] with s hs
    have hm := hmem _ hs fun d hd => by
      show q.1.1.2.1 d + s * δ d = 1 / 2
      rw [hδ d hd, mul_zero, add_zero]
      exact hh d hd
    rw [hG] at hm
    obtain ⟨q', hq'⟩ := hm
    have e : q'.1.1 = (q.1.1.1, (q.1.1.2.1 + s • δ, q.1.1.2.2)) :=
      Total.toInf_injective (congrArg (fun y => y.1.1) hq' :)
    exact e ▸ q'.2.1.1
  have hδv : ((0 : Fin r → ℝ), δ) ∈ verticalSpace (σ 0).M q.1.1 := by
    refine Submodule.mem_comap.2 ?_
    refine mem_tangentSpace_of_hasDerivAt
      (γ := fun s : ℝ => (q.1.1.1, (q.1.1.2.1 + s • δ, q.1.1.2.2.1))) ?_ ?_
      (hev.mono fun s hs => ⟨_, hs, rfl⟩)
    · exact (hasDerivAt_const _ _).prodMk
        ((((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add q.1.1.2.1).prodMk
          (hasDerivAt_const _ _) |>.congr_deriv (by simp))
    · simp [Total.toAmbient]
  refine ⟨_, (Set.ext_iff.1 hG _).2
    (Set.mem_range_self ⟨(q.1.1, (0, δ)), ⟨q.2.1.1, hδv⟩, q.2.2⟩), ?_⟩
  refine Prod.ext rfl (Prod.ext (funext fun p => ?_) rfl)
  simp [extendZero]

/-- With every vector of a fibre every radial component and every vector of the bundle occur. -/
theorem exists_mem_frameCylinder_direction {j : Fin ((i : ℕ) + 1)}
    (h : X.IsLinkFibre i α) {z : (X.truncate i i.isLt.le).Graph j 0}
    (hz : z ∈ X.frameCylinder i α j) (b' : ℝ) (v' : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1)))) :
    ∃ z' ∈ X.frameCylinder i α j, z'.1.1 = z.1.1 ∧ z'.1.2.1 = z.1.2.1 ∧
      z'.1.2.2 = linkDirection n i b' v' := by
  obtain ⟨-, -, b, v, hv, -⟩ := id hz
  obtain ⟨w, hw, hw1⟩ := mem_frameCylinder_translate h hz
    (δ := linkDirection n i (1 * b' + (-1) * b) ((1 : ℝ) • v' + (-1 : ℝ) • v))
    fun d hd => linkDirection_of_lt _ _ _ hd
  obtain ⟨c, v₁, v₂, -, -, hsum⟩ :=
    exists_smul_add (h.1 j) 0 hz hw (congrArg Prod.fst hw1).symm 1 1
  refine ⟨_, hsum, rfl, ?_, ?_⟩
  · show (1 : ℝ) • z.1.2.1 + (1 : ℝ) • w.1.2.1 = z.1.2.1
    rw [show w.1.2.1 = 0 from congrArg (fun y => y.2.1) hw1, smul_zero, add_zero, one_smul]
  · show (1 : ℝ) • z.1.2.2 + (1 : ℝ) • w.1.2.2 = _
    rw [show w.1.2.2 = _ from congrArg (fun y => y.2.2) hw1, hv, linkDirection_smul_add]
    simp

/-- A vector of a fibre, read at the slice with no box component. -/
theorem mem_linkVectors_iff_slice {j : Fin ((i : ℕ) + 1)} (h : X.IsLinkFibre i α)
    (s : ExtSimplex 0) (q : PointVector) :
    (α.proj, q) ∈ X.linkVectors i j ↔
      (((q.1, (Collar.sliceTime n i, s)), (q.2, 0)) : TotalInf n 0 × ((ℕ → ℝ) × (Fin n → ℝ))) ∈
        Prod.fst '' X.frameCylinder i α j := by
  constructor
  · rintro ⟨zE, hE, he⟩
    obtain ⟨v, hv⟩ := mk_repr_symm_repr (α := α) (congrArg Prod.fst he)
    have hq : zE.1.1 = q := congrArg Prod.snd he
    let z : (X.truncate i i.isLt.le).Graph j 0 :=
      (((q.1, (Collar.sliceTime n i, s)), (q.2, linkDirection n i zE.1.2.1 v)), zE.2)
    have hz : z ∈ X.frameCylinder i α j := by
      refine ⟨Collar.sliceTime_mem_box i s, fun d hd => if_neg hd.ne, _, v, rfl, ?_⟩
      show (((q.1, q.2), (zE.1.2.1, _)), zE.2) ∈ X.link i j
      rw [← hv, Prod.mk.eta, ← hq]
      exact hE
    obtain ⟨z', hz', h1, h2, h3⟩ := exists_mem_frameCylinder_direction h hz 0 0
    refine ⟨z', hz', Prod.ext h1 (Prod.ext h2 ?_)⟩
    rw [h3]
    funext d
    simp [linkDirection]
  · rintro ⟨z, ⟨-, -, b, v, -, hlink⟩, hz⟩
    refine ⟨_, hlink, Prod.ext rfl (Prod.ext ?_ ?_)⟩
    · exact congrArg (fun y => y.1.1) hz
    · exact congrArg (fun y => y.2.1) hz

/-- The fibres of the bundles have orthonormal frames. -/
theorem exists_frame (B : StratumBundle (n - ((i : ℕ) + 1))) (x : B.Base) :
    ∃ α : OrthonormalFrameB (n - ((i : ℕ) + 1)) B.Fiber, α.proj = x := by
  let e := ((trivializationAt (EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1)))) B.Fiber x
    ).continuousLinearEquivAt ℝ x (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv
  have : FiniteDimensional ℝ (B.Fiber x) := Module.Finite.equiv e.symm
  exact ⟨⟨x, (stdOrthonormalBasis ℝ (B.Fiber x)).reindex (finCongr
    ((Bundle.finrank_fiber (EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1)))) B.Fiber x).trans
      finrank_euclideanSpace_fin))⟩, rfl⟩

/-- **The fibres of structured data are regular.** -/
theorem isRegularLink_of_isLinkFibre (hi : (i : ℕ) < n) (h : ∀ α, X.IsLinkFibre i α)
    (j : Fin ((i : ℕ) + 1)) : IsRegularLink X i j := by
  have hframe : ∀ x, ∃ α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber,
      α.proj = x := fun x => exists_frame (X.bundle i.succ) x
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  refine ⟨fun zE hE b w hw => ?_, fun zE hE zE' hE' hx he => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x e u u' hu hu' a a' => ?_⟩
  · obtain ⟨α, hα⟩ := hframe zE.1.2.2.proj
    obtain ⟨v, hv⟩ := mk_repr_symm_repr (α := α) hα.symm
    obtain ⟨v', hv'⟩ := mk_repr_symm_repr (α := α) (hw.trans hα.symm)
    let z : (X.truncate i i.isLt.le).Graph j 0 :=
      (((zE.1.1.1, (Collar.sliceTime n i, s)), (zE.1.1.2, linkDirection n i zE.1.2.1 v)), zE.2)
    have hz : z ∈ X.frameCylinder i α j := by
      refine ⟨Collar.sliceTime_mem_box i s, fun d hd => if_neg hd.ne, _, v, rfl, ?_⟩
      show ((zE.1.1, (zE.1.2.1, _)), zE.2) ∈ X.link i j
      rw [← hv]
      exact hE
    obtain ⟨z', ⟨-, -, b₁, v₁, hd, hlink⟩, h1, h2, h3⟩ :=
      exists_mem_frameCylinder_direction (h α) hz b v'
    obtain ⟨rfl, rfl⟩ := linkDirection_inj hi (hd.symm.trans h3)
    refine ⟨z'.2, ?_⟩
    rw [show z'.1.1.1 = zE.1.1.1 from congrArg Prod.fst h1, h2, ← hv'] at hlink
    exact hlink
  · obtain ⟨α, hα⟩ := hframe zE.1.2.2.proj
    obtain ⟨v, hv⟩ := mk_repr_symm_repr (α := α) hα.symm
    obtain ⟨v', hv'⟩ := mk_repr_symm_repr (α := α) (hx.symm.trans hα.symm)
    let z : (X.truncate i i.isLt.le).Graph j 0 :=
      (((zE.1.1.1, (Collar.sliceTime n i, s)), (zE.1.1.2, linkDirection n i zE.1.2.1 v)), zE.2)
    let z' : (X.truncate i i.isLt.le).Graph j 0 :=
      (((zE'.1.1.1, (Collar.sliceTime n i, s)), (zE'.1.1.2, linkDirection n i zE'.1.2.1 v')), zE'.2)
    refine proj_eq ((h α).1 j) (0 : Fin 1) (z := z) (z' := z') ?_ ?_ (Prod.ext he rfl)
    · refine ⟨Collar.sliceTime_mem_box i s, fun d hd => if_neg hd.ne, _, v, rfl, ?_⟩
      show ((zE.1.1, (zE.1.2.1, _)), zE.2) ∈ X.link i j
      rw [← hv]
      exact hE
    · refine ⟨Collar.sliceTime_mem_box i s, fun d hd => if_neg hd.ne, _, v', rfl, ?_⟩
      show ((zE'.1.1, (zE'.1.2.1, _)), zE'.2) ∈ X.link i j
      rw [← hv']
      exact hE'
  · obtain ⟨α, rfl⟩ := hframe x
    obtain ⟨R, hR⟩ := exists_bound ((h α).1 j)
    refine ⟨R, fun q hq p hp => ?_⟩
    obtain ⟨z, hz, he⟩ := (mem_linkVectors_iff_slice (h α) s q).1 hq
    obtain ⟨h1, h2⟩ := hR 0 z hz p hp
    rw [he] at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨α, rfl⟩ := hframe x
    have hT : {(Collar.sliceTime n i, s)} ⊆ boxFamily (linkIntervals n i) :=
      Set.singleton_subset_iff.2 (Collar.sliceTime_mem_box i s)
    convert (isCompact_points ((h α).1 j) (0 : Fin 1) hT isCompact_singleton).image continuous_fst
      using 1
    ext e
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, hz, he⟩ := (mem_linkVectors_iff_slice (h α) s q).1 hq
      exact ⟨z.1.1, ⟨⟨z, hz, rfl⟩,
        congrArg (fun y : TotalInf n 0 × ((ℕ → ℝ) × (Fin n → ℝ)) => y.1.2) he⟩,
        congrArg (fun y : TotalInf n 0 × ((ℕ → ℝ) × (Fin n → ℝ)) => y.1.1) he⟩
    · rintro ⟨y, ⟨⟨z, ⟨-, -, b, v, -, hlink⟩, rfl⟩, -⟩, rfl⟩
      exact ⟨_, ⟨_, hlink, rfl⟩, rfl⟩
  · obtain ⟨α, rfl⟩ := hframe x
    refine isClosed_of_closure_subset fun q hq => (mem_linkVectors_iff_slice (h α) s q).2 ?_
    have hc : Continuous fun q : PointVector =>
        (((q.1, (Collar.sliceTime n i, s)), (q.2, 0)) : TotalInf n 0 × ((ℕ → ℝ) × (Fin n → ℝ))) :=
      (continuous_fst.prodMk continuous_const).prodMk (continuous_snd.prodMk continuous_const)
    exact mem_image_fst_of_mem_closure ((h α).1 j) (0 : Fin 1)
      (map_mem_closure (f := fun q : PointVector =>
        (((q.1, (Collar.sliceTime n i, s)), (q.2, 0)) : TotalInf n 0 × ((ℕ → ℝ) × (Fin n → ℝ))))
        hc hq fun q' hq' => (mem_linkVectors_iff_slice (h α) s q').1 hq')
      (Collar.sliceTime_mem_box i s)
  · obtain ⟨α, rfl⟩ := hframe x
    obtain ⟨z, hz, he⟩ := (mem_linkVectors_iff_slice (h α) s _).1 hu
    obtain ⟨z', hz', he'⟩ := (mem_linkVectors_iff_slice (h α) s _).1 hu'
    obtain ⟨c, v, v', -, -, hsum⟩ := exists_smul_add ((h α).1 j) 0 hz hz'
      ((congrArg Prod.fst he).trans (congrArg Prod.fst he').symm) a a'
    refine (mem_linkVectors_iff_slice (h α) s _).2 ⟨_, hsum, ?_⟩
    show (z.1.1, a • z.1.2 + a' • z'.1.2) = _
    rw [show z.1.1 = _ from congrArg Prod.fst he, show z.1.2 = _ from congrArg Prod.snd he,
      show z'.1.2 = _ from congrArg Prod.snd he']
    simp

end CobordismSingularities.Extend
