/-
A 2–3 move of gluings moves the dual spines by moves of spines.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineExchange
import Canon.Lemmas.Topology.TetrahedralGluing.MoveTwoThree
import Canon.Lemmas.Topology.TetrahedralGluing.SpineSet
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# The dual spines on both sides of a 2–3 move

A realisation of the dual spine of a gluing is a map of the glued space, injective on the spine and
piecewise affine on each butterfly.  For a 2–3 move the two tetrahedra and the three are one
bipyramid in the two glued spaces, read in the two triangulations, so any two realised spines
differ by a move of spines.

## Main definitions and results

* `TetrahedralGluing.IsSpineRealisation`: realisations of dual spines.
* `TetrahedralGluing.IsTwoThreeMove.isSpineMove`: both moves between realised spines.
-/

noncomputable section

open Set Equiv Geometry BipyramidSpines Canon Canon.GluingSpines
open Geometry.SimplicialComplex (IsCompactPolyhedron IsSpineMoveTwoThree IsSpineMoveThreeTwo)

namespace TetrahedralGluing

/-- The butterfly in barycentric coordinates. -/
def butterflySet : Set (Fin 4 → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin 4) ∧ IsSpinePoint x}

/-- The butterfly is a compact polyhedron. -/
theorem isCompactPolyhedron_butterflySet : IsCompactPolyhedron butterflySet := by
  classical
  let u : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun c ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c
  let one := ContinuousAffineMap.const ℝ (Fin 4 → ℝ) (1 : ℝ)
  let l : Fin 4 → (Fin 4 → ℝ) →ᴬ[ℝ] ℝ := fun c ↦ (u c).toContinuousAffineMap
  let tot := (∑ c, u c).toContinuousAffineMap
  let L : Fin 4 × Fin 4 → Finset ((Fin 4 → ℝ) →ᴬ[ℝ] ℝ) := fun p ↦
    Finset.univ.image l ∪ {tot - one, one - tot, l p.1 - l p.2, l p.2 - l p.1} ∪
      Finset.univ.image fun c ↦ l p.1 - l c
  have hmem : ∀ p x, x ∈ halfSpaceInter (L p) ↔
      x ∈ stdSimplex ℝ (Fin 4) ∧ x p.1 = x p.2 ∧ ∀ c, x c ≤ x p.1 := fun p x ↦ by
    simp [halfSpaceInter, L, l, u, tot, one, stdSimplex, sub_nonneg, or_imp, forall_and,
      le_antisymm_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨h4, h2, h1⟩, ⟨h3, h5 p.2⟩, h5⟩
    · rintro ⟨⟨h4, h1⟩, ⟨h3, -⟩, h5⟩
      exact ⟨h1.2, h1.1, h3, h4, h5⟩
  have : butterflySet = ⋃ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2}, halfSpaceInter (L p.1) := by
    ext x
    simp only [butterflySet, IsSpinePoint, mem_ofPred_eq, mem_iUnion, hmem, Subtype.exists,
      Prod.exists]
    exact ⟨fun ⟨hx, a, b, hab, he, hle⟩ ↦ ⟨a, b, hab, hx, he, hle⟩,
      fun ⟨a, b, hab, hx, he, hle⟩ ↦ ⟨hx, a, b, hab, he, hle⟩⟩
  rw [this]
  exact isCompactPolyhedron_iUnion fun p ↦ isCompactPolyhedron_halfSpaceInter _
    ((isCompact_stdSimplex ℝ (Fin 4)).isBounded.subset fun x hx ↦ ((hmem _ x).1 hx).1)

variable {σ : Type}

open Classical in
/-- The point of the glued space with given coordinates in a given tetrahedron. -/
def pointIn (G : TetrahedralGluing σ) (t : σ) (x : Fin 4 → ℝ) : G.space :=
  if h : x ∈ stdSimplex ℝ (Fin 4) then Quot.mk _ ⟨t, x, h⟩ else G.vertex t 0

/-- On the simplex it is the class of the point. -/
theorem pointIn_of_mem (G : TetrahedralGluing σ) (t : σ) {x : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) : G.pointIn t x = Quot.mk _ ⟨t, x, hx⟩ :=
  dif_pos hx

/-- The spine is the union of the butterflies. -/
theorem spineSet_eq_iUnion (G : TetrahedralGluing σ) :
    G.spineSet = ⋃ t, G.pointIn t '' butterflySet := by
  ext z
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨⟨t, x⟩, hx, rfl⟩
    exact ⟨t, (x : Fin 4 → ℝ), ⟨x.2, hx⟩, G.pointIn_of_mem t x.2⟩
  · rintro ⟨t, x, ⟨hx, hs⟩, rfl⟩
    exact ⟨⟨t, ⟨x, hx⟩⟩, hs, (G.pointIn_of_mem t hx).symm⟩

/-- A realisation of the dual spine as `P`. -/
structure IsSpineRealisation (G : TetrahedralGluing σ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (R : G.space → E) (P : SimplicialComplex ℝ E) : Prop where
  /-- It is injective on the spine. -/
  injOn : InjOn R G.spineSet
  /-- It is piecewise affine on each butterfly. -/
  isPiecewiseAffineOn : ∀ t, IsPiecewiseAffineOn (fun x ↦ R (G.pointIn t x)) butterflySet
  /-- It is onto the polyhedron. -/
  image_eq : R '' G.spineSet = P.space

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An isomorphic gluing has the same realised spines. -/
theorem IsIso.exists_realisation {σ' : Type} {K : TetrahedralGluing σ} {L : TetrahedralGluing σ'}
    (h : K.IsIso L) {R : L.space → E} {P : SimplicialComplex ℝ E}
    (hR : L.IsSpineRealisation R P) : ∃ R', K.IsSpineRealisation R' P := by
  obtain ⟨e, π, hπ⟩ := h
  let Ψ : K.space → L.space := Quot.map (fun p ↦ ⟨e p.1, relabelPoint (π p.1)⁻¹ p.2⟩)
    fun p q hpq ↦ glued_relabel hπ hpq
  have hspine : ∀ p : Σ _ : σ, stdSimplex ℝ (Fin 4),
      IsSpinePoint (relabelPoint (π p.1)⁻¹ p.2 : Fin 4 → ℝ) ↔ IsSpinePoint (p.2 : Fin 4 → ℝ) :=
    fun p ↦ isSpinePoint_comp (π p.1)⁻¹ _
  let e' : (Σ _ : σ', stdSimplex ℝ (Fin 4)) → Σ _ : σ, stdSimplex ℝ (Fin 4) := fun q ↦
    ⟨e.symm q.1, relabelPoint (π (e.symm q.1)) q.2⟩
  have hinj : Function.Injective Ψ := by
    let Ψ' : L.space → K.space := Quot.map e' fun q r hqr ↦ by
      obtain ⟨a, ha, hr, hc⟩ := hqr
      obtain ⟨h1, h2⟩ := hπ (e.symm q.1, (π (e.symm q.1))⁻¹ a)
      simp only [Perm.coe_inv, apply_symm_apply] at h1 h2
      refine ⟨(π (e.symm q.1))⁻¹ a, by simpa [e'] using ha, ?_, fun c ↦ ?_⟩
      · simp [e', ← hr, h1]
      · have := hc (π (e.symm q.1) c)
        rw [h2] at this
        simpa [e', ← hr, h1] using this
    refine Function.LeftInverse.injective (g := Ψ') fun z ↦ ?_
    induction z using Quot.ind with
    | mk p =>
      obtain ⟨t, x⟩ := p
      refine congrArg (Quot.mk _) (Sigma.ext (e.symm_apply_apply t) (heq_of_eq ?_))
      ext c
      simp [e']
  have himage : Ψ '' K.spineSet = L.spineSet := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, (hspine p).2 hp, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨Quot.mk _ (e' q), ⟨_, (isSpinePoint_comp _ _).2 hq, rfl⟩, ?_⟩
      refine congrArg (Quot.mk _) (Sigma.ext (e.apply_symm_apply q.1) (heq_of_eq ?_))
      ext c
      simp [e']
  refine ⟨R ∘ Ψ, fun x hx y hy he ↦ hinj (hR.injOn (himage ▸ mem_image_of_mem Ψ hx)
    (himage ▸ mem_image_of_mem Ψ hy) he), fun t ↦ ?_, by rw [image_comp, himage, hR.image_eq]⟩
  have hperm : IsPiecewiseAffineOn (fun x : Fin 4 → ℝ ↦ x ∘ ⇑(π t)⁻¹) butterflySet :=
    isPiecewiseAffineOn_pi fun c ↦ isPiecewiseAffineOn_apply _ _
  refine ((hR.isPiecewiseAffineOn (e t)).comp hperm fun x hx ↦ ?_).congr fun x hx ↦ ?_
  · exact ⟨(relabelPoint (π t)⁻¹ ⟨x, hx.1⟩).2, (isSpinePoint_comp _ _).2 hx.2⟩
  · have hK : K.pointIn t x = Quot.mk _ ⟨t, ⟨x, hx.1⟩⟩ := K.pointIn_of_mem t hx.1
    rw [Function.comp_apply, hK]
    exact congrArg R (L.pointIn_of_mem (e t) (relabelPoint (π t)⁻¹ ⟨x, hx.1⟩).2).symm

section Labels

/-- The labels of the corners of the two tetrahedra. -/
def twoLabel : Fin 2 → Fin 4 → Fin 5 :=
  ![![0, 1, 2, 3], ![0, 1, 2, 4]]

/-- The corner which each of the two tetrahedra misses. -/
def twoMissing : Fin 2 → Fin 5 :=
  ![4, 3]

/-- The labels of the corners of the three tetrahedra. -/
def threeLabel : Fin 3 → Fin 4 → Fin 5 :=
  ![![4, 1, 2, 3], ![0, 4, 2, 3], ![0, 1, 4, 3]]

/-- The corner which each of the three tetrahedra misses. -/
def threeMissing : Fin 3 → Fin 5 :=
  ![0, 1, 2]

/-- The labels of a tetrahedron are all corners but one. -/
theorem label_spec : (∀ i, Function.Injective (twoLabel i) ∧ ∀ c, twoLabel i c ≠ twoMissing i) ∧
    ∀ k, Function.Injective (threeLabel k) ∧ ∀ c, threeLabel k c ≠ threeMissing k := by
  unfold Function.Injective
  decide

/-- Which labels are common to the tetrahedra of each side. -/
theorem label_mem :
    (∀ i c, c ≠ 3 → twoLabel i c ∈ ({0, 1, 2} : Finset (Fin 5))) ∧
      (∀ i, twoMissing i ∉ ({0, 1, 2} : Finset (Fin 5))) ∧
        ∀ k, threeMissing k ∉ ({3, 4} : Finset (Fin 5)) := by
  decide

variable {e : Fin 4 → Fin 5} {m : Fin 5} {w : Fin 5 → ℝ} {x : Fin 4 → ℝ}

/-- A weight of the top five with one missing corner, read on the other four. -/
theorem comp_mem_butterflySet (he : Function.Injective e ∧ ∀ c, e c ≠ m) (hw : IsWeight w)
    (hm : w m = 0) (ht : IsTopTwice w) : w ∘ e ∈ butterflySet := by
  have himg : Finset.univ.image e = Finset.univ.erase m := Finset.eq_of_subset_of_card_le
    (fun i hi ↦ by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hi
      simp [he.2 c]) (by simp [Finset.card_image_of_injective _ he.1])
  have hsum : ∑ c, w (e c) = 1 := by
    rw [← Finset.sum_image (f := w) fun a _ b _ h ↦ he.1 h, himg, Finset.sum_erase _ hm, hw.2]
  refine ⟨⟨fun c ↦ hw.1 _, hsum⟩, ?_⟩
  obtain ⟨a, b, hab, heq, hle⟩ := ht
  have hpos : 0 < w a := by
    by_contra h
    have : ∀ k, w k = 0 := fun k ↦ le_antisymm ((hle k).trans (not_lt.1 h)) (hw.1 k)
    simpa [this] using hw.2
  have hex : ∀ i, i ≠ m → ∃ c, e c = i := fun i hi ↦ by
    simpa using himg.symm.subset (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  obtain ⟨c, rfl⟩ := hex a fun h ↦ hpos.ne' (h ▸ hm)
  obtain ⟨c', rfl⟩ := hex b fun h ↦ hpos.ne' (heq.trans (h ▸ hm))
  exact ⟨c, c', fun h ↦ hab (congrArg e h), heq, fun k ↦ hle _⟩

/-- A point of a butterfly as weights on the five corners. -/
theorem exists_weight (he : Function.Injective e ∧ ∀ c, e c ≠ m) (hx : x ∈ butterflySet) :
    ∃ w, IsWeight w ∧ w m = 0 ∧ IsTopTwice w ∧ w ∘ e = x := by
  obtain ⟨⟨hnn, hsum⟩, a, b, hab, heq, hle⟩ := hx
  let w : Fin 5 → ℝ := Function.extend e x 0
  have hwe : ∀ c, w (e c) = x c := he.1.extend_apply x 0
  have hout : ∀ i, (∀ c, e c ≠ i) → w i = 0 := fun i hi ↦
    Function.extend_apply' _ _ _ fun ⟨c, hc⟩ ↦ hi c hc
  have hcases : ∀ i, 0 ≤ w i ∧ w i ≤ x a := fun i ↦ by
    by_cases hi : ∃ c, e c = i
    · obtain ⟨c, rfl⟩ := hi
      exact hwe c ▸ ⟨hnn c, hle c⟩
    · push Not at hi
      rw [hout i hi]
      exact ⟨le_rfl, hnn a⟩
  refine ⟨w, ⟨fun i ↦ (hcases i).1, ?_⟩, hout m he.2,
    ⟨e a, e b, he.1.ne hab, by rw [hwe, hwe, heq], fun i ↦ (hwe a).symm ▸ (hcases i).2⟩,
    funext hwe⟩
  rw [← hsum, ← Finset.sum_congr rfl fun c _ ↦ hwe c]
  exact (Finset.sum_of_injOn e he.1.injOn (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ hi ↦ hout i fun c hc ↦ hi ⟨c, Finset.mem_univ c, hc⟩) fun _ _ ↦ rfl).symm

end Labels

/-- A map of a spine of the bipyramid which on each tetrahedron is a piecewise-affine map of its
butterfly is piecewise affine. -/
theorem isPiecewiseAffineOn_spine (U : Side) {ι : Type*} [Finite ι] {e : ι → Fin 4 → Fin 5}
    {m : ι → Fin 5} (he : ∀ i, Function.Injective (e i) ∧ ∀ c, e i c ≠ m i)
    (hcov : ∀ v ∈ U.spine, ∃ i, U.coord v (m i) = 0) {J : ι → (Fin 4 → ℝ) → E}
    (hJ : ∀ i, IsPiecewiseAffineOn (J i) butterflySet) {f : (Fin 3 → ℝ) → E}
    (hf : ∀ i, ∀ v ∈ U.spine, U.coord v (m i) = 0 → f v = J i (U.coord v ∘ e i)) :
    IsPiecewiseAffineOn f U.spine := by
  have hcont : Continuous U.coord :=
    continuousOn_univ.1 (U.isPiecewiseAffineOn univ).1
  refine isPiecewiseAffineOn_of_finite_cover (s := fun i ↦ {v | U.coord v (m i) = 0})
    (fun i ↦ isClosed_eq ((continuous_apply (m i)).comp hcont) continuous_const)
    (fun v hv ↦ mem_iUnion.2 (hcov v hv)) fun i ↦ ?_
  have hc : IsPiecewiseAffineOn (fun v ↦ U.coord v ∘ e i)
      (U.spine ∩ {v | U.coord v (m i) = 0}) :=
    (isPiecewiseAffineOn_pi fun c ↦ isPiecewiseAffineOn_apply (e i c) univ).comp
      (U.isPiecewiseAffineOn _) (mapsTo_univ _ _)
  refine ((hJ i).comp hc fun v hv ↦ ?_).congr fun v hv ↦ hf i v hv.1 hv.2
  obtain ⟨hs, ht⟩ := (U.mem_spine v).1 hv.1
  exact comp_mem_butterflySet (he i) (U.coord_mem v hs).1.1 hv.2 ht

variable {τ : Type} {K : TetrahedralGluing (τ ⊕ Fin 2)} {L : TetrahedralGluing (τ ⊕ Fin 3)}

variable (K) in
/-- The bipyramid in the glued space of the two tetrahedra. -/
def bipyramidMap (v : Fin 3 → ℝ) : K.space :=
  if twoCoords v 4 = 0 then K.pointIn (.inr 0) (twoCoords v ∘ twoLabel 0)
    else K.pointIn (.inr 1) (twoCoords v ∘ twoLabel 1)

variable (K) in
/-- The part of the spine outside the tetrahedra of the move. -/
def outerSpine : Set K.space :=
  ⋃ t : τ, K.pointIn (.inl t) '' butterflySet

/-- The coordinates of a point of the bipyramid in a tetrahedron on the middle triangle. -/
theorem twoPoint_mem {v : Fin 3 → ℝ} (hv : v ∈ model.solid) {i : Fin 2}
    (hi : twoCoords v (twoMissing i) = 0) : twoCoords v ∘ twoLabel i ∈ stdSimplex ℝ (Fin 4) := by
  obtain ⟨⟨hw, -⟩, -⟩ := isWeight_twoCoords hv
  have hs := hw.2
  refine ⟨fun c ↦ hw.1 _, ?_⟩
  fin_cases i <;>
    simp [twoMissing, twoLabel, Fin.sum_univ_five, Fin.sum_univ_four] at hi hs ⊢ <;> linarith

section Move

variable (h : IsMove23 K L)

include h in
/-- The bipyramid map in either tetrahedron that holds the point. -/
theorem bipyramidMap_eq {v : Fin 3 → ℝ} (hv : v ∈ model.solid) {i : Fin 2}
    (hi : twoCoords v (twoMissing i) = 0) :
    bipyramidMap K v = K.pointIn (.inr i) (twoCoords v ∘ twoLabel i) := by
  rw [bipyramidMap]
  fin_cases i
  · exact if_pos hi
  · split_ifs with h4
    · have hx := twoPoint_mem hv (i := 0) h4
      have hy := twoPoint_mem hv (i := 1) hi
      have he : twoCoords v ∘ twoLabel 1 = twoCoords v ∘ twoLabel 0 := funext fun c ↦ by
        fin_cases c <;> simp [twoLabel, twoMissing] at hi ⊢; linarith
      simp only [Fin.mk_one, he]
      rw [K.pointIn_of_mem _ hx, K.pointIn_of_mem _ hx]
      exact mk_common_face h _ (show (twoCoords v ∘ twoLabel 0) 3 = 0 by
        simpa [twoLabel, twoMissing] using hi)
    · rfl

include h in
/-- The interior of the bipyramid is glued to nothing else. -/
theorem eq_or_swap_of_mk_eq {i : Fin 2} {x : stdSimplex ℝ (Fin 4)}
    (hx : ∀ c, c ≠ 3 → (x : Fin 4 → ℝ) c ≠ 0) {q : Σ _ : τ ⊕ Fin 2, stdSimplex ℝ (Fin 4)}
    (he : Quot.mk K.Glued ⟨.inr i, x⟩ = Quot.mk K.Glued q) :
    ∃ j, q = ⟨.inr j, x⟩ ∧ (j = i ∨ (x : Fin 4 → ℝ) 3 = 0) := by
  refine mem_of_mk_eq (S := {q | ∃ j, q = ⟨.inr j, x⟩ ∧ (j = i ∨ (x : Fin 4 → ℝ) 3 = 0)})
    ?_ ⟨i, rfl, Or.inl rfl⟩ he
  rintro _ ⟨j, rfl, hj⟩ ⟨s, y⟩ ⟨a, ha, hs, hc⟩
  obtain rfl : a = 3 := by_contra fun h3 ↦ hx a h3 ha
  obtain ⟨j', hp, hm⟩ : ∃ j', K.partner (.inr j, 3) = (.inr j', 3) ∧
      K.vertexMap (.inr j, 3) = 1 := by
    fin_cases j
    · exact ⟨1, h.1, h.2.1⟩
    · refine ⟨0, ?_, ?_⟩
      · change K.partner (.inr 1, 3) = _
        rw [← h.1, K.partner_partner]
      · change K.vertexMap (.inr 1, 3) = 1
        rw [← h.1, K.vertexMap_partner, h.2.1, inv_one]
  refine ⟨j', Sigma.ext (by simpa [hp] using hs.symm) (heq_of_eq ?_), Or.inr ha⟩
  ext c
  simpa [hm] using hc c

include h in
/-- The bipyramid map is injective off the boundary and keeps it apart from the outer spine. -/
theorem bipyramidMap_interior :
    (∀ u ∈ model.solid \ frontier model.solid, ∀ v ∈ model.solid,
      bipyramidMap K u = bipyramidMap K v → u = v) ∧
    Disjoint (outerSpine K) (bipyramidMap K '' (model.solid \ frontier model.solid)) := by
  have hint : ∀ u ∈ model.solid \ frontier model.solid, ∃ i, ∃ x : stdSimplex ℝ (Fin 4),
      bipyramidMap K u = Quot.mk _ ⟨.inr i, x⟩ ∧ (x : Fin 4 → ℝ) = twoCoords u ∘ twoLabel i ∧
        twoCoords u (twoMissing i) = 0 ∧ ∀ c, c ≠ 3 → (x : Fin 4 → ℝ) c ≠ 0 := by
    rintro u ⟨hu, huf⟩
    obtain ⟨⟨hw, hz⟩, hc⟩ := isWeight_twoCoords hu
    obtain ⟨i, hi⟩ : ∃ i, twoCoords u (twoMissing i) = 0 :=
      hz.elim (fun h3 ↦ ⟨1, h3⟩) fun h4 ↦ ⟨0, h4⟩
    refine ⟨i, ⟨_, twoPoint_mem hu hi⟩, ?_, rfl, hi, fun c hc3 h0 ↦ huf ?_⟩
    · rw [bipyramidMap_eq h hu hi]
      exact K.pointIn_of_mem _ _
    · exact (twoSide.mem_frontier u hu).2 ⟨twoLabel i c, label_mem.1 i c hc3, h0⟩
  constructor
  · intro u hu v hv he
    obtain ⟨i, x, hux, hx, hi, hpos⟩ := hint u hu
    obtain ⟨⟨hw, hz⟩, hc⟩ := isWeight_twoCoords hv
    obtain ⟨⟨hw', hz'⟩, hc'⟩ := isWeight_twoCoords hu.1
    obtain ⟨i', hi'⟩ : ∃ i, twoCoords v (twoMissing i) = 0 :=
      hz.elim (fun h3 ↦ ⟨1, h3⟩) fun h4 ↦ ⟨0, h4⟩
    rw [hux, bipyramidMap_eq h hv hi', K.pointIn_of_mem _ (twoPoint_mem hv hi')] at he
    obtain ⟨j, hj, hji⟩ := eq_or_swap_of_mk_eq h hpos he
    obtain ⟨rfl, hxy⟩ : i' = j ∧ twoCoords v ∘ twoLabel i' = (x : Fin 4 → ℝ) := by
      simp only [Sigma.mk.injEq, Sum.inr.injEq, heq_eq_eq] at hj
      exact ⟨hj.1, congrArg Subtype.val hj.2⟩
    rw [← hc, ← hc']
    refine congrArg combine (funext fun n ↦ ?_)
    have := fun c ↦ congrFun (hx ▸ hxy) c
    have h0 := this 0
    have h1 := this 1
    have h2 := this 2
    have h3 := this 3
    rw [hx] at hji
    fin_cases i <;> fin_cases i' <;> fin_cases n <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hi' hji h0 h1 h2 h3 ⊢ <;>
      simp [twoLabel, twoMissing] at hi hi' hji h0 h1 h2 h3 ⊢ <;> linarith
  · rw [Set.disjoint_left]
    intro z hz hmem
    obtain ⟨u, hu, rfl⟩ := hmem
    obtain ⟨t, ht⟩ := mem_iUnion.1 hz
    obtain ⟨y, hy, hyz⟩ := ht
    obtain ⟨i, x, hux, -, -, hpos⟩ := hint u hu
    rw [hux, K.pointIn_of_mem _ hy.1] at hyz
    obtain ⟨j, hj, -⟩ := eq_or_swap_of_mk_eq h hpos hyz.symm
    simp at hj

include h in
/-- The spine is the outer spine with the spine of two tetrahedra in the bipyramid. -/
theorem spineSet_two : K.spineSet = outerSpine K ∪ bipyramidMap K '' twoSide.spine := by
  rw [spineSet_eq_iUnion]
  refine subset_antisymm (iUnion_subset ?_) (union_subset ?_ ?_)
  · rintro (t | i)
    · exact subset_union_of_subset_left
        (subset_iUnion (fun t ↦ K.pointIn (.inl t) '' butterflySet) t) _
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, hm, ht, rfl⟩ := exists_weight (label_spec.1 i) hx
      have hb : w ∈ blockSet twoSide.B := ⟨hw, twoMissing i, label_mem.2.1 i, hm⟩
      refine Or.inr ⟨combine w, twoSide.combine_mem_spine hb ht, ?_⟩
      have hc : twoCoords (combine w) = w := twoSide.coord_combine w hb
      rw [bipyramidMap_eq h (combine_mem_solid hw) (i := i) (by rw [hc]; exact hm), hc]
  · exact iUnion_subset fun t ↦
      subset_iUnion (fun t ↦ K.pointIn t '' butterflySet) (.inl t)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hs, ht⟩ := (twoSide.mem_spine v).1 hv
    obtain ⟨⟨hw, hz⟩, -⟩ := isWeight_twoCoords hs
    obtain ⟨i, hi⟩ : ∃ i, twoCoords v (twoMissing i) = 0 :=
      hz.elim (fun h3 ↦ ⟨1, h3⟩) fun h4 ↦ ⟨0, h4⟩
    rw [bipyramidMap_eq h hs hi]
    exact mem_iUnion.2 ⟨.inr i, _, comp_mem_butterflySet (label_spec.1 i) hw hi ht, rfl⟩

/-- The map of the glued space of the two tetrahedra to that of the three. -/
def moveMap : K.space → L.space :=
  Quot.lift (toThree L) fun _ _ ↦ toThree_respects h

/-- The map is injective. -/
theorem injective_moveMap : Function.Injective (moveMap h) := by
  refine Function.LeftInverse.injective
    (g := Quot.lift (toTwo K) fun _ _ ↦ toTwo_respects h) fun z ↦ ?_
  induction z using Quot.ind with
  | mk p => exact toTwo_toThree h p

/-- The map on a tetrahedron outside the move. -/
theorem moveMap_inl (t : τ) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    moveMap h (K.pointIn (.inl t) x) = L.pointIn (.inl t) x := by
  rw [K.pointIn_of_mem _ hx, L.pointIn_of_mem _ hx]
  rfl

/-- The map on the bipyramid reads it in the second triangulation. -/
theorem moveMap_bipyramidMap {v : Fin 3 → ℝ} (hv : v ∈ model.solid) {k : Fin 3}
    (hk : threeCoords v (threeMissing k) = 0) :
    moveMap h (bipyramidMap K v) = L.pointIn (.inr k) (threeCoords v ∘ threeLabel k) := by
  obtain ⟨⟨hw, hz⟩, hc⟩ := isWeight_twoCoords hv
  obtain ⟨⟨hu, -⟩, -⟩ := isWeight_threeCoords hv
  obtain ⟨i, hi⟩ : ∃ i, twoCoords v (twoMissing i) = 0 :=
    hz.elim (fun h3 ↦ ⟨1, h3⟩) fun h4 ↦ ⟨0, h4⟩
  have hd : dCoord v = twoCoords v 2 -
      min (twoCoords v 0) (min (twoCoords v 1) (twoCoords v 2)) := by
    rw [← dCoord_combine, hc]
  set m := min (twoCoords v 0) (min (twoCoords v 1) (twoCoords v 2)) with hm
  have h0 : v 0 = twoCoords v 0 - twoCoords v 2 := by simp [twoCoords]
  have h1 : v 1 = twoCoords v 1 - twoCoords v 2 := by simp [twoCoords]
  have h2 : v 2 = twoCoords v 3 - twoCoords v 4 := by
    rcases le_total 0 (v 2) with h' | h' <;> simp [twoCoords, h']
  have hs := hw.2
  simp only [Fin.sum_univ_five] at hs
  have hcoords : threeCoords v = ![twoCoords v 0 - m, twoCoords v 1 - m, twoCoords v 2 - m,
      twoCoords v 3 + 3 / 2 * m, twoCoords v 4 + 3 / 2 * m] := by
    funext n
    fin_cases n <;> simp [threeCoords, hd] <;> linarith
  have hle : m ≤ twoCoords v 0 ∧ m ≤ twoCoords v 1 ∧ m ≤ twoCoords v 2 :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  let x : stdSimplex ℝ (Fin 4) := ⟨_, twoPoint_mem hv hi⟩
  have hx : ∀ j : Fin 3, (x : Fin 4 → ℝ) j.castSucc = twoCoords v (threeMissing j) := fun j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hmk : twoCoords v (threeMissing k) = m := by
    rw [hcoords] at hk
    fin_cases k <;> simp [threeMissing] at hk ⊢ <;> linarith
  have hleast : ∀ j : Fin 3, (x : Fin 4 → ℝ) k.castSucc ≤ (x : Fin 4 → ℝ) j.castSucc := fun j ↦ by
    rw [hx, hx, hmk]
    fin_cases j
    exacts [hle.1, hle.2.1, hle.2.2]
  rw [bipyramidMap_eq h hv hi, K.pointIn_of_mem _ (twoPoint_mem hv hi)]
  change toThree L ⟨.inr i, x⟩ = _
  rw [toThree_eq h i k x hleast]
  have : threeCoords v ∘ threeLabel k = (Bipyramidal.newPoint i k x hleast : Fin 4 → ℝ) := by
    funext c
    have hxc : ∀ c, (x : Fin 4 → ℝ) c = twoCoords v (twoLabel i c) := fun _ ↦ rfl
    rw [Bipyramidal.newPoint_apply, Function.comp_apply, hcoords]
    simp only [hxc]
    fin_cases i <;> fin_cases k <;> fin_cases c <;>
      simp [threeLabel, threeMissing, twoLabel, twoMissing] at hmk hi ⊢ <;> linarith
  rw [this]
  exact (L.pointIn_of_mem _ _).symm

/-- The spine of the three tetrahedra comes from the outer spine and the bipyramid. -/
theorem spineSet_three :
    L.spineSet = moveMap h '' (outerSpine K ∪ bipyramidMap K '' threeSide.spine) := by
  rw [spineSet_eq_iUnion]
  refine subset_antisymm (iUnion_subset ?_) ?_
  · rintro (t | k) _ ⟨x, hx, rfl⟩
    · exact ⟨_, Or.inl (mem_iUnion.2 ⟨t, x, hx, rfl⟩), moveMap_inl h t hx.1⟩
    · obtain ⟨w, hw, hm, ht, rfl⟩ := exists_weight (label_spec.2 k) hx
      have hb : w ∈ blockSet threeSide.B := ⟨hw, threeMissing k, label_mem.2.2 k, hm⟩
      have hc : threeCoords (combine w) = w := threeSide.coord_combine w hb
      refine ⟨_, Or.inr ⟨combine w, threeSide.combine_mem_spine hb ht, rfl⟩, ?_⟩
      rw [moveMap_bipyramidMap h (combine_mem_solid hw) (k := k) (by rw [hc]; exact hm), hc]
  · rintro _ ⟨_, hz | ⟨v, hv, rfl⟩, rfl⟩
    · obtain ⟨t, x, hx, rfl⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨.inl t, x, hx, (moveMap_inl h t hx.1).symm⟩
    · obtain ⟨hs, ht⟩ := (threeSide.mem_spine v).1 hv
      obtain ⟨⟨hw, hz⟩, -⟩ := isWeight_threeCoords hs
      obtain ⟨k, hk⟩ : ∃ k, threeCoords v (threeMissing k) = 0 := by
        rcases hz with h' | h' | h'
        exacts [⟨0, h'⟩, ⟨1, h'⟩, ⟨2, h'⟩]
      rw [moveMap_bipyramidMap h hs hk]
      exact mem_iUnion.2 ⟨.inr k, _, comp_mem_butterflySet (label_spec.2 k) hw hk ht, rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Finite τ]

include h in
/-- Realised spines on the two sides of a move differ by the two moves of spines. -/
theorem IsMove23.isSpineMove {R : K.space → E} {R' : L.space → F} {P : SimplicialComplex ℝ E}
    {P' : SimplicialComplex ℝ F} (hR : K.IsSpineRealisation R P)
    (hR' : L.IsSpineRealisation R' P') :
    IsSpineMoveTwoThree P P' ∧ IsSpineMoveThreeTwo P' P := by
  obtain ⟨hφ, hO⟩ := bipyramidMap_interior h
  have htwo := spineSet_two h
  have hthree := spineSet_three h
  have hR₂ : InjOn R (outerSpine K ∪ bipyramidMap K '' twoSide.spine) := htwo ▸ hR.injOn
  have hR₃ : InjOn (R' ∘ moveMap h) (outerSpine K ∪ bipyramidMap K '' threeSide.spine) :=
    (hR'.injOn.mono hthree.ge).comp (injective_moveMap h).injOn (mapsTo_image _ _)
  have hP : P.space = R '' (outerSpine K ∪ bipyramidMap K '' twoSide.spine) := by
    rw [← htwo, hR.image_eq]
  have hP' : P'.space = (R' ∘ moveMap h) ''
      (outerSpine K ∪ bipyramidMap K '' threeSide.spine) := by
    rw [image_comp, ← hthree, hR'.image_eq]
  have hψ' : ∀ t : τ, IsPiecewiseAffineOn ((R' ∘ moveMap h) ∘ K.pointIn (.inl t)) butterflySet :=
    fun t ↦ (hR'.isPiecewiseAffineOn (.inl t)).congr fun x hx ↦ by
      simp only [Function.comp_apply, moveMap_inl h t hx.1]
  have hS : IsPiecewiseAffineOn (R ∘ bipyramidMap K) twoSide.spine := by
    refine isPiecewiseAffineOn_spine twoSide label_spec.1 (fun v hv ↦ ?_)
      (J := fun i x ↦ R (K.pointIn (.inr i) x)) (fun i ↦ hR.isPiecewiseAffineOn _)
      fun i v hv hi ↦ congrArg R (bipyramidMap_eq h ((twoSide.mem_spine v).1 hv).1 hi)
    exact (isWeight_twoCoords ((twoSide.mem_spine v).1 hv).1).1.2.elim
      (fun h3 ↦ ⟨1, h3⟩) fun h4 ↦ ⟨0, h4⟩
  have hT : IsPiecewiseAffineOn ((R' ∘ moveMap h) ∘ bipyramidMap K) threeSide.spine := by
    refine isPiecewiseAffineOn_spine threeSide label_spec.2 (fun v hv ↦ ?_)
      (J := fun k x ↦ R' (L.pointIn (.inr k) x)) (fun k ↦ hR'.isPiecewiseAffineOn _)
      fun k v hv hk ↦ congrArg R' (moveMap_bipyramidMap h ((threeSide.mem_spine v).1 hv).1 hk)
    rcases (isWeight_threeCoords ((threeSide.mem_spine v).1 hv).1).1.2 with h' | h' | h'
    exacts [⟨0, h'⟩, ⟨1, h'⟩, ⟨2, h'⟩]
  exact ⟨⟨model, isSpineExchange_of_realisations hφ threeSide_B hO
      (fun _ ↦ isCompactPolyhedron_butterflySet) rfl hP hP' hR₂ hR₃
      (fun t ↦ hR.isPiecewiseAffineOn _) hψ' hS hT⟩,
    ⟨model, isSpineExchange_of_realisations hφ twoSide_B hO
      (fun _ ↦ isCompactPolyhedron_butterflySet) rfl hP' hP hR₃ hR₂
      hψ' (fun t ↦ hR.isPiecewiseAffineOn _) hT hS⟩⟩

end Move

/-- Realised dual spines on the two sides of a 2–3 move up to isomorphism differ by the two moves
of spines. -/
theorem IsTwoThreeMove.isSpineMove [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {σ' : Type}
    [Finite σ] {A : TetrahedralGluing σ} {B : TetrahedralGluing σ'} (h : A.IsTwoThreeMove B)
    {R : A.space → E} {R' : B.space → F} {P : SimplicialComplex ℝ E} {P' : SimplicialComplex ℝ F}
    (hR : A.IsSpineRealisation R P) (hR' : B.IsSpineRealisation R' P') :
    IsSpineMoveTwoThree P P' ∧ IsSpineMoveThreeTwo P' P := by
  obtain ⟨τ, K₀, L₀, hm, hA, hB⟩ := h
  obtain ⟨e, -⟩ := id hA
  have : Finite (τ ⊕ Fin 2) := Finite.of_equiv σ e
  have : Finite τ := Finite.of_injective Sum.inl (Sum.inl_injective (β := Fin 2))
  obtain ⟨R₀, hR₀⟩ := hA.symm.exists_realisation hR
  obtain ⟨R₀', hR₀'⟩ := hB.symm.exists_realisation hR'
  exact IsMove23.isSpineMove hm hR₀ hR₀'

end TetrahedralGluing
