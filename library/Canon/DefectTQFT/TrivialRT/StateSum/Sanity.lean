import Canon.DefectTQFT.TrivialRT.StateSum
import Canon.Lemmas.DefectTQFT.Bord.Validity
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.StateSum
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of the state sum of the trivial Reshetikhin–Turaev theory

* A sphere with the trivial algebra in the three-sphere separates two balls: its value is
  `φ² φ'² ψ⁴`, every insertion to twice the Euler characteristic of its stratum.
* A disc with its boundary on the end of the bordism has `ψ` to the power two.
* Of two triangles with a common edge the one with the smaller opposite vertex gives the
  insertion of the edge.
* In a commutative algebra the weight of a triangle is symmetric in its three edges.
* The state sum of a decorated bordism does not depend on the decoration, in particular not on
  the turns and on the triangles chosen at the vertices inside surfaces.
* A knot without surfaces at it, labelled by a space of dimension `d`, has the value `d`: the
  complement has Euler characteristic zero.
-/

noncomputable section

namespace DefectTQFT.StateSumSanity

open Finset
open scoped TensorProduct

variable {k : Type} [Field k]

/-- Vector spaces are the labels of lines without sheets. -/
def spaceLine (φ : kˣ) (d : ℕ) : LineMultimodule k where
  size := 0
  sheet i := i.elim0
  bulk := φ
  bulk_eq i := i.elim0
  after_eq i := i.elim0
  carrier := Fin d → k
  act i := i.elim0
  act_one i := i.elim0
  act_mul i := i.elim0
  act_comm i := i.elim0
  rotate _ _ := LinearEquiv.refl k _
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act _ _ i := i.elim0

/-- The ground field as a surface algebra. -/
def unitAlgebra (k : Type) [Field k] : SurfaceAlgebra k where
  carrier := k
  frobenius :=
    { counit := LinearMap.id
      copairing := 1 ⊗ₜ 1
      isBimoduleCentral := fun w => by
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        conv_lhs => rw [show w = w • (1 : k) by simp, TensorProduct.smul_tmul]
        simp
      lid_rTensor_copairing := by simp
      rid_lTensor_copairing := by simp
      counit_mul_comm := fun x y => by simp [mul_comm] }
  mul_copairing := by simp

/-- The trivial algebra with an insertion, between two regions. -/
def scalarSurface (c a b : kˣ) : SurfaceLabel k where
  toSurfaceAlgebra := unitAlgebra k
  euler :=
    { val := ⟨(c : k), Subalgebra.mem_center_iff.2 fun x => mul_comm (G := k) x _⟩
      inv := ⟨((c⁻¹ : kˣ) : k), Subalgebra.mem_center_iff.2 fun x => mul_comm (G := k) x _⟩
      val_inv := Subtype.ext (Units.mul_inv c)
      inv_val := Subtype.ext (Units.inv_mul c) }
  source := a
  target := b

theorem eulerPow_scalarSurface (c a b : kˣ) (n : ℤ) :
    GraphChoices.eulerPow (scalarSurface c a b) n = (((c ^ n : kˣ) : k)) := by
  let f : (Subalgebra.center k (scalarSurface c a b).carrier)ˣ →* kˣ :=
    Units.map (show Subalgebra.center k (scalarSurface c a b).carrier →* k from
      (Subalgebra.center k (scalarSurface c a b).carrier).val.toMonoidHom)
  have h : f (scalarSurface c a b).euler = c := Units.ext rfl
  change ((f ((scalarSurface c a b).euler ^ n) : kˣ) : k) = _
  rw [map_zpow, h]

/-- The boundary of the four-simplex `01234`, the boundary of its facet `0123` being a surface. -/
def sphereInS3Label (c a b : kˣ) (s : Finset ℕ) : Option (Σ i, trivialRTLabel k i) :=
  if s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4 then
    some (if s ⊆ range 4 then
      if s.card = 4 then regionLabel a else ⟨2, scalarSurface c a b⟩
    else regionLabel b)
  else none

theorem sphereInS3Label_eq_surface {c a b : kˣ} {s : Finset ℕ} {σ : SurfaceLabel k}
    (h : sphereInS3Label c a b s = some ⟨2, σ⟩) :
    σ = scalarSurface c a b ∧ s ⊆ range 4 ∧ s.Nonempty ∧ s.card ≤ 3 := by
  unfold sphereInS3Label at h
  split_ifs at h with h0 h1 h2
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
  · obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 (Option.some_inj.1 h)
    exact ⟨(eq_of_heq h).symm, h1, h0.2.1, by omega⟩
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])

theorem sphereInS3Label_surface (c a b : kˣ) {s : Finset ℕ} (h : s ⊆ range 4) (h0 : s.Nonempty)
    (h3 : s.card ≤ 3) : sphereInS3Label c a b s = some ⟨2, scalarSurface c a b⟩ := by
  rw [sphereInS3Label, if_pos ⟨h.trans (range_mono (by norm_num)), h0, by omega⟩, if_pos h,
    if_neg (show s.card ≠ 4 by omega)]

/-- This complex. -/
def sphereInS3 (c a b : kˣ) : StratifiedComplex (trivialRTLabel k) 0 where
  label := sphereInS3Label c a b
  label_empty := if_neg fun h => by simpa using h.2.1
  finite_faces := (range 5).powerset.finite_toSet.subset fun s hs => by
    simp only [Set.mem_ofPred_eq, sphereInS3Label] at hs
    by_cases h : s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4
    · exact mem_powerset.2 h.1
    · simp [if_neg h] at hs
  isSome_of_subset s t hs hts ht := by
    simp only [sphereInS3Label] at hs ⊢
    by_cases h : s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4
    · rw [if_pos ⟨hts.trans h.1, ht, (card_le_card hts).trans h.2.2⟩]
      rfl
    · simp [if_neg h] at hs
  card_le s x hx := by
    simp only [sphereInS3Label] at hx
    split_ifs at hx with h h1 h2
    · obtain rfl := Option.some_inj.1 hx
      change s.card + 0 ≤ 3 + 1
      omega
    · obtain rfl := Option.some_inj.1 hx
      change s.card + 0 ≤ 2 + 1
      omega
    · obtain rfl := Option.some_inj.1 hx
      change s.card + 0 ≤ 3 + 1
      omega
  orient _ := 1
  orient_eq_one _ _ := rfl

variable (c a b : kˣ)

instance : IsEmpty (LineCell (sphereInS3 c a b)) := ⟨fun e => by
  have h : sphereInS3Label c a b e.cell = some ⟨1, e.label⟩ := e.label_eq
  unfold sphereInS3Label at h
  split_ifs at h <;> exact absurd (congrArg Sigma.fst (Option.some_inj.1 h))
    (by simp [regionLabel])⟩

instance : IsEmpty (PointVertex (sphereInS3 c a b)) := ⟨fun z => by
  have h : sphereInS3Label c a b {z.1.1} = some ⟨0, z.1.2⟩ := z.2
  unfold sphereInS3Label at h
  split_ifs at h <;> exact absurd (congrArg Sigma.fst (Option.some_inj.1 h))
    (by simp [regionLabel])⟩

/-- The four triangles. -/
abbrev triangles : Finset (Finset ℕ) := (range 4).powersetCard 3

/-- The surface cells are the four triangles. -/
def triangleEquiv : SurfaceCell (sphereInS3 c a b) ≃ {s // s ∈ triangles} where
  toFun t := ⟨t.cell, mem_powersetCard.2
    ⟨(sphereInS3Label_eq_surface t.label_eq).2.1, t.card_eq⟩⟩
  invFun s := SurfaceCell.mk s.1 (scalarSurface c a b)
    (sphereInS3Label_surface c a b (mem_powersetCard.1 s.2).1
      (card_pos.1 (by rw [(mem_powersetCard.1 s.2).2]; norm_num)) (mem_powersetCard.1 s.2).2.le)
    (mem_powersetCard.1 s.2).2
  left_inv _ := SurfaceCell.ext_cell rfl
  right_inv _ := rfl

theorem label_triangle (t : SurfaceCell (sphereInS3 c a b)) : t.label = scalarSurface c a b :=
  (sphereInS3Label_eq_surface t.label_eq).1

theorem surfaceVertex_eq (z : SurfaceVertex (sphereInS3 c a b)) :
    z.1.1 < 4 ∧ z.1.2 = scalarSurface c a b :=
  ⟨mem_range.1 ((sphereInS3Label_eq_surface z.2).2.1 (mem_singleton_self _)),
    (sphereInS3Label_eq_surface z.2).1⟩

/-- The triangle without the vertex `v + 1`, counted modulo `4`. -/
def anchorCell (v : ℕ) : Finset ℕ :=
  (range 4).erase ((v + 1) % 4)

theorem anchorCell_mem (v : ℕ) : anchorCell v ∈ triangles :=
  mem_powersetCard.2 ⟨erase_subset _ _, by
    rw [anchorCell, card_erase_of_mem (mem_range.2 (Nat.mod_lt _ (by norm_num))), card_range]⟩

/-- The choices. -/
def sphereChoices : GraphChoices (sphereInS3 c a b) :=
  (isEmptyElim, isEmptyElim, fun z => (triangleEquiv c a b).symm ⟨_, anchorCell_mem z.1.1⟩,
    isEmptyElim)

/-- The choices fit together. -/
theorem exists_decoration (M N : StratifiedComplex (trivialRTLabel k) 1) (fi fo : ℕ → ℕ)
    (μ : ObjectMarking M) (ν : ObjectMarking N) :
    ∃ d : Decoration (sphereInS3 c a b) fi fo μ ν, d.1 = sphereChoices c a b := by
  refine ⟨⟨sphereChoices c a b, fun e => isEmptyElim e, fun z => ⟨?_, ?_⟩,
    fun _ _ _ _ _ e => isEmptyElim e, fun e => isEmptyElim e, fun e => isEmptyElim e,
    fun z => isEmptyElim z⟩, rfl⟩
  · obtain ⟨hz, -⟩ := surfaceVertex_eq c a b z
    exact mem_erase.2 ⟨by omega, mem_range.2 hz⟩
  · exact (surfaceVertex_eq c a b z).2.symm

/-- No ends. -/
abbrev noEnd (k : Type) [Field k] : StratifiedComplex (trivialRTLabel k) 1 :=
  StratifiedComplex.empty _ 1

instance : IsEmpty (SurfaceCell (noEnd k)) :=
    ⟨fun t => by simpa [noEnd, StratifiedComplex.empty] using t.label_eq⟩

instance : IsEmpty (LineCell (noEnd k)) :=
    ⟨fun t => by simpa [noEnd, StratifiedComplex.empty] using t.label_eq⟩

theorem simplexWeight_noEnd (s : Finset ℕ) :
    simplexWeight (noEnd k) (noEnd k) id id s = 2 :=
  if_neg (by simp [StratifiedComplex.faces, StratifiedComplex.empty])

/-- Each triangle carries one anchored vertex, so `ψ` enters it to the fourth power. -/
theorem triangleExponent_eq (t : SurfaceCell (sphereInS3 c a b)) :
    (sphereChoices c a b).triangleExponent (noEnd k) (noEnd k) id id t = 4 := by
  have key : ∀ s ∈ triangles, ∃ v < 4, anchorCell v = s ∧ ∀ w < 4, anchorCell w = s → w = v := by
    unfold triangles anchorCell; decide +kernel
  obtain ⟨v, hv, hvs, huniq⟩ := key t.cell (triangleEquiv c a b t).2
  let z₀ : SurfaceVertex (sphereInS3 c a b) := ⟨(v, scalarSurface c a b),
    sphereInS3Label_surface c a b (by simpa using hv) (singleton_nonempty v) (by simp)⟩
  rw [GraphChoices.triangleExponent, finsum_eq_single _ z₀ fun z hz => ?_]
  · rw [if_pos (show (sphereChoices c a b).anchor z₀ = t from SurfaceCell.ext_cell hvs),
      simplexWeight_noEnd]
    norm_num
  · refine if_neg fun h => hz (Subtype.ext (Prod.ext ?_ (surfaceVertex_eq c a b z).2))
    exact huniq _ (surfaceVertex_eq c a b z).1 (congrArg SurfaceCell.cell h)

/-- A product of powers of one element. -/
theorem prod_zpow_const {G : Type*} [CommGroup G] {ι : Type*} (x : G) (f : ι → ℤ) (s : Finset ι) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add]

/-- The simplices in the regions. -/
abbrev regionSimplices : Finset (Finset ℕ) :=
  (range 5).powerset.filter fun s => s.card ≤ 4 ∧ (4 ∈ s ∨ s.card = 4)

theorem regionWeight_eq :
    (sphereChoices c a b).regionWeight (noEnd k) (noEnd k) id id =
      ((a ^ 2 * b ^ 2 : kˣ) : k) := by
  let e : {s // s ∈ regionSimplices} ≃ {p : Finset ℕ × kˣ //
      (sphereInS3 c a b).label p.1 = some (regionLabel p.2)} :=
    { toFun := fun s => ⟨(s.1, if s.1 ⊆ range 4 then a else b), by
        have hs := mem_filter.1 s.2
        have hne : s.1.Nonempty := hs.2.2.elim (fun h => ⟨4, h⟩) fun h => card_pos.1 (by omega)
        change sphereInS3Label c a b s.1 = _
        rw [sphereInS3Label, if_pos ⟨mem_powerset.1 hs.1, hne, hs.2.1⟩]
        by_cases h4 : s.1 ⊆ range 4
        · rw [if_pos h4, if_pos (hs.2.2.resolve_left fun h => by simpa using h4 h), if_pos h4]
        · rw [if_neg h4, if_neg h4]⟩
      invFun := fun p => ⟨p.1.1, by
        have h : sphereInS3Label c a b p.1.1 = _ := p.2
        unfold sphereInS3Label at h
        split_ifs at h with h0 h1 h2
        · exact mem_filter.2 ⟨mem_powerset.2 h0.1, h0.2.2, Or.inr h2⟩
        · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
        · refine mem_filter.2 ⟨mem_powerset.2 h0.1, h0.2.2, Or.inl ?_⟩
          by_contra h4
          exact h1 fun x hx => mem_range.2 (by
            have := mem_range.1 (h0.1 hx)
            have : x ≠ 4 := fun hx4 => h4 (hx4 ▸ hx)
            omega)⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl (by
        have h : sphereInS3Label c a b p.1.1 = _ := p.2
        unfold sphereInS3Label at h
        dsimp only
        split_ifs at h ⊢ with h0 h1 h2
        · exact ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_inj.1 h)).2)
        · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
        · exact ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_inj.1 h)).2))) }
  rw [GraphChoices.regionWeight, ← finprod_comp_equiv e, finprod_eq_prod_of_fintype]
  simp only [simplexWeight_noEnd, e, Equiv.coe_fn_mk]
  rw [← Units.coe_prod, prod_coe_sort regionSimplices
    (fun s => (if s ⊆ range 4 then a else b) ^ ((-1 : ℤ) ^ s.card * 2))]
  refine congrArg Units.val ?_
  simp only [ite_pow]
  rw [prod_ite, prod_zpow_const a, prod_zpow_const b,
    show ∑ s ∈ regionSimplices.filter (fun s => s ⊆ range 4), ((-1 : ℤ) ^ s.card * 2) = 2 by
      decide +kernel,
    show ∑ s ∈ regionSimplices.filter (fun s => ¬ s ⊆ range 4), ((-1 : ℤ) ^ s.card * 2) = 2 by
      decide +kernel]
  rfl

theorem rank_scalarSurface : (scalarSurface c a b).rank = 1 :=
  Module.finrank_self k

theorem rank_label (t : SurfaceCell (sphereInS3 c a b)) : t.label.rank = 1 := by
  rw [label_triangle]
  exact rank_scalarSurface c a b

/-- The basis vector of the trivial algebra, as a scalar. -/
def basisScalar : k := (scalarSurface c a b).vec 0

/-- The coordinate of one. -/
def coordScalar : k := (scalarSurface c a b).coord 0 (1 : k)

theorem coord_apply (r : k) :
    (scalarSurface c a b).coord 0 r = r * coordScalar c a b := by
  have h : (scalarSurface c a b).coord 0 (r • (1 : k)) =
    r • (scalarSurface c a b).coord 0 (1 : k) :=
    map_smul _ _ _
  simpa [coordScalar] using h

theorem basisScalar_mul : basisScalar c a b * coordScalar c a b = 1 := by
  rw [← coord_apply, basisScalar]
  simp only [SurfaceAlgebra.vec, SurfaceAlgebra.coord,
    dif_pos (show 0 < (scalarSurface c a b).rank by rw [rank_scalarSurface]; norm_num)]
  exact (Module.Basis.coord_apply _ _ _).trans (by simp)

theorem copairingVec_zero :
    (scalarSurface c a b).copairingVec 0 = coordScalar c a b := by
  change (scalarSurface c a b).coord 0 (1 : k) * (1 : k) = _
  exact mul_one _

variable (x : ∀ f : Flag (sphereInS3 c a b), Fin f.1.label.rank)

theorem flagIndex_eq_zero (t : SurfaceCell (sphereInS3 c a b)) {e : Finset ℕ} (he : e ⊆ t.cell)
    (hc : e.card = 2) : GraphChoices.flagIndex x t e = 0 := by
  rw [GraphChoices.flagIndex, dif_pos ⟨he, hc⟩]
  have := (x ⟨t, e, he, hc⟩).isLt
  have := rank_label c a b t
  dsimp only at *
  omega

theorem triangleWeight_eq (t : SurfaceCell (sphereInS3 c a b)) :
    (sphereChoices c a b).triangleWeight (noEnd k) (noEnd k) id id x t =
      ((c ^ (4 : ℤ) : kˣ) : k) * basisScalar c a b ^ 3 := by
  obtain ⟨s, rfl⟩ := (triangleEquiv c a b).symm.surjective t
  have hidx : ∀ i : Fin 3, GraphChoices.flagIndex x ((triangleEquiv c a b).symm s)
      (((triangleEquiv c a b).symm s).cell.erase
        (((triangleEquiv c a b).symm s).cell.orderEmbOfFin
          (SurfaceCell.card_eq ((triangleEquiv c a b).symm s)) i)) = 0 := fun i =>
    flagIndex_eq_zero c a b x _ (erase_subset _ _) (by
      rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _),
        show ((triangleEquiv c a b).symm s).cell.card = 3 from
          SurfaceCell.card_eq ((triangleEquiv c a b).symm s)])
  rw [GraphChoices.triangleWeight, triangleExponent_eq]
  simp only [hidx, if_pos (show (sphereInS3 c a b).orient ((triangleEquiv c a b).symm s).cell = 1
    from rfl)]
  change LinearMap.id (R := k) (GraphChoices.eulerPow (scalarSurface c a b) 4 *
    ((scalarSurface c a b).vec 0 * (scalarSurface c a b).vec 0 * (scalarSurface c a b).vec 0)) = _
  rw [eulerPow_scalarSurface]
  change _ * (basisScalar c a b * basisScalar c a b * basisScalar c a b) = _
  ring

theorem edgeWeight_eq (t t' : SurfaceCell (sphereInS3 c a b)) {e : Finset ℕ} (hc : e.card = 2)
    (he : e ⊆ t.cell) (he' : e ⊆ t'.cell) :
    GraphChoices.edgeWeight (noEnd k) (noEnd k) id id x t t' e =
      ((c ^ (-2 : ℤ) : kˣ) : k) * coordScalar c a b ^ 2 := by
  rw [GraphChoices.edgeWeight, flagIndex_eq_zero c a b x t he hc,
    flagIndex_eq_zero c a b x t' he' hc, simplexWeight_noEnd]
  obtain ⟨s, rfl⟩ := (triangleEquiv c a b).symm.surjective t
  change (scalarSurface c a b).coord 0 (GraphChoices.eulerPow (scalarSurface c a b) (-2) *
    (scalarSurface c a b).copairingVec 0) = _
  rw [eulerPow_scalarSurface, copairingVec_zero]
  refine (coord_apply c a b (((c ^ (-2 : ℤ) : kˣ) : k) * coordScalar c a b)).trans ?_
  ring

/-- The pairs of triangles at the six edges. -/
abbrev edgePairs : Finset (Finset ℕ × Finset ℕ × Finset ℕ) :=
  (triangles ×ˢ triangles ×ˢ (range 4).powersetCard 2).filter fun q =>
    q.2.2 ⊆ q.1 ∧ q.2.2 ⊆ q.2.1 ∧ (q.1 \ q.2.2).sum id < (q.2.1 \ q.2.2).sum id

theorem card_edgePairs : edgePairs.card = 6 := by
  decide +kernel

/-- **The value of a sphere in the three-sphere.** -/
theorem stateSum_sphereInS3 (cin cout : ObjectColouring (noEnd k)) :
    (sphereChoices c a b).stateSum id id cin cout = ((a ^ 2 * b ^ 2 * c ^ 4 : kˣ) : k) := by
  have : ∀ f : Flag (sphereInS3 c a b), Subsingleton (Fin f.1.label.rank) := fun f => by
    rw [rank_label]; infer_instance
  have : ∀ f : Flag (sphereInS3 c a b), Nonempty (Fin f.1.label.rank) := fun f =>
    ⟨⟨0, by rw [rank_label]; norm_num⟩⟩
  have : IsEmpty (Incidence (sphereInS3 c a b)) := ⟨fun i => isEmptyElim i.1⟩
  have : IsEmpty (GraphChoices.LineVertex (sphereInS3 c a b) (noEnd k) (noEnd k) id id) :=
    ⟨fun z => by
    have h : sphereInS3Label c a b {z.1.1} = some ⟨1, z.1.2⟩ := z.2.1
    unfold sphereInS3Label at h
    split_ifs at h <;>
      exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])⟩
  obtain ⟨x⟩ : Nonempty (∀ f : Flag (sphereInS3 c a b), Fin f.1.label.rank) := inferInstance
  let E : {q : SurfaceCell (sphereInS3 c a b) × SurfaceCell (sphereInS3 c a b) × Finset ℕ //
      q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
        (∃ σ, (sphereInS3 c a b).label q.2.2 = some ⟨2, σ⟩) ∧
        (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id} ≃ {q // q ∈ edgePairs} :=
    { toFun := fun q => ⟨(q.1.1.cell, q.1.2.1.cell, q.1.2.2), mem_filter.2 ⟨mem_product.2
        ⟨(triangleEquiv c a b q.1.1).2, mem_product.2 ⟨(triangleEquiv c a b q.1.2.1).2,
          mem_powersetCard.2 ⟨q.2.2.1.trans (mem_powersetCard.1 (triangleEquiv c a b q.1.1).2).1,
            q.2.1⟩⟩⟩, q.2.2.1, q.2.2.2.1, q.2.2.2.2.2⟩⟩
      invFun := fun q =>
        have h := mem_filter.1 q.2
        have h1 := mem_product.1 h.1
        have h2 := mem_product.1 h1.2
        ⟨((triangleEquiv c a b).symm ⟨q.1.1, h1.1⟩, (triangleEquiv c a b).symm ⟨q.1.2.1, h2.1⟩,
          q.1.2.2), (mem_powersetCard.1 h2.2).2, h.2.1, h.2.2.1,
          ⟨_, sphereInS3Label_surface c a b (mem_powersetCard.1 h2.2).1
            (card_pos.1 (by rw [(mem_powersetCard.1 h2.2).2]; norm_num))
            (by rw [(mem_powersetCard.1 h2.2).2]; norm_num)⟩, h.2.2.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext (SurfaceCell.ext_cell rfl)
        (Prod.ext (SurfaceCell.ext_cell rfl) rfl))
      right_inv := fun _ => rfl }
  have : Finite {q : SurfaceCell (sphereInS3 c a b) × SurfaceCell (sphereInS3 c a b) × Finset ℕ //
      q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
        (∃ σ, (sphereInS3 c a b).label q.2.2 = some ⟨2, σ⟩) ∧
        (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id} := Finite.of_equiv _ E.symm
  rw [GraphChoices.stateSum, regionWeight_eq, finsum_eq_single _ x fun y hy =>
      absurd (Subsingleton.elim y x) hy, finsum_unique]
  simp only [GraphChoices.surfaceEndWeight, GraphChoices.lineEndWeight, finprod_of_isEmpty,
    mul_one, triangleWeight_eq]
  rw [finprod_congr (g := fun _ => ((c ^ (-2 : ℤ) : kˣ) : k) * coordScalar c a b ^ 2) fun q :
      {q : SurfaceCell (sphereInS3 c a b) × SurfaceCell (sphereInS3 c a b) × Finset ℕ //
        q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
          (∃ σ, (sphereInS3 c a b).label q.2.2 = some ⟨2, σ⟩) ∧
          (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id} =>
    edgeWeight_eq c a b x q.1.1 q.1.2.1 q.2.1 q.2.2.1 q.2.2.2.1]
  let := Fintype.ofEquiv _ (triangleEquiv c a b).symm
  let := Fintype.ofEquiv _ E.symm
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, prod_const, prod_const, card_univ,
    card_univ, Fintype.card_congr (triangleEquiv c a b), Fintype.card_congr E, Fintype.card_coe,
    Fintype.card_coe, card_edgePairs, show triangles.card = 4 by decide]
  have h := basisScalar_mul c a b
  have hβ : (basisScalar c a b ^ 3) ^ 4 * (coordScalar c a b ^ 2) ^ 6 = 1 := by
    rw [← pow_mul, ← pow_mul, ← mul_pow, h, one_pow]
  have hc : ((c ^ (4 : ℤ) : kˣ) : k) ^ 4 * ((c ^ (-2 : ℤ) : kˣ) : k) ^ 6 = ((c ^ 4 : kˣ) : k) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_natCast]
    norm_num
  calc _ = ((a ^ 2 * b ^ 2 : kˣ) : k) *
        ((((c ^ (4 : ℤ) : kˣ) : k) ^ 4 * ((c ^ (-2 : ℤ) : kˣ) : k) ^ 6) *
        ((basisScalar c a b ^ 3) ^ 4 * (coordScalar c a b ^ 2) ^ 6)) := by ring
    _ = _ := by rw [hβ, hc, mul_one, ← Units.val_mul]

/-! ### A disc -/

/-- The labels of a triangle in a surface and of its faces. -/
def discLabel (c a b : kˣ) (m : ℕ) (s : Finset ℕ) : Option (Σ i, trivialRTLabel k i) :=
  if s ⊆ range 3 ∧ s.Nonempty ∧ s.card ≤ m then some ⟨2, scalarSurface c a b⟩ else none

theorem discLabel_eq {c a b : kˣ} {m : ℕ} {s : Finset ℕ} {x : Σ i, trivialRTLabel k i}
    (h : discLabel c a b m s = some x) :
    x = ⟨2, scalarSurface c a b⟩ ∧ s ⊆ range 3 ∧ s.Nonempty ∧ s.card ≤ m := by
  unfold discLabel at h
  split_ifs at h with h0
  exact ⟨(Option.some_inj.1 h).symm, h0⟩

/-- A disc (`d = 0`) or its boundary circle (`d = 1`). -/
def disc (c a b : kˣ) (d : ℕ) : StratifiedComplex (trivialRTLabel k) d where
  label := discLabel c a b (3 - d)
  label_empty := if_neg fun h => by simpa using h.2.1
  finite_faces := (range 3).powerset.finite_toSet.subset fun s hs => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    exact mem_powerset.2 (discLabel_eq hx).2.1
  isSome_of_subset s t hs hts ht := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨-, h1, -, h3⟩ := discLabel_eq hx
    rw [discLabel, if_pos ⟨hts.trans h1, ht, (card_le_card hts).trans h3⟩]
    rfl
  card_le s x hx := by
    obtain ⟨rfl, -, h2, h3⟩ := discLabel_eq hx
    have := card_pos.2 h2
    change s.card + d ≤ 2 + 1
    omega
  orient _ := 1
  orient_eq_one _ _ := rfl

instance (c a b : kˣ) (d : ℕ) : IsEmpty (LineCell (disc c a b d)) := ⟨fun e =>
  absurd (congrArg Sigma.fst (discLabel_eq e.label_eq).1) (by simp)⟩

instance (c a b : kˣ) : IsEmpty (PointVertex (disc c a b 0)) := ⟨fun z =>
  absurd (congrArg Sigma.fst (discLabel_eq z.2).1) (by simp)⟩

/-- The triangle. -/
def discCell : SurfaceCell (disc c a b 0) :=
  SurfaceCell.mk (range 3) (scalarSurface c a b)
    (show discLabel c a b 3 (range 3) = _ from if_pos ⟨subset_rfl, by decide, by decide⟩) rfl

theorem eq_discCell (t : SurfaceCell (disc c a b 0)) : t = discCell c a b :=
  SurfaceCell.ext_cell (eq_of_subset_of_card_le (discLabel_eq t.label_eq).2.1 (by
    have : t.cell.card + 0 = 3 := t.card_eq
    change (range 3).card ≤ t.cell.card
    rw [card_range]
    omega))

/-- The choices. -/
def discChoices : GraphChoices (disc c a b 0) :=
  (isEmptyElim, isEmptyElim, fun _ => discCell c a b, isEmptyElim)

/-- The basis indices on the boundary circle are all zero. -/
theorem colouring_eq_zero (col : ObjectColouring (disc c a b 1)) (s : SurfaceCell (disc c a b 1)) :
    (col.1 s : ℕ) = 0 := by
  have h : s.label = scalarSurface c a b :=
    eq_of_heq (Sigma.mk.inj_iff.1 (discLabel_eq s.label_eq).1).2
  have := (col.1 s).isLt
  have h1 : s.label.rank = 1 := by rw [h]; exact rank_scalarSurface c a b
  omega

theorem simplexWeight_disc {s : Finset ℕ} (hs : s ⊆ range 3) (h0 : s.Nonempty) (h2 : s.card ≤ 2) :
    simplexWeight (disc c a b 1) (noEnd k) id id s = 1 := by
  refine if_pos (Or.inl ⟨s, ?_, image_id⟩)
  rw [StratifiedComplex.mem_faces]
  change (discLabel c a b 2 s).isSome
  rw [discLabel, if_pos ⟨hs, h0, h2⟩]
  rfl

/-- The three vertices are anchored at the triangle. -/
theorem triangleExponent_disc :
    (discChoices c a b).triangleExponent (disc c a b 1) (noEnd k) id id (discCell c a b) = 5 := by
  let e : Fin 3 ≃ SurfaceVertex (disc c a b 0) := Equiv.ofBijective (fun i => ⟨((i : ℕ),
    scalarSurface c a b), if_pos ⟨singleton_subset_iff.2 (mem_range.2 i.isLt), singleton_nonempty _,
      by simp⟩⟩) ⟨fun i j h => Fin.ext (congrArg (fun z => z.1.1) h), fun z => by
        obtain ⟨hl, hs, -⟩ := discLabel_eq (c := c) (a := a) (b := b) z.2
        exact ⟨⟨z.1.1, mem_range.1 (singleton_subset_iff.1 hs)⟩, Subtype.ext (Prod.ext rfl
          (eq_of_heq (Sigma.mk.inj_iff.1 hl).2).symm)⟩⟩
  have hw : ∀ i : Fin 3, simplexWeight (disc c a b 1) (noEnd k) id id {(i : ℕ)} = 1 := fun i =>
    simplexWeight_disc c a b (singleton_subset_iff.2 (mem_range.2 i.isLt)) (singleton_nonempty _)
      (by simp)
  rw [GraphChoices.triangleExponent, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype,
    Fin.sum_univ_three]
  classical
  have hterm : ∀ i, (if (discChoices c a b).anchor (e i) = discCell c a b then
      simplexWeight (disc c a b 1) (noEnd k) id id {(e i).1.1} else (0 : ℤ)) = 1 := fun i =>
    (if_pos rfl).trans (hw i)
  rw [hterm, hterm, hterm]
  norm_num

/-- **The value of a disc** whose boundary lies on the incoming end. -/
theorem stateSum_disc (cin : ObjectColouring (disc c a b 1)) (cout : ObjectColouring (noEnd k)) :
    (discChoices c a b).stateSum id id cin cout =
      ((c ^ 2 : kˣ) : k) * basisScalar c a b ^ 3 := by
  classical
  have hrank : ∀ t : SurfaceCell (disc c a b 0), t.label.rank = 1 := fun t => by
    rw [eq_discCell c a b t]; exact rank_scalarSurface c a b
  have : ∀ f : Flag (disc c a b 0), Subsingleton (Fin f.1.label.rank) := fun f => by
    rw [hrank]; infer_instance
  obtain ⟨x⟩ : Nonempty (∀ f : Flag (disc c a b 0), Fin f.1.label.rank) :=
    ⟨fun f => ⟨0, by rw [hrank]; norm_num⟩⟩
  have : IsEmpty (Incidence (disc c a b 0)) := ⟨fun i => isEmptyElim i.1⟩
  have : IsEmpty (GraphChoices.LineVertex (disc c a b 0) (disc c a b 1) (noEnd k) id id) :=
    ⟨fun z => absurd (congrArg Sigma.fst (discLabel_eq z.2.1).1) (by simp)⟩
  have : IsEmpty {p : Finset ℕ × kˣ // (disc c a b 0).label p.1 = some (regionLabel p.2)} :=
    ⟨fun p => absurd (congrArg Sigma.fst (discLabel_eq p.2).1) (by simp [regionLabel])⟩
  have : IsEmpty {q : SurfaceCell (disc c a b 0) × SurfaceCell (disc c a b 0) × Finset ℕ //
      q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
        (∃ σ, (disc c a b 0).label q.2.2 = some ⟨2, σ⟩) ∧
        (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id} := ⟨fun q => by
    obtain ⟨-, -, -, -, h⟩ := q.2
    rw [eq_discCell c a b q.1.1, eq_discCell c a b q.1.2.1] at h
    exact lt_irrefl _ h⟩
  have hflag : ∀ e : Finset ℕ, e ⊆ range 3 → e.card = 2 →
      GraphChoices.flagIndex x (discCell c a b) e = 0 := fun e he hc => by
    have he' : e ⊆ (discCell c a b).cell ∧ e.card = 2 := ⟨he, hc⟩
    rw [GraphChoices.flagIndex, dif_pos he']
    exact Nat.lt_one_iff.1 ((x ⟨discCell c a b, e, he'⟩).isLt.trans_eq (rank_scalarSurface c a b))
  have htri : (discChoices c a b).triangleWeight (disc c a b 1) (noEnd k) id id x (discCell c a b) =
      ((c ^ (5 : ℤ) : kˣ) : k) * basisScalar c a b ^ 3 := by
    have hidx : ∀ i : Fin 3, GraphChoices.flagIndex x (discCell c a b) ((discCell c a b).cell.erase
        ((discCell c a b).cell.orderEmbOfFin (SurfaceCell.card_eq (discCell c a b)) i)) = 0 :=
      fun i => hflag _ (erase_subset _ _) (by
        rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _)]
        rfl)
    rw [GraphChoices.triangleWeight, triangleExponent_disc]
    simp only [hidx, if_pos (show (disc c a b 0).orient (discCell c a b).cell = 1 from rfl)]
    change LinearMap.id (R := k) (GraphChoices.eulerPow (scalarSurface c a b) 5 *
      ((scalarSurface c a b).vec 0 * (scalarSurface c a b).vec 0 *
        (scalarSurface c a b).vec 0)) = _
    rw [eulerPow_scalarSurface]
    change _ * (basisScalar c a b * basisScalar c a b * basisScalar c a b) = _
    ring
  let P := {q : SurfaceCell (disc c a b 1) × SurfaceCell (disc c a b 0) //
    q.1.cell.image id ⊆ q.2.cell}
  let e : {s // s ∈ (range 3).powersetCard 2} ≃ P :=
    { toFun := fun s => ⟨(SurfaceCell.mk s.1 (scalarSurface c a b)
          (if_pos ⟨(mem_powersetCard.1 s.2).1,
            card_pos.1 (by rw [(mem_powersetCard.1 s.2).2]; norm_num),
            (mem_powersetCard.1 s.2).2.le⟩)
          (show s.1.card + 1 = 3 by rw [(mem_powersetCard.1 s.2).2]), discCell c a b),
        image_id.subset.trans (mem_powersetCard.1 s.2).1⟩
      invFun := fun q => ⟨q.1.1.cell, mem_powersetCard.2 ⟨(discLabel_eq q.1.1.label_eq).2.1, by
        have : q.1.1.cell.card + 1 = 3 := q.1.1.card_eq
        omega⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext (SurfaceCell.ext_cell rfl)
        (eq_discCell c a b q.1.2).symm) }
  have hend : GraphChoices.surfaceEndWeight x id True cin = ((c ^ (-3 : ℤ) : kˣ) : k) := by
    rw [GraphChoices.surfaceEndWeight, ← finprod_comp_equiv e,
      finprod_congr (g := fun _ => ((c ^ (-1 : ℤ) : kˣ) : k)) fun s => ?_,
        finprod_eq_prod_of_fintype,
      prod_const, card_univ, Fintype.card_coe, card_powersetCard, card_range]
    · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      rfl
    · rw [if_pos trivial]
      change (scalarSurface c a b).coord (GraphChoices.flagIndex x (discCell c a b) (s.1.image id))
        (GraphChoices.eulerPow (scalarSurface c a b) (-1) *
          (scalarSurface c a b).vec (cin.1 (e s).1.1)) = _
      rw [hflag _ (image_id.subset.trans (mem_powersetCard.1 s.2).1)
        (by rw [image_id]; exact (mem_powersetCard.1 s.2).2), colouring_eq_zero,
        eulerPow_scalarSurface]
      refine (coord_apply c a b (((c ^ (-1 : ℤ) : kˣ) : k) * basisScalar c a b)).trans ?_
      rw [mul_assoc, basisScalar_mul, mul_one]
  rw [GraphChoices.stateSum, finsum_eq_single _ x fun y hy => absurd (Subsingleton.elim y x) hy,
    finsum_unique]
  simp only [GraphChoices.regionWeight, GraphChoices.lineEndWeight, finprod_of_isEmpty, one_mul,
    mul_one]
  rw [finprod_eq_single _ (discCell c a b) fun t ht => absurd (eq_discCell c a b t) ht, htri, hend,
    GraphChoices.surfaceEndWeight, finprod_of_isEmpty, mul_one, mul_right_comm, ← Units.val_mul,
    ← zpow_add]
  rfl

/-! ### Two triangles -/

/-- The triangle `013` with the insertion `c'`, the triangle `012` and all else with `c`. -/
def twoTrianglesLabel (c c' : kˣ) (s : Finset ℕ) : Option (Σ i, trivialRTLabel k i) :=
  if s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 1, 3}) then
    some (if s = {0, 1, 3} then ⟨2, scalarSurface c' 1 1⟩ else ⟨2, scalarSurface c 1 1⟩)
  else none

theorem twoTrianglesLabel_eq {c c' : kˣ} {s : Finset ℕ} {x : Σ i, trivialRTLabel k i}
    (h : twoTrianglesLabel c c' s = some x) :
    x = (if s = {0, 1, 3} then ⟨2, scalarSurface c' 1 1⟩ else ⟨2, scalarSurface c 1 1⟩) ∧
      s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 1, 3}) := by
  unfold twoTrianglesLabel at h
  by_cases h0 : s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 1, 3})
  · rw [if_pos h0] at h
    exact ⟨(Option.some_inj.1 h).symm, h0⟩
  · rw [if_neg h0] at h
    simp at h

/-- This complex. -/
def twoTriangles (c c' : kˣ) : StratifiedComplex (trivialRTLabel k) 0 where
  label := twoTrianglesLabel c c'
  label_empty := if_neg fun h => by simpa using h.1
  finite_faces := (range 4).powerset.finite_toSet.subset fun s hs => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    exact mem_powerset.2 ((twoTrianglesLabel_eq hx).2.2.elim (fun h => h.trans (by decide))
      fun h => h.trans (by decide))
  isSome_of_subset s t hs hts ht := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    rw [twoTrianglesLabel, if_pos ⟨ht, (twoTrianglesLabel_eq hx).2.2.imp hts.trans hts.trans⟩]
    rfl
  card_le s x hx := by
    obtain ⟨hx', -, h⟩ := twoTrianglesLabel_eq hx
    obtain ⟨i, y⟩ := x
    obtain rfl : i = 2 := (congrArg Sigma.fst hx').trans (by split_ifs <;> rfl)
    change s.card + 0 ≤ 2 + 1
    exact h.elim (fun h => (card_le_card h).trans (by decide))
      fun h => (card_le_card h).trans (by decide)
  orient _ := 1
  orient_eq_one _ _ := rfl

section TwoTriangles

variable (c' : kˣ)

instance : IsEmpty (LineCell (twoTriangles c c')) := ⟨fun e =>
  absurd (congrArg Sigma.fst (twoTrianglesLabel_eq e.label_eq).1) (by split_ifs <;> simp)⟩

instance : IsEmpty (PointVertex (twoTriangles c c')) := ⟨fun z =>
  absurd (congrArg Sigma.fst (twoTrianglesLabel_eq z.2).1) (by split_ifs <;> simp)⟩

/-- The triangle `012`. -/
def lowerCell : SurfaceCell (twoTriangles c c') :=
  SurfaceCell.mk {0, 1, 2} (scalarSurface c 1 1) (by
    change twoTrianglesLabel c c' {0, 1, 2} = _
    rw [twoTrianglesLabel, if_pos ⟨by decide, Or.inl subset_rfl⟩, if_neg (by decide)]) (by decide)

/-- The triangle `013`. -/
def upperCell : SurfaceCell (twoTriangles c c') :=
  SurfaceCell.mk {0, 1, 3} (scalarSurface c' 1 1) (by
    change twoTrianglesLabel c c' {0, 1, 3} = _
    rw [twoTrianglesLabel, if_pos ⟨by decide, Or.inr subset_rfl⟩, if_pos rfl]) (by decide)

/-- The two triangles. -/
def twoCellEquiv : Fin 2 ≃ SurfaceCell (twoTriangles c c') :=
  Equiv.ofBijective (fun i => if i = 0 then lowerCell c c' else upperCell c c') ⟨fun i j h => by
      have hne : lowerCell c c' ≠ upperCell c c' := fun h => by
        have h' : ({0, 1, 2} : Finset ℕ) = {0, 1, 3} := congrArg SurfaceCell.cell h
        exact absurd h' (by decide)
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h hne
        | exact absurd h.symm hne,
    fun t => by
      have hc : t.cell.card + 0 = 3 := t.card_eq
      rcases (twoTrianglesLabel_eq t.label_eq).2.2 with h | h
      · exact ⟨0, SurfaceCell.ext_cell (eq_of_subset_of_card_le h (by
          rw [show ({0, 1, 2} : Finset ℕ).card = 3 by decide]; omega)).symm⟩
      · exact ⟨1, SurfaceCell.ext_cell (eq_of_subset_of_card_le h (by
          rw [show ({0, 1, 3} : Finset ℕ).card = 3 by decide]; omega)).symm⟩⟩

/-- All vertices are anchored below. -/
def twoChoices : GraphChoices (twoTriangles c c') :=
  (isEmptyElim, isEmptyElim, fun _ => lowerCell c c', isEmptyElim)

theorem twoExponents :
    (twoChoices c c').triangleExponent (noEnd k) (noEnd k) id id (lowerCell c c') = 10 ∧
      (twoChoices c c').triangleExponent (noEnd k) (noEnd k) id id (upperCell c c') = 2 := by
  classical
  have key : ∀ i : Fin 4, ({(i : ℕ)} : Finset ℕ) ≠ {0, 1, 3} ∧
      (({(i : ℕ)} : Finset ℕ) ⊆ {0, 1, 2} ∨ ({(i : ℕ)} : Finset ℕ) ⊆ {0, 1, 3}) := by decide
  let e : Fin 4 ≃ SurfaceVertex (twoTriangles c c') := Equiv.ofBijective (fun i => ⟨((i : ℕ),
      scalarSurface c 1 1), by
        change twoTrianglesLabel c c' {(i : ℕ)} = _
        rw [twoTrianglesLabel, if_pos ⟨singleton_nonempty _, (key i).2⟩, if_neg (key i).1]⟩)
    ⟨fun i j h => Fin.ext (congrArg (fun z => z.1.1) h), fun z => by
      obtain ⟨hl, -, hs⟩ := twoTrianglesLabel_eq (c := c) (c' := c') z.2
      have hlt : z.1.1 < 4 := by
        rcases hs with h | h <;> have := singleton_subset_iff.1 h <;>
          simp only [mem_insert, mem_singleton] at this <;> omega
      refine ⟨⟨z.1.1, hlt⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      rw [if_neg (key ⟨z.1.1, hlt⟩).1] at hl
      exact (eq_of_heq (Sigma.mk.inj_iff.1 hl).2).symm⟩
  constructor
  · have hterm : ∀ i, (if (twoChoices c c').anchor (e i) = lowerCell c c' then
        simplexWeight (noEnd k) (noEnd k) id id {(e i).1.1} else (0 : ℤ)) = 2 := fun i =>
      (if_pos rfl).trans (simplexWeight_noEnd _)
    rw [GraphChoices.triangleExponent, ← finsum_comp_equiv e, finsum_congr hterm,
      finsum_eq_sum_of_fintype]
    rfl
  · have hterm : ∀ z : SurfaceVertex (twoTriangles c c'),
        (if (twoChoices c c').anchor z = upperCell c c' then
          simplexWeight (noEnd k) (noEnd k) id id {z.1.1} else (0 : ℤ)) = 0 := fun z =>
      if_neg fun h => by
        have h' : ({0, 1, 2} : Finset ℕ) = {0, 1, 3} := congrArg SurfaceCell.cell h
        exact absurd h' (by decide)
    rw [GraphChoices.triangleExponent, finsum_congr hterm, finsum_zero, add_zero]

theorem twoRank (t : SurfaceCell (twoTriangles c c')) : t.label.rank = 1 := by
  obtain ⟨i, rfl⟩ := (twoCellEquiv c c').surjective t
  fin_cases i
  · exact rank_scalarSurface c 1 1
  · exact rank_scalarSurface c' 1 1

/-- **The value of two triangles.** -/
theorem stateSum_twoTriangles (cin cout : ObjectColouring (noEnd k)) :
    (twoChoices c c').stateSum id id cin cout =
      ((c ^ 8 * c' ^ 2 : kˣ) : k) * basisScalar c 1 1 ^ 4 := by
  classical
  have : ∀ f : Flag (twoTriangles c c'), Subsingleton (Fin f.1.label.rank) := fun f => by
    rw [twoRank]; infer_instance
  obtain ⟨x⟩ : Nonempty (∀ f : Flag (twoTriangles c c'), Fin f.1.label.rank) :=
    ⟨fun f => ⟨0, by rw [twoRank]; norm_num⟩⟩
  have hflag : ∀ t (e : Finset ℕ), GraphChoices.flagIndex x t e = 0 ∨
      ¬ (e ⊆ t.cell ∧ e.card = 2) := fun t e => by
    by_cases he : e ⊆ t.cell ∧ e.card = 2
    · exact Or.inl (by
        rw [GraphChoices.flagIndex, dif_pos he]
        exact Nat.lt_one_iff.1 ((x ⟨t, e, he⟩).isLt.trans_eq (twoRank c c' t)))
    · exact Or.inr he
  have : IsEmpty (Incidence (twoTriangles c c')) := ⟨fun i => isEmptyElim i.1⟩
  have : IsEmpty (GraphChoices.LineVertex (twoTriangles c c') (noEnd k) (noEnd k) id id) :=
    ⟨fun z => absurd (congrArg Sigma.fst (twoTrianglesLabel_eq z.2.1).1) (by split_ifs <;> simp)⟩
  have : IsEmpty {p : Finset ℕ × kˣ // (twoTriangles c c').label p.1 = some (regionLabel p.2)} :=
    ⟨fun p => absurd (congrArg Sigma.fst (twoTrianglesLabel_eq p.2).1)
      (by split_ifs <;> simp [regionLabel])⟩
  have hidx : ∀ (t : SurfaceCell (twoTriangles c c')) (i : Fin 3),
      GraphChoices.flagIndex x t (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i)) = 0 := fun t i =>
    (hflag t _).resolve_right fun h => h ⟨erase_subset _ _, by
      rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _),
        show t.cell.card = 3 from SurfaceCell.card_eq t]⟩
  have hlow : (twoChoices c c').triangleWeight (noEnd k) (noEnd k) id id x (lowerCell c c') =
      ((c ^ (10 : ℤ) : kˣ) : k) * basisScalar c 1 1 ^ 3 := by
    rw [GraphChoices.triangleWeight, (twoExponents c c').1]
    simp only [hidx, if_pos (show (twoTriangles c c').orient (lowerCell c c').cell = 1 from rfl)]
    change LinearMap.id (R := k) (GraphChoices.eulerPow (scalarSurface c 1 1) 10 *
      ((scalarSurface c 1 1).vec 0 * (scalarSurface c 1 1).vec 0 * (scalarSurface c 1 1).vec 0)) = _
    rw [eulerPow_scalarSurface]
    change _ * (basisScalar c 1 1 * basisScalar c 1 1 * basisScalar c 1 1) = _
    ring
  have hupp : (twoChoices c c').triangleWeight (noEnd k) (noEnd k) id id x (upperCell c c') =
      ((c' ^ (2 : ℤ) : kˣ) : k) * basisScalar c 1 1 ^ 3 := by
    rw [GraphChoices.triangleWeight, (twoExponents c c').2]
    simp only [hidx, if_pos (show (twoTriangles c c').orient (upperCell c c').cell = 1 from rfl)]
    change LinearMap.id (R := k) (GraphChoices.eulerPow (scalarSurface c' 1 1) 2 *
      ((scalarSurface c' 1 1).vec 0 * (scalarSurface c' 1 1).vec 0 *
        (scalarSurface c' 1 1).vec 0)) = _
    rw [eulerPow_scalarSurface]
    change _ * (basisScalar c 1 1 * basisScalar c 1 1 * basisScalar c 1 1) = _
    ring
  let q₀ : {q : SurfaceCell (twoTriangles c c') × SurfaceCell (twoTriangles c c') × Finset ℕ //
      q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
        (∃ σ, (twoTriangles c c').label q.2.2 = some ⟨2, σ⟩) ∧
        (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id} :=
    ⟨(lowerCell c c', upperCell c c', {0, 1}), rfl,
      (show ({0, 1} : Finset ℕ) ⊆ {0, 1, 2} by decide),
      (show ({0, 1} : Finset ℕ) ⊆ {0, 1, 3} by decide),
      ⟨scalarSurface c 1 1, by
        change twoTrianglesLabel c c' {0, 1} = _
        rw [twoTrianglesLabel, if_pos ⟨by decide, Or.inl (by decide)⟩, if_neg (by decide)]⟩,
      (show (({0, 1, 2} : Finset ℕ) \ {0, 1}).sum id < (({0, 1, 3} : Finset ℕ) \ {0, 1}).sum id by
        decide)⟩
  have huniq : ∀ q, q = q₀ := fun ⟨⟨t, t', e⟩, hc, he, he', _, hlt⟩ => by
    obtain ⟨i, rfl⟩ := (twoCellEquiv c c').surjective t
    obtain ⟨j, rfl⟩ := (twoCellEquiv c c').surjective t'
    fin_cases i <;> fin_cases j
    · exact absurd hlt (lt_irrefl _)
    · refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
      exact eq_of_subset_of_card_le
        (show e ⊆ ({0, 1} : Finset ℕ) from fun v hv => by
          have h1 : v ∈ ({0, 1, 2} : Finset ℕ) := he hv
          have h2 : v ∈ ({0, 1, 3} : Finset ℕ) := he' hv
          simp only [mem_insert, mem_singleton] at h1 h2 ⊢
          omega) (by
          change ({0, 1} : Finset ℕ).card ≤ e.card
          rw [hc]; decide)
    · have h01 : e = {0, 1} := eq_of_subset_of_card_le
        (show e ⊆ ({0, 1} : Finset ℕ) from fun v hv => by
          have h1 : v ∈ ({0, 1, 3} : Finset ℕ) := he hv
          have h2 : v ∈ ({0, 1, 2} : Finset ℕ) := he' hv
          simp only [mem_insert, mem_singleton] at h1 h2 ⊢
          omega) (by rw [hc]; decide)
      subst h01
      exact absurd hlt (show ¬ (({0, 1, 3} : Finset ℕ) \ {0, 1}).sum id <
        (({0, 1, 2} : Finset ℕ) \ {0, 1}).sum id by decide)
    · exact absurd hlt (lt_irrefl _)
  rw [GraphChoices.stateSum, finsum_eq_single _ x fun y hy => absurd (Subsingleton.elim y x) hy,
    finsum_unique]
  simp only [GraphChoices.regionWeight, GraphChoices.surfaceEndWeight, GraphChoices.lineEndWeight,
    finprod_of_isEmpty, one_mul, mul_one]
  rw [← finprod_comp_equiv (twoCellEquiv c c'), finprod_eq_prod_of_fintype, Fin.prod_univ_two,
    finprod_eq_single _ q₀ fun q hq => absurd (huniq q) hq]
  change (twoChoices c c').triangleWeight (noEnd k) (noEnd k) id id x (lowerCell c c') *
    (twoChoices c c').triangleWeight (noEnd k) (noEnd k) id id x (upperCell c c') *
    GraphChoices.edgeWeight (noEnd k) (noEnd k) id id x (lowerCell c c') (upperCell c c') {0, 1} = _
  rw [hlow, hupp, GraphChoices.edgeWeight, simplexWeight_noEnd,
    (hflag (upperCell c c') {0, 1}).resolve_right fun h => h
      ⟨(show ({0, 1} : Finset ℕ) ⊆ {0, 1, 3} by decide), rfl⟩,
    (hflag (lowerCell c c') {0, 1}).resolve_right fun h => h
      ⟨(show ({0, 1} : Finset ℕ) ⊆ {0, 1, 2} by decide), rfl⟩]
  change _ * _ * (scalarSurface c 1 1).coord 0 (GraphChoices.eulerPow (scalarSurface c 1 1) (-2) *
    (scalarSurface c 1 1).copairingVec 0) = _
  rw [eulerPow_scalarSurface, copairingVec_zero]
  refine (congrArg _ (coord_apply c 1 1 (((c ^ (-2 : ℤ) : kˣ) : k) * coordScalar c 1 1))).trans ?_
  have hγ := basisScalar_mul c 1 1
  have hc : (c ^ (10 : ℤ) * c' ^ (2 : ℤ) * c ^ (-2 : ℤ) : kˣ) = c ^ 8 * c' ^ 2 := by
    rw [mul_right_comm, ← zpow_add]
    rfl
  rw [← hc, Units.val_mul, Units.val_mul]
  linear_combination ((c ^ (10 : ℤ) : kˣ) : k) * ((c' ^ (2 : ℤ) : kˣ) : k) *
    ((c ^ (-2 : ℤ) : kˣ) : k) * basisScalar c 1 1 ^ 4 *
      (basisScalar c 1 1 * coordScalar c 1 1 + 1) * hγ

end TwoTriangles

/-- **Commutative algebras.**  The weight of a triangle is the counit of the product over its
three edges, whatever its orientation. -/
theorem triangleWeight_comm {K : StratifiedComplex (trivialRTLabel k) 0} (g : GraphChoices K)
    (M N : StratifiedComplex (trivialRTLabel k) 1) (fi fo : ℕ → ℕ)
    (x : ∀ f : Flag K, Fin f.1.label.rank) (t : SurfaceCell K)
    (hcomm : ∀ y z : t.label.carrier, y * z = z * y) :
    g.triangleWeight M N fi fo x t =
      t.label.frobenius.counit
        (GraphChoices.eulerPow t.label (g.triangleExponent M N fi fo t) *
          ((List.ofFn fun i : Fin 3 => t.label.vec (GraphChoices.flagIndex x t
            (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i)))).prod)) := by
  rw [GraphChoices.triangleWeight]
  congr 2
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  split_ifs
  · exact mul_assoc _ _ _
  · rw [mul_assoc, hcomm (t.label.vec _) (t.label.vec _)]
    rfl

/-! ### A knot -/

/-- The edges of the triangle `012` as a knot in the boundary of the four-simplex `01234`. -/
def knotLabel (φ : kˣ) (d : ℕ) (s : Finset ℕ) : Option (Σ i, trivialRTLabel k i) :=
  if s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4 then
    some (if s ⊆ range 3 ∧ s.card ≤ 2 then ⟨1, spaceLine φ d⟩ else regionLabel φ)
  else none

theorem knotLabel_eq_line {φ : kˣ} {d : ℕ} {s : Finset ℕ} {l : LineMultimodule k}
    (h : knotLabel φ d s = some ⟨1, l⟩) :
    l = spaceLine φ d ∧ s ⊆ range 3 ∧ s.card ≤ 2 := by
  unfold knotLabel at h
  split_ifs at h with h0 h1
  · obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 (Option.some_inj.1 h)
    exact ⟨(eq_of_heq h).symm, h1⟩
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])

theorem knotLabel_line (φ : kˣ) (d : ℕ) {s : Finset ℕ} (h : s ⊆ range 3) (h0 : s.Nonempty)
    (h2 : s.card ≤ 2) : knotLabel φ d s = some ⟨1, spaceLine φ d⟩ := by
  rw [knotLabel, if_pos ⟨h.trans (range_mono (by norm_num)), h0, by omega⟩, if_pos ⟨h, h2⟩]

/-- The knot, running through `0`, `1`, `2` in this order. -/
def knotInS3 (φ : kˣ) (d : ℕ) : StratifiedComplex (trivialRTLabel k) 0 where
  label := knotLabel φ d
  label_empty := if_neg fun h => by simpa using h.2.1
  finite_faces := (range 5).powerset.finite_toSet.subset fun s hs => by
    simp only [Set.mem_ofPred_eq, knotLabel] at hs
    by_cases h : s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4
    · exact mem_powerset.2 h.1
    · simp [if_neg h] at hs
  isSome_of_subset s t hs hts ht := by
    simp only [knotLabel] at hs ⊢
    by_cases h : s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4
    · rw [if_pos ⟨hts.trans h.1, ht, (card_le_card hts).trans h.2.2⟩]
      rfl
    · simp [if_neg h] at hs
  card_le s x hx := by
    simp only [knotLabel] at hx
    split_ifs at hx with h h1
    · obtain rfl := Option.some_inj.1 hx
      change s.card + 0 ≤ 1 + 1
      omega
    · obtain rfl := Option.some_inj.1 hx
      change s.card + 0 ≤ 3 + 1
      omega
  orient := StratifiedComplex.topOrient (knotLabel φ d) 0 fun s =>
    if s.card = 4 then (-1) ^ (range 5 \ s).sum id else if s = {0, 2} then -1 else 1
  orient_eq_one := StratifiedComplex.topOrient_eq_one _ _ _

section Knot

variable (φ : kˣ) (d : ℕ)

/-- The edge of the knot that starts at `i`. -/
abbrev knotEdge (i : Fin 3) : Finset ℕ := {(i : ℕ), ((i : ℕ) + 1) % 3}

theorem knotEdge_spec (i : Fin 3) :
    knotEdge i ⊆ range 3 ∧ (knotEdge i).Nonempty ∧ (knotEdge i).card = 2 := by
  revert i; decide +kernel

/-- The edge of the knot that starts at `i`, as a cell. -/
def knotCell (i : Fin 3) : LineCell (knotInS3 φ d) :=
  LineCell.mk (knotEdge i) (spaceLine φ d)
    (knotLabel_line φ d (knotEdge_spec i).1 (knotEdge_spec i).2.1 (knotEdge_spec i).2.2.le)
    (knotEdge_spec i).2.2

theorem knotCell_bijective : Function.Bijective (knotCell φ d) := by
  refine ⟨fun i j h => ?_, fun e => ?_⟩
  · have key : ∀ i j : Fin 3, knotEdge i = knotEdge j → i = j := by decide +kernel
    exact key i j (congrArg LineCell.cell h)
  · have key : ∀ s ∈ (range 3).powersetCard 2, ∃ i : Fin 3, knotEdge i = s := by decide +kernel
    obtain ⟨i, hi⟩ := key e.cell
      (mem_powersetCard.2 ⟨(knotLabel_eq_line e.label_eq).2.1, e.card_eq⟩)
    exact ⟨i, LineCell.ext_cell hi⟩

theorem isHead_iff (i : Fin 3) (v : ℕ) :
    GraphChoices.IsHead (knotCell φ d i) v ↔ v = ((i : ℕ) + 1) % 3 := by
  have key : ∀ i : Fin 3, ∀ v ∈ range 3,
      ((v ∈ knotEdge i ∧
        ((∀ w ∈ knotEdge i, w ≤ v) ↔ (if knotEdge i = {0, 2} then -1 else 1 : ℤˣ) = 1)) ↔
        v = ((i : ℕ) + 1) % 3) := by
    decide +kernel
  have ho : (knotInS3 φ d).orient (knotEdge i) = if knotEdge i = {0, 2} then -1 else 1 :=
    (if_pos ⟨_, (knotCell φ d i).label_eq, (knotCell φ d i).card_eq⟩).trans
      (if_neg (by rw [(knotEdge_spec i).2.2]; decide))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (key i v ((knotEdge_spec i).1 h.1)).1 ⟨h.1, ho ▸ h.2⟩
  · obtain ⟨h1, h2⟩ := (key i v (mem_range.2 (h ▸ Nat.mod_lt _ (by norm_num)))).2 h
    exact ⟨h1, ho.symm ▸ h2⟩

/-- The choices: no sheets to number and nothing to rotate. -/
def knotChoices : GraphChoices (knotInS3 φ d) :=
  have hno : IsEmpty (SurfaceCell (knotInS3 φ d)) := ⟨fun t => by
    have h : knotLabel φ d t.cell = some ⟨2, t.label⟩ := t.label_eq
    unfold knotLabel at h
    split_ifs at h <;>
      exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])⟩
  (fun e =>
    ⟨haveI : IsEmpty (Fin e.label.size) := by
        rw [(knotLabel_eq_line e.label_eq).1]; exact Fin.isEmpty
      haveI : IsEmpty {t : SurfaceCell (knotInS3 φ d) // e.cell ⊆ t.cell} :=
        ⟨fun t => hno.false t.1⟩
      Equiv.equivOfIsEmpty _ _, fun t => (hno.false t.1).elim, fun t => (hno.false t.1).elim⟩,
    fun _ _ => 0,
    fun z => by
      have h : knotLabel φ d {z.1.1} = some ⟨2, z.1.2⟩ := z.2
      unfold knotLabel at h
      split_ifs at h <;>
        exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel]),
    fun z => by
      have h : knotLabel φ d {z.1.1} = some ⟨0, z.1.2⟩ := z.2
      unfold knotLabel at h
      split_ifs at h <;>
        exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel]))

theorem coord_vec_spaceLine (i j : ℕ) (hj : j < d) :
    (spaceLine φ d).coord i ((spaceLine φ d).vec j) = if i = j then 1 else 0 := by
  have hr : (spaceLine φ d).rank = d := Module.finrank_fin_fun k
  by_cases hi : i < d
  · simp only
      [LineMultimodule.coord, LineMultimodule.vec,
        dif_pos (hr.symm ▸ hi : i < (spaceLine φ d).rank),
      dif_pos (hr.symm ▸ hj : j < (spaceLine φ d).rank)]
    refine (Module.Basis.coord_apply _ _ _).trans ?_
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    simp [Fin.ext_iff, eq_comm]
  · rw [LineMultimodule.coord, dif_neg (hr.symm ▸ hi : ¬ i < (spaceLine φ d).rank),
      if_neg (by omega : i ≠ j)]
    rfl

theorem rotationEntry_spaceLine (r i j : ℕ) (hj : j < d) :
    (spaceLine φ d).rotationEntry r i j = if i = j then 1 else 0 := by
  exact (dif_pos (show (spaceLine φ d).IsSymmetry r from fun s => s.elim0)).trans
    (coord_vec_spaceLine φ d i j hj)

variable (x : ∀ i : Incidence (knotInS3 φ d), Fin i.1.label.rank)

/-- The index at the tail of an edge. -/
def tailIndex (i : Fin 3) : ℕ := GraphChoices.endIndex x (knotCell φ d i) i

/-- The index at the head of an edge. -/
def headIndex (i : Fin 3) : ℕ := GraphChoices.endIndex x (knotCell φ d i) (((i : ℕ) + 1) % 3)

theorem endIndex_lt (i : Fin 3) {v : ℕ} (hv : v ∈ knotEdge i) :
    GraphChoices.endIndex x (knotCell φ d i) v < d := by
  rw [GraphChoices.endIndex, dif_pos (show v ∈ (knotCell φ d i).cell from hv)]
  exact (x ⟨knotCell φ d i, v, hv⟩).isLt.trans_eq (Module.finrank_fin_fun k)

theorem lineWeight_knotCell (a : ∀ f : Flag (knotInS3 φ d), Fin f.1.label.rank) (i : Fin 3) :
    (knotChoices φ d).lineWeight a x (knotCell φ d i) =
      if headIndex φ d x i = tailIndex φ d x i then 1 else 0 := by
  classical
  have hne : (i : ℕ) ≠ ((i : ℕ) + 1) % 3 := by omega
  rw [GraphChoices.lineWeight, show (knotCell φ d i).cell = knotEdge i from rfl, sum_pair hne,
    sum_pair hne, sum_pair hne]
  simp only [isHead_iff, hne, hne.symm, ne_eq, not_true_eq_false, and_false, if_false,
    zero_add, add_zero, not_false_eq_true, and_true, if_true]
  refine Eq.trans ?_ (coord_vec_spaceLine φ d _ _ (endIndex_lt φ d x i (mem_insert_self _ _)))
  rfl

theorem endEntry_knotCell (i : Fin 3) {v : ℕ} (hv : v ∈ knotEdge i) (y : ℕ) (hy : y < d) :
    (knotChoices φ d).endEntry x (knotCell φ d i) v y =
      if y = GraphChoices.endIndex x (knotCell φ d i) v then 1 else 0 := by
  rw [GraphChoices.endEntry]
  split_ifs with h h' h'
  all_goals
    first
      | exact (rotationEntry_spaceLine φ d _ _ _ (endIndex_lt φ d x i hv)).trans (if_pos ‹_›)
      | exact (rotationEntry_spaceLine φ d _ _ _ (endIndex_lt φ d x i hv)).trans (if_neg ‹_›)
      | exact (rotationEntry_spaceLine φ d _ _ _ hy).trans (if_pos (Eq.symm ‹_›))
      | exact (rotationEntry_spaceLine φ d _ _ _ hy).trans (if_neg (Ne.symm ‹_›))

/-- The vertices inside the knot. -/
def knotVertex (i : Fin 3) : GraphChoices.LineVertex (knotInS3 φ d) (noEnd k) (noEnd k) id id :=
  ⟨((i : ℕ), spaceLine φ d),
    knotLabel_line φ d (singleton_subset_iff.2 (mem_range.2 i.isLt)) (singleton_nonempty _)
      (by simp),
    by simp [StratifiedComplex.faces, StratifiedComplex.empty],
    by simp [StratifiedComplex.faces, StratifiedComplex.empty]⟩

theorem knotVertex_bijective : Function.Bijective (knotVertex φ d) := by
  refine ⟨fun i j h => Fin.ext (congrArg (fun z => z.1.1) h), fun z => ?_⟩
  obtain ⟨hl, hs, -⟩ := knotLabel_eq_line (φ := φ) (d := d) z.2.1
  exact ⟨⟨z.1.1, mem_range.1 (singleton_subset_iff.1 hs)⟩, Subtype.ext (Prod.ext rfl hl.symm)⟩

theorem lineVertexWeight_knot (i : Fin 3) :
    (knotChoices φ d).lineVertexWeight (noEnd k) (noEnd k) id id x (knotVertex φ d i) =
      if tailIndex φ d x i = headIndex φ d x (i + 2) then 1 else 0 := by
  classical
  let e : Fin 2 ≃ {e : LineCell (knotInS3 φ d) // (i : ℕ) ∈ e.cell} :=
    Equiv.ofBijective (fun j => if j = 0 then ⟨knotCell φ d i, mem_insert_self _ _⟩
      else ⟨knotCell φ d (i + 2), by
        have key : ∀ i : Fin 3, (i : ℕ) ∈ knotEdge (i + 2) := by decide +kernel
        exact key i⟩) ⟨fun j j' h => by
      have hne : knotCell φ d i ≠ knotCell φ d (i + 2) := fun h => by
        have key : ∀ i : Fin 3, i ≠ i + 2 := by decide
        exact key i ((knotCell_bijective φ d).1 h)
      fin_cases j <;> fin_cases j' <;> first
        | rfl
        | exact absurd (congrArg Subtype.val h) hne
        | exact absurd (congrArg Subtype.val h).symm hne, fun e => by
      obtain ⟨j, hj⟩ := (knotCell_bijective φ d).2 e.1
      have key : ∀ i j : Fin 3, (i : ℕ) ∈ knotEdge j → j = i ∨ j = i + 2 := by decide +kernel
      rcases key i j (by
        have := e.2
        rw [← hj] at this
        exact this) with h | h <;> subst h
      · exact ⟨0, Subtype.ext hj⟩
      · exact ⟨1, Subtype.ext hj⟩⟩
  have hi2 : ((i : ℕ)) = (((i + 2 : Fin 3) : ℕ) + 1) % 3 := by revert i; decide
  rw [GraphChoices.lineVertexWeight]
  change ∑ y : Fin (spaceLine φ d).rank, ∏ᶠ f : {e : LineCell (knotInS3 φ d) // (i : ℕ) ∈ e.cell},
    (knotChoices φ d).endEntry x f.1 i y = _
  have hsum : ∀ y : Fin (spaceLine φ d).rank,
      ∏ᶠ f : {e : LineCell (knotInS3 φ d) // (i : ℕ) ∈ e.cell},
        (knotChoices φ d).endEntry x f.1 i y =
      (if (y : ℕ) = tailIndex φ d x i then 1 else 0) *
        if (y : ℕ) = headIndex φ d x (i + 2) then 1 else 0 := fun y => by
    have hy : (y : ℕ) < d := y.isLt.trans_eq (Module.finrank_fin_fun k)
    rw [← finprod_comp_equiv e, finprod_eq_prod_of_fintype, Fin.prod_univ_two]
    congr 1
    · exact endEntry_knotCell φ d x i (mem_insert_self _ _) y hy
    · rw [show (e 1).1 = knotCell φ d (i + 2) from rfl, hi2,
        endEntry_knotCell φ d x (i + 2) (by simp) y hy]
      rfl
  simp only [hsum, mul_ite, mul_one, mul_zero]
  have hlt : headIndex φ d x (i + 2) < (spaceLine φ d).rank :=
    (endIndex_lt φ d x (i + 2) (by simp)).trans_eq (Module.finrank_fin_fun k).symm
  rw [sum_eq_single (⟨_, hlt⟩ : Fin (spaceLine φ d).rank)
    (fun y _ hy => if_neg fun h => hy (Fin.ext h)) (fun h => absurd (mem_univ _) h), if_pos rfl]
  simp [eq_comm]

theorem regionWeight_knot :
    (knotChoices φ d).regionWeight (noEnd k) (noEnd k) id id = 1 := by
  let R : Finset (Finset ℕ) := (range 5).powerset.filter fun s =>
    s.Nonempty ∧ s.card ≤ 4 ∧ ¬ (s ⊆ range 3 ∧ s.card ≤ 2)
  let e : {s // s ∈ R} ≃ {p : Finset ℕ × kˣ //
      (knotInS3 φ d).label p.1 = some (regionLabel p.2)} :=
    { toFun := fun s => ⟨(s.1, φ), by
        have hs := mem_filter.1 s.2
        change knotLabel φ d s.1 = _
        rw [knotLabel, if_pos ⟨mem_powerset.1 hs.1, hs.2.1, hs.2.2.1⟩, if_neg hs.2.2.2]⟩
      invFun := fun p => ⟨p.1.1, by
        have h : knotLabel φ d p.1.1 = _ := p.2
        unfold knotLabel at h
        split_ifs at h with h0 h1
        · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
        · exact mem_filter.2 ⟨mem_powerset.2 h0.1, h0.2.1, h0.2.2, h1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl (by
        have h : knotLabel φ d p.1.1 = _ := p.2
        unfold knotLabel at h
        dsimp only
        split_ifs at h with h0 h1
        · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
        · exact ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_inj.1 h)).2))) }
  rw [GraphChoices.regionWeight, ← finprod_comp_equiv e, finprod_eq_prod_of_fintype]
  simp only [simplexWeight_noEnd, e, Equiv.coe_fn_mk]
  rw [← Units.coe_prod, prod_coe_sort R (fun s => φ ^ ((-1 : ℤ) ^ s.card * 2)), prod_zpow_const,
    show ∑ s ∈ R, ((-1 : ℤ) ^ s.card * 2) = 0 by decide +kernel, zpow_zero, Units.val_one]

end Knot

/-- **The value of a knot.** -/
theorem stateSum_knotInS3 (φ : kˣ) (d : ℕ) (cin cout : ObjectColouring (noEnd k)) :
    (knotChoices φ d).stateSum id id cin cout = (d : k) := by
  classical
  have : IsEmpty (SurfaceCell (knotInS3 φ d)) := ⟨fun t => by
    have h : knotLabel φ d t.cell = some ⟨2, t.label⟩ := t.label_eq
    unfold knotLabel at h
    split_ifs at h <;>
      exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])⟩
  have : IsEmpty (PointVertex (knotInS3 φ d)) := ⟨fun z => by
    have h : knotLabel φ d {z.1.1} = some ⟨0, z.1.2⟩ := z.2
    unfold knotLabel at h
    split_ifs at h <;>
      exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])⟩
  have : IsEmpty (Flag (knotInS3 φ d)) := ⟨fun f => isEmptyElim f.1⟩
  rw [GraphChoices.stateSum, regionWeight_knot, one_mul, finsum_unique]
  simp only [GraphChoices.surfaceEndWeight, GraphChoices.lineEndWeight, finprod_of_isEmpty,
    mul_one, one_mul]
  let E := Equiv.ofBijective _ (knotCell_bijective φ d)
  let V := Equiv.ofBijective _ (knotVertex_bijective φ d)
  have hx : ∀ x, (∏ᶠ e : LineCell (knotInS3 φ d), (knotChoices φ d).lineWeight default x e) *
      (∏ᶠ z, (knotChoices φ d).lineVertexWeight (noEnd k) (noEnd k) id id x z) =
      if ∀ i, headIndex φ d x i = tailIndex φ d x i ∧
        tailIndex φ d x i = headIndex φ d x (i + 2) then 1 else 0 := fun x => by
    rw [← finprod_comp_equiv E, ← finprod_comp_equiv V, finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype, ← prod_mul_distrib]
    simp only [E, V, Equiv.ofBijective_apply, lineWeight_knotCell, lineVertexWeight_knot, ite_mul,
      one_mul, zero_mul, ← ite_and, prod_boole, mem_univ, true_implies]
  rw [finsum_congr hx]
  let K : Fin d → ∀ i : Incidence (knotInS3 φ d), Fin i.1.label.rank := fun y i =>
    ⟨y, y.isLt.trans_eq
      (by rw [(knotLabel_eq_line i.1.label_eq).1]; exact (Module.finrank_fin_fun k).symm)⟩
  have h00 : (0 : ℕ) ∈ (knotCell φ d 0).cell := mem_insert_self _ _
  have hK : Function.Injective K := fun y y' h => by
    have h' := congrArg Fin.val (congrFun h ⟨knotCell φ d 0, 0, h00⟩)
    exact Fin.ext h'
  have hval : ∀ y i, headIndex φ d (K y) i = y ∧ tailIndex φ d (K y) i = y := fun y i =>
    ⟨by rw [headIndex, GraphChoices.endIndex,
      dif_pos (show ((i : ℕ) + 1) % 3 ∈ (knotCell φ d i).cell
        from mem_insert_of_mem (mem_singleton_self _))],
      by rw [tailIndex, GraphChoices.endIndex, dif_pos (show (i : ℕ) ∈ (knotCell φ d i).cell
        from mem_insert_self _ _)]⟩
  rw [finsum_eq_sum_of_support_subset _ (s := univ.image K) fun x hx' => ?_,
    sum_image fun _ _ _ _ h => hK h,
    sum_congr rfl fun y _ => if_pos fun i => ?_]
  · simp
  · simp [hval]
  · simp only
      [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx'
    have h0 : ∀ i, tailIndex φ d x i = tailIndex φ d x 0 ∧
        headIndex φ d x i = tailIndex φ d x 0 := by
      intro i
      have a0 := hx' 0; have a1 := hx' 1; have a2 := hx' 2
      simp only [show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl] at a0 a1 a2
      fin_cases i
      · exact ⟨rfl, a0.1⟩
      · exact ⟨a1.2.trans a0.1, a1.1.trans (a1.2.trans a0.1)⟩
      · exact ⟨a2.1.symm.trans a0.2.symm, a0.2.symm⟩
    refine mem_coe.2 (mem_image.2 ⟨⟨tailIndex φ d x 0, endIndex_lt φ d x 0 (mem_insert_self _ _)⟩,
      mem_univ _, funext fun ⟨e, v, hv⟩ => Fin.ext ?_⟩)
    obtain ⟨i, rfl⟩ := (knotCell_bijective φ d).2 e
    change tailIndex φ d x 0 = (x ⟨knotCell φ d i, v, hv⟩ : ℕ)
    have h' : GraphChoices.endIndex x (knotCell φ d i) v = (x ⟨knotCell φ d i, v, hv⟩ : ℕ) :=
      dif_pos hv
    rcases mem_insert.1 (show v ∈ knotEdge i from hv) with h | h
    · rw [← h', h]; exact (h0 i).1.symm
    · rw [← h', mem_singleton.1 h]; exact (h0 i).2.symm

/-- **Independence.**  On a decorated bordism any two choices that fit the markings of the ends,
with their numberings, turns, triangles at the vertices and identifications at the points, give
one state sum. -/
theorem stateSum_decoration_eq {X Y : DefectObj (trivialRTData k)} (W : DefectBordism X Y)
    {μ : ObjectMarking X.complex} {ν : ObjectMarking Y.complex}
    (d d' : Decoration W.complex W.inMap W.outMap μ ν) :
    d.1.stateSum W.inMap W.outMap (M := X.complex) (N := Y.complex) =
      d'.1.stateSum W.inMap W.outMap :=
  Decoration.stateSum_eq (W := W.toPrebordism) (Prebordism.isDecorated_toPrebordism W) d d'

end DefectTQFT.StateSumSanity

end
