import Canon.Lemmas.DefectTQFT.Examples.Plane.Data
import Canon.Lemmas.DefectTQFT.Examples.Plane.Theory
import Canon.Lemmas.DefectTQFT.Orbifold.SideBordisms

/-!
# The orbifold datum of colourings in the plane

The dual of a side of a move in the plane has one colour, so its amplitude is the weight of its
points times the number of colours that give the state at the common boundary.  So the tuple
with the point of weight one at both signs is an orbifold datum: that of the algebra of functions
on the colours, which is separable with the diagonal coproduct.  With a point of another weight at
negative points the two sides of the move of one triangle for three differ.

## Main definitions

* `DefectTQFT.PlaneModel.colourDatum`: the datum.

## Main results

* `DefectTQFT.ColourModel.amplitude_side`: the amplitude of a side.
* `DefectTQFT.PlaneModel.amplitude_side_const`: its vector is not zero.
* `DefectTQFT.PlaneModel.toOrbifoldLabels_ne`: where the tuple is not a datum.
-/

noncomputable section

open Finset CategoryTheory

namespace DefectTQFT

namespace ColourModel

universe u

variable {D : DefectData.{u} 2} {A : OrbifoldLabels D} {T : Finset (Fin (1 + 1 + 2))} {ε : ℤˣ}
  {X : Type} [Inhabited X]

open OrbifoldLabels

/-- The labels of the vertices in the dual of a side. -/
theorem label_ball {v : ℕ} (hv : v ∈ (A.ballComplex T ε).vertices) :
    (A.ballComplex T ε).label {v} = some (A.stratum (Finset.equivBitIndices v).card
        (natSign (facetSigns 1 ε) ((Finset.equivBitIndices v).sort (· ≤ ·)))) ∧
      Finset.equivBitIndices v ∈ ballFaces (1 + 1) T ∧
        0 < (Finset.equivBitIndices v).card ∧ (Finset.equivBitIndices v).card ≤ 2 + 1 := by
  rw [ballComplex_eq_natDual_ballFaces (m := 1) A T ε] at hv ⊢
  obtain ⟨hmem, hne, hc⟩ := A.mem_vertices_natDual.1 hv
  have hchain : natChainOf {v} = {Finset.equivBitIndices v} := by simp [natChainOf]
  have hch : IsNatChain (ballFaces (1 + 1) T) {v} ∧ ∀ t ∈ natChainOf {v}, t.card + 0 ≤ 2 + 1 := by
    refine ⟨⟨singleton_nonempty v, fun t ht => ?_, ?_⟩, fun t ht => ?_⟩
    · rw [hchain, mem_singleton] at ht
      exact ht ▸ ⟨hmem, hne⟩
    · rw [hchain, coe_singleton]
      exact Set.pairwise_singleton _ _
    · rw [hchain, mem_singleton] at ht
      subst ht
      omega
  have hd : dualCell (natChainOf {v}) = Finset.equivBitIndices v := by
    simpa [hchain] using (dualCell_spec hch.1.2.2 hch.1.nonempty_chain).1
  refine ⟨?_, hmem, hne.card_pos, by omega⟩
  show A.natLabel 0 _ _ _ = _
  rw [natLabel, if_pos hch, hd]

/-- A vertex in the dual of a side is low if it is that of an edge or a triangle. -/
theorem isLow_ball_iff {v : ℕ} : IsLow (A.ballComplex T ε) {v} ↔
    v ∈ (A.ballComplex T ε).vertices ∧ 2 ≤ (Finset.equivBitIndices v).card := by
  refine ⟨fun h => ⟨h.mem_vertices, ?_⟩, fun ⟨hv, hc⟩ => ?_⟩
  · obtain ⟨hl, -, h0, h3⟩ := label_ball h.mem_vertices
    obtain ⟨y, hy, hy1⟩ := h
    obtain rfl := Option.some_inj.1 (hl.symm.trans hy)
    rw [A.stratum_fst_val h0 (n := 2) h3] at hy1
    omega
  · obtain ⟨hl, -, h0, h3⟩ := label_ball hv
    refine ⟨_, hl, ?_⟩
    rw [A.stratum_fst_val h0 (n := 2) h3]
    omega

/-- The number of the triangle that omits `i`. -/
def triangleNumber (i : Fin (1 + 1 + 2)) : ℕ :=
  Finset.equivBitIndices.symm ((range (1 + 1 + 2)).erase i.val)

theorem card_triangle (i : Fin (1 + 1 + 2)) :
    (Finset.equivBitIndices (triangleNumber i)).card = 3 := by
  rw [triangleNumber, Equiv.apply_symm_apply, card_erase_of_mem (mem_range.2 i.isLt), card_range]

/-- The triangles of a side are its vertices with three members. -/
theorem triangleNumber_mem {i : Fin (1 + 1 + 2)} (hi : i ∈ T) :
    triangleNumber i ∈ (A.ballComplex T ε).vertices := by
  rw [ballComplex_eq_natDual_ballFaces (m := 1) A T ε, mem_vertices_natDual, triangleNumber,
    Equiv.apply_symm_apply]
  have h := card_triangle i
  rw [triangleNumber, Equiv.apply_symm_apply] at h
  exact ⟨mem_ballFaces.2 ⟨erase_subset _ _, Or.inr ⟨i, hi, fun h => (mem_erase.1 h).1 rfl⟩⟩,
    card_pos.1 (by omega), by omega⟩

/-- A side has one colour. -/
theorem toFun_eq_of_side {W : StratifiedComplex D.Label 0} (hW : W = A.ballComplex T ε)
    (f : Colouring W X) {i : Fin (1 + 1 + 2)} (hi : i ∈ T) {v : ℕ} (hv : IsLow W {v}) :
    f.toFun v = f.toFun (triangleNumber i) := by
  subst hW
  have hK : ∀ {v : ℕ}, v ∈ (A.ballComplex T ε).vertices →
      Finset.equivBitIndices v ∈ ballFaces (1 + 1) T := fun {v} hv => by
    rw [ballComplex_eq_natDual_ballFaces (m := 1) A T ε] at hv
    exact (A.mem_vertices_natDual.1 hv).1
  have link : ∀ j ∈ T, ∀ s ⊂ (range (1 + 1 + 2)).erase j.val, s.card = 2 →
      f.toFun (Finset.equivBitIndices.symm s) = f.toFun (triangleNumber j) :=
    fun j hj s hs hs2 => by
    set t := (range (1 + 1 + 2)).erase j.val with ht
    have htK : t ∈ ballFaces (1 + 1) T := mem_ballFaces.2
      ⟨erase_subset _ _, Or.inr ⟨j, hj, fun h => (mem_erase.1 h).1 rfl⟩⟩
    have hsK := (isFiniteComplex_ballFaces (1 + 1) T).mem_of_subset htK hs.subset
    have hs0 : s.Nonempty := card_pos.1 (by omega)
    set a := Finset.equivBitIndices.symm s with ha
    set b := Finset.equivBitIndices.symm t with hb
    have hnc : natChainOf {a, b} = {s, t} := by simp [natChainOf, ha, hb]
    have hch : IsNatChain (ballFaces (1 + 1) T) {a, b} := by
      refine ⟨insert_nonempty _ _, fun r hr => ?_, fun r hr r' hr' _ => ?_⟩
      · rw [hnc] at hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        exacts [⟨hsK, hs0⟩, ⟨htK, hs0.mono hs.subset⟩]
      · rw [hnc] at hr hr'
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr hr'
        rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
        exacts [Or.inl subset_rfl, Or.inl hs.subset, Or.inr hs.subset, Or.inl subset_rfl]
    have ht3 : t.card = 3 := by
      rw [ht, card_erase_of_mem (mem_range.2 j.isLt), card_range]
    have hd : dualCell (natChainOf {a, b}) = s := by
      obtain ⟨h1, h2⟩ := dualCell_spec hch.2.2 hch.nonempty_chain
      rw [hnc] at h1 h2 ⊢
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with h1 | h1
      · exact h1
      · have := card_le_card (h2 s (mem_insert_self _ _))
        rw [h1] at this
        omega
    have hlow : IsLow (A.ballComplex T ε) {a, b} := by
      rw [ballComplex_eq_natDual_ballFaces (m := 1) A T ε]
      refine ⟨A.stratum s.card (natSign (facetSigns 1 ε) (s.sort (· ≤ ·))), ?_, ?_⟩
      · have hle : ∀ r ∈ natChainOf {a, b}, r.card + 0 ≤ 2 + 1 := fun r hr => by
          rw [hnc, mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl <;> omega
        show A.natLabel 0 _ _ _ = _
        rw [natLabel, if_pos ⟨hch, hle⟩, hd]
      · rw [A.stratum_fst_val (by omega) (n := 2) (by omega)]
        omega
    exact f.eq_of_mem _ hlow a (mem_insert_self _ _) b (mem_insert_of_mem (mem_singleton_self _))
  have tri : ∀ j ∈ T, f.toFun (triangleNumber j) = f.toFun (triangleNumber i) := fun j hj => by
    rcases eq_or_ne j i with rfl | hne
    · rfl
    set s := ((range (1 + 1 + 2)).erase j.val).erase i.val with hs
    have hij : i.val ∈ (range (1 + 1 + 2)).erase j.val :=
      mem_erase.2 ⟨fun h => hne (Fin.ext h).symm, mem_range.2 i.isLt⟩
    have hji : j.val ∈ (range (1 + 1 + 2)).erase i.val :=
      mem_erase.2 ⟨fun h => hne (Fin.ext h), mem_range.2 j.isLt⟩
    have hc : s.card = 2 := by
      rw [hs, card_erase_of_mem hij, card_erase_of_mem (mem_range.2 j.isLt), card_range]
    rw [← link j hj s (erase_ssubset hij) hc,
      ← link i hi s (by rw [hs, erase_right_comm]; exact erase_ssubset hji) hc]
  obtain ⟨hv', hc⟩ := isLow_ball_iff.1 hv
  obtain ⟨hsub, h⟩ := mem_ballFaces.1 (hK hv')
  obtain ⟨j, hj, hjt⟩ := h.resolve_left fun h => by rw [h, card_empty] at hc; omega
  rw [← tri j hj]
  have hle : Finset.equivBitIndices v ⊆ (range (1 + 1 + 2)).erase j.val :=
    subset_erase.2 ⟨hsub, hjt⟩
  rcases eq_or_ne (Finset.equivBitIndices v) ((range (1 + 1 + 2)).erase j.val) with e | e
  · rw [triangleNumber, ← e, Equiv.symm_apply_apply]
  · have hlt := Finset.ssubset_iff_subset_ne.2 ⟨hle, e⟩
    have h3 := card_lt_card hlt
    rw [card_erase_of_mem (mem_range.2 j.isLt), card_range] at h3
    rw [← link j hj _ hlt (by omega), Equiv.symm_apply_apply]

variable {E : DefectObj D} {B : DefectBordism (DefectObj.empty D) E}
  {k : Type} [Field k] (w : D.Label 0 → k)

/-- **The amplitude of a side**: the weight of its points times the number of colours with that
constant state at the common boundary. -/
theorem amplitude_side (hT : T.Nonempty) (hB : B.complex = A.ballComplex T ε)
    (φ : State (DefectObj.empty D) X) (ψ : State E X) :
    amplitude w B.toPrebordism φ ψ = pointWeight w (A.ballComplex T ε) *
      Nat.card {c : X // State.ofFun E (fun _ => c) = ψ} := by
  obtain ⟨i, hi⟩ := hT
  have hlow : IsLow B.complex {triangleNumber i} := by
    rw [hB]
    exact isLow_ball_iff.2 ⟨triangleNumber_mem hi, by rw [card_triangle]; omega⟩
  let constant : X → Colouring B.complex X := fun c =>
    { toFun := fun v => open Classical in if IsLow B.complex {v} then c else default
      eq_default := fun v hv => if_neg hv
      eq_of_mem := fun s hs a ha b hb => by
        rw [if_pos (hs.singleton B.frontier ha), if_pos (hs.singleton B.frontier hb)] }
  let e : Colouring B.complex X ≃ X :=
    { toFun := fun f => f.toFun (triangleNumber i)
      invFun := constant
      left_inv := fun f => Colouring.ext_low fun v hv =>
        (if_pos hv).trans (toFun_eq_of_side hB f hi hv).symm
      right_inv := fun c => if_pos hlow }
  rw [amplitude, numColourings, Nat.card_congr (e.subtypeEquiv
    (p := fun f => inState B.toPrebordism f = φ ∧ outState B.toPrebordism f = ψ)
    (q := fun c => State.ofFun E (fun _ => c) = ψ) fun f => ?_)]
  · exact congrArg (fun P => pointWeight w P * _) hB
  · have hφ : inState B.toPrebordism f = φ := Colouring.ext_low fun v hv =>
      absurd hv.mem_faces (by simp [DefectObj.empty, StratifiedComplex.faces,
        StratifiedComplex.empty])
    rw [show outState B.toPrebordism f = State.ofFun E fun _ => e f from
      State.ofFun_congr fun v hv => toFun_eq_of_side hB f hi (isLow_outMap B.hasEnds hv)]
    exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩

/-- The points of a side are its triangles. -/
theorem pointWeight_side : pointWeight w (A.ballComplex T ε) =
    ∏ i ∈ T, w (if ε * (-1) ^ (i : ℕ) = 1 then A.pos else A.neg) := by
  classical
  have hval : ∀ i ∈ T, weightAt w ((A.ballComplex T ε).label {triangleNumber i}) =
      w (if ε * (-1) ^ (i : ℕ) = 1 then A.pos else A.neg) := fun i hi => by
    rw [(label_ball (triangleNumber_mem hi)).1, stratum,
      dif_neg (by rw [card_triangle]; omega), weightAt_zero, triangleNumber,
      Equiv.apply_symm_apply, natSign, inversions_eq_zero (pairwise_sort _ _), sort_toFinset,
      pow_zero, mul_one, facetSigns, sdiff_erase_self (mem_range.2 i.isLt), sum_singleton]
    simp only [id_eq]
  rw [← prod_congr rfl hval, ← prod_image (f := fun v => weightAt w
    ((A.ballComplex T ε).label {v})) fun i _ j _ h => ?_]
  · refine (prod_subset (fun v hv => ?_) fun v hv hn => weightAt_of_ne w fun y hy => hn ?_).symm
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      exact (A.ballComplex T ε).finite_vertices.mem_toFinset.2 (triangleNumber_mem hi)
    · obtain ⟨hl, hK, h0, h3⟩ := label_ball
        ((A.ballComplex T ε).finite_vertices.mem_toFinset.1 hv)
      have hst := A.stratum_fst_val (n := 2) h0 h3
        (natSign (facetSigns 1 ε) ((Finset.equivBitIndices v).sort (· ≤ ·)))
      rw [Option.some_inj.1 (hl.symm.trans hy)] at hst
      obtain ⟨hsub, h⟩ := mem_ballFaces.1 hK
      obtain ⟨j, hj, hjv⟩ := h.resolve_left (card_pos.1 h0).ne_empty
      refine mem_image.2 ⟨j, hj, ?_⟩
      have e : Finset.equivBitIndices v = (range (1 + 1 + 2)).erase j.val :=
        eq_of_subset_of_card_le (subset_erase.2 ⟨hsub, hjv⟩) (by
          rw [card_erase_of_mem (mem_range.2 j.isLt), card_range]
          simp only [Fin.val_zero] at hst
          omega)
      rw [triangleNumber, ← e, Equiv.symm_apply_apply]
  · have e := Finset.equivBitIndices.symm.injective h
    by_contra hne
    have : j.val ∈ (range (1 + 1 + 2)).erase i.val :=
      mem_erase.2 ⟨fun he => hne (Fin.ext he).symm, mem_range.2 j.isLt⟩
    rw [e] at this
    exact (mem_erase.1 this).1 rfl

/-- The common boundary has a low vertex. -/
theorem exists_isLow_seam (hT : T.Nonempty) (hTc : Tᶜ.Nonempty)
    (hE : E.complex = A.seamComplex T ε) : ∃ v, IsLow E.complex {v} := by
  obtain ⟨i, hi⟩ := hT
  obtain ⟨j, hj⟩ := hTc
  set s := ((range (1 + 1 + 2)).erase i.val).erase j.val with hs
  have hij : j.val ∈ (range (1 + 1 + 2)).erase i.val :=
    mem_erase.2 ⟨fun h => mem_compl.1 hj (Fin.ext h ▸ hi), mem_range.2 j.isLt⟩
  have hc : s.card = 2 := by
    rw [hs, card_erase_of_mem hij, card_erase_of_mem (mem_range.2 i.isLt), card_range]
  refine ⟨Finset.equivBitIndices.symm s, ?_⟩
  rw [hE, seamComplex_eq_natDual_sides (m := 1) A T ε]
  have hmem : Finset.equivBitIndices.symm s ∈ (A.natDual 1 _ (isFiniteComplex_sides T)
      (natSign (boundarySigns 1 (Tᶜ.image Fin.val) ε))).vertices := by
    rw [mem_vertices_natDual, Equiv.apply_symm_apply]
    refine ⟨⟨mem_ballFaces.2 ⟨(erase_subset _ _).trans (erase_subset _ _), Or.inr ⟨i, hi, ?_⟩⟩,
      mem_ballFaces.2 ⟨(erase_subset _ _).trans (erase_subset _ _), Or.inr ⟨j, hj, ?_⟩⟩⟩,
      card_pos.1 (by omega), by omega⟩
    · exact fun h => (mem_erase.1 (mem_of_mem_erase h)).1 rfl
    · exact fun h => (mem_erase.1 h).1 rfl
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show (A.natLabel 1 _
    (natSign (boundarySigns 1 (Tᶜ.image Fin.val) ε)) _).isSome from hmem)
  refine ⟨x, hx, ?_⟩
  simp only [natLabel] at hx
  split_ifs at hx with hch
  rw [show dualCell (natChainOf {Finset.equivBitIndices.symm s}) = s by
    simpa [natChainOf] using (dualCell_spec hch.1.2.2 hch.1.nonempty_chain).1] at hx
  have hst := A.stratum_fst_val (p := s.card) (by omega) (n := 2) (by omega)
    (natSign (boundarySigns 1 (Tᶜ.image Fin.val) ε) (s.sort (· ≤ ·)))
  rw [Option.some_inj.1 hx] at hst
  omega

end ColourModel

namespace PlaneModel

open ColourModel

variable {X : Type} [Inhabited X] [Finite X] {k : Type} [Field k]

/-- The weight one at the first kind of point and `t` at the second. -/
def pointValue (t : k) : triangleData.Label 0 → k
  | true => 1
  | false => t

/-- With the first kind of point at both signs the sides have weight one. -/
theorem pointWeight_side_eq_one (t : k) (T : Finset (Fin (1 + 1 + 2))) (ε : ℤˣ) :
    pointWeight (pointValue t) ((planeTuple true).ballComplex T ε) = 1 := by
  rw [pointWeight_side]
  exact prod_eq_one fun i _ => by
    rcases Classical.em (ε * (-1) ^ (i : ℕ) = 1) with h | h
    · rw [if_pos h]; rfl
    · rw [if_neg h]; rfl

/-- The two sides of every move have one matrix. -/
theorem theory_map_side_eq (t : k) {T : Finset (Fin (1 + 1 + 2))} (hT : T.Nonempty)
    (hTc : Tᶜ.Nonempty) {ε : ℤˣ} {E : DefectObj triangleData}
    {B B' : DefectBordism (DefectObj.empty triangleData) E}
    (hB : B.complex = (planeTuple true).ballComplex T ε)
    (hB' : B'.complex = (planeTuple true).ballComplex Tᶜ (-ε)) :
    (theory X (pointValue t)).map B.toHom =
      (theory X (pointValue t)).map B'.toHom := by
  refine congrArg ModuleCat.ofHom (Finsupp.basisSingleOne.ext fun φ => ?_)
  simp only [Finsupp.coe_basisSingleOne, amplitudeMap_single, amplitudeHom_toHom,
    amplitude_side _ hT hB, amplitude_side _ hTc hB', pointWeight_side_eq_one]

/-- **The datum of the algebra of functions on the colours.** -/
def colourDatum (X : Type) [Inhabited X] [Finite X] (t : k) :
    OrbifoldDatum (theory X (pointValue t)) where
  toOrbifoldLabels := planeTuple true
  isModelledAt ε := OrbifoldLabels.isModelledAt_sphereComplex (m := 1)
    (planeTuple_hasLowerSpheres true) ε
  map_move S hS hS' ε := by
    have hSc : Sᶜ.Nonempty := by
      rwa [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
    obtain ⟨E, B, B', hE, hB, hBo, hB', hBo'⟩ :=
      OrbifoldLabels.exists_sideBordisms_of_lowerSpheres (m := 1)
        (planeTuple_hasLowerSpheres true) hS hSc ε
    exact ⟨E, B, B', hE, hB, fun _ _ => congrFun hBo _, hB', fun _ _ => congrFun hBo' _,
      theory_map_side_eq t hS hSc hB hB'⟩

omit [Finite X] in
/-- Each constant state at the common boundary has the coefficient one, and different colours
give different states. -/
theorem amplitude_side_const (t : k) {T : Finset (Fin (1 + 1 + 2))} (hT : T.Nonempty)
    (hTc : Tᶜ.Nonempty) {ε : ℤˣ} {E : DefectObj triangleData}
    (hE : E.complex = (planeTuple true).seamComplex T ε)
    {B : DefectBordism (DefectObj.empty triangleData) E}
    (hB : B.complex = (planeTuple true).ballComplex T ε)
    (φ : State (DefectObj.empty triangleData) X) :
    Function.Injective (fun c : X => State.ofFun E fun _ => c) ∧ ∀ c : X,
      amplitude (pointValue t) B.toPrebordism φ
        (State.ofFun E fun _ => c) = 1 := by
  obtain ⟨v, hv⟩ := exists_isLow_seam (A := planeTuple true) hT hTc hE
  have hinj : Function.Injective (fun c : X => State.ofFun E fun _ => c) := fun a b h => by
    simpa [State.ofFun_apply _ hv] using congrArg (fun θ => θ.toFun v) h
  refine ⟨hinj, fun c => ?_⟩
  rw [amplitude_side _ hT hB, pointWeight_side_eq_one, one_mul]
  have : Nat.card {d : X // State.ofFun E (fun _ => d) = State.ofFun E fun _ => c} = 1 :=
    Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => Subtype.ext (hinj (a.2.trans b.2.symm))⟩, ⟨c, rfl⟩⟩
  rw [this, Nat.cast_one]

/-- With a weight other than one at negative points no datum for the theory has this tuple. -/
theorem toOrbifoldLabels_ne (t : k) (ht : t ≠ 1)
    (O : OrbifoldDatum (theory X (pointValue t))) :
    O.toOrbifoldLabels ≠ planeTuple false := by
  intro h
  have hTc : ({0} : Finset (Fin (1 + 1 + 2)))ᶜ.Nonempty := ⟨1, by decide⟩
  obtain ⟨E, B, B', hE, hB, -, hB', -, hmap⟩ :=
    O.map_move ({0} : Finset (Fin (1 + 1 + 2))) (singleton_nonempty _) (by decide) 1
  rw [h] at hE hB hB'
  obtain ⟨v, hv⟩ := exists_isLow_seam (A := planeTuple false) (singleton_nonempty _) hTc hE
  have φ : State (DefectObj.empty triangleData) X := State.ofFun _ fun _ => default
  set ψ : State E X := State.ofFun E fun _ => default
  have hcard : Nat.card {c : X // State.ofFun E (fun _ => c) = ψ} = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (by
      simpa [State.ofFun_apply _ hv] using congrArg (fun θ => θ.toFun v) (a.2.trans b.2.symm))⟩,
      ⟨default, rfl⟩⟩
  have hcoe : ∀ C : DefectBordism (DefectObj.empty triangleData) E,
      DFunLike.coe (F := State E X →₀ k)
        (amplitudeMap X (pointValue t) C.toHom (Finsupp.single φ 1)) ψ =
          amplitude (pointValue t) C.toPrebordism φ ψ :=
    fun C => by
    classical
    rw [amplitudeMap_single, Finsupp.finsetSum_apply]
    simp [amplitudeHom_toHom, Finsupp.single_apply]
  have hlin : amplitudeMap X (pointValue t) B.toHom = amplitudeMap X (pointValue t) B'.toHom :=
    congrArg ModuleCat.Hom.hom hmap
  have key := (hcoe B).symm.trans ((congrArg (fun g : (State (DefectObj.empty triangleData) X →₀ k)
      →ₗ[k] State E X →₀ k => g (Finsupp.single φ 1) ψ) hlin).trans (hcoe B'))
  rw [amplitude_side _ (singleton_nonempty _) hB, amplitude_side _ hTc hB', hcard,
    pointWeight_side, pointWeight_side, Nat.cast_one, mul_one, mul_one, prod_singleton,
    show ({0} : Finset (Fin (1 + 1 + 2)))ᶜ = {1, 2, 3} by decide,
    prod_insert (by decide), prod_insert (by decide), prod_singleton] at key
  refine ht ?_
  have e : ∀ (s : ℤˣ), (if s = 1 then (planeTuple false).pos else (planeTuple false).neg) =
      if s = 1 then true else false := fun s => rfl
  simp only [e] at key
  simpa [pointValue, show -(-1 : ℤˣ) ^ 3 = 1 by decide] using key.symm

end PlaneModel

end DefectTQFT

end
