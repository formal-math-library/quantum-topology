/-
The Turaev–Viro state sum over all colours does not depend on the triangulation.
-/
import Canon.Lemmas.Checks.TuraevViro.FieldMap
import Canon.Lemmas.Checks.TuraevViro.Pentagon
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TuraevViro.StateSum
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.Independence
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Independence of the triangulation

The state sum `TuraevViro.GluedTetrahedra.turaevViro` over all colours is written for a
triangulation.  At the roots of unity of the source it depends on the manifold alone, and for ideal
triangulations on its interior: the weights satisfy the identities of the moves, by the identity of
Biedenharn and Elliott, and triangulations of one manifold are joined by moves.

## Main results

* `Checks.TuraevViroMoves.turaevViro_eq_of_homeomorph`
* `Checks.TuraevViroMoves.turaevViro_eq`
-/

namespace Checks.TuraevViroMoves

open QuantumGroup _root_.TuraevViro Finset

variable {K : Type} [Field K] {A : Kˣ} {r : ℕ} {M : Type*} [TopologicalSpace M]
  (T : GluedTetrahedra M)

/-- The weights of all colours satisfy the identities of the moves. -/
theorem isMoveSystem (hq : QIntNeZero (K := K) (A ^ 2) r)
    (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K)) :
    Canon.RobertsDouble.IsMoveSystem (fun a : Fin (r - 1) => loop A a)
      (fun a b c => tri A r a b c) (fun a b c d e f => tetra A r a b c d e f)
      (∑ p ∈ range (r - 1), loop A p ^ 2) where
  h_rotate _ _ _ := tri_rotate _ _ _
  h_swap _ _ _ := tri_swap _ _ _
  t_swap01 _ _ _ _ _ _ := tetra_swap01 _ _ _ _ _ _
  t_swap12 _ _ _ _ _ _ := tetra_swap12 _ _ _ _ _ _
  t_swap23 _ _ _ _ _ _ := tetra_swap23 _ _ _ _ _ _
  pentagon e01 e02 e03 e04 e12 e13 e14 e23 e24 := by
    rw [← isPentagon hq hr0 e04 e01 e02 e12 e03 e13 e23 e14 e24, sum_range]
    rfl
  tetrahedronVertex e01 e02 e03 e12 e13 e23 := by
    rw [← sum_newVertex hq hr0]
    simp only [sum_range]

open Classical in
/-- The state sum over all colourings of the edges. -/
theorem sum_kauffmanLinsWeight (hq : QIntNeZero (K := K) (A ^ 2) r) :
    ∑ c ∈ T.admissibleColourings r, T.kauffmanLinsWeight A c =
      ∑ f : T.Edge → Fin (r - 1), (∏ e, loop A (f e)) * (∏ t : T.Tet, tetra A r
          (T.colour (fun e => f e) t 0 1 (by decide)) (T.colour (fun e => f e) t 0 2 (by decide))
          (T.colour (fun e => f e) t 1 2 (by decide)) (T.colour (fun e => f e) t 2 3 (by decide))
          (T.colour (fun e => f e) t 1 3 (by decide)) (T.colour (fun e => f e) t 0 3 (by decide))) *
        ∏ φ : T.Face, tri A r (T.sideColours (fun e => f e) (T.side (φ, false))).1
          (T.sideColours (fun e => f e) (T.side (φ, false))).2.1
          (T.sideColours (fun e => f e) (T.side (φ, false))).2.2 := by
  rw [← sum_filter_of_ne (p := fun f : T.Edge → Fin (r - 1) =>
    (fun e => (f e : ℕ)) ∈ T.admissibleColourings r) (fun f _ hne => ?_)]
  · refine sum_bij' (fun c hc e => (⟨c e, ?_⟩ : Fin (r - 1))) (fun f _ e => f e)
      (fun c hc => mem_filter.2 ⟨mem_univ _, hc⟩) (fun f hf => (mem_filter.1 hf).2)
      (fun c hc => rfl) (fun f hf => rfl) fun c hc => ?_
    · exact mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 hc).1 e)
    · have adm := (mem_filter.1 hc).2
      rw [T.kauffmanLinsWeight_eq hq adm, mul_right_comm]
      refine congr (congrArg _ (congrArg _ (prod_congr rfl fun t _ => ?_)))
        (prod_congr rfl fun φ _ => (if_pos (adm _)).symm)
      exact (if_pos ⟨adm (t, 3), (adm (t, 2)).swap_right, (adm (t, 1)).swap_right,
        (adm (t, 0)).swap_right⟩).symm
  · by_contra hn
    obtain ⟨φ, hφ⟩ : ∃ φ : T.Face, ¬ Admissible r
        (T.sideColours (fun e => f e) (T.side (φ, false))).1
        (T.sideColours (fun e => f e) (T.side (φ, false))).2.1
        (T.sideColours (fun e => f e) (T.side (φ, false))).2.2 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hn (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun e => mem_range.2 (f e).2,
        T.admissible_sideColours hall⟩)
    exact hne (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ φ) (if_neg hφ)))

/-- The weight of a triangle sees the three colours alone. -/
theorem tri_congr {a b c a' b' c' : ℕ} (h : ({a, b, c} : Multiset ℕ) = {a', b', c'}) :
    tri A r a b c = tri A r a' b' c' := by
  simp only [tri, admissible_congr h, faceSymbol_congr A h]

/-- The colours at a tetrahedron, carried to the classes of edges. -/
theorem colourAt_plainEdge (f : T.Edge → Fin (r - 1)) (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    (T.toOtherGluing.plain.colourAt
      (f ∘ (Equiv.ofBijective _ T.plainEdge_bijective).symm) t a b).1 =
        T.colour (fun e => f e) t a b h := by
  rw [TetrahedralGluing.colourAt, dif_neg h, Function.comp_apply]
  refine congrArg (fun e => (f e : ℕ)) ((Equiv.symm_apply_eq _).2 (Subtype.ext ?_))
  show _ = T.toOtherGluing.plain.cell (t, (GluedTetrahedra.localEdgeEquiv.symm _).1)
  rw [show GluedTetrahedra.localEdgeEquiv.symm ⟨{a, b}, card_pair h⟩ =
    ⟨s(a, b), by simpa using h⟩ from (Equiv.symm_apply_eq _).2 (Subtype.ext (by
      simp [GluedTetrahedra.coe_localEdgeEquiv, Sym2.toFinset_mk_eq]))]

open TetrahedralGluing in
/-- The state sum is the sum over colourings with every corner marked. -/
theorem turaevViro_eq_colouringSum (hq : QIntNeZero (K := K) (A ^ 2) r) :
    T.turaevViro r A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * r)) ^ Nat.card T.Vertex *
      MarkedGluing.colouringSum (fun a : Fin (r - 1) => loop A a) (fun a b c => tri A r a b c)
        (fun a b c d e f => tetra A r a b c d e f)
        ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * r))
        ⟨T.toOtherGluing.plain, fun _ => True⟩ := by
  classical
  have hv : IsEmpty (T.toOtherGluing.plain.UnmarkedVertex fun _ => True) := by
    refine ⟨fun ⟨v, hd, hm⟩ => ?_⟩
    obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep v
    induction s using Sym2.ind with
    | h a b =>
      obtain rfl : a = b := hd
      exact hm (t, a) trivial rfl
  rw [GluedTetrahedra.turaevViro, sum_kauffmanLinsWeight T hq]
  simp only [MarkedGluing.colouringSum, Nat.card_of_isEmpty, pow_zero, one_mul]
  congr 1
  rw [← finsum_eq_sum_of_fintype]
  refine finsum_eq_of_bijective _ ((Equiv.ofBijective _ T.plainEdge_bijective).arrowCongr
    (Equiv.refl (Fin (r - 1)))).bijective fun f => ?_
  show _ = T.toOtherGluing.plain.colouringWeight _ _ _
    (f ∘ (Equiv.ofBijective _ T.plainEdge_bijective).symm)
  have he : ∀ (t : T.Tet) (a b : Fin 4) (h : a ≠ b), _ :=
    fun t a b h => colourAt_plainEdge T f t h
  rw [colouringWeight]
  refine congr (congrArg _ (congr (congrArg _ ?_) ?_)) ?_
  · rw [← finprod_eq_prod_of_fintype]
    exact finprod_eq_of_bijective _ (Equiv.ofBijective _ T.plainEdge_bijective).bijective
      fun e => by simp
  · rw [finprod_eq_prod_of_fintype]
    refine prod_congr rfl fun t _ => ?_
    simp only [tetTerm, he t 0 1 (by decide), he t 0 2 (by decide), he t 1 2 (by decide),
      he t 2 3 (by decide), he t 1 3 (by decide), he t 0 3 (by decide)]
  · rw [← finprod_eq_prod_of_fintype]
    let E : T.toOtherGluing.Face ≃ Quot fun f g => T.toOtherGluing.plain.partner f = g :=
      Quot.congr (Equiv.refl (T.Tet × Fin 4)) fun a b =>
        eq_comm (a := b) (b := T.toOtherGluing.partner a)
    refine finprod_eq_of_bijective _ (T.otherFaceEquiv.trans E).bijective fun φ => ?_
    obtain ⟨z, hz⟩ : ∃ z, z = Quot.out ((T.otherFaceEquiv.trans E) φ) := ⟨_, rfl⟩
    have hmem : z = T.side (φ, false) ∨ z = T.side (φ, true) := by
      have hmk : E (T.toOtherGluing.face z) = E (T.toOtherGluing.face (T.side (φ, false))) :=
        hz ▸ Quot.out_eq _
      have h : T.toOtherGluing.face (T.side (φ, false)) = T.toOtherGluing.face z :=
        (E.injective hmk).symm
      rwa [T.toOtherGluing.face_eq_iff, T.toOtherGluing_partner_side] at h
    have hc : ∀ x : T.Tet × Fin 4, faceTerm (fun a b c : Fin (r - 1) => tri A r a b c)
        (T.toOtherGluing.plain.colourAt
          (f ∘ (Equiv.ofBijective _ T.plainEdge_bijective).symm) x.1) x.2 =
          tri A r (T.sideColours (fun e => f e) x).1
            (T.sideColours (fun e => f e) x).2.1 (T.sideColours (fun e => f e) x).2.2 :=
      fun x => by
        simp only [faceTerm, he x.1 _ _ (Fin.succAbove_right_injective.ne
          (show (0 : Fin 3) ≠ 1 by decide)), he x.1 _ _ (Fin.succAbove_right_injective.ne
          (show (0 : Fin 3) ≠ 2 by decide)), he x.1 _ _ (Fin.succAbove_right_injective.ne
          (show (1 : Fin 3) ≠ 2 by decide))]
        rfl
    rw [hc, ← hz]
    rcases hmem with h | h <;> rw [h]
    refine tri_congr ?_
    rw [T.sideColours_multiset, T.sideColours_multiset]
    exact (T.sideMultiset_glue _ φ).symm

section Independence

open TetrahedralGluing GluedTetrahedra

variable {M M' : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M']

/-- Weights with the identities of the moves give one sum for manifolds with homeomorphic
interiors. -/
theorem colouringSum_eq {ι : Type} [Fintype ι] [Nonempty ι] {w : ι → ℂ} {h : ι → ι → ι → ℂ}
    {t : ι → ι → ι → ι → ι → ι → ℂ} {κ η : ℂ} (H : Canon.RobertsDouble.IsMoveSystem w h t κ)
    (hη : η * κ = 1) [ConnectedSpace ↥(TopManifold.boundary 3 M')ᶜ]
    (g : ↥(TopManifold.boundary 3 M)ᶜ ≃ₜ ↥(TopManifold.boundary 3 M')ᶜ)
    (T : GluedTetrahedra M) (T' : GluedTetrahedra M') :
    η ^ Nat.card T.Vertex *
        MarkedGluing.colouringSum w h t η ⟨T.toOtherGluing.plain, fun _ => True⟩ =
      η ^ Nat.card T'.Vertex *
        MarkedGluing.colouringSum w h t η ⟨T'.toOtherGluing.plain, fun _ => True⟩ := by
  obtain ⟨hR, ⟨χ⟩⟩ := T.exists_plain_homeomorph_interior
  obtain ⟨hR', ⟨χ'⟩⟩ := T'.exists_plain_homeomorph_interior
  have χ := g.symm.trans χ
  have hne : ∀ (G : Canon.TetrahedralGluing), G.plain.space → Nonempty G.Tetrahedron := fun G z =>
    ⟨(Quot.exists_rep z).choose.1⟩
  have := hne _ (χ (Classical.arbitrary _)).1
  have := hne _ (χ' (Classical.arbitrary _)).1
  obtain ⟨σ, hfin, hnt, L, hL, hsum, B, hB, hBn, ⟨a⟩⟩ :=
    exists_gluing_offVertices_of_homeomorph T.toOtherGluing hR χ H hη (Nat.card T'.Vertex)
  obtain ⟨σ', hfin', hnt', L', hL', hsum', B', hB', hBn', ⟨a'⟩⟩ :=
    exists_gluing_offVertices_of_homeomorph T'.toOtherGluing hR' χ' H hη (Nat.card T.Vertex)
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOpenEmbedding
    (f := (Subtype.val : ↥(TopManifold.boundary 3 M')ᶜ → M'))
    isOpen_compl_boundary.isOpenEmbedding_subtypeVal
    (Subtype.range_coe.trans compl_boundary_eq).subset
  obtain ⟨b⟩ := TopManifold.nonempty_homeomorph_compl_of_finite (E := EuclideanSpace ℝ (Fin 3))
    (by simp) hB hB' (by
      rw [hBn, hBn', ← Nat.card_congr T.otherVertexEquiv, ← Nat.card_congr T'.otherVertexEquiv]
      omega)
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOpenEmbedding (Y := ↥Bᶜ)
    (f := fun x => x.1.1)
    (isOpen_compl_boundary.isOpenEmbedding_subtypeVal.comp
      hB.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal) (by
      rintro _ ⟨x, rfl⟩
      exact compl_boundary_eq.subset x.1.2)
  let := a.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  have hmove := TetrahedralGluing.markedEquivalent_of_homeomorph hL hL'
    (a.trans (b.trans a'.symm))
  rw [hsum, hsum', hmove.colouringSum_eq H hη, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2
  omega

/-- The state sum at a complex root of unity. -/
theorem turaevViro_eq_complex [ConnectedSpace ↥(TopManifold.boundary 3 M')ᶜ]
    (g : ↥(TopManifold.boundary 3 M)ᶜ ≃ₜ ↥(TopManifold.boundary 3 M')ᶜ)
    (T : GluedTetrahedra M) (T' : GluedTetrahedra M') {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (4 * r) ∨ Odd r ∧ IsPrimitiveRoot A (2 * r)) :
    T.turaevViro r A = T'.turaevViro r A := by
  have hq : QIntNeZero (K := ℂ) (A ^ 2) r := hA.elim qIntNeZero_of_isPrimitiveRoot_four_mul
    fun h => qIntNeZero_of_isPrimitiveRoot_two_mul h.1 h.2
  have hv : A ^ (4 * r) = 1 := hA.elim (fun h => h.pow_eq_one) fun h => by
    rw [show 4 * r = 2 * r * 2 by ring, pow_mul, h.2.pow_eq_one, one_pow]
  have h4 : A ^ 4 ≠ 1 := fun h => by
    rcases hA with hA | ⟨ho, hA⟩
    · have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 4 h)
      omega
    · obtain ⟨n, rfl⟩ := ho
      have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 4 h)
      omega
  have h2 : ((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ) ≠ 0 := fun h => h4 <| by
    have h := mul_eq_one_iff_eq_inv.2 (Units.ext (sub_eq_zero.1 h))
    rwa [← pow_add] at h
  have hr0 : qInt (A ^ 2) (r : ℤ) = (0 : ℂ) := by
    refine (mul_eq_zero.1 ((sub_inv_mul_qInt (A ^ 2) (r : ℤ)).trans ?_)).resolve_left h2
    rw [zpow_neg, zpow_natCast, sub_eq_zero, ← pow_mul]
    refine congrArg Units.val (mul_eq_one_iff_eq_inv.1 ?_)
    rw [← pow_add, ← hv]
    ring_nf
  have : Nonempty (Fin (r - 1)) := ⟨⟨0, by omega⟩⟩
  rw [turaevViro_eq_colouringSum T hq, turaevViro_eq_colouringSum T' hq]
  refine colouringSum_eq (isMoveSystem hq hr0) ?_ g T T'
  rw [div_mul_eq_mul_div, sum_loop_sq hv h4, div_self]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (by omega))

/-- **The state sum does not depend on the triangulation.**  Triangulations, ideal or not, of
compact 3-manifolds with homeomorphic connected interiors have one Turaev–Viro sum. -/
theorem turaevViro_eq_of_homeomorph [ConnectedSpace ↥(TopManifold.boundary 3 M')ᶜ]
    (g : ↥(TopManifold.boundary 3 M)ᶜ ≃ₜ ↥(TopManifold.boundary 3 M')ᶜ)
    (T : GluedTetrahedra M) (T' : GluedTetrahedra M') {r : ℕ} (hr : 2 ≤ r) {F : Type*} [Field F]
    [CharZero F] {A : Fˣ} (hA : IsPrimitiveRoot A (4 * r) ∨ Odd r ∧ IsPrimitiveRoot A (2 * r)) :
    T.turaevViro r A = T'.turaevViro r A := by
  have hint : IsIntegral ℚ (A : F) := by
    have h {n : ℕ} (hn : 0 < n) (h : IsPrimitiveRoot A n) : IsIntegral ℚ (A : F) :=
      ((h.map_of_injective Units.coeHom_injective).isIntegral hn).tower_top
    exact hA.elim (h (by omega)) fun h' => h (by omega) h'.2
  let E := IntermediateField.adjoin ℚ {(A : F)}
  have : Algebra.IsAlgebraic ℚ E := IntermediateField.isAlgebraic_adjoin_simple hint
  let a : E := ⟨A, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  let u : Eˣ := Units.mk0 a fun h => A.ne_zero (congrArg Subtype.val h)
  have hu : Units.map (algebraMap E F : E →* F) u = A := Units.ext rfl
  let φ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ)
  rw [← hu, ← map_turaevViro, ← map_turaevViro]
  refine congrArg _ (φ.injective ?_)
  rw [map_turaevViro, map_turaevViro]
  have h {n : ℕ} (h : IsPrimitiveRoot A n) : IsPrimitiveRoot (Units.map (φ : E →* ℂ) u) n := by
    rw [← hu] at h
    exact (h.of_map_of_injective (Units.map_injective (algebraMap E F).injective)).map_of_injective
      (Units.map_injective φ.injective)
  exact turaevViro_eq_complex g T T' hr (hA.imp h fun h' => ⟨h'.1, h h'.2⟩)

/-- **The state sum of a compact connected 3-manifold** does not depend on the triangulation. -/
theorem turaevViro_eq [ConnectedSpace M] (T T' : GluedTetrahedra M) {r : ℕ} (hr : 2 ≤ r)
    {F : Type*} [Field F] [CharZero F] {A : Fˣ}
    (hA : IsPrimitiveRoot A (4 * r) ∨ Odd r ∧ IsPrimitiveRoot A (2 * r)) :
    T.turaevViro r A = T'.turaevViro r A := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    .ofOther isTopologicalManifoldWithBoundary_of_compact
  obtain ⟨G, -, hG, -⟩ := TopManifold.exists_push_off_boundary hM
  have : ConnectedSpace ↥(TopManifold.boundary 3 M)ᶜ := isConnected_iff_connectedSpace.1
    ⟨⟨G (Classical.arbitrary M, 1), hG _⟩, TopManifold.isPreconnected_compl_boundary hM⟩
  exact turaevViro_eq_of_homeomorph (Homeomorph.refl _) T T' hr hA

end Independence

end Checks.TuraevViroMoves
