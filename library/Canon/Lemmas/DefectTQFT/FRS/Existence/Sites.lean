/-
Layouts of pieces on world sheets, on a given decomposition and on some decomposition.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BlowUp
import Canon.Lemmas.DefectTQFT.FRS.Existence.CutEnds
import Canon.Lemmas.DefectTQFT.FRS.Existence.EdgePoints
import Canon.Lemmas.DefectTQFT.FRS.Existence.FootPiece
import Canon.Lemmas.DefectTQFT.FRS.Existence.InteriorPiece
import Canon.Lemmas.DefectTQFT.FRS.Existence.Directions
import Canon.Lemmas.DefectTQFT.FRS.Existence.FreeStarts
import Canon.Lemmas.DefectTQFT.FRS.Existence.BulkPiece
import Canon.Lemmas.DefectTQFT.FRS.Existence.MarkPiece

/-!
# Layouts exist

The sites of a layout are the vertices of a trivalent decomposition, the insertions on the
boundary, one point on each circle around a bulk insertion and one on each edge inside.  Pieces
there, directed away from the vertices and along the boundary, are joined by the cut segments.
The decomposition can be a given one; then the pieces can avoid a closed set of interior points
which it crosses only in edges, a given point of an edge can be the one chosen there, and the
collar and the pieces at some of the insertions on the boundary can be given as well.

## Main results

* `DefectTQFT.FRS.exists_layout_at`: layouts on a given decomposition along a given collar, with
  given pieces at some boundary insertions.
* `DefectTQFT.FRS.exists_layout_through`: layouts on a given decomposition.
* `DefectTQFT.FRS.exists_layout`: layouts exist.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- **Regions around finitely many points**: pairwise disjoint and off a closed set `B`, given ones
around some of the points and neighbourhoods of the others. -/
theorem exists_siteRegions {Y : Type*} [TopologicalSpace Y] [T2Space Y] {S : Set Y} (hS : S.Finite)
    {ι : Type*} [Finite ι] {K : ι → Set Y} (hK : ∀ i, IsClosed (K i))
    (hKd : Pairwise fun i i' => Disjoint (K i) (K i')) {z : ι → Y} (hz : ∀ i, z i ∈ K i)
    (hSK : ∀ i, S ∩ K i ⊆ {z i}) {B : Set Y} (hB : IsClosed B) (hSB : Disjoint S B)
    (hKB : ∀ i, Disjoint (K i) B) :
    ∃ N : Y → Set Y, (∀ i, N (z i) = K i) ∧ (∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (N x) (N x')) ∧
      (∀ x ∈ S, x ∉ range z → N x ∈ 𝓝 x) ∧ ∀ x, Disjoint (N x) B := by
  classical
  obtain ⟨U, hU, hUd⟩ := hS.t2_separation
  have hzinj : Function.Injective z := fun i i' e => by_contra fun h =>
    disjoint_left.1 (hKd h) (hz i) (e ▸ hz i')
  set R : Set Y := B ∪ ⋃ i, K i with hR
  have hNz : ∀ i, Function.extend z K (fun x => U x ∩ Rᶜ) (z i) = K i := fun i =>
    hzinj.extend_apply _ _ i
  have hN : ∀ x ∉ range z, Function.extend z K (fun x => U x ∩ Rᶜ) x = U x ∩ Rᶜ := fun x hx =>
    Function.extend_apply' _ _ _ fun ⟨i, e⟩ => hx ⟨i, e⟩
  have hKR : ∀ i, Disjoint (K i) Rᶜ := fun i =>
    disjoint_compl_right_iff_subset.2 ((subset_iUnion K i).trans subset_union_right)
  refine ⟨Function.extend z K fun x => U x ∩ Rᶜ, hNz, fun x hx x' hx' hne => ?_,
    fun x hx hxz => ?_, fun x => ?_⟩
  · by_cases h : x ∈ range z <;> by_cases h' : x' ∈ range z
    · obtain ⟨i, rfl⟩ := h
      obtain ⟨i', rfl⟩ := h'
      rw [hNz, hNz]
      exact hKd fun e => hne (by rw [e])
    · obtain ⟨i, rfl⟩ := h
      rw [hNz, hN x' h']
      exact (hKR i).mono_right inter_subset_right
    · obtain ⟨i, rfl⟩ := h'
      rw [hNz, hN x h]
      exact ((hKR i).mono_right inter_subset_right).symm
    · rw [hN x h, hN x' h']
      exact (hUd hx hx' hne).mono inter_subset_left inter_subset_left
  · rw [hN x hxz]
    refine ((hU x).2.inter (hB.union (isClosed_iUnion_of_finite hK)).isOpen_compl).mem_nhds
      ⟨(hU x).1, ?_⟩
    rintro (h | h)
    · exact disjoint_left.1 hSB hx h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hxz ⟨i, (hSK i ⟨hx, hi⟩).symm⟩
  · by_cases h : x ∈ range z
    · obtain ⟨i, rfl⟩ := h
      rw [hNz]
      exact hKB i
    · rw [hN x h]
      exact disjoint_left.2 fun y hy hyB => hy.2 (Or.inl hyB)

/-- **Layouts on a given decomposition along a given collar exist**, with given pieces at the
boundary insertions `S₀` in regions `Q`, leaving a closed set `B` of interior points to the
segments and having a given point as the one middle of its edge. -/
theorem exists_layout_at (D : Double X)
    {germ : X.carrier → EuclideanSpace ℝ (Fin 2)}
    {chart : X.carrier → OpenPartialHomeomorph X.carrier (EuclideanHalfSpace 2)}
    (T : Net.TrivalentNet (range X.bulkPt) (range X.bdryPt) germ chart)
    (hchart : ∀ p, (chart (X.bulkPt p)).extend (𝓡∂ 2) =ᶠ[𝓝 (X.bulkPt p)]
      (chartAt (EuclideanHalfSpace 2) (X.bulkPt p)).extend (𝓡∂ 2))
    (hgerm : ∀ p, germ (X.bulkPt p) = (X.bulkVec p : EuclideanSpace ℝ (Fin 2)))
    (c : BoundaryCollar X.carrier)
    (hc : ∀ q, Manifold.halfLineCoord q.1 ≤ 4 → ∀ p, c.map q ∉ (T.disc p).carrier)
    {B : Set X.carrier} (hB : IsClosed B) (hBi : B ⊆ (𝓡∂ 2).interior X.carrier)
    (hBd : ∀ p, Disjoint (T.disc p).carrier B) (hBJ : Disjoint B (T.junctions ∪ T.feet))
    {E₀ : Set X.carrier} (hE₀ : E₀.Subsingleton)
    (hE₀G : E₀ ⊆ T.carrier \ (B ∪ T.junctions ∪ T.feet))
    (hE₀i : E₀ ⊆ (𝓡∂ 2).interior X.carrier)
    (hE₀d : ∀ e ∈ E₀, ∀ p, Disjoint (connectedComponentIn
      (T.carrier \ (T.junctions ∪ T.feet ∪ range X.bdryPt)) e) (T.disc p).carrier)
    {S₀ : Set X.Bdry} (Q : S₀ → Set X.carrier) (hQc : ∀ b, IsClosed (Q b))
    (hQd : ∀ b b', b ≠ b' → Disjoint (Q b) (Q b'))
    (hQJ : ∀ b, Disjoint (Q b) (T.junctions ∪ T.feet))
    (hQT : ∀ b p, Disjoint (Q b) (T.disc p).carrier) (hQB : ∀ b, Disjoint (Q b) B)
    (hQb : ∀ (b : S₀) b', X.bdryPt b' ∈ Q b → b' = b)
    (hQG : ∀ b, Q b ∩ T.carrier ⊆ (𝓡∂ 2).boundary X.carrier)
    (W₁ : S₀ → Net.Disc X.carrier) (θ₁ : S₀ → Fin 2 → ℝ → ℝ)
    (P₁ : ∀ b : S₀, Piece c T.carrier (Q b) ∅ (X.bdryPt b) (W₁ b) (θ₁ b))
    (hcen₁ : ∀ b, (W₁ b).centrePt = X.bdryPt b)
    (hstar₁ : ∀ b, Net.IsStar T.carrier (W₁ b) (θ₁ b)) (hW₁ : ∀ b, (W₁ b).carrier ⊆ Q b)
    (hcut₁ : ∀ b j, (W₁ b).rayCurve (θ₁ b) j ((P₁ b).a j) ∈ (𝓡∂ 2).boundary X.carrier)
    (htw₁ : ∀ b, (P₁ b).part.HasTwists) :
    ∃ (L : Layout c) (Φ : X.Bulk → ℝ × ℝ → X.carrier)
      (O : X.Bulk → Set (ℝ × ℝ)), (∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p')) ∧
      (∀ p, IsFieldChart p (Φ p) (O p)) ∧
      (∀ i, ∀ p ∈ L.marks i, (L.piece i).part.HasColumns D p (Φ p) (O p)) ∧
      (∀ i, (L.piece i).part.HasTwists) ∧
      L.carrier = T.carrier ∧
      (∀ p, Disjoint (Φ p '' O p) B ∧ ∀ b, Disjoint (Φ p '' O p) (Q b)) ∧
      (∀ i, L.point i ∉ B ∧ Disjoint (L.disc i).carrier B ∧ Disjoint (L.region i) B) ∧
      (∀ i i', i ≠ i' → Disjoint (L.disc i).carrier (L.region i')) ∧
      T.junctions ∪ T.feet ⊆ range L.point ∧
      (∀ e ∈ E₀, ∃ i, L.point i = e ∧ L.size i = 2 ∧ (∀ j, (L.piece i).out j = false) ∧
        ∀ i', L.point i' ∈ connectedComponentIn
          (T.carrier \ (T.junctions ∪ T.feet ∪ range X.bdryPt)) e → L.point i' = e) ∧
      ∀ b : S₀, ∃ i, L.placed i = ⟨T.carrier, X.bdryPt b, Q b, ∅, 2, W₁ b, θ₁ b, P₁ b⟩ := by
  classical
  let at' : X.Bulk → ↥(range X.bulkPt) := fun p => ⟨X.bulkPt p, mem_range_self p⟩
  -- the collar
  have hint : ∀ p, ∀ y ∈ (T.disc p).carrier, y ∈ (𝓡∂ 2).interior X.carrier := fun p y hy => by
    rw [← (𝓡∂ 2).compl_boundary]
    exact (T.disc p).not_isBoundaryPoint (T.disc_off p) hy
  have : Finite ↥(range X.bulkPt) := (finite_range _).to_subtype
  set J := T.junctions with hJdef
  set F := T.feet with hFdef
  -- the bulk insertions
  choose Φ O K W θ P hO hsq hinj hsm hmaps hposi h00 hgm hfield hKc hΦK hKW hKJ hstar hWΦ hout
    hcols using fun p : X.Bulk => exists_piece_bulk D c (G := T.carrier) (J := J) p (T.disc (at' p))
      (T.rad_pos _) (T.rad_lt _) (by rw [T.disc_chart]; exact hchart p) (T.disc_centre _)
      (T.disc_off _)
      (by
        obtain ⟨a, ha, hag⟩ := T.germ_eq (at' p)
        exact ⟨a, ha, (hgerm p).symm.trans hag⟩)
      (T.circle_subset _) (T.around _) (T.junctions_around _) T.junctions_subset
      fun y hy => c.push_eq_self fun q hq e => hc q hq (at' p) (e ▸ hy)
  set z : X.Bulk → X.carrier := fun p => (W p).centrePt with hz
  have hKd : ∀ p p', p ≠ p' → Disjoint (K p) (K p') := fun p p' h =>
    (T.disc_apart (at' p) (at' p') fun e => h (X.bulkPt_injective (congrArg Subtype.val e))).mono
      ((hKW p).trans (T.disc _).openPart_subset_carrier)
      ((hKW p').trans (T.disc _).openPart_subset_carrier)
  have hKi : ∀ p, K p ⊆ (𝓡∂ 2).interior X.carrier := fun p y hy =>
    hint _ y ((T.disc _).openPart_subset_carrier (hKW p hy))
  have hzK : ∀ p, z p ∈ K p := fun p =>
    hΦK p (hWΦ p ((W p).openPart_subset_carrier (W p).centrePt_mem_openPart))
  have hbi : ∀ {y}, y ∈ (𝓡∂ 2).boundary X.carrier → ∀ p, y ∉ K p := fun {y} hy p h =>
    disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hKi p h) hy
  have hJF : ∀ p y, y ∈ J ∪ F → y ∉ K p := fun p y hy h => hy.elim
    (fun hy => disjoint_left.1 (hKJ p) h hy) fun hy => hbi (T.feet_boundary hy) p h
  -- the middles
  set V : Set X.carrier := J ∪ F ∪ range X.bdryPt ∪ range z with hVdef
  have hzG : ∀ p, z p ∈ T.carrier := fun p => (hstar p).centrePt_mem
  have hVG : V ⊆ T.carrier := union_subset (union_subset (union_subset T.junctions_subset
    (T.feet_boundary.trans T.net.boundary_subset))
      ((range_subset_iff.2 X.bdryPt_boundary).trans T.net.boundary_subset))
    (range_subset_iff.2 hzG)
  have hVfin : V.Finite := ((T.junctions_finite.union T.feet_finite).union (finite_range _)).union
    (finite_range _)
  have hJFV : J ∪ F ⊆ V := fun y hy => Or.inl (Or.inl hy)
  have hline : ∀ x ∈ T.carrier \ V, ∃ (W : Net.Disc X.carrier) (t : ℝ), W.centrePt = x ∧
      Net.IsStar T.carrier W ![fun _ => t, fun _ => t + π] := fun x hx =>
    T.straight x ⟨hx.1, fun h => hx.2 (hJFV h)⟩
  have hmeetV : ∀ x ∈ T.carrier, (connectedComponentIn T.carrier x ∩ V).Nonempty := fun x hx =>
    (T.meets x hx).mono (inter_subset_inter_right _ hJFV)
  have hKV : ∀ p, V ∩ K p ⊆ {z p} := by
    rintro p y ⟨((hy | hy) | hy), hyK⟩
    · exact absurd hyK (hJF p y hy)
    · obtain ⟨b, rfl⟩ := hy
      exact absurd hyK (hbi (X.bdryPt_boundary b) p)
    · obtain ⟨p', rfl⟩ := hy
      by_cases h : p' = p
      · rw [h, mem_singleton_iff]
      · exact absurd hyK ((hKd p' p h).notMem_of_mem_left (hzK p'))
  have hKB : ∀ p, Disjoint (K p) B := fun p =>
    (hBd (at' p)).mono_left ((hKW p).trans (T.disc _).openPart_subset_carrier)
  have hBb : ∀ {y}, y ∈ (𝓡∂ 2).boundary X.carrier → y ∉ B := fun {y} hy h =>
    disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hBi h) hy
  have hVB : Disjoint V B := by
    rw [disjoint_left]
    rintro y ((hy | ⟨b, rfl⟩) | ⟨p, rfl⟩)
    exacts [disjoint_right.1 hBJ hy, hBb (X.bdryPt_boundary b), disjoint_left.1 (hKB p) (hzK p)]
  have hE₀m : ∀ e ∈ E₀, e ∈ T.carrier \ (J ∪ F ∪ range X.bdryPt) := fun e he => by
    refine ⟨(hE₀G he).1, ?_⟩
    rintro (h | ⟨b, hb⟩)
    · exact (hE₀G he).2 (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    · exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hE₀i he)
        (hb ▸ X.bdryPt_boundary b)
  have hE₀K : ∀ p, Disjoint E₀ (K p) := fun p => disjoint_left.2 fun e he hK =>
    disjoint_left.1 (hE₀d e he (at' p)) (mem_connectedComponentIn (hE₀m e he))
      ((T.disc _).openPart_subset_carrier (hKW p hK))
  have hE₀V : E₀ ⊆ (T.carrier \ V) ∩ (𝓡∂ 2).interior X.carrier := fun e he => by
    refine ⟨⟨(hE₀G he).1, ?_⟩, hE₀i he⟩
    rintro (h | ⟨p, hp⟩)
    · exact (hE₀m e he).2 h
    · exact disjoint_left.1 (hE₀K p) he (hp ▸ hzK p)
  obtain ⟨E, hEfin, hE₀E, hEsub, hEint, hEK, hEB, hEuniq⟩ := Net.exists_middles T.net hVfin hVG
    hline hmeetV K z W θ hKc hKd hKV
    (fun p => ⟨rfl, hstar p, fun v hv hvW => hKV p ⟨hv, hΦK p (hWΦ p hvW)⟩⟩)
    (fun p => by
      obtain ⟨v, hv, hvJ⟩ := T.meets (z p) (hzG p)
      exact ⟨v, hJFV hvJ, fun e => hJF p v hvJ (e ▸ hzK p), hv⟩)
    hB hVB hKB hE₀ hE₀V hE₀K (disjoint_left.2 fun e he h => (hE₀G he).2 (Or.inl (Or.inl h)))
  -- the sites and their neighbourhoods
  set S : Set X.carrier := V ∪ E with hSdef
  have hSfin : S.Finite := hVfin.union hEfin
  set g : S₀ → X.carrier := fun b => X.bdryPt b with hgdef
  have hg : Function.Injective g := fun b b' e => Subtype.ext (X.bdryPt_injective e)
  have hgz : ∀ b, g b ∉ range z := fun b ⟨p, (e : z p = g b)⟩ =>
    hbi (X.bdryPt_boundary b) p (show g b ∈ K p from e ▸ hzK p)
  have hzinj : Function.Injective z := fun p p' e => by_contra fun h =>
    disjoint_left.1 (hKd p p' h) (hzK p) (e ▸ hzK p')
  have hKQ : ∀ p b, Disjoint (K p) (Q b) := fun p b =>
    (hQT b (at' p)).symm.mono_left ((hKW p).trans (T.disc _).openPart_subset_carrier)
  have hSK : ∀ p, S ∩ K p ⊆ {z p} := by
    rintro p y ⟨hy | hy, hyK⟩
    · exact hKV p ⟨hy, hyK⟩
    · exact absurd hyK (disjoint_left.1 (hEK p) hy)
  have hSQ : ∀ b, S ∩ Q b ⊆ {g b} := by
    rintro b y ⟨((hy | ⟨b', rfl⟩) | ⟨p, rfl⟩) | hy, hyQ⟩
    · exact absurd hy (disjoint_left.1 (hQJ b) hyQ)
    · exact congrArg X.bdryPt (hQb b b' hyQ)
    · exact absurd hyQ (disjoint_left.1 (hKQ p b) (hzK p))
    · exact absurd (hQG b ⟨hyQ, (hEsub hy).1⟩)
        (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hEint hy))
  obtain ⟨Nb, hNbzg, hNbd, hNbn, hNbB⟩ := exists_siteRegions hSfin (K := Sum.elim K Q)
    (z := Sum.elim z g) (Sum.rec (fun p => (hKc p).isClosed) hQc)
    (by
      rintro (p | b) (p' | b') h
      exacts [hKd p p' fun e => h (congrArg _ e), hKQ p b', (hKQ p' b).symm,
        hQd b b' fun e => h (congrArg _ e)])
    (Sum.rec hzK fun b => show X.bdryPt b ∈ Q b from hcen₁ b ▸ hW₁ b
      ((W₁ b).openPart_subset_carrier (W₁ b).centrePt_mem_openPart))
    (Sum.rec hSK hSQ) hB (hVB.union_left hEB) (Sum.rec hKB hQB)
  have hNbz : ∀ p, Nb (z p) = K p := fun p => hNbzg (Sum.inl p)
  have hNbg : ∀ b, Nb (g b) = Q b := fun b => hNbzg (Sum.inr b)
  have hrare : ∀ x, x ∉ range z → x ∉ range g → x ∈ S → Nb x ∈ 𝓝 x := fun x hxz hxg hx =>
    hNbn x hx fun ⟨i, e⟩ => i.rec (fun p e => hxz ⟨p, e⟩) (fun b e => hxg ⟨b, e⟩) e
  -- the pieces
  have hsite : ∀ x : ↥S, ∃ (n : ℕ) (W' : Net.Disc X.carrier) (θ' : Fin n → ℝ → ℝ)
      (U : Set X.carrier) (F' : Piece c T.carrier U {p | z p = x.1} x.1 W' θ'),
      W'.centrePt = x.1 ∧ Net.IsStar T.carrier W' θ' ∧ W'.carrier ⊆ Nb x.1 ∧ U ⊆ Nb x.1 ∧
      (x.1 ∈ E → n = 2 ∧ ∀ j, F'.out j = false) ∧
      (∀ j, W'.rayCurve θ' j (F'.a j) ∉ (𝓡∂ 2).boundary X.carrier →
        F'.out j = decide (x.1 ∉ E)) ∧
      (∀ p, z p = x.1 → F'.part.HasColumns D p (Φ p) (O p)) ∧ F'.part.HasTwists ∧
      ∀ b, x.1 = g b → (⟨T.carrier, x.1, U, _, n, W', θ', F'⟩ : PlacedPiece c) =
        ⟨T.carrier, X.bdryPt b, Q b, ∅, 2, W₁ b, θ₁ b, P₁ b⟩ := by
    rintro ⟨x, hx⟩
    by_cases hxz : x ∈ range z
    · obtain ⟨p, rfl⟩ := hxz
      have hB : {p' | z p' = z p} = {p} := by
        ext p'
        exact hzinj.eq_iff
      have hpE : z p ∉ E := fun h => disjoint_left.1 (hEK p) h (hzK p)
      show ∃ (n : ℕ) (W' : Net.Disc X.carrier) (θ' : Fin n → ℝ → ℝ) (U : Set X.carrier)
        (F' : Piece c T.carrier U {p' | z p' = z p} (z p) W' θ'), _
      rw [hB]
      refine ⟨2, W p, θ p, Φ p '' O p, P p, rfl, hstar p, ?_, ?_, fun h => absurd h hpE,
        fun j _ => ?_, fun p' e => ?_, (P p).hasTwists fun b e => hbi (X.bdryPt_boundary b) p ?_,
        fun b e => absurd ⟨p, e⟩ (hgz b)⟩
      · rw [hNbz]
        exact (hWΦ p).trans (hΦK p)
      · rw [hNbz]
        exact hΦK p
      · rw [hout p j, decide_eq_true hpE]
      · obtain rfl := hzinj e
        exact ⟨hfield p', hcols p'⟩
      · rw [e]
        exact hzK p
    have hB : {p | z p = x} = ∅ := eq_empty_of_forall_notMem fun p e => hxz ⟨p, e⟩
    have hcol : ∀ {n} {W' : Net.Disc X.carrier} {θ' : Fin n → ℝ → ℝ} {U}
        (F' : Piece c T.carrier U ∅ x W' θ'), ∀ p, z p = x →
          F'.part.HasColumns D p (Φ p) (O p) := fun _ p e => absurd ⟨p, e⟩ hxz
    by_cases hxg : x ∈ range g
    · obtain ⟨b, rfl⟩ := hxg
      have hgE : g b ∉ E := fun h => (hEsub h).2 (Or.inl (Or.inr ⟨b, rfl⟩))
      rw [hB]
      refine ⟨2, W₁ b, θ₁ b, Q b, P₁ b, hcen₁ b, hstar₁ b, (hW₁ b).trans (hNbg b).ge,
        (hNbg b).ge, fun h => absurd h hgE, fun j hj => absurd (hcut₁ b j) hj,
        hcol (P₁ b), htw₁ b, fun b' e => ?_⟩
      obtain rfl := hg e
      rfl
    have hN := hrare x hxz hxg hx
    have hinner : ∀ {n} (edge : Bool) {W₀ : Net.Disc X.carrier} {θ₀ : Fin n → ℝ → ℝ},
        W₀.centrePt = x → Net.IsStar T.carrier W₀ θ₀ → x ∈ (𝓡∂ 2).interior X.carrier →
        (n = if edge then 2 else 3) → (x ∈ E ↔ edge = true) →
        ∃ (W' : Net.Disc X.carrier) (θ' : Fin n → ℝ → ℝ)
          (F' : Piece c T.carrier W'.openPart ∅ x W' θ'),
          W'.centrePt = x ∧ Net.IsStar T.carrier W' θ' ∧ W'.carrier ⊆ Nb x ∧
          (x ∈ E → n = 2) ∧ (∀ j, F'.out j = decide (x ∉ E)) ∧ F'.part.HasTwists := by
      intro n edge W₀ θ₀ he hs hxi hn hedge
      obtain ⟨r, hr, hrle, hsub⟩ := W₀.exists_shrink_subset (U := Nb x ∩ (𝓡∂ 2).interior X.carrier)
        (by
          rw [he]
          exact inter_mem hN ((ModelWithCorners.isOpen_interior (n := ∞) (by simp)).mem_nhds hxi))
      have hsub' := hsub r hr hrle le_rfl
      obtain ⟨F', hF'⟩ := exists_piece_interior c (hs.shrink hr hrle)
        (hsub'.trans inter_subset_right) edge hn
      have hcen : (W₀.shrink r hr hrle).centrePt = x := he
      rw [← hcen] at hedge ⊢
      refine ⟨_, _, F', rfl, hs.shrink hr hrle, hcen.symm ▸ hsub'.trans inter_subset_left,
        fun h => by simp [hn, hedge.1 h], fun j => ?_,
        F'.hasTwists fun b e => disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
          (hcen ▸ hxi) (e ▸ X.bdryPt_boundary b)⟩
      rw [hF' j]
      cases edge <;> simp [hedge]
    rw [hB]
    have hno : ∀ b, x = g b → False := fun b e => hxg ⟨b, e.symm⟩
    by_cases hxE : x ∈ E
    · obtain ⟨W₀, t, he, hs⟩ := hline x (hEsub hxE)
      obtain ⟨W', θ', F', h1, h2, h3, h4, h5, h6⟩ :=
        hinner true he hs (hEint hxE) rfl (iff_of_true hxE rfl)
      exact ⟨2, W', θ', _, F', h1, h2, h3, W'.openPart_subset_carrier.trans h3,
        fun h => ⟨h4 h, fun j => by simp [h5 j, hxE]⟩, fun j _ => h5 j, hcol F', h6,
        fun b e => (hno b e).elim⟩
    rcases hx with ((hxJF | hxQ) | hxz') | hxE'
    · obtain ⟨W₀, θ₀, he, hs⟩ := T.trivalent x hxJF
      rcases hxJF with hxJ | hxF
      · obtain ⟨W', θ', F', h1, h2, h3, h4, h5, h6⟩ := hinner false he hs (by
          rw [← (𝓡∂ 2).compl_boundary]
          exact T.junctions_interior x hxJ) rfl (iff_of_false hxE Bool.false_ne_true)
        exact ⟨3, W', θ', _, F', h1, h2, h3, W'.openPart_subset_carrier.trans h3,
          fun h => absurd h hxE, fun j _ => h5 j, hcol F', h6, fun b e => (hno b e).elim⟩
      · subst he
        have hbQ : ∀ b, X.bdryPt b ≠ W₀.centrePt := fun b e =>
          disjoint_left.1 T.feet_marks hxF ⟨b, e⟩
        obtain ⟨W', θ', F', h1, h2, h3, h4⟩ := exists_piece_foot c T.net hs
          ⟨T.feet_boundary hxF, fun ⟨b, e⟩ => hbQ b e⟩ hN
        exact ⟨3, W', θ', _, F', h1, h3, h2, W'.openPart_subset_carrier.trans h2,
          fun h => absurd h hxE, fun j hj => by rw [h4 j hj, decide_eq_true hxE], hcol F',
          F'.hasTwists hbQ, fun b e => (hno b e).elim⟩
    · obtain ⟨b, rfl⟩ := hxQ
      obtain ⟨W₀, t, he, hs⟩ := T.straight (X.bdryPt b)
        ⟨T.net.boundary_subset (X.bdryPt_boundary b), fun h => h.elim
          (fun h => T.junctions_interior _ h (X.bdryPt_boundary b))
          fun h => disjoint_left.1 T.feet_marks h ⟨b, rfl⟩⟩
      obtain ⟨W', θ', F', h1, h2, h3, h4, h5⟩ := exists_piece_mark c T.net b he hs hN
      refine ⟨2, W', θ', _, F', h1, h3, h2, W'.openPart_subset_carrier.trans h2,
        fun h => absurd h hxE,
        fun j hj => absurd (h4 j) hj, hcol F', fun b' r hr => ?_, fun b' e => (hno b' e).elim⟩
      obtain ⟨d, hd, hd'⟩ := hr
      obtain rfl := X.bdryPt_injective (F'.boundaryField_at b' d hd)
      exact h5 r ⟨d, hd, hd'⟩
    · exact absurd hxz' hxz
    · exact absurd hxE' hxE
  choose n D' θ' U F' hcen hstar' hD'N hUN hmid hout' hcols' htw hplaced using hsite
  -- the segments
  have hSG : S ⊆ T.carrier := union_subset hVG (hEsub.trans sdiff_subset)
  have hrange : range (fun i : ↥S => (D' i).centrePt) = S := by
    rw [show (fun i : ↥S => (D' i).centrePt) = Subtype.val from funext hcen, Subtype.range_coe]
  have hinjc : Function.Injective fun i : ↥S => (D' i).centrePt := fun i i' e =>
    Subtype.ext ((hcen i).symm.trans (Eq.trans e (hcen i')))
  have hapart : ∀ i i' : ↥S, i ≠ i' → Disjoint (D' i).carrier (D' i').carrier := fun i i' h =>
    (hNbd i.1 i.2 i'.1 i'.2 fun e => h (Subtype.ext e)).mono (hD'N i) (hD'N i')
  have hlineS : ∀ x ∈ T.carrier \ S, ∃ (W : Net.Disc X.carrier) (t : ℝ), W.centrePt = x ∧
      Net.IsStar T.carrier W ![fun _ => t, fun _ => t + π] := fun x hx =>
    hline x ⟨hx.1, fun h => hx.2 (Or.inl h)⟩
  have : Finite ↥S := hSfin.to_subtype
  obtain ⟨N, γ₀, slot, hcuts⟩ := Net.exists_isCuts (D := D') (θ := θ')
    (a := fun i => (F' i).a) T.net hrange hinjc hlineS
    (fun x hx => (T.meets x hx).mono (inter_subset_inter_right _ (hJFV.trans subset_union_left)))
    hstar' hapart fun i j => (F' i).a_mem j
  have hlev : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  obtain ⟨f, hdir, hsides', hcolour⟩ := exists_directions F' hstar' hlineS
    (fun y hy => Or.inl (Or.inl (Or.inr hy))) hcuts fun σ hi => by
    have key := Net.IsCuts.middle_iff_not (by rwa [hrange]) hstar' hapart
      (fun i j => (F' i).a_mem j) (fun i : ↥S => i.1 ∈ E) (fun i h => (hmid i h).1) (V := V)
      ?_ hmeetV σ ?_
    · have hdec : ∀ e, (F' (slot (σ, e)).1).out (slot (σ, e)).2 =
          decide ((slot (σ, e)).1.1 ∉ E) := fun e =>
        hout' _ _ fun hb => hi _ (hlev e) (hcuts.point σ e ▸ hb)
      rw [hdec, hdec]
      by_cases h : (slot (σ, true)).1.1 ∈ E
      · have h' : (slot (σ, false)).1.1 ∉ E := fun hf => key.1 hf h
        simp [h, h']
      · simp [h, key.2 h]
    · ext x
      constructor
      · intro hx
        refine ⟨⟨x, Or.inl hx⟩, fun hE => (hEsub hE).2 hx, hcen _⟩
      · rintro ⟨i, hi', rfl⟩
        show (D' i).centrePt ∈ V
        rw [hcen]
        exact i.2.resolve_right hi'
    · rintro x hx ⟨s, hs, rfl⟩
      obtain ⟨e, ⟨heE, hec⟩, huni⟩ := hEuniq _ hx (by
        rw [← (𝓡∂ 2).compl_boundary]
        exact hi s hs)
      refine ⟨⟨e, Or.inr heE⟩, ⟨heE, (hcen _).symm ▸ hec⟩, fun i hi' => Subtype.ext ?_⟩
      exact huni i.1 ⟨hi'.1, hcen i ▸ hi'.2⟩
  have hcuts' := hcuts.flip f
  have : Fintype ↥S := Fintype.ofFinite _
  let L : Layout c :=
    { carrier := T.carrier
      boundary_subset := T.net.boundary_subset
      faces := T.faces
      Site := ↥S
      size := n
      point := Subtype.val
      disc := D'
      angle := θ'
      region := U
      marks := fun i => {p | z p = i.1}
      centre := hcen
      injective_point := Subtype.val_injective
      star := hstar'
      region_apart := fun i i' h =>
        (hNbd i.1 i.2 i'.1 i'.2 fun e => h (Subtype.ext e)).mono (hUN i) (hUN i')
      bulk := fun p => ⟨⟨z p, Or.inl (Or.inr ⟨p, rfl⟩)⟩, rfl, fun i hi =>
        Subtype.ext (hi : z p = i.1).symm⟩
      bdry := fun b => ⟨⟨X.bdryPt b, Or.inl (Or.inl (Or.inr ⟨b, rfl⟩))⟩, rfl⟩
      piece := F'
      Seg := Fin N
      curve := fun σ s => γ₀ σ (if f σ then 1 - s else s)
      ray := fun x => slot (x.1, xor x.2 (f x.1))
      cuts := by
        rw [Subtype.range_coe]
        exact hcuts'
      directed := hdir
      sides := hsides'
      colour := fun σ => hcolour σ _ _ }
  refine ⟨L, Φ, O, fun p p' h => (hKd p p' h).mono (hΦK p) (hΦK p'),
    fun p => ⟨hO p, hsq p, hinj p, hsm p, hmaps p, hposi p, h00 p, hgm p⟩,
    fun i p hp => hcols' i p hp, htw, rfl,
    fun p => ⟨(hKB p).mono_left (hΦK p), fun b => (hKQ p b).mono_left (hΦK p)⟩,
    fun i => ⟨i.2.elim (fun h => disjoint_left.1 hVB h) (fun h => disjoint_left.1 hEB h),
      (hNbB i.1).mono_left (hD'N i), (hNbB i.1).mono_left (hUN i)⟩,
    fun i i' h => (hNbd i.1 i.2 i'.1 i'.2 fun e => h (Subtype.ext e)).mono (hD'N i) (hUN i'),
    fun y hy => ⟨⟨y, Or.inl (hJFV hy)⟩, rfl⟩, fun e he => ?_,
    fun b => ⟨⟨g b, Or.inl (Or.inl (Or.inr ⟨b, rfl⟩))⟩,
      hplaced ⟨g b, Or.inl (Or.inl (Or.inr ⟨b, rfl⟩))⟩ b rfl⟩⟩
  obtain ⟨h2, hout₂⟩ := hmid ⟨e, Or.inr (hE₀E he)⟩ (hE₀E he)
  refine ⟨⟨e, Or.inr (hE₀E he)⟩, rfl, h2, hout₂, fun i hi => ?_⟩
  -- the edge of `e` has no other site
  set Ce := connectedComponentIn (T.carrier \ (J ∪ F ∪ range X.bdryPt)) e
  have hCe : Ce ⊆ T.carrier \ V := fun y hy => by
    refine ⟨(connectedComponentIn_subset _ _ hy).1, ?_⟩
    rintro (h | ⟨p, rfl⟩)
    · exact (connectedComponentIn_subset _ _ hy).2 h
    · exact disjoint_left.1 (hE₀d e he (at' p)) hy
        ((T.disc _).openPart_subset_carrier (hKW p (hzK p)))
  have hsub : Ce ⊆ connectedComponentIn (T.carrier \ V) e :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hE₀m e he)) hCe
  exact (hEuniq e (hE₀V he).1 (hE₀i he)).unique
    ⟨i.2.resolve_left (hCe hi).2, hsub hi⟩
    ⟨hE₀E he, mem_connectedComponentIn (hE₀V he).1⟩

/-- **Layouts on a given decomposition exist**, leaving a closed set `B` of interior points to the
segments and the collar, and having a given point as the one middle of its edge. -/
theorem exists_layout_through (D : Double X)
    {germ : X.carrier → EuclideanSpace ℝ (Fin 2)}
    {chart : X.carrier → OpenPartialHomeomorph X.carrier (EuclideanHalfSpace 2)}
    (T : Net.TrivalentNet (range X.bulkPt) (range X.bdryPt) germ chart)
    (hchart : ∀ p, (chart (X.bulkPt p)).extend (𝓡∂ 2) =ᶠ[𝓝 (X.bulkPt p)]
      (chartAt (EuclideanHalfSpace 2) (X.bulkPt p)).extend (𝓡∂ 2))
    (hgerm : ∀ p, germ (X.bulkPt p) = (X.bulkVec p : EuclideanSpace ℝ (Fin 2)))
    {B : Set X.carrier} (hB : IsClosed B) (hBi : B ⊆ (𝓡∂ 2).interior X.carrier)
    (hBd : ∀ p, Disjoint (T.disc p).carrier B) (hBJ : Disjoint B (T.junctions ∪ T.feet))
    {E₀ : Set X.carrier} (hE₀ : E₀.Subsingleton)
    (hE₀G : E₀ ⊆ T.carrier \ (B ∪ T.junctions ∪ T.feet))
    (hE₀i : E₀ ⊆ (𝓡∂ 2).interior X.carrier)
    (hE₀d : ∀ e ∈ E₀, ∀ p, Disjoint (connectedComponentIn
      (T.carrier \ (T.junctions ∪ T.feet ∪ range X.bdryPt)) e) (T.disc p).carrier) :
    ∃ (c : BoundaryCollar X.carrier) (L : Layout c) (Φ : X.Bulk → ℝ × ℝ → X.carrier)
      (O : X.Bulk → Set (ℝ × ℝ)), (∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p')) ∧
      (∀ p, IsFieldChart p (Φ p) (O p)) ∧
      (∀ i, ∀ p ∈ L.marks i, (L.piece i).part.HasColumns D p (Φ p) (O p)) ∧
      (∀ i, (L.piece i).part.HasTwists) ∧
      L.carrier = T.carrier ∧ Disjoint (range c.map) B ∧
      (∀ p, Disjoint (Φ p '' O p) B) ∧
      (∀ i, L.point i ∉ B ∧ Disjoint (L.disc i).carrier B ∧ Disjoint (L.region i) B) ∧
      T.junctions ∪ T.feet ⊆ range L.point ∧
      ∀ e ∈ E₀, ∃ i, L.point i = e ∧ L.size i = 2 ∧ (∀ j, (L.piece i).out j = false) ∧
        ∀ i', L.point i' ∈ connectedComponentIn
          (T.carrier \ (T.junctions ∪ T.feet ∪ range X.bdryPt)) e → L.point i' = e := by
  have : Finite ↥(range X.bulkPt) := (finite_range _).to_subtype
  obtain ⟨c, hc⟩ := BoundaryCollar.exists_avoiding X.orientation
    (hB.union (isClosed_iUnion_of_finite fun p => (T.disc p).isClosed_carrier))
    (union_subset hBi (iUnion_subset fun p y hy => by
      rw [← (𝓡∂ 2).compl_boundary]
      exact (T.disc p).not_isBoundaryPoint (T.disc_off p) hy))
  obtain ⟨L, Φ, O, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -, h₈, h₉, -⟩ := exists_layout_at D T hchart hgerm c
    (fun q _ p h => hc q (Or.inr (mem_iUnion.2 ⟨p, h⟩))) hB hBi hBd hBJ hE₀ hE₀G hE₀i hE₀d
    (S₀ := ∅) (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim)
    (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim)
    (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim)
    (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim) (fun b => b.2.elim)
  exact ⟨c, L, Φ, O, h₁, h₂, h₃, h₄, h₅,
    disjoint_left.2 fun y ⟨q, hq⟩ h => hc q (Or.inl (hq ▸ h)), fun p => (h₆ p).1,
    h₇, h₈, h₉⟩

/-- **Layouts exist**, with what the redrawing of the ribbons with a free start needs. -/
theorem exists_layout (D : Double X) :
    ∃ (c : BoundaryCollar X.carrier) (L : Layout c) (Φ : X.Bulk → ℝ × ℝ → X.carrier)
      (O : X.Bulk → Set (ℝ × ℝ)), (∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p')) ∧
      (∀ p, IsFieldChart p (Φ p) (O p)) ∧
      (∀ i, ∀ p ∈ L.marks i, (L.piece i).part.HasColumns D p (Φ p) (O p)) ∧
      ∀ i, (L.piece i).part.HasTwists := by
  let gv : X.Bulk → EuclideanSpace ℝ (Fin 2) := fun p => X.bulkVec p
  have hext : ∀ p, Function.extend X.bulkPt gv 0 (X.bulkPt p) = gv p := fun p =>
    X.bulkPt_injective.extend_apply _ _ p
  obtain ⟨T⟩ := Net.exists_trivalentNet (P := range X.bulkPt) (Q := range X.bdryPt)
    (germ := Function.extend X.bulkPt gv 0) (finite_range _) (finite_range _) (by
      rintro _ ⟨p, rfl⟩ hb
      exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (X.bulkPt_interior p) hb)
    (range_subset_iff.2 X.bdryPt_boundary) (by
      rintro _ ⟨p, rfl⟩
      rw [hext]
      exact X.bulkVec_ne_zero p)
    (chart := chartAt (EuclideanHalfSpace 2))
    fun p _ => ⟨IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p⟩
  obtain ⟨c, L, Φ, O, h₁, h₂, h₃, h₄, -⟩ := exists_layout_through D T (fun _ => .rfl) hext
    isClosed_empty (empty_subset _) (fun _ => disjoint_empty _) (empty_disjoint _)
    subsingleton_empty (empty_subset _) (empty_subset _) fun _ h => absurd h (notMem_empty _)
  exact ⟨c, L, Φ, O, h₁, h₂, h₃, h₄⟩

end DefectTQFT.FRS

end
