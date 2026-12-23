/-
Tracks to the labels of the target on the frontier of the piece of a pulled cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CertificateSquares
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CoarseCover
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.RimFaces
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfaceSides
import Canon.Lemmas.LowDimensionalTopology.Tower.ListedComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.Shortcuts

/-!
# Tracks on the frontier of a cut piece

The frontier of the piece of a pulled cut is covered by old faces and by the two lifts of the
triangles of the certificate.  A point over the surface gets a vertex of its carrier from a vertex
of the certificate with weight at its image, on the sheet of the point, and the walk of that vertex
as track; on the old frontier the track stands still.  A square of two such tracks is a square of
the certificate with its feet moved inside one tetrahedron of the target.

## Main results

* `LowDimensionalTopology.Tower.MovesWithin.square_feet`: a square with new feet.
* `LowDimensionalTopology.Tower.IsPulledCut.exists_cut_tracks`: the tracks and their squares.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon.Chartwise
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

section Walks

variable {U : Type*} {F : U → U → U → Prop}

/-- **A square with new feet** in a filled set. -/
theorem MovesWithin.square_feet (hrev : ∀ a b c, F a b c → F c b a) {S : Set U}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F a b c) {κ K κ' K' a a' : U} (hκ : κ ∈ S) (hK : K ∈ S)
    (hκ' : κ' ∈ S) (hK' : K' ∈ S) {l l' W W' p : List U} {n m : ℕ} (hW : W.head? = some a)
    (hW' : W'.head? = some a') (hl' : l'.head? = some a') (hp : p.head? = some a)
    (hp' : p.getLast? = some a') (h : MovesWithin F n l.reverse ([κ, K] ++ W.reverse))
    (h' : MovesWithin F n l'.reverse ([κ', K'] ++ W'.reverse))
    (hsq : MovesWithin F m (W.reverse ++ p.tail ++ W'.tail) [K, K']) :
    MovesWithin F (2 * n + m + 8) (l.reverse ++ p.tail ++ l'.tail) [κ, κ'] := by
  obtain ⟨W₀, rfl⟩ := exists_eq_cons hW
  obtain ⟨W₁, rfl⟩ := exists_eq_cons hW'
  obtain ⟨p₀, rfl⟩ := exists_eq_cons hp
  obtain ⟨t, rfl⟩ := exists_eq_cons hl'
  have hr : MovesWithin F n (a' :: t) (a' :: (W₁ ++ [K', κ'])) := by
    simpa [List.append_assoc] using h'.reverse hrev
  have hX : (W₀.reverse ++ a :: p₀).getLast? = some a' := by
    simp [List.getLast?_append, hp']
  have e₀ := h.append_right (p₀ ++ t)
  have e₁ := (((MovesWithin.repeat_join (F := F) hX t).trans (hr.append_left _)).trans
    (MovesWithin.repeat_join (F := F) hX (W₁ ++ [K', κ'])).symm).append_left [κ, K]
  have e₂ := hsq.congr [κ, K] [K', κ']
  have e₃ : MovesWithin F 6 [κ, K, K, K', K', κ'] [κ, κ'] := by
    refine MovesWithin.of_filled hS (l := [κ, K, K, K', K', κ']) (fun x hx => ?_) rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  simp only [List.tail_cons, List.reverse_cons, List.append_assoc, List.cons_append,
    List.nil_append] at e₀ e₁ e₂ ⊢
  exact (((e₀.trans e₁).trans e₂).trans e₃).mono (by omega)

/-- A side of a walk in a surface is a track off it. -/
theorem SlideWalk.isTrack_left {X : U → U → Prop} (hX : IsMarking F X) {p q : U × U} {k : ℕ}
    {L R : List U} (h : SlideWalk F X p q k L R) : IsTrack (offFaces F X) (k + 1) L p.1 q.1 := by
  induction h with
  | single a b _ => exact IsTrack.refl a
  | @cons a b p q k L R hs h ih =>
    obtain ⟨l, rfl⟩ := exists_eq_cons h.ends.1
    refine ⟨rfl, by simpa [List.getLast?_cons_cons] using ih.last,
      List.isChain_cons_cons.2 ⟨?_, ih.chain⟩, by simpa using Nat.succ_le_succ ih.length_le⟩
    obtain ⟨hne, -, hF, -⟩ := hX.slide_side hs
    have hF' : F a p.1 a := by
      rcases eq_or_ne a p.1 with e | e
      · obtain ⟨-, -, ⟨e', hf⟩ | ⟨-, hf⟩⟩ := hs
        · have := hX.dup hf
          exact e ▸ hX.dup this
        · have := hX.dup (hX.rot hf)
          exact e ▸ hX.dup this
      · exact hF e
    exact ⟨⟨hF', hne, fun e => hne (hX.symm e)⟩,
      ⟨hX.rot (hX.dup (hX.swap hF')), fun e => hne (hX.symm e), hne⟩⟩

end Walks

/-- A vertex with weight at a point of two simplices that meet in a common face has weight there in
the second. -/
theorem exists_pos_weight_of_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {t₁ t₂ : Finset E} (hind : AffineIndependent ℝ ((↑) : t₁ → E)) {z c : E}
    (hc : c ∈ t₁) {u : E → ℝ} (h1 : ∑ b ∈ t₁, u b = 1) (h2 : ∑ b ∈ t₁, u b • b = z)
    (huc : 0 < u c) (hz : z ∈ convexHull ℝ ((t₁ : Set E) ∩ t₂)) :
    c ∈ t₂ ∧ ∃ v : E → ℝ, (∀ b ∈ t₂, 0 ≤ v b) ∧ ∑ b ∈ t₂, v b = 1 ∧ ∑ b ∈ t₂, v b • b = z ∧
      0 < v c := by
  rw [← Finset.coe_inter, Finset.mem_convexHull'] at hz
  obtain ⟨v, hv0, hv1, hvz⟩ := hz
  set v' := fun b => if b ∈ t₁ ∩ t₂ then v b else 0
  have hsum : ∀ t, t₁ ∩ t₂ ⊆ t → ∑ b ∈ t, v' b = 1 ∧ ∑ b ∈ t, v' b • b = z := fun t ht => by
    simp only [v', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 ht]
    exact ⟨hv1, hvz⟩
  obtain ⟨h1', h2'⟩ := hsum t₁ Finset.inter_subset_left
  have he := weights_eq hind (h1.trans h1'.symm) (h2.trans h2'.symm) c hc
  have hc₂ : c ∈ t₁ ∩ t₂ := by
    by_contra hn
    simp only [v', if_neg hn] at he
    linarith
  refine ⟨(Finset.mem_inter.1 hc₂).2, v', fun b hb => ?_, (hsum t₂ Finset.inter_subset_right).1,
    (hsum t₂ Finset.inter_subset_right).2, he ▸ huc⟩
  simp only [v']
  split_ifs with hb'
  exacts [hv0 b hb', le_rfl]

/-- The first ends of crossed edges of one tetrahedron on the same sides span faces off the
surface. -/
theorem offFaces_of_sameSide {dY : ℕ × List (List ℕ)}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ} {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
    (hY : IsTetrahedronList dY)
    (hV : ∀ (t : Fin (tetraList dY).length) (b : Fin 4), cornerLabel (tetraList dY) t b = V t b)
    (hmark : IsMarking (listFace dY) (IsCrossed V y))
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))
    {e : Fin (tetraList dY).length} {a b c : Fin (dY.1 + 1)}
    (ha : a ∈ range (V e) ∧ ∃ a', a' ∈ range (V e) ∧ IsCrossed V y a a' ∧ pos a a')
    (hb : b ∈ range (V e) ∧ ∃ b', b' ∈ range (V e) ∧ IsCrossed V y b b' ∧ pos b b')
    (hc : c ∈ range (V e) ∧ ∃ c', c' ∈ range (V e) ∧ IsCrossed V y c c' ∧ pos c c') :
    offFaces (listFace dY) (IsCrossed V y) a b c := by
  have hflat : ∀ {i i' : Fin (dY.1 + 1)},
      (i ∈ range (V e) ∧ ∃ j, j ∈ range (V e) ∧ IsCrossed V y i j ∧ pos i j) →
      (i' ∈ range (V e) ∧ ∃ j, j ∈ range (V e) ∧ IsCrossed V y i' j ∧ pos i' j) →
      ¬ IsCrossed V y i i' := fun ⟨h₁, _, h₂, h₃, h₄⟩ ⟨h₁', _, h₂', h₃', h₄'⟩ =>
    (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 ((exists_slide_in_tetrahedron hY hV hmark
      hswap hside ⟨h₁, h₂, h₁', h₂'⟩ h₃ h₃' (iff_of_true h₄ h₄')).isFlat hmark).1).2).1
  exact ⟨(listFace_iff_exists hY hV).2 ⟨e, ha.1, hb.1, hc.1⟩, hflat ha hb, hflat hb hc⟩

variable {s j w : ℕ} {dY d d₁ : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {G : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
  (hY : IsTetrahedronList dY) (hy : IsTargetCut s j dY V y)
  (hp : IsMatchedPiece s dY X g d P f π)
  (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
  (hG : IsStraightenedCut w dY V y X g d P (placedBand Vd x {0}) d₁ q f₁ π₁ G)
  (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
  (hside : ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))

include hY hy hp hU hG hswap hside

/-- **The tracks on the frontier of the cut piece**, and their squares off the surface. -/
theorem IsPulledCut.exists_cut_tracks {Φ : ℕ → ℕ} (hmono : Monotone Φ)
    (hfill : ∀ {p q : Fin (dY.1 + 1) × Fin (dY.1 + 1)} {k k' : ℕ}
      {l r l' r' : List (Fin (dY.1 + 1))},
      SlideWalk (listFace dY) (IsCrossed V y) p q k l r →
      SlideWalk (listFace dY) (IsCrossed V y) p q k' l' r' →
      (∃ i, MovesWithin (listFace dY) i r r') →
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) (Φ (k + k')) l l') :
    ∃ (Tc : Finset (Finset (Fin (d₁.1 + 1) → ℝ))) (a : (Fin (d₁.1 + 1) → ℝ) → Fin (d₁.1 + 1))
      (κ : (Fin (d₁.1 + 1) → ℝ) → Fin (dY.1 + 1))
      (l : (Fin (d₁.1 + 1) → ℝ) → List (Fin (dY.1 + 1))),
      Tc.card ≤ 18 * w ∧
      (⋃ C ∈ Tc, convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ))) =
        {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)} ∧
      (∀ C ∈ Tc, C.card ≤ 3 ∧ AffineIndependent ℝ ((↑) : C → Fin (d₁.1 + 1) → ℝ) ∧
        ∃ A : (Fin (d₁.1 + 1) → ℝ) →ᵃ[ℝ] Fin (dY.1 + 1) → ℝ,
          EqOn (fun v => G (P (q v))) A (convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)))) ∧
      (∀ u ∈ tetrahedraSpace d₁, q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X →
        u (a u) ≠ 0 ∧ G (P (q u)) (κ u) ≠ 0 ∧
        IsTrack (offFaces (listFace dY) (IsCrossed V y)) (w + 2) (l u) (f₁ (a u)) (κ u) ∧
        (P (q u) ∈ frontier X → ∃ b, u b ≠ 0 ∧ κ u = f₁ b) ∧
        (u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos → P (q u) ∉ frontier X →
          IsPositiveLabel (IsCrossed V y) pos (G (P (q u))) (κ u)) ∧
        (u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos) → P (q u) ∉ frontier X →
          IsPositiveLabel (IsCrossed V y) (swap pos) (G (P (q u))) (κ u))) ∧
      ∀ z z' v : Fin (d₁.1 + 1) → ℝ,
        (∃ C ∈ Tc, ∃ r ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)),
          z ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) ∧
            ∃ μ ∈ Ioc (0 : ℝ) 1, v = μ • z + (1 - μ) • r) →
        (∃ C ∈ Tc, ∃ r ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)),
          z' ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) ∧
            ∃ μ ∈ Ioc (0 : ℝ) 1, v = μ • z' + (1 - μ) • r) →
        MovesWithin (offFaces (listFace dY) (IsCrossed V y)) ((Φ (6 * w + 6) + 6 * w + 6) ^ 5)
          ((l z).reverse ++ (π₁ (a z) (a z')).tail ++ (l z').tail) [κ z, κ z'] := by
  classical
  obtain ⟨T, κ, a, a', l, r, hTw, hcover, hmem, hinter, haff, hcar, hwalk, hnull, hrim⟩ :=
    hG.certificate
  obtain ⟨Tc, hTc, hTcov, hcell⟩ := hU.exists_coarse_cover hp hG hswap hside hcover
    (fun t ht => ⟨(hmem t ht).1, (hmem t ht).2.1, (hmem t ht).2.2.imp fun m hm => ⟨hm.1,
      fun z hz => (hm.2 z hz).imp fun c hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩⟩⟩) haff
  have hmark := hy.isMarking hY
  set X' := IsCrossed V y with hX'
  set Y := offFaces (listFace dY) X' with hYdef
  set B := placedBand Vd x {0} with hB
  set S := fun p => endSheet d₁ q B f₁ p with hSdef
  -- the two choices of signs
  let Good : (Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop) → Prop := fun p => p = pos ∨ p = swap pos
  have hgood : ∀ {p}, Good p → (∀ a b, X' a b → (p b a ↔ ¬ p a b)) ∧
      ∀ b c, IsSlide (listFace dY) X' b c → (p b.1 b.2 ↔ p c.1 c.2) := by
    rintro p (rfl | rfl)
    · exact ⟨hswap, hside⟩
    · exact swap_sides hswap hside
  -- weights in the triangles
  let Pos : Finset (Fin (d.1 + 1) → ℝ) → (Fin (d.1 + 1) → ℝ) → (Fin (d.1 + 1) → ℝ) → Prop :=
    fun t z c => c ∈ t ∧ ∃ u : (Fin (d.1 + 1) → ℝ) → ℝ,
      (∀ b ∈ t, 0 ≤ u b) ∧ ∑ b ∈ t, u b = 1 ∧ ∑ b ∈ t, u b • b = z ∧ 0 < u c
  have hPmem : ∀ {t z c}, Pos t z c → z ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) :=
    fun {t z c} h => Finset.mem_convexHull'.2
      ⟨h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.1, h.2.choose_spec.2.2.1⟩
  have hmove : ∀ {t₁ t₂ z c}, t₁ ∈ T → t₂ ∈ T → Pos t₁ z c →
      z ∈ convexHull ℝ (t₂ : Set (Fin (d.1 + 1) → ℝ)) → Pos t₂ z c := by
    intro t₁ t₂ z c h₁ h₂ hc hz
    obtain ⟨hct, u, hu0, hu1, huz, huc⟩ := hc
    exact exists_pos_weight_of_inter (hmem t₁ h₁).2.1 hct hu1 huz huc
      (hinter t₁ h₁ t₂ h₂ ⟨hPmem ⟨hct, u, hu0, hu1, huz, huc⟩, hz⟩)
  have hpar : ∀ z, ∃ c, z ∈ B → ∀ t ∈ T, z ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) →
      Pos t z c := by
    intro z
    by_cases hz : z ∈ B
    · obtain ⟨t₁, ht₁, hz₁⟩ := mem_iUnion₂.1 (hcover.symm ▸ hz)
      obtain ⟨u, hu0, hu1, huz⟩ := Finset.mem_convexHull'.1 hz₁
      obtain ⟨c, hc, hc0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu1.trans_ne one_ne_zero)
      exact ⟨c, fun _ t ht hzt => hmove ht₁ ht
        ⟨hc, u, hu0, hu1, huz, (hu0 c hc).lt_of_ne hc0.symm⟩ hzt⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose par hpar using hpar
  have hparent : ∀ {z}, z ∈ B → ∃ t ∈ T, Pos t z (par z) := fun {z} hz => by
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 (hcover.symm ▸ hz)
    exact ⟨t, ht, hpar z hz t ht hzt⟩
  -- the vertices of the triangles and their twins
  have hvert : ∀ {t c}, t ∈ T → c ∈ t → c ∈ B ∧ a c ≠ a' c ∧ IsTwin q (a c) (a' c) ∧
      (a c : ℕ) ∈ d₁.2.flatten ∧ (a' c : ℕ) ∈ d₁.2.flatten ∧
      q (Pi.single (a c) 1) ∈ B ∧
      ∃ u ∈ tetrahedraSpace d₁, q u = c ∧ u (a c) ≠ 0 := by
    intro t c ht hc
    have hcB : c ∈ B := hcover ▸ mem_iUnion₂.2 ⟨t, ht, subset_convexHull ℝ _ hc⟩
    obtain ⟨m, hm, hpre⟩ := (hmem t ht).2.2
    obtain ⟨u, hu1, hum, huc, hua⟩ := hpre c hc
    obtain ⟨-, -, hne, htw, ha', -⟩ := hwalk t ht c hc
    have hu : u ∈ tetrahedraSpace d₁ := mem_tetrahedraSpace.2 ⟨m, hm, hu1, hum⟩
    exact ⟨hcB, hne, htw, List.mem_flatten.2 ⟨m, hm, not_not.1 fun h => hua (hum _ h)⟩, ha',
      hU.band_vertex hu (huc ▸ hcB) hua, u, hu, huc, hua⟩
  let A (p : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop) (c : Fin (d.1 + 1) → ℝ) :=
    if p (f₁ (a c)) (f₁ (a' c)) then a c else a' c
  let K (p : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop) (c : Fin (d.1 + 1) → ℝ) :=
    if p (f₁ (a c)) (f₁ (a' c)) then (κ c).1 else (κ c).2
  let W (p : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop) (c : Fin (d.1 + 1) → ℝ) :=
    if p (f₁ (a c)) (f₁ (a' c)) then l c else r c
  -- the vertex is in the carrier of the point of its sheet
  have hlift : ∀ {p}, Good p → ∀ {v t c}, v ∈ S p → t ∈ T → Pos t (q v) c → v (A p c) ≠ 0 := by
    intro p hgp v t c hv ht hc
    obtain ⟨hsw, hsd⟩ := hgood hgp
    obtain ⟨hct, u, hu0, hu1, huz, huc⟩ := hc
    obtain ⟨m, hm, hpre⟩ := (hmem t ht).2.2
    have hpre' : ∀ b, ∃ c' : Fin (d₁.1 + 1) → ℝ, b ∈ t → c' ∈ stdSimplex ℝ (Fin (d₁.1 + 1)) ∧
        (∀ i : Fin (d₁.1 + 1), (i : ℕ) ∉ m → c' i = 0) ∧ q c' = b ∧ c' (a b) ≠ 0 := fun b => by
      by_cases hb : b ∈ t
      · obtain ⟨c', h⟩ := hpre b hb
        exact ⟨c', fun _ => h⟩
      · exact ⟨0, fun h => absurd h hb⟩
    choose pre hpre' using hpre'
    set v₀ := ∑ b ∈ t, u b • pre b
    have hv₀ : v₀ ∈ tetrahedraSpace d₁ := mem_tetrahedraSpace.2 ⟨m, hm,
      (convex_stdSimplex ℝ _).sum_mem hu0 hu1 fun b hb => (hpre' b hb).1, fun i hi => by
        simp only [v₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun b hb => by rw [(hpre' b hb).2.1 i hi, mul_zero]⟩
    have hq₀ : q v₀ = q v := by
      rw [← huz, map_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [map_smul, (hpre' b hb).2.2.1]
    have ha₀ : v₀ (a c) ≠ 0 := by
      simp only [v₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (Finset.sum_pos' (fun b hb => mul_nonneg (hu0 b hb) ((hpre' b hb).1.1 (a c)))
        ⟨c, hct, mul_pos huc (((hpre' c hct).1.1 _).lt_of_ne (hpre' c hct).2.2.2.symm)⟩).ne'
    obtain ⟨-, hne, htw, haf, ha', -⟩ := hvert ht hct
    have hcr := (hU.twin _ _ haf ha' hne htw).1
    have huniq := hU.existsUnique_endSheet hsd hsw (z := q v) hv.2.1
    rcases hU.mem_endSheet_or hsd hsw hv₀ (hq₀ ▸ hv.2.1) with h | h
    · rw [huniq.unique ⟨hv, rfl⟩ ⟨h, hq₀⟩]
      simpa only [A, if_pos (h.2.2 _ _ ha₀ hne ha' htw)] using ha₀
    · obtain ⟨v', hv', hq', hsupp⟩ := hU.exists_twinPoint h
      rw [huniq.unique ⟨hv, rfl⟩ ⟨hv', hq'.trans hq₀⟩]
      simpa only [A, if_neg ((hsw _ _ hcr).1 (h.2.2 _ _ ha₀ hne ha' htw))] using
        hsupp _ _ ha₀ hne ha' htw
  -- the image of a point over a triangle
  have hnn : ∀ {z}, z ∈ B → ∀ i, 0 ≤ G (P z) i := fun {z} hz i => by
    have hmemY : G (P z) ∈ tetrahedraSpace dY := by
      rcases hG.bijOn.mapsTo (Or.inr (mem_image_of_mem P hz)) with h | h
      · exact edgeSet_subset _ h
      · obtain ⟨t, w', -, hw'⟩ := mem_iUnion.1 h
        rw [← iUnion_placeMap_eq_space hY hy.label]
        exact mem_iUnion.2 ⟨t, w', w'.2, hw'⟩
    obtain ⟨-, -, h, -⟩ := mem_tetrahedraSpace.1 hmemY
    exact h.1 i
  have hsupp : ∀ {t z c}, t ∈ T → Pos t z c → ∀ i, G (P c) i ≠ 0 → G (P z) i ≠ 0 := by
    intro t z c ht hc i hi
    obtain ⟨A₀, hA₀⟩ := haff t ht
    obtain ⟨hct, u, hu0, hu1, huz, huc⟩ := hc
    have hzt : z ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) :=
      Finset.mem_convexHull'.2 ⟨u, hu0, hu1, huz⟩
    have hval : ∀ b ∈ t, G (P b) = A₀.linear (P b) + A₀ 0 := fun b hb => by
      rw [hA₀ (mem_image_of_mem P (subset_convexHull ℝ _ hb))]
      exact congrFun A₀.decomp _
    have e : G (P z) = ∑ b ∈ t, u b • G (P b) := by
      rw [hA₀ (mem_image_of_mem P hzt), congrFun A₀.decomp (P z), Finset.sum_congr rfl fun b hb =>
        congrArg (u b • ·) (hval b hb)]
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hu1, one_smul, ← huz,
        map_sum, map_smul, Pi.add_apply]
    rw [e, Finset.sum_apply]
    exact (Finset.sum_pos' (fun b hb => mul_nonneg (hu0 b hb) (hnn (hvert ht hb).1 i))
      ⟨c, hct, mul_pos huc ((hnn (hvert ht hct).1 i).lt_of_ne hi.symm)⟩).ne'
  -- the data of a vertex on a side
  have hdata : ∀ {p}, Good p → ∀ {t c}, t ∈ T → c ∈ t →
      (∃ k ≤ w, IsTrack Y (k + 1) (W p c) (f₁ (A p c)) (K p c)) ∧ G (P c) (K p c) ≠ 0 ∧
      ∃ K', X' (K p c) K' ∧ p (K p c) K' ∧ G (P c) K' ≠ 0 := by
    intro p hgp t c ht hc
    obtain ⟨hsw, hsd⟩ := hgood hgp
    obtain ⟨hκ₁, hκ₂, -, -, -, k, hk, hsl⟩ := hwalk t ht c hc
    have hiff : p (f₁ (a c)) (f₁ (a' c)) ↔ p (κ c).1 (κ c).2 := hsl.side_iff hsd
    simp only [A, K, W]
    split_ifs with h
    · exact ⟨⟨k, hk, hsl.isTrack_left hmark⟩, hκ₁, _, hsl.cross.2, hiff.1 h, hκ₂⟩
    · exact ⟨⟨k, hk, (hsl.swap hmark).isTrack_left hmark⟩, hκ₂, _, hmark.symm hsl.cross.2,
        (hsw _ _ hsl.cross.2).2 fun h' => h (hiff.2 h'), hκ₁⟩
  -- the vertices over the old frontier
  have hold : ∀ {u}, u ∈ tetrahedraSpace d₁ → P (q u) ∈ frontier X → ∀ {b}, u b ≠ 0 →
      G (P (q u)) (f₁ b) ≠ 0 := fun {u} hu hfr {b} hb => by
    rw [hG.eqOn hfr]
    exact (hU.frontier_sideLabel hY hy hp hu hfr hb).1
  -- the choices
  let sgn (u : Fin (d₁.1 + 1) → ℝ) := if u ∈ S pos then pos else swap pos
  have hsgn_good : ∀ u, Good (sgn u) := fun u => by
    simp only [sgn, Good]
    split_ifs <;> simp
  have hsgn : ∀ {u}, u ∈ tetrahedraSpace d₁ → q u ∈ B → u ∈ S (sgn u) := fun {u} hu hb => by
    simp only [sgn]
    split_ifs with h
    · exact h
    · exact (hU.mem_endSheet_or hside hswap hu hb).resolve_left h
  have hsgn_eq : ∀ {u p}, Good p → u ∈ S p → sgn u = p := by
    rintro u p (rfl | rfl) hu
    · exact if_pos hu
    · exact if_neg fun h => hU.notMem_endSheet_swap hswap h hu
  let aF : (Fin (d₁.1 + 1) → ℝ) → Fin (d₁.1 + 1) := fun u =>
    if q u ∈ B then A (sgn u) (par (q u)) else if h : ∃ b, u b ≠ 0 then h.choose else 0
  let κF : (Fin (d₁.1 + 1) → ℝ) → Fin (dY.1 + 1) := fun u =>
    if P (q u) ∈ frontier X then f₁ (aF u) else K (sgn u) (par (q u))
  let lF : (Fin (d₁.1 + 1) → ℝ) → List (Fin (dY.1 + 1)) := fun u =>
    if P (q u) ∈ frontier X then [f₁ (aF u)] else W (sgn u) (par (q u))
  have haF : ∀ {u}, u ∈ tetrahedraSpace d₁ → u (aF u) ≠ 0 := fun {u} hu => by
    by_cases hb : q u ∈ B
    · simp only [aF, if_pos hb]
      obtain ⟨t, ht, hc⟩ := hparent hb
      exact hlift (hsgn_good u) (hsgn hu hb) ht hc
    · have h : ∃ b, u b ≠ 0 := by
        obtain ⟨-, -, h1, -⟩ := mem_tetrahedraSpace.1 hu
        obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.2.trans_ne one_ne_zero)
        exact ⟨b, hb⟩
      simp only [aF, if_neg hb, dif_pos h]
      exact h.choose_spec
  refine ⟨Tc, aF, κF, lF, hTc.trans (by omega), hTcov,
    fun C hC => ⟨(hcell C hC).1, (hcell C hC).2.1, (hcell C hC).2.2.1⟩, fun u hu hend => ?_,
    fun z z' v hz hz' => ?_⟩
  · refine ⟨haF hu, ?_⟩
    by_cases hfr : P (q u) ∈ frontier X
    · simp only [κF, lF, if_pos hfr]
      exact ⟨hold hu hfr (haF hu), (IsTrack.refl _).mono (by omega),
        fun _ => ⟨_, haF hu, rfl⟩, fun _ h => absurd hfr h, fun _ h => absurd hfr h⟩
    · have hb : q u ∈ B := hend.resolve_right hfr
      obtain ⟨t, ht, hc⟩ := hparent hb
      obtain ⟨⟨k, hk, htr⟩, hK, K', hX, hpK, hK'⟩ := hdata (hsgn_good u) ht hc.1
      have hgK : ∀ {p}, Good p → u ∈ S p → IsPositiveLabel X' p (G (P (q u))) (κF u) :=
        fun {p} hgp hup => by
        simp only [κF, if_neg hfr]
        exact ⟨K', hX, hsupp ht hc _ hK', hsgn_eq hgp hup ▸ hpK⟩
      refine ⟨?_, ?_, fun h => absurd h hfr, fun h _ => hgK (Or.inl rfl) h,
        fun h _ => hgK (Or.inr rfl) h⟩
      · simp only [κF, if_neg hfr]
        exact hsupp ht hc _ hK
      · simp only [κF, lF, aF, if_neg hfr, if_pos hb]
        exact htr.mono (by omega)
  -- the squares
  set M := Φ (6 * w + 6) + 6 * w + 6 with hM
  have hMle : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) _
  have hM5 : 3 * M ^ 3 + 4 * w + 16 ≤ M ^ 5 := by
    have h₁ : 36 ≤ M ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 6 ≤ M by omega) 2)
    have h₂ : M ^ 5 = M ^ 3 * M ^ 2 := by rw [← pow_add]
    have h₃ := Nat.mul_le_mul_left (M ^ 3) h₁
    omega
  obtain ⟨C, hC, r₀, hr₀, hzC, μ, hμ, hv⟩ := hz
  obtain ⟨C', hC', r₁, hr₁, hzC', μ', hμ', hv'⟩ := hz'
  have hinEnd : ∀ {C u}, C ∈ Tc → u ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) →
      u ∈ tetrahedraSpace d₁ := fun hC hu =>
    (hTcov.subset (mem_iUnion₂.2 ⟨_, hC, hu⟩)).1
  have hvC : ∀ {C : Finset (Fin (d₁.1 + 1) → ℝ)} {z r : Fin (d₁.1 + 1) → ℝ} {μ : ℝ},
      μ ∈ Ioc (0 : ℝ) 1 → z ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) →
      r ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) →
      μ • z + (1 - μ) • r ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) :=
    fun hμ hz hr => convex_convexHull ℝ _ hz hr hμ.1.le (sub_nonneg.2 hμ.2) (by ring)
  have hvmem : v ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) := hv ▸ hvC hμ hzC hr₀
  have hvmem' : v ∈ convexHull ℝ (C' : Set (Fin (d₁.1 + 1) → ℝ)) := hv' ▸ hvC hμ' hzC' hr₁
  have hzero : ∀ {M} {z r : Fin M → ℝ} {μ : ℝ}, μ ∈ Ioc (0 : ℝ) 1 → (∀ i, 0 ≤ z i) →
      (∀ i, 0 ≤ r i) → ∀ i, (μ • z + (1 - μ) • r) i = 0 → z i = 0 := by
    intro M z r μ hμ hz hr i hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have h₁ := (add_eq_zero_iff_of_nonneg (mul_nonneg hμ.1.le (hz i))
      (mul_nonneg (sub_nonneg.2 hμ.2) (hr i))).1 hi
    exact (mul_eq_zero.1 h₁.1).resolve_left hμ.1.ne'
  have hnon : ∀ {c : ℕ × List (List ℕ)} {u}, u ∈ tetrahedraSpace c → ∀ i, 0 ≤ u i :=
    fun hu i => (mem_tetrahedraSpace.1 hu).choose_spec.2.1.1 i
  have hqsupp : ∀ {C z r μ}, C ∈ Tc → μ ∈ Ioc (0 : ℝ) 1 →
      z ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) →
      r ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) → v = μ • z + (1 - μ) • r →
      (∀ i, v i = 0 → z i = 0) ∧ ∀ i, q v i = 0 → q z i = 0 := by
    intro C z r μ hC hμ hz hr hv
    refine ⟨hv ▸ hzero hμ (hnon (hinEnd hC hz)) (hnon (hinEnd hC hr)), ?_⟩
    rw [hv, map_add, map_smul, map_smul]
    exact hzero hμ (hnon (hU.mapsTo_collapse (hinEnd hC hz)))
      (hnon (hU.mapsTo_collapse (hinEnd hC hr)))
  by_cases hfr : P (q v) ∈ frontier X
  · -- on the old frontier
    have hvsp := hinEnd hC hvmem
    have hsub : ∀ {C z r μ}, C ∈ Tc → μ ∈ Ioc (0 : ℝ) 1 →
        z ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) →
        r ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) → v = μ • z + (1 - μ) • r →
        P (q z) ∈ frontier X ∧ v (aF z) ≠ 0 := fun hC hμ hz hr hv =>
      ⟨hp.frontier_faces _ (hU.mapsTo_collapse hvsp) _ (hU.mapsTo_collapse (hinEnd hC hz))
        (hqsupp hC hμ hz hr hv).2 hfr,
        fun h => haF (hinEnd hC hz) ((hqsupp hC hμ hz hr hv).1 _ h)⟩
    obtain ⟨hf, ha⟩ := hsub hC hμ hzC hr₀ hv
    obtain ⟨hf', ha'⟩ := hsub hC' hμ' hzC' hr₁ hv'
    have hLfr : P (L v) ∈ frontier X := by
      refine hp.frontier_faces _ (hU.mapsTo_collapse hvsp) _ ?_
        (fun i hi => (hU.supp_collapse v hvsp i).1 hi) hfr
      exact cutComplement_subset_space hp.isList hU.label x
        (hU.image_place ▸ mem_image_of_mem L hvsp)
    simp only [κF, lF, if_pos hf, if_pos hf']
    by_cases he : aF z = aF z'
    · rw [he, hU.isWalkMap.self]
      exact ((MovesWithin.of_move (.repeated [] [] (f₁ (aF z')))).symm.mono (by omega))
    · rw [hU.walk_frontier v hvsp hLfr _ _ ha ha' he]
      exact MovesWithin.refl _ _
  -- over the surface
  obtain ⟨t, ht, p, hgp, hCS, hCt⟩ := (hcell C hC).2.2.2.resolve_left fun h => hfr (h v hvmem)
  obtain ⟨t', ht', p', hgp', hCS', hCt'⟩ :=
    (hcell C' hC').2.2.2.resolve_left fun h => hfr (h v hvmem')
  obtain rfl : p' = p := (hsgn_eq hgp' (hCS' hvmem')).symm.trans (hsgn_eq hgp (hCS hvmem))
  obtain ⟨hsw, hsd⟩ := hgood hgp
  have hqvt := hCt (mem_image_of_mem q hvmem)
  have hplace : ∀ {C z r μ} {t₁ : Finset (Fin (d.1 + 1) → ℝ)}, C ∈ Tc → t₁ ∈ T →
      μ ∈ Ioc (0 : ℝ) 1 → z ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) →
      r ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) → v = μ • z + (1 - μ) • r →
      convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) ⊆ S p' →
      q '' convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) ⊆
        convexHull ℝ (t₁ : Set (Fin (d.1 + 1) → ℝ)) →
      Pos t (q v) (par (q z)) ∧ Pos t₁ (q z) (par (q z)) ∧ sgn z = p' ∧
      aF z = A p' (par (q z)) := by
    intro C z r μ t₁ hC ht₁ hμ hz hr hv hCS hCt
    have hzB : q z ∈ B := (hCS hz).2.1
    obtain ⟨hct, u, hu0, hu1, huz, huc⟩ := hpar _ hzB t₁ ht₁ (hCt (mem_image_of_mem q hz))
    obtain ⟨u', hu0', hu1', huz'⟩ := Finset.mem_convexHull'.1 (hCt (mem_image_of_mem q hr))
    have hs := hsgn_eq hgp (hCS hz)
    refine ⟨hmove ht₁ ht (t₂ := t) ⟨hct, fun b => μ * u b + (1 - μ) * u' b, fun b hb =>
      add_nonneg (mul_nonneg hμ.1.le (hu0 b hb)) (mul_nonneg (sub_nonneg.2 hμ.2) (hu0' b hb)),
      ?_, ?_, add_pos_of_pos_of_nonneg (mul_pos hμ.1 huc)
        (mul_nonneg (sub_nonneg.2 hμ.2) (hu0' _ hct))⟩ hqvt,
      ⟨hct, u, hu0, hu1, huz, huc⟩, hs, by simp only [aF, if_pos hzB, hs]⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu1, hu1']
      ring
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, huz, huz', hv,
        map_add, map_smul]
  obtain ⟨hc, hc₁, hs, ha⟩ := hplace hC ht hμ hzC hr₀ hv hCS hCt
  obtain ⟨hc', hc₁', hs', ha'⟩ := hplace hC' ht' hμ' hzC' hr₁ hv' hCS' hCt'
  obtain ⟨e, he⟩ := hcar t ht
  -- pairs of the tetrahedron on the first side
  let Q : Set (Fin (dY.1 + 1)) :=
    {i | i ∈ range (V e) ∧ ∃ i', i' ∈ range (V e) ∧ X' i i' ∧ p' i i'}
  have hQ : ∀ i ∈ Q, ∀ i' ∈ Q, ∀ i'' ∈ Q, Y i i' i'' := fun i hi i' hi' i'' hi'' =>
    offFaces_of_sameSide hY hy.label hmark hsw hsd hi hi' hi''
  have hfeet : ∀ {u}, u ∈ tetrahedraSpace d₁ → sgn u = p' → aF u = A p' (par (q u)) →
      Pos t (q v) (par (q u)) → ∀ {t₁}, t₁ ∈ T → Pos t₁ (q u) (par (q u)) →
      κF u ∈ Q ∧ K p' (par (q u)) ∈ Q ∧ (lF u).head? = some (f₁ (aF u)) ∧
      (W p' (par (q u))).head? = some (f₁ (aF u)) ∧
      MovesWithin Y (M ^ 3 + 2 * (w + 2)) (lF u).reverse
        ([κF u, K p' (par (q u))] ++ (W p' (par (q u))).reverse) := by
    intro u hu hs ha hc t₁ ht₁ hc₁
    set c := par (q u)
    obtain ⟨⟨k, hk, htr⟩, hK, K', hXK, hpK, hK'⟩ := hdata hgp ht hc.1
    have hKQ : K p' c ∈ Q := ⟨he c hc.1 _ hK, K', he c hc.1 _ hK', hXK, hpK⟩
    obtain ⟨R, hR⟩ := exists_eq_cons htr.reverse.head
    by_cases hfr : P (q u) ∈ frontier X
    · obtain ⟨hcB, hne, htw, haf, haf', -, uc, huc, hqc, huca⟩ := hvert ht hc.1
      have hcfr : P c ∈ frontier X := by
        obtain ⟨hct, ω, hω0, hω1, hωz, hωc⟩ := hc₁
        refine hp.frontier_faces _ (hU.mapsTo_collapse hu) _ (hqc ▸ hU.mapsTo_collapse huc)
          (fun i hi => ?_) hfr
        rw [← hωz, Finset.sum_apply] at hi
        have hb : ∀ b ∈ t₁, 0 ≤ b i := fun b hb => by
          obtain ⟨-, -, -, -, -, -, ub, hub, hqb, -⟩ := hvert ht₁ hb
          exact hqb ▸ hnon (hU.mapsTo_collapse hub) i
        have h₀ := (Finset.sum_eq_zero_iff_of_nonneg
          fun b hb' => mul_nonneg (hω0 b hb') (hb b hb')).1 hi c hct
        exact (mul_eq_zero.1 h₀).resolve_left hωc.ne'
      obtain ⟨hκ₁, hκ₂, -, -, -, k₀, hk₀, hsl⟩ := hwalk t ht c hc.1
      have hfa : f₁ (a c) ∈ range (V e) := by
        have h := hold huc (b := a c) (by rwa [hqc]) huca
        rw [hqc] at h
        exact he c hc.1 _ h
      have hfa' : f₁ (a' c) ∈ range (V e) := by
        obtain ⟨u₂, hu₂, hq₂, hu₂a⟩ : ∃ u₂ ∈ tetrahedraSpace d₁, q u₂ = c ∧ u₂ (a' c) ≠ 0 := by
          rcases hU.mem_endSheet_or hsd hsw huc (hqc ▸ hcB) with h | h <;>
          · obtain ⟨u₂, hu₂, hq₂, hsupp⟩ := hU.exists_twinPoint h
            exact ⟨u₂, hu₂.1, hq₂.trans hqc, hsupp _ _ huca hne haf' htw⟩
        have h := hold hu₂ (b := a' c) (by rwa [hq₂]) hu₂a
        rw [hq₂] at h
        exact he c hc.1 _ h
      have hrt := hsl.rim_track hY hy.label hmark hswap hside hmono hfill hk₀
        ⟨hfa, hfa', he c hc.1 _ hκ₁, he c hc.1 _ hκ₂⟩ (hrim t ht c hc.1 hcfr)
      have hmv : MovesWithin Y (M ^ 3) (W p' c) [f₁ (A p' c), K p' c] := by
        simp only [W, A, K]
        split_ifs
        exacts [hrt.1, hrt.2]
      have hAQ : f₁ (A p' c) ∈ Q := by
        have hX := (hU.twin _ _ haf haf' hne htw).1
        simp only [A]
        split_ifs with h
        · exact ⟨hfa, _, hfa', hX, h⟩
        · exact ⟨hfa', _, hfa, hmark.symm hX, (hsw _ _ hX).2 h⟩
      simp only [κF, lF, if_pos hfr, ha]
      refine ⟨hAQ, hKQ, rfl, htr.head, ?_⟩
      exact ((htr.moves_append_reverse.symm).trans (hmv.append_right _)).mono (by omega)
    · simp only [κF, lF, if_neg hfr, hs, ha]
      refine ⟨hKQ, hKQ, htr.head, htr.head, ?_⟩
      rw [hR]
      exact ((MovesWithin.of_move (.repeated [] (K p' c :: R) (K p' c))).trans
        (MovesWithin.of_move (.repeated [] R (K p' c)))).symm.mono (by omega)
  obtain ⟨hκQ, hKQ, -, hW, hF⟩ := hfeet (hinEnd hC hzC) hs ha hc ht hc₁
  obtain ⟨hκQ', hKQ', hl', hW', hF'⟩ := hfeet (hinEnd hC' hzC') hs' ha' hc' ht' hc₁'
  -- the square of the certificate
  have hsq : MovesWithin Y (M ^ 3) ((W p' (par (q z))).reverse ++
      (π₁ (A p' (par (q z))) (A p' (par (q z')))).tail ++ (W p' (par (q z'))).tail)
      [K p' (par (q z)), K p' (par (q z'))] := by
    set c := par (q z)
    set c' := par (q z')
    obtain ⟨-, hne, htw, haf, haf', hab, -⟩ := hvert ht hc.1
    obtain ⟨-, hne', htw', hbf, hbf', hbb, -⟩ := hvert ht hc'.1
    obtain ⟨hκ₁, hκ₂, -, -, -, k, hk, hsl⟩ := hwalk t ht c hc.1
    obtain ⟨hκ₁', hκ₂', -, -, -, k', hk', hsl'⟩ := hwalk t ht c' hc'.1
    obtain ⟨m, hm, hpre⟩ := (hmem t ht).2.2
    have hin : ∀ b ∈ t, (a b : ℕ) ∈ m := fun b hb =>
      let ⟨_, _, hum, _, hua⟩ := hpre b hb
      not_not.1 fun h => hua (hum _ h)
    have hface : listFace d₁ (a c) (a c) (a c') :=
      ⟨m, hm, hin c hc.1, hin c hc.1, hin c' hc'.1⟩
    have hsame := hU.sign_face hsd hface hab hbb haf' hne htw hbf' hne' htw'
    obtain ⟨h₁, h₂⟩ := hU.certificate_square hY hy.label hmark hswap hside hmono hfill hface
      (hU.twin_listFace hface hab hbb haf' hne htw hbf' hne' htw') hne hne' htw htw' hk hk' hsl
      hsl' ⟨he c hc.1 _ hκ₁, he c hc.1 _ hκ₂, he c' hc'.1 _ hκ₁', he c' hc'.1 _ hκ₂'⟩
      (hnull t ht c hc.1 c' hc'.1)
    simp only [W, A, K]
    split_ifs with i j j
    exacts [h₁, absurd (hsame.1 i) j, absurd (hsame.2 j) i, h₂]
  rw [ha] at hW ⊢
  rw [ha'] at hW' hl' ⊢
  refine (MovesWithin.square_feet (F := Y) (fun _ _ _ => hmark.offFaces_rev) hQ hκQ hKQ
    hκQ' hKQ' hW hW' hl' (hU.isWalkMap.ends _ _).1 (hU.isWalkMap.ends _ _).2 hF hF' hsq).mono ?_
  omega

end LowDimensionalTopology.Tower
