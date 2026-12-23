/-
The pieces and the circles of a surface glued from standard surfaces.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Reconstruction

/-!
# Pieces and circles of a glued surface

A surface glued from discs, annuli and pairs of pants is the union of the images of its pieces. Two
points of the pieces have the same image only if they are equal or lie on glued circles. Hence a
homeomorphism that carries pieces to pieces determines where each piece goes, and it carries the
labellings of the circles of one gluing to those of the other.

## Main results

* `ComplementaryLemmas.BasicDataFunctor.onCircle_eq`: the points that two circles have in common.
* `ComplementaryLemmas.BasicDataFunctor.exists_reordering_eq`: a homeomorphism that is the identity off
  some pieces reaches every other piece.
* `ComplementaryLemmas.BasicDataFunctor.exists_labeling`: the transport of labellings.
-/

open ExtendedSurface ModularFunctor ModularFunctor.LabelSet ModularFunctor.Reconstruction
open DijkgraafWitten (vtx)

noncomputable section

namespace ComplementaryLemmas.BasicDataFunctor

variable {L : Type} [ModularFunctor.LabelSet L]
  {S : ∀ t : Fin 3, StandardSurface ((t : ℕ) + 1)} {n n' : Fin 3 → ℕ} {Qn : QSurface S n}
  {Qn' : QSurface S n'}

/-- Every circle of the surface before gluing is a circle of one of its pieces. -/
theorem exists_pieceCircle (Qn : QSurface S n) (i : Qn.boundaryIndex) :
    ∃ c j, Qn.pieceCircle c j = i := by
  obtain ⟨⟨c, k⟩, rfl⟩ := Qn.circle.surjective i
  exact ⟨c, (S c.1).numbering.symm k, by simp [QSurface.pieceCircle]⟩

/-- Different circles of the pieces are different circles. -/
theorem pieceCircle_injective (Qn : QSurface S n) {c c' : QIndex n} {j : Fin (c.1 + 1)}
    {j' : Fin (c'.1 + 1)} (h : Qn.pieceCircle c j = Qn.pieceCircle c' j') :
    (⟨c, j⟩ : Σ c : QIndex n, Fin (c.1 + 1)) = ⟨c', j'⟩ := by
  have h1 := Qn.circle.injective h
  obtain rfl : c = c' := congrArg Sigma.fst h1
  rw [(S c.1).numbering.injective (eq_of_heq (Sigma.mk.inj h1).2)]

/-- A standard surface has a point off its boundary circles. -/
theorem exists_interior {k : ℕ} (A : StandardSurface (k + 1)) : ∃ x, ∀ i t, A.param i t ≠ x := by
  have hr : modelRadius (k + 1) ≤ 1 / 2 := by
    rw [modelRadius]
    refine one_div_le_one_div_of_le two_pos ?_
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hr0 : 0 ≤ modelRadius (k + 1) := by rw [modelRadius]; positivity
  have hc : ∀ j, (modelCentre (k + 1) j).im = 0 := fun j => Complex.ofReal_im _
  have hI : ‖(3 / 4 : ℝ) * Complex.I‖ = 3 / 4 := by
    rw [norm_mul, Complex.norm_I, Complex.norm_real]; norm_num
  have hz : (3 / 4 : ℝ) * Complex.I ∈ modelSurface (k + 1) := by
    refine ⟨hI.le.trans (by norm_num), fun j _ => hr.trans ?_⟩
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, hc, sub_zero, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    norm_num
  refine ⟨A.chart.symm ⟨_, hz⟩, fun i t h => ?_⟩
  obtain ⟨j, rfl⟩ := A.numbering.surjective i
  have h' := A.chart_param j t
  rw [h, Homeomorph.apply_symm_apply, modelParam] at h'
  split_ifs at h'
  · have := congrArg norm h'
    rw [hI, Circle.norm_coe] at this
    norm_num at this
  · have h1 := Complex.abs_im_le_norm (A.circle t : ℂ)
    have h2 := congrArg Complex.im h'
    rw [Circle.norm_coe] at h1
    rw [Complex.add_im, hc, Complex.im_ofReal_mul, Complex.im_ofReal_mul] at h2
    simp only [Complex.I_im, mul_one, Complex.conj_im, mul_neg, zero_add] at h2
    nlinarith [abs_le.1 h1]

variable {W : ExtendedSurface} (p : QGluing Qn W)

/-- The circles of a piece, in the glued surface. -/
theorem piece_param (c : QIndex n) (j : Fin (c.1 + 1)) (t : stdPLCircle) :
    p.piece c ((S c.1).param ((S c.1).numbering j) t) = p.onCircle (Qn.pieceCircle c j) t := by
  have h := Qn.isSigmaUnionVia.1 c ((S c.1).numbering j) t
  rw [QGluing.piece, QGluing.onCircle, ← h, Homeomorph.symm_apply_apply]
  rfl

/-- Every point of the glued surface lies on a piece. -/
theorem exists_piece (z : W.carrier) : ∃ c x, p.piece c x = z := by
  obtain ⟨y, hy⟩ := Quot.exists_rep (p.equiv z)
  obtain ⟨⟨c, x⟩, rfl⟩ := Qn.split.symm.surjective y
  exact ⟨c, x, by rw [QGluing.piece, Homeomorph.symm_apply_eq]; exact hy⟩

/-- Points of the pieces with the same image are equal or lie on glued circles. -/
theorem piece_eq {c c' : QIndex n} {x : (S c.1).carrier} {x' : (S c'.1).carrier}
    (h : p.piece c x = p.piece c' x') (hx : ∀ i t, (S c.1).param i t ≠ x) :
    (⟨c, x⟩ : Σ c : QIndex n, (S c.1).carrier) = ⟨c', x'⟩ := by
  rcases (DijkgraafWitten.fibre _ _ p.isGluingVia.1 _ _).1 (p.equiv.symm.injective h) with h | h
  · exact Qn.split.symm.injective h
  · obtain ⟨i, t, -, h, -⟩ := DijkgraafWitten.Fibres.gluingRel_iff.1 h
    obtain ⟨⟨c₁, i₁⟩, rfl⟩ := Qn.circle.surjective i
    have h := (Qn.split.symm_apply_eq.1 h).trans (Qn.isSigmaUnionVia.1 c₁ i₁ t)
    obtain rfl : c = c₁ := congrArg Sigma.fst h
    exact absurd (eq_of_heq (Sigma.mk.inj h).2).symm (hx i₁ t)

/-- Two circles have a point in common only if they are equal or glued. -/
theorem onCircle_eq {b b' : Qn.boundaryIndex} {s t : stdPLCircle}
    (h : p.onCircle b s = p.onCircle b' t) :
    b' = b ∧ t = s ∨ p.perm b ≠ b ∧ b' = p.perm b ∧ t = stdPLCircle.reflect s := by
  rcases (DijkgraafWitten.fibre _ _ p.isGluingVia.1 _ _).1 (p.equiv.symm.injective h) with h | h
  · exact .inl ((DijkgraafWitten.Fibres.param_eq h).imp Eq.symm Eq.symm)
  · obtain ⟨i, u, hi, h, h'⟩ := DijkgraafWitten.Fibres.gluingRel_iff.1 h
    obtain ⟨rfl, rfl⟩ := DijkgraafWitten.Fibres.param_eq h
    exact .inr ⟨hi.1, DijkgraafWitten.Fibres.param_eq h'⟩

/-- Glued circles have the same points, in opposite directions. -/
theorem onCircle_perm {b : Qn.boundaryIndex} (hb : p.perm b ≠ b) (t : stdPLCircle) :
    p.onCircle (p.perm b) (stdPLCircle.reflect t) = p.onCircle b t :=
  congrArg p.equiv.symm (Quot.sound (DijkgraafWitten.Fibres.gluingRel_iff.2
    ⟨b, t, ⟨hb, p.isGluingVia.1 b⟩, rfl, rfl⟩)).symm

/-- The reflection of the circle moves its vertex `1`. -/
theorem reflect_vtx_ne : stdPLCircle.reflect (vtx 1) ≠ vtx 1 := fun h => by
  have h := congrArg (fun x : stdPLCircle => (x : Fin (2 + 1) →₀ ℝ) 1) h
  simp [stdPLCircle.reflect, vtx, stdPLCircle.reflectLinear_single] at h

/-- Two circles with the same points in the same order are equal. -/
theorem eq_of_onCircle {b b' : Qn.boundaryIndex} (h : ∀ t, p.onCircle b t = p.onCircle b' t) :
    b' = b := by
  rcases onCircle_eq p (h (vtx 1)) with h | h
  exacts [h.1, absurd h.2.2.symm reflect_vtx_ne]

variable {W' : ExtendedSurface} (p' : QGluing Qn' W')

/-- A homeomorphism that is the identity off the pieces `T` and carries these into the pieces `T'`
reaches every piece off `T'`. -/
theorem exists_reordering_eq {T : Set (QIndex n)} {ρ : QReordering n' T}
    {h : W.carrier ≃ₜ W'.carrier} (hρ : p.IsIdOff p' T ρ h) {T' : Set (QIndex n')}
    (hT : ∀ c ∈ T, ∀ x, ∃ c' ∈ T', ∃ x', h (p.piece c x) = p'.piece c' x') (c' : QIndex n')
    (hc' : c' ∉ T') : ∃ c, (⟨c.1.1, ρ c⟩ : QIndex n') = c' := by
  obtain ⟨x', hx'⟩ := exists_interior (S c'.1)
  obtain ⟨c, x, hx⟩ := exists_piece p (h.symm (p'.piece c' x'))
  have hx := (h.symm_apply_eq.1 hx.symm).symm
  by_cases hc : c ∈ T
  · obtain ⟨c₁, hc₁, x₁, h₁⟩ := hT c hc x
    have h₂ : c' = c₁ := congrArg Sigma.fst (piece_eq p' (hx.symm.trans h₁) hx')
    exact absurd (h₂ ▸ hc₁) hc'
  · exact ⟨⟨c, hc⟩, (congrArg Sigma.fst (piece_eq p' (hx.symm.trans (hρ.2 ⟨c, hc⟩ x)) hx')).symm⟩

/-- If `ρ` reaches all pieces but `u` and `v`, and there is one piece more than before, then `u` and
`v` are different and not reached by `ρ`. -/
theorem ne_of_card {c : QIndex n} {ρ : QReordering n' {c}} {u v : QIndex n'}
    (hρ : ∀ c' ∉ ({u, v} : Set (QIndex n')), ∃ c, (⟨c.1.1, ρ c⟩ : QIndex n') = c')
    (hn : Fintype.card (QIndex n) < Fintype.card (QIndex n')) :
    u ≠ v ∧ ∀ c, (⟨c.1.1, ρ c⟩ : QIndex n') ≠ u ∧ (⟨c.1.1, ρ c⟩ : QIndex n') ≠ v := by
  have key : ∀ w : QIndex n', ∃ c', c' ≠ w ∧ ∀ c, (⟨c.1.1, ρ c⟩ : QIndex n') ≠ c' := fun w => by
    classical
    by_contra! hw
    refine hn.not_ge (Fintype.card_le_of_surjective
      (fun c₁ => if h : c₁ ∈ ({c} : Set (QIndex n)) then w else ⟨c₁.1, ρ ⟨c₁, h⟩⟩) fun c' => ?_)
    by_cases hc' : c' = w
    · exact ⟨c, (dif_pos rfl).trans hc'.symm⟩
    · obtain ⟨c₁, h₁⟩ := hw c' hc'
      exact ⟨c₁.1, (dif_neg c₁.2).trans h₁⟩
  have key' : ∀ c', (∀ c, (⟨c.1.1, ρ c⟩ : QIndex n') ≠ c') → c' = u ∨ c' = v := fun c' h => by
    by_contra hc'
    obtain ⟨c₁, h₁⟩ := hρ c' hc'
    exact h c₁ h₁
  obtain ⟨c₁, h₁, h₁'⟩ := key u
  obtain ⟨c₂, h₂, h₂'⟩ := key v
  obtain rfl := (key' c₁ h₁').resolve_left h₁
  obtain rfl := (key' c₂ h₂').resolve_right h₂
  exact ⟨h₁.symm, fun c => ⟨h₂' c, h₁' c⟩⟩

/-- Homeomorphisms in one mapping class agree on the boundary circles. -/
theorem eq_on_param {Y Y' : ExtendedSurface} {h k : Homeo Y Y'}
    (hk : (Quot.mk _ h : MappingClass Y Y') = Quot.mk _ k) (i : Y.boundaryIndex) (t : stdPLCircle) :
    h.toHomeomorph (Y.param i t) = k.toHomeomorph (Y.param i t) :=
  (DijkgraafWitten.PreFunctor.quot_eq (DijkgraafWitten.isoInv 1) hk).1 i t

/-- Transport of labellings: the new labelling is prescribed on the set `N` of circles, closed under
the gluing, and every other circle takes the label of the circle that is carried to it. -/
theorem exists_labeling {W W' : LabeledExtendedSurface L} {p : QGluing Qn W.toExtendedSurface}
    {p' : QGluing Qn' W'.toExtendedSurface} (g : W.Hom W')
    {h : Homeo W.toExtendedSurface W'.toExtendedSurface}
    (hg : (Quot.mk _ h : MappingClass _ _) = g.toExtendedMorphism.mappingClass)
    (m : Qn.GluingLabelings p.perm W p.equiv) {N : Set Qn'.boundaryIndex}
    {l : Qn'.boundaryIndex → L}
    (hN : ∀ i ∈ N, p'.perm i ∈ N ∧ p'.perm i ≠ i ∧ l (p'.perm i) = dual (l i))
    (hm : ∀ i ∉ N, ∃ j, ∀ t, h.toHomeomorph (p.onCircle j t) = p'.onCircle i t) :
    ∃ m' : Qn'.GluingLabelings p'.perm W' p'.equiv, (∀ i ∈ N, m'.1 i = l i) ∧
      ∀ i ∉ N, ∀ j, (∀ t, h.toHomeomorph (p.onCircle j t) = p'.onCircle i t) → m'.1 i = m.1 j := by
  classical
  choose r hr using hm
  let m' (i : Qn'.boundaryIndex) : L := if hi : i ∈ N then l i else m.1 (r i hi)
  have h1 : ∀ i ∈ N, m' i = l i := fun i hi => dif_pos hi
  have h2 : ∀ i ∉ N, ∀ j, (∀ t, h.toHomeomorph (p.onCircle j t) = p'.onCircle i t) →
      m' i = m.1 j := fun i hi j hj => (dif_neg hi).trans (congrArg m.1
    (eq_of_onCircle p fun t => h.toHomeomorph.injective ((hj t).trans (hr i hi t).symm)))
  have hinv := p'.isGluingVia.1
  refine ⟨⟨m', fun i hi => ?_, fun j i hi hj => ?_⟩, h1, h2⟩
  · by_cases hiN : i ∈ N
    · rw [h1 i hiN, h1 _ (hN i hiN).1, (hN i hiN).2.2]
    · have hiN' : p'.perm i ∉ N := fun h => hiN (by simpa [hinv i] using (hN _ h).1)
      have hp : p'.perm (p'.perm i) ≠ p'.perm i := by rw [hinv i]; exact hi.symm
      rw [h2 i hiN _ (hr i hiN), h2 _ hiN' _ (hr _ hiN')]
      have key : ∀ t, p.onCircle (r i hiN) (stdPLCircle.reflect t) = p.onCircle (r _ hiN') t :=
        fun t => h.toHomeomorph.injective (by
          rw [hr i hiN, hr _ hiN', ← onCircle_perm p' hp, hinv i])
      rcases onCircle_eq p (key (vtx 1)) with h | h
      · exact absurd h.2.symm reflect_vtx_ne
      · rw [h.2.1]
        exact m.2.1 _ h.1
  · have hiN : i ∉ N := fun h => (hN i h).2.1 hi
    obtain ⟨k, hk⟩ := DijkgraafWitten.homeoBdry _ _ _ h.map_param j
    obtain ⟨i₀, hi₀, hk₀⟩ := p.isGluingVia.2.2.2.2 k
    have hj' : ∀ t, W'.toExtendedSurface.param j t = p'.onCircle i t := fun t =>
      (p'.equiv.eq_symm_apply.2 (hj t))
    have hk₀' : ∀ t, W.toExtendedSurface.param k t = p.onCircle i₀ t := fun t =>
      (p.equiv.eq_symm_apply.2 (hk₀ t))
    have hk' : ∀ t, h.toHomeomorph (W.toExtendedSurface.param k t) =
      W'.toExtendedSurface.param j t := fun t => by rw [← hk, Homeomorph.apply_symm_apply]
    rw [h2 i hiN i₀ fun t => by rw [← hk₀', hk', hj'], m.2.2 k i₀ hi₀ hk₀]
    obtain ⟨f, hf, hl⟩ := g.exists_preservesLabels
    obtain ⟨j', hj', hl⟩ := hl k
    rw [← hl]
    refine congrArg _ (DijkgraafWitten.Fibres.param_eq (s := vtx 0) (t := vtx 0) ?_).1
    rw [← hk', ← hj', eq_on_param (hg.trans hf.symm)]

end ComplementaryLemmas.BasicDataFunctor
