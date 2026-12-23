import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BandSlideForm
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidBeads
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideWord
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.OrientedBraidForm
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideSeries
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# The value kept on one component under a band slide

A function `F` of series on circles, not depending on the numbering of the circles beside the
circle `1`, has a value on a framed link with one component marked. If `F` does not see the
doubling of the circle `0` spliced before the circle `1`, this value does not change when the
marked component is banded along another one, up to the directions of the components.

## Main definitions

* `SkeinStructure.NullType.IsSymmetricBeside`: the numbering beside the circle `1` does not matter.
* `SkeinStructure.NullType.IsMarkedValue`: the value on a link with a component marked.

## Main results

* `SkeinStructure.NullType.IsMarkedValue.unique`, `SkeinStructure.NullType.exists_isMarkedValue`.
* `SkeinStructure.NullType.IsDoublingInvariant.isMarkedValue_of_isBandedAlong`.
-/

noncomputable section

namespace SkeinStructure.NullType

open Canon Canon.FiniteType Canon.FiniteType.LMO Canon.FiniteType.Gluing
  Canon.FiniteType.CupTree Canon.BraidWord Canon.CableFormula Canon.BraidGroup Function
  Canon.Kontsevich Canon.Kontsevich.ClosedBraid Filter

variable {k : ℕ} {α : Type*} {F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α}

/-- The map `F` does not depend on the numbering of the circles other than the circle `1`. -/
def IsSymmetricBeside (F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α) : Prop :=
  ∀ π : Equiv.Perm (Fin (k + 2)), π 1 = 1 → ∀ J,
    F (fun d => FramedChordSpace.mapCircles π (J d)) = F J

/-- The value of `F` on a framed link with the component `i` marked: that of the modified integral
of an isotopic link, the marked component numbered `1`. -/
def IsMarkedValue (F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α)
    (L : SpatialFramedLink) (i : Fin L.numComponents) (v : α) : Prop :=
  ∃ (G : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin G.numComponents)
    (J : ∀ d, FramedChordSpace ℂ (Skeleton.circles G.numComponents) d)
    (σ : Fin (k + 2) ≃ Fin G.numComponents),
    L.IsIsotopicVia G e ∧ G.IsModifiedKontsevichIntegral J ∧ σ 1 = e i ∧
      v = F fun d => FramedChordSpace.mapCircles σ.symm (J d)

/-- Renaming the circles twice renames them along the composite. -/
theorem mapCircles_mapCircles {n n' n'' d : ℕ} (e : Fin n ≃ Fin n') (e' : Fin n' ≃ Fin n'')
    (x : FramedChordSpace ℂ (Skeleton.circles n) d) :
    FramedChordSpace.mapCircles e' (FramedChordSpace.mapCircles e x) =
      FramedChordSpace.mapCircles (e.trans e') x := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    simp only [FramedChordSpace.mapCircles_ofDiagram, ChordDiagram.mapCircles_mk]
    refine congrArg (fun u => FramedChordSpace.ofDiagram ℂ (ChordDiagram.mk u)) ?_
    ext1
    funext c
    rcases c with c | c
    · rfl
    · exact c.elim0
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- Renaming along an equivalence is undone by renaming along its inverse. -/
theorem mapCircles_symm_mapCircles {n n' d : ℕ} (e : Fin n ≃ Fin n')
    (x : FramedChordSpace ℂ (Skeleton.circles n) d) :
    FramedChordSpace.mapCircles e.symm (FramedChordSpace.mapCircles e x) = x :=
  (FramedChordSpace.mapCircles e).symm_apply_apply x

/-- Links isotopic along `e`, with corresponding components marked, have the same values. -/
theorem IsMarkedValue.of_isIsotopicVia {L L' : SpatialFramedLink} {i : Fin L.numComponents} {v : α}
    (h : IsMarkedValue F L i v) {e : Fin L.numComponents ≃ Fin L'.numComponents}
    (he : L.IsIsotopicVia L' e) : IsMarkedValue F L' (e i) v := by
  obtain ⟨G, e₀, J, σ, hG, hJ, hσ, rfl⟩ := h
  exact ⟨G, e.symm.trans e₀, J, σ, he.symm.trans hG, hJ, by simp [hσ], rfl⟩

/-- A link with a component marked has at most one value. -/
theorem IsMarkedValue.unique (hsym : IsSymmetricBeside F) {L : SpatialFramedLink}
    {i : Fin L.numComponents} {v v' : α} (h : IsMarkedValue F L i v)
    (h' : IsMarkedValue F L i v') : v = v' := by
  obtain ⟨G, e, J, σ, hG, hJ, hσ, rfl⟩ := h
  obtain ⟨G', e', J', σ', hG', hJ', hσ', rfl⟩ := h'
  have hM : G'.toLink.IsMorse := let ⟨_, _, _, ⟨_, _, _, hZ, _⟩, _⟩ := hJ'; hZ.1
  obtain rfl := G'.isModifiedKontsevichIntegral_unique hJ'
    (hJ.of_isIsotopicVia (hG.symm.trans hG') hM)
  rw [← hsym ((σ.trans (e.symm.trans e')).trans σ'.symm) (by simp [hσ, ← hσ'])]
  simp only [mapCircles_mapCircles]
  refine congrArg F (funext fun d => ?_)
  congr 2
  ext a
  simp

/-- A framed link with as many components as circles has a value at each of its components. -/
theorem exists_isMarkedValue (L : SpatialFramedLink) (i : Fin L.numComponents)
    (hk : L.numComponents = k + 2) : ∃ v, IsMarkedValue F L i v := by
  obtain ⟨G, ⟨e, hG⟩, hM⟩ := L.exists_isIsotopic_isMorse
  obtain ⟨J, hJ⟩ := G.exists_isModifiedKontsevichIntegral hM
  let σ₀ : Fin (k + 2) ≃ Fin G.numComponents := (finCongr hk.symm).trans e.symm
  exact ⟨_, G, e.symm, J, (Equiv.swap 1 (σ₀.symm (e.symm i))).trans σ₀, hG.symm, hJ, by simp, rfl⟩

/-- The series of a closed word, its circles started at given positions and named by them. -/
theorem mapCircles_closedBraidSeries {n l : ℕ} {w : BraidWord n} {x : Fin l → Fin n}
    (hp : IsGluing (closureGluing (BraidWord.track w).perm x))
    (z : Fin (ClosedBraid.numCircles w) → ℤ) :
    (fun d => FramedChordSpace.mapCircles
        (Equiv.ofBijective _ (bijective_closedBraidCircle_comp hp))
        ((List.finRange l).foldr
          (fun c => CircleChordSeries.connectSumAt (.inl c)
            (humpInverse.deframe ^ (minimalPeriod (BraidWord.track w).perm (x c) + 1) *
              framingFactor (z (closedBraidCircle w (x c)) -
                closedBraidSelfWrithe w (closedBraidCircle w (x c)))))
          (fun m => FramedChordSpace.glue hp
            (ChordSeries.component ℂ (n + n) m (braidValue kzAssociator w))) d)) =
      closedBraidSeries w z := by
  set e : Fin l ≃ Fin (ClosedBraid.numCircles w) :=
    Equiv.ofBijective _ (bijective_closedBraidCircle_comp hp)
  have hrot : ∀ c, minimalPeriod (BraidWord.track w).perm (startPos w (e c)) =
        minimalPeriod (BraidWord.track w).perm (x c) ∧
      closureGluing (BraidWord.track w).perm (startPos w) (e c) ~r
        closureGluing (BraidWord.track w).perm x c := fun c => by
    refine closureGluing_isRotated_of_sameCycle (Equiv.Perm.sameCycle_inv.2
      ((closedBraidCircle_eq_iff w _ _).1 ?_))
    rw [closedBraidCircle_startPos]
    rfl
  refine (foldr_finRange_rename e
    (A := ∀ m, FramedChordSpace ℂ (Skeleton.circles l) m)
    (B := ∀ m, FramedChordSpace ℂ (Skeleton.circles (ClosedBraid.numCircles w)) m)
    (φ := fun Y d => FramedChordSpace.mapCircles e (Y d)) _
    (fun c => CircleChordSeries.connectSumAt (.inl c)
      (humpInverse.deframe ^ (ClosedBraid.turns w c + 1) *
        framingFactor (z c - closedBraidSelfWrithe w c)))
    (fun c Y => ?_) (fun a b hab W => CircleChordSeries.connectSumAt_comm
      (X := Skeleton.circles _) (by simpa using Ne.symm hab) _ _ W) _).trans ?_
  · rw [CircleChordSeries.mapCircles_connectSumAt e c, ClosedBraid.turns, (hrot c).1]
    rfl
  · rw [closedBraidSeries]
    refine congrArg (fun Y => List.foldr _ Y _) (funext fun d => ?_)
    exact FramedChordSpace.mapCircles_glue hp (isGluing_closureGluing w) e (fun c => (hrot c).2) _

/-- The value of a labelled closure with any framings: that of the glued series of the word, the
marked component through the start of the circle `1`. -/
theorem isMarkedValue_labelledClosure {n : ℕ} {w : BraidWord n} {G : SpatialFramedLink}
    {f : Fin n → Fin G.numComponents} (h : IsLabelledClosure (ofWord w) G f)
    (φ : Fin G.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ i, IsFraming (G.curve i) (φ i)) {x : Fin (k + 2) → Fin n}
    (hp : IsGluing (closureGluing (BraidWord.track w).perm x)) {z : Fin (k + 2) → ℤ}
    (hz : ∀ c, SpatialFramedLink.framingNumber ⟨G.toLink, φ, hφ⟩ (f (x c)) -
      closedBraidSelfWrithe w (closedBraidCircle w (x c)) = z c) :
    IsMarkedValue F ⟨G.toLink, φ, hφ⟩ (f (x 1))
      (F ((List.finRange (k + 2)).foldr
        (fun c => CircleChordSeries.connectSumAt (.inl c)
          (humpInverse.deframe ^ (minimalPeriod (BraidWord.track w).perm (x c) + 1) *
            framingFactor (z c)))
        fun d => FramedChordSpace.glue hp
          (ChordSeries.component ℂ (n + n) d (braidValue kzAssociator w)))) := by
  obtain ⟨ε, hm, hs⟩ := ((eventually_hasTerm_eq_glue w).and (eventually_isSmall w)).exists
  obtain ⟨e, ψ, r, hc, he⟩ := (h.isIsotopicMatching_closedLink rfl).trans
    (isIsotopicMatching_modelLink w hs.pos)
  obtain ⟨φ', hφ', hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply (modelLink w hs.pos.ne')
    fun c => SpatialFramedLink.framingNumber ⟨G.toLink, φ, hφ⟩ (e.symm c)
  have hvia : SpatialFramedLink.IsIsotopicVia ⟨G.toLink, φ, hφ⟩
      ⟨modelLink w hs.pos.ne', φ', hφ'⟩ e :=
    SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨G.toLink, φ, hφ⟩)
      (G := ⟨modelLink w hs.pos.ne', φ', hφ'⟩) e ψ r hc fun i => by rw [hn, e.symm_apply_apply]
  have hcirc : ∀ q, e.symm (closedBraidCircle w q) = f q := fun q =>
    e.symm_apply_eq.2 (he q).symm
  let σ : Fin (k + 2) ≃ Fin (ClosedBraid.numCircles w) :=
    Equiv.ofBijective _ (bijective_closedBraidCircle_comp hp)
  refine ⟨⟨modelLink w hs.pos.ne', φ', hφ'⟩, e, _, σ, hvia,
    isModifiedKontsevichIntegral_closedBraidSeries w hs hm φ' hφ', (he (x 1)).symm, ?_⟩
  refine congrArg F (funext fun d => ?_)
  refine Eq.trans ?_ (congrArg (FramedChordSpace.mapCircles σ.symm)
    (congrFun (mapCircles_closedBraidSeries hp fun c =>
      SpatialFramedLink.framingNumber ⟨modelLink w hs.pos.ne', φ', hφ'⟩ c) d))
  refine Eq.trans ?_ (mapCircles_symm_mapCircles _ _).symm
  refine congrFun (List.foldr_ext _ _ _ fun c _ Y => ?_) d
  congr 2
  refine congrArg framingFactor ?_
  exact ((congrArg (· - _) ((hn (closedBraidCircle w (x c))).trans
    (congrArg (SpatialFramedLink.framingNumber ⟨G.toLink, φ, hφ⟩) (hcirc (x c))))).trans
      (hz c)).symm

/-- The circles of a closed word can be numbered, and started, from any two positions that lie on
different circles. -/
theorem exists_isGluing_closureGluing {n : ℕ} (w : BraidWord n) {a b : Fin n}
    (hab : ¬(toPerm (ofWord w)).SameCycle a b) :
    ∃ (k : ℕ) (x : Fin (k + 2) → Fin n),
      IsGluing (closureGluing (toPerm (ofWord w))⁻¹ x) ∧ x 0 = a ∧ x 1 = b := by
  have hne : closedBraidCircle w a ≠ closedBraidCircle w b :=
    mt (closedBraidCircle_eq_iff w a b).1 hab
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Fin.nontrivial_iff_two_le.1 ⟨_, _, hne⟩)
  obtain ⟨σ, h0, h1⟩ := (MulAction.is_two_pretransitive_iff (G := Equiv.Perm (Fin (k + 2)))).1
    (Equiv.Perm.isMultiplyPretransitive _ 2) (zero_ne_one : (0 : Fin (k + 2)) ≠ 1)
    ((finCongr hk).injective.ne hne)
  let e : Fin (k + 2) ≃ Fin (ClosedBraid.numCircles w) := σ.trans (finCongr hk).symm
  have he0 : closedBraidCircle w a = e 0 := ((finCongr hk).symm_apply_eq.2 h0).symm
  have he1 : closedBraidCircle w b = e 1 := ((finCongr hk).symm_apply_eq.2 h1).symm
  refine ⟨k, fun j => if j = 0 then a else if j = 1 then b else startPos w (e j),
    (isGluing_closureGluing w).of_isRotated e.symm fun c =>
      (closureGluing_isRotated_of_sameCycle (Equiv.Perm.sameCycle_inv.2
        ((closedBraidCircle_eq_iff w _ _).1 ?_))).2, if_pos rfl, rfl⟩
  rw [closedBraidCircle_startPos]
  split_ifs with h h'
  · rw [he0, ← h, e.apply_symm_apply]
  · rw [he1, ← h', e.apply_symm_apply]
  · rw [closedBraidCircle_startPos, e.apply_symm_apply]

/-- **A banding keeps the marked value.** If a function of series on circles does not depend on
the numbering beside the circle `1` and does not see the doubling of the circle `0` spliced before
it, its value on a framed link with the component `i` marked is that on the result of banding `i`
along `j`, once corresponding components are directed alike: the directions given are those of a
closed braid form of the banding. -/
theorem IsDoublingInvariant.isMarkedValue_of_isBandedAlong {A B : SpatialFramedLink}
    {e : Fin A.numComponents ≃ Fin B.numComponents} {i j : Fin A.numComponents} {ε : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : A.IsBandedAlong B e i j ε ψ) :
    ∃ (r : Fin A.numComponents → Bool) (r' : Fin B.numComponents → Bool),
      (∀ l, l ≠ i → r' (e l) = r l) ∧
      (SpatialFramedLink.KeepsFraming (ψ '' bandCube) (A.curve i) (deriv (A.curve i))
          (B.curve (e i)) (deriv (B.curve (e i))) → r' (e i) = r i) ∧
      ∀ {k : ℕ} {α : Type*} (F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α),
        IsDoublingInvariant F → IsSymmetricBeside F → ∀ v,
          IsMarkedValue F (A.reverseComponents r) i v →
            IsMarkedValue F (B.reverseComponents r') (e i) v := by
  obtain ⟨n, u, v, e₀, M, f, s, N, d, C, g, φ, hφ, r, e₁, r', e₂, χ, hA, hB, hχ, hk, hi, hcl,
    hfj, hfi, hs, hN, hd, hC, hlab, hfr⟩ := h.exists_word
  refine ⟨r, r', hk, hi, fun {k α} F hF hsym val hval => ?_⟩
  have hij : e₁ i ≠ e₁ j := e₁.injective.ne h.1
  have hlt : blockStart s (toPerm (ofWord u) (right e₀)) < N + 1 := by
    have h1 := add_le_sum s (toPerm (ofWord u) (right e₀))
    rw [hN, hs (toPerm (ofWord u) (right e₀)), hfi, if_neg hij] at h1
    omega
  have hgP : g ⟨_, hlt⟩ = χ (e₁ i) := by
    rw [hlab _ (toPerm (ofWord u) (right e₀)) 0 (by rw [hs, hfi, if_neg hij]; omega) rfl, hfi,
      if_neg fun hc => hij hc.1]
  obtain ⟨w, f', one, g', hw, h0, h1, hone, hsum, hC', hP⟩ :=
    hcl.exists_bandSlideForm hij hfj hfi hs hN hd hC ⟨_, hlt⟩ rfl
  obtain _ | m := n
  · exact e₀.elim0
  rw [hgP] at hP
  have hcyc : ∀ q, f' q = e₁ j ↔ (toPerm (ofWord w)).SameCycle 0 q := fun q => by
    rw [← hw.apply_eq_iff, eq_comm, ← h0]
    rfl
  set t := fun q => if f' q = e₁ j then (2 : ℕ) else 1 with htdef
  have ht : ∀ q, t q = if (toPerm (ofWord w)).SameCycle 0 q then 2 else 1 := fun q =>
    if_congr (hcyc q) rfl rfl
  have hts : ∀ q, 1 ≤ t q := fun q => by rw [ht]; split_ifs <;> omega
  have h01 : ¬(toPerm (ofWord w)).SameCycle 0 1 := fun hc =>
    hij ((h1.symm.trans ((hw.apply_eq_iff _ _).2 hc.symm)).trans h0)
  obtain ⟨k', x, hp, hx0, hx1⟩ := exists_isGluing_closureGluing w h01
  choose fc hfc using fun a => exists_cablePlaces (s := t) hsum a
  have hp' := isGluing_closureGluing_cable hts hsum ht hp hx0 hx1 one hone false hfc
  obtain rfl : k = k' := by
    obtain ⟨G, eG, -, σ, -, -, -, -⟩ := hval
    obtain ⟨G', eG', -, σ', -, -, -, -⟩ := isMarkedValue_labelledClosure (F := fun _ => ())
      hw M.framing M.isFraming hp (z := fun _ => 0) fun c =>
        sub_eq_zero.2 (hw.framingNumber_eq_closedBraidSelfWrithe (x c))
    have := Fin.equiv_iff_eq.1 ⟨((σ.trans eG.symm).trans e₁).trans (eG'.trans σ'.symm)⟩
    omega
  have hM1 := isMarkedValue_labelledClosure (F := F) hw M.framing M.isFraming hp
    (z := fun _ => 0) fun c => sub_eq_zero.2 (hw.framingNumber_eq_closedBraidSelfWrithe (x c))
  rw [hx1, show f' 1 = e₁ i from h1] at hM1
  obtain rfl := (hval.of_isIsotopicVia hA).unique hsym hM1
  obtain ⟨H, hH, hν⟩ := SpatialFramedLink.exists_nu.choose_spec.choose_spec |> fun h =>
    (⟨_, h.1, h.2⟩ : ∃ H : ∀ l, ChordSpace ℂ Skeleton.circle l,
      hump.IsKontsevichIntegral H ∧ humpInverse * UnframedCircleSeries.mk H = 1)
  have key := hF.glue_slide_word hts hsum ht hp one hone false hp' hx0 hx1 hH hν
  have hL : cableStart hts hsum x 1 = left one := Fin.ext (by
    have h0 : t 0 = 2 := by rw [ht, if_pos (Equiv.Perm.SameCycle.refl _ _)]
    simp [cableStart, lastPlace, left, blockStart_zero, h0, hone])
  have hCval := isMarkedValue_labelledClosure (F := F) hC' φ hφ hp'
    (z := fun c => if c = 1 then 1 else 0) fun c => by
      obtain ⟨l, hl⟩ := χ.surjective (g' (cableStart hts hsum x c))
      rw [← hl, hfr l, hl, hC'.framingNumber_eq_closedBraidSelfWrithe, add_sub_cancel_left]
      refine if_congr ?_ rfl rfl
      rw [← χ.injective.eq_iff, hl, ← hP, ← hL, hC'.apply_eq_iff, ← closedBraidCircle_eq_iff]
      exact (bijective_closedBraidCircle_comp hp').1.eq_iff
  rw [hL, hP, ← hχ] at hCval
  have hback := cast (congrArg (fun l => IsMarkedValue F (B.reverseComponents r') l _)
    (e₂.symm_apply_apply (e i))) (hCval.of_isIsotopicVia hB.symm)
  refine cast (congrArg (IsMarkedValue F _ _) ?_) hback
  simp only [framingFactor_zero, mul_one]
  refine Eq.trans (congrArg F (List.foldr_ext _ _ _ fun c _ Y => ?_)) key.symm
  congr 2

end SkeinStructure.NullType

end
