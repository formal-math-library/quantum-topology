/-
The squares of a normal product disc in the balls of thinner slabs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.RawWalls
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.SquareCrossings
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Thin
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBandSides

/-!
# A product disc in thin balls

Thin slabs cut a normal product disc at its crossings into squares, whose vertical sides lie on
chords on the sides or are the two ends on the parabolic part.

## Main results

* `SkeinStructure.Guts.SquareCrossings.exists_pieces`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {P : Set X} {m : ℕ}
  {D : DiscSystem P m}

/-- **A normal product disc in thin balls.** -/
theorem SquareCrossings.exists_pieces (hX : IsPared P) {k l : ℕ} {a : Fin k → C(Circle × I, X)}
    {q : Fin l → C(I × I, X)} (H : IsBandFamily P a q) {j : Fin l} {η : ℝ}
    (J : SquareCrossings D (q j) η)
    (hspan : ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1)))
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hε : 2 * ε ≤ η)
    {S R : Set X} (hR : IsClosed R) (hS : S = range (q j) ∪ R) (hdR : Disjoint (range (q j)) R)
    (K : Chords (D.thin h0 h1) S) :
    ∃ (n : ℕ) (c : Fin n → C(I × I, X)), (∀ p, IsEmbedding (c p)) ∧
      (∀ p x, c p x ∈ P ↔ x.2 = 0 ∨ x.2 = 1) ∧
      (⋃ p, range (c p)) = range (q j) ∩ (D.thin h0 h1).cut ∧
      (Pairwise fun p p' => Disjoint (range (c p)) (range (c p'))) ∧
      (∀ p x i b z, c p x = (D.thin h0 h1).side i b z → x.1 = 0 ∨ x.1 = 1) ∧
      (∀ p x, c p x ∈ parabolic P → x.1 = 0 ∨ x.1 = 1) ∧
      (∀ p u, u = 0 ∨ u = 1 → K.IsRawEnd (c p) u) ∧
      ∀ p, ∃ d : closedBall (0 : ℂ) 1 × ℝ → X, IsEmbedding d ∧ range d ⊆ (D.thin h0 h1).cut ∧
        IsOpen (Subtype.val ⁻¹' range d : Set (D.thin h0 h1).cut) ∧
        (range fun z => d (z, 0)) = range (c p) := by
  classical
  have := J.finite.to_subtype
  have hη := J.width_pos
  have hqi := (H.square j).1.injective
  -- the parameters of the square in the balls
  have hcut : ∀ p, q j p ∈ (D.thin h0 h1).cut ↔
      ∀ w : J.times, ε ≤ |(p.1 : ℝ) - (w : I)| := by
    intro p
    rw [DiscSystem.thin_cut]
    constructor
    · intro h w
      by_contra! hlt
      refine h (J.disc w) ⟨_, ?_, (J.eq_slab w p.1 (by linarith) p.2).symm⟩
      rcases J.sign_eq w with e | e <;> simp only [e, one_mul, neg_one_mul] <;>
        exact abs_lt.1 (by simpa [abs_neg, abs_sub_comm] using hlt)
    · rintro h i ⟨⟨z, t⟩, ht, e⟩
      obtain ⟨w, -, -, hw⟩ := J.eq_of_slab i z t (by linarith [abs_lt.2 ht]) p e.symm
      have := h w
      rw [hw, add_sub_cancel_left, abs_mul] at this
      rcases J.sign_eq w with e | e <;> simp [e] at this <;> linarith [abs_lt.2 ht]
  -- the intervals
  let lo : Option J.times → ℝ := fun o => o.elim 0 fun w => ((w : I) : ℝ) + ε
  have hlo : ∀ o, 0 ≤ lo o ∧ lo o ≤ 1 := by
    rintro (_ | w)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by show 0 ≤ ((w : I) : ℝ) + ε; linarith [(w : I).2.1],
        by show ((w : I) : ℝ) + ε ≤ 1; linarith [(J.width_lt w).2]⟩
  have hbefore : ∀ o (w : J.times), lo o < ((w : I) : ℝ) → lo o < ((w : I) : ℝ) - ε := by
    rintro (_ | w₀) w h
    · show (0 : ℝ) < _
      linarith [(J.width_lt w).1]
    · change ((w₀ : I) : ℝ) + ε < _ at h ⊢
      linarith [J.gap w₀ w (by linarith)]
  have hafter : ∀ o (w : J.times), ((w : I) : ℝ) ≤ lo o → ((w : I) : ℝ) + ε ≤ lo o := by
    rintro (_ | w₀) w h
    · exact absurd h (not_le.2 (show (0 : ℝ) < _ by linarith [(J.width_lt w).1]))
    · change ((w : I) : ℝ) ≤ ((w₀ : I) : ℝ) + ε at h
      show _ ≤ ((w₀ : I) : ℝ) + ε
      rcases le_or_gt ((w : I) : ℝ) (w₀ : I) with h' | h'
      · linarith
      · linarith [J.gap w₀ w h']
  have hhi : ∀ o, ∃ hi : ℝ, lo o < hi ∧ hi ≤ 1 ∧ (hi = 1 ∨ ∃ w : J.times, hi = ((w : I) : ℝ) - ε) ∧
      ∀ w : J.times, lo o < ((w : I) : ℝ) → hi ≤ ((w : I) : ℝ) - ε := by
    intro o
    let T : Set ℝ := insert 1 ((fun w : J.times => ((w : I) : ℝ) - ε) '' {w | lo o < ((w : I) : ℝ)})
    obtain ⟨hi, hmem, hmin⟩ := Set.exists_min_image T id ((toFinite _).image _ |>.insert _)
      ⟨1, mem_insert _ _⟩
    refine ⟨hi, ?_, hmin 1 (mem_insert _ _), ?_,
      fun w hw => hmin _ (mem_insert_of_mem _ ⟨w, hw, rfl⟩)⟩
    · rcases hmem with rfl | ⟨w, hw, rfl⟩
      · rcases o with _ | w
        · exact zero_lt_one
        · show ((w : I) : ℝ) + ε < 1
          linarith [(J.width_lt w).2]
      · exact hbefore o w hw
    · rcases hmem with rfl | ⟨w, -, rfl⟩
      exacts [Or.inl rfl, Or.inr ⟨w, rfl⟩]
  choose hi hlh hh1 hhor hhmin using hhi
  let par : Option J.times → I → I := fun o r =>
    ⟨lo o + (r : ℝ) * (hi o - lo o), by
      constructor <;> nlinarith [r.2.1, r.2.2, hlo o, hlh o, hh1 o]⟩
  have hparc : ∀ o, Continuous (par o) := fun o => Continuous.subtype_mk (by fun_prop) _
  have hparb : ∀ o r, lo o ≤ (par o r : ℝ) ∧ (par o r : ℝ) ≤ hi o := fun o r => by
    show _ ≤ lo o + (r : ℝ) * (hi o - lo o) ∧ lo o + (r : ℝ) * (hi o - lo o) ≤ _
    constructor <;> nlinarith [r.2.1, r.2.2, hlh o]
  have hpari : ∀ o, Function.Injective (par o) := fun o r r' h => by
    have h' := congrArg Subtype.val h
    simp only [par, add_right_inj] at h'
    exact Subtype.ext (mul_right_cancel₀ (by linarith [hlh o]) h')
  have hin : ∀ o r, ∀ w : J.times, ε ≤ |(par o r : ℝ) - (w : I)| := fun o r w => by
    rcases le_or_gt ((w : I) : ℝ) (lo o) with h | h
    · exact le_trans (by linarith [hafter o w h, (hparb o r).1]) (le_abs_self _)
    · exact le_trans (by linarith [hhmin o w h, (hparb o r).2]) (neg_le_abs _)
  have hdisj : ∀ o o' r r', par o r = par o' r' → o = o' := by
    have key : ∀ o o', lo o < lo o' → hi o < lo o' := by
      rintro o (_ | w') h
      · exact absurd h (not_lt.2 (hlo o).1)
      change lo o < ((w' : I) : ℝ) + ε at h
      show hi o < ((w' : I) : ℝ) + ε
      rcases le_or_gt ((w' : I) : ℝ) (lo o) with hle | hlt
      · linarith [hafter o w' hle]
      · linarith [hhmin o w' hlt]
    intro o o' r r' h
    have h' : (par o r : ℝ) = par o' r' := congrArg Subtype.val h
    rcases lt_trichotomy (lo o) (lo o') with hl | hl | hl
    · linarith [key o o' hl, (hparb o r).2, (hparb o' r').1]
    · rcases o with _ | w <;> rcases o' with _ | w' <;> simp only [lo, Option.elim] at hl
      · rfl
      · linarith [(J.width_lt w').1]
      · linarith [(J.width_lt w).1]
      · exact congrArg some (Subtype.ext (Subtype.ext (by linarith)))
    · linarith [key o' o hl, (hparb o' r').2, (hparb o r).1]
  let c : Option J.times → C(I × I, X) := fun o =>
    (q j).comp ⟨fun p => (par o p.1, p.2), ((hparc o).comp continuous_fst).prodMk continuous_snd⟩
  have hcv : ∀ o p, c o p = q j (par o p.1, p.2) := fun o p => rfl
  have hce : ∀ o, IsEmbedding (c o) := fun o => ((c o).continuous.isClosedEmbedding fun p p' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hqi h)
    exact Prod.ext (hpari o h1) h2).isEmbedding
  have hsub : ∀ o p, c o p ∈ range (q j) ∩ (D.thin h0 h1).cut := fun o p =>
    ⟨⟨_, rfl⟩, (hcut _).2 fun w => hin o p.1 w⟩
  have hunion : (⋃ o, range (c o)) = range (q j) ∩ (D.thin h0 h1).cut := by
    refine Subset.antisymm (iUnion_subset fun o => range_subset_iff.2 (hsub o)) ?_
    rintro _ ⟨⟨⟨r, s⟩, rfl⟩, hc⟩
    have hr := (hcut _).1 hc
    obtain ⟨o, ho, hmax⟩ := Set.exists_max_image {o | lo o ≤ (r : ℝ)} lo (toFinite _)
      ⟨none, r.2.1⟩
    have hle : (r : ℝ) ≤ hi o := by
      by_contra! hlt
      rcases hhor o with h | ⟨w, hw⟩
      · linarith [r.2.2]
      have hwo : lo o < ((w : I) : ℝ) := by linarith [hlh o]
      rcases le_abs.1 (hr w) with h | h
      · have := hmax (some w) (show ((w : I) : ℝ) + ε ≤ r by simp only at h; linarith)
        change ((w : I) : ℝ) + ε ≤ lo o at this
        linarith
      · simp only at h
        linarith
    have hd : 0 < hi o - lo o := sub_pos.2 (hlh o)
    refine mem_iUnion.2 ⟨o, (⟨((r : ℝ) - lo o) / (hi o - lo o),
      div_nonneg (sub_nonneg.2 ho) hd.le, (div_le_one hd).2 (by linarith)⟩, s), ?_⟩
    rw [hcv]
    congr 2
    exact Subtype.ext (by simp only [par]; field_simp; ring)
  have hside : ∀ o x i b z, c o x = (D.thin h0 h1).side i b z → x.1 = 0 ∨ x.1 = 1 := by
    intro o x i b z hx
    rw [hcv, DiscSystem.thin_side] at hx
    have habs : |ε * DiscSystem.height b| = ε := by
      cases b <;> simp [DiscSystem.height, abs_of_pos h0]
    obtain ⟨w, -, -, hw⟩ := J.eq_of_slab i z _ (by linarith) _ hx
    obtain ⟨hl, hu⟩ := hparb o x.1
    have hd : hi o - lo o ≠ 0 := by linarith [hlh o]
    have hval : (par o x.1 : ℝ) = lo o + (x.1 : ℝ) * (hi o - lo o) := rfl
    simp only at hw
    rcases le_or_gt ((w : I) : ℝ) (lo o) with h | h
    · have h' := hafter o w h
      have : (par o x.1 : ℝ) = lo o := by
        rcases J.sign_eq w with e | e <;> cases b <;>
          simp [e, DiscSystem.height] at hw <;> linarith
      exact Or.inl (Subtype.ext (by simpa [hd] using (hval.symm.trans this)))
    · have h' := hhmin o w h
      have : (par o x.1 : ℝ) = hi o := by
        rcases J.sign_eq w with e | e <;> cases b <;>
          simp [e, DiscSystem.height] at hw <;> linarith
      have h2 : ((x.1 : ℝ) - 1) * (hi o - lo o) = 0 := by linear_combination hval.symm.trans this
      exact Or.inr (Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hd)))
  have hend : ∀ o e, e = 0 ∨ e = 1 →
      (par o e = 0 ∨ par o e = 1) ∨ ∃ (w : J.times) (κ : ℝ), |κ| = 1 ∧
        (par o e : ℝ) - (w : I) = κ * ε := by
    intro o e he
    rcases he with rfl | rfl
    · rcases o with _ | w
      · exact Or.inl (Or.inl (Subtype.ext (by simp [par, lo])))
      · exact Or.inr ⟨w, 1, abs_one, by simp [par, lo]⟩
    · rcases hhor o with h | ⟨w, hw⟩
      · exact Or.inl (Or.inr (Subtype.ext (by simp [par, h])))
      · exact Or.inr ⟨w, -1, by simp, by simp [par, hw]⟩
  have hraw : ∀ o e, e = 0 ∨ e = 1 → K.IsRawEnd (c o) e := by
    intro o e he
    rcases hend o e he with he' | ⟨w, κ, hκ, hw⟩
    · refine Or.inr ⟨fun u => ⟨?_, fun i b z h => ?_⟩, ?_⟩
      · exact H.vertical_mem_parabolic j he'
      · rw [hcv, DiscSystem.thin_side] at h
        have habs : |ε * DiscSystem.height b| = ε := by
          cases b <;> simp [DiscSystem.height, abs_of_pos h0]
        obtain ⟨w, -, -, hw⟩ := J.eq_of_slab i z _ (by linarith) _ h
        obtain ⟨hw1, hw2⟩ := J.width_lt w
        simp only at hw
        rcases he' with e' | e' <;> rw [e'] at hw <;>
          rcases J.sign_eq w with e'' | e'' <;> cases b <;>
            simp [e'', DiscSystem.height] at hw <;> linarith
      · rw [hcv, hcv]
        exact hspan _ he'
    · obtain ⟨b, hb⟩ : ∃ b, ε * DiscSystem.height b = J.sign w * (κ * ε) := by
        have : J.sign w * κ = 1 ∨ J.sign w * κ = -1 := by
          rcases J.sign_eq w with e | e <;> rcases (abs_eq zero_le_one).1 hκ with e' | e' <;>
            simp [e, e']
        rcases this with e | e
        exacts [⟨true, by rw [← mul_assoc, e]; simp [DiscSystem.height]⟩,
          ⟨false, by rw [← mul_assoc, e]; simp [DiscSystem.height]⟩]
      obtain ⟨l, hl, hr⟩ := K.exists_side_eq (hce o).injective
        (fun p => (H.square j).2.2 (par o p.1, p.2)) (a := e) (i := J.disc w) (b := b)
        fun u => ⟨J.chord w u, by
          rw [hcv, J.eq_slab w (par o e) (by
            rw [hw, abs_mul, hκ, one_mul, abs_of_pos h0]; linarith) u,
            DiscSystem.thin_side, hw, hb], by
          rw [hS]
          refine Or.inl ⟨((w : I), u), ?_⟩
          rw [J.eq_slab w w (by simp [hη.le]) u]
          show _ = D.slab _ (_, ε * 0)
          simp⟩
      exact Or.inl ⟨l, b, by rw [hl]; exact hr⟩
  have hpar : ∀ o x, c o x ∈ parabolic P → x.1 = 0 ∨ x.1 = 1 := by
    intro o x hx
    rw [hcv] at hx
    have hcl : IsClosed (TopManifold.boundary 3 X) :=
      TopManifold.isClosed_boundary_of_forall_exists_chart fun x =>
        hX.isManifold.exists_halfSpace_chart x
    have hb : par o x.1 = 0 ∨ par o x.1 = 1 := by
      rcases (H.square_boundary j _).1
          (hcl.closure_subset (closure_mono sdiff_subset hx)) with h | h
      · exact h
      · exact H.corner j _ (((H.square j).2.2 _).2 h) hx
    obtain ⟨hl, hu⟩ := hparb o x.1
    have hd : hi o - lo o ≠ 0 := by linarith [hlh o]
    have hval : (par o x.1 : ℝ) = lo o + (x.1 : ℝ) * (hi o - lo o) := rfl
    rcases hb with h | h <;> rw [h] at hl hu hval <;>
      simp only [Icc.coe_zero, Icc.coe_one] at hl hu hval
    · have h2 : (x.1 : ℝ) * (hi o - lo o) = 0 := by
        linear_combination -hval - le_antisymm hl (hlo o).1
      exact Or.inl (Subtype.ext ((mul_eq_zero.1 h2).resolve_right hd))
    · have hh : hi o = 1 := le_antisymm (hh1 o) hu
      have h2 : ((x.1 : ℝ) - 1) * (hi o - lo o) = 0 := by linear_combination -hval - hh
      exact Or.inr (Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hd)))
  have hcdisj : Pairwise fun o o' => Disjoint (range (c o)) (range (c o')) := by
    intro o o' h
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
    rw [hcv, hcv] at hx'
    exact h (hdisj _ _ x.1 x'.1 (congrArg Prod.fst (hqi hx'.symm)))
  have hcol : ∀ o, ∃ d : closedBall (0 : ℂ) 1 × ℝ → X, IsEmbedding d ∧
      range d ⊆ (D.thin h0 h1).cut ∧ IsOpen (Subtype.val ⁻¹' range d : Set (D.thin h0 h1).cut) ∧
      (range fun z => d (z, 0)) = range (c o) := by
    intro o
    obtain ⟨e, he, her, -⟩ := (H.square j).2.1
    have : LocallyConnectedSpace (I × I) := by
      have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
      infer_instance
    refine K.exists_collar he (R := R) (by rw [her, hS]; exact subset_union_left) hR
      (by rw [her]; exact hdR) (by rw [her, hS]) (hce o) (x₀ := c o (0, 0)) ?_ (hside o)
      fun u hu => hraw o u hu
    rw [her, ← hunion]
    exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint
      (fun o => isConnected_range (c o).continuous)
      (fun o => (isCompact_range (c o).continuous).isClosed) hcdisj (mem_range_self _)
  let e := (Finite.equivFin (Option J.times)).symm
  exact ⟨_, fun p => c (e p), fun p => hce _, fun p x => (H.square j).2.2 _,
    (e.surjective.iUnion_comp fun o => range (c o)).trans hunion,
    fun p p' h => hcdisj (e.injective.ne h), fun p => hside _, fun p => hpar _,
    fun p => hraw _, fun p => hcol _⟩

end SkeinStructure.Guts

end
