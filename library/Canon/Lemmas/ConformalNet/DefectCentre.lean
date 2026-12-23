/-
The centres of the algebras of a defect.
-/
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.DefectCovariance
import Canon.Lemmas.ConformalNet.MoveCut
import Canon.Lemmas.ConformalNet.OrientedTensor
import Canon.Lemmas.FurtherNotions.ConformalNets.DefectSummand
import Canon.Lemmas.FurtherNotions.ConformalNets.DirectSumDefect
import Canon.Lemmas.VonNeumann.NontrivialProjection

/-!
# The centre of a defect

Embeddings of bicoloured intervals carry centres into centres, by strong additivity and locality. A
diffeomorphism that is the identity near the ends acts by an inner automorphism, so it fixes the
centre; such diffeomorphisms contract an interval into any neighbourhood of the colour change, where
all embeddings agree. So each central element belongs to one family of central elements, one for
every interval, that all embeddings respect, and a defect whose algebras are not factors is a direct
sum of two others.

## Main results

* `ConformalNet.BicolouredNet.IsDefect.commute_map`: centres go to centres.
* `ConformalNet.BicolouredNet.IsDefect.exists_centralFamily`: central elements come in families.
* `ConformalNet.BicolouredNet.IsDefect.exists_iso_sumDefect`: a decomposition.
-/

open Set VonNeumannAlgebra FurtherNotions.ConformalNets

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BiInterval

variable {I J K : BiInterval}

/-- An embedding lands in every bicoloured subinterval that contains its image. -/
def Emb.corestrict (f : Emb I J) (L : BiInterval) (h : f.toEmb.range ⊆ L.toInterval.carrier) :
    Emb I L :=
  ⟨f.toEmb.corestrict L.toInterval h, f.eq_self_near⟩

/-- A diffeomorphism that is the identity near the ends carries a compact part of the interior into
a neighbourhood of the colour change. -/
theorem Emb.exists_contraction (K : BiInterval) {p q ε : ℝ} (hp : p ∈ Ioo K.lo 0)
    (hq : q ∈ Ioo 0 K.hi) (hε : 0 < ε) :
    ∃ φ : Emb K K, φ.toEmb.range = K.toInterval.carrier ∧
      (∃ δ > (0 : ℝ), ∀ x : K.toInterval.carrier,
        (x : ℝ) < K.lo + δ ∨ K.hi - δ < (x : ℝ) → φ.toFun x = x) ∧
      ∀ x : K.toInterval.carrier, p ≤ x → (x : ℝ) ≤ q → (φ.toFun x : ℝ) ∈ Icc (-ε) ε := by
  obtain ⟨F, hF, hF', hFp, a, ha, hFx⟩ := Interval.Emb.exists_moving_fun (q := max p (-ε)) hp
    ⟨hp.1.trans_le (le_max_left _ _), max_lt hp.2 (neg_lt_zero.2 hε)⟩
  obtain ⟨G, hG, hG', hGq, b, hb, hGx⟩ := Interval.Emb.exists_moving_fun (q := min q ε) hq
    ⟨lt_min hq.1 hε, (min_le_left _ _).trans_lt hq.2⟩
  have hlo := K.lo_neg
  have hhi := K.hi_pos
  have hFm := (strictMono_of_deriv_pos hF').monotone
  have hGm := (strictMono_of_deriv_pos hG').monotone
  have hend : ∀ x, x ≤ K.lo + min a b ∨ K.hi - min a b ≤ x → F (G x) = x := fun x hx => by
    have h₁ := min_le_left a b
    have h₂ := min_le_right a b
    rcases hx with hx | hx
    · rw [hGx x (.inl (by linarith)), hFx x (.inl (by linarith))]
    · rw [hGx x (.inr (by linarith)), hFx x (.inr (by linarith))]
  have hab : 0 < min a b := lt_min ha hb
  have hFlo : F (G K.lo) = K.lo := hend _ (.inl (by linarith))
  have hFhi : F (G K.hi) = K.hi := hend _ (.inr (by linarith))
  have hm : ∀ x ∈ K.toInterval.carrier, F (G x) ∈ K.toInterval.carrier := fun x hx =>
    ⟨hFlo ▸ hFm (hGm hx.1), hFhi ▸ hFm (hGm hx.2)⟩
  refine ⟨⟨Interval.Emb.ofFun (F ∘ G) (hF.comp hG) (fun x _ => ?_) hm, min a b, hab,
    fun x hx => ?_⟩, ?_,
    ⟨min a b, hab, fun x hx => Subtype.ext (hend x (hx.imp le_of_lt le_of_lt))⟩,
    fun x hpx hxq => ?_⟩
  · rw [deriv_comp _ ((hF.differentiable (by simp)) _) ((hG.differentiable (by simp)) _)]
    exact (mul_pos (hF' _) (hG' _)).ne'
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    have h₃ := min_le_left a b
    have h₄ := min_le_right a b
    show F (G x) = x
    rw [hGx x (.inl (by linarith)), hFx x (.inr (by linarith))]
  · refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hm x x.2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc K.lt.le
      (hF.continuous.comp hG.continuous).continuousOn (by
        show y ∈ Icc (F (G K.lo)) (F (G K.hi))
        rwa [hFlo, hFhi])
    exact ⟨⟨x, hx⟩, rfl⟩
  · have h₁ : F (G p) = max p (-ε) := by rw [hGx p (.inl (by linarith [hp.2])), hFp]
    have h₂ : F (G q) = min q ε := by
      rw [hGq]
      exact hFx _ (.inr (by linarith [lt_min hq.1 hε]))
    exact ⟨(le_max_right _ _).trans (h₁ ▸ hFm (hGm hpx)),
      (hFm (hGm hxq)).trans (h₂ ▸ min_le_right _ _)⟩

/-- There is an embedding from every bicoloured interval into every other one. -/
theorem Emb.nonempty (I J : BiInterval) : Nonempty (Emb I J) := by
  let K : BiInterval := ⟨⟨I.lo - 1, I.hi + 1, by linarith [I.lt]⟩, by linarith [I.lo_neg],
    by linarith [I.hi_pos], I.positive⟩
  let j : Emb I K := Emb.incl (sub_le_self _ zero_le_one) (le_add_of_nonneg_right zero_le_one)
  obtain ⟨φ, -, -, h⟩ := Emb.exists_contraction K (p := I.lo) (q := I.hi) (ε := min (-J.lo) J.hi)
    ⟨sub_one_lt _, I.lo_neg⟩ ⟨I.hi_pos, lt_add_one _⟩ (lt_min (neg_pos.2 J.lo_neg) J.hi_pos)
  refine ⟨(φ.comp j).corestrict J ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := h (j.toFun x) x.2.1 x.2.2
  exact ⟨(le_neg.1 (min_le_left _ _)).trans hx.1, hx.2.trans (min_le_right _ _)⟩

end BiInterval

namespace BicolouredNet

variable {A B : Net} {D : BicolouredNet A B} {I J K : BiInterval} {L : Interval}

/-- A central element goes to a central one when the algebra of a white interval that commutes with
the image generates the rest. -/
theorem IsDefect.commute_map_of_white (hD : D.IsDefect) (f : BiInterval.Emb I K)
    (g : BiInterval.WhiteEmb L K) (hc : f.toEmb.range ∪ g.toEmb.range = K.toInterval.carrier)
    (hd : Disjoint (interior f.toEmb.range) (interior g.toEmb.range)) {x : (D.alg I).Elements}
    (hx : ∀ y, Commute x y) (u : (D.alg K).Elements) : Commute (D.map f x) u := by
  refine commute_of_isGeneratedBy (hD.additivity_white f g hc) ?_ u
  rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · refine ⟨congrArg Subtype.val ((D.map_oriented f).commute (hx z)).eq.symm, ?_⟩
    have h := ((D.map_oriented f).commute (hx (star z))).eq.symm
    rw [(D.map_oriented f).map_star] at h
    exact congrArg Subtype.val h
  · refine ⟨congrArg Subtype.val (hD.locality_white f g hd x z).symm, ?_⟩
    have h := (hD.locality_white f g hd x (star z)).symm
    rw [(D.white_oriented g).map_star] at h
    exact congrArg Subtype.val h

/-- The same for a black interval. -/
theorem IsDefect.commute_map_of_black (hD : D.IsDefect) (f : BiInterval.Emb I K)
    (g : BiInterval.BlackEmb L K) (hc : f.toEmb.range ∪ g.toEmb.range = K.toInterval.carrier)
    (hd : Disjoint (interior f.toEmb.range) (interior g.toEmb.range)) {x : (D.alg I).Elements}
    (hx : ∀ y, Commute x y) (u : (D.alg K).Elements) : Commute (D.map f x) u := by
  refine commute_of_isGeneratedBy (hD.additivity_black f g hc) ?_ u
  rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · refine ⟨congrArg Subtype.val ((D.map_oriented f).commute (hx z)).eq.symm, ?_⟩
    have h := ((D.map_oriented f).commute (hx (star z))).eq.symm
    rw [(D.map_oriented f).map_star] at h
    exact congrArg Subtype.val h
  · refine ⟨congrArg Subtype.val (hD.locality_black f g hd x z).symm, ?_⟩
    have h := (hD.locality_black f g hd x (star z)).symm
    rw [(D.black_oriented g).map_star] at h
    exact congrArg Subtype.val h

/-- **Every embedding carries the centre into the centre.** -/
theorem IsDefect.commute_map (hD : D.IsDefect) (f : BiInterval.Emb I K) {x : (D.alg I).Elements}
    (hx : ∀ y, Commute x y) (u : (D.alg K).Elements) : Commute (D.map f x) u := by
  -- make room at both ends
  let K' : BiInterval := ⟨⟨K.lo - 1, K.hi + 1, by linarith [K.lt]⟩, by linarith [K.lo_neg],
    by linarith [K.hi_pos], K.positive⟩
  let j : BiInterval.Emb K K' :=
    BiInterval.Emb.incl (sub_le_self _ zero_le_one) (le_add_of_nonneg_right zero_le_one)
  suffices h : ∀ v, Commute (D.map (j.comp f) x) v by
    refine D.map_injective j ?_
    rw [(D.map_oriented j).map_mul rfl, (D.map_oriented j).map_mul rfl, ← D.map_comp]
    exact h _
  obtain ⟨c, d, hc, hcd, hd, hr⟩ := f.toEmb.range_eq_Icc
  have hc0 : c < 0 := by
    have h := hr.subset ⟨⟨I.lo, I.toInterval.lo_mem⟩, rfl⟩
    exact h.1.trans_lt (f.apply_neg I.lo_neg)
  have hd0 : 0 < d := by
    have h := hr.subset ⟨⟨I.hi, I.toInterval.hi_mem⟩, rfl⟩
    exact (f.apply_pos I.hi_pos).trans_le h.2
  have hc' : K'.lo < c := (sub_one_lt _).trans_le hc
  have hd' : d < K'.hi := hd.trans_lt (lt_add_one _)
  let Q : BiInterval := ⟨⟨c, K'.hi, hcd.trans hd'⟩, hc0, K'.hi_pos, K.positive⟩
  let f' : BiInterval.Emb I Q :=
    (j.comp f).corestrict Q (hr.subset.trans (Icc_subset_Icc_right hd'.le))
  let ι : BiInterval.Emb Q K' := BiInterval.Emb.incl hc'.le (le_refl K'.hi)
  have hι : ι.toEmb.range = Icc c K'.hi :=
    Interval.Emb.range_incl (I := Q.toInterval) (J := K'.toInterval) hc'.le (le_refl K'.hi)
  have hb : (Q.finalBlack hd0 hd').toEmb.range = Icc d K'.hi :=
    Interval.Emb.range_incl (I := Q.toInterval.final hd') (J := Q.toInterval) hcd.le (le_refl Q.hi)
  have hw : (K'.initialWhite hc' hc0).toEmb.range = Icc K'.lo c :=
    Interval.Emb.range_incl (I := K'.toInterval.initial hc') (J := K'.toInterval) (le_refl K'.lo)
      (hc0.le.trans K'.hi_pos.le)
  have hdisj : ∀ a b e : ℝ, Disjoint (interior (Icc a b)) (interior (Icc b e)) := fun a b e => by
    rw [interior_Icc, interior_Icc]
    exact disjoint_left.2 fun t h h' => lt_asymm h.2 h'.1
  have h₁ : ∀ v, Commute (D.map f' x) v := by
    refine hD.commute_map_of_black f' (Q.finalBlack hd0 hd') ?_ ?_ hx
    · rw [hb, show f'.toEmb.range = Icc c d from hr, Icc_union_Icc_eq_Icc hcd.le hd'.le]
      rfl
    · rw [hb, show f'.toEmb.range = Icc c d from hr]
      exact hdisj _ _ _
  rw [show j.comp f = ι.comp f' from rfl]
  intro v
  rw [D.map_comp]
  refine hD.commute_map_of_white ι (K'.initialWhite hc' hc0) ?_ ?_ h₁ v
  · rw [hw, hι, union_comm, Icc_union_Icc_eq_Icc hc'.le (hcd.trans hd').le]
    rfl
  · rw [hw, hι]
    exact (hdisj _ _ _).symm

/-- A central element that comes from the interior comes from every bicoloured subinterval. -/
theorem IsDefect.exists_map_incl_eq (hD : D.IsDefect) (hA : A.SatisfiesAxioms)
    (hB : B.SatisfiesAxioms) {f : BiInterval.Emb I K}
    (h₁ : K.lo < f.toFun ⟨I.lo, I.toInterval.lo_mem⟩)
    (h₂ : f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ < K.hi) {x : (D.alg I).Elements}
    (hx : ∀ y, Commute x y) (S : BiInterval) (hS₁ : K.lo ≤ S.lo) (hS₂ : S.hi ≤ K.hi) :
    ∃ y, D.map (BiInterval.Emb.incl hS₁ hS₂) y = D.map f x := by
  obtain ⟨φ, hφ, hend, h⟩ := BiInterval.Emb.exists_contraction K (ε := min (-S.lo) S.hi)
    ⟨h₁, f.apply_neg I.lo_neg⟩ ⟨f.apply_pos I.hi_pos, h₂⟩
    (lt_min (neg_pos.2 S.lo_neg) S.hi_pos)
  obtain ⟨u, hu, hux⟩ := hD.innerCovariance hA hB hφ hend
  have hr : (φ.comp f).toEmb.range ⊆ S.toInterval.carrier := by
    rintro _ ⟨t, rfl⟩
    have ht := h (f.toFun t)
      (f.strictMono.monotone (show ⟨I.lo, I.toInterval.lo_mem⟩ ≤ t from t.2.1))
      (f.strictMono.monotone (show t ≤ ⟨I.hi, I.toInterval.hi_mem⟩ from t.2.2))
    exact ⟨(le_neg.1 (min_le_left _ _)).trans ht.1, ht.2.trans (min_le_right _ _)⟩
  refine ⟨D.map ((φ.comp f).corestrict S hr) x, ?_⟩
  rw [← D.map_comp]
  show D.map (φ.comp f) x = _
  rw [D.map_comp, hux, ← (hD.commute_map f hx u).eq, mul_assoc, Unitary.mul_star_self_of_mem hu,
    mul_one]

/-- **Central elements come in families**: each belongs to a family of central elements, one for
every bicoloured interval, that all embeddings respect. -/
theorem IsDefect.exists_centralFamily (hD : D.IsDefect) (hA : A.SatisfiesAxioms)
    (hB : B.SatisfiesAxioms) {x : (D.alg I).Elements} (hx : ∀ y, Commute x y) :
    ∃ w : ∀ J, (D.alg J).Elements, w I = x ∧
      ∀ {J K : BiInterval} (f : BiInterval.Emb J K), D.map f (w J) = w K := by
  let K : BiInterval := ⟨⟨I.lo - 1, I.hi + 1, by linarith [I.lt]⟩, by linarith [I.lo_neg],
    by linarith [I.hi_pos], I.positive⟩
  let j : BiInterval.Emb I K :=
    BiInterval.Emb.incl (sub_le_self _ zero_le_one) (le_add_of_nonneg_right zero_le_one)
  have hS := hD.exists_map_incl_eq hA hB (f := j) (sub_one_lt _) (lt_add_one _) hx
  let S : BiInterval → BiInterval := fun J => ⟨⟨max J.lo K.lo, min J.hi K.hi,
    (max_lt J.lo_neg K.lo_neg).trans (lt_min J.hi_pos K.hi_pos)⟩, max_lt J.lo_neg K.lo_neg,
    lt_min J.hi_pos K.hi_pos, true⟩
  choose y hy using fun J => hS (S J) (le_max_right _ _) (min_le_right _ _)
  let w : ∀ J, (D.alg J).Elements := fun J =>
    D.map (BiInterval.Emb.incl (I := S J) (le_max_left _ _) (min_le_left _ _)) (y J)
  -- the value may be read on every small interval
  have key : ∀ (T J : BiInterval) (h₁ : J.lo ≤ T.lo) (h₂ : T.hi ≤ J.hi) (h₃ : K.lo ≤ T.lo)
      (h₄ : T.hi ≤ K.hi) (v : (D.alg T).Elements),
      D.map (BiInterval.Emb.incl h₃ h₄) v = D.map j x →
        D.map (BiInterval.Emb.incl h₁ h₂) v = w J := by
    intro T J h₁ h₂ h₃ h₄ v hv
    let ι : BiInterval.Emb T (S J) := BiInterval.Emb.incl (max_le h₁ h₃) (le_min h₂ h₄)
    have h : D.map ι v = y J := by
      refine D.map_injective (BiInterval.Emb.incl (I := S J) (J := K) (le_max_right _ _)
        (min_le_right _ _)) ?_
      rw [hy, ← hv, ← D.map_comp]
      rfl
    show _ = D.map _ (y J)
    rw [← h, ← D.map_comp]
    rfl
  refine ⟨w, D.map_injective j ?_, fun {J J'} f => ?_⟩
  · show D.map j (D.map _ (y I)) = _
    rw [← D.map_comp]
    exact hy I
  · obtain ⟨ε, hε, hf⟩ := f.eq_self_near
    let T : BiInterval := ⟨⟨max (-(ε / 2)) (max (S J).lo (S J').lo),
      min (ε / 2) (min (S J).hi (S J').hi), (max_lt (by linarith) (max_lt (S J).lo_neg
        (S J').lo_neg)).trans (lt_min (by linarith) (lt_min (S J).hi_pos (S J').hi_pos))⟩,
      max_lt (by linarith) (max_lt (S J).lo_neg (S J').lo_neg),
      lt_min (by linarith) (lt_min (S J).hi_pos (S J').hi_pos), true⟩
    have hlo : ∀ a, a ≤ (S J).lo ∨ a ≤ (S J').lo → a ≤ T.lo := fun a h =>
      (h.elim (fun h => h.trans (le_max_left _ _)) fun h => h.trans (le_max_right _ _)).trans
        (le_max_right _ _)
    have hhi : ∀ a, (S J).hi ≤ a ∨ (S J').hi ≤ a → T.hi ≤ a := fun a h =>
      (min_le_right _ _).trans
        (h.elim (fun h => (min_le_left _ _).trans h) fun h => (min_le_right _ _).trans h)
    obtain ⟨v, hv⟩ := hS T (hlo _ (.inl (le_max_right _ _))) (hhi _ (.inl (min_le_right _ _)))
    rw [← key T J (hlo _ (.inl (le_max_left _ _))) (hhi _ (.inl (min_le_left _ _))) _ _ v hv,
      ← key T J' (hlo _ (.inr (le_max_left _ _))) (hhi _ (.inr (min_le_left _ _))) _ _ v hv,
      ← D.map_comp]
    refine congrArg (fun g => D.map g v) (BiInterval.Emb.ext (funext fun t => Subtype.ext ?_))
    refine hf _ (abs_lt.2 ⟨?_, ?_⟩)
    · have h := (le_max_left _ _).trans t.2.1
      show -ε < (t : ℝ)
      linarith
    · have h := t.2.2.trans (min_le_left _ _)
      show (t : ℝ) < ε
      linarith

/-- A central projection belongs to a compatible family of central projections. -/
theorem IsDefect.exists_defectProjections (hD : D.IsDefect) (hA : A.SatisfiesAxioms)
    (hB : B.SatisfiesAxioms) {p : (D.alg I).Elements} (hp : IsStarProjection p)
    (hc : ∀ y, Commute p y) : ∃ P : DefectProjections D, P.proj I = p := by
  obtain ⟨w, rfl, hw⟩ := hD.exists_centralFamily hA hB hc
  refine ⟨⟨w, fun J y => ?_, fun J => ?_, hw⟩, rfl⟩
  · obtain ⟨f⟩ := BiInterval.Emb.nonempty I J
    exact hw f ▸ hD.commute_map f hc y
  · obtain ⟨f⟩ := BiInterval.Emb.nonempty I J
    rw [← hw f]
    refine ⟨?_, ?_⟩
    · show _ = _
      by_cases hf : f.IsPreserving
      · rw [← (D.map_oriented f).map_mul hf, hp.isIdempotentElem.eq]
      · rw [← (D.map_oriented f).map_mul_rev hf, hp.isIdempotentElem.eq]
    · rw [IsSelfAdjoint, ← (D.map_oriented f).map_star, hp.isSelfAdjoint.star_eq]

end BicolouredNet

end ConformalNet

namespace FurtherNotions.ConformalNets.DefectProjections

open ConformalNet

variable {A B : Net} {D : BicolouredNet A B} (P : DefectProjections D) (I : BiInterval)

/-- The complementary family. -/
def compl : DefectProjections D where
  proj I := 1 - P.proj I
  commute I x := (Commute.one_left x).sub_left (P.commute I x)
  isStarProjection I := (P.isStarProjection I).one_sub
  map_proj f := by rw [map_sub, (D.map_oriented f).map_one, P.map_proj]

/-- The complementary family adds up with the given one to the identities. -/
theorem proj_add_compl_proj : P.proj I + P.compl.proj I = 1 :=
  add_sub_cancel _ _

variable {I} in
/-- Elements of the two summands come from one element. -/
theorem projection_add_extend (y : (P.summandAlg I).Elements)
    (z : (P.compl.summandAlg I).Elements) :
    P.projection I (P.extend I y + P.compl.extend I z) = y ∧
      P.compl.projection I (P.extend I y + P.compl.extend I z) = z := by
  obtain ⟨w, rfl⟩ := P.compl.projection_surjective I z
  obtain ⟨x, rfl⟩ := P.projection_surjective I y
  have h := P.compl.projection_proj I
  rw [show P.compl.proj I = 1 - P.proj I from rfl, map_sub, map_one, sub_eq_self] at h
  rw [extend_projection, extend_projection, show P.compl.proj I = 1 - P.proj I from rfl]
  simp only [map_add, map_mul, map_sub, map_one, projection_proj, h, sub_self, sub_zero, mul_zero,
    mul_one, add_zero, zero_add, and_self]

/-- The projection to the summand is a homomorphism. -/
theorem isOrientedHom_projection :
    IsOrientedHom True (P.projection I).toAlgHom.toLinearMap where
  map_one := map_one (P.projection I)
  map_star := map_star (P.projection I)
  map_mul _ := map_mul (P.projection I)
  map_mul_rev h := absurd trivial h
  normal := P.isNormalMap_projection I

/-- The two projections, as a homomorphism to the direct sum of the summands. -/
def toSum : NormalStarAlgHom (D.alg I).alg ((sumDefect P.summand P.compl.summand).alg I).alg :=
  (isOrientedHom_pairMap (P.isOrientedHom_projection I)
    (P.compl.isOrientedHom_projection I)).toNormalStarAlgHom trivial

variable {I}

/-- The first component. -/
theorem toFirst_toSum (x : (D.alg I).Elements) :
    toFirst P.summand P.compl.summand I (P.toSum I x) = P.projection I x :=
  first_pairMap _ _ x

/-- The second component. -/
theorem toSecond_toSum (x : (D.alg I).Elements) :
    toSecond P.summand P.compl.summand I (P.toSum I x) = P.compl.projection I x :=
  second_pairMap _ _ x

/-- **A compatible family of central projections decomposes a defect** into the summands at it and
at the complementary family. -/
def isoSum : D.Iso (sumDefect P.summand P.compl.summand) where
  hom := P.toSum
  bijective I := by
    refine ⟨fun x y h => ?_, fun z => ⟨P.extend I (toFirst _ _ I z) +
      P.compl.extend I (toSecond _ _ I z), ext_sumDefect
        ((P.toFirst_toSum _).trans (P.projection_add_extend _ _).1)
        ((P.toSecond_toSum _).trans (P.projection_add_extend _ _).2)⟩⟩
    have h₁ := congrArg (P.extend I) ((P.toFirst_toSum x).symm.trans
      ((congrArg (toFirst _ _ I) h).trans (P.toFirst_toSum y)))
    have h₂ := congrArg (P.compl.extend I) ((P.toSecond_toSum x).symm.trans
      ((congrArg (toSecond _ _ I) h).trans (P.toSecond_toSum y)))
    rw [extend_projection, extend_projection] at h₁ h₂
    rw [← mul_one x, ← mul_one y, ← P.proj_add_compl_proj I, mul_add, mul_add, h₁, h₂]
  natural {I J} f x := ext_sumDefect
    (by rw [toFirst_toSum, toFirst_map, toFirst_toSum, projection_map])
    (by rw [toSecond_toSum, toSecond_map, toSecond_toSum, projection_map])
  natural_white g x := ext_sumDefect
    (by rw [toFirst_toSum, toFirst_white, projection_white])
    (by rw [toSecond_toSum, toSecond_white, projection_white])
  natural_black g x := ext_sumDefect
    (by rw [toFirst_toSum, toFirst_black, projection_black])
    (by rw [toSecond_toSum, toSecond_black, projection_black])

end FurtherNotions.ConformalNets.DefectProjections

namespace ConformalNet.BicolouredNet

open FurtherNotions.ConformalNets

variable {A B : Net} {D : BicolouredNet A B} {I J : BiInterval}

/-- The algebras of a functor on bicoloured intervals are all zero or all nonzero. -/
theorem subsingleton_elements (D : BicolouredNet A B) (h : Subsingleton (D.alg I).Elements)
    (J : BiInterval) : Subsingleton (D.alg J).Elements := by
  obtain ⟨f⟩ := BiInterval.Emb.nonempty J I
  exact (D.map_injective f).subsingleton

/-- **A defect whose algebras are not factors is a direct sum of two nonzero defects.** -/
theorem IsDefect.exists_iso_sumDefect (hD : D.IsDefect) (hA : A.SatisfiesAxioms)
    (hB : B.SatisfiesAxioms) (h : ¬ (D.alg I).alg.IsFactor) :
    ∃ E F : BicolouredNet A B, (E.IsDefect ∧ F.IsDefect) ∧ Nonempty (D.Iso (sumDefect E F)) ∧
      Nontrivial (E.alg I).Elements ∧ Nontrivial (F.alg I).Elements := by
  rw [isFactor_iff_isFactorB, VonNeumannAlgebra.IsFactorB] at h
  push Not at h
  obtain ⟨z, hz, hz', hne⟩ := h
  obtain ⟨e, he, hep, he0, he1⟩ := exists_isStarProjection_ne_zero_ne_one
    (centreAlgebra (D.alg I).alg) ((mem_centreAlgebra _).2 ⟨hz, hz'⟩) hne
  obtain ⟨heM, heM'⟩ := (mem_centreAlgebra _).1 he
  let p : (D.alg I).Elements := ⟨e, heM⟩
  obtain ⟨P, hP⟩ := hD.exists_defectProjections hA hB (p := p)
    ⟨Subtype.ext hep.isIdempotentElem.eq, Subtype.ext hep.isSelfAdjoint.star_eq⟩
    fun y => Subtype.ext (mem_commutant_iff.1 heM' _ y.2).symm
  have key : ∀ Q : DefectProjections D, Q.proj I ≠ 0 → Nontrivial (Q.summand.alg I).Elements :=
    fun Q hQ => by
      by_contra hn
      have : Subsingleton (Q.summandAlg I).Elements := not_nontrivial_iff_subsingleton.1 hn
      have h := congrArg (Q.extend I) (Subsingleton.elim (Q.projection I (Q.proj I)) 0)
      rw [Q.extend_projection, (Q.isStarProjection I).isIdempotentElem.eq, map_zero] at h
      exact hQ h
  refine ⟨P.summand, P.compl.summand, ⟨P.isDefect_summand hA hB hD,
    P.compl.isDefect_summand hA hB hD⟩, ⟨P.isoSum⟩, key P fun h => he0 ?_,
    key P.compl fun h => he1 ?_⟩
  · exact congrArg Subtype.val (hP.symm.trans h)
  · exact congrArg Subtype.val (hP.symm.trans (sub_eq_zero.1 h).symm)

end ConformalNet.BicolouredNet
