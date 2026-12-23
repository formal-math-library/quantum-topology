/-
A sector is an action of all subintervals of the bicoloured circle.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.CircleArc
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Sectors as actions of the subintervals of the circle

The circle is `ℝ / 4ℤ` with the defect points `0` and `2`, white from `-2` to `0` and black from `0`
to `2`.  A sector between two defects is the same as an action of the algebras of all its
subintervals that contain at most one defect point and none as an end, such that the action of a
subinterval is the restriction of that of any larger one and subintervals with disjoint interiors
have commuting actions.

## Main definitions

* `ConformalNet.CircleInterval`: these subintervals.
* `ConformalNet.CircleInterval.alg`: their algebras.
* `ConformalNet.CircleInterval.IsInclusion`: the maps of the inclusions.

## Main results

* `ConformalNet.CircleInterval.exists_points_eq`: every such subinterval is one of them.
* `ConformalNet.CircleInterval.existsUnique_isInclusion`: the map of an inclusion.
* `ConformalNet.CircleInterval.exists_sector_iff`: sectors between bicoloured nets.
* `ConformalNet.CircleInterval.exists_defectSector_iff`: sectors between defects of finite nets.
-/

open VonNeumannAlgebra FurtherNotions.CircleArc

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- A subinterval of the bicoloured circle `ℝ / 4ℤ` that contains at most one of the defect points
`0` and `2`, and none as an end, in the coordinate of its colours. -/
inductive CircleInterval
  /-- An interval of the white half. -/
  | white (J : Interval) (h : J.IsWhite)
  /-- An interval of the black half. -/
  | black (J : Interval) (h : J.IsBlack)
  /-- An interval around the upper defect point. -/
  | upper (I : BiInterval) (h : I.IsUpper)
  /-- An interval around the lower defect point. -/
  | lower (I : BiInterval) (h : I.IsLower)

namespace CircleInterval

/-- The first end, as a number. -/
def lo : CircleInterval → ℝ
  | white J _ => J.lo
  | black J _ => J.lo
  | upper I _ => I.lo
  | lower I _ => 2 - I.hi

/-- The last end, as a number. -/
def hi : CircleInterval → ℝ
  | white J _ => J.hi
  | black J _ => J.hi
  | upper I _ => I.hi
  | lower I _ => 2 - I.lo

/-- The points of the circle in a subinterval. -/
def points (P : CircleInterval) : Set (AddCircle (4 : ℝ)) := (↑) '' Set.Icc P.lo P.hi

/-- The two defect points of the circle. -/
def defectPoints : Set (AddCircle (4 : ℝ)) := (↑) '' ({0, 2} : Set ℝ)

variable {A B : Net}

/-- The algebra of a subinterval: that of the first net for a white one, of the second for a black
one, and that of the defect around whose point it lies for the others. -/
def alg (D E : BicolouredNet A B) : CircleInterval → VonNeumannAlgCat.{0}
  | white J _ => A.alg J
  | black J _ => B.alg J
  | upper I _ => D.alg I
  | lower I _ => E.alg I

variable {D E : BicolouredNet A B}

/-- The map of algebras given by the embedding of one subinterval in another under which every point
of the circle goes to itself. -/
def IsInclusion : (P Q : CircleInterval) → ((P.alg D E).Elements → (Q.alg D E).Elements) → Prop
  | white J _, white K _, φ => ∃ f : Interval.Emb J K,
      (∀ x, ((f x : ℝ) : AddCircle (4 : ℝ)) = (x : ℝ)) ∧ φ = A.map f
  | white J _, upper I _, φ => ∃ f : BiInterval.WhiteEmb J I,
      (∀ x, ((f.toFun x : ℝ) : AddCircle (4 : ℝ)) = (x : ℝ)) ∧ φ = D.white f
  | white J _, lower I _, φ => ∃ f : BiInterval.WhiteEmb J I,
      (∀ x, ((2 - f.toFun x : ℝ) : AddCircle (4 : ℝ)) = (x : ℝ)) ∧ φ = E.white f
  | black J _, black K _, φ => ∃ f : Interval.Emb J K,
      (∀ x, ((f x : ℝ) : AddCircle (4 : ℝ)) = (x : ℝ)) ∧ φ = B.map f
  | black J _, upper I _, φ => ∃ f : BiInterval.BlackEmb J I,
      (∀ x, ((f.toFun x : ℝ) : AddCircle (4 : ℝ)) = (x : ℝ)) ∧ φ = D.black f
  | black J _, lower I _, φ => ∃ f : BiInterval.BlackEmb J I,
      (∀ x, ((2 - f.toFun x : ℝ) : AddCircle (4 : ℝ)) = (x : ℝ)) ∧ φ = E.black f
  | upper I _, upper K _, φ => ∃ f : BiInterval.Emb I K,
      (∀ x, ((f.toFun x : ℝ) : AddCircle (4 : ℝ)) = (x : ℝ)) ∧ φ = D.map f
  | lower I _, lower K _, φ => ∃ f : BiInterval.Emb I K,
      (∀ x, ((2 - f.toFun x : ℝ) : AddCircle (4 : ℝ)) = (2 - x : ℝ)) ∧ φ = E.map f
  | _, _, _ => False

/-- Of two numbers with one place on the circle, the first is the second and `k` turns if it is
less than one turn away from there. -/
theorem eq_add_of_coe_eq {x y : ℝ} (k : ℤ) (h : (x : AddCircle (4 : ℝ)) = y)
    (h₁ : y + k * 4 < x + 4) (h₂ : x < y + k * 4 + 4) : x = y + k * 4 := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul] at hn
  have h₃ : (n : ℝ) < k + 1 := by linarith
  have h₄ : (k : ℝ) < n + 1 := by linarith
  have h₅ : n < k + 1 := by exact_mod_cast h₃
  have h₆ : k < n + 1 := by exact_mod_cast h₄
  obtain rfl : n = k := by omega
  linarith

/-- Two numbers less than a turn apart with one place on the circle are equal. -/
theorem eq_of_coe_eq {x y : ℝ} (h : (x : AddCircle (4 : ℝ)) = y) (h₁ : y < x + 4)
    (h₂ : x < y + 4) : x = y := by
  simpa using eq_add_of_coe_eq 0 h (by simpa using h₁) (by simpa using h₂)

/-- Closed arcs have disjoint interiors when the open arcs are disjoint. -/
theorem disjoint_interior_iff {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Disjoint (interior (((↑) : ℝ → AddCircle (4 : ℝ)) '' Set.Icc a b))
      (interior (((↑) : ℝ → AddCircle (4 : ℝ)) '' Set.Icc c d)) ↔
        Disjoint (arc a b) (arc c d) := by
  have ho : ∀ a b, IsOpen (arc a b) := fun a b => QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hc : ∀ {a b : ℝ}, a < b →
      ((↑) : ℝ → AddCircle (4 : ℝ)) '' Set.Icc a b ⊆ closure (arc a b) := fun {a b} h => by
    rw [← closure_Ioo h.ne]
    exact image_closure_subset_closure_image continuous_quotient_mk'
  have hi : ∀ a b, arc a b ⊆ interior (((↑) : ℝ → AddCircle (4 : ℝ)) '' Set.Icc a b) :=
    fun a b => interior_maximal (Set.image_mono Set.Ioo_subset_Icc_self) (ho a b)
  refine ⟨fun h => h.mono (hi a b) (hi c d), fun h => ?_⟩
  have h₁ := (h.closure_right (ho a b)).mono_right (interior_subset.trans (hc hcd))
  exact (h₁.closure_left isOpen_interior).mono_left (interior_subset.trans (hc hab))

theorem lo_lt_hi : ∀ P : CircleInterval, P.lo < P.hi
  | white J _ | black J _ => J.lt
  | upper I _ => I.lt
  | lower I _ => sub_lt_sub_left I.lt 2

theorem lo_mem_Ioo : ∀ P : CircleInterval, P.lo ∈ Set.Ioo (-2 : ℝ) 2
  | white J h => ⟨h.1, by simp only [lo]; linarith [J.lt, h.2]⟩
  | black J h => ⟨by simp only [lo]; linarith [h.1], J.lt.trans h.2⟩
  | upper I h => ⟨h.2.1, I.lo_neg.trans two_pos⟩
  | lower I h => ⟨by simp only [lo]; linarith [h.2.2], by simp only [lo]; linarith [I.hi_pos]⟩

/-- Two subintervals of the circle have disjoint interiors exactly if each one ends before the other
begins. -/
theorem disjoint_interior_points_iff {P Q : CircleInterval} :
    Disjoint (interior P.points) (interior Q.points) ↔
      P.hi ≤ Q.lo ∧ Q.hi ≤ P.lo + 4 ∨ Q.hi ≤ P.lo ∧ P.hi ≤ Q.lo + 4 := by
  have hP := P.lo_mem_Ioo
  have hQ := Q.lo_mem_Ioo
  have h₁ := P.lo_lt_hi
  have h₂ := Q.lo_lt_hi
  refine (disjoint_interior_iff h₁ h₂).trans ?_
  by_cases h : P.lo < Q.hi
  · rw [disjoint_iff h₁ h₂ h (by linarith [hP.1, hQ.2])]
    exact (or_iff_left fun h' => h'.1.not_gt h).symm
  · rw [disjoint_comm, disjoint_iff h₂ h₁ (by linarith) (by linarith [hP.2, hQ.1])]
    exact (or_iff_right fun h' => h (by linarith [h'.1])).symm

/-- Every subinterval of the circle that contains at most one defect point, and none as an end, is
one of these. -/
theorem exists_points_eq {a b : ℝ} (h : a < b) (ha : (a : AddCircle (4 : ℝ)) ∉ defectPoints)
    (hb : (b : AddCircle (4 : ℝ)) ∉ defectPoints)
    (hab : ¬ defectPoints ⊆ ((↑) : ℝ → AddCircle (4 : ℝ)) '' Set.Icc a b) :
    ∃ P : CircleInterval, P.points = (↑) '' Set.Icc a b := by
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico (four_pos (α := ℝ)) a (-2)
  have hc : ∀ x : ℝ, ((x - n • 4 : ℝ) : AddCircle (4 : ℝ)) = x := fun x => by
    rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
  have hi : ((↑) : ℝ → AddCircle (4 : ℝ)) '' Set.Icc (a - n • 4) (b - n • 4) =
      (↑) '' Set.Icc a b := by
    rw [← Set.image_sub_const_Icc, Set.image_image]
    exact Set.image_congr fun x _ => hc x
  rw [← hi] at hab ⊢
  rw [← hc] at ha hb
  have hlt := sub_lt_sub_right h (n • 4)
  generalize a - n • 4 = a at *
  generalize b - n • 4 = b at *
  norm_num at hn
  have h0 : ∀ {x : ℝ}, (x : AddCircle (4 : ℝ)) ∉ defectPoints → x ≠ 0 ∧ x ≠ 2 := fun {x} h =>
    ⟨fun e => h ⟨x, .inl e, rfl⟩, fun e => h ⟨x, .inr e, rfl⟩⟩
  have h2 : a ≠ -2 := fun e => ha ⟨2, .inr rfl, by
    rw [e, ← AddCircle.coe_add_period 4 (-2 : ℝ)]
    norm_num⟩
  have hsub : ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → (x : AddCircle (4 : ℝ)) = (0 : ℝ) →
      (y : AddCircle (4 : ℝ)) = (2 : ℝ) → False := fun {x y} hx hy h h' => hab (by
    rintro _ ⟨_, rfl | rfl, rfl⟩
    exacts [⟨x, hx, h⟩, ⟨y, hy, h'⟩])
  rcases (h0 ha).1.lt_or_gt with h₁ | h₁
  · rcases (h0 hb).1.lt_or_gt with h₃ | h₃
    · exact ⟨white ⟨a, b, hlt⟩ ⟨hn.1.lt_of_ne h2.symm, h₃⟩, rfl⟩
    · exact ⟨upper ⟨⟨a, b, hlt⟩, h₁, h₃, true⟩ ⟨rfl, hn.1.lt_of_ne h2.symm, not_le.1 fun h =>
        hsub ⟨h₁.le, h₃.le⟩ ⟨by linarith, h⟩ rfl rfl⟩, rfl⟩
  · rcases (h0 hb).2.lt_or_gt with h₃ | h₃
    · exact ⟨black ⟨a, b, hlt⟩ ⟨h₁, h₃⟩, rfl⟩
    · have h₄ : b < 4 := not_le.1 fun h => hsub (x := 4) ⟨by linarith, h⟩ ⟨hn.2.le, h₃.le⟩
        (AddCircle.coe_period (4 : ℝ)) rfl
      refine ⟨lower ⟨⟨2 - b, 2 - a, by linarith⟩, by simpa using h₃, by simpa using hn.2, false⟩
        ⟨rfl, by simp only; linarith, by simpa using h₁⟩, ?_⟩
      simp only [points, lo, CircleInterval.hi, sub_sub_cancel]

/-- An embedding of intervals that fixes the coordinate is an inclusion. -/
theorem exists_eq_incl {J K : Interval} (f : Interval.Emb J K) (h : ∀ x, (f x : ℝ) = x) :
    ∃ h₁ h₂, f = Interval.Emb.incl h₁ h₂ :=
  ⟨(f ⟨J.lo, J.lo_mem⟩).2.1.trans_eq (h _), (h ⟨J.hi, J.hi_mem⟩).symm.trans_le (f _).2.2,
    Interval.Emb.ext (funext fun x => Subtype.ext (h x))⟩

/-- There is at most one map of an inclusion. -/
theorem IsInclusion.unique : ∀ {P Q : CircleInterval}
    {φ ψ : (P.alg D E).Elements → (Q.alg D E).Elements}, IsInclusion P Q φ → IsInclusion P Q ψ →
      φ = ψ
  | white J hJ, white K hK, _, _, ⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩ => by
    rw [show f = g from Interval.Emb.ext (funext fun x => Subtype.ext (eq_of_coe_eq
      ((hf x).trans (hg x).symm) (by linarith [(f x).2.1, (g x).2.2, hK.1, hK.2])
      (by linarith [(g x).2.1, (f x).2.2, hK.1, hK.2])))]
  | black J hJ, black K hK, _, _, ⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩ => by
    rw [show f = g from Interval.Emb.ext (funext fun x => Subtype.ext (eq_of_coe_eq
      ((hf x).trans (hg x).symm) (by linarith [(f x).2.1, (g x).2.2, hK.1, hK.2])
      (by linarith [(g x).2.1, (f x).2.2, hK.1, hK.2])))]
  | upper I hI, upper K hK, _, _, ⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩ => by
    rw [show f = g from BiInterval.Emb.ext (funext fun x => Subtype.ext (eq_of_coe_eq
      ((hf x).trans (hg x).symm) (by linarith [(f.toFun x).2.1, (g.toFun x).2.2, hK.2.1, hK.2.2])
      (by linarith [(g.toFun x).2.1, (f.toFun x).2.2, hK.2.1, hK.2.2])))]
  | lower I hI, lower K hK, _, _, ⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩ => by
    rw [show f = g from BiInterval.Emb.ext (funext fun x => Subtype.ext (sub_right_injective
      (eq_of_coe_eq ((hf x).trans (hg x).symm)
        (by linarith [(f.toFun x).2.2, (g.toFun x).2.1, hK.2.1, hK.2.2])
        (by linarith [(g.toFun x).2.2, (f.toFun x).2.1, hK.2.1, hK.2.2]))))]
  | white J hJ, upper I hI, _, _, ⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩ => by
    rw [show f = g from BiInterval.WhiteEmb.ext (funext fun x => Subtype.ext (eq_of_coe_eq
      ((hf x).trans (hg x).symm) (by linarith [(f.toFun x).2.1, (g.toFun x).2.2, hI.2.1, hI.2.2])
      (by linarith [(g.toFun x).2.1, (f.toFun x).2.2, hI.2.1, hI.2.2])))]
  | black J hJ, upper I hI, _, _, ⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩ => by
    rw [show f = g from BiInterval.BlackEmb.ext (funext fun x => Subtype.ext (eq_of_coe_eq
      ((hf x).trans (hg x).symm) (by linarith [(f.toFun x).2.1, (g.toFun x).2.2, hI.2.1, hI.2.2])
      (by linarith [(g.toFun x).2.1, (f.toFun x).2.2, hI.2.1, hI.2.2])))]
  | white J hJ, lower I hI, _, _, ⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩ => by
    rw [show f = g from BiInterval.WhiteEmb.ext (funext fun x => Subtype.ext (sub_right_injective
      (eq_of_coe_eq ((hf x).trans (hg x).symm)
        (by linarith [(f.toFun x).2.2, (g.toFun x).2.1, hI.2.1, hI.2.2])
        (by linarith [(g.toFun x).2.2, (f.toFun x).2.1, hI.2.1, hI.2.2]))))]
  | black J hJ, lower I hI, _, _, ⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩ => by
    rw [show f = g from BiInterval.BlackEmb.ext (funext fun x => Subtype.ext (sub_right_injective
      (eq_of_coe_eq ((hf x).trans (hg x).symm)
        (by linarith [(f.toFun x).2.2, (g.toFun x).2.1, hI.2.1, hI.2.2])
        (by linarith [(g.toFun x).2.2, (f.toFun x).2.1, hI.2.1, hI.2.2]))))]

/-- **Every subinterval of a subinterval has exactly one map of its inclusion.** -/
theorem existsUnique_isInclusion (D E : BicolouredNet A B) {P Q : CircleInterval}
    (h : P.points ⊆ Q.points) :
    ∃! φ : (P.alg D E).Elements → (Q.alg D E).Elements, IsInclusion P Q φ := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ => IsInclusion.unique
  have hm : ∀ x ∈ Set.Icc P.lo P.hi, ∃ s ∈ Set.Icc Q.lo Q.hi,
      ((s : ℝ) : AddCircle (4 : ℝ)) = x := fun x hx => h ⟨x, hx, rfl⟩
  obtain ⟨s, hs, es⟩ := hm _ ⟨le_rfl, P.lo_lt_hi.le⟩
  obtain ⟨t, ht, et⟩ := hm _ ⟨P.lo_lt_hi.le, le_rfl⟩
  rcases P with ⟨J, hJ⟩ | ⟨J, hJ⟩ | ⟨I, hI⟩ | ⟨I, hI⟩ <;>
    rcases Q with ⟨K, hK⟩ | ⟨K, hK⟩ | ⟨K, hK⟩ | ⟨K, hK⟩ <;> simp only [lo, hi] at hm hs ht es et
  · have e₁ := eq_of_coe_eq es (by linarith [hJ.2, J.lt, hs.1, hK.1])
      (by linarith [hJ.1, hs.2, hK.2])
    have e₂ := eq_of_coe_eq et (by linarith [hJ.2, ht.1, hK.1])
      (by linarith [hJ.1, J.lt, ht.2, hK.2])
    exact ⟨_, Interval.Emb.incl (e₁ ▸ hs.1) (e₂ ▸ ht.2), fun _ => rfl, rfl⟩
  · have := eq_of_coe_eq es (by linarith [hJ.2, J.lt, hs.1, hK.1]) (by linarith [hJ.1, hs.2, hK.2])
    linarith [hJ.2, J.lt, hs.1, hK.1]
  · have e₁ := eq_of_coe_eq es (by linarith [hJ.2, J.lt, hs.1, hK.2.1])
      (by linarith [hJ.1, hs.2, hK.2.2])
    exact ⟨_, BiInterval.WhiteEmb.incl (e₁ ▸ hs.1) hJ.2, fun _ => rfl, rfl⟩
  · have e₂ := eq_add_of_coe_eq 1 et (by norm_num; linarith [hJ.2, ht.1, hK.2.2])
      (by norm_num; linarith [hJ.1, J.lt, ht.2, hK.2.1])
    norm_num at e₂
    refine ⟨_, BiInterval.WhiteEmb.below hJ.1 (by linarith [ht.2]), fun x => ?_, rfl⟩
    change ((2 - (-2 - x) : ℝ) : AddCircle (4 : ℝ)) = (x : ℝ)
    rw [← AddCircle.coe_add_period 4 (x : ℝ)]
    ring_nf
  · have := eq_of_coe_eq es (by linarith [hJ.2, J.lt, hs.1, hK.1]) (by linarith [hJ.1, hs.2, hK.2])
    linarith [hJ.1, hs.2, hK.2]
  · have e₁ := eq_of_coe_eq es (by linarith [hJ.2, J.lt, hs.1, hK.1])
      (by linarith [hJ.1, hs.2, hK.2])
    have e₂ := eq_of_coe_eq et (by linarith [hJ.2, ht.1, hK.1])
      (by linarith [hJ.1, J.lt, ht.2, hK.2])
    exact ⟨_, Interval.Emb.incl (e₁ ▸ hs.1) (e₂ ▸ ht.2), fun _ => rfl, rfl⟩
  · have e₂ := eq_of_coe_eq et (by linarith [hJ.2, ht.1, hK.2.1])
      (by linarith [hJ.1, J.lt, ht.2, hK.2.2])
    exact ⟨_, BiInterval.BlackEmb.incl hJ.1 (e₂ ▸ ht.2), fun _ => rfl, rfl⟩
  · have e₁ := eq_of_coe_eq es (by linarith [hJ.2, J.lt, hs.1, hK.2.2])
      (by linarith [hJ.1, hs.2, hK.2.1])
    exact ⟨_, BiInterval.BlackEmb.below hJ.2 (by linarith [hs.1]), fun x =>
      congrArg _ (sub_sub_cancel 2 (x : ℝ)), rfl⟩
  · obtain ⟨r, hr, er⟩ := hm 0 ⟨I.lo_neg.le, I.hi_pos.le⟩
    linarith [eq_of_coe_eq er (by linarith [hr.1, hK.1]) (by linarith [hr.2, hK.2]), hr.2, hK.2]
  · obtain ⟨r, hr, er⟩ := hm 0 ⟨I.lo_neg.le, I.hi_pos.le⟩
    linarith [eq_of_coe_eq er (by linarith [hr.1, hK.1]) (by linarith [hr.2, hK.2]), hr.1, hK.1]
  · have e₁ := eq_of_coe_eq es (by linarith [I.lo_neg, hs.1, hK.2.1])
      (by linarith [hI.2.1, hs.2, hK.2.2])
    have e₂ := eq_of_coe_eq et (by linarith [hI.2.2, ht.1, hK.2.1])
      (by linarith [I.hi_pos, ht.2, hK.2.2])
    exact ⟨_, BiInterval.Emb.incl (e₁ ▸ hs.1) (e₂ ▸ ht.2), fun _ => rfl, rfl⟩
  · obtain ⟨r, hr, er⟩ := hm 0 ⟨I.lo_neg.le, I.hi_pos.le⟩
    linarith [eq_of_coe_eq er (by linarith [hr.1, hK.2.2]) (by linarith [hr.2, hK.2.1]), hr.1,
      hK.2.2]
  · obtain ⟨r, hr, er⟩ := hm 2 ⟨by linarith [I.hi_pos], by linarith [I.lo_neg]⟩
    linarith [eq_of_coe_eq er (by linarith [hr.1, hK.1]) (by linarith [hr.2, hK.2]), hr.2, hK.2]
  · obtain ⟨r, hr, er⟩ := hm 2 ⟨by linarith [I.hi_pos], by linarith [I.lo_neg]⟩
    linarith [eq_of_coe_eq er (by linarith [hr.1, hK.1]) (by linarith [hr.2, hK.2]), hr.2, hK.2]
  · obtain ⟨r, hr, er⟩ := hm 2 ⟨by linarith [I.hi_pos], by linarith [I.lo_neg]⟩
    linarith [eq_of_coe_eq er (by linarith [hr.1, hK.2.1]) (by linarith [hr.2, hK.2.2]), hr.2,
      hK.2.2]
  · have e₁ := eq_of_coe_eq es (by linarith [I.hi_pos, hs.1, hK.2.2])
      (by linarith [hI.2.2, hs.2, hK.2.1])
    have e₂ := eq_of_coe_eq et (by linarith [hI.2.1, ht.1, hK.2.2])
      (by linarith [I.lo_neg, ht.2, hK.2.1])
    exact ⟨_, BiInterval.Emb.incl (by linarith [ht.2]) (by linarith [hs.1]), fun _ => rfl, rfl⟩

end CircleInterval

open CircleInterval

/-- The action of a subinterval of the circle on a sector. -/
def Sector.act {A B : Net} {D E : BicolouredNet A B} (H : Sector D E) :
    ∀ P : CircleInterval, (P.alg D E).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space)
  | .white J h => H.white J h
  | .black J h => H.black J h
  | .upper I h => H.upper I h
  | .lower I h => H.lower I h

namespace Sector

variable {A B : Net} {D E : BicolouredNet A B}

/-- **Isotony**: the action of a subinterval of the circle is the restriction of that of any larger
one. -/
theorem act_of_isInclusion (H : Sector D E) : ∀ {P Q : CircleInterval}
    {φ : (P.alg D E).Elements → (Q.alg D E).Elements}, IsInclusion P Q φ →
      ∀ x, H.act Q (φ x) = H.act P x
  | .white J hJ, .white K hK, _, ⟨f, hf, rfl⟩, x => by
    obtain ⟨h₁, h₂, rfl⟩ := exists_eq_incl f fun x => eq_of_coe_eq (hf x)
      (by linarith [hJ.2, x.2.2, hK.1, (f x).2.1]) (by linarith [hJ.1, x.2.1, hK.2, (f x).2.2])
    exact H.white_incl hJ hK h₁ h₂ x
  | .black J hJ, .black K hK, _, ⟨f, hf, rfl⟩, x => by
    obtain ⟨h₁, h₂, rfl⟩ := exists_eq_incl f fun x => eq_of_coe_eq (hf x)
      (by linarith [hJ.2, x.2.2, hK.1, (f x).2.1]) (by linarith [hJ.1, x.2.1, hK.2, (f x).2.2])
    exact H.black_incl hJ hK h₁ h₂ x
  | .upper I hI, .upper K hK, _, ⟨f, hf, rfl⟩, x => by
    obtain ⟨h₁, h₂, h⟩ := exists_eq_incl f.toEmb fun x => eq_of_coe_eq (hf x)
      (by linarith [hI.2.2, x.2.2, hK.2.1, (f.toFun x).2.1])
      (by linarith [hI.2.1, x.2.1, hK.2.2, (f.toFun x).2.2])
    obtain rfl : f = BiInterval.Emb.incl h₁ h₂ := BiInterval.Emb.ext (congrArg Interval.Emb.toFun h)
    exact H.upper_incl hI hK h₁ h₂ x
  | .lower I hI, .lower K hK, _, ⟨f, hf, rfl⟩, x => by
    obtain ⟨h₁, h₂, h⟩ := exists_eq_incl f.toEmb fun x => by
      have := eq_of_coe_eq (hf x) (by linarith [hI.2.1, x.2.1, hK.2.2, (f.toFun x).2.2])
        (by linarith [hI.2.2, x.2.2, hK.2.1, (f.toFun x).2.1])
      linarith
    obtain rfl : f = BiInterval.Emb.incl h₁ h₂ := BiInterval.Emb.ext (congrArg Interval.Emb.toFun h)
    exact H.lower_incl hI hK h₁ h₂ x
  | .white J hJ, .upper I hI, _, ⟨f, hf, rfl⟩, x => by
    obtain ⟨h₁, h₂, h⟩ := exists_eq_incl f.toEmb fun x => eq_of_coe_eq (hf x)
      (by linarith [hJ.2, x.2.2, hI.2.1, (f.toFun x).2.1])
      (by linarith [hJ.1, x.2.1, hI.2.2, (f.toFun x).2.2])
    obtain rfl : f = BiInterval.WhiteEmb.incl h₁ hJ.2 :=
      BiInterval.WhiteEmb.ext (congrArg Interval.Emb.toFun h)
    exact H.upper_white hJ hI h₁ x
  | .black J hJ, .upper I hI, _, ⟨f, hf, rfl⟩, x => by
    obtain ⟨h₁, h₂, h⟩ := exists_eq_incl f.toEmb fun x => eq_of_coe_eq (hf x)
      (by linarith [hJ.2, x.2.2, hI.2.1, (f.toFun x).2.1])
      (by linarith [hJ.1, x.2.1, hI.2.2, (f.toFun x).2.2])
    obtain rfl : f = BiInterval.BlackEmb.incl hJ.1 h₂ :=
      BiInterval.BlackEmb.ext (congrArg Interval.Emb.toFun h)
    exact H.upper_black hJ hI h₂ x
  | .white J hJ, .lower I hI, _, ⟨f, hf, rfl⟩, x => by
    have h : ∀ x : J.carrier, (f.toFun x : ℝ) = -2 - x := fun x => by
      have := eq_add_of_coe_eq 1 (hf x) (by norm_num; linarith [x.2.2, hJ.2, f.neg x])
        (by norm_num; linarith [x.2.1, hJ.1, hI.2.1, (f.toFun x).2.1])
      norm_num at this
      linarith
    have h₁ : I.lo ≤ -2 - J.hi := (f.toFun ⟨J.hi, J.hi_mem⟩).2.1.trans_eq (h _)
    obtain rfl : f = BiInterval.WhiteEmb.below hJ.1 h₁ :=
      BiInterval.WhiteEmb.ext (funext fun x => Subtype.ext (h x))
    exact H.lower_white hJ hI h₁ x
  | .black J hJ, .lower I hI, _, ⟨f, hf, rfl⟩, x => by
    have h : ∀ x : J.carrier, (f.toFun x : ℝ) = 2 - x := fun x => by
      have := eq_of_coe_eq (hf x) (by linarith [x.2.2, hJ.2, hI.2.2, (f.toFun x).2.2])
        (by linarith [x.2.1, hJ.1, f.pos x])
      linarith
    have h₁ : 2 - J.lo ≤ I.hi := (h ⟨J.lo, J.lo_mem⟩).symm.trans_le (f.toFun _).2.2
    obtain rfl : f = BiInterval.BlackEmb.below hJ.2 h₁ :=
      BiInterval.BlackEmb.ext (funext fun x => Subtype.ext (h x))
    exact H.lower_black hJ hI h₁ x

/-- **Locality**: subintervals of the circle with disjoint interiors have commuting actions. -/
theorem act_commute (H : Sector D E) {P Q : CircleInterval}
    (h : Disjoint (interior P.points) (interior Q.points)) (x : (P.alg D E).Elements)
    (y : (Q.alg D E).Elements) : Commute (H.act P x) (H.act Q y) := by
  rw [disjoint_interior_points_iff] at h
  rcases P with ⟨J, hJ⟩ | ⟨J, hJ⟩ | ⟨I, hI⟩ | ⟨I, hI⟩ <;>
    rcases Q with ⟨K, hK⟩ | ⟨K, hK⟩ | ⟨K, hK⟩ | ⟨K, hK⟩ <;> simp only [lo, hi] at h
  · exact h.elim (fun h => H.white_white_comm hJ hK h.1 x y)
      fun h => (H.white_white_comm hK hJ h.1 y x).symm
  · exact H.white_black_comm hJ hK x y
  · exact H.white_upper_comm hJ hK (h.elim And.left fun h => by linarith [hJ.2, J.lt, K.hi_pos]) x y
  · exact H.white_lower_comm hJ hK (h.elim (fun h => by linarith) fun h => by
      linarith [hJ.2, J.lt, K.lo_neg]) x y
  · exact (H.white_black_comm hK hJ y x).symm
  · exact h.elim (fun h => H.black_black_comm hJ hK h.1 x y)
      fun h => (H.black_black_comm hK hJ h.1 y x).symm
  · exact H.black_upper_comm hJ hK (h.elim (fun h => by linarith [hJ.1, J.lt, K.lo_neg]) And.left)
      x y
  · exact H.black_lower_comm hJ hK (h.elim (fun h => by linarith) fun h => by
      linarith [hJ.2, J.lt, K.lo_neg]) x y
  · exact (H.white_upper_comm hK hI (h.elim (fun h => by linarith [hK.2, K.lt, I.hi_pos]) And.left)
      y x).symm
  · exact (H.black_upper_comm hK hI (h.elim And.left fun h => by linarith [hK.1, K.lt, I.lo_neg])
      y x).symm
  · exact h.elim (fun h => by linarith [I.hi_pos, K.lo_neg]) fun h => by
      linarith [K.hi_pos, I.lo_neg]
  · exact h.elim (fun h => H.upper_lower_comm hI hK (by linarith) (by linarith) x y) fun h => by
      linarith [I.lo_neg, K.lo_neg]
  · exact (H.white_lower_comm hK hI (h.elim (fun h => by linarith [hK.2, K.lt, I.lo_neg])
      fun h => by linarith) y x).symm
  · exact (H.black_lower_comm hK hI (h.elim (fun h => by linarith [hK.2, K.lt, I.lo_neg])
      fun h => by linarith) y x).symm
  · exact h.elim (fun h => by linarith [I.lo_neg, K.lo_neg]) fun h =>
      (H.upper_lower_comm hK hI (by linarith) (by linarith) y x).symm
  · exact h.elim (fun h => by linarith [I.lo_neg, K.hi_pos]) fun h => by
      linarith [K.lo_neg, I.hi_pos]

end Sector

namespace CircleInterval

variable {A B : Net} {D E : BicolouredNet A B} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V]
  {ρ : ∀ P : CircleInterval, (P.alg D E).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)}

/-- **Sectors are the actions of the subintervals of the circle.**  Let the algebra of every
subinterval act normally on a Hilbert space.  This is a sector exactly if the action of a
subinterval is the restriction of that of any larger one and subintervals with disjoint interiors
have commuting actions. -/
theorem exists_sector_iff (hρ : ∀ P, IsNormalMap fun x => ρ P x) :
    (∃ (H : Sector D E) (e : H.space ≃ₗᵢ[ℂ] V), ∀ P x v, e (H.act P x v) = ρ P x (e v)) ↔
      (∀ P Q φ, IsInclusion P Q φ → ∀ x, ρ Q (φ x) = ρ P x) ∧
        ∀ P Q : CircleInterval, Disjoint (interior P.points) (interior Q.points) →
          ∀ x y, Commute (ρ P x) (ρ Q y) := by
  refine ⟨fun ⟨H, e, he⟩ => ⟨fun P Q φ hφ x => ?_, fun P Q h x y => ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← he, ← he, H.act_of_isInclusion hφ]
  · refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    change ρ P x (ρ Q y (e v)) = ρ Q y (ρ P x (e v))
    rw [← he, ← he, ← he, ← he]
    exact congrArg (fun T : H.space →L[ℂ] H.space => e (T v)) (H.act_commute h x y).eq
  · have hd := fun {P Q : CircleInterval} h => h₂ P Q (disjoint_interior_points_iff.2 h)
    exact ⟨{
      space := V
      white := fun J h => ρ (white J h)
      black := fun J h => ρ (black J h)
      upper := fun I h => ρ (upper I h)
      lower := fun I h => ρ (lower I h)
      white_normal := fun J h => hρ (white J h)
      black_normal := fun J h => hρ (black J h)
      upper_normal := fun I h => hρ (upper I h)
      lower_normal := fun I h => hρ (lower I h)
      white_incl := fun hJ hK _ _ x => h₁ (white _ hJ) (white _ hK) _ ⟨_, fun _ => rfl, rfl⟩ x
      black_incl := fun hJ hK _ _ x => h₁ (black _ hJ) (black _ hK) _ ⟨_, fun _ => rfl, rfl⟩ x
      upper_incl := fun hI hK _ _ x => h₁ (upper _ hI) (upper _ hK) _ ⟨_, fun _ => rfl, rfl⟩ x
      lower_incl := fun hI hK _ _ x => h₁ (lower _ hI) (lower _ hK) _ ⟨_, fun _ => rfl, rfl⟩ x
      upper_white := fun hJ hI _ x => h₁ (white _ hJ) (upper _ hI) _ ⟨_, fun _ => rfl, rfl⟩ x
      upper_black := fun hJ hI _ x => h₁ (black _ hJ) (upper _ hI) _ ⟨_, fun _ => rfl, rfl⟩ x
      lower_white := fun hJ hI _ x => h₁ (white _ hJ) (lower _ hI) _ ⟨_, fun x => by
        change ((2 - (-2 - x) : ℝ) : AddCircle (4 : ℝ)) = (x : ℝ)
        rw [← AddCircle.coe_add_period 4 (x : ℝ)]
        ring_nf, rfl⟩ x
      lower_black := fun hJ hI _ x => h₁ (black _ hJ) (lower _ hI) _ ⟨_, fun x =>
        congrArg _ (sub_sub_cancel 2 (x : ℝ)), rfl⟩ x
      white_white_comm := fun {J K} hJ hK h x y => hd (P := white J hJ) (Q := white K hK)
        (.inl ⟨h, by simp only [lo, hi]; linarith [hJ.1, hK.2]⟩) x y
      black_black_comm := fun {J K} hJ hK h x y => hd (P := black J hJ) (Q := black K hK)
        (.inl ⟨h, by simp only [lo, hi]; linarith [hJ.1, hK.2]⟩) x y
      white_black_comm := fun {J K} hJ hK x y => hd (P := white J hJ) (Q := black K hK)
        (.inl ⟨(hJ.2.trans hK.1).le, by simp only [lo, hi]; linarith [hJ.1, hK.2]⟩) x y
      white_upper_comm := fun {J I} hJ hI h x y => hd (P := white J hJ) (Q := upper I hI)
        (.inl ⟨h, by simp only [lo, hi]; linarith [hJ.1, hI.2.2]⟩) x y
      black_upper_comm := fun {J I} hJ hI h x y => hd (P := black J hJ) (Q := upper I hI)
        (.inr ⟨h, by simp only [lo, hi]; linarith [hJ.2, hI.2.1]⟩) x y
      white_lower_comm := fun {J I} hJ hI h x y => hd (P := white J hJ) (Q := lower I hI)
        (.inl ⟨by simp only [lo, hi]; linarith [hJ.2, hI.2.2], by simp only [lo, hi]; linarith⟩) x y
      black_lower_comm := fun {J I} hJ hI h x y => hd (P := black J hJ) (Q := lower I hI)
        (.inl ⟨by simp only [lo, hi]; linarith, by simp only [lo, hi]; linarith [hJ.1, hI.2.1]⟩) x y
      upper_lower_comm := fun {I K} hI hK h h' x y => hd (P := upper I hI) (Q := lower K hK)
        (.inl ⟨by simp only [lo, hi]; linarith, by simp only [lo, hi]; linarith⟩) x y },
      .refl ℂ V, fun P x v => by cases P <;> rfl⟩

open FieldTheoryResults.ConformalNets in
/-- **Sectors between defects of finite nets** are the normal actions of the subintervals of the
circle on a separable Hilbert space that restrict to one another and commute for disjoint
interiors. -/
theorem exists_defectSector_iff {A B : FiniteNet} {D E : Defect A B}
    [TopologicalSpace.SeparableSpace V]
    {ρ : ∀ P : CircleInterval, (P.alg D.net E.net).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)}
    (hρ : ∀ P, IsNormalMap fun x => ρ P x) :
    (∃ (H : DefectSector D E) (e : H.sector.space ≃ₗᵢ[ℂ] V),
        ∀ P x v, e (H.sector.act P x v) = ρ P x (e v)) ↔
      (∀ P Q φ, IsInclusion P Q φ → ∀ x, ρ Q (φ x) = ρ P x) ∧
        ∀ P Q : CircleInterval, Disjoint (interior P.points) (interior Q.points) →
          ∀ x y, Commute (ρ P x) (ρ Q y) := by
  rw [← exists_sector_iff hρ]
  refine ⟨fun ⟨H, e, he⟩ => ⟨H.sector, e, he⟩, fun ⟨H, e, he⟩ => ⟨⟨H, ?_⟩, e, he⟩⟩
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

end CircleInterval

end ConformalNet
