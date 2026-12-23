import Canon.Lemmas.AdditionalLemmas.FramedCurves.Duals
import Canon.Lemmas.AdditionalLemmas.FramedCurves.Faces
import Canon.Lemmas.AdditionalLemmas.FramedCurves.Objects

/-!
# Framed bordisms of dimension one have duals

Cut at its middle, the graph of the profile falls into a strand and a cup below, and into a cap and
a strand above. Its mirror image has the same cup. Both graphs can be straightened, so the two ends
of the cup are dual to each other. As every framed object is a union of copies of such an end, every
symmetric monoidal category of framed bordisms of dimension one has duals.

## Main results

* `AdditionalLemmas.FramedCurves.isZigzag_profile`: the zigzag of the profile.
* `AdditionalLemmas.FramedCurves.isZigzag_profile_neg`: the zigzag of its mirror image.
* `AdditionalLemmas.FramedCurves.hasDuals`: framed bordisms of dimension one have duals.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.FramedCurves

variable {r : ℕ} {ι : Type*} [Finite ι] {p : ι → Fin r → ℝ} {f : ι → ℝ} {φ : ℝ → ℝ}

/-- Selects the first two intervals. -/
def lower : Fin 2 →o Fin 3 := ⟨![0, 1], by decide⟩

/-- Selects the last two intervals. -/
def upper : Fin 2 →o Fin 3 := ⟨![1, 2], by decide⟩

/-- A curve that does not turn back over the box is a cylinder. -/
theorem isCylinder_single {I : IntSimplex 1 0} {h : ℝ × (Fin (0 + 1) → ℝ) → ℝ} {U : Set ℝ}
    (hc : IsCut I h U) (hm : ∀ x ∈ U, ∀ s : ExtSimplex 0, I.a 0 s ≤ h (x, s.1) →
      h (x, s.1) ≤ I.b 1 s → deriv (fun y => h (y, s.1)) x ≠ 0)
    (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) : IsCylinder (single hc hp hf) := by
  have h1 := single_reindex (hc.reindex (OrderHom.const (Fin (0 + 1)) 0)) hp hf (k' := 1)
    (OrderHom.const _ 0)
  exact ⟨_, (hc.component_eq_degenerate hm hp hf).trans (congrArg SSet.π₀.mk h1.symm)⟩

/-- One of the two pieces. -/
theorem IsProfile.pieces_gamma_segal (hφ : IsProfile φ) {k : ℕ} {g : Fin (k + 1) →o Fin 3} {c : ℝ}
    (hc : IsOutside φ g c) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) (i : Fin 2) :
    (hφ.pieces hc hp hf).gamma (SegalGamma.segalMorphism 2 i).hom.toFun =
      single (hφ.isCut_sides hc i) hp hf := by
  refine tuple_gamma _ (fun _ => hφ.isCut_sides hc i) Subsingleton.pairwise fun j => ?_
  obtain rfl := Fin.fin_one_eq_zero j
  have h : ∀ β : Fin 2, (SegalGamma.segalMorphism 2 i).hom.toFun β.succ = 1 ↔ β = i := by
    decide +revert
  simp [h]

/-- Over intervals that the curve does not reach there are no points. -/
theorem single_eq_empty {k : ℕ} {I : IntSimplex k 0} {h : ℝ × (Fin (0 + 1) → ℝ) → ℝ} {U : Set ℝ}
    (hc : IsCut I h U) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0)
    (h0 : ∀ x ∈ U, ∀ s : ExtSimplex 0, I.a 0 s < h (x, s.1) → I.b (Fin.last k) s ≤ h (x, s.1)) :
    (single hc hp hf).1.2 = fun _ => ∅ := by
  refine funext fun _ => iUnion_eq_empty.2 fun i => eq_empty_of_forall_notMem ?_
  rintro z ⟨x, hx, v, -, h2, h3, -⟩
  have h4 := h3 0
  rw [h2] at h4
  exact (h0 x hx z.1.1.2.2 h4.1).not_gt h4.2

/-- The whole curve over fewer intervals. -/
theorem IsProfile.whole_reindex (hφ : IsProfile φ) {k : ℕ} (hp : Function.Injective p)
    (hf : ∀ i, f i ≠ 0) {e g : Fin (k + 1) →o Fin 3} (he : ⇑e = ⇑g) :
    (hφ.whole OrderHom.id hp hf).reindex (fun _ => e) = hφ.whole g hp hf := by
  obtain rfl := DFunLike.coe_injective he
  exact single_reindex _ hp hf e

/-- If the lower pieces of a curve are a strand and a cup, the upper ones a cap and a strand, and
the whole curve is a cylinder, then the pieces form a zigzag. -/
theorem IsProfile.isZigzag (hφ : IsProfile φ) (i : Fin 2) {c c' : ℝ} (hc : IsOutside φ lower c)
    (hc' : IsOutside φ upper c') (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0)
    (h1 : ∀ x ∈ sides c i, φ x ≤ 1 / 2 → deriv φ x ≠ 0)
    (h2 : ∀ x ∈ sides c' i.rev, -1 / 2 ≤ φ x → deriv φ x ≠ 0)
    (h3 : ∀ x ∈ sides c i.rev, -50 ≤ φ x) (h4 : ∀ x ∈ sides c' i, φ x ≤ 50)
    (h5 : IsCylinder (hφ.whole outer hp hf)) {u v : @Quiver.Hom SegalGamma _ (4 : ℕ) (2 : ℕ)}
    (hu : (points hp hf).gamma u.hom.toFun = hφ.pieces (hc.comp (OrderHom.const _ 1)) hp hf)
    (hv : (points hp hf).gamma v.hom.toFun = hφ.pieces (hc'.comp (OrderHom.const _ 0)) hp hf) :
    AdditionalLemmas.IsZigzag (PBordFrGamma 1 1) (cell (points hp hf)) u v i (cell (hφ.pieces hc hp hf))
      (cell (hφ.pieces hc' hp hf)) := by
  refine isZigzag_cell (hφ.whole OrderHom.id hp hf) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hφ.pieces_reindex hc hp hf _).trans hu.symm
  · exact (hφ.pieces_reindex hc' hp hf _).trans hv.symm
  · rw [hφ.pieces_gamma_segal]
    exact isCylinder_single _ (fun x hx s _ h => h1 x hx h) hp hf
  · rw [hφ.pieces_gamma_segal]
    exact isCylinder_single _ (fun x hx s h _ => h2 x hx h) hp hf
  · exact (hφ.whole_reindex hp hf (by decide)).trans (hφ.pieces_gamma hc hp hf (by decide)).symm
  · exact (hφ.whole_reindex hp hf (by decide)).trans (hφ.pieces_gamma hc' hp hf (by decide)).symm
  · exact (congrArg IsCylinder (hφ.whole_reindex hp hf (g := outer) (by decide))).mpr h5
  · rw [hφ.pieces_gamma_segal, single_reindex]
    exact single_eq_empty _ hp hf fun x hx _ _ => h3 x hx
  · rw [hφ.pieces_gamma_segal, single_reindex]
    exact single_eq_empty _ hp hf fun x hx _ h => absurd (h4 x hx) h.not_ge

/-! ### Straightening -/

/-- A curve that can be straightened is a cylinder. -/
theorem IsProfile.isCylinder_whole (hφ : IsProfile φ) {ψ : ℝ → ℝ} (hψ : IsProfile ψ)
    (hm : ∀ x, deriv ψ x ≠ 0) {h : ℝ × (Fin (1 + 1) → ℝ) → ℝ}
    (hc : IsCut ((cuts 1).reindex outer) h univ) (h0 : ∀ y, h (y, Pi.single 0 1) = φ y)
    (h1 : ∀ y, h (y, Pi.single 1 1) = ψ y) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    IsCylinder (hφ.whole outer hp hf) := by
  have hs (i : Fin (1 + 1)) (s : ExtSimplex 0) :
      ExtSimplex.pushforward (fun _ : Fin (0 + 1) => i) s.1 = Pi.single i 1 := by
    rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
    exact ExtSimplex.pushforward_single _ _ _
  obtain ⟨b, hb⟩ := isCylinder_single (hψ.isCut outer isOpen_univ fun _ _ _ _ => trivial)
    (fun x _ _ _ _ => hm x) hp hf
  refine ⟨b, Eq.trans ?_ ((component_spatial hc hp hf).trans (Eq.trans ?_ hb))⟩
  · exact component_eq rfl (isPart_of_eq fun y s => (h0 y).symm.trans (by rw [hs]))
      (isPart_of_eq fun y s => Eq.trans (by rw [hs]) (h0 y))
  · exact component_eq rfl (isPart_of_eq fun y s => Eq.trans (by rw [hs]) (h1 y))
      (isPart_of_eq fun y s => (h1 y).symm.trans (by rw [hs]))

theorem deriv_straight_ne_zero (x : ℝ) : deriv straight x ≠ 0 :=
  (hasDerivAt_straight x).deriv ▸ (profileSlope_add_pos x).ne'

/-- The whole profile is a cylinder. -/
theorem isCylinder_profile (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    IsCylinder (isProfile_profile.whole outer hp hf) :=
  isProfile_profile.isCylinder_whole isProfile_straight deriv_straight_ne_zero isCut_straightening
    (fun y => by simp) (fun y => by simp [straight]) hp hf

/-- The mirror image of the whole profile is a cylinder. -/
theorem isCylinder_profile_neg (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    IsCylinder (isProfile_profile.comp_neg.whole outer hp hf) :=
  isProfile_profile.comp_neg.isCylinder_whole isProfile_straight.comp_neg
    (fun x => by
      rw [deriv_comp_neg]
      exact neg_ne_zero.2 (deriv_straight_ne_zero _))
    isCut_straightening.comp_neg (fun y => by simp) (fun y => by simp [straight]) hp hf

/-! ### The two zigzags -/

theorem isOutside_lower : IsOutside profile lower (-2) := fun _ => by
  change 1 / 2 ≤ profile (-2)
  rw [profile_of_ge le_rfl]
  norm_num

theorem isOutside_upper : IsOutside profile upper 0 := fun h => by
  change -1 / 2 < profile 0 at h
  rw [profile_of_ge (by norm_num)] at h
  norm_num at h

theorem IsOutside.comp_neg {k : ℕ} {g : Fin (k + 1) →o Fin 3} {c : ℝ} (hc : IsOutside φ g (-c)) :
    IsOutside (fun x => φ (-x)) g c :=
  hc

theorem deriv_profile_ne_zero_of_lt {x : ℝ} (hx : x < -2) (h : profile x ≤ 1 / 2) :
    deriv profile x ≠ 0 := fun h0 => by
  rw [(hasDerivAt_profile x).deriv] at h0
  linarith [le_profile_of_slope_nonpos hx.le h0.le]

theorem deriv_profile_ne_zero_of_pos {x : ℝ} (hx : 0 < x) : deriv profile x ≠ 0 := by
  rw [(hasDerivAt_profile x).deriv, profileSlope_of_ge (by linarith)]
  positivity

theorem le_profile {x : ℝ} (hx : -2 < x) : -50 ≤ profile x := by
  rw [profile_of_ge hx.le]
  nlinarith [sq_nonneg x]

theorem profile_le {x : ℝ} (hx : x < 0) : profile x ≤ 50 := by
  rcases le_total x (-3) with h | h
  · rw [profile_of_le h]
    nlinarith [(abs_le.1 (abs_profile_le (x := -3) (by norm_num))).2]
  · linarith [(abs_le.1 (abs_profile_le (x := x) (abs_le.2 ⟨by linarith, by linarith⟩))).2]

/-- The zigzag of the profile. -/
theorem isZigzag_profile (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    AdditionalLemmas.IsZigzag (PBordFrGamma 1 1) (cell (points hp hf)) (SegalGamma.ofFun ![1, 2, 2, 0])
      (SegalGamma.ofFun ![1, 1, 2, 0]) 0 (cell (isProfile_profile.pieces isOutside_lower hp hf))
      (cell (isProfile_profile.pieces isOutside_upper hp hf)) :=
  isProfile_profile.isZigzag 0 isOutside_lower isOutside_upper hp hf
    (fun _ => deriv_profile_ne_zero_of_lt) (fun _ hx _ => deriv_profile_ne_zero_of_pos hx)
    (fun _ => le_profile) (fun _ => profile_le) (isCylinder_profile hp hf)
    (points_gamma_lower rfl _ hp hf fun _ => rfl) (points_gamma_upper rfl _ hp hf fun _ => rfl)

theorem isOutside_upper_neg : IsOutside (fun x => profile (-x)) upper 0 :=
  IsOutside.comp_neg (neg_zero (G := ℝ).symm ▸ isOutside_upper)

/-- The zigzag of the mirror image. -/
theorem isZigzag_profile_neg (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    AdditionalLemmas.IsZigzag (PBordFrGamma 1 1) (cell (points hp hf)) (SegalGamma.ofFun ![0, 1, 1, 2])
      (SegalGamma.ofFun ![0, 1, 2, 2]) 1
      (cell (isProfile_profile.comp_neg.pieces isOutside_lower.comp_neg hp hf))
      (cell (isProfile_profile.comp_neg.pieces isOutside_upper_neg hp hf)) := by
  have h {x : ℝ} (h0 : deriv profile (-x) ≠ 0) : deriv (fun x => profile (-x)) x ≠ 0 := by
    rw [deriv_comp_neg]
    exact neg_ne_zero.2 h0
  exact isProfile_profile.comp_neg.isZigzag 1 isOutside_lower.comp_neg isOutside_upper_neg hp hf
    (fun _ hx h1 => h (deriv_profile_ne_zero_of_lt (neg_lt_neg hx) h1))
    (fun _ hx _ => h (deriv_profile_ne_zero_of_pos (neg_pos.2 hx)))
    (fun _ hx => le_profile (neg_lt_neg hx)) (fun _ hx => profile_le (neg_lt_zero.2 hx))
    (isCylinder_profile_neg hp hf) (points_gamma_lower_neg rfl _ hp hf fun _ => rfl)
    (points_gamma_upper_neg rfl _ hp hf fun _ => rfl)

/-- Both zigzags have the same cup. -/
theorem cup_eq (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    (isProfile_profile.pieces isOutside_lower hp hf).gamma
        (SegalGamma.segalMorphism 2 1).hom.toFun =
      (isProfile_profile.comp_neg.pieces isOutside_lower.comp_neg hp hf).gamma
        (SegalGamma.segalMorphism 2 0).hom.toFun := by
  have h {x : ℝ} (h1 : -2 < x) (h2 : x < 2) : ∀ᶠ y in 𝓝 x, profile y = profile (-y) :=
    (middle_eventuallyEq_of_lt h2).symm.trans (middle_eventuallyEq_of_gt h1)
  rw [IsProfile.pieces_gamma_segal, IsProfile.pieces_gamma_segal]
  refine tuple_eq (fun _ x hx s hs => ?_) fun _ x hx s hs => ?_
  · have h1 : x < 2 := profile_lt (hs 0).2
    exact ⟨h1, h hx h1⟩
  · have h1 : -2 < x := neg_lt.1 (profile_lt (hs 0).2)
    exact ⟨h1, (h h1 hx).mono fun _ => Eq.symm⟩

/-! ### Duals -/

/-- The second of the four places. -/
theorem points_gamma_segal (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    (points hp hf).gamma (SegalGamma.segalMorphism 4 1).hom.toFun =
      single (isCut_places 1) hp hf := by
  refine tuple_gamma _ (fun _ => isCut_places 1) Subsingleton.pairwise fun j => ?_
  obtain rfl := Fin.fin_one_eq_zero j
  have h : ∀ β : Fin 4, (SegalGamma.segalMorphism 4 1).hom.toFun β.succ = 1 ↔ β = 1 := by
    decide
  simp [h]

/-- The second of the four places has one point over the middle of the intervals. -/
theorem crossesAt_places :
    CrossesAt ((cuts 0).reindex centre) (fun q => middle q.1) (places 1) (-1) := by
  have h {x : ℝ} (hx : x ∈ places 1) : middle x = x ^ 2 - 1 := by
    rw [middle_of_le (by linarith [hx.2]), profile_of_ge hx.1.le]
  have h1 : (-1 : ℝ) ∈ places 1 := by norm_num [places]
  have h2 : middle (-1) = 0 := by
    rw [h h1]
    norm_num
  refine ⟨h1, fun _ => ?_, fun x hx hx' => ?_⟩
  · change middle (-1) ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
    rw [h2]
    norm_num
  · rw [h2, h hx] at hx'
    nlinarith [hx.2]

/-- **Framed bordisms of dimension one have duals.** -/
theorem hasDuals {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {k : PBordFrGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) (hB : IsSymmetricMonoidal B) : HasDuals B := by
  refine hasDuals_of_isZigzag hk hB fun x => ?_
  obtain ⟨r, ι, _, p, a, hp, ha, h⟩ := exists_forall_π₀_mk_eq x
  have h0 : deriv middle (-1) ≠ 0 := by
    rw [(middle_eventuallyEq_of_lt (by norm_num)).deriv_eq, (hasDerivAt_profile _).deriv,
      profileSlope_of_ge (by norm_num)]
    norm_num
  have hf (i : ι) : a i * deriv middle (-1) ≠ 0 := mul_ne_zero (ha i) h0
  refine ⟨points hp hf, _, _, _, _, ?_, isZigzag_profile hp hf, isZigzag_profile_neg hp hf,
    cup_eq hp hf⟩
  rw [points_gamma_segal]
  exact h _ _ hp hf crossesAt_places fun _ => rfl

end AdditionalLemmas.FramedCurves
