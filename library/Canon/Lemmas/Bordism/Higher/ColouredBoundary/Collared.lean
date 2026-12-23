/-
Manifolds with boundary and a specified collar, continued beyond the boundary.
-/
import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.Turn

/-!
# Manifolds with boundary and a specified collar

A family of manifolds with boundary in a half-space, a product near the bounding hyperplane, is
continued beyond the hyperplane to a family of bordisms without a further boundary: a cylinder is
attached to the boundary, turned round and led away.

## Main definitions

* `HigherBord.CollaredFamily`: the families of manifolds with boundary and a specified collar.
* `HigherBord.CollaredFamily.cylinder`: such a family with a half-infinite cylinder attached.
* `HigherBord.CollaredFamily.turn`: the family of bordisms that continues it.
-/

open Set Function AdditionalLemmas.PBordSegal
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- A bounded and relatively closed set with equations like a family of bordisms is one. -/
def PBordSimplex.ofEquation (I : ∀ i, IntSimplex (k i) l) (M : Set (Total r d l))
    (subset_box : ∀ x ∈ M, x.2 ∈ boxFamily I) (isBounded : Bornology.IsBounded (Prod.fst '' M))
    (isClosed : ∀ x ∈ closure M, x.2 ∈ boxFamily I → x ∈ M)
    (h : ∀ x ∈ M, HasEquationAt n ((boxDomain I).dirs x.2) M x) : PBordSimplex r n d k l where
  I := I
  M := M
  subset_box := subset_box
  isBounded := isBounded
  isClosed := isClosed
  proper K hK hKc := by
    refine (isBounded.isCompact_closure.prod hKc).of_isClosed_subset
      (isClosed_of_closure_subset fun x hx => ?_) fun x hx => ⟨subset_closure ⟨x, hx.1, rfl⟩, hx.2⟩
    have hxK : x.2 ∈ K := hKc.isClosed.closure_subset
      (continuous_snd.closure_preimage_subset K (closure_mono inter_subset_right hx))
    exact ⟨isClosed x (closure_mono inter_subset_left hx) (hK hxK), hxK⟩
  submersion x hx := (h x hx).isSubmersiveOnAt hx
  cut_submersive i j x hx ha hb := (h x hx).isSubmersiveOnAt_cutProj hx fun _ hj =>
    ⟨i, hj, mem_iUnion.2 ⟨j, ha, hb⟩⟩

/-- A family over `D` of **manifolds with boundary and a specified collar**, in the half-space where
the first coordinate of `ℝ^(r+1)` is not negative. Off the hyperplane where it vanishes it is a
family of manifolds that is cut as `D` says; near the hyperplane it is a product, and its part on
the hyperplane is the boundary. -/
structure CollaredFamily (r n : ℕ) (D : CutDomain d l) where
  M : Set (Total (r + 1) d l)
  subset_base : ∀ x ∈ M, x.2 ∈ D.base
  nonneg : ∀ x ∈ M, 0 ≤ x.1 0
  exists_collar : ∃ ε > 0, ∀ x ∈ M, x.1 0 < ε → ∀ a, 0 ≤ a → a < ε → (update x.1 0 a, x.2) ∈ M
  isClosed : ∀ x ∈ closure M, x.2 ∈ D.base → x ∈ M
  hasEquationAt : ∀ x ∈ M, 0 < x.1 0 → HasEquationAt n (D.dirs x.2) M x

/-- The projection to the half-space. -/
def Total.push (x : Total (r + 1) d l) : Total (r + 1) d l := (update x.1 0 (max (x.1 0) 0), x.2)

/-- The projection to the half-space is continuous. -/
theorem Total.continuous_push : Continuous (Total.push (r := r) (d := d) (l := l)) := by
  have h : Continuous fun x : Total (r + 1) d l => update x.1 0 (max (x.1 0) 0) :=
    continuous_fst.update 0 (by fun_prop)
  exact h.prodMk continuous_snd

/-- The projection to the half-space fixes its points. -/
theorem Total.push_eq_self {x : Total (r + 1) d l} (h : 0 ≤ x.1 0) : x.push = x :=
  Prod.ext (by simp [Total.push, h]) rfl

/-- Equations of a set give equations of a set that is a translate of it near the point, and the
vertical tangent spaces are the same. -/
theorem HasEquationAt.translate {J : Set (Fin d)} {M M' : Set (Total (r + 1) d l)}
    {x : Total (r + 1) d l} {a : ℝ} (h : HasEquationAt n J M (update x.1 0 (x.1 0 + a), x.2))
    {V : Set ℝ} (hV : IsOpen V) (hx : x.1 0 ∈ V)
    (hM : ∀ y : Total (r + 1) d l, y.1 0 ∈ V → (y ∈ M' ↔ (update y.1 0 (y.1 0 + a), y.2) ∈ M)) :
    HasEquationAt n J M' x ∧
      (x ∈ M' → verticalSpace M' x = verticalSpace M (update x.1 0 (x.1 0 + a), x.2)) := by
  obtain ⟨c, F, hc, hF, h1, h2⟩ := h
  obtain ⟨hFs, hFx, U, hU, hxU, hMU⟩ := id hF
  let b : Ambient (r + 1) d l := (a • Pi.single 0 1, 0, 0)
  have hb (y : Total (r + 1) d l) :
      Total.toAmbient (update y.1 0 (y.1 0 + a), y.2) = y.toAmbient + b := by
    refine Prod.ext ?_ (Prod.ext (add_zero _).symm (add_zero _).symm)
    exact (update_eq_add_smul _ _ _).trans (by rw [add_sub_cancel_left]; rfl)
  have hF' : fderiv ℝ (fun e => F (e + b)) x.toAmbient = fderiv ℝ F (x.toAmbient + b) :=
    fderiv_comp_add_right b
  have h3 (e : Ambient (r + 1) d l) (he : e.1 0 ∈ V) :
      e ∈ Total.toAmbient '' M' ↔ e + b ∈ Total.toAmbient '' M := by
    refine ⟨fun ⟨y, hy, hye⟩ => ?_, fun ⟨w, hw, hwe⟩ => ?_⟩
    · subst hye
      exact ⟨_, (hM y he).1 hy, hb y⟩
    · have h4 : Total.toAmbient (e.1, w.2) = e :=
        Prod.ext rfl ((congrArg Prod.snd hwe).trans (add_zero e.2))
      exact ⟨_, (hM (e.1, w.2) he).2 (Total.toAmbient_injective ((hb _).trans
        (h4.symm ▸ hwe.symm)) ▸ hw), h4⟩
  rw [hb] at hFx hxU h1 h2
  have hM' : IsLocalEquation (Total.toAmbient '' M') x.toAmbient fun e => F (e + b) := by
    refine ⟨hFs.comp (contDiff_id.add contDiff_const), hF' ▸ hFx, (· + b) ⁻¹' U ∩ {e | e.1 0 ∈ V},
      (hU.preimage (continuous_add_const b)).inter (hV.preimage (by fun_prop)), ⟨hxU, hx⟩, ?_⟩
    ext e
    have h4 := Set.ext_iff.1 hMU (e + b)
    have h5 := h3 e
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_singleton_iff] at h4 h5 ⊢
    tauto
  refine ⟨⟨c, _, hc, hM', hF' ▸ h1, hF' ▸ h2⟩, fun hxM => ?_⟩
  rw [verticalSpace, verticalSpace, tangentSpace_eq_ker hM' ⟨x, hxM, rfl⟩,
    tangentSpace_eq_ker hF ⟨_, (hM x hx).1 hxM, rfl⟩, hF', hb]

namespace CollaredFamily

variable {D : CutDomain d l} (σ : CollaredFamily r n D)

/-- The manifold with a half-infinite cylinder attached along its boundary. -/
def cylinder : Set (Total (r + 1) d l) := Total.push ⁻¹' σ.M

/-- The manifold is the part of itself with the cylinder in the half-space. -/
theorem mem_cylinder_iff {x : Total (r + 1) d l} (hx : 0 ≤ x.1 0) : x ∈ σ.cylinder ↔ x ∈ σ.M := by
  rw [cylinder, mem_preimage, Total.push_eq_self hx]

/-- The manifold with the cylinder is a product near the hyperplane and beyond. -/
theorem exists_hasCollar : ∃ ε > 0, HasCollar ε σ.cylinder := by
  obtain ⟨ε, hε, h⟩ := σ.exists_collar
  refine ⟨ε, hε, fun x hx hxε a ha => ?_⟩
  have h1 := h _ hx (by simpa [Total.push] using ⟨hxε, hε⟩) (max a 0) (le_max_right _ _)
    (max_lt ha hε)
  simpa [cylinder, Total.push] using h1

/-- The manifold with the cylinder has equations like a family of manifolds. -/
theorem hasEquationAt_cylinder {x : Total (r + 1) d l} (hx : x ∈ σ.cylinder) :
    HasEquationAt n (D.dirs x.2) σ.cylinder x := by
  have h1 {y : Total (r + 1) d l} (hy : y ∈ σ.cylinder) (hy0 : 0 < y.1 0) :
      HasEquationAt n (D.dirs y.2) σ.M y :=
    σ.hasEquationAt y ((σ.mem_cylinder_iff hy0.le).1 hy) hy0
  obtain ⟨ε, hε, hcol⟩ := σ.exists_hasCollar
  rcases lt_or_ge 0 (x.1 0) with h0 | h0
  · refine (HasEquationAt.translate (a := 0) (M := σ.M) ?_ isOpen_Ioi h0 fun y hy => ?_).1
    · rw [add_zero, update_eq_self]
      exact h1 hx h0
    · rw [add_zero, update_eq_self]
      exact σ.mem_cylinder_iff (le_of_lt hy)
  · have h2 : (update x.1 0 (ε / 2), x.2) ∈ σ.cylinder :=
      hcol x hx (h0.trans_lt hε) _ (half_lt_self hε)
    refine (HasEquationAt.translate (a := ε / 2 - x.1 0) (M := σ.M)
      (V := Ioo (x.1 0 - ε / 2) (x.1 0 + ε / 2)) ?_ isOpen_Ioo (by simpa using hε) fun y hy => ?_).1
    · rw [add_sub_cancel]
      exact h1 h2 (by simpa using hε)
    · rw [← σ.mem_cylinder_iff (by simp; linarith [hy.1])]
      refine ⟨fun h => hcol y h (by linarith [hy.2]) _ (by linarith [hy.2]), fun h => ?_⟩
      have h3 := hcol _ h (by simp; linarith [hy.2]) (y.1 0) (by linarith [hy.2])
      simpa using h3

end CollaredFamily

variable {i₀ : Fin d} {Φ : ℝ × ℝ → ℝ × ℝ} {P Q : (Fin (l + 1) → ℝ) → ℝ} {ε : ℝ}

/-- The map of the total space that turns the half-space round is continuous. -/
theorem continuous_turnTotal {k : ℕ} {J : IntSimplex k l} (hΦ : IsPlaneTurn ε Φ)
    (hPQ : J.IsCentre P Q) : Continuous (turnTotal (r := r) i₀ Φ P Q) := by
  have h := (contDiff_turnAmbient (r := r) (i₀ := i₀) hΦ.contDiff hPQ.1 hPQ.2 hPQ.3).continuous.comp
    Total.continuous_toAmbient
  exact h.fst.prodMk (h.snd.fst.prodMk continuous_snd.snd)

/-- The map that turns the half-space round sends boxes to boxes. -/
theorem turnTotal_mem_boxFamily {I : ∀ i, IntSimplex (k i) l} (hΦ : IsPlaneTurn ε Φ)
    (hPQ : (I i₀).IsCentre P Q) {x : Total (r + 1) d l} (hx : x.2 ∈ boxFamily I) :
    (turnTotal i₀ Φ P Q x).2 ∈ boxFamily I := by
  intro i
  rcases eq_or_ne i i₀ with rfl | hi
  · obtain ⟨h1, h2⟩ := hx i
    have h3 := (I i).b_mono 0 _ (Fin.zero_le (Fin.last (k i))) x.2.2
    have h4 := hPQ.pos x.2.2.1
    rw [hPQ.a_eq] at h1
    rw [hPQ.b_eq] at h3
    obtain ⟨w, hw⟩ : ∃ w, (x.2.1 i - P x.2.2.1) / Q x.2.2.1 = w := ⟨_, rfl⟩
    have h5 : x.2.1 i = P x.2.2.1 + Q x.2.2.1 * w := by
      rw [← hw]
      field_simp
      ring
    have h6 := hΦ.between (x.1 0, w)
    have h7 : (turnTotal i Φ P Q x).2.1 i = P x.2.2.1 + Q x.2.2.1 * (Φ (x.1 0, w)).2 := by
      simp [turnTotal, hw]
    change _ < (turnTotal i Φ P Q x).2.1 i ∧ (turnTotal i Φ P Q x).2.1 i < _
    rw [h7]
    change (I i).a 0 x.2.2 < _ ∧ _ < (I i).b _ x.2.2
    rw [hPQ.a_eq]
    rw [h5] at h1 h2
    refine ⟨?_, ?_⟩
    · rcases min_le_iff.1 h6.1 with h | h <;> nlinarith
    · rcases le_max_iff.1 h6.2 with h | h <;> nlinarith
  · simpa [turnTotal, hi] using hx i

namespace CollaredFamily

variable {I : ∀ i, IntSimplex (k i) l} (σ : CollaredFamily r n (boxDomain I))
  (hb : Bornology.IsBounded (Prod.fst '' σ.M))

include hb in
/-- The manifold with the cylinder, turned round behind the hyperplane, is bounded. -/
theorem isBounded_turned (hΦ : IsPlaneTurn ε Φ) :
    Bornology.IsBounded (Prod.fst '' turned I i₀ Φ P Q σ.cylinder) := by
  obtain ⟨C, hC⟩ := hb.subset_closedBall 0
  obtain ⟨R, hR⟩ := hΦ.proper C
  obtain ⟨δ, hδ, hΦδ⟩ := hΦ.eq_self
  refine (Metric.isBounded_closedBall (x := 0) (r := C + |R|)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 := mem_closedBall_zero_iff.1 (hC ⟨_, hx.2, rfl⟩)
  have h2 (i) := (abs_le.1 ((norm_le_pi_norm _ i).trans h1)).2
  have h3 (i) := (abs_le.1 ((norm_le_pi_norm _ i).trans h1)).1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
  rcases eq_or_ne i 0 with rfl | hi
  · have h4 := h2 0
    simp only [Total.push, turnTotal, update_self, max_le_iff] at h4
    refine abs_le.2 ⟨by linarith [hR _ h4.1, neg_abs_le R], ?_⟩
    by_contra! h5
    rw [hΦδ _ (by linarith [abs_nonneg R])] at h4
    linarith [h4.1, abs_nonneg R]
  · have h4 := h2 i
    have h5 := h3 i
    simp only [Total.push, turnTotal, update_of_ne hi] at h4 h5
    exact abs_le.2 ⟨by linarith [abs_nonneg R], by linarith [abs_nonneg R]⟩

/-- **The manifold turned round behind the hyperplane** is a family of bordisms without a further
boundary. -/
def turn (hi₀ : ∀ i, i ≤ i₀) (hΦ : IsPlaneTurn ε Φ) (hPQ : (I i₀).IsCentre P Q)
    (hσ : HasCollar ε σ.cylinder) : PBordSimplex (r + 1) n d k l :=
  .ofEquation I (turned I i₀ Φ P Q σ.cylinder) (fun _ hx => hx.1) (σ.isBounded_turned hb hΦ)
    (fun _ hx hxI => ⟨hxI, σ.isClosed _ ((Total.continuous_push.comp
      (continuous_turnTotal hΦ hPQ)).closure_preimage_subset _ (closure_mono (fun _ hy => hy.2) hx))
        (turnTotal_mem_boxFamily hΦ hPQ hxI)⟩)
    fun _ hx => (hasEquationAt_turned hi₀ hΦ hPQ hσ hx (σ.hasEquationAt_cylinder hx.2)).1

end CollaredFamily

end HigherBord
