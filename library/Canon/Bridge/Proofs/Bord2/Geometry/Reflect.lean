/-
Equivalent squares come from equivalent 2-bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Equivalence
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Equivalent squares come from equivalent 2-bordisms

A diffeomorphism of squares which respects the four collars near the edges is the identity near
the edges.  Prolonged by the identity it is a diffeomorphism of the normalised surfaces which is
the identity outside the unit square, so it gives an equivalence of the 2-bordisms.  Hence the
class of the square determines the 2-cell.

## Main results

* `Bridge.Bord2.isEquivalent_of_equiv_square`, `Bridge.Bord2.squareClass_injective`: for one sign.
* `Bridge.Bord2.isEquivalent_of_equiv_orientedSquare`,
  `Bridge.Bord2.orientedSquareClass_injective`: for signs in `ℤˣ`.
-/

open Set Filter Topology Manifold Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold

variable {ε : Type} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N : MooreBordism X Y}
  {S S' : Canon.TwoBordism M N}

/-- Near the end a collar profile takes every value in one way. -/
theorem IsCollarProfile.exists_apply_eq {c : ℝ} {σ : ℝ → ℝ} (hσ : IsCollarProfile c σ) {η : ℝ}
    (hη : 0 < η) : ∃ m > 0, ∀ t, 0 ≤ t → t < m →
      ∃ r, 0 ≤ r ∧ r < η ∧ BordismB.collarProfile r = t ∧ σ r = t := by
  obtain ⟨η', hη', h⟩ := hσ.exists_eq
  set e := min η η'
  have he : 0 < e := lt_min hη hη'
  have hm : e / (1 + 2 * e) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨e / (1 + 2 * e), by positivity, fun t ht htm => ?_⟩
  have h2 : 0 < 1 - 2 * t := by linarith
  have hte : t * (1 + 2 * e) < e := (lt_div_iff₀ (by linarith)).1 htm
  have hr : t / (1 - 2 * t) < e := by
    rw [div_lt_iff₀ h2]
    linarith
  have hr0 : 0 ≤ t / (1 - 2 * t) := div_nonneg ht h2.le
  have hp : BordismB.collarProfile (t / (1 - 2 * t)) = t := by
    rw [BordismB.collarProfile]
    have h3 : 1 + 2 * (t / (1 - 2 * t)) = 1 / (1 - 2 * t) := by
      rw [eq_div_iff h2.ne', add_mul, mul_assoc, div_mul_cancel₀ _ h2.ne']
      ring
    rw [h3, div_div_div_cancel_right₀ h2.ne', div_one]
  exact ⟨_, hr0, hr.trans_le (min_le_left _ _), hp,
    (h _ hr0 (hr.trans_le (min_le_right _ _))).trans hp⟩

/-- The condition on a map of squares that it carries the collars to collars. -/
def RespectsCollars (ψ : Square S → Square S') : Prop :=
  ∃ η : ℝ, 0 < η ∧
    (∀ p, p.1.1 0 < η → ψ (squareSourceCollar S p) = squareSourceCollar S' p) ∧
    (∀ p, p.1.1 0 < η → ψ (squareTargetCollar S p) = squareTargetCollar S' p) ∧
    (∀ p, p.1.1 0 < η → ψ (squareInCollar S p) = squareInCollar S' p) ∧
    ∀ p, p.1.1 0 < η → ψ (squareOutCollar S p) = squareOutCollar S' p

/-- A map of squares which respects the collars fixes the points near the edges. -/
theorem RespectsCollars.exists_eqOn {ψ : Square S → Square S'} (hψ : RespectsCollars ψ) :
    ∃ m > 0, m ≤ squareWidth S ∧ m ≤ squareWidth S' ∧
      ∀ k, squareVal k ∈ nearEdges m → squareVal (ψ k) = squareVal k := by
  obtain ⟨η, hη, hs, ht, hi, ho⟩ := hψ
  obtain ⟨m₁, hm₁, h₁⟩ := (isCollarProfile_square S).exists_apply_eq hη
  obtain ⟨η', hη', h'⟩ := (isCollarProfile_square S').exists_eq
  obtain ⟨m₂, hm₂, h₂⟩ := (isCollarProfile_square S).exists_apply_eq (lt_min hη hη')
  refine ⟨min (min m₁ m₂) (min (squareWidth S) (squareWidth S')),
    lt_min (lt_min hm₁ hm₂) (lt_min (squareWidth_pos S) (squareWidth_pos S')),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    fun k hk => ?_⟩
  have key : ∀ t, 0 ≤ t → t < min (min m₁ m₂) (min (squareWidth S) (squareWidth S')) →
      t < squareWidth S ∧ ∃ p : EuclideanHalfSpace 1, p.1 0 < η ∧
        squareProfile S (halfLineCoord p) = t ∧ squareProfile S' (halfLineCoord p) = t := by
    intro t ht htm
    refine ⟨htm.trans_le ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    obtain ⟨r, hr, hrη, hp, hσ⟩ :=
      h₂ t ht (htm.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hc : halfLineCoord (halfLineMk r) = r := by simp [halfLineCoord, halfLineMk, hr]
    refine ⟨halfLineMk r, ?_, ?_, ?_⟩
    · show halfLineCoord (halfLineMk r) < η
      rw [hc]
      exact hrη.trans_le (min_le_left _ _)
    · rw [hc, hσ]
    · rw [hc, h' r hr (hrη.trans_le (min_le_right _ _)), hp]
  obtain ⟨-, ⟨hk0, hk1⟩, ⟨hk0', hk1'⟩, -⟩ := squareVal_mem k
  rcases hk with hk | hk | hk | hk
  · obtain ⟨hw, p, hp, he, he'⟩ := key _ hk0 hk
    obtain ⟨-, z, hz⟩ := square_product_bottom S k hw
    have hkc : squareSourceCollar S (p, z) = k :=
      isSmoothDomain_squareVal.injective (Prod.ext he hz)
    rw [← hkc, hs _ hp]
    exact Prod.ext (he'.trans he.symm) rfl
  · obtain ⟨hw, p, hp, he, he'⟩ := key _ (sub_nonneg.2 hk1)
      (show 1 - (squareVal k).1 < _ by linarith)
    obtain ⟨-, z, hz⟩ := square_product_top S k hw
    have hkc : squareTargetCollar S (p, z) = k := by
      refine isSmoothDomain_squareVal.injective (Prod.ext ?_ hz)
      show 1 - squareProfile S (halfLineCoord p) = (squareVal k).1
      rw [he]
      ring
    rw [← hkc, ht _ hp]
    refine Prod.ext ?_ rfl
    show 1 - squareProfile S' (halfLineCoord p) = 1 - squareProfile S (halfLineCoord p)
    rw [he, he']
  · obtain ⟨hw, p, hp, he, he'⟩ := key _ hk0' hk
    obtain ⟨-, z, hz⟩ := square_product_left S k hw
    have hkc : squareInCollar S (p, z) = k := by
      refine isSmoothDomain_squareVal.injective ((swapLine BordismAmbient).symm.injective ?_)
      exact Prod.ext he hz
    rw [← hkc, hi _ hp]
    show swapLine BordismAmbient (squareProfile S' _, sideVal X z) =
      swapLine BordismAmbient (squareProfile S _, sideVal X z)
    rw [he, he']
  · obtain ⟨hw, p, hp, he, he'⟩ := key _ (sub_nonneg.2 hk1')
      (show 1 - (squareVal k).2.1 < _ by linarith)
    obtain ⟨-, z, hz⟩ := square_product_right S k hw
    have hkc : squareOutCollar S (p, z) = k := by
      refine isSmoothDomain_squareVal.injective
        (((reflectLine (ℝ × BordismAmbient)).trans (swapLine BordismAmbient)).symm.injective ?_)
      exact (Homeomorph.symm_apply_apply _ _).trans (Prod.ext he hz)
    rw [← hkc, ho _ hp]
    show swapLine BordismAmbient
        (reflectLine (ℝ × BordismAmbient) (squareProfile S' _, sideVal Y z)) =
      swapLine BordismAmbient
        (reflectLine (ℝ × BordismAmbient) (squareProfile S _, sideVal Y z))
    rw [he, he']

open scoped Classical in
/-- A map of squares prolonged by the identity to the ambient space. -/
def extendSquare (ψ : Square S → Square S') (q : SurfaceAmbient) : SurfaceAmbient :=
  if h : q ∈ squareSet S then squareVal (ψ ⟨q, h⟩) else q

/-- On a square the prolongation is the map of squares. -/
theorem extendSquare_squareVal (ψ : Square S → Square S') (k : Square S) :
    extendSquare ψ (squareVal k) = squareVal (ψ k) :=
  dif_pos _

/-- Off the square the prolongation is the identity. -/
theorem extendSquare_of_notMem (ψ : Square S → Square S') {q : SurfaceAmbient}
    (h : q ∉ squareSet S) : extendSquare ψ q = q :=
  dif_neg h

/-- The normalised surfaces of two 2-bordisms agree near the edges. -/
theorem agreeOn_nearEdges {m : ℝ} (hm : m ≤ squareWidth S) (hm' : m ≤ squareWidth S') :
    AgreeOn (nearEdges m) (normaliseSurface S).toSubmanifold
      (normaliseSurface S').toSubmanifold := by
  rintro q (hq | hq | hq | hq)
  · exact ((agreeOn_square_bottom S).mono fun x (hx : x.1 < m) => hx.trans_le hm).trans
      ((agreeOn_square_bottom S').mono fun x (hx : x.1 < m) => hx.trans_le hm').symm q hq
  · exact ((agreeOn_square_top S).mono fun x (hx : 1 - m < x.1) =>
        show 1 - squareWidth S < x.1 by linarith).trans
      ((agreeOn_square_top S').mono fun x (hx : 1 - m < x.1) =>
        show 1 - squareWidth S' < x.1 by linarith).symm q hq
  · exact ((agreeOn_square_left S).mono fun x (hx : x.2.1 < m) => hx.trans_le hm).trans
      ((agreeOn_square_left S').mono fun x (hx : x.2.1 < m) => hx.trans_le hm').symm q hq
  · exact ((agreeOn_square_right S).mono fun x (hx : 1 - m < x.2.1) =>
        show 1 - squareWidth S < x.2.1 by linarith).trans
      ((agreeOn_square_right S').mono fun x (hx : 1 - m < x.2.1) =>
        show 1 - squareWidth S' < x.2.1 by linarith).symm q hq

/-- The set of points near the edges is open. -/
theorem isOpen_nearEdges (m : ℝ) : IsOpen (nearEdges m) := by
  have h1 : Continuous fun q : SurfaceAmbient => q.1 := continuous_fst
  have h2 : Continuous fun q : SurfaceAmbient => q.2.1 := continuous_fst.comp continuous_snd
  exact (isOpen_lt h1 continuous_const).union ((isOpen_lt continuous_const h1).union
    ((isOpen_lt h2 continuous_const).union (isOpen_lt continuous_const h2)))

/-- Outside the unit square one is near the edges. -/
theorem mem_nearEdges_of_notMem_squareSet {m : ℝ} (hm : 0 < m) {q : SurfaceAmbient}
    (hq : q ∈ (normaliseSurface S).toSubmanifold.carrier) (h : q ∉ squareSet S) :
    q ∈ nearEdges m := by
  by_contra hn
  simp only [nearEdges, mem_ofPred_eq, not_or, not_lt] at hn
  exact h ⟨hq, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, trivial⟩

variable {ψ : Square S → Square S'} {m : ℝ}

/-- The prolongation is the identity near the edges. -/
theorem eqOn_extendSquare (hψ : ∀ k, squareVal k ∈ nearEdges m → squareVal (ψ k) = squareVal k) :
    EqOn (extendSquare ψ) id (nearEdges m) := fun q hq => by
  by_cases h : q ∈ squareSet S
  · exact (dif_pos h).trans (hψ ⟨q, h⟩ hq)
  · exact extendSquare_of_notMem ψ h

/-- The prolongation maps the normalised surface into the other. -/
theorem mapsTo_extendSquare (hm : 0 < m) (hS : m ≤ squareWidth S) (hS' : m ≤ squareWidth S') :
    MapsTo (extendSquare ψ) (normaliseSurface S).toSubmanifold.carrier
      (normaliseSurface S').toSubmanifold.carrier := fun q hq => by
  by_cases h : q ∈ squareSet S
  · rw [extendSquare, dif_pos h]
    exact (squareVal_mem _).1
  · rw [extendSquare_of_notMem ψ h]
    exact (agreeOn_nearEdges hS hS' q (mem_nearEdges_of_notMem_squareSet hm hq h)).1.1 hq

/-- The prolongations of mutually inverse maps of squares are mutually inverse. -/
theorem leftInvOn_extendSquare {φ : Square S' → Square S} (hinv : LeftInverse φ ψ) :
    LeftInvOn (extendSquare φ) (extendSquare ψ) (normaliseSurface S).toSubmanifold.carrier :=
  fun q hq => by
  by_cases h : q ∈ squareSet S
  · obtain ⟨k, rfl⟩ : ∃ k : Square S, squareVal k = q := ⟨⟨q, h⟩, rfl⟩
    rw [extendSquare_squareVal, extendSquare_squareVal, hinv]
  · rw [extendSquare_of_notMem ψ h]
    exact extendSquare_of_notMem φ fun h' => h ⟨hq, h'.2⟩

open scoped Classical in
/-- Near a point off the edges the inclusion of the normalised surface comes from a map into the
square, and the prolongation is read through it. -/
theorem exists_lift_square (hm : 0 < m) {x : (normaliseSurface S).toSubmanifold.Space}
    (hx : (normaliseSurface S).toSubmanifold.incl x ∉ nearEdges m) :
    ∃ j : (normaliseSurface S).toSubmanifold.Space → Square S,
      ContMDiffAt (𝓡 2) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ j x ∧
        squareVal ∘ j =ᶠ[𝓝 x] (normaliseSurface S).toSubmanifold.incl ∧
          extendSquare ψ ∘ (normaliseSurface S).toSubmanifold.incl =ᶠ[𝓝 x] squareVal ∘ ψ ∘ j := by
  simp only [nearEdges, mem_ofPred_eq, not_or, not_lt] at hx
  set U : Set (normaliseSurface S).toSubmanifold.Space := (normaliseSurface S).toSubmanifold.incl ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ univ))
  have hU : IsOpen U :=
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)).preimage (normaliseSurface S).toSubmanifold.isEmbedding_incl.continuous
  have hxU : x ∈ U :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, trivial⟩
  have hmem : ∀ z ∈ U, (normaliseSurface S).toSubmanifold.incl z ∈ squareSet S := fun z hz =>
    ⟨(normaliseSurface S).toSubmanifold.incl_mem z, Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2.1, trivial⟩
  set j : (normaliseSurface S).toSubmanifold.Space → Square S := fun z =>
    if h : (normaliseSurface S).toSubmanifold.incl z ∈ squareSet S then ⟨(normaliseSurface S).toSubmanifold.incl z, h⟩ else ⟨(normaliseSurface S).toSubmanifold.incl x, hmem x hxU⟩
  have hj : ∀ z ∈ U, squareVal (j z) = (normaliseSurface S).toSubmanifold.incl z := fun z hz => by
    have h : j z = (⟨(normaliseSurface S).toSubmanifold.incl z, hmem z hz⟩ : Square S) :=
      dif_pos (hmem z hz)
    rw [h]
    rfl
  refine ⟨j, (isSmoothDomain_squareVal.contMDiffOn_of_comp hU
    ((normaliseSurface S).toSubmanifold.contMDiff_incl.contMDiffOn.congr hj)).contMDiffAt (hU.mem_nhds hxU),
    eventually_of_mem (hU.mem_nhds hxU) hj, eventually_of_mem (hU.mem_nhds hxU) fun z hz => ?_⟩
  show extendSquare ψ ((normaliseSurface S).toSubmanifold.incl z) = squareVal (ψ (j z))
  rw [← hj z hz, extendSquare_squareVal]

/-- The prolongation of a smooth map of squares which fixes the points near the edges is smooth on
the normalised surface. -/
theorem contDiffOn_extendSquare (hψs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ ψ)
    (hm : 0 < m) (hψ : ∀ k, squareVal k ∈ nearEdges m → squareVal (ψ k) = squareVal k) :
    ContDiffOn ℝ ∞ (extendSquare ψ) (normaliseSurface S).toSubmanifold.carrier := by
  set P := (normaliseSurface S).toSubmanifold
  refine P.contDiffOn_of_comp_incl fun x => ?_
  by_cases hx : P.incl x ∈ nearEdges m
  · exact (P.contMDiff_incl x).congr_of_eventuallyEq
      (eventually_of_mem (((isOpen_nearEdges m).preimage P.isEmbedding_incl.continuous).mem_nhds hx)
        fun z hz => eqOn_extendSquare hψ hz)
  · obtain ⟨j, hj, -, he⟩ := exists_lift_square (ψ := ψ) hm hx
    exact ((isSmoothDomain_squareVal.contMDiff _).comp x ((hψs _).comp x hj)).congr_of_eventuallyEq
      he

/-- The differential of a map of normalised surfaces with an inverse carries frames to frames. -/
theorem isTangentFrame_fderivWithin {P P' : SignedSubmanifold ε 2 SurfaceAmbient}
    {f g : SurfaceAmbient → SurfaceAmbient} (hf : ContDiffOn ℝ ∞ f P.carrier)
    (hg : ContDiffOn ℝ ∞ g P'.carrier) (hmaps : MapsTo f P.carrier P'.carrier)
    (hgf : LeftInvOn g f P.carrier) {p : SurfaceAmbient} {v : Fin 2 → SurfaceAmbient}
    (hv : IsTangentFrame P.carrier p v) :
    IsTangentFrame P'.carrier (f p) (fderivWithin ℝ f P.carrier p ∘ v) := by
  obtain ⟨hp, hli, hspan⟩ := hv
  have hback : fderivWithin ℝ g P'.carrier (f p) ∘ (fderivWithin ℝ f P.carrier p ∘ v) = v :=
    funext fun i => by
      rw [comp_apply, comp_apply, ← fderivWithin_comp_apply (hg.differentiableOn (by simp) _
        (hmaps hp)) (hf.differentiableOn (by simp) _ hp) hmaps (hspan i)]
      exact fderivWithin_apply_of_eventuallyEq_id
        (eventually_of_mem self_mem_nhdsWithin fun z hz => hgf hz) (hgf hp) (hspan i)
  refine ⟨hmaps hp, ?_, fun i => ?_⟩
  · refine LinearIndependent.of_comp (fderivWithin ℝ g P'.carrier (f p)).toLinearMap ?_
    rw [ContinuousLinearMap.coe_coe, hback]
    exact hli
  · obtain ⟨w, hw⟩ := P.exists_tangentMap_eq (p := P.point p hp) (hspan i)
    rw [comp_apply, ← hw]
    have h := fderivWithin_comp_tangentMap (M' := P') hf
      (g := fun z => P'.point (f (P.incl z)) (hmaps (P.incl_mem z))) (fun _ => rfl)
      (P.point p hp) w
    show fderivWithin ℝ f P.carrier (P.incl (P.point p hp)) (P.tangentMap (P.point p hp) w) ∈ _
    rw [h]
    exact P'.tangentMap_mem_span (P'.point (f p) (hmaps hp)) _

/-- Maps of normalised surfaces fixed near the edges are signed maps when they keep the signs off
the edges. -/
theorem isSignedMap_extendSquare (hm : 0 < m) (hS : m ≤ squareWidth S) (hS' : m ≤ squareWidth S')
    (hψs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ ψ)
    (hψ : ∀ k, squareVal k ∈ nearEdges m → squareVal (ψ k) = squareVal k)
    (hsign : ∀ p v a, p ∉ nearEdges m → (normaliseSurface S).toSubmanifold.HasSign p v a →
      (normaliseSurface S').toSubmanifold.HasSign (extendSquare ψ p)
        (fderivWithin ℝ (extendSquare ψ) (normaliseSurface S).toSubmanifold.carrier p ∘ v) a) :
    IsSignedMap (extendSquare ψ) (normaliseSurface S).toSubmanifold
      (normaliseSurface S').toSubmanifold := by
  refine ⟨mapsTo_extendSquare hm hS hS', contDiffOn_extendSquare hψs hm hψ, fun p v a h => ?_⟩
  by_cases hp : p ∈ nearEdges m
  · have hfp : extendSquare ψ p = p := eqOn_extendSquare hψ hp
    have hd : fderivWithin ℝ (extendSquare ψ) (normaliseSurface S).toSubmanifold.carrier p ∘ v = v :=
      funext fun i => fderivWithin_apply_of_eventuallyEq_id
        (eventually_of_mem (mem_nhdsWithin_of_mem_nhds ((isOpen_nearEdges m).mem_nhds hp))
          (eqOn_extendSquare hψ)) hfp
        (((normaliseSurface S).toSubmanifold.isTangentFrame h).2.2 i)
    rw [hfp, hd]
    exact ((agreeOn_nearEdges hS hS' p hp).2 v a).1 h
  · exact hsign p v a hp h

/-- Diffeomorphic normalised surfaces, relative to the points near the edges, come from equivalent
2-bordisms. -/
theorem isEquivalent_of_isDiffeomorphicRel (hm : 0 < m)
    (h : IsDiffeomorphicRel (nearEdges m) (normaliseSurface S).toSubmanifold
      (normaliseSurface S').toSubmanifold) : S.IsEquivalent S' := by
  obtain ⟨R₁, hR₁⟩ := exists_isBoxed S
  obtain ⟨R₂, hR₂⟩ := exists_isBoxed S'
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.1
    (Real.tendsto_sigmoid_atTop.eventually (eventually_gt_nhds (show 1 - m < 1 by linarith)))
  obtain ⟨R₄, hR₄⟩ := eventually_atBot.1
    (Real.tendsto_sigmoid_atBot.eventually (eventually_lt_nhds hm))
  set R := max (max R₁ R₂) (max R₃ (-R₄))
  have hS : IsBoxed S R := hR₁.mono ((le_max_left _ _).trans (le_max_left _ _))
  have hS' : IsBoxed S' R := hR₂.mono ((le_max_right _ _).trans (le_max_left _ _))
  have hR : 1 ≤ R := hS.one_le
  obtain ⟨E, hE⟩ := exists_isNormaliser (R + 1)
  rw [normaliseSurface_eq hS hE le_rfl, normaliseSurface_eq hS' hE le_rfl] at h
  set e := hE.squareMap BordismAmbient
  set G := Retractable.ofHomeomorph e hE.contDiff_squareMap hE.contDiff_squareMap_symm
  have hhi : ∀ {s}, R < s → 1 - m < hE.homeo s := fun {s} hs => by
    have h1 := (hE.lt_symm_iff (s := R) (τ := hE.homeo s) ⟨by linarith, by linarith⟩).1
      (by rwa [Homeomorph.symm_apply_apply])
    exact (hR₃ R ((le_max_left _ _).trans (le_max_right _ _))).trans h1
  have hlo : ∀ {s}, s < -R → hE.homeo s < m := fun {s} hs => by
    have h1 := (hE.symm_lt_iff (s := -R) (τ := hE.homeo s) ⟨by linarith, by linarith⟩).1
      (by rwa [Homeomorph.symm_apply_apply])
    exact h1.trans (hR₄ (-R) (neg_le.1 ((le_max_right _ _).trans (le_max_right _ _))))
  have hout : ∀ q ∈ Canon.TwoBordism.exterior R, e q ∈ nearEdges m := by
    rintro q (hq | hq)
    · rcases lt_abs.1 hq with hq | hq
      · exact Or.inr (Or.inl (hhi hq))
      · exact Or.inl (hlo (lt_neg.1 hq))
    · rcases lt_abs.1 hq with hq | hq
      · exact Or.inr (Or.inr (Or.inr (hhi hq)))
      · exact Or.inr (Or.inr (Or.inl (hlo (lt_neg.1 hq))))
  obtain ⟨f, g, hf, hg, hgf, hfg, hfF, hgF⟩ := h
  have hsub : ∀ T : Canon.TwoBordism M N, T.toSubmanifold.carrier ⊆ G.source :=
    fun T => subset_univ T.toSubmanifold.carrier
  have hmem : ∀ (T : Canon.TwoBordism M N) {q}, q ∈ T.toSubmanifold.carrier →
      e q ∈ (hE.surface T).carrier := fun T {q} hq =>
    (isSignedMap_map G (hsub T)).1 hq
  refine ⟨R, e.symm ∘ f ∘ e, e.symm ∘ g ∘ e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isSignedMap_map_inv G (hsub S')).comp (hf.comp (isSignedMap_map G (hsub S)))
  · exact (isSignedMap_map_inv G (hsub S)).comp (hg.comp (isSignedMap_map G (hsub S')))
  · intro q hq
    simp [hgf (hmem S hq)]
  · intro q hq
    simp [hfg (hmem S' hq)]
  · rintro q ⟨hq, hqF⟩
    simp [hfF ⟨hmem S hq, hout q hqF⟩]
  · rintro q ⟨hq, hqF⟩
    simp [hgF ⟨hmem S' hq, hout q hqF⟩]

/-- With one sign equivalent squares come from equivalent 2-bordisms. -/
theorem isEquivalent_of_equiv_square [Subsingleton ε] (h : (square S).Equiv (square S')) :
    S.IsEquivalent S' := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨m, hm, hS, hS', hfix⟩ := RespectsCollars.exists_eqOn (ψ := ⇑ψ) hψ
  have hfix' : ∀ k, squareVal k ∈ nearEdges m → squareVal (ψ.symm k) = squareVal k := by
    intro k hk
    have hq := (agreeOn_nearEdges hS hS' _ hk).1.2 (squareVal_mem k).1
    have hk' : ψ ⟨squareVal k, hq, (squareVal_mem k).2⟩ = k :=
      isSmoothDomain_squareVal.injective (hfix _ hk)
    exact congrArg squareVal ((congrArg ψ.symm hk').symm.trans (ψ.symm_apply_apply _))
  have hgf := leftInvOn_extendSquare (ψ := ⇑ψ) (φ := ⇑ψ.symm) ψ.symm_apply_apply
  have hfg := leftInvOn_extendSquare (ψ := ⇑ψ.symm) (φ := ⇑ψ) ψ.apply_symm_apply
  have hf := contDiffOn_extendSquare ψ.contMDiff hm hfix
  have hg := contDiffOn_extendSquare ψ.symm.contMDiff hm hfix'
  have hsame : ∀ (P : SignedSubmanifold ε 2 SurfaceAmbient) p w a,
      IsTangentFrame P.carrier p w → P.HasSign p w a := fun P p w a hw => by
    obtain ⟨b, hb, -⟩ := P.existsUnique_hasSign hw
    rwa [Subsingleton.elim a b]
  refine isEquivalent_of_isDiffeomorphicRel hm ⟨_, _,
    isSignedMap_extendSquare hm hS hS' ψ.contMDiff hfix fun p v a _ hv => hsame _ _ _ _ ?_,
    isSignedMap_extendSquare hm hS' hS ψ.symm.contMDiff hfix' fun p v a _ hv => hsame _ _ _ _ ?_,
    hgf, hfg, (eqOn_extendSquare hfix).mono inter_subset_right,
    (eqOn_extendSquare hfix').mono inter_subset_right⟩
  · exact isTangentFrame_fderivWithin hf hg (mapsTo_extendSquare hm hS hS') hgf
      ((normaliseSurface S).toSubmanifold.isTangentFrame hv)
  · exact isTangentFrame_fderivWithin hg hf (mapsTo_extendSquare hm hS' hS) hfg
      ((normaliseSurface S').toSubmanifold.isTangentFrame hv)

/-- With one sign the class of the square determines the 2-cell. -/
theorem squareClass_injective [Subsingleton ε] :
    Injective (squareClass (M := M) (N := N)) := by
  intro a b h
  obtain ⟨A, rfl⟩ := a.exists_rep
  obtain ⟨B, rfl⟩ := b.exists_rep
  exact TwoCell.mk_eq_mk_iff.2
    (isEquivalent_of_equiv_square (Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.1 h))

section Oriented

variable {X Y : BordismPoints ℤˣ} {M N : MooreBordism X Y} {S S' : Canon.TwoBordism M N}
  {ψ : Square S → Square S'} {m : ℝ}

/-- An orientation preserving map of squares keeps the signs off the edges. -/
theorem hasSign_extendSquare (hm : 0 < m) (hS : m ≤ squareWidth S) (hS' : m ≤ squareWidth S')
    (hψs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ ψ)
    (hψo : (squareOrientation S).Preserves (squareOrientation S') ψ)
    (hψ : ∀ k, squareVal k ∈ nearEdges m → squareVal (ψ k) = squareVal k)
    {φ : Square S' → Square S}
    (hφs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ φ)
    (hφ : ∀ k, squareVal k ∈ nearEdges m → squareVal (φ k) = squareVal k)
    (hinv : LeftInverse φ ψ) (p : SurfaceAmbient) (v : Fin 2 → SurfaceAmbient) (a : ℤˣ)
    (hp : p ∉ nearEdges m) (hv : (normaliseSurface S).toSubmanifold.HasSign p v a) :
    (normaliseSurface S').toSubmanifold.HasSign (extendSquare ψ p)
      (fderivWithin ℝ (extendSquare ψ) (normaliseSurface S).toSubmanifold.carrier p ∘ v) a := by
  set P := (normaliseSurface S).toSubmanifold
  set P' := (normaliseSurface S').toSubmanifold
  have hframe := P.isTangentFrame hv
  have hf := contDiffOn_extendSquare hψs hm hψ
  have hmaps := mapsTo_extendSquare (ψ := ψ) hm hS hS'
  have hframe' := isTangentFrame_fderivWithin hf (contDiffOn_extendSquare hφs hm hφ) hmaps
    (leftInvOn_extendSquare hinv) hframe
  obtain ⟨hq, hli, hspan⟩ := hframe
  obtain ⟨x, rfl⟩ : ∃ x : P.Space, P.incl x = p := ⟨P.point p hq, rfl⟩
  set g : P.Space → P'.Space := fun z => P'.point (extendSquare ψ (P.incl z)) (hmaps (P.incl_mem z))
  have hgs : ContMDiff (𝓡 2) (𝓡 2) ∞ g := P'.contMDiff_of_incl (P.contMDiff_comp_incl hf)
  obtain ⟨j, hj, hval, he⟩ := exists_lift_square (ψ := ψ) hm hp
  -- the map of spaces preserves orientations at `x`
  have hjo : (Manifold.Orientation.ofOther P.orientation).PreservesAt (squareOrientation S) j x := by
    refine preservesAt_square (f := j) (q := x) (hj.mdifferentiableAt (by simp)) ?_
    exact (Manifold.Orientation.preservesAt_id _ x).congr_of_eventuallyEq
      (hval.mono fun z hz =>
        (P.incl_injective (a₁ := squarePoint (j z)) (a₂ := z) hz).symm)
  have hgo : (Manifold.Orientation.ofOther P.orientation).PreservesAt
      (Manifold.Orientation.ofOther P'.orientation) g x := by
    refine (Manifold.Orientation.PreservesAt.comp (f := ψ ∘ j) (x := x)
      (Manifold.Orientation.preserves_comap _ _ (contMDiff_squarePoint.of_le (by simp))
        bijective_mfderiv_squarePoint (ψ (j x)))
      (Manifold.Orientation.PreservesAt.comp (hψo (j x)) hjo
        ((hψs _).mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)))
      ((contMDiff_squarePoint _).mdifferentiableAt (by simp))
      (((hψs _).comp x hj).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    exact he.mono fun z hz => P'.incl_injective hz.symm
  -- the frame as the image of a frame of Euclidean space
  choose u hu using fun i => P.exists_tangentMap_eq (p := x) (hspan i)
  have hu' : LinearIndependent ℝ u := LinearIndependent.of_comp (P.tangentMap x).toLinearMap
    (by rwa [show ⇑(P.tangentMap x).toLinearMap ∘ u = v from funext hu])
  set b := basisOfLinearIndependentOfCardEqFinrank hu' (by simp)
  have hb : ⇑b = u := coe_basisOfLinearIndependentOfCardEqFinrank hu' _
  obtain ⟨s, hs, hsv⟩ := exists_hasSign_of_preservesAt (g := (id : P.Space → P.Space)) (q := x)
    mdifferentiableAt_id finrank_euclideanSpace_fin (P.injective_tangentMap x) b
    (Manifold.Orientation.preservesAt_id _ x)
  have hid : (fun i => differential (𝓡 2) 𝓘(ℝ, SurfaceAmbient) (P.incl ∘ id) x (b i)) = v :=
    funext fun i => by
      rw [hb]
      exact hu i
  rw [hid] at hsv
  obtain rfl : s = a := hasSign_unique hsv hv
  have heq : (fun i => differential (𝓡 2) 𝓘(ℝ, SurfaceAmbient) (P'.incl ∘ g) x (b i)) =
      fderivWithin ℝ (extendSquare ψ) P.carrier (P.incl x) ∘ v := funext fun i => by
    rw [comp_apply, hb, ← hu i, fderivWithin_tangentMap hf]
    rfl
  have h := hasSign_of_preservesAt ((hgs x).mdifferentiableAt (by simp))
    finrank_euclideanSpace_fin b hs (heq ▸ hframe') hgo
  rw [heq] at h
  exact h

/-- Equivalent oriented squares come from equivalent 2-bordisms. -/
theorem isEquivalent_of_equiv_orientedSquare
    (h : (orientedSquare S).Equiv (orientedSquare S')) : S.IsEquivalent S' := by
  obtain ⟨χ, hχo, hχ⟩ := h
  obtain ⟨m, hm, hS, hS', hfix⟩ := RespectsCollars.exists_eqOn (ψ := ⇑χ) hχ
  have hfix' : ∀ k, squareVal k ∈ nearEdges m → squareVal (χ.symm k) = squareVal k := by
    intro k hk
    have hq := (agreeOn_nearEdges hS hS' _ hk).1.2 (squareVal_mem k).1
    have hk' : χ ⟨squareVal k, hq, (squareVal_mem k).2⟩ = k :=
      isSmoothDomain_squareVal.injective (hfix _ hk)
    exact congrArg squareVal ((congrArg χ.symm hk').symm.trans (χ.symm_apply_apply _))
  have hχo' : (squareOrientation S').Preserves (squareOrientation S) χ.symm := fun k => by
    refine Manifold.Orientation.PreservesAt.of_comp_left (hχo (χ.symm k)) ?_
      ((χ.contMDiff _).mdifferentiableAt (by simp))
      ((χ.symm.contMDiff _).mdifferentiableAt (by simp))
    exact (Manifold.Orientation.preservesAt_id _ k).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (χ.apply_symm_apply z).symm)
  exact isEquivalent_of_isDiffeomorphicRel hm ⟨_, _,
    isSignedMap_extendSquare hm hS hS' χ.contMDiff hfix
      (hasSign_extendSquare hm hS hS' χ.contMDiff hχo hfix χ.symm.contMDiff hfix'
        χ.symm_apply_apply),
    isSignedMap_extendSquare hm hS' hS χ.symm.contMDiff hfix'
      (hasSign_extendSquare hm hS' hS χ.symm.contMDiff hχo' hfix' χ.contMDiff hfix
        χ.apply_symm_apply),
    leftInvOn_extendSquare χ.symm_apply_apply, leftInvOn_extendSquare χ.apply_symm_apply,
    (eqOn_extendSquare hfix).mono inter_subset_right,
    (eqOn_extendSquare hfix').mono inter_subset_right⟩

/-- The oriented class of the square determines the 2-cell. -/
theorem orientedSquareClass_injective :
    Injective (orientedSquareClass (M := M) (N := N)) := by
  intro a b h
  obtain ⟨A, rfl⟩ := a.exists_rep
  obtain ⟨B, rfl⟩ := b.exists_rep
  exact TwoCell.mk_eq_mk_iff.2
    (isEquivalent_of_equiv_orientedSquare (BordismB.TwoBordism.Class.mk_eq_mk_iff.1 h))

end Oriented

end Bridge.Bord2
