/-
What a homeomorphism does to the group of a Seifert fibration over a triangle.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseIso
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverDegree
import Canon.Lemmas.NormalSurfaces.SeifertClass.InvariantsUpToSign
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedCoverMap
import Canon.Lemmas.NormalSurfaces.SeifertClass.Transfer
import Canon.Lemmas.Topology.PlanarRotation
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ModelTransport

/-!
# The values of homeomorphisms over a triangle

Over the sphere with cone points a positive homeomorphism permutes the conjugacy classes of the
cones, keeping their pairs, and raises all of them and the fibre to one power `±1`; this is its
value. When an automorphism of the base group that keeps each class of a cone is inner, two
homeomorphisms of one value differ by one inducing the identity, and one inducing the identity
has a lift to the cover that commutes with the deck group and winds once at infinity.

## Main results

* `Manifold3.SeifertIsotopy.exists_hasValue`
* `Manifold3.SeifertIsotopy.induces_id_of_hasValue`
* `Manifold3.SeifertIsotopy.exists_commuting_lift`
-/

open Set NormalSurfaces.SeifertClass Canon
open scoped Manifold

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {r : ℕ}
  {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- The sphere has no orientation reversing generator. -/
theorem orbifoldSign_sphere (q : OrbifoldGroup true 0 α) : orbifoldSign true 0 α q = 1 := by
  have h : orbifoldSign true 0 α = 1 := PresentedGroup.ext fun a => by
    rcases a with i | p
    · simp [orbifoldSign, baseSign]
    · exact p.1.elim0
  rw [h, MonoidHom.one_apply]

/-- Over the sphere the fibre is central. -/
theorem commute_fibre (x : SeifertGroup true 0 α β b) :
    x * PresentedGroup.of none * x⁻¹ = (PresentedGroup.of none : SeifertGroup true 0 α β b) := by
  rw [conj_fibre, orbifoldSign_sphere]
  simp

/-- The relation at a cone. -/
theorem cone_pow_eq (i : Fin r) :
    (PresentedGroup.of (some (cone i)) : SeifertGroup true 0 α β b) ^ α i =
      PresentedGroup.of none ^ (-β i) := by
  have h := PresentedGroup.one_of_mem (rels := seifertRels true 0 α β b)
    (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  rw [map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg] at h
  simpa [coneWord, liftWord, PresentedGroup.of, fibreGen] using h

/-- An automorphism that fixes the fibre and is inner on the base group is inner. -/
theorem exists_conj_of_baseEquiv (hα : ∀ i, α i ≠ 0)
    (hh : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup true 0 α β b))
    (ψ : SeifertGroup true 0 α β b ≃* SeifertGroup true 0 α β b)
    (hψ : ψ (PresentedGroup.of none) = PresentedGroup.of none) {u : OrbifoldGroup true 0 α}
    (hu : ∀ x, toOrbifold true 0 α β b (ψ x) = u * toOrbifold true 0 α β b x * u⁻¹) :
    ∃ U, ∀ x, ψ x = U * x * U⁻¹ := by
  obtain ⟨U, rfl⟩ := toOrbifold_surjective (β := β) (b := b) u
  refine ⟨U, fun x => ?_⟩
  suffices key : (MulAut.conj U⁻¹).toMonoidHom.comp ψ.toMonoidHom = MonoidHom.id _ by
    have := DFunLike.congr_fun key x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      MonoidHom.id_apply, inv_inv] at this
    calc ψ x = U * (U⁻¹ * ψ x * U) * U⁻¹ := by group
      _ = _ := by rw [this]
  refine PresentedGroup.ext fun a => ?_
  rcases a with _ | i | p
  · have := commute_fibre (β := β) (b := b) U⁻¹
    simpa [hψ] using this
  · set c := (PresentedGroup.of (some (cone i)) : SeifertGroup true 0 α β b) with hc
    have hmem : c⁻¹ * (U⁻¹ * ψ c * U) ∈ (toOrbifold true 0 α β b).ker := by
      rw [MonoidHom.mem_ker]
      simp only [map_mul, map_inv, hu]
      group
    rw [ker_toOrbifold] at hmem
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hmem
    have hcomm : Commute c (PresentedGroup.of none ^ n) := by
      refine Commute.zpow_right ?_ n
      rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul]
      exact commute_fibre c
    have hpow : (U⁻¹ * ψ c * U) ^ α i = c ^ α i := by
      have := congrArg (fun z => U⁻¹ * z * U) (congrArg ψ (cone_pow_eq (β := β) (b := b) i))
      simp only [map_pow, map_zpow, hψ, ← hc] at this
      rw [show U⁻¹ * ψ c * U = U⁻¹ * ψ c * U⁻¹⁻¹ by group, conj_pow, inv_inv, this, cone_pow_eq,
        ← inv_inv U, inv_inv U⁻¹, ← conj_zpow, commute_fibre]
    rw [eq_inv_mul_iff_mul_eq] at hn
    rw [← hn, hcomm.mul_pow, mul_eq_left, ← zpow_natCast, ← zpow_mul] at hpow
    have h0 : n = 0 := by
      have := (injective_zpow_iff_not_isOfFinOrder.2 hh) (hpow.trans (zpow_zero _).symm)
      exact (mul_eq_zero.1 this).resolve_right (Int.natCast_ne_zero.2 (hα i))
    rw [h0, zpow_zero, mul_one] at hn
    simpa [hc] using hn.symm
  · exact p.1.elim0

/-- The value of a homeomorphism of a fibration over the sphere: the permutation of the cones and
the exponent of the fibre. -/
def HasValue (P : MarkedCover o S true 0 α β b) (f : M ≃ₜ M) (σ : Equiv.Perm (Fin r)) (s : ℤˣ) :
    Prop :=
  ∃ (φ : SeifertGroup true 0 α β b ≃* SeifertGroup true 0 α β b)
    (eQ : OrbifoldGroup true 0 α ≃* OrbifoldGroup true 0 α),
    InducesOnFundamentalGroup (f : C(M, M))
      (P.presentation.symm.trans (φ.trans P.presentation)).toMonoidHom ∧
    (∀ x, eQ (toOrbifold true 0 α β b x) = toOrbifold true 0 α β b (φ x)) ∧
    φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ) ∧
    ∀ i, IsConj (PresentedGroup.of (cone (σ i)) ^ (s : ℤ))
      (eQ (PresentedGroup.of (cone i)) : OrbifoldGroup true 0 α)

variable [ConnectedSpace M] [Infinite (OrbifoldGroup true 0 α)]
  (P : MarkedCover o S true 0 α β b)
  (hT : IsConeTorsion (fun i => (PresentedGroup.of (cone i) : OrbifoldGroup true 0 α)) α)
  (hQ : ∀ t : OrbifoldGroup true 0 α, (Subgroup.zpowers t).Normal → t = 1)
  (hh : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup true 0 α β b))

include hT hQ hh in
/-- **Every positive homeomorphism has a value.** -/
theorem exists_hasValue (hβ : ∀ i, 0 < β i ∧ β i < α i) {f : M ≃ₜ M}
    (hf : o.HomeomorphPreserves o f) :
    ∃ (σ : Equiv.Perm (Fin r)) (s : ℤˣ), (∀ i, α (σ i) = α i ∧ β (σ i) = β i) ∧
      HasValue P f σ s := by
  obtain ⟨φ, ⟨δ, hδ⟩, hφ⟩ := P.exists_groupMap P f
  obtain ⟨eQ, heQ⟩ := exists_baseEquiv toOrbifold_surjective ker_toOrbifold hQ
    toOrbifold_surjective ker_toOrbifold hQ φ
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ) := by
    rcases apply_eq_or_eq_inv toOrbifold_surjective ker_toOrbifold hQ toOrbifold_surjective
      ker_toOrbifold hQ φ hh with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  obtain ⟨H, hproj, hequiv, hshift⟩ := hφ eQ s heQ hs
  obtain ⟨d₀, s₀, hds, L, R, l, hL, hwind, hl, hfibre⟩ := P.toFibreCover.exists_degree
    P.toFibreCover P.isPositiveAt P.isPositiveAt hf H hproj P.centre P.centre
  obtain ⟨d, hd, -, -, hrest⟩ := exists_degree_invariants hT hT hh (fun h => by simp at h)
    (fun h => by simp at h) hβ hβ heQ hs
  choose w hw using fun a : Gen true 0 r =>
    PresentedGroup.mk_surjective (orbifoldRels true 0 α) (eQ (PresentedGroup.of a))
  have hΦ : ∀ u, PresentedGroup.mk (orbifoldRels true 0 α) (FreeGroup.lift w u) =
      eQ (PresentedGroup.mk _ u) := fun u =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.mk _).comp (FreeGroup.lift w))
      (eQ.toMonoidHom.comp (PresentedGroup.mk _)) fun a => by
        simpa [PresentedGroup.of] using hw a) u
  have he := P.eulerNumber_turningTotal_comp P H.continuous eQ hequiv
    (orbifoldSign_baseEquiv heQ hs hh) hL hwind (FreeGroup.lift w)
    (fun a => by rw [hΦ]; rfl) fun i => zero_lt_two.trans_le (hT.two_le i)
  have h₁ := hd _ hΦ _ P.isEquivariant_turningTotal
  rw [P.eulerNumber_turningTotal, show eulerNumber (fun i => FreeGroup.of (cone i)) α
    (baseWord true 0 r) (fun u => P.turningTotal (FreeGroup.lift w u)) = -(d₀ : ℚ) from he] at h₁
  have hd₀ : (d : ℤ) = d₀ := by
    have : ((d : ℤ) : ℚ) = d₀ := by linarith
    exact_mod_cast this
  have hsd : s * d = 1 := Units.ext (by
    rw [Units.val_mul, Units.val_one, hd₀, ← hshift s₀ l hl hfibre, mul_comm, hds])
  obtain ⟨σ, hσ⟩ := (hrest hsd).2.2
  refine ⟨σ, s, fun i => ⟨(hσ i).1, (hσ i).2.1⟩, φ, eQ, ⟨δ, fun γ => ?_⟩, heQ, hs, fun i => ?_⟩
  · simpa using hδ (P.presentation.symm γ)
  · obtain ⟨-, -, y, hy⟩ := hσ i
    rw [orbifoldSign_sphere, Units.val_one, one_mul] at hy
    exact isConj_iff.2 ⟨y, hy.symm⟩

omit [ConnectedSpace M] [Infinite (OrbifoldGroup true 0 α)] in
include hh in
/-- **One value, one class.** -/
theorem induces_id_of_hasValue (hα : ∀ i, α i ≠ 0)
    (hrigid : ∀ ψ : OrbifoldGroup true 0 α ≃* OrbifoldGroup true 0 α,
      (∀ i, IsConj (PresentedGroup.of (cone i)) (ψ (PresentedGroup.of (cone i)))) →
        ∃ u, ∀ x, ψ x = u * x * u⁻¹)
    {f g : M ≃ₜ M} {σ : Equiv.Perm (Fin r)} {s : ℤˣ} (hf : HasValue P f σ s)
    (hg : HasValue P g σ s) :
    InducesOnFundamentalGroup (f.trans g.symm : C(M, M))
      (MonoidHom.id (FundamentalGroup M (P.proj P.basePoint))) := by
  obtain ⟨φ, eQ, hind, heQ, hs, hc⟩ := hf
  obtain ⟨φ', eQ', hind', heQ', hs', hc'⟩ := hg
  set ψ := φ.trans φ'.symm
  have hψQ : ∀ x, toOrbifold true 0 α β b (ψ x) = eQ'.symm (eQ (toOrbifold true 0 α β b x)) :=
    fun x => by
      rw [eq_comm, MulEquiv.symm_apply_eq, heQ, heQ']
      simp [ψ]
  have hψh : ψ (PresentedGroup.of none) = PresentedGroup.of none := by
    rw [MulEquiv.trans_apply, hs, ← hs', MulEquiv.symm_apply_apply]
  obtain ⟨u, hu⟩ := hrigid (eQ.trans eQ'.symm) fun i => by
    obtain ⟨y, hy⟩ := isConj_iff.1 ((hc' i).symm.trans (hc i))
    exact isConj_iff.2 ⟨eQ'.symm y, by rw [MulEquiv.trans_apply, ← hy]; simp⟩
  obtain ⟨U, hU⟩ := exists_conj_of_baseEquiv hα hh ψ hψh fun x =>
    (hψQ x).trans (hu (toOrbifold true 0 α β b x))
  set pr := P.presentation
  have h := (InducesOnFundamentalGroup.comp (hind'.symm
    (φ := pr.symm.trans (φ'.trans pr))) hind).conj (pr U)⁻¹
  convert h using 1
  · exact ContinuousMap.ext fun _ => rfl
  · ext γ
    show γ = (pr U)⁻¹ * pr (φ'.symm (pr.symm (pr (φ (pr.symm γ))))) * ((pr U)⁻¹)⁻¹
    rw [pr.symm_apply_apply, show φ'.symm (φ (pr.symm γ)) = ψ (pr.symm γ) from rfl, hU, map_mul,
      map_mul, map_inv, pr.apply_symm_apply]
    group

/-- **A lift that commutes with the deck group.** -/
theorem exists_commuting_lift (hα : ∀ i, 0 < α i) {u : M ≃ₜ M}
    (hu : o.HomeomorphPreserves o u)
    (hid : InducesOnFundamentalGroup (u : C(M, M))
      (MonoidHom.id (FundamentalGroup M (P.proj P.basePoint)))) :
    ∃ H : ℂ × Circle ≃ₜ ℂ × Circle, (∀ a, P.proj (H a) = u (P.proj a)) ∧
      (∀ q a, H (P.deck q a) = P.deck q (H a)) ∧
      ∀ z, (H (z, 1)).1 = z → ∃ R > 0,
        Circle.winding (fun y => Jordan.dir ((H (y, 1)).1 - z)) z R = 1 := by
  obtain ⟨φ, ⟨δ, hδ⟩, hφ⟩ := P.exists_groupMap P u
  set pr := P.presentation
  have hind : InducesOnFundamentalGroup (u : C(M, M))
      (pr.symm.trans (φ.trans pr)).toMonoidHom := ⟨δ, fun γ => by
    simpa using hδ (pr.symm γ)⟩
  obtain ⟨c, hc⟩ := hid.exists_conj hind
  set p : OrbifoldGroup true 0 α := toOrbifold true 0 α β b (pr.symm c)
  have hφ' : ∀ x, φ x = pr.symm c * x * (pr.symm c)⁻¹ := fun x => by
    have := DFunLike.congr_fun hc (pr x)
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
      MonoidHom.comp_apply, MonoidHom.id_apply, MulAut.conj_apply] at this
    have h := congrArg pr.symm this
    rwa [pr.symm_apply_apply, map_mul, map_mul, map_inv, pr.symm_apply_apply] at h
  obtain ⟨H, hproj, hequiv, -⟩ := hφ (MulAut.conj p) 1 (fun x => by simp [hφ', p])
    (by rw [hφ', commute_fibre]; simp)
  set H' : ℂ × Circle ≃ₜ ℂ × Circle := H.trans
    { toFun := P.deck p⁻¹
      invFun := P.deck p
      left_inv := fun a => by simp [← FibreCover.deck_mul]
      right_inv := fun a => by simp [← FibreCover.deck_mul]
      continuous_toFun := P.continuous_deck _
      continuous_invFun := P.continuous_deck _ }
  have hproj' : ∀ a, P.proj (H' a) = u (P.proj a) := fun a =>
    (P.proj_deck _ _).trans (hproj a)
  have hcomm : ∀ q a, H' (P.deck q a) = P.deck q (H' a) := fun q a => by
    show P.deck p⁻¹ (H (P.deck q a)) = P.deck q (P.deck p⁻¹ (H a))
    rw [hequiv, ← FibreCover.deck_mul, ← FibreCover.deck_mul]
    simp [mul_assoc]
  refine ⟨H', hproj', hcomm, fun z hz => ?_⟩
  -- the winding at infinity about the centre is one
  obtain ⟨d₀, s₀, hds, L, R, l, hL, hwind, hl, hfibre⟩ := P.toFibreCover.exists_degree
    P.toFibreCover P.isPositiveAt P.isPositiveAt hu H' hproj' P.centre P.centre
  have he := P.eulerNumber_turningTotal_comp P H'.continuous (MulEquiv.refl _) hcomm
    (fun _ => rfl) hL hwind (MonoidHom.id _) (fun _ => rfl) hα
  rw [MonoidHom.coe_id, Function.comp_id, P.eulerNumber_turningTotal, neg_inj] at he
  obtain rfl : d₀ = 1 := by exact_mod_cast he.symm
  obtain rfl : s₀ = 1 := by simpa using hds
  obtain ⟨d, s, hds', L', R', l', hL', hwind', hl', hfibre'⟩ := P.toFibreCover.exists_degree
    P.toFibreCover P.isPositiveAt P.isPositiveAt hu H' hproj' z z
  obtain rfl : (1 : ℤ) = s := Multiplicative.ofAdd.injective
    ((fundamentalGroupEquiv_map_circleThrough (H' : C(ℂ × Circle, ℂ × Circle)) (a := (0, 1)) rfl
      hl hfibre).symm.trans
    (fundamentalGroupEquiv_map_circleThrough (H' : C(ℂ × Circle, ℂ × Circle)) (a := (0, 1)) rfl
      hl' hfibre'))
  obtain rfl : d = 1 := by simpa using hds'
  set R₁ := max R' 1 with hR₁
  have hR₀ : 0 < R₁ := by positivity
  have hsphere : ∀ y ∈ Metric.sphere z R₁, R' ≤ ‖y - z‖ ∧ y ≠ z := fun y hy => by
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    exact ⟨by rw [hy]; exact le_max_left _ _, fun e => by simp [e] at hy; linarith⟩
  refine ⟨R₁, hR₀, ?_⟩
  rw [← Circle.winding_dir_pow_mul_exp hR₀ (l := fun y => (L' (y, 1)).im)
    (Complex.continuous_im.comp_continuousOn (hL'.comp (by fun_prop) fun y hy => (hsphere y hy).2))
    1]
  refine Circle.winding_congr hR₀.le fun y hy => ?_
  have he : ∀ w : ℂ, Complex.exp w = (Real.exp w.re : ℂ) * (Circle.exp w.im : ℂ) := fun w => by
    rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hne := sub_ne_zero.2 (hsphere y hy).2
  rw [hwind' (y, 1) (hsphere y hy).1, zpow_one, zpow_one, he,
    ← Jordan.dir_ofReal_mul (mul_pos (norm_pos_iff.2 hne) (Real.exp_pos (L' (y, 1)).re))
      (Circle.exp (L' (y, 1)).im * Jordan.dir (y - z))]
  congr 1
  conv_lhs => rw [← Jordan.norm_mul_dir hne]
  push_cast
  ring

end Manifold3.SeifertIsotopy
