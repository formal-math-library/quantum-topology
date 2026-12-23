/-
Two simply connected fillings of a Seifert fibred piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertSlopes
import Canon.Bridge.Proofs.SmithConjecture.Representation.Seifert
import Canon.Bridge.Proofs.TorusTheorem.Fibre.Kernel
import Canon.Manifold3.SlopeDistance

/-!
# Two simply connected fillings of a Seifert fibred piece

A slope with a simply connected filling normally generates the group of the piece.  With at most
one exceptional fibre this makes the group commutative, which the incompressible boundary forbids.
Otherwise a triangle group, or a cyclic one, shows that the slope meets the fibre once, and two
such slopes at distance at least two leave no room in the cyclic abelianisation.

## Main results

* `Manifold3.CyclicSurgery.false_of_seifert_simplyConnected`
-/

open Set Topology
open FundamentalGroup (map fromPath torusEquiv)
open Path.Homotopic.Quotient renaming mk → qmk
open NormalSurfaces.SeifertBase (HalfPlane cone baseInterior exceptional IsFibrePower)
open NormalSurfaces.TorusUniqueness (IsToralPiece exists_halfPlane_exceptional)
open SmithConjecture (conePoint exists_twoConeHom commute_of_le_one_cone mem_zpowers_of_commute
  conj_zpow_pow_eq_one)

noncomputable section

namespace Manifold3.CyclicSurgery

variable {G : Type*} [Group G]

/-- An element normally generating a group that holds a free abelian group of rank two leaves the
group non-commutative. -/
theorem false_of_commute_of_injective {m : G} (htop : Subgroup.normalClosure {m} = ⊤)
    (hc : ∀ x y : G, Commute x y) (U : Multiplicative (ℤ × ℤ) →* G)
    (hU : Function.Injective U) : False := by
  let : CommGroup G := { ‹Group G› with mul_comm := fun x y => (hc x y).eq }
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
    (mem_zpowers_of_commute htop (MonoidHom.id G) (U (Multiplicative.ofAdd (1, 0))))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (mem_zpowers_of_commute htop (MonoidHom.id G) (U (Multiplicative.ofAdd (0, 1))))
  simp only [MonoidHom.id_apply] at hi hk
  have h : U (Multiplicative.ofAdd (1, 0) ^ k / Multiplicative.ofAdd (0, 1) ^ i) = U 1 := by
    rw [map_div, map_zpow, map_zpow, map_one, ← hi, ← hk, ← zpow_mul,
      ← zpow_mul, mul_comm, div_self']
  obtain ⟨rfl, h2⟩ : k = 0 ∧ i = 0 := by
    simpa [Prod.ext_iff] using congrArg Multiplicative.toAdd (hU h)
  have h1 : U (Multiplicative.ofAdd (0, 1)) = U 1 := by
    rw [← hk, zpow_zero, map_one]
  simpa [Prod.ext_iff] using congrArg Multiplicative.toAdd (hU h1)

/-- **Two normally generating slopes that meet the fibre once** are at distance at most one, if
the group maps to `ℤ` and some class with a power in the fibre survives in an abelian quotient
killing the fibre. -/
theorem false_of_two_slopes_of_det (U : Multiplicative (ℤ × ℤ) →* G) {v s t : ℤ × ℤ}
    (hs : Subgroup.normalClosure {U (Multiplicative.ofAdd s)} = ⊤)
    (ht : Subgroup.normalClosure {U (Multiplicative.ofAdd t)} = ⊤)
    (hvs : (v.1 * s.2 - v.2 * s.1).natAbs = 1) (hvt : (v.1 * t.2 - v.2 * t.1).natAbs = 1)
    (hΔ : 2 ≤ (s.1 * t.2 - s.2 * t.1).natAbs) (φ : G →* Multiplicative ℤ) (hφ : φ ≠ 1)
    {A : Type*} [CommGroup A] (χ : G →* A) (hχv : χ (U (Multiplicative.ofAdd v)) = 1) {d : G}
    {n : ℤ} (hn : n ≠ 0) (hdn : d ^ n ∈ Subgroup.zpowers (U (Multiplicative.ofAdd v)))
    (hd : χ d ≠ 1) : False := by
  set N := (φ (U (Multiplicative.ofAdd s))).toAdd with hN
  -- every element is read off the first slope
  have hi : ∀ g, ∃ i : ℤ, (φ g).toAdd = i * N ∧ χ g = χ (U (Multiplicative.ofAdd s)) ^ i := by
    intro g
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_commute hs (φ.prod χ) g)
    refine ⟨i, ?_, (congrArg Prod.snd hi).symm⟩
    rw [← show φ (U (Multiplicative.ofAdd s)) ^ i = φ g from congrArg Prod.fst hi, toAdd_zpow,
      smul_eq_mul]
  have hN0 : N ≠ 0 := fun h => hφ (MonoidHom.ext fun g => by
    obtain ⟨i, h1, -⟩ := hi g
    exact Multiplicative.toAdd.injective (by rw [h1, h, mul_zero]; rfl))
  have hTN : ((φ (U (Multiplicative.ofAdd t))).toAdd).natAbs = N.natAbs := by
    obtain ⟨i, h1, -⟩ := hi (U (Multiplicative.ofAdd t))
    obtain ⟨k, hk⟩ :=
      Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_commute ht φ (U (Multiplicative.ofAdd s)))
    have h2 := congrArg Multiplicative.toAdd hk
    rw [toAdd_zpow, smul_eq_mul, h1, ← hN, ← mul_assoc] at h2
    have h3 : k * i = 1 := mul_right_cancel₀ hN0 (h2.trans (one_mul N).symm)
    rw [h1, Int.natAbs_mul]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h3 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  -- the value of a vector is linear
  set a := (φ (U (Multiplicative.ofAdd (1, 0)))).toAdd
  set b := (φ (U (Multiplicative.ofAdd (0, 1)))).toAdd
  have hlin : ∀ w : ℤ × ℤ, (φ (U (Multiplicative.ofAdd w))).toAdd = w.1 * a + w.2 * b := by
    intro w
    conv_lhs => rw [show Multiplicative.ofAdd w = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ w.1 *
        Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ w.2 by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      simp]
    simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul, a, b]
  obtain ⟨i, hiv, hχi⟩ := hi (U (Multiplicative.ofAdd v))
  have hid : (s.1 * t.2 - s.2 * t.1) * (i * N) =
      (v.1 * t.2 - v.2 * t.1) * N -
        (v.1 * s.2 - v.2 * s.1) * (φ (U (Multiplicative.ofAdd t))).toAdd := by
    rw [← hiv, hN, hlin, hlin, hlin]
    ring
  have hbound : (s.1 * t.2 - s.2 * t.1).natAbs * i.natAbs * N.natAbs ≤ 2 * N.natAbs := by
    rw [mul_assoc, ← Int.natAbs_mul, ← Int.natAbs_mul, hid, two_mul]
    refine (Int.natAbs_sub_le _ _).trans (le_of_eq ?_)
    rw [Int.natAbs_mul, Int.natAbs_mul, hvs, hvt, one_mul, one_mul, hTN]
  have hi1 : i.natAbs ≤ 1 := by
    have h1 := Nat.le_of_mul_le_mul_right hbound (Int.natAbs_pos.2 hN0)
    nlinarith
  obtain ⟨j, hj, hχj⟩ := hi d
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi1 with h0 | h1
  · -- the fibre dies in `ℤ`
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hdn
    have h2 := congrArg (fun g => (φ g).toAdd) hk
    simp only [map_zpow, toAdd_zpow, smul_eq_mul, hiv, Int.natAbs_eq_zero.1 h0, zero_mul,
      mul_zero, hj] at h2
    have hj0 : j = 0 := by simpa [hn, hN0] using h2.symm
    exact hd (by rw [hχj, hj0, zpow_zero])
  · -- the fibre generates
    refine hd (hχj.trans ?_)
    have hm : χ (U (Multiplicative.ofAdd s)) = 1 := by
      rw [hχv] at hχi
      rcases Int.natAbs_eq i with e | e <;>
      · rw [e, h1] at hχi
        simpa using hχi.symm
    rw [hm, one_zpow]

/-- **Two simply connected fillings**: a Seifert fibred toral piece with one boundary torus has no
two slopes at distance at least two with simply connected fillings. -/
theorem false_of_seifert_simplyConnected {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (S : SeifertFibration X) (τ : C(Circle × Circle, X)) (hτ : IsEmbedding τ)
    (hbd : Canon.manifoldBoundary 3 X = range τ) {r₁ r₂ : ℤ × ℤ}
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2) (hΔ : 2 ≤ slopeDistance r₁ r₂)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling X (fun _ : Unit => range τ) (fun _ u => τ (u ^ r₁.1, u ^ r₁.2)) W₁)
    (hW₂ : IsDehnFilling X (fun _ : Unit => range τ) (fun _ u => τ (u ^ r₂.1, u ^ r₂.2)) W₂)
    [SimplyConnectedSpace W₁] [SimplyConnectedSpace W₂] : False := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hbe : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hX.isIrreducible.1
  have hx₀ : τ (1, 1) ∈ TopManifold.boundary 3 X := (hbe.trans hbd).symm ▸ mem_range_self _
  have htop : ∀ {r : ℤ × ℤ}, IsCoprime r.1 r.2 → ∀ {W : Type} [TopologicalSpace W]
      [SimplyConnectedSpace W],
      IsDehnFilling X (fun _ : Unit => range τ) (fun _ u => τ (u ^ r.1, u ^ r.2)) W →
      Subgroup.normalClosure {torusClassHom τ (Multiplicative.ofAdd r)} = ⊤ := by
    intro r hr W _ _ hW
    obtain ⟨j, -, -, hj⟩ :=
      exists_fillingHom S.isOrientableManifold hτ (hbe.trans hbd) hr hW
    exact hj ▸ eq_top_iff.2 fun g _ => MonoidHom.mem_ker.2 (Subsingleton.elim _ _)
  have hs₁ := htop h₁ hW₁
  have hs₂ := htop h₂ hW₂
  obtain ⟨n, j, hj, hE, him⟩ := exists_halfPlane_exceptional hX S
  by_cases hn : n ≤ 1
  · -- at most one exceptional fibre
    refine false_of_commute_of_injective hs₁ (commute_of_le_one_cone hX S hx₀ hj hE him hn hs₁
      fun η hη => ?_) (torusClassHom τ) (torusClassHom_injective hX hτ hbd)
    obtain ⟨w, hw⟩ := exists_torusClassHom_eq hτ η fun t => (hbe.trans hbd).subset (hη t)
    rw [← hw]
    exact (Commute.all _ _).map _
  have hcone : ∀ k : Fin n, cone k = conePoint (k : ℕ) := fun k =>
    Subtype.ext (Complex.ext (by simp [cone, conePoint]) (by simp [cone, conePoint]))
  obtain ⟨a, b, ha, hb, hχ⟩ := exists_twoConeHom hj him hx₀
  have ha2 : 2 ≤ a := ha (hE.symm ▸ ⟨⟨0, by omega⟩, by simp [hcone]⟩)
  have hb2 : 2 ≤ b := hb (hE.symm ▸ ⟨⟨1, by omega⟩, by simp [hcone]⟩)
  obtain ⟨v, ⟨p, q, hpq⟩, ⟨l, hl, hlv⟩, o, ho, hov⟩ := exists_fibreVector hX S hτ hbd
  -- the cyclic quotient of the first cone
  have := Fact.mk (show 1 < a by omega)
  let g₀ : Multiplicative (ZMod a) := Multiplicative.ofAdd 1
  obtain ⟨χ₀, -, hd₀, -, hfix₀⟩ :=
    hχ g₀ 1 (Multiplicative.toAdd.injective (by simp [g₀])) (one_pow _)
  obtain ⟨d₀, hdf, hd₀1, -⟩ :=
    hd₀ fun e => one_ne_zero (α := ZMod a) (congrArg Multiplicative.toAdd e)
  have hv₀ : χ₀ (torusClassHom τ (Multiplicative.ofAdd v)) = 1 := hlv ▸ hfix₀ l hl
  -- a slope meets the fibre once
  have hone : ∀ {s : ℤ × ℤ}, Subgroup.normalClosure {torusClassHom τ (Multiplicative.ofAdd s)} = ⊤ →
      (v.1 * s.2 - v.2 * s.1).natAbs = 1 := by
    intro s hs
    set δ := v.1 * s.2 - v.2 * s.1 with hδ
    have hsplit : Multiplicative.ofAdd s = Multiplicative.ofAdd v ^ (s.1 * p + s.2 * q) *
        Multiplicative.ofAdd ((-q, p) : ℤ × ℤ) ^ δ := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      refine congrArg Multiplicative.ofAdd (Prod.ext ?_ ?_) <;> simp [hδ]
      · linear_combination (-s.1) * hpq
      · linear_combination (-s.2) * hpq
    have hkill : ∀ {H : Type} [Group H] (χ : FundamentalGroup X (τ (1, 1)) →* H),
        χ (torusClassHom τ (Multiplicative.ofAdd s)) = 1 → ∀ g, χ g = 1 := fun χ h g => by
      have h1 : Subgroup.normalClosure {torusClassHom τ (Multiplicative.ofAdd s)} ≤ χ.ker :=
        Subgroup.normalClosure_le_normal (singleton_subset_iff.2 h)
      exact h1 (hs ▸ Subgroup.mem_top g)
    have hval : ∀ {H : Type} [Group H] (χ : FundamentalGroup X (τ (1, 1)) →* H),
        χ (torusClassHom τ (Multiplicative.ofAdd v)) = 1 →
        χ (torusClassHom τ (Multiplicative.ofAdd s)) =
          χ (torusClassHom τ (Multiplicative.ofAdd ((-q, p) : ℤ × ℤ))) ^ δ := fun χ h => by
      rw [hsplit, map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow, h, one_zpow, one_mul]
    by_contra hne
    rcases eq_or_ne δ 0 with hδ0 | hδ0
    · exact hd₀1 (hkill χ₀ (by rw [hval χ₀ hv₀, hδ0, zpow_zero]) d₀)
    · obtain ⟨H, _, g, h, hg, hh, hgh, hg1, -⟩ :=
        exists_triangle_triple ha2 hb2 (show 2 ≤ δ.natAbs by omega)
      obtain ⟨χ, hbdy, hdg, -, hfix⟩ := hχ g h hg hh
      obtain ⟨P, hP⟩ := Path.Homotopic.Quotient.mk_surjective
        ((torusEquiv (1 : Circle) 1).symm (Multiplicative.ofAdd (-q), Multiplicative.ofAdd p))
      obtain ⟨u, k, huk⟩ := hbdy (P.map τ.continuous) fun t =>
        (hbe.trans hbd).symm.subset (mem_range_self _)
      obtain ⟨d, -, hd1, -⟩ := hdg hg1
      have hval' : χ (torusClassHom τ (Multiplicative.ofAdd ((-q, p) : ℤ × ℤ))) =
          u * (h * g) ^ k * u⁻¹ := by
        rw [← huk]
        exact congrArg (fun z => χ (map τ (1, 1) z)) hP.symm
      have hpow : χ (torusClassHom τ (Multiplicative.ofAdd ((-q, p) : ℤ × ℤ))) ^ δ.natAbs = 1 :=
        hval' ▸ conj_zpow_pow_eq_one hgh u k
      refine hd1 (hkill χ ?_ d)
      rw [hval χ (hlv ▸ hfix l hl)]
      rcases Int.natAbs_eq δ with e | e
      · rw [e, zpow_natCast, hpow]
      · rw [e, zpow_neg, zpow_natCast, hpow, inv_one]
  obtain ⟨m, hm, hdm⟩ := hdf.exists_zpow_mem ho
  obtain ⟨x, φ, g, -, hg⟩ :=
    TorusTheorem.exists_hom_ne_one_on_boundary hX
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (x : X) (τ (1, 1))
  refine false_of_two_slopes_of_det (torusClassHom τ) hs₁ hs₂ (hone hs₁) (hone hs₂) hΔ
    (φ.comp e.symm.toMonoidHom) (fun h => hg ?_) χ₀ hv₀ hm
    ((Subgroup.zpowers_le.2 hov) hdm) hd₀1
  simpa using DFunLike.congr_fun h (e g)

end Manifold3.CyclicSurgery
