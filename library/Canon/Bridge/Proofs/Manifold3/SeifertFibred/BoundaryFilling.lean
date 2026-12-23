/-
A solid torus on a product over a plane piece, glued along fibres, is a Dehn filling.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertFibred.TorusFilling
import Canon.Lemmas.Manifold3.SeifertFibred.Model
import Canon.Manifold3.SeifertManifold

/-!
# Fillings read from the boundary

Let `j` embed `P × S¹` and let a solid torus be embedded, meeting the image exactly in its
boundary torus, so that the point `(z, w)` of the boundary lies over `β (z ^ q w ^ (-p))` for a
circle `β` in `P`.  Then the solid torus is a Dehn filling along the torus over `β` with a slope
of denominator `q`, whose numerator times `p` is `± 1` modulo `q`.

## Main result

* `Manifold3.exists_filling_of_boundary`
-/

open Set Function Metric Topology SolidTorusExtension

noncomputable section

namespace Manifold3

/-- A solid torus whose boundary lies over a circle `β` by the rule `z ^ q w ^ (-p)` fills the
torus over `β` along a slope of denominator `q` whose numerator times `p` is `± 1` modulo `q`. -/
theorem exists_filling_of_boundary {M : Type*} [TopologicalSpace M] [T2Space M] {P : Set ℂ}
    {j : P × Circle → M} (hj : IsClosedEmbedding j)
    {φ : closedBall (0 : ℂ) 1 × Circle → M} (hφ : IsClosedEmbedding φ) {p : ℤ} {q : ℕ}
    (hq : q ≠ 0) (hpq : IsCoprime p (q : ℤ)) {β : Circle → P}
    (hcirc : ∀ z w : Circle, ∃ v, φ (circleToDisc z, w) = j (β (z ^ q * w ^ (-p)), v))
    (hmeet : ∀ x, φ x ∈ range j → ‖(x.1 : ℂ)‖ = 1)
    (hcore : ∀ u v, j (β u, v) ∈ range φ) :
    ∃ (r : ℚ) (G : closedBall (0 : ℂ) 1 × Circle → M), r.den = q ∧
      ((q : ℤ) ∣ r.num * p - 1 ∨ (q : ℤ) ∣ r.num * p + 1) ∧ IsClosedEmbedding G ∧
      range G = range φ ∧ range j ∩ range G = j '' {x | x.1 ∈ range β} ∧
      G '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | x.1 ∈ range β} ∧
      ∀ t, G (solidTorusMeridian t) = j (slopeCurve β r t) := by
  have : Nonempty (↥P × Circle) := ⟨(β 1, 1)⟩
  have hjc : ContinuousOn (invFun j) (range j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hj.isEmbedding.toHomeomorph.symm.continuous.congr fun x => ?_
    obtain ⟨x, y, rfl⟩ := x
    rw [Set.domRestrict_apply, leftInverse_invFun hj.injective y]
    exact hj.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl
  let g : C(Circle × Circle, Circle) :=
    ⟨fun x => (invFun j (φ (circleToDisc x.1, x.2))).2, continuous_snd.comp
      (hjc.comp_continuous (hφ.continuous.comp
        (((continuous_subtype_val.subtype_mk _).comp continuous_fst).prodMk continuous_snd))
        fun x => by obtain ⟨v, hv⟩ := hcirc x.1 x.2; exact ⟨_, hv.symm⟩)⟩
  have hg : ∀ z w : Circle,
      j (β (z ^ q * w ^ (-p)), g (z, w)) = φ (circleToDisc z, w) := fun z w => by
    obtain ⟨v, hv⟩ := hcirc z w
    simp only [g, ContinuousMap.coe_mk]
    rw [hv, leftInverse_invFun hj.injective]
  have hinj : ∀ x : Circle × Circle,
      Injective fun θ : Circle => g (θ ^ p * x.1, θ ^ q * x.2) := by
    intro x η θ h
    have he : ∀ θ : Circle,
        (θ ^ p * x.1) ^ q * (θ ^ q * x.2) ^ (-p) = x.1 ^ q * x.2 ^ (-p) := fun θ => by
      rw [mul_pow, mul_zpow, mul_mul_mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
        ← zpow_mul, ← zpow_add, show p * (q : ℤ) + (q : ℤ) * -p = 0 by ring, zpow_zero, one_mul]
    have h1 := hg (η ^ p * x.1) (η ^ q * x.2)
    have h2 := hg (θ ^ p * x.1) (θ ^ q * x.2)
    rw [he] at h1 h2
    simp only at h
    rw [h, h2] at h1
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hφ.injective h1)
    have e1 : θ ^ p = η ^ p := mul_right_cancel (Circle.ext (congrArg Subtype.val h3 :))
    have e2 : θ ^ q = η ^ q := mul_right_cancel h4
    have := eq_one_of_zpow_eq_one hpq (θ := θ * η⁻¹)
      (by rw [mul_zpow, inv_zpow, e1, mul_inv_cancel])
      (by rw [zpow_natCast, mul_pow, inv_pow, e2, mul_inv_cancel])
    exact (mul_inv_eq_one.1 this).symm
  obtain ⟨a, b, σ, hab, hσn, hσ⟩ := exists_linear_fibreCoordinate g hinj
  have hred : a.natAbs.Coprime q := by
    have : IsCoprime a (q : ℤ) := by
      rcases hab with h | h
      · exact ⟨p, b, by linarith⟩
      · exact ⟨-p, -b, by linarith⟩
    simpa [Int.isCoprime_iff_nat_coprime] using this
  let G : closedBall (0 : ℂ) 1 × Circle → M := fun y => φ (σ.symm y)
  have hGr : range G = range φ := (σ.symm.surjective.range_comp φ :)
  have hbd : ∀ y : closedBall (0 : ℂ) 1 × Circle, ‖(y.1 : ℂ)‖ = 1 → ∃ z' w' : Circle,
      y = (circleToDisc z', w') ∧ G y = j (β (z' ^ q * w' ^ (-p)), z' ^ a * w' ^ b) := by
    intro y hy
    obtain ⟨⟨⟨d, hd⟩, w⟩, rfl⟩ := σ.surjective y
    rw [hσn] at hy
    obtain ⟨z, rfl⟩ : ∃ z : Circle, (z : ℂ) = d := ⟨⟨d, by simpa [mem_sphere_zero_iff_norm,
      Submonoid.unitSphere] using hy⟩, rfl⟩
    obtain ⟨z', w', h1, h2, h3⟩ := hσ z w
    refine ⟨z', w', h1, ?_⟩
    rw [h2, h3, hg]
    exact congrArg φ (σ.symm_apply_apply _)
  have hT : G '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | x.1 ∈ range β} := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z', w', -, h⟩ := hbd y hy
      exact ⟨_, mem_range_self _, h.symm⟩
    · rintro _ ⟨⟨x, v⟩, ⟨u, rfl⟩, rfl⟩
      obtain ⟨a', ha'⟩ := hcore u v
      refine ⟨σ a', ?_, by simp [G, ha']⟩
      show ‖((σ a').1 : ℂ)‖ = 1
      rw [hσn]
      exact hmeet a' ⟨_, ha'.symm⟩
  have hnum : (q : ℤ) ∣ a * p - 1 ∨ (q : ℤ) ∣ a * p + 1 := by
    rcases hab with h | h
    · exact .inl ⟨-b, by linarith⟩
    · exact .inr ⟨-b, by linarith⟩
  refine ⟨⟨a, q, hq, hred⟩, G, rfl, hnum, hφ.comp σ.symm.isClosedEmbedding, hGr, ?_, hT, fun t => ?_⟩
  · refine Subset.antisymm ?_ fun x hx => ⟨image_subset_range _ _ hx,
      image_subset_range _ _ (hT.symm.subset hx)⟩
    rintro x ⟨hxj, y, rfl⟩
    rw [← hT]
    refine mem_image_of_mem G ?_
    obtain ⟨x', rfl⟩ := σ.surjective y
    show ‖((σ x').1 : ℂ)‖ = 1
    rw [hσn]
    exact hmeet x' (by simpa [G] using hxj)
  · obtain ⟨z', w', h1, h2⟩ := hbd (solidTorusMeridian t) (Circle.norm_coe t)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
    have e1 : t = z' := Circle.ext (congrArg Subtype.val h3 :)
    have e2 : (1 : Circle) = w' := h4
    rw [h2, slopeCurve, ← e1, ← e2]
    simp

end Manifold3

end
