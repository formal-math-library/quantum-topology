/-
Diffeomorphisms of a surface that move only a collar of a boundary circle.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.HalfDiscs
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Squeeze
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Motion
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Isotopy

/-!
# Diffeomorphisms supported in a collar

A diffeomorphism of a surface that fixes a boundary circle and moves only a collar of it is isotopic
to the identity by an isotopy that moves only the collar, and may turn the circle.

## Main result

* `Checks.NielsenThurston.exists_move_of_collar`
-/

open Set Function Topology Manifold StatementNotions.OpenModuli FurtherNotions.CircleCapping BordismB
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace Checks.NielsenThurston

/-- The collar of the upper boundary circle of the annulus. -/
def upperCollar (z : Cylinder) : Annulus :=
  ((projIcc 0 1 zero_le_one (1 / (1 + halfLineCoord z.1)), z.2) : Icc (0 : ℝ) 1 × Circle)

theorem annulusHeight_upperCollar (z : Cylinder) :
    annulusHeight (upperCollar z) = 1 / (1 + halfLineCoord z.1) := by
  have h := halfLineCoord_nonneg z.1
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩)

theorem isLocalDiffeomorph_upperCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ upperCollar := by
  have h : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ fun z : Cylinder =>
      ((projIcc 0 1 zero_le_one (1 / (1 + halfLineCoord z.1)), z.2) :
        Icc (0 : ℝ) 1 × Circle) := fun z => by
    refine isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := 𝓡 1) (N := Circle)
      (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioi (-1)) (V := Ioi 0) (φ := fun t => 1 / (1 + t))
      (ψ := fun s => 1 / s - 1) isOpen_Ioi isOpen_Ioi ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact contDiffOn_const.div (by fun_prop) fun t ht => by
        have : -1 < t := ht
        linarith
    · exact (contDiffOn_const.div contDiffOn_id fun t ht => ne_of_gt ht).sub contDiffOn_const
    · intro t _ (ht : 0 ≤ t)
      have h : 0 < 1 / (1 + t) := by positivity
      exact ⟨h, h.le, (div_le_one (by positivity)).2 (by linarith)⟩
    · intro s (hs : 0 < s) hs'
      have h : 1 ≤ 1 / s := (one_le_div hs).2 hs'.2
      exact ⟨by show -1 < 1 / s - 1; linarith, by show 0 ≤ 1 / s - 1; linarith⟩
    · intro t _ (ht : 0 ≤ t)
      have : 1 + t ≠ 0 := by positivity
      field_simp
      ring
    · intro s (hs : 0 < s) _
      have : s ≠ 0 := hs.ne'
      field_simp
      ring
    · exact lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg z.1)
  exact (Manifold.ProdOverHalfSpace.diffeomorph 1 (Icc (0 : ℝ) 1 × Circle)
    ∞).isLocalDiffeomorph_diffeomorph_comp_iff.2 h

theorem injective_upperCollar : Injective upperCollar := by
  intro z w h
  have h1 := annulusHeight_upperCollar z
  rw [h, annulusHeight_upperCollar, div_eq_div_iff] at h1
  · exact Prod.ext (halfLine_ext (by linarith))
      (congrArg (fun x : Icc (0 : ℝ) 1 × Circle => x.2) h)
  · linarith [halfLineCoord_nonneg w.1]
  · linarith [halfLineCoord_nonneg z.1]

theorem image_upperCollar :
    upperCollar '' {z | halfLineCoord z.1 < 1} = {x | 1 / 2 < annulusHeight x} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h0 := halfLineCoord_nonneg z.1
    have h1 : halfLineCoord z.1 < 1 := hz
    show 1 / 2 < annulusHeight (upperCollar z)
    rw [annulusHeight_upperCollar]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · intro (hx : 1 / 2 < annulusHeight x)
    have h1 : annulusHeight x ≤ 1 := (x : Icc (0 : ℝ) 1 × Circle).1.2.2
    have h0 : 0 < annulusHeight x := by linarith
    have h2 : 1 ≤ 1 / annulusHeight x := (one_le_div h0).2 h1
    have h3 : 0 ≤ 1 / annulusHeight x - 1 := by linarith
    refine ⟨(halfLineMk (1 / annulusHeight x - 1), (x : Icc (0 : ℝ) 1 × Circle).2), ?_, Prod.ext
      (Subtype.ext ?_) rfl⟩
    · show halfLineCoord (halfLineMk _) < 1
      rw [halfLineCoord_mk_of_nonneg h3]
      have : 1 / annulusHeight x < 1 / (1 / 2) := one_div_lt_one_div_of_lt (by norm_num) hx
      norm_num at this ⊢
      linarith
    · refine (annulusHeight_upperCollar _).trans ?_
      rw [halfLineCoord_mk_of_nonneg h3, add_sub_cancel, one_div_one_div]
      rfl

/-- A map of the annulus that fixes the lower boundary circle and all points above height `1 / 2`
ends a motion of the boundary that fixes the upper circle. -/
theorem hasMotion_annulus {φ : Annulus → Annulus} (hφ : Continuous φ)
    (h0 : ∀ x, annulusHeight x = 0 → φ x = x) (h1 : ∀ x, 1 / 2 < annulusHeight x → φ x = x) :
    HasMotion {x | 1 / 2 < annulusHeight x} φ := by
  let φ' : Icc (0 : ℝ) 1 × Circle → Icc (0 : ℝ) 1 × Circle := φ
  have hφ' : Continuous φ' := hφ
  have htop : ∀ z : Circle, φ' (1, z) = (1, z) := fun z => h1 (1, z) (by
    show (1 / 2 : ℝ) < 1
    norm_num)
  -- the angle by which the points are turned
  let w : C(unitInterval × Circle, Circle) :=
    ⟨fun q => (φ' (unitInterval.symm q.1, q.2)).2 * q.2⁻¹, by fun_prop⟩
  have hw : ∀ z, w (0, z) = Circle.exp ((0 : C(Circle, ℝ)) z) := fun z => by
    show (φ' (unitInterval.symm 0, z)).2 * z⁻¹ = Circle.exp 0
    rw [unitInterval.symm_zero, htop, mul_inv_cancel, Circle.exp_zero]
  let L := Circle.isCoveringMap_exp.liftHomotopy w 0 hw
  have hL : ∀ q, Circle.exp (L q) = w q :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts w 0 hw)
  have hL0 : ∀ z, L (0, z) = 0 := Circle.isCoveringMap_exp.liftHomotopy_zero w 0 hw
  -- the homotopy from the identity
  let G : C(unitInterval × (Icc (0 : ℝ) 1 × Circle), Icc (0 : ℝ) 1 × Circle) :=
    ⟨fun q => (projIcc 0 1 zero_le_one ((1 - q.1) * q.2.1 + q.1 * (φ' q.2).1),
      Circle.exp (q.1 * L (unitInterval.symm q.2.1, q.2.2)) * q.2.2), by fun_prop⟩
  have hG0 : ∀ p, G (0, p) = p := fun p => Prod.ext (by
    show projIcc 0 1 zero_le_one ((1 - 0) * (p.1 : ℝ) + 0 * (φ' p).1) = p.1
    rw [sub_zero, one_mul, zero_mul, add_zero, projIcc_val]) (by
    show Circle.exp (0 * _) * p.2 = p.2
    rw [zero_mul, Circle.exp_zero, one_mul])
  have hG1 : ∀ p, G (1, p) = φ' p := fun p => Prod.ext (by
    show projIcc 0 1 zero_le_one ((1 - 1) * (p.1 : ℝ) + 1 * (φ' p).1) = (φ' p).1
    rw [sub_self, zero_mul, one_mul, zero_add, projIcc_val]) (by
    show Circle.exp (1 * L (unitInterval.symm p.1, p.2)) * p.2 = (φ' p).2
    rw [one_mul, hL]
    show (φ' (unitInterval.symm (unitInterval.symm p.1), p.2)).2 * p.2⁻¹ * p.2 = _
    rw [unitInterval.symm_symm, inv_mul_cancel_right])
  have hfix : ∀ p, φ' p = p → ∀ t, (G (t, p)).1 = p.1 := fun p hp t => by
    show projIcc 0 1 zero_le_one ((1 - (t : ℝ)) * p.1 + t * (φ' p).1) = p.1
    rw [hp, ← add_mul, sub_add_cancel, one_mul, projIcc_val]
  let G' : unitInterval × Annulus → Annulus := G
  have hG' : Continuous G' := G.continuous
  have hb : ∀ x : (𝓡∂ 2).boundary Annulus, φ x = x := fun x =>
    (mem_boundary_annulus.1 x.2).elim (h0 x) fun h => h1 x (by rw [h]; norm_num)
  have hh : ∀ t (x : (𝓡∂ 2).boundary Annulus), annulusHeight (G' (t, x)) = annulusHeight x :=
    fun t x => congrArg Subtype.val (hfix x.1 (hb x) t)
  refine ⟨fun q => ⟨G' (q.1, q.2), mem_boundary_annulus.2 ((mem_boundary_annulus.1 q.2.2).imp
      (hh _ _).trans (hh _ _).trans)⟩, (hG'.comp (by fun_prop)).subtype_mk _,
    fun x => Subtype.ext (hG0 _), fun x => hG1 _, fun t x hx => Subtype.ext ?_,
    fun x y p => ⟨⟨fun q => G' (q.1, p q.2), hG'.comp (by fun_prop)⟩, fun u => hG0 _,
      fun u => hG1 _, fun t => congrArg (fun z => G' (t, z)) p.source,
      fun t => congrArg (fun z => G' (t, z)) p.target⟩⟩
  have hx1 : annulusHeight x = 1 := (mem_boundary_annulus.1 x.2).resolve_left fun h => by
    have : 1 / 2 < annulusHeight x := hx
    rw [h] at this
    norm_num at this
  refine Prod.ext (hfix x.1 (hb x) t) ?_
  have hx' : (x.1 : Icc (0 : ℝ) 1 × Circle).1 = 1 := Subtype.ext hx1
  show Circle.exp (t * L (unitInterval.symm (x.1 : Icc (0 : ℝ) 1 × Circle).1, _)) * _ = _
  rw [hx', unitInterval.symm_one, hL0, mul_zero, Circle.exp_zero, one_mul]

/-- A diffeomorphism of the annulus that fixes the lower boundary circle and all points above height
`1 / 2` is isotopic to the identity by an isotopy that fixes these points. -/
theorem mem_isotopyGroup_annulus {φ : Annulus ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Annulus}
    (h0 : ∀ x, annulusHeight x = 0 → φ x = x) (h1 : ∀ x, 1 / 2 < annulusHeight x → φ x = x) :
    φ.toEquiv ∈ isotopyGroup (𝓡∂ 2) {x : Annulus | 1 / 2 < annulusHeight x} := by
  obtain ⟨m, hm, hm0, hm1, hmK, hpath⟩ := hasMotion_annulus φ.continuous h0 h1
  have hne : ((𝓡∂ 2).boundary Annulus).Nonempty :=
    ⟨((0, 1) : Icc (0 : ℝ) 1 × Circle), mem_boundary_annulus.2 (.inl rfl)⟩
  have hX : range (fun y => upperCollar (halfLineMk 0, y)) ⊆ (𝓡∂ 2).boundary Annulus := by
    rintro _ ⟨y, rfl⟩
    refine mem_boundary_annulus.2 (.inr ?_)
    rw [annulusHeight_upperCollar, halfLineCoord_mk_of_nonneg le_rfl, add_zero, div_one]
  have hK : IsSqueezable {x : Annulus | 1 / 2 < annulusHeight x}
      (range fun y => upperCollar (halfLineMk 0, y)) := by
    constructor
    · rintro _ ⟨y, rfl⟩
      refine (isOpen_lt continuous_const continuous_annulusHeight).mem_nhds ?_
      show 1 / 2 < annulusHeight _
      rw [annulusHeight_upperCollar, halfLineCoord_mk_of_nonneg le_rfl, add_zero, div_one]
      norm_num
    · intro U hU hXU
      obtain ⟨ψ, h1, -, h2, h3⟩ := exists_move_collar isLocalDiffeomorph_upperCollar
        injective_upperCollar hU fun y => hXU (mem_range_self y)
      rw [image_upperCollar] at h2 h3
      exact ⟨ψ, h1, h2, h3⟩
  exact mem_isotopyGroup_of_motion (cylinder circle).orientation
    (fun x => by rwa [PreconnectedSpace.connectedComponent_eq_univ, univ_inter]) hK hX h1 hm hm0 hm1
    hmK hpath

/-- **Diffeomorphisms supported in a collar.**  A diffeomorphism of a compact surface that moves
only a collar of a boundary circle and fixes the circle is isotopic to the identity by an isotopy
that moves only the collar. -/
theorem exists_move_of_collar {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {c : Cylinder → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hi : Injective c)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hφ : ∀ x ∉ c '' {z | halfLineCoord z.1 ≤ 1}, φ x = x)
    (h0 : ∀ y, φ (c (halfLineMk 0, y)) = c (halfLineMk 0, y)) :
    ∃ F : Move (𝓡∂ 2) ℝ S, (∀ x, F.toFun (0, x) = x) ∧ (∀ x, F.toFun (1, x) = φ x) ∧
      ∀ t, ∀ x ∉ c '' {z | halfLineCoord z.1 ≤ 1}, F.toFun (t, x) = x := by
  have hKc : IsCompact {z : Cylinder | halfLineCoord z.1 ≤ 1} := by
    have h := (isCompact_halfLineCoord_le 1).prod (isCompact_univ (X := Circle))
    rwa [prod_univ] at h
  -- the diffeomorphism on the annulus
  obtain ⟨g, hg, hg'⟩ := (constMove ℝ φ).exists_restrict hi hc
    (hKc.image hc.contMDiff.continuous) (image_subset_range _ _) fun _ => hφ
  obtain ⟨G, hG, hGr, hGC⟩ := g.exists_implant (I := 𝓡∂ 2) injective_toAnnulus
    isLocalDiffeomorph_toAnnulus
  have hh : ∀ z, annulusHeight (toAnnulus z) ≤ 1 / 2 ↔ halfLineCoord z.1 ≤ 1 := fun z => by
    have := halfLineCoord_nonneg z.1
    rw [annulusHeight_toAnnulus, div_le_div_iff₀ (by positivity) two_pos]
    constructor <;> intro h <;> linarith
  have himg : ∀ x, x ∈ toAnnulus '' {z | halfLineCoord z.1 ≤ 1} ↔ annulusHeight x ≤ 1 / 2 :=
    fun x => ⟨by rintro ⟨z, hz, rfl⟩; exact (hh z).2 hz, fun h => by
      obtain ⟨z, rfl⟩ := mem_range_toAnnulus (h.trans_lt (by norm_num))
      exact ⟨z, (hh z).1 h, rfl⟩⟩
  have hgoff : ∀ t, ∀ z ∉ {z : Cylinder | halfLineCoord z.1 ≤ 1}, g.toFun (t, z) = z :=
    fun t z hz => hg' t z (by rwa [hi.preimage_image])
  obtain ⟨A, hA0, hA1, hAK⟩ := mem_isotopyGroup_annulus (φ := member G 1) (fun x hx => by
    obtain ⟨z, rfl⟩ := mem_range_toAnnulus (hx.trans_lt one_pos)
    have hz : z.1 = halfLineMk 0 := halfLine_ext (by
      have := halfLineCoord_nonneg z.1
      rw [annulusHeight_toAnnulus, div_eq_zero_iff] at hx
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact hx.resolve_right (by positivity))
    refine (hG 1 z).trans (congrArg toAnnulus (hi ((hg 1 z).trans ?_)))
    have := h0 z.2
    rwa [← hz] at this) fun x hx => hGC _ hgoff 1 x fun h => hx.not_ge ((himg x).1 h)
  -- the isotopy on the surface
  obtain ⟨f, hf, hf'⟩ := A.exists_restrict injective_toAnnulus isLocalDiffeomorph_toAnnulus
    (hKc.image isLocalDiffeomorph_toAnnulus.contMDiff.continuous) (image_subset_range _ _)
    fun t x hx => hAK t x (not_le.1 fun h => hx ((himg x).2 h))
  obtain ⟨F, hF, hFr, hFC⟩ := f.exists_implant (I := 𝓡∂ 2) hi hc
  refine ⟨F, fun x => ?_, fun x => ?_, hFC _ fun t y hy => hf' t y
    (by rwa [injective_toAnnulus.preimage_image])⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨y, rfl⟩ := hx
      rw [hF, injective_toAnnulus ((hf 0 y).trans (hA0 _))]
    · exact hFr 0 x hx
  · by_cases hx : x ∈ range c
    · obtain ⟨y, rfl⟩ := hx
      rw [hF, injective_toAnnulus ((hf 1 y).trans ((hA1 _).trans (hG 1 y)))]
      exact hg 1 y
    · rw [hFr 1 x hx, hφ x fun h => hx (image_subset_range _ _ h)]

end Checks.NielsenThurston
