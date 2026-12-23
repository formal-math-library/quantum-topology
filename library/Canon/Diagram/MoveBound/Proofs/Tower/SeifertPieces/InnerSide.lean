/-
The inner side of a collar of a level that is a solid torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Collar.Bounded
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.OneTorus
import Canon.Lemmas.LowDimensionalTopology.Tower.Drilled
import Canon.Lemmas.LowDimensionalTopology.Tower.SuperlevelPolyhedron
import Canon.Lemmas.TopManifold.SolidTorusGluing

/-!
# The inner side of a collar

A level that is a solid torus is squeezed off the lower half of a bounded collar of its frontier.
Its image is the closed part of an open solid torus in the interior of the level, with the torus
at half height as frontier, the squeeze is homotopic to the inclusion in the level, and both the
image and the rest of any bounded polyhedron round the level are bounded polyhedra.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsHalfCollar`: a collar with the solid torus inside its middle.
* `LowDimensionalTopology.Tower.IsFrontierCollar`: a collar of the frontier; the squeeze off its lower half
  (`exists_squeeze`, `image_squeeze`) and the height in it (`exists_height`).
* `LowDimensionalTopology.Tower.exists_halfCollar`: **the inner side**.
-/

open Set Metric Topology Diagram
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A collar of `P` up to half height, the open solid torus that it leaves, and a map of `P` onto
the closed solid torus that carries frontier to frontier and is homotopic in `P` to the
inclusion. -/
structure IsHalfCollar (P : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ) (τ : SolidTori 1)
    (φ : P ≃ₜ ↥(closure τ.openSet)) : Prop where
  continuousOn : ContinuousOn c (frontier P ×ˢ Icc (0 : ℝ) (1 / 2))
  leftInv : LeftInvOn ci c (frontier P ×ˢ Icc (0 : ℝ) (1 / 2))
  continuousOn_inv : ContinuousOn ci (c '' (frontier P ×ˢ Icc (0 : ℝ) (1 / 2)))
  zero : ∀ x ∈ frontier P, c (x, 0) = x
  closure_subset : closure τ.openSet ⊆ interior P
  diff_openSet : P \ τ.openSet = c '' (frontier P ×ˢ Icc (0 : ℝ) (1 / 2))
  frontier_openSet : frontier τ.openSet = c '' (frontier P ×ˢ {(1 / 2 : ℝ)})
  frontier_iff : ∀ x : P, (φ x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (closure τ.openSet) ↔
    (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier P
  homotopy : ∃ H : C(P × I, P), (∀ x, H (x, 0) = x) ∧
    ∀ x, (H (x, 1) : EuclideanSpace ℝ (Fin 3)) = φ x


/-- A collar of the frontier of `P`, whose inner end bounds the rest. -/
structure IsFrontierCollar (P : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ) : Prop where
  isCompact : IsCompact P
  continuousOn : ContinuousOn c (frontier P ×ˢ Icc (0 : ℝ) 1)
  mapsTo : MapsTo c (frontier P ×ˢ Icc (0 : ℝ) 1) P
  leftInv : LeftInvOn ci c (frontier P ×ˢ Icc (0 : ℝ) 1)
  continuousOn_inv : ContinuousOn ci (c '' (frontier P ×ˢ Icc (0 : ℝ) 1))
  zero : ∀ x ∈ frontier P, c (x, 0) = x
  top : frontier (P \ c '' (frontier P ×ˢ Ico (0 : ℝ) 1)) = c '' (frontier P ×ˢ {(1 : ℝ)})

namespace IsFrontierCollar

variable {P : Set (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}
  (hc : IsFrontierCollar P c ci)
include hc

/-- The frontier is compact. -/
theorem isCompact_frontier : IsCompact (frontier P) :=
  hc.isCompact.of_isClosed_subset isClosed_frontier hc.isCompact.isClosed.frontier_subset

/-- The collar is closed. -/
theorem isClosed_image : IsClosed (c '' (frontier P ×ˢ Icc (0 : ℝ) 1)) :=
  ((hc.isCompact_frontier.prod isCompact_Icc).image_of_continuousOn hc.continuousOn).isClosed

/-- The rest beyond the collar is closed. -/
theorem isClosed_rest : IsClosed (P \ c '' (frontier P ×ˢ Ico (0 : ℝ) 1)) := by
  rw [← frontier_subset_iff_isClosed, hc.top]
  rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
  obtain rfl : r = 1 := hr
  refine ⟨hc.mapsTo ⟨hy, zero_le_one, le_rfl⟩, fun ⟨p, hp, he⟩ => ?_⟩
  have := hc.leftInv (prod_mono le_rfl Ico_subset_Icc_self hp :
    p ∈ frontier P ×ˢ Icc (0 : ℝ) 1)
  rw [he, hc.leftInv (show (y, (1 : ℝ)) ∈ frontier P ×ˢ Icc (0 : ℝ) 1 from
    ⟨hy, zero_le_one, le_rfl⟩)] at this
  exact hp.2.2.ne (congrArg Prod.snd this).symm

omit hc in
/-- The collar and the rest meet in the inner end. -/
theorem exists_eq_top {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ c '' (frontier P ×ˢ Icc (0 : ℝ) 1))
    (hx' : x ∉ c '' (frontier P ×ˢ Ico (0 : ℝ) 1)) : ∃ y ∈ frontier P, x = c (y, 1) := by
  obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hx
  rcases hr.2.eq_or_lt with rfl | hlt
  · exact ⟨y, hy, rfl⟩
  · exact absurd ⟨(y, r), ⟨hy, hr.1, hlt⟩, rfl⟩ hx'

/-- The collar and the rest fill the set. -/
theorem union_rest : c '' (frontier P ×ˢ Icc (0 : ℝ) 1) ∪ P \ c '' (frontier P ×ˢ Ico (0 : ℝ) 1) =
    P := by
  refine Subset.antisymm (union_subset (image_subset_iff.2 hc.mapsTo) sdiff_subset) fun x hx => ?_
  by_cases hl : x ∈ c '' (frontier P ×ˢ Ico (0 : ℝ) 1)
  · exact Or.inl (image_mono (prod_mono le_rfl Ico_subset_Icc_self) hl)
  · exact Or.inr ⟨hx, hl⟩

/-- **The squeeze**: the levels of the collar are raised by degrees to the upper half. -/
theorem exists_squeeze : ∃ H : C(P × I, P), (∀ x, H (x, 0) = x) ∧
    (∀ x : P, (x : EuclideanSpace ℝ (Fin 3)) ∉ c '' (frontier P ×ˢ Icc (0 : ℝ) 1) →
      H (x, 1) = x) ∧
    ∀ (x : P) y r, y ∈ frontier P → r ∈ Icc (0 : ℝ) 1 → (x : EuclideanSpace ℝ (Fin 3)) = c (y, r) →
      (H (x, 1) : EuclideanSpace ℝ (Fin 3)) = c (y, (1 + r) / 2) := by
  classical
  set F := frontier P
  set A := c '' (F ×ˢ Icc (0 : ℝ) 1)
  set low := c '' (F ×ˢ Ico (0 : ℝ) 1)
  have hA : IsClosed A := hc.isClosed_image
  have hrest : IsClosed (P \ low) := hc.isClosed_rest
  have hci : ∀ {y r}, y ∈ F → r ∈ Icc (0 : ℝ) 1 → ci (c (y, r)) = (y, r) :=
    fun hy hr => hc.leftInv ⟨hy, hr⟩
  -- the squeeze at time `s` raises the levels towards one by `s / 2`
  let Q : EuclideanSpace ℝ (Fin 3) × I → EuclideanSpace ℝ (Fin 3) := fun q =>
    if q.1 ∈ A then c ((ci q.1).1, (ci q.1).2 + (q.2 : ℝ) / 2 * (1 - (ci q.1).2)) else q.1
  have hlevel : ∀ {r : ℝ} (s : I), r ∈ Icc (0 : ℝ) 1 →
      r + (s : ℝ) / 2 * (1 - r) ∈ Icc (0 : ℝ) 1 := fun {r} s hr =>
    ⟨by nlinarith [hr.1, hr.2, s.2.1], by nlinarith [hr.1, hr.2, s.2.2]⟩
  have hQA : ∀ {y r} (s : I), y ∈ F → r ∈ Icc (0 : ℝ) 1 →
      Q (c (y, r), s) = c (y, r + (s : ℝ) / 2 * (1 - r)) := fun {y r} s hy hr => by
    simp only [Q, if_pos (show c (y, r) ∈ A from mem_image_of_mem c ⟨hy, hr⟩), hci hy hr]
  have hQrest : ∀ x ∈ P \ low, ∀ s : I, Q (x, s) = x := fun x hx s => by
    by_cases hxA : x ∈ A
    · obtain ⟨y, hy, rfl⟩ := exists_eq_top hxA hx.2
      rw [hQA s hy (right_mem_Icc.2 zero_le_one)]
      simp
    · exact if_neg hxA
  have hQP : ∀ x ∈ P, ∀ s : I, Q (x, s) ∈ P := fun x hx s => by
    by_cases hxA : x ∈ A
    · obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hxA
      rw [hQA s hy hr]
      exact hc.mapsTo ⟨hy, hlevel s hr⟩
    · rwa [show Q (x, s) = x from if_neg hxA]
  have hQc : ContinuousOn Q (P ×ˢ univ) := by
    rw [← hc.union_rest, union_prod]
    refine ContinuousOn.union_of_isClosed ?_ (continuous_fst.continuousOn.congr fun q hq =>
      hQrest q.1 hq.1 q.2) (hA.prod isClosed_univ) (hrest.prod isClosed_univ)
    have hcif : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × I => ci q.1) (A ×ˢ univ) :=
      hc.continuousOn_inv.comp continuousOn_fst fun q hq => hq.1
    refine (hc.continuousOn.comp (f := fun q : EuclideanSpace ℝ (Fin 3) × I =>
      ((ci q.1).1, (ci q.1).2 + (q.2 : ℝ) / 2 * (1 - (ci q.1).2))) ?_ fun q hq => ?_).congr
      fun q hq => if_pos hq.1
    · exact (continuous_fst.comp_continuousOn hcif).prodMk
        ((continuous_snd.comp_continuousOn hcif).add
          (((continuous_subtype_val.comp continuous_snd).div_const 2).continuousOn.mul
            (continuousOn_const.sub (continuous_snd.comp_continuousOn hcif))))
    · obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, e'⟩ := hq.1
      show ((ci q.1).1, _) ∈ F ×ˢ Icc (0 : ℝ) 1
      rw [← e', hci hy hr]
      exact ⟨hy, hlevel q.2 hr⟩
  let H : C(P × I, P) := ⟨fun q => ⟨Q (q.1.1, q.2), hQP q.1 q.1.2 q.2⟩,
    (hQc.comp_continuous (f := fun q : P × I => ((q.1.1 : EuclideanSpace ℝ (Fin 3)), q.2))
      (by fun_prop) fun q => ⟨q.1.2, trivial⟩).subtype_mk _⟩
  refine ⟨H, fun x => Subtype.ext ?_, fun x hx => Subtype.ext (if_neg hx), ?_⟩
  · show Q (x.1, 0) = x.1
    by_cases hxA : x.1 ∈ A
    · obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, he⟩ := hxA
      rw [← he, hQA 0 hy hr]
      simp
    · exact if_neg hxA
  · intro x y r hy hr hx
    show Q (x.1, 1) = _
    rw [hx, hQA 1 hy hr, show r + ((1 : I) : ℝ) / 2 * (1 - r) = (1 + r) / 2 by
      simp only [Set.Icc.coe_one]; ring]

/-- **The image of the squeeze**: it is one to one, and leaves out the lower half, whose inner
end bounds it. -/
theorem image_squeeze {sq : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hsqc : ContinuousOn sq P) (hP : ∀ x ∈ P, sq x ∈ P)
    (hoff : ∀ x ∈ P, x ∉ c '' (frontier P ×ˢ Icc (0 : ℝ) 1) → sq x = x)
    (hsqA : ∀ {y r}, y ∈ frontier P → r ∈ Icc (0 : ℝ) 1 → sq (c (y, r)) = c (y, (1 + r) / 2)) :
    InjOn sq P ∧ sq '' P = P \ c '' (frontier P ×ˢ Ico (0 : ℝ) (1 / 2)) ∧
      sq '' P ⊆ interior P ∧ frontier (sq '' P) = c '' (frontier P ×ˢ {(1 / 2 : ℝ)}) := by
  set F := frontier P
  set A := c '' (F ×ˢ Icc (0 : ℝ) 1)
  set half := c '' (F ×ˢ Icc (0 : ℝ) (1 / 2))
  set mid := c '' (F ×ˢ {(1 / 2 : ℝ)})
  have hI : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hhalf : IsClosed half := ((hc.isCompact_frontier.prod isCompact_Icc).image_of_continuousOn
    (hc.continuousOn.mono (prod_mono le_rfl hI))).isClosed
  have hci : ∀ {y r}, y ∈ F → r ∈ Icc (0 : ℝ) 1 → ci (c (y, r)) = (y, r) :=
    fun hy hr => hc.leftInv ⟨hy, hr⟩
  have hraise : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → (1 + r) / 2 ∈ Icc (0 : ℝ) 1 := fun hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hsqmid : ∀ x ∈ P, sq x ∈ A ↔ x ∈ A := fun x hx => by
    refine ⟨fun hsqx => by_contra fun hxA => hxA ?_, fun hxA => ?_⟩
    · rwa [hoff x hx hxA] at hsqx
    · obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hxA
      rw [hsqA hy hr]
      exact mem_image_of_mem c ⟨hy, hraise hr⟩
  have hsqi : InjOn sq P := fun x hx x' hx' he => by
    by_cases hxA : x ∈ A
    · obtain ⟨⟨y', r'⟩, ⟨hy', hr'⟩, rfl⟩ :=
        (hsqmid x' hx').1 (he ▸ (hsqmid x hx).2 hxA)
      obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hxA
      rw [hsqA hy hr, hsqA hy' hr'] at he
      have he' := (hci hy (hraise hr)).symm.trans
        ((congrArg ci he).trans (hci hy' (hraise hr')))
      simp only [Prod.mk.injEq] at he'
      rw [he'.1, show r = r' by linarith [he'.2]]
    · have hx'A : x' ∉ A := fun h' => hxA ((hsqmid x hx).1 (he.symm ▸ (hsqmid x' hx').2 h'))
      rwa [hoff x hx hxA, hoff x' hx' hx'A] at he
  -- its image
  have himg : sq '' P = P \ c '' (F ×ˢ Ico (0 : ℝ) (1 / 2)) := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨hP x hx, ?_⟩) fun z hz => ?_
    · rintro ⟨⟨y', r'⟩, ⟨hy', hr'⟩, he⟩
      have hr1 : r' ∈ Icc (0 : ℝ) 1 := ⟨hr'.1, by linarith [hr'.2]⟩
      obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ :=
        (hsqmid x hx).1 (he ▸ (mem_image_of_mem c ⟨hy', hr1⟩ : c (y', r') ∈ A))
      rw [hsqA hy hr] at he
      have he' := (hci hy' hr1).symm.trans ((congrArg ci he).trans (hci hy (hraise hr)))
      simp only [Prod.mk.injEq] at he'
      linarith [hr'.2, hr.1, he'.2]
    · by_cases hzA : z ∈ A
      · obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hzA
        have hr' : 1 / 2 ≤ r := not_lt.1 fun hlt => hz.2 ⟨(y, r), ⟨hy, hr.1, hlt⟩, rfl⟩
        have h2 : 2 * r - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hr.2]⟩
        exact ⟨c (y, 2 * r - 1), hc.mapsTo ⟨hy, h2⟩,
          (hsqA hy h2).trans (by rw [show (1 + (2 * r - 1)) / 2 = r by ring])⟩
      · exact ⟨z, hz.1, hoff z hz.1 hzA⟩
  have hFlow : F ⊆ c '' (F ×ˢ Ico (0 : ℝ) (1 / 2)) := fun y hy =>
    ⟨(y, 0), ⟨hy, le_rfl, by norm_num⟩, hc.zero y hy⟩
  have himgint : sq '' P ⊆ interior P := fun x hx => by_contra fun hn => by
    rw [himg] at hx
    exact hx.2 (hFlow ⟨subset_closure hx.1, hn⟩)
  have hsqP : IsClosed (sq '' P) := (hc.isCompact.image_of_continuousOn hsqc).isClosed
  have hcore : P \ half ⊆ interior (sq '' P) := by
    have hsub : P \ half ⊆ interior P \ half := fun x hx => ⟨by_contra fun hn =>
      hx.2 ((image_mono (prod_mono le_rfl Ico_subset_Icc_self)) (hFlow ⟨subset_closure hx.1, hn⟩)),
      hx.2⟩
    refine hsub.trans (interior_maximal ?_ (isOpen_interior.sdiff hhalf))
    rw [himg]
    exact fun x hx => ⟨interior_subset hx.1,
      fun hl => hx.2 (image_mono (prod_mono le_rfl Ico_subset_Icc_self) hl)⟩
  have hfr : frontier (sq '' P) = mid := by
    rw [hsqP.frontier_eq]
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ : x ∈ half :=
        by_contra fun hn => hx.2 (hcore ⟨(himg.subset hx.1).1, hn⟩)
      rcases hr.2.eq_or_lt with rfl | hlt
      · exact ⟨(y, 1 / 2), ⟨hy, rfl⟩, rfl⟩
      · exact absurd ⟨(y, r), ⟨hy, hr.1, hlt⟩, rfl⟩ (himg.subset hx.1).2
    · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
      obtain rfl : r = 1 / 2 := hr
      refine ⟨⟨c (y, 0), hc.mapsTo ⟨hy, le_rfl, zero_le_one⟩,
        (hsqA hy ⟨le_rfl, zero_le_one⟩).trans (by norm_num)⟩, fun hint => ?_⟩
      have hcw : ContinuousWithinAt (fun s : ℝ => c (y, s)) (Ico 0 (1 / 2)) (1 / 2) :=
        ((hc.continuousOn.comp (by fun_prop : Continuous fun s : ℝ => (y, s)).continuousOn
          fun s hs => ⟨hy, hs⟩).continuousWithinAt ⟨by norm_num, by norm_num⟩).mono
          (Ico_subset_Icc_self.trans hI)
      have hne : (𝓝[Ico (0 : ℝ) (1 / 2)] (1 / 2)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (by norm_num)]
        exact ⟨by norm_num, le_rfl⟩
      obtain ⟨s, hs, hs'⟩ := Filter.nonempty_of_mem (Filter.inter_mem
        (hcw.preimage_mem_nhdsWithin (mem_interior_iff_mem_nhds.1 hint)) self_mem_nhdsWithin)
      exact (himg.subset hs).2 ⟨(y, s), ⟨hy, hs'⟩, rfl⟩
  exact ⟨hsqi, himg, himgint, hfr⟩

/-- **The solid torus**: a homeomorphism with the standard one, squeezed, continues into the lower
half of the collar by the radius. -/
theorem exists_solidTori (e : P ≃ₜ Canon.SolidTorus)
    (hfe : ∀ y : P, (y : EuclideanSpace ℝ (Fin 3)) ∈ frontier P ↔ ‖((e y).2 : ℂ)‖ = 1)
    {sq : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hsqc : ContinuousOn sq P) (hsqi : InjOn sq P)
    (hsqA : ∀ {y r}, y ∈ frontier P → r ∈ Icc (0 : ℝ) 1 → sq (c (y, r)) = c (y, (1 + r) / 2))
    (himg : sq '' P = P \ c '' (frontier P ×ˢ Ico (0 : ℝ) (1 / 2))) :
    ∃ τ : SolidTori 1, closure τ.openSet = sq '' P ∧
      frontier τ.openSet = c '' (frontier P ×ˢ {(1 / 2 : ℝ)}) := by
  set F := frontier P
  set mid := c '' (F ×ˢ {(1 / 2 : ℝ)})
  have hI : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hci : ∀ {y r}, y ∈ F → r ∈ Icc (0 : ℝ) 1 → ci (c (y, r)) = (y, r) :=
    fun hy hr => hc.leftInv ⟨hy, hr⟩
  -- the solid torus, continued into the lower half by the radius
  have hψF : ∀ q : Canon.SolidTorus,
      (e.symm q : EuclideanSpace ℝ (Fin 3)) ∈ F ↔ ‖(q.2 : ℂ)‖ = 1 := fun q => by
    rw [hfe, e.apply_symm_apply]
  let pj : ℂ → Canon.ClosedDisc := fun w => ⟨w / (max 1 ‖w‖ : ℝ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      div_le_one (zero_lt_one.trans_le (le_max_left _ _))]
    exact le_max_right _ _⟩
  have hpj : Continuous pj := by
    refine Continuous.subtype_mk (continuous_id.div (Complex.continuous_ofReal.comp
      (continuous_const.max continuous_norm)) fun w => ?_) _
    exact Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hpj1 : ∀ {w : ℂ} (hw : ‖w‖ ≤ 1), pj w = ⟨w, mem_closedBall_zero_iff.2 hw⟩ :=
    fun {w} hw => Subtype.ext (by simp [pj, max_eq_left hw])
  have hpjS : ∀ {w : ℂ}, 1 ≤ ‖w‖ → ‖(pj w : ℂ)‖ = 1 := fun {w} hw => by
    have : 0 < ‖w‖ := zero_lt_one.trans_le hw
    simp [pj, max_eq_right hw, this.ne']
  let g : Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun q =>
    if ‖q.2‖ ≤ 1 then sq (e.symm (q.1, pj q.2))
    else c ((e.symm (q.1, pj q.2) : EuclideanSpace ℝ (Fin 3)), 1 / (2 * ‖q.2‖))
  have hout : ∀ {q : Circle × ℂ}, 1 ≤ ‖q.2‖ →
      (e.symm (q.1, pj q.2) : EuclideanSpace ℝ (Fin 3)) ∈ F ∧
        1 / (2 * ‖q.2‖) ∈ Icc (0 : ℝ) (1 / 2) := fun {q} hq =>
    ⟨(hψF _).2 (hpjS hq), by positivity, one_div_le_one_div_of_le two_pos (by linarith)⟩
  have hgc : Continuous g := by
    refine continuous_if_le (by fun_prop) continuous_const ?_ ?_ fun q hq => ?_
    · exact hsqc.comp (by fun_prop : Continuous fun q : Circle × ℂ =>
        (e.symm (q.1, pj q.2) : EuclideanSpace ℝ (Fin 3))).continuousOn fun q _ =>
          (e.symm (q.1, pj q.2)).2
    · refine hc.continuousOn.comp (f := fun q : Circle × ℂ =>
        ((e.symm (q.1, pj q.2) : EuclideanSpace ℝ (Fin 3)), 1 / (2 * ‖q.2‖))) ?_ fun q hq =>
          ⟨(hout hq).1, hI (hout hq).2⟩
      refine ((by fun_prop : Continuous fun q : Circle × ℂ =>
        (e.symm (q.1, pj q.2) : EuclideanSpace ℝ (Fin 3))).continuousOn).prodMk
        (continuousOn_const.div (by fun_prop) fun q hq => ?_)
      have : (1 : ℝ) ≤ ‖q.2‖ := hq
      positivity
    · have hy := (hout hq.ge).1
      conv_lhs => rw [← hc.zero _ hy]
      rw [hsqA hy ⟨le_rfl, zero_le_one⟩, hq]
      norm_num
  have hgsq : ∀ {q : Circle × ℂ}, ‖q.2‖ ≤ 1 → g q ∈ sq '' P := fun {q} hq => by
    simp only [g, if_pos hq]
    exact mem_image_of_mem sq (e.symm (q.1, pj q.2)).2
  have hglow : ∀ {q : Circle × ℂ}, 1 < ‖q.2‖ →
      g q ∈ c '' (F ×ˢ Ico (0 : ℝ) (1 / 2)) := fun {q} hq => by
    simp only [g, if_neg hq.not_ge]
    refine mem_image_of_mem c ⟨(hout hq.le).1, (hout hq.le).2.1, ?_⟩
    exact one_div_lt_one_div_of_lt two_pos (by linarith)
  have hgi : Function.Injective g := fun q q' he => by
    rcases le_or_gt ‖q.2‖ 1 with hq | hq <;> rcases le_or_gt ‖q'.2‖ 1 with hq' | hq'
    · simp only [g, if_pos hq, if_pos hq'] at he
      have := e.symm.injective (Subtype.ext (hsqi (Subtype.prop _) (Subtype.prop _) he))
      simp only [hpj1 hq, hpj1 hq', Prod.mk.injEq, Subtype.mk.injEq] at this
      exact Prod.ext this.1 this.2
    · exact absurd (he ▸ hglow hq') (himg.subset (hgsq hq)).2
    · exact absurd (he.symm ▸ hglow hq) (himg.subset (hgsq hq')).2
    · simp only [g, if_neg hq.not_ge, if_neg hq'.not_ge] at he
      have he' := (hci (hout hq.le).1 (hI (hout hq.le).2)).symm.trans
        ((congrArg ci he).trans (hci (hout hq'.le).1 (hI (hout hq'.le).2)))
      simp only [Prod.mk.injEq] at he'
      have hq0 : 0 < ‖q.2‖ := zero_lt_one.trans hq
      have hn : ‖q.2‖ = ‖q'.2‖ := by simpa using he'.2
      have h2 := e.symm.injective (Subtype.ext he'.1)
      simp only [Prod.mk.injEq] at h2
      refine Prod.ext h2.1 ?_
      have h3 := congrArg Subtype.val h2.2
      simp only [pj, max_eq_right hq.le, ← hn] at h3
      rwa [div_left_inj' (by exact_mod_cast hq0.ne')] at h3
  have hgo : IsOpenEmbedding g := IsOpenEmbedding.of_continuous_injective_isOpenMap hgc hgi
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3)) rfl
      (ι := id) continuous_id Function.injective_id
      TopManifold.SolidTorusGluing.exists_chart_circle_prod_complex
      (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩) hgc hgi)
  let τ : SolidTori 1 :=
    ⟨fun _ => g, fun _ => hgo, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hcl' : closure τ.openSet = sq '' P := by
    rw [τ.closure_openSet]
    refine Subset.antisymm (iUnion_subset fun _ => ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact hgsq (mem_closedBall_zero_iff.1 hq.2)
    · rintro _ ⟨x, hx, rfl⟩
      have hw : ‖((e ⟨x, hx⟩).2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (e ⟨x, hx⟩).2.2
      refine mem_iUnion.2 ⟨0, ((e ⟨x, hx⟩).1, ((e ⟨x, hx⟩).2 : ℂ)), ⟨mem_univ _,
        mem_closedBall_zero_iff.2 hw⟩, ?_⟩
      show g _ = _
      simp only [g, if_pos hw, hpj1 hw, Subtype.coe_eta, Prod.mk.eta, e.symm_apply_apply]
  have hmid : frontier τ.openSet = mid := by
    rw [frontier_openSet_eq]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      have hq1 : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.1 hq.2
      have hy := (hout hq1.ge).1
      refine ⟨((e.symm (q.1, pj q.2) : EuclideanSpace ℝ (Fin 3)), 1 / 2), ⟨hy, rfl⟩, ?_⟩
      show c _ = g q
      simp only [g, if_pos hq1.le]
      conv_rhs => rw [← hc.zero _ hy]
      rw [hsqA hy ⟨le_rfl, zero_le_one⟩]
      norm_num
    · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
      obtain rfl : r = 1 / 2 := hr
      have hyP : y ∈ P := hc.isCompact.isClosed.frontier_subset hy
      have hw : ‖((e ⟨y, hyP⟩).2 : ℂ)‖ = 1 := (hfe _).1 hy
      refine ⟨((e ⟨y, hyP⟩).1, ((e ⟨y, hyP⟩).2 : ℂ)),
        ⟨mem_univ _, mem_sphere_zero_iff_norm.2 hw⟩, ?_⟩
      show g _ = _
      simp only [g, if_pos hw.le, hpj1 hw.le, Subtype.coe_eta, Prod.mk.eta, e.symm_apply_apply]
      conv_lhs => rw [← hc.zero y hy]
      rw [hsqA hy ⟨le_rfl, zero_le_one⟩]
      norm_num
  exact ⟨τ, hcl', hmid⟩

/-- **The height**: that in the collar, one beyond it and zero outside. -/
theorem exists_height {K : ℕ} (hK : HasPiecesOn K ci (c '' (frontier P ×ˢ Icc (0 : ℝ) 1))) :
    ∃ G : EuclideanSpace ℝ (Fin 3) → ℝ, Continuous G ∧ HasPiecesOn (K + 2) G univ ∧
      (∀ x ∈ P, 1 / 2 ≤ G x ↔ x ∉ c '' (frontier P ×ˢ Ico (0 : ℝ) (1 / 2))) ∧
      (∀ x ∈ P, G x ≤ 1 / 2 ↔ x ∈ c '' (frontier P ×ˢ Icc (0 : ℝ) (1 / 2))) ∧
      ∀ x ∉ P, G x = 0 := by
  classical
  set F := frontier P
  set A := c '' (F ×ˢ Icc (0 : ℝ) 1)
  set low := c '' (F ×ˢ Ico (0 : ℝ) 1)
  have hA : IsClosed A := hc.isClosed_image
  have hrest : IsClosed (P \ low) := hc.isClosed_rest
  have hI : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hci : ∀ {y r}, y ∈ F → r ∈ Icc (0 : ℝ) 1 → ci (c (y, r)) = (y, r) :=
    fun hy hr => hc.leftInv ⟨hy, hr⟩
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    if x ∈ A then (ci x).2 else if x ∈ P then 1 else 0
  have hGA : ∀ {y r}, y ∈ F → r ∈ Icc (0 : ℝ) 1 → G (c (y, r)) = r := fun {y r} hy hr => by
    simp only [G, if_pos (show c (y, r) ∈ A from mem_image_of_mem c ⟨hy, hr⟩), hci hy hr]
  have hGrest : EqOn G (fun _ => 1) (P \ low) := fun x hx => by
    by_cases hxA : x ∈ A
    · obtain ⟨y, hy, rfl⟩ := exists_eq_top hxA hx.2
      exact hGA hy (right_mem_Icc.2 zero_le_one)
    · simp only [G, if_neg hxA, if_pos hx.1]
  have hGout : EqOn G (fun _ => 0) (interior P)ᶜ := fun x hx => by
    by_cases hxP : x ∈ P
    · have hxF : x ∈ F := ⟨subset_closure hxP, hx⟩
      conv_lhs => rw [← hc.zero x hxF]
      exact hGA hxF (left_mem_Icc.2 zero_le_one)
    · simp only [G, if_neg (show x ∉ A from fun h' => hxP (image_subset_iff.2 hc.mapsTo h')),
        if_neg hxP]
  have hGc : Continuous G := by
    rw [← continuousOn_univ, show (univ : Set (EuclideanSpace ℝ (Fin 3))) =
      A ∪ P \ low ∪ (interior P)ᶜ from ?_]
    · exact (((continuous_snd.comp_continuousOn hc.continuousOn_inv).congr
        fun x hx => if_pos hx).union_of_isClosed
        (continuousOn_const.congr hGrest) hA hrest).union_of_isClosed
        (continuousOn_const.congr hGout) (hA.union hrest) isOpen_interior.isClosed_compl
    · rw [hc.union_rest, eq_comm, eq_univ_iff_forall]
      exact fun x => (em (x ∈ interior P)).imp (fun h' => interior_subset h') id
  obtain ⟨L, hL⟩ := hK
  have hGK : HasPiecesOn (K + 2) G univ := by
    refine ⟨Fin.append (fun i => AffineMap.snd.comp (L i))
      ![AffineMap.const ℝ _ 1, AffineMap.const ℝ _ 0], fun x _ => ?_⟩
    by_cases hxA : x ∈ A
    · obtain ⟨i, hi⟩ := hL x hxA
      exact ⟨Fin.castAdd 2 i, by simp [G, hxA, hi]⟩
    · by_cases hxP : x ∈ P
      · exact ⟨Fin.natAdd K 0, by simp [G, hxA, hxP]⟩
      · exact ⟨Fin.natAdd K 1, by simp [G, hxA, hxP]⟩
  refine ⟨G, hGc, hGK, fun x hxP => ⟨fun hx => ?_, fun hl => ?_⟩,
    fun x hxP => ⟨fun hx => ?_, ?_⟩, fun x hxP => hGout fun h' => hxP (interior_subset h')⟩
  · rintro ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
    rw [hGA hy ⟨hr.1, by linarith [hr.2]⟩] at hx
    linarith [hr.2]
  · by_cases hxA : x ∈ A
    · obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hxA
      exact (hGA hy hr).ge.trans' (not_lt.1 fun hlt => hl ⟨(y, r), ⟨hy, hr.1, hlt⟩, rfl⟩)
    · simp only [G, if_neg hxA, if_pos hxP]
      norm_num
  · by_cases hxA : x ∈ A
    · obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hxA
      exact ⟨(y, r), ⟨hy, hr.1, (hGA hy hr) ▸ hx⟩, rfl⟩
    · simp only [G, if_neg hxA, if_pos hxP] at hx
      norm_num at hx
  · rintro ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
    exact (hGA hy (hI hr)).le.trans hr.2

end IsFrontierCollar

variable {t : ℕ} {P : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : P, FundamentalGroup P x}

/-- **The inner side of a collar.** -/
theorem exists_halfCollar (hP : IsSeifertLevel t P h) (e : P ≃ₜ Canon.SolidTorus) :
    ∃ c ci τ φ, IsHalfCollar P c ci τ φ ∧ ∀ {u : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))},
      IsPolyhedronWith u X → P ⊆ X →
      IsPolyhedronWith ((128 * u + 2 * (iteratedExp 30 (t + 30) + 2) ^ 2 + 2) ^ 12 * 200 ^ 12)
          (closure τ.openSet) ∧
        IsPolyhedronWith ((128 * u + 2 * (iteratedExp 30 (t + 30) + 2) ^ 2 + 2) ^ 12 * 200 ^ 12)
          (X \ τ.openSet) := by
  classical
  obtain ⟨c, ci, hcc, hcX, hinv, hcic, hc0, -, htop, -, hciK⟩ :=
    exists_collar hP.polyhedron hP.isManifold
  have hc : IsFrontierCollar P c ci :=
    ⟨hP.polyhedron.isCompact, hcc, hcX, hinv.1, hcic, hc0, htop⟩
  set F := frontier P
  set half := c '' (F ×ˢ Icc (0 : ℝ) (1 / 2))
  set mid := c '' (F ×ˢ {(1 / 2 : ℝ)})
  have hI : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  obtain ⟨H, hH0, hHoff, hHA⟩ := hc.exists_squeeze
  let sq : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    if hx : x ∈ P then H (⟨x, hx⟩, 1) else x
  have hsq : ∀ x : P, sq x = H (x, 1) := fun x => dif_pos x.2
  have hsqc : ContinuousOn sq P := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (H.continuous.comp (f := fun x : P => (x, (1 : I)))
      (by fun_prop))).congr fun x => (hsq x).symm
  have hsqA : ∀ {y r}, y ∈ F → r ∈ Icc (0 : ℝ) 1 → sq (c (y, r)) = c (y, (1 + r) / 2) :=
    fun {y r} hy hr => (hsq ⟨_, hcX ⟨hy, hr⟩⟩).trans (hHA _ y r hy hr rfl)
  obtain ⟨hsqi, himg, himgint, hfr⟩ := hc.image_squeeze hsqc
    (fun x hx => by rw [hsq ⟨x, hx⟩]; exact (H _).2)
    (fun x hx hxA => (hsq ⟨x, hx⟩).trans (congrArg Subtype.val (hHoff ⟨x, hx⟩ hxA))) hsqA
  obtain ⟨τ, hcl', hmid⟩ := hc.exists_solidTori e (hP.mem_frontier_iff_norm e) hsqc hsqi hsqA himg
  change frontier τ.openSet = mid at hmid
  have hopen : τ.openSet = sq '' P \ mid := by
    rw [← hcl', ← hmid, τ.isOpen_openSet.frontier_eq, sdiff_sdiff_cancel_left subset_closure]
  have hdiff : P \ τ.openSet = half := by
    ext x
    rw [hopen, himg]
    constructor
    · rintro ⟨hxP, hn⟩
      by_contra hxh
      exact hn ⟨⟨hxP, fun hl => hxh (image_mono (prod_mono le_rfl Ico_subset_Icc_self) hl)⟩,
        fun hm => hxh (image_mono (prod_mono le_rfl
          (singleton_subset_iff.2 (right_mem_Icc.2 (by norm_num)))) hm)⟩
    · rintro ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
      refine ⟨hc.mapsTo ⟨hy, hI hr⟩, fun ⟨⟨_, hl⟩, hm⟩ => ?_⟩
      rcases hr.2.eq_or_lt with rfl | hlt
      · exact hm ⟨(y, 1 / 2), ⟨hy, rfl⟩, rfl⟩
      · exact hl ⟨(y, r), ⟨hy, hr.1, hlt⟩, rfl⟩
  have : CompactSpace P := isCompact_iff_compactSpace.1 hc.isCompact
  let φ : P ≃ₜ ↥(closure τ.openSet) :=
    ((continuousOn_iff_continuous_domRestrict.1 hsqc).isClosedEmbedding
      (hsqi.injective)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by rw [hcl']; exact (image_eq_range sq P).symm))
  have hφ : ∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = sq x := fun _ => rfl
  refine ⟨c, ci, τ, φ, ⟨hcc.mono (prod_mono le_rfl hI), hinv.1.mono (prod_mono le_rfl hI),
    hcic.mono (image_mono (prod_mono le_rfl hI)), hc0, hcl' ▸ himgint, hdiff, hmid, fun x => ?_,
    H, hH0, fun x => ((hφ x).trans (hsq x)).symm⟩, fun {u X} hX hPX => ?_⟩
  · rw [hφ, hcl', hfr]
    constructor
    · rintro ⟨⟨y, r⟩, ⟨hy, hr⟩, he⟩
      obtain rfl : r = 1 / 2 := hr
      have hy0 : sq (c (y, 0)) = c (y, 1 / 2) :=
        (hsqA hy ⟨le_rfl, zero_le_one⟩).trans (by norm_num)
      rwa [← hsqi (hcX (show (y, (0 : ℝ)) ∈ F ×ˢ Icc (0 : ℝ) 1 from ⟨hy, le_rfl, zero_le_one⟩))
        x.2 (hy0.trans he), hc0 y hy]
    · refine fun hx => ⟨(x.1, 1 / 2), ⟨hx, rfl⟩, ?_⟩
      conv_rhs => rw [← hc0 _ hx]
      rw [hsqA hx ⟨le_rfl, zero_le_one⟩]
      norm_num
  obtain ⟨G, hGc, hGK, hupper, hlower, hout⟩ := hc.exists_height hciK
  have hGK' : HasPiecesOn (iteratedExp 30 (t + 30) + 2) (fun x => -G x) univ :=
    let ⟨M, hM⟩ := hGK
    ⟨fun i => -M i, fun x hx => (hM x hx).imp fun i hi => by simp [hi]⟩
  have hV : closure τ.openSet = X ∩ {x | 1 / 2 ≤ G x} := by
    rw [hcl', himg]
    ext x
    refine ⟨fun hx => ⟨hPX hx.1, (hupper x hx.1).2 hx.2⟩, fun ⟨_, hx⟩ => ?_⟩
    have hxP : x ∈ P := by_contra fun hxP => by
      rw [mem_ofPred_eq, hout x hxP] at hx
      norm_num at hx
    exact ⟨hxP, (hupper x hxP).1 hx⟩
  have hC : X \ τ.openSet = X ∩ {x | -(1 / 2) ≤ -G x} := by
    ext x
    refine and_congr_right fun _ => ?_
    rw [mem_ofPred_eq, neg_le_neg_iff]
    by_cases hxP : x ∈ P
    · rw [hlower x hxP]
      exact ⟨fun hn => hdiff.subset ⟨hxP, hn⟩, fun hh => (hdiff.superset hh).2⟩
    · refine iff_of_true (fun hin => hxP (interior_subset
        (himgint (hcl' ▸ subset_closure hin)))) ?_
      rw [hout x hxP]
      norm_num
  exact ⟨hV ▸ hX.superlevel (hGK.mono_set (subset_univ _)) hGc.continuousOn _,
    hC ▸ hX.superlevel (hGK'.mono_set (subset_univ _)) hGc.neg.continuousOn _⟩

end LowDimensionalTopology.Tower

end
