/-
The group of a radially layered domain with a deeper shrinking layer.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RadialLayers
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Generation
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.TopologicalFour.BallSurfaces.Complement.PushingDown
import Mathlib.Analysis.Convex.Contractible

/-!
# Domains with four kinds of slices

Let a domain be star-shaped below a radius `b₁` with slices the sphere less `E` at the radii in
`(a₁, b₁)`, retract radially on `(a₁, b)` onto the sphere less `K` at a radius `r₁`, have slices
the sphere less `G` at the radii in `(a, b)` and retract radially above `a` onto the sphere less
`Γ` at a radius `r₀`.  Its group is the push-out of the groups of the layers `K` and `Γ` over that
of the layer `G`, with the loops off `E` killed.  So the domain is simply connected as soon as
homomorphisms on the two layers that agree off `G`, the deeper one trivial off `E`, are trivial.

## Main results

* `FarFloer.HaydenSundberg.exists_layerHom`;
* `FarFloer.HaydenSundberg.isSimplyConnected_of_deep_layers`;
* `FarFloer.HaydenSundberg.eq_one_of_agree_of_killed`.
-/

open Set Metric Topology unitInterval

noncomputable section

namespace FarFloer.HaydenSundberg

open FundamentalGroup

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {C Λ : Set E4}

/-- A point with a positive radius is that radius times its direction. -/
theorem norm_smul_direction {y : E4} (hy : 0 < ‖y‖) : ‖y‖ • ‖y‖⁻¹ • y = y := by
  rw [smul_smul, mul_inv_cancel₀ hy.ne', one_smul]

/-- The direction of a point with a positive radius lies on the sphere. -/
theorem direction_mem_sphere {y : E4} (hy : 0 < ‖y‖) : ‖y‖⁻¹ • y ∈ sphere (0 : E4) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy.ne']

/-- **The radial retraction of a layer, on loops.**  Where the points of a domain at the radii in
`J` have their direction off `Λ` and radial segments to the radius `r`, the class of a loop at
those radii is the value on its loop of directions of one homomorphism on the layer. -/
theorem exists_layerHom {J : Set ℝ} {m r : ℝ} (hJ : ∀ ρ ∈ J, 0 < ρ) (hm : 0 < m)
    (hlift : ∀ x ∈ sphere (0 : E4) 1 \ Λ, r • x ∈ C)
    (hseg : ∀ y ∈ C, ‖y‖ ∈ J → ∀ s : I, ((1 - (s : ℝ)) * ‖y‖ + s * r) • (‖y‖⁻¹ • y) ∈ C)
    (w : ↥(sphere (0 : E4) 1 \ Λ)) (hp : m • (w : E4) ∈ C) (hmJ : m ∈ J) :
    ∃ φ : FundamentalGroup ↥(sphere (0 : E4) 1 \ Λ) w →* FundamentalGroup C ⟨_, hp⟩,
      ∀ (γ : Path (⟨_, hp⟩ : C) ⟨_, hp⟩) (q : Path w w), (∀ t, ‖(γ t : E4)‖ ∈ J) →
        (∀ t, (q t : E4) = ‖(γ t : E4)‖⁻¹ • (γ t : E4)) →
        φ (fromPath (Path.Homotopic.Quotient.mk q)) =
          fromPath (Path.Homotopic.Quotient.mk γ) := by
  set p₀ : C := ⟨m • (w : E4), hp⟩
  obtain ⟨hnp, hdp⟩ := norm_smul_mem_sphere w.2.1 hm
  let L : C(↥(sphere (0 : E4) 1 \ Λ), C) := ⟨fun x => ⟨r • (x : E4), hlift x x.2⟩, by fun_prop⟩
  let seg : Path p₀ (L w) :=
    { toFun := fun s => ⟨((1 - (s : ℝ)) * m + s * r) • (w : E4), by
        have h := hseg p₀ hp (by rw [show ‖(p₀ : E4)‖ = m from hnp]; exact hmJ) s
        rwa [show ‖(p₀ : E4)‖⁻¹ • (p₀ : E4) = w from hdp, show ‖(p₀ : E4)‖ = m from hnp] at h⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [p₀])
      target' := Subtype.ext (by simp [L]) }
  refine ⟨(fundamentalGroupMulEquivOfPath seg.symm).toMonoidHom.comp (map L w),
    fun γ q hγ hq => ?_⟩
  have hne : ∀ t, ‖(γ t : E4)‖ ≠ 0 := fun t => (hJ _ (hγ t)).ne'
  let F : C(I × I, C) := ⟨fun z => ⟨((1 - (z.1 : ℝ)) * ‖(γ z.2 : E4)‖ + z.1 * r) •
      (q z.2 : E4), by rw [hq]; exact hseg _ (γ z.2).2 (hγ z.2) z.1⟩, by
    have hc : Continuous fun z : I × I => (γ z.2 : E4) :=
      continuous_subtype_val.comp (γ.continuous.comp continuous_snd)
    have hs : Continuous fun z : I × I => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((((continuous_const.sub hs).mul hc.norm).add (hs.mul continuous_const)).smul
      (continuous_subtype_val.comp (q.continuous.comp continuous_snd))).subtype_mk _⟩
  have hsq : (γ.trans seg).Homotopic (seg.trans (q.map L.continuous)) :=
    TopologicalFour.homotopic_trans_of_square F γ seg seg (q.map L.continuous)
      (fun s => Subtype.ext (by simp [F, hq, smul_smul, mul_inv_cancel₀ (hne s)]))
      (fun s => Subtype.ext (by simp [F, seg, q.target, γ.target, hnp, p₀]))
      (fun s => Subtype.ext (by simp [F, seg, q.source, γ.source, hnp, p₀]))
      fun s => Subtype.ext (by simp [F, L])
  show fundamentalGroupMulEquivOfPath seg.symm
    (fromPath (Path.Homotopic.Quotient.mk (q.map L.continuous))) = _
  rw [fundamentalGroupMulEquivOfPath_apply]
  have h' := Path.Homotopic.Quotient.eq.2 hsq
  simp only [Path.Homotopic.Quotient.mk_trans] at h'
  simp only [Path.symm_symm, Path.Homotopic.Quotient.mk_symm]
  show (Path.Homotopic.Quotient.mk seg).trans
    ((Path.Homotopic.Quotient.mk (q.map L.continuous)).trans
      (Path.Homotopic.Quotient.mk seg).symm) = _
  rw [← Path.Homotopic.Quotient.trans_assoc, ← h', Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- The points of the domain with radius in an open interval over which the slice is the sphere
less `Λ` form a path-connected set. -/
theorem isPathConnected_of_slices {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hover : ∀ x ∈ sphere (0 : E4) 1, ∀ r ∈ Ioo a b, r • x ∈ C ↔ x ∉ Λ)
    (hc : IsPathConnected (sphere (0 : E4) 1 \ Λ)) :
    IsPathConnected {y : C | ‖(y : E4)‖ ∈ Ioo a b} := by
  have h := ((convex_Ioo a b).isPathConnected (nonempty_Ioo.2 hab)).prod hc
  have h' := h.image (f := fun p => p.1 • p.2) (continuous_fst.smul continuous_snd)
  refine IsInducing.subtypeVal.isPathConnected_iff.2 ?_
  convert h' using 1
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hn : 0 < ‖(y : E4)‖ := ha.trans_lt hy.1
    refine ⟨(‖(y : E4)‖, ‖(y : E4)‖⁻¹ • y), ⟨hy, direction_mem_sphere hn, ?_⟩,
      norm_smul_direction hn⟩
    refine (hover _ (direction_mem_sphere hn) _ hy).1 ?_
    rw [norm_smul_direction hn]
    exact y.2
  · rintro ⟨⟨r, x⟩, ⟨hr, hx, hxΛ⟩, rfl⟩
    refine ⟨⟨r • x, (hover x hx r hr).2 hxΛ⟩, ?_, rfl⟩
    show ‖r • x‖ ∈ Ioo a b
    rwa [(norm_smul_mem_sphere hx (ha.trans_lt hr.1)).1]

/-- **A domain with four kinds of slices is simply connected** when homomorphisms on the layers
`Γ` and `K` that agree on the loops off `G`, the second trivial on the loops off `E`, are
trivial. -/
theorem isSimplyConnected_of_deep_layers {a₁ b₁ a b r₁ r₀ : ℝ} {Γ G K E : Set E4}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ a) (hab : a < b)
    (hr₁ : r₁ ∈ Ioo a₁ b) (hr₀ : a < r₀) (h0 : 0 ∈ C)
    (hstar : StarConvex ℝ 0 (C ∩ {y | ‖y‖ < b₁}))
    (hoverE : ∀ x ∈ sphere (0 : E4) 1, ∀ r ∈ Ioo a₁ b₁, r • x ∈ C ↔ x ∉ E)
    (hliftK : ∀ x ∈ sphere (0 : E4) 1 \ K, r₁ • x ∈ C)
    (hK : ∀ y ∈ C, ‖y‖ ∈ Ioo a₁ b → ‖y‖⁻¹ • y ∉ K ∧
      ∀ s : I, ((1 - (s : ℝ)) * ‖y‖ + s * r₁) • (‖y‖⁻¹ • y) ∈ C)
    (hoverG : ∀ x ∈ sphere (0 : E4) 1, ∀ r ∈ Ioo a b, r • x ∈ C ↔ x ∉ G)
    (hliftΓ : ∀ x ∈ sphere (0 : E4) 1 \ Γ, r₀ • x ∈ C)
    (hΓ : ∀ y ∈ C, a < ‖y‖ → ‖y‖⁻¹ • y ∉ Γ ∧
      ∀ s : I, ((1 - (s : ℝ)) * ‖y‖ + s * r₀) • (‖y‖⁻¹ • y) ∈ C)
    (hcE : IsPathConnected (sphere (0 : E4) 1 \ E)) (hcG : IsPathConnected (sphere (0 : E4) 1 \ G))
    (hcK : IsPathConnected (sphere (0 : E4) 1 \ K)) (hcΓ : IsPathConnected (sphere (0 : E4) 1 \ Γ))
    (u : E4) (huΓ : u ∈ sphere (0 : E4) 1 \ Γ) (huK : u ∈ sphere (0 : E4) 1 \ K) (huG : u ∉ G)
    (huE : u ∉ E)
    (hkill : ∀ {H : Type} [Group H] (φ : FundamentalGroup _ (⟨u, huΓ⟩ : ↥(sphere (0 : E4) 1 \ Γ))
        →* H) (ψ : FundamentalGroup _ (⟨u, huK⟩ : ↥(sphere (0 : E4) 1 \ K)) →* H),
      (∀ (q : Path (⟨u, huΓ⟩ : ↥(sphere (0 : E4) 1 \ Γ)) ⟨u, huΓ⟩)
        (q' : Path (⟨u, huK⟩ : ↥(sphere (0 : E4) 1 \ K)) ⟨u, huK⟩),
        (∀ t, (q t : E4) ∉ G) → (∀ t, (q' t : E4) = q t) →
          φ (fromPath (Path.Homotopic.Quotient.mk q)) =
            ψ (fromPath (Path.Homotopic.Quotient.mk q'))) →
      (∀ q' : Path (⟨u, huK⟩ : ↥(sphere (0 : E4) 1 \ K)) ⟨u, huK⟩, (∀ t, (q' t : E4) ∉ E) →
        ψ (fromPath (Path.Homotopic.Quotient.mk q')) = 1) → φ = 1 ∧ ψ = 1) :
    IsSimplyConnected C := by
  set m := (a + b) / 2 with hm
  set m₁ := (a₁ + b₁) / 2 with hm₁
  have hma : a < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  have hma₁ : a₁ < m₁ := by rw [hm₁]; linarith
  have hmb₁ : m₁ < b₁ := by rw [hm₁]; linarith
  have hx : u ∈ sphere (0 : E4) 1 := huΓ.1
  have hp : m • u ∈ C := (hoverG u hx m ⟨hma, hmb⟩).2 huG
  have hp₁ : m₁ • u ∈ C := (hoverE u hx m₁ ⟨hma₁, hmb₁⟩).2 huE
  obtain ⟨hnp, hdp⟩ := norm_smul_mem_sphere hx (show 0 < m by linarith)
  obtain ⟨hnp₁, hdp₁⟩ := norm_smul_mem_sphere hx (show 0 < m₁ by linarith)
  set p₀ : C := ⟨m • u, hp⟩
  set p₁ : C := ⟨m₁ • u, hp₁⟩
  obtain ⟨φ, hφ⟩ := exists_layerHom (J := Ioi a) (fun ρ hρ => by linarith [mem_Ioi.1 hρ])
    (by linarith) hliftΓ (fun y hy hya => (hΓ y hy hya).2) ⟨u, huΓ⟩ hp hma
  obtain ⟨ψ, hψ⟩ := exists_layerHom (J := Ioo a₁ b) (fun ρ hρ => by linarith [hρ.1])
    (by linarith) hliftK (fun y hy hya => (hK y hy hya).2) ⟨u, huK⟩ hp ⟨by linarith, hmb⟩
  -- the pieces: above `a`, below `b`, and below `b` the cover by `(a₁, b)` and the small ball
  set U : Set C := {y | a < ‖(y : E4)‖} with hUdef
  set V : Set C := {y | ‖(y : E4)‖ < b} with hVdef
  set U₁ : Set C := {y | ‖(y : E4)‖ ∈ Ioo a₁ b} with hU₁def
  set V₁ : Set C := {y | ‖(y : E4)‖ < b₁} with hV₁def
  have hnC : Continuous fun y : C => ‖(y : E4)‖ := continuous_norm.comp continuous_subtype_val
  have hV₁s : IsSimplyConnected V₁ := by
    have := hstar.contractibleSpace ⟨0, h0, by simpa using ha₁.trans hab₁⟩
    let e : ↥(C ∩ {y | ‖y‖ < b₁}) ≃ₜ V₁ :=
      { toFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  have hovE : IsPathConnected {y : C | ‖(y : E4)‖ ∈ Ioo a₁ b₁} :=
    isPathConnected_of_slices ha₁.le hab₁ hoverE hcE
  have hovG : IsPathConnected (U ∩ V) :=
    isPathConnected_of_slices (by linarith) hab hoverG hcG
  -- a piece that retracts radially onto a path-connected layer is path-connected
  have hconn : ∀ (J : Set ℝ) (Λ : Set E4) (r : ℝ), Convex ℝ J → r ∈ J → (∀ ρ ∈ J, 0 < ρ) →
      (∀ x ∈ sphere (0 : E4) 1 \ Λ, r • x ∈ C) → IsPathConnected (sphere (0 : E4) 1 \ Λ) →
      (∀ y ∈ C, ‖y‖ ∈ J → ‖y‖⁻¹ • y ∉ Λ ∧
        ∀ s : I, ((1 - (s : ℝ)) * ‖y‖ + s * r) • (‖y‖⁻¹ • y) ∈ C) →
      IsPathConnected {y : C | ‖(y : E4)‖ ∈ J} := by
    intro J Λ r hJc hrJ hJ hl hc hup
    have := isPathConnected_iff_pathConnectedSpace.1 hc
    obtain ⟨x₀, hx₀⟩ := hc.nonempty
    let L : C(↥(sphere (0 : E4) 1 \ Λ), C) := ⟨fun x => ⟨r • (x : E4), hl x x.2⟩, by fun_prop⟩
    have hLJ : ∀ x, L x ∈ {y : C | ‖(y : E4)‖ ∈ J} := fun x => by
      show ‖r • (x : E4)‖ ∈ J
      rwa [(norm_smul_mem_sphere x.2.1 (hJ r hrJ)).1]
    refine ⟨L ⟨x₀, hx₀⟩, hLJ _, fun {y} hy => ?_⟩
    have hn := hJ _ hy
    let d : ↥(sphere (0 : E4) 1 \ Λ) :=
      ⟨‖(y : E4)‖⁻¹ • (y : E4), direction_mem_sphere hn, (hup y y.2 hy).1⟩
    refine JoinedIn.trans ⟨((PathConnectedSpace.somePath (⟨x₀, hx₀⟩ : ↥(sphere (0 : E4) 1 \ Λ))
        d).map
      L.continuous), fun t => hLJ _⟩ (JoinedIn.symm ?_)
    refine ⟨⟨⟨fun s => ⟨_, (hup y y.2 hy).2 s⟩, by fun_prop⟩, Subtype.ext ?_, Subtype.ext ?_⟩,
      fun s => ?_⟩
    · simp [smul_smul, mul_inv_cancel₀ hn.ne']
    · simp [L, d]
    · have hρ : (1 - (s : ℝ)) * ‖(y : E4)‖ + s * r ∈ J :=
        hJc hy hrJ (sub_nonneg.2 s.2.2) s.2.1 (by ring)
      show ‖((1 - (s : ℝ)) * ‖(y : E4)‖ + s * r) • (‖(y : E4)‖⁻¹ • (y : E4))‖ ∈ J
      rwa [(norm_smul_mem_sphere (direction_mem_sphere hn) (hJ _ hρ)).1]
  have hUc : IsPathConnected U :=
    hconn (Ioi a) Γ r₀ (convex_Ioi a) hr₀ (fun ρ hρ => by linarith [mem_Ioi.1 hρ]) hliftΓ hcΓ
      fun y hy h => hΓ y hy h
  have hU₁c : IsPathConnected U₁ :=
    hconn (Ioo a₁ b) K r₁ (convex_Ioo a₁ b) hr₁ (fun ρ hρ => by linarith [hρ.1]) hliftK hcK hK
  have hU₁V : U₁ ⊆ V := fun y hy => hy.2
  have hV₁V : V₁ ⊆ V := fun y (hy : ‖(y : E4)‖ < b₁) => show ‖(y : E4)‖ < b by linarith
  have hVeq : U₁ ∪ V₁ = V := by
    refine Subset.antisymm (union_subset hU₁V hV₁V) fun y hy => ?_
    rcases le_or_gt b₁ ‖(y : E4)‖ with h | h
    · exact Or.inl ⟨hab₁.trans_le h, hy⟩
    · exact Or.inr h
  have hp₁U : p₁ ∈ U₁ ∩ V₁ :=
    ⟨show ‖m₁ • u‖ ∈ Ioo a₁ b by rw [hnp₁]; constructor <;> linarith,
      show ‖m₁ • u‖ < b₁ by rw [hnp₁]; linarith⟩
  have hp₀U : p₀ ∈ U ∩ V :=
    ⟨show a < ‖m • u‖ by rw [hnp]; linarith, show ‖m • u‖ < b by rw [hnp]; linarith⟩
  have hVc : IsPathConnected V := by
    rw [← hVeq]
    exact hU₁c.union hV₁s.isPathConnected ⟨p₁, hp₁U⟩
  have hUV : U ∪ V = univ := eq_univ_of_forall fun y =>
    (le_or_gt b ‖(y : E4)‖).imp (fun h => lt_of_lt_of_le hab h) id
  -- the direction of a loop at radii of a layer
  have hdir : ∀ (Λ : Set E4) (hu : u ∈ sphere (0 : E4) 1 \ Λ) (γ : Path p₀ p₀),
      (∀ t, 0 < ‖(γ t : E4)‖) → (∀ t, ‖(γ t : E4)‖⁻¹ • (γ t : E4) ∉ Λ) →
      ∃ q : Path (⟨u, hu⟩ : ↥(sphere (0 : E4) 1 \ Λ)) ⟨u, hu⟩,
        ∀ t, (q t : E4) = ‖(γ t : E4)‖⁻¹ • (γ t : E4) := by
    intro Λ hu γ hpos hoff
    have hc : Continuous fun t => (γ t : E4) := continuous_subtype_val.comp γ.continuous
    exact ⟨⟨⟨fun t => ⟨_, direction_mem_sphere (hpos t), hoff t⟩,
      ((hc.norm.inv₀ fun t => (hpos t).ne').smul hc).subtype_mk _⟩,
      Subtype.ext (show ‖(γ 0 : E4)‖⁻¹ • (γ 0 : E4) = u by rw [γ.source]; exact hdp),
      Subtype.ext (show ‖(γ 1 : E4)‖⁻¹ • (γ 1 : E4) = u by rw [γ.target]; exact hdp)⟩,
      fun t => rfl⟩
  obtain ⟨hφ1, hψ1⟩ := hkill φ ψ (fun q q' hq he => by
      let γ : Path p₀ p₀ :=
        { toFun := fun t => ⟨m • (q t : E4), (hoverG _ (q t).2.1 m ⟨hma, hmb⟩).2 (hq t)⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext (by simp [p₀])
          target' := Subtype.ext (by simp [p₀]) }
      have hn : ∀ t, ‖(γ t : E4)‖ = m :=
        fun t => (norm_smul_mem_sphere (q t).2.1 (by linarith)).1
      have hd : ∀ t, ‖(γ t : E4)‖⁻¹ • (γ t : E4) = q t :=
        fun t => (norm_smul_mem_sphere (q t).2.1 (by linarith)).2
      rw [hφ γ q (fun t => by rw [hn]; exact hma) fun t => (hd t).symm,
        hψ γ q' (fun t => by rw [hn]; constructor <;> linarith)
          fun t => (he t).trans (hd t).symm])
    fun q' hq' => by
      -- out along the base segment, round the small loop and back
      have hmem : ∀ s : I, ((1 - (s : ℝ)) * m + s * m₁) • u ∈ C := fun s => by
        have h := (hK p₀ hp (by rw [show ‖(p₀ : E4)‖ = m from hnp]; constructor <;> linarith)).2
        have h₁ := (hK p₁ hp₁ (by rw [show ‖(p₁ : E4)‖ = m₁ from hnp₁]; constructor <;> linarith)).2
        simp only [show ‖(p₀ : E4)‖⁻¹ • (p₀ : E4) = u from hdp] at h
        simp only [show ‖(p₀ : E4)‖ = m from hnp] at h
        simp only [show ‖(p₁ : E4)‖⁻¹ • (p₁ : E4) = u from hdp₁] at h₁
        simp only [show ‖(p₁ : E4)‖ = m₁ from hnp₁] at h₁
        -- a point between `m` and `m₁` lies on one of the two segments to `r₁`
        set ρ := (1 - (s : ℝ)) * m + s * m₁
        have hρ : ρ ∈ segment ℝ m₁ m := ⟨s, 1 - s, s.2.1, sub_nonneg.2 s.2.2, by ring,
          by simp [ρ]; ring⟩
        rw [segment_eq_Icc (by linarith)] at hρ
        rcases le_or_gt ρ r₁ with hρr | hρr
        · obtain ⟨α, β, hα, hβ, hsum, hval⟩ :
              ρ ∈ segment ℝ m₁ r₁ := by rw [segment_eq_Icc (hρ.1.trans hρr)]; exact ⟨hρ.1, hρr⟩
          have h' := h₁ ⟨β, hβ, by linarith⟩
          simp only [smul_eq_mul] at hval
          rwa [show (1 - β) * m₁ + β * r₁ = ρ by rw [← hval, ← hsum]; ring] at h'
        · obtain ⟨α, β, hα, hβ, hsum, hval⟩ :
              ρ ∈ segment ℝ r₁ m := by rw [segment_eq_Icc (hρr.le.trans hρ.2)]; exact ⟨hρr.le, hρ.2⟩
          have h' := h ⟨α, hα, by linarith⟩
          simp only [smul_eq_mul] at hval
          rwa [show (1 - α) * m + α * r₁ = ρ by rw [← hval, ← hsum]; ring] at h'
      let sg : Path p₀ p₁ :=
        { toFun := fun s => ⟨_, hmem s⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext (by simp [p₀])
          target' := Subtype.ext (by simp [p₁]) }
      let δ : Path p₁ p₁ :=
        { toFun := fun t => ⟨m₁ • (q' t : E4), (hoverE _ (q' t).2.1 m₁ ⟨hma₁, hmb₁⟩).2 (hq' t)⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext (by simp [p₁])
          target' := Subtype.ext (by simp [p₁]) }
      have hδ : δ.Homotopic (Path.refl p₁) := by
        have := hV₁s.simplyConnectedSpace
        have hV : ∀ t, δ t ∈ V₁ := fun t => by
          show ‖m₁ • (q' t : E4)‖ < b₁
          rw [(norm_smul_mem_sphere (q' t).2.1 (by linarith)).1]
          exact hmb₁
        exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
          ((SimplyConnectedSpace.paths_homotopic (δ.subtypeMk hV)
            (Path.refl (⟨p₁, hp₁U.2⟩ : V₁))).map ⟨Subtype.val, continuous_subtype_val⟩)
      -- the direction of the long loop is the small one up to constant stretches
      let e : Path (⟨u, huK⟩ : ↥(sphere (0 : E4) 1 \ K)) ⟨u, huK⟩ := Path.refl _
      have hd : ∀ (ρ : ℝ) (x : E4), x ∈ sphere (0 : E4) 1 → 0 < ρ →
          (‖ρ • x‖ ∈ Ioo a₁ b ↔ ρ ∈ Ioo a₁ b) := fun ρ x hx hρ => by
        rw [(norm_smul_mem_sphere hx hρ).1]
      have hσr : ∀ s : I, (1 - (s : ℝ)) * m + s * m₁ ∈ Ioo a₁ b := fun s =>
        convex_Ioo a₁ b ⟨by linarith, hmb⟩ ⟨hma₁, by linarith⟩ (sub_nonneg.2 s.2.2) s.2.1 (by ring)
      have hσp : ∀ s : I, 0 < (1 - (s : ℝ)) * m + s * m₁ := fun s => by linarith [(hσr s).1]
      have key := hψ (sg.trans (δ.trans sg.symm)) (e.trans (q'.trans e)) (fun t => by
        simp only [Path.trans_apply, Path.symm_apply]
        split_ifs
        · exact (hd _ u hx (hσp _)).2 (hσr _)
        · exact (hd _ _ (q' _).2.1 (by linarith)).2 ⟨hma₁, by linarith⟩
        · exact (hd _ u hx (hσp _)).2 (hσr _)) fun t => by
        simp only [Path.trans_apply, Path.symm_apply]
        split_ifs
        · exact (norm_smul_mem_sphere hx (hσp _)).2.symm
        · exact (norm_smul_mem_sphere (q' _).2.1 (by linarith)).2.symm
        · exact (norm_smul_mem_sphere hx (hσp _)).2.symm
      simp only [e, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.eq.2 hδ, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.trans_symm] at key
      exact key.trans rfl
  -- loops in either piece die
  have hdieU : ∀ q : Path p₀ p₀, (∀ t, q t ∈ U) →
      fromPath (Path.Homotopic.Quotient.mk q) = (1 : FundamentalGroup C p₀) := fun γ hγ => by
    obtain ⟨q, hq⟩ := hdir Γ huΓ γ (fun t => by linarith [show a < _ from hγ t])
      fun t => (hΓ _ (γ t).2 (hγ t)).1
    rw [← hφ γ q hγ hq, hφ1, MonoidHom.one_apply]
  have hdieU₁ : ∀ q : Path p₀ p₀, (∀ t, q t ∈ U₁) →
      fromPath (Path.Homotopic.Quotient.mk q) = (1 : FundamentalGroup C p₀) := fun γ hγ => by
    obtain ⟨q, hq⟩ := hdir K huK γ (fun t => by linarith [(hγ t).1])
      fun t => (hK _ (γ t).2 (hγ t)).1
    rw [← hψ γ q hγ hq, hψ1, MonoidHom.one_apply]
  have hdieV : ∀ q : Path p₀ p₀, (∀ t, q t ∈ V) →
      fromPath (Path.Homotopic.Quotient.mk q) = (1 : FundamentalGroup C p₀) := fun γ hγ => by
    -- inside the lower piece the small ball is simply connected
    let γ' : Path (⟨p₀, hp₀U.2⟩ : V) ⟨p₀, hp₀U.2⟩ := γ.subtypeMk hγ
    obtain ⟨η, hη⟩ := hU₁c.joinedIn p₀ ⟨by rw [show ‖(p₀ : E4)‖ = m from hnp]; linarith,
      hp₀U.2⟩ p₁ hp₁U.1
    let η' : Path (⟨p₀, hp₀U.2⟩ : V) ⟨p₁, hU₁V hp₁U.1⟩ := η.subtypeMk fun t => hU₁V (hη t)
    have hsV : IsSimplyConnected (Subtype.val ⁻¹' V₁ : Set V) := by
      let e : V₁ ≃ₜ (Subtype.val ⁻¹' V₁ : Set V) :=
        { toFun := fun y => ⟨⟨y.1, hV₁V y.2⟩, y.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      have := hV₁s.simplyConnectedSpace
      exact e.symm.toHomotopyEquiv.simplyConnectedSpace
    have himg : ∀ A : Set C, Subtype.val '' (Subtype.val ⁻¹' A : Set V) = V ∩ A := fun A =>
      Subtype.image_preimage_coe _ _
    obtain ⟨l, hl, hlh⟩ := Path.exists_homotopic_forall_mem_of_isOpen_union
      (U := (Subtype.val ⁻¹' U₁ : Set V)) (V := Subtype.val ⁻¹' V₁)
      ((isOpen_Ioo.preimage hnC).preimage continuous_subtype_val)
      ((isOpen_Iio.preimage hnC).preimage continuous_subtype_val)
      (eq_univ_of_forall fun y => hVeq.superset y.2)
      (IsInducing.subtypeVal.isPathConnected_iff.2
        (by rwa [himg, inter_eq_right.2 hU₁V]))
      hsV
      (IsInducing.subtypeVal.isPathConnected_iff.2 (by
        rw [← preimage_inter, himg, inter_eq_right.2 (inter_subset_right.trans hV₁V)]
        convert hovE using 1
        ext y
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (hb₁.trans_lt hab)⟩, h.2⟩⟩))
      (w := ⟨p₁, hU₁V hp₁U.1⟩) ⟨hp₁U.1, hp₁U.2⟩ ((η'.symm.trans γ').trans η')
    have hlh' := (hlh.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, C)))
    have hloop : ∀ t, ((η.trans (l.map continuous_subtype_val)).trans η.symm) t ∈ U₁ := fun t => by
      simp only [Path.trans_apply, Path.symm_apply]
      split_ifs
      exacts [hη _, hl _, hη _]
    refine Eq.trans ?_ (hdieU₁ _ hloop)
    have e : (η.symm.trans γ).trans η |>.Homotopic (l.map continuous_subtype_val) := by
      refine Path.Homotopic.trans (Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => rfl) hlh')
        (Path.Homotopic.refl _)
      show _ = ((((η'.symm.trans γ').trans η').map continuous_subtype_val) t : C)
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
      split_ifs <;> rfl
    have e' := Path.Homotopic.Quotient.eq.2 e
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e' ⊢
    rw [← e']
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have hCc : PathConnectedSpace C := by
    rw [pathConnectedSpace_iff_univ, ← hUV]
    exact hUc.union hVc ⟨p₀, hp₀U⟩
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨hCc, fun x γ => ?_⟩
  suffices hsub : ∀ g : FundamentalGroup C p₀, g = 1 by
    have e := fundamentalGroupMulEquivOfPathConnected x p₀
    exact Path.Homotopic.Quotient.eq.1
      (e.injective ((hsub _).trans (hsub _).symm) :
        fromPath (Path.Homotopic.Quotient.mk γ) = fromPath (Path.Homotopic.Quotient.mk _))
  intro g
  have htop := eq_top_of_isOpen_union (isOpen_Ioi.preimage hnC) (isOpen_Iio.preimage hnC) hUV hUc
    hVc hovG hp₀U ⊥ (fun q hq => (Subgroup.mem_bot).2 (hdieU q hq))
    fun q hq => (Subgroup.mem_bot).2 (hdieV q hq)
  exact Subgroup.mem_bot.1 (htop ▸ Subgroup.mem_top g)

/-- **The push-out condition from killed loops.**  Let every loop off `Γ` be homotopic there to
one off `G`.  Homomorphisms on the layers `Γ` and `K` that agree off `G` are then trivial as soon
as the homomorphisms on `K` that kill the loops off `G` contractible off `Γ` are trivial. -/
theorem eq_one_of_agree_of_killed {Γ G K : Set E4} {H : Type} [Group H] {u : E4}
    (huΓ : u ∈ sphere (0 : E4) 1 \ Γ) (huK : u ∈ sphere (0 : E4) 1 \ K) (hKG : K ⊆ G)
    (honto : ∀ p : Path (⟨u, huΓ⟩ : ↥(sphere (0 : E4) 1 \ Γ)) ⟨u, huΓ⟩,
      ∃ q : Path (⟨u, huΓ⟩ : ↥(sphere (0 : E4) 1 \ Γ)) ⟨u, huΓ⟩,
        (∀ t, (q t : E4) ∉ G) ∧ p.Homotopic q)
    (hgen : ∀ ψ : FundamentalGroup _ (⟨u, huK⟩ : ↥(sphere (0 : E4) 1 \ K)) →* H,
      (∀ (q : Path (⟨u, huΓ⟩ : ↥(sphere (0 : E4) 1 \ Γ)) ⟨u, huΓ⟩)
        (q' : Path (⟨u, huK⟩ : ↥(sphere (0 : E4) 1 \ K)) ⟨u, huK⟩),
        (∀ t, (q t : E4) ∉ G) → (∀ t, (q' t : E4) = q t) → q.Homotopic (Path.refl _) →
          ψ (fromPath (Path.Homotopic.Quotient.mk q')) = 1) → ψ = 1)
    (φ : FundamentalGroup _ (⟨u, huΓ⟩ : ↥(sphere (0 : E4) 1 \ Γ)) →* H)
    (ψ : FundamentalGroup _ (⟨u, huK⟩ : ↥(sphere (0 : E4) 1 \ K)) →* H)
    (hagree : ∀ (q : Path (⟨u, huΓ⟩ : ↥(sphere (0 : E4) 1 \ Γ)) ⟨u, huΓ⟩)
        (q' : Path (⟨u, huK⟩ : ↥(sphere (0 : E4) 1 \ K)) ⟨u, huK⟩),
        (∀ t, (q t : E4) ∉ G) → (∀ t, (q' t : E4) = q t) →
          φ (fromPath (Path.Homotopic.Quotient.mk q)) =
            ψ (fromPath (Path.Homotopic.Quotient.mk q'))) :
    φ = 1 ∧ ψ = 1 := by
  obtain rfl : ψ = 1 := hgen ψ fun q q' hq he hh => by
    rw [← hagree q q' hq he, Path.Homotopic.Quotient.eq.2 hh]
    exact map_one φ
  refine ⟨MonoidHom.ext fun g => ?_, rfl⟩
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
  obtain rfl : fromPath (Path.Homotopic.Quotient.mk p) = g := hp
  obtain ⟨q, hq, hh⟩ := honto p
  rw [Path.Homotopic.Quotient.eq.2 hh]
  exact hagree q ⟨⟨fun t => ⟨q t, (q t).2.1, fun h => hq t (hKG h)⟩,
    (continuous_subtype_val.comp q.continuous).subtype_mk _⟩, Subtype.ext (by simp),
      Subtype.ext (by simp)⟩ hq fun _ => rfl

end FarFloer.HaydenSundberg
