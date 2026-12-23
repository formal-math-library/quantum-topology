/-
Tangles carried by embeddings of parts of the slab, towards Habiro's Theorem 5.12 on pure braid
commutators.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Stack

/-!
# Tangles carried along sleeves

An embedding of part of the slab that is the identity near the faces carries a tangle lying in
that part to a tangle.  A sleeve is such an embedding of vertical cylinders; squeezed into a band
of heights it gives an embedding of everything off the band and of the cylinders in the band.

## Main definitions

* `Canon.SlabTangle.IsSlabMove`: an embedding of part of the slab, fixed near the faces;
* `Canon.SlabTangle.moved`: a tangle carried by such an embedding;
* `Canon.SlabTangle.bandMove`: a sleeve squeezed into a band of heights.

## Main results

* `Canon.SlabTangle.isSlabMove_bandMove`
* `Canon.SlabTangle.joined_bandMove`: carried tangles along moving bands and sleeves are joined.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Filter

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- The vertical cylinder over a set of the plane. -/
def cylinder (W : Set (ℝ × ℝ)) : Set V := {x | (x 0, x 1) ∈ W}

theorem isOpen_cylinder {W : Set (ℝ × ℝ)} (hW : IsOpen W) : IsOpen (cylinder W) :=
  hW.preimage ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1))

/-- A map with a differentiable left inverse has injective derivative. -/
theorem injective_fderiv_of_leftInverse {f g : V → V} {x : V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (h : LeftInverse g f) : Injective (fderiv ℝ f x) := by
  have hc := (hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := id) (.of_forall fun y => (h y).symm)
  have he := (hasFDerivAt_id x).unique hc
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have := congrArg (fun L : V →L[ℝ] V => L v) he
  simpa [hv] using this

/-- An embedding of the part `O` of the slab into the slab, the identity near the faces. -/
structure IsSlabMove (O : Set V) (G : V → V) : Prop where
  isOpen : IsOpen O
  smooth : ContDiffOn ℝ ∞ G O
  injOn : InjOn G O
  injective_fderiv : ∀ x ∈ O, Injective (fderiv ℝ G x)
  mapsTo : ∀ x ∈ O, x 2 ∈ Ioo (0 : ℝ) 1 → G x 2 ∈ Ioo (0 : ℝ) 1
  fixed : ∃ δ > (0 : ℝ), ∀ x ∈ O, x 2 < δ ∨ 1 - δ < x 2 → G x = x

/-- A sleeve fixes the cylinder outside the open slab. -/
theorem IsSlabMove.eq_self {O : Set V} {G : V → V} (hG : IsSlabMove O G) {x : V} (hx : x ∈ O)
    (hz : x 2 ∉ Ioo (0 : ℝ) 1) : G x = x := by
  obtain ⟨δ, hδ, hfix⟩ := hG.fixed
  simp only [mem_Ioo, not_and_or, not_lt] at hz
  exact hfix x hx (hz.imp (fun h => h.trans_lt hδ) fun h => by linarith)

/-- A tangle carried by an embedding of a part of the slab that contains it. -/
def moved (Γ : SlabTangle n 0) {O : Set V} {G : V → V} (hG : IsSlabMove O G)
    (h : ∀ i t, Γ.toFun i t ∈ O) : SlabTangle n 0 where
  toFun i t := G (Γ.toFun i t)
  smooth i := contDiff_iff_contDiffAt.2 fun t =>
    (hG.smooth.contDiffAt (hG.isOpen.mem_nhds (h i t))).comp t (Γ.smooth i).contDiffAt
  deriv_ne_zero i t _ h0 := by
    have hΓ := ((Γ.smooth i).differentiable (by simp) t).hasDerivAt
    have hd := ((hG.smooth.contDiffAt (hG.isOpen.mem_nhds (h i t))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hΓ
    have h1 := hd.deriv
    simp only [Function.comp_def] at h1
    rw [h0] at h1
    exact Γ.deriv_ne_zero' i t (hG.injective_fderiv _ (h i t) (h1.symm.trans (map_zero _).symm))
  vertical := by
    obtain ⟨δ, hδ, hv⟩ := Γ.vertical
    obtain ⟨ε, hε, hfix⟩ := hG.fixed
    refine ⟨min δ ε, lt_min hδ hε, fun i t ht => ?_⟩
    have he := hv i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => by linarith [min_le_left δ ε])
    rw [hfix _ (h i t), he]
    rw [he]
    simpa using ht.imp (fun h => h.trans_le (min_le_right δ ε))
      fun h => show 1 - ε < t by linarith [min_le_right δ ε]
  mem_slab i t ht := hG.mapsTo _ (h i t) (Γ.mem_slab i t ht)
  injective i j s hs t ht e := Γ.injective i j s hs t ht (hG.injOn (h i s) (h j t) e)
  avoids i t _ := fun ⟨j, _⟩ => j.elim0

@[simp] theorem moved_toFun (Γ : SlabTangle n 0) {O : Set V} {G : V → V} (hG : IsSlabMove O G)
    (h : ∀ i t, Γ.toFun i t ∈ O) (i : Fin n) (t : ℝ) :
    (Γ.moved hG h).toFun i t = G (Γ.toFun i t) := rfl

/-! ### Bands -/

open Classical in
/-- The sleeve `R` over `W` squeezed into the heights from `c` to `c + r`. -/
def bandMove (W : Set (ℝ × ℝ)) (c r : ℝ) (R : V → V) (x : V) : V :=
  if x ∈ cylinder W then
    !₂[R !₂[x 0, x 1, (x 2 - c) / r] 0, R !₂[x 0, x 1, (x 2 - c) / r] 1,
      c + r * R !₂[x 0, x 1, (x 2 - c) / r] 2]
  else x

/-- Where a squeezed sleeve is defined: over `W` and off the band. -/
def bandOpen (W : Set (ℝ × ℝ)) (c r : ℝ) : Set V :=
  cylinder W ∪ ({x | x 2 < c} ∪ {x | c + r < x 2})

theorem isOpen_bandOpen {W : Set (ℝ × ℝ)} (hW : IsOpen W) (c r : ℝ) :
    IsOpen (bandOpen W c r) :=
  (isOpen_cylinder hW).union
    ((isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const).union
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)))

section

variable {W : Set (ℝ × ℝ)} {c r : ℝ} {R : V → V}

/-- A point with the height of the band removed. -/
theorem mem_cylinder_unband {x : V} (hx : x ∈ cylinder W) :
    (!₂[x 0, x 1, (x 2 - c) / r] : V) ∈ cylinder W := by
  simpa [cylinder] using hx

/-- A squeezed sleeve fixes what is off the band. -/
theorem bandMove_eq_self (hR : IsSlabMove (cylinder W) R) (hr : 0 < r) {x : V}
    (hx : x 2 ≤ c ∨ c + r ≤ x 2) : bandMove W c r R x = x := by
  rw [bandMove]
  split_ifs with hm
  · rw [hR.eq_self (mem_cylinder_unband hm)]
    · ext j
      fin_cases j <;> simp
      field_simp
      ring
    · rintro ⟨h1, h2⟩
      simp [lt_div_iff₀ hr, div_lt_iff₀ hr] at h1 h2
      rcases hx with hx | hx <;> linarith
  · rfl

/-- Inside the band a squeezed sleeve stays inside. -/
theorem bandMove_two_mem (hR : IsSlabMove (cylinder W) R) (hr : 0 < r) {x : V}
    (hx : x ∈ cylinder W) (hz : x 2 ∈ Ioo c (c + r)) :
    bandMove W c r R x 2 ∈ Ioo c (c + r) := by
  have h := hR.mapsTo _ (mem_cylinder_unband (c := c) (r := r) hx) (by
    simp [lt_div_iff₀ hr, div_lt_iff₀ hr]
    exact ⟨hz.1, by linarith [hz.2]⟩)
  simp [bandMove, hx]
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

/-- A point where the squeezed sleeve is defined is over `W` or off the band. -/
theorem mem_cylinder_of_mem_band {x : V} (hx : x ∈ bandOpen W c r) (hz : x 2 ∈ Ioo c (c + r)) :
    x ∈ cylinder W := by
  rcases hx with hx | hx | hx
  · exact hx
  · exact absurd hz.1 (lt_asymm hx)
  · exact absurd hz.2 (lt_asymm hx)

/-- A sleeve squeezed into a band inside the slab is an embedding of where it is defined. -/
theorem isSlabMove_bandMove (hW : IsOpen W) (hR : IsSlabMove (cylinder W) R) (hc : 0 ≤ c)
    (hr : 0 < r) (hcr : c + r ≤ 1) :
    IsSlabMove (bandOpen W c r) (bandMove W c r R) := by
  set f : V → V := fun x => !₂[x 0, x 1, (x 2 - c) / r] with hf
  set g : V → V := fun y => !₂[y 0, y 1, c + r * y 2] with hg
  have hgf : LeftInverse g f := fun x => by
    ext j
    fin_cases j <;> simp [hf, hg]
    field_simp
    ring
  have hfg : LeftInverse f g := fun x => by
    ext j
    fin_cases j <;> simp [hf, hg]
    field_simp
  have hfs : ContDiff ℝ ∞ f := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [hf] <;> fun_prop
  have hgs : ContDiff ℝ ∞ g := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [hg] <;> fun_prop
  have hloc : ∀ x ∈ cylinder W, bandMove W c r R =ᶠ[𝓝 x] g ∘ R ∘ f := fun x hx => by
    filter_upwards [(isOpen_cylinder hW).mem_nhds hx] with y hy
    simp [bandMove, hy, hf, hg]
  have hoff : ∀ x ∈ bandOpen W c r, x ∉ cylinder W → bandMove W c r R =ᶠ[𝓝 x] id :=
    fun x hx hxW => by
      have hx' : x ∈ {x : V | x 2 < c} ∪ {x | c + r < x 2} := hx.resolve_left hxW
      filter_upwards [((isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const).union
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2))).mem_nhds hx'] with y hy
      exact bandMove_eq_self hR hr (hy.imp le_of_lt le_of_lt)
  have hRat : ∀ x ∈ cylinder W, ContDiffAt ℝ ∞ R (f x) := fun x hx =>
    hR.smooth.contDiffAt ((isOpen_cylinder hW).mem_nhds (mem_cylinder_unband hx))
  refine ⟨isOpen_bandOpen hW c r, fun x hx => ?_, fun x hx y hy e => ?_, fun x hx => ?_,
    fun x hx hz => ?_, ?_⟩
  · by_cases hxW : x ∈ cylinder W
    · exact ((hgs.contDiffAt.comp x ((hRat x hxW).comp x hfs.contDiffAt)).congr_of_eventuallyEq
        (hloc x hxW)).contDiffWithinAt
    · exact (contDiffAt_id.congr_of_eventuallyEq (hoff x hx hxW)).contDiffWithinAt
  · have hout : ∀ z : V, z 2 ∉ Ioo c (c + r) → bandMove W c r R z = z := fun z hz => by
      simp only [mem_Ioo, not_and_or, not_lt] at hz
      exact bandMove_eq_self hR hr hz
    by_cases hxz : x 2 ∈ Ioo c (c + r) <;> by_cases hyz : y 2 ∈ Ioo c (c + r)
    · have hxW := mem_cylinder_of_mem_band hx hxz
      have hyW := mem_cylinder_of_mem_band hy hyz
      rw [(hloc x hxW).eq_of_nhds, (hloc y hyW).eq_of_nhds] at e
      exact hgf.injective
        (hR.injOn (mem_cylinder_unband hxW) (mem_cylinder_unband hyW) (hfg.injective e))
    · have := bandMove_two_mem hR hr (mem_cylinder_of_mem_band hx hxz) hxz
      rw [e, hout y hyz] at this
      exact absurd this hyz
    · have := bandMove_two_mem hR hr (mem_cylinder_of_mem_band hy hyz) hyz
      rw [← e, hout x hxz] at this
      exact absurd this hxz
    · rwa [hout x hxz, hout y hyz] at e
  · by_cases hxW : x ∈ cylinder W
    · have hR1 := (hRat x hxW).differentiableAt (by simp)
      rw [(hloc x hxW).fderiv_eq,
        fderiv_comp x (hgs.differentiable (by simp) _)
          (hR1.comp x (hfs.differentiable (by simp) _)),
        fderiv_comp x hR1 (hfs.differentiable (by simp) _)]
      exact (injective_fderiv_of_leftInverse (hgs.differentiable (by simp) _)
        (hfs.differentiable (by simp) _) hfg).comp
        ((hR.injective_fderiv _ (mem_cylinder_unband hxW)).comp
          (injective_fderiv_of_leftInverse (hfs.differentiable (by simp) _)
            (hgs.differentiable (by simp) _) hgf))
    · rw [(hoff x hx hxW).fderiv_eq, fderiv_id]
      exact injective_id
  · by_cases hb : x 2 ∈ Ioo c (c + r)
    · have h := bandMove_two_mem hR hr (mem_cylinder_of_mem_band hx hb) hb
      exact ⟨hc.trans_lt h.1, h.2.trans_le hcr⟩
    · simp only [mem_Ioo, not_and_or, not_lt] at hb
      rwa [bandMove_eq_self hR hr hb]
  · obtain ⟨δ, hδ, hfix⟩ := hR.fixed
    refine ⟨r * δ, mul_pos hr hδ, fun x hx hz => ?_⟩
    by_cases hb : x 2 ∈ Ioo c (c + r)
    · have hxW := mem_cylinder_of_mem_band hx hb
      rw [(hloc x hxW).eq_of_nhds, comp_apply, comp_apply,
        hfix _ (mem_cylinder_unband hxW), hgf x]
      rcases hz with hz | hz
      · refine .inl ?_
        simp [div_lt_iff₀ hr]
        nlinarith
      · refine .inr ?_
        simp [lt_div_iff₀ hr]
        nlinarith
    · simp only [mem_Ioo, not_and_or, not_lt] at hb
      exact bandMove_eq_self hR hr hb

end

/-- Along smooth families of bands, sleeves and tangles the carried tangles are joined. -/
theorem joined_bandMove {W : Set (ℝ × ℝ)} (hW : IsOpen W) {Ψ : ℝ → SlabTangle n 0}
    {c r : ℝ → ℝ} {R : ℝ → V → V} (hR : ∀ s, IsSlabMove (cylinder W) (R s))
    (hRs : ContDiffOn ℝ ∞ (fun q : ℝ × V => R q.1 q.2) (univ ×ˢ cylinder W))
    (hcs : ContDiff ℝ ∞ c) (hrs : ContDiff ℝ ∞ r) {m : ℝ} (hm : 0 < m) (hmr : ∀ s, m ≤ r s)
    (hc : ∀ s, 0 ≤ c s) (hcr : ∀ s, c s + r s ≤ 1)
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2) {δ : ℝ} (hδ : 0 < δ)
    (hΨv : ∀ s i t, t < δ ∨ 1 - δ < t → (Ψ s).toFun i t = !₂[(i : ℝ) + 1, 0, t])
    (hRv : ∀ s, ∀ x ∈ cylinder W, x 2 < δ ∨ 1 - δ < x 2 → R s x = x)
    (hmem : ∀ s i t, (Ψ s).toFun i t ∈ bandOpen W (c s) (r s)) :
    Joined
      ((Ψ 0).moved (isSlabMove_bandMove hW (hR 0) (hc 0) (hm.trans_le (hmr 0)) (hcr 0)) (hmem 0))
      ((Ψ 1).moved (isSlabMove_bandMove hW (hR 1) (hc 1) (hm.trans_le (hmr 1)) (hcr 1))
        (hmem 1)) := by
  have hr : ∀ s, 0 < r s := fun s => hm.trans_le (hmr s)
  refine ⟨fun s => (Ψ s).moved (isSlabMove_bandMove hW (hR s) (hc s) (hr s) (hcr s)) (hmem s),
    fun i => contDiff_iff_contDiffAt.2 fun q => ?_,
    ⟨min δ (m * δ), lt_min hδ (mul_pos hm hδ), fun s i t ht => ?_⟩, fun i t _ => ⟨rfl, rfl⟩⟩
  · have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2 j :=
      contDiff_euclidean.1 (hΨ i)
    by_cases hq : (Ψ q.1).toFun i q.2 ∈ cylinder W
    · have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => (!₂[(Ψ q.1).toFun i q.2 0, (Ψ q.1).toFun i q.2 1,
          ((Ψ q.1).toFun i q.2 2 - c q.1) / r q.1] : V) := contDiff_euclidean.2 fun j => by
        fin_cases j <;> simp
        exacts [hp 0, hp 1, ((hp 2).sub (hcs.comp contDiff_fst)).div (hrs.comp contDiff_fst)
          fun q => (hr q.1).ne']
      have hRf : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => R q.1
          (!₂[(Ψ q.1).toFun i q.2 0, (Ψ q.1).toFun i q.2 1,
            ((Ψ q.1).toFun i q.2 2 - c q.1) / r q.1]) j) q := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp q
          ((hRs.contDiffAt ((isOpen_univ.prod (isOpen_cylinder hW)).mem_nhds
            ⟨mem_univ _, mem_cylinder_unband (c := c q.1) (r := r q.1) hq⟩)).comp q
              (contDiff_fst.prodMk hf).contDiffAt)
      refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_euclidean.2 fun j => ?_ :
          ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (!₂[_, _, _] : V)) q)
        (((hΨ i).continuous.isOpen_preimage _ (isOpen_cylinder hW)).eventually_mem hq |>.mono
          fun p hp => if_pos hp)
      fin_cases j <;> simp
      exacts [hRf 0, hRf 1, (hcs.comp contDiff_fst).contDiffAt.add
        ((hrs.comp contDiff_fst).contDiffAt.mul (hRf 2))]
    · have hout : (Ψ q.1).toFun i q.2 2 < c q.1 ∨ c q.1 + r q.1 < (Ψ q.1).toFun i q.2 2 :=
        (hmem q.1 i q.2).resolve_left hq
      refine (hΨ i).contDiffAt.congr_of_eventuallyEq ?_
      have hopen : IsOpen {p : ℝ × ℝ | (Ψ p.1).toFun i p.2 2 < c p.1 ∨
          c p.1 + r p.1 < (Ψ p.1).toFun i p.2 2} :=
        (isOpen_lt (hp 2).continuous (hcs.continuous.comp continuous_fst)).union
          (isOpen_lt ((hcs.continuous.comp continuous_fst).add
            (hrs.continuous.comp continuous_fst)) (hp 2).continuous)
      filter_upwards [hopen.mem_nhds hout] with p hp
      exact bandMove_eq_self (hR p.1) (hr p.1) (hp.imp le_of_lt le_of_lt)
  · have he := hΨv s i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => by linarith [min_le_left δ (m * δ)])
    rw [moved_toFun, he]
    by_cases hb : t ∈ Ioo (c s) (c s + r s)
    · have hxW : (!₂[(i : ℝ) + 1, 0, t] : V) ∈ cylinder W :=
        mem_cylinder_of_mem_band (he ▸ hmem s i t) (by simpa using hb)
      rw [bandMove, if_pos hxW, hRv s _ (mem_cylinder_unband hxW)]
      · ext j
        fin_cases j <;> simp
        field_simp [(hr s).ne']
        ring
      · simp only [div_lt_iff₀ (hr s), lt_div_iff₀ (hr s), Matrix.cons_val]
        rcases ht with ht | ht
        · left
          nlinarith [min_le_right δ (m * δ), hmr s, hc s]
        · right
          nlinarith [min_le_right δ (m * δ), hmr s, hcr s]
    · simp only [mem_Ioo, not_and_or, not_lt] at hb
      exact bandMove_eq_self (hR s) (hr s) (by simpa using hb)

end Canon.SlabTangle

end
