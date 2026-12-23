/-
The feet of a handle of index one, the top of its cylinder and maps extended over it.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.BordismPresentation.Generation.Handle.Basic
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HandleEnds
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# The feet of a handle

Let `W` be a handle of index one on a surface `L`.  Off the two feet the top of its cylinder lies
in the outgoing end, every loop of `L` can be pushed off the feet, and a map of `L` which joins
the images of the two feet extends over `W`.

## Main results

* `BordismPresentation.Handle.exists_outEnd_eq_top`: the top of a cylinder lies in the outgoing
  end off the rest of the bordism.
* `BordismPresentation.Handle.exists_notMem_feet`, `exists_path_avoid_feet`: pushing off the feet.
* `BordismPresentation.Handle.exists_extension`: the extension of maps.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology Filter BordismB

noncomputable section

namespace BordismPresentation.Handle

/-- The points of a path lie in the path component of its start. -/
theorem path_mem_pathComponent {X : Type*} [TopologicalSpace X] {a b : X} (γ : Path a b) (t : I) :
    γ t ∈ pathComponent a :=
  ⟨(γ.subpath 0 t).cast γ.source.symm rfl⟩

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}

/-- The two feet. -/
def feet (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier) : Set L.carrier :=
  ⋃ i, d i '' closedBall 0 1

/-- A point of the cylinder in the solid cylinder is a point of the feet at the top. -/
theorem mem_feet_of_eq {c : L.carrier × I → W.carrier}
    {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier} (hc : Injective c)
    (h0 : ∀ z, h (0, z) = c (d false z, 1)) (h1 : ∀ z, h (1, z) = c (d true z, 1))
    (hm : ∀ q, h q ∈ range c → q.1 = 0 ∨ q.1 = 1) {p : L.carrier × I}
    {q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1} (e : h q = c p) :
    p.1 ∈ feet d ∧ p.2 = 1 := by
  obtain ⟨t, z⟩ := q
  rcases hm _ ⟨p, e.symm⟩ with rfl | rfl
  · obtain rfl := hc ((h0 z).symm.trans e).symm
    exact ⟨mem_iUnion.2 ⟨false, z, z.2, rfl⟩, rfl⟩
  · obtain rfl := hc ((h1 z).symm.trans e).symm
    exact ⟨mem_iUnion.2 ⟨true, z, z.2, rfl⟩, rfl⟩

/-- The top of a cylinder on the incoming end lies in the outgoing end off a closed set which
covers the bordism with the cylinder. -/
theorem exists_outEnd_eq_top {c : L.carrier × I → W.carrier} (hc : IsEndCylinder W c)
    {B : Set W.carrier} (hB : IsClosed B) (hu : range c ∪ B = univ) {x : L.carrier}
    (hx : c (x, 1) ∉ B) : ∃ y, W.outEnd y = c (x, 1) := by
  -- the cylinder as a bordism, mapped in by `c`
  let ρ : (BordismB.cylinder L).carrier → W.carrier := fun p =>
    c ((cylinderDiffeomorph L p).2, (cylinderDiffeomorph L p).1)
  have hρc : Continuous ρ := hc.continuous.comp
    ((continuous_snd.comp (cylinderDiffeomorph L).continuous).prodMk
      (continuous_fst.comp (cylinderDiffeomorph L).continuous))
  have hρi : Injective ρ := fun p p' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hc.injective e)
    exact (cylinderDiffeomorph L).injective (Prod.ext e₂ e₁ :)
  have hρr : range ρ = range c := by
    refine subset_antisymm (range_comp_subset_range _ c) ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨(cylinderDiffeomorph L).symm (p.2, p.1), by simp [ρ]⟩
  let O : Set W.carrier := Bᶜ
  have hO : IsOpen O := hB.isOpen_compl
  let V : TopologicalSpace.Opens (BordismB.cylinder L).carrier := ⟨ρ ⁻¹' O, hO.preimage hρc⟩
  have hemb : IsOpenEmbedding fun p : V => ρ p := by
    refine ⟨(hρc.isClosedEmbedding hρi).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    have hr : range (fun p : V => ρ p) = O := by
      refine subset_antisymm (fun w ⟨p, hp⟩ => hp ▸ p.2) fun w hw => ?_
      obtain ⟨p, hp⟩ := hρr.symm ▸ ((hu.symm ▸ mem_univ w : w ∈ range c ∪ B).resolve_right hw)
      exact ⟨⟨p, show ρ p ∈ O from hp.symm ▸ hw⟩, hp⟩
    exact hr ▸ hO
  set P := (cylinderDiffeomorph L).symm ((1 : I), x) with hP
  have hPρ : ρ P = c (x, 1) := by simp [ρ, hP]
  have hPV : P ∈ V := show ρ P ∉ B from hPρ.symm ▸ hx
  have hPb : (𝓡∂ (2 + 1)).IsBoundaryPoint P :=
    (mem_boundary_iff (BordismB.cylinder L) P).2 (.inr ⟨x, by
      rw [hP]
      exact (cylinderDiffeomorph L).injective
        ((outEnd_cylinder_apply L x).trans ((cylinderDiffeomorph L).apply_symm_apply _).symm)⟩)
  have hval : IsOpenEmbedding (Subtype.val : V → (BordismB.cylinder L).carrier) :=
    V.isOpen.isOpenEmbedding_subtypeVal
  have hVb : (𝓡∂ (2 + 1)).IsBoundaryPoint (⟨P, hPV⟩ : V) :=
    (Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) hval _).1 hPb
  have hWb : (𝓡∂ (2 + 1)).IsBoundaryPoint (ρ P) :=
    (Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) hemb ⟨P, hPV⟩).2 hVb
  rcases (mem_boundary_iff W _).1 hWb with ⟨z, hz⟩ | ⟨y, hy⟩
  · have he := congrArg Prod.snd (hc.injective ((hc.apply_zero z).trans (hz.trans hPρ)))
    exact absurd he zero_ne_one
  · exact ⟨y, hy.trans hPρ⟩

/-- A path in a path-connected open set which holds a disc can be moved off the disc inside it,
and the set stays path-connected without the disc. -/
theorem exists_path_avoid_disc {O : Set L.carrier} (hO : IsOpen O) (hOc : IsPathConnected O)
    {φ : EuclideanSpace ℝ (Fin 2) → L.carrier} (hφ : IsOpenEmbedding φ) (hφO : range φ ⊆ O) :
    IsPathConnected (O \ φ '' closedBall 0 1) ∧
      ∀ {a b : L.carrier} (γ : Path a b), a ∉ φ '' closedBall 0 1 → b ∉ φ '' closedBall 0 1 →
        (∀ t, γ t ∈ O) → ∃ q : Path a b, (∀ t, q t ∈ O \ φ '' closedBall 0 1) ∧ γ.Homotopic q := by
  have : PathConnectedSpace O := isPathConnected_iff_pathConnectedSpace.1 hOc
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let φ' : EuclideanSpace ℝ (Fin 2) → O := fun v => ⟨φ v, hφO (mem_range_self v)⟩
  have hφ' : IsOpenEmbedding φ' := IsOpenEmbedding.of_comp φ' hO.isOpenEmbedding_subtypeVal hφ
  have hmem : ∀ z : O, z ∈ φ' '' closedBall 0 1 ↔ (z : L.carrier) ∈ φ '' closedBall 0 1 := fun z =>
    ⟨fun ⟨v, hv, e⟩ => ⟨v, hv, congrArg Subtype.val e⟩, fun ⟨v, hv, e⟩ => ⟨v, hv, Subtype.ext e⟩⟩
  refine ⟨?_, fun {a b} γ ha hb hγ => ?_⟩
  · have e : Subtype.val '' (φ' '' closedBall 0 1)ᶜ = O \ φ '' closedBall 0 1 := by
      ext z
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨w.2, fun h => hw ((hmem w).2 h)⟩,
        fun hz => ⟨⟨z, hz.1⟩, fun h => hz.2 ((hmem _).1 h), rfl⟩⟩
    exact e ▸ (hφ'.isPathConnected_compl_image_closedBall hrank zero_le_one).image
      continuous_subtype_val
  · let γ' : Path (⟨a, γ.source ▸ hγ 0⟩ : O) ⟨b, γ.target ▸ hγ 1⟩ :=
      { toFun := fun t => ⟨γ t, hγ t⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    obtain ⟨q, hq, hqh⟩ := Path.exists_homotopic_forall_notMem_image_closedBall hrank hφ'
      zero_le_one (fun h => ha ((hmem _).1 h)) (fun h => hb ((hmem _).1 h)) γ'
    refine ⟨q.map continuous_subtype_val, fun t => ⟨(q t).2, fun h => hq t ((hmem _).2 h)⟩, ?_⟩
    exact hqh.map ⟨Subtype.val, continuous_subtype_val⟩

/-- Every path with ends off the feet is homotopic to one off the feet. -/
theorem exists_path_avoid_feet (hd : IsDiscPair d) {a b : L.carrier} (γ : Path a b)
    (ha : a ∉ feet d) (hb : b ∉ feet d) :
    ∃ q : Path a b, (∀ t, q t ∉ feet d) ∧ γ.Homotopic q := by
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  have hφ : ∀ i, IsOpenEmbedding (d i) := fun i => IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hd.isLocalDiffeomorph i).contMDiff.continuous (hd.injective.comp (Prod.mk_right_injective i))
    (hd.isLocalDiffeomorph i).isOpenMap
  have hni : ∀ {z : L.carrier}, z ∉ feet d → ∀ i, z ∉ d i '' closedBall 0 1 := fun hz i h =>
    hz (mem_iUnion.2 ⟨i, h⟩)
  set C := pathComponent a with hC
  have hγC : ∀ t, γ t ∈ C := path_mem_pathComponent γ
  have hCo : IsOpen C := IsOpen.pathComponent a
  have hdC : ∀ i v, d i v ∈ C → range (d i) ⊆ C := fun i v hv => by
    rintro _ ⟨w, rfl⟩
    exact (show Joined a (d i v) from hv).trans
      (((isPathConnected_range (hφ i).continuous)).joinedIn _ ⟨v, rfl⟩ _ ⟨w, rfl⟩).joined
  -- the first foot
  obtain ⟨O, hO, hOc, hOC, hO₁, hOF, q₁, hq₁, hqh₁⟩ : ∃ O, IsOpen O ∧ IsPathConnected O ∧ O ⊆ C ∧
      (∀ z ∈ C, z ∉ d false '' closedBall 0 1 → z ∈ O) ∧
      (∀ z ∈ O, z ∉ d false '' closedBall 0 1) ∧
      ∃ q : Path a b, (∀ t, q t ∈ O) ∧ γ.Homotopic q := by
    by_cases h : ∃ v, d false v ∈ C
    · obtain ⟨v, hv⟩ := h
      obtain ⟨hpc, hav⟩ := exists_path_avoid_disc hCo isPathConnected_pathComponent (hφ false)
        (hdC false v hv)
      obtain ⟨q, hq, hqh⟩ := hav γ (hni ha false) (hni hb false) hγC
      exact ⟨_, hCo.sdiff ((isCompact_closedBall 0 1).image (hφ false).continuous).isClosed, hpc,
        sdiff_subset, fun z hz hz' => ⟨hz, hz'⟩, fun z hz => hz.2, q, hq, hqh⟩
    · exact ⟨C, hCo, isPathConnected_pathComponent, subset_rfl, fun z hz _ => hz,
        fun z hz ⟨v, _, e⟩ => h ⟨v, e ▸ hz⟩, γ, hγC, Path.Homotopic.refl γ⟩
  -- the second foot
  obtain ⟨q, hq, hqh⟩ : ∃ q : Path a b,
      (∀ t, q t ∈ O ∧ q t ∉ d true '' closedBall 0 1) ∧ q₁.Homotopic q := by
    by_cases h : ∃ v, d true v ∈ C
    · obtain ⟨v, hv⟩ := h
      obtain ⟨-, hav⟩ := exists_path_avoid_disc hO hOc (hφ true) fun z hz => by
        obtain ⟨w, rfl⟩ := hz
        refine hO₁ _ (hdC true v hv ⟨w, rfl⟩) ?_
        rintro ⟨u, -, hu⟩
        exact hd.ne u w hu
      obtain ⟨q, hq, hqh⟩ := hav q₁ (hni ha true) (hni hb true) hq₁
      exact ⟨q, fun t => hq t, hqh⟩
    · exact ⟨q₁, fun t => ⟨hq₁ t, fun ⟨v, _, e⟩ => h ⟨v, e ▸ hOC (hq₁ t)⟩⟩,
        Path.Homotopic.refl q₁⟩
  refine ⟨q, fun t ht => ?_, hqh₁.trans hqh⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 ht
  cases i
  exacts [hOF _ (hq t).1 hi, (hq t).2 hi]

/-- Every component has a point off the feet. -/
theorem exists_notMem_feet {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} (hd : IsDiscPair d)
    (x : L.carrier) : ∃ x₀ ∈ connectedComponent x, x₀ ∉ feet d := by
  by_cases h : ∃ i v, d i v ∈ connectedComponent x
  · obtain ⟨i, v, hv⟩ := h
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    refine ⟨d i e, ?_, fun he => ?_⟩
    · rw [connectedComponent_eq hv]
      exact (isPreconnected_range (hd.isLocalDiffeomorph i).contMDiff.continuous
        ).subset_connectedComponent ⟨v, rfl⟩ ⟨e, rfl⟩
    · obtain ⟨j, w, hw, e'⟩ := mem_iUnion.1 he
      have hwe := congrArg Prod.snd (hd.injective (a₁ := (j, w)) (a₂ := (i, e)) e')
      rw [show w = e from hwe, mem_closedBall_zero_iff] at hw
      norm_num [e] at hw
  · exact ⟨x, mem_connectedComponent, fun hx =>
      let ⟨i, v, _, e⟩ := mem_iUnion.1 hx
      h ⟨i, v, e ▸ mem_connectedComponent⟩⟩

/-- A map of the incoming end which joins the images of the centres of the two feet extends
over a handle. -/
theorem exists_extension (hd : IsDiscPair d) {c : L.carrier × I → W.carrier}
    {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
    (hc : IsEndCylinder W c) (hh : Continuous h) (hhi : Injective h)
    (hu : range c ∪ range h = univ)
    (h0 : ∀ z, h (0, z) = c (d false z, 1)) (h1 : ∀ z, h (1, z) = c (d true z, 1))
    (hm : ∀ q, h q ∈ range c → q.1 = 0 ∨ q.1 = 1) {T : Type*} [TopologicalSpace T]
    (u : C(L.carrier, T)) (hj : Joined (u (d false 0)) (u (d true 0))) :
    ∃ U : C(W.carrier, T), ∀ y t, U (c (y, t)) = u y := by
  obtain ⟨p⟩ := hj
  have hdc : ∀ i, Continuous (d i) := fun i => (hd.isLocalDiffeomorph i).contMDiff.continuous
  let H : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → T := fun q =>
    if (q.1 : ℝ) ≤ 1 / 3 then u (d false ((1 - 3 * (q.1 : ℝ)) • (q.2 : EuclideanSpace ℝ (Fin 2))))
    else if (q.1 : ℝ) ≤ 2 / 3 then p.extend (3 * (q.1 : ℝ) - 1)
    else u (d true ((3 * (q.1 : ℝ) - 2) • (q.2 : EuclideanSpace ℝ (Fin 2))))
  have hH : Continuous H := by
    have hq : Continuous fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hz : Continuous fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (q.2 : EuclideanSpace ℝ (Fin 2)) := continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le (u.continuous.comp
        ((hdc false).comp ((continuous_const.sub (continuous_const.mul hq)).smul hz)))
      (Continuous.if_le (p.continuous_extend.comp ((continuous_const.mul hq).sub continuous_const))
        (u.continuous.comp
          ((hdc true).comp (((continuous_const.mul hq).sub continuous_const).smul hz)))
        hq continuous_const fun q e => ?_) hq continuous_const fun q e => ?_
    · norm_num [e]
    · norm_num [e]
  let P : (L.carrier × I) ⊕ (I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) → W.carrier :=
    Sum.elim c h
  let R : (L.carrier × I) ⊕ (I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) → T :=
    Sum.elim (fun q => u q.1) H
  have hRc : Continuous R := (u.continuous.comp continuous_fst).sumElim hH
  have hPc : Continuous P := hc.continuous.sumElim hh
  have hPs : Surjective P := fun w => by
    rcases (hu.symm ▸ mem_univ w : w ∈ range c ∪ range h) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
  have hfeet : ∀ a q, c a = h q → u a.1 = H q := fun a q e => by
    obtain ⟨t, z⟩ := q
    rcases hm _ ⟨a, e⟩ with rfl | rfl
    · rw [h0] at e
      obtain rfl : a = (d false z, 1) := hc.injective e
      simp [H]
    · rw [h1] at e
      obtain rfl : a = (d true z, 1) := hc.injective e
      norm_num [H]
  have hfac : R.FactorsThrough P := by
    rintro (a | a) (b | b) e <;> simp only [P, Sum.elim_inl, Sum.elim_inr] at e
    · rw [hc.injective e]
    · exact hfeet a b e
    · exact (hfeet b a e.symm).symm
    · rw [hhi e]
  have hq : IsQuotientMap P := hPc.isClosedMap.isQuotientMap hPc hPs
  have hv : ∀ a, extend P R (fun _ => u (d false 0)) (P a) = R a := hfac.extend_apply _
  exact ⟨⟨extend P R fun _ => u (d false 0), hq.continuous_iff.2 (hRc.congr fun a => (hv a).symm)⟩,
    fun y t => hv (.inl (y, t))⟩

end BordismPresentation.Handle
