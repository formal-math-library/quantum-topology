/-
Uniqueness of collars: bordisms which are diffeomorphic compatibly with the parametrisations of
their boundaries are equivalent.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Uniqueness of collars

Two collars `c, c' : [0, ∞) × N → X` of the same end, `c (0, x) = c' (0, x)`, of a manifold `X`
differ by a diffeomorphism of `X`: some diffeomorphism `Φ` of `X` satisfies `Φ (c p) = c' p` for
all `p` near the end, is the identity outside the image of `c'`, and preserves every orientation
of `X` which `c'` carries from an orientation of `[0, ∞) × N`
(`Manifold.exists_diffeomorph_comp_collar_eq`).  The diffeomorphism is the conjugate by `c'` of
an extension of the germ `c'⁻¹ ∘ c` (`Manifold.exists_diffeomorph_eq_germ`).

For bordisms this says that the relation `BordismB.Equiv`, which asks a diffeomorphism to respect
the collars near the boundary, holds as soon as an orientation-preserving diffeomorphism respects
the parametrisations of the boundary alone, as in diagram (2.16) of Carqueville and Runkel.

## Main definitions

* `Manifold.collarMap c Γ : X → X`: the self-map of `X` which is `c ∘ Γ ∘ c⁻¹` on the image of the
  collar `c` and the identity elsewhere.

## Main results

* `Manifold.collarMapDiffeomorph`: for a diffeomorphism `Γ` of `[0, ∞) × N` which is the identity
  far out, `collarMap c Γ` is a diffeomorphism of `X`.
* `Manifold.Orientation.preserves_of_eq_self_of_le`: a diffeomorphism of `[0, ∞) × N` which is the
  identity far out preserves every orientation.
* `Manifold.exists_diffeomorph_comp_collar_eq`: uniqueness of collars.
* `BordismB.equiv_of_boundary`, `BordismB.equiv_iff_exists_boundary`: equivalence of bordisms from
  agreement on the boundary.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Algebra

variable {N : Type*} {X : Type*} {c : EuclideanHalfSpace 1 × N → X}
  {Γ Γ' : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}

open Classical in
/-- The self-map of `X` induced by a self-map `Γ` of the collar `[0, ∞) × N` through the collar
`c`: the point `c q` goes to `c (Γ q)`, and the points outside the image of `c` stay fixed. -/
def collarMap (c : EuclideanHalfSpace 1 × N → X)
    (Γ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) (w : X) : X :=
  if h : ∃ q, c q = w then c (Γ h.choose) else w

/-- On the collar, the induced map sends `c q` to `c (Γ q)`. -/
theorem collarMap_apply (hinj : Injective c)
    (Γ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) (q : EuclideanHalfSpace 1 × N) :
    collarMap c Γ (c q) = c (Γ q) := by
  have h : ∃ q', c q' = c q := ⟨q, rfl⟩
  have hq : h.choose = q := hinj h.choose_spec
  unfold collarMap
  rw [dif_pos h, hq]

/-- Outside the collar, the induced map is the identity. -/
theorem collarMap_of_notMem_range {w : X} (hw : w ∉ range c)
    (Γ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) : collarMap c Γ w = w := by
  unfold collarMap
  rw [dif_neg]
  rintro ⟨q, rfl⟩
  exact hw ⟨q, rfl⟩

/-- If `Γ` fixes the points with half-line coordinate at least `R`, the induced map fixes every
point outside the part `c ({t ≤ R} × N)` of the collar. -/
theorem collarMap_of_notMem_image (hinj : Injective c) {R : ℝ}
    (hR : ∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → Γ q = q) {w : X}
    (hw : w ∉ c '' {q | halfLineCoord q.1 ≤ R}) : collarMap c Γ w = w := by
  by_cases h : w ∈ range c
  · obtain ⟨q, rfl⟩ := h
    rw [collarMap_apply hinj, hR q]
    by_contra hq
    exact hw ⟨q, (not_le.1 hq).le, rfl⟩
  · exact collarMap_of_notMem_range h Γ

/-- The maps induced by `Γ'` and then `Γ` compose to the map induced by `Γ ∘ Γ'`. -/
theorem collarMap_collarMap (hinj : Injective c) (w : X) :
    collarMap c Γ (collarMap c Γ' w) = collarMap c (Γ ∘ Γ') w := by
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    rw [collarMap_apply hinj, collarMap_apply hinj, collarMap_apply hinj]
    rfl
  · rw [collarMap_of_notMem_range hw, collarMap_of_notMem_range hw,
      collarMap_of_notMem_range hw]

/-- The map induced by the identity is the identity. -/
theorem collarMap_id (hinj : Injective c) (w : X) : collarMap c id w = w := by
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    rw [collarMap_apply hinj]
    rfl
  · rw [collarMap_of_notMem_range hw]

end Algebra

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {c : EuclideanHalfSpace 1 × N → X}
  {Γ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}

/-- The map of `X` induced through a collar over a compact manifold by a smooth self-map of
`[0, ∞) × N` which is the identity far out is smooth. -/
theorem contMDiff_collarMap [T2Space X] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (hΓ : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Γ) {R : ℝ}
    (hR : ∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → Γ q = q) :
    ContMDiff I I ∞ (collarMap c Γ) := by
  intro w
  by_cases hw : w ∈ range c
  · -- near a collar point the map is `c ∘ Γ ∘ c⁻¹`
    obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    have h1 : ContMDiffAt I ((𝓡∂ 1).prod J) ∞ hq.localInverse (c q) :=
      hq.localInverse_contMDiffAt
    have h3 : ContMDiffAt I I ∞ (c ∘ Γ ∘ hq.localInverse) (c q) :=
      hc.contMDiff.contMDiffAt.comp (c q) (hΓ.contMDiffAt.comp (c q) h1)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with w' hw'
    have h4 : c (hq.localInverse w') = w' := hq.localInverse_right_inv hw'
    conv_lhs => rw [← h4]
    rw [collarMap_apply hinj]
    rfl
  · -- away from the collar the map is the identity
    have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ R}) :=
      isClosed_image_halfLineCoord_le hc.contMDiff.continuous R
    have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hw'] with w'' hw''
    exact collarMap_of_notMem_image hinj hR hw''

/-- A diffeomorphism of `[0, ∞) × N` which is the identity far out induces, through a collar over
a compact manifold, a diffeomorphism of `X` supported in the collar. -/
def collarMapDiffeomorph [T2Space X] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
      (EuclideanHalfSpace 1 × N)) {R : ℝ}
    (hR : ∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → Γ q = q) :
    X ≃ₘ^∞⟮I, I⟯ X where
  toFun := collarMap c Γ
  invFun := collarMap c Γ.symm
  left_inv w := by
    rw [collarMap_collarMap hinj]
    have h : (Γ.symm ∘ Γ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) = id :=
      funext fun q => Γ.symm_apply_apply q
    rw [h, collarMap_id hinj]
  right_inv w := by
    rw [collarMap_collarMap hinj]
    have h : (Γ ∘ Γ.symm : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) = id :=
      funext fun q => Γ.apply_symm_apply q
    rw [h, collarMap_id hinj]
  contMDiff_toFun := contMDiff_collarMap hc hinj Γ.contMDiff hR
  contMDiff_invFun := contMDiff_collarMap hc hinj Γ.symm.contMDiff (R := R) fun q hq =>
    Γ.toEquiv.symm_apply_eq.2 (hR q hq).symm

end Smooth

section Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {c : EuclideanHalfSpace 1 × N → X}

/-- A diffeomorphism of the collar `[0, ∞) × N` which is the identity far out preserves every
orientation of the collar: each half line `[0, ∞) × {x}` is connected and reaches the region
where the diffeomorphism is the identity. -/
theorem Orientation.preserves_of_eq_self_of_le
    (o : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N))
    (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
      (EuclideanHalfSpace 1 × N)) {R : ℝ}
    (hR : ∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → Γ q = q) :
    o.Preserves o Γ := by
  intro p
  have hS : IsPreconnected (range fun t : EuclideanHalfSpace 1 =>
      ((t, p.2) : EuclideanHalfSpace 1 × N)) :=
    isPreconnected_range (continuous_id.prodMk continuous_const)
  have h1 : (0 : ℝ) ≤ max R 0 + 1 := by positivity
  have hopen : IsOpen {q : EuclideanHalfSpace 1 × N | R < halfLineCoord q.1} :=
    isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_fst)
  have hp₀ : ((halfLineMk (max R 0 + 1), p.2) : EuclideanHalfSpace 1 × N) ∈
      {q : EuclideanHalfSpace 1 × N | R < halfLineCoord q.1} := by
    change R < halfLineCoord (halfLineMk (max R 0 + 1))
    rw [halfLineCoord_mk_of_nonneg h1]
    exact lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  have h₀ : o.PreservesAt o Γ (halfLineMk (max R 0 + 1), p.2) := by
    refine (o.preservesAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp₀] with q hq
    exact (hR q (le_of_lt hq)).symm
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hS
    (fun y _ => Γ.isLocalDiffeomorph y) ⟨_, rfl⟩ ⟨p.1, rfl⟩

/-- The diffeomorphism of `X` induced through a collar by a diffeomorphism of `[0, ∞) × N` which
is the identity far out preserves every orientation of `X` which the collar carries from an
orientation of `[0, ∞) × N`. -/
theorem Orientation.preserves_collarMapDiffeomorph [T2Space X] [CompactSpace N]
    {oX : Orientation I X} {oP : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (hcP : oP.Preserves oX c)
    (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
      (EuclideanHalfSpace 1 × N)) {R : ℝ}
    (hR : ∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → Γ q = q) :
    oX.Preserves oX (collarMapDiffeomorph hc hinj Γ hR) := by
  intro w
  change oX.PreservesAt oX (collarMap c Γ) w
  have hsm : ContMDiff I I ∞ (collarMap c Γ) := contMDiff_collarMap hc hinj Γ.contMDiff hR
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    have hcd : ∀ q', MDifferentiableAt ((𝓡∂ 1).prod J) I c q' := fun q' =>
      (hc q').mdifferentiableAt (by simp)
    have hcomp : oP.PreservesAt oX (c ∘ Γ) q :=
      Orientation.PreservesAt.comp (hcP (Γ q)) (Orientation.preserves_of_eq_self_of_le oP Γ hR q)
        (hcd _) (Γ.mdifferentiable (by simp) q)
    have hψj : oP.PreservesAt oX (collarMap c Γ ∘ c) q :=
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u => (collarMap_apply hinj Γ u).symm)
    exact Orientation.PreservesAt.of_comp_right (hcP q) hψj
      ((hsm (c q)).mdifferentiableAt (by simp)) (hcd q)
  · have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ R}) :=
      isClosed_image_halfLineCoord_le hc.contMDiff.continuous R
    have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine (oX.preservesAt_id w).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hw'] with w'' hw''
    exact (collarMap_of_notMem_image hinj hR hw'').symm

/-- **Uniqueness of collars.**  Let `c` and `c'` be two collars of the same end of a manifold `X`:
injective local diffeomorphisms `[0, ∞) × N → X`, `N` compact without boundary, which agree on
`{0} × N`.  Then some diffeomorphism `Φ` of `X` carries `c` to `c'` near the end, is the identity
outside the image of `c'`, and preserves every orientation of `X` which `c'` carries from an
orientation of `[0, ∞) × N`. -/
theorem exists_diffeomorph_comp_collar_eq [T2Space X] [CompactSpace N] [BoundarylessManifold J N]
    {c c' : EuclideanHalfSpace 1 × N → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hcinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c') (hc'inj : Injective c')
    (h0 : ∀ x, c (halfLineMk 0, x) = c' (halfLineMk 0, x)) :
    ∃ (Φ : X ≃ₘ^∞⟮I, I⟯ X) (ε : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Φ (c p) = c' p) ∧
      (∀ w, w ∉ range c' → Φ w = w) ∧
      ∀ (oX : Orientation I X) (oP : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)),
        oP.Preserves oX c' → oX.Preserves oX Φ := by
  classical
  -- the germ `c'⁻¹ ∘ c` and its inverse
  have hUo : IsOpen (c ⁻¹' range c') := hc'.isOpen_range.preimage hc.contMDiff.continuous
  have hVo : IsOpen (c' ⁻¹' range c) := hc.isOpen_range.preimage hc'.contMDiff.continuous
  set g : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun p => if hp : ∃ q, c' q = c p then hp.choose else p with hg
  set h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => if hq : ∃ p, c p = c' q then hq.choose else q with hh
  have hgspec : ∀ p ∈ c ⁻¹' range c', c' (g p) = c p := by
    intro p hp
    have hp' : ∃ q, c' q = c p := hp
    simp only [hg, dif_pos hp']
    exact hp'.choose_spec
  have hhspec : ∀ q ∈ c' ⁻¹' range c, c (h q) = c' q := by
    intro q hq
    have hq' : ∃ p, c p = c' q := hq
    simp only [hh, dif_pos hq']
    exact hq'.choose_spec
  have hgV : ∀ p ∈ c ⁻¹' range c', g p ∈ c' ⁻¹' range c := fun p hp =>
    ⟨p, (hgspec p hp).symm⟩
  have hhU : ∀ q ∈ c' ⁻¹' range c, h q ∈ c ⁻¹' range c' := fun q hq =>
    ⟨q, (hhspec q hq).symm⟩
  have hhg : ∀ p ∈ c ⁻¹' range c', h (g p) = p := fun p hp =>
    hcinj ((hhspec _ (hgV p hp)).trans (hgspec p hp))
  have hgh : ∀ q ∈ c' ⁻¹' range c, g (h q) = q := fun q hq =>
    hc'inj ((hgspec _ (hhU q hq)).trans (hhspec q hq))
  have hU0 : ∀ x : N, ((halfLineMk 0, x) : EuclideanHalfSpace 1 × N) ∈ c ⁻¹' range c' :=
    fun x => ⟨(halfLineMk 0, x), (h0 x).symm⟩
  have hV0 : ∀ x : N, ((halfLineMk 0, x) : EuclideanHalfSpace 1 × N) ∈ c' ⁻¹' range c :=
    fun x => ⟨(halfLineMk 0, x), h0 x⟩
  have hg0 : ∀ x : N, g (halfLineMk 0, x) = (halfLineMk 0, x) := fun x =>
    hc'inj ((hgspec _ (hU0 x)).trans (h0 x))
  have hgloc : ∀ p ∈ c ⁻¹' range c',
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p := by
    intro p hp
    refine isLocalDiffeomorphAt_of_comp_left hc'inj (hc' (g p)) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hc p) ?_
    filter_upwards [hUo.mem_nhds hp] with p' hp'
    exact (hgspec p' hp').symm
  have hhloc : ∀ q ∈ c' ⁻¹' range c,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q := by
    intro q hq
    refine isLocalDiffeomorphAt_of_comp_left hcinj (hc (h q)) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hc' q) ?_
    filter_upwards [hVo.mem_nhds hq] with q' hq'
    exact (hhspec q' hq').symm
  -- the extension of the germ, and the strip on which it is defined
  obtain ⟨Γ, ε, R, hε, hΓnear, hΓfar⟩ :=
    exists_diffeomorph_eq_germ hUo hVo hU0 hV0 hhg hgh hgloc hhloc hg0
  obtain ⟨ε₁, hε₁, hU₁⟩ := exists_forall_halfLineCoord_lt_mem hUo hU0
  refine ⟨(collarMapDiffeomorph hc' hc'inj Γ hΓfar).symm, min ε ε₁, lt_min hε hε₁,
    fun p hp => ?_, fun w hw => ?_, fun oX oP hP => ?_⟩
  · refine (collarMapDiffeomorph hc' hc'inj Γ hΓfar).toEquiv.symm_apply_eq.2 ?_
    change c p = collarMap c' Γ (c' p)
    rw [collarMap_apply hc'inj, hΓnear p (lt_of_lt_of_le hp (min_le_left _ _)),
      hgspec p (hU₁ p (lt_of_lt_of_le hp (min_le_right _ _)))]
  · exact (collarMapDiffeomorph hc' hc'inj Γ hΓfar).toEquiv.symm_apply_eq.2
      (collarMap_of_notMem_range hw Γ).symm
  · exact (Orientation.preserves_collarMapDiffeomorph hc' hc'inj hP Γ hΓfar).diffeomorph_symm

end Orientation

end Manifold

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **Bordisms are equivalent as soon as they are diffeomorphic compatibly with the boundary
parametrisations.**  If an orientation-preserving diffeomorphism `ψ` between two bordisms from
`M` to `N` carries the incoming end to the incoming end and the outgoing end to the outgoing end,
`ψ (W.inCollar (0, x)) = W'.inCollar (0, x)` and `ψ (W.outCollar (0, y)) = W'.outCollar (0, y)`,
then the bordisms are equivalent: some other such diffeomorphism respects the collars near the
boundary.  This is the uniqueness of collars. -/
theorem equiv_of_boundary {W W' : BordismB M N}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (hin : ∀ x : M.carrier, ψ (W.inCollar (Manifold.halfLineMk 0, x)) =
      W'.inCollar (Manifold.halfLineMk 0, x))
    (hout : ∀ y : N.carrier, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
      W'.outCollar (Manifold.halfLineMk 0, y)) : W.Equiv W' := by
  -- straighten the in-collar
  obtain ⟨Φ₁, ε₁, hε₁, hΦ₁, hΦ₁fix, hΦ₁or⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := ψ ∘ W.inCollar) (c' := W'.inCollar)
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
      (W.isLocalDiffeomorph_inCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_inCollar) W'.isLocalDiffeomorph_inCollar W'.injective_inCollar
    hin
  -- then the out-collar, which the first step has not moved along the end
  have hout' : ∀ y : N.carrier, (Φ₁ ∘ ψ ∘ W.outCollar) (Manifold.halfLineMk 0, y) =
      W'.outCollar (Manifold.halfLineMk 0, y) := by
    intro y
    change Φ₁ (ψ (W.outCollar (Manifold.halfLineMk 0, y))) = _
    rw [hout y]
    exact hΦ₁fix _ fun ⟨p, hp⟩ => W'.inCollar_ne_outCollar p _ hp
  obtain ⟨Φ₂, ε₂, hε₂, hΦ₂, hΦ₂fix, hΦ₂or⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := Φ₁ ∘ ψ ∘ W.outCollar) (c' := W'.outCollar)
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
      (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
        (W.isLocalDiffeomorph_outCollar p) (ψ.isLocalDiffeomorph _)) (Φ₁.isLocalDiffeomorph _))
    (Φ₁.injective.comp (ψ.injective.comp W.injective_outCollar))
    W'.isLocalDiffeomorph_outCollar W'.injective_outCollar hout'
  refine ⟨ψ.trans (Φ₁.trans Φ₂), ?_, ⟨ε₁, hε₁, fun p hp => ?_⟩, ⟨ε₂, hε₂, fun p hp => ?_⟩⟩
  · exact hψ.diffeomorph_trans ((hΦ₁or _ _ W'.preserves_inCollar).diffeomorph_trans
      (hΦ₂or _ _ (Manifold.Orientation.neg_preserves_iff.2 W'.reverses_outCollar)))
  · change Φ₂ (Φ₁ (ψ (W.inCollar p))) = W'.inCollar p
    have h1 : Φ₁ (ψ (W.inCollar p)) = W'.inCollar p := hΦ₁ p hp
    rw [h1]
    exact hΦ₂fix _ fun ⟨q, hq⟩ => W'.inCollar_ne_outCollar p q hq.symm
  · exact hΦ₂ p hp

/-- Two bordisms are equivalent exactly when some orientation-preserving diffeomorphism between
them is compatible with the parametrisations of the boundary: it carries `W.inCollar (0, x)` to
`W'.inCollar (0, x)` and `W.outCollar (0, y)` to `W'.outCollar (0, y)`. -/
theorem equiv_iff_exists_boundary {W W' : BordismB M N} :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧
      (∀ x : M.carrier, ψ (W.inCollar (Manifold.halfLineMk 0, x)) =
        W'.inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ y : N.carrier, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
        W'.outCollar (Manifold.halfLineMk 0, y) := by
  constructor
  · rintro ⟨ψ, hψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩
    have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    exact ⟨ψ, hψ, fun x => hin _ (by
      change Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
      rw [h0]
      exact hε), fun y => hout _ (by
      change Manifold.halfLineCoord (Manifold.halfLineMk 0) < δ
      rw [h0]
      exact hδ)⟩
  · rintro ⟨ψ, hψ, hin, hout⟩
    exact equiv_of_boundary ψ hψ hin hout

end BordismB
