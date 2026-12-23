/-
The identity cylinder is a right unit for gluing decorated cobordisms.
-/
import Canon.Lemmas.CGP.CylinderEndFigure
import Canon.Lemmas.CGP.CylinderGluing
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.CGP.CylinderSupport
import Canon.Lemmas.CGP.DegreeShiftGluing
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.CGP.Stretch
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The identity cylinder is a right unit

Every decorated cobordism `W` to a decorated surface `S` is a gluing of itself and the model
identity cylinder of `S`, in the sense of `CGP.DecoratedCobordism.IsGluing`.  The cylinder is
pushed into a part of the out-collar of `W` which is so small that the graph of `W` consists
there of the vertical ribbons over the marked points (`CGP.CobordismGraph.exists_outCollar_part`),
and `W` is shifted off it.  The class on the glued manifold is pulled back from `W` along the
map which undoes the shift and collapses the cylinder to the end, and the Maslov index of the
weight vanishes, as two of its three subspaces are the Lagrangian subspace of `S`.

## Main results

* `BordismB.IsGluing.conj`: a gluing transported by an identification of the glued bordism with
  itself.
* `CGP.MarkDiscs.isGluing_identityCylinder_right`: the right unit law.
* `CGP.DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right`: an identity cylinder of
  `S` which is a right unit of all decorated cobordisms to `S` at once.
* `CGP.DecoratedCobordism.exists_isDegreeCylinder_isGluing`: the degree cylinder of `φ` composed
  with `W` is the degree shift of `W` by `φ`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Filter Manifold QuantumGroup.UnrolledSl2

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {C : BordismB N N}
  {j₁ : W.carrier → W.carrier} {j₂ : C.carrier → W.carrier}

/-- **Conjugating a gluing.**  If `W` is a gluing of `W` and `C` and `Ψ` is a diffeomorphism of
`W` which preserves the orientation and fixes the collars near the boundary, then `W` is a
gluing of `W` and `C` by the maps `Ψ ∘ j₁ ∘ Ψ⁻¹` and `Ψ ∘ j₂`. -/
theorem IsGluing.conj (h : IsGluing W C W j₁ j₂)
    (Ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier)
    (ho : W.orientation.Preserves W.orientation Ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      Ψ (W.inCollar p) = W.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      Ψ (W.outCollar p) = W.outCollar p) :
    IsGluing W C W (Ψ ∘ j₁ ∘ Ψ.symm) (Ψ ∘ j₂) := by
  obtain ⟨ε, hε, hfix⟩ := hout
  have hfix0 : ∀ y, Ψ (W.outCollar (halfLineMk 0, y)) = W.outCollar (halfLineMk 0, y) :=
    fun y => hfix _ (by simpa [halfLineMk] using hε)
  have hfix0' : ∀ y, Ψ.symm (W.outCollar (halfLineMk 0, y)) = W.outCollar (halfLineMk 0, y) :=
    fun y => Ψ.injective ((Ψ.apply_symm_apply _).trans (hfix0 y).symm)
  have hnot : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
      Ψ.symm w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
    rintro w hw ⟨⟨u, y⟩, hu, heq⟩
    obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
    refine hw ⟨(halfLineMk 0, y), hu, ?_⟩
    rw [← hfix0 y, heq, Ψ.apply_symm_apply]
  have hosymm : W.orientation.Preserves W.orientation Ψ.symm := ho.diffeomorph_symm
  refine IsGluing.mk (Ψ.continuous.comp (h.continuous_left.comp Ψ.symm.continuous))
    (Ψ.continuous.comp h.continuous_right)
    (Ψ.injective.comp (h.injective_left.comp Ψ.symm.injective))
    (Ψ.injective.comp h.injective_right) ?_ (fun w₁ w₂ => ?_)
    (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (fun y => ?_) ?_ ?_
  · refine eq_univ_of_forall fun x => ?_
    rcases (h.range_union ▸ mem_univ (Ψ.symm x) : Ψ.symm x ∈ range j₁ ∪ range j₂) with
      ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨Ψ w, by simp [hw]⟩
    · exact Or.inr ⟨w, by simp [hw]⟩
  · change Ψ (j₁ (Ψ.symm w₁)) = Ψ (j₂ w₂) ↔ _
    refine Iff.trans ⟨fun e => Ψ.injective e, fun e => congrArg Ψ e⟩ ?_
    rw [h.eq_iff]
    refine exists_congr fun y => and_congr_left' ⟨fun e => ?_, fun e => ?_⟩
    · rw [← hfix0 y, ← e, Ψ.apply_symm_apply]
    · rw [e, hfix0']
  · exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (Ψ.symm.isLocalDiffeomorph w) (h.isLocalDiffeomorphAt_left _ (hnot w hw)))
      (Ψ.isLocalDiffeomorph _)
  · have h1 := h.isLocalDiffeomorphAt_left _ (hnot w hw)
    have h2 : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (j₁ ∘ Ψ.symm) w :=
      (h1.mdifferentiableAt (by simp)).comp w (Ψ.symm.mdifferentiable (by simp) _)
    exact (ho _).comp ((h.preservesAt_left _ (hnot w hw)).comp (hosymm w)
      (h1.mdifferentiableAt (by simp)) (Ψ.symm.mdifferentiable (by simp) _))
      (Ψ.mdifferentiable (by simp) _) h2
  · exact IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt_right w hw)
      (Ψ.isLocalDiffeomorph _)
  · exact (ho _).comp (h.preservesAt_right w hw) (Ψ.mdifferentiable (by simp) _)
      ((h.isLocalDiffeomorphAt_right w hw).mdifferentiableAt (by simp))
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      (h.isLocalDiffeomorphAt_bicollar y) (Ψ.isLocalDiffeomorph _)) ?_
    have hopen : IsOpen {p : ℝ × N.carrier | -ε < p.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [hopen.mem_nhds (show -ε < (0 : ℝ) by linarith)] with p hp
    unfold bicollar
    simp only [Function.comp_apply]
    split_ifs with hp0
    · have : Ψ.symm (W.outCollar (halfLineMk (-p.1), p.2)) =
          W.outCollar (halfLineMk (-p.1), p.2) := by
        refine Ψ.injective ((Ψ.apply_symm_apply _).trans (hfix _ ?_).symm)
        show halfLineCoord (halfLineMk (-p.1)) < ε
        rw [halfLineCoord_mk_of_nonneg (by linarith)]
        have : -ε < p.1 := hp
        linarith
      rw [this]
    · rfl
  · obtain ⟨ε₁, hε₁, hin₁⟩ := h.exists_inCollar
    obtain ⟨ε₂, hε₂, hin₂⟩ := hin
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => ?_⟩
    have e : Ψ.symm (W.inCollar p) = W.inCollar p :=
      Ψ.injective ((Ψ.apply_symm_apply _).trans (hin₂ p (hp.trans_le (min_le_right _ _))).symm)
    rw [Function.comp_apply, Function.comp_apply, e, hin₁ p (hp.trans_le (min_le_left _ _)),
      hin₂ p (hp.trans_le (min_le_right _ _))]
  · obtain ⟨ε₁, hε₁, hout₁⟩ := h.exists_outCollar
    refine ⟨min ε₁ ε, lt_min hε₁ hε, fun p hp => ?_⟩
    rw [Function.comp_apply, hout₁ p (hp.trans_le (min_le_left _ _)),
      hfix p (hp.trans_le (min_le_right _ _))]

end BordismB

namespace CGP

variable {r : ℕ}

/-- The vertical figure depends only on the values of the parametrisation at the heights strictly
between `0` and `1`. -/
theorem verticalFigure_congr (S : DecoratedSurface r) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {j j' : ℝ → S.surface.carrier → X}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, j t x = j' t x) : verticalFigure S j = verticalFigure S j' := by
  have key : ∀ (p : MarkedPoint r S.surface) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 → ∀ a b c : ℝ,
      (⟨j t p.pt, (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt (-p.vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1, p.colour⟩ :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
      ⟨j' t p.pt, (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j' s p.pt) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j' t) p.pt (-p.vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j' s p.pt) t 1, p.colour⟩ := by
    intro p t ht a b c
    have he : (fun s => j s p.pt) =ᶠ[𝓝 t] fun s => j' s p.pt := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact h s hs p.pt
    have e1 := he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ (2 + 1))
    have e2 : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt = mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j' t) p.pt := by
      rw [funext (h t ht)]
    refine MarkDiscs.figurePoint_ext (h t ht p.pt) ?_ ?_ _
    · rw [e1]
      rfl
    · rw [e1, e2]
      rfl
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨p, hp, t, ht, a, ha, b, hb, c, key p t ht a b c⟩
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨p, hp, t, ht, a, ha, b, hb, c, (key p t ht a b c).symm⟩

/-- A map which is the identity near a point fixes a point of a figure over it, with its
vectors. -/
theorem map_figurePoint_eq_self {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {j : X → X}
    (z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r)
    (hj : j =ᶠ[𝓝 z.1] id) :
    (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
      z := by
  have e := hj.mfderiv_eq (I := 𝓡∂ (2 + 1)) (I' := 𝓡∂ (2 + 1))
  rw [mfderiv_id] at e
  obtain ⟨x, v, w, c⟩ := z
  refine MarkDiscs.figurePoint_ext hj.self_of_nhds ?_ ?_ _
  · rw [e]
    rfl
  · rw [e]
    rfl

namespace MarkDiscs

open DecoratedCobordism

variable [NeZero r] {E S : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S n)

/-- **The right unit law.**  Every decorated cobordism `W` to `S`, from any decorated surface,
is a gluing of itself and the model identity cylinder of `S`. -/
theorem isGluing_identityCylinder_right (W : DecoratedCobordism E S) :
    W.IsGluing D.identityCylinder W := by
  classical
  obtain ⟨ε, ⟨hsuppε, hfigε, hsqε⟩, hεpos⟩ :=
    (W.graph.exists_outCollar_part.and self_mem_nhdsWithin).exists
  replace hεpos : 0 < ε := hεpos
  obtain ⟨Φ, hΦm, hΦd, hΦ0, hΦ3, hΦR⟩ := exists_stretch hεpos
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  set c := W.toBordismB.outCollar
  have hcinj : Function.Injective c := W.toBordismB.injective_outCollar
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c :=
    W.toBordismB.isLocalDiffeomorph_outCollar
  -- the inverse stretch, the shift, and the map which undoes it
  set φ : ℝ → ℝ := ⇑Φ.symm with hφ
  have hφΦ : ∀ t, φ (Φ t) = t := Φ.symm_apply_apply
  have hΦφ : ∀ t, Φ (φ t) = t := Φ.apply_symm_apply
  have hφm : StrictMono φ := fun a b hab => hΦm.lt_iff_lt.1 (by rwa [hΦφ, hΦφ])
  have hΦzero : Φ 0 = 0 := hΦ0 0 (by linarith)
  have hφzero : φ 0 = 0 := by
    conv_lhs => rw [← hΦzero]
    exact hφΦ 0
  have hφfix : ∀ t, t ≤ ε / 4 → φ t = t := fun t ht => by
    conv_lhs => rw [← hΦ0 t ht]
    exact hφΦ t
  set σinv : ℝ → ℝ := Function.invFun σ with hσinv
  have hσσ : ∀ t, σ (σinv t) = t := hσ.apply_invFun
  have hinv : ∀ t, σinv (σ t) = t := hσ.invFun_apply
  have hσinvm : StrictMono σinv := fun a b hab => hσ.strictMono.lt_iff_lt.1 (by rwa [hσσ, hσσ])
  set s : ℝ → ℝ := fun t => φ (σ (Φ t)) with hs
  set κ : ℝ → ℝ := fun t => φ (σinv (max 1 (Φ t))) with hκ
  have hs_self : ∀ t, ε / 2 ≤ t → s t = t := fun t ht => by
    show φ (σ (Φ t)) = t
    rw [hσ.eq_self _ (hΦ3 t ht), hφΦ]
  have hsm : StrictMono s := hφm.comp (hσ.strictMono.comp hΦm)
  have hΦnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => hΦzero ▸ hΦm.monotone ht
  have hφnn : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht => hφzero ▸ hφm.monotone ht
  have hs_nn : ∀ t, 0 ≤ t → 0 ≤ s t := fun t ht => hφnn _ (hσ.nonneg (hΦnn t ht))
  have hs_lt : ∀ t, t < ε → s t < ε := fun t ht => hs_self ε (by linarith) ▸ hsm ht
  set u₀ : ℝ := φ 1 with hu₀def
  have hs0 : s 0 = u₀ := by
    show φ (σ (Φ 0)) = _
    rw [hΦzero, hσ.apply_zero]
  have hu₀ : u₀ ∈ Ioo (0 : ℝ) (ε / 2) := by
    refine ⟨hφzero ▸ hφm one_pos, ?_⟩
    have h := hφm (show (1 : ℝ) < Φ (ε / 2) from lt_of_lt_of_le (by norm_num) (hΦ3 _ le_rfl))
    rwa [hφΦ] at h
  have hκ_self : ∀ t, ε / 2 ≤ t → κ t = t := fun t ht => by
    show φ (σinv (max 1 (Φ t))) = t
    have h3 := hΦ3 t ht
    rw [max_eq_right (by linarith)]
    conv_lhs => rw [← hσ.eq_self _ h3]
    rw [hinv, hφΦ]
  have hκm : Monotone κ := fun a b hab =>
    hφm.monotone (hσinvm.monotone (max_le_max le_rfl (hΦm.monotone hab)))
  have hκ0 : ∀ t, t ≤ u₀ → κ t = 0 := fun t ht => by
    show φ (σinv (max 1 (Φ t))) = 0
    have h1 : Φ t ≤ 1 := by
      have := hΦm.monotone ht
      rwa [hΦφ] at this
    rw [max_eq_left h1, ← hσ.apply_zero, hinv, hφzero]
  have hκ_nn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => hκ0 0 hu₀.1.le ▸ hκm ht
  have hκ_lt : ∀ t, t < ε → κ t < ε := fun t ht => by
    rcases le_total (ε / 2) t with h | h
    · rwa [hκ_self t h]
    · exact (hκm h).trans_lt (by rw [hκ_self _ le_rfl]; linarith)
  have hκs : ∀ t, 0 ≤ t → κ (s t) = t := fun t ht => by
    show φ (σinv (max 1 (Φ (φ (σ (Φ t)))))) = t
    rw [hΦφ, max_eq_right (hσ.one_le (hΦnn t ht)), hinv, hφΦ]
  have hsκ : ∀ t, u₀ ≤ t → s (κ t) = t := fun t ht => by
    show φ (σ (Φ (φ (σinv (max 1 (Φ t)))))) = t
    have h1 : 1 ≤ Φ t := by
      have := hΦm.monotone ht
      rwa [hΦφ] at this
    rw [hΦφ, hσσ, max_eq_right h1, hφΦ]
  -- the gluing of the bordisms
  let Ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.toBordismB.carrier :=
    collarTwistOfDiffeomorph hc hcinj Φ.symm hφm hφzero (R := ε / 2 + 10) fun t ht => by
      show φ t = t
      conv_lhs => rw [← hΦR t ht]
      exact hφΦ t
  have hΨ : ∀ w, Ψ w = collarTwist c φ w := fun _ => rfl
  have hΨs : ∀ w, Ψ.symm w = collarTwist c Φ w := fun _ => rfl
  set j₁ : W.toBordismB.carrier → W.toBordismB.carrier := collarTwist c s with hj₁
  set j₂ : D.identityCylinder.toBordismB.carrier → W.toBordismB.carrier :=
    Ψ ∘ cylinderToOutCollar W.toBordismB D.identityCylinder.toBordismB
      (cylinderDiffeomorph S.surface) β with hj₂
  have hj : BordismB.IsGluing W.toBordismB D.identityCylinder.toBordismB W.toBordismB j₁ j₂ := by
    have h := (BordismB.isGluing_collarTwist_cylinderToOutCollar W.toBordismB
      D.identityCylinder.toBordismB (cylinderDiffeomorph S.surface) hσ hβ (fun _ => rfl)
      (fun _ => rfl)).conj Ψ
      (W.toBordismB.orientation.preserves_collarTwistOfDiffeomorph hc hcinj _ hφm hφzero _)
      ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
        (fun h => Set.disjoint_left.1 W.toBordismB.disjoint_range ⟨p, rfl⟩ h) _⟩
      ⟨ε / 4, by linarith, fun p hp => collarTwist_apply_of_eq hcinj (hφfix _ (le_of_lt hp))⟩
    refine (congrArg (fun f => BordismB.IsGluing W.toBordismB D.identityCylinder.toBordismB
      W.toBordismB f j₂) (?_ : Ψ ∘ collarTwist c σ ∘ Ψ.symm = j₁)).mp h
    funext w
    rw [Function.comp_apply, Function.comp_apply, hΨ, hΨs, collarTwist_collarTwist hcinj hΦnn,
      collarTwist_collarTwist hcinj (ψ := σ ∘ Φ) fun t ht => hσ.nonneg (hΦnn t ht)]
    rfl
  have hj₁c : ∀ q, j₁ (c q) = c (halfLineMap s q.1, q.2) := collarTwist_apply hcinj s
  have hj₂c : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      j₂ (cylinderPoint S.surface t x) = c (halfLineMk (φ (1 - β t)), x) := by
    intro t ht x
    show Ψ (W.toBordismB.outCollar (halfLineMk (1 - β (cylinderDiffeomorph S.surface
      (cylinderPoint S.surface t x)).1), (cylinderDiffeomorph S.surface
      (cylinderPoint S.surface t x)).2)) = _
    rw [cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ ht, hΨ, collarTwist_apply hcinj,
      halfLineMap_mk _ (sub_nonneg.2 (hβ.le_one ht.2))]
  have hseam : ∀ y, (j₁ ∘ W.toBordismB.outEnd) y = c (halfLineMk u₀, y) := fun y => by
    show j₁ (c (halfLineMk 0, y)) = _
    rw [hj₁c, halfLineMap_mk _ le_rfl, hs0]
  have hfar : ∀ w, w ∉ c '' {q | halfLineCoord q.1 < ε} → j₁ =ᶠ[𝓝 w] id := by
    intro w hw
    have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ ε / 2}) :=
      isClosed_image_halfLineCoord_le hc.contMDiff.continuous _
    filter_upwards [hcl.isOpen_compl.mem_nhds
      (fun ⟨q, hq, hqw⟩ => hw ⟨q, lt_of_le_of_lt hq (half_lt_self hεpos), hqw⟩)] with w' hw'
    exact collarTwist_of_notMem_image hcinj hs_self hw'
  -- moving along the collar inside the small part does not change membership in the graph
  have hmove : ∀ f : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ f t) → (∀ t, t < ε → f t < ε) →
      (∀ t, ε / 2 ≤ t → f t = t) →
        ∀ w, collarTwist c f w ∈ W.graph.support ↔ w ∈ W.graph.support := by
    intro f hf0 hflt hfid w
    by_cases hw : w ∈ c '' {q | halfLineCoord q.1 < ε}
    · obtain ⟨q, hq, rfl⟩ := hw
      rw [collarTwist_apply hcinj, hsuppε _ hq, hsuppε _ ?_]
      show halfLineCoord (halfLineMap f q.1) < ε
      rw [halfLineCoord_map (hf0 _ (halfLineCoord_nonneg _))]
      exact hflt _ hq
    · rw [collarTwist_of_notMem_image hcinj hfid]
      rintro ⟨q, hq, hqw⟩
      exact hw ⟨q, lt_of_le_of_lt hq (half_lt_self hεpos), hqw⟩
  have hsuppC : ∀ z, z ∈ D.identityCylinder.graph.support ↔
      cylinderProj S.surface z ∈ MarkedPoint.pt '' S.marks :=
    D.mem_support_cylinderGraph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl S)
      (map_refl_image_marks S)
  have hφβ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ (1 - β t) ∧ φ (1 - β t) ≤ u₀ := fun t ht =>
    ⟨hφnn _ (sub_nonneg.2 (hβ.le_one ht.2)), hφm.monotone (by linarith [hβ.nonneg ht.1])⟩
  have hsuppj₂ : ∀ z, j₂ z ∈ W.graph.support ↔ z ∈ D.identityCylinder.graph.support := by
    intro z
    obtain ⟨t, ht, hz⟩ := exists_eq_cylinderPoint S.surface z
    rw [hsuppC, hz, hj₂c t ht, cylinderProj_cylinderPoint, hsuppε _ ?_]
    show halfLineCoord (halfLineMk (φ (1 - β t))) < ε
    rw [halfLineCoord_mk_of_nonneg (hφβ t ht).1]
    linarith [(hφβ t ht).2, hu₀.2]
  refine ⟨j₁, j₂, hj, ?_, ?_, ?_, ?_, ?_⟩
  · -- the points of the graph
    ext x
    constructor
    · intro hx
      rcases (hj.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨w, (hmove s hs_nn hs_lt hs_self w).1 hx, rfl⟩
      · exact Or.inr ⟨w, (hsuppj₂ w).1 hx, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact (hmove s hs_nn hs_lt hs_self w).2 hw
      · exact (hsuppj₂ w).2 hw
  · -- the ribbons
    set U := c '' {q : EuclideanHalfSpace 1 × S.surface.carrier | halfLineCoord q.1 < ε}
    set T₀ : ManifoldFigure r (BordismB.cylinder S.surface).carrier :=
      verticalFigure S (cylinderPoint S.surface)
    -- the small part of the collar as the image of the cylinder
    let J : (BordismB.cylinder S.surface).carrier → W.toBordismB.carrier := fun z =>
      c (halfLineMk (ε * (1 - cylinderHeight S.surface z)), cylinderProj S.surface z)
    have hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
        J (cylinderPoint S.surface t x) = c (halfLineMk (ε * (1 - t)), x) := fun t ht x => by
      show c (halfLineMk (ε * (1 - _)), cylinderProj S.surface _) = _
      rw [cylinderHeight_cylinderPoint S.surface ht, cylinderProj_cylinderPoint]
    have hJd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) J (cylinderPoint S.surface t x) := by
      intro t ht x
      have h1 : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ 1) ∞
          (fun z => halfLineMk (ε * (1 - cylinderHeight S.surface z)))
          (cylinderPoint S.surface t x) := by
        have hh : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞
            fun z => ε * (1 - cylinderHeight S.surface z) :=
          (show ContDiff ℝ ∞ fun t : ℝ => ε * (1 - t) by fun_prop).contMDiff.comp
            (contMDiff_cylinderHeight S.surface)
        rw [contMDiffAt_iff_halfLineCoord_comp]
        refine hh.contMDiffAt.congr_of_eventuallyEq ?_
        have hpos : 0 < ε * (1 - cylinderHeight S.surface (cylinderPoint S.surface t x)) := by
          rw [cylinderHeight_cylinderPoint S.surface (Ioo_subset_Icc_self ht)]
          exact mul_pos hεpos (by linarith [ht.2])
        filter_upwards [hh.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)] with z hz
        exact halfLineCoord_mk_of_nonneg (le_of_lt hz)
      exact ((hc.contMDiff.contMDiffAt).comp _
        (h1.prodMk (contMDiff_cylinderProj S.surface).contMDiffAt)).mdifferentiableAt (by simp)
    have hW : {z ∈ W.graph.figure.1 | z.1 ∈ U} = (T₀.map J).1 := by
      rw [hfigε]
      refine congrArg Prod.fst ?_
      rw [verticalFigure_map S (cylinderPoint S.surface) J (fun p _ t ht => hJd t ht p.pt)
        (fun p _ t ht => mdifferentiableAt_cylinderPoint_left S.surface ht p.pt)
        (fun p _ t ht => (contMDiff_cylinderPoint_right S.surface ht p.pt).mdifferentiableAt
          (by simp))]
      exact verticalFigure_congr S fun t ht x => (hJ t (Ioo_subset_Icc_self ht) x).symm
    -- a map which moves the points of the small part along the segments
    have hmap : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
        (cp : ℝ → S.surface.carrier → X) (F : X → W.toBordismB.carrier) (θ : ℝ → ℝ),
        (∀ t ∈ Ioo (0 : ℝ) 1, θ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ d > 0, HasDerivAt θ d t) →
        (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, F (cp t x) = J (cylinderPoint S.surface (θ t) x)) →
        (verticalFigure S fun t x => F (cp t x)).1 =
          (ManifoldFigure.map J ({z ∈ T₀.1 |
            ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x, z.1 = cylinderPoint S.surface (θ t) x}, ∅)).1 := by
      intro X _ _ cp F θ hθ hF
      rw [verticalFigure_congr S hF, ← verticalFigure_map S
        (fun t x => cylinderPoint S.surface (θ t) x) J (fun p _ t ht => hJd _ (hθ t ht).1 p.pt)
        (fun p _ t ht => ?_) (fun p _ t ht => (contMDiff_cylinderPoint_right S.surface
          (hθ t ht).1 p.pt).mdifferentiableAt (by simp)),
        ← verticalFigure_cylinderPoint_comp S hθ]
      · rfl
      · obtain ⟨hθt, d, -, hd⟩ := hθ t ht
        exact (mdifferentiableAt_cylinderPoint_left S.surface hθt p.pt).comp t
          hd.differentiableAt.mdifferentiableAt
    -- the shifted part
    let θ₁ : ℝ → ℝ := fun t => 1 - s (ε * (1 - t)) / ε
    let θ₂ : ℝ → ℝ := fun t => 1 - φ (1 - β t) / ε
    have hu : ∀ t ∈ Ioo (0 : ℝ) 1, ε * (1 - t) ∈ Ioo (0 : ℝ) ε := fun t ht =>
      ⟨mul_pos hεpos (by linarith [ht.2]), by nlinarith [ht.1]⟩
    have hmem : ∀ v ∈ Ioo (0 : ℝ) ε, 1 - v / ε ∈ Ioo (0 : ℝ) 1 := fun v hv =>
      ⟨by linarith [(div_lt_one hεpos).2 hv.2], by linarith [div_pos hv.1 hεpos]⟩
    have hback : ∀ v, ε * (1 - (1 - v / ε)) = v := fun v => by
      field_simp
      ring
    have hφd : ∀ t, ∃ d > 0, HasDerivAt φ d t := fun t => by
      have hd : HasDerivAt Φ (deriv Φ (φ t)) (φ t) :=
        (Φ.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt
      exact ⟨_, inv_pos.2 (hΦd _), hd.of_local_left_inverse
        Φ.symm.continuous.continuousAt (hΦd _).ne' (Eventually.of_forall hΦφ)⟩
    have hθ₁ : ∀ t ∈ Ioo (0 : ℝ) 1, θ₁ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ d > 0, HasDerivAt θ₁ d t := by
      intro t ht
      refine ⟨hmem _ ⟨hu₀.1.trans (hs0 ▸ hsm (hu t ht).1), hs_lt _ (hu t ht).2⟩, ?_⟩
      obtain ⟨a, ha, hda⟩ := hφd (σ (Φ (ε * (1 - t))))
      have hd1 : HasDerivAt (fun v : ℝ => ε * (1 - v)) (-ε) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).const_mul ε
      have hd2 : HasDerivAt Φ (deriv Φ (ε * (1 - t))) (ε * (1 - t)) :=
        (Φ.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt
      have hd3 : HasDerivAt σ (deriv σ (Φ (ε * (1 - t)))) (Φ (ε * (1 - t))) :=
        (hσ.contDiff.differentiable (by simp) _).hasDerivAt
      refine ⟨a * (deriv σ (Φ (ε * (1 - t))) * deriv Φ (ε * (1 - t))),
        mul_pos ha (mul_pos (hσ.deriv_pos _) (hΦd _)), ?_⟩
      refine ((((hda.comp t (hd3.comp t (hd2.comp t hd1)))).div_const ε).const_sub 1).congr_deriv ?_
      field_simp
    have hθ₂ : ∀ t ∈ Ioo (0 : ℝ) 1, θ₂ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ d > 0, HasDerivAt θ₂ d t := by
      intro t ht
      refine ⟨hmem _ ⟨hφzero ▸ hφm (sub_pos.2 (hβ.lt_one ht.2)),
        (hφβ t (Ioo_subset_Icc_self ht)).2.trans_lt (by linarith [hu₀.2])⟩, ?_⟩
      obtain ⟨a, ha, hda⟩ := hφd (1 - β t)
      have hd1 : HasDerivAt (fun v : ℝ => 1 - β v) (-deriv β t) t :=
        ((hβ.contDiff.differentiable (by simp) t).hasDerivAt).const_sub 1
      refine ⟨a * deriv β t / ε, div_pos (mul_pos ha (hβ.deriv_pos t)) hεpos, ?_⟩
      refine (((hda.comp t hd1).div_const ε).const_sub 1).congr_deriv ?_
      ring
    have hjd₁ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁
        (J (cylinderPoint S.surface t x)) := by
      intro t ht x
      refine (hj.isLocalDiffeomorphAt_left _ ?_).mdifferentiableAt (by simp)
      rintro ⟨q, hq, hqx⟩
      rw [hJ t (Ioo_subset_Icc_self ht)] at hqx
      have h1 := congrArg halfLineCoord (Prod.ext_iff.1 (hcinj hqx)).1
      rw [halfLineCoord_mk_of_nonneg (hu t ht).1.le] at h1
      exact (hu t ht).1.ne' (h1.symm.trans hq)
    have hjd₂ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂
        (cylinderPoint S.surface t x) := by
      intro t ht x
      refine (hj.isLocalDiffeomorphAt_right _ ?_).mdifferentiableAt (by simp)
      rintro ⟨p, hp, hpx⟩
      rw [show p = (halfLineMk 0, p.2) from
        Prod.ext ((halfLine_coord_eq_zero_iff p.1).1 hp) rfl] at hpx
      have h := (D.identityCylinder_inEnd p.2).symm.trans hpx
      exact absurd (cylinderPoint_inj S.surface ⟨le_rfl, zero_le_one⟩
        (Ioo_subset_Icc_self ht) h).1 ht.1.ne
    have hA₁ : ((T₀.map J).map j₁).1 = (ManifoldFigure.map J ({z ∈ T₀.1 |
        ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x, z.1 = cylinderPoint S.surface (θ₁ t) x}, ∅)).1 := by
      rw [verticalFigure_map S (cylinderPoint S.surface) J (fun p _ t ht => hJd t ht p.pt)
        (fun p _ t ht => mdifferentiableAt_cylinderPoint_left S.surface ht p.pt)
        (fun p _ t ht => (contMDiff_cylinderPoint_right S.surface ht p.pt).mdifferentiableAt
          (by simp)),
        verticalFigure_map S (fun t x => J (cylinderPoint S.surface t x)) j₁
          (fun p _ t ht => hjd₁ t ht p.pt)
          (fun p _ t ht => MDifferentiableAt.comp (g := J)
            (f := fun v => cylinderPoint S.surface v p.pt) t (hJd t ht p.pt)
            (mdifferentiableAt_cylinderPoint_left S.surface ht p.pt))
          (fun p _ t ht => MDifferentiableAt.comp (g := J) (f := cylinderPoint S.surface t)
            p.pt (hJd t ht p.pt)
            ((contMDiff_cylinderPoint_right S.surface ht p.pt).mdifferentiableAt (by simp)))]
      refine hmap _ (fun y => j₁ y) θ₁ hθ₁ fun t ht x => ?_
      rw [hJ t (Ioo_subset_Icc_self ht), hJ _ (Ioo_subset_Icc_self (hθ₁ t ht).1), hj₁c,
        halfLineMap_mk _ (hu t ht).1.le]
      simp only [θ₁, hback]
    have hA₂ : (D.identityCylinder.graph.figure.map j₂).1 = (ManifoldFigure.map J ({z ∈ T₀.1 |
        ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x, z.1 = cylinderPoint S.surface (θ₂ t) x}, ∅)).1 := by
      have hfigC : D.identityCylinder.graph.figure =
          verticalFigure (X := D.identityCylinder.toBordismB.carrier) S
            (cylinderPoint S.surface) :=
        D.figure_cylinderGraph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl S)
          (map_refl_image_marks S)
      rw [hfigC, verticalFigure_map (X := D.identityCylinder.toBordismB.carrier) S
        (cylinderPoint S.surface) j₂
        (fun p _ t ht => hjd₂ t ht p.pt)
        (fun p _ t ht => mdifferentiableAt_cylinderPoint_left S.surface ht p.pt)
        (fun p _ t ht => (contMDiff_cylinderPoint_right S.surface ht p.pt).mdifferentiableAt
          (by simp))]
      refine hmap _ j₂ θ₂ hθ₂ fun t ht x => ?_
      rw [hj₂c t (Ioo_subset_Icc_self ht), hJ _ (Ioo_subset_Icc_self (hθ₂ t ht).1)]
      simp only [θ₂, hback]
    rw [hA₂]
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      by_cases hzU : z.1 ∈ U
      · obtain ⟨z₀, ⟨p, hp, t, ht, a, ha, b, hb, γ, hz₀⟩, hzz⟩ :=
          (hW ▸ ⟨hz, hzU⟩ : z ∈ (T₀.map J).1)
        have hz1 : z₀.1 = cylinderPoint S.surface t p.pt := by rw [hz₀]
        have hmemT : z₀ ∈ T₀.1 := ⟨p, hp, t, ht, a, ha, b, hb, γ, hz₀⟩
        have hz1J : z.1 = c (halfLineMk (ε * (1 - t)), p.pt) := by
          rw [← hzz]
          show J z₀.1 = _
          rw [hz1, hJ t (Ioo_subset_Icc_self ht)]
        rcases lt_trichotomy (ε * (1 - t)) u₀ with hlt | heq | hgt
        · right
          obtain ⟨v, hv, hβv⟩ := hβ.exists_eq (s := 1 - Φ (ε * (1 - t)))
            ⟨by have := hΦm hlt; rw [hΦφ] at this; linarith,
              by linarith [hΦnn _ (hu t ht).1.le]⟩
          have hv0 : v ∈ Ioo (0 : ℝ) 1 := by
            refine ⟨hv.1.lt_of_ne fun h0 => ?_, hv.2.lt_of_ne fun h1 => ?_⟩
            · have := hΦm hlt
              rw [hΦφ] at this
              rw [← h0, hβ.apply_zero] at hβv
              linarith
            · have : 0 < Φ (ε * (1 - t)) := hΦzero ▸ hΦm (hu t ht).1
              rw [h1, hβ.apply_one] at hβv
              linarith
          refine ⟨z₀, ⟨hmemT, v, hv0, p.pt, ?_⟩, hzz⟩
          rw [hz1]
          congr 1
          show t = 1 - φ (1 - β v) / ε
          rw [hβv, sub_sub_cancel, hφΦ]
          field_simp
          ring
        · exact absurd ⟨p.pt, (hseam p.pt).trans (by rw [hz1J, heq])⟩ hzs
        · left
          have hv : κ (ε * (1 - t)) ∈ Ioo (0 : ℝ) ε := by
            refine ⟨(hκ_nn _ (hu t ht).1.le).lt_of_ne fun h0 => ?_, hκ_lt _ (hu t ht).2⟩
            have := hsκ _ hgt.le
            rw [← h0, hs0] at this
            linarith
          refine (image_mono (fun w (hw : w ∈ (T₀.map J).1) => (hW.symm ▸ hw :
            w ∈ {z ∈ W.graph.figure.1 | z.1 ∈ U}).1)) ?_
          show z ∈ ((T₀.map J).map j₁).1
          rw [hA₁]
          refine ⟨z₀, ⟨hmemT, _, hmem _ hv, p.pt, ?_⟩, hzz⟩
          rw [hz1]
          congr 1
          show t = 1 - s (ε * (1 - (1 - κ (ε * (1 - t)) / ε))) / ε
          rw [hback, hsκ _ hgt.le]
          field_simp
          ring
      · exact Or.inl ⟨z, hz, map_figurePoint_eq_self z (hfar z.1 hzU)⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨z₀, ⟨hz₀, t, ht, x, hz1⟩, rfl⟩)
      · by_cases hwU : w.1 ∈ U
        · have hmemA : _ ∈ ((T₀.map J).map j₁).1 :=
            ⟨w, (hW ▸ ⟨hw, hwU⟩ : w ∈ (T₀.map J).1), rfl⟩
          rw [hA₁] at hmemA
          obtain ⟨z₀, ⟨hz₀, t, ht, x, hz1⟩, hzz⟩ := hmemA
          refine ⟨(hW.symm ▸ ⟨z₀, hz₀, hzz⟩ : _ ∈ {z ∈ W.graph.figure.1 | z.1 ∈ U}).1, ?_⟩
          rintro ⟨y, hy⟩
          rw [hseam] at hy
          have h1 : J z₀.1 = c (halfLineMk u₀, y) := (congrArg Sigma.fst hzz).trans hy.symm
          rw [hz1, hJ _ (Ioo_subset_Icc_self (hθ₁ t ht).1)] at h1
          simp only [θ₁, hback] at h1
          have h2 := congrArg halfLineCoord (Prod.ext_iff.1 (hcinj h1)).1
          rw [halfLineCoord_mk_of_nonneg (hs_nn _ (hu t ht).1.le),
            halfLineCoord_mk_of_nonneg hu₀.1.le] at h2
          exact (hs0 ▸ hsm (hu t ht).1 : u₀ < _).ne' h2
        · refine ⟨?_, ?_⟩
          · have e := map_figurePoint_eq_self w (hfar w.1 hwU)
            dsimp only
            rw [e]
            exact hw
          rintro ⟨y, hy⟩
          refine hwU ⟨(halfLineMk u₀, y), ?_, ?_⟩
          · show halfLineCoord (halfLineMk u₀) < ε
            rw [halfLineCoord_mk_of_nonneg hu₀.1.le]
            linarith [hu₀.2]
          · exact (hseam y).symm.trans (hy.trans (hfar w.1 hwU).self_of_nhds)
      · refine ⟨(hW.symm ▸ ⟨z₀, hz₀, rfl⟩ : _ ∈ {z ∈ W.graph.figure.1 | z.1 ∈ U}).1, ?_⟩
        rintro ⟨y, hy⟩
        rw [hseam] at hy
        have h1 : c (halfLineMk u₀, y) = J z₀.1 := hy
        rw [hz1, hJ _ (Ioo_subset_Icc_self (hθ₂ t ht).1)] at h1
        simp only [θ₂, hback] at h1
        have h2 := congrArg halfLineCoord (Prod.ext_iff.1 (hcinj h1)).1
        rw [halfLineCoord_mk_of_nonneg hu₀.1.le,
          halfLineCoord_mk_of_nonneg (hφβ t (Ioo_subset_Icc_self ht)).1] at h2
        exact (hφm (show 1 - β t < 1 by linarith [hβ.pos ht.1])).ne h2.symm
  · -- the coupons
    have hC : D.identityCylinder.graph.figure.2 = ∅ := by
      rw [show D.identityCylinder.graph.figure = _ from
        D.figure_cylinderGraph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl S)
          (map_refl_image_marks S)]
      rfl
    have hsame : ∀ w ∈ W.graph.figure.2, j₁ ∘ w.1 = w.1 := fun w hw => funext fun q =>
      (hfar _ (Set.disjoint_left.1 (hsqε w hw) (mem_range_self q))).self_of_nhds
    show W.graph.figure.2 = _ '' W.graph.figure.2 ∪ _ '' D.identityCylinder.graph.figure.2
    rw [hC, image_empty, union_empty]
    refine Eq.symm ((image_congr (g := id) fun w hw => ?_).trans (image_id _))
    exact Prod.ext (hsame w hw) rfl
  · -- the class
    let P : Set ↥(W.graph.support)ᶜ := W.graph.basePoints ∪
      Subtype.val ⁻¹' ((j₁ ∘ W.toBordismB.outEnd) '' range S.base)
    let f : unitInterval → ℝ → ℝ := fun τ t => (1 - (τ : ℝ)) * t + (τ : ℝ) * κ t
    have hf0 : ∀ τ t, 0 ≤ t → 0 ≤ f τ t := fun τ t ht =>
      add_nonneg (mul_nonneg (by linarith [τ.2.2]) ht) (mul_nonneg τ.2.1 (hκ_nn t ht))
    have hfid : ∀ τ t, ε / 2 ≤ t → f τ t = t := fun τ t ht => by
      simp only [f, hκ_self t ht]
      ring
    have hflt : ∀ τ t, t < ε → f τ t < ε := fun τ t ht => by
      have h1 := hκ_lt t ht
      simp only [f]
      rcases τ.2.1.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith [mul_lt_mul_of_pos_left h1 h,
          mul_le_mul_of_nonneg_left ht.le (sub_nonneg.2 τ.2.2)]
    have hσc : Continuous σinv := by
      exact hσinvm.monotone.continuous_of_surjective fun t => ⟨σ t, hinv t⟩
    have hfc : Continuous (Function.uncurry f) := by
      have h1 : Continuous κ := Φ.symm.continuous.comp
        (hσc.comp (continuous_const.max Φ.continuous))
      unfold Function.uncurry
      fun_prop
    have hfam := continuous_collarTwist_family W.toBordismB.isOpenEmbedding_outCollar hfc hfid
    let K : C(unitInterval × ↥(W.graph.support)ᶜ, ↥(W.graph.support)ᶜ) :=
      ⟨fun x => ⟨collarTwist c (f x.1) x.2.1, fun h =>
          x.2.2 ((hmove _ (hf0 x.1) (hflt x.1) (hfid x.1) _).1 h)⟩,
        (hfam.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
          _⟩
    let R : C(↥(W.graph.support)ᶜ, ↥(W.graph.support)ᶜ) :=
      K.comp ⟨fun x => (1, x), by fun_prop⟩
    have hRv : ∀ x, (R x : W.toBordismB.carrier) = collarTwist c κ x.1 := fun x => by
      show collarTwist c (f 1) x.1 = _
      congr 1
      funext t
      simp [f]
    have hfix : ∀ g : ℝ → ℝ, g 0 = 0 → ∀ x ∈ W.graph.basePoints,
        collarTwist c g x.1 = x.1 := by
      rintro g hg x (⟨y, -, hy⟩ | ⟨y, -, hy⟩)
      · rw [← hy]
        exact collarTwist_of_notMem_range
          (fun h => Set.disjoint_left.1 W.toBordismB.disjoint_range ⟨_, rfl⟩ h) _
      · rw [← hy]
        refine collarTwist_apply_of_eq hcinj ?_
        show g (halfLineCoord (halfLineMk 0)) = halfLineCoord (halfLineMk 0)
        rw [halfLineCoord_mk_of_nonneg le_rfl, hg]
    have hR : MapsTo R P W.graph.basePoints := by
      rintro x (hx | ⟨_, ⟨i, rfl⟩, hxi⟩)
      · have e : R x = x := Subtype.ext ((hRv x).trans (hfix κ (hκ0 0 hu₀.1.le) x hx))
        rwa [e]
      · refine Or.inr ⟨S.base i, mem_range_self i, ?_⟩
        rw [hRv, ← hxi, hseam, collarTwist_apply hcinj, halfLineMap_mk _ hu₀.1.le,
          hκ0 u₀ le_rfl]
        rfl
    refine ⟨relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 R hR
      W.cohomologyClass, ?_, ?_, ?_⟩
    · have hj₁m : ∀ w : ↥(W.graph.support)ᶜ, j₁ w.1 ∈ (W.graph.support)ᶜ := fun w h =>
        w.2 ((hmove s hs_nn hs_lt hs_self w.1).1 h)
      let ι : C(↥(W.graph.support)ᶜ, ↥(W.graph.support)ᶜ) :=
        ⟨fun w => ⟨j₁ w.1, hj₁m w⟩, (hj.continuous_left.comp continuous_subtype_val).subtype_mk _⟩
      have hι : MapsTo ι W.graph.basePoints P := by
        rintro x (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
        · refine Or.inl (Or.inl ⟨y, hy, ?_⟩)
          show W.toBordismB.inEnd y = j₁ x.1
          rw [← hyx]
          exact (collarTwist_of_notMem_range
            (fun h => Set.disjoint_left.1 W.toBordismB.disjoint_range ⟨_, rfl⟩ h) _).symm
        · exact Or.inr ⟨y, hy, congrArg j₁ hyx⟩
      have hcomp : R.comp ι = ContinuousMap.id _ := by
        ext w
        show (R (ι w) : W.toBordismB.carrier) = w.1
        rw [hRv]
        show collarTwist c κ (collarTwist c s w.1) = w.1
        rw [collarTwist_collarTwist hcinj hs_nn,
          collarTwist_congr hcinj (φ := κ ∘ s) (ψ := id) hκs, collarTwist_id hcinj]
        rfl
      refine ⟨ι, hι, fun _ => rfl, ?_⟩
      have hRι : MapsTo (R.comp ι) W.graph.basePoints W.graph.basePoints := hR.comp hι
      have hid : MapsTo (ContinuousMap.id ↥(W.graph.support)ᶜ) W.graph.basePoints
          W.graph.basePoints := fun _ hx => hx
      rw [relativeCohomology.map_map ℤ _ 1 R ι hR hι W.cohomologyClass hRι,
        relativeCohomology.map_congr ℤ _ 1 hRι hid hcomp,
        relativeCohomology.map_id _ _ _ _ hid]
      rfl
    · obtain ⟨ιo, hιo, hιov, hιom⟩ := W.restrict_out
      have hj₂m : ∀ z : ↥(D.identityCylinder.graph.support)ᶜ, j₂ z.1 ∈ (W.graph.support)ᶜ :=
        fun z h => z.2 ((hsuppj₂ z.1).1 h)
      let ι : C(↥(D.identityCylinder.graph.support)ᶜ, ↥(W.graph.support)ᶜ) :=
        ⟨fun z => ⟨j₂ z.1, hj₂m z⟩,
          (hj.continuous_right.comp continuous_subtype_val).subtype_mk _⟩
      have hι : MapsTo ι D.identityCylinder.graph.basePoints P := by
        rintro x (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
        · refine Or.inr ⟨y, hy, ?_⟩
          show (j₁ ∘ W.toBordismB.outEnd) y = j₂ x.1
          rw [← hyx]
          exact (hj.eq_iff _ _).2 ⟨y, rfl, rfl⟩
        · refine Or.inl (Or.inr ⟨y, hy, ?_⟩)
          show W.toBordismB.outEnd y = j₂ x.1
          rw [← hyx, D.identityCylinder_outEnd, hj₂c 1 ⟨zero_le_one, le_rfl⟩, hβ.apply_one,
            sub_self, hφzero]
          rfl
      let π := D.projCompl (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl S)
        (map_refl_image_marks S)
      have hπ : MapsTo π D.identityCylinder.graph.basePoints (Subtype.val ⁻¹' range S.base) :=
        D.mapsTo_projCompl _ _ _ (fun i => ⟨i, rfl⟩)
      have hcomp : R.comp ι = ιo.comp π := by
        ext z
        show (R (ι z) : W.toBordismB.carrier) = (ιo (π z) : W.toBordismB.carrier)
        rw [hRv, hιov]
        show collarTwist c κ (j₂ z.1) = W.toBordismB.outEnd (cylinderProj S.surface z.1)
        obtain ⟨t, ht, hz⟩ := exists_eq_cylinderPoint S.surface z.1
        rw [hz, hj₂c t ht, cylinderProj_cylinderPoint, collarTwist_apply hcinj,
          halfLineMap_mk _ (hφβ t ht).1, hκ0 _ (hφβ t ht).2]
        rfl
      refine ⟨ι, hι, fun _ => rfl, ?_⟩
      have hRι : MapsTo (R.comp ι) D.identityCylinder.graph.basePoints W.graph.basePoints :=
        hR.comp hι
      have hoπ : MapsTo (ιo.comp π) D.identityCylinder.graph.basePoints W.graph.basePoints :=
        hιo.comp hπ
      rw [relativeCohomology.map_map ℤ _ 1 R ι hR hι W.cohomologyClass hRι,
        relativeCohomology.map_congr ℤ _ 1 hRι hoπ hcomp]
      exact (relativeCohomology.map_map ℤ _ 1 ιo π hιo hπ W.cohomologyClass hoπ).symm.trans
        (congrArg _ hιom)
    · refine ⟨ContinuousMap.id _, fun x hx => Or.inl hx, fun _ => rfl, ?_⟩
      rw [relativeCohomology.map_map ℤ _ 1 R (ContinuousMap.id _) hR (fun x hx => Or.inl hx)
        W.cohomologyClass (fun x hx => hR (Or.inl hx))]
      refine (relativeCohomology.map_eq_of_homotopyRel (f := ContinuousMap.id _)
        (g := R.comp (ContinuousMap.id _)) (fun _ hx => hx) (fun x hx => hR (Or.inl hx)) ?_
        W.cohomologyClass).symm.trans ?_
      · exact { toContinuousMap := K
                map_zero_left := fun x => Subtype.ext <| by
                  show collarTwist c (f 0) x.1 = x.1
                  rw [collarTwist_congr hcinj (ψ := id) fun t _ => by simp [f],
                    collarTwist_id hcinj]
                  rfl
                map_one_left := fun x => rfl
                prop' := fun τ x hx => Subtype.ext <|
                  hfix (f τ) (by simp [f, hκ0 0 hu₀.1.le]) x hx }
      · exact LinearMap.congr_fun (relativeCohomology.map_id _ _ _ _ fun _ hx => hx) _
  · -- the weight
    obtain ⟨b, hb, hL⟩ := S.isLagrangian
    refine ⟨b, hb, ?_⟩
    have hψ : IsCylinderMap D.identityCylinder.toBordismB
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (cylinderDiffeomorph S.surface) :=
      isCylinderMap_relabelIn_cylinder _ (preserves_refl S)
    have hpull : D.identityCylinder.toBordismB.pullLagrangian S.lagrangian = S.lagrangian := by
      rw [hψ.pullLagrangian_eq S.lagrangian]
      have hid : (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
          (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
            C(S.surface.carrier, S.surface.carrier)) = ContinuousMap.id S.surface.carrier := rfl
      rw [hid, singularCohomologyB.map_id, Submodule.map_id]
    rw [hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right b _ hL.1, sub_zero]
    show W.weight = W.weight + 0
    rw [add_zero]

/-- The model identity cylinder is a mapping cylinder of the identity. -/
theorem isMappingCylinder_identityCylinder :
    D.identityCylinder.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  ⟨cylinderDiffeomorph S.surface, isCylinderMap_relabelIn_cylinder _ (preserves_refl S),
    D.figure_cylinderGraph _ (preserves_refl S) (map_refl_image_marks S),
    ⟨D.projCompl _ (preserves_refl S) (map_refl_image_marks S),
      D.mapsTo_projCompl _ _ _ (fun i => ⟨i, rfl⟩), fun _ => rfl, rfl⟩, rfl⟩

end MarkDiscs

namespace DecoratedCobordism

variable [NeZero r] (S : DecoratedSurface r)

/-- Every decorated surface `S` has an identity cylinder which is a right unit: every decorated
cobordism to `S` is a gluing of itself and this cylinder. -/
theorem exists_isMappingCylinder_refl_isGluing_right :
    ∃ I : DecoratedCobordism S S,
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
        ∀ (E : DecoratedSurface r) (W : DecoratedCobordism E S), W.IsGluing I W := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markDiscs S
  exact ⟨D.identityCylinder, D.isMappingCylinder_identityCylinder,
    fun _ W => D.isGluing_identityCylinder_right W⟩

/-- For every class `φ` of `H⁰(S; ℂ / 2ℤ)` the decorated surface `S` has a degree cylinder whose
composite with every decorated cobordism `W` to `S` is the degree shift of `W` by `φ`. -/
theorem exists_isDegreeCylinder_isGluing
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ C : DecoratedCobordism S S, C.IsDegreeCylinder φ ∧
      ∀ (E : DecoratedSurface r) (W : DecoratedCobordism E S),
        W.IsGluing C (W.degreeShift φ) := by
  obtain ⟨I, ⟨ψ, hψ, hfig, hc, hw⟩, hI⟩ := exists_isMappingCylinder_refl_isGluing_right S
  have hsub : ∀ e : relativeCohomology ℤ ↥(I.graph.support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) I.graph.basePoints 1,
      I.cohomologyClass + e - I.cohomologyClass = e := fun e => add_sub_cancel_left _ _
  refine ⟨I.inShift (-φ), ⟨ψ, hψ, hfig, hw, I.cohomologyClass, hc,
    fun (y : ↥(I.graph.support)ᶜ) (γ : Path y y) => ?_,
    fun i (y₀ y₁ : ↥(I.graph.support)ᶜ) h₀ h₁ (γ : Path y₀ y₁) hγ => ?_⟩, fun E W => ?_⟩
  · exact (congrArg (relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      I.graph.basePoints γ) (hsub _)).trans
      (relativeCohomology.evalLoop_coboundaryClass ℤ _ _ γ)
  · refine (congrArg (relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      I.graph.basePoints h₀ h₁ γ) (hsub _)).trans
      ((relativeCohomology.evalPath_coboundaryClass ℤ _ _ h₀ h₁ γ).trans ?_)
    have h0 : I.toBordismB.inEnd (S.base i) = (y₀ : I.toBordismB.carrier) := by
      refine ψ.injective ((hψ.apply_inEnd_eq _).trans ?_)
      exact ((congrArg ψ ((congrArg Subtype.val γ.source).symm.trans
        (hγ 0))).trans (ψ.apply_symm_apply _)).symm
    have h1 : I.toBordismB.outEnd (S.base i) = (y₁ : I.toBordismB.carrier) := by
      refine ψ.injective ((hψ.apply_outEnd_eq _).trans ?_)
      exact ((congrArg ψ ((congrArg Subtype.val γ.target).symm.trans
        (hγ 1))).trans (ψ.apply_symm_apply _)).symm
    rw [I.inFunction_outEnd (-φ) h1, I.inFunction_inEnd (-φ) h0, S.componentIndex_base,
      Pi.neg_apply, sub_neg_eq_add, zero_add]
  · exact (I.isGluing_degreeShift_iff φ).1 (hI E (W.degreeShift φ))

end DecoratedCobordism

end CGP
