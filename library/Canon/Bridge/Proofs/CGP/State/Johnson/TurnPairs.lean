import Canon.Bridge.Proofs.CGP.State.Johnson.PointAxis
import Canon.Bridge.Proofs.CGP.State.Johnson.PointDiscs
import Canon.Bridge.Proofs.CGP.State.Johnson.TurnModel

/-!
# Bounding pair maps followed by turns at the points

Two twist models with eigenvector coupons at the points tell a power of a bounding pair map,
followed by any turns of small discs at the points, from a scalar: the turns contribute the same
factor to both.

## Main results

* `Canon.TwistModel.eventually_exists_pointTurns`
* `Canon.IsStatePairing.eventually_exists_turnPairs`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

private lemma disc_inl {c : ℂ → S.surface.carrier}
    (hc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ c)
    (hco : IsOrientationPreserving Manifold.planeOrientation S.surface.orientation c) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (Sum.inl ∘ c : ℂ → (S.disjointUnion T).surface.carrier) ∧
      (∀ z, Bijective
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (Sum.inl ∘ c : ℂ → (S.disjointUnion T).surface.carrier) z)) ∧
      IsOrientationPreserving Manifold.planeOrientation (S.disjointUnion T).surface.orientation
        (Sum.inl ∘ c : ℂ → (S.disjointUnion T).surface.carrier) := by
  have hinl : ContMDiff (𝓡 2) (𝓡 2) ∞
      (Sum.inl : S.surface.carrier → S.surface.carrier ⊕ T.surface.carrier) := ContMDiff.inl
  have ho : IsOrientationPreserving Manifold.planeOrientation
      (S.disjointUnion T).surface.orientation
      (Sum.inl ∘ c : ℂ → (S.disjointUnion T).surface.carrier) := fun z ↦
    PreservesOrientationAt.comp
      (ManifoldOrientation.isOrientationPreserving_inl S.surface.orientation T.surface.orientation
        (c z)) (hco z) (hinl.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _)
  refine ⟨hinl.comp hc, fun z ↦ ?_, ho⟩
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := inferInstanceAs (FiniteDimensional ℝ ℂ)
  have : FiniteDimensional ℝ
      (TangentSpace (𝓡 2) ((Sum.inl ∘ c : ℂ → (S.disjointUnion T).surface.carrier) z)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  exact PreservesOrientation.bijective (ho z)

/-- **Twist discs at the points of a model.** Small bands round the points of the first surface
bound twist discs round turn axes of the eigenvalues, off the link and off one meridian of each
component. -/
theorem TwistModel.eventually_exists_pointTurns {a b : ℝ × ℝ → S.surface.carrier}
    {x₀ x₁ : (S.disjointUnion T).Punctured} {θa θb : ℂ} {phase : ℂ → ℂ}
    (M : TwistModel (S.disjointUnion T) (Sum.inl ∘ a) (Sum.inl ∘ b) x₀ x₁ θa θb phase)
    {ev : Fin S.numPoints → ℂ} (hev : ∀ i, ev i ≠ 0)
    (he : ∀ i, ∃ q, M.glue (toSphereThree q) = M.param (Sum.inl (S.point i).proj) ∧
      M.graph.HasEigenPoint q (S.colour i, !S.sign i) (ev i))
    {c : Fin S.numPoints → ℂ → S.surface.carrier}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c i)) (hcinj : ∀ i, Injective (c i))
    (hco : ∀ i, IsOrientationPreserving Manifold.planeOrientation S.surface.orientation (c i))
    (hc0 : ∀ i, c i 0 = (S.point i).proj) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ φ : Fin S.numPoints → E3 → E3,
      (∀ i, M.triple.IsTwistDisc M.level M.param (Sum.inl ∘ discBand (c i) ρ)
        (M.glue ∘ toSphereThree ∘ φ i) (1 / 2)) ∧
      (∀ i, M.graph.IsTurnAxis (φ i) (ev i)) ∧
      (∀ i, Disjoint M.link.toLink.image (range (φ i))) ∧
      ∀ l, ∃ (γ : C(Circle, ↥(M.link.toLink.image ∪ M.graph.1.image)ᶜ))
        (γ₁ : C(Circle, ↥M.triple.graph.imageᶜ)),
        IsMeridianLoop (standardOrientation 3) (M.link.toLink.image ∪ M.graph.1.image)
            (M.link.curve l) univ γ ∧
          (∀ w, (γ₁ w : M.triple.manifold.carrier) = M.glue (toSphereThree (γ w))) ∧
          (∀ w : Circle, 0 ≤ (w : ℂ).im → 0 ≤ M.level (γ₁ w)) ∧
          (∀ w : Circle, (w : ℂ).im ≤ 0 → M.level (γ₁ w) ≤ 0 ∧
            (γ₁ w : M.triple.manifold.carrier) ∉
              M.glue ∘ toSphereThree ∘ M.chartA '' twistCylinder ∧
            (γ₁ w : M.triple.manifold.carrier) ∉
              M.glue ∘ toSphereThree ∘ M.chartB '' twistCylinder ∧
            ∀ i, (γ₁ w : M.triple.manifold.carrier) ∉ range (M.glue ∘ toSphereThree ∘ φ i)) ∧
          (γ₁ 1 : M.triple.manifold.carrier) = M.param x₀ ∧
          (γ₁ (Circle.exp Real.pi) : M.triple.manifold.carrier) = M.param x₁ := by
  choose γ γ₁ hmer using M.exists_meridian
  choose q hq he using he
  set p : Fin S.numPoints → Fin (S.disjointUnion T).numPoints := fun i ↦ Fin.castAdd T.numPoints i
  have hp : ∀ i, ((S.disjointUnion T).point (p i)).proj = Sum.inl (S.point i).proj := fun i ↦ by
    show (S.sumPoint T (finSumFinEquiv (Sum.inl i))).proj = _
    rw [S.sumPoint_proj, Equiv.symm_apply_apply]
    rfl
  have hgraph : ∀ i, M.param ((S.disjointUnion T).point (p i)).proj ∈ M.triple.graph.image :=
    fun i ↦ (M.isSplit.image_inter.superset (mem_image_of_mem _ ⟨p i, rfl⟩)).1
  have hsmall : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ φ : E3 → E3,
      M.triple.IsTwistDisc M.level M.param (Sum.inl ∘ discBand (c i) ρ)
        (M.glue ∘ toSphereThree ∘ φ) (1 / 2) ∧
      M.graph.IsTurnAxis φ (ev i) ∧ Disjoint M.link.toLink.image (range φ) ∧
      ∀ l w, (γ₁ l w : M.triple.manifold.carrier) ∉ range (M.glue ∘ toSphereThree ∘ φ) := by
    intro i
    obtain ⟨U, hU, hφ⟩ := M.exists_pointTurnAxis (hq i) (he i) (hev i)
    set K : Set M.triple.manifold.carrier :=
      ⋃ l, range fun w ↦ (γ₁ l w : M.triple.manifold.carrier)
    have hK : IsClosed K := isClosed_iUnion_of_finite fun l ↦
      (isCompact_range (continuous_subtype_val.comp (γ₁ l).continuous)).isClosed
    have hU' : U ∩ Kᶜ ∈ 𝓝 (M.param ((S.disjointUnion T).point (p i)).proj) := by
      refine inter_mem (by rw [hp]; exact hU) (hK.isOpen_compl.mem_nhds fun h ↦ ?_)
      obtain ⟨l, w, hw⟩ := mem_iUnion.1 h
      exact (γ₁ l w).2 ((congrArg (· ∈ M.triple.graph.image) hw).mpr (hgraph i))
    obtain ⟨hcs, hcb, hcp⟩ := disc_inl (T := T) (hc i) (hco i)
    obtain ⟨δ, hδ, hdisc⟩ := M.isSplit.exists_pointTwistDisc (p i) hcs
      (Sum.inl_injective.comp (hcinj i)) hcb hcp
      (by rw [hp]; exact congrArg Sum.inl (hc0 i)) hU'
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    obtain ⟨φ, hφU, hd, hax, -⟩ := hdisc ρ hρ
    obtain ⟨φ', hφφ', hoff, hturn⟩ := hφ φ (hφU.trans inter_subset_left) hd.isLocalDiffeomorphAt
      hd.injective hd.isOrientationPreserving hax
    refine ⟨φ', hφφ'.symm ▸ hd, hturn, hoff, fun l w h ↦ ?_⟩
    exact (hφU (hφφ' ▸ h)).2 (mem_iUnion.2 ⟨l, w, rfl⟩)
  filter_upwards [eventually_all.2 hsmall] with ρ hρ
  choose φ hd hax hoff hK using hρ
  refine ⟨φ, hd, hax, hoff, fun l ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmer l
  refine ⟨γ l, γ₁ l, h1, h2, h3, fun w hw ↦ ?_, h5, h6⟩
  obtain ⟨hle, hout⟩ := h4 w hw
  rw [mem_union, not_or] at hout
  exact ⟨hle, hout.1, hout.2, fun i ↦ hK i l w⟩

/-- A twist along a band of the first surface fixes a point off its compact part. -/
private lemma twist_inl_fixed {e : ℝ × ℝ → S.surface.carrier} (he : IsAnnularBand (𝓡 2) e) (k : ℤ)
    {x : S.surface.carrier} (hx : x ∉ e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :
    Band.twist e k x = x := by
  by_cases h : x ∈ range e
  · obtain ⟨q, rfl⟩ := h
    exact Band.twist_apply_of_notMem_Icc he k fun hq ↦ hx ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
  · exact Band.twist_of_notMem h k

section Pairing

variable {P : StatePairing r} (hP : IsStatePairing P)
  (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
    ∃! x, X.IsExtendedCGPInvariant x)
  (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
    Y.IsExtendedCGPInvariant x)
  (hr : ¬ 4 ∣ r)

include hP hE hI hr in
/-- **Two models tell a bounding pair map with turns from a scalar.** For all small radii, a
positive power of the map followed by any full turns in discs round the points acts on two pairs
of a test and a state of the models by different factors. -/
theorem IsStatePairing.eventually_exists_turnPairs [ConnectedSpace S.surface.carrier]
    (hω : S.IsIrrational) {h : ℕ} {a b : ℝ × ℝ → S.surface.carrier}
    (hab : IsBoundingPair S.surface.orientation (range fun i ↦ (S.point i).proj) h a b)
    {x₀ x₁ : (S.disjointUnion T).Punctured}
    (hx₀ : x₀.1 ∉ Sum.inl '' (a '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
      b '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))))
    (hx₁ : x₁.1 ∉ Sum.inl '' (a '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
      b '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))))
    {θ₁ θ₂ θ₁' θ₂' : ℂ}
    (hθ : ∀ n : ℕ, n ≠ 0 → (θ₁ / θ₂ / (θ₁' / θ₂')) ^ n ≠ 1)
    {phase : ℂ → ℂ} (hphase : ∀ α : ℂ, (∀ k : ℤ, α ≠ k) → phase α ≠ 0)
    (M : TwistModel (S.disjointUnion T) (Sum.inl ∘ a) (Sum.inl ∘ b) x₀ x₁ θ₁ θ₂ phase)
    (M' : TwistModel (S.disjointUnion T) (Sum.inl ∘ a) (Sum.inl ∘ b) x₀ x₁ θ₁' θ₂' phase)
    {ev : Fin S.numPoints → ℂ} (hev : ∀ i, ev i ≠ 0)
    (he : ∀ i, ∃ q, M.glue (toSphereThree q) = M.param (Sum.inl (S.point i).proj) ∧
      M.graph.HasEigenPoint q (S.colour i, !S.sign i) (ev i))
    (he' : ∀ i, ∃ q, M'.glue (toSphereThree q) = M'.param (Sum.inl (S.point i).proj) ∧
      M'.graph.HasEigenPoint q (S.colour i, !S.sign i) (ev i))
    {c : Fin S.numPoints → ℂ → S.surface.carrier}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c i)) (hcinj : ∀ i, Injective (c i))
    (hcd : ∀ i z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c i) z))
    (hco : ∀ i, IsOrientationPreserving Manifold.planeOrientation S.surface.orientation (c i))
    (hc0 : ∀ i, c i 0 = (S.point i).proj) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ (k : Fin S.numPoints → ℤ)
      (L : DecoratedSurface.Relabelling S S),
      (∀ x, L.toDiffeomorph x = composeMaps (fun i ↦ Band.twist (discBand (c i) ρ) (k i))
        (Band.twist a n (Band.twist b (-n) x))) →
      ∃ (W W' : DecoratedCobordism (DecoratedSurface.empty r) (S.disjointUnion T))
        (V V' : DecoratedCobordism (S.disjointUnion T) (DecoratedSurface.empty r)) (q q' : ℂ),
        P _ V W ≠ 0 ∧ P _ V' W' ≠ 0 ∧ P _ V (W.relabel (L.sumRight T)) = q * P _ V W ∧
          P _ V' (W'.relabel (L.sumRight T)) = q' * P _ V' W' ∧ q ≠ q' := by
  have hsmall : ∀ x : (S.disjointUnion T).Punctured, ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ y, x.1 = Sum.inl y → y ∉ discBand (c i) ρ '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    intro x i
    rcases x with ⟨y | y, hy⟩
    swap
    · exact .of_forall fun ρ y' h ↦ (Sum.inr_ne_inl h).elim
    by_cases hy' : y ∈ range (c i)
    · obtain ⟨z, rfl⟩ := hy'
      have hz : 0 < ‖z‖ := norm_pos_iff.2 fun h0 ↦
        hy ((S.mem_range_sumPoint T (x := Sum.inl (c i z))).2 ⟨i, by rw [h0, hc0]⟩)
      filter_upwards [Ioo_mem_nhdsGT (div_pos hz (Real.exp_pos 1))] with ρ hρ y' hy'' hmem
      obtain rfl := Sum.inl_injective hy''
      obtain ⟨⟨u, s⟩, ⟨-, hs⟩, e⟩ := hmem
      have h1 := congrArg norm (hcinj i e)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos hρ.1 (Real.exp_pos _))] at h1
      have h2 := (lt_div_iff₀ (Real.exp_pos 1)).1 hρ.2
      have h3 : ρ * Real.exp (-(2 * s)) ≤ ρ * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hs.1])) hρ.1.le
      linarith
    · refine .of_forall fun ρ y' h' hmem ↦ hy' ?_
      obtain rfl := Sum.inl_injective h'
      obtain ⟨q, -, rfl⟩ := hmem
      exact ⟨_, rfl⟩
  filter_upwards [M.eventually_exists_pointTurns hev he hc hcinj hco hc0,
    M'.eventually_exists_pointTurns hev he' hc hcinj hco hc0,
    eventually_all.2 (hsmall x₀), eventually_all.2 (hsmall x₁),
    eventually_mem_nhdsWithin] with ρ hM hM' hρ₀ hρ₁ hρ n hn k L hL
  have : Nonempty (S.disjointUnion T).surface.carrier :=
    ⟨(Sum.inl (Classical.arbitrary S.surface.carrier) : S.surface.carrier ⊕ T.surface.carrier)⟩
  -- all the bands, and the relabelling of the union as their twists
  set d : Fin (S.numPoints + 2) → ℝ × ℝ → S.surface.carrier :=
    Fin.cons b (Fin.cons a fun i ↦ discBand (c i) ρ)
  set kk : Fin (S.numPoints + 2) → ℤ := Fin.cons (-(n : ℤ)) (Fin.cons (n : ℤ) k)
  have hd : ∀ j, IsAnnularBand (𝓡 2) (d j) := by
    refine Fin.cases hab.isBand_right (Fin.cases hab.isBand_left fun i ↦ ?_)
    exact isAnnularBand_discBand (hc i) (hcinj i) (hcd i) hρ
  have hdx : ∀ x, L.toDiffeomorph x = composeMaps (fun j ↦ Band.twist (d j) (kk j)) x := fun x ↦ by
    rw [hL]
    rfl
  set K := L.sumRight T
  have hK : ⇑K.toDiffeomorph =
      composeMaps fun j ↦ Band.twist
        (Sum.inl ∘ d j : ℝ × ℝ → (S.disjointUnion T).surface.carrier) (kk j) := by
    funext y
    rcases y with x | x
    · show Sum.inl (L.toDiffeomorph x) = _
      rw [hdx]
      refine ((composeMaps_semiconj (U := univ) (ψ := (Sum.inl : S.surface.carrier →
        S.surface.carrier ⊕ T.surface.carrier)) (fun _ ↦ mapsTo_univ _ _) (fun j z _ ↦ ?_)
        x trivial).2).symm
      refine Band.twist_inl (kk j) z ((hd j).factorsThrough fun u s m ↦ ?_)
      show _ = _
      simp only [comp_apply, Band.shear]
      rw [add_right_comm]
      exact (hd j).apply_add_int _ _ _
    · exact (composeMaps_eq_self fun j ↦ Band.twist_of_notMem
        (fun ⟨_, e⟩ ↦ Sum.inl_ne_inr e) _).symm
  have hfix : ∀ {x : (S.disjointUnion T).Punctured},
      x.1 ∉ Sum.inl '' (a '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
        b '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) →
      (∀ i y, x.1 = Sum.inl y → y ∉ discBand (c i) ρ '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) →
        K.punctured x = x := fun {x} hx hxc ↦ by
    refine Subtype.ext ((K.toDiffeomorph.symm.injective.eq_iff'
      (K.toDiffeomorph.symm_apply_apply _)).2 ?_)
    obtain ⟨y | y, hy⟩ := x
    · refine (congrArg Sum.inl ((hdx y).trans (composeMaps_eq_self ?_))).symm
      exact Fin.cases (twist_inl_fixed hab.isBand_right _ fun h ↦ hx ⟨y, .inr h, rfl⟩)
        (Fin.cases (twist_inl_fixed hab.isBand_left _ fun h ↦ hx ⟨y, .inl h, rfl⟩)
          fun i ↦ twist_inl_fixed (hd i.succ.succ) _ (hxc i y rfl))
    · rfl
  have hinr : ∀ y, K.toDiffeomorph.symm (Sum.inr y) = Sum.inr y := fun y ↦ rfl
  have hinl : ∀ x, ∃ x', K.toDiffeomorph.symm (Sum.inl x) = Sum.inl x' := fun x ↦ ⟨_, rfl⟩
  obtain ⟨b₀, h₀, δ₀, z₀, hz₀⟩ :=
    DecoratedSurface.exists_pathValue_shift K hinl hinr (hfix hx₀ hρ₀)
  obtain ⟨b₁, h₁, δ₁, z₁, hz₁⟩ :=
    DecoratedSurface.exists_pathValue_shift K hinl hinr (hfix hx₁ hρ₁)
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective
    (QuotientAddGroup.mk (1 / 2 : ℂ) + RelativeCohomologyOne.toHomologyHom S.omega (z₁ - z₀) :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hα' : ∀ k : ℤ, (QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      QuotientAddGroup.mk (k : ℂ) := fun k ↦ hα ▸ hω.half_add_ne _ k
  rw [map_sub, ← hz₀, ← hz₁] at hα
  -- each model
  have key : ∀ {θa θb : ℂ}
      (N : TwistModel (S.disjointUnion T) (Sum.inl ∘ a) (Sum.inl ∘ b) x₀ x₁ θa θb phase),
      (∃ φ : Fin S.numPoints → E3 → E3,
        (∀ i, N.triple.IsTwistDisc N.level N.param (Sum.inl ∘ discBand (c i) ρ)
          (N.glue ∘ toSphereThree ∘ φ i) (1 / 2)) ∧
        (∀ i, N.graph.IsTurnAxis (φ i) (ev i)) ∧
        (∀ i, Disjoint N.link.toLink.image (range (φ i))) ∧
        ∀ l, ∃ (γ : C(Circle, ↥(N.link.toLink.image ∪ N.graph.1.image)ᶜ))
          (γ₁ : C(Circle, ↥N.triple.graph.imageᶜ)),
          IsMeridianLoop (standardOrientation 3) (N.link.toLink.image ∪ N.graph.1.image)
              (N.link.curve l) univ γ ∧
            (∀ w, (γ₁ w : N.triple.manifold.carrier) = N.glue (toSphereThree (γ w))) ∧
            (∀ w : Circle, 0 ≤ (w : ℂ).im → 0 ≤ N.level (γ₁ w)) ∧
            (∀ w : Circle, (w : ℂ).im ≤ 0 → N.level (γ₁ w) ≤ 0 ∧
              (γ₁ w : N.triple.manifold.carrier) ∉
                N.glue ∘ toSphereThree ∘ N.chartA '' twistCylinder ∧
              (γ₁ w : N.triple.manifold.carrier) ∉
                N.glue ∘ toSphereThree ∘ N.chartB '' twistCylinder ∧
              ∀ i, (γ₁ w : N.triple.manifold.carrier) ∉ range (N.glue ∘ toSphereThree ∘ φ i)) ∧
            (γ₁ 1 : N.triple.manifold.carrier) = N.param x₀ ∧
            (γ₁ (Circle.exp Real.pi) : N.triple.manifold.carrier) = N.param x₁) →
      ∃ (W : DecoratedCobordism (DecoratedSurface.empty r) (S.disjointUnion T))
        (V : DecoratedCobordism (S.disjointUnion T) (DecoratedSurface.empty r)),
        P _ V W ≠ 0 ∧ P _ V (W.relabel K) = θa ^ (n : ℤ) * θb ^ (-(n : ℤ)) *
          ((∏ i, ev i ^ k i) * (phase α / phase (1 / 2))) * P _ V W := by
    rintro θa θb N ⟨φ, hdisc, hax, hoff, hmer⟩
    obtain ⟨W, V, hne, heq⟩ := hP.exists_eq_mul_of_turns hE hI hr N hphase
      (d := fun j ↦ Sum.inl ∘ d j) (φ := Fin.cons N.chartB (Fin.cons N.chartA φ))
      (ρ := Fin.cons N.radiusB (Fin.cons N.radiusA fun _ ↦ 1 / 2))
      (c := Fin.cons θb (Fin.cons θa ev))
      (Fin.cases N.isTwistDiscB (Fin.cases N.isTwistDiscA hdisc))
      (Fin.cases (.inl N.isTwistAxisB) (Fin.cases (.inl N.isTwistAxisA) hax))
      (Fin.cases N.disjointB (Fin.cases N.disjointA hoff))
      (fun l ↦ by
        obtain ⟨γ, γ₁, g1, g2, g3, g4, g5, g6⟩ := hmer l
        refine ⟨γ, γ₁, g1, g2, g3, fun w hw ↦ ⟨(g4 w hw).1, ?_⟩, g5, g6⟩
        exact Fin.cases (g4 w hw).2.2.1 (Fin.cases (g4 w hw).2.1 fun i hi ↦
          (g4 w hw).2.2.2 i (image_subset_range _ _ hi)))
      kk K hK h₀ h₁ δ₀ δ₁ (hfix hx₀ hρ₀) (hfix hx₁ hρ₁) hα hα'
    refine ⟨W, V, hne, heq.trans (congrArg (· * P _ V W) ?_)⟩
    simp only [kk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  obtain ⟨W, V, hne, heq⟩ := key M hM
  obtain ⟨W', V', hne', heq'⟩ := key M' hM'
  refine ⟨W, W', V, V', _, _, hne, hne', heq, heq', ?_⟩
  exact zpow_mul_zpow_neg_mul_ne M'.isTwistAxisA.ne_zero M'.isTwistAxisB.ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (hev i))
      (div_ne_zero (hphase _ fun k e ↦ hα' k (by rw [e])) (hphase _ one_half_ne_int)))
    (hθ n (by omega))

end Pairing

end Canon

end
