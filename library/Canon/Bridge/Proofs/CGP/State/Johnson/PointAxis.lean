import Canon.Bridge.Proofs.CGP.State.Johnson.EigenModels
import Canon.Bridge.Proofs.CGP.State.Johnson.TurnAxis
import Canon.Other.Proofs.Lemmas.Manifold.Graph.StrandChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.Glue
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# Turn axes at the points of a twist model

A small copy of space at a point of the level of a twist model that meets the graph in its axis
alone is read in space as an axis round which the graph turns by the eigenvalue at the point.

## Main results

* `Canon.TwistModel.exists_pointTurnAxis`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- Near the point a positive copy of space that meets the graph in its axis is carried from a
copy of space off the knot, and that copy is a turn axis with the eigenvalue at the point. -/
theorem TwistModel.exists_pointTurnAxis {S : DecoratedSurface r}
    {a b : ℝ × ℝ → S.surface.carrier} {x₀ x₁ : S.Punctured} {θa θb : ℂ} {phase : ℂ → ℂ}
    (M : TwistModel S a b x₀ x₁ θa θb phase) {y : S.surface.carrier} {q : E3}
    {s : TangleEnd (UnrolledWeightModule r)} {ev : ℂ}
    (hq : M.glue (toSphereThree q) = M.param y) (he : M.graph.HasEigenPoint q s ev) (hev : ev ≠ 0) :
    ∃ U ∈ 𝓝 (M.param y), ∀ φ : E3 → M.triple.manifold.carrier, range φ ⊆ U →
      (∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ p) → Injective φ →
      IsOrientationPreserving (standardOrientation 3) M.triple.manifold.orientation φ →
      (∀ p, φ p ∈ M.triple.graph.image ↔ p 0 = 0 ∧ p 1 = 0) →
      ∃ φ' : E3 → E3, M.glue ∘ toSphereThree ∘ φ' = φ ∧
        Disjoint M.link.toLink.image (range φ') ∧ M.graph.IsTurnAxis φ' ev := by
  have g := M.isSurgeryGluing
  set L := M.link.toLink
  set T := M.graph.1
  set F := M.glue ∘ toSphereThree
  obtain ⟨c, n, e, b, hend, -, heig, t, ht, htq⟩ := he
  set C := T.image \ T.curve (.inr e) '' Ioo (0 : ℝ) 1
  have hC : IsClosed C := T.isClosed_image_diff (fun u hu => by
    show u ∈ interior (Icc (0 : ℝ) 1)
    rwa [interior_Icc]) (by norm_num)
  set W := (L.image ∪ C)ᶜ
  have hW : IsOpen W := (L.isCompact_image.isClosed.union hC).isOpen_compl
  have hWL : W ⊆ L.imageᶜ := compl_subset_compl.2 subset_union_left
  have hqm : q ∈ T.image := .inl (mem_iUnion.2 ⟨.inr e, t, Ioo_subset_Icc_self ht, htq⟩)
  have hqW : q ∈ W := by
    rintro (h | h)
    · exact disjoint_left.1 M.isReadBy.disjoint h hqm
    · exact h.2 ⟨t, ht, htq⟩
  have hf : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x := fun x hx =>
    g.isLocalDiffeomorphAt_comp_toSphereThree (hWL hx)
  have hinj : InjOn F W := g.injOn_comp_toSphereThree.mono hWL
  obtain ⟨hU, -⟩ := isOpen_image_and_contMDiffAt_invFunOn hW hf hinj
  refine ⟨F '' W, hU.mem_nhds ⟨q, hqW, hq⟩, fun φ hφU hφd hφi hφo hφm => ?_⟩
  set η := invFunOn F W
  have hmem : ∀ p, η (φ p) ∈ W := fun p => invFunOn_mem (hφU ⟨p, rfl⟩)
  have hval : ∀ p, F (η (φ p)) = φ p := fun p => invFunOn_eq (hφU ⟨p, rfl⟩)
  have hη : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ η (φ p) ∧
      PreservesOrientationAt M.triple.manifold.orientation (standardOrientation 3) η (φ p) := by
    intro p
    rw [← hval p]
    obtain ⟨h₁, h₂⟩ := isLocalDiffeomorphAt_invFunOn_of_injOn (o := standardOrientation 3)
      (o' := M.triple.manifold.orientation) hW hf hinj (hmem p)
    exact ⟨h₁, h₂ (preservesOrientationAt_of_isPositiveFrame_single
      (g.exterior_oriented _ (hWL (hmem p))))⟩
  have hψd : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (η ∘ φ) p := fun p =>
    (hφd p).comp (hg := (hη p).1)
  have hψi : Injective (η ∘ φ) := fun p p' h =>
    hφi (by rw [← hval p, ← hval p']; exact congrArg F h)
  have him : F '' T.image = M.triple.graph.image := M.isReadBy.carried.image_eq
  have hmi : ∀ p, (η ∘ φ) p ∈ T.image ↔ p 0 = 0 ∧ p 1 = 0 := by
    intro p
    rw [← hφm p, ← him]
    refine ⟨fun h => ⟨_, h, hval p⟩, fun ⟨x, hx, hxp⟩ => ?_⟩
    have hxe : x = η (φ p) := g.injOn_comp_toSphereThree
      (disjoint_right.1 M.isReadBy.disjoint hx) (hWL (hmem p)) (hxp.trans (hval p).symm)
    exact (congrArg (· ∈ T.image) hxe).mp hx
  have hcore : ∀ z : ℝ, ∃ u ∈ Ioo (0 : ℝ) 1,
      T.curve (.inr e) u = η (φ !₂[0, 0, z]) := by
    intro z
    have h : η (φ !₂[0, 0, z]) ∈ T.image := (hmi _).2 (by simp)
    by_contra hn
    exact hmem !₂[0, 0, z] (.inr ⟨h, hn⟩)
  choose u hu hue using hcore
  have hui : Injective u := fun z z' h => by
    have h' : η (φ !₂[0, 0, z]) = η (φ !₂[0, 0, z']) := by rw [← hue, ← hue, h]
    simpa using congrArg (fun v : E3 => v 2) (hψi h')
  have huc : Continuous u := by
    set γ : Icc (0 : ℝ) 1 → E3 := fun v => T.curve (.inr e) v
    have hγc : Continuous γ := continuousOn_iff_continuous_domRestrict.1
      ((Bundle.contMDiff_proj (IB := 𝓡 3)
        (TangentSpace (𝓡 3) : E3 → Type _)).comp_contMDiffOn (T.smooth_edge e)).continuousOn
    have hγi : Injective γ := fun v v' h => Subtype.ext (congrArg Prod.snd
      (T.injOn_edge (x₁ := (e, v.1)) (x₂ := (e, v'.1)) v.2 v'.2 h))
    have hax : Continuous fun z : ℝ => (!₂[0, 0, z] : E3) :=
      (PiLp.continuous_toLp 2 _).comp (by fun_prop)
    have hψc : Continuous (η ∘ φ) :=
      continuous_iff_continuousAt.2 fun p => (hψd p).contMDiffAt.continuousAt
    refine continuous_subtype_val.comp (?_ : Continuous fun z =>
      (⟨u z, Ioo_subset_Icc_self (hu z)⟩ : Icc (0 : ℝ) 1))
    rw [(hγc.isClosedEmbedding hγi).isInducing.continuous_iff,
      show (γ ∘ fun z => (⟨u z, Ioo_subset_Icc_self (hu z)⟩ : Icc (0 : ℝ) 1)) =
        (η ∘ φ) ∘ fun z : ℝ => (!₂[0, 0, z] : E3) from funext hue]
    exact hψc.comp hax
  refine ⟨η ∘ φ, funext hval, disjoint_right.2 ?_, Or.inr ⟨hψd, hψi, fun p => ?_, hmi, hev, ?_,
    e, u, ⟨b, c, .inr n, hend, heig⟩, huc.strictMono_of_inj hui, huc,
    fun z => ⟨Ioo_subset_Icc_self (hu z), (hue z).symm⟩⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact hWL (hmem p)
  · exact PreservesOrientationAt.comp (hη p).2 (hφo p)
      ((hη p).1.contMDiffAt.mdifferentiableAt (by simp))
      ((hφd p).contMDiffAt.mdifferentiableAt (by simp))
  · obtain ⟨e', V, -, hV, hP, -⟩ := M.isTwistAxisA.exists_strand
    exact ⟨e', hV.symm ▸ hP⟩

end Canon
