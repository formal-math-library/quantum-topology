/-
Links in a domain of space and in its exterior, and the invariant of the glued manifold.
-/
import Canon.Bridge.Proofs.BHMV.EmbeddedDomain

/-!
# Links in a domain of space

The filling and the cofilling of a domain of space with a link in each glue to the sphere with the
union of the links.  A link of the part of a standard handlebody below its collar is seen in the
standard domain.

## Main results

* `Canon.EmbeddedDomain.theta_comp_filling`: the invariant of a domain with a link and its
  exterior with a link;
* `Canon.EmbeddedDomain.lowerLink`: the link in the standard domain.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

namespace EmbeddedDomain

open StandardPair

variable {p : ℕ} {a : ℂˣ}
  {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- A domain of space with a link and its exterior with a link have, glued, the value of the
functional of the sphere on the union of the links. -/
theorem theta_comp_filling (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {Φ : SkeinModule orientedSphereThree.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : ∀ (K : FramedLink (𝓡 3) orientedSphereThree.carrier) v,
      orientedSphereThree.IsPairValue p a K v →
        v = Φ (SkeinModule.mk orientedSphereThree.orientation ℂ a K))
    {S : ExtendedSurface} (D : Manifold.CollaredDomain 2 S.surface.carrier)
    (hD : IsOrientationPreserving (S.surface.orientation.prod ManifoldOrientation.real)
      (standardOrientation 3) D.collarMap)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.carrier)
    (h0' : (0 : EuclideanSpace ℝ (Fin 3)) ∉ range D.collarMap) (w w' : ℤ)
    (L : FramedLink (collarModel 2) (D.filling hD h0 h0').carrier) (hL)
    (K : FramedLink (collarModel 2) (D.cofilling hD).carrier) (hK)
    (X : FramedLink (𝓡 3) orientedSphereThree.carrier)
    (hX : tangentMap (collarModel 2) (𝓡 3)
        (Tie.farPoint ∘ (D.outside h0 h0').val : (D.filling hD h0 h0').carrier → SphereThree) ''
          L.support ∪
      tangentMap (collarModel 2) (𝓡 3)
        (toSphereThree ∘ D.val : (D.cofilling hD).carrier → SphereThree) '' K.support =
        X.support) :
    θ ((((⟨D.filling hD h0 h0', w⟩ :
        WeightedBordism ExtendedSurface.empty S)).withLink L hL).comp
      (((⟨D.cofilling hD, w'⟩ : WeightedBordism S ExtendedSurface.empty)).withLink K hK)) =
      LinkDiagram.bhmvKappa p a ^
          (((⟨D.filling hD h0 h0', w⟩ : WeightedBordism ExtendedSurface.empty S)).comp
            ((⟨D.cofilling hD, w'⟩ : WeightedBordism S ExtendedSurface.empty))).weight *
        Φ (SkeinModule.mk orientedSphereThree.orientation ℂ a X) := by
  have : ConnectedSpace orientedSphereThree.carrier := Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one)
  obtain ⟨Ψ, hΨ, hΨo⟩ := D.exists_diffeomorph_sphere hD h0 h0'
  set W := (((⟨D.filling hD h0 h0', w⟩ :
        WeightedBordism ExtendedSurface.empty S)).withLink L hL).comp
      (((⟨D.cofilling hD, w'⟩ : WeightedBordism S ExtendedSurface.empty)).withLink K hK)
  let Ψ' : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ orientedSphereThree.carrier := Ψ
  refine LinkedBordism.thetaValue_eq_apply_of_diffeomorph hθ hΦ W Ψ' hΨo X ?_
  refine (LinkedBordism.image_support_comp _ _ (g := Ψ')
    fun x _ => Ψ'.mdifferentiable (by simp) x).trans ?_
  rw [← hX]
  congr 1
  · congr 1
    exact congrArg _ (funext fun z => congrFun hΨ _)
  · congr 1
    exact congrArg _ (funext fun z => congrFun hΨ _)

variable {g : ℕ} {S : ExtendedSurface}
  {c : S.surface.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.surface.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)

/-- The handlebody below height one half, without its boundary. -/
def lowerInterior : TopologicalSpace.Opens (standardHandlebodyUnion [g]) :=
  ⟨(c '' (univ ×ˢ Ici (height 0)))ᶜ, (hc.isClosed_image_Ici _).isOpen_compl⟩

variable (p₀ : standardHandlebodyUnion [g])

/-- The interior of the handlebody below height one half, inside the moved domain. -/
def lowerIncl (v : lowerInterior hc) : (reverseDomain (p₀ := p₀) hc).Space :=
  ⟨((v : standardHandlebodyUnion [g]) : EuclideanSpace ℝ (Fin 3)) - p₀, v,
    fun h => v.2 (image_mono (prod_mono Subset.rfl Ioi_subset_Ici_self) h), rfl⟩

/-- The inclusion of the interior followed by the map to the handlebodies is the inclusion. -/
theorem nearMap_lowerIncl : nearMap hc ∘ lowerIncl hc p₀ = Subtype.val :=
  funext fun _ => Subtype.ext (sub_add_cancel _ _)

/-- The inclusion of the interior in the domain is smooth. -/
theorem contMDiff_lowerIncl : ContMDiff (𝓡 3) (collarModel 2) ∞ (lowerIncl hc p₀) := fun v =>
  (reverseDomain (p₀ := p₀) hc).contMDiffWithinAt_of_val
    ((((contDiff_id.sub contDiff_const).contMDiff).comp
      (contMDiff_subtype_val.comp contMDiff_subtype_val)) v).contMDiffWithinAt

/-- The inclusion of the interior in the domain is injective. -/
theorem injective_lowerIncl : Injective (lowerIncl hc p₀) := fun _ _ h =>
  Subtype.ext (Subtype.ext (sub_left_injective
    (congrArg (reverseDomain (p₀ := p₀) hc).val h)))

/-- The inclusion of the interior in the domain preserves orientation. -/
theorem isOrientationPreserving_lowerIncl :
    IsOrientationPreserving ((standardHandlebodyOrientation [g]).restrict (lowerInterior hc))
      (reverseDomain (p₀ := p₀) hc).orientation (lowerIncl hc p₀) := fun v => by
  have h : PreservesOrientationAt ((standardHandlebodyOrientation [g]).restrict (lowerInterior hc))
      (standardHandlebodyOrientation [g]) (nearMap hc ∘ lowerIncl hc p₀) v := by
    rw [nearMap_lowerIncl]
    exact ManifoldOrientation.isOrientationPreserving_restrict _ _ v
  exact PreservesOrientationAt.of_comp_left (g := nearMap hc)
    (isOrientationPreserving_nearMap hc _) h
    ((contMDiff_nearMap hc).mdifferentiableAt (by simp))
    ((contMDiff_lowerIncl hc p₀).mdifferentiableAt (by simp))

/-- The interior lies off the boundary of the domain. -/
theorem lowerIncl_mem_interior (v : lowerInterior hc) :
    lowerIncl hc p₀ v ∈ (collarModel 2).interior (reverseDomain (p₀ := p₀) hc).Space := by
  rw [ModelWithCorners.interior, mem_ofPred_eq,
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have h' : lowerIncl hc p₀ v ∈ (collarModel 2).boundary _ := h
  rw [(reverseDomain (p₀ := p₀) hc).boundary_eq,
    ← (reverseDomain (p₀ := p₀) hc).val_mem_image_zero_iff] at h'
  obtain ⟨⟨x, s⟩, hs, hx⟩ := h'
  obtain rfl : s = 0 := hs
  exact v.2 ⟨(x, height 0), ⟨mem_univ _, self_mem_Ici⟩, Subtype.ext (sub_left_injective hx)⟩

/-- A link of the interior, in the handlebody side of the standard pair. -/
def lowerLink (M : FramedLink (𝓡 3) (lowerInterior hc)) :
    FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier :=
  M.map (contMDiff_lowerIncl hc p₀) (injective_lowerIncl hc p₀)
    (isOrientationPreserving_lowerIncl hc p₀).injective_mfderiv

/-- A link of the interior avoids the boundary of the handlebody side. -/
theorem lowerLink_mem_interior (M : FramedLink (𝓡 3) (lowerInterior hc)) (i t) :
    ((lowerLink hc p₀ M).band i t).proj ∈
      (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier :=
  lowerIncl_mem_interior hc p₀ _

end EmbeddedDomain

end Canon

end
