/-
Extensions by the identity of maps of a surface in the splitting surface.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FiniteTypeFoundations.Regluing.TwoSided
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Surface.MappingClassGroup

/-!
# Extensions by the identity

A self-homeomorphism of a compact surface which fixes the boundary extends by the identity over
the Heegaard surface in which the surface is embedded; the extension is unique, respects
composition, and depends continuously on a continuous family.

## Main definitions

* `surfaceExtend he' f`: the extension;
* `extendHomeomorph`: the extension as a homeomorphism.

## Main results

* `eq_surfaceExtend`, `surfaceExtend_comp`, `continuous_surfaceExtend`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} {H₁ H₂ : Set M} {S : Type*} {e : S → M} (he' : range e ⊆ H₁ ∩ H₂)

/-- The surface mapped into the splitting surface. -/
def surfaceMap (x : S) : ↥(H₁ ∩ H₂) := ⟨e x, he' (mem_range_self x)⟩

/-- The extension by the identity of a self-map of the surface. -/
def surfaceExtend (f : S → S) : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂) :=
  extend (surfaceMap he') (surfaceMap he' ∘ f) id

/-- On the surface the extension is the map. -/
theorem surfaceExtend_apply (he : Injective e) (f : S → S) (x : S) :
    surfaceExtend he' f (surfaceMap he' x) = surfaceMap he' (f x) :=
  Injective.extend_apply (fun _ _ h => he (congrArg Subtype.val h)) _ _ x

/-- Off the surface the extension is the identity. -/
theorem surfaceExtend_of_notMem (f : S → S) {y : ↥(H₁ ∩ H₂)} (hy : (y : M) ∉ range e) :
    surfaceExtend he' f y = y :=
  extend_apply' _ _ _ fun ⟨x, hx⟩ => hy ⟨x, congrArg Subtype.val hx⟩

include he' in
/-- A map which is `f` on the surface and the identity off it is the extension of `f`. -/
theorem eq_surfaceExtend (he : Injective e) {f : S → S} {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}
    (h : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e (f x))
    (h' : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y) : ψ = surfaceExtend he' f := by
  funext y
  by_cases hy : (y : M) ∈ range e
  · obtain ⟨x, hx⟩ := hy
    obtain rfl : surfaceMap he' x = y := Subtype.ext hx
    rw [surfaceExtend_apply he' he]
    exact Subtype.ext (h _ x rfl)
  · rw [h' y hy, surfaceExtend_of_notMem he' f hy]

/-- The extension of the identity is the identity. -/
theorem surfaceExtend_id (he : Injective e) : surfaceExtend he' id = id :=
  (eq_surfaceExtend he' he (fun _ _ h => h) fun _ _ => rfl).symm

/-- Extensions compose. -/
theorem surfaceExtend_comp (he : Injective e) (f f' : S → S) :
    surfaceExtend he' (f ∘ f') = surfaceExtend he' f ∘ surfaceExtend he' f' := by
  refine (eq_surfaceExtend he' he (fun y x h => ?_) fun y hy => ?_).symm
  · obtain rfl : surfaceMap he' x = y := Subtype.ext h.symm
    simp only [comp_apply, surfaceExtend_apply he' he]
    rfl
  · rw [comp_apply, surfaceExtend_of_notMem he' f' hy, surfaceExtend_of_notMem he' f hy]

variable [TopologicalSpace M] [T2Space M] [TopologicalSpace S]

/-- An embedded compact surface is closed in the splitting surface. -/
theorem isClosedEmbedding_surfaceMap [CompactSpace S] (he : IsEmbedding e) :
    IsClosedEmbedding (surfaceMap he') :=
  (he.continuous.subtype_mk _).isClosedEmbedding fun _ _ h =>
    he.injective (congrArg Subtype.val h)

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- The inside of an embedded surface is open in the surface of a Heegaard splitting. -/
theorem isOpen_image_interior (hH : Manifold3.IsHeegaardSplitting g H₁ H₂) (he : IsEmbedding e) :
    IsOpen (surfaceMap he' '' (𝓡∂ 2).interior S) := by
  have hio : IsOpen ((𝓡∂ 2).interior S) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have hop : IsOpenMap (((𝓡∂ 2).interior S).domRestrict (surfaceMap he')) :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) (ι := id) rfl continuous_id injective_id
      (fun x => (Surface.isPlanarAt_subtype_iff hio).1 ((Surface.isPlanarAt_iff_isInteriorPoint
        (𝓡∂ 2) finrank_euclideanSpace_fin).2 x.2))
      (exists_surface_chart hH) ((he.continuous.subtype_mk _).comp continuous_subtype_val)
      (fun x y h => Subtype.ext (he.injective (congrArg Subtype.val h)))
  have := hop.isOpen_range
  rwa [Set.range_domRestrict] at this

/-- A continuous family of maps fixing the boundary extends to a continuous family. -/
theorem continuous_surfaceExtend [CompactSpace S] {T : Type*} [TopologicalSpace T]
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂) (he : IsEmbedding e) {F : T → S → S}
    (hF : Continuous fun p : T × S => F p.1 p.2)
    (hfix : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, F t x = x) :
    Continuous fun p : T × ↥(H₁ ∩ H₂) => surfaceExtend he' (F p.1) p.2 := by
  have hcl := isClosedEmbedding_surfaceMap he' he
  let J : T × S → T × ↥(H₁ ∩ H₂) := Prod.map id (surfaceMap he')
  have hJ : IsClosedEmbedding J := IsClosedEmbedding.id.prodMap hcl
  let A : Set (T × ↥(H₁ ∩ H₂)) := univ ×ˢ (surfaceMap he' '' (𝓡∂ 2).interior S)ᶜ
  have hA : IsClosed A := isClosed_univ.prod (isOpen_image_interior he' hH he).isClosed_compl
  rw [← continuousOn_univ, show (univ : Set (T × ↥(H₁ ∩ H₂))) = range J ∪ A from
    (eq_univ_of_forall fun p => ?_).symm]
  · refine ContinuousOn.union_of_isClosed ?_ ?_ hJ.isClosed_range hA
    · rw [← image_univ, hJ.isEmbedding.isInducing.continuousOn_image_iff]
      refine ((hcl.continuous.comp hF).continuousOn).congr fun p _ => ?_
      exact surfaceExtend_apply he' he.injective _ _
    · refine continuousOn_snd.congr fun p hp => ?_
      by_cases hy : (p.2 : M) ∈ range e
      · obtain ⟨x, hx⟩ := hy
        have hp2 : surfaceMap he' x = p.2 := Subtype.ext hx
        have hxb : x ∈ (𝓡∂ 2).boundary S :=
          (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).2 fun hi =>
            hp.2 ⟨x, hi, hp2⟩
        show surfaceExtend he' (F p.1) p.2 = p.2
        rw [← hp2, surfaceExtend_apply he' he.injective, hfix _ x hxb]
      · exact surfaceExtend_of_notMem he' _ hy
  · by_cases hp : p.2 ∈ surfaceMap he' '' (𝓡∂ 2).interior S
    · obtain ⟨x, -, hx⟩ := hp
      exact Or.inl ⟨(p.1, x), Prod.ext rfl hx⟩
    · exact Or.inr ⟨mem_univ _, hp⟩

/-- The extension of a homeomorphism which fixes the boundary. -/
def extendHomeomorph [CompactSpace S] (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (he : IsEmbedding e) (f : S ≃ₜ S) (hf : ∀ x ∈ (𝓡∂ 2).boundary S, f x = x) :
    ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂) where
  toFun := surfaceExtend he' f
  invFun := surfaceExtend he' f.symm
  left_inv y := by
    rw [← comp_apply (f := surfaceExtend he' f.symm) (g := surfaceExtend he' f),
      ← surfaceExtend_comp he' he.injective, f.symm_comp_self, surfaceExtend_id he' he.injective]
    rfl
  right_inv y := by
    rw [← comp_apply (f := surfaceExtend he' f) (g := surfaceExtend he' f.symm),
      ← surfaceExtend_comp he' he.injective, f.self_comp_symm, surfaceExtend_id he' he.injective]
    rfl
  continuous_toFun := (continuous_surfaceExtend he' hH he (F := fun _ : Unit => ⇑f)
    (f.continuous.comp continuous_snd) fun _ => hf).comp (Continuous.prodMk_right ())
  continuous_invFun := (continuous_surfaceExtend he' hH he (F := fun _ : Unit => ⇑f.symm)
    (f.symm.continuous.comp continuous_snd)
    fun _ x hx => f.symm_apply_eq.2 (hf x hx).symm).comp (Continuous.prodMk_right ())

end FiniteTypeFoundations.Regluing
