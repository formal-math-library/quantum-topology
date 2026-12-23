/-
A manifold with cones on its boundary components, and ideal triangulations.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.Topology.ThreeManifold.FoldedEdge

/-!
# Coning the boundary of a manifold

Attaching a cone to each boundary component of a compact 3-manifold gives the same space as
collapsing each boundary component to a point.  So an ideal triangulation is a gluing of tetrahedra
for the manifold with the cones whose vertices are the cone points.

## Main definitions

* `Checks.ConedBoundary.Coned M`: the manifold with a cone on each boundary component.

## Main results

* `Checks.ConedBoundary.exists_homeomorph_coned`: it is the collapsed manifold.
* `Checks.ConedBoundary.exists_gluing_iff`: ideal triangulations by the coned manifold.
-/

open Set Topology
open scoped Manifold unitInterval

universe u

namespace Checks.ConedBoundary

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The identifications that attach a cone to each boundary component: the bottom of the cylinder
over the boundary is the boundary, and its top over one boundary component is one point. -/
inductive ConeStep : M ⊕ (𝓡∂ 3).boundary M × I → M ⊕ (𝓡∂ 3).boundary M × I → Prop
  | bottom (b : (𝓡∂ 3).boundary M) : ConeStep (.inl b) (.inr (b, 0))
  | top (a b : (𝓡∂ 3).boundary M) (h : (b : M) ∈ connectedComponentIn ((𝓡∂ 3).boundary M) a) :
      ConeStep (.inr (a, 1)) (.inr (b, 1))

/-- The manifold with a cone attached to each boundary component. -/
abbrev Coned : Type u := Quot (ConeStep M)

/-- The tops of the cones. -/
def tops : Set (Coned M) := range fun b => Quot.mk _ (.inr (b, 1))

variable {M}

/-- Two points have one image in the collapsed manifold only if they are equal or lie in one
boundary component. -/
theorem eq_or_mem_of_mk_eq {x y : M} (h : (Quot.mk _ x : BoundaryCollapse M) = Quot.mk _ y) :
    x = y ∨ x ∈ (𝓡∂ 3).boundary M ∧ y ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel _ _ h => exact .inr h
  | refl => exact .inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨hx, hy⟩
    · exact .inl rfl
    · refine .inr ⟨connectedComponentIn_subset _ _ hy, ?_⟩
      rw [← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hx
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨hx, hy⟩
    · exact ih₂
    · rcases ih₂ with rfl | ⟨-, hz⟩
      · exact .inr ⟨hx, hy⟩
      · exact .inr ⟨hx, by rwa [connectedComponentIn_eq hy]⟩

/-- Cylinders over the boundary can be absorbed into the manifold. -/
theorem exists_absorb [CompactSpace M] [T2Space M] {Y : Set M} (hY : Y = (𝓡∂ 3).boundary M) :
    IsClosed Y ∧ ∃ e : TopManifold.underGraph Y (fun _ => -1) ≃ₜ M,
      ∀ z : TopManifold.underGraph Y fun _ => -1, z.1.1 ∈ Y → z.1.2 = -1 → e z = z.1.1 := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  obtain rfl := hY.trans TopManifold.boundary_eq_modelBoundary.symm
  exact ⟨TopManifold.isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x,
    TopManifold.exists_homeomorph_underGraph hM continuous_const fun _ => by norm_num⟩

/-- **Coning and collapsing the boundary components give the same space.** -/
theorem exists_homeomorph_coned [CompactSpace M] [T2Space M] :
    ∃ e : Coned M ≃ₜ BoundaryCollapse M, e '' tops M = BoundaryCollapse.conePoints M := by
  obtain ⟨hcl, e, he⟩ := exists_absorb (M := M) rfl
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1 hcl.isCompact
  let q : M ⊕ (𝓡∂ 3).boundary M × I → TopManifold.underGraph ((𝓡∂ 3).boundary M) fun _ => -1 :=
    Sum.elim (fun x => ⟨(x, 0), .inl rfl⟩)
      fun p => ⟨(p.1, -p.2), .inr ⟨p.1.2, neg_le_neg p.2.2.2, neg_nonpos.2 p.2.2.1⟩⟩
  have hqc : Continuous q := by
    refine continuous_sum_dom.2 ⟨?_, ?_⟩
    · exact (continuous_id.prodMk continuous_const).subtype_mk _
    · exact ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd).neg).subtype_mk _
  have hqs : Function.Surjective q := by
    rintro ⟨⟨x, t⟩, ht | ⟨hx, h₁, h₂⟩⟩
    · exact ⟨.inl x, Subtype.ext (Prod.ext rfl ht.symm)⟩
    · exact ⟨.inr (⟨x, hx⟩, ⟨-t, neg_nonneg.2 h₂, neg_le.1 h₁⟩),
        Subtype.ext (Prod.ext rfl (neg_neg t))⟩
  have hbot (b : (𝓡∂ 3).boundary M) : e (q (.inr (b, 1))) = b := he _ b.2 rfl
  let F : M ⊕ (𝓡∂ 3).boundary M × I → BoundaryCollapse M := fun p => Quot.mk _ (e (q p))
  have hF : IsQuotientMap F := isQuotientMap_quot_mk.comp
    (e.isQuotientMap.comp (hqc.isClosedMap.isQuotientMap hqc hqs))
  have hstep : ∀ a b, ConeStep M a b → F a = F b := by
    rintro _ _ (b | ⟨a, b, h⟩)
    · have : q (.inl b) = q (.inr (b, 0)) := Subtype.ext (Prod.ext rfl neg_zero.symm)
      simp only [F, this]
    · simp only [F, hbot]
      exact Quot.sound ⟨a.2, h⟩
  have hq : ∀ a b, q a = q b → (Quot.mk _ a : Coned M) = Quot.mk _ b := by
    have hmix (x : M) (p : (𝓡∂ 3).boundary M × I) (h : q (.inl x) = q (.inr p)) :
        (Quot.mk _ (.inl x) : Coned M) = Quot.mk _ (.inr p) := by
      obtain ⟨b, t⟩ := p
      obtain ⟨rfl, ht⟩ := Prod.mk_inj.1 (congrArg Subtype.val h)
      obtain rfl : t = 0 := Subtype.ext (neg_eq_zero.1 ht.symm)
      exact Quot.sound (.bottom b)
    rintro (x | p) (y | p') h
    · exact congrArg _ (congrArg _ (congrArg (fun z => z.1.1) h))
    · exact hmix x p' h
    · exact (hmix y p h.symm).symm
    · obtain ⟨h₁, h₂⟩ := Prod.mk_inj.1 (congrArg Subtype.val h)
      exact congrArg _ (congrArg _ (Prod.ext (Subtype.ext h₁) (Subtype.ext (neg_inj.1 h₂))))
  have hinj : Function.Injective (Quot.lift F hstep) := by
    rintro ⟨a⟩ ⟨b⟩ h
    rcases eq_or_mem_of_mk_eq h with h | ⟨ha, hb⟩
    · exact hq a b (e.injective h)
    · have hb' := connectedComponentIn_subset _ _ hb
      exact (hq a (.inr (⟨_, ha⟩, 1)) (e.injective (hbot ⟨_, ha⟩).symm)).trans
        ((Quot.sound (.top ⟨_, ha⟩ ⟨_, hb'⟩ hb)).trans
          (hq b (.inr (⟨_, hb'⟩, 1)) (e.injective (hbot ⟨_, hb'⟩).symm)).symm)
  have hlift : IsQuotientMap (Quot.lift F hstep) :=
    .of_comp continuous_quot_mk (continuous_quot_lift hstep hF.continuous) hF
  refine ⟨(isHomeomorph_iff_isQuotientMap_injective.2 ⟨hlift, hinj⟩).homeomorph, ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, b.2, congrArg (Quot.mk _) (hbot b).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨⟨b, hb⟩, rfl⟩, congrArg (Quot.mk _) (hbot ⟨b, hb⟩)⟩

/-- **Ideal triangulations by the coned manifold**: the gluings of the ideal triangulations of a
compact manifold are those whose space is the manifold with a cone on each boundary component, the
vertices being the tops of the cones. -/
theorem exists_gluing_iff [CompactSpace M] [T2Space M] {n : ℕ} (g : TetrahedralGluing (Fin n)) :
    (∃ T : CollapsedIdealTriangulation M,
        (⟨T.n, T.gluing⟩ : Σ n, TetrahedralGluing (Fin n)) = ⟨n, g⟩) ↔
      ∃ e : g.space ≃ₜ Coned M,
        e '' range (fun x : Fin n × Fin 4 => g.vertex x.1 x.2) = tops M := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_coned (M := M)
  rw [CollapsedIdealTriangulation.exists_gluing_eq_iff]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.trans φ.symm, ?_⟩
    show φ.symm ∘ e '' _ = _
    rw [image_comp, he, ← hφ, ← image_comp, φ.symm_comp_self, image_id]
  · rintro ⟨e, he⟩
    refine ⟨e.trans φ, ?_⟩
    show φ ∘ e '' _ = _
    rw [image_comp, he, hφ]

end Checks.ConedBoundary
