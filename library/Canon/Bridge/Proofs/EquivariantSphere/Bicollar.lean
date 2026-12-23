/-
Flat spheres are bicollared.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.Setting
import Canon.Lemmas.Manifold3.Transport
import Canon.StandardForms.ZeroSurgerySpheres.Proofs.Bicollar

/-!
# Flat spheres are bicollared

A sphere each of whose points has a copy of space around it in which the sphere is a plane is the
middle level of a bicollar: the finitely many copies of space form a manifold, and there the sphere
has two sides.  Homeomorphisms of polyhedra take bad spheres to bad spheres.

## Main results

* `EquivariantSphere.exists_bicollar_of_flat`
* `EquivariantSphere.isBadSphere_image`
-/

open Set Metric Topology

noncomputable section

namespace EquivariantSphere

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The sphere. -/
private abbrev S2 := Metric.sphere (0 : E3) 1

/-- A sphere with flat charts at all of its points is the middle level of a bicollar. -/
theorem exists_bicollar_of_flat {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X}
    (e : S ≃ₜ S2)
    (hflat : ∀ p ∈ S, ∃ φ : E3 → X, IsOpenEmbedding φ ∧ p ∈ range φ ∧ φ ⁻¹' S = {x | x 2 = 0}) :
    ∃ c : S2 × ℝ → X, IsOpenEmbedding c ∧ (range fun s => c (s, 0)) = S := by
  choose φ hφ hmem hpre using hflat
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hSc : IsCompact S := isCompact_iff_compactSpace.2 e.symm.compactSpace
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun p : S => range (φ p p.2))
    (fun p => (hφ p p.2).isOpen_range) fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hmem p hp⟩
  let W : TopologicalSpace.Opens X :=
    ⟨⋃ p ∈ t, range (φ p p.2), isOpen_biUnion fun p _ => (hφ p p.2).isOpen_range⟩
  have hlift : ∀ p : t, ∀ v, φ p.1 p.1.2 v ∈ W := fun p v =>
    mem_biUnion p.2 (mem_range_self v)
  let g : t → E3 → W := fun p v => ⟨_, hlift p v⟩
  have hg : ∀ p, IsOpenEmbedding (g p) := fun p =>
    IsOpenEmbedding.of_comp _ W.2.isOpenEmbedding_subtypeVal (hφ p.1 p.1.2)
  have hcov : ∀ x : W, ∃ p : t, x ∈ range (g p) := fun x => by
    obtain ⟨p, hp, v, hv⟩ := mem_iUnion₂.1 x.2
    exact ⟨⟨p, hp⟩, v, Subtype.ext hv⟩
  choose idx hidx using hcov
  let Φ : t → OpenPartialHomeomorph W E3 := fun p => ((hg p).toOpenPartialHomeomorph (g p)).symm
  let _ : ChartedSpace E3 W :=
    { atlas := range Φ
      chartAt := fun x => Φ (idx x)
      mem_chart_source := fun x => by simpa [Φ] using hidx x
      chart_mem_atlas := fun x => mem_range_self _ }
  have hsec : ∀ p, SecondCountableTopology (range (g p)) := fun p =>
    (hg p).isEmbedding.toHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology W :=
    TopologicalSpace.secondCountableTopology_of_countable_cover (fun p => (hg p).isOpen_range)
      (eq_univ_of_forall fun x => mem_iUnion.2 ⟨idx x, hidx x⟩)
  have hSW : S ⊆ (W : Set X) := ht
  have hclosed : IsClosed (Subtype.val ⁻¹' S : Set W) :=
    hSc.isClosed.preimage continuous_subtype_val
  have hS : TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' S : Set W) := by
    refine ⟨by norm_num, hclosed, fun x _ => Or.inl ⟨Φ (idx x), by simpa [Φ] using hidx x, ?_⟩⟩
    have hiff : ∀ v, ((g (idx x) v : W) : X) ∈ S ↔ v 2 = 0 := fun v =>
      Set.ext_iff.1 (hpre (idx x).1 (idx x).1.2) v
    have hl : ∀ v, Φ (idx x) (g (idx x) v) = v := fun v =>
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ (hg _)
    ext v
    constructor
    · rintro ⟨y, ⟨hy, hyS⟩, rfl⟩
      obtain ⟨w, rfl⟩ : y ∈ range (g (idx x)) := by simpa [Φ] using hy
      rw [hl]
      refine ⟨by simp [Φ], fun i hi => ?_⟩
      obtain rfl : i = 2 := Fin.ext (by have := i.2; simp only [Fin.val_two]; omega)
      exact (hiff w).1 hyS
    · intro hv
      exact ⟨g (idx x) v, ⟨by simp [Φ], (hiff v).2 (hv.2 2 le_rfl)⟩, hl v⟩
  let eW : (Subtype.val ⁻¹' S : Set W) ≃ₜ S :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hSW x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨c, hc, hcS⟩ :=
    StandardForms.ZeroSurgerySpheres.exists_isOpenEmbedding_sphere_prod_real hS (eW.trans e)
  refine ⟨fun z => c z, W.2.isOpenEmbedding_subtypeVal.comp hc, ?_⟩
  rw [show (fun s => (c (s, 0) : X)) = Subtype.val ∘ (fun s => c (s, 0)) from rfl, range_comp, hcS]
  exact image_preimage_eq_of_subset fun x hx => ⟨⟨x, hSW hx⟩, rfl⟩

variable {V : Type*} {T T' : Set (Finset V)}

/-- A homeomorphism of polyhedra takes bad spheres to bad spheres. -/
theorem isBadSphere_image (h : polyhedron T ≃ₜ polyhedron T') {S : Set (V → ℝ)}
    (hS : IsBadSphere T S) :
    IsBadSphere T' (Subtype.val '' (h '' (Subtype.val ⁻¹' S))) := by
  obtain ⟨c, hc, rfl, hnb⟩ := hS
  refine ⟨h ∘ c, h.isOpenEmbedding.comp hc, ?_, fun hb => hnb ?_⟩
  · rw [preimage_image_eq _ Subtype.val_injective, ← range_comp h]
    rfl
  have he : (range fun x => (h ∘ c) (x, 0)) = h '' range fun x => c (x, 0) := range_comp h _
  rwa [he, Manifold3.Transport.boundsBall_image_iff h] at hb

end EquivariantSphere

end
