/-
The prism over an end of a triangulated bordism with smoothed coordinates.
-/
import Canon.DefectTQFT.Proofs.PL.FullBordism
import Canon.Lemmas.Bordism.CylinderUnitCollared
import Canon.Lemmas.DefectTQFT.Orbifold.CylinderTriangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.Collar.Numbers
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.DualGluing
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.GluedNumbers

/-!
# The prism over an end

The staircase prism over a triangulated end, glued to a triangulated bordism, gives another
triangulation of the same bordism. The two maps can be chosen so that they preserve the smoothed
coordinates of the given triangulation, on the prism those of the end.

## Main definition

* `DefectTQFT.SmoothedTriangulation.prism`: the prism.

## Main results

* `DefectTQFT.SmoothedBordism.exists_isGlued_prism_left`,
  `DefectTQFT.SmoothedBordism.exists_isGlued_prism_right`: the prism glued to an end.
* `DefectTQFT.SmoothedBordism.IsGlued.exists_areNumbered_left`,
  `DefectTQFT.SmoothedBordism.IsGlued.exists_areNumbered_right`: common numbers.
* `DefectTQFT.SmoothedTriangulation.exists_isFull`: two prisms on top of each other have full ends.
-/

open AbstractSimplicialComplex TriangulationB Function
open CategoryTheory hiding Injective

noncomputable section

namespace DefectTQFT

universe u

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m}

/-- The coordinates of a point of the prism, added over the two copies of each vertex, are those of
the point below. -/
theorem prismBase_coordinates (τ : OrderedTriangulation X) (z : (BordismB.cylinder X).carrier) :
    prismBase (coordinates (cylinderTriangulation τ).toTriangulation z) =
      coordinates τ.toTriangulation (BordismB.cylinderDiffeomorph X z).2 := by
  obtain ⟨y, rfl⟩ := (cylinderTriangulation τ).toTriangulation.toHomeomorph.surjective z
  have h : (BordismB.cylinderDiffeomorph X
      ((cylinderTriangulation τ).toTriangulation.toHomeomorph y)).2 =
        τ.toTriangulation.toHomeomorph (τ.toTriangulation.prismHomeomorph y).1 := rfl
  rw [h, coordinates, coordinates, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  rfl

namespace SmoothedTriangulation

variable (s : SmoothedTriangulation X)

/-- The prism over a triangulation with smoothed coordinates. -/
def prism : SmoothedBordism (BordismB.cylinder X) s s where
  toBordismTriangulation := cylinderTriangulation s.toOrderedTriangulation
  coord := ((cylinderTriangulation s.toOrderedTriangulation).exists_isSmoothed
    (smoothingError_pos m) s.isSmoothed s.isSmoothed).choose
  isSmoothed := ((cylinderTriangulation s.toOrderedTriangulation).exists_isSmoothed
    (smoothingError_pos m) s.isSmoothed s.isSmoothed).choose_spec

variable {a : Finset (Fin s.toTriangulation.numVertices)}

theorem inVertex_reflect_prism (h : a.image s.prism.inVertex ∈ s.prism.toTriangulation.faces) :
    a ∈ s.toTriangulation.faces := by
  have h1 : (a.image (Fin.castAdd s.toTriangulation.numVertices)).image (prismProj _) ∈
      s.toTriangulation.faces := (show _ ∈ s.toTriangulation.prismFaces from h).1
  rwa [Finset.image_image, show prismProj _ ∘ Fin.castAdd s.toTriangulation.numVertices = id from
    funext (prismProj_castAdd _), Finset.image_id] at h1

theorem outVertex_reflect_prism (h : a.image s.prism.outVertex ∈ s.prism.toTriangulation.faces) :
    a ∈ s.toTriangulation.faces := by
  have h1 : (a.image (Fin.natAdd s.toTriangulation.numVertices)).image (prismProj _) ∈
      s.toTriangulation.faces := (show _ ∈ s.toTriangulation.prismFaces from h).1
  rwa [Finset.image_image, show prismProj _ ∘ Fin.natAdd s.toTriangulation.numVertices = id from
    funext (prismProj_natAdd _), Finset.image_id] at h1

end SmoothedTriangulation

namespace SmoothedBordism

variable {W : BordismB X Y} {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y}
  {u v : SmoothedBordism W s t}

/-- A triangulated bordism with the prism over its source is another triangulation of it. -/
theorem exists_isGlued_prism_left (u : SmoothedBordism W s t) :
    ∃ (v : SmoothedBordism W s t) (j₁ : (BordismB.cylinder X).carrier → W.carrier)
      (j₂ : W.carrier → W.carrier) (g₁ : _) (g₂ : _),
      BordismB.IsGluing (BordismB.cylinder X) W W j₁ j₂ ∧ v.IsGlued s.prism u j₁ j₂ g₁ g₂ ∧
        (∀ z, u.coord (j₁ z) =
          extend u.inVertex (s.coord (BordismB.cylinderDiffeomorph X z).2) 0) ∧
        ∀ y, u.coord (j₂ y) = u.coord y := by
  obtain ⟨δ, hδ, hin⟩ := u.isSmoothed.exists_inCollar
  obtain ⟨j₁, j₂, hG, h₁, h₂⟩ := W.exists_isGluing_cylinder_left_of_collared
    (g := fun x => extend u.inVertex (s.coord x) 0) hδ hin
  obtain ⟨v, g₁, g₂, hA, hi, ho, hc₁, hc₂⟩ := exists_gluedBordism hG s.prism u
    (.inl fun _ => s.outVertex_reflect_prism)
  exact ⟨v, j₁, j₂, g₁, g₂, hG, ⟨hA, congrFun hi, congrFun ho, hc₁, hc₂⟩, h₁, h₂⟩

/-- A triangulated bordism with the prism over its target is another triangulation of it. -/
theorem exists_isGlued_prism_right (u : SmoothedBordism W s t) :
    ∃ (v : SmoothedBordism W s t) (j₁ : W.carrier → W.carrier)
      (j₂ : (BordismB.cylinder Y).carrier → W.carrier) (g₁ : _) (g₂ : _),
      BordismB.IsGluing W (BordismB.cylinder Y) W j₁ j₂ ∧ v.IsGlued u t.prism j₁ j₂ g₁ g₂ ∧
        (∀ y, u.coord (j₁ y) = u.coord y) ∧ ∀ z, u.coord (j₂ z) =
          extend u.outVertex (t.coord (BordismB.cylinderDiffeomorph Y z).2) 0 := by
  obtain ⟨δ, hδ, hout⟩ := u.isSmoothed.exists_outCollar
  obtain ⟨j₁, j₂, hG, h₁, h₂⟩ := W.exists_isGluing_cylinder_right_of_collared
    (g := fun x => extend u.outVertex (t.coord x) 0) hδ hout
  obtain ⟨v, g₁, g₂, hA, hi, ho, hc₁, hc₂⟩ := exists_gluedBordism hG u t.prism
    (.inr fun _ => t.inVertex_reflect_prism)
  exact ⟨v, j₁, j₂, g₁, g₂, hG, ⟨hA, congrFun hi, congrFun ho, hc₁, hc₂⟩, h₁, h₂⟩

/-- A triangulated bordism, with and without the prism over its source, has common numbers. -/
theorem IsGlued.exists_areNumbered_left {j₁ : (BordismB.cylinder X).carrier → W.carrier}
    {j₂ : W.carrier → W.carrier} {g₁ : _} {g₂ : _} (h : v.IsGlued s.prism u j₁ j₂ g₁ g₂) :
    ∃ e, v.AreNumbered u e (endNumber u.inVertex 0) ∧
      (∀ k, e (g₁ k) = prismNumber u.inVertex k) ∧ ∀ r, e (g₂ r) = levelNumber r 1 := by
  have hu := u.strictMono_inVertex
  have h0 : StrictMono fun r : Fin u.toTriangulation.numVertices => levelNumber r 1 :=
    strictMono_levelNumber _
  obtain ⟨e, he, hm, h₁, h₂⟩ := h.exists_number (f₁ := prismNumber u.inVertex)
    (injective_prismNumber hu.injective) h0.injective
    (fun c hc => strictMonoOn_prismNumber hu hc) (fun c _ => h0.strictMonoOn _) fun k r => by
      constructor
      · intro hk
        induction k using Fin.addCases with
        | left a =>
          rw [prismNumber_castAdd, levelNumber_inj] at hk
          exact absurd hk.2 zero_ne_one
        | right a =>
          rw [prismNumber_natAdd, levelNumber_inj] at hk
          exact ⟨a, rfl, hk.1⟩
      · rintro ⟨a, rfl, rfl⟩
        exact prismNumber_natAdd _ a
  have hin (a) : e (v.inVertex a) = endNumber u.inVertex 0 (u.inVertex a) := by
    rw [h.inVertex, h₁, endNumber_apply]
    exact prismNumber_castAdd _ a
  have hout (b) : e (v.outVertex b) = endNumber u.inVertex 0 (u.outVertex b) := by
    rw [h.outVertex, h₂, endNumber_of_notMem _ fun ⟨a, ha⟩ => u.inVertex_ne_outVertex a b ha]
    rfl
  have hε := strictMono_endNumber u.inVertex 0
  exact ⟨e, ⟨he, hε.injective, hm, fun c _ => hε.strictMonoOn _, hin, hout,
    by simp only [hin]; exact hε.comp hu,
    by simp only [hout]; exact hε.comp u.strictMono_outVertex⟩, h₁, h₂⟩

/-- A triangulated bordism, with and without the prism over its target, has common numbers. -/
theorem IsGlued.exists_areNumbered_right {j₁ : W.carrier → W.carrier}
    {j₂ : (BordismB.cylinder Y).carrier → W.carrier} {g₁ : _} {g₂ : _}
    (h : v.IsGlued u t.prism j₁ j₂ g₁ g₂) :
    ∃ e, v.AreNumbered u e (endNumber u.outVertex 1) ∧ (∀ r, e (g₁ r) = levelNumber r 0) ∧
      ∀ k, e (g₂ k) = prismNumber u.outVertex k := by
  have hu := u.strictMono_outVertex
  have h0 : StrictMono fun r : Fin u.toTriangulation.numVertices => levelNumber r 0 :=
    strictMono_levelNumber _
  obtain ⟨e, he, hm, h₁, h₂⟩ := h.exists_number (f₂ := prismNumber u.outVertex)
    h0.injective (injective_prismNumber hu.injective) (fun c _ => h0.strictMonoOn _)
    (fun c hc => strictMonoOn_prismNumber hu hc) fun r k => by
      constructor
      · intro hk
        induction k using Fin.addCases with
        | left a =>
          rw [prismNumber_castAdd, levelNumber_inj] at hk
          exact ⟨a, hk.1.symm, rfl⟩
        | right a =>
          rw [prismNumber_natAdd, levelNumber_inj] at hk
          exact absurd hk.2 zero_ne_one
      · rintro ⟨a, rfl, rfl⟩
        exact (prismNumber_castAdd _ a).symm
  have hin (a) : e (v.inVertex a) = endNumber u.outVertex 1 (u.inVertex a) := by
    rw [h.inVertex, h₁, endNumber_of_notMem _ fun ⟨b, hb⟩ => u.inVertex_ne_outVertex a b hb.symm]
    rfl
  have hout (b) : e (v.outVertex b) = endNumber u.outVertex 1 (u.outVertex b) := by
    rw [h.outVertex, h₂, endNumber_apply]
    exact prismNumber_natAdd _ b
  have hε := strictMono_endNumber u.outVertex 1
  exact ⟨e, ⟨he, hε.injective, hm, fun c _ => hε.strictMonoOn _, hin, hout,
    by simp only [hin]; exact hε.comp u.strictMono_inVertex,
    by simp only [hout]; exact hε.comp hu⟩, h₁, h₂⟩

end SmoothedBordism

/-- Two prisms on top of each other have full ends. -/
theorem SmoothedTriangulation.exists_isFull (s : SmoothedTriangulation X) {L : Fin (m + 2) → Type u}
    {F : (adjacencyLevel.{u} (m + 1)).Maps L} {Λ : DualLabels L} (hΛ : Λ.HasDualModels F) :
    ∃ (V : BordismB X X) (a : SmoothedBordism V s s), a.toBordismTriangulation.IsFull ∧
      @Eq (X ⟶ X) (BordismB.Hom.mk V) (𝟙 X) ∧
      (a.dual hΛ).toHom = (s.prism.dual hΛ).toHom ≫ (s.prism.dual hΛ).toHom := by
  obtain ⟨a, j₁, j₂, g₁, g₂, hG, h, -⟩ := s.prism.exists_isGlued_prism_left
  exact ⟨_, a, BordismTriangulation.isFull_of_isAmalgam h.isAmalgam (funext h.inVertex)
    (funext h.outVertex) s.prism.inVertex_ne_outVertex (fun _ => s.inVertex_reflect_prism)
    s.prism.inVertex_ne_outVertex (fun _ => s.outVertex_reflect_prism), rfl, h.toHom_dual hG hΛ⟩

end DefectTQFT

end
