/-
The collar system on the surface of a handlebody from the double of a region.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Collar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.DoublePattern
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.ListEnds

/-!
# The collar of a region

Over the surface of the handlebody of genus `g` a regular system fills the cylinder between the
double of a region pattern, at height one, and an ordered triangulation by its flags, at height
zero, with layers at the two poles: the outer at the upper pole, the inner at the lower one.  Its
free faces are the triangles of that triangulation, read backwards, and those of the double.

## Main definitions

* `FieldTheoryResults.Orbifold.doublePole`: the two poles of the double.
* `FieldTheoryResults.Orbifold.RegionCollar`: the collar of a region.
* `FieldTheoryResults.Orbifold.RegionCollar.triangulation`, `FieldTheoryResults.Orbifold.RegionCollar.system`: its
  triangulation and system.

## Main results

* `FieldTheoryResults.Orbifold.exists_regionCollar`: collars exist.
* `FieldTheoryResults.Orbifold.RegionCollar.freeFaces_eq`: the free faces.
* `FieldTheoryResults.Orbifold.RegionCollar.outgoing_bottom`: the signs at height zero.
-/

open Set Function DefectTQFT
open scoped Manifold unitInterval
open Canon.StandardSurface (lift)
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

/-- The upper (`true`) or lower pole of the double: the polar corner of the first gap above. -/
def doublePole (g : ℕ) (δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)) (b : Bool) :
    (atomSurface g).surface.carrier :=
  lift g true (δ (.inr (0, b)) (stdSimplex.vertex (poleIdx b)))

/-- Every triangle of the double has its polar corner at that pole. -/
theorem doublePattern_vertex_pole (x : RegionIndex g) (c : Bool) :
    (doublePattern hδ hK).tri (doubleIndex g (x, c)) (stdSimplex.vertex (poleIdx (regionAbove x))) =
      doublePole g δ (regionAbove x) := by
  have happly : ∀ a q, doubleTri hδ a q = lift g a.2 (δ a.1 q) := fun a q => rfl
  suffices key : ∀ z z', EqvGen DoubleStep z z' →
      doubleTri hδ z.1 z.2 = doubleTri hδ z'.1 z'.2 by
    have e := key ((x, c), stdSimplex.vertex (poleIdx (regionAbove x)))
      ((.inr (0, regionAbove x), true), stdSimplex.vertex (poleIdx (regionAbove x)))
      (cornerJoined_pole x c)
    simp only [happly] at e
    rw [doublePattern_tri, doublePole]
    exact e
  intro z z' hz
  induction hz with
  | rel z z' hzz =>
    obtain ⟨k, q, hq, rfl⟩ := hzz
    rw [hq]
    exact doubleTri_edge hδ hK z.1 k q
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The straight collar system of the double, layered at the poles. -/
def doubleCollar : TetraSystem (BordismB.cylinder (atomSurface g).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier) :=
  (doublePattern hδ hK).straightCollar (doublePole g δ true) (doublePole g δ false)

/-- **The collar of a region**: a motion of the cylinder that keeps the upper end makes the
straight collar of the double regular and oriented, with the flags at the lower end those of a
numbered smooth complex whose signs are known. -/
structure RegionCollar where
  /-- The end of the motion on the lower end. -/
  motionEnd : (atomSurface g).surface.carrier ≃ₜ (atomSurface g).surface.carrier
  /-- The moved flags are smooth. -/
  smooth : ((doublePattern hδ hK).flagComplex.map motionEnd).HasSmoothTriangles
  /-- Their vertices are numbered. -/
  numbering : ((doublePattern hδ hK).flagComplex.map motionEnd).VertexNumbering
  /-- The end of the motion on the cylinder. -/
  map : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
    (BordismB.cylinder (atomSurface g).surface).carrier
  /-- It keeps the boundary. -/
  map_boundary : map '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
    (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier
  /-- The motion. -/
  motion : (ContinuousMap.id (BordismB.cylinder (atomSurface g).surface).carrier).Homotopy
    (map : C((BordismB.cylinder (atomSurface g).surface).carrier,
      (BordismB.cylinder (atomSurface g).surface).carrier))
  /-- It runs through bijections. -/
  bijective_motion : ∀ t, Bijective fun x => motion (t, x)
  /-- They keep the boundary. -/
  motion_boundary : ∀ t,
    ∀ x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier,
      motion (t, x) ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier
  /-- They fix the upper end. -/
  motion_outEnd : ∀ t z, motion (t, (BordismB.cylinder (atomSurface g).surface).outEnd z) =
    (BordismB.cylinder (atomSurface g).surface).outEnd z
  /-- The system is regular. -/
  isRegular : ((doubleCollar hδ hK).map map map_boundary).IsRegular
  /-- The system is oriented. -/
  isOriented : ((doubleCollar hδ hK).map map map_boundary).IsOriented
    (BordismB.cylinder (atomSurface g).surface).orientation
  /-- The system is glued. -/
  isGlued : ((doubleCollar hδ hK).map map map_boundary).IsGlued
  /-- Its tetrahedra have four vertices each. -/
  injective_vertex : ∀ t, Injective fun a =>
    ((doubleCollar hδ hK).map map map_boundary).cell t (stdSimplex.vertex a)
  /-- The double is its upper end. -/
  isTop : (doublePattern hδ hK).IsTop ((doubleCollar hδ hK).map map map_boundary)
    ((doublePattern hδ hK).straightTop (doublePole g δ true) (doublePole g δ false))
  /-- The moved flags are its lower end. -/
  isBottom : IsBottom ((doubleCollar hδ hK).map map map_boundary)
    ((doublePattern hδ hK).flagComplex.map motionEnd)
    ((doublePattern hδ hK).straightBottom (doublePole g δ true) (doublePole g δ false))
  /-- The sign of a triangle at the lower end is against the sign of its flag. -/
  sign_eq : ∀ f, (numbering.orderedTriangulation smooth).sign (numbering.flagSimplex f) =
    if (doublePattern hδ hK).flagComplex.positive f then -1 else 1

/-- **Collars of regions exist.** -/
theorem exists_regionCollar : Nonempty (RegionCollar hδ hK) := by
  have : ConnectedSpace (atomSurface g).surface.carrier :=
    inferInstanceAs (ConnectedSpace (SkeinStructure.GraphBasis.Model.surface g).carrier)
  obtain ⟨h, hs, N, e, he, F, hFb, hFB, hF1, hreg, hor', hglue, hinj, htop, hbot, hsign⟩ :=
    (doublePattern hδ hK).exists_collarSystem (isSmooth_doublePattern hδ hK)
      (doublePole g δ true) (doublePole g δ false)
  exact ⟨⟨h, hs, N, e, he, F, hFb, hFB, hF1, hreg, hor', hglue, hinj, htop, hbot, hsign⟩⟩

namespace RegionCollar

variable {hδ hK} (A : RegionCollar hδ hK)

/-- The triangulation at the lower end. -/
def triangulation : OrderedTriangulation (atomSurface g).surface :=
  A.numbering.orderedTriangulation A.smooth

/-- The regular system of the collar. -/
def system : TetraSystem (BordismB.cylinder (atomSurface g).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier) :=
  (doubleCollar hδ hK).map A.map A.map_boundary

/-- The face of the system under a flag. -/
def bottom (f : Fin (doublePattern hδ hK).card × Fin 6) : Fin A.system.card × Fin 4 :=
  (doublePattern hδ hK).straightBottom (doublePole g δ true) (doublePole g δ false) f

/-- The face of the system over a triangle of the double. -/
def top (i : Fin (doublePattern hδ hK).card) : Fin A.system.card × Fin 4 :=
  (doublePattern hδ hK).straightTop (doublePole g δ true) (doublePole g δ false) i

/-- A free face is over a triangle of the double or under a flag. -/
theorem mate_eq_none_iff (a : Fin A.system.card × Fin 4) :
    A.system.mate a = none ↔ (∃ i, A.top i = a) ∨ ∃ f, A.bottom f = a := by
  refine ⟨fun ha => (A.isTop.eq_face_or a ha).imp_right (A.isBottom.exists_of_height a ha), ?_⟩
  rintro (⟨i, rfl⟩ | ⟨f, rfl⟩)
  exacts [A.isTop.mate_eq_none i, A.isBottom.mate_eq_none f]

/-- An upper face is its triangle of the double at the outgoing end. -/
theorem faceMapping_top (i : Fin (doublePattern hδ hK).card) :
    faceMapping A.system (A.top i) =
      (BordismB.cylinder (atomSurface g).surface).outEnd ∘ (doublePattern hδ hK).tri i :=
  funext fun q => (A.isTop.cell_apply i q).trans (cylinderLevel_one _)

/-- The lower faces are the triangles of the triangulation in the reversed order at the incoming
end. -/
theorem range_faceMapping_bottom :
    range (fun f => faceMapping A.system (A.bottom f)) =
      range fun r : (reversedEnd A.triangulation).toTriangulation.Simplex 2 =>
        (BordismB.cylinder (atomSurface g).surface).inEnd ∘ r.toSingular := by
  rw [range_toSingular_reversedEnd]
  refine (A.isBottom.range_eq A.numbering).trans
    (congrArg range (funext fun s => funext fun q => ?_))
  exact cylinderLevel_zero _

/-- **The free faces**: the triangulation in the reversed order and the double. -/
theorem freeFaces_eq : freeFaces A.system =
    (range fun r : (reversedEnd A.triangulation).toTriangulation.Simplex 2 =>
      (BordismB.cylinder (atomSurface g).surface).inEnd ∘ r.toSingular) ∪
    range fun i => (BordismB.cylinder (atomSurface g).surface).outEnd ∘
      (doublePattern hδ hK).tri i := by
  rw [← A.range_faceMapping_bottom]
  ext φ
  simp only [freeFaces, mem_image, mem_ofPred_eq, mem_union, mem_range, A.mate_eq_none_iff]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩ | ⟨f, rfl⟩, rfl⟩
    · exact Or.inr ⟨i, (A.faceMapping_top i).symm⟩
    · exact Or.inl ⟨f, rfl⟩
  · rintro (⟨f, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, Or.inr ⟨f, rfl⟩, rfl⟩
    · exact ⟨_, Or.inl ⟨i, rfl⟩, A.faceMapping_top i⟩

/-- The dual strand leaves exactly by the lower faces of sign `1`. -/
theorem outgoing_bottom (f : Fin (doublePattern hδ hK).card × Fin 6) :
    A.system.outgoing (A.bottom f) =
      decide (A.triangulation.sign (A.numbering.flagSimplex f) = 1) := by
  show A.system.outgoing (A.bottom f) =
    decide ((A.numbering.orderedTriangulation A.smooth).sign (A.numbering.flagSimplex f) = 1)
  rw [A.sign_eq]
  refine (A.isBottom.outgoing_eq f).trans ?_
  show (!(doublePattern hδ hK).flagComplex.positive f) = _
  cases (doublePattern hδ hK).flagComplex.positive f <;> simp

end RegionCollar

end FieldTheoryResults.Orbifold
