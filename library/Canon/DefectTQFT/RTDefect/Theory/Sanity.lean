import Canon.DefectTQFT.RTDefect.Theory
import Canon.Bordism.Extended.Sanity
import Canon.LinearAlgebra.MaslovIndex.Sanity
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.CGP.TorusCylinder
import Canon.Lemmas.DefectTQFT.RTDefect.AvoidingTheory
import Canon.Lemmas.DefectTQFT.RTDefect.CircleWall
import Canon.Lemmas.DefectTQFT.RTDefect.EmptyModels
import Canon.Lemmas.DefectTQFT.RTDefect.FunctorTheory
import Canon.Lemmas.DefectTQFT.RTDefect.SphereSurface
import Canon.Lemmas.DefectTQFT.RTDefect.Sums
import Canon.Lemmas.DefectTQFT.RTDefect.SurfaceCylinder
import Canon.Lemmas.DefectTQFT.RTDefect.UnitTheory
import Canon.Lemmas.DefectTQFT.RTDefect.WallData
import Canon.Lemmas.FurtherTheory.RTDefect.Category.Composites
import Canon.Lemmas.FurtherTheory.RTDefect.EmptyUnion
import Canon.Lemmas.FurtherTheory.RTDefect.LagrangianChange
import Canon.Lemmas.FurtherTheory.RTDefect.RenamingCylinders
import Canon.Lemmas.FurtherTheory.RTDefect.TorusWallSurface
import Canon.Lemmas.FurtherTheory.RTDefect.WeightShift
import Canon.Lemmas.FurtherTheory.RTDefect.WeightTheory
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Tests of defect field theories
-/

noncomputable section

universe v u

namespace DefectTQFT.RTDefect.TheorySanity

open CategoryTheory MonoidalCategory BordismB

variable (D : DefectData.{u} 3) {N : ℕ}

/-- There is a theory for all data. -/
theorem nonempty_defectTheory (k : Type v) [Field k] : Nonempty (DefectTheory k D) :=
  ⟨unitTheory k D⟩

/-- The empty defect surface is a unit object. -/
theorem isEmptySurface_empty : (emptyDefectSurface D).IsEmptySurface :=
  rfl

/-- Any two defect surfaces have a disjoint union. -/
theorem exists_sum (S S' : DefectSurface D) : ∃ U, DefectSurface.IsSum S S' U :=
  exists_isSum S S'

/-- The vertices of a disjoint union are the doubled vertices of the first summand and, increased
by one, those of the second: two spheres give eight. -/
theorem vertices_sum_spheres (r : D.Label 3) (U : DefectSurface D)
    (h : DefectSurface.IsSum (sphereDefectSurface r) (sphereDefectSurface r) U) :
    U.shape.complex.vertices = (2 * ·) '' (sphereDefectSurface r).shape.complex.vertices ∪
      (2 * · + 1) '' (sphereDefectSurface r).shape.complex.vertices := by
  obtain ⟨T, v, h', rfl, -⟩ := h
  change ((_ : StratifiedComplex D.Label 1).union _).vertices = _
  rw [StratifiedComplex.vertices_union, StratifiedComplex.vertices_map (injOn_two_mul _),
    StratifiedComplex.vertices_map (injOn_two_mul_add_one _)]

/-- A disjoint union restricts to its summands: three names moved cyclically on the sphere leave
surface and complex as they are, but its union with the empty surface is no longer the old one. -/
theorem exists_isSum_turned (r : D.Label 3) :
    ∃ U, DefectSurface.IsSum (turnedSphereSurface r) (emptyDefectSurface D) U ∧
      ¬ DefectSurface.IsSum (sphereDefectSurface r) (emptyDefectSurface D) U := by
  obtain ⟨U, hU⟩ := exists_isSum (turnedSphereSurface r) (emptyDefectSurface D)
  refine ⟨U, hU, fun h => ?_⟩
  obtain ⟨T, v, hv, rfl, h₁, -⟩ := hU
  obtain ⟨T', v', hv', e, h₂, -⟩ := h
  simp only [DefectSurface.mk.injEq] at e
  obtain ⟨-, -, hT, hvv⟩ := e
  cases eq_of_heq hT
  cases eq_of_heq hvv
  have hpoint : ∀ a : Fin 4,
      (Pi.single a 1 : Fin 4 → ℝ) ∈ (Manifold.sphereTriangulation 2).complex.stdRealization :=
    fun a => Set.mem_iUnion₂.2
      ⟨{a}, (Manifold.sphereTriangulation 2).singleton_mem a,
        AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_singleton_self a)⟩
  have hface : ∀ (S : DefectSurface D) (a : Fin S.triangulation.numVertices),
      {2 * S.vertex a} ∈ (S.shape.complex.map (2 * ·)).faces := fun S a =>
    (StratifiedComplex.mem_faces_map (injOn_two_mul _)).2
      ⟨_, (S.isRealisation.2.2.1 {a}).1 (S.triangulation.singleton_mem a), by simp⟩
  obtain ⟨j, hj⟩ : ∃ j, v j = 2 * (turnedSphereSurface r).vertex (1 : Fin 4) :=
    hv.2.2.2.1 _ ((StratifiedComplex.faces_union _ _).ge (Or.inl (hface _ _)))
      (Finset.mem_singleton_self _)
  let z : T.complex.stdRealization :=
    ⟨Pi.single j 1, Set.mem_iUnion₂.2
      ⟨{j}, T.singleton_mem j, AbstractSimplicialComplex.single_mem_closedFace (by simp)⟩⟩
  have key : ∀ (S : DefectSurface D) (a : Fin S.triangulation.numVertices), v j = 2 * S.vertex a →
      ∀ i k, v k = 2 * S.vertex i → z.1 k = (Pi.single a 1 : _ → ℝ) i := fun S a ha i k hk => by
    by_cases hi : i = a
    · subst hi
      rw [hv.2.1 (hk.trans ha.symm)]
      simp [z]
    · have : k ≠ j := fun hkj => hi (S.isRealisation.2.1 (by
        rw [hkj, ha] at hk
        omega))
      simp [z, hi, this]
  have e₁ := h₁ ⟨_, hpoint 1⟩ z (key (turnedSphereSurface r) (1 : Fin 4) hj)
  have hturn : 2 * (((Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 : Fin 4) :
      ℕ) = 2 * ((2 : Fin 4) : ℕ) := by decide
  have e₂ := h₂ ⟨_, hpoint 2⟩ z
    (key (sphereDefectSurface r) (2 : Fin 4) (hj.trans (congrArg (2 * ·) hturn)))
  have := congrFun (congrArg Subtype.val
    ((Manifold.sphereTriangulation 2).toHomeomorph.injective
      (Sum.inl_injective (e₁.symm.trans e₂)))) (1 : Fin 4)
  simp at this

/-- The same holds for the second summand: if three vertices of the second of two spheres change
places, surface and complex stay the same, but it is no disjoint union of the old spheres. -/
theorem exists_not_isSum_spheres (r : D.Label 3) :
    ∃ U, DefectSurface.IsSum (sphereDefectSurface r) (turnedSphereSurface r) U ∧
      ¬ DefectSurface.IsSum (sphereDefectSurface r) (sphereDefectSurface r) U := by
  let p : Fin 4 → ↥(⋃ s ∈ (Manifold.sphereTriangulation 2).faces,
      AbstractSimplicialComplex.closedFace s) := fun i => ⟨Pi.single i 1,
    Set.mem_iUnion₂.2 ⟨{i}, (Manifold.sphereTriangulation 2).singleton_mem i,
      AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_singleton_self i)⟩⟩
  have hs : ∀ a i : Fin 4, 2 * (((Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 :
      Equiv.Perm (Fin 4)) a : Fin 4) : ℕ) = 2 * (i : ℕ) → (a = 3 ↔ i = 1) := by decide
  have hp : ∀ a i : Fin 4, (turnedSphereSurface r).vertex a = (sphereDefectSurface r).vertex i →
      (Pi.single 3 1 : Fin 4 → ℝ) a = (Pi.single 1 1 : Fin 4 → ℝ) i := fun a i h => by
    simp only [Pi.single_apply, hs a i h]
  refine ⟨_, FurtherTheory.RTDefect.isSum_sumSurface _ _, ?_⟩
  rintro ⟨T, v, h, hU, -, h2⟩
  injection hU with _ _ hT hv
  subst hT
  obtain rfl := eq_of_heq hv
  have h3 : p 3 = p 1 :=
    (Manifold.sphereTriangulation 2).toHomeomorph.injective (Sum.inr_injective
      (((sphereDefectSurface r).triangulation.sum_toHomeomorph_inr
        (turnedSphereSurface r).triangulation (p 3)).symm.trans (h2 (p 1) _ fun i j hij => by
          induction j using Fin.addCases with
          | left a =>
            rw [sumVertex_castAdd] at hij
            omega
          | right b =>
            rw [sumVertex_natAdd] at hij
            exact (Fin.append_right 0 (p 3).1 b).trans (hp b i (by omega)))))
  have h4 : (Pi.single 3 1 : Fin 4 → ℝ) 3 = (Pi.single 1 1 : Fin 4 → ℝ) 3 :=
    congrFun (congrArg Subtype.val h3) (3 : Fin 4)
  simp at h4

/-- A defect cobordism represents the class of its decorated bordism and no other morphism. -/
theorem represents_iff {S T : DefectSurface D} (X : DefectCobordism S T) (φ : S.shape ⟶ T.shape) :
    X.Represents φ ↔ X.shape.toHom = φ :=
  FurtherTheory.represents_iff

/-- Cylinders over the empty surface are the same morphism exactly when their weights are congruent
modulo `N`. -/
theorem isEquivalent_emptyCylinder_iff (N : ℕ) (n m : ℤ) :
    (emptyCylinder (D := D) n).IsEquivalent (emptyCylinder m) N ↔ n ≡ m [ZMOD N] := by
  refine ⟨fun h => (ZMod.intCast_eq_intCast_iff _ _ _).1 h.2, fun h => ⟨?_, ?_⟩⟩
  · exact isoRelEnds_of_forall_label_eq_none (fun _ => rfl) (fun _ => rfl)
      (label_collared_eq_none (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
      (label_collared_eq_none (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  · exact (ZMod.intCast_eq_intCast_iff _ _ _).2 h

/-- By default they are the same morphism only when their weights agree. -/
theorem isEquivalent_emptyCylinder_default_iff (n m : ℤ) :
    (emptyCylinder (D := D) n).IsEquivalent (emptyCylinder m) ↔ n = m := by
  rw [isEquivalent_emptyCylinder_iff, Nat.cast_zero, Int.modEq_zero_iff]

/-- Along the empty surface every Maslov index vanishes. -/
theorem maslovIndexB_empty
    (β : LinearMap.BilinForm ℝ
      (AlgebraicTopology.singularCohomologyB ℝ ExtendedSurface.empty.surface.carrier ℝ 1))
    (L₁ L₃ : Submodule ℝ
      (AlgebraicTopology.singularCohomologyB ℝ ExtendedSurface.empty.surface.carrier ℝ 1)) :
    β.maslovIndexB L₁ ExtendedSurface.empty.lagrangian L₃ = 0 := by
  have := subsingleton_singularCohomology_one_of_isEmpty ExtendedSurface.empty.surface
  exact LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β
    (fun a _ b _ => by simp [Subsingleton.elim a 0])
    (fun x _ _ _ _ => by simp [Subsingleton.elim x 0])

/-- Weights add under composition along the empty surface. -/
theorem isGluing_emptyCylinder (n m : ℤ) :
    DefectCobordism.IsGluing (emptyCylinder (D := D) n) (emptyCylinder m)
      (emptyCylinder (n + m)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j₁, j₂, h⟩ :=
      exists_isGluing_cylinder_self (BordismB.cylinder ExtendedSurface.empty.surface)
    obtain ⟨β, hβ, -⟩ := ExtendedSurface.empty.isLagrangian
    exact ⟨j₁, j₂, h, β, hβ, (sub_eq_self.2 (maslovIndexB_empty β _ _)).symm⟩
  · refine isoRelEnds_of_forall_label_eq_none (fun _ => rfl) (fun _ => rfl)
      (label_collared_eq_none (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
      (label_collared_eq_none (fun _ => rfl) (fun _ => rfl) fun s => ?_)
    simp [DefectBordism.comp, Prebordism.comp, DefectBordism.toPrebordism, Prebordism.prism,
      Prebordism.prismLabel,
      StratifiedComplex.union,
      StratifiedComplex.map, emptyDefectSurface, emptyDefectObj, emptyCylinder,
      emptyDefectCobordism, emptyDefectBordism, StratifiedComplex.empty]

/-- No other weight will do: the composite has the sum of the weights. -/
theorem isGluing_emptyCylinder_iff (n m l : ℤ) :
    DefectCobordism.IsGluing (emptyCylinder (D := D) n) (emptyCylinder m) (emptyCylinder l) ↔
      l = n + m := by
  refine ⟨fun ⟨⟨_, _, _, β, _, hw⟩, _⟩ =>
    hw.trans (sub_eq_self.2 (maslovIndexB_empty β _ _)), ?_⟩
  rintro rfl
  exact isGluing_emptyCylinder D n m

/-- Every theory sends the composite of two empty cylinders to the composite of their maps. -/
theorem map_emptyCylinder_add (k : Type v) [Field k] (Z : DefectTheory k D N) (n m : ℤ) :
    Z.map (emptyCylinder (D := D) (n + m)) =
      Z.map (emptyCylinder n) ≫ Z.map (emptyCylinder m) :=
  Z.map_comp _ _ _ (isGluing_emptyCylinder D n m)

/-- The cylinder of weight zero is the identity of the empty surface, those of other weights are
not. -/
theorem isRenaming_emptyCylinder_iff (n : ℤ) :
    (emptyCylinder (D := D) n).IsRenaming id ↔ n = 0 := by
  refine ⟨fun h => h.1, ?_⟩
  rintro rfl
  exact ⟨rfl, isoRelEnds_of_forall_label_eq_none (fun _ => rfl) (fun _ => rfl)
    (label_collared_eq_none (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    (label_collared_eq_none (fun _ => rfl) (fun _ => rfl) fun s => by
      simp [Prebordism.renumber, Prebordism.prism, Prebordism.prismLabel, emptyDefectSurface,
        emptyDefectObj,
        StratifiedComplex.empty])⟩

/-- Every theory is the identity on the cylinder of weight zero. -/
theorem map_emptyCylinder_zero (k : Type v) [Field k] (Z : DefectTheory k D N) :
    Z.map (emptyCylinder (D := D) 0) = 𝟙 _ :=
  Z.map_id _ _ ((isRenaming_emptyCylinder_iff D 0).2 rfl)

/-- So the weight acts invertibly on the space of the empty surface. -/
theorem map_emptyCylinder_neg (k : Type v) [Field k] (Z : DefectTheory k D N) (n : ℤ) :
    Z.map (emptyCylinder (D := D) n) ≫ Z.map (emptyCylinder (-n)) = 𝟙 _ := by
  rw [← map_emptyCylinder_add, add_neg_cancel, map_emptyCylinder_zero]

/-- No theory doubles the maps of all cobordisms. -/
theorem not_exists_map_eq_two (k : Type v) [Field k] [CharZero k] (Z : DefectTheory k D N)
    [Nontrivial (Z.obj (emptyDefectSurface D))] :
    ¬ ∀ n : ℤ, Z.map (emptyCylinder (D := D) n) = (2 : k) • 𝟙 _ := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : Z.obj (emptyDefectSurface D))
  have h' : (2 : k) • x = x :=
    congrArg (fun f => f.hom x) ((h 0).symm.trans (map_emptyCylinder_zero D k Z))
  have h'' : ((2 : k) - 1) • x = 0 := by rw [sub_smul, one_smul, h', sub_self]
  norm_num at h''
  exact hx h''

/-- Every defect surface has an identity cylinder, so the identity law speaks of every one of
them, with or without defects. -/
theorem exists_isRenaming_id (S : DefectSurface D) :
    ∃ I : DefectCobordism S S, I.IsRenaming id := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.isRealisation
  obtain ⟨T, w, hT, hin, hout⟩ :=
    exists_cylinderTriangulation S.surface S.shape S.triangulation S.vertex h1 h2 h3 h4 h5
  refine ⟨{ toExtendedBordismB := ⟨BordismB.cylinder S.surface, 0⟩
            shape := DefectBordism.cylinder S.shape
            triangulation := T
            vertex := w
            isRealisation := hT
            in_compat := hin
            out_compat := hout }, rfl, ?_⟩
  have hmap : S.shape.complex = S.shape.complex.map id := StratifiedComplex.map_id.symm
  have hc : (Prebordism.cylinder S.shape).HasEnds := Prebordism.hasEnds_cylinder _
  have hr : (Prebordism.renumber S.shape S.shape id).HasEnds :=
    (DefectBordism.renumber id (Set.injOn_id _) hmap).hasEnds
  obtain ⟨e, he, he'⟩ := Prebordism.IsoRelEnds.refl hc
  have h : (Prebordism.cylinder S.shape).IsoRelEnds (Prebordism.renumber S.shape S.shape id) :=
    ⟨e, he, he'.congr (fun _ _ _ _ => rfl) fun s hs v hv => by
      have hv' : v ∈ S.shape.complex.vertices := StratifiedComplex.mem_vertices_of_mem hs hv
      change 3 * v + 2 = 3 * Function.invFunOn id S.shape.complex.vertices v + 2
      rw [show Function.invFunOn id S.shape.complex.vertices v = v from
        Function.invFunOn_eq (f := id) (b := v) ⟨v, hv', rfl⟩]⟩
  exact Prebordism.IsoRelEnds.comp (hc.comp hc) (hc.comp hr) hc hc
    (Prebordism.IsoRelEnds.comp hc hc hc hr (Prebordism.IsoRelEnds.refl hc) h)
    (Prebordism.IsoRelEnds.refl hc)

/-- So in every theory each state space has an identity cylinder acting as the identity. -/
theorem exists_map_eq_id (k : Type v) [Field k] (Z : DefectTheory k D N) (S : DefectSurface D) :
    ∃ I : DefectCobordism S S, Z.map I = 𝟙 _ :=
  (exists_isRenaming_id D S).imp fun _ h => Z.map_id _ _ h

/-- The space of an empty surface is a line and dimensions multiply over disjoint unions, of any
surfaces with or without defects. -/
theorem finrank_obj (k : Type v) [Field k] (Z : DefectTheory k D N) :
    (∀ {E : DefectSurface D}, E.IsEmptySurface → Module.finrank k (Z.obj E) = 1) ∧
      ∀ {S T U : DefectSurface D}, DefectSurface.IsSum S T U →
        Module.finrank k (Z.obj U) = Module.finrank k (Z.obj S) * Module.finrank k (Z.obj T) := by
  refine ⟨fun h => (Z.ε h).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k),
    fun h => (Z.μ h).toLinearEquiv.finrank_eq.symm.trans ?_⟩
  exact Module.finrank_tensorProduct

/-- So no theory gives all surfaces a plane. -/
theorem not_forall_finrank_eq_two (k : Type v) [Field k] (Z : DefectTheory k D N) :
    ¬ ∀ S, Module.finrank k (Z.obj S) = 2 := fun h =>
  absurd (((finrank_obj D k Z).1 (isEmptySurface_empty D)).symm.trans (h _)) (by decide)

/-- If a sphere in the region `r` has a plane, two of them have four dimensions. -/
theorem finrank_two_spheres (k : Type v) [Field k] (Z : DefectTheory k D N) (r : D.Label 3)
    (h : Module.finrank k (Z.obj (sphereDefectSurface r)) = 2) :
    ∃ U, DefectSurface.IsSum (sphereDefectSurface r) (sphereDefectSurface r) U ∧
      Module.finrank k (Z.obj U) = 4 := by
  obtain ⟨U, hU⟩ := exists_sum D (sphereDefectSurface r) (sphereDefectSurface r)
  exact ⟨U, hU, by rw [(finrank_obj D k Z).2 hU, h]⟩

/-- The state spaces of a theory are finite-dimensional. -/
theorem finite_obj (k : Type v) [Field k] (Z : DefectTheory k D N) (S : DefectSurface D) :
    Module.Finite k (Z.obj S) :=
  Z.finite S

/-- On the line of the empty surface the disjoint union multiplies, and the vector of the unit
isomorphism is the neutral element: its square is itself. -/
theorem exists_unit_mul_unit (k : Type v) [Field k] (Z : DefectTheory k D N) :
    ∃ (U : DefectSurface D)
      (hU : DefectSurface.IsSum (emptyDefectSurface D) (emptyDefectSurface D) U)
      (A : DefectCobordism U (emptyDefectSurface D)), A.IsRenaming (fun v => v / 2) ∧
        ((Z.ε (isEmptySurface_empty D)).hom ⊗ₘ (Z.ε (isEmptySurface_empty D)).hom) ≫
            (Z.μ hU).hom ≫ Z.map A =
          (λ_ (𝟙_ (ModuleCat.{v} k))).hom ≫ (Z.ε (isEmptySurface_empty D)).hom := by
  obtain ⟨U, hU, A, hA⟩ := FurtherTheory.RTDefect.exists_empty_union D
  refine ⟨U, hU, A, hA, ?_⟩
  rw [MonoidalCategory.tensorHom_def', Category.assoc,
    ← Z.left_unitality (isEmptySurface_empty D) hU A hA, leftUnitor_naturality]

/-- For every wall `x` some theory has no states on the sphere divided by a circle of `x` and a
line on the empty surface: theories can tell surfaces apart by their defects. -/
theorem exists_finrank_divided_sphere (k : Type v) [Field k] {x : D.Label 2} {a b : D.Label 3}
    (hx : D.adjacency 2 x 1 = StratifiedComplex.Class.mk (twoPointSphere a b)) :
    ∃ Z : DefectTheory k D, Module.finrank k (Z.obj (dividedSphereSurface hx)) = 0 ∧
      Module.finrank k (Z.obj (emptyDefectSurface D)) = 1 := by
  refine ⟨avoidingTheory x k, ?_, (finrank_obj D k _).1 (isEmptySurface_empty D)⟩
  have hs : dividedTetrahedron.label {0, 2} = some wallShade := by decide +kernel
  have h : Occurs x (dividedSphereSurface hx).shape.complex :=
    ⟨{0, 2}, by simp [dividedSphereSurface, dividedSphereObj, StratifiedComplex.mapLabel, hs,
      shadeMap]⟩
  have := ModuleCat.subsingleton_of_isZero (isZero_avoidingObj (k := k) h)
  exact Module.finrank_zero_of_subsingleton (R := k)
    (M := avoidingObj x k (dividedSphereSurface hx))

/-- A defect TQFT without anomaly, that is a symmetric monoidal functor on decorated bordisms with
finite-dimensional values, is a theory with `N = 1`: with those spaces, maps and structure
isomorphisms, which take no notice of Lagrangians and weights. -/
theorem exists_theory_of_functor (k : Type v) [Field k] (F : DefectObj D ⥤ ModuleCat.{v} k)
    [F.Braided] (hF : ∀ M, Module.Finite k (F.obj M)) :
    ∃ (Z : DefectTheory k D 1) (e : ∀ S, Z.obj S ≅ F.obj S.shape),
      (∀ {S T : DefectSurface D} (M : DefectCobordism S T),
        Z.map M = (e S).hom ≫ F.map M.shape.toHom ≫ (e T).inv) ∧
      ∀ {S T U : DefectSurface D} (h : DefectSurface.IsSum S T U),
        (Z.μ h).hom = ((e S).hom ⊗ₘ (e T).hom) ≫ (Functor.Monoidal.μIso F S.shape T.shape).hom ≫
          F.map (eqToHom h.shape_eq.symm) ≫ (e U).inv := by
  refine ⟨{ functorTheory F hF with
    map_congr := fun M M' h => congrArg F.map (Quotient.sound h.1) }, fun S => Iso.refl _,
    fun M => ?_, fun h => ?_⟩
  · simp [functorTheory]
  · simp [functorTheory, eqToHom_map]

/-- With `N = 1` weights do not count: the map of a cobordism depends on its decorated bordism
alone. -/
theorem map_eq_of_equivalent (k : Type v) [Field k] (Z : DefectTheory k D 1)
    {S T : DefectSurface D} (M M' : DefectCobordism S T) (h : M.shape.Equivalent M'.shape) :
    Z.map M = Z.map M' :=
  Z.map_congr M M' ⟨h, Subsingleton.elim (α := Fin 1) _ _⟩

/-- Any two composable cobordisms have a composite, so the law of composites speaks of all pairs. -/
theorem exists_composite {S T U : DefectSurface D} (M : DefectCobordism S T)
    (M' : DefectCobordism T U) : ∃ X : DefectCobordism S U, DefectCobordism.IsGluing M M' X :=
  FurtherTheory.RTDefect.exists_isGluing M M'

/-- Any two cobordisms have a disjoint union between disjoint unions of their ends, so naturality
speaks of all pairs. -/
theorem exists_union {S S' T T' : DefectSurface D} (M : DefectCobordism S S')
    (M' : DefectCobordism T T') :
    ∃ (U U' : DefectSurface D) (X : DefectCobordism U U'), DefectSurface.IsSum S T U ∧
      DefectSurface.IsSum S' T' U' ∧ DefectCobordism.IsUnion M M' X :=
  ⟨_, _, _, FurtherTheory.RTDefect.isSum_sumSurface S T,
    FurtherTheory.RTDefect.isSum_sumSurface S' T', FurtherTheory.RTDefect.isUnion_sumCobordism M M'⟩

/-- So any two composable cobordisms have a composite, and every theory sends it to the composite of
their maps. -/
theorem exists_map_composite {S T U : DefectSurface D} (M : DefectCobordism S T)
    (M' : DefectCobordism T U) :
    ∃ X : DefectCobordism S U, DefectCobordism.IsGluing M M' X ∧
      ∀ (k : Type v) [Field k] (Z : DefectTheory k D N), Z.map X = Z.map M ≫ Z.map M' := by
  obtain ⟨X, h⟩ := exists_composite D M M'
  exact ⟨X, h, fun _ _ Z => Z.map_comp M M' X h⟩

open TensorProduct in
/-- Any two cobordisms have a disjoint union, and every theory lets it act by the tensor product of
their maps. -/
theorem exists_map_union {S S' T T' : DefectSurface D} (M : DefectCobordism S S')
    (M' : DefectCobordism T T') :
    ∃ (U U' : DefectSurface D) (hU : DefectSurface.IsSum S T U)
      (hU' : DefectSurface.IsSum S' T' U') (X : DefectCobordism U U'),
      DefectCobordism.IsUnion M M' X ∧
        ∀ (k : Type v) [Field k] (Z : DefectTheory k D N) (x : Z.obj S) (y : Z.obj T),
          (Z.map X).hom ((Z.μ hU).hom.hom (x ⊗ₜ[k] y)) =
            (Z.μ hU').hom.hom ((Z.map M).hom x ⊗ₜ[k] (Z.map M').hom y) := by
  obtain ⟨U, U', X, hU, hU', h⟩ := exists_union D M M'
  exact ⟨U, U', hU, hU', X, h, fun k _ Z x y =>
    (congrArg (fun f => f.hom (x ⊗ₜ[k] y)) (Z.μ_natural hU hU' M M' X h)).symm⟩

/-- So conversely a theory with `N = 1` is functorial in the morphisms of the category of decorated
bordisms: their identities and composites go to identities and composites. -/
theorem exists_functorial (k : Type v) [Field k] (Z : DefectTheory k D 1) :
    ∃ G : ∀ S T : DefectSurface D, (S.shape ⟶ T.shape) → (Z.obj S ⟶ Z.obj T),
      (∀ {S T : DefectSurface D} (M : DefectCobordism S T), G S T M.shape.toHom = Z.map M) ∧
      (∀ S : DefectSurface D, G S S (𝟙 S.shape) = 𝟙 (Z.obj S)) ∧
      ∀ {S T U : DefectSurface D} (M : DefectCobordism S T) (M' : DefectCobordism T U),
        G S U (M.shape.toHom ≫ M'.shape.toHom) = G S T M.shape.toHom ≫ G T U M'.shape.toHom := by
  classical
  let G : ∀ S T : DefectSurface D, (S.shape ⟶ T.shape) → (Z.obj S ⟶ Z.obj T) := fun S T φ =>
    if h : ∃ M : DefectCobordism S T, M.shape.toHom = φ then Z.map h.choose else 0
  have hG : ∀ {S T : DefectSurface D} (M : DefectCobordism S T),
      G S T M.shape.toHom = Z.map M := fun {S T} M => by
    have h : ∃ M' : DefectCobordism S T, M'.shape.toHom = M.shape.toHom := ⟨M, rfl⟩
    simp only [G, dif_pos h]
    exact map_eq_of_equivalent D k Z _ _ (Quotient.exact h.choose_spec)
  refine ⟨G, fun M => hG M, fun S => ?_, fun M M' => ?_⟩
  · obtain ⟨I, hI⟩ := exists_isRenaming_id D S
    rw [← Z.map_id S I hI, ← hG, hI.toHom_eq (Set.injOn_id _) StratifiedComplex.map_id.symm,
      DefectObj.renameHom_eq_id fun _ _ => rfl]
  · obtain ⟨X, h⟩ := exists_composite D M M'
    rw [hG, hG, ← Z.map_comp M M' X h, ← hG]
    exact congrArg (G _ _) (FurtherTheory.represents_iff.1 h.2).symm

/-- Weights may act by any unit whose `N`-th power is one: over data without labels, for every such
`ζ` some theory is `ζ ^ n` on each cobordism of weight `n`. -/
theorem exists_theory_weight (hD : ∀ j, IsEmpty (D.Label j)) (k : Type v) [Field k] (ζ : kˣ)
    (hζ : ζ ^ N = 1) :
    ∃ Z : DefectTheory k D N, Module.finrank k (Z.obj (emptyDefectSurface D)) = 1 ∧
      ∀ n : ℤ, Z.map (emptyCylinder (D := D) n) = ((ζ ^ n : kˣ) : k) • 𝟙 _ :=
  ⟨FurtherTheory.RTDefect.weightTheory hD ζ hζ, (finrank_obj D k _).1 (isEmptySurface_empty D),
    fun _ => rfl⟩

/-- So the theories without anomaly are not all theories: some tell two cobordisms of one
decorated bordism apart by their weights. -/
theorem exists_not_weight_blind (k : Type v) [Field k] [CharZero k] :
    ∃ (D : DefectData.{u} 3) (Z : DefectTheory k D),
      ¬ ∀ {S T : DefectSurface D} (M M' : DefectCobordism S T),
        M.shape.Equivalent M'.shape → Z.map M = Z.map M' := by
  let D : DefectData.{u} 3 :=
    ⟨fun _ => PEmpty, fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim⟩
  obtain ⟨Z, hline, hZ⟩ := exists_theory_weight D (fun _ => inferInstanceAs (IsEmpty PEmpty)) k
    (Units.mk0 (2 : k) two_ne_zero) (pow_zero _)
  refine ⟨D, Z, fun h => ?_⟩
  have h1 := h (emptyCylinder (D := D) 1) (emptyCylinder 0)
    ((isEquivalent_emptyCylinder_iff D 0 0 0).2 rfl).1
  rw [hZ, hZ] at h1
  simp only [zpow_one, zpow_zero, Units.val_mk0, Units.val_one, one_smul] at h1
  have : Nontrivial (Z.obj (emptyDefectSurface D)) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : Z.obj (emptyDefectSurface D))
  have h2 : (2 : k) • x = x := congrArg (fun f => f.hom x) h1
  have h3 : ((2 : k) - 1) • x = 0 := by rw [sub_smul, one_smul, h2, sub_self]
  norm_num at h3
  exact hx h3

/-- In every theory the space of a surface does not depend on its Lagrangian subspace up to
isomorphism: the weightless cylinder between two subspaces gives one. -/
theorem nonempty_iso_lagrangian (k : Type v) [Field k] (Z : DefectTheory k D N)
    (S : DefectSurface D)
    (L : Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L) :
    Nonempty (Z.obj S ≅ Z.obj { S with toExtendedSurface := ⟨S.surface, L, hL⟩ }) :=
  ⟨(FurtherTheory.exists_iso_withLagrangian Z S L hL).choose_spec.choose⟩

/-- With `N = 1` Lagrangian subspaces do not count either: there are isomorphisms between the
spaces of one decorated surface with its various subspaces through which the maps of a cobordism
do not depend on the subspaces or the weight.  So this is a theory on plain defect surfaces and
bordisms. -/
theorem exists_iso_natural (k : Type v) [Field k] (Z : DefectTheory k D 1) :
    ∃ e : ∀ (S : DefectSurface D)
        (L : Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1))
        (hL : S.surface.IsLagrangianB L),
          Z.obj S ≅ Z.obj (FurtherTheory.withLagrangian S L hL),
      ∀ {S T : DefectSurface D} (M : DefectCobordism S T) L hL L' hL' (n : ℤ),
        (e S L hL).hom ≫ Z.map (FurtherTheory.withEnds M L hL L' hL' n) =
          Z.map M ≫ (e T L' hL').hom := by
  choose I hIe hIs using fun S : DefectSurface D => FurtherTheory.exists_cylinder S 0
  have h : ∀ S L hL, ∃ e : Z.obj S ≅ Z.obj (FurtherTheory.withLagrangian S L hL),
      e.hom = Z.map (FurtherTheory.withEnds (I S) S.lagrangian S.isLagrangian L hL 0) := by
    intro S L hL
    obtain ⟨M, e, -, hMs, he⟩ := FurtherTheory.exists_iso_withLagrangian Z S L hL
    exact ⟨e, he.trans (map_eq_of_equivalent D k Z _ _ (DefectBordism.toHom_eq_toHom_iff.1
      (congrArg DefectBordism.toHom (hMs.trans (hIs S).symm))))⟩
  choose e he using h
  refine ⟨e, fun {S T} M L hL L' hL' n => ?_⟩
  rw [he, he]
  exact FurtherTheory.map_withEnds Z (map_eq_of_equivalent D k Z) M L hL L' hL' n _ (hIe S) (hIs S)
    _ (hIe T) (hIs T)

/-- Disjoint unions add weights: of empty cylinders of weights `n` and `m` those of weight
`n + m` are the union. -/
theorem isUnion_emptyCylinder_iff (n m l : ℤ) :
    DefectCobordism.IsUnion (emptyCylinder (D := D) n) (emptyCylinder m)
        (emptyCylinder (D := D) l) ↔
      l = n + m := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  exact isoRelEnds_of_forall_label_eq_none (fun _ => rfl) (fun _ => rfl)
    (label_collared_eq_none (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    (label_collared_eq_none (fun _ => rfl) (fun _ => rfl) fun s => by
      simp [Prebordism.tensor, DefectBordism.toPrebordism, StratifiedComplex.union,
        StratifiedComplex.map, emptyDefectSurface, emptyDefectObj, emptyCylinder,
        emptyDefectCobordism, emptyDefectBordism, StratifiedComplex.empty])

/-- The torus crossed by a wall, with the line of the first winding class. -/
abbrev wallTorus : DefectSurface wallData :=
  FurtherTheory.RTDefect.torusWallSurface wallData.adjacency_wall
    (Manifold.FlatTorus.windingClassOne_ne_zero ℝ)

/-- It does have a wall. -/
theorem exists_wall_wallTorus :
    ∃ s, wallTorus.shape.complex.label s = some ⟨2, wallData.wall⟩ := by
  have hs : FurtherTheory.RTDefect.torusWallComplex.label {0, 1} = some wallShade := by
    decide +kernel
  exact ⟨{0, 1}, by simp [FurtherTheory.RTDefect.torusWallSurface,
    FurtherTheory.RTDefect.torusWallObj, StratifiedComplex.mapLabel, hs, shadeMap]⟩

/-- On a torus crossed by a wall the Lagrangian subspaces count: the weightless cylinders from the
line of the first winding class to that of the second and on to that of their sum compose to a
cylinder of weight one, so a theory gives that one the composite of their maps. -/
theorem exists_torus_composite_weight_one :
    ∃ (S T U : DefectSurface wallData) (M : DefectCobordism S T) (M' : DefectCobordism T U)
      (X : DefectCobordism S U),
      (∃ s, S.shape.complex.label s = some ⟨2, wallData.wall⟩) ∧
        M.weight = 0 ∧ M'.weight = 0 ∧ X.weight = 1 ∧ DefectCobordism.IsGluing M M' X := by
  obtain ⟨I, hIe, hIs⟩ := FurtherTheory.exists_cylinder wallTorus 0
  have hL : ∀ v : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1, v ≠ 0 →
      flatTorus.IsLagrangianB (ℝ ∙ v) := fun v hv =>
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
      Manifold.FlatTorus.isLagrangian_periodForm_span_singleton hv⟩
  have h₂ := hL _ (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ)
  have h₃ := hL _ CGP.windingClassSum_ne_zero
  have hμ : (Manifold.FlatTorus.periodForm ℝ).maslovIndexB
      (ℝ ∙ Manifold.FlatTorus.windingClassOne ℝ) (ℝ ∙ Manifold.FlatTorus.windingClassTwo ℝ)
      (ℝ ∙ (Manifold.FlatTorus.windingClassOne ℝ + Manifold.FlatTorus.windingClassTwo ℝ)) = -1 :=
    LinearMap.BilinForm.maslovIndex_span_singleton _ (Manifold.FlatTorus.periodForm_self ℝ)
      (Manifold.FlatTorus.periodForm_windingClassOne_windingClassTwo ℝ)
  have hn : ∀ m : ℤ, m = -1 → (1 : ℤ) = 0 + 0 - m := by omega
  exact ⟨_, _, _, _, _, _, exists_wall_wallTorus, rfl, rfl, rfl,
    FurtherTheory.isGluing_cylinders I hIe hIs wallTorus.isLagrangian h₂ h₃
      (isIntersectionForm_flatTorus_periodForm ℝ) 0 0 1 (hn _ hμ)⟩

open TensorProduct in
/-- A union of cylinders, of any weights and over any two surfaces, acts on the space of the
disjoint union by the tensor product of their maps. -/
theorem exists_union_apply_tmul (S T : DefectSurface D) (n m : ℤ) :
    ∃ (U : DefectSurface D) (hU : DefectSurface.IsSum S T U) (I : DefectCobordism S S)
      (J : DefectCobordism T T) (K : DefectCobordism U U),
      I.weight = n ∧ J.weight = m ∧ K.weight = n + m ∧ DefectCobordism.IsUnion I J K ∧
        ∀ (k : Type v) [Field k] (Z : DefectTheory k D N) (x : Z.obj S) (y : Z.obj T),
          (Z.map K).hom ((Z.μ hU).hom.hom (x ⊗ₜ[k] y)) =
            (Z.μ hU).hom.hom ((Z.map I).hom x ⊗ₜ[k] (Z.map J).hom y) := by
  obtain ⟨I, hIe, hI⟩ := FurtherTheory.exists_cylinder S n
  replace hI : I.shape.toHom = 𝟙 _ :=
    (congrArg DefectBordism.toHom hI).trans (DefectBordism.toHom_cylinder _)
  obtain ⟨J, hJe, hJ⟩ := FurtherTheory.exists_cylinder T m
  replace hJ : J.shape.toHom = 𝟙 _ :=
    (congrArg DefectBordism.toHom hJ).trans (DefectBordism.toHom_cylinder _)
  obtain ⟨U, hU⟩ := exists_sum D S T
  obtain ⟨K, hKe, hK⟩ := FurtherTheory.exists_cylinder U (n + m)
  replace hK : K.shape.toHom = 𝟙 _ :=
    (congrArg DefectBordism.toHom hK).trans (DefectBordism.toHom_cylinder _)
  have hn : I.weight = n := congrArg ExtendedBordismB.weight hIe
  have hm : J.weight = m := congrArg ExtendedBordismB.weight hJe
  have hw : K.weight = n + m := congrArg ExtendedBordismB.weight hKe
  have h := FurtherTheory.RTDefect.isUnion_of_toHom_eq_id hU I J K hI hJ hK (by omega)
  exact ⟨U, hU, I, J, K, hn, hm, hw, h, fun k _ Z x y =>
    (congrArg (fun f => f.hom (x ⊗ₜ[k] y)) (Z.μ_natural hU hU I J K h)).symm⟩

/-- The anomaly is one scalar: whatever the weight `n`, all cobordisms of weight `n` which
represent an identity act by the scalar by which that weight acts on the empty surface, on every
defect surface. -/
theorem exists_weight_scalar (k : Type v) [Field k] (Z : DefectTheory k D N) (n : ℤ) :
    ∃ c : k, Z.map (emptyCylinder (D := D) n) = c • 𝟙 _ ∧
      ∀ (S : DefectSurface D) (I : DefectCobordism S S), I.weight = n →
        I.shape.toHom = 𝟙 S.shape → Z.map I = c • 𝟙 _ := by
  have hE : ∀ j, (emptyCylinder (D := D) j).shape.toHom = 𝟙 (emptyDefectSurface D).shape :=
    fun j => (((isRenaming_emptyCylinder_iff D 0).2 rfl).toHom_eq (Set.injOn_id _)
      StratifiedComplex.map_id.symm).trans (DefectObj.renameHom_eq_id fun _ _ => rfl)
  let e := Z.ε (isEmptySurface_empty D)
  let c : k := (e.hom ≫ Z.map (emptyCylinder (D := D) n) ≫ e.inv).hom (1 : k)
  have hc : Z.map (emptyCylinder (D := D) n) = c • 𝟙 _ := by
    have h1 : e.hom ≫ Z.map (emptyCylinder (D := D) n) ≫ e.inv = c • 𝟙 _ :=
      ModuleCat.hom_ext (LinearMap.ext_ring (by simp [c]))
    calc Z.map (emptyCylinder (D := D) n)
        = e.inv ≫ (e.hom ≫ Z.map (emptyCylinder (D := D) n) ≫ e.inv) ≫ e.hom := by simp
      _ = c • 𝟙 _ := by rw [h1]; simp [Linear.smul_comp, Linear.comp_smul]
  refine ⟨c, hc, fun S I hw hI => ?_⟩
  obtain ⟨I₀, hI₀e, hI₀⟩ := FurtherTheory.exists_cylinder S 0
  replace hI₀ : I₀.shape.toHom = 𝟙 _ :=
    (congrArg DefectBordism.toHom hI₀).trans (DefectBordism.toHom_cylinder _)
  obtain ⟨U, hU⟩ := exists_sum D S (emptyDefectSurface D)
  obtain ⟨K, hKe, hK⟩ := FurtherTheory.exists_cylinder U n
  replace hK : K.shape.toHom = 𝟙 _ :=
    (congrArg DefectBordism.toHom hK).trans (DefectBordism.toHom_cylinder _)
  have hKw : K.weight = n := congrArg ExtendedBordismB.weight hKe
  have hw₀ : I₀.weight = 0 := congrArg ExtendedBordismB.weight hI₀e
  have h1 := Z.μ_natural hU hU I (emptyCylinder 0) K
    (FurtherTheory.RTDefect.isUnion_of_toHom_eq_id hU _ _ _ hI (hE 0) hK
      (hKw.trans ((add_zero n).symm.trans (congrArg (· + 0) hw.symm))))
  have h2 := Z.μ_natural hU hU I₀ (emptyCylinder n) K
    (FurtherTheory.RTDefect.isUnion_of_toHom_eq_id hU _ _ _ hI₀ (hE n) hK
      (hKw.trans ((zero_add n).symm.trans (congrArg (· + n) hw₀.symm))))
  have h : Z.map I ⊗ₘ 𝟙 (Z.obj (emptyDefectSurface D)) = c • 𝟙 _ := by
    rw [← cancel_mono (Z.μ hU).hom, ← map_emptyCylinder_zero D k Z, h1, ← h2, hc,
      Z.map_id S I₀ (FurtherTheory.isRenaming_id_of_toHom hw₀ hI₀)]
    simp [Linear.smul_comp, id_tensorHom, MonoidalLinear.whiskerLeft_smul]
  rw [tensorHom_id] at h
  calc Z.map I = (ρ_ _).inv ≫ Z.map I ▷ 𝟙_ (ModuleCat.{v} k) ≫ (ρ_ _).hom := by simp
    _ = (ρ_ _).inv ≫ (Z.obj S ◁ e.hom ≫ Z.map I ▷ Z.obj (emptyDefectSurface D) ≫
          Z.obj S ◁ e.inv) ≫ (ρ_ _).hom := by rw [whisker_exchange_assoc]; simp
    _ = c • 𝟙 _ := by rw [h]; simp [Linear.smul_comp, Linear.comp_smul]

/-- A scalar is determined by its action on the line of the empty surface. -/
theorem eq_of_smul_id_eq (k : Type v) [Field k] (Z : DefectTheory k D N) {a b : k}
    (h : a • 𝟙 (Z.obj (emptyDefectSurface D)) = b • 𝟙 _) : a = b := by
  have : Nontrivial (Z.obj (emptyDefectSurface D)) := Module.nontrivial_of_finrank_pos (R := k)
    (by rw [(finrank_obj D k Z).1 (isEmptySurface_empty D)]; exact one_pos)
  obtain ⟨x, hx⟩ := exists_ne (0 : Z.obj (emptyDefectSurface D))
  exact smul_left_injective k hx (congrArg (fun f => f.hom x) h)

/-- **The anomaly.**  In every theory the weight acts by the powers of one unit `ξ` of the field:
two cobordisms with one decorated bordism differ by `ξ` to the difference of their weights.  With
weights modulo `N` it is an `N`-th root of unity. -/
theorem exists_anomaly (k : Type v) [Field k] (Z : DefectTheory k D N) :
    ∃ ξ : kˣ, ξ ^ N = 1 ∧
      (∀ n : ℤ, Z.map (emptyCylinder (D := D) n) = ((ξ ^ n : kˣ) : k) • 𝟙 _) ∧
      ∀ {S T : DefectSurface D} (M M' : DefectCobordism S T), M.shape.Equivalent M'.shape →
        Z.map M' = ((ξ ^ (M'.weight - M.weight) : kˣ) : k) • Z.map M := by
  choose c hc hcyl using exists_weight_scalar D k Z
  have hc0 : c 0 = 1 := eq_of_smul_id_eq D k Z (by rw [← hc, map_emptyCylinder_zero, one_smul])
  let u : Multiplicative ℤ →* kˣ := MonoidHom.toHomUnits
    { toFun := fun n => c n.toAdd
      map_one' := hc0
      map_mul' := fun n m => eq_of_smul_id_eq D k Z (by
        rw [toAdd_mul, ← hc, map_emptyCylinder_add, hc, hc, Linear.smul_comp, Linear.comp_smul,
          Category.comp_id, smul_smul]) }
  have hu : ∀ n : ℤ, (((u (.ofAdd 1)) ^ n : kˣ) : k) = c n := fun n => by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  refine ⟨u (.ofAdd 1), Units.ext ?_, fun n => by rw [hu, hc], fun {S T} M M' h => ?_⟩
  · rw [← zpow_natCast, hu, Units.val_one, ← hc0]
    refine eq_of_smul_id_eq D k Z ((hc _).symm.trans ((Z.map_congr _ _ ?_).trans (hc 0)))
    exact (isEquivalent_emptyCylinder_iff D N _ _).2 (by simp)
  · obtain ⟨J, hJw, hJ, hX⟩ := FurtherTheory.exists_isGluing_weight M (M'.weight - M.weight)
    rw [hu, ← Category.comp_id (Z.map M), ← Linear.comp_smul, ← hcyl _ T J hJw hJ,
      ← Z.map_comp _ _ _ hX]
    exact Z.map_congr _ _ ⟨DefectBordism.toHom_eq_toHom_iff.1
      (DefectBordism.toHom_eq_toHom_iff.2 h).symm, congrArg _ (by simp)⟩

/-- **The anomaly of a wall.**  On a torus crossed by a wall take the weightless cylinders from the
line of the first winding class to that of the second and on to that of their sum.  As decorated
bordisms they compose to the weightless cylinder `X` between the outer two lines, but in every
theory their maps compose to the map of `X` times the scalar of the weight one. -/
theorem exists_torus_anomaly :
    ∃ (S T U : DefectSurface wallData) (M : DefectCobordism S T) (M' : DefectCobordism T U)
      (X : DefectCobordism S U),
      (∃ s, S.shape.complex.label s = some ⟨2, wallData.wall⟩) ∧
        M.weight = 0 ∧ M'.weight = 0 ∧ X.weight = 0 ∧
        X.Represents (M.shape.toHom ≫ M'.shape.toHom) ∧
        ∀ (k : Type v) [Field k] (Z : DefectTheory k wallData N) (ξ : k),
          Z.map (emptyCylinder (D := wallData) 1) = ξ • 𝟙 _ →
            Z.map M ≫ Z.map M' = ξ • Z.map X := by
  obtain ⟨S, T, U, M, M', X, hs, h₁, h₂, h₃, h⟩ := exists_torus_composite_weight_one
  let X₀ : DefectCobordism S U := { X with weight := 0 }
  refine ⟨S, T, U, M, M', X₀, hs, h₁, h₂, rfl, h.2, fun k _ Z ξ hξ => ?_⟩
  obtain ⟨η, -, hη, hX⟩ := exists_anomaly wallData k Z
  have hηξ : (η : k) = ξ :=
    eq_of_smul_id_eq wallData k Z (by rw [← hξ, hη, zpow_one])
  rw [← Z.map_comp M M' X h, hX X₀ X ((DefectBordism.setoid _ _).refl' _), h₃, ← hηξ,
    show (1 : ℤ) - X₀.weight = 1 from sub_zero 1, zpow_one]

/-- So a theory is one with weights modulo `N` exactly when the cylinder of weight `N` over the
empty surface acts as the identity. -/
theorem exists_modulo_iff (k : Type v) [Field k] (Z : DefectTheory k D) (N : ℕ) :
    (∃ (Z' : DefectTheory k D N) (e : ∀ S, Z'.obj S ≅ Z.obj S),
      ∀ {S T : DefectSurface D} (M : DefectCobordism S T),
        Z'.map M ≫ (e T).hom = (e S).hom ≫ Z.map M) ↔
      Z.map (emptyCylinder (D := D) N) = 𝟙 _ := by
  refine ⟨fun ⟨Z', e, he⟩ => ?_, fun h => ?_⟩
  · rw [← cancel_epi (e (emptyDefectSurface D)).hom, ← he, Category.comp_id,
      Z'.map_congr (emptyCylinder N) (emptyCylinder 0)
        ((isEquivalent_emptyCylinder_iff D N _ _).2 (by simp)),
      map_emptyCylinder_zero, Category.id_comp]
  · obtain ⟨ξ, -, hξ, hZ⟩ := exists_anomaly D k Z
    have h1 : ξ ^ (N : ℤ) = 1 := Units.ext (eq_of_smul_id_eq D k Z (by
      rw [← hξ, h, Units.val_one, one_smul]))
    refine ⟨{ Z with map_congr := fun M M' hM => ?_ }, fun _ => Iso.refl _, fun M => by simp⟩
    obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hM.2
    rw [hZ M M' hM.1, hj, zpow_mul, h1, one_zpow, Units.val_one, one_smul]

open TensorProduct in
/-- The exchange of two summands is a cobordism, and in every theory it exchanges the factors;
so on two copies of one surface with at least two states it is an involution other than the
identity. -/
theorem exists_exchange (S : DefectSurface D) :
    ∃ (U : DefectSurface D) (hU : DefectSurface.IsSum S S U) (B : DefectCobordism U U),
      B.IsRenaming swapRename ∧ ∀ (k : Type v) [Field k] (Z : DefectTheory k D N),
        (∀ x y : Z.obj S, (Z.map B).hom ((Z.μ hU).hom.hom (x ⊗ₜ[k] y)) =
          (Z.μ hU).hom.hom (y ⊗ₜ[k] x)) ∧
        (2 ≤ Module.finrank k (Z.obj S) → Z.map B ≠ 𝟙 _) := by
  obtain ⟨B, hB⟩ := FurtherTheory.RTDefect.exists_swap S S
  have hU := FurtherTheory.RTDefect.isSum_sumSurface S S
  refine ⟨_, hU, B, hB, fun k _ Z => ?_⟩
  have h : ∀ x y : Z.obj S, (Z.map B).hom ((Z.μ hU).hom.hom (x ⊗ₜ[k] y)) =
      (Z.μ hU).hom.hom (y ⊗ₜ[k] x) := fun x y =>
    congrArg (fun f => f.hom (x ⊗ₜ[k] y)) (Z.braided hU hU B hB)
  refine ⟨h, fun hd hid => ?_⟩
  have := Z.finite S
  let b := Module.finBasis k (Z.obj S)
  let i : Fin (Module.finrank k (Z.obj S)) := ⟨0, by omega⟩
  let j : Fin (Module.finrank k (Z.obj S)) := ⟨1, by omega⟩
  have hx := h (b i) (b j)
  rw [hid] at hx
  have hinj : b i ⊗ₜ[k] b j = b j ⊗ₜ[k] b i := (Z.μ hU).toLinearEquiv.injective hx
  rw [← Module.Basis.tensorProduct_apply, ← Module.Basis.tensorProduct_apply] at hinj
  exact absurd ((b.tensorProduct b).injective hinj) (by simp [i, j])

open TensorProduct in
/-- The rebracketing of any three surfaces is a cobordism, and in every theory it carries the
product of `(x ⊗ y) ⊗ z` to that of `x ⊗ (y ⊗ z)`. -/
theorem exists_rebracketing (R S T : DefectSurface D) :
    ∃ (RS ST L L' : DefectSurface D) (hRS : DefectSurface.IsSum R S RS)
      (hL : DefectSurface.IsSum RS T L) (hST : DefectSurface.IsSum S T ST)
      (hL' : DefectSurface.IsSum R ST L') (A : DefectCobordism L L'),
      A.IsRenaming assocRename ∧
        ∀ (k : Type v) [Field k] (Z : DefectTheory k D N) (x : Z.obj R) (y : Z.obj S) (z : Z.obj T),
          (Z.map A).hom ((Z.μ hL).hom.hom ((Z.μ hRS).hom.hom (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
            (Z.μ hL').hom.hom (x ⊗ₜ[k] (Z.μ hST).hom.hom (y ⊗ₜ[k] z)) := by
  obtain ⟨A, hA⟩ := FurtherTheory.RTDefect.exists_assoc R S T
  exact ⟨_, _, _, _, FurtherTheory.RTDefect.isSum_sumSurface _ _,
    FurtherTheory.RTDefect.isSum_sumSurface _ _, FurtherTheory.RTDefect.isSum_sumSurface _ _,
    FurtherTheory.RTDefect.isSum_sumSurface _ _, A, hA, fun k _ Z x y z =>
      congrArg (fun f => f.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) (Z.associativity
        (FurtherTheory.RTDefect.isSum_sumSurface R S)
        (FurtherTheory.RTDefect.isSum_sumSurface _ T)
        (FurtherTheory.RTDefect.isSum_sumSurface S T)
        (FurtherTheory.RTDefect.isSum_sumSurface R _) A hA)⟩

open TensorProduct in
/-- An empty summand is removed by a cobordism, and in every theory the unit of the empty surface
is neutral on every space. -/
theorem exists_unit_neutral (S : DefectSurface D) :
    ∃ (U : DefectSurface D) (hU : DefectSurface.IsSum S (emptyDefectSurface D) U)
      (A : DefectCobordism U S), A.IsRenaming (fun v => v / 2) ∧
        ∀ (k : Type v) [Field k] (Z : DefectTheory k D N) (x : Z.obj S),
          (Z.map A).hom ((Z.μ hU).hom.hom
            (x ⊗ₜ[k] (Z.ε (isEmptySurface_empty D)).hom.hom (1 : k))) = x := by
  obtain ⟨A, hA⟩ := FurtherTheory.RTDefect.exists_half S
  refine ⟨_, FurtherTheory.RTDefect.isSum_sumSurface _ _, A, hA, fun k _ Z x => ?_⟩
  exact ((congrArg (fun f => f.hom (x ⊗ₜ[k] (1 : k)))
    (Z.right_unitality (isEmptySurface_empty D)
      (FurtherTheory.RTDefect.isSum_sumSurface _ _) A hA)).symm).trans (one_smul k x)

/-- These hold on a surface with a defect: the torus crossed by a wall has cylinders of every
weight, all acting by the scalar of the weight. -/
theorem exists_wallTorus_weight (n : ℤ) :
    ∃ I : DefectCobordism wallTorus wallTorus, I.weight = n ∧
      ∀ (k : Type v) [Field k] (Z : DefectTheory k wallData N), ∃ c : k,
        Z.map (emptyCylinder (D := wallData) n) = c • 𝟙 _ ∧ Z.map I = c • 𝟙 _ := by
  obtain ⟨I, hIe, hI⟩ := FurtherTheory.exists_cylinder wallTorus n
  replace hI : I.shape.toHom = 𝟙 _ :=
    (congrArg DefectBordism.toHom hI).trans (DefectBordism.toHom_cylinder _)
  have hw : I.weight = n := congrArg ExtendedBordismB.weight hIe
  refine ⟨I, hw, fun k _ Z => ?_⟩
  obtain ⟨c, hc, h⟩ := exists_weight_scalar wallData k Z n
  exact ⟨c, hc, h _ I hw hI⟩

end DefectTQFT.RTDefect.TheorySanity

end
