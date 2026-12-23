/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpherePrismSum
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.AssignUnion

/-!
# The cylinder over a sphere has value of rank one

The value of the filling of the cylinder over a marked tetrahedral sphere in twelve tetrahedra is
the product of a function of the colouring at the top and one of the colouring at the bottom.

## Main results

* `FieldTheoryResults.SurgeryHQFT.rimValue_prismFilling`: the frozen sum splits.
* `FieldTheoryResults.SurgeryHQFT.exists_value_eq_mul`: the value has rank one.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function Set HQFT
  HQFT.StateSum StateSum
open FieldTheoryResults.HQFTComparison (rimValue rimValue_eq_nameSum nameSum nameWeight nameStates edgeKey
  triangleKey labelPoints statePoints injective_edgeKey injective_triangleKey push signedTuples)
open FieldTheoryResults.RimSystem (markFrozen IsMarkValue edgePoint trianglePoint injective_edgePoint
  injective_trianglePoint)
open scoped Manifold ContDiff Classical

universe w w' v₁ u₁ v'

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Assign

variable {V J K : Type*} [CommSemiring K] {col : V → Finset J} {E : Finset V} {b : V → J}
  {F : (V → J) → K}

/-- A sum of zeros. -/
theorem assignSum_eq_zero (hF : ∀ χ, (∀ x ∉ E, χ x = b x) → F χ = 0) :
    assignSum col E b F = 0 :=
  (assignSum_congr (F' := fun _ => 0) fun χ _ h => hF χ h).trans Finset.sum_const_zero

/-- A function that vanishes off the starting assignment gives its value there. -/
theorem assignSum_eq_apply_base (hb : ∀ x ∈ E, b x ∈ col x)
    (hF : ∀ χ, ¬(∀ x ∈ E, χ x = b x) → F χ = 0) : assignSum col E b F = F b :=
  (assignSum_congr (F' := fun χ => if ∀ x ∈ E, χ x = b x then F χ else 0) fun χ _ _ => by
    by_cases h : ∀ x ∈ E, χ x = b x
    · exact (if_pos h).symm
    · exact (hF χ h).trans (if_neg h).symm).trans
    (RimSystem.assignSum_ite_eq_single F hb fun _ _ => rfl)

end Assign

variable {M : Type} [TopologicalSpace M]
  (e : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ≃ₜ M)

/-- An edge of the sphere by the numbers of its ends in a layer. -/
def layerEdge (ι : Fin 4 → Fin (4 + 4))
    (t : (tetrahedralSurface e).complex.toPreAbstractSimplicialComplex.OrdEdge) : ℕ × ℕ :=
  ((ι t.1.1).val, (ι t.1.2).val)

/-- A triangle of the sphere by the numbers of its vertices in a layer. -/
def layerTriangle (ι : Fin 4 → Fin (4 + 4))
    (t : (tetrahedralSurface e).complex.toPreAbstractSimplicialComplex.OrdTriangle) : ℕ × ℕ × ℕ :=
  ((ι t.1.1).val, (ι t.1.2.1).val, (ι t.1.2.2).val)

theorem injective_layerEdge {ι : Fin 4 → Fin (4 + 4)} (hι : Function.Injective ι) :
    Function.Injective (layerEdge e ι) := fun _ _ h =>
  Subtype.ext (Prod.ext (hι (Fin.val_injective (congrArg Prod.fst h)))
    (hι (Fin.val_injective (congrArg Prod.snd h))))

theorem injective_layerTriangle {ι : Fin 4 → Fin (4 + 4)} (hι : Function.Injective ι) :
    Function.Injective (layerTriangle e ι) := fun _ _ h =>
  Subtype.ext (Prod.ext (hι (Fin.val_injective (congrArg Prod.fst h)))
    (Prod.ext (hι (Fin.val_injective (congrArg (fun y => y.2.1) h)))
      (hι (Fin.val_injective (congrArg (fun y => y.2.2) h)))))

/-- The edges of a layer are the ordered pairs. -/
theorem exists_layerEdge (q : Fin 4 × Fin 4) (hq : q.1 < q.2) :
    ∃ t : (tetrahedralSurface e).complex.toPreAbstractSimplicialComplex.OrdEdge, t.1 = q :=
  ⟨⟨q, hq, AbstractSimplicialComplex.mem_faces_simplexBoundary.2
    ⟨⟨q.1, Finset.mem_insert_self _ _⟩,
      (by decide : ∀ q : Fin 4 × Fin 4, q.1 < q.2 → ({q.1, q.2} : Finset (Fin 4)) ≠ Finset.univ)
        q hq⟩⟩, rfl⟩

/-- The triangles of a layer are the ordered triples. -/
theorem exists_layerTriangle (q : Fin 4 × Fin 4 × Fin 4) (hq : q.1 < q.2.1) (hq' : q.2.1 < q.2.2) :
    ∃ t : (tetrahedralSurface e).complex.toPreAbstractSimplicialComplex.OrdTriangle, t.1 = q :=
  ⟨⟨q, hq, hq', AbstractSimplicialComplex.mem_faces_simplexBoundary.2
    ⟨⟨q.1, Finset.mem_insert_self _ _⟩,
      (by decide : ∀ q : Fin 4 × Fin 4 × Fin 4, q.1 < q.2.1 → q.2.1 < q.2.2 →
        ({q.1, q.2.1, q.2.2} : Finset (Fin 4)) ≠ Finset.univ) q hq hq'⟩⟩, rfl⟩

/-- The edges in the ends are those of the two layers. -/
theorem mem_endEdges {x : ℕ × ℕ} : x ∈ endEdges ↔
    (∃ t, layerEdge e (Fin.castAdd 4) t = x) ∨ ∃ t, layerEdge e (Fin.natAdd 4) t = x := by
  have hq : endEdges =
      ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun q => q.1 < q.2).image
          (fun q => ((Fin.castAdd 4 q.1).val, (Fin.castAdd 4 q.2).val)) ∪
        ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun q => q.1 < q.2).image
          (fun q => ((Fin.natAdd 4 q.1).val, (Fin.natAdd 4 q.2).val)) := by
    decide +kernel
  rw [hq]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  all_goals rintro (⟨q, h⟩ | ⟨q, h⟩)
  · obtain ⟨t, rfl⟩ := exists_layerEdge e q h.1
    exact Or.inl ⟨t, h.2⟩
  · obtain ⟨t, rfl⟩ := exists_layerEdge e q h.1
    exact Or.inr ⟨t, h.2⟩
  · exact Or.inl ⟨q.1, q.2.1, h⟩
  · exact Or.inr ⟨q.1, q.2.1, h⟩

/-- The triangles in the ends are those of the two layers. -/
theorem mem_endTriangles {x : ℕ × ℕ × ℕ} : x ∈ endTriangles ↔
    (∃ t, layerTriangle e (Fin.castAdd 4) t = x) ∨
      ∃ t, layerTriangle e (Fin.natAdd 4) t = x := by
  have hq : endTriangles =
      ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter fun q =>
          q.1 < q.2.1 ∧ q.2.1 < q.2.2).image (fun q => ((Fin.castAdd 4 q.1).val,
            (Fin.castAdd 4 q.2.1).val, (Fin.castAdd 4 q.2.2).val)) ∪
        ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter fun q =>
          q.1 < q.2.1 ∧ q.2.1 < q.2.2).image (fun q => ((Fin.natAdd 4 q.1).val,
            (Fin.natAdd 4 q.2.1).val, (Fin.natAdd 4 q.2.2).val)) := by
    decide +kernel
  rw [hq]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  all_goals rintro (⟨q, h⟩ | ⟨q, h⟩)
  · obtain ⟨t, rfl⟩ := exists_layerTriangle e q h.1.1 h.1.2
    exact Or.inl ⟨t, h.2⟩
  · obtain ⟨t, rfl⟩ := exists_layerTriangle e q h.1.1 h.1.2
    exact Or.inr ⟨t, h.2⟩
  · exact Or.inl ⟨q.1, ⟨q.2.1, q.2.2.1⟩, h⟩
  · exact Or.inr ⟨q.1, ⟨q.2.1, q.2.2.1⟩, h⟩

/-- The layers are apart. -/
theorem layerEdge_castAdd_ne_natAdd
    (t u : (tetrahedralSurface e).complex.toPreAbstractSimplicialComplex.OrdEdge) :
    layerEdge e (Fin.castAdd 4) t ≠ layerEdge e (Fin.natAdd 4) u := fun h =>
  TriangulationB.castAdd_ne_natAdd t.1.1 u.1.1 (Fin.val_injective (congrArg Prod.fst h))

/-- The layers are apart. -/
theorem layerTriangle_castAdd_ne_natAdd
    (t u : (tetrahedralSurface e).complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    layerTriangle e (Fin.castAdd 4) t ≠ layerTriangle e (Fin.natAdd 4) u := fun h =>
  TriangulationB.castAdd_ne_natAdd t.1.1 u.1.1 (Fin.val_injective (congrArg Prod.fst h))

section Value

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
  (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
  {Y : XManifold.{0} X x 2}
  (f : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ≃ₜ Y.M)
  (hC : (tetrahedralSurface f).IsOfClass (𝓡 2) 1)
  (η : ∀ v, Path (Y.charMap ((tetrahedralSurface f).vertex v)) x)

variable (ε : (spherePrism f).Simplex 3 → ℤˣ)
  (hε : Manifold.IsFundamentalCycle Y.cylinderCobordism.orientation.toOrientation
    (TriangulationB.signedChain (X := Y.cylinderCobordism.W) (spherePrism f) ε))
  (p : ∀ v, Path (Y.cylinderCobordism.charMap
    (TriangulationB.vertex (X := Y.cylinderCobordism.W) (spherePrism f) v)) x)
  (hp₀ : ∀ v, ∃ h : Y.cylinderCobordism.xBase₀.charMap ((tetrahedralSurface f).vertex v) =
      Y.cylinderCobordism.charMap (TriangulationB.vertex (X := Y.cylinderCobordism.W)
        (spherePrism f) (Fin.castAdd 4 v)),
    ((p (Fin.castAdd 4 v)).cast h rfl).Homotopic (η v))
  (hp₁ : ∀ v, ∃ h : Y.cylinderCobordism.xBase₁.charMap ((tetrahedralSurface f).vertex v) =
      Y.cylinderCobordism.charMap (TriangulationB.vertex (X := Y.cylinderCobordism.W)
        (spherePrism f) (Fin.natAdd 4 v)),
    ((p (Fin.natAdd 4 v)).cast h rfl).Homotopic (η v))

/-- The potential of the degrees of the cylinder. -/
def prismPotential (v : ℕ) : G :=
  if h : v < 4 + 4 then
    edgeDegree φ (spherePrism f) Y.cylinderCobordism.charMap p ⟨0, Nat.succ_pos 7⟩ ⟨v, h⟩ else 1

/-- The degrees of the cylinder are those of the potential. -/
theorem deg_prismFilling
    (t : (spherePrism f).complex.toPreAbstractSimplicialComplex.OrdEdge) :
    (prismFilling f hC η ε hε p hp₀ hp₁).deg φ t.1.1 t.1.2 =
      prismPotential φ f p t.1.2.val * (prismPotential φ f p t.1.1.val)⁻¹ := by
  have hv : ∀ v : Fin (4 + 4), prismPotential φ f p v.val = edgeDegree φ (spherePrism f)
      Y.cylinderCobordism.charMap p ⟨0, Nat.succ_pos 7⟩ v := fun v => dif_pos v.isLt
  exact (edgeDegree_spherePrism f φ Y.cylinderCobordism.charMap p t).trans
    (congrArg₂ (fun a b : G => a * b⁻¹) (hv _).symm (hv _).symm)

section Ends

variable (κ : ℕ × ℕ → (Reps.ofFamily hγ n S hS).Label) (τ : ℕ × ℕ × ℕ → ℕ)
  (c₀ c₁ : (⟨tetrahedralSurface f, hC, η⟩ : Mark x Y).Col φ (Reps.ofFamily hγ n S hS))
  (hκ₀ : ∀ t, κ (layerEdge f (Fin.castAdd 4) t) =
    Mark.label φ (Reps.ofFamily hγ n S hS) _ c₀.1 t)
  (hκ₁ : ∀ t, κ (layerEdge f (Fin.natAdd 4) t) =
    Mark.label φ (Reps.ofFamily hγ n S hS) _ c₁.1 t)
  (hτ₀ : ∀ t, τ (layerTriangle f (Fin.castAdd 4) t) = c₀.2 t)
  (hτ₁ : ∀ t, τ (layerTriangle f (Fin.natAdd 4) t) = c₁.2 t)

include ε hε p hp₀ hp₁ hκ₀ hκ₁ hτ₀ hτ₁ in
/-- The indicator of the two colourings reads the ends. -/
theorem markFrozen_prismNamed [Nonempty (Reps.ofFamily hγ n S hS).Label]
    (χ : ℕ × ℕ → (Reps.ofFamily hγ n S hS).Label) (s : ℕ × ℕ × ℕ → ℕ) :
    markFrozen φ (Reps.ofFamily hγ n S hS) (W := Y.cylinderCobordism)
        (m₀ := (⟨tetrahedralSurface f, hC, η⟩ : Mark x Y))
        (m₁ := (⟨tetrahedralSurface f, hC, η⟩ : Mark x Y)) c₀ c₁
        (labelPoints (prismNamed f) χ) (statePoints (prismNamed f) s) =
      (if (∀ y ∈ endEdges, χ y = κ y) ∧ ∀ y ∈ endTriangles, s y = τ y then 1 else 0 : k) := by
  let m : Mark x Y := ⟨tetrahedralSurface f, hC, η⟩
  let R := Reps.ofFamily hγ n S hS
  set Z := prismFilling f hC η ε hε p hp₀ hp₁
  have hi₀ := Fin.castAdd_injective 4 4
  have hi₁ := Fin.natAdd_injective 4 4
  have hval : ∀ (ι : Fin 4 → Fin (4 + 4)) (incl : Y.M → Y.cylinderCobordism.W) (hι :
      Function.Injective ι)
      (hlt : ∀ a b : Fin 4, a < b → ι a < ι b)
      (hmem : ∀ q ∈ m.T.faces, q.image ι ∈ (spherePrism f).faces)
      (happ : ∀ (y : m.T.complex.stdRealization) (y' : (spherePrism f).complex.stdRealization),
        (∀ v : Fin 4, y'.1 (ι v) = y.1 v) →
          (spherePrism f).toHomeomorph y' = incl (m.T.toHomeomorph y)) (c : m.Col φ R),
      IsMarkValue φ R m incl c (labelPoints (prismNamed f) χ) (statePoints (prismNamed f) s) ↔
        (∀ t, χ (layerEdge f ι t) = m.label φ R c.1 t) ∧
          ∀ t, s (layerTriangle f ι t) = c.2 t := by
    intro ι incl hι hlt hmem happ c
    have himg₂ : ∀ a b : Fin 4, ({ι a, ι b} : Finset (Fin (4 + 4))) =
        ({a, b} : Finset (Fin 4)).image ι := fun a b => by
      ext
      simp
    have himg₃ : ∀ a b d : Fin 4, ({ι a, ι b, ι d} : Finset (Fin (4 + 4))) =
        ({a, b, d} : Finset (Fin 4)).image ι := fun a b d => by
      ext
      simp
    refine and_congr (forall_congr' fun t => ?_) (forall_congr' fun t => ?_)
    · let t' : (spherePrism f).complex.toPreAbstractSimplicialComplex.OrdEdge :=
        ⟨(ι t.1.1, ι t.1.2), hlt _ _ t.2.1, by
          exact (congrArg (· ∈ (spherePrism f).faces) (himg₂ t.1.1 t.1.2)).mpr (hmem _ t.2.2)⟩
      rw [← RimSystem.edgePoint_mem_range (W := Y.cylinderCobordism) hι happ (e' := t') rfl]
      exact Eq.congr_left ((injective_edgePoint (spherePrism f)).extend_apply _ _ t')
    · let t' : (spherePrism f).complex.toPreAbstractSimplicialComplex.OrdTriangle :=
        ⟨(ι t.1.1, ι t.1.2.1, ι t.1.2.2), hlt _ _ t.2.1, hlt _ _ t.2.2.1,
          by
          exact (congrArg (· ∈ (spherePrism f).faces) (himg₃ t.1.1 t.1.2.1 t.1.2.2)).mpr
            (hmem _ t.2.2.2)⟩
      rw [← RimSystem.trianglePoint_mem_range (W := Y.cylinderCobordism) hι happ (f' := t') rfl]
      exact Eq.congr_left ((injective_trianglePoint (spherePrism f)).extend_apply _ _ t')
  refine if_congr ?_ rfl rfl
  refine (and_congr (hval _ Y.cylinderCobordism.incl₁ hi₁
      (fun _ _ h => Fin.strictMono_natAdd _ h) Z.mem₁ (spherePrism_apply_top f) c₁)
    (hval _ Y.cylinderCobordism.incl₀ hi₀ (fun _ _ h => Fin.strictMono_castAdd _ h) Z.mem₀
      (spherePrism_apply_bottom f) c₀)).trans ?_
  constructor
  · rintro ⟨⟨h₁, h₁'⟩, h₀, h₀'⟩
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases (mem_endEdges f).1 hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
      exacts [(h₀ t).trans (hκ₀ t).symm, (h₁ t).trans (hκ₁ t).symm]
    · rcases (mem_endTriangles f).1 hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
      exacts [(h₀' t).trans (hτ₀ t).symm, (h₁' t).trans (hτ₁ t).symm]
  · rintro ⟨hE, hF⟩
    exact ⟨⟨fun t => (hE _ ((mem_endEdges f).2 (Or.inr ⟨t, rfl⟩))).trans (hκ₁ t),
        fun t => (hF _ ((mem_endTriangles f).2 (Or.inr ⟨t, rfl⟩))).trans (hτ₁ t)⟩,
      fun t => (hE _ ((mem_endEdges f).2 (Or.inl ⟨t, rfl⟩))).trans (hκ₀ t),
      fun t => (hF _ ((mem_endTriangles f).2 (Or.inl ⟨t, rfl⟩))).trans (hτ₀ t)⟩

include ε hε p hp₀ hp₁ hκ₀ hκ₁ in
/-- The labels in the ends have the degrees of the potential. -/
theorem degree_prismEnds : ∀ y ∈ endEdges,
    (κ y).1 = prismPotential φ f p y.2 * (prismPotential φ f p y.1)⁻¹ := fun y hy => by
  set Z := prismFilling f hC η ε hε p hp₀ hp₁
  rcases (mem_endEdges f).1 hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [hκ₀]
    exact (Z.deg_ι₀ φ t.2.2).symm.trans (deg_prismFilling φ f hC η ε hε p hp₀ hp₁
      ⟨(Fin.castAdd 4 t.1.1, Fin.castAdd 4 t.1.2), Fin.strictMono_castAdd _ t.2.1, by
        have h := Z.mem₀ _ t.2.2
        simp only [Finset.image_insert, Finset.image_singleton] at h
        exact h⟩)
  · rw [hκ₁]
    exact (Z.deg_ι₁ φ t.2.2).symm.trans (deg_prismFilling φ f hC η ε hε p hp₀ hp₁
      ⟨(Fin.natAdd 4 t.1.1, Fin.natAdd 4 t.1.2), Fin.strictMono_natAdd _ t.2.1, by
        have h := Z.mem₁ _ t.2.2
        simp only [Finset.image_insert, Finset.image_singleton] at h
        exact h⟩)

include hκ₀ hκ₁ hτ₀ hτ₁ in
/-- The states in the ends fit the labels. -/
theorem state_prismEnds : ∀ y ∈ endTriangles,
    τ y ∈ stateRange (Reps.ofFamily hγ n S hS) κ y := fun y hy => by
  let R := Reps.ofFamily hγ n S hS
  refine Finset.mem_range.2 ?_
  rcases (mem_endTriangles f).1 hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [hτ₀]
    show _ < R.rank (κ (layerEdge f _ t.edge0)) (κ (layerEdge f _ t.edge1))
      (κ (layerEdge f _ t.edge2))
    rw [hκ₀, hκ₀, hκ₀]
    exact (c₀.2 t).2
  · rw [hτ₁]
    show _ < R.rank (κ (layerEdge f _ t.edge0)) (κ (layerEdge f _ t.edge1))
      (κ (layerEdge f _ t.edge2))
    rw [hκ₁, hκ₁, hκ₁]
    exact (c₁.2 t).2

include hD hκ₀ hκ₁ hτ₀ hτ₁ in
/-- **The frozen sum of the cylinder splits.** -/
theorem rimValue_prismFilling [Nonempty (Reps.ofFamily hγ n S hS).Label] (σ : Bool)
    (hw : ∀ g ∈ evenTets,
      decide (push (prismNamed f).name (signedTuples (spherePrism f) ε) g = -1) = σ)
    (hw' : ∀ g ∈ oddTets,
      decide (push (prismNamed f).name (signedTuples (spherePrism f) ε) g = -1) = !σ) :
    rimValue (Reps.ofFamily hγ n S hS).gp (Reps.ofFamily hγ n S hS).gn
        (Reps.ofFamily hγ n S hS).labelsOfDegree
        (fun a b d => Finset.range ((Reps.ofFamily hγ n S hS).rank a b d))
        (Reps.ofFamily hγ n S hS).weight (PivotalCategoryB.categoryDim k (S 1))
        (markFrozen φ (Reps.ofFamily hγ n S hS) (W := Y.cylinderCobordism)
          (m₀ := (⟨tetrahedralSurface f, hC, η⟩ : Mark x Y))
          (m₁ := (⟨tetrahedralSurface f, hC, η⟩ : Mark x Y)) c₀ c₁)
        (prismFilling f hC η ε hε p hp₀ hp₁).T (prismFilling f hC η ε hε p hp₀ hp₁).sign
        ((prismFilling f hC η ε hε p hp₀ hp₁).deg φ) =
      (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ (4 + 4) *
        ((∏ y ∈ endEdges, (Reps.ofFamily hγ n S hS).weight (κ y)) *
        (signWeight (Reps.ofFamily hγ n S hS) σ (κ (0, 1)) (κ (0, 2)) (κ (1, 2)) (κ (2, 3))
            (κ (1, 3)) (κ (0, 3)) (τ (1, 2, 3)) (τ (0, 2, 3)) (τ (0, 1, 3)) (τ (0, 1, 2)) *
          coneSum (Reps.ofFamily hγ n S hS) σ (prismPotential φ f p) κ τ)) := by
  let R := Reps.ofFamily hγ n S hS
  set P := prismPotential φ f p
  have hdeg := degree_prismEnds φ hγ hS f hC η ε hε p hp₀ hp₁ κ c₀ c₁ hκ₀ hκ₁
  have hsta := state_prismEnds φ hγ hS f hC η κ τ c₀ c₁ hκ₀ hκ₁ hτ₀ hτ₁
  have hΦ := markFrozen_prismNamed φ hγ hS f hC η ε hε p hp₀ hp₁ κ τ c₀ c₁ hκ₀ hκ₁ hτ₀ hτ₁
  refine Eq.trans (b := rimValue R.gp R.gn R.labelsOfDegree
    (fun a b d => Finset.range (R.rank a b d)) R.weight (PivotalCategoryB.categoryDim k (S 1))
    (markFrozen φ R (W := Y.cylinderCobordism)
      (m₀ := (⟨tetrahedralSurface f, hC, η⟩ : Mark x Y))
      (m₁ := (⟨tetrahedralSurface f, hC, η⟩ : Mark x Y)) c₀ c₁)
    (prismNamed f).T ε ((prismNamed f).degrees fun a b => P b * (P a)⁻¹)) ?_ ?_
  · simp only [rimValue]
    refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
    exact congrArg _ (funext fun t => congrArg _ (deg_prismFilling φ f hC η ε hε p hp₀ hp₁ t))
  refine (rimValue_eq_nameSum R.gp R.gn R.labelsOfDegree
    (fun a b d => Finset.range (R.rank a b d)) R.weight (PivotalCategoryB.categoryDim k (S 1))
    (prismNamed f) _ ε (fun a b => P b * (P a)⁻¹) κ τ).trans ?_
  refine congrArg ((PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ (4 + 4) * ·) ?_
  rw [edgeKeys_prismNamed, triangleKeys_prismNamed, tetKeys_prismNamed,
    assignSum_nested_names _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  have hdE : Disjoint endEdges innerEdges := by decide +kernel
  have hdF : Disjoint endTriangles innerTriangles := by decide +kernel
  refine (assignSum_eq_apply_base (fun y hy => R.mem_labelsOfDegree.2 (hdeg y hy))
    fun χ hχ => mul_eq_zero_of_right _ (assignSum_eq_zero fun s _ => assignSum_eq_zero fun χ' hχ' =>
      mul_eq_zero_of_right _ (assignSum_eq_zero fun s' _ => mul_eq_zero_of_left
        ((hΦ χ' s').trans (if_neg fun H => hχ fun y hy =>
          (hχ' y (Finset.disjoint_left.1 hdE hy)).symm.trans (H.1 y hy))) _))).trans ?_
  refine congrArg _ ((assignSum_eq_apply_base hsta fun s hs => assignSum_eq_zero fun χ' _ =>
    mul_eq_zero_of_right _ (assignSum_eq_zero fun s' hs' => mul_eq_zero_of_left
      ((hΦ χ' s').trans (if_neg fun H => hs fun y hy =>
        (hs' y (Finset.disjoint_left.1 hdF hy)).symm.trans (H.2 y hy))) _)).trans ?_)
  refine Eq.trans (assignSum_congr fun χ' _ hχ' => congrArg _ (assignSum_congr fun s' _ hs' =>
    (congrArg (· * _) ((hΦ χ' s').trans (if_pos
      ⟨fun y hy => hχ' y (Finset.disjoint_left.1 hdE hy),
        fun y hy => hs' y (Finset.disjoint_left.1 hdF hy)⟩))).trans (one_mul _))) ?_
  exact prismNameSum_eq R σ P hγ hD _ hw hw' κ τ hdeg
    (Finset.mem_range.1 (hsta (0, 1, 2) (by decide)))

end Ends

include hD in
/-- **The value of the cylinder in twelve tetrahedra has rank one.** -/
theorem exists_value_eq_mul :
    ∃ u v : (⟨tetrahedralSurface f, hC, η⟩ : Mark x Y).Col φ (Reps.ofFamily hγ n S hS) → k,
      ∀ c₀ c₁, (prismFilling f hC η ε hε p hp₀ hp₁).value φ (Reps.ofFamily hγ n S hS) c₁ c₀ =
        u c₁ * v c₀ := by
  set Z := prismFilling f hC η ε hε p hp₀ hp₁
  let m : Mark x Y := ⟨tetrahedralSurface f, hC, η⟩
  set R := Reps.ofFamily hγ n S hS
  obtain ⟨σ, hw, hw'⟩ := exists_sign_prismNamed f ε hε.2.1
  set P := prismPotential φ f p
  obtain ⟨j₀, -⟩ := RimSystem.labelsOfDegree_nonempty R (1 : G)
  have : Nonempty R.Label := ⟨j₀⟩
  -- the values in a layer
  let lab (ι : Fin 4 → Fin (4 + 4)) (c : m.Col φ R) (b : ℕ × ℕ → R.Label) : ℕ × ℕ → R.Label :=
    extend (layerEdge f ι) (m.label φ R c.1) b
  let sta (ι : Fin 4 → Fin (4 + 4)) (c : m.Col φ R) (b : ℕ × ℕ × ℕ → ℕ) : ℕ × ℕ × ℕ → ℕ :=
    extend (layerTriangle f ι) (fun t => (c.2 t : ℕ)) b
  let κ₁ (c : m.Col φ R) := lab (Fin.natAdd 4) c fun _ => j₀
  let τ₁ (c : m.Col φ R) := sta (Fin.natAdd 4) c fun _ => 0
  let κ₀ (c : m.Col φ R) := lab (Fin.castAdd 4) c fun _ => j₀
  let τ₀ (c : m.Col φ R) := sta (Fin.castAdd 4) c fun _ => 0
  let bottom : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
  let top : Finset (ℕ × ℕ) := {(4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)}
  have e₀ : ∀ t : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      m.deg φ t.1.1 t.1.2 = ((m.deg φ t.1.1 t.1.2)⁻¹)⁻¹ := fun t => (inv_inv _).symm
  refine ⟨fun c => (∏ y ∈ top, R.weight (κ₁ c y)) * coneSum R σ P (κ₁ c) (τ₁ c),
    fun c => (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ (4 + 4) *
      ((∏ y ∈ bottom, R.weight (κ₀ c y)) *
        signWeight R σ (κ₀ c (0, 1)) (κ₀ c (0, 2)) (κ₀ c (1, 2)) (κ₀ c (2, 3)) (κ₀ c (1, 3))
          (κ₀ c (0, 3)) (τ₀ c (1, 2, 3)) (τ₀ c (0, 2, 3)) (τ₀ c (0, 1, 3)) (τ₀ c (0, 1, 2))) /
        gradedWeight hS m.T (m.colEquivGraded hγ hS e₀ c), fun c₀ c₁ => ?_⟩
  set κ := lab (Fin.castAdd 4) c₀ (κ₁ c₁)
  set τ := sta (Fin.castAdd 4) c₀ (τ₁ c₁)
  have hi₀ := Fin.castAdd_injective 4 4
  have hi₁ := Fin.natAdd_injective 4 4
  have hκ₀ : ∀ t, κ (layerEdge f (Fin.castAdd 4) t) = m.label φ R c₀.1 t :=
    fun t => (injective_layerEdge f hi₀).extend_apply _ _ t
  have hκ₁ : ∀ t, κ (layerEdge f (Fin.natAdd 4) t) = m.label φ R c₁.1 t := fun t =>
    (extend_apply' _ _ _ fun ⟨u, hu⟩ => layerEdge_castAdd_ne_natAdd f u t hu).trans
      ((injective_layerEdge f hi₁).extend_apply _ _ t)
  have hτ₀ : ∀ t, τ (layerTriangle f (Fin.castAdd 4) t) = c₀.2 t :=
    fun t => (injective_layerTriangle f hi₀).extend_apply _ _ t
  have hτ₁ : ∀ t, τ (layerTriangle f (Fin.natAdd 4) t) = c₁.2 t := fun t =>
    (extend_apply' _ _ _ fun ⟨u, hu⟩ => layerTriangle_castAdd_ne_natAdd f u t hu).trans
      ((injective_layerTriangle f hi₁).extend_apply _ _ t)
  have hsum := rimValue_prismFilling φ hγ hS hD f hC η ε hε p hp₀ hp₁ κ τ c₀ c₁ hκ₀ hκ₁ hτ₀ hτ₁
    σ hw hw'
  -- read off the two factors
  have hbot : ∀ y ∈ bottom, κ y = κ₀ c₀ y := fun y hy => by
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := (mem_endEdges f).1
      ((by decide : bottom ⊆ endEdges) hy)
    · exact (hκ₀ t).trans ((injective_layerEdge f hi₀).extend_apply _ _ t).symm
    · exact absurd hy ((by decide : ∀ a : Fin 4 × Fin 4,
        ((Fin.natAdd 4 a.1).val, (Fin.natAdd 4 a.2).val) ∉ bottom) t.1)
  have htop : ∀ y ∈ top, κ y = κ₁ c₁ y := fun y hy =>
    extend_apply' _ _ _ fun ⟨t, ht⟩ => (by decide : ∀ a : Fin 4 × Fin 4,
      ((Fin.castAdd 4 a.1).val, (Fin.castAdd 4 a.2).val) ∉ top) t.1 (by subst ht; exact hy)
  have htopF : ∀ y ∈ ({(4, 5, 6), (4, 5, 7), (4, 6, 7), (5, 6, 7)} : Finset (ℕ × ℕ × ℕ)),
      τ y = τ₁ c₁ y := fun y hy =>
    extend_apply' _ _ _ fun ⟨t, ht⟩ => (by decide : ∀ a : Fin 4 × Fin 4 × Fin 4,
      ((Fin.castAdd 4 a.1).val, (Fin.castAdd 4 a.2.1).val, (Fin.castAdd 4 a.2.2).val) ∉
        ({(4, 5, 6), (4, 5, 7), (4, 6, 7), (5, 6, 7)} : Finset (ℕ × ℕ × ℕ))) t.1
          (by subst ht; exact hy)
  have hbotF : ∀ y ∈ ({(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)} : Finset (ℕ × ℕ × ℕ)),
      τ y = τ₀ c₀ y := fun y hy => by
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := (mem_endTriangles f).1
      ((by decide : ({(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)} : Finset (ℕ × ℕ × ℕ)) ⊆
        endTriangles) hy)
    · exact (hτ₀ t).trans
        ((injective_layerTriangle f hi₀).extend_apply (fun t => (c₀.2 t : ℕ)) _ t).symm
    · exact absurd hy ((by decide : ∀ a : Fin 4 × Fin 4 × Fin 4,
        ((Fin.natAdd 4 a.1).val, (Fin.natAdd 4 a.2.1).val, (Fin.natAdd 4 a.2.2).val) ∉
          ({(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)} : Finset (ℕ × ℕ × ℕ))) t.1)
  have hcone : coneSum R σ P κ τ = coneSum R σ P (κ₁ c₁) (τ₁ c₁) := by
    simp only [coneSum, htop (4, 5) (by decide), htop (4, 6) (by decide), htop (4, 7) (by decide),
      htop (5, 6) (by decide), htop (5, 7) (by decide), htop (6, 7) (by decide),
      htopF (4, 5, 6) (by decide), htopF (4, 5, 7) (by decide), htopF (4, 6, 7) (by decide),
      htopF (5, 6, 7) (by decide)]
  have hprod : ∏ y ∈ endEdges, R.weight (κ y) =
      (∏ y ∈ bottom, R.weight (κ₀ c₀ y)) * ∏ y ∈ top, R.weight (κ₁ c₁ y) := by
    rw [(by decide : endEdges = bottom ∪ top), Finset.prod_union (by decide),
      Finset.prod_congr rfl fun y hy => congrArg R.weight (hbot y hy),
      Finset.prod_congr rfl fun y hy => congrArg R.weight (htop y hy)]
  have hgw : gradedWeight hS m.T (m.colEquivGraded hγ hS e₀ c₀) ≠ 0 :=
    gradedWeight_ne_zero hS hγ hD m.T _
  have hZ := (RimSystem.rimValue_markFrozen φ hγ hS Z c₀ c₁).symm.trans hsum
  rw [hprod, hcone, hbot (0, 1) (by decide), hbot (0, 2) (by decide), hbot (1, 2) (by decide),
    hbot (2, 3) (by decide), hbot (1, 3) (by decide), hbot (0, 3) (by decide),
    hbotF (1, 2, 3) (by decide), hbotF (0, 2, 3) (by decide), hbotF (0, 1, 3) (by decide),
    hbotF (0, 1, 2) (by decide)] at hZ
  rw [eq_div_iff hgw |>.2 hZ]
  ring

end Value

end FieldTheoryResults.SurgeryHQFT

end
