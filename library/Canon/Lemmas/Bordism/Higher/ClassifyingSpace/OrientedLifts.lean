/-
Bordisms with a structure for a universal orientation and oriented bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.FaceStructures
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.OrientedFamilies
import Canon.Lemmas.Bordism.Higher.ColouredStructureExtension

/-!
# Structures for a universal orientation are orientations

The map from the bordisms with a structure for a universal orientation to the oriented bordisms is a
trivial fibration: structures extend from the boundary of a simplex.  So every level of the `d`-uple
simplicial space of the bordisms with a structure is weakly equivalent to the classifying space of
the groupoid of oriented bordisms.

## Main results

* `HigherBord.PBordStr.hasLiftingProperty_toOriented`
* `HigherBord.PBordStr.isWeakEquivalence_toOriented_toDiag`
-/

open Bundle CategoryTheory HigherCat Opposite Simplicial Set Topology
open AdditionalLemmas.SegalCompletion (toDiag isWeakEquivalence_toDiag)

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] {ω : ∀ x, (Fin n → E x) → SignType}

/-- The structured families on the faces of a boundary agree over the intersections. -/
theorem PBordStr.mem_of_boundary {K : (Fin d → SimplexCategory)ᵒᵖ}
    (f : (∂Δ[l + 1] : SSet.{0}) ⟶ (PBordStr (EuclideanSpace ℝ (Fin n)) E n d).obj K)
    (i j : Fin (l + 2)) (z : GraphInf (EuclideanSpace ℝ (Fin n)) E d (l + 1))
    (hi : z.1.1.2.2.1 i = 0) (hj : z.1.1.2.2.1 j = 0)
    (hz : GraphInf.map (Function.invFun i.succAbove) z ∈
      (SSet.yonedaEquiv (SSet.boundary.ι i ≫ f)).1.2) :
    GraphInf.map (Function.invFun j.succAbove) z ∈
      (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).1.2 := by
  let Z := Set (((ℕ → ℝ) × (Fin d → ℝ)) × ((ℕ → ℝ) × (Fin d → ℝ)) ×
    TotalSpace (EuclideanSpace ℝ (Fin n)) E)
  let _ : TopologicalSpace Z := ⊤
  let φ : (PBordStr (EuclideanSpace ℝ (Fin n)) E n d).obj K ⟶
      ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop Z :=
    { app := fun L ↦ TypeCat.ofHom fun G ↦
        ⟨fun s ↦ {w | (((w.1.1, w.1.2, s), w.2.1), w.2.2) ∈ G.1.2}, continuous_top⟩
      naturality := fun L L' f ↦ rfl }
  exact (Set.ext_iff.1 (CobordismLurie.SpaceModel.faceProj_eq_of_boundary (f ≫ φ) _ (fun _ ↦ rfl)
    i j z.1.1.2.2 hi hj) ((z.1.1.1, z.1.1.2.1), z.1.2, z.2)).1 hz

/-- **Orientations lift to structures for a universal orientation.** -/
theorem PBordStr.hasLiftingProperty_toOriented (hω : IsUniversalOrientation ω)
    (K : (Fin d → SimplexCategory)ᵒᵖ) (m : ℕ) :
    HasLiftingProperty (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).ι
      (PBordStr.toOriented (d := d) hω K) := by
  refine ⟨fun {f b} sq => ?_⟩
  let P : (orientedKind n fun i => (K.unop i).len).Chain 0 m := SSet.yonedaEquiv b
  obtain _ | l := m
  · obtain ⟨R, σ, s, -, hs, hI, hG⟩ := exists_inclGraph P 0
    have h₀ : ∀ x : σ.M, ¬ ∃ i, x.1.2.2.1 i = 0 := by
      rintro x ⟨j, hj⟩
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      exact zero_ne_one (hj.symm.trans ((Fin.sum_univ_one _).symm.trans x.1.2.2.2))
    have := fun x => (hasCubeLifts_structurePoint hω hs).nonempty x
    obtain ⟨τ, rfl, hτ, -⟩ := exists_extend_of_mem_structureSpace hω hs
      (g := fun x => (this x).some.1.2) (fun x hx => (h₀ x hx).elim) fun x hx => (h₀ x hx).elim
    let T : ((PBordStr (EuclideanSpace ℝ (Fin n)) E n d).obj K) _⦋0⦌ :=
      ⟨(τ.I, τ.graphInf), R, τ, rfl, rfl⟩
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm T, SSet.boundary.hom_ext₀, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply T)).trans ?_
    refine Subtype.ext (Prod.ext hI ((signGraph_graphInf ω τ).trans (Eq.trans ?_ hG)))
    exact congrArg inclGraph (funext fun q => hτ q q.2)
  · let a (j : Fin (l + 2)) : StableStrSimplex (EuclideanSpace ℝ (Fin n)) E n d
        (fun i => (K.unop i).len) l := SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
    have ha : ∀ j, StableStrSimplex.toOriented hω (a j) = P.spatial j.succAbove := fun j => by
      have h := CobordismProgram.StrictLifts.yonedaEquiv_boundary_ι b j
      rw [← sq.w, ← Category.assoc, SSet.yonedaEquiv_comp] at h
      exact h
    choose r ρ₀ hI₀ hG₀ using fun j => (a j).2
    obtain ⟨R, σ, s, hR, hs, hI, hG⟩ := exists_inclGraph P (Finset.univ.sup r)
    choose ρ hρI hρG using fun j =>
      (ρ₀ j).exists_graphInf_eq ((Finset.le_sup (Finset.mem_univ j)).trans hR)
    replace hρI := fun j => (hρI j).trans (hI₀ j)
    replace hρG := fun j => (hρG j).trans (hG₀ j)
    have key : ∀ j q y, (∃ hq, (ρ j).sign ω ⟨q, hq⟩ = y) ↔
        ∃ hq, s ⟨(Total.map j.succAbove q.1, q.2), hq⟩ = y := fun j q y => by
      have h : inclGraph ((ρ j).sign ω) = (P.spatial j.succAbove).1.2 := by
        rw [← signGraph_graphInf, hρG, ← ha]
        rfl
      rw [← mem_inclGraph_iff, h, ← mem_inclGraph_iff (f := s), hG]
      rfl
    have hM : ∀ j, (ρ j).toPBordSimplex = σ.spatial j.succAbove := fun j => by
      refine PBordSimplex.ext ((hρI j).trans ?_) (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · exact (congrArg (fun c => c.1.1) (ha j)).trans
          (funext fun i => congrArg (fun I => (I i).spatial j.succAbove) hI.symm)
      · exact ((key j (x, 0) _).1 ⟨⟨hx, fun _ => zero_mem _⟩, rfl⟩).1.1
      · exact ((key j (x, 0) _).2 ⟨⟨hx, fun _ => zero_mem _⟩, rfl⟩).1.1
    have hij : ∀ i j x v, x.2.2.1 i = 0 → x.2.2.1 j = 0 → ∀ hi hj,
        (ρ i).total ⟨(Total.faceProj i x, v), hi⟩ = (ρ j).total ⟨(Total.faceProj j x, v), hj⟩ :=
      fun i j x v hi hj hi' hj' => by
        have h := PBordStr.mem_of_boundary f i j ((x.toInf, PointInf.extend R d v),
          (ρ i).total ⟨(Total.faceProj i x, v), hi'⟩) hi hj ((hρG i).le ⟨⟨_, hi'⟩, rfl⟩)
        exact ((StructureExtension.mem_graphInf_iff (ρ j) (Total.faceProj j x, v) _).1
          ((hρG j).ge h)).2.symm
    obtain ⟨τ, rfl, hτ, hτρ⟩ := exists_extend_faces hω hs hM
      (fun j q hq hq' => ((key j q _).2 ⟨hq', rfl⟩).2) hij
    let T : ((PBordStr (EuclideanSpace ℝ (Fin n)) E n d).obj K) _⦋l + 1⦌ :=
      ⟨(τ.I, τ.graphInf), R, τ, rfl, rfl⟩
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm T, SSet.boundary.hom_ext fun j => ?_, ?_⟩ <;>
      apply SSet.yonedaEquiv.injective
    · refine (CobordismProgram.StrictLifts.yonedaEquiv_boundary_ι _ j).trans ((congrArg _
        (SSet.yonedaEquiv.apply_symm_apply T)).trans (Subtype.ext (Prod.ext ?_ ?_)))
      · exact (congrArg (fun ρ => ρ.I) (hτρ j)).trans (hρI j)
      · exact (τ.graphInf_spatial j.succAbove).symm.trans
          ((congrArg StrSimplex.graphInf (hτρ j)).trans (hρG j))
    · rw [SSet.yonedaEquiv_comp]
      refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply T)).trans ?_
      refine Subtype.ext (Prod.ext hI ((signGraph_graphInf ω τ).trans (Eq.trans ?_ hG)))
      exact congrArg inclGraph (funext fun q => hτ q q.2)

/-- **Structures for a universal orientation are orientations**: the space of bordisms with a
structure is weakly equivalent to the space of oriented bordisms. -/
theorem PBordStr.isWeakEquivalence_toOriented (hω : IsUniversalOrientation ω)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (PBordStr.toOriented (d := d) hω K) := by
  obtain ⟨s, hs, ⟨H⟩⟩ := InfinityCat.exists_section_of_hasLiftingProperty_boundary _
    (hasLiftingProperty_toOriented hω K)
  exact isWeakEquivalence_of_homotopyInverse _ s (HomotopyClass.mk_eq_of_homotopy H)
    (congrArg HomotopyClass.mk hs)

/-- **The spaces of embedded oriented bordisms are classifying spaces**: every level of the `d`-uple
simplicial space of bordisms with a structure for a universal orientation is weakly equivalent to
the classifying space of the groupoid of oriented bordisms and of the diffeomorphisms that keep the
orientation and the parts over the intervals. -/
theorem PBordStr.isWeakEquivalence_toOriented_toDiag (hω : IsUniversalOrientation ω)
    (K : (Fin d → SimplexCategory)ᵒᵖ) : IsWeakEquivalence
      (PBordStr.toOriented (d := d) hω K ≫ toDiag.app (orientedKind n _).nerve) :=
  (isWeakEquivalence_toOriented hω K).comp
    (isWeakEquivalence_toDiag fun N => (orientedKind n _).isWeakEquivalence_nerve_map N)

end HigherBord
