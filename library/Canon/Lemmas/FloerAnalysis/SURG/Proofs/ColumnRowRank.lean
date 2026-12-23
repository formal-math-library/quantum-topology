/-
The column and the row of the knot complex of a diagram of a knot in the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.INV.MovedDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.GoodPaths
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SquareZeroPath
import Canon.Lemmas.FloerAnalysis.SURG.KnotRow
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.RankInputs
import Canon.Lemmas.FloerAnalysis.SURG.WindingAssembly

/-!
# The column and the row of a knot complex of the three-sphere

On a doubly pointed diagram of a knot in the three-sphere the column of the full knot complex is
the hat complex of the diagram with the basepoint `w`, and the row is that of the diagram with
the basepoint `z`.  Both are diagrams of the three-sphere with one basepoint, so for a generic
path both subquotients have rank one, given invariance along moves and moves connecting diagrams.

## Main definitions

* `FloerAnalysis.Surgery.secondPointed`: the diagram with the second basepoint as basepoint.

## Main results

* `FloerAnalysis.Surgery.regionRank_column_row_eq_one`: for pointed diagrams.
* `FloerAnalysis.Surgery.regionRank_column_row_eq_one_data`: for diagrams with analytic data.
-/

open Set Function HeegaardFloer KnotFloer Finsupp
open scoped Manifold ContDiff ENNReal

open Metric (sphere)

noncomputable section

namespace FloerAnalysis.Surgery

section SecondPointed

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram} {z : Fin D.k → D.Surface}
  {K : Knot.Link (𝓡 3) M 1}

/-- The second basepoints of a diagram of a knot satisfy what is asked of the first. -/
theorem secondPointed_fields (h : D.IsKnotDiagramOf o z K) :
    Injective z ∧ (∀ m, z m ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) ∧
      (∀ p ∉ ⋃ i, range (D.lower i),
        ∃! m, z m ∈ connectedComponentIn (⋃ i, range (D.lower i))ᶜ p) ∧
      ∀ p ∉ ⋃ j, range (D.upper j),
        ∃! m, z m ∈ connectedComponentIn (⋃ j, range (D.upper j))ᶜ p := by
  obtain ⟨H₁, H₂, ι, hc, hK⟩ := h
  have hcast : Surjective (Fin.cast D.genus_add_k_sub_one) :=
    (finCongr D.genus_add_k_sub_one).surjective
  let Z := PointedDiagram.ofComplex (a := fun i => D.lower (Fin.cast D.genus_add_k_sub_one i))
    (b := fun i => D.upper (Fin.cast D.genus_add_k_sub_one i)) (w' := z)
    ({ hc with isPointed := hK.isPointed.2 } :
      HeegaardFloer.IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
        (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
        (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ z) ι)
    (D.genus_add_k_sub_one ▸ D.d_pos) (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl
  have hl : (⋃ i, range (D.lower (Fin.cast D.genus_add_k_sub_one i))) = ⋃ i, range (D.lower i) :=
    hcast.iUnion_comp fun i => range (D.lower i)
  have hu : (⋃ i, range (D.upper (Fin.cast D.genus_add_k_sub_one i))) = ⋃ i, range (D.upper i) :=
    hcast.iUnion_comp fun i => range (D.upper i)
  exact ⟨Z.w_injective, hl ▸ hu ▸ Z.w_notMem, hl ▸ Z.lower_component, hu ▸ Z.upper_component⟩

/-- A doubly pointed diagram of a knot with its second basepoints as basepoints. -/
@[reducible] def secondPointed (h : D.IsKnotDiagramOf o z K) : PointedDiagram :=
  { D with
    w := z
    w_injective := (secondPointed_fields h).1
    w_notMem := (secondPointed_fields h).2.1
    lower_component := (secondPointed_fields h).2.2.1
    upper_component := (secondPointed_fields h).2.2.2 }

/-- With the second basepoints it is still a diagram of the manifold. -/
theorem isDiagramOf_secondPointed (h : D.IsKnotDiagramOf o z K) :
    (secondPointed h).IsDiagramOf o := by
  obtain ⟨H₁, H₂, ι, hc, hK⟩ := id h
  exact ⟨H₁, H₂, ι, { hc with isPointed := hK.isPointed.2 }⟩

end SecondPointed

variable (I : BP.MoveInputs)
  (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 →
    D.IsDiagramOf (Manifold.sphereOrientation 3) → D'.IsDiagramOf (Manifold.sphereOrientation 3) →
    D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

include I hjoin

/-- **The column and the row have rank one.**  For a generic path every knot complex of a doubly
pointed diagram of a knot in the three-sphere, with the minus differential and its gradings, has
column and row of rank one. -/
theorem regionRank_column_row_eq_one {D : PointedDiagram} (hk : D.k = 1)
    {z : Fin D.k → D.Surface} (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K)
    (A : AnalyticData D) (m : Fin D.k) :
    A.HoldsForGenericPath fun J => ∀ C : KnotComplex D.Generator,
      C.differential =
        minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w m) J →
      IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w m) (fun _ => z m) J id
        C.maslov (fun x _ => (C.alexander x : ℚ)) →
      regionRank (infinityDifferential C.differential) C.alexander {p : ℤ × ℤ | p.1 = 0} = 1 ∧
        regionRank (infinityDifferential C.differential) C.alexander {p : ℤ × ℤ | p.2 = 0} = 1 := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨H₁, H₂, ι, hc, -⟩ := id hK
  have hD : D.IsDiagramOf (Manifold.sphereOrientation 3) := ⟨H₁, H₂, ι, hc⟩
  have hnull := fun f hf => hD.eq_zero_of_forall_isNull hk Diag.isNull_sphere_three (φ := f) hf
  -- the diagram with the basepoint `z`, moved to a marked point of its region
  let Z := secondPointed hK
  obtain ⟨w', hwmem, hw'⟩ := Grid.exists_marked_mem_region Z
    ⟨A.marked, A.nearDiagonal, A.metric, A.isData, A.meetsEveryRegion⟩
  let A' : AnalyticData (Grid.moveBasepoints Z w' hw') :=
    ⟨⟨A.marked, A.nearDiagonal, A.metric, A.isData, A.meetsEveryRegion⟩,
      A.disjoint_closure, hwmem⟩
  have hZ : (Grid.moveBasepoints Z w' hw').IsDiagramOf (Manifold.sphereOrientation 3) :=
    INV.isDiagramOf_moveBasepoints (isDiagramOf_secondPointed hK) hw'
  have h₁ := isHatRank_sphere I _ hjoin D hk hD
    (hD.isAdmissible_of_forall_isNull hk Diag.isNull_sphere_three) A
  have h₂ := isHatRank_sphere I _ hjoin (Grid.moveBasepoints Z w' hw') hk hZ
    (hZ.isAdmissible_of_forall_isNull hk Diag.isNull_sphere_three) A'
  obtain ⟨G, hG, hd, h⟩ := A.holdsForGenericPath_forall (ι := Fin 3)
    (P := ![fun J => DoublyPointed.IsGood ⟨D, m, hk, z m⟩ A J,
      fun J => Module.finrank (ZMod 2)
        (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J) = 1,
      fun J => Module.finrank (ZMod 2) (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper)
        (Grid.moveBasepoints Z w' hw').w J) = 1])
    fun i => by
      fin_cases i
      exacts [DoublyPointed.holdsForGenericPath_isGood ⟨D, m, hk, z m⟩ A, h₁, h₂]
  refine ⟨G, hG, hd, fun J hJ C hC hgr => ?_⟩
  obtain ⟨hpath, hreg⟩ : DoublyPointed.IsGood ⟨D, m, hk, z m⟩ A J.1 := h J hJ 0
  have hw1 : Module.finrank (ZMod 2)
      (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J.1) = 1 := h J hJ 1
  have hz1 : Module.finrank (ZMod 2) (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper)
      (Grid.moveBasepoints Z w' hw').w J.1) = 1 := h J hJ 2
  have : Finite D.Generator := D.finite_generator
  refine ⟨?_, ?_⟩
  · have e : constantPart C.differential = D.hatDifferential J.1 :=
      (congrArg constantPart hC).trans ((Grid.constantPart_minusDifferential_eq hgr.1).trans
        (Grid.hatDifferential_eq_one (J := J.1) m).symm)
    have e' := INV.hatFloerHomology_diagram_eq D J.1
    refine (regionRank_column_eq_constantPart C).trans (Eq.trans ?_ hw1)
    exact congrArg (fun V : ModuleCat (ZMod 2) => Module.finrank (ZMod 2) V) ((congrArg differentialHomology e).trans e'.symm)
  · have : Subsingleton (Fin Z.k) := ‹Subsingleton (Fin D.k)›
    have e := (INV.hatFloerHomology_diagram_eq (Grid.moveBasepoints Z w' hw') J.1).trans
      (congrArg differentialHomology (Grid.hatDifferential_moveBasepoints Z w' hw' J.1))
    refine (regionRank_row_eq C (d := Z.hatDifferential J.1) fun x y => ?_).trans
      (Eq.trans (congrArg (fun V : ModuleCat (ZMod 2) => Module.finrank (ZMod 2) V) e.symm) hz1)
    refine Eq.trans ?_ (congrArg (fun d => d (single x 1) y)
      (Grid.hatDifferential_eq_one (D := Z) (J := J.1) m)).symm
    rw [hC]
    have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
        torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
    have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    refine infinityDifferential_row_eq SymmetricProductSpace.mk _ _ _ _ J.1 C.alexander 0 x y ?_ ?_
    · refine A.finite_indexOneDiscs_of_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top
        hpath hreg m (M := C.maslov) (fun x y φ μ n hμ hn => ?_) hnull x y
      simpa [maslovDifference] using (hgr.1 x y φ μ (fun _ => n) hμ fun _ => hn).symm
    · intro φ _ ⟨⟨_, u, hu, rfl⟩⟩
      obtain ⟨f, hf⟩ := exists_isDomain φ
      have hzoff : z m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := Z.w_notMem m
      refine ⟨f (D.w m), f (z m), GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hpath hu
        (D.w_notMem m) ((hf _ (D.w_notMem m) _).2 rfl), hf _ (D.w_notMem m), hf _ hzoff, ?_⟩
      have := hgr.2.1 x y φ 0 (fun _ => f (D.w m)) (fun _ => f (z m))
        (fun _ _ => (hf _ (D.w_notMem m) _).2 rfl) fun _ _ => (hf _ hzoff _).2 rfl
      simp [alexanderDifference, Finset.filter_true_of_mem] at this
      exact_mod_cast this.symm

/-- **The column and the row for diagrams with analytic data.**  They have rank one for a generic
path of the data of the pointed diagram, so `exists_forall_hookRank_eq_one` applies. -/
theorem regionRank_column_row_eq_one_data {D : MinusLaws.SphereDiagram} {z : D.Surface}
    (hg : 0 < D.genus) (hK : MinusLaws.IsDiagramOfKnot D z K) :
    (AnalyticBridge.data D (show 0 < D.genus + 1 - 1 by omega)).HoldsForGenericPath
      fun J : D.StructurePath => ∀ C : KnotComplex D.Generator,
        C.differential = MinusLaws.knotDifferential D J →
        MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ)) →
          regionRank (infinityDifferential C.differential) C.alexander {p : ℤ × ℤ | p.1 = 0} = 1 ∧
            regionRank (infinityDifferential C.differential) C.alexander
              {p : ℤ × ℤ | p.2 = 0} = 1 :=
  regionRank_column_row_eq_one I hjoin rfl
    (AnalyticBridge.isKnotDiagramOf_pointed D (by omega) hK)
    (AnalyticBridge.data D (by omega)) (0 : Fin 1)

end FloerAnalysis.Surgery

end
