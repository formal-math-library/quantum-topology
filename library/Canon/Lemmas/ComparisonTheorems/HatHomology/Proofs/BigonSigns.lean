/-
The two bigons of a finger have opposite signs.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateTriples
import Canon.Lemmas.FloerApplications.Signs.Lens.Proofs.LensPolygons
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerAnalysis.BP.FingerModel

/-!
# Signs of the bigons of a finger

In a finger model the half moon and the finger are bigons from one common point of the new circles
to the other, next to every generator of the smaller diagram.  A coordinate system of orientations
gives their discs opposite signs, so that they cancel in the differential when neither is blocked.

## Main results

* `ComparisonTheorems.HatHomology.exists_system_bigons`: the system of orientations.
-/

open Set Function HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Orientation FloerAnalysis.Stab FarFloer FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ : D.Surface}

/-- **The half moon and the finger have opposite signs** next to every generator of the smaller
diagram, for some system of orientations. -/
theorem exists_system_bigons (hm : P.IsFingerModel H V L j x₀ y₀)
    (hbigon : ∀ t : D.Generator, ∀ E ∈ ({H, V} : Set (Set D.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (E.indicator 1))
    (hχ : ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface, closure H ∪ closure V ⊆ χ.source)
    (hHV : closure H ∩ closure V ⊆ range P.a ∩ range P.b)
    (A : Based.AnalyticData (toBasedDiagram P.addPair)) :
    ∃ o : Based.Systems A, ∀ t : D.Generator,
      Sutured.polygonSign A o (P.generatorEquiv (t, ⟨x₀, hm.mem_inter.1⟩))
          (P.generatorEquiv (t, ⟨y₀, hm.mem_inter.2⟩)) (H.indicator 1) =
        -Sutured.polygonSign A o (P.generatorEquiv (t, ⟨x₀, hm.mem_inter.1⟩))
          (P.generatorEquiv (t, ⟨y₀, hm.mem_inter.2⟩)) (V.indicator 1) := by
  let A' : AnalyticData P.addPair := { A with }
  obtain ⟨o, ho⟩ := exists_isCoordinateSystem P.addPair.isCurveFamily_lower
    P.addPair.isCurveFamily_upper P.addPair.crosses P.addPair.contMDiff_lower
    P.addPair.contMDiff_upper
  refine ⟨restrictPaths o fun _ hJ => isTamedPath_of_isPath (A := A') hJ, fun t => ?_⟩
  obtain ⟨Q, hQ⟩ := mk_surjective (t : SymmetricProductSpace D.Surface D.d)
  set E : Bool → Set D.Surface := fun s => bif s then V else H with hE
  have hmem : ∀ s, E s ∈ ({H, V} : Set (Set D.Surface)) := fun s => by cases s <;> simp [hE]
  have hopen : ∀ s, IsOpen (E s) := fun s => by
    cases s
    exacts [hm.isOpen_half, hm.isOpen_finger]
  have hfr : ∀ s, frontier (E s) ⊆ range P.a ∪ range P.b := fun s => by
    cases s
    exacts [hm.frontier_half, hm.frontier_finger]
  have hclass : ∀ s, HasClass P.addPair
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) ((E s).indicator 1) 1 :=
    fun s => by
      cases s
      exacts [hm.half t, hm.finger t]
  choose φ hφ hμ using hclass
  -- the points of the smaller generator are off the closed bigons
  have hoff : ∀ s k, Q k ∉ closure (E s) := fun s k hk => by
    have hpt : Q k ∈ points (t : SymmetricProductSpace D.Surface D.d) :=
      hQ ▸ mem_points_mk.2 ⟨k, rfl⟩
    rw [closure_eq_self_union_frontier] at hk
    rcases hk with hk | hk
    · refine (hbigon t _ (hmem s)).2.2.2.2.2 (Q k) (Or.inl ?_) (mem_interior.2
        ⟨E s, ((Based.Cells.cellPair (toBasedDiagram P.addPair)).dense_off.open_subset_closure_inter
          (hopen s)).trans (closure_mono fun r hr => ⟨hr.2, indicator_of_mem hr.1 1⟩), hopen s, hk⟩)
      rw [points_appendPoint]
      exact Multiset.mem_cons_of_mem hpt
    · rcases hfr s hk with h | h
      · exact FloerAnalysis.notMem_points_of_mem_torus
          (fun i hi => disjoint_left.1 (P.a_disjoint i) h hi) t.2.1 hpt
      · exact FloerAnalysis.notMem_points_of_mem_torus
          (fun i hi => disjoint_left.1 (P.b_disjoint i) h hi) t.2.2 hpt
  obtain ⟨χ, hχ, hχs⟩ := hχ
  refine polygonSign_bigons (D := P.addPair) (x := P.generatorEquiv (t, ⟨x₀, hm.mem_inter.1⟩))
    (y := P.generatorEquiv (t, ⟨y₀, hm.mem_inter.2⟩)) (i := 0) A' ho
    (fun h => hm.ne (congrArg (fun z => (z.2 : D.Surface)) (P.generatorEquiv.injective h)))
    (Q := Fin.cons x₀ Q)
    ((appendPoint_mk Q x₀).symm.trans (congrArg (fun z => appendPoint (z, x₀)) hQ))
    (L := fun s => closure (E s)) (fun _ => isClosed_closure)
    (fun s => ⟨χ, hχ, Subset.trans ?_ hχs⟩) (fun s k hk => ?_) (p := x₀) (q := y₀)
    (fun r _ h h' => hm.range_inter.le (hHV ⟨h', h⟩)) hφ hμ (fun s => Or.inl (hbigon t _ (hmem s)))
    (fun s r _ h => subset_closure (by_contra fun hr => h (indicator_of_notMem hr 1))) _
  · cases s
    exacts [subset_union_left, subset_union_right]
  · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hk
    exact hoff s l

end ComparisonTheorems.HatHomology

end
