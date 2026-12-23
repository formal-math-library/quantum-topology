/-
The bigraded Khovanov homology over a commutative ring of link diagrams without crossings and
without closed curves.
-/
import Canon.Lemmas.BarNatan.CrossinglessHomology
import Canon.Lemmas.BarNatan.HomologyPartDegreeOver

/-!
# Khovanov homology over a ring of diagrams without crossings

For a link diagram without crossings, the homology over a commutative ring `R` in degree `0` of
the Khovanov complex has the free `R`-module on the states of the smoothing as a retract, so a
multiple `n` of its identity vanishes only if `n` vanishes in `R`.  If the diagram has no closed
curves either, every class has degree `0`.

## Main results

* `BarNatan.homologyPartOver_eq_top`, `BarNatan.homologyPartOver_eq_bot`: the classes of the
  homogeneous cycles of degree `q` are all classes, or only zero, when this holds for the parts
  of degree `q` of all summands of the chain module.
* `BarNatan.khovanovHomologyPartOver_of_crossingless`: for a diagram without crossings and
  without closed curves, `H^{0,0}` is the whole homology in degree `0` and `H^{0,j}` is zero for
  `j ≠ 0`.
* `BarNatan.intCast_eq_zero_of_zsmul_id_homology_eq_zero`: for a diagram without crossings, a
  multiple `n` of the identity of the homology in degree `0` vanishes only if `n` vanishes in
  `R`.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- Without loops the only state is the empty one, of degree `0`. -/
theorem Smoothing.stateDegree_eq_zero (O : Smoothing 0) [IsEmpty O.Loop] (S : Finset O.Loop) :
    O.stateDegree S = 0 := by
  unfold Smoothing.stateDegree
  rw [Fintype.card_eq_zero, Finset.eq_empty_of_isEmpty S, Finset.card_empty]
  rfl

/-- The module of a smoothing without loops lies in degree `0`. -/
theorem Smoothing.statePartOver_zero_eq_top (O : Smoothing 0) [IsEmpty O.Loop] :
    O.statePartOver R 0 = ⊤ :=
  eq_top_iff.2 fun _ _ S _ => O.stateDegree_eq_zero S

/-- The module of a smoothing without loops has no element of a degree other than `0` but
zero. -/
theorem Smoothing.statePartOver_eq_bot (O : Smoothing 0) [IsEmpty O.Loop] {q : ℤ} (hq : q ≠ 0) :
    O.statePartOver R q = ⊥ := by
  refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot R).2 (funext fun S => ?_)
  by_contra hS
  exact hq ((hv S hS).symm.trans (O.stateDegree_eq_zero S))

/-- An element of a finite direct sum of `R`-modules all of whose components vanish is zero. -/
theorem eq_zero_of_π_eq_zero_over {J : Type} [Fintype J] (f : J → ModuleCat.{0} R)
    (w : (⨁ f : ModuleCat.{0} R)) (hw : ∀ b, (Limits.biproduct.π f b).hom w = 0) : w = 0 := by
  classical
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Limits.biproduct.total (f := f))) w
  rw [hom_sum_apply_over] at h
  refine h.symm.trans (Finset.sum_eq_zero fun b _ => ?_)
  change (Limits.biproduct.ι f b).hom ((Limits.biproduct.π f b).hom w) = 0
  rw [hw b, map_zero]

/-- If the graded modules of all summands of the chain object of a formal complex in degree `i`
lie in degree `q`, every class of the homology over `R` in degree `i` is the class of a
homogeneous cycle of degree `q`. -/
theorem homologyPartOver_eq_top (Ω : Kom (Mat_ (Cob3l 0))) (i q : ℤ)
    (h : ∀ p : (Ω.obj.X i).ι, ((khovanovTQFTOver R).obj ((Ω.obj.X i).X p)).part q = ⊤) :
    homologyPartOver R Ω i q = ⊤ := by
  have h1 : homogeneousChainsOver R Ω i q = ⊤ :=
    eq_top_iff.2 fun z _ => (mem_iInf_comap_π_iff_over R _ _ _).2 fun p => by
      rw [h p]
      exact Submodule.mem_top
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨c, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((tqftComplexOver R Ω).homologyπ i)).1 inferInstance x
  exact Submodule.mem_map_of_mem (Submodule.mem_comap.2 (h1 ▸ Submodule.mem_top))

/-- If the graded modules of all summands of the chain object of a formal complex in degree `i`
have no element of degree `q` but zero, the only class of a homogeneous cycle of degree `q` in
the homology over `R` in degree `i` is zero. -/
theorem homologyPartOver_eq_bot (Ω : Kom (Mat_ (Cob3l 0))) (i q : ℤ)
    (h : ∀ p : (Ω.obj.X i).ι, ((khovanovTQFTOver R).obj ((Ω.obj.X i).X p)).part q = ⊥) :
    homologyPartOver R Ω i q = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨c, hc, rfl⟩
  have hz : ((tqftComplexOver R Ω).iCycles i).hom c = 0 :=
    eq_zero_of_π_eq_zero_over R _ _ fun p => by
      have hp := (mem_iInf_comap_π_iff_over R _ _ _).1 hc p
      rw [h p] at hp
      exact (Submodule.mem_bot R).1 hp
  have hc0 : c = 0 :=
    (ModuleCat.mono_iff_injective ((tqftComplexOver R Ω).iCycles i)).1 inferInstance
      (hz.trans (map_zero _).symm)
  exact (Submodule.mem_bot R).2
    ((congrArg ((tqftComplexOver R Ω).homologyπ i).hom hc0).trans
      (map_zero ((tqftComplexOver R Ω).homologyπ i).hom))

/-- The smoothings of a link diagram without crossings and without closed curves have no
loops. -/
theorem isEmpty_loop_smoothing_of_crossingless (T : OrientedTangleDiagram [])
    (hT : T.numCrossings = 0) (hl : T.arcs.loops = 0) (s : T.State) :
    IsEmpty (T.smoothing s).Loop := by
  have hE : IsEmpty T.Crossing := by
    unfold TangleDiagram.Crossing
    rw [hT]
    infer_instance
  have hS : IsEmpty (T.arcs.SubstLoop fun c =>
      (crossingSmoothing (T.oddOver c) (s c)).toArcDiagram) := by
    refine ⟨fun γ => ?_⟩
    obtain ⟨c, -⟩ := γ
    induction c using Quotient.inductionOn with
    | _ z =>
      rcases z with (q | ⟨c, -⟩) | ⟨c, -⟩
      · exact q.elim0
      · exact isEmptyElim c
      · exact isEmptyElim c
  have hSig : IsEmpty (Σ c : T.Crossing, (crossingSmoothing (T.oddOver c) (s c)).Loop) :=
    ⟨fun x => isEmptyElim x.1⟩
  have hF : IsEmpty (Fin T.arcs.loops) := by
    rw [hl]
    infer_instance
  let eL : (T.smoothing s).Loop ≃ Fin T.arcs.loops := Equiv.sumEmpty _ _
  exact eL.isEmpty

/-- **The empty diagram has its homology in the bidegree `(0, 0)`.**  For a link diagram without
crossings and without closed curves, over every commutative ring `R`, every class of the
homology in degree `0` of the Khovanov complex has the degree `0`, and only zero has another
degree `j`. -/
theorem khovanovHomologyPartOver_of_crossingless (T : OrientedTangleDiagram [])
    (hT : T.numCrossings = 0) (hl : T.arcs.loops = 0) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) :
    khovanovHomologyPartOver R T lo so 0 0 = ⊤ ∧
      ∀ j : ℤ, j ≠ 0 → khovanovHomologyPartOver R T lo so 0 j = ⊥ := by
  have hn : T.numNegative = 0 := T.numNegative_eq_zero hT
  have hp : T.numPositive = 0 := by
    have hE : IsEmpty T.Crossing := by
      unfold TangleDiagram.Crossing
      rw [hT]
      infer_instance
    have h := T.card_crossing_eq
    rw [Fintype.card_eq_zero] at h
    omega
  have hq : ∀ j : ℤ, j - (0 + (T.numPositive : ℤ) - T.numNegative) = j := fun j => by
    rw [hn, hp]
    simp
  unfold khovanovHomologyPartOver
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hq 0]
    refine homologyPartOver_eq_top R _ 0 0 fun p => ?_
    have := isEmpty_loop_smoothing_of_crossingless T hT hl (cubeVertex so T.numNegative 0 p)
    exact Smoothing.statePartOver_zero_eq_top R (T.smoothing (cubeVertex so T.numNegative 0 p))
  · rw [hq j]
    refine homologyPartOver_eq_bot R _ 0 j fun p => ?_
    have := isEmpty_loop_smoothing_of_crossingless T hT hl (cubeVertex so T.numNegative 0 p)
    exact Smoothing.statePartOver_eq_bot R (T.smoothing (cubeVertex so T.numNegative 0 p)) hj

/-- **The homology of a diagram without crossings is faithful over `R`.**  If a multiple `n` of
the identity of the homology over `R` in degree `0` of the Khovanov complex of a link diagram
without crossings vanishes, then `n` vanishes in `R`: the homology has the free `R`-module on the
states of the smoothing as a retract. -/
theorem intCast_eq_zero_of_zsmul_id_homology_eq_zero {X : OrientedTangleDiagram []}
    (hX : X.numCrossings = 0) (lo : LinearOrder X.Crossing) (so : LinearOrder X.State) {n : ℤ}
    (h : n • 𝟙 ((homology (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
      ⟨(toKob 0).obj (khovanovBracket X lo so)⟩) = 0) : (n : R) = 0 := by
  obtain ⟨a, i, p, hip⟩ := exists_retract_homology_of_crossingless
    (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) hX lo so
  have h1 : n • 𝟙 ((khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier).obj
      (Cob3l.of (X.smoothing a))) = 0 := by
    have h2 := congrArg (fun f => i ≫ f ≫ p) h
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      Limits.zero_comp, Limits.comp_zero] at h2
    rw [hip] at h2
    exact h2
  have h3 : (n • (LinearMap.id : (Finset (X.smoothing a).Loop → R) →ₗ[R]
        (Finset (X.smoothing a).Loop → R))) (Pi.single ∅ 1) ∅ =
      (0 : (Finset (X.smoothing a).Loop → R) →ₗ[R] (Finset (X.smoothing a).Loop → R))
        (Pi.single ∅ 1) ∅ :=
    congrArg (fun f : (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier).obj
        (Cob3l.of (X.smoothing a)) ⟶
      (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier).obj
        (Cob3l.of (X.smoothing a)) =>
        f.hom (Pi.single (∅ : Finset (X.smoothing a).Loop) (1 : R)) ∅) h1
  rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.zero_apply, zsmul_one] at h3
  exact h3

end BarNatan
