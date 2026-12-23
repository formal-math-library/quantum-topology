/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Orientation
import Canon.Bordism.BordismFamily.Sanity
import Canon.KTheory.CliffordTwisting.Sanity
import Canon.Lemmas.KTheory.CliffordTwistingIso
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.SingularHomology.SphereSquareCircle
import Canon.Bordism.Cylinder
import Mathlib.Topology.Homotopy.Contractible

/-!
# Tests for the twisting of a family of surfaces

The twisting does not depend on the Euclidean structure, and a family with a single chart has
one.  The cylinder over the circle has odd cohomology of rank one, which squares to `-1` in the
twisting.  Rescaling the frames over one arc gives frames of the same bundle which are no
Euclidean structure.  For two discs exchanged around a loop
(Example 4.3 of Freed, Hopkins and Teleman) it is a bundle of Clifford algebras of `ℝ²` with the
positive form, and it is not trivial.
-/

noncomputable section

open AlgebraicTopology
open scoped TensorProduct

namespace BordismB.BordismFamily

/-- The twisting does not depend on the Euclidean structure. -/
theorem kTwisting_iso {S : Type} [TopologicalSpace S] (F : BordismFamily S 1)
    {h : F.IsCohomologyFlat} (g g' : F.CohomologyMetric h) :
    Nonempty (KTheory.GradedAlgebraBundle.Iso (F.kTwisting g) (F.kTwisting g')) :=
  (g.isCompatible_even.trans g'.isCompatible_even.symm).nonempty_iso_cliffordTwisting
    (g.isCompatible_odd.trans g'.isCompatible_odd.symm) _ _ _ _

/-- Over `s` the twisting has rank `2 ^ (b₀ + b₂ + b₁)`: it is the Clifford algebra of the whole
cohomology, even and odd. -/
theorem finrank_kTwisting {S : Type} [TopologicalSpace S] (F : BordismFamily S 1)
    {h : F.IsCohomologyFlat} (g : F.CohomologyMetric h) (c : g.even.Chart) (d : g.odd.Chart)
    (s : S) (hs : s ∈ g.even.dom c) (hd : s ∈ g.odd.dom d) :
    Module.finrank ℂ ((F.kTwisting g).fiber s).carrier = 2 ^ (g.even.rank c + g.odd.rank d) :=
  KTheory.finrank_cliffordTwisting_fiber g.isOrthogonal_even g.isOrthogonal_odd hs hd

/-- The flat atlases are flat. -/
theorem isFlat_evenAtlas {S : Type} [TopologicalSpace S] {F : BordismFamily S 1}
    (h : F.IsCohomologyFlat) : (evenAtlas h).IsFlat := by
  intro c c' v
  have := finite_even h c
  have := finite_even h c'
  let x := (Module.finBasis ℝ (singularCohomologyB ℝ (F.model c).carrier ℝ 0 ×
    singularCohomologyB ℝ (F.model c).carrier ℝ 2)).equivFun.symm v
  let sw : ↥(F.dom c ∩ F.dom c') → ↥(F.dom c' ∩ F.dom c) := fun s => ⟨s.1, s.2.2, s.2.1⟩
  have hsw : Continuous sw := continuous_subtype_val.subtype_mk _
  have key := (((h.isLocallyConstant c' c 0 x.1).comp_continuous hsw).prodMk
    ((h.isLocallyConstant c' c 2 x.2).comp_continuous hsw)).comp
      (Module.finBasis ℝ (singularCohomologyB ℝ (F.model c').carrier ℝ 0 ×
        singularCohomologyB ℝ (F.model c').carrier ℝ 2)).equivFun
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun y => ?_
  filter_upwards [key.eventually_eq y] with z hz
  have e : ∀ s : ↥(F.dom c ∩ F.dom c'), ((evenAtlas h).frame c' s.1 s.2.2).symm
      ((evenAtlas h).frame c s.1 s.2.1 v) = (Module.finBasis ℝ
        (singularCohomologyB ℝ (F.model c').carrier ℝ 0 ×
          singularCohomologyB ℝ (F.model c').carrier ℝ 2)).equivFun
        (singularCohomologyB.map ℝ ℝ 0 (F.transition c' c (sw s)) x.1,
          singularCohomologyB.map ℝ ℝ 2 (F.transition c' c (sw s)) x.2) := fun s => by
    exact congrArg (Module.finBasis ℝ (singularCohomologyB ℝ (F.model c').carrier ℝ 0 ×
      singularCohomologyB ℝ (F.model c').carrier ℝ 2)).equivFun
        (Prod.ext (F.cohomologyEquiv_symm_apply 0 c c' s x.1)
          (F.cohomologyEquiv_symm_apply 2 c c' s x.2))
  exact (e z).trans (hz.trans (e y).symm)

/-- Even classes square to their squared length and odd classes to its negative. -/
theorem kTwisting_ι_sq {S : Type} [TopologicalSpace S] (F : BordismFamily S 1)
    {h : F.IsCohomologyFlat} (g : F.CohomologyMetric h) {c : g.even.Chart} {d : g.odd.Chart}
    {s : S} (hs : s ∈ g.even.dom c) (hd : s ∈ g.odd.dom d) (v : Fin (g.even.rank c) → ℝ)
    (w : Fin (g.odd.rank d) → ℝ) :
    let ι := CliffordAlgebra.ι ((KTheory.LinearAtlas.virtualForm g.even g.odd s).baseChange ℂ)
    ι (1 ⊗ₜ (g.even.frame c s hs v, 0)) * ι (1 ⊗ₜ (g.even.frame c s hs v, 0)) =
        algebraMap ℂ ((F.kTwisting g).fiber s).carrier ((∑ i, v i ^ 2 : ℝ) : ℂ) ∧
      ι (1 ⊗ₜ (0, g.odd.frame d s hd w)) * ι (1 ⊗ₜ (0, g.odd.frame d s hd w)) =
        algebraMap ℂ ((F.kTwisting g).fiber s).carrier ((-∑ i, w i ^ 2 : ℝ) : ℂ) :=
  KTheory.cliffordTwisting_ι_sq g.isOrthogonal_even g.isOrthogonal_odd hs hd v w

/-- Two Euclidean structures give the same bundle of even cohomology. -/
theorem isCompatible_even_even {S : Type} [TopologicalSpace S] {F : BordismFamily S 1}
    {h : F.IsCohomologyFlat} (g g' : F.CohomologyMetric h) : g.even.IsCompatible g'.even :=
  g.isCompatible_even.trans g'.isCompatible_even.symm

/-- An atlas that differs from one with the same charts by fixed automorphisms of the coordinates
is compatible with it. -/
theorem isCompatible_of_forall_frame {S : Type} [TopologicalSpace S] {P : S → Type}
    [∀ s, AddCommGroup (P s)] [∀ s, Module ℝ (P s)] {A B : KTheory.LinearAtlas P}
    (e : A.Chart → B.Chart) (hd : ∀ c, A.dom c = B.dom (e c))
    (L : ∀ c, (Fin (A.rank c) → ℝ) ≃ₗ[ℝ] (Fin (B.rank (e c)) → ℝ))
    (hL : ∀ c s hs v, A.frame c s hs v = B.frame (e c) s ((hd c).subset hs) (L c v)) :
    A.IsCompatible B := by
  constructor
  · intro c c' v
    refine ((B.continuous_transition (e c) c' (L c v)).comp (continuous_subtype_val.subtype_mk
      fun s : ↥(A.dom c ∩ B.dom c') => ⟨(hd c).subset s.2.1, s.2.2⟩)).congr fun s => ?_
    rw [hL]
    rfl
  · intro c c' v
    refine ((LinearMap.continuous_of_finiteDimensional (L c').symm.toLinearMap).comp
      ((B.continuous_transition c (e c') v).comp (continuous_subtype_val.subtype_mk
        fun s : ↥(B.dom c ∩ A.dom c') => ⟨s.2.1, (hd c').subset s.2.2⟩))).congr fun s => ?_
    apply (A.frame c' s.1 s.2.2).injective
    rw [(A.frame c' s.1 s.2.2).apply_symm_apply, hL]
    simp

end BordismB.BordismFamily

namespace BordismB

open KTheory

/-- The even cohomology of two discs, in the coordinates given by the two discs. -/
def evenEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] singularCohomologyB ℝ twoDiscs.carrier ℝ 0 ×
    singularCohomologyB ℝ twoDiscs.carrier ℝ 2 :=
  haveI : Unique (singularCohomologyB ℝ twoDiscs.carrier ℝ 2) :=
    haveI := subsingleton_cohomology_twoDiscs two_ne_zero
    uniqueOfSubsingleton 0
  degreeZeroEquiv.symm.trans (LinearEquiv.prodUnique (R := ℝ)).symm

/-- The change of trivialisations of the exchanged discs at a point, on the even cohomology. -/
theorem evenEquiv_transition (c c' : Bool) (s : ↥(FourPointCircle.arc c ∩ FourPointCircle.arc c'))
    (v : Fin 2 → ℝ) (i : Fin 2) :
    evenEquiv.symm
        ((singularCohomologyB.map ℝ ℝ 0 (swapDiscs.transition c' c ⟨s.1, s.2.2, s.2.1⟩)
            (evenEquiv v).1),
          (singularCohomologyB.map ℝ ℝ 2 (swapDiscs.transition c' c ⟨s.1, s.2.2, s.2.1⟩)
            (evenEquiv v).2)) i =
      v (if ((c && s.1.isOpenPoint && s.1.index) == (c' && s.1.isOpenPoint && s.1.index)) then i
        else Equiv.swap 0 1 i) := by
  have hv : degreeZeroEquiv (evenEquiv v).1 = v := degreeZeroEquiv.apply_symm_apply v
  change degreeZeroEquiv (singularCohomologyB.map ℝ ℝ 0 _ (evenEquiv v).1) i = _
  obtain ⟨t, ht, ht'⟩ := s
  change degreeZeroEquiv (singularCohomologyB.map ℝ ℝ 0 ⟨fun x =>
      (swapTriv c t).toDiffeo ((swapTriv c' t).toDiffeo.symm x), _⟩ (evenEquiv v).1) i = _
  rcases hc : (c && t.isOpenPoint && t.index) <;> rcases hc' : (c' && t.isOpenPoint && t.index) <;>
    simp only [swapTriv, hc, hc'] <;>
    first
    | exact (degreeZeroEquiv_map_swap _ i).trans (congrFun hv _)
    | (refine Eq.trans (congrArg (fun f : C(twoDiscs.carrier, twoDiscs.carrier) => degreeZeroEquiv
        (singularCohomologyB.map ℝ ℝ 0 f (evenEquiv v).1) i)
          (ContinuousMap.ext fun x => ?_ : _ = ContinuousMap.id _)) ?_
       · rcases x with x | x <;> rfl
       · rw [singularCohomologyB.map_id]; exact congrFun hv _)

/-- The orthonormal frames of the even cohomology of the exchanged discs: the two discs. -/
def discFrames : LinearAtlas swapDiscs.evenCohomology where
  Chart := Bool
  dom := FourPointCircle.arc
  isOpen_dom := FourPointCircle.isOpen_arc
  exists_mem_dom x := ⟨x.index, Or.inr rfl⟩
  rank _ := 2
  frame c s hs := evenEquiv.trans
    ((swapDiscs.cohomologyEquiv 0 c s hs).prodCongr (swapDiscs.cohomologyEquiv 2 c s hs))
  continuous_transition c c' v := by
    rcases eq_or_ne c c' with rfl | h
    · simpa using continuous_const
    · have := discreteTopology_inter_arc h
      exact continuous_of_discreteTopology

/-- The change of these frames, in coordinates. -/
theorem discFrames_transition (c c' : Bool)
    (s : ↥(FourPointCircle.arc c ∩ FourPointCircle.arc c')) (v : Fin 2 → ℝ) (i : Fin 2) :
    (discFrames.frame c' s.1 s.2.2).symm (discFrames.frame c s.1 s.2.1 v) i =
      v (if ((c && s.1.isOpenPoint && s.1.index) == (c' && s.1.isOpenPoint && s.1.index)) then i
        else Equiv.swap 0 1 i) := by
  refine Eq.trans ?_ (evenEquiv_transition c c' s v i)
  change evenEquiv.symm
    ((swapDiscs.cohomologyEquiv 0 c' s.1 s.2.2).symm
        (swapDiscs.cohomologyEquiv 0 c s.1 s.2.1 (evenEquiv v).1),
      (swapDiscs.cohomologyEquiv 2 c' s.1 s.2.2).symm
        (swapDiscs.cohomologyEquiv 2 c s.1 s.2.1 (evenEquiv v).2)) i = _
  exact congrArg (fun z => evenEquiv.symm z i) (Prod.ext
    (BordismFamily.cohomologyEquiv_symm_apply swapDiscs 0 c c' s (evenEquiv v).1)
    (BordismFamily.cohomologyEquiv_symm_apply swapDiscs 2 c c' s (evenEquiv v).2))

theorem isOrthogonal_discFrames : discFrames.IsOrthogonal := by
  intro c c' s hs hs' v
  change ∑ i : Fin 2, ((discFrames.frame c' s hs').symm (discFrames.frame c s hs v) i) ^ 2 = _
  simp only [fun i => discFrames_transition c c' ⟨s, hs, hs'⟩ v i]
  split_ifs
  · rfl
  · exact Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1) fun i => v i ^ 2

/-- The odd cohomology of the exchanged discs is zero. -/
def zeroFrames : LinearAtlas swapDiscs.oddCohomology where
  Chart := Bool
  dom := FourPointCircle.arc
  isOpen_dom := FourPointCircle.isOpen_arc
  exists_mem_dom x := ⟨x.index, Or.inr rfl⟩
  rank _ := 0
  frame _ x _ :=
    haveI : Subsingleton (swapDiscs.oddCohomology x) :=
      subsingleton_cohomology_twoDiscs one_ne_zero
    LinearEquiv.ofSubsingleton _ _
  continuous_transition _ _ _ := continuous_of_const fun _ _ => Subsingleton.elim _ _

theorem isOrthogonal_zeroFrames : zeroFrames.IsOrthogonal :=
  fun _ _ _ _ _ _ => (Finset.univ_eq_empty (α := Fin 0)) ▸ rfl

/-- The Euclidean structure of the exchanged discs for which the discs are orthonormal. -/
def swapMetric : swapDiscs.CohomologyMetric isCohomologyFlat_swapDiscs where
  even := discFrames
  odd := zeroFrames
  isOrthogonal_even := isOrthogonal_discFrames
  isOrthogonal_odd := isOrthogonal_zeroFrames
  isCompatible_even := by
    refine BordismFamily.isCompatible_of_forall_frame (fun c => c)
      (fun _ => rfl) (fun c => ?_) fun c s hs v => ?_
    · haveI := BordismFamily.finite_even isCohomologyFlat_swapDiscs c
      exact evenEquiv.trans (Module.finBasis ℝ
        (singularCohomologyB ℝ (swapDiscs.model c).carrier ℝ 0 ×
          singularCohomologyB ℝ (swapDiscs.model c).carrier ℝ 2)).equivFun
    · have := BordismFamily.finite_even isCohomologyFlat_swapDiscs c
      exact (congrArg ((swapDiscs.cohomologyEquiv 0 c s hs).prodCongr
        (swapDiscs.cohomologyEquiv 2 c s hs))
          ((Module.finBasis ℝ (singularCohomologyB ℝ (swapDiscs.model c).carrier ℝ 0 ×
            singularCohomologyB ℝ (swapDiscs.model c).carrier ℝ 2)).equivFun.symm_apply_apply
              (evenEquiv v))).symm
  isCompatible_odd := by
    refine BordismFamily.isCompatible_of_forall_frame (fun c => c)
      (fun _ => rfl) (fun c => ?_) fun c s hs v => ?_
    · haveI : Subsingleton (singularCohomologyB ℝ (swapDiscs.model c).carrier ℝ 1) :=
        subsingleton_cohomology_twoDiscs one_ne_zero
      haveI := isCohomologyFlat_swapDiscs.finite c 1
      exact (LinearEquiv.ofSubsingleton (Fin 0 → ℝ) _).trans
        (Module.finBasis ℝ (singularCohomologyB ℝ (swapDiscs.model c).carrier ℝ 1)).equivFun
    · have : Subsingleton (swapDiscs.oddCohomology s) :=
        subsingleton_cohomology_twoDiscs one_ne_zero
      exact Subsingleton.elim _ _

/-- Over a point the twisting is the Clifford algebra of two positive vectors, of rank four. -/
theorem finrank_kTwisting_swapDiscs (s : FourPointCircle) :
    Module.finrank ℂ ((swapDiscs.kTwisting swapMetric).fiber s).carrier = 4 :=
  finrank_cliffordTwisting_fiber isOrthogonal_discFrames isOrthogonal_zeroFrames
    (c := s.index) (d := s.index) (Or.inr rfl) (Or.inr rfl)

/-- The classes of the discs square to `+1`: `H⁰` counts positively. -/
theorem kTwisting_swapDiscs_ι_sq (s : FourPointCircle) (i : Fin 2) :
    let e := (1 : ℂ) ⊗ₜ[ℝ] ((discFrames.frame s.index s (Or.inr rfl) (Pi.single i 1),
      0) : swapDiscs.evenCohomology s × swapDiscs.oddCohomology s)
    CliffordAlgebra.ι ((LinearAtlas.virtualForm discFrames zeroFrames s).baseChange ℂ) e *
        CliffordAlgebra.ι ((LinearAtlas.virtualForm discFrames zeroFrames s).baseChange ℂ) e =
      (1 : ((swapDiscs.kTwisting swapMetric).fiber s).carrier) := by
  refine ((cliffordTwisting_ι_sq isOrthogonal_discFrames isOrthogonal_zeroFrames
    (c := s.index) (d := s.index) (s := s) (Or.inr rfl) (Or.inr rfl) (Pi.single i 1) 0).1).trans ?_
  have h : ∑ j : Fin 2, (Pi.single i (1 : ℝ) : Fin 2 → ℝ) j ^ 2 = 1 := by
    simp [Pi.single_apply]
  exact (congrArg (fun r : ℝ =>
    algebraMap ℂ ((swapDiscs.kTwisting swapMetric).fiber s).carrier (r : ℂ)) h).trans
      (by rw [Complex.ofReal_one, map_one])

/-- Example 4.3: the twisting of two discs exchanged around a loop is not trivial. -/
theorem isEmpty_iso_kTwisting_swapDiscs (C : TenfoldWay.SuperAlgebra ℂ) [Module.Finite ℂ C.carrier] :
    IsEmpty (GradedAlgebraBundle.Iso (swapDiscs.kTwisting swapMetric) (constBundle FourPointCircle C)) := by
  refine FourPointCircle.isEmpty_iso_of_transition_ne isOrthogonal_discFrames
    isOrthogonal_zeroFrames false true false true (fun x hx => ⟨hx, hx⟩) (fun x hx => ⟨hx, hx⟩)
    (Pi.single (M := fun _ : Fin 2 => ℝ) 0 1) 0 (fun h => ?_) C
  have h1 := discFrames_transition false true
    ⟨⟨true, true⟩, FourPointCircle.open_mem_arc _ _, FourPointCircle.open_mem_arc _ _⟩
    (Pi.single (M := fun _ : Fin 2 => ℝ) 0 1) (0 : Fin 2)
  have h2 := discFrames_transition false true
    ⟨⟨true, false⟩, FourPointCircle.open_mem_arc _ _, FourPointCircle.open_mem_arc _ _⟩
    (Pi.single (M := fun _ : Fin 2 => ℝ) 0 1) (0 : Fin 2)
  have h0 := congrFun (Prod.mk.inj h).1 (0 : Fin 2)
  rw [h1, h2] at h0
  simp at h0

end BordismB


namespace BordismB.BordismFamily

/-- A family with a single chart has a Euclidean structure: its own frames are orthonormal. -/
theorem nonempty_cohomologyMetric_of_subsingleton_chart {S : Type} [TopologicalSpace S]
    (F : BordismFamily S 1) [Subsingleton F.Chart] (h : F.IsCohomologyFlat) :
    Nonempty (F.CohomologyMetric h) := by
  have orth : ∀ {P : S → Type} [∀ s, AddCommGroup (P s)] [∀ s, Module ℝ (P s)]
      (A : KTheory.LinearAtlas P), Subsingleton A.Chart → A.IsOrthogonal := by
    intro P _ _ A _ c c' s hs hs' v
    obtain rfl := Subsingleton.elim c c'
    rw [LinearEquiv.symm_apply_apply]
  exact ⟨⟨evenAtlas h, oddAtlas h, orth _ ‹_›, orth _ ‹_›,
    ⟨(evenAtlas h).continuous_transition, (evenAtlas h).continuous_transition⟩,
    ⟨(oddAtlas h).continuous_transition, (oddAtlas h).continuous_transition⟩⟩⟩

end BordismB.BordismFamily

namespace BordismB

open KTheory

open scoped Manifold in
/-- The family over a point whose fibre is the cylinder over the circle. -/
def cylinderFamily : BordismFamily Unit 1 where
  Y₀ _ := circle
  Y₁ _ := circle
  fiber _ := cylinder circle
  Chart := Unit
  dom _ := Set.univ
  isOpen_dom _ := isOpen_univ
  exists_mem_dom _ := ⟨(), trivial⟩
  modelIn _ := circle
  modelOut _ := circle
  model _ := cylinder circle
  triv _ _ _ := EndsDiffeo.refl _
  continuous_transition _ _ := continuous_snd
  continuous_comp_transition _ _ _ _ :=
    let := Manifold.smoothFormTopology (𝓡∂ (1 + 1)) (cylinder circle).carrier ℝ 0
    continuous_const

/-- The cylinder over the circle is homotopy equivalent to the circle. -/
def cylinderHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (cylinder circle).carrier Circle :=
  haveI : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
    (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
  ((cylinderDiffeomorph circle).toHomeomorph.toHomotopyEquiv.trans
    ((ContractibleSpace.hequiv (Set.Icc (0 : ℝ) 1) Unit).some.prodCongr
      (ContinuousMap.HomotopyEquiv.refl Circle))).trans
    (Homeomorph.punitProd Circle).toHomotopyEquiv

/-- The first cohomology of the cylinder is a line. -/
def cylinderOneEquiv : singularCohomologyB ℝ (cylinder circle).carrier ℝ 1 ≃ₗ[ℝ] ℝ :=
  (singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ 1 cylinderHomotopyEquiv).symm.trans
    (singularCohomologyOneCircle ℝ ℝ)

/-- Every frame of the odd cohomology of the cylinder has rank one. -/
theorem rank_odd_cylinderFamily {h : cylinderFamily.IsCohomologyFlat}
    (g : cylinderFamily.CohomologyMetric h) (d : g.odd.Chart) (hd : () ∈ g.odd.dom d) :
    g.odd.rank d = 1 := by
  rw [← Module.finrank_fin_fun (R := ℝ) (n := g.odd.rank d),
    (g.odd.frame d () hd).finrank_eq]
  exact cylinderOneEquiv.finrank_eq.trans (Module.finrank_self ℝ)

/-- An orthonormal odd class of the cylinder squares to `-1` in the twisting. -/
theorem kTwisting_cylinderFamily_ι_sq {h : cylinderFamily.IsCohomologyFlat}
    (g : cylinderFamily.CohomologyMetric h) (c : g.even.Chart) (d : g.odd.Chart)
    (hc : () ∈ g.even.dom c) (hd : () ∈ g.odd.dom d) (i : Fin (g.odd.rank d)) :
    let e := (1 : ℂ) ⊗ₜ[ℝ] ((0, g.odd.frame d () hd (Pi.single i 1)) :
      cylinderFamily.evenCohomology () × cylinderFamily.oddCohomology ())
    CliffordAlgebra.ι ((LinearAtlas.virtualForm g.even g.odd ()).baseChange ℂ) e *
        CliffordAlgebra.ι ((LinearAtlas.virtualForm g.even g.odd ()).baseChange ℂ) e =
      -(1 : ((cylinderFamily.kTwisting g).fiber ()).carrier) := by
  refine (BordismFamily.kTwisting_ι_sq cylinderFamily g hc hd 0 (Pi.single i 1)).2.trans ?_
  have h1 : -∑ j, (Pi.single i (1 : ℝ) : Fin (g.odd.rank d) → ℝ) j ^ 2 = -1 := by
    simp [Pi.single_apply]
  exact (congrArg (fun r : ℝ =>
    algebraMap ℂ ((cylinderFamily.kTwisting g).fiber ()).carrier (r : ℂ)) h1).trans
      (by simp)

/-- The cohomology of the circle has finite rank in every degree: it vanishes above degree one. -/
theorem finite_singularCohomologyB_circle (q : ℕ) :
    Module.Finite ℝ (singularCohomologyB ℝ Circle ℝ q) := by
  match q with
  | 0 => exact Module.Finite.equiv (singularCohomologyZeroEquivOfPathConnected ℝ Circle ℝ).symm
  | 1 => exact Module.Finite.equiv (singularCohomologyOneCircle ℝ ℝ).symm
  | n + 2 =>
    let f := SphereSquare.circleHomeomorph.toHomotopyEquiv
    have := subsingleton_singularHomology_sphere (R := ℝ) (M := ModuleCat.of ℝ (ULift.{0} ℝ))
      (k := n + 2) (d := 1) (by omega) (by omega)
    have : Subsingleton (singularCohomologyB ℝ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℝ (n + 2)) :=
      (singularCohomologyB.kronecker_bijective_of_field ℝ _ ℝ (n + 2)).1.subsingleton
    exact Module.Finite.equiv (singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ (n + 2) f).symm

/-- The cylinder has a Euclidean structure, and a class of its odd cohomology to apply this to. -/
theorem exists_cylinderFamily_metric : ∃ (h : cylinderFamily.IsCohomologyFlat)
    (g : cylinderFamily.CohomologyMetric h) (d : g.odd.Chart), () ∈ g.odd.dom d := by
  have hfin : cylinderFamily.IsCohomologyFlat :=
    isCohomologyFlat_of_discreteTopology _ fun _ q =>
      haveI := finite_singularCohomologyB_circle q
      Module.Finite.equiv
        (singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ q cylinderHomotopyEquiv)
  have : Subsingleton cylinderFamily.Chart := inferInstanceAs (Subsingleton Unit)
  obtain ⟨g⟩ := BordismFamily.nonempty_cohomologyMetric_of_subsingleton_chart _ hfin
  exact ⟨hfin, g, g.odd.exists_mem_dom ()⟩

/-- The factor by which the frames over one of the arcs are stretched. -/
def arcScale (c : Bool) : ℝˣ :=
  if c then Units.mk0 2 two_ne_zero else 1

/-- The frames of the exchanged discs, stretched twice over one of the arcs. -/
def scaledFrames : LinearAtlas swapDiscs.evenCohomology where
  Chart := Bool
  dom := FourPointCircle.arc
  isOpen_dom := FourPointCircle.isOpen_arc
  exists_mem_dom x := ⟨x.index, Or.inr rfl⟩
  rank _ := 2
  frame c s hs := (LinearEquiv.smulOfUnit (arcScale c)).trans (discFrames.frame c s hs)
  continuous_transition c c' v := by
    rcases eq_or_ne c c' with rfl | h
    · simpa using continuous_const
    · have := discreteTopology_inter_arc h
      exact continuous_of_discreteTopology

/-- The stretched frames are the frames of the discs at stretched coordinates. -/
theorem scaledFrames_frame (c : Bool) (s : FourPointCircle) (hs : s ∈ FourPointCircle.arc c)
    (v : Fin 2 → ℝ) :
    scaledFrames.frame c s hs v = discFrames.frame c s hs (arcScale c • v) :=
  rfl

/-- Non-example: stretched frames give the same bundle but are no Euclidean structure, as their
changes do not keep the sum of squares. -/
theorem scaledFrames_not_cohomologyMetric :
    scaledFrames.IsCompatible (BordismFamily.evenAtlas isCohomologyFlat_swapDiscs) ∧
      ∀ g : swapDiscs.CohomologyMetric isCohomologyFlat_swapDiscs, g.even ≠ scaledFrames := by
  constructor
  · refine (BordismFamily.isCompatible_of_forall_frame (A := scaledFrames) (B := discFrames)
      (fun c => c) (fun _ => rfl) (fun c => LinearEquiv.smulOfUnit (arcScale c))
      fun _ _ _ _ => rfl).trans swapMetric.isCompatible_even
  · intro g hg
    have ho : scaledFrames.IsOrthogonal := hg ▸ g.isOrthogonal_even
    have hx : (⟨true, true⟩ : FourPointCircle) ∈ FourPointCircle.arc true ∩
        FourPointCircle.arc false :=
      ⟨FourPointCircle.open_mem_arc _ _, FourPointCircle.open_mem_arc _ _⟩
    generalize hw : (scaledFrames.frame false _ hx.2).symm
      (scaledFrames.frame true _ hx.1 ![1, 1]) = w
    have e := ho true false _ hx.1 hx.2 ![1, 1]
    rw [hw] at e
    have hw' : discFrames.frame false _ hx.2 w =
        discFrames.frame true _ hx.1 ((2 : ℝ) • ![1, 1]) := by
      have h : discFrames.frame true _ hx.1 (arcScale true • ![1, 1]) =
          discFrames.frame false _ hx.2 (arcScale false • w) :=
        (LinearEquiv.symm_apply_eq (scaledFrames.frame false _ hx.2)).1 hw
      have h2 : arcScale true • ![(1 : ℝ), 1] = (2 : ℝ) • ![(1 : ℝ), 1] := rfl
      have h1 : arcScale false • w = w := one_smul ℝˣ _
      exact ((congrArg _ h1.symm).trans h.symm).trans (congrArg _ h2)
    have hd : ∑ i : Fin 2, w i ^ 2 = ∑ i : Fin 2, ((2 : ℝ) • ![(1 : ℝ), 1]) i ^ 2 :=
      (congrArg (fun u : Fin 2 → ℝ => ∑ i : Fin 2, u i ^ 2)
        ((LinearEquiv.eq_symm_apply (discFrames.frame false _ hx.2)).2 hw')).trans
        (isOrthogonal_discFrames true false _ hx.1 hx.2 ((2 : ℝ) • ![1, 1]))
    have h : ∑ i : Fin 2, ((2 : ℝ) • ![(1 : ℝ), 1]) i ^ 2 = ∑ i : Fin 2, ![(1 : ℝ), 1] i ^ 2 :=
      hd.symm.trans e
    norm_num [Fin.sum_univ_two] at h

end BordismB

end
