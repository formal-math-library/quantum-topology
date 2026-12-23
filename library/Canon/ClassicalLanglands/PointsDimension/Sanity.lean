/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.PointsDimension
import Canon.ClassicalLanglands.ClosedSubfunctor.Sanity
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Exhausted
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for the dimension of a set of rational points

The affine line over `ℚ` has dimension `1`, a point of it `0` and the empty set `⊥`.  Over an
algebraically closed field a scheme locally of finite type has the dimension of its set of points.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Polynomial Topology

namespace AlgebraicGeometry.PointsDimensionTests

open ClosedSubfunctorTests

/-- The functor of points of the line. -/
abbrev lineFunctor : CommAlgCat.{0} ℚ ⥤ Type := coyoneda.obj (op line)

/-- A point of the line is determined by its coordinate. -/
theorem linePoint_eq (f : line ⟶ CommAlgCat.of ℚ ℚ) :
    linePoint (R := CommAlgCat.of ℚ ℚ) (f X) = f :=
  CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp))

/-- A closed set of rational points of the line is everything or finite. -/
theorem finite_or_eq_univ {s : Set (line ⟶ CommAlgCat.of ℚ ℚ)}
    (hs : IsClosed[zariskiTopologyPoints lineFunctor] s) : s = Set.univ ∨ s.Finite := by
  obtain ⟨J, rfl⟩ := (isClosed_iff_zeroLocus line s).1 hs
  by_cases hJ : J = ⊥
  · exact Or.inl (Set.eq_univ_of_forall fun f a ha => by
      rw [hJ] at ha; rw [Ideal.mem_bot.1 ha]; exact map_zero f.hom)
  · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    refine Or.inr (((a.rootSet_finite ℚ).image
      fun r : ℚ => linePoint (R := CommAlgCat.of ℚ ℚ) r).subset fun f hf => ?_)
    refine ⟨f X, mem_rootSet.2 ⟨ha0, ?_⟩, linePoint_eq f⟩
    have h := hf a ha
    rw [← linePoint_eq f] at h
    exact h

/-- A point of the line is closed. -/
theorem isClosed_point (r : ℚ) :
    IsClosed[zariskiTopologyPoints lineFunctor]
      ({linePoint (R := CommAlgCat.of ℚ ℚ) r} : Set (line ⟶ CommAlgCat.of ℚ ℚ)) := by
  refine (isClosed_iff_zeroLocus line _).2
    ⟨Ideal.span {X - C r}, Set.ext fun f => ⟨?_, fun hf => ?_⟩⟩
  · rintro rfl a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp
  · have h := hf _ (Ideal.mem_span_singleton_self _)
    rw [← linePoint_eq f] at h
    change aeval (f X : ℚ) (X - C r) = 0 at h
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h
    rw [Set.mem_singleton_iff, ← linePoint_eq f]
    exact congrArg _ h

/-- The empty set has dimension `⊥`. -/
theorem dimension_empty : pointsDimension lineFunctor ∅ = ⊥ := by
  unfold pointsDimension
  let := zariskiTopologyPoints lineFunctor
  refine Order.krullDim_eq_bot_iff.2 ⟨fun s => ?_⟩
  obtain ⟨x, _⟩ := s.isIrreducible'.1
  exact x.2

/-- A point has dimension `0`. -/
theorem dimension_point (r : ℚ) :
    pointsDimension lineFunctor {linePoint (R := CommAlgCat.of ℚ ℚ) r} = 0 := by
  unfold pointsDimension
  let := zariskiTopologyPoints lineFunctor
  let S : Set (lineFunctor.obj (CommAlgCat.of ℚ ℚ)) := {linePoint (R := CommAlgCat.of ℚ ℚ) r}
  have : Subsingleton S := Set.subsingleton_coe _ |>.2 Set.subsingleton_singleton
  have : Nonempty S := ⟨⟨_, rfl⟩⟩
  refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology S) ?_
  have : Nonempty (TopologicalSpace.IrreducibleCloseds S) :=
    ⟨⟨Set.univ, ⟨Set.univ_nonempty, Set.subsingleton_univ.isPreirreducible⟩, isClosed_univ⟩⟩
  exact Order.krullDim_nonneg

/-- The line has dimension `1`. -/
theorem dimension_line : pointsDimension lineFunctor Set.univ = 1 := by
  unfold pointsDimension
  let := zariskiTopologyPoints lineFunctor
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph]
  have hinf : (Set.univ : Set (line ⟶ CommAlgCat.of ℚ ℚ)).Infinite :=
    (Set.infinite_range_of_injective
      (f := fun r : ℚ => linePoint (R := CommAlgCat.of ℚ ℚ) r) fun a b h => by
        simpa using congrArg (fun f : line ⟶ CommAlgCat.of ℚ ℚ => f X) h).mono (Set.subset_univ _)
  refine le_antisymm (Order.krullDim_le_one_iff.2 fun s => ?_) (Order.one_le_krullDim_iff.2 ?_)
  · rcases finite_or_eq_univ s.isClosed' with h | h
    · exact Or.inr fun t _ => fun x _ => (h.symm ▸ Set.mem_univ x : x ∈ s.carrier)
    · have hT1 : T1Space (lineFunctor.obj (CommAlgCat.of ℚ ℚ)) :=
        ⟨fun f => (linePoint_eq f) ▸ isClosed_point _⟩
      have hsub : (s.carrier).Subsingleton := by
        intro a ha b hb
        by_contra hne
        obtain ⟨z, _, hza, hzb⟩ := s.isIrreducible'.2 (s.carrier \ {a})ᶜ ({a} : Set _)ᶜ
          (h.sdiff (t := {a})).isClosed.isOpen_compl isOpen_compl_singleton
          ⟨a, ha, fun hh => hh.2 rfl⟩ ⟨b, hb, fun hh => hne hh.symm⟩
        exact hza ⟨‹z ∈ s.carrier›, hzb⟩
      refine Or.inl fun t hts x hx => ?_
      obtain ⟨y, hy⟩ := t.isIrreducible'.1
      exact hsub hx (hts hy) ▸ hy
  · have hirr : IsIrreducible (Set.univ : Set (lineFunctor.obj (CommAlgCat.of ℚ ℚ))) := by
      refine ⟨⟨linePoint (R := CommAlgCat.of ℚ ℚ) 0, trivial⟩, fun u v hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩ => ?_⟩
      by_contra hne
      have hfin : ∀ (w : Set (lineFunctor.obj (CommAlgCat.of ℚ ℚ))) (c), IsOpen w → c ∈ w →
          wᶜ.Finite := fun w c hw hc => (finite_or_eq_univ hw.isClosed_compl).resolve_left
            fun h => Set.eq_univ_iff_forall.1 h c hc
      refine hinf (((hfin u a hu ha).union (hfin v b hv hb)).subset fun x _ => ?_)
      by_contra hx
      exact hne ⟨x, trivial, not_not.1 fun h => hx (Or.inl h), not_not.1 fun h => hx (Or.inr h)⟩
    exact ⟨⟨_, isIrreducible_singleton, isClosed_point 0⟩, ⟨_, hirr, isClosed_univ⟩,
      Set.ssubset_univ_iff.2 fun h => hinf (h ▸ Set.finite_singleton _)⟩

universe u

/-- Over an algebraically closed field the points of a scheme locally of finite type have the
dimension of the scheme. -/
theorem dimension_schemePoints {k : Type u} [Field k] [IsAlgClosed k]
    (G : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType G.hom] :
    pointsDimension (schemePointsUlift.{u, u} G) Set.univ = topologicalKrullDim G.left := by
  obtain ⟨e, -⟩ := exists_iso_of_range_eq (B := (⊤ : Subfunctor (schemePointsUlift.{u, u} G)))
    (G := G) (𝟙 _) (fun R => Function.injective_id) fun R => Set.range_id
  have hB : IsClosedSubfunctor (⊤ : Subfunctor (schemePointsUlift.{u, u} G)) := fun R x =>
    ⟨⊥, fun S φ => iff_of_true trivial fun a ha => by rw [Ideal.mem_bot.1 ha, map_zero]⟩
  have h := pointsDimension_image_closedPointEmbedding e hB
    (T := Set.univ) isClosed_univ.isLocallyClosed
  rw [Set.preimage_univ, Set.image_univ, range_closedPointEmbedding] at h
  exact h.trans (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph)

end AlgebraicGeometry.PointsDimensionTests

end
