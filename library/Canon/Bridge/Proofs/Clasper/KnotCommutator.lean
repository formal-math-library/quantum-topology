/-
Pure braid commutator moves of knots of the 3-sphere and `V_k`-equivalence.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Clasper.KnotVEquivalence
import Canon.Braid.Closure
import Canon.Knot.SmoothAmbient
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Equivalence

/-!
# Commutator moves of knots and `V_k`-equivalence

The closures of braids in the two presentations correspond, as do the pure braid groups and their
lower central series. So a step between closures of `β` and `β c`, read in the 3-sphere, is a
commutator move of knot types, and chains of these steps join exactly the `V_k`-equivalent knots.

## Main results

* `Braid.IsClosure.toOther`, `Braid.exists_isClosure_of_other`: closures in the two parts of the library.
* `Clasper.Link.vEquivalent_iff_reflTransGen_braidCommutator`: the chains of commutator steps
  join exactly the `V_k`-equivalent knots.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Braid

variable {n : ℕ}

/-- A closure of a braid is a closure of its image in the other presentation. -/
theorem IsClosure.toOther {m : ℕ} {β : BraidGroup n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) :
    Canon.BraidGroup.IsClosure (Bridge.Braid.groupEquiv n β) L.toPeriodOne := by
  obtain ⟨w, L', rfl, hw, hiso⟩ := h
  exact ⟨w, (groupEquiv_mk w).symm,
    IsClosure.closureDiagram_represents ⟨w, L', rfl, hw, hiso⟩⟩

/-- A knot that is a closure of a braid in the other presentation has the type of a knot that is
a closure of the corresponding braid. -/
theorem exists_isClosure_of_other {γ : Canon.BraidGroup n} {K : Canon.Knot}
    (h : Canon.BraidGroup.IsClosure γ K.1) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure ((Bridge.Braid.groupEquiv n).symm γ) L ∧
      L.toPeriodOneKnot.type = K.type := by
  obtain ⟨w, rfl⟩ := Canon.BraidGroup.ofWord_surjective γ
  obtain ⟨L₀, hL₀⟩ := ClosedBraid.exists_isClosedBraid w
  have hiso : L₀.toPeriodOne.IsIsotopic K.1 :=
    hL₀.isIsotopic_closedLink.trans h.isIsotopic_closedLink.symm
  have hm : ClosedBraid.numCycles (strandPerm w) = 1 := by
    obtain ⟨e, -⟩ := hiso
    have := Fin.equiv_iff_eq.1 ⟨e⟩
    rwa [K.2] at this
  revert L₀
  rw [hm]
  intro L₀ hL₀ hiso
  refine ⟨L₀, ?_, Canon.Knot.type_eq_iff.2 hiso⟩
  rw [← groupEquiv_mk, MulEquiv.symm_apply_apply]
  exact ClosedBraid.isClosure_of_isClosedBraid hL₀

end Braid

namespace Canon.BraidGroup

/-- An element of a term of the lower central series of the pure braids is such an element of
the group of pure braids by itself, and conversely. -/
theorem mem_lowerCentralSeries_pure_iff_exists {n k : ℕ} {x : BraidGroup n} :
    x ∈ (pureBraidGroup n).lowerCentralSeries k ↔
      ∃ c : pureBraidGroup n, c ∈ (⊤ : Subgroup (pureBraidGroup n)).lowerCentralSeries k ∧
        (c : BraidGroup n) = x := by
  rw [← Subgroup.top_subtype_lowerCentralSeries, Subgroup.mem_map]
  rfl

end Canon.BraidGroup

namespace Clasper.Link

variable {P : Fin 0 × Bool → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Smooth ambient isotopy of the parametrisations of two knots of the 3-sphere is isotopy. -/
theorem smoothAmbientIsotopic_iff_isotopicB
    (L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Knot.SmoothAmbientIsotopic (𝓡 3) (L 0) (L' 0) ↔ L.IsotopicB L' := by
  constructor
  · intro h
    have hf : ∀ M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (fun p : Fin 1 × ℝ => M p.1 p.2) = M 0 ∘ Prod.snd :=
      fun M => funext fun p => by rw [Subsingleton.elim p.1 0]; rfl
    refine Knot.Link.isotopic_of_smoothAmbientIsotopic ?_
    rw [hf, hf]
    exact h.comp_right _
  · intro h
    obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_diffeomorph_family_sphere
    exact ⟨inferInstance, inferInstance, ψ, hψ, h0, funext fun t => h1 0 t⟩

/-- One step between closures of `β` and `β c` in the 3-sphere is such a step of the knot types,
in the presentation of the other part of the library. -/
theorem braidCommutator_iff (k : ℕ)
    (γ γ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1) :
    (∃ (n : ℕ) (β c : Braid.BraidGroup n) (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      1 ≤ n ∧ c ∈ (Braid.PureBraidGroup n).lowerCentralSeries k ∧
        Braid.IsClosure β L ∧ Braid.IsClosure (β * c) L' ∧
        Knot.SmoothAmbientIsotopic (𝓡 3) (L.toSphere 0) (γ.toFun 0) ∧
        Knot.SmoothAmbientIsotopic (𝓡 3) (L'.toSphere 0) (γ'.toFun 0)) ↔
    ∃ (K₁ K₂ : Canon.Knot) (n : ℕ) (β : Canon.BraidGroup n) (c : Canon.BraidGroup.pureBraidGroup n),
      K₁.type = γ.sphereKnotType ∧ K₂.type = γ'.sphereKnotType ∧ 1 ≤ n ∧
        c ∈ (⊤ : Subgroup (Canon.BraidGroup.pureBraidGroup n)).lowerCentralSeries k ∧
        ((Canon.BraidGroup.IsClosure β K₁.1 ∧
            Canon.BraidGroup.IsClosure (β * (c : Canon.BraidGroup n)) K₂.1) ∨
          (Canon.BraidGroup.IsClosure β K₂.1 ∧
            Canon.BraidGroup.IsClosure (β * (c : Canon.BraidGroup n)) K₁.1)) := by
  constructor
  · rintro ⟨n, β, c, L, L', hn, hc, hL, hL', h, h'⟩
    obtain ⟨c', hc', hcc'⟩ := Canon.BraidGroup.mem_lowerCentralSeries_pure_iff_exists.1
      (Braid.mem_lowerCentralSeries_pure_iff.1 hc)
    refine ⟨L.toPeriodOneKnot, L'.toPeriodOneKnot, n, Bridge.Braid.groupEquiv n β, c',
      (sphereKnotType_eq ((smoothAmbientIsotopic_iff_isotopicB _ _).1 h).symm).symm,
      (sphereKnotType_eq ((smoothAmbientIsotopic_iff_isotopicB _ _).1 h').symm).symm,
      hn, hc', Or.inl ⟨hL.toOther, ?_⟩⟩
    rw [hcc', ← map_mul]
    exact hL'.toOther
  · rintro ⟨K₁, K₂, n, β, c, h1, h2, hn, hc, hor⟩
    have hc' : (Bridge.Braid.groupEquiv n).symm (c : Canon.BraidGroup n) ∈
        (Braid.PureBraidGroup n).lowerCentralSeries k := by
      rw [Braid.mem_lowerCentralSeries_pure_iff, MulEquiv.apply_symm_apply]
      exact Canon.BraidGroup.mem_lowerCentralSeries_pure_iff_exists.2 ⟨c, hc, rfl⟩
    have htoSphere : ∀ {δ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1}
        {K : Canon.Knot} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1},
        K.type = δ.sphereKnotType → L.toPeriodOneKnot.type = K.type →
          Knot.SmoothAmbientIsotopic (𝓡 3) (L.toSphere 0) (δ.toFun 0) := by
      intro δ K L hK hL
      refine (smoothAmbientIsotopic_iff_isotopicB L.toSphere δ.toLink).2 ?_
      obtain ⟨L₁, hL₁⟩ := Knot.Link.exists_isotopic_toSphere δ.toLink
      rw [sphereKnotType_eq hL₁, ← hL, Knot.Link.type_toPeriodOneKnot_eq_iff,
        ← Knot.Link.isotopic_toSphere_iff] at hK
      exact hK.trans hL₁.symm
    rcases hor with ⟨hb, hbc⟩ | ⟨hb, hbc⟩
    · obtain ⟨L, hL, hLt⟩ := Braid.exists_isClosure_of_other hb
      obtain ⟨L', hL', hLt'⟩ := Braid.exists_isClosure_of_other hbc
      rw [map_mul] at hL'
      exact ⟨n, _, _, L, L', hn, hc', hL, hL', htoSphere h1 hLt, htoSphere h2 hLt'⟩
    · obtain ⟨L', hL', hLt'⟩ := Braid.exists_isClosure_of_other hb
      obtain ⟨L, hL, hLt⟩ := Braid.exists_isClosure_of_other hbc
      refine ⟨n, _, ((Bridge.Braid.groupEquiv n).symm (c : Canon.BraidGroup n))⁻¹, L, L', hn,
        inv_mem hc', hL, ?_, htoSphere h1 hLt, htoSphere h2 hLt'⟩
      rw [← map_inv, ← map_mul, mul_inv_cancel_right]
      exact hL'

/-- Knots of the 3-sphere are `V_k`-equivalent exactly when they are joined by steps between
closures of braids `β` and `β c`, with `c` in the term `k` of the lower central series of the
pure braids. -/
theorem vEquivalent_iff_reflTransGen_braidCommutator (k : ℕ)
    (γ γ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1) :
    γ.VEquivalent (Manifold.sphereOrientation 3) k γ' ↔
      Relation.ReflTransGen
        (fun K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1 =>
          ∃ (n : ℕ) (β c : Braid.BraidGroup n)
              (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
            1 ≤ n ∧ c ∈ (Braid.PureBraidGroup n).lowerCentralSeries k ∧
              Braid.IsClosure β L ∧ Braid.IsClosure (β * c) L' ∧
              Knot.SmoothAmbientIsotopic (𝓡 3) (L.toSphere 0) (K.toFun 0) ∧
              Knot.SmoothAmbientIsotopic (𝓡 3) (L'.toSphere 0) (K'.toFun 0)) γ γ' := by
  obtain ⟨K, hK⟩ : ∃ K : Canon.Knot, γ.sphereKnotType = K.type :=
    ⟨_, (Quotient.out_eq _).symm⟩
  obtain ⟨K', hK'⟩ : ∃ K : Canon.Knot, γ'.sphereKnotType = K.type :=
    ⟨_, (Quotient.out_eq _).symm⟩
  refine (vEquivalent_iff_isNEquivalent hK hK').trans ?_
  rw [Canon.isNEquivalent_iff_reflTransGen_braidCommutator, ← hK, ← hK']
  constructor
  · intro h
    -- every knot type in a chain is the type of a knot of the sphere
    generalize hs : γ'.sphereKnotType = t at h
    induction h generalizing γ' K' with
    | refl =>
      -- equivalent knots close one braid, and so make a step with the trivial commutator
      obtain ⟨m, p, -, hp⟩ := Canon.BraidGroup.exists_isClosure_cycleBraid K
      exact .single ((braidCommutator_iff k γ γ').2 ⟨K, K, m + 1, _, 1, hK.symm,
        hK.symm.trans hs.symm, Nat.succ_pos m, one_mem _, Or.inl ⟨hp, by simpa using hp⟩⟩)
    | @tail s t _ hst ih =>
      obtain ⟨δ, hδ⟩ := exists_sphereKnotType_eq (P := P) s
      obtain ⟨M, hM⟩ : ∃ M : Canon.Knot, δ.sphereKnotType = M.type :=
        ⟨_, (Quotient.out_eq _).symm⟩
      refine (ih δ M hM hδ).tail ((braidCommutator_iff k δ γ').2 ?_)
      rw [hδ, hs]
      exact hst
  · intro h
    clear hK'
    induction h with
    | refl => exact .refl
    | tail _ hst ih => exact ih.tail ((braidCommutator_iff k _ _).1 hst)

end Clasper.Link
