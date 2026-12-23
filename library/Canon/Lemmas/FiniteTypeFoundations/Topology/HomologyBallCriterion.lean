/-
A compact three-manifold without first homology and with connected boundary is acyclic.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.Duality.EndVanishing
import Canon.Lemmas.Duality.OrientationExistence
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.FiniteTypeFoundations.Topology.ReductionTorsion
import Canon.Lemmas.Manifold3.HomologySphereSecond
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# A criterion for homology balls in dimension three

A compact connected three-manifold with connected nonempty boundary and without first homology
has the homology of a point.  The interior carries the homology, it is orientable and has one end,
so by duality its second rational homology vanishes; the second integral homology has no torsion
as the third homology of the interior vanishes modulo every integer.

Route: duality is used on the interior, which avoids Lefschetz duality for the pair.

## Main results

* `FiniteTypeFoundations.nonempty_homotopyEquiv_compl_boundary`: the interior carries the homotopy type.
* `FiniteTypeFoundations.hasHomologyOfPoint_of_subsingleton_homology_one`: the criterion.
-/

open CategoryTheory AlgebraicTopology TopManifold Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- The inclusion of the interior of a compact manifold with boundary is a homotopy
equivalence. -/
theorem nonempty_homotopyEquiv_compl_boundary {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]
    [CompactSpace X] (hX : IsTopologicalManifold n X) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(boundary n X)ᶜ X) := by
  obtain ⟨G, hG0, hG1, hG⟩ := exists_push_off_boundary hX
  let i : C(↥(boundary n X)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(X, ↥(boundary n X)ᶜ) :=
    ⟨fun x => ⟨G (x, 1), hG1 x⟩, (G.continuous.comp (by fun_prop)).subtype_mk _⟩
  refine ⟨⟨i, r, ContinuousMap.Homotopic.symm
    ⟨⟨⟨fun p => ⟨G (p.2.1, p.1), hG _ p.2.2 _⟩, (G.continuous.comp (by fun_prop)).subtype_mk _⟩,
      fun y => Subtype.ext (hG0 _), fun y => rfl⟩⟩, ContinuousMap.Homotopic.symm
    ⟨⟨⟨fun p => G (p.2, p.1), by fun_prop⟩, hG0, fun x => rfl⟩⟩⟩⟩

/-- The interior has one end when the boundary is path connected. -/
theorem exists_isCompact_forall_joinedIn_of_boundary {n : ℕ} [NeZero n] {X : Type}
    [TopologicalSpace X] [CompactSpace X] (hX : IsTopologicalManifold n X)
    (hb : IsPathConnected (boundary n X)) {L : Set ↥(boundary n X)ᶜ} (hL : IsCompact L) :
    ∃ L' : Set ↥(boundary n X)ᶜ, IsCompact L' ∧ L ⊆ L' ∧
      ∀ x, x ∉ L' → ∀ y, y ∉ L' → JoinedIn Lᶜ x y := by
  have := hX.2.1
  have := isPathConnected_iff_pathConnectedSpace.1 hb
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hX
  -- a band below which the collar misses `L`
  have hcpt : IsCompact (k ⁻¹' (Subtype.val '' L)) :=
    hk.isProperMap.isCompact_preimage (hL.image continuous_subtype_val)
  obtain ⟨ε, hε, hε1, hεL⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ p ∈ k ⁻¹' (Subtype.val '' L), ε ≤ ((p.2 : I) : ℝ) := by
    rcases (k ⁻¹' (Subtype.val '' L)).eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, le_rfl, fun p hp => absurd hp (by simp [e])⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hcpt.exists_isMinOn e
        (f := fun p => ((p.2 : I) : ℝ)) (by fun_prop)
      refine ⟨p₀.2, lt_of_le_of_ne p₀.2.2.1 fun h0 => ?_, p₀.2.2.2, hmin⟩
      obtain ⟨y, -, hy⟩ := hp₀
      have e0 : k p₀ = (p₀.1 : X) := by
        rw [← hk0 p₀.1]
        exact congrArg k (Prod.ext rfl (Subtype.ext h0.symm))
      exact y.2 (hy.trans e0 ▸ p₀.1.2)
  have hband : IsOpen (k '' {p | ((p.2 : I) : ℝ) < ε}) := by
    obtain ⟨O, hO, hOe⟩ := hk.isInducing.isOpen_iff.1
      (isOpen_lt (f := fun p : boundary n X × I => ((p.2 : I) : ℝ)) (g := fun _ => ε)
        (by fun_prop) continuous_const)
    have e : k '' {p | ((p.2 : I) : ℝ) < ε} = O ∩ k '' {p | ((p.2 : I) : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(Set.ext_iff.1 hOe p).2 hp, p, lt_of_lt_of_le hp hε1, rfl⟩
      · rintro ⟨hx, p, -, rfl⟩
        exact ⟨p, (Set.ext_iff.1 hOe p).1 hx, rfl⟩
    rw [e]
    exact hO.inter hop
  let L' : Set ↥(boundary n X)ᶜ := Subtype.val ⁻¹' (k '' {p | ((p.2 : I) : ℝ) < ε})ᶜ
  refine ⟨L', ?_, fun y hy hmem => ?_, fun x hx y hy => ?_⟩
  · refine Subtype.isCompact_iff.2 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2]
    · exact hband.isClosed_compl.isCompact
    · exact fun x hx hb => hx ⟨(⟨x, hb⟩, 0), by simpa using hε, hk0 _⟩
  · obtain ⟨p, hp, he⟩ := hmem
    exact absurd (hεL p ⟨y, hy, he.symm⟩) (not_le.2 hp)
  · obtain ⟨⟨a, s⟩, hs, hxe⟩ := not_not.1 hx
    obtain ⟨⟨b, t⟩, ht, hye⟩ := not_not.1 hy
    have hs0 : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => x.2 (by
      rw [← hxe, show s = 0 from Subtype.ext h.symm, hk0]
      exact a.2)
    have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => y.2 (by
      rw [← hye, show t = 0 from Subtype.ext h.symm, hk0]
      exact b.2)
    let γ := PathConnectedSpace.somePath a b
    let τ : I → ℝ := fun u => (1 - (u : ℝ)) * s + u * t
    have hτ : ∀ u, 0 < τ u ∧ τ u < ε := fun u => by
      refine ⟨?_, ?_⟩ <;>
      · rcases u.2.2.lt_or_eq with h | h
        · simp only [τ]; nlinarith [u.2.1, u.2.2, hs.out, ht.out]
        · simp only [τ, h]; linarith [hs.out, ht.out]
    have hτI : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨(hτ u).1.le, (hτ u).2.le.trans hε1⟩
    let P : I → X := fun u => k (γ u, ⟨τ u, hτI u⟩)
    have hP : ∀ u, P u ∉ boundary n X := fun u hu =>
      (hτ u).1.ne' (congrArg Subtype.val (hkY _ _ hu) :)
    refine ⟨⟨⟨fun u => ⟨P u, hP u⟩, Continuous.subtype_mk (k.continuous.comp
      (γ.continuous.prodMk (Continuous.subtype_mk (by fun_prop) _))) _⟩, ?_, ?_⟩, fun u hu => ?_⟩
    · exact Subtype.ext (by simp [P, τ, hxe])
    · exact Subtype.ext (by simp [P, τ, hye])
    · exact absurd (hεL (γ u, ⟨τ u, hτI u⟩) ⟨_, hu, rfl⟩) (not_le.2 (hτ u).2)

/-- **A criterion for homology balls.**  A compact connected three-manifold with nonempty path
connected boundary whose first homology vanishes has the integral homology of a point. -/
theorem hasHomologyOfPoint_of_subsingleton_homology_one {X : Type} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] (hX : IsTopologicalManifold 3 X)
    (hb : IsPathConnected (boundary 3 X)) (h1 : Subsingleton (singularHomology ℤ 1 X)) :
    HasHomologyOfPoint ℤ X := by
  have := hX.2.1
  have := hX.locallyPathConnectedSpace
  have := hX.pathConnectedSpace
  let Y := ↥(boundary 3 X)ᶜ
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_compl_boundary hX
  have : PreconnectedSpace Y :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_compl_boundary hX)
  have : Nonempty Y := (inferInstance : Nonempty X).map e.invFun
  have hclosed : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have : NoncompactSpace Y := ⟨fun hc => by
    have hYc : IsClosed (boundary 3 X)ᶜ :=
      (isCompact_iff_compactSpace.2 ⟨hc⟩).isClosed
    obtain ⟨b, hb'⟩ := hb.nonempty
    rcases isClopen_iff.1 ⟨hYc, hclosed.isOpen_compl⟩ with h | h
    · obtain ⟨y⟩ := (inferInstance : Nonempty Y)
      exact (Set.ext_iff.1 h y.1).1 y.2
    · exact (Set.ext_iff.1 h b).2 trivial hb'⟩
  have hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace 3),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := fun y => by
    obtain ⟨U, φ, hU, hy, hφ⟩ := exists_halfSpace_embedding hX y.1
    exact ⟨Subtype.val ⁻¹' U, fun z => φ ⟨z.1.1, z.2⟩, hU.preimage continuous_subtype_val, hy,
      hφ.comp ((hclosed.isOpen_compl.isOpenEmbedding_subtypeVal.restrictPreimage U))⟩
  have hM : ∀ y : Y, ∃ Φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), y ∈ Φ.source :=
    fun y => by
    obtain ⟨Φ, hΦ⟩ := (hX.exists_chart y.1).resolve_right y.2
    exact ⟨Φ.subtypeRestr (s := ⟨_, hclosed.isOpen_compl⟩) ⟨y⟩, by simpa using hΦ⟩
  -- the homology of the interior
  have hXY : ∀ i, Nonempty (singularHomology ℤ i Y ≃ₗ[ℤ] singularHomology ℤ i X) := fun i =>
    ⟨singularHomologyLinearEquivOfHomotopyEquiv A i e⟩
  have hY1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)) :=
    have : Subsingleton (singularHomology ℤ 1 Y) := (hXY 1).some.toEquiv.subsingleton
    @Equiv.subsingleton _ _ (singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
      (B := A) ULift.moduleEquiv.symm 1 Y).toEquiv this
  have : LocallyPathConnectedSpace Y := hclosed.isOpen_compl.locallyPathConnectedSpace
  have : ConnectedSpace Y := ⟨inferInstance⟩
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- the rational second homology
  obtain ⟨O, hO⟩ := exists_isOrientation_of_subsingleton_homology (M := Y) three_ne_zero hM
    (LinearEquiv.refl ℤ ℤ) hY1
  have := (Oriented.isPoincareDualityOn_univ hO three_ne_zero).subsingleton_singularHomology_rat
    hO (fun L hL => exists_isCompact_forall_joinedIn_of_boundary hX hb hL)
    (fun _ _ φ hδ _ => singularCocyclesB_le_singularCoboundariesB_one_of_subsingleton hY1
      (mem_singularCocycles_iff.2 hδ)) (k := 2) le_rfl
  -- the integral second homology
  have hY2 : Subsingleton (singularHomology ℤ 2 Y) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    let c := singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ) (B := A)
      ULift.moduleEquiv.symm 2 Y
    obtain ⟨m, hm, hmz⟩ := exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero
      (z := c.symm z) (Subsingleton.elim _ _)
    have h3 : Subsingleton ((singularChainComplexB (ZMod m.natAbs) Y).homology 3) :=
      have := subsingleton_singularHomology_of_noncompactSpace (R := ZMod m.natAbs) hY
        (ModuleCat.of (ZMod m.natAbs) (ULift.{0} (ZMod m.natAbs))) ULift.moduleEquiv
      this
    refine eq_zero_of_nsmul_eq_zero_of_subsingleton_homology (Int.natAbs_ne_zero.2 hm) h3 z ?_
    have hz : m • z = 0 := c.symm.injective ((map_zsmul c.symm.toAddEquiv m z).trans
      (hmz.trans c.symm.map_zero.symm))
    rcases Int.natAbs_eq m with h | h
    · exact (congrArg (· • z) h).symm.trans hz
    · exact neg_eq_zero.1 ((neg_zsmul z _).symm.trans ((congrArg (· • z) h).symm.trans hz))
  intro i
  match i with
  | 0 => exact ⟨(singularHomologyZeroLinearEquivOfPathConnected A X).trans
      (singularHomologyZeroLinearEquivOfPathConnected A Unit).symm⟩
  | i + 1 =>
    have : Subsingleton (singularHomology ℤ (i + 1) Unit) :=
      subsingleton_singularHomology_of_contractibleSpace A i.succ_ne_zero Unit
    have : Subsingleton (singularHomology ℤ (i + 1) Y) := by
      match i with
      | 0 => exact (hXY 1).some.toEquiv.subsingleton
      | 1 => exact hY2
      | 2 => exact subsingleton_singularHomology_of_noncompactSpace (R := ℤ) hY A ULift.moduleEquiv
      | i + 3 => exact subsingleton_singularHomology_of_lt (R := ℤ) hY (by omega) A ULift.moduleEquiv
    have : Subsingleton (singularHomology ℤ (i + 1) X) :=
      (hXY (i + 1)).some.symm.toEquiv.subsingleton
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end FiniteTypeFoundations

end
