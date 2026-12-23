/-
The alternating sums of algebraically split unit-framed links in every integral homology sphere.
-/
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.Manifold3.AlgebraicallySplitFiltration
import Canon.Lemmas.Manifold3.SurgeryOfHomologySphere
import Canon.Lemmas.Manifold3.UnitFramedBracket

/-!
# Alternating sums in an integral homology sphere

Surgery along an algebraically split unit-framed link in an integral homology sphere gives an
integral homology sphere: surgery on one component does, and the other components form an
algebraically split link with the same framings in the result.  So the alternating sum `[M, L]`
exists for every such link, in every integral homology sphere `M`.

## Main results

* `Checks.LinkBracket.exists_stage`: the other components after surgery on one.
* `Checks.LinkBracket.isIntegralHomologySphere_of_isTubeSurgery`
* `Checks.LinkBracket.exists_isLinkBracket_iff`
-/

open Set FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace Checks.LinkBracket

open Manifold3

/-- **Surgery on one component of an algebraically split link.**  Let the integral homology sphere
`M'` be obtained from `M` by surgery on the last component of an algebraically split link `L` with
`d + 1` components, along a tube `T`.  There is a map `j : M → M'`, smooth, injective and
orientation preserving off the last component, which carries the other components with their
solid tori to an algebraically split link in `M'`.  This link has the same framings, and surgery
on some of its components is surgery in `M` on the corresponding components of `L` and the last
one. -/
theorem exists_stage {d : ℕ} {M M' : BordismB.ClosedOrientedManifold 3}
    {L : Knot.Link (𝓡 3) M.carrier (d + 1)} {T : Knot.Tube L} (hL : IsAlgebraicallySplit L)
    (hM' : IsIntegralHomologySphere (𝓡 3) M'.carrier)
    (hS : Clasper.IsTubeSurgery M.orientation
      (fun i : (({Fin.last d} : Finset (Fin (d + 1))) : Type) => T i) M'.orientation) :
    ∃ (j : M.carrier → M'.carrier) (L₂ : Knot.Link (𝓡 3) M'.carrier d) (T₂ : Knot.Tube L₂),
      (∀ x ∈ (Set.range (L (Fin.last d)))ᶜ,
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x ∧ M.orientation.PreservesAt M'.orientation j x) ∧
      InjOn j (Set.range (L (Fin.last d)))ᶜ ∧ (∀ i, T₂ i = j ∘ T i.castSucc) ∧
      IsAlgebraicallySplit L₂ ∧
      (∀ (i : Fin d) (k : ℤ), T.HasFraming i.castSucc k → T₂.HasFraming i k) ∧
      ∀ (s : Finset (Fin d)) (N : BordismB.ClosedOrientedManifold 3),
        Clasper.IsTubeSurgery M.orientation
          (fun i : ((insert (Fin.last d) (s.map Fin.castSuccEmb) : Finset (Fin (d + 1))) : Type) =>
            T i) N.orientation →
        Clasper.IsTubeSurgery M'.orientation (fun i : s => T₂ i) N.orientation := by
  classical
  obtain ⟨hM, hlk⟩ := hL
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  obtain ⟨j, hjs, hjinj, hstage⟩ := hS.exists_stage
  have hcores : (Clasper.GraphClasper.tubeCores
      fun i : (({Fin.last d} : Finset (Fin (d + 1))) : Type) => T i) =
      Set.range (L (Fin.last d)) := by
    ext x
    simp only [Clasper.GraphClasper.tubeCores, mem_iUnion, mem_range]
    refine ⟨fun ⟨⟨i, hi⟩, t, ht⟩ => ?_, fun ⟨t, ht⟩ =>
      ⟨⟨_, Finset.mem_singleton_self _⟩, t, (T.core _ t).trans ht⟩⟩
    rw [Finset.mem_singleton] at hi
    subst hi
    exact ⟨t, (T.core _ t).symm.trans ht⟩
  rw [hcores] at hjinj
  replace hjs : ∀ x ∈ (Set.range (L (Fin.last d)))ᶜ,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x ∧ M.orientation.PreservesAt M'.orientation j x :=
    fun x hx => hjs x (hcores ▸ hx)
  have hV : ∀ k p, T (Fin.castSuccEmb k) p ∈ (Set.range (L (Fin.last d)))ᶜ := fun k p ⟨t, ht⟩ => by
    rw [← T.core] at ht
    exact Fin.castSucc_ne_last k (T.injective ht).1.symm
  obtain ⟨L₂, T₂, hT₂⟩ := Clasper.exists_tube_comp (N₁ := M'.carrier) T
    Fin.castSuccEmb (j := j) hV (fun y hy => (hjs y hy).1) hjinj
    fun y hy => (SurgeryData.bijective_mfderiv_of_preservesAt (hjs y hy).2).1
  have hL₂ : ∀ i t, L₂ i t = j (L i.castSucc t) := fun i t => by
    rw [← T₂.core, hT₂, Function.comp_apply, Fin.coe_castSuccEmb, T.core]
  have hXV : ∀ a : Fin d, ∀ y : L.complementOf {a.castSucc, Fin.last d},
      (y : M.carrier) ∈ (Set.range (L (Fin.last d)))ᶜ := fun a y ⟨t, ht⟩ =>
    (L.mem_complementOf _ _).1 y.2 _ (by simp) t ht
  have hrange : ∀ (a : Fin d) (y : L.complementOf {a.castSucc, Fin.last d}),
      j y ∈ (Set.range (L₂ a))ᶜ := fun a y ⟨t, ht⟩ => by
    rw [hL₂] at ht
    refine (L.mem_complementOf _ _).1 y.2 _ (Finset.mem_insert_self _ _) t
      (hjinj ?_ (hXV a y) ht)
    rw [← T.core]
    exact hV a _
  let jm : ∀ a : Fin d,
      C(L.complementOf {a.castSucc, Fin.last d}, ↥(Set.range (L₂ a))ᶜ) := fun a =>
    ⟨fun y => ⟨j y, hrange a y⟩, Continuous.subtype_mk
      (continuous_iff_continuousAt.2 fun y : L.complementOf {a.castSucc, Fin.last d} =>
        (hjs y.1 (hXV a y)).1.continuousAt.comp continuous_subtype_val.continuousAt) _⟩
  refine ⟨j, L₂, T₂, hjs, hjinj, hT₂, ⟨hM', fun i k hik => ?_⟩, fun i k hik => ?_,
    fun s N hN => ?_⟩
  · -- the new link is algebraically split
    have hmem : ∀ t, L k.castSucc t ∈ L.complementOf {i.castSucc, Fin.last d} := fun t => by
      rw [← T.core]
      refine T.apply_mem_complementOf ?_ _
      simp [hik.symm, Fin.castSucc_ne_last]
    let x₀ : L.complementOf {i.castSucc, Fin.last d} := ⟨L k.castSucc 0, hmem 0⟩
    let core : Path x₀ x₀ :=
      { toFun := fun s => ⟨L k.castSucc (2 * Real.pi * s), hmem _⟩
        continuous_toFun :=
          Continuous.subtype_mk ((L.contMDiff _).continuous.comp (by fun_prop)) _
        source' := Subtype.ext (by simp [x₀])
        target' := Subtype.ext (by simpa [x₀] using L.periodic k.castSucc 0) }
    exact abelianization_fromPath_eq_one_of_map (jm i) (p := core)
      (fun s => Subtype.ext (hL₂ k _))
      (T.abelianization_component_eq_one_of_pair hM M.orientation
        ((Fin.castSucc_injective _).ne hik) (Fin.castSucc_ne_last k).symm (hlk _ _ _)
        (hlk _ _ _) core fun s => rfl)
  · -- the framings do not change
    have hmem : ∀ t, ∀ {w : ℂ}, w ≠ 0 →
        T i.castSucc (t, w) ∈ L.complementOf {i.castSucc, Fin.last d} := fun t w hw =>
      T.apply_mem_complementOf_of_ne_zero _ _ t hw
    let x₀ : L.complementOf {i.castSucc, Fin.last d} :=
      ⟨T i.castSucc (0, 1), hmem 0 one_ne_zero⟩
    let par : Path x₀ x₀ :=
      { toFun := fun s => ⟨T i.castSucc (2 * Real.pi * s, 1), hmem _ one_ne_zero⟩
        continuous_toFun := Continuous.subtype_mk ((T.continuous _).comp (by fun_prop)) _
        source' := Subtype.ext (by simp [x₀])
        target' := Subtype.ext (by simpa [x₀] using T.periodic i.castSucc 0 1) }
    let mer : Path x₀ x₀ :=
      { toFun := fun s => ⟨T i.castSucc (0, Complex.exp (2 * Real.pi * s * Complex.I)),
          hmem _ (Complex.exp_ne_zero _)⟩
        continuous_toFun := Continuous.subtype_mk ((T.continuous _).comp (by fun_prop)) _
        source' := Subtype.ext (by simp [x₀])
        target' := Subtype.ext (by simp [x₀, Complex.exp_two_pi_mul_I]) }
    exact abelianization_fromPath_eq_zpow_of_map (jm i) (p₁ := par) (p₂ := mer)
      (fun s => Subtype.ext (congrFun (hT₂ i) _)) (fun s => Subtype.ext (congrFun (hT₂ i) _))
      (T.abelianization_parallel_eq_zpow_of_pair hM M.orientation
        (Fin.castSucc_ne_last i).symm (hlk _ _ _) hik par mer (fun s => rfl) fun s => rfl)
  · -- the surgeries on the sublinks of the new link
    let g : (({Fin.last d} : Finset (Fin (d + 1))) : Type) ⊕ ↥s →
        ((insert (Fin.last d) (s.map Fin.castSuccEmb) : Finset (Fin (d + 1))) : Type) :=
      Sum.elim
        (fun i => ⟨i.1, by rw [Finset.mem_singleton.1 i.2]; exact Finset.mem_insert_self _ _⟩)
        (fun i => ⟨i.1.castSucc, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ i.2)⟩)
    have hg : Function.Bijective g := by
      refine ⟨?_, fun c => ?_⟩
      · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) h <;> have h' := congrArg Subtype.val h <;>
          simp only [g, Sum.elim_inl, Sum.elim_inr] at h'
        · exact congrArg Sum.inl (Subtype.ext h')
        · exact absurd (h'.symm.trans (Finset.mem_singleton.1 ha)) (Fin.castSucc_ne_last _)
        · exact absurd (h'.trans (Finset.mem_singleton.1 hb)) (Fin.castSucc_ne_last _)
        · exact congrArg Sum.inr (Subtype.ext (Fin.castSucc_injective _ h'))
      · obtain ⟨c, hc⟩ := c
        rcases Finset.mem_insert.1 hc with rfl | hc'
        · exact ⟨Sum.inl ⟨_, Finset.mem_singleton_self _⟩, rfl⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hc'
          exact ⟨Sum.inr ⟨a, ha⟩, rfl⟩
    rw [show (fun i : ↥s => T₂ i) = fun i : ↥s => j ∘ T i.1.castSucc from
      funext fun i => hT₂ i]
    refine hstage _ ?_
    rw [show Sum.elim (fun i : (({Fin.last d} : Finset (Fin (d + 1))) : Type) => T i)
        (fun i : ↥s => T i.1.castSucc) = fun q => T (g q) from
      funext fun q => by rcases q with q | q <;> rfl]
    exact (Clasper.isTubeSurgery_reindex_iff
      (κ := fun i : ((insert (Fin.last d) (s.map Fin.castSuccEmb) : Finset (Fin (d + 1))) :
        Type) => T i) (Equiv.ofBijective g hg)).2 hN

/-- Surgery along an algebraically split unit-framed link of an integral homology sphere gives an
integral homology sphere. -/
theorem isIntegralHomologySphere_of_isTubeSurgery {d : ℕ} {M W : BordismB.ClosedOrientedManifold 3}
    {L : Knot.Link (𝓡 3) M.carrier d} {T : Knot.Tube L} (hL : IsAlgebraicallySplit L)
    (hT : T.HasUnitFraming)
    (h : Clasper.IsTubeSurgery M.orientation (fun i => T i) W.orientation) :
    IsIntegralHomologySphere (𝓡 3) W.carrier := by
  induction d generalizing M with
  | zero =>
    obtain ⟨Φ, -⟩ := (Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 h
    exact Clasper.isIntegralHomologySphere_of_homeomorph Φ.toHomeomorph hL.1
  | succ d ih =>
    classical
    obtain ⟨ε, hε⟩ := hT
    -- surgery on the last component alone
    let f : Fin 1 ↪ Fin (d + 1) := ⟨fun _ => Fin.last d, fun _ _ _ => Subsingleton.elim _ _⟩
    let U : Knot.Tube (L.sublink f) :=
      { toFun := fun a => T (f a)
        contMDiff' := fun a => T.contMDiff (f a)
        periodic' := fun a => T.periodic (f a)
        mfderiv_injective' := fun a => T.mfderiv_injective (f a)
        injective' := fun _ _ _ _ _ _ h => ⟨f.injective (T.injective h).1, (T.injective h).2⟩
        core' := fun a => T.core (f a) }
    obtain ⟨M', hM'⟩ := exists_closed_isOrientedDehnSurgery M U
      (fun a => h.preserves (f a)) (p := fun _ => 0) (q := fun _ => 1)
      fun _ => isCoprime_zero_left.2 isUnit_one
    have h1 : IsOrientedDehnSurgery M.orientation (U.twist fun _ => -(ε (Fin.last d) : ℤ))
        (fun _ => (ε (Fin.last d) : ℤ)) (fun _ => 1) M'.orientation :=
      IsOrientedDehnSurgery.twist (by simpa using hM')
    have h2 : (U.twist fun _ => -(ε (Fin.last d) : ℤ)).IsZeroFramed :=
      (Knot.Tube.isZeroFramed_iff_forall_hasFraming_zero _).2 fun i => by
        have h3 : U.HasFraming i (ε (Fin.last d)) := hε (Fin.last d)
        simpa using (U.hasFraming_twist_iff (fun _ => -(ε (Fin.last d) : ℤ)) i _).2 h3
    have h3 := h1.isIntegralHomologySphere_of_isIntegralHomologySphere hL.1 h2
      ((Int.units_eq_one_or (ε (Fin.last d))).imp (fun h => by simp [h]) fun h => by simp [h])
    -- the other components in the result
    obtain ⟨-, L₂, T₂, -, -, -, hL₂, hT₂, hstage⟩ := exists_stage
      (T := T) (M' := M') hL h3
      ⟨1, (Equiv.ofUnique _ _), L.sublink f, U, fun _ => rfl, hM'⟩
    refine ih hL₂ ⟨fun i => ε i.castSucc, fun i => hT₂ i _ (hε i.castSucc)⟩ ?_
    have h4 := hstage Finset.univ W ((Clasper.isTubeSurgery_reindex_iff
      (κ := fun i => T i) (Equiv.subtypeUnivEquiv fun i => by
        induction i using Fin.lastCases <;> simp)).2 h)
    exact (Clasper.isTubeSurgery_reindex_iff (κ := fun i => T₂ i)
      (Equiv.subtypeUnivEquiv Finset.mem_univ)).1 h4

/-- **The alternating sum `[M, L]` exists.**  An algebraically split unit-framed link in an
integral homology sphere `M` has an alternating sum exactly when its solid tori are positively
oriented. -/
theorem exists_isLinkBracket_iff (R : Type*) [CommRing R] {d : ℕ}
    {M : BordismB.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier d} {T : Knot.Tube L}
    (hL : IsAlgebraicallySplit L) (hT : T.HasUnitFraming) :
    (∃ x, IsLinkBracket R T x) ↔ T.PreservesOrientation M.orientation := by
  classical
  refine ⟨fun ⟨_, _, _, hS, _⟩ i => (hS Finset.univ).preserves ⟨i, Finset.mem_univ i⟩,
    fun ho => ?_⟩
  obtain ⟨ε, hε⟩ := hT
  -- surgery along each sublink
  have key : ∀ s : Finset (Fin d), ∃ W : BordismB.ClosedOrientedManifold 3,
      IsIntegralHomologySphere (𝓡 3) W.carrier ∧
        Clasper.IsTubeSurgery M.orientation (fun i : s => T i) W.orientation := by
    intro s
    let e : Fin s.card ≃ s := s.equivFin.symm
    let f : Fin s.card ↪ Fin d := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    let T' : Knot.Tube (L.sublink f) :=
      { toFun := fun a => T (f a)
        contMDiff' := fun a => T.contMDiff (f a)
        periodic' := fun a => T.periodic (f a)
        mfderiv_injective' := fun a => T.mfderiv_injective (f a)
        injective' := fun _ _ _ _ _ _ h => ⟨f.injective (T.injective h).1, (T.injective h).2⟩
        core' := fun a => T.core (f a) }
    obtain ⟨W, hW⟩ := exists_closed_isOrientedDehnSurgery M T' (fun a => ho (f a))
      (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
    exact ⟨W, isIntegralHomologySphere_of_isTubeSurgery (L := L.sublink f) (T := T')
      ⟨hL.1, fun a b h => hL.2 (f a) (f b) (f.injective.ne h)⟩
      ⟨fun a => ε (f a), fun a => hε (f a)⟩ ⟨_, Equiv.refl _, _, T', fun _ => rfl, hW⟩,
      s.card, e, L.sublink f, T', fun _ => rfl, hW⟩
  choose W hW hS using key
  exact ⟨_, W, hW, hS, rfl⟩

end Checks.LinkBracket

end
