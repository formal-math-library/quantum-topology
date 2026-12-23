import Canon.Lemmas.Checks.QuantumRep.EquivariantSegment
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.HalfPlaneLifts
import Canon.Lemmas.Teichmuller.ShearHolonomy
import Canon.QuantumRep.SUn.Teichmuller

/-!
# Equivalent marked complex structures

Goldman defines Teichmüller space by marked complex structures: homotopy equivalences `f : S → M`
of a surface `S` to Riemann surfaces, two of them being equivalent when a conformal isomorphism
`F : M → M'` makes `F ∘ f` homotopic to `f'`.  He then reads it in `Hom(π, G)/G` for
`G = PSL(2, ℝ)`, as `QuantumRep.SUn.SameMarkedStructure` does.  Both equivalences are the same.

If `F ∘ f` is homotopic to `f'`, the homotopy lifts to the upper half-plane and `F` to a Möbius map
that carries the one action of `π` to the other.  Conversely such a Möbius map gives `F`, and the
geodesic homotopy between two equivariant maps of the half-plane is equivariant.

## Main definitions

* `Checks.MarkedStructure.IsUniformisation h q`: `q` is the quotient of the half-plane by `h`.

## Main results

* `Checks.MarkedStructure.sameMarkedStructure_iff_exists_homotopic`
-/

open FlatConnection Function QuantumRep.SUn StatementNotions.OpenModuli Topology UpperHalfPlane
open scoped ContinuousMap Manifold MatrixGroups

noncomputable section

namespace Checks.MarkedStructure

variable {g : ℕ} {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [RiemannSurface M]
  [TopologicalSpace M'] [ChartedSpace ℂ M'] [RiemannSurface M'] {q : ℍ → M} {q' : ℍ → M'}

/-- The Riemann surface `M` is the quotient of the upper half-plane by the values of `h`. -/
structure IsUniformisation (h : SurfaceGroupExtension g →* SL(2, ℝ)) (q : ℍ → M) : Prop where
  isCoveringMap : IsCoveringMap q
  surjective : Surjective q
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q
  eq_iff (z w : ℍ) : q z = q w ↔ ∃ x, h x • z = w

/-- A continuous map that is constant on the fibres of a quotient map descends. -/
theorem exists_descend {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} (hf : IsQuotientMap f) {g : X → Z} (hg : Continuous g)
    (h : ∀ a b, f a = f b → g a = g b) : ∃ F : C(Y, Z), ∀ x, F (f x) = g x :=
  have hF : ∀ x, g (surjInv hf.surjective (f x)) = g x := fun _ =>
    h _ _ (surjInv_eq hf.surjective _)
  ⟨⟨fun y => g (surjInv hf.surjective y), hf.continuous_iff.2 (hg.congr fun _ => (hF _).symm)⟩, hF⟩

/-- Two points are one when a Möbius map carries the one action to the other. -/
theorem sameMarkedStructure_iff_exists_smul (hh : IsTeichmullerPoint h)
    (hh' : IsTeichmullerPoint h') :
    SameMarkedStructure h h' ↔ ∃ A : SL(2, ℝ), ∀ x (z : ℍ), A • h x • z = h' x • A • z := by
  refine ⟨fun ⟨_, _, a, ha⟩ => ?_, fun ⟨A, hA⟩ => ⟨hh, hh', A, fun x => ?_⟩⟩
  · obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
    refine ⟨A, fun x z => ?_⟩
    have := Teichmuller.sl2_smul_eq_of_mk_eq_mk (A := h' x) (B := A * h x * A⁻¹) (ha x) (A • z)
    rw [this, mul_smul, mul_smul, inv_smul_smul]
  · exact Teichmuller.sl2_mk_eq_mk_of_forall_smul_eq (A := h' x) (B := A * h x * A⁻¹) fun z => by
      rw [mul_smul, mul_smul, hA, smul_inv_smul]

/-- Two points are one exactly when the map `φ` of the quotients that carries the one marking to the
other is homotopic to a conformal isomorphism. -/
theorem sameMarkedStructure_iff_exists_homeomorph (hh : IsTeichmullerPoint h)
    (hh' : IsTeichmullerPoint h') (hq : IsUniformisation h q) (hq' : IsUniformisation h' q')
    {φ : C(M, M')} {U : C(ℍ, ℍ)} (hU : ∀ z, q' (U z) = φ (q z))
    (hUh : ∀ x z, U (h x • z) = h' x • U z) :
    SameMarkedStructure h h' ↔
      ∃ F : M ≃ₜ M', MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ φ.Homotopic (F : C(M, M')) := by
  rw [sameMarkedStructure_iff_exists_smul hh hh']
  constructor
  · rintro ⟨A, hA⟩
    have hqc := hq.isCoveringMap.continuous
    have hqc' := hq'.isCoveringMap.continuous
    have hA' : ∀ x (z : ℍ), A⁻¹ • h' x • z = h x • A⁻¹ • z := fun x z => by
      rw [inv_smul_eq_iff, hA, smul_inv_smul]
    have hqo : IsOpenQuotientMap q := ⟨hq.surjective, hqc, hq.isCoveringMap.isOpenMap⟩
    have hqo' : IsOpenQuotientMap q' := ⟨hq'.surjective, hqc', hq'.isCoveringMap.isOpenMap⟩
    -- the map of quotients
    obtain ⟨F₀, hF₀⟩ := exists_descend hqo.isQuotientMap (g := fun z => q' (A • z)) (by fun_prop)
      fun z w hzw => by
        obtain ⟨x, rfl⟩ := (hq.eq_iff z w).1 hzw
        exact (hq'.eq_iff _ _).2 ⟨x, (hA x z).symm⟩
    obtain ⟨F₁, hF₁⟩ := exists_descend hqo'.isQuotientMap (g := fun z => q (A⁻¹ • z)) (by fun_prop)
      fun z w hzw => by
        obtain ⟨x, rfl⟩ := (hq'.eq_iff z w).1 hzw
        exact (hq.eq_iff _ _).2 ⟨x, (hA' x z).symm⟩
    let F : M ≃ₜ M' :=
      { toFun := F₀
        invFun := F₁
        left_inv := fun m => by
          obtain ⟨z, rfl⟩ := hq.surjective m
          rw [hF₀, hF₁, inv_smul_smul]
        right_inv := fun m => by
          obtain ⟨z, rfl⟩ := hq'.surjective m
          rw [hF₁, hF₀, smul_inv_smul]
        continuous_toFun := F₀.continuous
        continuous_invFun := F₁.continuous }
    refine ⟨F, ?_, ?_⟩
    · intro m
      obtain ⟨z, rfl⟩ := hq.surjective m
      obtain ⟨e, he, hqe⟩ := hq.isCoveringMap.isLocalHomeomorph z
      have hs : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target :=
        RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e.open_source e.open_target
          (hqe ▸ hq.mdifferentiable).mdifferentiableOn e.bijOn e.invOn e.continuousOn_symm
      have hz : q z ∈ e.target := hqe ▸ e.map_source he
      have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℍ => q' (A • z) :=
        hq'.mdifferentiable.comp (mdifferentiable_smul (g := (A : GL (Fin 2) ℝ)) (by simp))
      refine ((hd _).comp (q z)
        (hs.mdifferentiableAt (e.open_target.mem_nhds hz))).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hz] with m hm
      refine Eq.trans ?_ (hF₀ (e.symm m))
      rw [hqe, e.right_inv hm]
      rfl
    · have := continuous_segment
      obtain ⟨H, hH⟩ := exists_descend (IsOpenQuotientMap.id.prodMap hqo).isQuotientMap
        (g := fun p : unitInterval × ℍ => q' (segment p.1 (U p.2) (A • p.2))) (by fun_prop)
        fun p r hpr => by
          obtain ⟨t, z⟩ := p
          obtain ⟨t', w⟩ := r
          obtain rfl : t = t' := congrArg Prod.fst hpr
          obtain ⟨x, rfl⟩ := (hq.eq_iff z w).1 (congrArg Prod.snd hpr)
          exact (hq'.eq_iff _ _).2 ⟨x, by rw [hUh, hA, segment_smul]⟩
      refine ⟨⟨H, fun m => ?_, fun m => ?_⟩⟩
      · obtain ⟨z, rfl⟩ := hq.surjective m
        rw [← hU, ← segment_zero (U z) (A • z)]
        exact hH (0, z)
      · obtain ⟨z, rfl⟩ := hq.surjective m
        refine (hH (1, z)).trans ?_
        rw [segment_one]
        exact (hF₀ z).symm
  · rintro ⟨F, hF, ⟨K⟩⟩
    have hqc := hq.isCoveringMap.continuous
    have hc := hq'.isCoveringMap
    have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have : LocallyPathConnectedSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    have hqx : ∀ x z, q (h x • z) = q z := fun x z => ((hq.eq_iff _ _).2 ⟨x, rfl⟩).symm
    have hqx' : ∀ x z, q' (h' x • z) = q' z := fun x z => ((hq'.eq_iff _ _).2 ⟨x, rfl⟩).symm
    -- the lift of the homotopy that starts at `U`
    obtain ⟨Φ, ⟨hΦ0, hΦ⟩, -⟩ := hc.existsUnique_continuousMap_lifts
      (⟨fun p : unitInterval × ℍ => K (p.1, q p.2), by fun_prop⟩ : C(unitInterval × ℍ, M'))
      (0, UpperHalfPlane.I) (U UpperHalfPlane.I) ((hU _).trans (K.apply_zero _).symm)
    have hΦq : ∀ t z, q' (Φ (t, z)) = K (t, q z) := fun t z => congrFun hΦ (t, z)
    have hΦU : ∀ z, Φ (0, z) = U z := congrFun (hc.eq_of_comp_eq (by fun_prop) U.continuous
      (funext fun z => (hΦq 0 z).trans ((K.apply_zero _).trans (hU z).symm)) _ hΦ0)
    have hΦh : ∀ x p, Φ (p.1, h x • p.2) = h' x • Φ p := fun x => congrFun
      (hc.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun p => by
        simp only [comp_apply, hΦq, hqx, hqx']) (0, UpperHalfPlane.I) (by rw [hΦU, hΦU, hUh]))
    -- its end is a Möbius map
    obtain ⟨G, hGe, hGq⟩ := hq.isCoveringMap.exists_lift_over hc F (e := UpperHalfPlane.I)
      (e' := Φ (1, UpperHalfPlane.I)) ((hΦq _ _).trans (K.apply_one _))
    have hGΦ : ∀ z, G z = Φ (1, z) := congrFun (hc.eq_of_comp_eq G.continuous (by fun_prop)
      (funext fun z => (hGq z).trans ((hΦq _ _).trans (K.apply_one _)).symm) _ hGe)
    have : RiemannSurface ℍ := {}
    have hGd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := mdifferentiable_of_comp hc.isLocalHomeomorph
      hq'.mdifferentiable G.continuous (by
        rw [show q' ∘ G = F ∘ q from funext hGq]; exact hF.comp hq.mdifferentiable)
    have hGd' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G.symm := mdifferentiable_of_comp G.isLocalHomeomorph hGd
      G.symm.continuous (by rw [G.self_comp_symm]; exact mdifferentiable_id)
    obtain ⟨A, hA⟩ := Kleinian.Uniformisation.exists_smul_eq_of_differentiableOn G.toEquiv
      (mdifferentiable_iff.1 (mdifferentiable_coe.comp hGd))
      (mdifferentiable_iff.1 (mdifferentiable_coe.comp hGd'))
    have hA' : ∀ z, Φ (1, z) = A • z := fun z => (hGΦ z).symm.trans (hA z)
    exact ⟨A, fun x z => by rw [← hA', ← hA', hΦh x (1, z)]⟩

/-- **Equivalent marked complex structures.**  Let `f : S → M` and `f' : S → M'` be marked complex
structures on a surface `S`, with `M` and `M'` the quotients of the upper half-plane by the values
of `h` and `h'`.  The markings induce `h` and `h'`: the change of marking `f' ∘ f⁻¹` has a lift `U`
that carries the action of `h` to that of `h'`.  Then `h` and `h'` give one point of Teichmüller
space exactly when there is a conformal isomorphism `F : M → M'` with `F ∘ f` homotopic to `f'`. -/
theorem sameMarkedStructure_iff_exists_homotopic {S : Type*} [TopologicalSpace S]
    (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h') (hq : IsUniformisation h q)
    (hq' : IsUniformisation h' q') (f : S ≃ₕ M) (f' : S ≃ₕ M') {U : C(ℍ, ℍ)}
    (hU : ∀ z, q' (U z) = f' (f.invFun (q z))) (hUh : ∀ x z, U (h x • z) = h' x • U z) :
    SameMarkedStructure h h' ↔ ∃ F : M ≃ₜ M', MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      ((F : C(M, M')).comp f.toFun).Homotopic f'.toFun := by
  rw [sameMarkedStructure_iff_exists_homeomorph hh hh' hq hq' (φ := f'.toFun.comp f.invFun) hU hUh]
  refine exists_congr fun F => and_congr_right fun _ => ⟨fun k => ?_, fun k => ?_⟩
  · have h1 := k.symm.comp (ContinuousMap.Homotopic.refl f.toFun)
    have h2 := (ContinuousMap.Homotopic.refl f'.toFun).comp f.left_inv
    exact h1.trans h2
  · have h1 := k.symm.comp (ContinuousMap.Homotopic.refl f.invFun)
    have h2 := (ContinuousMap.Homotopic.refl (F : C(M, M'))).comp f.right_inv
    exact h1.trans h2

end Checks.MarkedStructure
