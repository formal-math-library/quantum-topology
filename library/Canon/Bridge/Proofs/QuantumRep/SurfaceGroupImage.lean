import Canon.Bridge.Proofs.QuantumRep.PuncturedOperator
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.InducedAlgebra
import Canon.Lemmas.Surface.PointPush.Hom
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SurfaceGroupTransport
import Canon.QuantumRep.SurfaceGroup

/-!
# Orders of the images of loop classes in the two parts of the library

The quantum representation of a surface group of this library detects infinite order as soon as
the images of a conjugate class in the other part of the library all have infinite order: the operator space
maps equivariantly onto the operator algebra of the coloured surface, and an isotopy carrying the
base point along a path carries the images of a class to those of its conjugate.

## Main results

* `QuantumRep.colouredQuantumRepresentation_pow_eq_one_of_rep`: finite order passes from the
  operator space to the operator algebra.
* `QuantumRep.not_isOfFinOrder_surfaceGroupRep`: infinite order passes back.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- A diffeomorphism acting trivially on the operator space fixes the images of skeins in the
operator algebra of the coloured surface. -/
theorem puncturedOperatorMap_map_eq_self [SecondCountableTopology S]
    (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ) (P : Finset S)
    (c : ConnectedComponents ((𝓡 2).boundary S) → ℕ) (d : S → ℕ)
    (f : Surface.diffeoGroup o (P : Set S))
    (hd : PreservesColours d (QuotientGroup.mk f : Surface.Mod o (P : Set S)))
    (hf : rep o (P : Set S) A c d (QuotientGroup.mk f) hd = 1)
    (x : Skein.SkeinAlgebra (o.restrictOpens (punctured (P : Set S))) ℂ A) :
    puncturedOperatorMap o A P d
        (Skein.SkeinModule.map _ _ ℂ A (thickenedHomeo (f : S ≃ₜ S) f.2.2) x) =
      puncturedOperatorMap o A P d x := by
  refine LinearMap.congr_fun
    (f := (puncturedOperatorMap o A P d).toLinearMap.comp (Skein.SkeinModule.map _ _ ℂ A
      (thickenedHomeo (f : S ≃ₜ S) f.2.2)))
    (g := (puncturedOperatorMap o A P d).toLinearMap)
    (LinearMap.ext_on_range (Skein.SkeinModule.span_range_mk _ ℂ A) fun L => ?_) x
  obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
  have hval := rep_mk_of_shadow (A := A) (c := c) hd f rfl hL'
  rw [hf] at hval
  rw [LinearMap.comp_apply, skeinMap_mk f.2 A hL']
  have h0 := puncturedOperatorMap_eq_zero_of_mem_relations o A P c d
    ((Submodule.Quotient.eq _).1 hval)
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- A colour-preserving mapping class of a diffeomorphism fixes the image of every skein whose
image the diffeomorphism fixes. -/
theorem colouredQuantumRepresentation_puncturedOperatorMap [SecondCountableTopology S]
    (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ) {P : Finset S}
    (n : Canon.QuantumRep.suTwoColours (orderOf (A ^ 4)))
    (f : Surface.diffeoGroup o (P : Set S))
    {z : Skein.SkeinAlgebra (o.restrictOpens (punctured (P : Set S))) ℂ A}
    (hz : puncturedOperatorMap o A P (fun _ => (n : ℕ))
        (Skein.SkeinModule.map _ _ ℂ A (thickenedHomeo (f : S ≃ₜ S) f.2.2) z) =
      puncturedOperatorMap o A P (fun _ => (n : ℕ)) z)
    (φ : Canon.QuantumRep.colourPreservingSubgroup o.toOther (P := P) fun _ => (n : ℕ))
    (hφ : (φ : Canon.MappingClassGroup o.toOther (P : Set S)) =
      Canon.MappingClassGroup.mk o.toOther _ (Surface.diffeoGroupEquivOther o (P : Set S) f)) :
    Canon.colouredQuantumRepresentation o.toOther ℂ A (P := P) (fun _ => n) φ
        (puncturedOperatorMap o A P (fun _ => (n : ℕ)) z) =
      puncturedOperatorMap o A P (fun _ => (n : ℕ)) z := by
  obtain ⟨y, hy, hy'⟩ := exists_puncturedOperatorMap_eq o A P (fun _ => (n : ℕ)) f z
  rw [hz, ← hφ] at hy'
  exact (congrArg _ hy).trans
    ((Canon.colouredQuantumRepresentation_apply o.toOther ℂ A (fun _ => n) φ y).trans hy'.symm)

/-- If a power of the action of a diffeomorphism of a marked surface on the operator space is
trivial, so is that power of its action on the operator algebra of the coloured surface. -/
theorem colouredQuantumRepresentation_pow_eq_one_of_rep [SecondCountableTopology S]
    (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ) {P : Finset S} {P' : Set S}
    (hP : P' = (P : Set S)) (c : ConnectedComponents ((𝓡 2).boundary S) → ℕ)
    (n : Canon.QuantumRep.suTwoColours (orderOf (A ^ 4))) (f : Surface.diffeoGroup o P') (N : ℕ)
    (hN : rep o P' A c (fun _ => (n : ℕ)) (QuotientGroup.mk f) ^ N = 1)
    (g : Canon.markedDiffeomorphismGroup o.toOther (P : Set S))
    (hg : ∀ x, (g : S ≃ₜ S) x = (f : S ≃ₜ S) x)
    (h : Canon.MappingClassGroup.mk o.toOther _ g ∈
      Canon.QuantumRep.colourPreservingSubgroup o.toOther (P := P) fun _ => (n : ℕ)) :
    Canon.colouredQuantumRepresentation o.toOther ℂ A (P := P) (fun _ => n) ⟨_, h⟩ ^ N = 1 := by
  subst hP
  obtain rfl : g = Surface.diffeoGroupEquivOther o (P : Set S) f :=
    Subtype.ext (Homeomorph.ext fun x => hg x)
  have hall : ∀ φ : Surface.Mod o (P : Set S), PreservesColours (fun _ => (n : ℕ)) φ :=
    preservesColours_of_forall_eq fun _ _ _ _ => rfl
  rw [← repHom_apply hall, ← map_pow, ← QuotientGroup.mk_pow, repHom_apply] at hN
  have hfix := puncturedOperatorMap_map_eq_self o A P c (fun _ => (n : ℕ)) (f ^ N) (hall _) hN
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨z, rfl⟩ := puncturedOperatorMap_surjective o A P (fun _ => (n : ℕ)) x
  rw [AlgEquiv.one_apply, ← map_pow]
  exact colouredQuantumRepresentation_puncturedOperatorMap o A n (f ^ N) (hfix z) _
    (by rw [SubgroupClass.coe_pow, map_pow, map_pow])

omit [T2Space S] in
/-- The final stage of a smooth family of diffeomorphisms from the identity preserves
orientation. -/
theorem isOrientationPreserving_of_family (o : Canon.ManifoldOrientation (𝓡 2) S)
    (Φ : ℝ → (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S))
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun z : ℝ × S => Φ z.1 z.2)
    (h0 : ∀ x, Φ 0 x = x) : Canon.IsOrientationPreserving o o (Φ 1) := by
  intro w
  refine Canon.preservesOrientation_family (f := fun z : ℝ × S => Φ z.1 z.2)
    (fun t => (hΦ.of_le (by simp)).contMDiffAt) (fun t => ?_) _ o ?_
  · exact Canon.bijective_differential_of_leftInverse
      ((Φ t).contMDiff.mdifferentiableAt (by simp))
      ((Φ t).symm.contMDiff.mdifferentiableAt (by simp)) (Φ t).symm_apply_apply
  · rw [show (fun v => Φ 0 v) = id from funext h0, h0]
    exact Canon.isOrientationPreserving_id o w

/-- An orientation preserving diffeomorphism carries the base point along a path and every loop
class to its conjugate along it. -/
theorem exists_diffeomorph_mapOfEq_eq (o : Canon.ManifoldOrientation (𝓡 2) S) {x₀ x₁ : S}
    (q : Path x₀ x₁) :
    ∃ (Ψ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (hΨ : Ψ x₀ = x₁), Canon.IsOrientationPreserving o o Ψ ∧
      ∀ γ, FundamentalGroup.mapOfEq (⟨Ψ, Ψ.continuous⟩ : C(S, S)) hΨ γ =
        FundamentalGroup.fundamentalGroupMulEquivOfPath q γ := by
  obtain ⟨Ψ, hΨ, hΨ0, -, q', hq', hqq⟩ :=
    Canon.PointPush.isCarried (E := EuclideanSpace ℝ (Fin 2)) q
  obtain rfl : Ψ 1 x₀ = x₁ := by simpa using (hq' 1).symm.trans q'.target
  refine ⟨Ψ 1, rfl, isOrientationPreserving_of_family o Ψ hΨ hΨ0, fun γ => ?_⟩
  let H : (ContinuousMap.id S).Homotopy ⟨Ψ 1, (Ψ 1).continuous⟩ :=
    { toFun := fun z => Ψ z.1 z.2
      continuous_toFun := hΨ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => by simp [hΨ0]
      map_one_left := fun x => by simp }
  have e : H.evalAt x₀ = q' := Path.ext (funext fun t => (hq' t).symm)
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  refine (FundamentalGroup.map_eq_mulEquivOfPath_evalAt H x₀ γ).trans ?_
  rw [FundamentalGroup.map_id_apply, e]
  exact DFunLike.congr_fun (FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hqq) γ

/-- The point push along a loop class is the class of a diffeomorphism that pushes the base point
along it in both parts of the library. -/
theorem exists_isPointPush_pointPush (o : Manifold.Orientation (𝓡 2) S) (x₀ : S)
    (γ : FundamentalGroup S x₀) :
    ∃ (f : Surface.diffeoGroup o {x₀})
      (f' : Canon.markedDiffeomorphismGroup o.toOther (({x₀} : Finset S) : Set S))
      (φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S), (QuotientGroup.mk f : Surface.Mod o {x₀}) =
        Surface.Mod.pointPush o x₀ BoundarylessManifold.isInteriorPoint γ ∧
      (∀ x, (f' : S ≃ₜ S) x = (f : S ≃ₜ S) x) ∧ Canon.IsPointPush x₀ γ φ ∧
      ∀ x, (f' : S ≃ₜ S) x = φ x := by
  obtain ⟨f, hf⟩ := Surface.exists_isPushAlong o BoundarylessManifold.isInteriorPoint γ
  have hmk := hf.mk_eq_pointPush BoundarylessManifold.isInteriorPoint
  obtain ⟨F, hF, hFs, hF0, hF1, p, hp, hpγ⟩ := hf
  let Φ : ℝ → (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) := fun t =>
    { toEquiv := (F t).toEquiv
      contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup (hF t)
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup (hF t) }
  exact ⟨f, ⟨(f : S ≃ₜ S), (Surface.diffeoGroupEquivOther o {x₀} f).2.1,
    (Surface.diffeoGroupEquivOther o {x₀} f).2.2.1, by rw [Finset.coe_singleton]; exact f.2.2⟩,
    Φ 1, hmk, fun _ => rfl, ⟨Φ, hFs, fun x => DFunLike.congr_fun hF0 x, fun _ => rfl,
      fun t x hx => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
        exact absurd hx (Set.notMem_empty x), p, hp, hpγ⟩,
    fun x => (DFunLike.congr_fun hF1 x).symm⟩

/-- If every image of a conjugate of the loop class `γ` along a path has infinite order, so has
the quantum representation of `γ`. -/
theorem not_isOfFinOrder_surfaceGroupRep {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (o : Manifold.Orientation (𝓡 2) S) {x₀ x₁ : S} (q : Path x₀ x₁) (γ : FundamentalGroup S x₀)
    {r : ℕ} (hr : 2 ≤ r) (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)})
    (h : ∀ ρ, Canon.QuantumRep.IsSurfaceGroupImage o.toOther x₁ (A : ℂˣ)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ) ρ → ¬ IsOfFinOrder ρ) :
    ¬ IsOfFinOrder (surfaceGroupRep o x₀ r A γ) := by
  have := hS.compactSpace
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  intro hfin
  obtain ⟨N, hN, hρN⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have hord : orderOf ((A : ℂˣ) ^ 4) = r := (A.2.pow (by omega) rfl).eq_orderOf.symm
  have hsurf : Canon.IsSurfaceOfType g 0 S := hS.isSurfaceOfType
  -- the push
  obtain ⟨f, f', φ, hmk, hff', hpush, hφ⟩ := exists_isPointPush_pointPush o x₀ γ
  have himage : Canon.QuantumRep.IsSurfaceGroupImage o.toOther x₀ (A : ℂˣ) γ
      (fun n => Canon.colouredQuantumRepresentation o.toOther ℂ (A : ℂˣ) (P := {x₀}) (fun _ => n)
        ⟨Canon.MappingClassGroup.mk o.toOther _ f', fun _ => rfl⟩) :=
    ⟨⟨g, hsurf⟩, hord.symm ▸ hr, φ, f', hpush, hφ, fun _ => ⟨fun _ => rfl, rfl⟩⟩
  have hfin₀ : IsOfFinOrder (fun n : Canon.QuantumRep.suTwoColours (orderOf ((A : ℂˣ) ^ 4)) =>
      Canon.colouredQuantumRepresentation o.toOther ℂ (A : ℂˣ) (P := {x₀}) (fun _ => n)
        ⟨Canon.MappingClassGroup.mk o.toOther _ f', fun _ => rfl⟩) := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, funext fun n => ?_⟩
    have hn : (n : ℕ) < r - 1 := by
      have h' : (n : ℕ) < orderOf ((A : ℂˣ) ^ 4) - 1 := Finset.mem_range.1 n.2
      omega
    refine colouredQuantumRepresentation_pow_eq_one_of_rep o A (Finset.coe_singleton x₀).symm 0 n
      f N ?_ f' hff' fun _ => rfl
    have h' := congrFun hρN ⟨(n : ℕ), hn⟩
    rw [Pi.pow_apply, surfaceGroupRep] at h'
    simp only [← hmk] at h'
    exact h'
  -- the diffeomorphism carrying the base point along the path
  obtain ⟨Ψ, hx, hΨ, hmap⟩ := exists_diffeomorph_mapOfEq_eq o.toOther q
  obtain ⟨ρ', hρ', himp⟩ := Canon.QuantumRep.exists_isSurfaceGroupImage_map Ψ hΨ hx himage
  rw [hmap] at hρ'
  exact h ρ' hρ' (himp hfin₀)

end QuantumRep
