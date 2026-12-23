import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inducing
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.LiftExists
import Canon.Lemmas.DefectTQFT.AGS.RelatorSign
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Surface.CutSystem.Action.Proofs.CurveHomotopy

/-!
# Automorphisms fixing the word around the cilium are lifts

In positive genus an automorphism of the free group on the loops of a fat graph that fixes the
word around the cilium lifts an orientation-preserving diffeomorphism.

Route: it induces an automorphism of the fundamental group of the closed surface, which a
homeomorphism realises by the theorem of Dehn, Nielsen and Baer; this is homotopic to a
diffeomorphism, which cannot reverse orientation, as it would then also have an automorphism
inverting the word as a lift, and two automorphisms equal on homology cannot do both.

## Main results

* `DefectTQFT.AGS.exists_diffeoGroup_isLift`
-/

open Set Function Topology FactorizationHomology
open scoped Manifold ContDiff unitInterval commutatorElement
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath Concat)

noncomputable section

namespace DefectTQFT.AGS

/-- The word around the cilium is a product of commutators. -/
theorem boundaryWord_mem_commutator (g : ℕ) :
    boundaryWord g ∈ commutator (FreeGroup (Fin (2 * g))) := by
  rw [boundaryWord_eq_prod]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  rw [show handleA i * (handleB i)⁻¹ * (handleA i)⁻¹ * handleB i = ⁅handleA i, (handleB i)⁻¹⁆ by
    rw [commutatorElement_def, inv_inv]]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Two changes of base point along paths to the same point differ by a conjugation. -/
theorem basepointChange_eq_conj {S : Type*} [TopologicalSpace S] {y x : S} (γ γ' : Path y x)
    (a : Concat S y) :
    Concat.basepointChange γ a = (Concat.mk (γ'.symm.trans γ))⁻¹ *
      Concat.basepointChange γ' a * Concat.mk (γ'.symm.trans γ) := by
  induction a using MulOpposite.rec' with | _ a =>
  induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
  show Concat.mk (γ.symm.trans (p.trans γ)) = Concat.mk _ * Concat.mk (γ'.symm.trans (p.trans γ')) *
    Concat.mk _
  rw [FundamentalGroup.Concat.mk_mul_mk, FundamentalGroup.Concat.mk_mul_mk]
  refine congrArg MulOpposite.op (congrArg fromPath ?_)
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ')
      (Path.Homotopic.Quotient.mk γ').symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ')
      (Path.Homotopic.Quotient.mk γ').symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}

/-- An automorphism fixing the word around the cilium lifts a homeomorphism. -/
theorem exists_homeomorph_isLift (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) {ρ : MulAut (FreeGroup (Fin (2 * g)))}
    (hρ : ρ (boundaryWord g) = boundaryWord g) : ∃ f : S ≃ₜ S, IsLiftAlong g e.toMap f ρ := by
  let x := e.toMap (basePoint (standardPattern g))
  let φC := (Concat.map e.toMap rfl).comp (graphClassHom (standardPattern g))
  have hsurj : Surjective φC := surjective_map_graphClassHom hg hS e
  have hN : φC.ker.map (ρ : FreeGroup (Fin (2 * g)) →* FreeGroup (Fin (2 * g))) = φC.ker := by
    rw [ker_map_graphClassHom hg hS e, Subgroup.map_normalClosure _ _ ρ.surjective, image_singleton]
    show Subgroup.normalClosure {ρ (boundaryWord g)} = _
    rw [hρ]
  let E := QuotientGroup.quotientKerEquivOfSurjective φC hsurj
  let φ : MulAut (Concat S x) := (E.symm.trans (QuotientGroup.congr φC.ker φC.ker ρ hN)).trans E
  have hφ : ∀ a, φ (φC a) = φC (ρ a) := fun a => by
    have h1 : E.symm (φC a) = QuotientGroup.mk a := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    show E (QuotientGroup.congr _ _ ρ hN (E.symm (φC a))) = _
    rw [h1]
    rfl
  obtain ⟨f, hx, b, hb⟩ := hS.exists_homeomorph_map_eq_conj hg (MulEquiv.op.symm φ)
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath b⁻¹)
  have key : ∀ (y : S) (h : f x = y) (q : Path y x) (a : FundamentalGroup S x),
      fundamentalGroupMulEquivOfPath q (FundamentalGroup.mapOfEq (f : C(S, S)) h a) =
        fundamentalGroupMulEquivOfPath (q.cast h rfl)
          (FundamentalGroup.mapOfEq (f : C(S, S)) rfl a) := by
    rintro y rfl q a
    rfl
  refine ⟨f, hρ, l.cast hx rfl, fun a => ?_⟩
  show φC (ρ a) = Concat.basepointChange _ (Concat.map (f : C(S, S)) rfl (φC a))
  rw [← hφ a]
  apply MulOpposite.unop_injective
  show _ = fundamentalGroupMulEquivOfPath (l.cast hx rfl)
    (FundamentalGroup.mapOfEq (f : C(S, S)) rfl (φC a).unop)
  rw [← key _ hx l, hb, FundamentalGroup.fundamentalGroupMulEquivOfPath_loop,
    show fromPath (Path.Homotopic.Quotient.mk l) = b⁻¹ from hl, ← MulAut.mul_apply, ← map_mul,
    inv_mul_cancel, map_one]
  rfl

/-- A homeomorphism of the plane that reflects it. -/
theorem exists_plane_reflection :
    ∃ κ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2), (∀ v, κ v = !₂[v 0, -v 1]) ∧
      ∀ v, -Canon.coordReflection 2 v = κ v := by
  refine ⟨(Canon.coordReflection 2).toHomeomorph.trans (Homeomorph.neg _),
    fun v => ?_, fun v => rfl⟩
  ext i
  fin_cases i <;> simp [Canon.coordReflection_apply]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  [T2Space S] in
/-- A homeomorphism of local degree other than one at the centre of a disc has local degree one
from it to the reflected disc. -/
theorem exists_reflected_plane {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D)
    {f : S ≃ₜ S}
    (hfix : f (D 0) = D 0)
    (hnot : ¬ Canon.IsOrientationPreservingAt
      (fun v => (hD.toOpenPartialHomeomorph D).symm (f (D v))) 0) :
    ∃ (D₁ : EuclideanSpace ℝ (Fin 2) → S) (hD₁ : IsOpenEmbedding D₁), D₁ 0 = D 0 ∧
      (∀ t : I, D₁ !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] =
        D !₂[Real.cos (2 * Real.pi * (σ t : ℝ)), Real.sin (2 * Real.pi * (σ t : ℝ))]) ∧
      Canon.IsOrientationPreservingAt
        (fun v => (hD₁.toOpenPartialHomeomorph D₁).symm (f (D v))) 0 := by
  obtain ⟨κ, hκ, hκr⟩ := exists_plane_reflection
  let G := (hD.toOpenPartialHomeomorph D).trans
    (f.toOpenPartialHomeomorph.trans (hD.toOpenPartialHomeomorph D).symm)
  have hGs : (0 : EuclideanSpace ℝ (Fin 2)) ∈ G.source := by
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    show f (D 0) ∈ (hD.toOpenPartialHomeomorph D).target
    rw [hfix, hD.toOpenPartialHomeomorph_target]
    exact mem_range_self 0
  have hp := (Canon.isOrientationPreservingAt_or_reflection hGs).resolve_left hnot
  have hD₁ : IsOpenEmbedding (D ∘ κ) := hD.comp κ.isOpenEmbedding
  refine ⟨D ∘ κ, hD₁, ?_, fun t => ?_, ?_⟩
  · rw [comp_apply, hκ]
    congr 1
    ext i
    fin_cases i <;> simp
  · rw [comp_apply, hκ]
    congr 1
    ext i
    fin_cases i <;> simp [unitInterval.coe_symm_eq, mul_sub, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub]
  · have hk := Gauge.SplittingTorsion.isOrientationPreservingAt_neg_comp hp
    refine Canon.isOrientationPreservingAt_iff.2
      (Canon.HasLocalClass.congr (Canon.isOrientationPreservingAt_iff.1 hk) ?_)
    have hnear : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), f (D v) ∈ range D :=
      (f.continuous.comp hD.continuous).continuousAt.preimage_mem_nhds
        (hD.isOpen_range.mem_nhds (by rw [comp_apply, hfix]; exact ⟨0, rfl⟩))
    filter_upwards [hnear] with v ⟨u, hu⟩
    show -(Canon.coordReflection 2 ((hD.toOpenPartialHomeomorph D).symm (f (D v)))) =
      (hD₁.toOpenPartialHomeomorph (D ∘ κ)).symm (f (D v))
    have hu₁ : f (D v) = (D ∘ κ) (κ.symm u) := by rw [comp_apply, κ.apply_symm_apply, hu]
    rw [hκr, ← hu, show (hD.toOpenPartialHomeomorph D).symm (D u) = u from
        (hD.toOpenPartialHomeomorph D).left_inv (mem_univ u), hu, hu₁,
      show (hD₁.toOpenPartialHomeomorph (D ∘ κ)).symm ((D ∘ κ) (κ.symm u)) = κ.symm u from
        (hD₁.toOpenPartialHomeomorph (D ∘ κ)).left_inv (mem_univ _)]
    refine κ.injective ?_
    rw [κ.apply_symm_apply, hκ, hκ]
    ext i
    fin_cases i <;> simp

/-- **Every automorphism fixing the word around the cilium lifts a diffeomorphism.** -/
theorem exists_diffeoGroup_isLift (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) {ρ : MulAut (FreeGroup (Fin (2 * g)))}
    (hρ : ρ (boundaryWord g) = boundaryWord g) :
    ∃ f : Surface.diffeoGroup o (∅ : Set S), IsLiftAlong g e.toMap (f : S ≃ₜ S) ρ := by
  obtain ⟨f, hf⟩ := exists_homeomorph_isLift hg hS e hρ
  obtain ⟨Φ, G, hGc, hG0, hG1⟩ := Surface.exists_diffeomorph_isotopy f
  let H : ContinuousMap.Homotopy (f : C(S, S)) (Φ.toHomeomorph : C(S, S)) :=
    { toFun := fun q => G q.1 (f q.2)
      continuous_toFun := hGc.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))
      map_zero_left := fun y => by simp [hG0]
      map_one_left := fun y => hG1 y }
  have hΦ := IsLiftAlong.of_homotopy H.symm hf
  have := hS.connectedSpace
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph o o Φ with hp | hn
  · refine ⟨⟨Φ.toHomeomorph, ⟨⟨Φ.contMDiff, Φ.symm.contMDiff, hp⟩, fun _ hx => ?_⟩,
      image_empty _⟩, hΦ⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  exfalso
  -- a reversing diffeomorphism fixing a point off the loops
  obtain ⟨D, P, x, w, ℓ, hP, hD, hℓ, hbij, hR, hval, hsurj, hker⟩ := exists_graphModel hg hS e
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨F, p, hF, hFs, hF0, hpF, -⟩ := Surface.exists_isotopy_tracking o
    (PathConnectedSpace.somePath (D 0) (Φ.symm (D 0)))
    fun _ => BoundarylessManifold.isInteriorPoint
  have hfix : (Φ.toHomeomorph * F 1) (D 0) = D 0 := by
    have h : Φ.symm (D 0) = F 1 (D 0) := p.target.symm.trans (hpF 1)
    show Φ (F 1 (D 0)) = D 0
    rw [← h, Φ.apply_symm_apply]
  have hF1 := Surface.contMDiff_of_mem_diffeoGroup (hF 1)
  have hsm : ContMDiff (𝓡 2) (𝓡 2) ∞ (Φ.toHomeomorph * F 1 : S ≃ₜ S) := Φ.contMDiff.comp hF1
  have hneg : o.Preserves (-o) (Φ.toHomeomorph * F 1 : S ≃ₜ S) := fun y =>
    Manifold.Orientation.PreservesAt.comp (f := F 1) (g := Φ) (hn _) ((hF 1).1.1.2.2 y)
      ((Φ.contMDiff _).mdifferentiableAt (by simp)) ((hF1 y).mdifferentiableAt (by simp))
  obtain ⟨D₁, hD₁, hD₁0, hD₁t, hor⟩ := exists_reflected_plane hD hfix
    (not_isOrientationPreservingAt_of_preserves_neg hsm hneg hD hfix)
  obtain ⟨α, γ, hαR, hα⟩ := exists_automorphism_of_fixed P w ℓ hP hD hℓ hbij hR hval hfix hD₁ hD₁0
    (ℓ₁ := ℓ.symm) (fun t => (hℓ _).trans (hD₁t t).symm) hor
  obtain ⟨-, γ', hγ'⟩ := hΦ.of_homotopy (f := Φ.toHomeomorph * F 1)
    { toFun := fun q => Φ (F (σ q.1) q.2)
      continuous_toFun := Φ.continuous.comp (hFs.continuous.comp
        ((continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst)).prodMk
          continuous_snd))
      map_zero_left := fun y => by simp
      map_one_left := fun y => by simp [hF0] }
  -- it would invert the word
  have hinv : α (boundaryWord g) = (boundaryWord g)⁻¹ := by
    refine hbij.1 (hαR.trans ?_)
    rw [map_inv, MonoidHom.comp_apply, hR, FundamentalGroup.Concat.inv_mk]
    refine congrArg MulOpposite.op (congrArg fromPath ?_)
    simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  refine ne_inv_boundaryWord_of_div_mem_commutator (ρ := ρ.toMonoidHom) (α := α.toMonoidHom) hg
    (fun a => ?_) hρ hinv
  obtain ⟨u, hu⟩ := hsurj (Concat.mk (γ.symm.trans γ'))
  have hc := basepointChange_eq_conj γ' γ (Concat.map ((Φ.toHomeomorph * F 1 : S ≃ₜ S) : C(S, S))
    rfl (Concat.map e.toMap rfl (graphClassHom (standardPattern g) a)))
  rw [← hγ' a, ← hα a, ← hu] at hc
  have hmem : ρ a * (u⁻¹ * α a * u)⁻¹ ∈ commutator (FreeGroup (Fin (2 * g))) := by
    refine (hker.le.trans (Subgroup.normalClosure_le_normal (singleton_subset_iff.2
      (boundaryWord_mem_commutator g)))) ?_
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv]
    exact hc
  show ρ a * (α a)⁻¹ ∈ _
  rw [← Abelianization.ker_of, MonoidHom.mem_ker] at hmem ⊢
  simpa [mul_comm, mul_left_comm] using hmem

end DefectTQFT.AGS
