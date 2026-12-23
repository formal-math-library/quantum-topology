/-
The group of a filling of a cusped manifold.
-/
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Hyperbolic.CurveLift
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingHausdorff
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.BoundarySlope
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup

/-!
# The group of a filling of a cusped manifold

The group of a filling of a compact manifold along a curve `p μ + q λ` of a boundary torus is the
group of the manifold with the curve killed.  When the interior has a complete hyperbolic
structure in which the curve represents `γ`, it is therefore the group of the structure modulo
the normal closure of `γ`.

## Main results

* `Manifold3.BoundaryTori.fillingMap_of_gluing`,
  `Manifold3.BoundaryTori.exists_fillingMap`: the map into the filling, onto on fundamental
  groups, kills the curve and no more.
* `Hyperbolic.CompleteStructure.nonempty_fillingGroup_mulEquiv`: the group of the filling.
* `Hyperbolic.CompleteStructure.isCyclic_quotient_of_ker_le`: a cyclic group of a filling passes
  to a group over the group of the structure, modulo the kernel and a preimage of `γ`.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

namespace Path.Homotopic.Quotient

/-- Going out and back along a constant path does not change the class of a loop. -/
theorem mk_refl_cast_conj {X : Type*} [TopologicalSpace X] {x z : X} (P : Path z z) (h : z = x) :
    qmk ((((Path.refl x).cast rfl h).trans P).trans ((Path.refl x).cast rfl h).symm) =
      qmk (P.cast h.symm h.symm) := by
  subst h
  simp [Path.Homotopic.Quotient.mk_trans]

end Path.Homotopic.Quotient

open Path.Homotopic.Quotient (mk_refl_cast_conj)

namespace Manifold3.BoundaryTori

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

omit [PathConnectedSpace M] [T2Space M] in
/-- The curve `p μ + q λ` of a boundary torus as a map of the circle. -/
theorem continuous_curve (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) :
    Continuous (T.curve i p q) := by
  unfold curve
  exact (T.isEmbedding i).continuous.comp (by fun_prop)

/-- **The given map into a filling.** The gluing map of a filling of a manifold along a curve of
a boundary torus is onto on fundamental groups, makes the curve null-homotopic and kills no
more. -/
theorem fillingMap_of_gluing (T : BoundaryTori M k) (i : Fin k) {p q : ℤ} (hpq : IsCoprime p q)
    {W : Type*} [TopologicalSpace W]
    (hW : IsDehnFilling M (fun _ : Unit => range (T.torus i)) (fun _ => T.curve i p q) W)
    {j : M → W} {g : Unit → Metric.closedBall (0 : ℂ) 1 × Circle → W}
    (hg : IsDehnFillingGluing j g (fun _ : Unit => range (T.torus i)) (fun _ => T.curve i p q)) :
    PathConnectedSpace W ∧
      ((⟨j, hg.1.continuous⟩ : C(M, W)).comp
        ⟨T.curve i p q, T.continuous_curve i p q⟩).Nullhomotopic ∧
      ∀ a₀ : M, Function.Surjective (FundamentalGroup.map ⟨j, hg.1.continuous⟩ a₀) ∧
        ∀ {G : Type u} [Group G] (ψ : FundamentalGroup M a₀ →* G),
          Canon.KillsLoopsThrough ψ ⟨T.curve i p q, T.continuous_curve i p q⟩ →
          (FundamentalGroup.map ⟨j, hg.1.continuous⟩ a₀).ker ≤ ψ.ker := by
  have : T2Space W := hg.t2Space
  have : LocallyPathConnectedSpace W :=
    hW.isTopologicalManifold_filling.locallyPathConnectedSpace
  have hinj := Canon.isNontrivialSimpleClosedCurve_range_torusCurve hpq.symm
  have hf : Canon.IsDehnFillingBy (fun _ : Unit => T.torus i)
      (fun _ => Canon.Slope.ofCoprime q p hpq.symm) j
      fun l => g l ∘ Homeomorph.prodComm Circle Canon.ClosedDisc :=
    hg.isDehnFillingBy (fun _ => T.isEmbedding i) (fun _ => rfl)
      (k := fun _ => Canon.torusCurve q p) (fun _ _ => rfl) fun _ => ⟨hinj, rfl⟩
  refine ⟨hf.pathConnectedSpace, hf.nullhomotopic_slopeCurve rfl,
    fun a₀ => ⟨hf.surjective_map a₀, fun {G} hG ψ hψ γ hγ => ?_⟩⟩
  obtain ⟨Ψ, hΨ⟩ := hf.exists_perm_extending (hpq := hpq.symm) rfl (ContinuousMap.id M) a₀ ψ
    (fun x => by
      obtain ⟨V, hV, hl⟩ := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) x
      refine ⟨V, hV, fun a c l hlV => ?_⟩
      have h1 : qmk l = qmk (Path.refl a) := Quotient.sound (hl a l (range_subset_iff.2 hlV))
      refine (congrArg (fun g => ψ (FundamentalGroup.fromPath g)) ?_).trans (map_one ψ)
      show qmk ((c.trans l).trans c.symm) = Path.Homotopic.Quotient.refl a₀
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h1]
      simp only [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.mk_symm]
      exact Path.Homotopic.Quotient.trans_symm (qmk c)) hψ
  have h := hΨ γ
  rw [MonoidHom.mem_ker] at hγ ⊢
  have hid : FundamentalGroup.map (ContinuousMap.id M) a₀ γ = γ :=
    Canon.fundamentalGroup_map_id γ
  rw [show FundamentalGroup.map (⟨j, hg.1.continuous⟩ : C(M, W)) a₀ γ = 1 from hγ, map_one,
    hid] at h
  exact inv_eq_one.1 ((one_mul _).symm.trans (congrArg (fun e : Equiv.Perm G => e 1) h).symm)

/-- **The map into a filling.** The filling of a manifold along a curve of a boundary torus has
the group of the manifold with the curve killed: the inclusion is onto on fundamental groups,
the curve is null-homotopic in the filling, and every homomorphism of the group of the manifold
that kills the curve kills the kernel. -/
theorem exists_fillingMap (T : BoundaryTori M k) (i : Fin k) {p q : ℤ} (hpq : IsCoprime p q)
    {W : Type*} [TopologicalSpace W]
    (hW : IsDehnFilling M (fun _ : Unit => range (T.torus i)) (fun _ => T.curve i p q) W) :
    ∃ j : C(M, W), PathConnectedSpace W ∧
      (j.comp ⟨T.curve i p q, T.continuous_curve i p q⟩).Nullhomotopic ∧
      ∀ a₀ : M, Function.Surjective (FundamentalGroup.map j a₀) ∧
        ∀ {G : Type u} [Group G] (ψ : FundamentalGroup M a₀ →* G),
          Canon.KillsLoopsThrough ψ ⟨T.curve i p q, T.continuous_curve i p q⟩ →
          (FundamentalGroup.map j a₀).ker ≤ ψ.ker := by
  obtain ⟨j, g, hg⟩ := hW.exists_gluing
  obtain ⟨h1, h2, h3⟩ := T.fillingMap_of_gluing i hpq hW hg
  exact ⟨⟨j, hg.1.continuous⟩, h1, h2, h3⟩

end Manifold3.BoundaryTori

namespace Hyperbolic.CompleteStructure

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The group of a filling of a cusped manifold.** If the interior of a compact connected
manifold has a complete structure in which a curve `p μ + q λ` of a boundary torus represents
`γ`, then the group of a filling along the curve is the group of the structure modulo the normal
closure of `γ`. -/
theorem nonempty_fillingGroup_mulEquiv (S : CompleteStructure ((𝓡∂ 3).interior M)) {k : ℕ}
    (T : Manifold3.BoundaryTori M k) (i : Fin k) {p q : ℤ} (hpq : IsCoprime p q) {γ : S.Γ}
    (hγ : S.Represents Subtype.val (T.curve i p q) γ) {W : Type*} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus i))
      (fun _ => T.curve i p q) W) (x : W) :
    Nonempty (FundamentalGroup W x ≃* S.Γ ⧸ Subgroup.normalClosure {γ}) := by
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨j, hWpc, hnull, hj⟩ := T.exists_fillingMap i hpq hW
  obtain ⟨a, H, ha, hH0, hH1⟩ := hγ
  -- the loop of the transformation in the interior
  let y : (𝓡∂ 3).interior M := S.proj (a 0)
  have hq := S.proj_isQuotientCoveringMap
  have hy : S.proj (a 1) = y := by
    rw [ha]
    exact hq.map_smul γ
  let l : Path y y :=
    { toFun := fun s => S.proj (a s)
      continuous_toFun := hq.continuous.comp a.continuous
      source' := rfl
      target' := hy }
  let e := hq.fundamentalGroupEquiv (x := y) ⟨a 0, rfl⟩
  have hl : e (FundamentalGroup.fromPath (qmk l)) = MulOpposite.op γ := by
    refine (hq.fundamentalGroupToMulOpposite_apply_eq_Iff (e := ⟨a 0, rfl⟩)
      (γ := FundamentalGroup.fromPath (qmk l))).2 ?_
    let ex : S.proj ⁻¹' {y} := ⟨a 0, rfl⟩
    let ey : S.proj ⁻¹' {y} := ⟨(γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a 0), hq.map_smul γ⟩
    refine (Subtype.ext_iff.1 (hq.isCoveringMap.monodromy_eq_of_map_eq (γ := qmk l) (ex := ex)
      (ey := ey) (qmk (⟨⟨a, a.continuous⟩, rfl, ha⟩ : Path ex.1 ey.1)) ?_)).symm
    exact congrArg qmk (Path.ext rfl)
  obtain ⟨eM, heM, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 3) (F := M)
  have hincl : eM.toFun = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext heM
  let θ : FundamentalGroup M (y : M) ≃* S.Γ :=
    (MulEquiv.ofBijective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C((𝓡∂ 3).interior M, M)) y)
      (hincl ▸ FundamentalGroup.map_bijective_of_homotopyEquiv eM y)).symm.trans
      (e.trans (MulEquiv.inv' S.Γ).symm)
  set L : Path (y : M) y := l.map continuous_subtype_val with hL
  have hθ : θ (FundamentalGroup.fromPath (qmk L)) = γ⁻¹ := by
    show (MulEquiv.inv' S.Γ).symm (e ((MulEquiv.ofBijective _ _).symm (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C((𝓡∂ 3).interior M, M)) y
        (FundamentalGroup.fromPath (qmk l))))) = _
    rw [show (MulEquiv.ofBijective _ _).symm (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C((𝓡∂ 3).interior M, M)) y
          (FundamentalGroup.fromPath (qmk l))) = FundamentalGroup.fromPath (qmk l)
      from (MulEquiv.symm_apply_eq _).2 rfl]
    rw [hl]
    rfl
  set N := Subgroup.normalClosure {FundamentalGroup.fromPath (qmk L)}
  -- the loop is freely homotopic to the curve
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap L
  let c : C(Circle, M) := ⟨T.curve i p q, T.continuous_curve i p q⟩
  have hcℓ : c.Homotopic ℓ := ⟨
    { toFun := fun w => H (w.2, w.1)
      continuous_toFun := H.continuous.comp (by fun_prop)
      map_zero_left := fun w => hH0 w
      map_one_left := fun w => by
        obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
        rw [hℓ]
        exact hH1 s }⟩
  obtain ⟨hsurj, hker⟩ := hj (y : M)
  have hkerN : (FundamentalGroup.map j (y : M)).ker = N := by
    refine le_antisymm ?_ (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_))
    · refine (hker (QuotientGroup.mk' N) ?_).trans (QuotientGroup.ker_mk' N).le
      refine Canon.KillsLoopsThrough.of_homotopic ?_ hcℓ
      have h1 : ℓ 1 = (y : M) := by simpa using hℓ 0
      refine Canon.killsLoopsThrough_of_curve _ ℓ ((Path.refl (y : M)).cast rfl h1)
        (MonoidHom.mem_ker.1 ?_)
      rw [QuotientGroup.ker_mk']
      refine Subgroup.subset_normalClosure (mem_singleton_iff.2 ?_)
      refine congrArg FundamentalGroup.fromPath ?_
      refine (mk_refl_cast_conj (Canon.circlePath.map ℓ.continuous) h1).trans ?_
      exact congrArg qmk (Path.ext (funext fun s => hℓ s))
    · show FundamentalGroup.map j (y : M) (FundamentalGroup.fromPath (qmk L)) = 1
      have hk : Canon.KillsLoopsThrough (MonoidHom.id (FundamentalGroup W (j (y : M))))
          (j.comp ℓ) :=
        (Canon.killsLoopsThrough_of_nullhomotopic _ hnull).of_homotopic
          ((ContinuousMap.Homotopic.refl j).comp hcℓ.symm)
      have h1 : ℓ 1 = (y : M) := by simpa using hℓ 0
      refine Eq.trans ?_ (hk 1 ((Path.refl (j (y : M))).cast rfl (congrArg j h1)) Canon.circlePath)
      refine congrArg FundamentalGroup.fromPath (Eq.trans ?_
        (mk_refl_cast_conj (Canon.circlePath.map (j.comp ℓ).continuous) (congrArg j h1)).symm)
      exact congrArg qmk (Path.ext (funext fun s => congrArg j (hℓ s).symm))
  -- change of base point and of group
  have := hWpc
  have hmap : N.map (θ : FundamentalGroup M (y : M) →* S.Γ) = Subgroup.normalClosure {γ} := by
    rw [Subgroup.map_normalClosure _ _ θ.surjective, image_singleton, MonoidHom.coe_coe, hθ]
    refine le_antisymm (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_))
      (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_))
    · exact inv_mem (Subgroup.subset_normalClosure rfl)
    · exact (inv_inv γ) ▸ inv_mem (Subgroup.subset_normalClosure (s := {γ⁻¹}) rfl)
  exact ⟨(((FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x (j (y : M)))).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).symm).trans
    (QuotientGroup.quotientMulEquivOfEq hkerN)).trans
      (QuotientGroup.congr N _ θ hmap)⟩

/-- A surjection onto `Γ` passes a cyclic quotient by the normal closure of the image of `a` on
to every quotient by a normal subgroup that contains `a` and the kernel. -/
theorem isCyclic_quotient_of_ker_le {G Γ : Type*} [Group G] [Group Γ] (π : G →* Γ)
    (hπ : Function.Surjective π) (N : Subgroup G) [N.Normal] {a : G} (ha : a ∈ N)
    (hker : π.ker ≤ N) [IsCyclic (Γ ⧸ Subgroup.normalClosure {π a})] : IsCyclic (G ⧸ N) := by
  have hN : Subgroup.normalClosure {π a} ≤ N.map π := by
    rw [← image_singleton, ← Subgroup.map_normalClosure _ _ hπ]
    exact Subgroup.map_mono (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ha))
  have := (Subgroup.Normal.map (inferInstance : N.Normal) π hπ)
  have hcomap : (N.map π).comap π = N := Subgroup.comap_map_eq_self hker
  let f : Γ ⧸ Subgroup.normalClosure {π a} →* Γ ⧸ N.map π :=
    QuotientGroup.map _ _ (MonoidHom.id Γ) hN
  have hf : Function.Surjective f := fun y => by
    induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩
  let e : G ⧸ N ≃* Γ ⧸ N.map π :=
    MulEquiv.ofBijective (QuotientGroup.map N _ π (Subgroup.le_comap_map _ _))
      ⟨by
        rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_map, hcomap, QuotientGroup.map_mk'_self],
      fun y => by
        induction y using QuotientGroup.induction_on with
        | H y =>
          obtain ⟨g, rfl⟩ := hπ y
          exact ⟨g, rfl⟩⟩
  exact isCyclic_of_surjective (e.symm.toMonoidHom.comp f) (e.symm.surjective.comp hf)

end Hyperbolic.CompleteStructure

end
