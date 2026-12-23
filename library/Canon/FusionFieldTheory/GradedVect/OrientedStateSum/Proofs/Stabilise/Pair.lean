/-
A classifying pair under a given classifying pair in one dimension more.
-/
import Canon.Bordism.Higher.StructureGroup.Proofs.AssociatedBundle
import Canon.Bordism.Higher.StructureGroup.Proofs.Cells
import Canon.Bordism.Higher.StructureGroup.Proofs.Compression
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.WeakPullback
import Canon.FusionFieldTheory.GradedVect.Proofs.Stabilisation.Group
import Canon.Lemmas.FusionFieldTheory.Stabilisation.StrStabilisation
import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Topology.ClassifyingReduction

/-!
# Classifying pairs for stabilisation

Let `χ : Γ → O(n)` and `χ' : H → O(n + 1)` be homomorphisms and `ρ : Γ → H` one over the
stabilisation of matrices.  Below every classifying pair `(X', E', Q')` of `χ'` lies a classifying
pair `(X, E, Q)` of `χ`: there are maps `X → X'` and, equivariantly along `ρ`, `Q → Q'`, and a
fibrewise linear isomorphism of `E ⊕ ℝ` with the pullback of `E'` that sends a frame of `Q`,
followed by the new direction, to the frame of its image.  The base `X` is a CW complex over the
orbits of `Q' × EΓ`.

## Main results

* `FusionFieldTheory.Stabilisation.exists_stabilisingIso`: the isomorphism of bundles.
* `FusionFieldTheory.Stabilisation.exists_classifyingPair_below`: the pair.
-/

open Bundle Set Topology CobordismGeneral.StructureGroup
open FusionFieldTheory.Stabilise (IsStabilisingIso IsStabilisedFrame)
open scoped RealInnerProductSpace

namespace FusionFieldTheory.Stabilisation

variable {n : ℕ}

/-- The first vectors of a frame turned by a stabilised matrix are turned by the matrix. -/
theorem rotateBasis_orthogonalHom_castSucc {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (c : OrthonormalBasis (Fin (n + 1)) ℝ V) (j : Fin n) :
    rotateBasis (orthogonalHom n g) c j.castSucc =
      ∑ i, (g : Matrix (Fin n) (Fin n) ℝ) j i • c i.castSucc := by
  rw [rotateBasis_apply, Fin.sum_univ_castSucc]
  change ∑ i : Fin n, CobordismGeneral.Slices.borderOne g.1 j.castSucc i.castSucc • c i.castSucc +
    CobordismGeneral.Slices.borderOne g.1 j.castSucc (Fin.last n) • c (Fin.last n) = _
  simp

/-- The last vector of a frame turned by a stabilised matrix stays. -/
theorem rotateBasis_orthogonalHom_last {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (c : OrthonormalBasis (Fin (n + 1)) ℝ V) :
    rotateBasis (orthogonalHom n g) c (Fin.last n) = c (Fin.last n) := by
  rw [rotateBasis_apply, Fin.sum_univ_castSucc]
  change ∑ i : Fin n, CobordismGeneral.Slices.borderOne g.1 (Fin.last n) i.castSucc • c i.castSucc +
    CobordismGeneral.Slices.borderOne g.1 (Fin.last n) (Fin.last n) • c (Fin.last n) = _
  simp

/-- The isomorphism of a space with a frame and a line with a space with a frame one larger. -/
theorem exists_linearEquiv_frames {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (b : OrthonormalBasis (Fin n) ℝ V)
    (c : OrthonormalBasis (Fin (n + 1)) ℝ W) :
    ∃ e : (V × ℝ) ≃ₗ[ℝ] W,
      (∀ j, e (b j, 0) = c j.castSucc) ∧ e (0, 1) = c (Fin.last n) := by
  refine ⟨(b.toBasis.prod (Module.Basis.singleton (Fin 1) ℝ)).equiv c.toBasis finSumFinEquiv,
    fun j => ?_, ?_⟩
  · have h : (b j, (0 : ℝ)) = b.toBasis.prod (Module.Basis.singleton (Fin 1) ℝ) (Sum.inl j) := by
      simp [Module.Basis.prod_apply]
    rw [h, Module.Basis.equiv_apply]
    simp [Fin.castSucc]
  · have h : ((0 : V), (1 : ℝ)) =
        b.toBasis.prod (Module.Basis.singleton (Fin 1) ℝ) (Sum.inr 0) := by
      simp [Module.Basis.prod_apply]
    rw [h, Module.Basis.equiv_apply]
    simp [Fin.natAdd, Fin.last]

section Bundle

variable {Γ P X X' : Type} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace P]
  [TopologicalSpace X] [TopologicalSpace X'] [MulAction Γ P] {pr : P → X}
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E']
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E']

/-- **The isomorphism of bundles.** Frames of `E` and frames of `E'`, both parametrised by a
principal bundle, equivariantly for a homomorphism to `O(n)` and for its stabilisation, give a
fibrewise linear isomorphism of `E ⊕ ℝ` with the pullback of `E'` carrying one frame to the
other. -/
theorem exists_stabilisingIso (hpr : IsPrincipalBundle Γ pr)
    (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) (f : C(X, X'))
    (φ : C(P, OrthonormalFrameB n E)) (hφ : ∀ p, (φ p).proj = pr p)
    (hφg : ∀ (g : Γ) p, φ (g • p) = χ g • φ p)
    (ψ : C(P, OrthonormalFrameB (n + 1) E')) (hψ : ∀ p, (ψ p).proj = f (pr p))
    (hψg : ∀ (g : Γ) p, ψ (g • p) = orthogonalHom n (χ g) • ψ p) :
    ∃ Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ →
        TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E',
      IsStabilisingIso Φ ∧ (∀ z, (Φ z).proj = f z.1.proj) ∧
        ∀ p, IsStabilisedFrame Φ (φ p) (ψ p) := by
  have key : ∀ x, ∃ e : (E x × ℝ) ≃ₗ[ℝ] E' (f x), ∀ p, pr p = x →
      ∀ (b : OrthonormalBasis (Fin n) ℝ (E x)) (c : OrthonormalBasis (Fin (n + 1)) ℝ (E' (f x))),
        φ p = OrthonormalFrameB.mk x b → ψ p = OrthonormalFrameB.mk (f x) c →
        (∀ j, e (b j, 0) = c j.castSucc) ∧ e (0, 1) = c (Fin.last n) := by
    intro x
    obtain ⟨p, rfl⟩ := hpr.surjective x
    obtain ⟨b, hb⟩ : ∃ b, φ p = OrthonormalFrameB.mk (pr p) b := by
      have h := hφ p
      generalize φ p = F, pr p = x at h ⊢
      subst h
      exact ⟨F.basis, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, ψ p = OrthonormalFrameB.mk (f (pr p)) c := by
      have h := hψ p
      generalize ψ p = F, f (pr p) = x at h ⊢
      subst h
      exact ⟨F.basis, rfl⟩
    obtain ⟨e, he, hl⟩ := exists_linearEquiv_frames b c
    refine ⟨e, fun q hq b' c' hb' hc' => ?_⟩
    obtain ⟨g, rfl⟩ := hpr.exists_smul_eq hq.symm
    rw [hφg, hb] at hb'
    rw [hψg, hc] at hc'
    obtain rfl : rotateBasis (χ g) b = b' := eq_of_heq (TotalSpace.mk.inj hb').2
    obtain rfl : rotateBasis (orthogonalHom n (χ g)) c = c' :=
      eq_of_heq (TotalSpace.mk.inj hc').2
    refine ⟨fun j => ?_, hl.trans (rotateBasis_orthogonalHom_last _ _).symm⟩
    have hsum : (rotateBasis (χ g) b j, (0 : ℝ)) =
        ∑ i, (χ g : Matrix (Fin n) (Fin n) ℝ) j i • (b i, (0 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, rotateBasis_apply]
      · simp [Prod.snd_sum]
    rw [hsum, map_sum, rotateBasis_orthogonalHom_castSucc]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, he]
  choose e he using key
  have hframes : ∀ p, (∀ j, (⟨(ψ p).proj, (ψ p).basis j.castSucc⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E') =
        ⟨f (φ p).proj, e (φ p).proj ((φ p).basis j, 0)⟩) ∧
      (⟨(ψ p).proj, (ψ p).basis (Fin.last n)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E') =
          ⟨f (φ p).proj, e (φ p).proj (0, 1)⟩ := fun p => by
    have h := he (φ p).proj p (hφ p).symm (φ p).basis
    have hproj : (ψ p).proj = f (φ p).proj := by rw [hψ, hφ]
    generalize ψ p = F at h hproj
    obtain ⟨y, c⟩ := F
    change y = f (φ p).proj at hproj
    subst hproj
    obtain ⟨h1, h2⟩ := h c rfl rfl
    exact ⟨fun j => congrArg (TotalSpace.mk _) (h1 j).symm, congrArg (TotalSpace.mk _) h2.symm⟩
  refine ⟨fun z => TotalSpace.mk' _ (f z.1.proj) (e z.1.proj (z.1.snd, z.2)),
    ⟨continuous_iff_continuousAt.2 fun z₀ => ?_, f, e, f.continuous, fun _ => rfl⟩, fun _ => rfl,
    fun p i => ?_⟩
  rotate_left
  · induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact (hframes p).2
    | cast j => rw [Fin.lastCases_castSucc]; exact (hframes p).1 j
  obtain ⟨T, hT, -⟩ := hpr z₀.1.proj
  let W : Set (TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ) := {z | z.1.proj ∈ T.baseSet}
  have hWo : IsOpen W :=
    T.open_baseSet.preimage ((FiberBundle.continuous_proj _ E).comp continuous_fst)
  suffices h : ContinuousOn (fun z : TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ =>
      (⟨f z.1.proj, e z.1.proj (z.1.snd, z.2)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')) W from
    h.continuousAt (hWo.mem_nhds hT)
  rw [continuousOn_iff_continuous_domRestrict]
  -- a point of the principal bundle over the point of the base of a vector
  let s : C(W, P) := ⟨fun w => T.toOpenPartialHomeomorph.symm (w.1.1.proj, 1),
    T.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      ((((FiberBundle.continuous_proj _ E).comp continuous_fst).comp continuous_subtype_val).prodMk
        continuous_const) fun w => T.mem_target.2 w.2⟩
  have hs : ∀ w : W, (φ (s w)).proj = w.1.1.proj := fun w => by
    rw [hφ]
    exact T.proj_symm_apply (T.mem_target.2 w.2)
  have hbase : Continuous fun w : W => f (φ (s w)).proj :=
    f.continuous.comp (OrthonormalFrameB.continuous_proj.comp (φ.continuous.comp s.continuous))
  have hvec : ∀ j, Continuous fun w : W => (⟨f (φ (s w)).proj,
      e (φ (s w)).proj ((φ (s w)).basis j, 0)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E') := fun j =>
    ((OrthonormalFrameB.continuous_basis_apply j.castSucc).comp
      (ψ.continuous.comp s.continuous)).congr fun w => (hframes (s w)).1 j
  have hlast : Continuous fun w : W => (⟨f (φ (s w)).proj, e (φ (s w)).proj (0, 1)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E') :=
    ((OrthonormalFrameB.continuous_basis_apply (Fin.last n)).comp
      (ψ.continuous.comp s.continuous)).congr fun w => (hframes (s w)).2
  let a : ∀ w : W, E (φ (s w)).proj := fun w => (hs w).symm ▸ w.1.1.snd
  have ha : ∀ w : W, (⟨(φ (s w)).proj, a w⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = w.1.1 :=
    fun w => by
      have h := hs w
      exact TotalSpace.ext h (eqRec_heq _ _)
  have hcoeff : ∀ j, Continuous fun w : W => ⟪(φ (s w)).basis j, a w⟫ := fun j =>
    Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (b := fun w : W => (φ (s w)).proj)
      ((OrthonormalFrameB.continuous_basis_apply j).comp (φ.continuous.comp s.continuous))
      ((continuous_fst.comp continuous_subtype_val).congr fun w => (ha w).symm)
  refine (continuous_totalSpace_sum_smul (Finset.univ : Finset (Fin n ⊕ Unit)) hbase
    (c := Sum.elim (fun j w => ⟪(φ (s w)).basis j, a w⟫) fun _ w => w.1.2)
    (v := Sum.elim (fun j w => e (φ (s w)).proj ((φ (s w)).basis j, 0))
      fun _ w => e (φ (s w)).proj (0, 1)) ?_ ?_).congr fun w => ?_
  · rintro (j | j) -
    · exact hcoeff j
    · exact continuous_snd.comp continuous_subtype_val
  · rintro (j | j) -
    · exact hvec j
    · exact hlast
  · change _ = (⟨f w.1.1.proj, e w.1.1.proj (w.1.1.snd, w.1.2)⟩ : TotalSpace _ E')
    rw [← congrArg (fun z : TotalSpace (EuclideanSpace ℝ (Fin n)) E =>
      (⟨f z.proj, e z.proj (z.snd, w.1.2)⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E'))
      (ha w)]
    refine congrArg (TotalSpace.mk _) ?_
    have hv : (a w, w.1.2) = ∑ j, ⟪(φ (s w)).basis j, a w⟫ • ((φ (s w)).basis j, (0 : ℝ)) +
        w.1.2 • ((0 : E (φ (s w)).proj), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, OrthonormalBasis.sum_repr']
      · simp [Prod.snd_sum]
    rw [hv, map_add, map_sum, map_smul, Fintype.sum_sum_type]
    simp only [map_smul, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]

end Bundle

/-- **The bundle below.** A principal bundle with weakly contractible total space for a group `H`
pulls, along a homomorphism `ρ : Γ → H`, to a principal `Γ`-bundle over a Hausdorff CW complex
with weakly contractible total space and an equivariant map over the base. -/
theorem exists_principalBundle_below {Γ H X' Q' : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Group H] [TopologicalSpace H] [TopologicalSpace X']
    [TopologicalSpace Q'] [MulAction H Q'] [ContinuousSMul H Q'] [Nonempty Q'] {pr' : Q' → X'}
    (hbundle : IsPrincipalBundle H pr')
    (hQ' : ∀ (k : ℕ) (q : Q'), Subsingleton (HomotopyGroup.Pi k Q' q)) (ρ : Γ →ₜ* H) :
    ∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q) (_ : MulAction Γ Q)
      (pr : Q → X) (f : C(X, X')) (u : C(Q, Q')),
      IsPrincipalBundle Γ pr ∧
      (Nonempty Q ∧ ∀ (k : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi k Q q)) ∧
      (∀ q, pr' (u q) = f (pr q)) ∧ ∀ (g : Γ) q, u (g • q) = ρ g • u q := by
  let _ : MulAction Γ Q' := MulAction.compHom Q' ρ.toMonoidHom
  have : ContinuousSMul Γ Q' :=
    ⟨(ρ.continuous_toFun.comp continuous_fst).smul continuous_snd⟩
  obtain ⟨q₀⟩ := ‹Nonempty Q'›
  let p : C(Q' × MilnorJoin.Point Γ, Quotient (MulAction.orbitRel Γ (Q' × MilnorJoin.Point Γ))) :=
    ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hp : IsPrincipalBundle Γ p := by
    refine IsPrincipalBundle.of_equivariant_charts fun x => ?_
    obtain ⟨i, hi⟩ := MilnorJoin.exists_weight_ne_zero x.2
    exact ⟨{y | y.2.weight i ≠ 0}, (MilnorJoin.isOpen_weight_ne_zero i).preimage continuous_snd,
      hi, fun g y hy => (MilnorJoin.smul_weight g y.2 i).trans_ne hy, fun y => y.2.coord i,
      (MilnorJoin.continuousOn_coord i).comp continuous_snd.continuousOn fun y hy => hy,
      fun g y hy => MilnorJoin.smul_coord_of_ne hy g⟩
  have hP₀ : ∀ (k : ℕ) (x : Q' × MilnorJoin.Point Γ),
      Subsingleton (HomotopyGroup.Pi k (Q' × MilnorJoin.Point Γ) x) := by
    rintro k ⟨q, j⟩
    refine HomotopyGroup.subsingleton_prod (hQ' k q) ?_
    rcases k with _ | k
    · exact (HomotopyGroup.pi0EquivZerothHomotopy (x := j)).subsingleton
    · exact HomotopyGroup.subsingleton_of_contractibleSpace j
  obtain ⟨X, _, _, _, f₀, hsurj, hext⟩ :=
    exists_cwComplex_extensions (Quotient (MulAction.orbitRel Γ (Q' × MilnorJoin.Point Γ)))
  let f' : C(Quotient (MulAction.orbitRel Γ (Q' × MilnorJoin.Point Γ)), X') :=
    ⟨Quotient.lift (fun x => pr' x.1) fun a b h => by
        obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
        exact hbundle.map_smul (ρ g) b.1,
      Continuous.quotient_lift (hbundle.continuous.comp continuous_fst) _⟩
  obtain ⟨e₀⟩ := (inferInstance : Nonempty (MilnorJoin.Point Γ))
  obtain ⟨x₀, -, hx₀⟩ := hsurj (p (q₀, e₀))
  refine ⟨X, {q : X × (Q' × MilnorJoin.Point Γ) // p q.2 = f₀ q.1}, inferInstance, inferInstance,
    inferInstance, inferInstance, pullbackAction hp f₀, fun q => q.1.1, f'.comp f₀,
    ⟨fun q => q.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩,
    isPrincipalBundle_pullback hp f₀, ⟨⟨⟨(x₀, (q₀, e₀)), hx₀.symm⟩⟩, fun k q => ?_⟩,
    fun q => congrArg f' q.2, fun g q => rfl⟩
  exact subsingleton_homotopyGroup_pullback_of_subsingleton p hP₀
    (fun b => (hp b).imp fun _ he => he.1) f₀
    (fun k => (RelCWComplex.skeleton (univ : Set X) (k : ℕ∞) : Set X))
    (fun k => RelCWComplex.skeleton_mono (by simp)) (fun k a => exists_homotopicRel_skeleton a)
    hext k q

/-- **The pair below.** Below every classifying pair of `χ' : H → O(n + 1)` lies a classifying
pair of `χ : Γ → O(n)` over a Hausdorff CW complex, for a homomorphism `ρ : Γ → H` over the
stabilisation of matrices. -/
theorem exists_classifyingPair_below {Γ H X' Q' : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Group H] [TopologicalSpace H] [TopologicalSpace X']
    [TopologicalSpace Q'] [MulAction H Q'] [ContinuousSMul H Q']
    {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')]
    [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E']
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E']
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1))) E']
    {χ' : H →* Matrix.orthogonalGroup (Fin (n + 1)) ℝ} {pr' : Q' → X'}
    {φ' : Q' → (orthonormalFrameBundle (n + 1) E').TotalSpace}
    (hφ' : IsClassifyingReduction χ' pr' φ') (χ : Γ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (ρ : Γ →ₜ* H) (hρ : ∀ g, χ' (ρ g) = orthogonalHom n (χ g)) :
    ∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q) (_ : MulAction Γ Q)
      (_ : ContinuousSMul Γ Q)
      (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E)
      (pr : Q → X) (φ : Q → (orthonormalFrameBundle n E).TotalSpace)
      (f : C(X, X')) (u : C(Q, Q'))
      (Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ →
        TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E'),
      IsClassifyingReduction (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ ∧
      (∀ q, pr' (u q) = f (pr q)) ∧ (∀ (g : Γ) q, u (g • q) = ρ g • u q) ∧
      IsStabilisingIso Φ ∧ (∀ z, (Φ z).proj = f z.1.proj) ∧
      ∀ q, IsStabilisedFrame Φ (φ q) (φ' (u q)) := by
  obtain ⟨hbundle, ⟨hne, hQ'⟩, hcont, hproj, heq⟩ := hφ'
  obtain ⟨X, Q, _, _, _, _, _, pr, f, u, hQ, hweak, hf, hu⟩ :=
    exists_principalBundle_below hbundle hQ' ρ
  obtain ⟨E, i₁, i₂, i₃, i₄, i₅, i₆, φ, hφc, hφp, hφe⟩ := exists_frameMap hQ χ
  let A : C(Q, OrthonormalFrameB n E) := ⟨φ, hφc⟩
  let B : C(Q, OrthonormalFrameB (n + 1) E') := ⟨fun q => φ' (u q), hcont.comp u.continuous⟩
  have hA : ∀ q, (A q).proj = pr q := hφp
  have hAg : ∀ (g : Γ) q, A (g • q) = (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) g • A q := hφe
  have hB : ∀ q, (B q).proj = f (pr q) := fun q => (hproj (u q)).trans (hf q)
  have hBg : ∀ (g : Γ) q, B (g • q) =
      orthogonalHom n ((χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) g) • B q := fun g q => by
    change φ' (u (g • q)) = _
    rw [hu g q, heq (ρ g) (u q), hρ g]
    rfl
  obtain ⟨Φ, hΦ, hΦf, hframes⟩ :=
    exists_stabilisingIso hQ (χ : Γ →* Matrix.orthogonalGroup (Fin n) ℝ) f A hA hAg B hB hBg
  exact ⟨X, Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hQ.continuousSMul, E, i₁, i₂, i₃, i₄, i₅, i₆, pr, φ, f, u, Φ,
    ⟨hQ, hweak, hφc, hφp, hφe⟩, hf, hu, hΦ, hΦf, hframes⟩

end FusionFieldTheory.Stabilisation
