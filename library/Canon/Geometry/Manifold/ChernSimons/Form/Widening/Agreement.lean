import Canon.Geometry.Manifold.ChernSimons.Form


open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

universe u

namespace ChernSimonsFormAgreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

omit [LieGroup I ∞ G] [IsManifold IM ∞ M] [IsManifold I' ∞ P.E] in
theorem pullbackConnection_lineMap
    (Θ₀ Θ₁ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (t : ℝ) :
    PrincipalBundle.pullbackConnection (P := P) (AffineMap.lineMap Θ₀ Θ₁ t) =
      AffineMap.lineMap (PrincipalBundle.pullbackConnection (P := P) Θ₀)
        (PrincipalBundle.pullbackConnection (P := P) Θ₁) t := by
  funext q
  ext v
  simp only [PrincipalBundle.pullbackConnection, AffineMap.lineMap_apply_module, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp]

omit [LieGroup I ∞ G] in
theorem pullbackConnection_injective (hP : P.IsSmooth IM I I') :
    Function.Injective
      (PrincipalBundle.pullbackConnection (I := I) (I' := I') (P := P)) := by
  have key (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (p : P.E)
      (v : TangentSpace I' p) :
      PrincipalBundle.pullbackConnection Θ (p, 1) ((v, 0) : E' × E) = Θ p v := by
    have hv : ((v, 0) : E' × E) = mfderiv I' (I'.prod I) (fun x : P.E ↦ (x, (1 : G))) p v := by
      rw [mfderiv_prod_left]; rfl
    have e : ((fun q : P.E × G ↦ op q.2 • q.1) ∘ fun x : P.E ↦ (x, (1 : G))) = id := by
      funext x; simp
    have hf : MDifferentiableAt I' (I'.prod I) (fun x : P.E ↦ (x, (1 : G))) p :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    show Θ (op (1 : G) • p) (mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1) (p, 1)
      ((v, 0) : E' × E)) = Θ p v
    rw [hv, ← mfderiv_comp_apply_of_eq p
      (hP.contMDiff_smul.mdifferentiableAt (x := (p, 1)) (by simp)) hf rfl v, e, mfderiv_id]
    exact (fun p' (hp : p' = p) ↦ by subst hp; rfl : ∀ p' : P.E, p' = p → Θ p' v = Θ p v) _
      (one_smul _ p)
  intro Θ Θ' h
  funext p
  ext v
  rw [← key Θ p v, ← key Θ' p v, h]

omit [IsManifold IM ∞ M] [IsManifold I' ∞ P.E] in
theorem diagonalConnection_equivariant (p : P.E) (g a : G) (v : E') (w : E) :
    P.diagonalConnection I I' (p, g * a) ((v, mfderiv I I (· * a) g w) : E' × E) =
      LieGroup.adjoint I G a⁻¹ (P.diagonalConnection I I' (p, g) ((v, w) : E' × E)) := by
  show mfderiv I I ((g * a)⁻¹ * ·) (g * a) (mfderiv I I (· * a) g w) =
    mfderiv I I (fun h : G ↦ a⁻¹ * h * a⁻¹⁻¹) 1 (mfderiv I I (g⁻¹ * ·) g w)
  have hL (b c : G) : MDifferentiableAt I I (b * ·) c :=
    (contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)
  have hR (b c : G) : MDifferentiableAt I I (· * b) c :=
    (contMDiff_mul_right (n := ∞)).mdifferentiableAt (by simp)
  have hC : MDifferentiableAt I I (fun h : G ↦ a⁻¹ * h * a⁻¹⁻¹) 1 :=
    (hR a⁻¹⁻¹ (a⁻¹ * 1)).comp 1 (hL a⁻¹ 1)
  rw [← mfderiv_comp_apply_of_eq g (hL (g * a)⁻¹ (g * a)) (hR a g) rfl w,
    ← mfderiv_comp_apply_of_eq g hC (hL g⁻¹ g) (by simp) w]
  have e : (((g * a)⁻¹ * ·) ∘ (· * a) : G → G) =
      (fun h : G ↦ a⁻¹ * h * a⁻¹⁻¹) ∘ (g⁻¹ * ·) := by
    funext h; simp [mul_assoc]
  rw [e]

theorem pullbackConnection_equivariant {hP : P.IsSmooth IM I I'} (Θ : P.connections I I' hP)
    (p : P.E) (g a : G) (v : E') (w : E) :
    PrincipalBundle.pullbackConnection Θ.1 (p, g * a) ((v, mfderiv I I (· * a) g w) : E' × E) =
      LieGroup.adjoint I G a⁻¹
        (PrincipalBundle.pullbackConnection Θ.1 (p, g) ((v, w) : E' × E)) := by
  show Θ.1 (op (g * a) • p) (mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1) (p, g * a)
      ((v, mfderiv I I (· * a) g w) : E' × E)) =
    LieGroup.adjoint I G a⁻¹ (Θ.1 (op g • p)
      (mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1) (p, g) ((v, w) : E' × E)))
  have hm (q : P.E × G) :
      MDifferentiableAt (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1) q :=
    hP.contMDiff_smul.mdifferentiableAt (by simp)
  have hRa : MDifferentiableAt I I (· * a) g :=
    (contMDiff_mul_right (n := ∞)).mdifferentiableAt (by simp)
  have hS : MDifferentiableAt (I'.prod I) I ((· * a) ∘ Prod.snd) (p, g) :=
    hRa.comp (p, g) mdifferentiableAt_snd
  have hR : MDifferentiableAt (I'.prod I) (I'.prod I)
      (fun q : P.E × G ↦ (q.1, ((· * a) ∘ Prod.snd) q)) (p, g) :=
    mdifferentiableAt_fst.prodMk hS
  have hv : ((v, mfderiv I I (· * a) g w) : E' × E) = mfderiv (I'.prod I) (I'.prod I)
      (fun q : P.E × G ↦ (q.1, ((· * a) ∘ Prod.snd) q)) (p, g) ((v, w) : E' × E) := by
    rw [mdifferentiableAt_fst.mfderiv_prod hS, mfderiv_fst, mfderiv_comp (p, g) hRa
      mdifferentiableAt_snd, mfderiv_snd]
    rfl
  have hact : MDifferentiableAt I' I' (fun x : P.E ↦ op a • x) (op g • p) :=
    (hP.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have e : ((fun q : P.E × G ↦ op q.2 • q.1) ∘
      fun q : P.E × G ↦ (q.1, ((· * a) ∘ Prod.snd) q)) =
      (fun x : P.E ↦ op a • x) ∘ (fun q : P.E × G ↦ op q.2 • q.1) := by
    funext q; simp [mul_smul]
  have h1 := mfderiv_comp_apply_of_eq (p, g) (hm (p, g * a)) hR rfl ((v, w) : E' × E)
  have h2 := mfderiv_comp_apply_of_eq (p, g) hact (hm (p, g)) rfl ((v, w) : E' × E)
  rw [e, h2] at h1
  rw [hv, ← h1, ← (Θ.2 : P.IsConnection I I' hP Θ.1).equivariant a (op g • p)]
  exact (fun p' (hp : p' = op a • op g • p) ↦ by subst hp; rfl :
    ∀ p' : P.E, p' = op a • op g • p → Θ.1 p' _ = Θ.1 (op a • op g • p) _) _ (by simp [mul_smul])

section TrivialBundle

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

variable (G X) in
@[instance_reducible]
def prodRightAction : MulAction Gᵐᵒᵖ (X × G) where
  smul g q := (q.1, q.2 * g.unop)
  one_smul q := Prod.ext rfl (mul_one q.2)
  mul_smul g h q := Prod.ext rfl (by
    change q.2 * (g * h).unop = q.2 * h.unop * g.unop
    rw [unop_mul, mul_assoc])

attribute [local instance] prodRightAction

variable (I G X) in
abbrev prodBundle : PrincipalBundle G X :=
  { E := X × G
    mulAction := prodRightAction G X
    continuousSMul := ⟨(continuous_fst.comp continuous_snd).prodMk
      ((contMDiff_mul (I := I) (n := ∞)).continuous.comp
        ((continuous_snd.comp continuous_snd).prodMk (continuous_unop.comp continuous_fst)))⟩
    proj := Prod.fst
    proj_smul := fun _ _ ↦ rfl
    exists_trivialization := fun _ ↦
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (X × G)).toOpenPartialHomeomorph
         baseSet := Set.univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ ↦ rfl }, trivial, fun _ _ _ ↦ rfl⟩ }

variable [IsManifold I' ∞ X]

theorem isSmooth_prodBundle : (prodBundle I G X).IsSmooth I' I (I'.prod I) :=
  ⟨contMDiff_fst, fun _ ↦
    ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (X × G)).toOpenPartialHomeomorph
       baseSet := Set.univ
       open_baseSet := isOpen_univ
       source_eq := by simp
       target_eq := by simp
       proj_toFun := fun _ _ ↦ rfl }, trivial, fun _ _ _ ↦ rfl,
      (show ContMDiff (I'.prod I) (I'.prod I) ∞ (fun q : X × G ↦ q) from contMDiff_id).contMDiffOn,
      (show ContMDiff (I'.prod I) (I'.prod I) ∞ (fun q : X × G ↦ q) from contMDiff_id).contMDiffOn⟩,
    show ContMDiff ((I'.prod I).prod I) (I'.prod I) ∞
      (fun x : (X × G) × G ↦ (x.1.1, x.1.2 * x.2)) from
    (contMDiff_fst.comp contMDiff_fst).prodMk ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)⟩

end TrivialBundle

omit [IsManifold IM ∞ M] in
theorem isConnection_diagonalConnection :
    (prodBundle I G P.E).IsConnection I (I'.prod I) isSmooth_prodBundle
      (P.diagonalConnection I I') := by
  have hL (b c : G) : MDifferentiableAt I I (b * ·) c :=
    (contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)
  have hR (b c : G) : MDifferentiableAt I I (· * b) c :=
    (contMDiff_mul_right (n := ∞)).mdifferentiableAt (by simp)
  have hsnd (q : P.E × G) (w : TangentSpace (I'.prod I) q) :
      (w : E' × E).2 = mfderiv (I'.prod I) I Prod.snd q w := by
    rw [mfderiv_snd]; rfl
  have hmc : ContMDiff I.tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle I G ↦ @id E (mfderiv I I (v.1⁻¹ * ·) v.1 v.2) := by
    intro v₀
    set e := trivializationAt E (TangentSpace I) v₀.1
    have hf : ContMDiffAt (I.prod I) I ∞ (Function.uncurry fun a b : G ↦ a⁻¹ * b)
        (v₀.1, v₀.1) :=
      (contMDiff_fst.inv.mul contMDiff_snd).contMDiffAt
    have hsrc : v₀ ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    have hg₂ : ContMDiffAt I.tangent 𝓘(ℝ, E) ∞ (fun v : TangentBundle I G ↦ (e v).2) v₀ :=
      (contMDiff_snd.comp_contMDiffOn (e.contMDiffOn (IB := I) (n := ∞))).contMDiffAt
        (e.open_source.mem_nhds hsrc)
    have key := ContMDiffAt.mfderiv_apply (I := I) (I' := I) (f := fun a b : G ↦ a⁻¹ * b)
      (g := id) (g₁ := fun v : TangentBundle I G ↦ v.1) (g₂ := fun v ↦ (e v).2) (x₀ := v₀) hf
      contMDiffAt_id (contMDiffAt_proj (TangentSpace I)) hg₂ (by simp)
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hsrc] with v hv
    have hb : v.1 ∈ e.baseSet := e.mem_source.1 hv
    have h1 : ∀ w : E, (trivializationAt E (TangentSpace I) (v₀.1⁻¹ * v₀.1)).continuousLinearMapAt
        ℝ (v.1⁻¹ * v.1) w = w := by
      intro w
      rw [inv_mul_cancel, inv_mul_cancel,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H (1 : G))]
      exact (tangentBundleCore I G).coordChange_self _ _ (mem_chart_source H (1 : G)) w
    have h2 : e.symmL ℝ v.1 (e v).2 = v.2 := by
      rw [Trivialization.symmL_apply]
      · exact e.symm_apply_apply_mk hb v.2
      · exact hb
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.coe_comp, Function.comp_apply, id_eq]
    rw [h2]
    exact (h1 _).symm
  refine ⟨?_, fun g p v ↦ ?_, fun p ξ ↦ ?_⟩
  · have e : (fun v : TangentBundle (I'.prod I) (prodBundle I G P.E).E ↦
        @id E (P.diagonalConnection I I' v.1 v.2)) =
        (fun v : TangentBundle I G ↦ @id E (mfderiv I I (v.1⁻¹ * ·) v.1 v.2)) ∘
          tangentMap (I'.prod I) I (Prod.snd : P.E × G → G) := by
      funext v
      simp only [Function.comp_apply, tangentMap]
      exact congrArg (mfderiv I I (v.1.2⁻¹ * ·) v.1.2) (hsnd v.1 v.2)
    rw [e]
    exact hmc.comp ((contMDiff_snd (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp))
  · have hRg : MDifferentiableAt (I'.prod I) (I'.prod I) (fun q : P.E × G ↦ (q.1, q.2 * g)) p :=
      mdifferentiableAt_fst.prodMk ((hR g p.2).comp p mdifferentiableAt_snd)
    have e : (Prod.snd ∘ fun q : P.E × G ↦ (q.1, q.2 * g)) = (· * g) ∘ Prod.snd := rfl
    show mfderiv I I ((p.2 * g)⁻¹ * ·) (p.2 * g)
        ((mfderiv (I'.prod I) (I'.prod I) (fun q : P.E × G ↦ (q.1, q.2 * g)) p v).2) =
      LieGroup.adjoint I G g⁻¹ (mfderiv I I (p.2⁻¹ * ·) p.2 ((v : E' × E).2))
    rw [hsnd, hsnd, ← mfderiv_comp_apply_of_eq p mdifferentiableAt_snd hRg rfl v, e,
      mfderiv_comp_apply_of_eq p (hR g p.2) mdifferentiableAt_snd rfl v]
    have hC : MDifferentiableAt I I (fun h : G ↦ g⁻¹ * h * g⁻¹⁻¹) 1 :=
      (hR g⁻¹⁻¹ (g⁻¹ * 1)).comp 1 (hL g⁻¹ 1)
    show mfderiv I I ((p.2 * g)⁻¹ * ·) (p.2 * g) (mfderiv I I (· * g) p.2 _) =
      mfderiv I I (fun h : G ↦ g⁻¹ * h * g⁻¹⁻¹) 1 (mfderiv I I (p.2⁻¹ * ·) p.2 _)
    rw [← mfderiv_comp_apply_of_eq p.2 (hL (p.2 * g)⁻¹ (p.2 * g)) (hR g p.2) rfl,
      ← mfderiv_comp_apply_of_eq p.2 hC (hL p.2⁻¹ p.2) (by simp)]
    have e2 : (((p.2 * g)⁻¹ * ·) ∘ (· * g) : G → G) =
        (fun h : G ↦ g⁻¹ * h * g⁻¹⁻¹) ∘ (p.2⁻¹ * ·) := by
      funext h; simp [mul_assoc]
    rw [e2]
  · have hO : MDifferentiableAt I (I'.prod I) (fun a : G ↦ (p.1, p.2 * a)) 1 :=
      mdifferentiableAt_const.prodMk (hL p.2 1)
    have e : (Prod.snd ∘ fun a : G ↦ (p.1, p.2 * a)) = (p.2 * ·) := rfl
    show mfderiv I I (p.2⁻¹ * ·) p.2
      ((mfderiv I (I'.prod I) (fun a : G ↦ (p.1, p.2 * a)) 1 ξ).2) = ξ
    rw [hsnd, ← mfderiv_comp_apply_of_eq 1 mdifferentiableAt_snd hO (by simp) ξ, e,
      ← mfderiv_comp_apply_of_eq 1 (hL p.2⁻¹ p.2) (hL p.2 1) (by simp) ξ]
    have e2 : ((p.2⁻¹ * ·) ∘ (p.2 * ·) : G → G) = id := by funext b; simp
    rw [e2, mfderiv_id]
    rfl

theorem isConnection_pullbackConnection {hP : P.IsSmooth IM I I'} (Θ : P.connections I I' hP) :
    (prodBundle I G P.E).IsConnection I (I'.prod I) isSmooth_prodBundle
      (PrincipalBundle.pullbackConnection Θ.1) := by
  have hΘ : P.IsConnection I I' hP Θ.1 := Θ.2
  have hm (q : P.E × G) :
      MDifferentiableAt (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1) q :=
    hP.contMDiff_smul.mdifferentiableAt (by simp)
  refine ⟨?_, fun g p v ↦ ?_, fun p ξ ↦ ?_⟩
  · exact hΘ.contMDiff.comp (hP.contMDiff_smul.contMDiff_tangentMap (m := ∞) (by simp))
  · have hRg : MDifferentiableAt (I'.prod I) (I'.prod I) (fun q : P.E × G ↦ (q.1, q.2 * g)) p :=
      mdifferentiableAt_fst.prodMk
        (((contMDiff_mul_right (n := ∞)).mdifferentiableAt (by simp)).comp p
          mdifferentiableAt_snd)
    have hact : MDifferentiableAt I' I' (fun x : P.E ↦ op g • x) (op p.2 • p.1) :=
      (hP.contMDiff_smul.comp (contMDiff_id.prodMk (contMDiff_const (c := g)))).mdifferentiableAt
        (by simp)
    have e : ((fun q : P.E × G ↦ op q.2 • q.1) ∘ fun q : P.E × G ↦ (q.1, q.2 * g)) =
        (fun x : P.E ↦ op g • x) ∘ (fun q : P.E × G ↦ op q.2 • q.1) := by
      funext q
      show op (q.2 * g) • q.1 = op g • op q.2 • q.1
      rw [op_mul, mul_smul]
    have h1 := mfderiv_comp_apply_of_eq p (hm (p.1, p.2 * g)) hRg rfl v
    have h2 := mfderiv_comp_apply_of_eq p hact (hm p) rfl v
    rw [e, h2] at h1
    show Θ.1 (op (p.2 * g) • p.1) (mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1)
        (p.1, p.2 * g) (mfderiv (I'.prod I) (I'.prod I)
          (fun q : P.E × G ↦ (q.1, q.2 * g)) p v)) =
      LieGroup.adjoint I G g⁻¹ (Θ.1 (op p.2 • p.1)
        (mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1) p v))
    rw [← h1, ← hΘ.equivariant g (op p.2 • p.1)]
    exact (fun p' (hp : p' = op g • op p.2 • p.1) ↦ by subst hp; rfl :
      ∀ p' : P.E, p' = op g • op p.2 • p.1 → Θ.1 p' _ = Θ.1 (op g • op p.2 • p.1) _) _
        (by rw [op_mul, mul_smul])
  · have hO : MDifferentiableAt I (I'.prod I) (fun a : G ↦ (p.1, p.2 * a)) 1 :=
      mdifferentiableAt_const.prodMk
        ((contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp))
    have e : ((fun q : P.E × G ↦ op q.2 • q.1) ∘ fun a : G ↦ (p.1, p.2 * a)) =
        fun a : G ↦ op a • op p.2 • p.1 := by
      funext a
      show op (p.2 * a) • p.1 = op a • op p.2 • p.1
      rw [op_mul, mul_smul]
    show Θ.1 (op p.2 • p.1) (mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1)
        p (mfderiv I (I'.prod I) (fun a : G ↦ (p.1, p.2 * a)) 1 ξ)) = ξ
    rw [← mfderiv_comp_apply_of_eq 1 (hm p) hO (by simp) ξ, e]
    exact hΘ.vertical (op p.2 • p.1) ξ

theorem exists_homeomorph_fiberProd [IsTopologicalGroup G] :
    ∃ Φ : P.E × G ≃ₜ {x : P.E × P.E // P.proj x.1 = P.proj x.2},
      (∀ (p : P.E) (g : G), (Φ (p, g) : P.E × P.E) = (p, op g • p)) ∧
      (∀ (p : P.E) (g a : G),
        (Φ (p, g * a) : P.E × P.E) = (p, op a • (Φ (p, g) : P.E × P.E).2)) ∧
      ∀ p : P.E, Φ.symm ⟨(p, p), rfl⟩ = (p, 1) := by
  have key (e : Trivialization G P.proj)
      (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) (p q : P.E)
      (hp : p ∈ e.source) (hq : q ∈ e.source) (hpq : P.proj p = P.proj q) :
      op ((e p).2⁻¹ * (e q).2) • p = q := by
    have hs : op ((e p).2⁻¹ * (e q).2) • p ∈ e.source := by
      rw [e.mem_source, P.proj_smul]; exact e.mem_source.1 hp
    apply e.toOpenPartialHomeomorph.injOn hs hq
    refine Prod.ext ?_ ?_
    · exact (e.coe_fst hs).trans ((P.proj_smul _ _).trans (hpq.trans (e.coe_fst hq).symm))
    · exact (he p hp _).trans (mul_inv_cancel_left _ _)
  have uniq (p : P.E) (g g' : G) (h : op g • p = op g' • p) : g = g' := by
    obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
    have hp : p ∈ e.source := e.mem_source.2 hb
    have h2 : (e (op g • p)).2 = (e (op g' • p)).2 := by rw [h]
    rw [he p hp, he p hp] at h2
    exact mul_left_cancel h2
  have hex (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) : ∃ g : G, op g • x.1.1 = x.1.2 := by
    obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj x.1.1)
    exact ⟨_, key e he _ _ (e.mem_source.2 hb) (e.mem_source.2 (by rw [← x.2]; exact hb)) x.2⟩
  let δ : {x : P.E × P.E // P.proj x.1 = P.proj x.2} → G := fun x ↦ Classical.choose (hex x)
  have hδ (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) : op (δ x) • x.1.1 = x.1.2 :=
    Classical.choose_spec (hex x)
  have c1 : Continuous fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ x.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ x.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hcδ : Continuous δ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj x₀.1.1)
    have h1 : x₀.1.1 ∈ e.source := e.mem_source.2 hb
    have h2 : x₀.1.2 ∈ e.source := e.mem_source.2 (by rw [← x₀.2]; exact hb)
    have hU : ∀ᶠ x in nhds x₀, x.1.1 ∈ e.source ∧ x.1.2 ∈ e.source :=
      (c1.continuousAt.eventually_mem (e.open_source.mem_nhds h1)).and
        (c2.continuousAt.eventually_mem (e.open_source.mem_nhds h2))
    have ce1 : ContinuousAt (fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦
        (e x.1.1).2) x₀ :=
      continuous_snd.continuousAt.comp (ContinuousAt.comp (x := x₀)
        (f := fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ x.1.1)
        (e.toOpenPartialHomeomorph.continuousAt h1) c1.continuousAt)
    have ce2 : ContinuousAt (fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦
        (e x.1.2).2) x₀ :=
      continuous_snd.continuousAt.comp (ContinuousAt.comp (x := x₀)
        (f := fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ x.1.2)
        (e.toOpenPartialHomeomorph.continuousAt h2) c2.continuousAt)
    have hf : ContinuousAt (fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦
        (e x.1.1).2⁻¹ * (e x.1.2).2) x₀ :=
      ce1.inv.mul ce2
    refine hf.congr ?_
    filter_upwards [hU] with x hx
    exact uniq x.1.1 _ _ ((key e he _ _ hx.1 hx.2 x.2).trans (hδ x).symm)
  refine ⟨{ toFun := fun q ↦ ⟨(q.1, op q.2 • q.1), (P.proj_smul _ _).symm⟩
            invFun := fun x ↦ (x.1.1, δ x)
            left_inv := fun q ↦ ?_
            right_inv := fun x ↦ ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun p g ↦ rfl, fun p g a ↦ ?_, fun p ↦ ?_⟩
  · exact Prod.ext rfl (uniq q.1 _ _ (hδ _))
  · exact Subtype.ext (Prod.ext rfl (hδ x))
  · exact (continuous_fst.prodMk ((continuous_op.comp continuous_snd).smul
      continuous_fst)).subtype_mk _
  · exact c1.prodMk hcδ
  · show (p, op (g * a) • p) = (p, op a • op g • p)
    rw [op_mul, mul_smul]
  · exact Prod.ext rfl (uniq p _ _ ((hδ _).trans (one_smul _ p).symm))

end ChernSimonsFormAgreement
