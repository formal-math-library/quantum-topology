/-
The universal orientation of a bundle that classifies orientations.
-/
import Canon.Bordism.Higher.CobordismCategory
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.OrientedLifts
import Canon.Lemmas.FusionFieldTheory.Closed.GridExtension
import Canon.Lemmas.FusionFieldTheory.Closed.PositiveFrames

/-!
# Universal bundles for orientations

The bundle of a classifying pair of the rotation group has a universal orientation: the volume forms
of the frames of the pair are a continuous family, and the positive frames form a weakly
contractible space.  So for a bundle that classifies orientations a tangential structure is an
orientation, and the spaces of bordisms are the classifying spaces of the groupoids of oriented
bordisms.

## Main results

* `HigherBord.IsOrientationBundle.exists_isUniversalOrientation`
* `HigherBord.IsOrientationBundle.exists_isWeakEquivalence`
-/

open Bundle CategoryTheory Module Set Topology Filter FusionFieldTheory

noncomputable section

namespace HigherBord

/-- A map of the boundary of a cube into a weakly contractible space extends to the cube. -/
theorem exists_extend_boundary_cube {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) {m : ℕ}
    (f : C(Cube.boundary (Fin m), Y)) :
    ∃ g : C(Fin m → unitInterval, Y), ∀ z : Cube.boundary (Fin m), g z = f z := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let p (x : Fin m → ℝ) : Fin m → unitInterval := fun i => projIcc 0 1 zero_le_one (x i)
  have hp : Continuous p := continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  have hpv : ∀ z : Fin m → unitInterval, p (fun i => z i) = z := fun z => funext fun i =>
    projIcc_val zero_le_one _
  let F (x : Fin m → ℝ) : Y := if h : p x ∈ Cube.boundary (Fin m) then f ⟨p x, h⟩ else y₀
  have hF : ∀ x h, F x = f ⟨p x, h⟩ := fun x h => dif_pos h
  have hb : ∀ x ∈ gridBoundary (fun _ : Fin m => 0) Finset.univ, p x ∈ Cube.boundary (Fin m) := by
    rintro x ⟨-, i, -, hi⟩
    refine ⟨i, hi.imp (fun h => ?_) fun h => ?_⟩
    · exact Subtype.ext (by simp [p, projIcc, h])
    · exact Subtype.ext (by simp [p, projIcc, h])
  obtain ⟨g, hg, hgf⟩ := exists_extend_gridFace hπ (fun _ => 0) Finset.univ F
    (continuousOn_iff_continuous_domRestrict.2 ((f.continuous.comp ((hp.comp
      continuous_subtype_val).subtype_mk fun x => hb x.1 x.2)).congr fun x => (hF _ _).symm))
  have hm : ∀ z : Fin m → unitInterval, (fun i => (z i : ℝ)) ∈ gridFace (fun _ => 0) Finset.univ :=
    fun z => ⟨fun i _ => by simpa using ⟨(z i).2.1, (z i).2.2⟩,
      fun i hi => (hi (Finset.mem_univ i)).elim⟩
  refine ⟨⟨fun z => g fun i => z i, hg.comp_continuous (by fun_prop) hm⟩, fun z => ?_⟩
  obtain ⟨i, hi⟩ := z.2
  refine (hgf ⟨hm z, i, Finset.mem_univ i, hi.imp (fun h => ?_) fun h => ?_⟩).trans
    ((hF _ ((hpv z).symm ▸ z.2)).trans (congrArg f (Subtype.ext (hpv z))))
  · simp [h]
  · simp [h]

variable {n : ℕ} {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  [MulAction (Matrix.rotationGroup n) Q] {pr : Q → X} {φ : Q → OrthonormalFrameB n E}

/-- The volume forms of the fibres of the bundle of a classifying pair of the rotation group. -/
theorem exists_volume (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    ∃ α : ∀ x, E x [⋀^Fin n]→ₗ[ℝ] ℝ, ∀ q,
      α (OrthonormalFrameB.proj (φ q)) = (OrthonormalFrameB.basis (φ q)).toBasis.det := by
  have hs : ∀ x, ∃ q, OrthonormalFrameB.proj (φ q) = x := fun x => by
    obtain ⟨c, hc, -⟩ := hφ.1 x
    exact ⟨_, (hφ.2.2.2.1 _).trans (c.proj_symm_apply' (x := 1) hc)⟩
  choose s hs using hs
  have key : ∀ (w w' : OrthonormalFrameB n E) (g : Matrix.rotationGroup n)
      (_ : w' = (g.1 : Matrix.orthogonalGroup (Fin n) ℝ) • w) (h : w.proj = w'.proj),
      h ▸ w.basis.toBasis.det = w'.basis.toBasis.det := by
    rintro w _ g rfl h
    change w.basis.toBasis.det = (rotateBasis g.1 w.basis).toBasis.det
    rw [w.basis.toBasis.det.eq_smul_basis_det (rotateBasis g.1 w.basis).toBasis]
    refine Eq.trans (congrArg (· • _) ?_) (one_smul ℝ _)
    have : w.basis.toBasis.toMatrix (rotateBasis g.1 w.basis) = g.1.1.transpose := by
      ext i j
      rw [Basis.toMatrix_apply, rotateBasis_apply]
      simp [Finset.sum_apply]
    rw [OrthonormalBasis.coe_toBasis, Basis.det_apply, this, Matrix.det_transpose]
    exact MonoidHom.mem_ker.1 g.2
  refine ⟨fun x => hs x ▸ (OrthonormalFrameB.basis (φ (s x))).toBasis.det, fun q => ?_⟩
  have hp : pr (s (OrthonormalFrameB.proj (φ q))) = pr q := by
    rw [← hφ.2.2.2.1, ← hφ.2.2.2.1]
    exact hs _
  obtain ⟨g, hg⟩ := hφ.1.exists_smul_eq hp
  exact key _ _ g ((congrArg φ hg).symm.trans (hφ.2.2.2.2 g _)) _

/-- The volume of a continuous family of tuples is continuous. -/
theorem continuous_volume (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {α : ∀ x, E x [⋀^Fin n]→ₗ[ℝ] ℝ}
    (hα : ∀ q, α (OrthonormalFrameB.proj (φ q)) = (OrthonormalFrameB.basis (φ q)).toBasis.det)
    {Z : Type*} [TopologicalSpace Z] {b : Z → X} (hb : Continuous b) {v : ∀ z, Fin n → E (b z)}
    (hv : ∀ i, Continuous fun z => (⟨b z, v z i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :
    Continuous fun z => α (b z) (v z) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨c, hc, -⟩ := hφ.1 (b z₀)
  have hO : IsOpen (b ⁻¹' c.baseSet) := c.open_baseSet.preimage hb
  let w : b ⁻¹' c.baseSet → OrthonormalFrameB n E := fun z =>
    φ (c.toOpenPartialHomeomorph.symm (b z, 1))
  have hw : ∀ z, (w z).proj = b z := fun z => (hφ.2.2.2.1 _).trans (c.proj_symm_apply' z.2)
  have hwc : Continuous w := hφ.2.2.1.comp
    (c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      ((hb.comp continuous_subtype_val).prodMk continuous_const) fun z => c.mem_target.2 z.2)
  have hcast : ∀ {x x' : X} (_ : x = x') (u : Fin n → E x'), ∃ u' : Fin n → E x,
      (∀ i, (⟨x, u' i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨x', u i⟩) ∧
        α x u' = α x' u := by
    rintro x _ rfl u
    exact ⟨u, fun _ => rfl, rfl⟩
  choose v' hv' hαv using fun z => hcast (hw z) (v z)
  refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨z₀, hc⟩ : b ⁻¹' c.baseSet))).1 ?_
  refine Continuous.continuousAt (Continuous.congr (f := fun z => (Matrix.of fun i j =>
    inner ℝ ((w z).basis i) (v' z j) : Matrix (Fin n) (Fin n) ℝ).det) ?_ fun z => ?_)
  · refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (b := fun z => (w z).proj) ((OrthonormalFrameB.continuous_basis_apply i).comp hwc)
      (w := fun z => v' z j) (((hv j).comp continuous_subtype_val).congr fun z => (hv' z j).symm)
  · refine Eq.trans ?_ (hαv z)
    refine Eq.trans ?_ (DFunLike.congr_fun (hα _) (v' z)).symm
    rw [Basis.det_apply]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply]
    exact ((w z).basis.repr_apply_apply _ _).symm

omit [TopologicalSpace Q] [TopologicalSpace X]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] [MulAction (Matrix.rotationGroup n) Q]
  in
/-- The volume of a positive frame is positive. -/
theorem volume_pos {α : ∀ x, E x [⋀^Fin n]→ₗ[ℝ] ℝ}
    (hα : ∀ q, α (OrthonormalFrameB.proj (φ q)) = (OrthonormalFrameB.basis (φ q)).toBasis.det)
    [NeZero n] (y : PositiveFrame φ) : 0 < α y.proj y.vec := by
  obtain ⟨x, b, q, C, hC, hb⟩ := y
  obtain rfl : x = OrthonormalFrameB.proj (φ q) := congrArg TotalSpace.proj (hb 0)
  have h : (OrthonormalFrameB.basis (φ q)).toBasis.toMatrix b = C.transpose := by
    ext i j
    rw [Basis.toMatrix_apply, TotalSpace.mk_inj.1 (hb j)]
    simp [Finset.sum_apply]
  change 0 < α _ b
  rwa [hα, Basis.det_apply, h, Matrix.det_transpose]

/-- The bundle of a classifying pair of the rotation group has a universal orientation. -/
theorem exists_isUniversalOrientation_of_isClassifyingReduction [NeZero n]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    ∃ ω : ∀ x, (Fin n → E x) → SignType, IsUniversalOrientation ω := by
  obtain ⟨α, hα⟩ := exists_volume hφ
  have hq : ∀ x, ∃ q, OrthonormalFrameB.proj (φ q) = x := fun x => by
    obtain ⟨c, hc, -⟩ := hφ.1 x
    exact ⟨_, (hφ.2.2.2.1 _).trans (c.proj_symm_apply' (x := 1) hc)⟩
  refine ⟨fun x e => SignType.sign (α x e), fun x => ⟨α x, ?_, fun _ => rfl⟩, fun {s} hs p hp => ?_,
    fun {s} hs m f => ?_⟩
  · obtain ⟨q, rfl⟩ := hq x
    rw [hα]
    exact Basis.det_ne_zero _
  · let Z := {q : X × (Fin n → TotalSpace (EuclideanSpace ℝ (Fin n)) E) //
      ∃ e : Fin n → E q.1, ∀ i, q.2 i = ⟨q.1, e i⟩}
    choose e he using fun z : Z => z.2
    have hc : Continuous fun z : Z => α z.1.1 (e z) := continuous_volume hφ hα (by fun_prop)
      fun i => Continuous.congr (by fun_prop) fun z => he z i
    have hu : ∀ (z : Z) (e' : Fin n → E z.1.1), (∀ i, z.1.2 i = ⟨z.1.1, e' i⟩) → e' = e z :=
      fun z e' h => funext fun i => TotalSpace.mk_inj.1 ((h i).symm.trans (he z i))
    obtain ⟨z₀, rfl, rfl⟩ : ∃ z₀ : Z, z₀.1 = p ∧ SignType.sign (α z₀.1.1 (e z₀)) = s := by
      obtain ⟨e₀, rfl, he₀⟩ := hp
      exact ⟨⟨p, e₀, he₀⟩, rfl, congrArg (fun e => SignType.sign (α p.1 e))
        (hu ⟨p, e₀, he₀⟩ e₀ he₀).symm⟩
    have h₁ : ∀ᶠ z in 𝓝 z₀, SignType.sign (α z.1.1 (e z)) = SignType.sign (α z₀.1.1 (e z₀)) := by
      rcases lt_trichotomy (α z₀.1.1 (e z₀)) 0 with h | h | h
      · filter_upwards [hc.continuousAt.eventually_lt_const h] with z hz
        rw [sign_neg h, sign_neg hz]
      · exact absurd (sign_eq_zero_iff.2 h) hs
      · filter_upwards [hc.continuousAt.eventually_const_lt h] with z hz
        rw [sign_pos h, sign_pos hz]
    rw [nhds_subtype_eq_comap, eventually_comap] at h₁
    filter_upwards [h₁] with q hq
    rintro s' ⟨e', rfl, he'⟩
    refine Eq.trans ?_ (hq ⟨q, e', he'⟩ rfl)
    rw [← hu ⟨q, e', he'⟩ e' he']
  · -- the first vector is multiplied by the sign
    have hs' : s = -1 ∨ s = 1 := by
      rcases s.trichotomy with h | h | h
      exacts [.inl h, absurd h hs, .inr h]
    let c (i : Fin n) : ℝ := if i = 0 then s else 1
    have hcc : ∀ i, c i * c i = 1 := fun i => by
      by_cases h : i = 0
      · rcases hs' with rfl | rfl <;> simp [c, h]
      · simp [c, h]
    have hα' : ∀ x (e : Fin n → E x), α x (fun i => c i • e i) = s * α x e := fun x e => by
      rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ,
        Finset.prod_ite_eq' Finset.univ 0, if_pos (Finset.mem_univ _)]
      rfl
    have hpos : ∀ x (e : Fin n → E x), 0 < α x e → ∃ (q : Q) (C : Matrix (Fin n) (Fin n) ℝ),
        0 < C.det ∧ ∀ i, (⟨x, e i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨OrthonormalFrameB.proj (φ q), ∑ j, C i j • OrthonormalFrameB.basis (φ q) j⟩ := by
      intro x e he
      obtain ⟨q, rfl⟩ := hq x
      rw [hα, Basis.det_apply, ← Matrix.det_transpose] at he
      refine ⟨q, _, he, fun i => congrArg (TotalSpace.mk _) ?_⟩
      exact ((OrthonormalFrameB.basis (φ q)).toBasis.sum_repr (e i)).symm.trans
        (Finset.sum_congr rfl fun j _ => by simp [Basis.toMatrix_apply])
    have hcont : ∀ {Z : Type} [TopologicalSpace Z] {b : Z → X} {v : ∀ z, Fin n → E (b z)} (i),
        Continuous b →
          (Continuous fun z => (⟨b z, v z i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) →
            Continuous fun z => (⟨b z, c i • v z i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
      fun {Z} _ {b v} i hb hv => by
        simpa using continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) {i} hb
          (c := fun i _ => c i) (v := fun i z => v z i) (fun _ _ => continuous_const)
          fun j hj => (Finset.mem_singleton.1 hj) ▸ hv
    choose e he he' using fun z => (f z).2
    have hpz : ∀ z, 0 < α (f z).1.1 fun i => c i • e z i := fun z => by
      have h : SignType.sign (α (f z).1.1 (e z)) = s := he z
      rw [hα', ← (congrArg (fun t : SignType => (t : ℝ) * α (f z).1.1 (e z)) h), sign_mul_self]
      exact abs_pos.2 (sign_ne_zero.1 (h.trans_ne hs))
    let y : C(Cube.boundary (Fin m), PositiveFrame φ) :=
      ⟨fun z => ⟨(f z).1.1, fun i => c i • e z i, hpos _ _ (hpz z)⟩,
        PositiveFrame.isInducing_toProd.continuous_iff.2 (Continuous.prodMk (by fun_prop)
          (continuous_pi fun i => hcont i (by fun_prop) (Continuous.congr (by fun_prop) fun z =>
            he' z i)))⟩
    have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map .ofPoint
    obtain ⟨g, hg⟩ := exists_extend_boundary_cube (PositiveFrame.subsingleton_homotopyGroup hφ) y
    refine ⟨⟨fun u => ⟨((g u).proj, fun i => ⟨(g u).proj, c i • (g u).vec i⟩), fun i =>
      c i • (g u).vec i, ?_, fun _ => rfl⟩, ?_⟩, fun z => Subtype.ext ?_⟩
    · change SignType.sign (α _ _) = s
      rw [hα', sign_mul, sign_pos (volume_pos hα _), mul_one]
      rcases hs' with rfl | rfl <;> simp
    · exact Continuous.subtype_mk ((PositiveFrame.continuous_proj.comp g.continuous).prodMk
        (continuous_pi fun i => hcont i (PositiveFrame.continuous_proj.comp g.continuous)
          ((PositiveFrame.continuous_vec i).comp g.continuous))) _
    · refine (congrArg (fun w : PositiveFrame φ => (w.proj, fun i =>
        (⟨w.proj, c i • w.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))) (hg z)).trans
          (Prod.ext rfl (funext fun i => ?_))
      refine Eq.trans (congrArg (TotalSpace.mk _) ?_) (he' z i).symm
      exact (smul_smul _ _ _).trans ((congrArg (· • e z i) (hcc i)).trans (one_smul ℝ _))

omit [MulAction (Matrix.rotationGroup n) Q] [TopologicalSpace Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The two points with the signs of a point form a universal orientation in dimension zero. -/
theorem exists_isUniversalOrientation_of_card_eq_two (hn : n = 0) [DiscreteTopology X]
    (hX : Nat.card X = 2) : ∃ ω : ∀ x, (Fin n → E x) → SignType, IsUniversalOrientation ω := by
  classical
  subst hn
  obtain ⟨x₀, x₁, hne, hu⟩ := Nat.card_eq_two_iff.1 hX
  have hx : ∀ x, x = x₀ ∨ x = x₁ := fun x => (hu.symm ▸ mem_univ x : x ∈ ({x₀, x₁} : Set X))
  let c (x : X) : SignType := if x = x₀ then 1 else -1
  have hc : ∀ x, c x ≠ 0 := fun x => by by_cases h : x = x₀ <;> simp [c, h]
  have hs : ∀ s ≠ 0, ∃! x, c x = s := fun s hs => by
    rcases s.trichotomy with rfl | rfl | rfl
    · exact ⟨x₁, by simp [c, hne.symm],
        fun x hx' => (hx x).resolve_left fun h => by simp [c, h] at hx'⟩
    · exact absurd rfl hs
    · exact ⟨x₀, by simp [c], fun x hx' => by_contra fun h => by simp [c, h] at hx'⟩
  refine ⟨fun x _ => c x, fun x => ⟨AlternatingMap.constOfIsEmpty ℝ (E x) (Fin 0) (c x : ℝ),
    fun h => ?_, fun v => ?_⟩, fun {s} _ p hp => ?_, fun {s} h₀ m f => ?_⟩
  · have h' : (c x : ℝ) = 0 := DFunLike.congr_fun h fun i => i.elim0
    by_cases hx : x = x₀ <;> simp [c, hx] at h'
  · change c x = SignType.sign (c x : ℝ)
    by_cases hx : x = x₀ <;> simp [c, hx]
  · have h : ∀ᶠ q in 𝓝 p, q.1 = p.1 := continuous_fst.continuousAt.eventually_mem
      ((isOpen_discrete {p.1}).mem_nhds rfl)
    filter_upwards [h] with q hq
    rintro _ ⟨_, rfl, -⟩
    obtain ⟨_, rfl, -⟩ := hp
    exact congrArg c hq
  · obtain ⟨x, hx, hxu⟩ := hs s h₀
    refine ⟨.const _ ⟨(x, fun i => i.elim0), fun i => i.elim0, hx, fun i => i.elim0⟩, fun z => ?_⟩
    obtain ⟨e, he, -⟩ := (f z).2
    exact Subtype.ext (Prod.ext (hxu _ he).symm (funext fun i => i.elim0))

/-- **A bundle that classifies orientations has a universal orientation.** -/
theorem IsOrientationBundle.exists_isUniversalOrientation (hE : IsOrientationBundle n E) :
    ∃ ω : ∀ x, (Fin n → E x) → SignType, IsUniversalOrientation ω := by
  rcases eq_or_ne n 0 with hn | hn
  · have := (hE.1 hn).1
    exact exists_isUniversalOrientation_of_card_eq_two hn (hE.1 hn).2
  · have : NeZero n := ⟨hn⟩
    obtain ⟨Q, _, _, pr, φ, hφ⟩ := hE.2 hn
    exact exists_isUniversalOrientation_of_isClassifyingReduction hφ

/-- **The spaces of `Cob_k(n)` are classifying spaces**: for a bundle that classifies orientations,
every level of the `d`-uple simplicial space of bordisms is weakly equivalent to the classifying
space of the groupoid of oriented bordisms. -/
theorem IsOrientationBundle.exists_isWeakEquivalence (hE : IsOrientationBundle n E) {d : ℕ}
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ∃ f : (PBordStr (EuclideanSpace ℝ (Fin n)) E n d).obj K ⟶
        CobordismProgram.Bisimplicial.diag.obj (orientedKind n fun i => (K.unop i).len).nerve,
      HigherCat.IsWeakEquivalence f := by
  obtain ⟨ω, hω⟩ := hE.exists_isUniversalOrientation
  exact ⟨_, PBordStr.isWeakEquivalence_toOriented_toDiag hω K⟩

end HigherBord
