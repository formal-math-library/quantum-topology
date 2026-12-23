/-
Finite volume makes the peripheral holonomy an injective lattice of parabolics.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.End
import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.SpineCalculus.Peripheral.Horoball

/-!
# Cusp coordinates

When the loops of a cusp torus fix a vector up to sign, the preimage of its end contains, in a
coordinate at the point of that vector, a horoball, the translations of the loops have rank two,
and a loop with trivial holonomy is null-homotopic on the torus.

## Main definitions

* `SpineCalculus.Peripheral.conjugateLoop`: a loop at a point of the surface moved to a base point.
* `SpineCalculus.Peripheral.liftedEnd`: a component of the preimage of an end.

## Main results

* `SpineCalculus.Peripheral.exists_cuspCoordinate`: the coordinate, the rank and the horoball.
* `SpineCalculus.Peripheral.homotopic_refl_of_holonomy_eq_one`: injectivity.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Hyperbolic
open Set Topology unitInterval Matrix
open scoped MatrixGroups

namespace SpineCalculus.Peripheral

/-- The class at `x` of a loop at `y`, moved along a class of paths. -/
def conjugateLoop {X : Type*} [TopologicalSpace X] {x y : X} (c : Path.Homotopic.Quotient x y)
    (η : Path y y) : FundamentalGroup X x :=
  FundamentalGroup.fromPath ((c.trans (Path.Homotopic.Quotient.mk η)).trans c.symm)

/-- A change of the path conjugates. -/
theorem conjugateLoop_eq_conj {X : Type*} [TopologicalSpace X] {x y : X}
    (c c' : Path.Homotopic.Quotient x y) (η : Path y y) :
    conjugateLoop c η = FundamentalGroup.fromPath ((c.trans c'.symm).symm) *
      conjugateLoop c' η * FundamentalGroup.fromPath (c.trans c'.symm) := by
  show _ = FundamentalGroup.fromPath ((c.trans c'.symm).trans
    (((c'.trans (Path.Homotopic.Quotient.mk η)).trans c'.symm).trans (c.trans c'.symm).symm))
  rw [conjugateLoop, quotient_symm_trans, quotient_symm_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc c'.symm c', Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc c'.symm c',
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Matrices that fix a vector up to sign are translations in one coordinate. -/
theorem exists_translationCoordinate {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    ∃ H : SL(2, ℂ), ∀ A : SL(2, ℂ),
      ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = w ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = -w) →
        ∃ b : ℂ, moebius A = moebius H * translation b * (moebius H)⁻¹ := by
  obtain ⟨H, hH⟩ : ∃ H : SL(2, ℂ), (H : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] = w := by
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := fun h1 => hw (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
      refine ⟨⟨!![w 0, -(w 1)⁻¹; w 1, 0], by simp [Matrix.det_fin_two, h1]⟩, ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨⟨!![w 0, 0; w 1, (w 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨H, fun A hA => ?_⟩
  set A' : SL(2, ℂ) := H⁻¹ * A * H
  have hinv : ((H⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = ![1, 0] := by
    rw [← hH, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  obtain ⟨ε, hε, hfix⟩ : ∃ ε : ℂ, ε * ε = 1 ∧
      (A' : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] = ε • ![1, 0] := by
    have he : (A' : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] =
        ((H⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) := by
      rw [← hH, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp [A', Matrix.mul_assoc]
    rcases hA with h | h <;> rw [h] at he
    · exact ⟨1, one_mul 1, by rw [he, hinv, one_smul]⟩
    · exact ⟨-1, by norm_num, by rw [he, Matrix.mulVec_neg, hinv, neg_one_smul]⟩
  have h00 : A' 0 0 = ε := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfix 0
  have h10 : A' 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hfix 1
  have hm : moebius A' = translation (ε * A' 0 1) := by
    refine IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_
    · show (A' • p).z = _
      rw [smul_z_of_lower_left_eq_zero A' h10, h00, translation_apply_z, sq, hε, one_mul]
    · show (A' • p).t = _
      have hn : Complex.normSq ε = 1 := by
        rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp
      rw [smul_t_of_lower_left_eq_zero A' h10, h00, hn, one_mul, translation_apply_t]
  refine ⟨ε * A' 0 1, ?_⟩
  rw [← hm, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  simp [A', mul_assoc]

/-- A conjugate of the trivial translation is trivial. -/
theorem conj_translation_zero (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    m * translation 0 * m⁻¹ = 1 := by
  have e : translation 0 = 1 := IsometryEquiv.ext fun p => UpperHalfSpace.ext (by simp) (by simp)
  simp [e]

/-- Conjugates of translations compose as the translations. -/
theorem conj_translation_add (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (l l' : ℂ) :
    m * translation (l + l') * m⁻¹ = m * translation l * m⁻¹ * (m * translation l' * m⁻¹) := by
  have e : translation (l + l') = translation l * translation l' :=
    IsometryEquiv.ext fun p => UpperHalfSpace.ext
      (by show p.z + (l + l') = p.z + l' + l; ring) rfl
  rw [e]
  group

/-- A conjugate of the opposite translation is the inverse. -/
theorem conj_translation_neg (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (l : ℂ) :
    m * translation (-l) * m⁻¹ = (m * translation l * m⁻¹)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (by rw [← conj_translation_add, neg_add_cancel, conj_translation_zero])

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
variable (S : CompleteStructure (Interior T)) {x₀ : Interior T}
  (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)

/-- The component at `q` of the preimage of an end. -/
def liftedEnd (h : T.Cusp) (q : UpperHalfSpace) : Set UpperHalfSpace :=
  pathComponentIn (S.proj ⁻¹' endSet hI h) q

/-- Points of a lifted end lie over the end. -/
theorem proj_mem_endSet {h : T.Cusp} {q p : UpperHalfSpace} (hp : p ∈ liftedEnd hI S h q) :
    S.proj p ∈ endSet hI h :=
  pathComponentIn_subset (F := S.proj ⁻¹' endSet hI h) hp

/-- A lifted end is open. -/
theorem isOpen_liftedEnd (h : T.Cusp) (q : UpperHalfSpace) : IsOpen (liftedEnd hI S h q) :=
  ((isOpen_endSet hI h).preimage S.proj_continuous).pathComponentIn q

/-- A lifted end is closed in the preimage of the end. -/
theorem mem_liftedEnd_of_mem_closure {h : T.Cusp} {q p : UpperHalfSpace}
    (hp : p ∈ closure (liftedEnd hI S h q)) (hpO : S.proj p ∈ endSet hI h) :
    p ∈ liftedEnd hI S h q := by
  obtain ⟨r, hr, hrU⟩ := mem_closure_iff.1 hp (pathComponentIn (S.proj ⁻¹' endSet hI h) p)
    (((isOpen_endSet hI h).preimage S.proj_continuous).pathComponentIn p)
    (mem_pathComponentIn_self hpO)
  exact JoinedIn.trans hrU (JoinedIn.symm hr)

/-- A lifted end covers the end. -/
theorem exists_mem_liftedEnd_proj_eq {h : T.Cusp} {q : UpperHalfSpace}
    (hqO : S.proj q ∈ endSet hI h) {x : Interior T} (hx : x ∈ endSet hI h) :
    ∃ p ∈ liftedEnd hI S h q, S.proj p = x := by
  obtain ⟨δ, hδ⟩ := joinedIn_endSet hI hqO hx
  have h0 : δ.toContinuousMap 0 = S.proj q := δ.source
  let Γ := S.proj_isCoveringMap.liftPath δ.toContinuousMap q h0
  have hΓ : ∀ u, S.proj (Γ u) = δ u :=
    congrFun (S.proj_isCoveringMap.liftPath_lifts δ.toContinuousMap q h0)
  refine ⟨Γ 1, ⟨⟨Γ, S.proj_isCoveringMap.liftPath_zero _ _ _, rfl⟩, fun u => ?_⟩,
    (hΓ 1).trans δ.target⟩
  show S.proj (Γ u) ∈ endSet hI h
  rw [hΓ]
  exact hδ u

/-- A deck transformation that moves the base point into its lifted end preserves it. -/
theorem apply_mem_liftedEnd {h : T.Cusp} {q p : UpperHalfSpace}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ) (hgq : g q ∈ liftedEnd hI S h q)
    (hp : p ∈ liftedEnd hI S h q) : g p ∈ liftedEnd hI S h q := by
  obtain ⟨δ, hδ⟩ := hp
  refine JoinedIn.trans hgq ⟨δ.map g.continuous, fun u => ?_⟩
  show S.proj (g (δ u)) ∈ endSet hI h
  rw [S.proj_apply_of_mem hg]
  exact hδ u

/-- A deck transformation that keeps a point in a lifted end moves the base point into it. -/
theorem apply_base_mem_liftedEnd {h : T.Cusp} {q p : UpperHalfSpace}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ) (hp : p ∈ liftedEnd hI S h q)
    (hgp : g p ∈ liftedEnd hI S h q) : g q ∈ liftedEnd hI S h q := by
  obtain ⟨δ, hδ⟩ := hp
  refine JoinedIn.trans hgp ⟨(δ.map g.continuous).symm, fun u => ?_⟩
  show S.proj (g (δ (unitInterval.symm u))) ∈ endSet hI h
  rw [S.proj_apply_of_mem hg]
  exact hδ _

/-- The translations, in the coordinate `m`, that are deck transformations of a lifted end. -/
def liftedEndTranslations (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) {h : T.Cusp} {q : UpperHalfSpace}
    (hqO : S.proj q ∈ endSet hI h) : AddSubgroup ℂ where
  carrier := {l | m * translation l * m⁻¹ ∈ S.Γ ∧
    (m * translation l * m⁻¹) q ∈ liftedEnd hI S h q}
  zero_mem' := by
    show m * translation 0 * m⁻¹ ∈ S.Γ ∧ (m * translation 0 * m⁻¹) q ∈ liftedEnd hI S h q
    rw [conj_translation_zero]
    exact ⟨one_mem _, mem_pathComponentIn_self hqO⟩
  add_mem' {l l'} hl hl' := by
    show m * translation (l + l') * m⁻¹ ∈ S.Γ ∧
      (m * translation (l + l') * m⁻¹) q ∈ liftedEnd hI S h q
    rw [conj_translation_add]
    refine ⟨mul_mem hl.1 hl'.1, ?_⟩
    exact apply_mem_liftedEnd (g := m * translation l * m⁻¹) hI S hl.1 hl.2 hl'.2
  neg_mem' {l} hl := by
    show m * translation (-l) * m⁻¹ ∈ S.Γ ∧
      (m * translation (-l) * m⁻¹) q ∈ liftedEnd hI S h q
    rw [conj_translation_neg]
    refine ⟨inv_mem hl.1, apply_base_mem_liftedEnd hI S (inv_mem hl.1) hl.2 ?_⟩
    rw [IsometryEquiv.inv_apply_self]
    exact mem_pathComponentIn_self hqO

/-- A lifted end contains a compact set over a level torus of the end. -/
theorem exists_isCompact_lift {h : T.Cusp} {q : UpperHalfSpace} (hqO : S.proj q ∈ endSet hI h)
    (s : Ioo (0 : ℝ) (1 / 6)) :
    ∃ C : Set UpperHalfSpace, IsCompact C ∧ C ⊆ liftedEnd hI S h q ∧
      ∀ x ∈ endSet hI h, level T (x : M) = 2 / 3 - s → ∃ p ∈ C, S.proj p = x := by
  set U := liftedEnd hI S h q
  let K : Set (Interior T) := (fun z : T.truncationSurface => collarPoint hI z s) ''
    {z | (z : M) ∈ T.cuspTorus h}
  have hK : IsCompact K := by
    refine IsCompact.image ?_ ((continuous_collarPoint hI).comp
      (continuous_id.prodMk continuous_const))
    rw [Subtype.isCompact_iff]
    have e : ((↑) : T.truncationSurface → M) '' {z | (z : M) ∈ T.cuspTorus h} =
        T.cuspTorus h := by
      refine Set.Subset.antisymm (Set.image_subset_iff.2 fun z hz => hz) fun z hz => ?_
      exact ⟨⟨z, (iUnion_cuspTorus hI).subset (Set.mem_iUnion.2 ⟨h, hz⟩)⟩, hz, rfl⟩
    rw [e]
    exact isCompact_cuspTorus hI h
  choose r hr hrball using fun p : U => Metric.isOpen_iff.1 (isOpen_liftedEnd hI S h q) p p.2
  have hcover : K ⊆ ⋃ p : U, S.proj '' Metric.ball (p : UpperHalfSpace) (r p / 2) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, hpz⟩ :=
      exists_mem_liftedEnd_proj_eq hI S hqO (collarPoint_mem_endSet hI hz s)
    exact Set.mem_iUnion.2 ⟨⟨p, hp⟩, p, Metric.mem_ball_self (half_pos (hr ⟨p, hp⟩)), hpz⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover _
    (fun p : U => S.proj_isOpenMap _ Metric.isOpen_ball) hcover
  refine ⟨⋃ p ∈ F, Metric.closedBall (p : UpperHalfSpace) (r p / 2),
    F.finite_toSet.isCompact_biUnion fun p _ => isCompact_closedBall _ _,
    Set.iUnion₂_subset fun p _ =>
      (Metric.closedBall_subset_ball (half_lt_self (hr p))).trans (hrball p), fun x hx hl => ?_⟩
  obtain ⟨z, s', hz, rfl⟩ := exists_collarPoint_eq hI hx
  rw [level_collarPoint] at hl
  obtain rfl : s' = s := Subtype.ext (by linarith)
  obtain ⟨p, hp, v, hv, hvx⟩ := Set.mem_iUnion₂.1 (hF ⟨z, hz, rfl⟩)
  exact ⟨v, Set.mem_biUnion hp (Metric.ball_subset_closedBall hv), hvx⟩

include hI in
/-- Over a compact set the level stays away from that of the tori. -/
theorem exists_level_le_of_isCompact {D : Set UpperHalfSpace} (hD : IsCompact D) :
    ∃ ε > 0, ∀ p ∈ D, level T (S.proj p : M) ≤ 2 / 3 - ε := by
  have hne : (insert (UpperHalfSpace.mk 0 1 one_pos) D).Nonempty := Set.insert_nonempty _ _
  obtain ⟨p, -, hp⟩ := (hD.insert _).exists_isMaxOn hne
    ((continuous_level T).comp (continuous_subtype_val.comp S.proj_continuous)).continuousOn
  have hlt : level T (S.proj p : M) < 2 / 3 := (level_le hI _).lt_of_ne fun e =>
    (S.proj p).2 ((iUnion_cuspTorus hI).symm.subset ((mem_truncationSurface_iff hI).2 e))
  refine ⟨2 / 3 - level T (S.proj p : M), by linarith, fun r hr => ?_⟩
  rw [sub_sub_cancel]
  exact hp (Set.mem_insert_of_mem _ hr)

/-- A loop with trivial holonomy lifts to a loop of the lifted end, at every height. -/
theorem exists_closed_lift {q₀ q : UpperHalfSpace} (hq₀ : S.proj q₀ = x₀)
    (hρ : ∀ γ : Path x₀ x₀,
      pslIsometry (ρ.comp (FundamentalGroup.map incl x₀)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ S.Γ ∧
      ∀ L : C(I, UpperHalfSpace), L 0 = q₀ → (∀ t, S.proj (L t) = γ t) →
        L 1 = (pslIsometry (ρ.comp (FundamentalGroup.map incl x₀)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀)
    {h : T.Cusp} {y : T.truncationSurface} (hy : (y : M) ∈ T.cuspTorus h)
    {s₀ : Ioo (0 : ℝ) (1 / 6)} (hq : S.proj q = collarPoint hI y s₀) (c₀ : Path q₀ q)
    {η : Path (y : M) y} (hη : ∀ u, η u ∈ T.cuspTorus h) (hsurf : ∀ u, η u ∈ T.truncationSurface)
    (hone : ρ (conjugateLoop (surfacePath hI S hq₀ hq c₀) η) = 1) (s : Ioo (0 : ℝ) (1 / 6)) :
    ∃ Lp : C(I, UpperHalfSpace), Lp 1 = Lp 0 ∧ (∀ u, Lp u ∈ liftedEnd hI S h q) ∧
      ∀ u, S.proj (Lp u) = collarPoint hI ⟨η u, hsurf u⟩ s := by
  let δ : C(I, Interior T) := ⟨fun u => collarPoint hI ⟨η u, hsurf u⟩ s,
    (continuous_collarPoint hI).comp ((η.continuous.subtype_mk _).prodMk continuous_const)⟩
  let line : I → Ioo (0 : ℝ) (1 / 6) := fun u => ⟨(1 - (u : ℝ)) * s₀ + u * s,
    (convex_Ioo (0 : ℝ) (1 / 6)) s₀.2 s.2 (by linarith [u.2.2]) u.2.1 (by ring)⟩
  let ray : C(I, Interior T) := ⟨fun u => collarPoint hI y (line u),
    (continuous_collarPoint hI).comp (continuous_const.prodMk (Continuous.subtype_mk
      (by fun_prop) _))⟩
  have hray0 : ray 0 = S.proj q := by
    rw [hq]
    exact congrArg (collarPoint hI y) (Subtype.ext (by simp [line]))
  have hray1 : ray 1 = collarPoint hI y s :=
    congrArg (collarPoint hI y) (Subtype.ext (by simp [line]))
  let R := S.proj_isCoveringMap.liftPath ray q hray0
  have hR : ∀ u, S.proj (R u) = ray u :=
    congrFun (S.proj_isCoveringMap.liftPath_lifts ray q hray0)
  have hR0 : R 0 = q := S.proj_isCoveringMap.liftPath_zero _ _ _
  have hδ0 : δ 0 = S.proj (R 1) := by
    rw [hR, hray1]
    exact congrArg (fun z => collarPoint hI z s) (Subtype.ext η.source)
  let Lp := S.proj_isCoveringMap.liftPath δ (R 1) hδ0
  have hLp : ∀ u, S.proj (Lp u) = δ u :=
    congrFun (S.proj_isCoveringMap.liftPath_lifts δ (R 1) hδ0)
  have hLp0 : Lp 0 = R 1 := S.proj_isCoveringMap.liftPath_zero _ _ _
  have hproj : S.proj (R 1) = S.proj (Lp 1) := by
    rw [hLp, ← hδ0]
    exact congrArg (fun z => collarPoint hI z s) (Subtype.ext (η.source.trans η.target.symm))
  obtain ⟨g, hg, hgR⟩ := S.proj_eq_iff_exists_mem.1 hproj
  let P1 : Path q (R 1) := ⟨R, hR0, rfl⟩
  let P2 : Path (R 1) (g (R 1)) := ⟨Lp, hLp0, hgR.symm⟩
  let L : Path q (g q) := (P1.trans P2).trans (P1.map g.continuous).symm
  have hend1 : ∀ u, S.proj (P1 u) ∈ endSet hI h := fun u => by
    show S.proj (R u) ∈ endSet hI h
    rw [hR]
    exact collarPoint_mem_endSet hI hy _
  have hend2 : ∀ u, S.proj (P2 u) ∈ endSet hI h := fun u => by
    show S.proj (Lp u) ∈ endSet hI h
    rw [hLp]
    exact collarPoint_mem_endSet hI (hη u) s
  have hend3 : ∀ u, S.proj ((P1.map g.continuous).symm u) ∈ endSet hI h := fun u => by
    show S.proj (g (P1 (unitInterval.symm u))) ∈ endSet hI h
    rw [S.proj_apply_of_mem hg]
    exact hend1 _
  obtain ⟨η', -, hη', he⟩ := eq_inv_pslIsometry hI S ρ hq₀ hρ hq c₀ hg L fun u => by
    simp only [L, Path.trans_apply]
    split_ifs <;> first | exact hend1 _ | exact hend2 _ | exact hend3 _
  have hclass : Path.Homotopic.Quotient.mk η' = Path.Homotopic.Quotient.mk η := by
    have e : η' = ((Path.refl (y : M)).trans η).trans (Path.refl (y : M)).symm := by
      refine Path.ext (funext fun u => (hη' u).trans ?_)
      refine apply_trans_eq (fun p => retract hI (S.proj p : M)) _ _ _ _
        (apply_trans_eq (fun p => retract hI (S.proj p : M)) _ _ _ _ (fun v => ?_) fun v => ?_)
        (fun v => ?_) u
      · show retract hI (S.proj (R v) : M) = y
        rw [hR]
        exact retract_collarPoint hI y _
      · show retract hI (S.proj (Lp v) : M) = η v
        rw [hLp]
        exact retract_collarPoint hI _ _
      · show retract hI (S.proj (g (R (unitInterval.symm v))) : M) = y
        rw [S.proj_apply_of_mem hg, hR]
        exact retract_collarPoint hI y _
    rw [e]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  have hg1 : g = 1 := by
    rw [he]
    rw [conjugateLoop] at hone
    rw [hclass, hone, map_one, inv_one]
  subst hg1
  refine ⟨Lp, hgR.symm.trans hLp0.symm, fun u => ?_, hLp⟩
  refine JoinedIn.trans ⟨P1, hend1⟩ ⟨⟨⟨fun v => Lp (v * u), Lp.continuous.comp
    (Continuous.subtype_mk (by fun_prop) _)⟩, ?_, ?_⟩, fun v => ?_⟩
  · exact (congrArg Lp (Subtype.ext (zero_mul (u : ℝ)))).trans hLp0
  · exact congrArg Lp (Subtype.ext (one_mul (u : ℝ)))
  · exact hend2 _

/-- A loop with a closed lift high in a horoball of the end is null-homotopic on the torus. -/
theorem exists_homotopy_refl_of_closed_lift {h : T.Cusp} {y : T.truncationSurface}
    {η : Path (y : M) y} (hsurf : ∀ u, η u ∈ T.truncationSurface)
    {s : Ioo (0 : ℝ) (1 / 6)} (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) {ht : ℝ} (hht : 0 < ht)
    (hhoro : ∀ p : UpperHalfSpace, ht < p.t → S.proj (m p) ∈ endSet hI h)
    (Lp : C(I, UpperHalfSpace)) (hLp1 : Lp 1 = Lp 0)
    (hLp : ∀ u, S.proj (Lp u) = collarPoint hI ⟨η u, hsurf u⟩ s)
    (hft : ∀ u, ht < (m⁻¹ (Lp u)).t) :
    ∃ F : Path.Homotopy η (Path.refl (y : M)), ∀ q, F q ∈ T.cuspTorus h := by
  let f : I → UpperHalfSpace := fun u => m⁻¹ (Lp u)
  have hf1 : f 1 = f 0 := congrArg (m⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) hLp1
  let G : I × I → UpperHalfSpace := fun τu =>
    UpperHalfSpace.mk ((1 - (τu.1 : ℝ)) • (f τu.2).z + (τu.1 : ℝ) • (f 0).z)
      ((1 - (τu.1 : ℝ)) * (f τu.2).t + (τu.1 : ℝ) * (f 0).t)
      (hht.trans ((convex_Ioi ht) (hft τu.2) (hft 0) (by linarith [τu.1.2.2]) τu.1.2.1 (by ring)))
  have hGt : ∀ τu, ht < (G τu).t := fun τu =>
    (convex_Ioi ht) (hft τu.2) (hft 0) (by linarith [τu.1.2.2]) τu.1.2.1 (by ring)
  have hfc : Continuous f := m⁻¹.continuous.comp Lp.continuous
  have hGc : Continuous G := by
    rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
    have hz : Continuous fun τu : I × I => (f τu.2).z :=
      continuous_fst.comp (UpperHalfSpace.continuous_coords.comp (hfc.comp continuous_snd))
    have hT : Continuous fun τu : I × I => (f τu.2).t :=
      continuous_snd.comp (UpperHalfSpace.continuous_coords.comp (hfc.comp continuous_snd))
    have hτ : Continuous fun τu : I × I => (τu.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact (((continuous_const.sub hτ).smul hz).add (hτ.smul continuous_const)).prodMk
      (((continuous_const.sub hτ).mul hT).add (hτ.mul continuous_const))
  have hGend : ∀ τu, S.proj (m (G τu)) ∈ endSet hI h := fun τu => hhoro _ (hGt τu)
  have hval : ∀ τu v, G τu = f v → retract hI (S.proj (m (G τu)) : M) = η v := fun τu v e => by
    rw [e, IsometryEquiv.apply_inv_self, hLp]
    exact retract_collarPoint hI _ _
  refine ⟨⟨⟨⟨fun τu => retract hI (S.proj (m (G τu)) : M),
    (continuousOn_retract hI).comp_continuous (continuous_subtype_val.comp
      (S.proj_continuous.comp (m.continuous.comp hGc))) fun τu => (hGend τu).1⟩,
    fun u => ?_, fun u => ?_⟩, fun τ u hu => ?_⟩, fun τu => (hGend τu).2⟩
  · exact hval _ u (UpperHalfSpace.ext (by simp [G]) (by simp [G]))
  · exact (hval _ 0 (UpperHalfSpace.ext (by simp [G]) (by simp [G]))).trans η.source
  · rcases hu with rfl | rfl
    · exact hval _ 0 (UpperHalfSpace.ext (by simp [G, sub_smul]) (by simp [G]; ring))
    · exact hval _ 1 (UpperHalfSpace.ext (by simp [G, hf1, sub_smul]) (by simp [G, hf1]; ring))

/-- In a coordinate in which the deck transformations of a lifted end are translations, the lifted
end contains a horoball, and away from it every point is translated into a compact set. -/
theorem exists_horoball_of_liftedEnd (hvol : S.volume < ⊤) (m : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    {h : T.Cusp} {q : UpperHalfSpace} (hqO : S.proj q ∈ endSet hI h)
    (hUinj : ∀ g ∈ S.Γ, ∀ p ∈ liftedEnd hI S h q, g p ∈ liftedEnd hI S h q →
      ∃ l ∈ liftedEndTranslations hI S m hqO, g = m * translation l * m⁻¹) :
    ∃ a ∈ liftedEndTranslations hI S m hqO, ∃ b ∈ liftedEndTranslations hI S m hqO,
      LinearIndependent ℝ ![a, b] ∧ ∃ ht : ℝ, 0 < ht ∧
        (∀ p : UpperHalfSpace, ht < p.t → m p ∈ liftedEnd hI S h q) ∧
        ∃ C : Set UpperHalfSpace, IsCompact C ∧ ∀ p, m p ∈ liftedEnd hI S h q →
          2 / 3 - 1 / 12 < level T (S.proj (m p) : M) → p.t ≤ ht →
            ∃ l ∈ liftedEndTranslations hI S m hqO, translation l p ∈ C := by
  set U := liftedEnd hI S h q
  set Λ := liftedEndTranslations hI S m hqO
  let lev : UpperHalfSpace → ℝ := fun p => level T (S.proj (m p) : M)
  have hlev : Continuous lev := (continuous_level T).comp
    (continuous_subtype_val.comp (S.proj_continuous.comp m.continuous))
  let V : Set UpperHalfSpace := {p | m p ∈ U ∧ 2 / 3 - 1 / 12 < lev p}
  let Sig : Set UpperHalfSpace := {p | m p ∈ U ∧ lev p = 2 / 3 - 1 / 12}
  have hV : IsOpen V :=
    ((isOpen_liftedEnd hI S h q).preimage m.continuous).inter (isOpen_lt continuous_const hlev)
  have hfront : closure V ⊆ V ∪ Sig := by
    intro p hp
    have hge : 2 / 3 - 1 / 12 ≤ lev p :=
      closure_minimal (fun p hp => hp.2.le) (isClosed_le continuous_const hlev) hp
    have hmp : m p ∈ closure U :=
      map_mem_closure m.continuous hp fun r hr => hr.1
    have hrange : (S.proj (m p) : M) ∈ Set.range (collar hI) := by
      rw [range_collar]
      exact lt_of_lt_of_le (by norm_num) hge
    have hret : retract hI (S.proj (m p) : M) ∈ T.cuspTorus h := by
      have hat : ContinuousAt (fun r => retract hI (S.proj (m r) : M)) p :=
        ContinuousAt.comp (f := fun r => (S.proj (m r) : M))
          ((continuousOn_retract hI).continuousAt ((isOpen_range_collar hI).mem_nhds hrange))
          (continuous_subtype_val.comp (S.proj_continuous.comp m.continuous)).continuousAt
      have hsub : (fun r => retract hI (S.proj (m r) : M)) '' V ⊆ T.cuspTorus h := by
        rintro _ ⟨r, hr, rfl⟩
        exact (proj_mem_endSet hI S hr.1).2
      exact closure_minimal hsub (isClosed_cuspTorus hI h)
        (hat.continuousWithinAt.mem_closure_image hp)
    have hUp : m p ∈ U := mem_liftedEnd_of_mem_closure hI S hmp ⟨hrange, hret⟩
    rcases hge.eq_or_lt with e | e
    · exact Or.inr ⟨hUp, e.symm⟩
    · exact Or.inl ⟨hUp, e⟩
  obtain ⟨C, hC, hCU, hCcov⟩ := exists_isCompact_lift hI S hqO ⟨1 / 12, by norm_num⟩
  set S' := S.conjugate m⁻¹
  have hconj : ∀ l, m⁻¹ * (m * translation l * m⁻¹) * m⁻¹⁻¹ = translation l := fun l => by group
  have hΛV : ∀ l : ℂ, ∀ p, m (translation l p) = (m * translation l * m⁻¹) (m p) := fun l p => by
    show m (translation l p) = m (translation l (m⁻¹ (m p)))
    rw [IsometryEquiv.inv_apply_self]
  obtain ⟨a, ha, b, hb, hab, ht, hht, hhoro, C', hC', hthin⟩ :=
    exists_horoball_subset S' (by rw [CompleteStructure.conjugate_volume]; exact hvol) Λ
      (fun l hl => ⟨_, hl.1, hconj l⟩)
      V Sig ((m⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' C) hV hfront (hC.image m⁻¹.continuous)
      (fun p hp => by
        obtain ⟨v, hvC, hv⟩ := hCcov _ (proj_mem_endSet hI S hp.1) hp.2
        obtain ⟨g, hg, hgp⟩ := S.proj_eq_iff_exists_mem.1 hv.symm
        obtain ⟨l, hl, rfl⟩ := hUinj g hg _ hp.1 (hgp ▸ hCU hvC)
        refine ⟨l, hl, v, hvC, ?_⟩
        rw [← hgp, ← hΛV, IsometryEquiv.inv_apply_self])
      (fun g' hg' p hp hgp => by
        obtain ⟨g, hg, rfl⟩ := hg'
        have hgU : g (m p) ∈ U := by
          have h1 := hgp.1
          have e : m ((MulAut.conj m⁻¹).toMonoidHom g p) = g (m p) := by
            show m (m⁻¹ (g (m⁻¹⁻¹ p))) = _
            rw [IsometryEquiv.apply_inv_self, inv_inv]
          rwa [e] at h1
        obtain ⟨l, hl, rfl⟩ := hUinj g hg _ hp.1 hgU
        exact ⟨l, hl, hconj l⟩)
      (fun D hD => by
        -- points of the end near the torus are over no compact set
        obtain ⟨δ, hδ, hle⟩ := exists_level_le_of_isCompact hI S (hD.image m.continuous)
        obtain ⟨y, s₀, hy, -⟩ := exists_collarPoint_eq hI hqO
        let s : Ioo (0 : ℝ) (1 / 6) := ⟨min (1 / 24) (δ / 2),
          lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num)⟩
        obtain ⟨p, hp, hpx⟩ :=
          exists_mem_liftedEnd_proj_eq hI S hqO (collarPoint_mem_endSet hI hy s)
        have hs1 : (s : ℝ) ≤ 1 / 24 := min_le_left _ _
        have hs2 : (s : ℝ) ≤ δ / 2 := min_le_right _ _
        refine ⟨m⁻¹ p, ⟨by rw [IsometryEquiv.apply_inv_self]; exact hp, ?_⟩, fun l hl hmem => ?_⟩
        · show 2 / 3 - 1 / 12 < level T (S.proj (m (m⁻¹ p)) : M)
          rw [IsometryEquiv.apply_inv_self, hpx, level_collarPoint]
          linarith
        · have h1 := hle _ ⟨_, hmem, rfl⟩
          rw [hΛV, IsometryEquiv.apply_inv_self, S.proj_apply_of_mem hl.1, hpx,
            level_collarPoint] at h1
          linarith)
  exact ⟨a, ha, b, hb, hab, ht, hht, fun p hp => (hhoro hp).1, C', hC',
    fun p hp hl => hthin p ⟨hp, hl⟩⟩

/-- **Cusp coordinates.** -/
theorem exists_cuspCoordinate (hvol : S.volume < ⊤)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map incl x₀))) {h : T.Cusp}
    (y : T.truncationSurface) (hy : (y : M) ∈ T.cuspTorus h)
    (hfix : ∀ c : Path.Homotopic.Quotient (x₀ : M) y, ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      ∀ η : Path (y : M) y, (∀ u, η u ∈ T.cuspTorus h) →
        ∀ A : SL(2, ℂ), (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
            ρ (conjugateLoop c η) →
          (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = w ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = -w) :
    ∃ (c : Path.Homotopic.Quotient (x₀ : M) y) (H : SL(2, ℂ)) (a b : ℂ) (ht ε : ℝ),
      LinearIndependent ℝ ![a, b] ∧ 0 < ht ∧ 0 < ε ∧
      (∀ η : Path (y : M) y, (∀ u, η u ∈ T.cuspTorus h) → ∃ l : ℂ,
        pslIsometry (ρ (conjugateLoop c η)) = moebius H * translation l * (moebius H)⁻¹) ∧
      (∀ l : ℂ, l = a ∨ l = b → ∃ η : Path (y : M) y, (∀ u, η u ∈ T.cuspTorus h) ∧
        pslIsometry (ρ (conjugateLoop c η)) = moebius H * translation l * (moebius H)⁻¹) ∧
      (∀ p : UpperHalfSpace, ht < p.t → S.proj (moebius H p) ∈ endSet hI h) ∧
      (∀ g ∈ S.Γ, ∀ p : UpperHalfSpace, ht < p.t → ht < ((moebius H)⁻¹ (g (moebius H p))).t →
        ∃ l : ℂ, g = moebius H * translation l * (moebius H)⁻¹) ∧
      (∀ x ∈ endSet hI h, 2 / 3 - ε < level T (x : M) →
        ∃ p : UpperHalfSpace, ht < p.t ∧ S.proj (moebius H p) = x) ∧
      ∀ η : Path (y : M) y, (∀ u, η u ∈ T.cuspTorus h) → ρ (conjugateLoop c η) = 1 →
        ∃ F : Path.Homotopy η (Path.refl (y : M)), ∀ q, F q ∈ T.cuspTorus h := by
  obtain ⟨q₀, hq₀, hρ⟩ := hρ
  let s₀ : Ioo (0 : ℝ) (1 / 6) := ⟨1 / 12, by norm_num⟩
  obtain ⟨q, hq⟩ := S.proj_surj (collarPoint hI y s₀)
  have : PathConnectedSpace UpperHalfSpace := inferInstance
  obtain ⟨c₀⟩ := PathConnectedSpace.joined q₀ q
  set c := surfacePath hI S hq₀ hq c₀ with hc
  obtain ⟨w, hw, hwA⟩ := hfix c
  obtain ⟨H, hH⟩ := exists_translationCoordinate hw
  -- the holonomy of every loop is a translation in the coordinate
  have htrans : ∀ η : Path (y : M) y, (∀ u, η u ∈ T.cuspTorus h) → ∃ l : ℂ,
      pslIsometry (ρ (conjugateLoop c η)) = moebius H * translation l * (moebius H)⁻¹ := by
    intro η hη
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ (conjugateLoop c η))
    obtain ⟨l, hl⟩ := hH A (hwA η hη A hA)
    exact ⟨l, by rw [← hA]; exact hl⟩
  have hqO : S.proj q ∈ endSet hI h := hq ▸ collarPoint_mem_endSet hI hy s₀
  set U := liftedEnd hI S h q
  have hdeck : ∀ g ∈ S.Γ, g q ∈ U → ∃ η : Path (y : M) y, (∀ u, η u ∈ T.cuspTorus h) ∧
      g = (pslIsometry (ρ (conjugateLoop c η)))⁻¹ := by
    intro g hg hgq
    obtain ⟨L, hL⟩ := hgq
    obtain ⟨η, hη, -, he⟩ := eq_inv_pslIsometry hI S ρ hq₀ hρ hq c₀ hg L hL
    exact ⟨η, hη, he⟩
  -- the group of translations of the component
  set m := moebius H
  set Λ := liftedEndTranslations hI S m hqO
  have hUinj : ∀ g ∈ S.Γ, ∀ p ∈ U, g p ∈ U → ∃ l ∈ Λ, g = m * translation l * m⁻¹ := by
    intro g hg p hp hgp
    have hgq := apply_base_mem_liftedEnd hI S hg hp hgp
    obtain ⟨η, hη, he⟩ := hdeck g hg hgq
    obtain ⟨l, hl⟩ := htrans η hη
    have hgl : g = m * translation (-l) * m⁻¹ := by rw [conj_translation_neg, he, hl]
    exact ⟨-l, ⟨hgl ▸ hg, hgl ▸ hgq⟩, hgl⟩
  have hΛV : ∀ l : ℂ, ∀ p, m (translation l p) = (m * translation l * m⁻¹) (m p) := fun l p => by
    show m (translation l p) = m (translation l (m⁻¹ (m p)))
    rw [IsometryEquiv.inv_apply_self]
  -- transport to the coordinate
  obtain ⟨a, ha, b, hb, hab, ht, hht, hhoro, C', hC', hthin⟩ :=
    exists_horoball_of_liftedEnd hI S hvol m hqO hUinj
  -- the depth beyond which lifts lie in the horoball
  obtain ⟨ε, hε, hdeep⟩ : ∃ ε > 0, ∀ p ∈ U, 2 / 3 - ε < level T (S.proj p : M) →
      ht < (m⁻¹ p).t := by
    obtain ⟨δ, hδ, hle⟩ := exists_level_le_of_isCompact hI S (hC'.image m.continuous)
    refine ⟨min (1 / 12) δ, lt_min (by norm_num) hδ, fun p hp hl => ?_⟩
    by_contra hlt
    have hs1 : min (1 / 12 : ℝ) δ ≤ 1 / 12 := min_le_left _ _
    have hs2 : min (1 / 12 : ℝ) δ ≤ δ := min_le_right _ _
    obtain ⟨l, hl', hmem⟩ := hthin (m⁻¹ p) (by rw [IsometryEquiv.apply_inv_self]; exact hp)
      (by rw [IsometryEquiv.apply_inv_self]; linarith) (not_lt.1 hlt)
    have h1 := hle _ ⟨_, hmem, rfl⟩
    rw [hΛV, IsometryEquiv.apply_inv_self, S.proj_apply_of_mem hl'.1] at h1
    linarith
  have hend : ∀ p : UpperHalfSpace, ht < p.t → S.proj (m p) ∈ endSet hI h :=
    fun p hp => proj_mem_endSet hI S (hhoro p hp)
  refine ⟨c, H, a, b, ht, ε, hab, hht, hε, htrans, fun l hl => ?_, hend,
    fun g hg p hp hgp => ?_, fun x hx hl => ?_, fun η hη hone => ?_⟩
  · have hlΛ : -l ∈ Λ := neg_mem (by rcases hl with rfl | rfl <;> assumption)
    obtain ⟨η, hη, he⟩ := hdeck _ hlΛ.1 hlΛ.2
    refine ⟨η, hη, ?_⟩
    rw [← inv_inv (pslIsometry _), ← he, conj_translation_neg, inv_inv]
  · obtain ⟨l, -, hgl⟩ := hUinj g hg _ (hhoro p hp) (by
      have h1 := hhoro _ hgp
      rwa [IsometryEquiv.apply_inv_self] at h1)
    exact ⟨l, hgl⟩
  · obtain ⟨p, hp, rfl⟩ := exists_mem_liftedEnd_proj_eq hI S hqO hx
    exact ⟨m⁻¹ p, hdeep p hp hl, by rw [IsometryEquiv.apply_inv_self]⟩
  · -- lift a copy of the loop close to the torus
    let s : Ioo (0 : ℝ) (1 / 6) := ⟨min (1 / 24) (ε / 2),
      lt_min (by norm_num) (half_pos hε), (min_le_left _ _).trans_lt (by norm_num)⟩
    have hsε : (s : ℝ) < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have hsurf : ∀ u, η u ∈ T.truncationSurface :=
      fun u => (iUnion_cuspTorus hI).subset (Set.mem_iUnion.2 ⟨h, hη u⟩)
    obtain ⟨Lp, hLp1, hLpU, hLp⟩ :=
      exists_closed_lift hI S ρ hq₀ hρ hy hq c₀ hη hsurf hone s
    refine exists_homotopy_refl_of_closed_lift hI S hsurf m hht hend Lp hLp1 hLp fun u => ?_
    refine hdeep (Lp u) (hLpU u) ?_
    rw [hLp, level_collarPoint]
    linarith

include hI in
/-- **Injectivity.** A loop of a cusp torus with trivial holonomy is null-homotopic on it. -/
theorem homotopic_refl_of_holonomy_eq_one (hvol : S.volume < ⊤)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map incl x₀))) {h : T.Cusp}
    (hfix : ∀ (y : M) (c : Path.Homotopic.Quotient (x₀ : M) y), y ∈ T.cuspTorus h →
      ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ η : Path y y, (∀ u, η u ∈ T.cuspTorus h) →
        ∀ A : SL(2, ℂ), (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
            ρ (conjugateLoop c η) →
          (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = w ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = -w)
    {y : T.cuspTorus h} (η : Path y y) (c : Path.Homotopic.Quotient (x₀ : M) y)
    (hone : ρ (conjugateLoop c (η.map continuous_subtype_val)) = 1) :
    η.Homotopic (Path.refl y) := by
  obtain ⟨y, hy⟩ := y
  have hI' : y ∈ T.truncationSurface := (iUnion_cuspTorus hI).subset (Set.mem_iUnion.2 ⟨h, hy⟩)
  obtain ⟨c', H, a, b, ht, ε, -, -, -, -, -, -, -, -, hinj⟩ :=
    exists_cuspCoordinate hI S ρ hvol hρ ⟨y, hI'⟩ hy fun c => hfix y c hy
  have hone' : ρ (conjugateLoop c' (η.map continuous_subtype_val)) = 1 := by
    rw [conjugateLoop_eq_conj c' c, map_mul, map_mul, hone, mul_one, ← map_mul]
    refine (congrArg ρ ?_).trans (map_one ρ)
    show FundamentalGroup.fromPath ((c'.trans c.symm).trans (c'.trans c.symm).symm) = 1
    rw [Path.Homotopic.Quotient.trans_symm]
    rfl
  obtain ⟨F, hF⟩ := hinj (η.map continuous_subtype_val) (fun u => (η u).2) hone'
  exact ⟨⟨⟨⟨fun q => ⟨F q, hF q⟩, F.continuous.subtype_mk _⟩,
    fun u => Subtype.ext (F.apply_zero u), fun u => Subtype.ext (F.apply_one u)⟩,
    fun τ u hu => Subtype.ext (F.prop τ u hu)⟩⟩

end SpineCalculus.Peripheral

end
