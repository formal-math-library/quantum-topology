import Canon.CobordismProgram.CobordismCategory.Embedded
import Canon.CobordismProgram.CobordismCategory.Proofs.Free.Slabs
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Family

/-!
# Parts of long manifolds with free lifts as morphisms

The part of a long manifold between two times, near which it is a product, is with a continuous lift
of its tangent planes a morphism of the cobordism category `C_θ`.  No condition is put on the lift
near these times.  The part at one time is an object.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_obj`
* `ComparisonTheorems.CobordismCategory.exists_slabCobordism`
-/

open Set Filter Function TopCat CobordismProgram CobordismProgram.Submanifolds
open CobordismProgram.Topological FurtherTheorems.TopologicalCobordism Canon.Bordism HigherBord
open Published2.Links.ManifoldSpace (tangentSpan_eq_tangentSpace)
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- The members of a family given by equations are submanifolds. -/
theorem isSubmanifold_of_isCutOut {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P : Type*} [TopologicalSpace P] {d k : ℕ} {S : Set (V × P)}
    (hS : IsCutOut k S) (s : P) (hd : ∀ e, (e, s) ∈ S → k + d = Module.finrank ℝ V) :
    IsSubmanifold d {e | (e, s) ∈ S} := fun e he ↦ by
  obtain ⟨f, O, hO, heO, hf, hs, hfS⟩ := hS _ he
  have h : IsLocalDefiningSubmersion {e | (e, s) ∈ S} e fun e ↦ f (e, s) :=
    ⟨{e | (e, s) ∈ O}, hO.preimage (Continuous.prodMk_left s), heO,
      fun e he ↦ (hf.1 _ he).contDiffWithinAt, Set.ext fun e ↦ and_congr_left fun he ↦ hfS _ he,
      (fibreDeriv f (e, s)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (hs _ heO))⟩
  obtain ⟨c, F, hF, hker⟩ := h.exists_isLocalEquation
  refine ⟨c, F, ?_, hF⟩
  have h₁ := (fderiv ℝ F e).toLinearMap.finrank_range_add_finrank_ker
  have h₂ := (fibreDeriv f (e, s)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hF.2.1, finrank_top, Module.finrank_fin_fun] at h₁
  rw [LinearMap.range_eq_top.2 (hs _ heO), finrank_top, finrank_euclideanSpace_fin] at h₂
  have h₃ : Module.finrank ℝ (fderiv ℝ F e).toLinearMap.ker =
      Module.finrank ℝ (fibreDeriv f (e, s)).toLinearMap.ker := by
    rw [show (fderiv ℝ F e).toLinearMap.ker = (fibreDeriv f (e, s)).toLinearMap.ker from hker]
  have h₄ := hd e he
  omega

variable {d N : ℕ} {B T : Type} {S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)} {g : S → B}

/-- A point between two times lies in the part between them. -/
theorem mem_restrict_liftGraph {s : T} {e : EuclideanSpace ℝ (Fin (N + 1))} (he : (e, s) ∈ S)
    {a b : ℝ} (h0 : e 0 ∈ Icc a b) :
    (finiteCoordinates (N + 1) e, g ⟨(e, s), he⟩) ∈ GMTW.restrict (liftGraph g s) a b :=
  ⟨⟨e, he, rfl⟩, by rwa [mem_ofPred_eq, time_finiteCoordinates]⟩

/-- The points of the part of a long manifold between two times. -/
theorem mem_image_restrict_iff {s : T} {a b : ℝ} {v : ℕ →₀ ℝ} :
    v ∈ Prod.fst '' GMTW.restrict (liftGraph g s) a b ↔
      ∃ e, (e, s) ∈ S ∧ e 0 ∈ Icc a b ∧ finiteCoordinates (N + 1) e = v := by
  constructor
  · rintro ⟨_, ⟨⟨e, he, rfl⟩, h0⟩, rfl⟩
    exact ⟨e, he, time_finiteCoordinates e ▸ h0, rfl⟩
  · rintro ⟨e, he, h0, rfl⟩
    exact ⟨_, mem_restrict_liftGraph he h0, rfl⟩

/-- Where a long manifold is a product near two times its part has collars. -/
theorem hasCollars_restrict {Y : Type} {g₀ : S → Y} {ε : ℝ} {s : T} {a b : ℝ}
    (ha : IsInvariantAt g₀ ε s a) (hb : IsInvariantAt g₀ ε s b) (hε : ε ≤ b - a) :
    HasCollars a b ε (Prod.fst '' GMTW.restrict (liftGraph g s) a b) := by
  have key : ∀ c t t' : ℝ, IsInvariantAt g₀ ε s c → |t - c| < ε → |t' - c| < ε → t' ∈ Icc a b →
      ∀ v, atTime t v ∈ Prod.fst '' GMTW.restrict (liftGraph g s) a b →
        atTime t' v ∈ Prod.fst '' GMTW.restrict (liftGraph g s) a b :=
    fun c t t' hc ht ht' h0 v hv ↦ by
      obtain ⟨e, he, -, hev⟩ := mem_image_restrict_iff.1 hv
      have he0 : e 0 = t := by
        rw [← finiteCoordinates_succ_zero, hev, atTime_zero]
      have he0' : (e + EuclideanSpace.single 0 (t' - t) : EuclideanSpace ℝ (Fin (N + 1))) 0 =
          t' := by simp [he0]
      refine mem_image_restrict_iff.2 ⟨e + EuclideanSpace.single 0 (t' - t), (hc e (t' - t)
        (by rwa [he0]) (by rwa [he0, add_sub_cancel])).1.2 he, by rwa [he0'], ?_⟩
      have h₁ : finiteCoordinates (N + 1) (EuclideanSpace.single 0 (t' - t)) =
          Finsupp.single 0 (t' - t) := by
        rw [← splitTime_symm_zero, finiteCoordinates_splitTime_symm]
        simp [GMTW.ambient]
      rw [map_add, hev, h₁, atTime, atTime, add_right_comm, ← Finsupp.single_add, add_sub_cancel]
  refine fun v ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h₁ : |t - a| < ε := by
      rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
      linarith [ht.2]
    have h₂ : |a - a| < ε := by
      rw [sub_self, abs_zero]
      linarith [ht.1, ht.2]
    exact ⟨key _ _ _ ha h₁ h₂ ⟨le_rfl, by linarith [ht.1, ht.2]⟩ v,
      key _ _ _ ha h₂ h₁ ⟨ht.1, by linarith [ht.2]⟩ v⟩
  · have h₁ : |t - b| < ε := by
      rw [abs_of_nonpos (sub_nonpos.2 ht.2)]
      linarith [ht.1]
    have h₂ : |b - b| < ε := by
      rw [sub_self, abs_zero]
      linarith [ht.1, ht.2]
    exact ⟨key _ _ _ hb h₁ h₂ ⟨by linarith [ht.1, ht.2], le_rfl⟩ v,
      key _ _ _ hb h₂ h₁ ⟨by linarith [ht.1], ht.2⟩ v⟩

/-- Long manifolds are vertical at a time near which they are products. -/
theorem single_mem_of_isInvariantAt {Y : Type} {g₀ : S → Y} {c : T → ℝ}
    (hc : ∀ s, ∃ ε > 0, IsInvariantAt g₀ ε s (c s)) (s : T) (e : EuclideanSpace ℝ (Fin (N + 1)))
    (he : (e, s) ∈ S) (he0 : e 0 = c s) :
    EuclideanSpace.single 0 1 ∈ tangentSpan {e | (e, s) ∈ S} e := by
  obtain ⟨ε, hε, h⟩ := hc s
  exact single_mem_tangentSpan hε fun t ht ↦ (h e t (by rwa [he0, sub_self, abs_zero])
    (by rwa [he0, add_sub_cancel_left])).1.2 he

variable [TopologicalSpace B] [TopologicalSpace T] {θ : C(B, infiniteGrassmannian d)} [NeZero d]

/-- **Cuts as objects.** The part of a long manifold with a lift at a time where it is vertical is
an object. -/
theorem exists_obj (hg : IsLongFamily θ S g) {c : T → ℝ} (hc : Continuous c)
    (htan : ∀ s e, (e, s) ∈ S → e 0 = c s →
      EuclideanSpace.single 0 1 ∈ tangentSpan {e | (e, s) ∈ S} e) (s : T) :
    ∃ o : Obj θ, o.time = c s ∧ o.graph = GMTW.restrict (liftGraph g s) (c s) (c s) := by
  have hcut := isCutOut_of_isFibrewiseSubmanifold hg.isFibrewiseSubmanifold
  have htr := isTransverse_atTime htan
  have hgs := isSmoothAlongFibres_atTime (N := N) hc
  let M : Set (EuclideanSpace ℝ (Fin N)) := {u | (Topological.atTime c (u, s), s) ∈ S}
  have hf : Continuous fun u : EuclideanSpace ℝ (Fin N) ↦ (Topological.atTime c (u, s), s) :=
    ((continuousOn_univ.1 (continuousOn_of_isSmoothAlongFibres hgs)).comp
      (Continuous.prodMk_left s)).prodMk continuous_const
  have hM : IsSubmanifold (d - 1) M := isSubmanifold_of_isCutOut (hcut.preimage hgs htr) s
    fun u hu ↦ by
      have h₁ := le_finrank_of_isFibrewiseSubmanifold hg.isFibrewiseSubmanifold hu
      have h₂ := NeZero.pos d
      rw [finrank_euclideanSpace_fin] at h₁ ⊢
      rw [finrank_euclideanSpace_fin]
      omega
  let l : C(M, B) := ⟨fun u ↦ g ⟨_, u.2⟩,
    hg.continuous.comp ((hf.comp continuous_subtype_val).subtype_mk _)⟩
  have hp : ∀ u : EuclideanSpace ℝ (Fin N), finiteCoordinates (N + 1)
      (Topological.atTime c (u, s)) = atTime (c s) (finiteCoordinates N u) := fun u ↦ by
    rw [Topological.atTime, finiteCoordinates_splitTime_symm, atTime, add_comm]
    rfl
  have hback : ∀ e : EuclideanSpace ℝ (Fin (N + 1)), e 0 = c s →
      Topological.atTime c ((splitTime N e).1, s) = e := fun e he ↦ by
    rw [Topological.atTime, ContinuousLinearEquiv.symm_apply_eq, ← he]
    rfl
  refine ⟨⟨c s, GMTW.restrict (liftGraph g s) (c s) (c s), N, M, l, ?_, hM,
    fun h ↦ absurd h (NeZero.ne d), fun u ↦ ?_, ?_⟩, rfl, rfl⟩
  · obtain ⟨U, K, _, _, _, _, j, -, hsU, -, hj⟩ := exists_cutEmb hg hc htan s
    have hK := (isCompact_range (j ⟨s, hsU⟩).1.contMDiff.continuous).image
      (continuous_fst.comp (splitTime N).continuous)
    convert hK using 1
    rw [show range ⇑(j ⟨s, hsU⟩).1 = _ from hj ⟨s, hsU⟩]
    refine Subset.antisymm (fun u hu ↦ ⟨_, ⟨hu, Topological.atTime_zero _⟩,
      congrArg Prod.fst (splitTime_atTime _)⟩) ?_
    rintro _ ⟨e, ⟨he, he0⟩, rfl⟩
    exact (congrArg (fun e ↦ (e, s) ∈ S) (hback e he0)).mpr he
  · refine (hg.plane_eq ⟨_, u.2⟩).trans ?_
    rw [map_finiteCoordinates_eq (htan s _ u.2 (Topological.atTime_zero _))
      (D := (fibreDeriv (Topological.atTime c) (u, s)).toLinearMap) (fibreDeriv_atTime _),
      ← tangentSpan_eq_tangentSpace hM u.2]
    refine congrArg (fun A ↦ _ ⊔ A) ?_
    have h := hcut.span_tangentConeAt_preimage hgs htr (q := (u.1, s)) u.2
    exact (congrArg (Submodule.map _) h.symm).trans
      (congrArg (fun A ↦ Submodule.map A (tangentSpan M u)) (LinearMap.coprod_inl _ _))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨e, he, rfl⟩, h0⟩
      rw [Icc_self] at h0
      have he0 : e 0 = c s := (time_finiteCoordinates e).symm.trans h0
      refine ⟨⟨(splitTime N e).1, (congrArg (fun e ↦ (e, s) ∈ S) (hback e he0)).mpr he⟩,
        Prod.ext ((hp _).symm.trans (congrArg _ (hback e he0))) ?_⟩
      exact congrArg g (Subtype.ext (Prod.ext (hback e he0) rfl))
    · rintro _ ⟨u, rfl⟩
      refine ⟨⟨_, u.2, Prod.ext (hp u).symm rfl⟩, ?_⟩
      rw [Icc_self]
      exact atTime_zero _ _

/-- **Slabs as cobordisms.** The part of a long manifold with a lift between two times near which
the long manifold is a product is a cobordism. -/
theorem exists_slabCobordism (hg : IsLongFamily θ S g) {a b : T → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hab : ∀ s, a s < b s) {Y : Type} [TopologicalSpace Y]
    {η : C(Y, infiniteGrassmannian d)} {g₀ : S → Y} (hg₀ : IsLongFamily η S g₀)
    (hcol : ∀ s₀, ∃ ε > 0, ∀ᶠ s in 𝓝 s₀,
      IsInvariantAt g₀ ε s (a s) ∧ IsInvariantAt g₀ ε s (b s)) (s : T) :
    ∃ (y z : Obj θ) (f : Cobordism y z), y.time = a s ∧ z.time = b s ∧
      f.graph = GMTW.restrict (liftGraph g s) (a s) (b s) := by
  obtain ⟨y, hy, hyx⟩ := exists_obj hg ha (single_mem_of_isInvariantAt fun s ↦
    (hcol s).imp fun ε h ↦ ⟨h.1, h.2.self_of_nhds.1⟩) s
  obtain ⟨z, hz, hzx⟩ := exists_obj hg hb (single_mem_of_isInvariantAt fun s ↦
    (hcol s).imp fun ε h ↦ ⟨h.1, h.2.self_of_nhds.2⟩) s
  obtain ⟨ε, hε, hcs⟩ := hcol s
  let W : Set (EuclideanSpace ℝ (Fin (N + 1))) := {e | (e, s) ∈ S ∧ e 0 ∈ Icc (a s) (b s)}
  have hW : IsCompact W := by
    obtain ⟨U, K, _, _, _, _, j, -, hsU, -, hj⟩ := exists_slabEmb hg₀ ha hb hab hε hcs
    have h : IsCompact (range fun m ↦ (j ⟨s, hsU⟩).1 m) :=
      isCompact_range (j ⟨s, hsU⟩).1.contMDiff.continuous
    rwa [(hj ⟨s, hsU⟩).1] at h
  let l : C(W, B) := ⟨fun e ↦ g ⟨(e.1, s), e.2.1⟩, hg.continuous.comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)⟩
  have hS : IsSubmanifold d {e | (e, s) ∈ S} := isSubmanifold_of_isCutOut
    (isCutOut_of_isFibrewiseSubmanifold hg.isFibrewiseSubmanifold) s fun e he ↦
      Nat.sub_add_cancel (le_finrank_of_isFibrewiseSubmanifold hg.isFibrewiseSubmanifold he)
  have hO : IsOpen {e : EuclideanSpace ℝ (Fin (N + 1)) | e 0 ∈ Ioo (a s) (b s)} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hlW := (isSubmanifold_and_tangentSpace_iff hO (V := fun p : W ↦ (θ (l p)).1)).2 fun p hp ↦ by
    have h := (isSubmersiveOnAt_iff_map_tangentSpace (p := finiteCoordinates (N + 1))
      (M := {e | (e, s) ∈ S}) p.2.1).2 ⟨hS p p.2.1, rfl⟩
    rw [← tangentSpan_eq_tangentSpace hS p.2.1] at h
    rw [show (θ (l p)).1 = _ from hg.plane_eq ⟨(p.1, s), p.2.1⟩]
    exact h.congr_inter hO hp (Set.ext fun e ↦
      ⟨fun he ↦ ⟨⟨he.1, Ioo_subset_Icc_self he.2⟩, he.2⟩, fun he ↦ ⟨he.1.1, he.2⟩⟩)
  have hgr : ∀ c : ℝ, a s ≤ c → c ≤ b s → GMTW.restrict (liftGraph g s) (a s) (b s) ∩
      {q | q.1 0 = c} = GMTW.restrict (liftGraph g s) c c := fun c h h' ↦ by
    rw [← GMTW.restrict_restrict _ h h', GMTW.restrict.eq_def (GMTW.restrict _ _ _), Icc_self]
    rfl
  refine ⟨y, z, ⟨GMTW.restrict (liftGraph g s) (a s) (b s), ?_, ?_, ?_, ?_, ?_⟩, hy, hz, rfl⟩
  · rw [hy, hz]
    exact hab s
  · rw [hy, hz]
    refine ⟨N, W, l, hW, fun p hp ↦ hp.2, hlW.1, hlW.2, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨e, he, rfl⟩, h0⟩
      exact ⟨⟨e, he, time_finiteCoordinates e ▸ h0⟩, rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact mem_restrict_liftGraph p.2.1 p.2.2
  · rw [hy, hgr _ le_rfl (hab s).le, hyx]
  · rw [hz, hgr _ (hab s).le le_rfl, hzx]
  · rw [hy, hz]
    exact ⟨min ε (b s - a s), lt_min hε (sub_pos.2 (hab s)), hasCollars_restrict
      (IsInvariantAt.anti hcs.self_of_nhds.1 (min_le_left _ _))
        (IsInvariantAt.anti hcs.self_of_nhds.2 (min_le_left _ _)) (min_le_right _ _)⟩

end ComparisonTheorems.CobordismCategory
