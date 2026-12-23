import Canon.CobordismLow.Structured.Proofs.Continuous.Transport
import Canon.CobordismProgram.Wall.Proofs.Continuous.WallRoom

/-!
# Smoothing tuples crossing the wall

A smoothing of a tuple can keep any open condition on points and projections to tangent spaces,
in enough coordinates, that holds at the start.  With the condition that a frame is carried to
independent vectors of which the last points to the positive side on the wall, and that over
slightly enlarged intervals the wall is crossed keeping the later times, tuples of framed bordisms
crossing the wall are smoothed among such tuples.

## Main results

* `CobordismProgram.Wall.exists_tupleSmoothing_keeping`
* `CobordismProgram.Wall.exists_wallTupleSmoothing`
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (chartCoord smoothedPart lastTimes)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismProgram.Wall

variable {n d m l N : ℕ} {k : Fin d → ℕ}

/-- A point over the simplex, in `ℝ^N` and the chart of the simplex. -/
def baseCoord (N : ℕ) (p : Canon.Bordism.Ambient d × ExtSimplex l) :
    ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) :=
  (projLinear d N p.1, ExtSimplex.chart l p.2)

/-- A roomy tuple in `ℝ^N` with smooth intervals, smooth on some faces, deforms to a smooth roomy
one, constant over these faces, keeping an open condition on points and projections onto the
tangent spaces. -/
theorem exists_tupleSmoothing_keeping (G : ParamFamily n d m k (ExtSimplex l))
    (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β)) (F : Finset (Fin (l + 1)))
    (hsm : ∀ j ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 j = 0) → IsSmoothFamilyOn n {x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) |
        paramIncl N (x.1, γ x.2) ∈ G.total} univ)
    (hr : IsRoomyFamily G.member)
    (hG : ∀ i j, ExtSimplex.IsSmooth (G.grid.lo i j) ∧ ExtSimplex.IsSmooth (G.grid.hi i j))
    {T : Set ((((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) ×
      ((Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)))} (hT : IsOpen T)
    (hGT : ∀ p ∈ G.total, ∀ P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ),
      IsIdempotentElem P → paramTangent G.total p =
        (LinearMap.range P.toLinearMap).map (inclLinear d N).toLinearMap →
      (baseCoord N p, P) ∈ T) :
    ∃ (W : ParamFamily n d m k (ExtSimplex l × I))
      (P : Canon.Bordism.Ambient d × (ExtSimplex l × I) →
        ((Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ))),
      ContinuousOn P W.total ∧
      (∀ p ∈ W.total, (baseCoord N (p.1, p.2.1), P p) ∈ T ∧ IsIdempotentElem (P p) ∧
        (∀ j, N ≤ j → p.1.1 j = 0) ∧ paramTangent W.total p =
          (LinearMap.range (P p).toLinearMap).map (inclLinear d N).toLinearMap) ∧
      (∀ q, (W.member q).lo = (G.member q.1).lo ∧ (W.member q).hi = (G.member q.1).hi) ∧
      (∃ p : StablePBordTuple n d m k l, p.toFamily.member = fun s ↦ W.member (s, 1)) ∧
      IsRoomyFamily (fun s ↦ W.member (s, 1)) ∧
      ∀ (s : ExtSimplex l) (t : I), (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) →
        W.member (s, t) = G.member s := by
  classical
  let ch := ExtSimplex.chart l
  let E := (Fin N → ℝ) × (Fin d → ℝ)
  let S : Set (E × (Fin l → ℝ)) := (fun x ↦ paramIncl N (x.1, ch.symm x.2)) ⁻¹' G.total
  let B : Set (E × (Fin l → ℝ)) := {x | (x.1.2, ch.symm x.2) ∈ G.grid.box}
  obtain ⟨hS, hSB, hcl, htanS⟩ := CobordismLow.chartTotal_facts hN
  have hincl : Continuous fun x : E × (Fin l → ℝ) ↦ paramIncl N (x.1, ch.symm x.2) :=
    (continuous_paramIncl N).comp
      (continuous_fst.prodMk (ch.symm.continuous.comp continuous_snd))
  have hcoord : ∀ x : E × (Fin l → ℝ), baseCoord N (paramIncl N (x.1, ch.symm x.2)) = x :=
    fun x ↦ by
    rw [paramIncl_eq]
    exact Prod.ext (projLinear_inclLinear x.1) (ch.apply_symm_apply x.2)
  -- the parts, their heights and the cuts
  obtain ⟨U, hU, hSU, hUd⟩ := exists_disjoint_open_nhds
    (fun β ↦ (fun x : E × (Fin l → ℝ) ↦ paramIncl N (x.1, ch.symm x.2)) ⁻¹' G.part β)
    fun β γ hne ↦ disjoint_left.2 fun x hx hx' ↦ disjoint_left.1 (G.disjoint hne)
      ((hN β).isClosed _ (map_mem_closure hincl hx fun _ h ↦ h) ((hN γ).mem_box _ hx')) hx'
  obtain ⟨C, hC⟩ := CobordismLow.exists_forall_height_le G hN
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun v : Fin l → ℝ ↦ {δ : ℝ | 0 < δ ∧ (G.member (ch.symm v)).Cuts δ})
    (fun v ↦ OrdConnected.convex ⟨fun _ ha _ hb _ hc ↦ ⟨ha.1.trans_le hc.1, hb.2.mono hc.2⟩⟩)
    fun v ↦ (hr.2 (ch.symm v)).imp fun c hc ↦
      (ch.symm.continuous.continuousAt.eventually hc.2).mono fun y hy ↦ ⟨hc.1, hy⟩
  let lo : ∀ i, Fin (k i + 1) → C(Fin l → ℝ, ℝ) := fun i j ↦
    (G.grid.lo i j).comp ⟨ch.symm, ch.symm.continuous⟩ - δ
  let hi : ∀ i, Fin (k i + 1) → C(Fin l → ℝ, ℝ) := fun i j ↦
    (G.grid.hi i j).comp ⟨ch.symm, ch.symm.continuous⟩ + δ
  let T₁ : Set ((E × (Fin l → ℝ)) × (E →L[ℝ] E)) :=
    T ∩ {z | z.1 ∈ ⋃ β, U β ∧ ‖z.1.1.1‖ < C + 1} ∩
      {z | ∀ i j, z.1.1.2 i ∈ Icc (lo i j z.1.2) (hi i j z.1.2) →
        Function.Surjective ((lastTimes N i).comp z.2)}
  have hT₁ : IsOpen T₁ := (hT.inter (((isOpen_iUnion hU).preimage continuous_fst).inter
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))
      continuous_const))).inter
      (CobordismLow.isOpen_setOfPred_surjective_lastTimes lo hi)
  have hST : ∀ x ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ S} x.1) → (x, P) ∈ T₁ := by
    intro x hx P hP hrange
    have htan := (htanS x hx).trans (congrArg (Submodule.map (inclLinear d N).toLinearMap)
      hrange.symm)
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (show paramIncl N (x.1, ch.symm x.2) ∈ G.total from hx)
    refine ⟨⟨hcoord x ▸ hGT _ hx P hP htan, mem_iUnion.2 ⟨β, hSU β hβ⟩,
      (hC (x.1, ch.symm x.2) hx).trans_lt (lt_add_one C)⟩, fun i j hb ↦
        CobordismLow.surjectsOntoTimesFrom_map_range_iff.1 ?_⟩
    have hcut : SurjectsOntoTimesFrom
        (paramTangent (G.part β) (paramIncl N (x.1, ch.symm x.2))) i :=
      (hδ x.2).2 β _ hβ i j hb
    rwa [← G.paramTangent_total hβ, htan] at hcut
  -- the deformation
  obtain ⟨Z, P, hZ⟩ := CobordismLow.exists_familySmoothing_faces (F := F) hS
    (CobordismLow.isOpen_setOfPred_mem_box G.grid) hSB hcl (fun j hj γ hγ hγj ↦ by
      convert hsm j hj γ hγ hγj using 1
      ext x
      simp) hT₁ hST
  have hmem : ∀ z ∈ Z, ((z.1, z.2.1), P z) ∈ T₁ := fun z hz ↦ (hZ.mem z hz).2
  have hUZ : ∀ z ∈ Z, ∃ β, (z.1, z.2.1) ∈ U β := fun z hz ↦ mem_iUnion.1 (hmem z hz).1.2.1
  have hfam := CobordismLow.isParamFamilyIn_smoothedPart hZ rfl hU hUd hUZ (C := C + 1)
    (fun z hz ↦ (hmem z hz).1.2.2.le) fun z hz i j hb ↦ (hmem z hz).2 i j
      ⟨(sub_le_self _ (hδ z.2.1).1.le).trans hb.1,
        hb.2.trans (le_add_of_nonneg_right (hδ z.2.1).1.le)⟩
  let W : ParamFamily n d m k (ExtSimplex l × I) :=
    ⟨G.grid.pull ⟨Prod.fst, continuous_fst⟩, fun β ↦ smoothedPart N Z (U β),
      fun β ↦ ⟨N, hfam β⟩, fun β γ hne ↦
        disjoint_left.2 fun p hp hp' ↦ disjoint_left.1 (hUd hne) hp.2.2 hp'.2.2⟩
  have hcuts : ∀ s t, (W.member (s, t)).Cuts (δ (ch s)) := fun s t β e he i j hj ↦ by
    show SurjectsOntoTimesFrom (paramTangent (smoothedPart N Z (U β)) (e, (s, t))) i
    rw [CobordismLow.paramTangent_smoothedPart hZ (hU β) he]
    refine CobordismLow.surjectsOntoTimesFrom_map_range_iff.2 ((hmem _ he.2.1).2 i j ?_)
    show e.2 i ∈ Icc (G.grid.lo i j (ch.symm (ch s)) - δ (ch s))
      (G.grid.hi i j (ch.symm (ch s)) + δ (ch s))
    rw [Homeomorph.symm_apply_apply]
    exact hj
  refine ⟨W, fun p ↦ P (chartCoord N p), ?_, fun p hp ↦ ?_, fun q ↦ ⟨rfl, rfl⟩, ?_,
    ⟨fun s i ↦ hr.1 s i, fun s₀ ↦ ⟨δ (ch s₀) / 2, half_pos (hδ _).1, ?_⟩⟩, fun s t hst ↦ ?_⟩
  · refine hZ.continuousOn_proj.comp CobordismLow.continuous_chartCoord.continuousOn fun p hp ↦ ?_
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact hβ.2.1
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact ⟨(hmem _ hβ.2.1).1.1, hZ.isIdempotentElem _ hβ.2.1, hβ.1, by
      rw [W.paramTangent_total hβ, CobordismLow.paramTangent_smoothedPart hZ (hU β) hβ]⟩
  · obtain ⟨p, hp⟩ : (W.pull (⟨fun s ↦ (s, 1), by fun_prop⟩ :
        C(ExtSimplex l, ExtSimplex l × I))).IsSmooth := by
      refine ParamFamily.isSmooth_of_isSmoothFamilyOn (N := N) _ (fun i j ↦ (hG i j).1)
        (fun i j ↦ (hG i j).2) (fun β p hp ↦ hp.1) ?_
      convert hZ.isSmoothFamilyOn_one using 1
      ext x
      simp only [mem_ofPred_eq, ParamFamily.total, mem_iUnion]
      show (∃ β, paramIncl N (x.1, (ch.symm x.2, (1 : I))) ∈ smoothedPart N Z (U β)) ↔ _
      simp only [CobordismLow.paramIncl_mem_smoothedPart_iff, ch, Homeomorph.apply_symm_apply]
      exact ⟨fun ⟨_, h⟩ ↦ h.1, fun h ↦ (hUZ _ h).imp fun _ hβ ↦ ⟨h, hβ⟩⟩
    exact ⟨p, funext fun s ↦ congrArg (fun G' ↦ ParamFamily.member G' s) hp⟩
  · filter_upwards [(δ.continuous.comp ch.continuous).continuousAt.eventually_const_lt
      (half_lt_self (hδ _).1)] with s hs
    exact (hcuts s 1).mono hs.le
  · refine FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦
      CobordismLow.mem_smoothedPart_iff_of_fixed hN hUd (fun γ _ hx ↦ hSU γ hx) (fun e' ↦ ?_) β e)
    rcases hst with rfl | ⟨j, hj, hjs⟩
    · exact hZ.mem_zero_iff _ _
    · exact hZ.mem_iff_of_mem _ ⟨j, hj, by simpa [ch] using hjs⟩ _ _

/-- The first coordinate of the position of a vector of `ℝ^N × ℝ^d`. -/
def firstCoord (d N : ℕ) : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : ℕ)).comp
    ((ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin d → ℝ)).comp (inclLinear d N))

/-- A map crosses the wall keeping the times from `i` on exactly when, followed by the first
coordinate and these times, it is surjective, provided that it surjects onto these times. -/
theorem surjective_firstCoord_prod {i : Fin d}
    {P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)}
    (hP : Function.Surjective ((lastTimes N i).comp P)) {a : (Fin N → ℝ) × (Fin d → ℝ)}
    (ha : firstCoord d N (P a) ≠ 0) (ha' : lastTimes N i (P a) = 0) :
    Function.Surjective (((firstCoord d N).prod (lastTimes N i)).comp P) := fun w ↦ by
  obtain ⟨b, hb⟩ := hP w.2
  have hb' : lastTimes N i (P b) = w.2 := hb
  refine ⟨b + ((w.1 - firstCoord d N (P b)) / firstCoord d N (P a)) • a, ?_⟩
  refine Prod.ext ?_ ?_
  · simp [ha]
  · simp [hb', ha']

/-- **Tuples of framed bordisms crossing the wall are smoothed among such tuples.** A roomy tuple
with smooth intervals, smooth on some faces, with room along the wall and a frame whose last
vector points to the positive side on the wall, deforms to a smooth roomy one, keeping room along
the wall and such a frame, constant over the faces. -/
theorem exists_wallTupleSmoothing {k : Fin (n + 1) → ℕ}
    (G : ParamFamily (n + 1) (n + 1) m k (ExtSimplex l)) (F : Finset (Fin (l + 1)))
    (hr : IsRoomyFamily G.member) (hw : IsWallRoomy G.member)
    (hF : IsSmoothOnFaces (n + 1) F G.member)
    (hG : ∀ i j, ExtSimplex.IsSmooth (G.grid.lo i j) ∧ ExtSimplex.IsSmooth (G.grid.hi i j))
    (X : Canon.Bordism.Ambient (n + 1) × ExtSimplex l → Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
    (hXc : ContinuousOn X G.total) (hXi : ∀ p ∈ G.total, LinearIndependent ℝ (X p))
    (hXt : ∀ p ∈ G.total, ∀ i, X p i ∈ paramTangent G.total p)
    (hX0 : ∀ p ∈ G.total, p.1.1 0 = 0 → 0 < (X p (Fin.last n)).1 0) :
    ∃ (W : ParamFamily (n + 1) (n + 1) m k (ExtSimplex l × I))
      (Y : Canon.Bordism.Ambient (n + 1) × (ExtSimplex l × I) →
        Fin (n + 1) → Canon.Bordism.Ambient (n + 1)),
      ContinuousOn Y W.total ∧
      (∀ p ∈ W.total, LinearIndependent ℝ (Y p) ∧ (∀ i, Y p i ∈ paramTangent W.total p) ∧
        (p.1.1 0 = 0 → 0 < (Y p (Fin.last n)).1 0)) ∧
      IsWallRoomy W.member ∧
      (∃ p : StablePBordTuple (n + 1) (n + 1) m k l,
        p.toFamily.member = fun s ↦ W.member (s, 1)) ∧
      IsRoomyFamily (fun s ↦ W.member (s, 1)) ∧
      ∀ (s : ExtSimplex l) (t : I), (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) →
        W.member (s, t) = G.member s ∧ ∀ e, (e, s) ∈ G.total → Y (e, (s, t)) = X (e, s) := by
  classical
  obtain ⟨N₀, hN₀⟩ := G.exists_forall_isParamFamilyIn
  obtain ⟨r, hsm⟩ := exists_isSmoothFamilyOn_faces hF
  set N := max N₀ r
  have hN : ∀ β, IsParamFamilyIn (n + 1) N G.grid (G.part β) := fun β ↦
    (hN₀ β).mono (le_max_left _ _)
  have hzero : ∀ p ∈ G.total, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact (hN β).eq_zero p hβ
  let ch := ExtSimplex.chart l
  let E := (Fin N → ℝ) × (Fin (n + 1) → ℝ)
  let toP : E × (Fin l → ℝ) → Canon.Bordism.Ambient (n + 1) × ExtSimplex l :=
    fun x ↦ paramIncl N (x.1, ch.symm x.2)
  have htoP : Continuous toP := (continuous_paramIncl N).comp
    (continuous_fst.prodMk (ch.symm.continuous.comp continuous_snd))
  have htoP_base : ∀ p ∈ G.total, toP (baseCoord N p) = p := fun p hp ↦ by
    show paramIncl N (projLinear (n + 1) N p.1, ch.symm (ch p.2)) = p
    rw [Homeomorph.symm_apply_apply]
    exact paramIncl_projLinear (hzero p hp)
  let B : Set (E × (Fin l → ℝ)) := {x | (x.1.2, ch.symm x.2) ∈ G.grid.box}
  have hB : IsOpen B := CobordismLow.isOpen_setOfPred_mem_box G.grid
  obtain ⟨-, hSB, hcl, -⟩ := CobordismLow.chartTotal_facts hN
  -- the frame, extended over the box
  obtain ⟨X', hX'c, hX'⟩ : ∃ X' : E × (Fin l → ℝ) → Fin (n + 1) → E, ContinuousOn X' B ∧
      ∀ x, toP x ∈ G.total → X' x = fun i ↦ projLinear (n + 1) N (X (toP x) i) := by
    have hcl' : IsClosed (Subtype.val ⁻¹' (toP ⁻¹' G.total) : Set B) := by
      rw [show (Subtype.val ⁻¹' (toP ⁻¹' G.total) : Set B) =
        Subtype.val ⁻¹' closure (toP ⁻¹' G.total) from
        Set.ext fun x ↦ ⟨fun h ↦ subset_closure h, fun h ↦ hcl _ h x.2⟩]
      exact isClosed_closure.preimage continuous_subtype_val
    have hc : ContinuousOn (fun x i ↦ projLinear (n + 1) N (X (toP x) i)) (toP ⁻¹' G.total) :=
      continuousOn_pi.2 fun i ↦ (projLinear (n + 1) N).continuous.comp_continuousOn
        ((continuous_apply i).comp_continuousOn
          (hXc.comp htoP.continuousOn fun x hx ↦ hx))
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hcl'
      ⟨fun x i ↦ projLinear (n + 1) N (X (toP x.1.1) i),
        hc.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun x ↦ x.2⟩
    refine ⟨fun x ↦ if h : x ∈ B then g ⟨x, h⟩ else 0, continuousOn_iff_continuous_domRestrict.2
      (g.continuous.congr fun x ↦ by simp [x.2]), fun x hx ↦ ?_⟩
    show dite _ _ _ = _
    rw [dif_pos (hSB hx)]
    exact DFunLike.congr_fun hg ⟨⟨x, hSB hx⟩, hx⟩
  obtain ⟨ε, hε⟩ := exists_continuous_room hr hw
  let x₀ : E →L[ℝ] ℝ := firstCoord (n + 1) N
  let T : Set ((E × (Fin l → ℝ)) × (E →L[ℝ] E)) :=
    ({z | z.1 ∈ B ∧ LinearIndependent ℝ fun i ↦ z.2 (X' z.1 i)} ∩
      ({z | x₀ z.1.1 ≠ 0} ∪ {z | z.1 ∈ B ∧ 0 < x₀ (z.2 (X' z.1 (Fin.last n)))})) ∩
      {z | ∀ i j, z.1.1.2 i ∈ Icc (G.grid.lo i j (ch.symm z.1.2) - ε (ch.symm z.1.2))
          (G.grid.hi i j (ch.symm z.1.2) + ε (ch.symm z.1.2)) → x₀ z.1.1 = 0 →
        Function.Surjective ((x₀.prod (lastTimes N i)).comp z.2)}
  have hXev : ∀ i, ContinuousOn (fun z : (E × (Fin l → ℝ)) × (E →L[ℝ] E) ↦ z.2 (X' z.1 i))
      (Prod.fst ⁻¹' B) := fun i ↦
    continuous_snd.continuousOn.clm_apply ((continuous_apply i).comp_continuousOn
      (hX'c.comp continuous_fst.continuousOn fun z hz ↦ hz))
  have hT : IsOpen T := by
    refine (((continuousOn_pi.2 hXev).isOpen_inter_preimage (hB.preimage continuous_fst)
      isOpen_setOfPred_linearIndependent).inter
        ((isOpen_ne_fun (by fun_prop) continuous_const).union
          ((x₀.continuous.comp_continuousOn (hXev _)).isOpen_inter_preimage
            (hB.preimage continuous_fst) isOpen_Ioi))).inter ?_
    simp only [imp_iff_not_or, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    have ht : Continuous fun z : (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × (Fin l → ℝ)) ×
        (E →L[ℝ] E) ↦ z.1.1.2 i :=
      (continuous_apply i).comp continuous_fst.fst.snd
    have hs : Continuous fun z : (E × (Fin l → ℝ)) × (E →L[ℝ] E) ↦ ch.symm z.1.2 :=
      ch.symm.continuous.comp continuous_fst.snd
    exact ((isClosed_le (((G.grid.lo i j).continuous.comp hs).sub (ε.continuous.comp hs)) ht).inter
      (isClosed_le ht (((G.grid.hi i j).continuous.comp hs).add
        (ε.continuous.comp hs)))).isOpen_compl.union
            ((isOpen_ne_fun (by fun_prop) continuous_const).union
          (isOpen_setOfPred_surjective.preimage (continuous_const.clm_comp continuous_snd)))
  -- projections onto a tangent space fix the frame
  have hfix : ∀ p ∈ G.total, ∀ P : E →L[ℝ] E, IsIdempotentElem P → paramTangent G.total p =
      (LinearMap.range P.toLinearMap).map (inclLinear (n + 1) N).toLinearMap →
      ∀ i, inclLinear (n + 1) N (P (X' (baseCoord N p) i)) = X p i := by
    intro p hp P hP hrange i
    obtain ⟨_, ⟨u, rfl⟩, hu'⟩ := hrange ▸ hXt p hp i
    rw [hX' _ ((htoP_base p hp).symm ▸ hp), htoP_base p hp]
    show inclLinear (n + 1) N (P (projLinear (n + 1) N (X p i))) = _
    rw [← hu']
    show inclLinear (n + 1) N (P (projLinear (n + 1) N (inclLinear (n + 1) N (P u)))) = _
    rw [projLinear_inclLinear]
    exact congrArg (inclLinear (n + 1) N) (DFunLike.congr_fun hP.eq u)
  have hfirst : ∀ p ∈ G.total, x₀ (baseCoord N p).1 = p.1.1 0 := fun p hp ↦ by
    have h := congrArg (fun q ↦ q.1.1 0) (htoP_base p hp)
    simpa [x₀, firstCoord, toP, paramIncl_eq] using h
  have hGT : ∀ p ∈ G.total, ∀ P : E →L[ℝ] E, IsIdempotentElem P → paramTangent G.total p =
      (LinearMap.range P.toLinearMap).map (inclLinear (n + 1) N).toLinearMap →
      (baseCoord N p, P) ∈ T := by
    intro p hp P hP hrange
    have hpB : baseCoord N p ∈ B := hSB (show toP (baseCoord N p) ∈ G.total by
      rwa [htoP_base p hp])
    refine ⟨⟨⟨hpB, .of_comp (inclLinear (n + 1) N).toLinearMap ?_⟩, ?_⟩, fun i j hij h0 ↦ ?_⟩
    · rw [show (inclLinear (n + 1) N).toLinearMap ∘ (fun i ↦ P (X' (baseCoord N p) i)) = X p from
        funext (hfix p hp P hP hrange)]
      exact hXi p hp
    · rcases eq_or_ne (p.1.1 0) 0 with h0 | h0
      · refine Or.inr ⟨hpB, ?_⟩
        show 0 < (inclLinear (n + 1) N (P (X' (baseCoord N p) (Fin.last n)))).1 0
        rw [hfix p hp P hP hrange]
        exact hX0 p hp h0
      · exact Or.inl (show x₀ (baseCoord N p).1 ≠ 0 by rwa [hfirst p hp])
    · rw [show ch.symm (baseCoord N p).2 = p.2 from ch.symm_apply_apply p.2] at hij
      have hp' : p.1 ∈ (G.member p.2).union := ParamFamily.mem_union_member.2 hp
      obtain ⟨v, hv, hv0, hvt⟩ := (hε p.2).2.2 p.1 hp' (hfirst p hp ▸ h0) i j hij
      rw [← G.paramTangent_total_eq_span, hrange] at hv
      obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hv
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
      have hcut : SurjectsOntoTimesFrom (paramTangent (G.part β) p) i :=
        (hε p.2).2.1 β p.1 hβ i j hij
      rw [← G.paramTangent_total hβ, hrange] at hcut
      exact surjective_firstCoord_prod
        (CobordismLow.surjectsOntoTimesFrom_map_range_iff.1 hcut) hv0
        (funext fun i' ↦ hvt i'.1 i'.2)
  obtain ⟨W, P, hPc, hP, hgrid, hsmooth, hroomy, hWfix⟩ :=
    exists_tupleSmoothing_keeping G hN F (hsm N (le_max_right _ _)) hr hG hT hGT
  have hWfirst : ∀ p ∈ W.total, x₀ (baseCoord N (p.1, p.2.1)).1 = p.1.1 0 := fun p hp ↦ by
    have h := congrArg (fun q ↦ q.1.1 0) (paramIncl_projLinear (p := p) (hP p hp).2.2.1)
    simpa [x₀, firstCoord, baseCoord, paramIncl_eq] using h
  let Y : Canon.Bordism.Ambient (n + 1) × (ExtSimplex l × I) →
      Fin (n + 1) → Canon.Bordism.Ambient (n + 1) :=
    fun p i ↦ inclLinear (n + 1) N (P p (X' (baseCoord N (p.1, p.2.1)) i))
  refine ⟨W, Y, ?_, fun p hp ↦ ?_, fun q₀ ↦ ?_, hsmooth, hroomy, fun s t hst ↦ ?_⟩
  · have hco : Continuous fun p : Canon.Bordism.Ambient (n + 1) × (ExtSimplex l × I) ↦
        baseCoord N (p.1, p.2.1) :=
      ((projLinear (n + 1) N).continuous.comp continuous_fst).prodMk
        (ch.continuous.comp continuous_snd.fst)
    exact continuousOn_pi.2 fun i ↦ (inclLinear (n + 1) N).continuous.comp_continuousOn
      (hPc.clm_apply ((continuous_apply i).comp_continuousOn
        (hX'c.comp hco.continuousOn fun p hp ↦ (hP p hp).1.1.1.1)))
  · obtain ⟨⟨⟨⟨-, hli⟩, hpos⟩, -⟩, -, -, htan⟩ := hP p hp
    refine ⟨hli.map' (inclLinear (n + 1) N).toLinearMap
      (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective projLinear_inclLinear)),
      fun i ↦ htan ▸ Submodule.mem_map_of_mem ⟨_, rfl⟩, fun h0 ↦ ?_⟩
    rcases hpos with h | h
    · exact absurd ((hWfirst p hp).trans h0) h
    · exact h.2
  · refine ⟨ε q₀.1 / 2, half_pos (hε q₀.1).1, ?_⟩
    filter_upwards [(ε.continuous.comp continuous_fst).continuousAt.eventually_const_lt
      (half_lt_self (hε q₀.1).1)] with q hq e he h0 i j hj
    have hp := ParamFamily.mem_union_member.1 he
    obtain ⟨⟨-, hsurj⟩, -, -, htan⟩ := hP (e, q) hp
    rw [(hgrid q).1, (hgrid q).2] at hj
    obtain ⟨a, ha⟩ := hsurj i j (by
      show e.2 i ∈ Icc (G.grid.lo i j (ch.symm (ch q.1)) - ε (ch.symm (ch q.1)))
        (G.grid.hi i j (ch.symm (ch q.1)) + ε (ch.symm (ch q.1)))
      rw [Homeomorph.symm_apply_apply]
      simp only [Function.comp_apply] at hq
      exact ⟨le_trans (sub_le_sub_left hq.le _) hj.1, hj.2.trans (add_le_add_right hq.le _)⟩)
      ((hWfirst (e, q) hp).trans h0) (1, 0)
    rw [← W.paramTangent_total_eq_span (e, q), htan]
    exact ⟨_, Submodule.mem_map_of_mem ⟨a, rfl⟩,
      (congrArg Prod.fst ha).trans_ne one_ne_zero,
      fun i' hi' ↦ congrFun (congrArg Prod.snd ha) ⟨i', hi'⟩⟩
  · refine ⟨hWfix s t hst, fun e he ↦ funext fun i ↦ ?_⟩
    have hu : (W.member (s, t)).union = (G.member s).union :=
      congrArg FamilyMember.union (hWfix s t hst)
    have heW : (e, (s, t)) ∈ W.total := ParamFamily.mem_union_member.1
      (hu ▸ ParamFamily.mem_union_member.2 he)
    obtain ⟨-, hidem, -, htan⟩ := hP _ heW
    refine hfix (e, s) he _ hidem ?_ i
    rw [← htan, G.paramTangent_total_eq_span, W.paramTangent_total_eq_span]
    show _ = Submodule.span ℝ (tangentConeAt ℝ (W.member (s, t)).union e)
    rw [hu]

end CobordismProgram.Wall
