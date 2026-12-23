import Canon.Bridge.Proofs.HigherBord.Comparison.Room
import Canon.Bridge.Proofs.HigherBord.Smoothing.FaceSmooth
import Canon.Bridge.Proofs.HigherBord.Smoothing.FamilyEquation
import Canon.Bridge.Proofs.HigherBord.Smoothing.Intervals
import Canon.Bridge.Proofs.HigherBord.Smoothing.Perturbation
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# Smoothing tuples of bordisms with smooth intervals

A roomy tuple of families over an extended simplex with smooth intervals, smooth on some faces,
deforms to a smooth roomy one, keeping it over the hyperplanes of these faces.  Independent
continuous fields of tangent vectors deform with it.

## Main results

* `HigherBord.exists_tupleSmoothing`
* `HigherBord.hasSmoothing`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology unitInterval

namespace HigherBord

/-- Surjective maps onto a finite-dimensional space form an open set. -/
theorem isOpen_setOfPred_surjective {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    IsOpen {A : E →L[ℝ] X | Function.Surjective A} := by
  refine isOpen_iff_mem_nhds.2 fun A hA ↦ ?_
  obtain ⟨r, hr⟩ :=
    A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hA)
  let R : X →L[ℝ] E := r.toContinuousLinearMap
  have hAR : A.comp R = 1 := ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hr x
  have hc : Continuous fun B : E →L[ℝ] X ↦ B.comp R := continuous_id.clm_comp continuous_const
  filter_upwards [(Units.isOpen.preimage hc).mem_nhds
    (show IsUnit (A.comp R) from hAR ▸ isUnit_one)] with B hB x
  obtain ⟨y, hy⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hB).2 x
  exact ⟨R y, hy⟩

/-- Finitely many separated parts have disjoint open neighbourhoods. -/
theorem exists_disjoint_open_nhds {X ι : Type*} [TopologicalSpace X] [CompletelyNormalSpace X]
    [Finite ι] (S : ι → Set X) (h : ∀ β γ, β ≠ γ → Disjoint (closure (S β)) (S γ)) :
    ∃ U : ι → Set X, (∀ β, IsOpen (U β)) ∧ (∀ β, S β ⊆ U β) ∧
      Pairwise (Function.onFun Disjoint U) := by
  have hsep : ∀ β γ, β ≠ γ → SeparatedNhds (S β) (S γ) := fun β γ hne ↦
    separatedNhds_iff_disjoint.2
      (CompletelyNormalSpace.completely_normal (h β γ hne) (h γ β hne.symm).symm)
  choose A B hA hB hSA hSB hAB using hsep
  refine ⟨fun β ↦ ⋂ γ, ⋂ hne : β ≠ γ, A β γ hne ∩ B γ β hne.symm,
    fun β ↦ isOpen_iInter_of_finite fun γ ↦ isOpen_iInter_of_finite fun hne ↦
      (hA β γ hne).inter (hB γ β hne.symm),
    fun β ↦ subset_iInter fun γ ↦ subset_iInter fun hne ↦
      subset_inter (hSA β γ hne) (hSB γ β hne.symm), fun β γ hne ↦ ?_⟩
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  exact disjoint_left.1 (hAB β γ hne) (mem_iInter.1 (mem_iInter.1 hx γ) hne).1
    (mem_iInter.1 (mem_iInter.1 hx' β) hne.symm).2

variable {n d m l q : ℕ} {k : Fin d → ℕ}

/-- A tuple which is smooth on some faces is, in enough coordinates, a smooth family along smooth
maps into their hyperplanes. -/
theorem exists_isSmoothFamilyOn_faces {F : Finset (Fin (l + 1))}
    {G : ParamFamily n d m k (ExtSimplex l)} (hF : IsSmoothOnFaces n F G.member) :
    ∃ r, ∀ N, r ≤ N → ∀ j ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l,
      ContDiff ℝ ∞ (fun v ↦ (γ v).1) → (∀ v, (γ v).1 j = 0) →
      IsSmoothFamilyOn n {x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) |
        paramIncl N (x.1, γ x.2) ∈ G.total} univ := by
  classical
  rcases l with _ | l
  · exact ⟨0, fun N _ j _ γ _ hγ ↦ absurd ((γ 0).2.symm.trans ((Fin.sum_univ_one _).trans
      (Fin.fin_one_eq_zero j ▸ hγ 0))) one_ne_zero⟩
  choose p hp using fun j : F ↦ hF j j.2 l (Fin.succAboveOrderEmb j.1).toOrderHom
    fun ⟨i, hi⟩ ↦ Fin.succAbove_ne j.1 i hi
  choose r hr using fun j : F ↦ (p j).exists_isSmoothFamilyOn_comp (l := l + 1)
  refine ⟨Finset.univ.sup r, fun N hN j hj γ hγ hγj ↦ ?_⟩
  have hinj : Function.Injective (Fin.succAboveOrderEmb j).toOrderHom :=
    (Fin.succAboveOrderEmb j).injective
  choose γ' h1 h2 using fun v ↦ ExtSimplex.exists_map_eq hinj (γ v) fun i hi ↦ by
    obtain rfl : i = j := by
      by_contra h
      exact hi (Fin.exists_succAbove_eq h)
    exact hγj v
  have hγ' : ContDiff ℝ ∞ fun v ↦ (γ' v).1 := by
    rw [show (fun v ↦ (γ' v).1) = fun v i ↦ (γ v).1 (j.succAbove i) from funext h2]
    exact contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ _).comp hγ
  convert hr ⟨j, hj⟩ N ((Finset.le_sup (Finset.mem_univ _)).trans hN) γ' hγ' using 1
  ext x
  simp only [mem_ofPred_eq, ParamFamily.total, mem_iUnion]
  refine exists_congr fun β ↦ ?_
  have h := congrFun (congrArg FamilyMember.part (congrFun (hp ⟨j, hj⟩) (γ' x.2))) β
  rw [Function.comp_apply, h1] at h
  exact (Set.ext_iff.1 h (paramIncl N (x.1, γ x.2)).1).symm

/-- A roomy tuple with smooth intervals, smooth on some faces, with independent continuous fields
of tangent vectors, deforms to a smooth roomy tuple with such fields, constant over the
hyperplanes of the faces. -/
theorem exists_tupleSmoothing (G : ParamFamily n d m k (ExtSimplex l))
    (F : Finset (Fin (l + 1))) (hr : IsRoomyFamily G.member)
    (hF : IsSmoothOnFaces n F G.member)
    (hG : ∀ i j, ExtSimplex.IsSmooth (G.grid.lo i j) ∧ ExtSimplex.IsSmooth (G.grid.hi i j))
    (X : Canon.Bordism.Ambient d × ExtSimplex l → Fin q → Canon.Bordism.Ambient d)
    (hXc : ContinuousOn X G.total) (hXi : ∀ p ∈ G.total, LinearIndependent ℝ (X p))
    (hXt : ∀ p ∈ G.total, ∀ i, X p i ∈ paramTangent G.total p) :
    ∃ (W : ParamFamily n d m k (ExtSimplex l × I))
      (Y : Canon.Bordism.Ambient d × (ExtSimplex l × I) → Fin q → Canon.Bordism.Ambient d),
      ContinuousOn Y W.total ∧
      (∀ p ∈ W.total, LinearIndependent ℝ (Y p) ∧ ∀ i, Y p i ∈ paramTangent W.total p) ∧
      (∃ p : StablePBordTuple n d m k l, p.toFamily.member = fun s ↦ W.member (s, 1)) ∧
      IsRoomyFamily (fun s ↦ W.member (s, 1)) ∧
      ∀ (s : ExtSimplex l) (t : I), (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) →
        W.member (s, t) = G.member s ∧ ∀ e, (e, s) ∈ G.total → Y (e, (s, t)) = X (e, s) := by
  classical
  obtain ⟨N₀, hN₀⟩ := G.exists_forall_isParamFamilyIn
  obtain ⟨r, hsm⟩ := exists_isSmoothFamilyOn_faces hF
  set N := max N₀ r
  have hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β) := fun β ↦
    (hN₀ β).mono (le_max_left _ _)
  have hzero : ∀ p ∈ G.total, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact (hN β).eq_zero p hβ
  let E := (Fin N → ℝ) × (Fin d → ℝ)
  let ch := ExtSimplex.chart l
  -- the tuple in coordinates
  let toP : E × (Fin l → ℝ) → Canon.Bordism.Ambient d × ExtSimplex l :=
    fun x ↦ paramIncl N (x.1, ch.symm x.2)
  have htoP : Continuous toP := (continuous_paramIncl N).comp
    (continuous_fst.prodMk (ch.symm.continuous.comp continuous_snd))
  have htoP_of : ∀ {e : Canon.Bordism.Ambient d} {s : ExtSimplex l}, (∀ j, N ≤ j → e.1 j = 0) →
      toP (projLinear d N e, ch s) = (e, s) := fun {e s} he ↦ by
    show paramIncl N (projLinear d N e, ch.symm (ch s)) = _
    rw [Homeomorph.symm_apply_apply]
    exact paramIncl_projLinear (p := (e, s)) he
  let S : Set (E × (Fin l → ℝ)) := toP ⁻¹' G.total
  have hS : IsFibrewiseSubmanifold n S :=
    (G.isFibrewiseSubmanifold_total hN).preimage ch.symm.continuous
  let B : Set (E × (Fin l → ℝ)) := {x | (x.1.2, ch.symm x.2) ∈ G.grid.box}
  have hB : IsOpen B := by
    have ht : ∀ i : Fin d, Continuous fun x : E × (Fin l → ℝ) ↦ x.1.2 i := fun i ↦
      (continuous_apply i).comp continuous_fst.snd
    have hg : ∀ g : C(ExtSimplex l, ℝ), Continuous fun x : E × (Fin l → ℝ) ↦ g (ch.symm x.2) :=
      fun g ↦ g.continuous.comp (ch.symm.continuous.comp continuous_snd)
    rw [show B = ⋂ i : Fin d, {x | G.grid.lo i 0 (ch.symm x.2) < x.1.2 i} ∩
        {x | x.1.2 i < G.grid.hi i (Fin.last (k i)) (ch.symm x.2)} by
      ext x; simp [B, ParamGrid.box]]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt (hg _) (ht i)).inter (isOpen_lt (ht i) (hg _))
  have hSB : S ⊆ B := fun x hx ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (show toP x ∈ G.total from hx)
    exact (hN β).mem_box _ hβ
  have hcl : ∀ x ∈ closure S, x ∈ B → x ∈ S := fun x hx hxB ↦ by
    have hx' : toP x ∈ closure G.total := map_mem_closure htoP hx fun _ h ↦ h
    rw [ParamFamily.total, closure_iUnion_of_finite] at hx'
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨β, (hN β).isClosed _ hβ hxB⟩
  have htanS : ∀ x ∈ S, paramTangent G.total (toP x) = (Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, x.2) ∈ S} x.1)).map (inclLinear d N).toLinearMap := fun x _ ↦ by
    have h := paramTangent_paramIncl hzero (x.1, ch.symm x.2)
    exact h
  -- separated neighbourhoods of the parts
  obtain ⟨U, hU, hSU, hUd⟩ := exists_disjoint_open_nhds (fun β ↦ toP ⁻¹' G.part β)
    fun β γ hne ↦ disjoint_left.2 fun x hx hx' ↦ disjoint_left.1 (G.disjoint hne)
      ((hN β).isClosed _ (map_mem_closure htoP hx fun _ h ↦ h) ((hN γ).mem_box _ hx')) hx'
  -- a bound on the heights and margins over the intervals
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ S, ‖x.1.1‖ ≤ C := by
    have hb : ∀ β, ∀ j : Fin N, ∃ C, ∀ p ∈ G.part β, ‖p.1.1 j‖ ≤ C := fun β j ↦ by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
        (Bornology.forall_isBounded_image_eval_iff.2 (hN β).bounded (j : ℕ))
      exact ⟨C, fun p hp ↦ hC _ ⟨p.1.1, ⟨p, hp, rfl⟩, rfl⟩⟩
    choose C hC using hb
    refine ⟨∑ β, ∑ j, |C β j|, fun x hx ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (show toP x ∈ G.total from hx)
    have h1 : ‖x.1.1 j‖ ≤ C β j := by simpa [toP, paramIncl] using hC β j _ hβ
    refine (h1.trans (le_abs_self _)).trans ((Finset.single_le_sum (f := fun j ↦ |C β j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans ?_)
    exact Finset.single_le_sum (f := fun β ↦ ∑ j, |C β j|)
      (fun β _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ β)
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun v : Fin l → ℝ ↦ {δ : ℝ | 0 < δ ∧ (G.member (ch.symm v)).Cuts δ})
    (fun v ↦ OrdConnected.convex ⟨fun a ha b hb c hc ↦ ⟨ha.1.trans_le hc.1, hb.2.mono hc.2⟩⟩)
    fun v ↦ (hr.2 (ch.symm v)).imp fun c hc ↦
      (ch.symm.continuous.continuousAt.eventually hc.2).mono fun y hy ↦ ⟨hc.1, hy⟩
  -- the fields in coordinates, extended over the box
  let X₀ : E × (Fin l → ℝ) → Fin q → E := fun x i ↦ projLinear d N (X (toP x) i)
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : C(B, Fin q → E), ∀ x : B, (x : E × (Fin l → ℝ)) ∈ S → X₁ x = X₀ x := by
    have hcl' : IsClosed (Subtype.val ⁻¹' S : Set B) := by
      rw [show (Subtype.val ⁻¹' S : Set B) = Subtype.val ⁻¹' closure S from
        Set.ext fun x ↦ ⟨fun h ↦ subset_closure h, fun h ↦ hcl _ h x.2⟩]
      exact isClosed_closure.preimage continuous_subtype_val
    have hc : ContinuousOn X₀ S := continuousOn_pi.2 fun i ↦
      (projLinear d N).continuous.comp_continuousOn ((continuous_apply i).comp_continuousOn
        (hXc.comp htoP.continuousOn fun x hx ↦ hx))
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hcl'
      ⟨fun x ↦ X₀ x.1.1, hc.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun x ↦ x.2⟩
    exact ⟨g, fun x hx ↦ DFunLike.congr_fun hg ⟨x, hx⟩⟩
  let X' : E × (Fin l → ℝ) → Fin q → E := fun x ↦ if h : x ∈ B then X₁ ⟨x, h⟩ else 0
  have hX'c : ContinuousOn X' B := continuousOn_iff_continuous_domRestrict.2
    (X₁.continuous.congr fun x ↦ by simp [X', x.2])
  have hX'S : ∀ x ∈ S, X' x = X₀ x := fun x hx ↦ (dif_pos (hSB hx)).trans (hX₁ _ hx)
  -- the open condition
  let times : ∀ i : Fin d, E →L[ℝ] ({j : Fin d // i ≤ j} → ℝ) := fun i ↦
    ContinuousLinearMap.pi fun j ↦
      (ContinuousLinearMap.proj j.1).comp (ContinuousLinearMap.snd ℝ _ _)
  let Band : ∀ i, Fin (k i + 1) → Set (E × (Fin l → ℝ)) := fun i j ↦ {x | x.1.2 i ∈
    Icc (G.grid.lo i j (ch.symm x.2) - δ x.2) (G.grid.hi i j (ch.symm x.2) + δ x.2)}
  let T : Set ((E × (Fin l → ℝ)) × (E →L[ℝ] E)) :=
    {z | z.1 ∈ ⋃ β, U β} ∩ {z | ‖z.1.1.1‖ < C + 1} ∩
      {z | ∀ i j, z.1 ∉ Band i j ∨ Function.Surjective ((times i).comp z.2)} ∩
      {z | z.1 ∈ B ∧ LinearIndependent ℝ fun i ↦ z.2 (X' z.1 i)}
  have hT : IsOpen T := by
    refine (((isOpen_iUnion hU).preimage continuous_fst).inter
      (isOpen_lt (continuous_norm.comp
        (continuous_fst.comp (continuous_fst.comp continuous_fst))) continuous_const) |>.inter
      ?_).inter ?_
    · simp only [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
      have hband : IsClosed (Band i j) := by
        have ht : Continuous fun x : E × (Fin l → ℝ) ↦ x.1.2 i :=
          (continuous_apply i).comp continuous_fst.snd
        refine IsClosed.inter (isClosed_le ?_ ht) (isClosed_le ht ?_)
        · exact ((G.grid.lo i j).continuous.comp (ch.symm.continuous.comp continuous_snd)).sub
            (δ.continuous.comp continuous_snd)
        · exact ((G.grid.hi i j).continuous.comp (ch.symm.continuous.comp continuous_snd)).add
            (δ.continuous.comp continuous_snd)
      exact (hband.isOpen_compl.preimage continuous_fst).union
        (isOpen_setOfPred_surjective.preimage (continuous_const.clm_comp continuous_snd))
    · refine ContinuousOn.isOpen_inter_preimage
        (f := fun z : (E × (Fin l → ℝ)) × (E →L[ℝ] E) ↦ fun i ↦ z.2 (X' z.1 i))
        (continuousOn_pi.2 fun i ↦ continuous_snd.continuousOn.clm_apply
          ((continuous_apply i).comp_continuousOn
            (hX'c.comp continuous_fst.continuousOn fun z hz ↦ hz)))
        (hB.preimage continuous_fst) isOpen_setOfPred_linearIndependent
  -- tangent vectors in coordinates
  have hfix : ∀ x ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ S} x.1) →
      ∀ i, P (X' x i) = X₀ x i ∧ inclLinear d N (X₀ x i) = X (toP x) i := by
    intro x hx P hP hrange i
    have hmem := hXt _ hx i
    rw [htanS x hx] at hmem
    obtain ⟨w, hw, hwX⟩ := hmem
    have hXw : X₀ x i = w := by
      show projLinear d N (X (toP x) i) = w
      rw [← hwX]
      exact projLinear_inclLinear w
    obtain ⟨u, hu⟩ := hrange.symm ▸ hw
    rw [hX'S x hx, hXw]
    refine ⟨?_, hwX⟩
    rw [← hu]
    exact DFunLike.congr_fun hP.eq u
  have hST : ∀ x ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ S} x.1) → (x, P) ∈ T := by
    intro x hx P hP hrange
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (show toP x ∈ G.total from hx)
    refine ⟨⟨⟨mem_iUnion.2 ⟨β, hSU β hβ⟩, (hC x hx).trans_lt (lt_add_one C)⟩,
      fun i j ↦ or_iff_not_imp_left.2 fun hb w ↦ ?_⟩, hSB hx, ?_⟩
    · have hcut : SurjectsOntoTimesFrom (paramTangent (G.part β) (toP x)) i :=
        (hδ x.2).2 β (toP x).1 hβ i j (not_not.1 hb)
      rw [← G.paramTangent_total hβ, htanS x hx, ← hrange] at hcut
      obtain ⟨e, ⟨u, ⟨a, rfl⟩, rfl⟩, he⟩ := hcut fun j ↦ if h : i ≤ j then w ⟨j, h⟩ else 0
      exact ⟨a, funext fun j' ↦ (he j'.1 j'.2).trans (dif_pos j'.2)⟩
    · refine LinearIndependent.of_comp (inclLinear d N).toLinearMap ?_
      have h : (inclLinear d N).toLinearMap ∘ (fun i ↦ P (X' x i)) = X (toP x) :=
        funext fun i ↦ by
          show inclLinear d N (P (X' x i)) = _
          rw [(hfix x hx P hP hrange i).1, (hfix x hx P hP hrange i).2]
      rw [h]
      exact hXi _ hx
  -- the deformation in coordinates
  let Γ : Set ((Fin l → ℝ) → Fin l → ℝ) := {ψ | ∃ j ∈ F, ∃ γ : (Fin l → ℝ) → ExtSimplex l,
    ContDiff ℝ ∞ (fun v ↦ (γ v).1) ∧ (∀ v, (γ v).1 j = 0) ∧ ψ = ch ∘ γ}
  have hΓ : ∀ ψ ∈ Γ, ContDiff ℝ ∞ ψ ∧
      IsSmoothFamilyOn n ((fun x : E × (Fin l → ℝ) ↦ (x.1, ψ x.2)) ⁻¹' S) univ := by
    rintro _ ⟨j, hj, γ, hγ, hγj, rfl⟩
    refine ⟨contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ i.succ).comp hγ, ?_⟩
    convert hsm N (le_max_right _ _) j hj γ hγ hγj using 1
    ext x
    show paramIncl N (x.1, ch.symm (ch (γ x.2))) ∈ G.total ↔ paramIncl N (x.1, γ x.2) ∈ G.total
    rw [Homeomorph.symm_apply_apply]
  obtain ⟨Z, P, hZ⟩ := exists_familySmoothing hS hB hSB hcl (isClosed_faceUnion F) Γ hΓ
    (fun g W' hg ↦ isRelSmooth_faceUnion F fun j hj γ hγ hγj ↦
      hg _ ⟨j, hj, γ, hγ, hγj, rfl⟩) hT hST
  -- back in the ambient space
  let co : Canon.Bordism.Ambient d × (ExtSimplex l × I) → E × ((Fin l → ℝ) × I) :=
    fun p ↦ (projLinear d N p.1, (ch p.2.1, p.2.2))
  have hco : Continuous co := ((projLinear d N).continuous.comp continuous_fst).prodMk
    ((ch.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)
  let π : E × ((Fin l → ℝ) × I) → E × (Fin l → ℝ) := fun z ↦ (z.1, z.2.1)
  have hπ : Continuous π := continuous_fst.prodMk continuous_snd.fst
  let part : Fin m → Set (Canon.Bordism.Ambient d × (ExtSimplex l × I)) := fun β ↦
    {p | (∀ j, N ≤ j → p.1.1 j = 0) ∧ co p ∈ Z ∧ π (co p) ∈ U β}
  let grid : ParamGrid k (ExtSimplex l × I) := G.grid.pull ⟨Prod.fst, continuous_fst⟩
  have hbox : ∀ p, π (co p) ∈ B ↔ paramTime p ∈ grid.box := fun p ↦ by
    show (p.1.2, ch.symm (ch p.2.1)) ∈ G.grid.box ↔ _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hco_incl : ∀ x : E × (ExtSimplex l × I), co (paramIncl N x) = (x.1, (ch x.2.1, x.2.2)) :=
    fun x ↦ by
      rw [paramIncl_eq]
      exact Prod.ext (projLinear_inclLinear x.1) rfl
  have hincl : ∀ x : E × (ExtSimplex l × I), ∀ j, N ≤ j → (paramIncl N x).1.1 j = 0 :=
    fun x j hj ↦ dif_neg (not_lt.2 hj)
  have hUβ : ∀ z ∈ Z, ∃ β, π z ∈ U β := fun z hz ↦ mem_iUnion.1 (hZ.mem z hz).2.1.1.1
  have htan : ∀ β, ∀ p ∈ part β, paramTangent (part β) p =
      (LinearMap.range (P (co p)).toLinearMap).map (inclLinear d N).toLinearMap := by
    intro β p hp
    obtain ⟨x, rfl⟩ := exists_paramIncl hp.1
    have hz := hp.2.1
    have hzU := hp.2.2
    rw [hco_incl] at hz hzU
    rw [paramTangent_paramIncl (N := N) (fun y hy ↦ hy.1) x, hco_incl, hZ.range_eq _ hz]
    congr 2
    refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 ?_))
    have hev : ∀ᶠ e in 𝓝 x.1, (e, ch x.2.1) ∈ U β :=
      ((Continuous.prodMk_left (ch x.2.1)).tendsto x.1).eventually ((hU β).mem_nhds hzU)
    filter_upwards [hev] with e he
    show paramIncl N (e, x.2) ∈ part β ↔ _
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨hincl _, ?_, ?_⟩⟩
    · have h' := h.2.1
      rwa [hco_incl] at h'
    · rwa [hco_incl]
    · rwa [hco_incl]
  have hfam : ∀ β, IsParamFamilyIn n N grid (part β) := fun β ↦
    { mem_box := fun p hp ↦ (hbox p).1 (hZ.mem _ hp.2.1).1
      eq_zero := fun p hp ↦ hp.1
      isFibrewiseSubmanifold := by
        have h : IsFibrewiseSubmanifold n (Z ∩ π ⁻¹' U β) := .of_local fun z hz ↦
          ⟨Z, π ⁻¹' U β, hZ.isFibrewiseSubmanifold, hz.1, (hU β).preimage hπ, hz.2,
            fun w hw ↦ and_iff_left hw⟩
        convert h.preimage ((ch.continuous.comp continuous_fst).prodMk continuous_snd) using 1
        ext x
        show (_ ∧ co (paramIncl N x) ∈ Z ∧ π (co (paramIncl N x)) ∈ U β) ↔ _
        rw [hco_incl]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hincl x, h⟩⟩
      isClosed := fun p hp hpB ↦ by
        have hz : co p ∈ Z :=
          hZ.isClosed _ (map_mem_closure hco hp fun _ h ↦ h.2.1) ((hbox p).2 hpB)
        refine ⟨fun j hj ↦ closure_minimal (fun y hy ↦ hy.1 j hj) (isClosed_eq
          ((continuous_apply j).comp (continuous_fst.comp continuous_fst)) continuous_const) hp,
          hz, ?_⟩
        obtain ⟨γ, hγ⟩ := hUβ _ hz
        obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hp _ ((hU γ).preimage (hπ.comp hco)) hγ
        rcases eq_or_ne γ β with rfl | hne
        · exact hγ
        · exact absurd hy.2.2 (disjoint_left.1 (hUd hne) hyU)
      bounded := by
        refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
        refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max (C + 1) 0)).subset ?_
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        rw [mem_closedBall_zero_iff]
        by_cases hj : j < N
        · have h1 : ‖(projLinear d N p.1).1‖ < C + 1 := (hZ.mem _ hp.2.1).2.1.1.2
          exact ((norm_le_pi_norm (projLinear d N p.1).1 ⟨j, hj⟩).trans h1.le).trans
            (le_max_left _ _)
        · show ‖p.1.1 j‖ ≤ _
          rw [hp.1 j (not_lt.1 hj), norm_zero]
          exact le_max_right _ _
      submersive := fun p hp i j hj w ↦ by
        have hb : π (co p) ∈ Band i j := by
          have hd := (hδ (ch p.2.1)).1
          show p.1.2 i ∈ Icc (G.grid.lo i j (ch.symm (ch p.2.1)) - δ (ch p.2.1))
            (G.grid.hi i j (ch.symm (ch p.2.1)) + δ (ch p.2.1))
          rw [Homeomorph.symm_apply_apply]
          exact ⟨(sub_le_self _ hd.le).trans hj.1, hj.2.trans (le_add_of_nonneg_right hd.le)⟩
        obtain ⟨a, ha⟩ := ((hZ.mem _ hp.2.1).2.1.2 i j).resolve_left (not_not.2 hb)
          fun j' ↦ w j'.1
        rw [htan β p hp]
        exact ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, fun j' hj' ↦ congrFun ha ⟨j', hj'⟩⟩ }
  let W : ParamFamily n d m k (ExtSimplex l × I) :=
    ⟨grid, part, fun β ↦ ⟨N, hfam β⟩, fun β γ hne ↦
      disjoint_left.2 fun p hp hp' ↦ disjoint_left.1 (hUd hne) hp.2.2 hp'.2.2⟩
  let Y : Canon.Bordism.Ambient d × (ExtSimplex l × I) → Fin q → Canon.Bordism.Ambient d :=
    fun p i ↦ inclLinear d N (P (co p) (X' (π (co p)) i))
  have hco_eq : ∀ e s t, π (co (e, (s, t))) = (projLinear d N e, ch s) := fun _ _ _ ↦ rfl
  have hcuts : ∀ s t, (W.member (s, t)).Cuts (δ (ch s)) := by
    intro s t β e he i j hj w
    have hb : π (co (e, (s, t))) ∈ Band i j := by
      show e.2 i ∈ Icc (G.grid.lo i j (ch.symm (ch s)) - δ (ch s))
        (G.grid.hi i j (ch.symm (ch s)) + δ (ch s))
      rw [Homeomorph.symm_apply_apply]
      exact hj
    obtain ⟨a, ha⟩ := ((hZ.mem _ he.2.1).2.1.2 i j).resolve_left (not_not.2 hb) fun j' ↦ w j'.1
    have h : inclLinear d N (P (co (e, (s, t))) a) ∈ paramTangent (part β) (e, (s, t)) := by
      rw [htan β _ he]
      exact Submodule.mem_map_of_mem ⟨a, rfl⟩
    exact ⟨_, h, fun j' hj' ↦ congrFun ha ⟨j', hj'⟩⟩
  refine ⟨W, Y, ?_, fun p hp ↦ ?_, ?_, ⟨fun s i ↦ hr.1 s i, fun s₀ ↦ ⟨δ (ch s₀) / 2,
    half_pos (hδ _).1, ?_⟩⟩, fun s t hst ↦ ?_⟩
  · refine continuousOn_pi.2 fun i ↦ (inclLinear d N).continuous.comp_continuousOn ?_
    have hmem : MapsTo co W.total Z := fun p hp ↦ by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
      exact hβ.2.1
    exact (hZ.continuousOn_proj.comp hco.continuousOn hmem).clm_apply
      ((continuous_apply i).comp_continuousOn (hX'c.comp (hπ.comp hco).continuousOn
        fun p hp ↦ (hZ.mem _ (hmem hp)).1))
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    refine ⟨((hZ.mem _ hβ.2.1).2.2.2).map' (inclLinear d N).toLinearMap
      (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective projLinear_inclLinear)),
      fun i ↦ ?_⟩
    rw [W.paramTangent_total hβ, show W.part β = part β from rfl, htan β p hβ]
    exact Submodule.mem_map_of_mem ⟨_, rfl⟩
  · -- smooth at the end
    obtain ⟨p, hp⟩ : (W.pull (⟨fun s ↦ (s, 1), by fun_prop⟩ :
        C(ExtSimplex l, ExtSimplex l × I))).IsSmooth := by
      refine ParamFamily.isSmooth_of_isSmoothFamilyOn (N := N) _ (fun i j ↦ (hG i j).1)
        (fun i j ↦ (hG i j).2) (fun β p hp ↦ hp.1) ?_
      convert hZ.isSmoothFamilyOn_one using 1
      ext x
      simp only [mem_ofPred_eq, ParamFamily.total, mem_iUnion]
      show (∃ β, paramIncl N (x.1, (ch.symm x.2, (1 : I))) ∈ part β) ↔ _
      simp only [part, mem_ofPred_eq, hco_incl, Homeomorph.apply_symm_apply]
      refine ⟨fun ⟨β, h⟩ ↦ h.2.1, fun h ↦ ?_⟩
      obtain ⟨β, hβ⟩ := hUβ _ h
      exact ⟨β, hincl _, h, hβ⟩
    exact ⟨p, funext fun s ↦ congrArg (fun G' ↦ ParamFamily.member G' s) hp⟩
  · have hev : ∀ᶠ s in 𝓝 s₀, δ (ch s₀) / 2 < δ (ch s) :=
      (δ.continuous.comp ch.continuous).continuousAt.eventually_const_lt (half_lt_self (hδ _).1)
    filter_upwards [hev] with s hs
    exact (hcuts s 1).mono hs.le
  · have hkey : ∀ e', ((e', (ch s, t)) ∈ Z ↔ (e', ch s) ∈ S) ∧
        ((e', ch s) ∈ S → P (e', (ch s, t)) = P (e', (ch s, 0))) := by
      intro e'
      rcases hst with rfl | ⟨j, hj, hjs⟩
      · exact ⟨hZ.mem_zero_iff _ _, fun _ ↦ rfl⟩
      · have hH : ch s ∈ faceUnion F := ⟨j, hj, by rw [Homeomorph.symm_apply_apply]; exact hjs⟩
        exact ⟨hZ.mem_iff_of_mem _ hH _ _, hZ.proj_eq_of_mem _ hH _ _⟩
    refine ⟨?_, fun e he ↦ ?_⟩
    · refine FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ ?_)
      show (e, (s, t)) ∈ part β ↔ (e, s) ∈ G.part β
      constructor
      · rintro ⟨h0, hz, hU'⟩
        have hS' : (projLinear d N e, ch s) ∈ S := (hkey _).1.1 hz
        obtain ⟨γ, hγ⟩ := mem_iUnion.1 (show toP (projLinear d N e, ch s) ∈ G.total from hS')
        rcases eq_or_ne γ β with rfl | hne
        · exact htoP_of h0 ▸ hγ
        · exact absurd hU' (disjoint_left.1 (hUd hne) (hSU γ hγ))
      · intro he
        have h0 := (hN β).eq_zero _ he
        have hS' : toP (projLinear d N e, ch s) ∈ G.part β := by rwa [htoP_of h0]
        exact ⟨h0, (hkey _).1.2 (mem_iUnion.2 ⟨β, hS'⟩), hSU β hS'⟩
    · have h0 := hzero _ he
      have hS' : (projLinear d N e, ch s) ∈ S := by
        show toP _ ∈ G.total
        rwa [htoP_of h0]
      have hz0 : (projLinear d N e, (ch s, (0 : I))) ∈ Z := (hZ.mem_zero_iff _ _).2 hS'
      have hrange : LinearMap.range (P (projLinear d N e, (ch s, (0 : I)))).toLinearMap =
          Submodule.span ℝ (tangentConeAt ℝ {e' | (e', ch s) ∈ S} (projLinear d N e)) := by
        rw [hZ.range_eq _ hz0]
        congr 2
        exact Set.ext fun e' ↦ hZ.mem_zero_iff e' _
      funext i
      show inclLinear d N (P (co (e, (s, t))) (X' (π (co (e, (s, t)))) i)) = _
      rw [hco_eq, show P (co (e, (s, t))) = _ from (hkey _).2 hS']
      obtain ⟨h1, h2⟩ := hfix _ hS' _ (hZ.isIdempotentElem _ hz0) hrange i
      rw [h1, h2, htoP_of h0]

/-- Roomy tuples which are smooth on some faces can be smoothed. -/
theorem hasSmoothing (n d m : ℕ) (k : Fin d → ℕ) : HasSmoothing n d m k := by
  refine hasSmoothing_of_smoothIntervals fun F v hv hr hF hI ↦ ?_
  obtain ⟨G, rfl⟩ := hv
  obtain ⟨W, _, -, -, hp, hWr, hW⟩ := exists_tupleSmoothing (q := 0) G F hr hF hI
    (fun _ i ↦ i.elim0) continuousOn_const (fun _ _ ↦ linearIndependent_empty_type)
    fun _ _ i ↦ i.elim0
  exact ⟨W.member, ⟨W, rfl⟩, fun s ↦ (hW s 0 (Or.inl rfl)).1, hp, hWr,
    fun j hj s t hs ↦ (hW s t (Or.inr ⟨j, hj, hs⟩)).1⟩

end HigherBord
