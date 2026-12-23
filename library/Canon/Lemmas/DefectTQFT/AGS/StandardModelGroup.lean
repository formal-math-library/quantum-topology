import Canon.Lemmas.DefectTQFT.AGS.HandleTwists
import Canon.Lemmas.DefectTQFT.AGS.ModelLoops
import Canon.Lemmas.DefectTQFT.AGS.StandardModelEmbedding
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# The fundamental groups of the standard surface and of the standard surface less a point

In the standard closed surface of genus `g` less the centre of the disc left out by the surface of
the standard pattern the loops of the graph generate freely, and the word around the cilium is,
up to a path, the rim of the disc.  In the closed surface they generate, with this word as the
one relation.

## Main results

* `DefectTQFT.AGS.exists_standardModel_group`: the two statements.
* `DefectTQFT.AGS.exists_standardModel_rim`: the same with the disc of the model in the surface.
-/

open Set Function Metric Topology FactorizationHomology MulOpposite
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

open Surface.BandModel

variable {g : ℕ}

/-- The map of the fundamental groups on the class of a loop. -/
theorem map_concat_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y))
    {x : X} (l : Path x x) :
    FundamentalGroup.Concat.map φ rfl (FundamentalGroup.Concat.mk l) =
      FundamentalGroup.Concat.mk (l.map φ.continuous) := by
  apply MulOpposite.unop_injective
  show FundamentalGroup.mapOfEq φ rfl (FundamentalGroup.fromPath _) = _
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- The radial push of an embedded plane is continuous in the time and the point, off the
centre. -/
theorem continuousOn_discPush_centre {N : Type*} [TopologicalSpace N] [T2Space N]
    {D : EuclideanSpace ℝ (Fin 2) → N}
    (hD : IsOpenEmbedding D) :
    ContinuousOn (fun q : ℝ × N => Surface.discPush D q.1 q.2) {q | q.2 ≠ D 0} := by
  have hinj := hD.injective
  have hinv : ContinuousOn (Function.invFun D) (range D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (range D).domRestrict (Function.invFun D) =
        fun x => hD.isEmbedding.toHomeomorph.symm x := by
      funext x
      obtain ⟨v, hv⟩ := x.2
      have hx : x = hD.isEmbedding.toHomeomorph v := Subtype.ext hv.symm
      rw [hx, Homeomorph.symm_apply_apply]
      exact Function.leftInverse_invFun hinj v
    rw [h]
    exact hD.isEmbedding.toHomeomorph.symm.continuous
  refine continuousOn_of_locally_continuousOn fun q hq => ?_
  by_cases hq' : q.2 ∈ range D
  · refine ⟨univ ×ˢ range D, isOpen_univ.prod hD.isOpen_range, ⟨mem_univ _, hq'⟩, ?_⟩
    have h1 : ContinuousOn (fun q : ℝ × N => (q.1, Function.invFun D q.2))
        ({q | q.2 ≠ D 0} ∩ univ ×ˢ range D) :=
      continuousOn_fst.prodMk (hinv.comp continuousOn_snd fun q hq => hq.2.2)
    have h2 : ContinuousOn (fun q : ℝ × N => D (Surface.radialPush q.1 (Function.invFun D q.2)))
        ({q | q.2 ≠ D 0} ∩ univ ×ˢ range D) := by
      refine hD.continuous.comp_continuousOn (Surface.continuousOn_radialPush.comp h1 ?_)
      rintro ⟨s, x⟩ ⟨hx, -, v, rfl⟩
      change Function.invFun D (D v) ≠ 0
      rw [Function.leftInverse_invFun hinj v]
      exact fun h => hx (congrArg D h)
    refine h2.congr ?_
    rintro ⟨s, x⟩ ⟨-, -, hx⟩
    exact if_pos hx
  · refine ⟨univ ×ˢ (D '' closedBall 0 2)ᶜ, isOpen_univ.prod
      ((isCompact_closedBall 0 2).image hD.continuous).isClosed.isOpen_compl,
      ⟨mem_univ _, fun h => hq' (image_subset_range _ _ h)⟩, ?_⟩
    refine continuousOn_snd.congr ?_
    rintro ⟨s, x⟩ ⟨-, -, hx⟩
    exact Surface.discPush_of_notMem_image_ball hinj
      (fun h => hx (image_mono ball_subset_closedBall h)) s

/-- The complement of the open unit disc has the fundamental group of the complement of the
centre. -/
theorem bijective_map_compl_centre {Y S : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace S] {D : EuclideanSpace ℝ (Fin 2) → Y} (hD : IsOpenEmbedding D) (ι : C(S, Y))
    (hι : IsEmbedding ι)
    (hrange : range ι = (D '' ball 0 1)ᶜ) (ι' : C(S, ↥({D 0}ᶜ : Set Y)))
    (h' : ∀ s, (ι' s : Y) = ι s) (s : S) :
    Bijective (FundamentalGroup.Concat.map ι' (rfl : ι' s = ι' s)) := by
  have hD' : IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v) :=
    hD.comp (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).isOpenEmbedding
  have h0 : D ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2))) = D 0 := by rw [smul_zero]
  have hV : (fun v : EuclideanSpace ℝ (Fin 2) =>
      D ((1 / 2 : ℝ) • v)) '' ball 0 2 = D '' ball 0 1 := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [mem_ball_zero_iff.1 hv]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(2 : ℝ) • v, mem_ball_zero_iff.2 ?_, by simp [smul_smul]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      linarith [mem_ball_zero_iff.1 hv]
  have hoff : ∀ (t : ℝ), 0 ≤ t → ∀ x : Y, x ≠ D 0 →
      Surface.discPush (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) t x ≠ D 0 := by
    intro t ht x hx
    by_cases hx' : x ∈ range fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)
    · obtain ⟨v, rfl⟩ := hx'
      have hv : v ≠ 0 := fun h => hx (by simp [h])
      rw [Surface.discPush_apply hD'.injective, ← h0]
      intro h
      have h2 := Surface.norm_le_norm_radialPush ht hv
      rw [hD'.injective h, norm_zero] at h2
      linarith [norm_pos_iff.2 hv]
    · rwa [Surface.discPush_of_notMem hx']
  have hend : ∀ x : Y, x ≠ D 0 →
      Surface.discPush (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) 1 x ∈ range ι := by
    intro x hx
    rw [hrange, mem_compl_iff, ← hV]
    by_cases hx' : x ∈ range fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)
    · obtain ⟨v, rfl⟩ := hx'
      have hv : v ≠ 0 := fun h => hx (by simp [h])
      rw [Surface.discPush_apply hD'.injective]
      rintro ⟨w, hw, hwv⟩
      rw [hD'.injective hwv] at hw
      linarith [Surface.two_le_norm_radialPush_one hv, mem_ball_zero_iff.1 hw]
    · rw [Surface.discPush_of_notMem hx']
      exact fun h => hx' (image_subset_range _ _ h)
  have hfix : ∀ (t : ℝ) (u : S),
      Surface.discPush (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) t
          (ι u) = ι u := fun t u =>
    Surface.discPush_of_notMem_image_ball hD'.injective
      (by rw [hV]; exact hrange.subset ⟨u, rfl⟩) t
  have hcont : Continuous fun p : I × ↥({D 0}ᶜ : Set Y) =>
      Surface.discPush (fun v : EuclideanSpace ℝ (Fin 2) => D ((1 / 2 : ℝ) • v)) (p.1 : ℝ)
          (p.2 : Y) := by
    refine (continuousOn_discPush_centre hD').comp_continuous
      (f := fun p : I × ↥({D 0}ᶜ : Set Y) => ((p.1 : ℝ), (p.2 : Y))) (by fun_prop) fun p => ?_
    show (p.2 : Y) ≠ D ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)))
    rw [h0]
    exact p.2.2
  -- the retraction
  let e := hι.toHomeomorph
  let r : C(↥({D 0}ᶜ : Set Y), S) := ⟨fun u => e.symm ⟨_, hend u u.2⟩,
    e.symm.continuous.comp ((hcont.comp (f := fun u : ↥({D 0}ᶜ : Set Y) => ((1 : I), u))
      (by fun_prop)).subtype_mk _)⟩
  have hr : ∀ u, r (ι' u) = u := fun u => by
    refine e.injective ((e.apply_symm_apply _).trans (Subtype.ext ?_))
    show Surface.discPush _ ((1 : I) : ℝ) (ι' u : Y) = ι u
    rw [h', hfix]
  have hιr : ∀ u, ι (r u) = Surface.discPush (fun v : EuclideanSpace ℝ (Fin 2) =>
      D ((1 / 2 : ℝ) • v)) 1 (u : Y) :=
    fun u => congrArg Subtype.val (e.apply_symm_apply _)
  have key : ∀ l : Path (ι' s) (ι' s),
      l.Homotopic (((l.map r.continuous).cast (hr s).symm (hr s).symm).map ι'.continuous) := by
    intro l
    refine ⟨{
      toFun := fun p => ⟨_, hoff (p.1 : ℝ) p.1.2.1 (l p.2 : Y) (l p.2).2⟩
      continuous_toFun := (hcont.comp (f := fun p : I × I => (p.1, l p.2))
        (continuous_fst.prodMk (l.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun t => Subtype.ext (Surface.discPush_zero hD'.injective _)
      map_one_left := fun t => Subtype.ext ?_
      prop' := fun u t ht => Subtype.ext ?_ }⟩
    · show Surface.discPush _ ((1 : I) : ℝ) (l t : Y) = (ι' (r (l t)) : Y)
      rw [h', hιr]
      rfl
    · show Surface.discPush _ (u : ℝ) (l t : Y) = (l t : Y)
      rcases ht with rfl | rfl
      · rw [l.source, h', hfix]
      · rw [l.target, h', hfix]
  constructor
  · intro a b hab
    induction a using MulOpposite.rec' with | _ a =>
    induction b using MulOpposite.rec' with | _ b =>
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    have hab' : FundamentalGroup.Concat.map ι' rfl (FundamentalGroup.Concat.mk a) =
        FundamentalGroup.Concat.map ι' rfl (FundamentalGroup.Concat.mk b) := hab
    rw [map_concat_mk, map_concat_mk] at hab'
    have h2 := (Path.Homotopic.Quotient.eq.1 (MulOpposite.op_injective hab')).map r
    have hcast : ∀ c : Path s s, ((c.map ι'.continuous).map r.continuous).cast
        (hr s).symm (hr s).symm = c := fun c => Path.ext (funext fun t => hr (c t))
    have h3 := h2.pathCast (hr s).symm (hr s).symm
    rw [hcast, hcast] at h3
    exact congrArg MulOpposite.op (Path.Homotopic.Quotient.eq.2 h3)
  · intro a
    induction a using MulOpposite.rec' with | _ a =>
    induction a using Quotient.inductionOn with | _ a =>
    refine ⟨FundamentalGroup.Concat.mk ((a.map r.continuous).cast (hr s).symm (hr s).symm), ?_⟩
    rw [map_concat_mk]
    exact congrArg MulOpposite.op (Path.Homotopic.Quotient.eq.2 (key a).symm)

/-- The hom to the opposite free group that takes every generator to the opposite of its image
under a bijection of the generators is bijective. -/
theorem bijective_lift_op {α β : Type*} (eσ : α ≃ β) :
    Bijective (FreeGroup.lift fun i : α => op (FreeGroup.of (eσ i))) := by
  let inv₀ : FreeGroup α ≃* FreeGroup α := MonoidHom.toMulEquiv
    (FreeGroup.lift fun i => (FreeGroup.of i)⁻¹) (FreeGroup.lift fun i => (FreeGroup.of i)⁻¹)
    (by ext i; simp) (by ext i; simp)
  have h : (FreeGroup.lift fun i : α => op (FreeGroup.of (eσ i))) =
      (((inv₀.trans (FreeGroup.freeGroupCongr eσ)).trans (MulEquiv.inv' (FreeGroup β))) :
        FreeGroup α ≃* (FreeGroup β)ᵐᵒᵖ).toMonoidHom := by
    ext i
    simp [inv₀]
  rw [h]
  exact MulEquiv.bijective _

/-- The loops of the handles, as one set. -/
theorem isCompact_handleLoops (g : ℕ) :
    IsCompact (⋃ i, range (handleLoop (standardPattern g) i)) :=
  isCompact_iUnion fun _ => isCompact_range (handleLoop _ _).continuous

/-- The groups of the closed model, with the disc with crossed bands in it: the path from the
vertex to the rim runs in the disc. -/
theorem exists_standardModel_rim (hg : 0 < g) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → Surface.standard g) (H : C(↥(carrier g), Surface.standard g))
      (J : C(GluingPattern.Carrier.{0} (standardPattern g), Surface.standard g))
      (J' : C(GluingPattern.Carrier.{0} (standardPattern g),
        ↥({D 0}ᶜ : Set (Surface.standard g)))),
      IsOpenEmbedding D ∧ IsEmbedding H ∧ range H = (D '' ball 0 1)ᶜ ∧
      (∀ (i : ℕ) (hi : i < (chain g).length) (s : I) (hs : (chain g)[i] s ∈ carrier g),
        H ⟨(chain g)[i] s, hs⟩ = D (Surface.circlePlane
          (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / (chain g).length)))) ∧
      IsOpenEmbedding J ∧ range J = (D '' closedBall 0 1)ᶜ ∧
      (∀ m (h : modelMap g m ∈ carrier g), J m = H ⟨modelMap g m, h⟩) ∧
      (∀ i t, J (handleLoop (standardPattern g) i t) ∉ D '' closedBall 0 3) ∧
      (∀ m, (J' m : Surface.standard g) = J m) ∧
      Bijective ((FundamentalGroup.Concat.map J' rfl).comp (graphClassHom (standardPattern g))) ∧
      (∃ (x : ↥({D 0}ᶜ : Set (Surface.standard g)))
        (w : Path (J' (basePoint (standardPattern g))) x) (ℓ : Path x x),
        (∃ a : C(I, closedBall (0 : ℂ) 1),
          ∀ t, (w t : Surface.standard g) = H ⟨disc (a t), Or.inl ⟨a t, rfl⟩⟩) ∧
        (∀ t : I, (ℓ t : Surface.standard g) =
          D !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) ∧
        FundamentalGroup.Concat.map J' rfl (graphClassHom (standardPattern g) (boundaryWord g)) =
          FundamentalGroup.Concat.mk ((w.trans ℓ).trans w.symm)) ∧
      Surjective ((FundamentalGroup.Concat.map J rfl).comp (graphClassHom (standardPattern g))) ∧
      ((FundamentalGroup.Concat.map J rfl).comp (graphClassHom (standardPattern g))).ker =
        Subgroup.normalClosure {boundaryWord g} := by
  classical
  obtain ⟨D, H, J, hD, hHe, hHr, hH, hJ, hJr, hJH, hK⟩ :=
    exists_standardModel hg (isCompact_handleLoops g)
  have hM := isMarked_carrier hg
  let mc := modelMapCarrier hg
  obtain rfl : J = H.comp (modelMapCarrier hg) :=
    ContinuousMap.ext fun m => hJH m (mc m).2
  have hne : ∀ m, H.comp mc m ∈ ({D 0}ᶜ : Set (Surface.standard g)) := fun m h =>
    (hJr.subset ⟨m, rfl⟩ : H.comp mc m ∈ _) ⟨0, mem_closedBall_self zero_le_one, h.symm⟩
  have hHne : ∀ a, H a ∈ ({D 0}ᶜ : Set (Surface.standard g)) := fun a h =>
    (hHr.subset ⟨a, rfl⟩ : H a ∈ _) ⟨0, mem_ball_self one_pos, h.symm⟩
  let J' : C(GluingPattern.Carrier.{0} (standardPattern g), ↥({D 0}ᶜ : Set (Surface.standard g))) :=
    ⟨fun m => ⟨H.comp mc m, hne m⟩, (H.comp mc).continuous.subtype_mk _⟩
  let H' : C(↥(carrier g), ↥({D 0}ᶜ : Set (Surface.standard g))) :=
    ⟨fun a => ⟨H a, hHne a⟩, H.continuous.subtype_mk _⟩
  -- the group of the model
  let P := standardPattern g
  let v := basePoint P
  have hv : (mc v : ℂ × ℝ) ∈ range disc := by
    refine ⟨⟨BandCoordinates.discPoint g v.down.1.1, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · exact (BandCoordinates.norm_discPoint_lt hg (by
        show baseVec 1 ∈ Ioo (0 : ℝ) 1
        norm_num [baseVec])).le
    · exact (modelMap_of_nonneg (show (0 : ℝ) ≤ baseVec 1 by norm_num [baseVec])).symm
  have hq : ∀ x, Injective (band g x) := by
    rintro (j | j)
    · exact injective_bandV g _
    · exact injective_bandH g _
  have hdisj : ∀ x x', x ≠ x' → Disjoint (range (band g x)) (range (band g x')) := by
    rintro (j | j) (j' | j') h
    · exact disjoint_range_bandV g fun e => h (by rw [Fin.rev_inj.1 e])
    · exact (disjoint_range_bandH_bandV g _ _).symm
    · exact disjoint_range_bandH_bandV g _ _
    · exact disjoint_range_bandH g fun e => h (by rw [Fin.rev_inj.1 e])
  have hqC : ∀ x, range (band g x) ∩ range disc = band g x '' {p | p.2 = 0 ∨ p.2 = 1} := by
    rintro (j | j)
    · exact range_bandV_inter_range_disc g _
    · exact range_bandH_inter_range_disc g _
  obtain ⟨ψ, Ψ, hmul, hhom, hΨC, hΨq, hψ⟩ :=
    FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands (isCompact_range disc.continuous)
      isSimplyConnected_range_disc (band g) hq hdisj hqC hv
  let E : FundamentalGroup.Concat ↥(carrier g) (mc v) ≃* (FreeGroup (Fin g ⊕ Fin g))ᵐᵒᵖ :=
    MulEquiv.op ψ
  have hE : ∀ l : Path (mc v) (mc v), E (FundamentalGroup.Concat.mk l) = Ψ _ _ l := fun l => by
    show op (ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) = _
    exact (congrArg op (hψ l)).trans (op_unop _)
  let φC := (FundamentalGroup.Concat.map mc rfl).comp (graphClassHom P)
  have hφ : E.toMonoidHom.comp φC =
      FreeGroup.lift fun i => op (FreeGroup.of (modelIndex g i)) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    show E (FundamentalGroup.Concat.map mc rfl (graphClassHom P (FreeGroup.of i))) = _
    rw [graphClassHom, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, map_concat_mk, hE]
    exact value_handleLoop hg Ψ hmul hhom hΨC hΨq i
  have hφbij : Bijective φC := by
    have h1 : Bijective (E ∘ φC) := by
      have := bijective_lift_op (modelIndex g)
      rw [← hφ] at this
      exact this
    exact (E.bijective.of_comp_iff' φC).1 h1
  -- the rim
  have hmem : ∀ z : Circle, D (Surface.circlePlane z) ∈ range H := by
    intro z
    rw [hHr]
    rintro ⟨u, hu, huz⟩
    rw [hD.injective huz, mem_ball_zero_iff, Surface.norm_circlePlane] at hu
    exact lt_irrefl _ hu
  let c : C(Circle, ↥(carrier g)) :=
    ⟨fun z => hHe.toHomeomorph.symm ⟨D (Surface.circlePlane z), hmem z⟩,
      hHe.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk
        (hD.continuous.comp Surface.continuous_circlePlane) _)⟩
  have hc : ∀ z, H (c z) = D (Surface.circlePlane z) := fun z =>
    congrArg Subtype.val (hHe.toHomeomorph.apply_symm_apply ⟨_, hmem z⟩)
  let lp : Path (c 1) (c 1) := FundamentalGroup.circleLoop c
  have hlen : chain g ≠ [] := by
    intro h
    have := hM.isClosedChain.two_le
    rw [h] at this
    simp at this
  have hchain : ∀ (i : ℕ) (hi : i < (chain g).length) (s t : I),
      (t : ℝ) = (i + s) / (chain g).length → ((lp t : ↥(carrier g)) : ℂ × ℝ) = (chain g)[i] s := by
    intro i hi s t ht
    have hs : (chain g)[i] s ∈ carrier g := hM.subset _ (List.getElem_mem hi) ⟨s, rfl⟩
    have he : c (Circle.exp (2 * Real.pi * t)) = ⟨(chain g)[i] s, hs⟩ := hHe.injective <| by
      rw [hc, hH i hi s hs, ht, mul_div_assoc]
    exact congrArg Subtype.val he
  have hbase : (c 1 : ℂ × ℝ) ∈ range disc := by
    have h0 : 0 < (chain g).length := List.length_pos_iff.2 hlen
    have h1 := hchain 0 h0 0 0 (by simp)
    have h2 : (lp 0 : ↥(carrier g)) = c 1 := lp.source
    rw [h2] at h1
    rw [h1]
    exact chain_apply_zero_mem _ (List.getElem_mem h0)
  let w : Path (mc v) (c 1) :=
    { toFun := fun t => ⟨Path.segment (mc v : ℂ × ℝ) (c 1) t, Or.inl
        (convex_range_disc.segment_subset hv hbase
          (Path.range_segment (mc v : ℂ × ℝ) (c 1) ▸ ⟨t, rfl⟩))⟩
      continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
      source' := Subtype.ext (Path.segment (mc v : ℂ × ℝ) (c 1)).source
      target' := Subtype.ext (Path.segment (mc v : ℂ × ℝ) (c 1)).target }
  have hw : Ψ _ _ w = 1 := hΨC _ fun t =>
    convex_range_disc.segment_subset hv hbase (Path.range_segment (mc v : ℂ × ℝ) (c 1) ▸ ⟨t, rfl⟩)
  have hwd : ∀ t, ‖(w t : ℂ × ℝ).1‖ ≤ 1 ∧ (w t : ℂ × ℝ).2 = 0 := fun t => by
    obtain ⟨z, hz⟩ := convex_range_disc.segment_subset hv hbase
      (Path.range_segment (mc v : ℂ × ℝ) (c 1) ▸ ⟨t, rfl⟩ :
        (w t : ℂ × ℝ) ∈ segment ℝ (mc v : ℂ × ℝ) (c 1))
    rw [← hz]
    exact ⟨mem_closedBall_zero_iff.1 z.2, rfl⟩
  have hsymm : ∀ {a b : ↥(carrier g)} (p : Path a b), Ψ _ _ p.symm = (Ψ _ _ p)⁻¹ :=
    fun p => VanKampen.map_symm_of_mul hmul hhom p
  let val : C(I, ℂ × ℝ) → (FreeGroup (Fin g ⊕ Fin g))ᵐᵒᵖ := fun a =>
    if h : range a ⊆ carrier g then Ψ _ _ (Surface.arcPath a h) else 1
  have hval : ∀ a ∈ chain g, ∀ {x x' : ↥(carrier g)} (p : Path x x'),
      (∀ t, (p t : ℂ × ℝ) = a t) → Ψ _ _ p = val a := by
    intro a ha x x' p hp
    have h : range a ⊆ carrier g := hM.subset a ha
    simp only [val, dif_pos h]
    exact VanKampen.congr_of_forall_eq Ψ p (Surface.arcPath a h) fun t => Subtype.ext (hp t)
  have hlp := Surface.map_loop_eq_prod_of_chain Ψ hmul hhom (chain g) hlen val hval lp hchain
  have hword : ((chain g).map val).prod =
      FreeGroup.lift (fun i => op (FreeGroup.of (modelIndex g i))) (boundaryWord g) := by
    have hsides : ∀ (i : Fin (2 * g)),
        val ((BandCoordinates.bandOf i).comp Surface.squareRight) =
            op (FreeGroup.of (modelIndex g i)) ∧
          val ((BandCoordinates.bandOf i).comp Surface.squareLeft) =
            (op (FreeGroup.of (modelIndex g i)))⁻¹ := by
      intro i
      have hR : range ((BandCoordinates.bandOf i).comp Surface.squareRight) ⊆ carrier g := by
        rintro _ ⟨t, rfl⟩
        exact range_bandOf_subset i ⟨_, rfl⟩
      have hL : range ((BandCoordinates.bandOf i).comp Surface.squareLeft) ⊆ carrier g := by
        rintro _ ⟨t, rfl⟩
        exact range_bandOf_subset i ⟨_, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [val, dif_pos hR]
        exact hΨq (modelIndex g i) 1 _ fun t => by rw [band_modelIndex]; rfl
      · simp only [val, dif_pos hL]
        have h2 := hΨq (modelIndex g i) 0 (Surface.arcPath _ hL).symm fun t => by
          rw [band_modelIndex]
          show BandCoordinates.bandOf i (0, unitInterval.symm (unitInterval.symm t)) = _
          rw [unitInterval.symm_symm]
        exact inv_eq_iff_eq_inv.1 ((hsymm _).symm.trans h2)
    have harc : ∀ (k : Fin g) (l : ℕ), val (arc g k l) = 1 := fun k l => by
      have h : range (arc g k l) ⊆ carrier g := (range_arc_subset k l).trans subset_union_left
      simp only [val, dif_pos h]
      exact hΨC _ fun t => range_arc_subset k l ⟨t, rfl⟩
    rw [boundaryWord_eq_prod, map_list_prod, List.map_ofFn, List.ofFn_eq_map, chain,
      List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    have hA : bandH g k = BandCoordinates.bandOf (indexA k) := by
      rw [BandCoordinates.bandOf, if_pos (Nat.mul_mod_right _ _)]
      congr 1
      exact Fin.ext (by simp)
    have hB : bandV g k = BandCoordinates.bandOf (indexB k) := by
      rw [BandCoordinates.bandOf, if_neg (by show ¬(2 * (k : ℕ) + 1) % 2 = 0; omega)]
      congr 1
      exact Fin.ext (by show (k : ℕ) = (2 * (k : ℕ) + 1) / 2; omega)
    simp only [Function.comp_apply, Surface.BandModel.handleChain, List.map_cons, List.map_nil,
        List.prod_cons,
      List.prod_nil, hA, hB, (hsides _).1, (hsides _).2, harc, _root_.map_mul, _root_.map_inv,
      FreeGroup.lift_apply_of, mul_one, one_mul, mul_assoc]
  have hR : φC (boundaryWord g) = FundamentalGroup.Concat.mk ((w.trans lp).trans w.symm) := by
    refine E.injective ?_
    have hmul' : ∀ {a b c : ↥(carrier g)} (p : Path a b) (r : Path b c),
        Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r := fun p r => hmul p r
    rw [hE, hmul', hmul', hsymm, hw, hlp, hword, ← hφ]
    simp
  -- the two spaces
  have hsplit' : (FundamentalGroup.Concat.map J' rfl).comp (graphClassHom P) =
      (FundamentalGroup.Concat.map H' rfl).comp φC := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    show FundamentalGroup.Concat.map J' rfl (graphClassHom P (FreeGroup.of i)) =
      FundamentalGroup.Concat.map H' rfl
        (FundamentalGroup.Concat.map mc rfl (graphClassHom P (FreeGroup.of i)))
    rw [graphClassHom, FreeGroup.lift_apply_of, map_concat_mk, map_concat_mk, map_concat_mk]
    rfl
  have hsplit : (FundamentalGroup.Concat.map (H.comp mc) rfl).comp (graphClassHom P) =
      (FundamentalGroup.Concat.map H rfl).comp φC := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    show FundamentalGroup.Concat.map (H.comp mc) rfl (graphClassHom P (FreeGroup.of i)) =
      FundamentalGroup.Concat.map H rfl
        (FundamentalGroup.Concat.map mc rfl (graphClassHom P (FreeGroup.of i)))
    rw [graphClassHom, FreeGroup.lift_apply_of, map_concat_mk, map_concat_mk, map_concat_mk]
    rfl
  -- filling the disc
  have : PathConnectedSpace ↥(carrier g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_carrier g)
  obtain ⟨hkill, hfill⟩ :=
    Surface.existsUnique_monoidHom_of_compl_disc D hD H hHe hHr c hc lp fun _ => rfl
  let W := FundamentalGroup.fundamentalGroupMulEquivOfPath w.symm
  have hW : W (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((w.trans lp).trans w.symm)) := by
    show (Path.Homotopic.Quotient.mk w.symm).symm.trans
      ((Path.Homotopic.Quotient.mk lp).trans (.mk w.symm)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  have hWH : ∀ x, FundamentalGroup.map H (mc v) (W x) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (w.symm.map H.continuous)
        (FundamentalGroup.map H (c 1) x) :=
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath H w.symm
  have hmap : ∀ y : FundamentalGroup.Concat ↥(carrier g) (mc v),
      FundamentalGroup.Concat.map H (rfl : H (mc v) = H (mc v)) y =
        op (FundamentalGroup.map H (mc v) y.unop) := fun y => by
    induction y using MulOpposite.rec' with | _ y =>
    induction y using Quotient.inductionOn with | _ y =>
    exact map_concat_mk H y
  -- the loops generate
  have hsurj : Surjective ((FundamentalGroup.Concat.map H rfl).comp φC) := by
    rw [MonoidHom.coe_comp]
    refine Surjective.comp (fun z => ?_) hφbij.2
    obtain ⟨e₀, he₀⟩ := Surface.exists_mulEquiv_presentedGroup_of_existsUnique (W.trans ψ)
      (FundamentalGroup.map H (c 1)) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp))
      hkill (fun f hf => (hfill f hf).exists) (fun Ψ₁ Ψ₂ h =>
        (hfill (Ψ₂.comp (FundamentalGroup.map H (c 1)))
          (by rw [MonoidHom.comp_apply, hkill]; exact map_one Ψ₂)).unique h rfl)
    obtain ⟨y, hy⟩ :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (w.symm.map H.continuous)).surjective z.unop
    obtain ⟨u, hu⟩ := PresentedGroup.mk_surjective _ (e₀ y)
    obtain ⟨x, rfl⟩ := (W.trans ψ).surjective u
    rw [← he₀ x] at hu
    refine ⟨op (W x), ?_⟩
    rw [hmap, MulOpposite.unop_op, hWH, e₀.injective hu, hy, MulOpposite.op_unop]
  -- and the word around the cilium gives all relations
  have hker : ((FundamentalGroup.Concat.map H rfl).comp φC).ker =
      Subgroup.normalClosure {boundaryWord g} := by
    refine le_antisymm (fun x hx => ?_) (Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 ?_))
    · let N := Subgroup.normalClosure ({boundaryWord g} : Set (FreeGroup (Fin (2 * g))))
      let Θ := MulEquiv.ofBijective φC hφbij
      let f : FundamentalGroup ↥(carrier g) (c 1) →* (FreeGroup (Fin (2 * g)) ⧸ N)ᵐᵒᵖ :=
        MonoidHom.mk' (fun y => op (QuotientGroup.mk' N (Θ.symm (op (W y))))) fun y z => by
          rw [_root_.map_mul W, op_mul, _root_.map_mul Θ.symm, _root_.map_mul, op_mul]
      have hf : f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk lp)) = 1 := by
        show op (QuotientGroup.mk' N (Θ.symm (op (W _)))) = 1
        rw [hW, show op _ = φC (boundaryWord g) from hR.symm,
          show Θ.symm (φC (boundaryWord g)) = boundaryWord g from Θ.symm_apply_apply _,
          show QuotientGroup.mk' N (boundaryWord g) = 1 from
            (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl), op_one]
      obtain ⟨Φ, hΦ, -⟩ := hfill f hf
      obtain ⟨y, hy⟩ := W.surjective (φC x).unop
      have h1 : FundamentalGroup.map H (c 1) y = 1 := by
        refine (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (w.symm.map H.continuous)).injective ?_
        rw [← hWH, hy, _root_.map_one]
        have h2 : FundamentalGroup.Concat.map H rfl (φC x) = 1 := hx
        rw [hmap] at h2
        exact MulOpposite.op_injective h2
      have h3 : f y = 1 := by rw [← hΦ, MonoidHom.comp_apply, h1, _root_.map_one]
      have h4 : op (QuotientGroup.mk' N (Θ.symm (φC x))) = 1 := by
        rw [← h3]
        show _ = op (QuotientGroup.mk' N (Θ.symm (op (W y))))
        rw [hy, MulOpposite.op_unop]
      rw [show Θ.symm (φC x) = x from Θ.symm_apply_apply x] at h4
      exact (QuotientGroup.eq_one_iff x).1 (MulOpposite.op_injective h4)
    · show FundamentalGroup.Concat.map H rfl (φC (boundaryWord g)) = 1
      rw [hR, hmap]
      show op (FundamentalGroup.map H (mc v)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((w.trans lp).trans w.symm)))) = 1
      rw [← hW, hWH, hkill, _root_.map_one, op_one]
  refine ⟨D, H, H.comp mc, J', hD, hHe, hHr, hH, hJ, hJr, fun m h => rfl,
    fun i t => hK _ (mem_iUnion.2 ⟨i, ⟨t, rfl⟩⟩), fun m => rfl,
    ?_, ⟨H' (c 1), w.map H'.continuous, lp.map H'.continuous,
      ⟨⟨fun t => ⟨(w t : ℂ × ℝ).1, mem_closedBall_zero_iff.2 (hwd t).1⟩, by fun_prop⟩,
        fun t => congrArg H (Subtype.ext (Prod.ext rfl (hwd t).2))⟩,
      fun t => ?_, ?_⟩, ?_, ?_⟩
  · rw [hsplit']
    exact (bijective_map_compl_centre hD H hHe hHr H' (fun a => rfl) (mc v)).comp hφbij
  · show H (lp t) = _
    exact (hc _).trans (congrArg D (by
      ext k
      fin_cases k <;>
        simp [Surface.circlePlane, Circle.coe_exp, Complex.exp_re, Complex.exp_im]))
  · show (FundamentalGroup.Concat.map J' rfl).comp (graphClassHom P) (boundaryWord g) = _
    rw [hsplit', MonoidHom.comp_apply, hR, map_concat_mk]
    refine congrArg MulOpposite.op (congrArg
      (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun t => ?_)))
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  · rw [hsplit]
    exact hsurj
  · rw [hsplit]
    exact hker

/-- **The groups of the closed model.** -/
theorem exists_standardModel_group (hg : 0 < g) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → Surface.standard g)
      (J : C(GluingPattern.Carrier.{0} (standardPattern g), Surface.standard g))
      (J' : C(GluingPattern.Carrier.{0} (standardPattern g),
        ↥({D 0}ᶜ : Set (Surface.standard g)))),
      IsOpenEmbedding D ∧ IsOpenEmbedding J ∧ range J = (D '' closedBall 0 1)ᶜ ∧
      (∀ i t, J (handleLoop (standardPattern g) i t) ∉ D '' closedBall 0 3) ∧
      (∀ m, (J' m : Surface.standard g) = J m) ∧
      Bijective ((FundamentalGroup.Concat.map J' rfl).comp (graphClassHom (standardPattern g))) ∧
      (∃ (x : ↥({D 0}ᶜ : Set (Surface.standard g)))
        (w : Path (J' (basePoint (standardPattern g))) x) (ℓ : Path x x),
        (∀ t : I, (ℓ t : Surface.standard g) =
          D !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) ∧
        FundamentalGroup.Concat.map J' rfl (graphClassHom (standardPattern g) (boundaryWord g)) =
          FundamentalGroup.Concat.mk ((w.trans ℓ).trans w.symm)) ∧
      Surjective ((FundamentalGroup.Concat.map J rfl).comp (graphClassHom (standardPattern g))) ∧
      ((FundamentalGroup.Concat.map J rfl).comp (graphClassHom (standardPattern g))).ker =
        Subgroup.normalClosure {boundaryWord g} := by
  obtain ⟨D, -, J, J', hD, -, -, -, hJ, hJr, -, hfar, hJ', hbij, ⟨x, w, ℓ, -, hℓ, hR⟩, hsurj,
    hker⟩ := exists_standardModel_rim hg
  exact ⟨D, J, J', hD, hJ, hJr, hfar, hJ', hbij, ⟨x, w, ℓ, hℓ, hR⟩, hsurj, hker⟩

end DefectTQFT.AGS
