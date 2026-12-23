import Canon.CobordismSingularities.Proofs.Excision.CommonFaces
import Canon.CobordismSingularities.Structured.Proofs.Extend.Approx
import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Comap
import Canon.Lemmas.Bordism.Higher.IntervalNotKan

/-!
# Approximations given on the faces

Approximations of the inverse of a wall on the faces of an extended simplex that give the same
values where faces meet combine, near each point of the union of the faces, by affine combinations
along retractions into the faces, and these blend to one family equal to all of them on the faces.

## Main definitions

* `CobordismSingularities.Extend.facePull a b`: a point read on the face opposite to the vertex
  `a`.
* `CobordismSingularities.Extend.faceSet a`: the points over that face.

## Main results

* `CobordismSingularities.Extend.exists_face_source`: the sources over a face.
* `CobordismSingularities.Extend.exists_faceFamily`: the family.
-/

open Bundle Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

open Excision (exists_faceCombination)

variable {n k m l : ℕ} {K : Fin n → ℕ} {N : ℕ}

/-- The coordinates of a point of an extended simplex pushed to a face. -/
theorem map_succAbove_apply (a : Fin (l + 2)) (x : ExtSimplex l) :
    (ExtSimplex.map a.succAbove x).1 a = 0 ∧
      ∀ c, (ExtSimplex.map a.succAbove x).1 (a.succAbove c) = x.1 c := by
  refine ⟨?_, fun c => ?_⟩ <;>
    simp only [ExtSimplex.map, ExtSimplex.pushforward, ContinuousLinearMap.pi_apply, sum_apply,
      ContinuousLinearMap.proj_apply]
  · exact Finset.sum_eq_zero fun c hc => absurd (Finset.mem_filter.1 hc).2 (Fin.succAbove_ne a c)
  · rw [Finset.sum_eq_single_of_mem c (by simp)]
    intro c' hc' hne
    exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hc').2) hne

/-- The points over the face opposite to the vertex `a`. -/
def faceSet (a : Fin (l + 2)) : Set (Ambient N n (l + 1)) := {b | (boxParam b).2.1 a = 0}

/-- A point read on the face opposite to the vertex `a`. -/
def facePull (a : Fin (l + 2)) (b : Ambient N n (l + 1)) : Ambient N n l :=
  (b.1, b.2.1, fun c => (boxParam b).2.1 (a.succAbove c))

/-- Reading on a face is smooth. -/
theorem contDiff_facePull (a : Fin (l + 2)) :
    ContDiff ℝ ∞ (facePull a : Ambient N n (l + 1) → Ambient N n l) :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_pi.2 fun _ =>
    (contDiff_apply ℝ ℝ _).comp (ExtSimplex.contDiff_chart_symm.comp (contDiff_pi.2 fun _ =>
      (contDiff_apply ℝ ℝ _).comp (contDiff_snd.comp contDiff_snd)))))

/-- The faces are closed. -/
theorem isClosed_faceSet (a : Fin (l + 2)) : IsClosed (faceSet a : Set (Ambient N n (l + 1))) :=
  isClosed_eq ((continuous_apply a).comp (continuous_subtype_val.comp
    (continuous_snd.comp continuous_boxParam))) continuous_const

variable {X : SingularityShape n k} {p : X.toStructured.Tuple m K (l + 1)} {i : Fin k} {W : ℝ}
  {β : Fin m}

/-- **A source over a face comes from one of the face**, with the same point of the families. -/
theorem exists_face_source {a : Fin (l + 2)} {j : Fin ((i : ℕ) + 1)}
    {s : TotalInf n (l + 1) × (ℕ → ℝ)}
    (ha : (memberPoint p i W β N j s).2 ∈ faceSet a) :
    ∃ t : TotalInf n l, TotalInf.map a.succAbove t = s.1 ∧
      restrictPoint N (squashPoint k i W t) = facePull a (memberPoint p i W β N j s).2 ∧
      ∀ w, ((s.1, 0), (s.2, w)) ∈ wallSource p i j β →
        ((t, 0), (s.2, w)) ∈ wallSource (p.spatial a.succAbove) i j β ∧
          wallFun (p.spatial a.succAbove) i j β ((t, 0), (s.2, w)) =
            wallFun p i j β ((s.1, 0), (s.2, w)) := by
  have hb : boxParam (memberPoint p i W β N j s).2 = s.1.2 := boxParam_restrictPoint _
  obtain ⟨x, hmap⟩ := ExtSimplex.exists_map_succAbove a s.1.2.2 (by rw [← hb]; exact ha)
  have hx : ∀ c, x.1 c = s.1.2.2.1 (a.succAbove c) := fun c => by
    rw [← (map_succAbove_apply a x).2 c, hmap]
  refine ⟨(s.1.1, s.1.2.1, x), Prod.ext rfl (Prod.ext rfl hmap),
    Prod.ext rfl (Prod.ext rfl (funext fun c => ?_)), fun w hw => ?_⟩
  · show x.1 c = (boxParam _).2.1 _
    rw [hb, hx]
    rfl
  · have he : mapSource a.succAbove ((((s.1.1, s.1.2.1, x) : TotalInf n l), 0), (s.2, w)) =
        ((s.1, 0), (s.2, w)) := by
      show (((s.1.1, s.1.2.1, ExtSimplex.map a.succAbove x), _), _) = _
      rw [hmap]
    have hq := (mem_wallSource_spatial p a.succAbove).2 (he.symm ▸ hw)
    exact ⟨hq, (wallFun_spatial p a.succAbove hq).trans (congrArg _ he)⟩

variable {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {Gs : Fin (l + 2) → Fin ((i : ℕ) + 1) → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {Os : Fin (l + 2) → Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l)}
  {Fs : Fin (l + 2) → Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ}

/-- The points of a family over a face are where its approximation is given. -/
theorem mem_of_member_face
    (hs : ∀ a, IsWallApproxOn X i R W (p.spatial a.succAbove) β (Gs a) N (Os a) (Fs a))
    {a : Fin (l + 2)} {j : Fin ((i : ℕ) + 1)} {z : (Fin N → ℝ) × Ambient N n (l + 1)}
    (hz : z ∈ memberSet p i W β N j) (ha : z.2 ∈ faceSet a) :
    (z.1, facePull a z.2) ∈ Os a j := by
  obtain ⟨s, hs', rfl⟩ := hz
  obtain ⟨t, -, ht, hsrc⟩ := exists_face_source ha
  obtain ⟨hq, hval⟩ := hsrc 0 hs'
  obtain ⟨y, -, x, -, h1, -, -, h4, hO, -⟩ := (hs a).source j _ hq
  rw [hval] at h1
  have hy : y = (memberPoint p i W β N j s).1 := funext fun c => by
    have := congrFun h1 c
    simpa [extendZero, memberPoint, restrictSeq] using this
  have hx : x.toAmbient = restrictPoint N (squashPoint k i W t) := by
    rw [show squashPoint k i W t = x.toInf from h4]
    exact Prod.ext (funext fun c => by simp [restrictPoint, restrictSeq, Total.toInf,
      Total.toAmbient, extendZero]) rfl
  rwa [hy, hx, ht] at hO

/-- **The family given by approximations on the faces.** -/
theorem exists_faceFamily (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n)
    (hs : ∀ a, IsWallApproxOn X i R W (p.spatial a.succAbove) β (Gs a) N (Os a) (Fs a))
    (hcompat : ∀ a b (x x' : TotalInf n l),
      TotalInf.map a.succAbove x = TotalInf.map b.succAbove x' →
        ∀ j v, Gs a j v x = Gs b j v x') :
    ∃ (O : Set (Ambient N n (l + 1)))
      (Z : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n (l + 1)))
      (e : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n (l + 1) → Fin N → ℝ),
      IsOpen O ∧ squashBox p N ∩ (⋃ a, faceSet a) ⊆ O ∧
      (linkBandCoords N i.isLt).IsBandFamily (fun _ _ => 1) (W / 2) Z e ∧
      (∀ j, ∀ q ∈ memberSet p i W β N j, q.2 ∈ O → q ∈ Z j) ∧
      ∀ a j, ∀ z ∈ Z j, z.2 ∈ faceSet a →
        (z.1, facePull a z.2) ∈ Os a j ∧ e j z = Fs a j (z.1, facePull a z.2) := by
  classical
  set B := linkBandCoords N i.isLt
  let F := Fin N → ℝ
  let V := Ambient N n (l + 1)
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let pt : V → TotalInf n (l + 1) := fun b => (extendZero N b.1, boxParam b)
  let val : Fin ((i : ℕ) + 1) → F → TotalInf n (l + 1) → F := fun j y b =>
    if h : ∃ a : Fin (l + 2), ∃ x : TotalInf n l, TotalInf.map a.succAbove x = b then
      restrictSeq N (Gs h.choose j (extendZero N y) h.choose_spec.choose) else y
  have hcut : ∀ v : F, restrictSeq N (extendZero N v) = v := fun v => funext fun c => by
    simp [restrictSeq, extendZero]
  -- the common value on the faces
  have hval : ∀ a j y b, b ∈ faceSet a → (y, facePull a b) ∈ Os a j →
      Fs a j (y, facePull a b) = val j y (pt b) := by
    intro a j y b hb hyb
    obtain ⟨x, hmap⟩ := ExtSimplex.exists_map_succAbove a (boxParam b).2 hb
    have hx : ∀ c, x.1 c = (boxParam b).2.1 (a.succAbove c) := fun c => by
      rw [← (map_succAbove_apply a x).2 c, hmap]
    let x' : TotalInf n l := (extendZero N b.1, b.2.1, x)
    have hmap' : TotalInf.map a.succAbove x' = pt b := Prod.ext rfl (Prod.ext rfl hmap)
    have h : ∃ a : Fin (l + 2), ∃ x : TotalInf n l, TotalInf.map a.succAbove x = pt b :=
      ⟨a, x', hmap'⟩
    have hx' : restrictPoint N x' = facePull a b := Prod.ext (hcut _) (Prod.ext rfl (funext hx))
    simp only [val, dif_pos h]
    rw [hcompat _ a _ x' (h.choose_spec.choose_spec.trans hmap'.symm) j,
      (hs a).eq j (extendZero N y) x' (by rw [hcut, hx']; exact hyb), ← hcut (Fs a j _)]
    funext c
    simp [restrictSeq, extendMap, hcut, hx', c.isLt, extendZero]
  -- where every face through the point is given
  let good : Fin ((i : ℕ) + 1) → Set (F × V) := fun j =>
    ⋂ a, (Prod.snd ⁻¹' (faceSet a)ᶜ ∪ (fun z : F × V => (z.1, facePull a z.2)) ⁻¹' Os a j)
  have hgood : ∀ j, IsOpen (good j) := fun j => isOpen_iInter_of_finite fun a =>
    ((isClosed_faceSet a).isOpen_compl.preimage continuous_snd).union (((hs a).isOpen j).preimage
      (continuous_fst.prodMk ((contDiff_facePull a).continuous.comp continuous_snd)))
  let v : V → Fin (l + 1) → ℝ := fun b c => b.2.2 c.succ
  let R₀ := {u : V // u ∈ squashBox p N ∧ u ∈ ⋃ a, faceSet a}
  have hface : ∀ u : R₀, v u.1 ∈ faceUnion Finset.univ := fun u => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 u.2.2
    exact ⟨a, Finset.mem_univ a, ha⟩
  choose d c ψ Oc hOc hvO hc hψ hexact using fun u : R₀ => exists_faceCombination (hface u)
  choose av hav γ hγ hγa hψγ using fun u a => (hψ u a).2.2
  let mv : ∀ u : R₀, Fin (d u) → V → V := fun u r b => (b.1, b.2.1, (γ u r (v b)).1)
  have hmvp : ∀ u r b, boxParam (mv u r b) = (b.2.1, γ u r (v b)) := fun u r b =>
    Prod.ext rfl ((ExtSimplex.chart (l + 1)).symm_apply_apply _)
  have hmvf : ∀ u r b, mv u r b ∈ faceSet (av u r) := fun u r b => by
    show (boxParam _).2.1 _ = 0
    rw [hmvp]
    exact hγa u r _
  have hmv : ∀ u r, ContDiff ℝ ∞ fun z : F × V => (z.1, facePull (av u r) (mv u r z.2)) :=
    fun u r => contDiff_fst.prodMk ((contDiff_facePull _).comp (contDiff_fst.comp contDiff_snd
      |>.prodMk ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk ((hγ u r).comp
        (contDiff_pi.2 fun _ => (contDiff_apply ℝ ℝ _).comp
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))))
  -- the local families
  let Oloc : R₀ → Fin ((i : ℕ) + 1) → Set (F × V) := fun u j =>
    good j ∩ (fun z => v z.2) ⁻¹' Oc u ∩
      ⋂ r, (fun z : F × V => (z.1, facePull (av u r) (mv u r z.2))) ⁻¹' Os (av u r) j
  let Ploc : R₀ → Fin ((i : ℕ) + 1) → F × V → F := fun u j z =>
    ∑ r, c u r • Fs (av u r) j (z.1, facePull (av u r) (mv u r z.2))
  have hvc : Continuous fun z : F × V => v z.2 := continuous_pi fun _ =>
    (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hloc : ∀ u, B.IsBandFamily (fun _ _ => 1) (W / 2) (Oloc u) (Ploc u) := fun u => {
    isOpen := fun j => ((hgood j).inter ((hOc u).preimage hvc)).inter
      (isOpen_iInter_of_finite fun r => ((hs _).isOpen j).preimage (hmv u r).continuous)
    contDiffOn := fun j => ContDiffOn.sum fun r _ => (contDiffOn_const (c := c u r)).smul
      (((hs _).contDiffOn j).comp (hmv u r).contDiffOn fun z hz => mem_iInter.1 hz.2 r)
    band := fun m' j hj z hz hb => by
      have hb' : |B.radial m' z.1| < W / 2 := lt_of_lt_of_eq hb (mul_one _)
      have h := fun a w (hw : (z.1, w) ∈ Os a j) => (hs a).band m' j hj (z.1, w) hw hb'
      refine ⟨⟨⟨mem_iInter.2 fun a => (mem_iInter.1 hz.1.1 a).imp id fun h' => (h a _ h').1,
        hz.1.2⟩, mem_iInter.2 fun r => (h _ _ (mem_iInter.1 hz.2 r)).1⟩, ?_⟩
      show ∑ r, c u r • Fs (av u r) j _ = B.replace m' z.1 (∑ r, c u r • _)
      rw [B.replace_sum m' z.1 Finset.univ (c u) _ (hc u)]
      exact Finset.sum_congr rfl fun r _ => by rw [(h _ _ (mem_iInter.1 hz.2 r)).2]
    support := fun m' z hz hp => by
      simp only [Ploc, map_sum, map_smul]
      exact Finset.sum_congr rfl fun r _ =>
        congrArg _ ((hs _).support m' _ (mem_iInter.1 hz.2 r) hp) }
  have hlocval : ∀ u a j, ∀ z ∈ Oloc u j, z.2 ∈ faceSet a →
      Ploc u j z = Fs a j (z.1, facePull a z.2) := by
    intro u a j z hz ha
    have hza : (z.1, facePull a z.2) ∈ Os a j :=
      ((mem_iInter.1 hz.1.1 a).resolve_left fun h => h ha)
    let f : (Fin (l + 1) → ℝ) → F := fun v' =>
      val j z.1 (extendZero N z.2.1, z.2.2.1, (ExtSimplex.chart (l + 1)).symm v')
    have hsum := hexact u (v z.2) ⟨hz.1.2, a, Finset.mem_univ a, ha⟩ f
    refine (Finset.sum_congr rfl fun r _ => congrArg (c u r • ·) ?_).trans
      (hsum.trans (hval a j z.1 z.2 ha hza).symm)
    rw [hval _ j z.1 _ (hmvf u r z.2) (mem_iInter.1 hz.2 r)]
    show val j z.1 (extendZero N z.2.1, boxParam (mv u r z.2)) = f (ψ u r (v z.2))
    simp only [f, hmvp, hψγ u r, Function.comp_apply, Homeomorph.symm_apply_apply]
  have hmem : ∀ u j, ∀ q ∈ memberSet p i W β N j, q.2 = u.1 → q ∈ Oloc u j := by
    intro u j q hq hqu
    refine ⟨⟨mem_iInter.2 fun a => ?_,
      by show v q.2 ∈ Oc u; rw [hqu]; exact hvO u⟩,
      mem_iInter.2 fun r => ?_⟩
    · by_cases ha : q.2 ∈ faceSet a
      · exact Or.inr (mem_of_member_face hs hq ha)
      · exact Or.inl ha
    · have hb : boxParam (mv u r q.2) = boxParam q.2 := by
        rw [hmvp]
        refine Prod.ext rfl ((ExtSimplex.chart (l + 1)).eq_symm_apply.2 ?_)
        show ExtSimplex.chart (l + 1) (γ u r (v q.2)) = v q.2
        rw [hqu]
        exact (congrFun (hψγ u r) _).symm.trans (hψ u r).1
      show (q.1, facePull (av u r) (mv u r q.2)) ∈ Os (av u r) j
      have hf : facePull (av u r) (mv u r q.2) = facePull (av u r) q.2 :=
        Prod.ext rfl (Prod.ext rfl (funext fun c =>
          congrArg (fun y => y.2.1 ((av u r).succAbove c)) hb))
      rw [hf]
      refine mem_of_member_face hs hq ?_
      show (boxParam q.2).2.1 _ = 0
      rw [← hb]
      exact hmvf u r q.2
  -- nearby members and the blend
  let U : R₀ → Set V := fun u =>
    ⋂ j, {w ∈ squashBox p N | ∀ q ∈ memberSet p i W β N j, q.2 = w → q ∈ Oloc u j}
  have hU : ∀ u, IsOpen (U u) := fun u => isOpen_iInter_of_finite fun j =>
    isOpen_setOf_forall_over continuous_snd (isOpen_squashBox N)
      (fun C hC hCc => isCompact_memberSet hX hkn N j hC hCc) fun q _ hqC =>
        mem_nhdsWithin_of_mem_nhds (((hloc u).isOpen j).mem_nhds hqC)
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition (isOpen_iUnion hU) U hU subset_rfl
  refine ⟨⋃ u, U u, blendSet (⋃ u, U u) U ρ Oloc, blendMap ρ Ploc, isOpen_iUnion hU,
    fun u hu => mem_iUnion.2 ⟨⟨u, hu⟩, mem_iInter.2 fun j => ⟨hu.1, hmem ⟨u, hu⟩ j⟩⟩,
    isBandFamily_blend hρ hloc, fun j q hq hqO => mem_blendSet hρ hqO fun u hu =>
      (mem_iInter.1 hu j).2 q hq rfl, fun a j z hz ha => ?_⟩
  obtain ⟨M', t, -, hzM, -, -, hsum, hzt⟩ := hz
  obtain ⟨u₀, hu₀⟩ : ∃ u, u ∈ t := by
    by_contra h
    have := (hsum _ hzM).2
    rw [Finset.eq_empty_of_forall_notMem fun u hu => h ⟨u, hu⟩] at this
    simp at this
  refine ⟨(mem_iInter.1 (hzt u₀ hu₀).1.1 a).resolve_left fun h => h ha, ?_⟩
  rw [blendMap_eq_sum (fun w hw => (hsum w hw).1) hzM,
    Finset.sum_congr rfl fun u hu => by rw [hlocval u a j z (hzt u hu) ha],
    ← Finset.sum_smul, (hsum _ hzM).2, one_smul]

end CobordismSingularities.Extend
