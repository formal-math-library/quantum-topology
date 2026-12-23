/-
A face of Euler characteristic zero has two closed arcs.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Sporadic.LoopCollar
import Canon.Lemmas.Manifold3.SeifertIsotopy.FaceDisc.Annulus
import Canon.Lemmas.Port.Manifold.CompactDomain.HalfCharts
import Canon.Lemmas.Port.Manifold.Open.Submanifold
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Lemmas.Surface.PlaneChartsDomain

/-!
# The two arcs of a face of Euler characteristic zero

Outside the thin part of a half collar a face whose only end is that collar is a compact orientable
surface with one boundary circle, to which the face retracts by deformation. So its Euler
characteristic is odd. Where every cycle of a side is one arc, a face that is in the side near
the graph and beside one arc only is of this kind; so a face of Euler characteristic zero lies
beside two different arcs.

## Main results

* `Manifold3.SeifertIsotopy.IsHalfCollar.eulerCharacteristic_ne_zero`
* `Manifold3.SeifertIsotopy.IsGraphSide.exists_isAdjacentFace_ne`
-/

open Set Function Topology Filter Port Surface
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace IsHalfCollar

variable {X : Type} [TopologicalSpace X] {Q : C(ℝ × I, X)} {F : Set X} {a : I}

/-- **A face with one end.** An open connected part of an orientable surface that is compact
outside a thin half collar has non-zero Euler characteristic. -/
theorem eulerCharacteristic_ne_zero [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (hQ : IsHalfCollar Q F) (hX : Port.IsOrientableManifold 2 X) (hF : IsOpen F)
    (hFc : IsPreconnected F) (ha : 0 < a) (ha1 : a < 1)
    (hK : IsCompact (F \ Q '' (univ ×ˢ Ioo 0 a))) :
    AlgebraicTopology.eulerCharacteristic F ≠ 0 := by
  classical
  set Qo := Q '' (univ ×ˢ Ioo 0 a)
  set K := F \ Qo
  set K₀ := F \ Q '' (univ ×ˢ Icc 0 a)
  have ha' : (0 : ℝ) < a := ha
  have ha1' : (a : ℝ) < 1 := ha1
  have hK₀ : IsOpen K₀ := hF.sdiff (hQ.isClosed_image _ isClosed_Icc)
  have hK₀K : K₀ ⊆ K := sdiff_subset_sdiff_right (image_mono (prod_mono_right Ioo_subset_Icc_self))
  have hQK : ∀ x (s : I), a ≤ s → Q (x, s) ∈ K := fun x s hs => by
    refine ⟨hQ.mem x s (ha.trans_le hs), ?_⟩
    rintro ⟨⟨x', s'⟩, ⟨-, -, hs'⟩, he⟩
    exact absurd (hQ.snd_eq he ▸ hs') (not_lt.2 hs)
  have hedge : ∀ z ∈ K, z ∉ K₀ → ∃ x, Q (x, a) = z := fun z hz hz₀ => by
    obtain ⟨⟨x, s⟩, ⟨-, hs0, hsa⟩, rfl⟩ : z ∈ Q '' (univ ×ˢ Icc 0 a) :=
      by_contra fun h => hz₀ ⟨hz.1, h⟩
    rcases hsa.eq_or_lt with rfl | hlt
    · exact ⟨x, rfl⟩
    · rcases hs0.eq_or_lt with rfl | h0
      · exact absurd hz.1 (hQ.notMem x)
      · exact absurd ⟨_, ⟨mem_univ _, h0, hlt⟩, rfl⟩ hz.2
  -- the compact part is connected
  have hKc : IsPreconnected K := by
    refine (hQ.isPreconnected_diff hF hFc Subset.rfl ha1 fun x s hs => hQ.mem x s hs.1).subset_closure
      hK₀K fun z hz => ?_
    by_cases hz₀ : z ∈ K₀
    · exact subset_closure hz₀
    obtain ⟨x, rfl⟩ := hedge z hz hz₀
    have h : (a : I) ∈ closure (Ioi a) := by
      rw [closure_Ioi' (show (Ioi a).Nonempty from ⟨1, ha1⟩)]
      exact self_mem_Ici
    refine map_mem_closure (f := fun s : I => Q (x, s))
      (Q.continuous.comp (continuous_const.prodMk continuous_id)) h fun s hs => ⟨hQ.mem x s (ha.trans hs), ?_⟩
    rintro ⟨⟨x', s'⟩, ⟨-, -, hs'⟩, he⟩
    exact absurd (hQ.snd_eq he ▸ hs') (not_le.2 hs)
  have : Nonempty K := ⟨⟨Q (0, 1), hQK 0 1 ha1.le⟩⟩
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 ⟨⟨_, hQK 0 1 ha1.le⟩, hKc⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- a half chart at the edge
  have hchart : ∀ x₀ : ℝ, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)),
      Q (x₀, a) ∈ e.source ∧ e (Q (x₀, a)) 0 = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ e y 0 := by
    intro x₀
    let f : EuclideanSpace ℝ (Fin 2) → X := fun z => Q (z 1, projIcc 0 1 zero_le_one (a + z 0))
    have hf : Continuous f := Q.continuous.comp
      ((PiLp.continuous_apply 2 _ 1).prodMk (continuous_projIcc.comp
        (continuous_const.add (PiLp.continuous_apply 2 _ 0))))
    set O : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | |z 1 - x₀| < 1 / 2 ∧ 0 < (a : ℝ) + z 0 ∧ (a : ℝ) + z 0 < 1}
    have hO : IsOpen O :=
      (isOpen_lt (((PiLp.continuous_apply 2 _ 1).sub continuous_const).abs) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_const.add (PiLp.continuous_apply 2 _ 0))).inter
          (isOpen_lt (continuous_const.add (PiLp.continuous_apply 2 _ 0)) continuous_const))
    have hval : ∀ z ∈ O, (projIcc 0 1 zero_le_one ((a : ℝ) + z 0) : ℝ) = a + z 0 := fun z hz => by
      rw [projIcc_of_mem _ ⟨hz.2.1.le, hz.2.2.le⟩]
    have hinj : InjOn f O := fun z hz z' hz' he => by
      obtain ⟨hs, m, hm⟩ := hQ.injective _ _ he
      have h0 := congrArg Subtype.val hs
      simp only [hval z hz, hval z' hz', add_right_inj] at h0
      have hm' : z' 1 = z 1 + m := hm
      have hlt : |(m : ℝ)| < 1 := by
        rw [show (m : ℝ) = z' 1 - x₀ - (z 1 - x₀) by linarith]
        exact (abs_sub _ _).trans_lt (by linarith [hz.1, hz'.1])
      have hm0 : m = 0 := by
        rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hlt
        exact hlt
      subst hm0
      ext i
      fin_cases i
      · exact h0
      · simpa using hm'.symm
    have hopen : IsOpenMap ((hinj.toPartialEquiv f O).source.domRestrict (hinj.toPartialEquiv f O)) :=
      fun V hV => by
        obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
        have h := Brouwer.isOpen_image_of_injOn_of_charts (E := EuclideanSpace ℝ (Fin 2))
          (F := EuclideanSpace ℝ (Fin 2)) rfl
          (fun z => ⟨OpenPartialHomeomorph.refl _, mem_univ z⟩)
          (fun y : X => ⟨chartAt _ y, mem_chart_source _ y⟩) (hO.inter hV') hf.continuousOn
          (hinj.mono inter_subset_left)
        convert h using 1
        ext y
        constructor
        · rintro ⟨⟨z, hz⟩, hzV, rfl⟩
          exact ⟨z, ⟨hz, hzV⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hzV⟩, rfl⟩
          exact ⟨⟨z, hz⟩, hzV, rfl⟩
    let E := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f O)
      hf.continuousOn hopen hO
    let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, x₀]
    have hz₀ : z₀ ∈ O := by simp [O, z₀, ha', ha1']
    have hE₀ : E z₀ = Q (x₀, a) := by
      show Q _ = _
      simp [z₀, projIcc_val]
    refine ⟨E.symm, ⟨z₀, hz₀, hE₀⟩, ?_, ?_⟩
    · rw [← hE₀, E.left_inv hz₀]
      simp [z₀]
    · rintro _ ⟨z, hz, rfl⟩
      rw [show E.symm (f z) = z from E.left_inv hz]
      constructor
      · intro hzK
        by_contra h
        refine hzK.2 ⟨_, ⟨mem_univ _, ?_, ?_⟩, rfl⟩
        · exact Subtype.coe_lt_coe.1 (by rw [hval z hz]; exact hz.2.1)
        · exact Subtype.coe_lt_coe.1 (by rw [hval z hz]; linarith [not_le.1 h])
      · intro h
        exact hQK _ _ (Subtype.coe_le_coe.1 (by rw [hval z hz]; linarith))
  -- the compact part as a surface
  let inv : X → K := fun y => if hy : y ∈ K then ⟨y, hy⟩ else Classical.arbitrary K
  have hinv : ∀ y ∈ K, (inv y : X) = y := fun y hy => congrArg Subtype.val (dif_pos hy)
  let ι : OpenPartialHomeomorph K X :=
    { toFun := Subtype.val
      invFun := inv
      source := Subtype.val ⁻¹' K₀
      target := K₀
      map_source' := fun x hx => hx
      map_target' := fun y hy => by
        rw [mem_preimage, hinv y (hK₀K hy)]
        exact hy
      left_inv' := fun x _ => Subtype.ext (hinv x x.2)
      right_inv' := fun y hy => hinv y (hK₀K hy)
      open_source := hK₀.preimage continuous_subtype_val
      open_target := hK₀
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := by
        rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
        exact continuousOn_id.congr fun y hy => hinv y (hK₀K hy) }
  have hintK : ∀ z : K, (z : X) ∈ K₀ → z ∈ Port.manifoldInterior 2 K := fun z hz =>
    (Port.OpenPartialHomeomorph.mem_manifoldInterior_iff ι hz).2
      (Port.manifoldInterior_eq_univ_of_chartedSpace.ge (mem_univ _))
  have : SecondCountableTopology X := hX.1.secondCountable
  have hKM : Port.IsTopologicalManifoldWithBoundary 2 K := by
    refine ⟨inferInstance, inferInstance, fun z => ?_⟩
    by_cases hz : (z : X) ∈ K₀
    · exact Port.exists_halfSpace_chart_of_mem_manifoldInterior (hintK z hz)
    · obtain ⟨x, hx⟩ := hedge z z.2 hz
      obtain ⟨e, he, -, hiff⟩ := hchart x
      exact ⟨Port.halfChart e z hiff, show (z : X) ∈ e.source from hx ▸ he⟩
  have hbd : ∀ z : K, z ∈ Port.manifoldBoundary 2 K ↔ ∃ x, Q (x, a) = z := fun z => by
    refine ⟨fun hz => hedge z z.2 fun h => hz (hintK z h), fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨e, he, he0, hiff⟩ := hchart x
    refine hKM.mem_manifoldBoundary_iff.2
      ⟨Port.halfChart e z hiff, show (z : X) ∈ e.source from hx ▸ he, ?_⟩
    show ((modelWithCornersEuclideanHalfSpace 2).symm (e z)).val 0 = 0
    rw [show ((modelWithCornersEuclideanHalfSpace 2).symm (e z)).val = e z from
      (modelWithCornersEuclideanHalfSpace 2).right_inv (by
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact (hiff z (hx ▸ he)).1 z.2), ← hx, he0]
  have hor : Port.IsOrientableManifold 2 K :=
    Port.isOrientableManifold_of_partialHomeomorph hKM hX ι fun z hz => by
      by_contra h
      obtain ⟨x, hx⟩ := hedge z z.2 h
      exact (hbd z).2 ⟨x, hx⟩ hz
  -- it has one boundary circle
  obtain ⟨g, b, hT, -, -⟩ := hor.exists_isSurfaceOfType (Classical.arbitrary K)
  obtain ⟨q⟩ := hT.boundaryComponents
  let bd : ℝ → Port.manifoldBoundary 2 K := fun x =>
    ⟨⟨Q (x, a), hQK x a le_rfl⟩, (hbd _).2 ⟨x, rfl⟩⟩
  have hbdc : Continuous bd :=
    ((Q.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _).subtype_mk _
  have hbds : Surjective bd := fun z => by
    obtain ⟨x, hx⟩ := (hbd z.1).1 z.2
    exact ⟨x, Subtype.ext (Subtype.ext hx)⟩
  have : PreconnectedSpace (Port.manifoldBoundary 2 K) := hbds.denseRange.preconnectedSpace hbdc
  have hb : b = 1 := by
    have : Subsingleton (Fin b) := q.symm.subsingleton
    have := Fin.subsingleton_iff_le_one.1 this
    have := (q (ConnectedComponents.mk (bd 0))).2
    omega
  subst hb
  have hχ := eulerCharacteristic_eq_of_hasEulerChar (hT.hasEulerChar zero_lt_one)
  -- the face deforms to the compact part
  set R := Q '' (univ ×ˢ univ)
  let p : C(I × (Icc (0 : ℝ) 1 × I), I × R) :=
    ⟨fun z => (z.1, ⟨Q (z.2.1, z.2.2), mem_image_of_mem Q ⟨mem_univ _, mem_univ _⟩⟩), by fun_prop⟩
  have hp : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous fun z => by
    obtain ⟨t, y, hy⟩ := z
    rw [show R = Q '' (Icc 0 1 ×ˢ univ) from hQ.image_univ_prod univ] at hy
    obtain ⟨⟨u, s⟩, ⟨hu, -⟩, rfl⟩ := hy
    exact ⟨(t, ⟨u, hu⟩, s), rfl⟩
  let push : I → I → I := fun t s =>
    projIcc 0 1 zero_le_one ((s : ℝ) + t * max ((a : ℝ) - s) 0)
  have hpush : ∀ t s, (push t s : ℝ) = s + t * max ((a : ℝ) - s) 0 := fun t s => by
    refine congrArg Subtype.val (projIcc_of_mem _ ⟨add_nonneg s.2.1 (mul_nonneg t.2.1
      (le_max_right _ _)), ?_⟩)
    rcases le_total (a : ℝ) s with h | h
    · rw [max_eq_right (by linarith), mul_zero, add_zero]
      exact s.2.2
    · rw [max_eq_left (by linarith)]
      nlinarith [t.2.2, a.2.2]
  let D : C(I × (Icc (0 : ℝ) 1 × I), X) := ⟨fun z => Q (z.2.1, push z.1 z.2.2), by fun_prop⟩
  have hD : FactorsThrough D p := fun z z' he => by
    obtain ⟨ht, hq⟩ := Prod.ext_iff.1 he
    obtain ⟨hs, m, hm⟩ := hQ.injective _ _ (congrArg Subtype.val hq)
    show Q (_, push z.1 z.2.2) = Q (_, push z'.1 z'.2.2)
    rw [show z.1 = z'.1 from ht, show z.2.2 = z'.2.2 from hs,
      show ((z'.2.1 : ℝ)) = z.2.1 + m from hm, hQ.periodic_int]
  let G : I × F → X := fun z =>
    if hz : (z.2 : X) ∈ R then hp.lift D hD (z.1, ⟨z.2, hz⟩) else z.2
  have hG : ∀ t (y : F), ∀ x s, Q (x, s) = y → G (t, y) = Q (x, push t s) := fun t y x s he => by
    have hmem : (y : X) ∈ R := ⟨_, ⟨mem_univ x, mem_univ s⟩, he⟩
    let z : I × (Icc (0 : ℝ) 1 × I) :=
      (t, ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, s)
    have hz : p z = (t, ⟨(y : X), hmem⟩) := Prod.ext rfl (Subtype.ext (by
      show Q (Int.fract x, s) = y
      rw [← he, ← hQ.periodic_int (Int.fract x) ⌊x⌋ s, Int.fract_add_floor]))
    simp only [G, dif_pos hmem]
    rw [← hz, show hp.lift D hD (p z) = D z from DFunLike.congr_fun (hp.lift_comp D hD) z]
    show Q (Int.fract x, push t s) = _
    rw [← hQ.periodic_int (Int.fract x) ⌊x⌋ _, Int.fract_add_floor]
  have hGid : ∀ (t : I) (y : F), (y : X) ∉ Qo → G (t, y) = y := fun t y hy => by
    by_cases hR : (y : X) ∈ R
    · obtain ⟨⟨x, s⟩, -, he⟩ := hR
      rw [hG t y x s he, ← he]
      refine congrArg Q (Prod.ext rfl (Subtype.ext ?_))
      rw [hpush, max_eq_right, mul_zero, add_zero]
      have hs : a ≤ s := by
        by_contra hlt
        rcases (show (0 : I) ≤ s from s.2.1).eq_or_lt with rfl | h0
        · exact hQ.notMem x (show Q (x, 0) ∈ F from he ▸ y.2)
        · exact hy ⟨_, ⟨mem_univ _, h0, not_le.1 hlt⟩, he⟩
      exact sub_nonpos.2 (show (a : ℝ) ≤ s from hs)
    · exact dif_neg hR
  have hGc : Continuous G := by
    have h1 : IsClosed {z : I × F | (z.2 : X) ∈ R} :=
      (hQ.isClosed_image univ isClosed_univ).preimage (continuous_subtype_val.comp continuous_snd)
    have h2 : IsClosed {z : I × F | (z.2 : X) ∉ Qo} :=
      (hQ.isOpen_image_Ioo a).isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)
    rw [← continuousOn_univ, show (univ : Set (I × F)) =
      {z | (z.2 : X) ∈ R} ∪ {z | (z.2 : X) ∉ Qo} from (eq_univ_of_forall fun z => by
        by_cases h : (z.2 : X) ∈ Qo
        exacts [Or.inl (image_mono (prod_mono_right (subset_univ _)) h), Or.inr h]).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ h1 h2
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((hp.lift D hD).continuous.comp (((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
          fun z => z.2)))).congr fun z => ?_
      have hz : (z.1.2 : X) ∈ R := z.2
      simp [G, hz]
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun z hz =>
        hGid z.1 z.2 hz
  have hGK : ∀ (t : I) (y : F), G (t, y) ∈ F ∧ (t = 1 → G (t, y) ∈ K) := fun t y => by
    by_cases hy : (y : X) ∈ Qo
    · obtain ⟨⟨x, s⟩, ⟨-, hs0, hsa⟩, he⟩ := hy
      rw [hG t y x s he]
      have hle : s ≤ push t s := Subtype.coe_le_coe.1 (by
        rw [hpush]
        exact le_add_of_nonneg_right (mul_nonneg t.2.1 (le_max_right _ _)))
      refine ⟨hQ.mem _ _ (hs0.trans_le hle), ?_⟩
      rintro rfl
      refine hQK _ _ (Subtype.coe_le_coe.1 ?_)
      rw [hpush, Icc.coe_one, one_mul]
      linarith [le_max_left ((a : ℝ) - s) 0]
    · rw [hGid t y hy]
      exact ⟨y.2, fun _ => ⟨y.2, hy⟩⟩
  have hG0 : ∀ y : F, G (0, y) = y := fun y => by
    by_cases hy : (y : X) ∈ Qo
    · obtain ⟨⟨x, s⟩, -, he⟩ := hy
      rw [hG 0 y x s he, ← he, show push 0 s = s from Subtype.ext (by rw [hpush]; simp)]
    · exact hGid 0 y hy
  let r : C(F, K) := ⟨fun y => ⟨G (1, y), (hGK 1 y).2 rfl⟩,
    (hGc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let i : C(K, F) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  let H : (ContinuousMap.id F).Homotopy (i.comp r) :=
    { toFun := fun z => ⟨G z, (hGK z.1 z.2).1⟩
      continuous_toFun := hGc.subtype_mk _
      map_zero_left := fun y => Subtype.ext (hG0 y)
      map_one_left := fun y => rfl }
  let e : ContinuousMap.HomotopyEquiv K F :=
    { toFun := i
      invFun := r
      left_inv := by
        rw [show r.comp i = ContinuousMap.id K from
          ContinuousMap.ext fun z => Subtype.ext (hGid 1 (i z) z.2.2)]
      right_inv := ⟨H.symm⟩ }
  rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv e, hχ]
  simp only [Port.surfaceEulerChar]
  omega

end IsHalfCollar

variable {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M]
  {n : ℕ} {j : C(S, M)} {P : Finset S} {c : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t : ℤ}

namespace IsGraphSide

variable [T2Space M] [T2Space S] [NeZero n] (h : IsGraphSide j P c U Φ b sh q t)
  (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
include h hP hj hends

/-- A face that is in the side near the graph and beside one closed arc only is compact outside a thin collar of it. -/
theorem isCompact_diff_collar [CompactSpace S] [LocallyConnectedSpace S] {l : ℤ}
    (hloop : ((l + sh : ℤ) : ZMod n) = l) {y : S}
    (hside : ∀ z ∈ graph P c, ∀ᶠ w in 𝓝 z, w ∈ connectedComponentIn (graph P c)ᶜ y → j w ∈ U)
    (hone : ∀ l' : ℤ, IsAdjacentFace j Φ b l' (connectedComponentIn (graph P c)ᶜ y) →
      (l' : ZMod n) = l)
    {Q : C(ℝ × I, S)} {L : C(ℝ × I, Cover)}
    (hQ : IsHalfCollar Q (connectedComponentIn (graph P c)ᶜ y))
    (hL : ∀ p, Φ (coverMap (L p)) = j (Q p)) (hL0 : ∀ x, L (x, 0) = chainArc b sh t l x)
    (hLo : ∀ x (s : I), 0 < s → coverMap (L (x, s)) ∈ openSolidTorus) {a : I} (ha : 0 < a) :
    IsCompact (connectedComponentIn (graph P c)ᶜ y \ Q '' (univ ×ˢ Ioo 0 a)) := by
  set F := connectedComponentIn (graph P c)ᶜ y
  set Qo := Q '' (univ ×ˢ Ioo 0 a)
  have hFo : IsOpen F := isClosed_graph.isOpen_compl.connectedComponentIn
  refine (closure_subset_iff_isClosed.1 fun z hz => ?_).isCompact
  have hzQ : z ∉ Qo := fun hzQ => by
    obtain ⟨w, hwQ, hw⟩ := mem_closure_iff.1 hz _ (hQ.isOpen_image_Ioo a) hzQ
    exact hw.2 hwQ
  by_cases hzF : z ∈ F
  · exact ⟨hzF, hzQ⟩
  exfalso
  have hzG : z ∈ graph P c := by
    by_contra hzG
    obtain ⟨w, hw, hwF⟩ := mem_closure_iff.1 hz _ isClosed_graph.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hzG)
    refine hzF ?_
    show z ∈ connectedComponentIn _ _
    rw [connectedComponentIn_eq hwF.1, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hzG
  -- a point of the solid torus over it
  set T := openSolidTorus ∩ Φ ⁻¹' (j '' (F \ Qo))
  obtain ⟨x₀, hx₀T, hx₀⟩ : j z ∈ Φ '' closure T := by
    have hcl : IsClosed (Φ '' closure T) :=
      ((isClosed_closure.isCompact).image Φ.continuous).isClosed
    obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 (hside z hzG)
    refine closure_minimal ?_ hcl (image_closure_subset_closure_image j.continuous
      ⟨z, hVo.inter_closure ⟨hzV, hz⟩, rfl⟩)
    rintro _ ⟨w, ⟨hwV, hw⟩, rfl⟩
    obtain ⟨x, hx, hxw⟩ := h.image_eq.ge (hV w hwV hw.1)
    exact ⟨x, subset_closure ⟨hx, w, hw, hxw.symm⟩, hxw⟩
  obtain ⟨l', s', rfl⟩ : ∃ (l' : ℤ) (s' : I), x₀ = coverMap (b l' s') := by
    obtain ⟨l₀, s, hs⟩ : ∃ (l₀ : ℤ) (s : I), c l₀ s = z := by
      rcases hzG with hzP | hzA
      · obtain ⟨l₀, hl₀⟩ := hends z hzP
        exact ⟨l₀.cast, 0, by rw [ZMod.intCast_zmod_cast]; exact hl₀⟩
      · obtain ⟨l₀, s, hs⟩ := mem_iUnion.1 hzA
        exact ⟨l₀.cast, s, by rw [ZMod.intCast_zmod_cast]; exact hs⟩
    by_cases hzP : z ∈ P
    · obtain ⟨l', hl'⟩ := h.fibre_vertex z hzP x₀ hx₀
      exact ⟨l', 0, hl'⟩
    · refine ⟨l₀, s, h.fibre_arc l₀ s (lt_of_le_of_ne s.2.1 fun he => hzP ?_)
        (lt_of_le_of_ne s.2.2 fun he => hzP ?_) x₀ (hx₀.trans (congrArg j hs.symm))⟩
      · rw [← hs, ← he]
        exact (hP.ends _).1
      · rw [← hs, he]
        exact (hP.ends _).2
  -- it lies over the one arc
  have hadj : IsAdjacentFace j Φ b l' F := by
    obtain ⟨y', -, hy'⟩ := h.exists_isAdjacentFace hP hj hends l'
    obtain ⟨W, hWo, hbW, hW⟩ := mem_nhdsWithin.1 (hy' s')
    obtain ⟨_, ⟨x, hxW, rfl⟩, hxT, w, hw, hwx⟩ := mem_closure_iff.1 hx₀T _
      (isOpenMap_coverMap W hWo) (mem_image_of_mem coverMap hbW)
    obtain ⟨w', hw', hww⟩ := hW ⟨hxW, hxT, w, hwx⟩
    obtain rfl := hj.injective (hww.trans hwx.symm)
    rwa [show F = connectedComponentIn (graph P c)ᶜ y' from
      (connectedComponentIn_eq hw.1).trans (connectedComponentIn_eq hw').symm]
  obtain ⟨x₁, hx₁⟩ : ∃ x : ℝ, coverMap (L (x, 0)) = coverMap (b l' s') := by
    have hsh : ((sh : ℤ) : ZMod n) = 0 := by simpa using hloop
    have hchain : ∀ x : ℝ, coverMap (L (x, 0)) = coverMap (b l' (fractTime x)) := fun x => by
      rw [hL0]
      show coverMap (shift _ (b (l + ⌊x⌋ * sh) (fractTime x))) = _
      rw [coverMap_shift]
      refine h.coverMap_congr ?_ _
      push_cast
      rw [hsh, mul_zero, add_zero, hone l' hadj]
    rcases s'.2.2.eq_or_lt with h1 | h1
    · refine ⟨0, (hchain 0).trans ?_⟩
      rw [show s' = 1 from Subtype.ext h1, h.glue, coverMap_shift,
        show fractTime 0 = 0 from Subtype.ext (Int.fract_zero)]
      refine h.coverMap_congr ?_ _
      push_cast
      rw [hsh, add_zero]
    · exact ⟨s', (hchain s').trans (congrArg (fun r => coverMap (b l' r))
        (Subtype.ext (Int.fract_eq_self.2 ⟨s'.2.1, h1⟩)))⟩
  -- near it the side of the surface is in the thin collar
  set E := Q '' (univ ×ˢ {a})
  have hEF : E ⊆ F := by
    rintro _ ⟨⟨x, s⟩, ⟨-, rfl⟩, rfl⟩
    exact hQ.mem x _ ha
  have hN : Φ ⁻¹' (j '' E)ᶜ ∈ 𝓝 (coverMap (b l' s')) := by
    refine Φ.continuous.continuousAt.preimage_mem_nhds
      (((hQ.isCompact_image _ isClosed_singleton).image j.continuous).isClosed.isOpen_compl.mem_nhds
        ?_)
    rw [hx₀]
    rintro ⟨w, hw, hwz⟩
    exact hzF (hj.injective hwz ▸ hEF hw)
  obtain ⟨W, hWN, hWo, hxW, hWc, -⟩ := h.exists_isPreconnected_nhds hP hj hends l' s' hN
  set A := W ∩ openSolidTorus ∩ Φ ⁻¹' range j
  set Y := j ⁻¹' (Φ '' A)
  have hYim : j '' Y = Φ '' A := image_preimage_eq_of_subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2)
  have hYc : IsPreconnected Y :=
    hj.isInducing.isPreconnected_image.1 (hYim ▸ hWc.image _ Φ.continuous.continuousOn)
  obtain ⟨x, ⟨hxW', hxT, w, hw, hwx⟩⟩ := mem_closure_iff.1 hx₀T W hWo hxW
  have hwY : w ∈ Y := ⟨x, ⟨⟨hxW', hxT⟩, w, hwx⟩, hwx.symm⟩
  have hYG : Y ⊆ (graph P c)ᶜ := fun u ⟨x, hx, hxu⟩ hu =>
    h.notMem_of_mem_graph hu hends (hxu ▸ h.image_eq.le (mem_image_of_mem Φ hx.1.2))
  have hYF : Y ⊆ F := by
    show Y ⊆ connectedComponentIn _ _
    rw [connectedComponentIn_eq hw.1]
    exact hYc.subset_connectedComponentIn hwY hYG
  have hsub : Y ⊆ Qo ∪ F \ Q '' (univ ×ˢ Icc 0 a) := fun u hu => by
    by_cases hc : u ∈ Q '' (univ ×ˢ Icc 0 a)
    · obtain ⟨⟨v, s⟩, ⟨-, h0, hsa⟩, rfl⟩ := hc
      refine Or.inl ⟨_, ⟨mem_univ _, ?_, ?_⟩, rfl⟩
      · exact lt_of_le_of_ne h0 fun he => hQ.notMem v (by
          subst he
          exact hYF hu)
      · refine lt_of_le_of_ne hsa ?_
        rintro rfl
        obtain ⟨x, hx, hxu⟩ := hu
        exact hWN hx.1.1 (show Φ x ∈ j '' E from ⟨_, ⟨_, ⟨mem_univ _, rfl⟩, rfl⟩, hxu.symm⟩)
    · exact Or.inr ⟨hYF hu, hc⟩
  obtain ⟨s, hsW, hs0, hsa⟩ : ∃ s : I, coverMap (L (x₁, s)) ∈ W ∧ 0 < s ∧ s < a := by
    have hev : ∀ᶠ s in 𝓝 (0 : I), coverMap (L (x₁, s)) ∈ W :=
      (coverMap.continuous.comp (L.continuous.comp (continuous_const.prodMk continuous_id))
        ).continuousAt.preimage_mem_nhds (hWo.mem_nhds (by
          show coverMap (L (x₁, 0)) ∈ W
          rw [hx₁]
          exact hxW))
    have hne : (0 : I) ∈ closure (Ioo 0 a) := by
      rw [closure_Ioo ha.ne]
      exact left_mem_Icc.2 ha.le
    obtain ⟨s, hs, hs'⟩ := mem_closure_iff_nhds.1 hne _ hev
    exact ⟨s, hs, hs'.1, hs'.2⟩
  have hmeet : (Y ∩ Qo).Nonempty :=
    ⟨Q (x₁, s), ⟨_, ⟨⟨hsW, hLo _ _ hs0⟩, _, (hL _).symm⟩, hL _⟩,
      _, ⟨mem_univ _, hs0, hsa⟩, rfl⟩
  refine hw.2 (hYc.subset_left_of_subset_union (hQ.isOpen_image_Ioo a)
    (hFo.sdiff (hQ.isClosed_image _ isClosed_Icc)) ?_ hsub hmeet hwY)
  exact disjoint_left.2 fun u hu hu' =>
    hu'.2 (image_mono (prod_mono_right Ioo_subset_Icc_self) hu)

/-- **A face of Euler characteristic zero lies beside two different closed arcs.** -/
theorem exists_isAdjacentFace_ne [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hS : Port.IsOrientableManifold 2 S) {l : ℤ} (hloop : ((l + sh : ℤ) : ZMod n) = l) {y : S}
    (hy : IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y))
    (hside : ∀ z ∈ graph P c, ∀ᶠ w in 𝓝 z, w ∈ connectedComponentIn (graph P c)ᶜ y → j w ∈ U)
    (hχ : AlgebraicTopology.eulerCharacteristic ↥(connectedComponentIn (graph P c)ᶜ y) = 0) :
    ∃ l' : ℤ, IsAdjacentFace j Φ b l' (connectedComponentIn (graph P c)ᶜ y) ∧
      (l' : ZMod n) ≠ l := by
  by_contra! hone
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hC : ∀ x : S, ∃ φ : OpenPartialHomeomorph S ℂ, x ∈ φ.source := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, mem_chart_source _ x⟩
  obtain ⟨Q, L, hQ, -, hL, hL0, hLo⟩ := h.exists_halfCollar hP hj hends hC hloop hy
  obtain ⟨a, ha, ha1⟩ : ∃ a : I, 0 < a ∧ a < 1 :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, show (0 : ℝ) < 1 / 2 by norm_num,
      show (1 / 2 : ℝ) < 1 by norm_num⟩
  exact hQ.eulerCharacteristic_ne_zero hS isClosed_graph.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn ha ha1
    (h.isCompact_diff_collar hP hj hends hloop hside hone hQ hL hL0 hLo ha) hχ

end IsGraphSide

end Manifold3.SeifertIsotopy

end
