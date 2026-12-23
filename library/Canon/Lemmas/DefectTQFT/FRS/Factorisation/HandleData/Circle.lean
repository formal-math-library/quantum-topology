/-
The caps over a cut circle in a double of the cut sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Folded
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutMarks
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.LiftMap
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.Retraction
import Canon.Lemmas.DefectTQFT.FRS.FoldedData

/-!
# The handle over a cut circle

Every double of a world sheet cut along a circle carries, after a change of its marks, the two
pairs of caps of the cut, one on each sheet, and a map onto any double of the sheet which closes
them.  The old marks are those of the double of the sheet carried over, the new ones are the
images of `∂y` at the poles.

## Main results

* `DefectTQFT.FRS.CircleCut.exists_isFoldedData_height`: the caps, the map, and that it closes
  them, over the equation of any given double of the cut sheet.
-/

open CategoryTheory RibbonGraphB Set DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A}

namespace CircleCut

variable {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} (Y : CircleCut X f r i j i' j' φ φ') (E : Double Y.sheet)

/-- The sheet of the pair `n` of caps over a cut circle. -/
def pairSheet (n : Fin 2) : Bool :=
  ![true, false] n

/-- The colours of the pair `n`. -/
def pairColour (i j i' j' : C) (n : Fin 2) (b : Bool) : C :=
  ![fun b => if b then i else i', fun b => if b then j else j'] n b

/-- The cap `b` of the pair `n`. -/
def pairCap (n : Fin 2) (b : Bool) (p : ℝ × ℝ × ℝ) : E.surface.surface.carrier :=
  E.sheetLift (pairSheet n) (Y.cap b (mirror (pairSheet n) p))

theorem pairSheet_injective : Function.Injective pairSheet := by
  intro n m h
  fin_cases n <;> fin_cases m <;> simp [pairSheet] at h ⊢

theorem exists_pairSheet (b : Bool) : ∃ n, pairSheet n = b := by
  cases b
  exacts [⟨1, rfl⟩, ⟨0, rfl⟩]

theorem incl_pairCap_fst (n : Fin 2) (b : Bool) (p : ℝ × ℝ × ℝ) :
    (E.incl (Y.pairCap E n b p)).1 = Y.cap b (mirror (pairSheet n) p) := by
  simp [pairCap]

theorem pairCap_injective {n m : Fin 2} {b c : Bool} {p q : ℝ × ℝ × ℝ} (hp : p ∈ sphereCap r b)
    (hq : q ∈ sphereCap r c) (h : Y.pairCap E n b p = Y.pairCap E m c q) :
    n = m ∧ b = c ∧ p = q := by
  have h1 : Y.cap b (mirror (pairSheet n) p) = Y.cap c (mirror (pairSheet m) q) := by
    rw [← Y.incl_pairCap_fst E n b p, h, Y.incl_pairCap_fst]
  obtain ⟨rfl, h2⟩ := Y.cap_injective b c _ _ (mirror_mem_sphereCap hp) (mirror_mem_sphereCap hq) h1
  have hi := (Y.cap_positive b _ (mirror_mem_sphereCap (b := pairSheet n) hp)).1
  have hs : pairSheet n = pairSheet m := by
    have hn := E.sheetLift_sign (b := pairSheet n) hi
    have hm := E.sheetLift_sign (b := pairSheet m) hi
    rw [show E.sheetLift (pairSheet n) _ = Y.pairCap E n b p from rfl, h] at hn
    rw [pairCap, ← h2] at hn
    revert hn hm
    cases pairSheet n <;> cases pairSheet m <;> simp [side]
  obtain rfl : n = m := pairSheet_injective hs
  exact ⟨rfl, rfl, by rw [← mirror_mirror (pairSheet n) p, h2, mirror_mirror]⟩

/-- A cap is smooth near where it is used. -/
theorem exists_contMDiffOn_pairCap (n : Fin 2) (b : Bool) :
    ∃ O, IsOpen O ∧ sphereCap r b ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (Y.pairCap E n b) O := by
  obtain ⟨O, hO, hsub, hs⟩ := Y.cap_smooth b
  have hint : IsOpen ((𝓡∂ 2).interior Y.sheet.carrier) :=
    (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  refine ⟨mirror (pairSheet n) ⁻¹' (O ∩ Y.cap b ⁻¹' (𝓡∂ 2).interior Y.sheet.carrier),
    (hs.continuousOn.isOpen_inter_preimage hO hint).preimage (mirror _).continuous,
    fun p hp => ⟨hsub (mirror_mem_sphereCap hp), (Y.cap_positive b _ (mirror_mem_sphereCap hp)).1⟩,
    fun p hp => ?_⟩
  exact (E.contMDiffAt_sheetLift_mirror (hs.contMDiffAt (hO.mem_nhds hp.1))
    hp.2).contMDiffWithinAt

theorem isPositiveFrame_pairCap (n : Fin 2) {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ sphereCap r b)
    {v w : ℝ × ℝ × ℝ} (hv : p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0)
    (hw : p.1 * w.1 + p.2.1 * w.2.1 + p.2.2 * w.2.2 = 0) (h : 0 < det3 p v w) :
    IsPositiveFrame E.surface.surface.orientation (Y.pairCap E n b p)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (Y.pairCap E n b) p v,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (Y.pairCap E n b) p w] := by
  obtain ⟨O, hO, hsub, hs⟩ := Y.cap_smooth b
  have hp' := mirror_mem_sphereCap (b := pairSheet n) hp
  exact E.isPositiveFrame_sheetLift (hs.contMDiffAt (hO.mem_nhds (hsub hp')))
    (Y.cap_positive b _ hp').1 (Y.cap_positive b _ hp').2 hv hw h

/-- Over the sheets a cap moves as the cap of the cut sheet. -/
theorem mfderiv_fst_pairCap (n : Fin 2) {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ sphereCap r b)
    (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (Y.pairCap E n b p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (Y.pairCap E n b) p v) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (mirror (pairSheet n) p)
        (mirror (pairSheet n) v) := by
  obtain ⟨O, hO, hsub, hs⟩ := Y.cap_smooth b
  obtain ⟨O', hO', hsub', hs'⟩ := Y.exists_contMDiffOn_pairCap E n b
  have hd : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (Y.pairCap E n b p) :=
    (contMDiff_fst.comp E.contMDiff_incl).mdifferentiableAt (by simp)
  have hc := (hs.contMDiffAt (hO.mem_nhds (hsub (mirror_mem_sphereCap (b := pairSheet n)
    hp)))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine (mfderiv_comp_apply (g := fun y => (E.incl y).1) p hd
    ((hs'.contMDiffAt (hO'.mem_nhds (hsub' hp))).mdifferentiableAt (by simp)) v).symm.trans ?_
  rw [show (fun y => (E.incl y).1) ∘ Y.pairCap E n b = fun q => Y.cap b (mirror (pairSheet n) q)
    from funext fun q => Y.incl_pairCap_fst E n b q]
  exact congrArg (fun L => L v)
    (hc.hasMFDerivAt.comp p (mirror (pairSheet n)).hasFDerivAt.hasMFDerivAt).mfderiv

end CircleCut

theorem mirror_pole (b c : Bool) : mirror b (pole c) = pole c := by
  cases c <;> simp [pole]

theorem pole_mem_hemisphere (b : Bool) : pole b ∈ hemisphere b := by
  refine ⟨?_, ?_⟩
  · show _ = (1 : ℝ)
    cases b <;> simp [pole]
  · cases b <;> simp [pole]

open CircleCut in
/-- **The handle over a cut circle exists**, over the equation of any double of the cut sheet, and
its map closes the caps. -/
theorem CircleCut.exists_isFoldedData_height [RightRigidCategory C] {f : ℝ × ℝ × ℝ → X.carrier}
    {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
    (hf : IsCircleCollar X f r) (Y : CircleCut X f r i j i' j' φ φ') (θ : 𝟭 C ≅ 𝟭 C)
    (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) (D : Double X) (E : Double Y.sheet) :
    ∃ (D' : Double Y.sheet) (P : ArcPairs D'.surface) (glue : _),
      Y.IsFoldedData θ e e' D D' P glue ∧ IsFolded (T := D.surface) P glue ∧
        D'.height = E.height := by
  classical
  obtain ⟨ξ, hξ, hξcap, hξc⟩ := Y.exists_retraction hf
  set U : Set X.carrier := (f '' equator)ᶜ with hU
  have hUo : IsOpen U := hf.isClosed_circle.isOpen_compl
  have hr : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ Y.rest x ∧
      X.orientation.PreservesAt Y.sheet.orientation Y.rest x :=
    fun x hx => ⟨Y.isLocalDiffeomorphAt_rest hf hx, (Y.rest_smooth x hx).2.1⟩
  have hε := hf.width.1
  -- the two maps
  set g : D.surface.surface.carrier → E.surface.surface.carrier := E.liftMap D Y.rest with hgdef
  set G : E.surface.surface.carrier → D.surface.surface.carrier := D.liftMap E ξ with hGdef
  have hgs : ∀ t, (D.incl t).1 ∈ U → (E.incl (g t)).1 = Y.rest (D.incl t).1 ∧
      SignType.sign (E.incl (g t)).2 = SignType.sign (D.incl t).2 := fun t ht =>
    ⟨E.incl_liftMap_fst D _ t, E.sign_liftMap D _ (Y.rest_smooth _ ht).2.2⟩
  have hGs : ∀ s, ∀ x ∈ U, (E.incl s).1 = Y.rest x → (D.incl (G s)).1 = x ∧
      SignType.sign (D.incl (G s)).2 = SignType.sign (E.incl s).2 := fun s x hx hs => by
    have h1 : ξ (E.incl s).1 = x := hs ▸ (hξ x hx).1
    refine ⟨(D.incl_liftMap_fst E ξ s).trans h1, D.sign_liftMap E ξ ?_⟩
    rw [h1, hs]
    exact (Y.rest_smooth x hx).2.2.symm
  have hGg : ∀ t, (D.incl t).1 ∈ U → G (g t) = t := fun t ht => by
    obtain ⟨h1, h2⟩ := hgs t ht
    obtain ⟨h3, h4⟩ := hGs (g t) _ ht h1
    exact D.isDoubling.eq_of h3 (h4.trans h2)
  -- the marks
  have hcapA : ∀ {b p}, p ∈ hemisphere b → p ∈ sphereCap r b :=
    fun hp => hemisphere_subset_sphereCap hε _ hp
  let q : Fin 2 × Bool → MarkedPoint C E.surface.surface := fun a =>
    ⟨Y.pairCap E a.1 a.2 (pole a.2), false,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (Y.pairCap E a.1 a.2) (pole a.2) (0, 1, 0), by
      obtain ⟨hn, β, hβ, hβo⟩ := Y.isPositiveFrame_pairCap E a.1
        (hcapA (pole_mem_hemisphere a.2)) (v := (0, 1, 0)) (w := (-side a.2, 0, 0))
        (by cases a.2 <;> simp [pole]) (by cases a.2 <;> simp [pole])
        (by cases a.2 <;> simp [det3, pole, side])
      intro h0
      exact β.ne_zero (Fin.cast hn.symm 0) ((hβ _).trans h0),
      pairColour i j i' j' a.1 a.2⟩
  have hqinj : Function.Injective fun a => (q a).pt := fun a a' h => by
    obtain ⟨h1, h2, -⟩ := Y.pairCap_injective E (hcapA (pole_mem_hemisphere a.2))
      (hcapA (pole_mem_hemisphere a'.2)) h
    exact Prod.ext h1 h2
  have hqπ : ∀ a, (E.incl (q a).pt).1 = Y.cap a.2 (pole a.2) := fun a => by
    show (E.incl (Y.pairCap E a.1 a.2 (pole a.2))).1 = _
    rw [Y.incl_pairCap_fst, mirror_pole]
  have hnew : ∀ c, Y.sheet.bulkPt (Y.bulkEquiv (Sum.inr c)) = Y.cap c (pole c) := fun c =>
    (Y.bulk_new c).1
  have hqd : ∀ n c, (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (q (n, c)).pt (q (n, c)).vec :
      EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (Y.cap c) (pole c)
        (0, side (pairSheet n), 0) := fun n c => by
    refine (Y.mfderiv_fst_pairCap E n (hcapA (pole_mem_hemisphere c)) _).trans ?_
    rw [mirror_pole, mirror_apply, mul_one]
  obtain ⟨M, hM, hqM, hMcases, hMsurj⟩ := exists_markFamily D E hUo hr Y.rest_injOn hgs
    (iB := fun b => Y.bulkEquiv (Sum.inl b))
    (fun b => ⟨hf.bulk_notMem b, (Y.bulk_old b).1, (Y.bulk_old b).2.1, (Y.bulk_old b).2.2.1,
      (Y.bulk_old b).2.2.2.1⟩)
    (iE := Y.bdryEquiv)
    (fun b => ⟨hf.bdry_notMem b, (Y.bdry_old b).1, (Y.bdry_old b).2.1, (Y.bdry_old b).2.2.1⟩)
    q hqinj
    (fun a => by
      rintro ⟨x, hx, h⟩
      exact Y.rest_ne_cap hf hx (pole_mem_hemisphere a.2) (h.trans (hqπ a)))
    (fun a => Or.inl ⟨_, (hnew a.2).trans (hqπ a).symm⟩)
    (fun b hb => by
      obtain ⟨b | c, rfl⟩ := Y.bulkEquiv.surjective b
      · exact absurd ⟨b, rfl⟩ hb
      obtain ⟨hpt, a, ha, hvec⟩ := Y.bulk_new c
      have hcap := (Y.cap_positive c (pole c) (hcapA (pole_mem_hemisphere c))).2
      refine ⟨fun above => ?_, fun u u' hu hu' hpos hneg => ?_⟩
      · obtain ⟨n, hn⟩ := exists_pairSheet above
        refine ⟨(n, c), ?_, rfl, ?_, ?_⟩
        · show E.incl (E.sheetLift (pairSheet n) (Y.cap c (mirror (pairSheet n) (pole c)))) = _
          rw [E.incl_sheetLift, hn, mirror_pole, hpt]
          rfl
        · show pairColour i j i' j' n c = _
          obtain rfl : n = if above then 0 else 1 :=
            pairSheet_injective (hn.trans (by cases above <;> rfl))
          cases above <;> cases c
          exacts [Y.lower_field.2.1.symm, Y.upper_field.2.1.symm, Y.lower_field.1.symm,
            Y.upper_field.1.symm]
        · have hd := hqd n c
          rw [hn] at hd
          cases above <;> simp only [Bool.false_eq_true, if_false, if_true]
          · refine (isPositivePair_congr hpt ha one_pos hvec
              (hd.trans (one_smul ℝ _).symm)).2 (hcap _ _ ?_ ?_ ?_) <;>
              cases c <;> simp [pole, side, det3]
          · refine (isPositivePair_congr hpt one_pos ha (hd.trans (one_smul ℝ _).symm)
              hvec).2 (hcap _ _ ?_ ?_ ?_) <;> cases c <;> simp [pole, side, det3]
      · have hc : ∀ u : Fin 2 × Bool, (E.incl (q u).pt).1 = Y.sheet.bulkPt
            (Y.bulkEquiv (Sum.inr c)) → u.2 = c := fun u hu =>
          (Y.cap_injective _ _ _ _ (hcapA (pole_mem_hemisphere u.2))
            (hcapA (pole_mem_hemisphere c)) ((hqπ u).symm.trans (hu.trans hpt))).1
        obtain ⟨n, d⟩ := u
        obtain ⟨n', d'⟩ := u'
        obtain rfl : d = c := hc _ hu
        obtain rfl : d' = d := hc _ hu'
        have h1 : pairSheet n = true := by
          rw [show (E.incl (q (n, d')).pt).2 = side (pairSheet n) * _ from
            congrArg Prod.snd (E.incl_sheetLift _ _)] at hpos
          refine (Bool.eq_false_or_eq_true _).resolve_right fun hs => hpos.not_ge ?_
          rw [hs]
          exact mul_nonpos_of_nonpos_of_nonneg (by simp [side]) (Real.sqrt_nonneg _)
        have h2 : pairSheet n' = false := by
          rw [show (E.incl (q (n', d')).pt).2 = side (pairSheet n') * _ from
            congrArg Prod.snd (E.incl_sheetLift _ _)] at hneg
          refine (Bool.eq_false_or_eq_true _).resolve_left fun hs => hneg.not_ge ?_
          rw [hs]
          exact mul_nonneg (by simp [side]) (Real.sqrt_nonneg _)
        refine ⟨1, one_pos, ?_⟩
        show (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (q (n', d')).pt (q (n', d')).vec :
          EuclideanSpace ℝ (Fin 2)) = -(1 : ℝ) • _
        rw [hqd, show tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1)
          (q (n, d')).pt (q (n, d')).vec) = _ from hqd n d', h1, h2]
        let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (Y.cap d') (pole d')
        refine Eq.trans ?_ (map_smul L (-(1 : ℝ)) _)
        exact congrArg L (by simp [side]))
    (fun b hb => absurd (Y.bdryEquiv.surjective b) hb)
  -- the caps
  let P : ArcPairs (E.withMarks hM).surface :=
    { num := 2
      cap := Y.pairCap E
      colour := pairColour i j i' j'
      coupon := fun n => match n with
        | 0 => (TensorCat.ribbonScalarDim k θ i)⁻¹ • e.inv
        | 1 => (TensorCat.ribbonScalarDim k θ j)⁻¹ • e'.inv
      contMDiffOn_cap := fun n b => by
        obtain ⟨O, hO, hsub, hs⟩ := Y.exists_contMDiffOn_pairCap E n b
        exact ⟨O, hO, (hemisphere_subset_sphereCap hε b).trans hsub, hs⟩
      cap_injective := fun n m b c p p' hp hp' h =>
        Y.pairCap_injective E (hcapA hp) (hcapA hp') h
      cap_positive := fun n b p hp v w hv hw h =>
        Y.isPositiveFrame_pairCap E n (hcapA hp) hv hw h
      mark := fun n b => ⟨q (n, b), rfl, hqM ⟨_, rfl⟩, rfl, rfl, 1, one_pos,
        (one_smul ℝ (q (n, b)).vec).symm⟩
      mark_unique := fun n b p hp m hm h => by
        rcases hMcases m hm with ⟨a, rfl⟩ | ⟨m₀, hm₀, hx, hpt, -⟩
        · obtain ⟨-, rfl, h2⟩ := Y.pairCap_injective E (hcapA hp)
            (hcapA (pole_mem_hemisphere a.2)) h.symm
          exact h2
        · refine absurd ?_ (Y.rest_ne_cap hf hx (mirror_mem_hemisphere (b := pairSheet n) hp))
          rw [← (hgs _ hx).1, ← hpt, h]
          exact Y.incl_pairCap_fst E n b p }
  -- where the caps are
  have hcl : ∀ s : E.surface.surface.carrier, ∀ b, ∀ p ∈ hemisphere b,
      Y.cap b p = (E.incl s).1 → ∃ n, s = Y.pairCap E n b (mirror (pairSheet n) p) := by
    intro s b p hp h
    have hi := (Y.cap_positive b p (hcapA hp)).1
    rw [h] at hi
    have hne : (E.incl s).2 ≠ 0 := fun e => (𝓡∂ 2).disjoint_interior_boundary.le_bot
      ⟨hi, (E.snd_eq_zero_iff_mem_boundary s).1 e⟩
    obtain ⟨β, hβ⟩ : ∃ β, 0 < side β * (E.incl s).2 := by
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact ⟨false, by simp [side]; linarith⟩
      · exact ⟨true, by simpa [side] using h'⟩
    obtain ⟨n, rfl⟩ := exists_pairSheet β
    exact ⟨n, by rw [pairCap, mirror_mirror, h]; exact E.eq_sheetLift hβ⟩
  have hopen : ∀ s, s ∉ P.openCaps → ∀ b, ∀ p ∈ hemisphere b, p.2.2 ≠ 0 →
      Y.cap b p ≠ (E.incl s).1 := fun s hs b p hp hz h => by
    obtain ⟨n, rfl⟩ := hcl s b p hp h
    exact hs (mem_iUnion₂.2 ⟨n, b, _, ⟨mirror_mem_hemisphere hp, hz⟩, rfl⟩)
  have hrestcl : ∀ s, ∀ x ∈ U, (E.incl s).1 = Y.rest x → s ∉ P.closedCaps := by
    intro s x hx hs h
    obtain ⟨n, b, p, hp, rfl⟩ := mem_iUnion₂.1 h
    exact Y.rest_ne_cap hf hx (mirror_mem_hemisphere (b := pairSheet n) hp)
      (hs.symm.trans (Y.incl_pairCap_fst E n b p))
  have hclrest : ∀ s, s ∉ P.closedCaps → ∃ x ∈ U, Y.rest x = (E.incl s).1 := by
    intro s hs
    have hno : ∀ b, ∀ p ∈ hemisphere b, Y.cap b p ≠ (E.incl s).1 := fun b p hp h => by
      obtain ⟨n, rfl⟩ := hcl s b p hp h
      exact hs (mem_iUnion₂.2 ⟨n, b, _, mirror_mem_hemisphere hp, rfl⟩)
    rcases Y.outer_cases hf (fun b p hp _ => hno b p hp) with h | ⟨b, p, hp, h⟩
    · exact h
    · exact absurd h (hno b p ⟨hp.1, by rw [hp.2, mul_zero]⟩)
  -- the rims
  have hmA : ∀ {n p}, p ∈ equator → mirror (pairSheet n) p ∈ equator := fun hp =>
    ⟨mirror_mem_roundSphere hp.1, hp.2⟩
  set γ : Fin 2 → ℝ × ℝ × ℝ → D.surface.surface.carrier := fun n p =>
    D.sheetLift (pairSheet n) (f (mirror (pairSheet n) p)) with hγ
  have hrimeq : ∀ n b p, p ∈ sphereCap r b → G (Y.pairCap E n b p) = γ n p := fun n b p hp => by
    show D.liftMap E ξ (E.sheetLift _ _) = _
    rw [D.liftMap_sheetLift E ξ _ (Y.cap_positive b _ (mirror_mem_sphereCap hp)).1,
      hξcap b _ (mirror_mem_sphereCap hp)]
  have hγπ : ∀ n p, (D.incl (γ n p)).1 = f (mirror (pairSheet n) p) := fun n p => by
    simp [hγ]
  refine ⟨E.withMarks hM, P, G, ⟨rfl, fun b p hp => ⟨?_, ?_⟩, rfl, rfl, fun s hs => ?_,
    fun s _ x hx h => hGs s x hx h⟩, ⟨fun s hs => ?_, fun s hs s' hs' h => ?_, ?_, fun t => ?_,
      fun m hm hc => ?_, fun m₀ hm₀ => ?_⟩, rfl⟩
  · show E.incl (E.sheetLift true (Y.cap b (mirror true p))) = _
    simp [side, Prod.ext_iff]
    rfl
  · show E.incl (E.sheetLift false (Y.cap b (mirror false p))) = _
    simp [side, Prod.ext_iff]
    rfl
  · refine (D.continuousWithinAt_liftMap E ξ (hξc _ fun b p hp hz => hopen s hs b p hp hz)
      fun hb => ?_).mono fun y hy b p hp hz => hopen y hy b p hp hz
    rcases Y.outer_cases hf (fun b p hp hz => hopen s hs b p hp hz) with
      ⟨x, hx, h⟩ | ⟨b, p, hp, h⟩
    · rw [← h, (hξ x hx).1]
      exact (Y.rest_smooth x hx).2.2.1 (h ▸ hb)
    · exact absurd (h ▸ hb) fun hb' => (𝓡∂ 2).disjoint_interior_boundary.le_bot
        ⟨(Y.cap_positive b p ⟨hp.1, by rw [hp.2, mul_zero]; linarith⟩).1, hb'⟩
  · obtain ⟨x, hx, h⟩ := hclrest s hs
    obtain ⟨-, hl, ho⟩ := hξ x hx
    rw [h] at hl ho
    exact E.isDoubling.lift_spec D.isDoubling (D.eventually_over_liftMap E ξ hl) hl ho
  · obtain ⟨x, hx, hs1⟩ := hclrest s hs
    obtain ⟨x', hx', hs2⟩ := hclrest s' hs'
    obtain ⟨h1, h2⟩ := hGs s x hx hs1.symm
    obtain ⟨h3, h4⟩ := hGs s' x' hx' hs2.symm
    rw [h] at h1 h2
    exact E.isDoubling.eq_of (by rw [← hs1, ← hs2, h1.symm.trans h3]) (h2.symm.trans h4)
  · refine ⟨γ, r, hε, fun n => ?_, fun n p hp v w hv hw hd => ?_, fun n m p hp p' hp' h => ?_,
      fun n p hp s hs h => ?_, fun n b p hp hz hside => hrimeq n b p ⟨hp, ?_⟩⟩
    · obtain ⟨O, hO, hsub, hfs⟩ := hf.contMDiffOn
      refine ⟨mirror (pairSheet n) ⁻¹' (O ∩ f ⁻¹' (𝓡∂ 2).interior X.carrier),
        (hfs.continuousOn.isOpen_inter_preimage hO
          ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))).preimage (mirror _).continuous,
        fun p hp => ⟨hsub (hf.equator_subset (hmA hp)),
          hf.circle_subset_interior ⟨_, hmA hp, rfl⟩⟩, fun p hp => ?_⟩
      exact (D.contMDiffAt_sheetLift_mirror (hfs.contMDiffAt (hO.mem_nhds hp.1))
        hp.2).contMDiffWithinAt
    · exact D.isPositiveFrame_sheetLift (hf.contMDiffAt_of_mem (hf.equator_subset (hmA hp)))
        (hf.circle_subset_interior ⟨_, hmA hp, rfl⟩)
        (hf.positive _ (hf.equator_subset (hmA hp))) hv hw hd
    · have h1 : f (mirror (pairSheet n) p) = f (mirror (pairSheet m) p') := by
        rw [← hγπ, h, hγπ]
      have h2 := hf.injOn (hf.equator_subset (hmA hp)) (hf.equator_subset (hmA hp')) h1
      have hi := hf.circle_subset_interior ⟨_, hmA (n := n) hp, rfl⟩
      have hn := D.sheetLift_sign (b := pairSheet n) hi
      have hm' := D.sheetLift_sign (b := pairSheet m) hi
      rw [show D.sheetLift (pairSheet n) _ = γ n p from rfl, h] at hn
      rw [h1] at hm'
      have hs : pairSheet n = pairSheet m := by
        change 0 < side (pairSheet n) * (D.incl (D.sheetLift (pairSheet m) _)).2 at hn
        revert hn hm'
        cases pairSheet n <;> cases pairSheet m <;> simp [side]
      obtain rfl := pairSheet_injective hs
      exact ⟨rfl, by rw [← mirror_mirror (pairSheet n) p, h2, mirror_mirror]⟩
    · obtain ⟨x, hx, hs1⟩ := hclrest s hs
      refine hx ⟨_, hmA (n := n) hp, ?_⟩
      rw [← (hGs s x hx hs1.symm).1, h, hγπ]
    · have := abs_lt.1 hz
      cases b <;> simp [side] <;> linarith
  · by_cases ht : (D.incl t).1 ∈ U
    · exact ⟨g t, fun h => hrestcl _ _ ht (hgs t ht).1
        (P.openCaps_subset_closedCaps h), hGg t ht⟩
    · obtain ⟨p, hp, hpx⟩ := not_not.1 ht
      have hi := hf.circle_subset_interior ⟨p, hp, hpx⟩
      have hne : (D.incl t).2 ≠ 0 := fun e => (𝓡∂ 2).disjoint_interior_boundary.le_bot
        ⟨hi, (D.snd_eq_zero_iff_mem_boundary t).1 e⟩
      obtain ⟨β, hβ⟩ : ∃ β, 0 < side β * (D.incl t).2 := by
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact ⟨false, by simp [side]; linarith⟩
        · exact ⟨true, by simpa [side] using h'⟩
      obtain ⟨n, rfl⟩ := exists_pairSheet β
      have hp' : mirror (pairSheet n) p ∈ sphereCap r true :=
        ⟨(hmA hp).1, by rw [(hmA (n := n) hp).2, mul_zero]; linarith⟩
      refine ⟨Y.pairCap E n true (mirror (pairSheet n) p), ?_, ?_⟩
      · intro h
        obtain ⟨m, c, u, ⟨hu, hz⟩, h⟩ := mem_iUnion₂.1 h
        obtain ⟨-, -, rfl⟩ := Y.pairCap_injective E (hcapA hu) hp' h
        exact hz (hmA (n := n) hp).2
      · rw [hrimeq n true _ hp', hγ]
        simp only
        rw [mirror_mirror, hpx]
        exact (D.eq_sheetLift hβ).symm
  · rcases hMcases m hm with ⟨a, rfl⟩ | ⟨m₀, hm₀, hx, hpt, hpos, hcol, hvec⟩
    · exact absurd ⟨a, rfl⟩ hc
    obtain ⟨pt, po, vec, hv0, co⟩ := m
    obtain rfl : pt = g m₀.pt := hpt
    refine ⟨hrestcl _ _ hx (hgs _ hx).1, m₀, hm₀, (hGg _ hx).symm, hpos.symm, hcol.symm, ?_⟩
    obtain ⟨hgd, -⟩ := D.isDoubling.lift_smooth E.isDoubling
      (((hUo.preimage (continuous_fst.comp D.incl.continuous)).eventually_mem hx).mono
        fun y hy => hgs y hy) (hr _ hx).1
    obtain ⟨-, hl, ho⟩ := hξ _ hx
    rw [← (hgs _ hx).1] at hl ho
    obtain ⟨hGd, -⟩ := E.isDoubling.lift_spec D.isDoubling (D.eventually_over_liftMap E ξ hl) hl ho
    have hev : G ∘ g =ᶠ[𝓝 m₀.pt] id :=
      ((hUo.preimage (continuous_fst.comp D.incl.continuous)).eventually_mem hx).mono
        fun y hy => hGg y hy
    refine (congrArg (mfderiv (𝓡 2) (𝓡 2) G (g m₀.pt)) hvec).trans ?_
    refine (mfderiv_comp_apply m₀.pt (hGd.mdifferentiableAt (by simp))
      (hgd.mdifferentiableAt (by simp)) m₀.vec).symm.trans ?_
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  · obtain ⟨m, hm, hpt, x, hx, hx'⟩ := hMsurj m₀ hm₀
    refine ⟨m, hm, ?_, ?_⟩
    · rintro ⟨⟨n, b⟩, h⟩
      refine Y.rest_ne_cap hf hx (pole_mem_hemisphere b) ?_
      rw [hx', ← h]
      exact (Y.incl_pairCap_fst E n b _).trans (congrArg (Y.cap b) (mirror_pole _ _))
    · have hxU : (D.incl m₀.pt).1 ∈ U := by
        rcases D.marks_over m₀ hm₀ with ⟨c, hc⟩ | ⟨c, hc⟩
        · exact hc ▸ hf.bulk_notMem c
        · exact hc ▸ hf.bdry_notMem c
      rw [hpt]
      exact hGg _ hxU

end DefectTQFT.FRS

end
