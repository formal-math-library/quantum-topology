import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideFraming
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SphereValue
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.IsPass
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.PassSlide

/-!
# The values of a knot off the cores of framed solid tori

A knot off the cores of framed solid tori forms with the cores framed links of the sphere in which
it is the component `0`.  Its values are the marked values of those in which it is balanced.  They
do not change under isotopy off the cores and, under the hypotheses of band slides, under passes:
a pass is a handle slide over a core followed by such an isotopy.

## Main definitions

* `SkeinStructure.NullType.IsCoreLink`: the framed links formed by a knot and the cores.
* `SkeinStructure.NullType.offCoreValues`: the values of the knot.

## Main results

* `SkeinStructure.NullType.offCoreValues_eq_of_isotopicOff`.
* `SkeinStructure.NullType.offCoreValues_eq_of_isPass`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Function
open Canon.FiniteType (Skeleton FramedChordSpace)

namespace SkeinStructure.NullType

variable {k m : ℕ} {ι α : Type*} {F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α}
  {κ : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {e : Fin m ≃ ι} {f : Fin m → ℤ}
  {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}

/-- The components of `L` are the knot `K` and the cores, numbered by `e` and framed by `f`. -/
structure IsCoreLink (κ : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (e : Fin m ≃ ι)
    (f : Fin m → ℤ) (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) : Prop where
  /-- The component `0` is the knot. -/
  knot : L.toLink 0 = K 0
  /-- The other components are the cores. -/
  core : ∀ i t, L.toLink i.succ t = κ (e i) (t, 0)
  /-- The cores have the framings `f`. -/
  framing : ∀ i, L.framing i.succ = f i

/-- The values of the knot `K` off the cores: the marked values of the framed links of `K` and
the cores in which `K` is balanced. -/
def offCoreValues (F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α)
    (κ : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (e : Fin m ≃ ι) (f : Fin m → ℤ)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Set α :=
  {v | ∃ L, IsCoreLink κ e f K L ∧ IsBalanced L ∧ IsSphereValue F L 0 v}

/-- The component `0` can be exchanged for the knots of any family off the cores. -/
theorem IsCoreLink.exists_family (h : IsCoreLink κ e f K L)
    {G : ℝ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => G p.1 0 p.2)
    (hoff : ∀ u, IsOffCores κ (G u)) :
    ∃ Φ : ℝ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1),
      (∀ c, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => Φ p.1 c p.2) ∧
        ∀ u, Φ u 0 = G u 0 ∧ ∀ i : Fin m, Φ u i.succ = L.toLink i.succ := by
  have hne : ∀ u s (i : Fin m) t, G u 0 s ≠ L.toLink i.succ t := fun u s i t he =>
    hoff u s (Set.mem_iUnion.2 ⟨e i, t, ((h.core i t).symm.trans he.symm)⟩)
  let Φ : ℝ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1) := fun u =>
    { isManifold := L.toLink.isManifold
      t2Space := L.toLink.t2Space
      toFun := Fin.cases (G u 0) fun i => L.toLink i.succ
      contMDiff' := fun c => by
        cases c using Fin.cases with
        | zero => exact (G u).contMDiff 0
        | succ i => exact L.toLink.contMDiff i.succ
      periodic' := fun c => by
        cases c using Fin.cases with
        | zero => exact (G u).periodic 0
        | succ i => exact L.toLink.periodic i.succ
      mfderiv_ne_zero' := fun c t => by
        cases c using Fin.cases with
        | zero => exact (G u).mfderiv_ne_zero 0 t
        | succ i => exact L.toLink.mfderiv_ne_zero i.succ t
      injective' := fun c d s t he => by
        cases c using Fin.cases with
        | zero =>
          cases d using Fin.cases with
          | zero => exact ⟨rfl, ((G u).injective he).2⟩
          | succ j => exact absurd he (hne u s j t)
        | succ i =>
          cases d using Fin.cases with
          | zero => exact absurd he.symm (hne u t i s)
          | succ j => exact L.toLink.injective he }
  refine ⟨Φ, fun c => ?_, fun u => ⟨rfl, fun i => rfl⟩⟩
  cases c using Fin.cases with
  | zero => exact hG
  | succ i => exact (L.toLink.contMDiff i.succ).comp contMDiff_snd

/-- Knots isotopic off the cores: the values of the first are values of the second. -/
theorem offCoreValues_subset_of_isotopicOff (h : IsotopicOff κ K K') :
    offCoreValues F κ e f K ⊆ offCoreValues F κ e f K' := by
  rintro v ⟨L, hL, hb, hv⟩
  obtain ⟨G, hG, hG₀, hG₁, hoff⟩ := h
  obtain ⟨Φ, hΦ, hΦG⟩ := hL.exists_family hG hoff
  have h₀ : Φ 0 = L.toLink := by
    refine Knot.Link.ext fun c t => ?_
    cases c using Fin.cases with
    | zero => rw [(hΦG 0).1, hG₀, hL.knot]
    | succ i => rw [(hΦG 0).2 i]
  have hiso : L.toLink.IsotopicB
      (⟨Φ 1, L.framing⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (m + 1)).toLink :=
    ⟨Φ, hΦ, h₀, rfl⟩
  refine ⟨⟨Φ 1, L.framing⟩, ⟨?_, fun i t => ?_, hL.framing⟩, hb.of_isotopicB hiso fun c => rfl,
    hv.of_isotopicB hiso fun c => rfl⟩
  · rw [← hG₁]
    exact (hΦG 1).1
  · exact (congrFun ((hΦG 1).2 i) t).trans (hL.core i t)

/-- **Knots isotopic off the cores have the same values.** -/
theorem offCoreValues_eq_of_isotopicOff (h : IsotopicOff κ K K') :
    offCoreValues F κ e f K = offCoreValues F κ e f K' := by
  refine (offCoreValues_subset_of_isotopicOff h).antisymm (offCoreValues_subset_of_isotopicOff ?_)
  obtain ⟨G, hG, hG₀, hG₁, hoff⟩ := h
  refine ⟨fun u => G (1 - u), ?_, ?_, ?_, fun u => hoff _⟩
  · exact hG.comp
      (((contMDiff_const (c := (1 : ℝ))).sub contMDiff_fst).prodMk contMDiff_snd)
  · simpa only [sub_zero] using hG₁
  · simpa only [sub_self] using hG₀

/-- A handle slide stays one when the slid component's framing is changed by the same amount in
both links. -/
theorem isHandleSlideAt_of_framing {n : ℕ} {σ : Fin n ≃ Fin n} {i j : Fin n}
    {L L' M M' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Kirby.IsHandleSlideAt σ i j L L')
    (hl : M.toLink = L.toLink) (hl' : M'.toLink = L'.toLink)
    (hf : ∀ c, c ≠ i → M.framing c = L.framing c)
    (hf' : ∀ c, c ≠ i → M'.framing (σ c) = L'.framing (σ c))
    (hd : M'.framing (σ i) - L'.framing (σ i) = M.framing i - L.framing i) :
    Kirby.IsHandleSlideAt σ i j M M' := by
  obtain ⟨lL, fL⟩ := L
  obtain ⟨lM, fM⟩ := M
  obtain ⟨lL', fL'⟩ := L'
  obtain ⟨lM', fM'⟩ := M'
  dsimp only at hl hl' hf hf' hd
  subst hl hl'
  obtain ⟨hij, hkeep, ε, T, b, hT, hbk, hbT, hsum, hc₁, hc₂, hfr⟩ := h
  refine ⟨hij, fun c hc => ⟨(hkeep c hc).1, ?_⟩, ε, T, b, ?_, hbk, hbT, hsum, hc₁, hc₂, ?_⟩
  · exact ((hf' c hc).trans (hkeep c hc).2).trans (hf c hc).symm
  · exact hT.trans (hf j hij.symm).symm
  · have h1 := hf j hij.symm
    dsimp only at hfr ⊢
    linarith

/-- **A pass keeps the values.**  The framings `f` are those of the solid tori. -/
theorem offCoreValues_eq_of_isPass {ρ : α → α}
    (hκ : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ)
    (hfr : ∀ (i : Fin m) (P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (w : ℂ),
      0 < ‖w‖ → ‖w‖ < 1 →
      (∀ t, P 0 t = κ (e i) (t, 0)) → (∀ t, P 1 t = κ (e i) (t, w)) →
      P.sphereLinkingNumber 0 1 = f i)
    (hm : m + 1 = k + 2) (hF : IsDoublingInvariant F) (hsym : IsSymmetricBeside F)
    (hρ : IsReversalCompatible F ρ) (hK : IsOffCores κ K) (h : IsPass κ K K') :
    offCoreValues F κ e f K = offCoreValues F κ e f K' := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro v ⟨L, hL, hb, hv⟩
    obtain ⟨i, K₂, L', sg, hiso, hK₂, -, -, hslide, hdir⟩ :=
      IsPass.exists_isHandleSlideAt hκ e L hL.knot hL.core
        (fun i P w h₀ h₁ hP hP' =>
          (hfr i P w (norm_pos_iff.2 h₀) h₁ hP hP').trans (hL.framing i).symm) h
    rw [offCoreValues_eq_of_isotopicOff hiso]
    refine ⟨L', ⟨hK₂, fun a t => ?_, fun a => ?_⟩, (isBalanced_iff_of_slide hslide).1 hb, ?_⟩
    · exact (congrFun (hslide.2.1 a.succ a.succ_ne_zero).1 t).trans (hL.core a t)
    · exact (hslide.2.1 a.succ a.succ_ne_zero).2.trans (hL.framing a)
    · exact hv.of_isHandleSlideAt hF hsym hρ hslide hdir
  · intro v hv'
    obtain ⟨L₁, hL₁, hb₁, hv₁⟩ := hv'
    obtain ⟨Φ, -, hΦG⟩ := hL₁.exists_family
      (G := fun _ => K) ((K.contMDiff 0).comp contMDiff_snd) fun _ => hK
    have hL₀ : IsCoreLink κ e f K ⟨Φ 0, L₁.framing⟩ :=
      ⟨(hΦG 0).1, fun a t => (congrFun ((hΦG 0).2 a) t).trans (hL₁.core a t), hL₁.framing⟩
    obtain ⟨i, K₂, L', sg, hiso, hK₂, -, -, hslide, hdir⟩ :=
      IsPass.exists_isHandleSlideAt hκ e _ hL₀.knot hL₀.core
        (fun i P w h₀ h₁ hP hP' =>
          (hfr i P w (norm_pos_iff.2 h₀) h₁ hP hP').trans (hL₀.framing i).symm) h
    obtain ⟨L₂, hL₂, hb₂, hv₂⟩ :=
      (offCoreValues_eq_of_isotopicOff hiso).subset ⟨L₁, hL₁, hb₁, hv₁⟩
    let M : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1) :=
      ⟨Φ 0, Fin.cases (L₁.framing 0 + (L₂.framing 0 - L'.framing 0)) f⟩
    have hl : L₂.toLink = L'.toLink := by
      refine Knot.Link.ext fun c t => ?_
      cases c using Fin.cases with
      | zero => rw [hL₂.knot, hK₂]
      | succ a =>
        rw [hL₂.core a t]
        exact ((congrFun (hslide.2.1 a.succ a.succ_ne_zero).1 t).trans (hL₀.core a t)).symm
    have hM : Kirby.IsHandleSlideAt (Equiv.refl _) 0 i.succ M L₂ := by
      refine isHandleSlideAt_of_framing hslide rfl hl (fun c hc => ?_) (fun c hc => ?_) ?_
      · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 hc
        exact (hL₁.framing a).symm
      · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 hc
        exact (hL₂.framing a).trans
          ((hslide.2.1 a.succ a.succ_ne_zero).2.trans (hL₁.framing a)).symm
      · simp only [M, Equiv.refl_apply, Fin.cases_zero]
        ring
    obtain ⟨w, hw⟩ := exists_isSphereValue (F := F) M 0 hm
    have hdir' : Kirby.Codirected (L₂.toLink.component 0) (M.toLink.component 0) := hl.symm ▸ hdir
    have hvw : v = w := hv₂.unique hsym (hw.of_isHandleSlideAt hF hsym hρ hM hdir')
    exact ⟨M, ⟨(hΦG 0).1, hL₀.core, fun a => rfl⟩, (isBalanced_iff_of_slide hM).2 hb₂, hvw ▸ hw⟩

end SkeinStructure.NullType

end
