/-
The cup commutes with braids that keep off it.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Layer

/-!
# The cup commutes with moving strands

When the strands move over radii beyond the layer of the cup, that layer is the cup followed by
the moving strands and the tails.  A shift of the radius over the places of the strands, and of
them alone, makes them move before the cup, so the same map is also the moving strands followed by
the cup and the still strands with the tails.

## Main results

* `Lasagna.Cup.totalMap_cup_comm`: the two orders give equal maps.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter

noncomputable section

namespace Lasagna.Cup

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} (P : Strand k)
  {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (hδβ : δ ≤ β / 4)
  (hre : ∀ t, |t| ≤ β → (deriv (strandPoint P) t).re ≠ 0)

variable {w : Strand k → ℝ → ℂ}

/-- The shift of the radius that makes the strands move three times sooner and leaves the layer
alone. -/
theorem exists_sooner (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (hlow : ∀ a, ∀ ρ : ℝ, ρ ≤ 3 / 5 → w a ρ = a.point)
    (hhigh : ∀ a, ∀ ρ : ℝ, 4 / 5 ≤ ρ → w a ρ = a.point)
    (hball : ∀ a ρ, ‖w a ρ‖ < 1) (hoff : ∀ a, a.1 = P.1 → ∀ ρ, w a ρ ∉ window P δ) :
    ∃ Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ,
      (∀ i, Manifold.IsSupportedFamily (Ioo (1 / 6 : ℝ) 1 ×ˢ univ) (Φ i)) ∧
      (∀ i τ q, (Φ i τ q).2 = q.2) ∧
      (∀ (a : Strand k) ρ, ∀ᶠ z in 𝓝 (w a ρ),
        ∀ τ x, (Φ a.1 τ (x, z)).1 = (Φ a.1 τ (x, a.point)).1) ∧
      (∀ z ∈ window P δ, ∀ᶠ q in 𝓝 z, ∀ τ x, Φ P.1 τ (x, q) = (x, q)) ∧
      ∀ a : Strand k, ∀ x ∈ Icc (3 / 5 : ℝ) (4 / 5), Φ a.1 1 (x, a.point) = (1 / 3 * x, a.point) := by
  set G := ⋃ a ∈ {a : Strand k | a.1 = P.1}, w a '' Icc (3 / 5) (4 / 5)
  have hG : IsCompact G := (Set.toFinite _).isCompact_biUnion fun a _ =>
    isCompact_Icc.image (hw a).continuous
  have hmem : ∀ a, a.1 = P.1 → ∀ ρ, w a ρ ∈ G := fun a ha ρ => by
    refine mem_iUnion₂.2 ⟨a, ha, max (3 / 5) (min ρ (4 / 5)),
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩, ?_⟩
    rcases le_or_gt ρ (3 / 5) with h | h
    · rw [max_eq_left ((min_le_left _ _).trans h), hlow a _ le_rfl, hlow a _ h]
    · rcases le_or_gt (4 / 5) ρ with h' | h'
      · rw [min_eq_right h', max_eq_right (by norm_num), hhigh a _ le_rfl, hhigh a _ h']
      · rw [min_eq_left h'.le, max_eq_right h.le]
  have hW : IsClosed (window P δ) :=
    (isCompact_Icc.image (contDiff_point.continuous : Continuous (strandPoint P))).isClosed
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCW, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hG
    hW.isOpen_compl (fun z hz => by
      simp only [G, mem_iUnion, mem_image] at hz
      obtain ⟨a, ha, ρ, -, rfl⟩ := hz
      exact hoff a ha ρ)
  obtain ⟨ψ, hψ, -, hψ1, D, hD, -, hψ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_closedBall (0 : ℂ) 1) isOpen_univ (subset_univ _)
  have hsh : ∀ {φ : ℂ → ℝ} {K : Set ℂ}, ContDiff ℝ ∞ φ → IsCompact K →
      (∀ z ∉ K, φ z = 0) → _ := fun {φ K} hφ hK h0 =>
    Shape.exists_shift (r := (1 / 6 : ℝ)) (a := 3 / 5) (b := 4 / 5) (c := 1 / 3) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hφ
      (HasCompactSupport.intro hK h0)
  obtain ⟨Φ₁, hΦ₁, hz₁, hconst₁, hfix₁, hmul₁⟩ := hsh hχ hC hχ0
  obtain ⟨Φ₂, hΦ₂, hz₂, hconst₂, -, hmul₂⟩ := hsh hψ hD hψ0
  let Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ := fun i => if i = P.1 then Φ₁ else Φ₂
  have hball' : ∀ a ρ, w a ρ ∈ closedBall (0 : ℂ) 1 := fun a ρ => by
    simpa using (hball a ρ).le
  have hG1 : ∀ a : Strand k, a.1 = P.1 → χ a.point = 1 := fun a ha => by
    rw [← hlow a 0 (by norm_num)]
    exact hχ1.self_of_nhdsSet _ (hmem a ha 0)
  have hB1 : ∀ a : Strand k, ψ a.point = 1 := fun a => by
    rw [← hlow a 0 (by norm_num)]
    exact hψ1.self_of_nhdsSet _ (hball' a 0)
  refine ⟨Φ, fun i => ?_, fun i τ q => ?_, fun a ρ => ?_, fun z hz => ?_, fun a x hx => ?_⟩
  · by_cases h : i = P.1
    · simpa [Φ, h] using hΦ₁
    · simpa [Φ, h] using hΦ₂
  · by_cases h : i = P.1
    · simpa [Φ, h] using hz₁ τ q
    · simpa [Φ, h] using hz₂ τ q
  · by_cases h : a.1 = P.1
    · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet (hmem a h ρ))] with z hz τ x
      simp only [Φ, h, if_true]
      exact hconst₁ τ x z a.point (hz.trans (hG1 a h).symm)
    · filter_upwards [hψ1.filter_mono (nhds_le_nhdsSet (hball' a ρ))] with z hz τ x
      simp only [Φ, h, if_false]
      exact hconst₂ τ x z a.point (hz.trans (hB1 a).symm)
  · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hCW h hz] with q hq τ x
    simp only [Φ, if_true]
    exact hfix₁ τ (x, q) (hχ0 q hq)
  · by_cases h : a.1 = P.1
    · simp only [Φ, h, if_true]
      exact (hmul₁ a.point (hG1 a h)).self_of_nhdsSet x hx
    · simp only [Φ, h, if_false]
      exact (hmul₂ a.point (hB1 a)).self_of_nhdsSet x hx

/-- A shift that makes the strands move three times sooner gives the strands of the sooner
paths. -/
theorem map_sooner_strands (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (hlow : ∀ a, ∀ ρ : ℝ, ρ ≤ 3 / 5 → w a ρ = a.point)
    (hhigh : ∀ a, ∀ ρ : ℝ, 4 / 5 ≤ ρ → w a ρ = a.point)
    {Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΦ : ∀ i, Manifold.IsSupportedFamily (Ioo (1 / 6 : ℝ) 1 ×ˢ univ) (Φ i))
    (hz : ∀ i τ q, (Φ i τ q).2 = q.2)
    (hloc : ∀ (a : Strand k) ρ, ∀ᶠ z in 𝓝 (w a ρ),
      ∀ τ x, (Φ a.1 τ (x, z)).1 = (Φ a.1 τ (x, a.point)).1)
    (hmul : ∀ a : Strand k, ∀ x ∈ Icc (3 / 5 : ℝ) (4 / 5),
      Φ a.1 1 (x, a.point) = (1 / 3 * x, a.point)) :
    Shape.map (fun i => Φ i 1) (Shape.strands k w (Icc (1 / 6) 1)) =
      Shape.strands k (fun a ρ => w a (3 * ρ)) (Icc (1 / 6) 1) := by
  choose Ψ hΨ hinv using fun i => (hΦ i).exists_inverse
  let g : Strand k → ℝ → ℝ := fun a x => (Φ a.1 1 (x, a.point)).1
  let g' : Strand k → ℝ → ℝ := fun a x => (Ψ a.1 1 (x, a.point)).1
  have hΦg : ∀ a x, Φ a.1 1 (x, a.point) = (g a x, a.point) := fun a x => Prod.ext rfl (hz _ _ _)
  have hgg : ∀ a x, g' a (g a x) = x := fun a x => by
    show (Ψ a.1 1 (g a x, a.point)).1 = x
    rw [← hΦg, (hinv a.1 1 _).1]
  have hgg' : ∀ a y, g a (g' a y) = y := fun a y => by
    have e := (hinv a.1 1 (y, a.point)).2
    have e2 : (Ψ a.1 1 (y, a.point)).2 = a.point := by
      rw [← hz a.1 1 (Ψ a.1 1 (y, a.point)), e]
    show (Φ a.1 1 ((Ψ a.1 1 (y, a.point)).1, a.point)).1 = y
    rw [show ((Ψ a.1 1 (y, a.point)).1, a.point) = Ψ a.1 1 (y, a.point) from
      Prod.ext rfl e2.symm, e]
  have hend : ∀ a, ∀ x : ℝ, x ∉ Ioo (1 / 6 : ℝ) 1 → g a x = x := fun a x hx => by
    show (Φ a.1 1 (x, a.point)).1 = x
    rw [(hΦ a.1).eq_of_notMem 1 fun h => hx h.1]
  have hd : ∀ a, Differentiable ℝ (g a) := fun a =>
    (((hΦ a.1).contDiff 1).differentiable (by simp)).fst.comp
      (differentiable_id.prodMk (differentiable_const _))
  have hd' : ∀ a, Differentiable ℝ (g' a) := fun a =>
    (((hΨ a.1).contDiff 1).differentiable (by simp)).fst.comp
      (differentiable_id.prodMk (differentiable_const _))
  have hmono : ∀ a, StrictMono (g a) := fun a => by
    refine ((hd a).continuous.strictMono_of_inj
      fun x y h => (hgg a x).symm.trans ((congrArg (g' a) h).trans (hgg a y))).resolve_right ?_
    intro h
    have := h (show (0 : ℝ) < 1 by norm_num)
    rw [hend a 0 (fun h => by linarith [h.1]), hend a 1 (fun h => lt_irrefl _ h.2)] at this
    linarith
  have hJ : ∀ a, g a '' Icc (1 / 6) 1 = Icc (1 / 6) 1 := fun a => by
    have h0 := hend a (1 / 6) fun h => lt_irrefl _ h.1
    have h1 := hend a 1 fun h => lt_irrefl _ h.2
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h0.symm.trans_le ((hmono a).monotone hx.1), ((hmono a).monotone hx.2).trans_eq h1⟩
    · intro hy
      refine ⟨g' a y, ⟨?_, ?_⟩, hgg' a y⟩
      · rw [← (hmono a).le_iff_le, h0, hgg']
        exact hy.1
      · rw [← (hmono a).le_iff_le, h1, hgg']
        exact hy.2
  refine (Shape.map_shift_strands (fun i => ((hΦ i).contDiff 1).differentiable (by simp))
    (fun i q => hz i 1 q) w (fun a => (hw a).differentiable (by simp)) _ g g' hd hd' hgg hmono hJ
    fun a ρ _ => (hloc a ρ).mono fun z h x => h 1 x).trans ?_
  congr 1
  funext a y
  have hg1 : ∀ x ∈ Icc (3 / 5 : ℝ) (4 / 5), g a x = 1 / 3 * x := fun x hx => by
    show (Φ a.1 1 (x, a.point)).1 = _
    rw [hmul a x hx]
  have h35 := hg1 (3 / 5) ⟨le_rfl, by norm_num⟩
  have h45 := hg1 (4 / 5) ⟨by norm_num, le_rfl⟩
  by_cases h : g' a y ∈ Icc (3 / 5 : ℝ) (4 / 5)
  · have e := hgg' a y
    rw [hg1 _ h] at e
    congr 1
    linarith
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · have e := hmono a h
    rw [hgg', h35] at e
    rw [hlow a _ h.le, hlow a _ (by linarith)]
  · have e := hmono a h
    rw [hgg', h45] at e
    rw [hhigh a _ h.le, hhigh a _ (by linarith)]

include hδ hβ hδβ hre in
/-- **The cup commutes with moving strands** that keep off the window. -/
theorem totalMap_cup_comm (A : Theory.{v} R N) (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (hlow : ∀ a, ∀ ρ : ℝ, ρ ≤ 3 / 5 → w a ρ = a.point)
    (hhigh : ∀ a, ∀ ρ : ℝ, 4 / 5 ≤ ρ → w a ρ = a.point)
    (hconf : ∀ ρ, (fun a => w a ρ) ∈ strandConfigurations k)
    (hoff : ∀ a, a.1 = P.1 → ∀ ρ, w a ρ ∉ window P δ)
    {D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k P.1))}
    (hDb : ∀ x, (D.ball ()).toFun x = (2 / 3 : ℝ) • x)
    (hD : D.surface.HasShape T (cupShape P β))
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hEb : ∀ x, (E.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hE : E.surface.HasShape T (Shape.strands k w (Icc (1 / 2) 1)))
    {E₀ E₁ : Diagram (fun _ : Unit => cable T (addPair k P.1)) (cable T (addPair k P.1))}
    (hE₀b : ∀ x, (E₀.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hE₀ : E₀.surface.HasShape T (Shape.strands (addPair k P.1)
      (extendPaths P (Shape.constPath k) (tail P δ (startSlope β) 0) (tail P δ 1 Real.pi))
      (Icc (1 / 2) 1)))
    (hE₁b : ∀ x, (E₁.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hE₁ : E₁.surface.HasShape T (Shape.strands (addPair k P.1)
      (extendPaths P w (tail P δ (startSlope β) 0) (tail P δ 1 Real.pi)) (Icc (1 / 2) 1))) :
    A.totalMap E₀ ∘ₗ A.totalMap D ∘ₗ A.totalMap E = A.totalMap E₁ ∘ₗ A.totalMap D := by
  have hsm : ∀ a, ContDiff ℝ ∞ fun ρ => w a (3 * ρ) := fun a =>
    (hw a).comp (contDiff_const.mul contDiff_id)
  have hp : ∀ a : Strand k, a.1 = P.1 → a.point ∉ window P δ := fun a ha => by
    rw [← hlow a 0 (by norm_num)]
    exact hoff a ha 0
  have h3 : (1 / 3 : ℝ) ∈ Ioc (0 : ℝ) (1 / 3) := ⟨by norm_num, le_rfl⟩
  have h6 : (1 / 6 : ℝ) ∈ Ioc (0 : ℝ) (1 / 3) := ⟨by norm_num, by norm_num⟩
  obtain ⟨X₀, hX₀b, hX₀, -⟩ := exists_layerDiagram P hδ hβ hδβ hre T h3 (Shape.constPath k)
    (fun _ => contDiff_const) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ hab e => Strand.point_injective hab e) fun a ha _ => hp a ha
  obtain ⟨X₁, hX₁b, hX₁, -⟩ := exists_layerDiagram P hδ hβ hδβ hre T h3 w hw
    (fun a => hlow a _ (by norm_num)) (fun a => hhigh a _ (by norm_num))
    (fun a b ρ _ => (hconf ρ).2 a b) hoff
  obtain ⟨Y, hYb, hY, -⟩ := exists_layerDiagram P hδ hβ hδβ hre T h6 (fun a ρ => w a (3 * ρ)) hsm
    (fun a => hlow a _ (by norm_num)) (fun a => hhigh a _ (by norm_num))
    (fun a b ρ _ => (hconf (3 * ρ)).2 a b) fun a ha ρ => hoff a ha (3 * ρ)
  obtain ⟨Z, hZb, hZ, hZI⟩ := exists_layerDiagram P hδ hβ hδβ hre T h6 w hw
    (fun a => hlow a _ (by norm_num)) (fun a => hhigh a _ (by norm_num))
    (fun a b ρ _ => (hconf ρ).2 a b) hoff
  obtain ⟨L₀, hL₀b, hrad, hL₀⟩ := exists_radial_hasShape T k (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hscale := fun (v : Strand k → ℝ → ℂ) (hv : ∀ a, Differentiable ℝ (v a)) =>
    (Shape.scale_strands (show (0 : ℝ) < 1 / 3 by norm_num) v (Icc (1 / 2) 1) hv).trans
      (by rw [image_mul_left_Icc' (by norm_num), mul_one,
        show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num] :
        Shape.strands k (fun a ρ => v a (ρ / (1 / 3))) ((fun ρ => (1 / 3 : ℝ) * ρ) '' Icc (1 / 2) 1) =
          Shape.strands k (fun a ρ => v a (ρ / (1 / 3))) (Icc (1 / 6) (1 / 3)))
  have eY : A.totalMap Y = A.totalMap X₀ ∘ₗ A.totalMap E := by
    refine A.totalMap_comp E X₀ Y hEb hX₀b (fun x => by rw [hYb]; norm_num) hE hX₀ hY ?_
    rw [hscale w fun a => (hw a).differentiable (by simp),
      show (fun a (ρ : ℝ) => w a (ρ / (1 / 3))) = fun a ρ => w a (3 * ρ) from
        funext fun a => funext fun ρ => congrArg (w a) (by ring),
      Shape.strands_congr k (w := Shape.constPath k) (w' := fun a ρ => w a (3 * ρ))
        (J := Icc (1 / 3) 1) fun a ρ hρ => by
          filter_upwards [Ioi_mem_nhds (show 4 / 15 < ρ by linarith [hρ.1])] with x hx
          exact (hhigh a _ (by linarith [show 4 / 15 < x from hx])).symm,
      union_right_comm, union_comm (Shape.strands k _ (Icc (1 / 3) 1)),
      Shape.strands_Icc_union k (by norm_num) (by norm_num)]
  have eZ : A.totalMap Z = A.totalMap X₁ := by
    rw [A.totalMap_comp L₀ X₁ Z hL₀b hX₁b (fun x => by rw [hZb]; norm_num) hL₀ hX₁ hZ ?_,
      A.totalMap_of_isRadial L₀ hrad, LinearMap.comp_id]
    rw [hscale (Shape.constPath k) fun a => differentiable_const a.point,
      Shape.strands_congr k (w := fun a ρ => Shape.constPath k a (ρ / (1 / 3))) (w' := w)
        (J := Icc (1 / 6) (1 / 3)) fun a ρ hρ => by
          filter_upwards [Iio_mem_nhds (show ρ < 3 / 5 by linarith [hρ.2])] with x hx
          exact (hlow a x (le_of_lt hx)).symm,
      union_right_comm, union_comm (Shape.strands k w (Icc (1 / 3) 1)),
      Shape.strands_Icc_union k (by norm_num) (by norm_num)]
  obtain ⟨Φ, hΦ, hz, hloc, hfix, hmul⟩ := exists_sooner P hw hlow hhigh
    (fun a ρ => (hconf ρ).1 a) hoff
  have hmap : Shape.map (fun i => Φ i 1) (Shape.strands k w (Icc (1 / 6) 1) ∪
      Shape.arc P.1 (layerCurve P β δ) (layerInterval P β)) =
      Shape.strands k (fun a ρ => w a (3 * ρ)) (Icc (1 / 6) 1) ∪
        Shape.arc P.1 (layerCurve P β δ) (layerInterval P β) := by
    rw [Shape.map, image_union]
    refine congrArg₂ (· ∪ ·) (map_sooner_strands hw hlow hhigh hΦ hz hloc hmul)
      (Shape.map_eq_self (Φ := fun i => Φ i 1) ?_)
    rintro i p v ⟨u, -, c, -, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    filter_upwards [continuous_snd.continuousAt.eventually
      (hfix _ (layerPath_mem_window P hδ _))] with q hq
    exact hq 1 q.1
  have e : A.totalMap Y = A.totalMap Z := by
    refine A.totalMap_eq_of_timeShift Z Y (by norm_num) hZb hYb hZ hY hΦ hz ?_ hmap
      (fun j p v h => (hZI j p v h).1) fun j p v h => (hZI j p v h).2
    rintro j p v (⟨a, ρ, -, c, -, e⟩ | ⟨u, -, c, -, e⟩) <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, -⟩ := e
    · filter_upwards [hloc a ρ] with z h τ x
      rw [h τ x, (hloc a ρ).self_of_nhds τ x]
    · have h0 := hfix _ (layerPath_mem_window P hδ (β := β) (P.direction * u))
      filter_upwards [h0] with z h τ x
      rw [h τ x]
      exact ((congrArg Prod.fst (h0.self_of_nhds τ x)).symm :)
  rw [eY, eZ,
    totalMap_layer_eq P hδ hβ hδβ A (fun _ _ _ => rfl) hDb hD hE₀b hE₀ hX₀b hX₀,
    totalMap_layer_eq P hδ hβ hδβ A (fun a ρ h => hlow a ρ h.le) hDb hD hE₁b hE₁ hX₁b hX₁,
    LinearMap.comp_assoc] at e
  exact e

end Lasagna.Cup

end
