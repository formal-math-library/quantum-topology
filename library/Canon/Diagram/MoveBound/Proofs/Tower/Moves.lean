/-
A piecewise linear homeomorphism of bounded complexity gives boundedly many moves.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.MappedChains
import Canon.Diagram.MoveBound.Proofs.Tower.MappedSlides
import Canon.Diagram.MoveBound.Proofs.Tower.RefinedRounding
import Canon.Diagram.MoveBound.Proofs.Tower.SlideCount
import Canon.Diagram.MoveBound.Proofs.Tower.Translation

/-!
# Moves from a piecewise linear homeomorphism

Let polygons `w` be the image of polygons `v` under a homeomorphism `h` which is piecewise linear
within `N`.  Slide `v` far away, out of the set moved by `h`, and carry this chain of slides along
`h`: this joins `w` to the translated polygons, as the chain itself does `v`.  So roundings of
`v` and `w` differ by a number of moves bounded by a tower of height `8` in the numbers of
vertices and `N`.

## Main results

* `LowDimensionalTopology.Tower.joinedWithin_of_isPLWithin`.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

open Diagram

variable {k : ℕ}

/-- Translated polygons are the images under the translation. -/
private theorem isImage_translate {m : ℕ}
    (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) :
    IsImage (fun x => x + c) v fun a => v a + c := fun i =>
  ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun t => by
    simp only [polyCurve_eq_edgePoint, edgePoint, id]
    module⟩

/-- An image depends on the map on the polygons only. -/
private theorem IsImage.congr {m m' : ℕ}
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {v' : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)}
    (h : IsImage f v v') (hfg : ∀ i t, f (polyCurve v i t) = g (polyCurve v i t)) :
    IsImage g v v' := fun i => by
  obtain ⟨φ, hc, hm, hp, hφ⟩ := h i
  exact ⟨φ, hc, hm, hp, fun t => by rw [hφ, hfg]⟩

/-- A chain of slides carried along a piecewise linear homeomorphism: images of its two ends on a
larger number of vertices are joined by boundedly many slides. -/
private theorem exists_mapped_chain {M N r S : ℕ} [NeZero M] [NeZero ((r + 1) * M)]
    {h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)} (hh : IsPLWithin N h)
    (hM : 4 ≤ M) (hk : 0 < k) (hr : (k * M + 2) ^ 8 * 8 ^ (N + 2) ≤ r)
    (u : Fin (S + 1) → Fin k × ZMod M → EuclideanSpace ℝ (Fin 3))
    (h0 : IsEmbedded (cyclicNext (Fin k) M) (u 0))
    (hu : ∀ j : Fin S, Slide (cyclicNext (Fin k) M) (u j.castSucc) (u j.succ)) :
    ∃ P Q : Fin k × ZMod ((r + 1) * M) → EuclideanSpace ℝ (Fin 3), IsImage h (u 0) P ∧
      IsImage h (u (Fin.last S)) Q ∧
      SlidesWithin (cyclicNext (Fin k) ((r + 1) * M))
        (S * (((r + 1) * (k * M) + N + 2) ^ 8 + (k * ((r + 1) * M) + 2) ^ 4)) P Q := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have : NeZero (r * M) := ⟨Nat.mul_ne_zero hr0.ne' (NeZero.ne M)⟩
  refine exists_slidesWithin_image (m₁ := r * M)
    ((Nat.mul_lt_mul_right (NeZero.pos M)).2 r.lt_succ_self)
    ?_ h.injective (fun x y hxy => ?_) (fun x y hxy => ?_) u hu
    ⟨(⟨0, hk⟩, 0), u 0 (⟨0, hk⟩, 0), (Function.update_eq_self _ _).symm, fun τ _ => ?_⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left M r.succ_pos)
  · obtain ⟨x', -, -, -, -, hx', -⟩ := exists_slides_map hM hh hxy r hr
    exact ⟨x', hx'⟩
  · obtain ⟨x', y', T, γ, hT, hx', hy', hγ0, hγT, hγ⟩ :=
      exists_slides_map hM hh hxy (r + 1) (hr.trans r.le_succ)
    refine ⟨x', y', hx', hy', T, hT, fun i => γ ⟨min i T, by omega⟩, ?_, ?_, fun i hi => ?_⟩
    · rw [← hγ0]; exact congrArg γ (Fin.ext (Nat.zero_min T))
    · rw [← hγT]; exact congrArg γ (Fin.ext (Nat.min_self T))
    · convert hγ ⟨i, hi⟩ using 3 <;> simp [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
  · rw [show (1 - τ) • u 0 (⟨0, hk⟩, 0) + τ • u 0 (⟨0, hk⟩, 0) = u 0 (⟨0, hk⟩, 0) by module,
      Function.update_eq_self]
    exact h0

/-- The counts of the proof lie below a tower of height `8`. -/
private theorem count_le {K km m' N r₁ r₂ : ℕ} (hK : 6 ≤ K) (hkm : 3 * km ≤ 3 * K) (hm' : m' ≤ K)
    (hN : N ≤ K) (hr₁ : r₁ = (3 * km + 2) ^ 4)
    (hr₂ : r₂ = (r₁ * (3 * km) + 2) ^ 8 * 8 ^ (N + 2) + 3 * m' + 1)
    {S S₁ B C V : ℕ} (hS : S ≤ (r₁ * (3 * km) + 2) ^ 4) (hV : V = r₂ * (r₁ * (3 * km)) + 2)
    (hB : B = (r₂ * (r₁ * (3 * km)) + N + 2) ^ 8) (hC : C = V ^ 4)
    (hS₁ : S₁ ≤ C + S * (B + C) + C + S * (B + C) + C) :
    (S₁ + V) * V ^ 8 ≤ iteratedExp 8 K := by
  set P := 2 ^ K with hP
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hP64 : 64 ≤ P := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hK)
  have hKP : 3 * K + 2 ≤ P := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
    have : d < 2 ^ d := Nat.lt_two_pow_self
    rw [hP, pow_add]
    omega
  -- four of the terms, the bases being at least two
  have up : ∀ {a i j : ℕ}, a ≤ P ^ i → i + 1 ≤ j → 4 * a ≤ P ^ j := fun {a i j} h hij =>
    calc 4 * a ≤ P ^ 1 * P ^ i := Nat.mul_le_mul (by rw [pow_one]; omega) h
      _ = P ^ (1 + i) := (pow_add P 1 i).symm
      _ ≤ P ^ j := Nat.pow_le_pow_right hP1 (by omega)
  have two : 2 ≤ P ^ 1 := by rw [pow_one]; omega
  have lift : ∀ {a i j : ℕ}, a ≤ P ^ i → i ≤ j → a ≤ P ^ j := fun h hij =>
    h.trans (Nat.pow_le_pow_right hP1 hij)
  have mul : ∀ {a b i j : ℕ}, a ≤ P ^ i → b ≤ P ^ j → a * b ≤ P ^ (i + j) := fun h h' =>
    (Nat.mul_le_mul h h').trans (pow_add P _ _).ge
  have pw : ∀ {a i : ℕ} (e : ℕ), a ≤ P ^ i → a ^ e ≤ P ^ (i * e) := fun e h =>
    (Nat.pow_le_pow_left h e).trans (pow_mul P _ _).ge
  have one : ∀ i, 1 ≤ P ^ i := fun i => Nat.one_le_pow _ _ hP1
  have big : ∀ {i}, 1 ≤ i → 64 ≤ P ^ i := fun {i} hi =>
    hP64.trans (Nat.le_self_pow (by omega) P)
  have hkmP : 3 * km ≤ P ^ 1 := by rw [pow_one]; omega
  have hr₁P : r₁ ≤ P ^ 8 := hr₁ ▸ pw (i := 2) 4 (by
    have := up hkmP (le_refl 2); have := big (show 1 ≤ 2 by omega); omega)
  have hVM : r₁ * (3 * km) + 2 ≤ P ^ 10 := by
    have := up (mul hr₁P hkmP) (le_refl 10); have := big (show 1 ≤ 10 by omega); omega
  have h8 : 8 ^ (N + 2) ≤ P ^ 4 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, hP, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm'P : 3 * m' + 2 ≤ P ^ 84 := lift (i := 1) (by rw [pow_one]; omega) (by omega)
  have hr₂P : r₂ ≤ P ^ 86 := by
    have := up (mul (pw 8 hVM) h8) (show 10 * 8 + 4 + 1 ≤ 86 by omega)
    have := up hm'P (show 84 + 1 ≤ 86 by omega)
    rw [hr₂]; omega
  have hmul : r₂ * (r₁ * (3 * km)) ≤ P ^ 96 := mul (i := 86) (j := 10) hr₂P (by omega)
  have hVP : V ≤ P ^ 97 := by
    have := up hmul (le_refl 97); have := big (show 1 ≤ 97 by omega); omega
  have hBP : B ≤ P ^ (97 * 8) := hB ▸ pw (i := 97) 8 (by
    have := up hmul (le_refl 97)
    have : N + 2 ≤ P ^ 96 := lift (i := 1) (by rw [pow_one]; omega) (by omega)
    have := up this (le_refl 97)
    omega)
  have hCP : C ≤ P ^ 776 := hC ▸ lift (pw 4 hVP) (by omega)
  have hSP : S ≤ P ^ 40 := hS.trans (pw 4 hVM)
  have hBC : B + C ≤ P ^ 777 := by
    have := up hBP (le_refl 777); have := up hCP (le_refl 777); omega
  have hS₁P : S₁ ≤ P ^ 819 := by
    have h₁ := up (mul hSP hBC) (show 40 + 777 + 1 ≤ 818 by omega)
    have h₂ : C ≤ P ^ 817 := lift hCP (by omega)
    have h₃ := up (a := C) h₂ (show 817 + 1 ≤ 818 by omega)
    have h₄ := up (a := P ^ 818) le_rfl (show 818 + 1 ≤ 819 by omega)
    omega
  have hlast : (S₁ + V) * V ^ 8 ≤ P ^ (820 + 776) := mul (by
    have := up hS₁P (le_refl 820)
    have : V ≤ P ^ 819 := lift hVP (by omega)
    have := up this (le_refl 820)
    omega) (pw 8 hVP)
  refine hlast.trans ?_
  rw [hP, ← pow_mul]
  have h3 : K * (820 + 776) ≤ 2 ^ (2 ^ K) := by
    calc K * (820 + 776) ≤ 2 ^ K * 2 ^ 11 :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (by norm_num)
      _ = 2 ^ (K + 11) := (pow_add 2 K 11).symm
      _ ≤ 2 ^ (2 ^ K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 ^ (K * (820 + 776)) ≤ 2 ^ 2 ^ 2 ^ K := Nat.pow_le_pow_right (by norm_num) h3
    _ = iteratedExp 3 K := by simp only [iteratedExp_succ, iteratedExp_zero]
    _ ≤ iteratedExp 8 K := iteratedExp_le_iteratedExp (by norm_num) le_rfl

/-- **Moves from a piecewise linear homeomorphism.**  Roundings of polygons and of their image
under a homeomorphism that is piecewise linear within `N` are joined within a tower of height `8`
in the numbers of vertices and `N`. -/
theorem joinedWithin_of_isPLWithin {m m' N : ℕ} [NeZero m] [NeZero m']
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)} {E E' : PlaneDiagram k}
    (hm : 3 ≤ m) (hm' : 3 ≤ m') (hv : IsEmbedded (cyclicNext (Fin k) m) v)
    (hreg : Regular (cyclicNext (Fin k) m) v) (hw : IsEmbedded (cyclicNext (Fin k) m') w)
    (hreg' : Regular (cyclicNext (Fin k) m') w) (hh : IsPLWithin N h) (himg : IsImage h v w)
    (hE : IsRoundingOf E v) (hE' : IsRoundingOf E' w) :
    JoinedWithin (iteratedExp 8 (k * m + k * m' + N)) E E' := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [show E = E' from PlaneDiagram.ext (fun i => i.elim0) fun i => i.elim0]
    exact joinedWithin_of_planeIsotopic (PlaneDiagram.PlaneIsotopic.refl E') _
  -- a refinement with at least four vertices
  set M₁ := 3 * m with hM₁
  have : NeZero M₁ := ⟨by omega⟩
  obtain ⟨v₁, hv₁, hev₁, hrv₁, -⟩ := exists_refinement (M := M₁) hv hreg le_rfl hE
  -- slides out of the moved set
  obtain ⟨R, hR⟩ := hh.isBounded_moved.exists_norm_le
  set r₁ := (k * M₁ + 2) ^ 4 with hr₁
  have : NeZero (r₁ * M₁) := ⟨Nat.mul_ne_zero (by positivity) (by omega)⟩
  obtain ⟨c, v₂, S, u, hS, hv₂, hu0, huS, hu, hfar⟩ :=
    exists_slides_translate hev₁ hrv₁ (R + 1) r₁ le_rfl
  have hev₂ := hv₂.isEmbedded Function.injective_id hev₁
  have hev₂c : IsEmbedded (cyclicNext (Fin k) (r₁ * M₁)) fun a => v₂ a + c :=
    (isImage_translate v₂ c).isEmbedded (add_left_injective c) hev₂
  have hfix : ∀ i t, h (polyCurve (fun a => v₂ a + c) i t) = polyCurve (fun a => v₂ a + c) i t := by
    intro i t
    obtain ⟨φ, -, -, -, hφ⟩ := isImage_translate v₂ c i
    obtain ⟨ψ, -, -, -, hψ⟩ := hv₂ i
    rw [hφ, hψ, polyCurve_eq_edgePoint, id]
    by_contra hne
    linarith [hR _ hne, hfar (i, ((⌊ψ (φ t)⌋ : ℤ) : ZMod M₁)) _
      ⟨Int.fract_nonneg (ψ (φ t)), (Int.fract_lt_one (ψ (φ t))).le⟩]
  -- a common number of vertices
  set r₂ := (k * (r₁ * M₁) + 2) ^ 8 * 8 ^ (N + 2) + 3 * m' with hr₂
  set M₃ := (r₂ + 1) * (r₁ * M₁) with hM₃
  have hM₁M₂ : M₁ ≤ (r₁ * M₁) := Nat.le_mul_of_pos_left _ (by positivity)
  have hM₂M₃ : (r₁ * M₁) < M₃ := by
    rw [hM₃, add_mul, one_mul]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos (by omega) (by omega))
  have hm'M₃ : 3 * m' ≤ M₃ :=
    le_trans (show 3 * m' ≤ r₂ + 1 by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have : NeZero M₃ := ⟨by omega⟩
  obtain ⟨v₄, hv₄, hev₄, hrv₄, hE₄⟩ := exists_refinement (M := M₃) hv hreg (by omega) hE
  obtain ⟨w₄, hw₄, -, hrw₄, hE₄'⟩ := exists_refinement (M := M₃) hw hreg' hm'M₃ hE'
  -- the chain and its image on that number of vertices
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hchain₀⟩ := exists_mapped_chain (r := r₂)
    (h := Homeomorph.refl _) (N := N)
    ⟨⟨∅, by simp, fun _ => ⟨ContinuousAffineMap.id ℝ _, fun x _ => rfl⟩⟩,
      by simp⟩ (by omega) hk (Nat.le_add_right _ _) u (hu0 ▸ hev₂) hu
  obtain ⟨P, Q, hP, hQ, hchain⟩ := exists_mapped_chain (r := r₂) hh (by omega) hk
    (Nat.le_add_right _ _) u (hu0 ▸ hev₂) hu
  rw [hu0] at hP₀ hP
  rw [huS] at hQ₀ hQ
  have glue₀ := exists_slides_of_isImage (show m < M₃ by omega) (by omega) hv hv₄
    (show IsImage id v P₀ from (hv₁.trans hv₂).trans hP₀)
  have glue₁ := exists_slides_of_isImage hM₂M₃ (by omega) hev₂c
    (show IsImage id (fun a => v₂ a + c) Q₀ from hQ₀) (hQ.congr hfix)
  have glue₂ := exists_slides_of_isImage (show m' < M₃ by omega) (by omega) hw
    (himg.between (show IsImage h v P from (hv₁.trans hv₂).trans hP)) hw₄
  obtain ⟨S₁, γ, hS₁, hγ0, hγS, hγ⟩ :=
    ((((glue₀.trans hchain₀).trans glue₁).trans hchain.symm).trans glue₂).exists_fin
  refine (joinedWithin_of_slides (by omega)
    γ hγ0 hγS hγ hev₄ hrv₄ hrw₄ hE₄ hE₄').mono ?_
  have hkm : k * M₁ = 3 * (k * m) := by rw [hM₁]; ring
  have hkM₂ : k * (r₁ * M₁) = r₁ * (3 * (k * m)) := by rw [← hkm]; ring
  have hkM₃ : k * M₃ = (r₂ + 1) * (r₁ * (3 * (k * m))) := by rw [hM₃, ← hkM₂]; ring
  have hm'k : m' ≤ k * m' := Nat.le_mul_of_pos_left _ hk
  have hmk : m ≤ k * m := Nat.le_mul_of_pos_left _ hk
  rw [hkM₃] at hS₁ ⊢
  rw [hkM₂] at hS₁ hr₂
  rw [hkm] at hS hr₁
  rw [add_assoc S₁]
  exact count_le (K := k * m + k * m' + N) (km := k * m) (m' := m') (N := N) (r₁ := r₁)
    (r₂ := r₂ + 1) (by omega) (by omega) (by omega) (by omega) hr₁ (by rw [hr₂]) hS rfl rfl rfl hS₁

end LowDimensionalTopology.Tower
