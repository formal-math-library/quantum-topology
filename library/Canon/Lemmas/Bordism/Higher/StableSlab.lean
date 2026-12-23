import Canon.Lemmas.Bordism.Higher.SlabExists
import Canon.Lemmas.Bordism.Higher.SlabGluing
import Canon.Lemmas.Bordism.Higher.SlabTrack

/-!
# Slabs in a space of sequences

The class of a slab does not depend on the finite-dimensional space in which it lies, and is defined
for subsets of `ℝ^∞ × ℝ`. It is computed for the tracks of levels in families of bordisms.

## Main definitions

* `HigherBord.IsStablyPlaced F j`: the closed manifold `M` is embedded by `j` onto a subset `F` of
  `ℝ^∞`.
* `HigherBord.IsStableSlab S j j' f`: the class `f` is that of the part of `S` between the levels
  `0` and `1`.
* `HigherBord.levelTrack h q S`: the track of heights and points of the simplex in a family `S`.
-/

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace HigherBord

open Unoriented.BordismB (ClosedManifold)
open Unoriented (BordismB)

variable {k : ℕ} {M N P : ClosedManifold k}

/-- The map `j` embeds the closed manifold `M` onto the subset `F` of `ℝ^∞`. -/
def IsStablyPlaced (F : Set (ℕ → ℝ)) (j : M.carrier → ℕ → ℝ) : Prop :=
  ∃ (r : ℕ) (e : M.carrier → Fin r → ℝ), (ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e ∧ Injective e ∧
    ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x)) ∧ (∀ x, extendZero r (e x) = j x) ∧
      range j = F

/-- If a vector of `ℝ^r` lies in `ℝ^R`, it is its own restriction. -/
theorem eq_padCLM_of_extendZero_eq {r R : ℕ} {v : Fin r → ℝ} {w : Fin R → ℝ}
    (h : extendZero R w = extendZero r v) : w = padCLM r R v := by
  funext i
  have h1 := congrFun h i
  by_cases hr : (i : ℕ) < r
  · simpa [extendZero, padCLM, hr] using h1
  · simpa [extendZero, padCLM, hr] using h1

/-- A manifold embedded in `ℝ^∞` onto a subset of `ℝ^R` is embedded in `ℝ^R`. -/
theorem IsStablyPlaced.exists_isPlaced {F : Set (ℕ → ℝ)} {j : M.carrier → ℕ → ℝ}
    (h : IsStablyPlaced F j) {R : ℕ} (hR : F ⊆ range (extendZero R)) :
    ∃ e : M.carrier → Fin R → ℝ, IsPlaced {v | extendZero R v ∈ F} e ∧
      ∀ x, extendZero R (e x) = j x := by
  obtain ⟨r, e, ⟨he, hei, hed⟩, hj, rfl⟩ := h
  choose a ha using fun x => hR (mem_range_self x)
  have ha' : ∀ x, a x = padCLM r R (e x) := fun x =>
    eq_padCLM_of_extendZero_eq ((ha x).trans (hj x).symm)
  have hae : ∀ x, padCLM R r (a x) = e x := fun x =>
    (eq_padCLM_of_extendZero_eq ((hj x).trans (ha x).symm)).symm
  have has : ContMDiff (𝓡 k) 𝓘(ℝ, Fin R → ℝ) ∞ a := by
    rw [show a = padCLM r R ∘ e from funext ha']
    exact (padCLM r R).contDiff.contMDiff.comp he
  refine ⟨a, ⟨⟨has, fun x y h => hei ?_, fun x =>
    injective_mfderiv_of_comp_eq has (padCLM R r).contDiff hae (hed x)⟩, Set.ext fun v => ?_⟩, ha⟩
  · rw [← hae, ← hae, h]
  · refine ⟨?_, fun ⟨x, hx⟩ => ⟨x, extendZero_injective R ((ha x).trans hx)⟩⟩
    rintro ⟨x, rfl⟩
    exact ⟨x, (ha x).symm⟩

/-- The class `f` is that of the part of the subset `S` of `ℝ^∞ × ℝ` between the levels `0` and `1`,
with its ends embedded by `j` and `j'`. -/
def IsStableSlab (S : Set ((ℕ → ℝ) × ℝ)) (j : M.carrier → ℕ → ℝ) (j' : N.carrier → ℕ → ℝ)
    (f : M ⟶ N) : Prop :=
  ∃ (r : ℕ) (T : Set ((Fin r → ℝ) × ℝ)) (e : M.carrier → Fin r → ℝ) (e' : N.carrier → Fin r → ℝ),
    IsSlab T 0 1 e e' f ∧ slabPoint '' (T ∩ {y | y.2 ∈ Icc (0 : ℝ) 1}) =
      S ∩ {y | y.2 ∈ Icc (0 : ℝ) 1} ∧
    (∀ x, extendZero r (e x) = j x) ∧ ∀ y, extendZero r (e' y) = j' y

/-- The class of a slab in `ℝ^∞ × ℝ` is determined. -/
theorem IsStableSlab.unique {S : Set ((ℕ → ℝ) × ℝ)} {j : M.carrier → ℕ → ℝ}
    {j' : N.carrier → ℕ → ℝ} {f g : M ⟶ N} (hf : IsStableSlab S j j' f)
    (hg : IsStableSlab S j j' g) : f = g := by
  obtain ⟨r, T, e, e', hf, hT, he, he'⟩ := hf
  obtain ⟨r', T', a, a', hg, hT', ha, ha'⟩ := hg
  exact hf.unique hg (hT.trans hT'.symm) (fun x => (he x).trans (ha x).symm) fun y =>
    (he' y).trans (ha' y).symm

/-- The class of a slab depends only on the part between the levels `0` and `1`. -/
theorem isStableSlab_congr {S S' : Set ((ℕ → ℝ) × ℝ)}
    (h : ∀ y : (ℕ → ℝ) × ℝ, y.2 ∈ Icc (0 : ℝ) 1 → (y ∈ S ↔ y ∈ S')) {j : M.carrier → ℕ → ℝ}
    {j' : N.carrier → ℕ → ℝ} {f : M ⟶ N} : IsStableSlab S j j' f ↔ IsStableSlab S' j j' f := by
  have h1 : S ∩ {y | y.2 ∈ Icc (0 : ℝ) 1} = S' ∩ {y | y.2 ∈ Icc (0 : ℝ) 1} :=
    Set.ext fun y => and_congr_left fun hy => h y hy
  rw [IsStableSlab, IsStableSlab, h1]

variable {l : ℕ} {K : Fin 1 → ℕ}

/-- The track of heights `h` and points `q` of the simplex in a family `S`. -/
def levelTrack (h : ℝ → ℝ) (q : ℝ → ExtSimplex l) (S : Set (TotalInf 1 l)) : Set ((ℕ → ℝ) × ℝ) :=
  {y | (y.1, (fun _ => h y.2), q y.2) ∈ S}

/-- The part of a family at a height and a point of the simplex. -/
def levelFibre (c : ℝ) (s : ExtSimplex l) (S : Set (TotalInf 1 l)) : Set (ℕ → ℝ) :=
  {v | (v, (fun _ => c), s) ∈ S}

/-- The slab of a subset of `ℝ^R × ℝ`, as one of `ℝ^∞ × ℝ`. -/
theorem IsSlab.isStableSlab {S : Set ((ℕ → ℝ) × ℝ)} (R : ℕ)
    (hS : ∀ y ∈ S, y.1 ∈ range (extendZero R)) {e : M.carrier → Fin R → ℝ}
    {e' : N.carrier → Fin R → ℝ} {f : M ⟶ N} (hf : IsSlab (slabPoint ⁻¹' S) 0 1 e e' f) :
    IsStableSlab S (extendZero R ∘ e) (extendZero R ∘ e') f := by
  refine ⟨R, slabPoint ⁻¹' S, e, e', hf, Set.ext fun y => ⟨?_, fun ⟨hy, hy'⟩ => ?_⟩, fun _ => rfl,
    fun _ => rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · obtain ⟨v, hv⟩ := hS y hy
    have h : slabPoint (v, y.2) = y := Prod.ext hv rfl
    exact ⟨(v, y.2), ⟨(congrArg (· ∈ S) h).mpr hy, hy'⟩, h⟩

namespace PBordSimplex

variable {r : ℕ} (σ : PBordSimplex r (1 + k) 1 K l) {h : ℝ → ℝ} {q : ℝ → ExtSimplex l}

/-- The points of a family in `ℝ^r` lie in `ℝ^(r+1)`. -/
theorem fst_mem_range_of_mem {x : TotalInf 1 l} (hx : x ∈ Total.toInf '' σ.M) :
    x.1 ∈ range (extendZero (r + 1)) := by
  obtain ⟨y, -, rfl⟩ := hx
  exact ⟨padCLM r (r + 1) y.1, extendZero_padCLM r.le_succ y.1⟩

/-- **Tracks are slabs.** The track of heights and points of the simplex over an interval has a
class, for any embeddings of its ends. -/
theorem exists_isStableSlab (hh : ContDiff ℝ ∞ h) (hq : ContDiff ℝ ∞ fun b => (q b).1)
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1,
      (σ.I 0).a 0 (q s) < h s ∧ h s < (σ.I 0).b (Fin.last (K 0)) (q s))
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, (σ.I 0).IsCut (h s) (q s) ∨
      s ∈ Ioo (0 : ℝ) 1 ∧ fderiv ℝ h s 1 ≠ 0 ∧ fderiv ℝ (fun b => (q b).1) s 1 = 0)
    {j : M.carrier → ℕ → ℝ} (hj : IsStablyPlaced (levelFibre (h 0) (q 0) (Total.toInf '' σ.M)) j)
    {j' : N.carrier → ℕ → ℝ}
    (hj' : IsStablyPlaced (levelFibre (h 1) (q 1) (Total.toInf '' σ.M)) j') :
    ∃ f, IsStableSlab (levelTrack h q (Total.toInf '' σ.M)) j j' f := by
  obtain ⟨e, he, hej⟩ := hj.exists_isPlaced (R := r + 1) fun _ hv => σ.fst_mem_range_of_mem hv
  obtain ⟨e', he', hej'⟩ := hj'.exists_isPlaced (R := r + 1) fun _ hv => σ.fst_mem_range_of_mem hv
  obtain ⟨f, hf⟩ := (σ.isRegularSlab_track hh hq hbox hcut).exists_isSlab one_pos he he'
  have h := IsSlab.isStableSlab (S := levelTrack h q (Total.toInf '' σ.M)) (r + 1)
    (fun _ hy => σ.fst_mem_range_of_mem hy) hf
  rw [show extendZero (r + 1) ∘ e = j from funext hej,
    show extendZero (r + 1) ∘ e' = j' from funext hej'] at h
  exact ⟨f, h⟩

/-- The class of a track in `ℝ^∞` is its class in `ℝ^(r+1)`. -/
theorem isSlab_of_isStableSlab (hh : ContDiff ℝ ∞ h) (hq : ContDiff ℝ ∞ fun b => (q b).1)
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1,
      (σ.I 0).a 0 (q s) < h s ∧ h s < (σ.I 0).b (Fin.last (K 0)) (q s))
    (hcut : ∀ s ∈ Icc (0 : ℝ) 1, (σ.I 0).IsCut (h s) (q s) ∨
      s ∈ Ioo (0 : ℝ) 1 ∧ fderiv ℝ h s 1 ≠ 0 ∧ fderiv ℝ (fun b => (q b).1) s 1 = 0)
    {e : M.carrier → Fin (r + 1) → ℝ}
    (he : IsPlaced {v | extendZero (r + 1) v ∈ levelFibre (h 0) (q 0) (Total.toInf '' σ.M)} e)
    {e' : N.carrier → Fin (r + 1) → ℝ}
    (he' : IsPlaced {v | extendZero (r + 1) v ∈ levelFibre (h 1) (q 1) (Total.toInf '' σ.M)} e')
    {j : M.carrier → ℕ → ℝ} (hj : ∀ x, extendZero (r + 1) (e x) = j x) {j' : N.carrier → ℕ → ℝ}
    (hj' : ∀ x, extendZero (r + 1) (e' x) = j' x) {f : M ⟶ N}
    (hf : IsStableSlab (levelTrack h q (Total.toInf '' σ.M)) j j' f) :
    IsSlab (slabPoint ⁻¹' levelTrack h q (Total.toInf '' σ.M)) 0 1 e e' f := by
  obtain ⟨g, hg⟩ := (σ.isRegularSlab_track hh hq hbox hcut).exists_isSlab one_pos he he'
  have h := IsSlab.isStableSlab (S := levelTrack h q (Total.toInf '' σ.M)) (r + 1)
    (fun _ hy => σ.fst_mem_range_of_mem hy) hg
  rw [show extendZero (r + 1) ∘ e = j from funext hj,
    show extendZero (r + 1) ∘ e' = j' from funext hj'] at h
  obtain rfl := hf.unique h
  exact hg

/-- **Squares of tracks commute.** -/
theorem comp_eq_comp_of_square {h : ℝ × ℝ → ℝ} {q : ℝ × ℝ → ExtSimplex l} (hh : ContDiff ℝ ∞ h)
    (hq : ContDiff ℝ ∞ fun b => (q b).1)
    (hbox : ∀ b : ℝ × ℝ, b.1 ∈ Icc (0 : ℝ) 1 → b.2 ∈ Icc (0 : ℝ) 1 →
      (σ.I 0).a 0 (q b) < h b ∧ h b < (σ.I 0).b (Fin.last (K 0)) (q b))
    (hcut : ∀ b : ℝ × ℝ, b.1 ∈ Icc (0 : ℝ) 1 → b.2 ∈ Icc (0 : ℝ) 1 → (σ.I 0).IsCut (h b) (q b) ∨
      b.1 ∈ Ioo (0 : ℝ) 1 ∧ fderiv ℝ h b (1, 0) ≠ 0 ∧ fderiv ℝ (fun b => (q b).1) b (1, 0) = 0)
    {M₀ N₀ M₁ N₁ : ClosedManifold k}
    {a₀ : M₀.carrier → ℕ → ℝ}
    (ha₀ : IsStablyPlaced (levelFibre (h (0, 0)) (q (0, 0)) (Total.toInf '' σ.M)) a₀)
    {b₀ : N₀.carrier → ℕ → ℝ}
    (hb₀ : IsStablyPlaced (levelFibre (h (1, 0)) (q (1, 0)) (Total.toInf '' σ.M)) b₀)
    {a₁ : M₁.carrier → ℕ → ℝ}
    (ha₁ : IsStablyPlaced (levelFibre (h (0, 1)) (q (0, 1)) (Total.toInf '' σ.M)) a₁)
    {b₁ : N₁.carrier → ℕ → ℝ}
    (hb₁ : IsStablyPlaced (levelFibre (h (1, 1)) (q (1, 1)) (Total.toInf '' σ.M)) b₁)
    {f₀ : M₀ ⟶ N₀} (hf₀ : IsStableSlab (levelTrack (fun s => h (s, 0)) (fun s => q (s, 0))
      (Total.toInf '' σ.M)) a₀ b₀ f₀)
    {f₁ : M₁ ⟶ N₁} (hf₁ : IsStableSlab (levelTrack (fun s => h (s, 1)) (fun s => q (s, 1))
      (Total.toInf '' σ.M)) a₁ b₁ f₁)
    {g₀ : M₀ ⟶ M₁} (hg₀ : IsStableSlab (levelTrack (fun t => h (0, t)) (fun t => q (0, t))
      (Total.toInf '' σ.M)) a₀ a₁ g₀)
    {g₁ : N₀ ⟶ N₁} (hg₁ : IsStableSlab (levelTrack (fun t => h (1, t)) (fun t => q (1, t))
      (Total.toInf '' σ.M)) b₀ b₁ g₁) : f₀ ≫ g₁ = g₀ ≫ f₁ := by
  have hR : ∀ c s, levelFibre c s (Total.toInf '' σ.M) ⊆ range (extendZero (r + 1)) :=
    fun _ _ _ hv => σ.fst_mem_range_of_mem hv
  obtain ⟨c₀, hc₀, hca₀⟩ := ha₀.exists_isPlaced (hR _ _)
  obtain ⟨d₀, hd₀, hdb₀⟩ := hb₀.exists_isPlaced (hR _ _)
  obtain ⟨c₁, hc₁, hca₁⟩ := ha₁.exists_isPlaced (hR _ _)
  obtain ⟨d₁, hd₁, hdb₁⟩ := hb₁.exists_isPlaced (hR _ _)
  have hline : ∀ t s : ℝ, HasFDerivAt (fun s => (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    fun t s => hasFDerivAt_prodMk_left s t
  have hcut' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (σ.I 0).IsCut (h (s, t)) (q (s, t)) ∨
      s ∈ Ioo (0 : ℝ) 1 ∧ fderiv ℝ (fun s => h (s, t)) s 1 ≠ 0 ∧
        fderiv ℝ (fun s => (q (s, t)).1) s 1 = 0 := fun t ht s hs => by
    rcases hcut (s, t) hs ht with hc | ⟨hs', h1, h2⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hs', ?_, ?_⟩
      · have h3 : HasFDerivAt (fun s => h (s, t)) _ s :=
          ((hh.differentiable (by simp)) (s, t)).hasFDerivAt.comp s (hline t s)
        rw [h3.fderiv]
        exact h1
      · have h3 : HasFDerivAt (fun s => (q (s, t)).1) _ s := HasFDerivAt.comp
          (g := fun b => (q b).1) s ((hq.differentiable (by simp)) (s, t)).hasFDerivAt (hline t s)
        rw [h3.fderiv]
        exact h2
  have hside : ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ t ∈ Icc (0 : ℝ) 1, (σ.I 0).IsCut (h (c, t)) (q (c, t)) ∨
      t ∈ Ioo (0 : ℝ) 1 ∧ fderiv ℝ (fun t => h (c, t)) t 1 ≠ 0 ∧
        fderiv ℝ (fun t => (q (c, t)).1) t 1 = 0 := fun c hc t ht => by
    refine Or.inl ((hcut (c, t) (by rcases hc with rfl | rfl <;> simp) ht).resolve_right ?_)
    rintro ⟨hs, -⟩
    rcases hc with rfl | rfl <;> simp at hs
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hl : ∀ t : ℝ, ContDiff ℝ ∞ fun s : ℝ => (s, t) := fun t => contDiff_id.prodMk contDiff_const
  have hr : ∀ c : ℝ, ContDiff ℝ ∞ fun t : ℝ => (c, t) := fun c => contDiff_const.prodMk contDiff_id
  exact (σ.slabFamily_track hh hq hbox hcut).comp_eq_comp hc₀ hd₀ hc₁ hd₁
    (σ.isSlab_of_isStableSlab (hh.comp (hl 0)) (hq.comp (hl 0)) (fun s hs => hbox _ hs hI0)
      (hcut' 0 hI0) hc₀ hd₀ hca₀ hdb₀ hf₀)
    (σ.isSlab_of_isStableSlab (hh.comp (hl 1)) (hq.comp (hl 1)) (fun s hs => hbox _ hs hI1)
      (hcut' 1 hI1) hc₁ hd₁ hca₁ hdb₁ hf₁)
    (σ.isSlab_of_isStableSlab (hh.comp (hr 0)) (hq.comp (hr 0)) (fun s hs => hbox _ hI0 hs)
      (hside 0 (.inl rfl)) hc₀ hc₁ hca₀ hca₁ hg₀)
    (σ.isSlab_of_isStableSlab (hh.comp (hr 1)) (hq.comp (hr 1)) (fun s hs => hbox _ hI1 hs)
      (hside 1 (.inr rfl)) hd₀ hd₁ hdb₀ hdb₁ hg₁)

end PBordSimplex

end HigherBord
