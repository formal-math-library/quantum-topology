/-
Maps of a family of bordisms to ℝ^∞ that are isomorphisms onto their images.
-/
import Canon.Bordism.Higher.Stable
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Smooth

/-!
# Reembeddings of families of bordisms

An isomorphism of bordisms embedded in `ℝ^∞ × ℝ^d` is a diffeomorphism that keeps the heights over
the intervals, where the bordisms may be cut, and the parts between them; elsewhere the heights may
change.  It is handled here as a map of a family of bordisms to `ℝ^∞ × ℝ^d`, with its derivative
along the fibres: the map is then an isomorphism onto its image.

## Main definitions

* `HigherBord.PointInf d`: the space `ℝ^∞ × ℝ^d`.
* `HigherBord.IsReembedding σ φ φ'`: the map `φ` is an isomorphism of the family `σ` onto a family
  in `ℝ^∞ × ℝ^d`, and `φ'` is its derivative along the fibres.
-/

open Filter Topology

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The space `ℝ^∞ × ℝ^d`, with `ℝ^∞` written as the space of all real sequences. -/
abbrev PointInf (d : ℕ) : Type := (ℕ → ℝ) × (Fin d → ℝ)

/-- The inclusion of `ℝ^r × ℝ^d` into `ℝ^∞ × ℝ^d`. -/
def PointInf.extend (r d : ℕ) (v : (Fin r → ℝ) × (Fin d → ℝ)) : PointInf d :=
  (extendZero r v.1, v.2)

/-- The map `φ` takes the family of bordisms `σ` isomorphically onto a family of bordisms in
`ℝ^∞ × ℝ^d` with the same intervals, and `φ'` is its derivative along the fibres: the map is smooth
and bounded, only finitely many coordinates are used, each member of the family is embedded, the
heights in the directions `b ≥ a` are kept over the intervals of the direction `a`, and so are the
parts of the family below and above each interval. -/
structure IsReembedding (σ : PBordSimplex r n d k l) (φ : Total r d l → PointInf d)
    (φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d) : Prop where
  smooth_fst (i : ℕ) : IsSmoothAlong σ.M (fun x => (φ x).1 i) fun x v => (φ' x v).1 i
  smooth_snd (a : Fin d) : IsSmoothAlong σ.M (fun x => (φ x).2 a) fun x v => (φ' x v).2 a
  finite : ∃ N, ∀ i, N ≤ i → ∀ x ∈ σ.M,
    (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0
  bounded : ∃ C, ∀ x ∈ σ.M, ∀ i, |(φ x).1 i| ≤ C
  injective : ∀ x ∈ σ.M, ∀ y ∈ σ.M, x.2.2 = y.2.2 → φ x = φ y → x = y
  immersive : ∀ x ∈ σ.M, ∀ v ∈ verticalSpace σ.M x, φ' x v = 0 → v = 0
  cut : ∀ a j, ∀ x ∈ σ.M, (σ.I a).a j x.2.2 ≤ x.2.1 a → x.2.1 a ≤ (σ.I a).b j x.2.2 →
    ∀ b, a ≤ b → (φ x).2 b = x.2.1 b ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).2 b = v.2 b
  below : ∀ a j, ∀ x ∈ σ.M, x.2.1 a < (σ.I a).a j x.2.2 → (φ x).2 a < (σ.I a).a j x.2.2
  above : ∀ a j, ∀ x ∈ σ.M, (σ.I a).b j x.2.2 < x.2.1 a → (σ.I a).b j x.2.2 < (φ x).2 a

/-- The inclusion into `ℝ^∞ × ℝ^d` is a reembedding. -/
theorem isReembedding_extend (σ : PBordSimplex r n d k l) :
    IsReembedding σ (fun x => PointInf.extend r d (x.1, x.2.1))
      fun _ v => PointInf.extend r d v where
  smooth_fst i := by
    by_cases h : i < r
    · exact (IsSmoothAlong.coord_fst σ.M ⟨i, h⟩).congr
        (fun x _ => dif_pos h) fun x _ v _ => dif_pos h
    · exact (IsSmoothAlong.const σ.M 0).congr (fun x _ => dif_neg h) fun x _ v _ => dif_neg h
  smooth_snd a := IsSmoothAlong.coord_snd σ.M a
  finite := ⟨r, fun i hi x _ => ⟨dif_neg (not_lt.2 hi), fun v _ => dif_neg (not_lt.2 hi)⟩⟩
  bounded := by
    obtain ⟨C, hC⟩ := σ.isBounded.exists_norm_le
    refine ⟨max C 0, fun x hx i => ?_⟩
    by_cases h : i < r
    · refine le_max_of_le_left (le_trans ?_ (hC x.1 ⟨x, hx, rfl⟩))
      exact (congrArg abs (dif_pos h)).le.trans (norm_le_pi_norm x.1 ⟨i, h⟩)
    · exact le_max_of_le_right ((congrArg abs (dif_neg h)).le.trans abs_zero.le)
  injective x _ y _ hs h := by
    have h1 := extendZero_injective r (congrArg Prod.fst h)
    exact Prod.ext h1 (Prod.ext (congrArg Prod.snd h :) hs)
  immersive x _ v _ h := by
    refine Prod.ext (extendZero_injective r ((congrArg Prod.fst h :).trans ?_))
      (congrArg Prod.snd h :)
    exact funext fun i => by simp [extendZero]
  cut a j x _ _ _ b _ := ⟨rfl, fun v _ => rfl⟩
  below a j x _ h := h
  above a j x _ h := h

end HigherBord
