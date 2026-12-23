import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls
import Canon.Lemmas.SymmetryType.OrthogonalGroup

/-!
# Walls along a family of frames

Walls given along a continuous family of frames of the deepest bundle, one datum over each
parameter, extend uniquely to the frames in the orbits of these, equivariantly: over the frame
`g • u s` they are the walls over `u s` seen in the rotated frame.  For a free continuous action on
a Hausdorff space the matrix `g` depends continuously on the two frames, so the extension has
regular, translated wall maps when the given walls do.

## Main definitions

* `CobordismSingularities.Collar.offsetFibres w j r`: the folded offsets of the link over the
  parameters.
* `CobordismSingularities.Collar.IsFrameWalls u w`: walls along a family of frames.
* `CobordismSingularities.Collar.orbitWalls u w s f`: their extension to the orbits.

## Main results

* `CobordismSingularities.Collar.IsFrameWalls.isWalls_orbitWalls`, `translated_orbitWalls`,
  `regular_orbitWalls`: the extension has the properties of the given walls.
-/

open Set Canon Canon.Bordism
open CobordismSingularities.Excision (fold)
open HigherBord (extendZero)
open CobordismSingularities.Structured.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

variable {n k c : ℕ}

/-- The vector with rotated components. -/
theorem rotAmbient_apply (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (U : Ambient n) :
    rotAmbient g U = (U.1, rotBox g U.2) :=
  rfl

/-- Membership in walls seen in a rotated frame. -/
theorem mem_rotWalls {g : Matrix.orthogonalGroup (Fin (n - c)) ℝ} {o : Walls n} {j : ℕ}
    {e : ℕ → ℝ} {U : Ambient n} {x : (ℕ → ℝ) × (ℕ → ℝ)} :
    ((e, U), x) ∈ rotWalls g o j ↔ ((e, rotAmbient g⁻¹ U), x) ∈ o j :=
  Iff.rfl

section Rotate

variable {X : ConfigShape n k} {i : Fin k} {β : StratumRep X i.succ}

/-- Translated walls seen in a rotated frame are translated. -/
theorem isTranslated_smul {i' : Fin (i : ℕ)} {b : ℝ} (h : IsTranslated i i' b β)
    (g : Matrix.orthogonalGroup (Fin (n - i.succ)) ℝ) : IsTranslated i i' b (g • β) :=
  fun j hj e U pt V hw he a b' ha hab ↦ mem_rotWalls.2 (by
    have := h j hj e _ pt V (mem_rotWalls.1 hw) he a b' ha hab
    rwa [map_add, show rotAmbient g⁻¹ ((Pi.single (radialCoord i i') b', 0) : Ambient n) =
      (Pi.single (radialCoord i i') b', 0) from
        Prod.ext rfl (congrArg Prod.snd (map_zero (rotAmbient g⁻¹)) :)])

end Rotate

section FrameWalls

variable {X : ConfigShape n (k + 1)} {T : Type} [TopologicalSpace T]

/-- The representative of the deepest stratum with a frame and walls, vectors zero. -/
def wallsRep (f : X.Frame (Fin.last k).succ) (o : Walls n) :
    StratumRep X (Fin.last k).succ :=
  ⟨f, 0, o⟩

/-- The coordinate vectors over a parameter whose fold is the offset, in the coordinates of the
link, of a point of the stratum `j` of the link. -/
def offsetFibres (k : ℕ) (w : T → Walls n) (j r : ℕ) : Set ((Fin r → ℝ) × T) :=
  {q | ∃ e, ((e, 0), (linkEmb (k + 1) k (fold (k - j) (extendZero r q.1)), 0)) ∈ w q.2 j}

/-- Walls along a family of frames of the deepest bundle: over every parameter wall maps of the
link into the orthant of its coordinates, zero on the radial vector, regular in the parameter and
translated near the corners, whose offsets form a family of compact manifolds over the parameters
with the vectors of the walls tangent to it. -/
structure IsFrameWalls (u : C(T, X.Frame (Fin.last k).succ)) (w : T → Walls n) : Prop where
  walls : ∀ s, IsWalls (Fin.last k) (wallsRep (u s) (w s))
  radial : ∀ s j e pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ k → a d = 0) →
    ((e, (0, a)), (pt, V)) ∈ w s j → V = 0
  support : ∀ s (j : ℕ), ∀ x ∈ w s j, ∀ p ∉ stratumCoords (k + 1) j, x.2.1 p = 0 ∧ x.2.2 p = 0
  nonneg : ∀ s (j : ℕ), ∀ x ∈ w s j, ∀ q < k + 1 - j, 0 ≤ x.2.1 q
  corner : ∀ s (i : Fin k) (j : ℕ), j ≤ (i : ℕ) → ∀ x ∈ w s j,
    x.1.1 (radialCoord k i) = 0 ↔ x.2.1 (radialCoord (k + 1) i) = 0
  regular : ∀ j : ℕ, IsRegularWalls
    {x : ((T × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)) |
      x.1.1.2 = u x.1.1.1 ∧ (x.1.2, x.2) ∈ w x.1.1.1 j}
  translated : ∀ (i' : Fin ((Fin.last k : Fin (k + 1)) : ℕ)) (s₀ : T), ∃ O, IsOpen O ∧ s₀ ∈ O ∧
    ∃ b : ℝ, 0 < b ∧ ∀ s ∈ O, IsTranslated (Fin.last k) i' b (wallsRep (u s) (w s))
  nested : ∀ s (i : Fin k) e r, (e, r) ∈ X.link (Fin.last k) (u s) i.succ → ∀ (j : ℕ),
    ∀ x ∈ compWalls (w s) e r j, ∀ p ∉ range (linkCoord (k + 1) i), x.2.1 p = 0 ∧ x.2.2 p = 0
  fibres : ∀ j : Fin (k + 1), ∃ r : ℕ,
    (∀ s, ∀ x ∈ w s j, ∀ p, r ≤ p →
      x.2.1 (linkCoord (k + 1) k p) = 0 ∧ x.2.2 (linkCoord (k + 1) k p) = 0) ∧
    IsFibrewiseSubmanifold (k - j) (offsetFibres k w j r) ∧ IsClosed (offsetFibres k w j r) ∧
    Bornology.IsBounded (Prod.fst '' offsetFibres k w j r) ∧
    ∀ s e U x V, ((e, U), (linkEmb (k + 1) k (extendZero r x), V)) ∈ w s j →
      (fun q : Fin r ↦ linkBack k V q) ∈
        Submodule.span ℝ (tangentConeAt ℝ {y | (y, s) ∈ offsetFibres k w j r} x)

/-- The walls along a family of frames, over the frames in the orbit of the one at a parameter:
seen in the rotated frame. -/
def orbitWalls (u : C(T, X.Frame (Fin.last k).succ)) (w : T → Walls n) (s : T)
    (f : X.Frame (Fin.last k).succ) : Walls n :=
  fun j ↦ {x | ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
    g • u s = f ∧ x ∈ rotWalls g (w s) j}

variable {u : C(T, X.Frame (Fin.last k).succ)} {w : T → Walls n}
  (hfree : ∀ (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (f : X.Frame (Fin.last k).succ), g • f = f → g = 1)

include hfree

/-- Over the frame rotated by `g` the walls are those seen in it. -/
theorem orbitWalls_eq {s : T} {f : X.Frame (Fin.last k).succ}
    {g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ} (hg : g • u s = f) :
    orbitWalls u w s f = rotWalls g (w s) := by
  funext j
  ext x
  refine ⟨fun ⟨g', hg', hx⟩ ↦ ?_, fun hx ↦ ⟨g, hg, hx⟩⟩
  obtain rfl : g' = g := inv_mul_eq_one.1 (hfree (g⁻¹ * g') (u s) (by
    rw [mul_smul, hg', ← hg, inv_smul_smul])) |>.symm
  exact hx

/-- Over the frames of the family the walls are the given ones. -/
theorem orbitWalls_self (s : T) : orbitWalls u w s (u s) = w s := by
  rw [orbitWalls_eq hfree (one_smul _ (u s))]
  funext j
  ext x
  show ((x.1.1, (x.1.2.1, rotBox 1⁻¹ x.1.2.2)), x.2) ∈ w s j ↔ x ∈ w s j
  rw [inv_one, rotBox_one]

/-- The walls are equivariant in the frame. -/
theorem orbitWalls_smul {s : T} {f : X.Frame (Fin.last k).succ}
    {g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ} (hg : g • u s = f)
    (g' : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) :
    orbitWalls u w s (g' • f) = rotWalls g' (orbitWalls u w s f) := by
  rw [orbitWalls_eq hfree hg, orbitWalls_eq hfree (show (g' * g) • u s = g' • f by
    rw [mul_smul, hg])]
  funext j
  ext x
  show ((x.1.1, (x.1.2.1, rotBox (g' * g)⁻¹ x.1.2.2)), x.2) ∈ w s j ↔
    ((x.1.1, (x.1.2.1, rotBox g⁻¹ (rotBox g'⁻¹ x.1.2.2))), x.2) ∈ w s j
  rw [mul_inv_rev, rotBox_mul]

/-- Over every frame of an orbit the walls are wall maps. -/
theorem IsFrameWalls.isWalls_orbitWalls (h : IsFrameWalls u w) {s : T}
    {r : StratumRep X (Fin.last k).succ}
    {g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ} (hg : g • u s = r.frame)
    (hr : r.walls = orbitWalls u w s r.frame) : IsWalls (Fin.last k) r := by
  obtain ⟨f, v, o⟩ := r
  obtain rfl : g • u s = f := hg
  obtain rfl : o = rotWalls g (w s) := hr.trans (orbitWalls_eq hfree rfl)
  exact ⟨((h.walls s).smul g).unique, ((h.walls s).smul g).injective,
    ((h.walls s).smul g).domain, ((h.walls s).smul g).empty,
    ((h.walls s).smul g).add_mem, ((h.walls s).smul g).smul_mem,
    ((h.walls s).smul g).point_eq, ((h.walls s).smul g).support⟩

omit hfree in
/-- Over every frame of an orbit the walls are zero on the radial vector. -/
theorem IsFrameWalls.radial_orbitWalls (h : IsFrameWalls u w) {s : T}
    {f : X.Frame (Fin.last k).succ} {j : ℕ} {e pt V : ℕ → ℝ} {a : Fin n → ℝ}
    (ha : ∀ d : Fin n, (d : ℕ) ≠ k → a d = 0)
    (hw : ((e, (0, a)), (pt, V)) ∈ orbitWalls u w s f j) : V = 0 := by
  obtain ⟨g, -, hg⟩ := hw
  have he : rotBox g⁻¹ a = a := funext fun d ↦ by
    unfold rotBox
    split_ifs with hd
    · simp only [frameSMul]
      rw [Finset.sum_eq_zero fun q _ ↦ by
        rw [ha ⟨q + _, _⟩ (by simp [Fin.val_last]; omega), smul_zero]]
      exact (ha d (by simp [Fin.val_last] at hd; omega)).symm
    · rfl
  have hg' := mem_rotWalls.1 hg
  rw [rotAmbient_apply, he] at hg'
  exact h.radial s j e pt V a ha hg'

/-- Near every parameter the walls over all frames are translated with one width. -/
theorem IsFrameWalls.translated_orbitWalls (h : IsFrameWalls u w)
    (i' : Fin ((Fin.last k : Fin (k + 1)) : ℕ)) (s₀ : T) :
    ∃ O, IsOpen O ∧ s₀ ∈ O ∧ ∃ b : ℝ, 0 < b ∧ ∀ s ∈ O, ∀ r : StratumRep X (Fin.last k).succ,
      r.walls = orbitWalls u w s r.frame →
        (∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ, g • u s = r.frame) →
          IsTranslated (Fin.last k) i' b r := by
  obtain ⟨O, hO, hs, b, hb, ht⟩ := h.translated i' s₀
  refine ⟨O, hO, hs, b, hb, fun s hsO r hr ⟨g, hg⟩ j hj e U pt V hw he a b' ha hab ↦ ?_⟩
  rw [hr, orbitWalls_eq hfree hg] at hw ⊢
  exact isTranslated_smul (ht s hsO) g j hj e U pt V hw he a b' ha hab

variable [T2Space (X.Frame (Fin.last k).succ)]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (X.Frame (Fin.last k).succ)]

/-- **The matrix between two frames of one orbit is continuous.** -/
theorem exists_continuous_smul_eq {Y : Type*} [TopologicalSpace Y]
    {f f' : Y → X.Frame (Fin.last k).succ} (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ y, ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ, g • f y = f' y) :
    ∃ g : C(Y, Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ), ∀ y, g y • f y = f' y := by
  choose g hg using h
  refine ⟨⟨g, continuous_iff_isClosed.2 fun C hC ↦ ?_⟩, hg⟩
  have hS : IsClosed {x : Y × Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ |
      x.2 • f x.1 = f' x.1 ∧ x.2 ∈ C} :=
    (isClosed_eq (continuous_snd.smul (hf.comp continuous_fst)) (hf'.comp continuous_fst)).inter
      (hC.preimage continuous_snd)
  have e : g ⁻¹' C = Prod.fst '' {x : Y × Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ |
      x.2 • f x.1 = f' x.1 ∧ x.2 ∈ C} := by
    ext y
    refine ⟨fun hy ↦ ⟨(y, g y), ⟨hg y, hy⟩, rfl⟩, ?_⟩
    rintro ⟨⟨y', g'⟩, ⟨hg', hC'⟩, rfl⟩
    obtain rfl : g' = g y' := (inv_mul_eq_one.1 (hfree ((g y')⁻¹ * g') (f y') (by
      rw [mul_smul, hg', ← hg y', inv_smul_smul]))).symm
    exact hC'
  rw [e]
  have := Matrix.compactSpace_orthogonalGroup (n - (Fin.last k).succ)
  exact isClosedMap_fst_of_compactSpace _ hS

/-- **The extended walls are regular** in the point and the frame. -/
theorem IsFrameWalls.regular_orbitWalls (h : IsFrameWalls u w) {A : Type} [TopologicalSpace A]
    (π : C(A, T)) (j : ℕ) (D : Set (A × X.Frame (Fin.last k).succ))
    (hD : ∀ a ∈ D, ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
      g • u (π a.1) = a.2) :
    IsRegularWalls {x : ((A × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
        ((ℕ → ℝ) × (ℕ → ℝ)) |
      x.1.1 ∈ D ∧ (x.1.2, x.2) ∈ orbitWalls u w (π x.1.1.1) x.1.1.2 j} := by
  classical
  obtain ⟨g, hg⟩ := exists_continuous_smul_eq hfree (Y := D)
    ((u.continuous.comp π.continuous).comp (continuous_fst.comp continuous_subtype_val))
    (continuous_snd.comp continuous_subtype_val) fun a ↦ hD a.1 a.2
  obtain ⟨⟨f₀, hf₀, hfeq⟩, hsm⟩ := h.regular j
  let back : (A × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) →
      (T × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) := fun x ↦
    ((π x.1.1, u (π x.1.1)),
      if hx : x.1 ∈ D then (x.2.1, rotAmbient (g ⟨x.1, hx⟩)⁻¹ x.2.2) else x.2)
  have hback : ∀ x : ((A × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ)), x.1.1 ∈ D →
      (x.1.2, x.2) ∈ orbitWalls u w (π x.1.1.1) x.1.1.2 j →
        (back x.1).1.2 = u (back x.1).1.1 ∧ ((back x.1).2, x.2) ∈ w (back x.1).1.1 j :=
    fun x hx hw ↦ by
      rw [orbitWalls_eq hfree (show g ⟨x.1.1, hx⟩ • u (π x.1.1.1) = x.1.1.2 from
        hg ⟨x.1.1, hx⟩)] at hw
      refine ⟨rfl, ?_⟩
      simp only [back, dif_pos hx]
      exact mem_rotWalls.1 hw
  refine ⟨⟨fun x ↦ f₀ (back x), ?_, fun x ⟨hx, hw⟩ ↦ hfeq (back x.1, x.2) (hback x hx hw)⟩,
    fun x₀ ⟨hx₀, hw₀⟩ ↦ ?_⟩
  · refine hf₀.comp ?_ fun _ ⟨x, ⟨hx, hw⟩, e⟩ ↦
      e ▸ ⟨(back x.1, x.2), hback x hx hw, rfl⟩
    refine ContinuousOn.mono (s := Prod.fst ⁻¹' D) ?_ fun _ ⟨x, ⟨hx, _⟩, e⟩ ↦ e ▸ hx
    rw [continuousOn_iff_continuous_domRestrict]
    let G : (Prod.fst ⁻¹' D : Set ((A × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n))) →
        Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ := fun x ↦ (g ⟨x.1.1, x.2⟩)⁻¹
    have e : Set.domRestrict (Prod.fst ⁻¹' D) back = fun x ↦
        ((π x.1.1.1, u (π x.1.1.1)), (x.1.2.1, (x.1.2.2.1, rotBox (G x) x.1.2.2.2))) :=
      funext fun x ↦ by
        show back x.1 = _
        simp only [back, dif_pos (show x.1.1 ∈ D from x.2)]
        rfl
    rw [e]
    have hpt : Continuous fun x : (Prod.fst ⁻¹' D :
        Set ((A × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n))) ↦ x.1.1.1 :=
      continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
    have hvec : Continuous fun x : (Prod.fst ⁻¹' D :
        Set ((A × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n))) ↦ x.1.2 :=
      continuous_snd.comp continuous_subtype_val
    refine ((π.continuous.comp hpt).prodMk (u.continuous.comp (π.continuous.comp hpt))).prodMk
      ((continuous_fst.comp hvec).prodMk
        ((continuous_fst.comp (continuous_snd.comp hvec)).prodMk ?_))
    have hG : Continuous fun x ↦ (G x).1 :=
      continuous_subtype_val.comp (show Continuous G from (g.continuous.comp
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
          fun x ↦ x.2)).inv)
    refine continuous_pi fun d ↦ ?_
    unfold rotBox
    by_cases hd : ((Fin.last k).succ : ℕ) ≤ (d : ℕ)
    · simp only [dif_pos hd, frameSMul]
      exact continuous_finsetSum _ fun q _ ↦ ((continuous_apply q).comp
        ((continuous_apply _).comp hG)).smul
          ((continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp hvec)))
    · simp only [dif_neg hd]
      exact (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp hvec))
  · obtain ⟨U, hU, hmem, r, r', Ψ, hΨ, hrep⟩ := hsm (back x₀.1, x₀.2) (hback x₀ hx₀ hw₀)
    refine ⟨π ⁻¹' U, hU.preimage π.continuous, hmem, r, r', fun a ↦ Ψ (π a),
      ⟨fun a ha ↦ hΨ.1 _ ha, fun q ↦ (hΨ.2 q).comp
        (f := fun x : A × (Fin r → ℝ) ↦ (π x.1, x.2))
        ((π.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ hx ↦ hx⟩,
      fun x ⟨hx, hw⟩ hxU h0 ↦ ?_⟩
    have hb := hback x hx hw
    have h0' : (back x.1).2.2.2 = 0 := by
      simp only [back, dif_pos hx]
      show rotBox (g ⟨x.1.1, hx⟩)⁻¹ x.1.2.2.2 = 0
      rw [h0]
      exact (congrArg Prod.snd (map_zero (rotAmbient (g ⟨x.1.1, hx⟩)⁻¹)) :)
    obtain ⟨e, v, he, hv, hval⟩ := hrep (back x.1, x.2) hb hxU h0'
    refine ⟨e, v, ?_, ?_, hval⟩
    · rw [← he]
      simp [back, dif_pos hx]
    · rw [← hv]
      simp [back, dif_pos hx, rotAmbient_apply]

end FrameWalls

end CobordismSingularities.Collar
