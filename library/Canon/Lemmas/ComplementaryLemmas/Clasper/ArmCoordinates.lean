/-
Maps of space for the arms of a plane clasper, from their coordinates.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.ArmReplacement

/-!
# Arm maps in coordinates

The conditions on a map of space which lays a basic clasper along an arm, stated for its three real
coordinates.

## Main definitions

* `ComplementaryLemmas.ThreeArms.ArmMap.ofCoord`: the arm map with given coordinates.
-/

noncomputable section

open Set Clasper

namespace ComplementaryLemmas.ThreeArms

open ThinClasper

/-- A simple set which contains the thin copy of the model. -/
def body (K : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {v | |v.2.2| ≤ 1 / 100 ∧ (17 / 20) ^ 2 ≤ v.1 ^ 2 + v.2.1 ^ 2 ∧ -(21 / 20) ≤ v.1 ∧
    v.1 ≤ 101 / 20 + K ∧ |v.2.1| ≤ 21 / 20 ∧
    (3 / 2 ≤ v.1 → v.1 ≤ 5 / 2 + K → |v.2.1| ≤ 3 / 10)}

/-- The thin copy of the model lies in `body K`. -/
theorem thin_image_subset {K : ℝ} (hK : 0 ≤ K) : thin K '' BasicClasper.model ⊆ body K := by
  rintro _ ⟨p, hp, rfl⟩
  exact thin_bounds hK hp

/-- Points of space from their coordinates. -/
def space : C(ℝ × ℝ × ℝ, ℂ × ℝ) :=
  ⟨fun v => (⟨v.1, v.2.1⟩, v.2.2),
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)⟩

/-- The first coordinate. -/
theorem space_re (v : ℝ × ℝ × ℝ) : (space v).1.re = v.1 := rfl

/-- The second coordinate. -/
theorem space_im (v : ℝ × ℝ × ℝ) : (space v).1.im = v.2.1 := rfl

/-- A point has one triple of coordinates. -/
theorem space_injective : Function.Injective space := fun _ _ h =>
  Prod.ext (congrArg (fun p : ℂ × ℝ => p.1.re) h)
    (Prod.ext (congrArg (fun p : ℂ × ℝ => p.1.im) h) (congrArg (fun p : ℂ × ℝ => p.2) h))

/-- The distance from the axis of the disc in coordinates. -/
theorem norm_space_le_iff {x y z : ℝ} : ‖(space (x, y, z)).1‖ ≤ 3 ↔ x ^ 2 + y ^ 2 ≤ 9 := by
  have h : ‖(space (x, y, z)).1‖ ^ 2 = x ^ 2 + y ^ 2 := PlaneClasper.norm_sq_eq_re_sq_add_im_sq _
  rw [← h, show (9 : ℝ) = 3 ^ 2 by norm_num, sq_le_sq₀ (norm_nonneg _) (by norm_num)]

/-- The neighbourhood of the disc in coordinates. -/
theorem mem_nodeModel_iff {x y z : ℝ} :
    space (x, y, z) ∈ nodeModel ↔ x ^ 2 + y ^ 2 ≤ 9 ∧ |z| ≤ 3 :=
  and_congr_left fun _ => norm_space_le_iff

/-- The arm map with the coordinates `g`. -/
def ArmMap.ofCoord {A : Arm} {L E : Set (ℂ × ℝ)} (g : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)) (u w : ℝ)
    (injOn : InjOn g (body A.ext)) (near : A.shift + A.long ≤ 5 / 2)
    (far_eq : ∀ f l n, 5 / 2 ≤ A.shift + A.long * f → g (f, l, n) =
      ((A.shift + A.long * f) * A.dir.re - (A.side + A.wide * l) * A.dir.im + n * u,
        (A.shift + A.long * f) * A.dir.im + (A.side + A.wide * l) * A.dir.re + n * w, n))
    (leaf_iff : ∀ x y z, space (x, y, z) ∈ L ↔
      ∃ f l, 81 / 100 ≤ f ^ 2 + l ^ 2 ∧ f ^ 2 + l ^ 2 ≤ 1 ∧ g (f, l, 0) = (x, y, z))
    (leaf_near : ∀ x y z, space (x, y, z) ∈ L → x ^ 2 + y ^ 2 ≤ 9 ∧ |z| ≤ 3)
    (edge_iff : ∀ x y z, space (x, y, z) ∈ E ↔ (x ^ 2 + y ^ 2 ≤ 9 ∧ |z| ≤ 3) ∧
      ∃ f l, |l| ≤ 1 / 4 ∧ 1 / 2 ≤ f ∧ f ≤ 7 / 2 + A.ext ∧ 1 ≤ f ^ 2 + l ^ 2 ∧
        1 ≤ (f - (4 + A.ext)) ^ 2 + l ^ 2 ∧ g (f, l, 0) = (x, y, z))
    (edge_near : ∀ f l x y z, |l| ≤ 1 / 4 → 1 / 2 ≤ f → A.shift + A.long * f ≤ 5 / 2 →
      g (f, l, 0) = (x, y, z) → x ^ 2 + y ^ 2 ≤ 9 ∧ |z| ≤ 3) : ArmMap A L E where
  toFun := space.comp g
  injOn v hv w hw h := injOn (thin_image_subset A.ext_nonneg hv) (thin_image_subset A.ext_nonneg hw)
    (space_injective h)
  slope := ⟨u, w⟩
  near := near
  far_eq := by
    rintro ⟨f, l, n⟩ h
    refine (congrArg space (far_eq f l n h)).trans (Prod.ext (Complex.ext ?_ ?_) rfl)
    · rw [space_re]
      simp
      ring
    · rw [space_im]
      simp
      ring
  leaf_eq := by
    ext ⟨⟨x, y⟩, z⟩
    refine Iff.trans ⟨?_, ?_⟩ (leaf_iff x y z).symm
    · rintro ⟨⟨f, l, n⟩, ⟨rfl, h2, h3⟩, h⟩
      exact ⟨f, l, h2, h3, space_injective h⟩
    · rintro ⟨f, l, h2, h3, h⟩
      exact ⟨(f, l, 0), ⟨rfl, h2, h3⟩, congrArg space h⟩
  leaf_subset := by
    rintro ⟨⟨x, y⟩, z⟩ h
    exact mem_nodeModel_iff.2 (leaf_near x y z h)
  edge_eq := by
    ext ⟨⟨x, y⟩, z⟩
    refine Iff.trans ⟨?_, ?_⟩ (edge_iff x y z).symm
    · rintro ⟨⟨⟨f, l, n⟩, ⟨rfl, h2, h3, h4, h5, h6⟩, h⟩, h7⟩
      exact ⟨mem_nodeModel_iff.1 h7, f, l, h2, h3, h4, h5, h6, space_injective h⟩
    · rintro ⟨h7, f, l, h2, h3, h4, h5, h6, h⟩
      exact ⟨⟨(f, l, 0), ⟨rfl, h2, h3, h4, h5, h6⟩, congrArg space h⟩, mem_nodeModel_iff.2 h7⟩
  mem_nodeModel := by
    rintro ⟨f, l, n⟩ ⟨rfl, h2, h3, -⟩ h4
    exact mem_nodeModel_iff.2 (edge_near f l _ _ _ h2 h3 h4 rfl)

/-- Arm maps with disjoint coordinates give disjoint basic claspers. -/
theorem ArmMap.disjoint_ofCoord {g g' : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)} {K K' : ℝ} (hK : 0 ≤ K)
    (hK' : 0 ≤ K') (h : ∀ v ∈ body K, ∀ v' ∈ body K', g v ≠ g' v') :
    Disjoint (space.comp g '' (thin K '' BasicClasper.model))
      (space.comp g' '' (thin K' '' BasicClasper.model)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', h'⟩
  exact h v (thin_image_subset hK hv) v' (thin_image_subset hK' hv') (space_injective h').symm

end ComplementaryLemmas.ThreeArms
