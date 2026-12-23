import Canon.CobordismSingularities.Proofs.Excision.Config

/-!
# The data of structured strata read through frames

For excision the data of a singularity datum with structures in vector bundles are used through
the orthonormal frames of the bundles only.  A representative of the value of a configuration at a
point of the stratum `c` is a frame of the `c`-th bundle, the vectors taken to it, and the walls:
for each shallower stratum the graph which takes a point and vector of the link to the offset from
the point and the spatial part of the vector in the wall.  Representatives are taken up to the
orthogonal group.  The walls do not count in the topology: their continuity is a condition on
configurations, and moves of times do not change them.

## Main definitions

* `CobordismSingularities.Structured.Excision.Rep P n c`: the representatives.
* `CobordismSingularities.Structured.Excision.boxFrame c v`: a frame with a radial vector in the
  directions of the box of a link.
* `CobordismSingularities.Structured.Excision.ConfigShape n k`: frames and links of length `k`.
* `CobordismSingularities.Structured.Excision.productSet i W`: the product with the links.
-/

open Set Canon Canon.Bordism
open CobordismSingularities.Excision (liftVector)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n c : ℕ}

/-- Offsets of walls: for each stratum, points and vectors of a link to offsets. -/
abbrev Walls (n : ℕ) : Type :=
  ℕ → Set (((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ)))

/-- The first `n - c` vectors rotated, the others kept. -/
def padSMul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (v : Fin n → V) : Fin n → V :=
  fun d ↦ if h : (d : ℕ) < n - c then
    frameSMul g (fun q ↦ v (q.castLE (Nat.sub_le n c))) ⟨d, h⟩ else v d

/-- The components in the directions from `c` on rotated, the others kept. -/
def rotBox (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (a : Fin n → ℝ) : Fin n → ℝ :=
  fun d ↦ if h : c ≤ (d : ℕ) then
    frameSMul g (fun q : Fin (n - c) ↦ a ⟨q + c, by omega⟩) ⟨d - c, by omega⟩ else a d

/-- The identity rotates no vectors. -/
theorem padSMul_one {V : Type*} [AddCommGroup V] [Module ℝ V] (v : Fin n → V) :
    padSMul (1 : Matrix.orthogonalGroup (Fin (n - c)) ℝ) v = v := by
  funext d
  unfold padSMul
  split_ifs with h
  · rw [frameSMul_one]
    rfl
  · rfl

/-- Rotations of vectors compose. -/
theorem padSMul_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g h : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (v : Fin n → V) :
    padSMul (g * h) v = padSMul g (padSMul h v) := by
  funext d
  unfold padSMul
  split_ifs with hd
  · rw [frameSMul_mul]
    congr 1
    funext q
    rw [dif_pos (show ((q.castLE (Nat.sub_le n c)) : ℕ) < n - c from q.isLt)]
    rfl
  · rfl

/-- The identity rotates no components. -/
theorem rotBox_one (a : Fin n → ℝ) :
    rotBox (1 : Matrix.orthogonalGroup (Fin (n - c)) ℝ) a = a := by
  funext d
  unfold rotBox
  split_ifs with h
  · rw [frameSMul_one]
    exact congrArg a (Fin.ext (Nat.sub_add_cancel h))
  · rfl

/-- Rotations of components compose. -/
theorem rotBox_mul (g h : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (a : Fin n → ℝ) :
    rotBox (g * h) a = rotBox g (rotBox h a) := by
  funext d
  unfold rotBox
  split_ifs with hd
  · rw [frameSMul_mul]
    congr 1
    funext q
    rw [dif_pos (show c ≤ ((⟨q + c, by omega⟩ : Fin n) : ℕ) from Nat.le_add_left _ _)]
    exact congrArg (frameSMul h _) (Fin.ext (Nat.add_sub_cancel _ _).symm)
  · rfl

/-- Walls seen in a rotated frame. -/
def rotWalls (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (o : Walls n) : Walls n :=
  fun j ↦ {w | ((w.1.1, (w.1.2.1, rotBox g⁻¹ w.1.2.2)), w.2) ∈ o j}

/-- A representative of a value at a point of the stratum `c`: a frame, the vectors that go to it
and the walls. -/
@[ext]
structure Rep (P : Type) (n c : ℕ) where
  /-- The frame of the bundle. -/
  frame : P
  /-- The vectors taken to the frame. -/
  vec : Fin n → Ambient n
  /-- The offsets of the walls over the point. -/
  walls : Walls n

namespace Rep

variable {P : Type}

instance [TopologicalSpace P] : TopologicalSpace (Rep P n c) :=
  .induced (fun r ↦ (r.frame, r.vec)) inferInstance

/-- The frame and the vectors of a representative are continuous in it. -/
theorem continuous_frame_vec [TopologicalSpace P] :
    Continuous fun r : Rep P n c ↦ (r.frame, r.vec) :=
  continuous_induced_dom

/-- A map into representatives is continuous when frame and vectors are. -/
theorem continuous_iff [TopologicalSpace P] {Y : Type*} [TopologicalSpace Y] {f : Y → Rep P n c} :
    Continuous f ↔ Continuous (fun y ↦ (f y).frame) ∧ Continuous fun y ↦ (f y).vec :=
  continuous_induced_rng.trans continuous_prodMk

instance [MulAction (Matrix.orthogonalGroup (Fin (n - c)) ℝ) P] :
    MulAction (Matrix.orthogonalGroup (Fin (n - c)) ℝ) (Rep P n c) where
  smul g r := ⟨g • r.frame, padSMul g r.vec, rotWalls g r.walls⟩
  one_smul r := Rep.ext (one_smul _ _) (padSMul_one _) (funext fun j ↦ Set.ext fun w ↦ by
    change ((w.1.1, (w.1.2.1, rotBox (1 : Matrix.orthogonalGroup (Fin (n - c)) ℝ)⁻¹ w.1.2.2)), w.2)
      ∈ r.walls j ↔ _
    rw [inv_one, rotBox_one])
  mul_smul g h r := Rep.ext (mul_smul _ _ _) (padSMul_mul _ _ _) (funext fun j ↦ Set.ext fun w ↦ by
    change ((w.1.1, (w.1.2.1, rotBox (g * h)⁻¹ w.1.2.2)), w.2) ∈ r.walls j ↔
      ((w.1.1, (w.1.2.1, rotBox h⁻¹ (rotBox g⁻¹ w.1.2.2))), w.2) ∈ r.walls j
    rw [mul_inv_rev, rotBox_mul])

variable [MulAction (Matrix.orthogonalGroup (Fin (n - c)) ℝ) P]

/-- Rotation rotates the frame. -/
@[simp]
theorem smul_frame (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (r : Rep P n c) :
    (g • r).frame = g • r.frame := rfl

/-- Rotation rotates the vectors. -/
@[simp]
theorem smul_vec (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (r : Rep P n c) :
    (g • r).vec = padSMul g r.vec := rfl

end Rep

/-- The vectors of a frame with a radial vector in the directions of the box of a link: `0` before
the direction `c - 1`, there the radial vector, which is kept at the index `n - c`, then the
frame. -/
def boxFrame (c : ℕ) (v : Fin n → Ambient n) : Fin n → Ambient n :=
  fun d ↦ if c ≤ (d : ℕ) then v ⟨d - c, by omega⟩
    else if h : (d : ℕ) + 1 = c then v ⟨n - c, by omega⟩ else 0

/-- The combination of the box vectors of a frame with given components. -/
def boxComb (c : ℕ) (v : Fin n → Ambient n) (a : Fin n → ℝ) : Ambient n :=
  ∑ d, a d • boxFrame c v d

/-- The vectors with the radial unit vector of codimension `c` in length `k` at the index
`n - c`. -/
def withRadial (k c : ℕ) (v : Fin n → Ambient n) : Fin n → Ambient n :=
  fun d ↦ if (d : ℕ) = n - c then (Pi.single (radialCoord k (c - 1)) 1, 0) else v d

/-- The representative with its radial vector put in. -/
def Rep.addRadial {P : Type} (k : ℕ) (r : Rep P n c) : Rep P n c :=
  ⟨r.frame, withRadial k c r.vec, r.walls⟩

/-- The walls at the point `e` of a link, with representative `r`, put into the offsets `o` of the
link. -/
def compWalls {Q : Type} {j : ℕ} (o : Walls n) (e : ℕ → ℝ) (r : Rep Q n j) : Walls n :=
  fun j' ↦ {w | ∃ p u pt₀ V₀ pt₁ V₁, (w.1, (p, u)) ∈ r.walls j' ∧
    ((e, boxComb j r.vec w.1.2.2), (pt₀, V₀)) ∈ o j ∧
    ((e + p, (u, 0) + boxComb j r.vec w.1.2.2), (pt₁, V₁)) ∈ o j' ∧
    w.2 = (pt₁ - pt₀, V₁ - V₀)}

/-- `r'` represents the value over the point `e` of a link with representative `r`, put over a
point with representative `β` at the offset `pt`. -/
structure IsOver {P Q : Type} {j : ℕ} (β : Rep P n c) (e : ℕ → ℝ) (r : Rep Q n j)
    (pt : ℕ → ℝ) (r' : Rep Q n j) : Prop where
  offset : ((e, 0), (pt, 0)) ∈ β.walls j
  frame : r'.frame = r.frame
  vec : ∀ d, ∃ V, ((e, r.vec d), (pt, V)) ∈ β.walls j ∧
    r'.vec d = (V, 0) + boxComb c β.vec (r.vec d).2
  walls : r'.walls = compWalls β.walls e r

/-- Bundles of frames and links of length `k`: over a frame of the bundle of codimension `i + 1`
the points of a stratum of the link with representatives, their vectors having the components of
the box in the directions of the frame, read through it, and their walls in the link. -/
structure ConfigShape (n k : ℕ) where
  /-- The frames of the bundle of each codimension. -/
  Frame : Fin (k + 1) → Type
  /-- The topology of the frames. -/
  topology : ∀ j, TopologicalSpace (Frame j)
  /-- The orthogonal group moves frames. -/
  action : ∀ j : Fin (k + 1), MulAction (Matrix.orthogonalGroup (Fin (n - j)) ℝ) (Frame j)
  /-- It moves them continuously. -/
  continuous_smul : ∀ (j : Fin (k + 1)) (g : Matrix.orthogonalGroup (Fin (n - j)) ℝ),
    Continuous[topology j, topology j] ((action j).smul g)
  /-- The points of a stratum of the link over a frame, with representatives. -/
  link : ∀ (i : Fin k) (_ : Frame i.succ) (j : Fin ((i : ℕ) + 1)),
    Set ((ℕ → ℝ) × Rep (Frame (j.castLE (Nat.succ_le_succ i.isLt.le))) n j)
  /-- Any representative may be taken. -/
  smul_mem_link : ∀ (i : Fin k) (f : Frame i.succ) (j : Fin ((i : ℕ) + 1))
    (g : Matrix.orthogonalGroup (Fin (n - j)) ℝ) (e : ℕ → ℝ)
    (r : Rep (Frame (j.castLE (Nat.succ_le_succ i.isLt.le))) n j),
    (e, r) ∈ link i f j →
      (e, letI : MulAction (Matrix.orthogonalGroup (Fin (n - j)) ℝ)
            (Frame (j.castLE (Nat.succ_le_succ i.isLt.le))) :=
            action (j.castLE (Nat.succ_le_succ i.isLt.le))
          g • r) ∈ link i f j
  /-- The link read through a rotated frame has rotated components in the box. -/
  mem_link_smul : ∀ (i : Fin k) (f : Frame i.succ) (j : Fin ((i : ℕ) + 1))
    (g : Matrix.orthogonalGroup (Fin (n - i.succ)) ℝ) (e : ℕ → ℝ)
    (r : Rep (Frame (j.castLE (Nat.succ_le_succ i.isLt.le))) n j),
    (e, r) ∈ link i f j →
      (e, (⟨r.frame, fun d ↦ ((r.vec d).1, rotBox g (r.vec d).2), r.walls⟩ :
        Rep (Frame (j.castLE (Nat.succ_le_succ i.isLt.le))) n j)) ∈
        link i ((action i.succ).smul g f) j

variable {k : ℕ} (X : ConfigShape n k)

/-- The topology of the frames. -/
instance (j : Fin (k + 1)) : TopologicalSpace (X.Frame j) := X.topology j

/-- The orthogonal group moves frames. -/
instance (j : Fin (k + 1)) : MulAction (Matrix.orthogonalGroup (Fin (n - j)) ℝ) (X.Frame j) :=
  X.action j

instance (j : Fin (k + 1)) :
    ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - j)) ℝ) (X.Frame j) :=
  ⟨X.continuous_smul j⟩

/-- The representatives at the stratum `j`. -/
abbrev StratumRep (j : Fin (k + 1)) : Type := Rep (X.Frame j) n j

/-- The values at the stratum `j`. -/
abbrev StratumValue (j : Fin (k + 1)) : Type :=
  MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin (n - j)) ℝ) (StratumRep X j)

/-- The values of structured configurations. -/
abbrev ConfigValue : Type := Σ j, StratumValue X j

variable {X}

/-- The value of a representative. -/
def mkValue (j : Fin (k + 1)) (r : StratumRep X j) : ConfigValue X :=
  ⟨j, Quotient.mk _ r⟩

/-- The codimension of the stratum of a value. -/
def codim (v : ConfigValue X) : ℕ := v.1

/-- Every value has a representative. -/
theorem exists_mkValue (v : ConfigValue X) : ∃ j r, mkValue j r = v := by
  obtain ⟨j, q⟩ := v
  obtain ⟨r, rfl⟩ := Quotient.exists_rep q
  exact ⟨j, r, rfl⟩

/-- Representatives of one value differ by a rotation. -/
theorem mkValue_eq_iff {j : Fin (k + 1)} {r r' : StratumRep X j} :
    mkValue j r = mkValue j r' ↔
      ∃ g : Matrix.orthogonalGroup (Fin (n - j)) ℝ, g • r' = r := by
  refine ⟨fun h ↦ MulAction.orbitRel_apply.1 (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2)),
    fun ⟨g, hg⟩ ↦ Sigma.ext rfl (heq_of_eq (Quotient.sound ⟨g, hg⟩))⟩

/-- The points with values of the product of points `W` with representatives of the stratum
`i + 1`, radial vector included, with their links. -/
def productSet {l : ℕ} (i : Fin k) (W : Set (Point n l × StratumRep X i.succ)) :
    Set (Point n l × ConfigValue X) :=
  {z | ∃ w ∈ W, ∃ j : Fin ((i : ℕ) + 1), ∃ e r, (e, r) ∈ X.link i w.2.frame j ∧
    ∃ pt r', IsOver w.2 e r pt r' ∧ z.1 = ((pt + w.1.1.1, w.1.1.2), w.1.2) ∧
      z.2 = mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r'}

/-- The folded points with values that the product of the points of codimension `i + 1` in `S`
with the cones on their links has. -/
def coneSet {l : ℕ} (i : Fin k) (S : Set (Point n l × ConfigValue X)) :
    Set (Point n l × ConfigValue X) :=
  productSet i {w | ∃ zS ∈ S, ∃ β : StratumRep X i.succ, zS.2 = mkValue i.succ β ∧
    ∃ a : ℝ, 0 ≤ a ∧ w = (((Pi.single (radialCoord k i) a + zS.1.1.1, zS.1.1.2), zS.1.2),
      β.addRadial k)}

/-- A point of a product lies in a stratum of codimension at most `i`. -/
theorem codim_le_of_mem_productSet {l : ℕ} {i : Fin k}
    {W : Set (Point n l × StratumRep X i.succ)} {z : Point n l × ConfigValue X}
    (h : z ∈ productSet i W) : codim z.2 ≤ i := by
  obtain ⟨w, -, j, e, r, -, pt, r', -, -, hz⟩ := h
  rw [hz]
  exact Nat.lt_succ_iff.1 j.isLt

end CobordismSingularities.Structured.Excision
