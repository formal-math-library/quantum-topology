/-
The circles and strands of a split manifold as elements of fundamental groups.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Setting
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Twist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# The frame of a split manifold

Read the torus of a split in the plane, `(x, y)` at `(exp (2π i x), exp (π i y / num))`: the
integral points lie on the surface, so a segment between two of them in the part of the plane that
lies in a set through the surface gives an element of the group of that set, closed up along the
surface.  The circle number `l + 1` gives the element `loop l` of the group of the surface, the
segment of the annulus `l` the element `strand l` of a set around it, and a strand conjugates one
circle to the next.  In the group of the manifold the periods of the plane give a homomorphism in
which the product of the strands is the second period and the first circle the first.

## Main definitions

* `CyclicSurgery.Split.planeClass`: the element of a segment of the plane.
* `CyclicSurgery.Split.loop`, `strand`: the circles and the strands.
* `CyclicSurgery.Split.periodHom`: the periods in the group of the manifold.

## Main results

* `CyclicSurgery.Split.strand_mul_loop_mul_inv`: the strands conjugate the circles.
* `CyclicSurgery.Split.loop_two_mul_num`, `circleKernel_eq_normalClosure`: the circles.
* `CyclicSurgery.Split.map_strandWord`: the product of the strands.
-/

open Set Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [PathConnectedSpace X]

/-- A path between images of points of a path connected space as an element of the group at the
image of the base point: out and back along images of chosen paths. -/
def classThrough (f : C(X, Y)) (x₀ : X) {y y' : X} (p : Path (f y) (f y')) :
    FundamentalGroup Y (f x₀) :=
  FundamentalGroup.fromPath (qmk ((((PathConnectedSpace.somePath x₀ y).map f.continuous).trans p).trans
    ((PathConnectedSpace.somePath x₀ y').map f.continuous).symm))

/-- Homotopic paths give one element. -/
theorem classThrough_congr (f : C(X, Y)) (x₀ : X) {y y' : X} {p q : Path (f y) (f y')}
    (h : p.Homotopic q) : classThrough f x₀ p = classThrough f x₀ q := by
  have e : qmk p = qmk q := Path.Homotopic.Quotient.eq.2 h
  simp only [classThrough, Path.Homotopic.Quotient.mk_trans, e]

/-- Paths with the same values between the same points give one element. -/
theorem classThrough_eq (f : C(X, Y)) (x₀ : X) {y y' z z' : X} {p : Path (f y) (f y')}
    {q : Path (f z) (f z')} (hy : y = z) (hy' : y' = z') (h : ∀ t, p t = q t) :
    classThrough f x₀ p = classThrough f x₀ q := by
  subst hy hy'
  rw [Path.ext (funext h)]

/-- Concatenation gives the product. -/
theorem classThrough_trans (f : C(X, Y)) (x₀ : X) {y y' y'' : X} (p : Path (f y) (f y'))
    (q : Path (f y') (f y'')) :
    classThrough f x₀ q * classThrough f x₀ p = classThrough f x₀ (p.trans q) := by
  rw [classThrough, classThrough, classThrough, FundamentalGroup.mul_def]
  refine congrArg FundamentalGroup.fromPath ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- A map carries the elements along. -/
theorem map_classThrough (g : C(Y, Z)) (f : C(X, Y)) (x₀ : X) {y y' : X}
    (p : Path (f y) (f y')) :
    FundamentalGroup.map g (f x₀) (classThrough f x₀ p) =
      classThrough (g.comp f) x₀ (p.map g.continuous) := by
  refine congrArg FundamentalGroup.fromPath ?_
  exact congrArg qmk (Path.ext (funext fun t => by
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply,
      ContinuousMap.comp_apply]
    split_ifs <;> rfl))

namespace Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The torus read in the plane. -/
def plane : C(ℝ × ℝ, M) :=
  ⟨fun z => S.torus (Circle.exp (2 * π * z.1), Circle.exp (π * z.2 / S.num)),
    S.torus.continuous.comp (by fun_prop)⟩

/-- An integral point of the plane. -/
def lattice (P : ℤ × ℤ) : ℝ × ℝ := (P.1, P.2)

/-- The points of a segment path. -/
theorem segment_apply_eq (a b : ℝ × ℝ) (t : I) :
    Path.segment a b t = (1 - (t : ℝ)) • a + (t : ℝ) • b :=
  AffineMap.lineMap_apply_module a b (t : ℝ)

/-- The integral points of the plane lie on the surface. -/
theorem plane_lattice_mem (P : ℤ × ℤ) : S.plane (lattice P) ∈ S.surface := by
  have h : ((Circle.exp (π * P.2 / S.num) : ℂ) ^ S.num).im = 0 := by
    rw [S.im_exp_pow_num, mul_comm, sin_int_mul_pi]
  exact ⟨(S.collar_mem_pieceOne _).2 h.le, (S.collar_mem_pieceTwo _).2 h.ge⟩

/-- The integral point in the surface. -/
def mark (P : ℤ × ℤ) : S.surface := ⟨S.plane (lattice P), S.plane_lattice_mem P⟩

/-- The plane has the periods `(1, 0)` and `(0, 2 num)`. -/
theorem plane_add (z : ℝ × ℝ) (m n : ℤ) :
    S.plane (z + lattice (m, 2 * S.num * n)) = S.plane z := by
  have h : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
  have e₁ : Circle.exp (2 * π * (z.1 + m)) = Circle.exp (2 * π * z.1) :=
    Circle.exp_eq_exp.2 ⟨m, by ring⟩
  have e₂ : Circle.exp (π * (z.2 + (2 * S.num * n : ℤ)) / S.num) =
      Circle.exp (π * z.2 / S.num) :=
    Circle.exp_eq_exp.2 ⟨n, by push_cast; field_simp⟩
  exact congrArg S.torus (Prod.ext e₁ e₂)

/-- The integral points repeat with the periods. -/
theorem mark_add (P : ℤ × ℤ) (m n : ℤ) : S.mark (P + (m, 2 * S.num * n)) = S.mark P := by
  refine Subtype.ext ((congrArg S.plane ?_).trans (S.plane_add (lattice P) m n))
  ext <;> simp [lattice]

variable [PathConnectedSpace S.surface] (x₀ : S.surface) {A : Set M} (hA : S.surface ⊆ A)

/-- The element of the segment between two integral points, in a set through the surface that
contains its image. -/
def planeClass (P Q : ℤ × ℤ) (h : MapsTo S.plane (segment ℝ (lattice P) (lattice Q)) A) :
    FundamentalGroup A (Set.inclusion hA x₀) :=
  classThrough ⟨Set.inclusion hA, continuous_inclusion hA⟩ x₀ (y := S.mark P) (y' := S.mark Q)
    { toFun := fun t => ⟨S.plane (Path.segment (lattice P) (lattice Q) t),
        h (Path.range_segment (lattice P) (lattice Q) ▸ mem_range_self t)⟩
      continuous_toFun := (S.plane.continuous.comp (Path.continuous _)).subtype_mk _
      source' := Subtype.ext (congrArg S.plane (Path.source _))
      target' := Subtype.ext (congrArg S.plane (Path.target _)) }

/-- Segments in a convex set that lies in `A` compose. -/
theorem planeClass_mul {P Q R : ℤ × ℤ} {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    (hKA : MapsTo S.plane K A) (hP : lattice P ∈ K) (hQ : lattice Q ∈ K) (hR : lattice R ∈ K) :
    S.planeClass x₀ hA Q R (hKA.mono_left (hK.segment_subset hQ hR)) *
        S.planeClass x₀ hA P Q (hKA.mono_left (hK.segment_subset hP hQ)) =
      S.planeClass x₀ hA P R (hKA.mono_left (hK.segment_subset hP hR)) := by
  have : ContractibleSpace K := hK.contractibleSpace ⟨_, hP⟩
  have hmem : ∀ {a b : ℝ × ℝ}, a ∈ K → b ∈ K → ∀ t, Path.segment a b t ∈ K := fun {a b} ha hb t =>
    hK.segment_subset ha hb (Path.range_segment a b ▸ mem_range_self t)
  let γ : ∀ {a b : ℝ × ℝ} (ha : a ∈ K) (hb : b ∈ K), Path (⟨a, ha⟩ : K) ⟨b, hb⟩ := fun {a b} ha hb =>
    ⟨⟨fun t => ⟨Path.segment a b t, hmem ha hb t⟩, (Path.continuous _).subtype_mk _⟩,
      Subtype.ext (Path.source _), Subtype.ext (Path.target _)⟩
  let φ : C(K, A) := ⟨fun z => ⟨S.plane z, hKA z.2⟩,
    (S.plane.continuous.comp continuous_subtype_val).subtype_mk _⟩
  rw [planeClass, planeClass, planeClass, classThrough_trans]
  refine classThrough_congr _ _ (Path.Homotopic.Quotient.eq.1 ?_)
  have h := congrArg qmk (Path.map_trans (γ hP hQ) (γ hQ hR) φ.continuous)
  have h' := Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic ((γ hP hQ).trans (γ hQ hR)) (γ hP hR)).map φ)
  exact h.symm.trans h'

/-- A period moves no element. -/
theorem planeClass_add {P Q : ℤ × ℤ} (m n : ℤ)
    (h : MapsTo S.plane (segment ℝ (lattice P) (lattice Q)) A)
    (h' : MapsTo S.plane (segment ℝ (lattice (P + (m, 2 * S.num * n)))
      (lattice (Q + (m, 2 * S.num * n)))) A) :
    S.planeClass x₀ hA (P + (m, 2 * S.num * n)) (Q + (m, 2 * S.num * n)) h' =
      S.planeClass x₀ hA P Q h := by
  refine classThrough_eq _ _ (S.mark_add P m n) (S.mark_add Q m n) fun t => Subtype.ext ?_
  show S.plane (Path.segment _ _ t) = S.plane (Path.segment _ _ t)
  rw [← S.plane_add (Path.segment (lattice P) (lattice Q) t) m n]
  refine congrArg S.plane ?_
  rw [segment_apply_eq, segment_apply_eq]
  ext <;> simp [lattice] <;> ring

/-- The circle `l + 1` in the surface. -/
def circleMap (l : ℕ) : C(Circle, S.surface) :=
  ⟨fun u => ⟨S.circle (l + 1) u, S.circle_mem_surface _ u⟩, by fun_prop⟩

/-- The circle `l + 1`, based along the surface. -/
def loop (l : ℕ) : FundamentalGroup S.surface x₀ :=
  classThrough (ContinuousMap.id _) x₀ (y := S.circleMap l 1) (y' := S.circleMap l 1)
    (Canon.circlePath.map (S.circleMap l).continuous)

omit [PathConnectedSpace S.surface] in
/-- The circles repeat with the period `2 num`. -/
theorem circle_add_two_mul_num (l : ℕ) : S.circle (l + 2 * S.num) = S.circle l := by
  have h : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
  ext u
  exact congrArg (fun z => S.torus (u, z))
    (Circle.exp_eq_exp.2 ⟨1, by push_cast; field_simp⟩)

/-- After `2 num` circles the first one is back. -/
theorem loop_two_mul_num : S.loop x₀ (2 * S.num) = S.loop x₀ 0 := by
  have e : S.circleMap (2 * S.num) = S.circleMap 0 := by
    ext u
    show S.circle (2 * S.num + 1) u = S.circle 1 u
    rw [add_comm, S.circle_add_two_mul_num]
  exact classThrough_eq _ _ (DFunLike.congr_fun e 1) (DFunLike.congr_fun e 1) fun t =>
    DFunLike.congr_fun e _

/-- The circle kernel of the surface is normally generated by the based circles. -/
theorem circleKernel_eq_normalClosure (L : Set ℕ) :
    S.circleKernel x₀ ((· + 1) '' L) = Subgroup.normalClosure (S.loop x₀ '' L) := by
  refine le_antisymm (le_of_le_of_eq (S.circleKernel_le_ker (QuotientGroup.mk' _) ?_)
    (QuotientGroup.ker_mk' _)) (Subgroup.normalClosure_mono ?_)
  · rintro _ ⟨l, hl, rfl⟩ f hf
    obtain rfl : f = S.circleMap l := ContinuousMap.ext fun u => Subtype.ext (hf u)
    refine Canon.killsLoopsThrough_of_curve _ _ (PathConnectedSpace.somePath x₀ (S.circleMap l 1))
      (MonoidHom.mem_ker.1 ?_)
    rw [QuotientGroup.ker_mk']
    exact Subgroup.subset_normalClosure ⟨l, hl, rfl⟩
  · rintro _ ⟨l, hl, rfl⟩
    exact ⟨l + 1, ⟨l, hl, rfl⟩, S.circleMap l, fun u => rfl, 1,
      PathConnectedSpace.somePath x₀ (S.circleMap l 1), Canon.circlePath, rfl⟩

/-- The whole circle kernel of the surface. -/
theorem circleKernel_univ :
    S.circleKernel x₀ univ =
      Subgroup.normalClosure {d | ∃ l ≤ 2 * S.num, d = S.loop x₀ l} := by
  have hset : {d | ∃ l ≤ 2 * S.num, d = S.loop x₀ l} = S.loop x₀ '' Iic (2 * S.num) :=
    ext fun d => exists_congr fun l => and_congr Iff.rfl eq_comm
  rw [hset, ← S.circleKernel_eq_normalClosure]
  refine le_antisymm (Subgroup.normalClosure_mono ?_) (S.circleKernel_mono x₀ (subset_univ _))
  rintro g ⟨l, -, f, hf, hg⟩
  have hp : ∀ k l, S.circle (l + k * (2 * S.num)) = S.circle l := fun k l => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, S.circle_add_two_mul_num, ih]
  obtain ⟨i, hi, e⟩ : ∃ i ≤ 2 * S.num, S.circle l = S.circle (i + 1) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · refine ⟨2 * S.num - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel (by have := S.num_pos; omega)]
      simpa using (S.circle_add_two_mul_num 0).symm
    · refine ⟨(l - 1) % (2 * S.num), (Nat.mod_lt _ (by have := S.num_pos; omega)).le, ?_⟩
      rw [← hp ((l - 1) / (2 * S.num)) ((l - 1) % (2 * S.num) + 1)]
      have h := Nat.mod_add_div' (l - 1) (2 * S.num)
      generalize (l - 1) / (2 * S.num) * (2 * S.num) = c at h ⊢
      generalize (l - 1) % (2 * S.num) = r at h ⊢
      congr 1
      omega
  exact ⟨i + 1, ⟨i, hi, rfl⟩, f, fun u => by rw [hf, e], hg⟩

omit [PathConnectedSpace S.surface] in
/-- A segment along a circle. -/
theorem mapsTo_segment_circle (l : ℕ) :
    MapsTo S.plane (segment ℝ (lattice (0, (l : ℤ))) (lattice (1, (l : ℤ)))) S.surface := by
  intro z hz
  obtain ⟨s, t, -, -, hst, rfl⟩ := hz
  have e : (s • lattice (0, (l : ℤ)) + t • lattice (1, (l : ℤ))).2 = l := by
    simp [lattice, ← add_mul, hst]
  show S.torus (_, Circle.exp (π * _ / S.num)) ∈ S.surface
  rw [e]
  exact S.circle_mem_surface l _

/-- A based circle in a set through the surface is the segment of its period. -/
theorem map_loop (l : ℕ) (h : MapsTo S.plane
      (segment ℝ (lattice (0, (l + 1 : ℕ))) (lattice (1, (l + 1 : ℕ)))) A) :
    FundamentalGroup.map ⟨Set.inclusion hA, continuous_inclusion hA⟩ x₀ (S.loop x₀ l) =
      S.planeClass x₀ hA (0, (l + 1 : ℕ)) (1, (l + 1 : ℕ)) h := by
  refine (map_classThrough _ (ContinuousMap.id _) x₀ _).trans (classThrough_eq _ _ ?_ ?_ ?_)
  · refine Subtype.ext ?_
    show S.circle (l + 1) 1 = S.plane _
    simp [plane, lattice, circle]
  · refine Subtype.ext ?_
    show S.circle (l + 1) 1 = S.plane _
    simp [plane, lattice, circle]
  · intro t
    refine Subtype.ext ?_
    show S.circle (l + 1) (Circle.exp (2 * π * t)) = S.plane _
    rw [segment_apply_eq]
    simp [plane, lattice, circle]
    congr 3
    ring

omit [PathConnectedSpace S.surface] in
/-- The band of an annulus in the plane lies on it. -/
theorem mapsTo_band (l : ℕ) :
    MapsTo S.plane (univ ×ˢ Icc (l : ℝ) (l + 1)) (S.annulus l) := fun z hz =>
  ⟨(Circle.exp (2 * π * z.1), z.2), ⟨trivial, hz.2⟩, rfl⟩

omit [PathConnectedSpace S.surface] in
/-- The segment of the annulus `l`. -/
theorem mapsTo_segment_strand (l : ℕ) :
    MapsTo S.plane (segment ℝ (lattice (0, (l : ℤ))) (lattice (0, (l + 1 : ℕ)))) (S.annulus l) :=
  (S.mapsTo_band l).mono_left ((convex_univ.prod (convex_Icc _ _)).segment_subset
    ⟨trivial, by simp [lattice]⟩ ⟨trivial, by simp [lattice]⟩)

/-- The strand across the annulus `l`. -/
def strand (l : ℕ) (hl : S.annulus l ⊆ A) : FundamentalGroup A (Set.inclusion hA x₀) :=
  S.planeClass x₀ hA (0, l) (0, (l + 1 : ℕ)) fun _ hz => hl (S.mapsTo_segment_strand l hz)

/-- A strand conjugates a circle to the next one. -/
theorem strand_mul_loop_mul_inv (l : ℕ) (hl : S.annulus (l + 1) ⊆ A) :
    S.strand x₀ hA (l + 1) hl *
        FundamentalGroup.map ⟨Set.inclusion hA, continuous_inclusion hA⟩ x₀ (S.loop x₀ l) *
        (S.strand x₀ hA (l + 1) hl)⁻¹ =
      FundamentalGroup.map ⟨Set.inclusion hA, continuous_inclusion hA⟩ x₀ (S.loop x₀ (l + 1)) := by
  let K : Set (ℝ × ℝ) := univ ×ˢ Icc ((l + 1 : ℕ) : ℝ) ((l + 1 : ℕ) + 1)
  have hK : Convex ℝ K := convex_univ.prod (convex_Icc _ _)
  have hKA : MapsTo S.plane K A := (S.mapsTo_band (l + 1)).mono_right hl
  have hlow : ∀ m : ℤ, lattice (m, ((l + 1 : ℕ) : ℤ)) ∈ K := fun m => ⟨trivial, by simp [lattice]⟩
  have hhigh : ∀ m : ℤ, lattice (m, ((l + 1 + 1 : ℕ) : ℤ)) ∈ K := fun m =>
    ⟨trivial, by simp [lattice]⟩
  have hseg : MapsTo S.plane
      (segment ℝ (lattice (1, ((l + 1 : ℕ) : ℤ))) (lattice (1, ((l + 1 + 1 : ℕ) : ℤ)))) A :=
    hKA.mono_left (hK.segment_subset (hlow 1) (hhigh 1))
  rw [mul_inv_eq_iff_eq_mul, S.map_loop x₀ hA l (hKA.mono_left (hK.segment_subset (hlow 0) (hlow 1))),
    S.map_loop x₀ hA (l + 1) (hKA.mono_left (hK.segment_subset (hhigh 0) (hhigh 1)))]
  have e : S.strand x₀ hA (l + 1) hl =
      S.planeClass x₀ hA (1, ((l + 1 : ℕ) : ℤ)) (1, ((l + 1 + 1 : ℕ) : ℤ)) hseg := by
    refine (S.planeClass_add x₀ hA (P := (0, ((l + 1 : ℕ) : ℤ))) (Q := (0, ((l + 1 + 1 : ℕ) : ℤ)))
      1 0 (hKA.mono_left (hK.segment_subset (hlow 0) (hhigh 0))) ?_).symm.trans ?_
    · simpa using hseg
    · simp
  conv_lhs => rw [e]
  rw [S.planeClass_mul x₀ hA hK hKA (hlow 0) (hlow 1) (hhigh 1)]
  exact (S.planeClass_mul x₀ hA hK hKA (hlow 0) (hhigh 0) (hhigh 1)).symm

/-- The element of a segment in the group of the manifold. -/
def globalClass (P Q : ℤ × ℤ) : FundamentalGroup M (x₀ : M) :=
  FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set M), M))
    (Set.inclusion (subset_univ S.surface) x₀)
    (S.planeClass x₀ (subset_univ S.surface) P Q fun _ _ => mem_univ _)

/-- The elements in the group of a set go to those in the group of the manifold. -/
theorem map_planeClass (P Q : ℤ × ℤ) (h : MapsTo S.plane (segment ℝ (lattice P) (lattice Q)) A) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M))
        (Set.inclusion hA x₀) (S.planeClass x₀ hA P Q h) =
      S.globalClass x₀ P Q := by
  refine congrArg FundamentalGroup.fromPath (congrArg qmk (Path.ext (funext fun t => ?_)))
  simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
  split_ifs <;> rfl

/-- Segments compose in the group of the manifold. -/
theorem globalClass_mul (P Q R : ℤ × ℤ) :
    S.globalClass x₀ Q R * S.globalClass x₀ P Q = S.globalClass x₀ P R := by
  rw [globalClass, globalClass, ← map_mul, globalClass]
  exact congrArg _ (S.planeClass_mul x₀ _ convex_univ (fun _ _ => mem_univ _) trivial trivial trivial)

/-- A period moves no element of the group of the manifold. -/
theorem globalClass_add (P Q : ℤ × ℤ) (m n : ℤ) :
    S.globalClass x₀ (P + (m, 2 * S.num * n)) (Q + (m, 2 * S.num * n)) = S.globalClass x₀ P Q :=
  congrArg (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set M), M))
    (Set.inclusion (subset_univ S.surface) x₀))
    (S.planeClass_add x₀ (subset_univ S.surface) m n (P := P) (Q := Q)
      (fun _ _ => mem_univ _) fun _ _ => mem_univ _)

/-- The periods of the plane at the first circle, in the group of the manifold. -/
def periodHom : Multiplicative (ℤ × ℤ) →* FundamentalGroup M (x₀ : M) :=
  MonoidHom.mk' (fun v => S.globalClass x₀ (0, 1) ((0, 1) + (v.toAdd.1, 2 * S.num * v.toAdd.2)))
    fun v w => by
      refine (S.globalClass_mul x₀ (0, 1) ((0, 1) + (w.toAdd.1, 2 * S.num * w.toAdd.2)) _).symm.trans
        (congrArg (· * _) ?_)
      rw [← S.globalClass_add x₀ (0, 1) ((0, 1) + (v.toAdd.1, 2 * S.num * v.toAdd.2))
        w.toAdd.1 w.toAdd.2]
      congr 1
      ext <;> simp
      ring

/-- The first circle is the first period. -/
theorem periodHom_fst (hA : S.surface ⊆ A) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) (Set.inclusion hA x₀)
        (FundamentalGroup.map ⟨Set.inclusion hA, continuous_inclusion hA⟩ x₀ (S.loop x₀ 0)) =
      S.periodHom x₀ (.ofAdd (1, 0)) := by
  refine (congrArg _ (S.map_loop x₀ hA 0 ((S.mapsTo_segment_circle 1).mono_right hA))).trans
    ((S.map_planeClass x₀ hA _ _ _).trans ?_)
  simp [periodHom]

/-- The product of the strands along the first `n` pairs of annuli. -/
theorem map_strandWord {G : Type*} [Group G] (ψ : FundamentalGroup M (x₀ : M) →* G) (n : ℕ) :
    Manifold3.CyclicSurgery.Tower.strandWord
        (fun j => ψ (S.globalClass x₀ (0, (2 * j + 1 : ℕ)) (0, (2 * j + 1 + 1 : ℕ))))
        (fun j => ψ (S.globalClass x₀ (0, (2 * j + 2 : ℕ)) (0, (2 * j + 2 + 1 : ℕ)))) n =
      ψ (S.globalClass x₀ (0, 1) (0, (2 * n + 1 : ℕ))) := by
  induction n with
  | zero =>
    show 1 = ψ (S.globalClass x₀ (0, 1) (0, 1))
    rw [left_eq_mul.1 (S.globalClass_mul x₀ (0, 1) (0, 1) (0, 1)).symm, map_one]
  | succ n ih =>
    show _ * _ * Manifold3.CyclicSurgery.Tower.strandWord _ _ n = _
    rw [ih, ← map_mul, ← map_mul, S.globalClass_mul, S.globalClass_mul]
    congr 3

/-- The product of all strands is the second period. -/
theorem globalClass_num :
    S.globalClass x₀ (0, 1) (0, (2 * S.num + 1 : ℕ)) = S.periodHom x₀ (.ofAdd (0, 1)) :=
  congrArg (S.globalClass x₀ (0, 1)) (by ext <;> simp [add_comm])

end Split

end CyclicSurgery

end
