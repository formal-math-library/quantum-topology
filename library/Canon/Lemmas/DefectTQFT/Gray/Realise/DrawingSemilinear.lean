/-
Drawings and spheres of sequences are semilinear.
-/
import Canon.DefectTQFT.Gray.Drawing
import Canon.Lemmas.DefectTQFT.Gray.Semilinear
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Strips

/-!
# Semilinear pictures

Stacks of surfaces at piecewise affine heights, hence drawings of words and sequences, the
spheres between two diagrams and the normals of the cube are semilinear.

## Main results

* `DefectTQFT.IsSemilinear.ite`, `DefectTQFT.isSemilinear_stackMark`
* `DefectTQFT.StepSequence.isSemilinear_drawingAt`
* `DefectTQFT.isSemilinear_sphereMark`, `DefectTQFT.isSemilinear_cubeOutward`
-/

noncomputable section

universe u

namespace DefectTQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*}

/-- A case distinction by a semilinear condition between semilinear functions is semilinear. -/
theorem IsSemilinear.ite {p : E → Prop} [∀ x, Decidable (p x)] (hp : IsSemilinear p)
    {f g : E → α} (hf : IsSemilinear f) (hg : IsSemilinear g) :
    IsSemilinear fun x => if p x then f x else g x := by
  obtain ⟨H, hH⟩ := hp.map₂ (hf.map₂ hg Prod.mk) Prod.mk
  refine ⟨H, fun x y e => ?_⟩
  have h := hH x y e
  exact if_congr (iff_of_eq (congrArg Prod.fst h)) (congrArg (fun q => q.2.1) h)
    (congrArg (fun q => q.2.2) h)

/-- Semilinear conditions can be conjoined. -/
theorem IsSemilinear.and {p q : E → Prop} (hp : IsSemilinear p) (hq : IsSemilinear q) :
    IsSemilinear fun x => p x ∧ q x :=
  hp.map₂ hq And

variable [FiniteDimensional ℝ E]

/-- Equality of piecewise affine functions is semilinear. -/
theorem IsPiecewiseAffine.isSemilinear_eq {f g : E → ℝ} (hf : IsPiecewiseAffine f)
    (hg : IsPiecewiseAffine g) : IsSemilinear fun x => f x = g x := by
  refine (congrArg IsSemilinear (funext fun x => ?_)).mp
    ((hf.sub hg).isSemilinear_sign.map fun s => s = 0)
  simp [sign_eq_zero_iff, sub_eq_zero]

/-- An inequality between piecewise affine functions is semilinear. -/
theorem IsPiecewiseAffine.isSemilinear_le {f g : E → ℝ} (hf : IsPiecewiseAffine f)
    (hg : IsPiecewiseAffine g) : IsSemilinear fun x => f x ≤ g x := by
  refine (congrArg IsSemilinear (funext fun x => ?_)).mp
    ((hf.sub hg).isSemilinear_sign.map fun s => s ≤ 0)
  simp [sign_nonpos_iff]

variable {L : Fin 4 → Type u}

/-- A stack of surfaces at piecewise affine heights, read at a piecewise affine place, is
semilinear. -/
theorem isSemilinear_stackMark (s t : L 2 → L 3) (a : L 3) :
    ∀ (l : List (L 2 × ℤˣ)) {H : ℕ → E → ℝ}, (∀ j, IsPiecewiseAffine (H j)) → ∀ {X : E → ℝ},
      IsPiecewiseAffine X →
      IsSemilinear fun z => stackMark s t a (placed l fun j => H j z) (X z) := by
  intro l H hH X hX
  choose D hD using fun j => ((hH j).sub hX).isSemilinear_sign
  classical
  refine ⟨(Finset.range l.length).biUnion D, fun z z' h => ?_⟩
  have key : ∀ j < l.length, (H j z = X z ↔ H j z' = X z') ∧ (X z < H j z ↔ X z' < H j z') := by
    intro j hj
    have e : SignType.sign (H j z - X z) = SignType.sign (H j z' - X z') :=
      hD j z z' fun d hd => h d (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, hd⟩)
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_zero, ← sign_eq_zero_iff, e, sign_eq_zero_iff, sub_eq_zero]
    · rw [← sub_pos, ← sign_eq_one_iff, e, sign_eq_one_iff, sub_pos]
  -- the two lists agree position by position
  simp only [stackMark, map_fst_placed]
  simp only [placed, List.find?_map, List.countP_map]
  have hidx : ∀ q ∈ l.zipIdx, q.2 < l.length := fun q hq => by
    have := List.mem_zipIdx hq
    omega
  have h1 : l.zipIdx.find? ((fun p => decide (p.2 = X z)) ∘ fun q => (q.1, H q.2 z)) =
      l.zipIdx.find? ((fun p => decide (p.2 = X z')) ∘ fun q => (q.1, H q.2 z')) :=
    List.find?_congr fun q hq => decide_eq_decide.2 (key q.2 (hidx q hq)).1
  have h2 : l.zipIdx.countP ((fun p => decide (X z < p.2)) ∘ fun q => (q.1, H q.2 z)) =
      l.zipIdx.countP ((fun p => decide (X z' < p.2)) ∘ fun q => (q.1, H q.2 z')) :=
    List.countP_congr fun q hq => by simpa using (key q.2 (hidx q hq)).2
  rw [h1, h2]
  cases List.find? _ l.zipIdx <;> rfl

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}

/-- The drawing of a word is semilinear. -/
theorem SurfaceWord.isSemilinear_drawing (f : SurfaceWord A.data a b) {X : E → ℝ}
    (hX : IsPiecewiseAffine X) : IsSemilinear fun z => f.drawing (X z) :=
  isSemilinear_stackMark A.source A.target a f.letters (H := fun j _ => spot f.letters.length j)
    (fun _ => IsPiecewiseAffine.const _) hX

variable (glyph : Glyph A G)

/-- The drawing of a step is semilinear. -/
theorem Step.isSemilinear_drawing {f g : SurfaceWord A.data a b} (s : Step G f g) {T X : E → ℝ}
    (hT : IsPiecewiseAffine T) (hX : IsPiecewiseAffine X) :
    IsSemilinear fun z => s.drawing glyph (T z) (X z) := by
  have side : ∀ (w : List (D.Label 2 × ℤˣ)) (m : ℕ), IsSemilinear fun z =>
      stackMark A.source A.target a
        (converging (meetShare (T z)) s.left.letters.length m w) (X z) := fun w m => by
    simp only [converging_eq]
    exact isSemilinear_stackMark A.source A.target a w
      (fun j => by simpa using (isPiecewiseAffine_convergeSpot _ m w.length j 0).comp hT) hX
  simp only [Step.drawing]
  exact ((hT.isSemilinear_eq (IsPiecewiseAffine.const _)).and
    (hX.isSemilinear_eq (IsPiecewiseAffine.const _))).ite (IsSemilinear.const _)
      ((hT.isSemilinear_le (IsPiecewiseAffine.const _)).ite (side f.letters _)
        (side g.letters _))

namespace StepSequence

variable {f : SurfaceWord A.data a b}

/-- The drawing of a sequence is semilinear in time and height. -/
theorem isSemilinear_drawingAt : ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g)
    {T Z : E → ℝ}, IsPiecewiseAffine T → IsPiecewiseAffine Z →
    IsSemilinear fun z => X.drawingAt glyph (T z) (Z z)
  | _, .nil, _, _, _, hZ => f.isSemilinear_drawing hZ
  | _, .cons p s, _, _, hT, hZ =>
    (hT.isSemilinear_le (IsPiecewiseAffine.const _)).ite (isSemilinear_drawingAt p hT hZ)
      (s.isSemilinear_drawing glyph (hT.sub (IsPiecewiseAffine.const _)) hZ)

end StepSequence

/-- A sphere between two diagrams is semilinear. -/
theorem isSemilinear_sphereMark {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g) :
    IsSemilinear (sphereMark glyph X X') := by
  have hp : ∀ i : Fin 3, IsPiecewiseAffine fun q : Fin 3 → ℝ => q i := fun i =>
    IsPiecewiseAffine.id.apply i
  have hX : ∀ Y : StepSequence G f g,
      IsSemilinear fun q : Fin 3 → ℝ => Y.drawing glyph (q 0) (q 1) := fun Y =>
    Y.isSemilinear_drawingAt glyph (((IsPiecewiseAffine.const _).sub (hp 1)).mul_const _) (hp 0)
  exact ((hp 2).isSemilinear_eq (IsPiecewiseAffine.const _)).ite (hX X')
    (((hp 2).isSemilinear_eq (IsPiecewiseAffine.const _)).ite (hX X)
      (((hp 1).isSemilinear_eq (IsPiecewiseAffine.const _)).ite (g.isSemilinear_drawing (hp 0))
        (f.isSemilinear_drawing (hp 0))))

/-- The outward normal of the cube is semilinear. -/
theorem isSemilinear_cubeOutward : IsSemilinear cubeOutward := by
  have h : ∀ (i : Fin 3) (c : ℝ), IsSemilinear fun q : Fin 3 → ℝ => q i = c := fun i c =>
    (IsPiecewiseAffine.id.apply i).isSemilinear_eq (IsPiecewiseAffine.const c)
  exact (h 2 1).ite (.const _) ((h 2 0).ite (.const _) ((h 1 1).ite (.const _)
    ((h 1 0).ite (.const _) ((h 0 1).ite (.const _) (.const _)))))

end DefectTQFT

end
