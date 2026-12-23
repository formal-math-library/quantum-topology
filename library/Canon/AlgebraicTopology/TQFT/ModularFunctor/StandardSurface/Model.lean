import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.Homotopy.Path


open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor.LabelSet
open scoped TensorProduct Real

noncomputable section

namespace ModularFunctor

def modelCentre (n : ℕ) (j : Fin n) : ℂ := ((2 * ((j : ℕ) : ℝ) - n) / n : ℝ)

def modelRadius (n : ℕ) : ℝ := 1 / (2 * n)

def modelSurface (n : ℕ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ ∀ j : Fin n, (j : ℕ) ≠ 0 → modelRadius n ≤ ‖z - modelCentre n j‖}

def modelParam (n : ℕ) (j : Fin n) (w : ℂ) : ℂ :=
  if (j : ℕ) = 0 then w else modelCentre n j + (modelRadius n : ℂ) * conj w

/-- A standard sphere with `n` holes: an extended surface, a numbering of its boundary circles and a
chart onto the plane model `modelSurface n` that reads the `j`-th parametrisation as `modelParam n j`.
The form is zero, as it is for a surface of genus zero.

See more: standard textbooks
Convention: the fixed model is planar, the unit disc less `n - 1` discs of radius `1 / (2 n)` centred at `(2 j - n) / n`; so the annulus has radii `1 / 4` and `1`, and the source's annulus of radii `1` and `2` is homeomorphic to it. -/
structure StandardSurface (n : ℕ) extends ExtendedSurface where
  circle : stdPLCircle ≃ Circle
  circle_vertex : ∀ (x : stdPLCircle) (k : Fin (2 + 1)),
    (x : Fin (2 + 1) →₀ ℝ) = Finsupp.single k 1 → circle x = Circle.exp (2 * π * (k : ℕ) / 3)
  circle_reflect : ∀ t : stdPLCircle, (circle (stdPLCircle.reflect t) : ℂ) = conj (circle t : ℂ)
  chart : carrier ≃ₜ modelSurface n
  numbering : Fin n ≃ boundaryIndex
  chart_param : ∀ j t, (chart (param (numbering j) t) : ℂ) = modelParam n j (circle t)
  form_eq_zero : form = 0

namespace StandardSurface

variable {n : ℕ} (Q : StandardSurface n)

def _root_.ModularFunctor.modelSeam (n : ℕ) (ε : ℝ) (j : Fin n) (t : ℝ) : ℂ :=
  let a : ℝ := if (j : ℕ) = 0 then π else 0
  let b : ℝ := if (finRotate n j : ℕ) = 0 then 0 else -π
  if t ≤ 1 / 3 then modelParam n j (Circle.exp (ε + 3 * t * (a - ε)))
  else if t ≤ 2 / 3 then modelParam n j (Circle.exp a) + ((3 * t - 1 : ℝ) : ℂ) *
    (modelParam n (finRotate n j) (Circle.exp b) - modelParam n j (Circle.exp a))
  else modelParam n (finRotate n j) (Circle.exp (b + (3 * t - 2) * (-ε - b)))

/-- A system of seams on a standard surface: for an angle `ε` strictly between `0` and `π`, pairwise
disjoint properly embedded arcs, the `j`-th from the point of angle `ε` of the circle `j` to the
point of angle `-ε` of the next circle, the numbers being read modulo `n`.

The source fixes one numbering and one such system on each of the disc, the annulus and the pair of
pants. Here the systems that may be fixed are those which, seen in the chart, follow `modelSeam`:
along the circle `j` to the real axis, along it to the next circle, and along that circle.

See more: standard textbooks
Convention: the fixed system is taken in one homotopy class: in the chart, seam `j` is homotopic relative to its ends to `modelSeam n ε j`. -/
structure Seams where
  angle : ℝ
  angle_mem : angle ∈ Ioo 0 π
  seam : Fin n → C(unitInterval, Q.carrier)
  isEmbedding : ∀ j, IsEmbedding (seam j)
  seam_zero : ∀ j, seam j 0 = Q.param (Q.numbering j) (Q.circle.symm (Circle.exp angle))
  seam_one : ∀ j, seam j 1 =
    Q.param (Q.numbering (finRotate n j)) (Q.circle.symm (Circle.exp (-angle)))
  seam_interior : ∀ j t i s, seam j t = Q.param i s → t = 0 ∨ t = 1
  pairwise_disjoint : Pairwise fun j k => Disjoint (range (seam j)) (range (seam k))
  homotopic_modelSeam : ∀ j, ∃ γ : Path (Q.chart (seam j 0)) (Q.chart (seam j 1)),
    (∀ t, (γ t : ℂ) = modelSeam n angle j t) ∧
      Path.Homotopic ⟨(Q.chart : C(Q.carrier, modelSurface n)).comp (seam j), rfl, rfl⟩ γ

def _root_.ModularFunctor.modelTwist (n : ℕ) (j : Fin n) (z : ℂ) : ℂ :=
  let c : ℂ := if (j : ℕ) = 0 then 0 else modelCentre n j
  let a : ℝ := if (j : ℕ) = 0 then 1 - modelRadius n else modelRadius n
  if ‖z - c‖ ∈ Icc a (a + modelRadius n) then
    c + (z - c) * Circle.exp (2 * π * (‖z - c‖ - a) / modelRadius n) else z

def IsTwist (j : Fin n) (c : MappingClass Q.toExtendedSurface Q.toExtendedSurface) : Prop :=
  ∃ h : Homeo Q.toExtendedSurface Q.toExtendedSurface, (Quot.mk _ h : MappingClass _ _) = c ∧
    ∀ x, (Q.chart (h.toHomeomorph x) : ℂ) = modelTwist n j (Q.chart x)

def PermutesBoundary (σ : Equiv.Perm (Fin n))
    (h : Homeo Q.toExtendedSurface Q.toExtendedSurface) : Prop :=
  ∀ j t, h.toHomeomorph (Q.param (Q.numbering j) t) = Q.param (Q.numbering (σ j)) t

def Seams.IsRotation {Q : StandardSurface n} (S : Q.Seams)
    (c : MappingClass Q.toExtendedSurface Q.toExtendedSurface) : Prop :=
  ∃ h, (Quot.mk _ h : MappingClass _ _) = c ∧ Q.PermutesBoundary (finRotate n) h ∧
    ∀ j, h.toHomeomorph '' range (S.seam j) = range (S.seam (finRotate n j))

def _root_.ModularFunctor.modelHalfTwist (z : ℂ) : ℂ :=
  let r : ℝ := modelRadius 3
  let c₁ : ℂ := modelCentre 3 1
  let c₂ : ℂ := modelCentre 3 2
  if 3 / 4 ≤ ‖z‖ then z * Circle.exp (4 * π * (1 - ‖z‖))
  else if ‖z - c₁‖ ≤ 3 * r / 2 then -c₁ + (z - c₁) * Circle.exp (2 * π * (‖z - c₁‖ - r) / r)
  else if ‖z - c₂‖ ≤ 3 * r / 2 then -c₂ + (z - c₂) * Circle.exp (2 * π * (‖z - c₂‖ - r) / r)
  else -z

def IsHalfTwist (P : StandardSurface 3) (c : MappingClass P.toExtendedSurface P.toExtendedSurface) :
    Prop :=
  ∃ h : Homeo P.toExtendedSurface P.toExtendedSurface, (Quot.mk _ h : MappingClass _ _) = c ∧
    ∀ x, (P.chart (h.toHomeomorph x) : ℂ) = modelHalfTwist (P.chart x)

def labeled {L : Type} [ModularFunctor.LabelSet L] (l : Fin n → L) : LabeledExtendedSurface L :=
  ⟨Q.toExtendedSurface, l ∘ Q.numbering.symm⟩

def labeledHom {L : Type} [ModularFunctor.LabelSet L] (g : Q.MappingClassGroup)
    (σ : Equiv.Perm (Fin n)) (hg : ∃ h : Homeo Q.toExtendedSurface Q.toExtendedSurface,
      (Quot.mk _ h : MappingClass _ _) = g.mappingClass ∧
      ∀ j t, h.toHomeomorph (Q.param (Q.numbering j) t) = Q.param (Q.numbering (σ j)) t)
    {l l' : Fin n → L} (hl : ∀ j, l' (σ j) = l j) : (Q.labeled l).Hom (Q.labeled l') where
  toExtendedMorphism := g
  exists_preservesLabels := by
    obtain ⟨h, hh, hσ⟩ := hg
    refine ⟨h, hh, fun i => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, Q.numbering k = i := Q.numbering.surjective i
    refine ⟨Q.numbering (σ k), hσ k, ?_⟩
    show (Q.labeled l').label (Q.numbering (σ k)) = (Q.labeled l).label (Q.numbering k)
    simp only [labeled, Function.comp_apply, Equiv.symm_apply_apply, hl]

end StandardSurface

def _root_.ExtendedSurface.framingShift (Y : ExtendedSurface) : Y.MappingClassGroup :=
  ⟨Quot.mk _ (Homeo.refl Y), 1⟩

def _root_.ExtendedSurface.MappingClass.toMappingClassGroup {Y : ExtendedSurface}
    (c : MappingClass Y Y) : Y.MappingClassGroup :=
  ⟨c, 0⟩

end ModularFunctor
