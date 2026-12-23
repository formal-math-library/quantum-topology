import Canon.Bridge.Proofs.CGP.Exists.Upright
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.EvalLaws.DiagramFamily
import Canon.RibbonGraph.Monoidal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Loose diagrams and their straightening

A loose diagram is the data of a closed ribbon diagram without the conditions that its coupons
point upwards and that it lies in the cube. A family of loose diagrams whose first and last
members are diagrams is straightened to smooth families of diagrams that join these two: one move
of space sets the coupons upright at all times and a change of the three coordinates brings
everything into the cube.

## Main definitions

* `RibbonGraphB.Shape.IsLoose`, `RibbonGraphB.Exists.LooseFamily`.

## Main results

* `RibbonGraphB.Exists.LooseFamily.isDeformableTo`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The conditions on the data of a closed ribbon diagram other than those on the place and the
slope in the cube. -/
structure Shape.IsLoose (S : Shape C) : Prop where
  closed : ∀ b, ¬ S.graph.IsFree b
  strand_contDiff : ∀ r, ContDiff ℝ ∞ (S.strand r)
  framing_contDiff : ∀ r, ContDiff ℝ ∞ (S.framing r)
  plaque_contDiff : ∀ c, ContDiff ℝ ∞ (S.plaque c)
  framing_independent : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![deriv (S.strand r) s, S.framing r s]
  plaque_immersion : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (S.plaque c) q)
  annular_periodic : ∀ r, S.graph.annular r = true →
    Periodic (S.strand r) 1 ∧ Periodic (S.framing r) 1
  strand_injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    S.strand r s = S.strand r' s' → r = r' ∧ (s = s' ∨ S.graph.annular r = true ∧ |s - s'| = 1)
  plaque_injective : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    S.plaque c q = S.plaque c' q' → c = c' ∧ q = q'
  strand_plaque : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
    S.strand r s = S.plaque c q → ∃ e top, (r, e) ∈ S.graph.legs c top ∧ s = level e ∧
      q.2 = level top
  legs_attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun b x => IsLegAt (S.strand b.1) (S.framing b.1) (S.plaque c) b.2 top x)
      (S.graph.legs c top) xs

/-- The data moved by a map of space. -/
abbrev Shape.move (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Shape C) : Shape C :=
  Shape.mk S.graph S.colouring (fun r s => Θ (S.strand r s))
    (fun r s => fderiv ℝ Θ (S.strand r s) (S.framing r s)) (fun c q => Θ (S.plaque c q))

/-- A diagram between no points is loose. -/
theorem Diagram.isLoose_shape (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    D.shape.IsLoose where
  closed b hb := by
    obtain ⟨top, a, ha, -⟩ := D.free_end b hb
    cases top <;> simp [Boundary.empty] at ha
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective r r' s hs s' hs' h := D.strand_injective r r' s s' hs hs' h
  plaque_injective c c' q hq q' hq' h := D.plaque_injective c c' q q' hq hq' h
  strand_plaque r c s hs q hq h := D.strand_plaque r c s q hs hq h
  legs_attached := D.legs_attached

/-- The moved data of a loose diagram are loose. -/
theorem Shape.IsLoose.move {S : Shape C} (h : S.IsLoose) {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hinj : Function.Injective Θ)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
      (fderiv ℝ Θ x (0, 0, 1))) :
    (S.move Θ).IsLoose where
  closed := h.closed
  strand_contDiff r := hΘ.comp (h.strand_contDiff r)
  framing_contDiff r := contDiff_fderiv_comp_apply hΘ (h.strand_contDiff r) (h.framing_contDiff r)
  plaque_contDiff c := hΘ.comp (h.plaque_contDiff c)
  framing_independent r s hs := by
    show LinearIndependent ℝ ![deriv (fun s => Θ (S.strand r s)) s,
      fderiv ℝ Θ (S.strand r s) (S.framing r s)]
    rw [deriv_comp_space (hΘ.differentiable (by simp) _)
      ((h.strand_contDiff r).differentiable (by simp) _)]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact LinearIndependent.pair_iff.1 (h.framing_independent r s hs) a b
      (injective_of_det3_pos _ (hdet _) (hab.trans (map_zero _).symm))
  plaque_immersion c q hq := by
    show Function.Injective (fderiv ℝ (fun q => Θ (S.plaque c q)) q)
    intro v w hvw
    rw [fderiv_comp_space (hΘ.differentiable (by simp) _)
      ((h.plaque_contDiff c).differentiable (by simp) _),
      fderiv_comp_space (hΘ.differentiable (by simp) _)
      ((h.plaque_contDiff c).differentiable (by simp) _)] at hvw
    exact h.plaque_immersion c q hq (injective_of_det3_pos _ (hdet _) hvw)
  annular_periodic r hr :=
    ⟨fun s => congrArg Θ ((h.annular_periodic r hr).1 s), fun s => by
      show fderiv ℝ Θ (S.strand r (s + 1)) (S.framing r (s + 1)) = _
      rw [(h.annular_periodic r hr).1 s, (h.annular_periodic r hr).2 s]⟩
  strand_injective r r' s hs s' hs' e := h.strand_injective r r' s hs s' hs' (hinj e)
  plaque_injective c c' q hq q' hq' e := h.plaque_injective c c' q hq q' hq' (hinj e)
  strand_plaque r c s hs q hq e := h.strand_plaque r c s hs q hq (hinj e)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := h.legs_attached c top
    refine ⟨xs, h1, h2, h3.imp fun b x hbx => hbx.mapSpace (hΘ.differentiable (by simp))
      (hdet _) ((h.strand_contDiff b.1).differentiable (by simp))
      ((h.plaque_contDiff c).differentiable (by simp))⟩

/-- A loose diagram that points upwards and lies in the cube is a diagram. -/
def Shape.IsLoose.toDiagram {S : Shape C} (h : S.IsLoose)
    (hup : ∀ c, Exists.IsUpright (S.plaque c))
    (hs : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s ∈ openCube)
    (hp : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∈ openCube) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := S.graph
  colouring := S.colouring
  strand := S.strand
  framing := S.framing
  plaque := S.plaque
  boundary_covered top a ha := by cases top <;> simp [Boundary.empty] at ha
  plaque_upward := hup
  strand_contDiff := h.strand_contDiff
  framing_contDiff := h.framing_contDiff
  plaque_contDiff := h.plaque_contDiff
  framing_independent := h.framing_independent
  plaque_immersion := h.plaque_immersion
  annular_periodic := h.annular_periodic
  strand_injective r r' s s' hs' hs'' e := h.strand_injective r r' s hs' s' hs'' e
  plaque_injective c c' q q' hq hq' e := h.plaque_injective c c' q hq q' hq' e
  strand_plaque r c s q hs' hq e := h.strand_plaque r c s hs' q hq e
  legs_attached := h.legs_attached
  strand_mem_openCube r s hs' _ := hs r s hs'
  plaque_mem_openCube := hp
  free_end b hb := absurd hb (h.closed b)

namespace Exists

/-- A smooth family of loose diagrams. -/
structure LooseFamily (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    where
  /-- The ribbon graph. -/
  graph : RibbonGraphB
  /-- Its colouring. -/
  colouring : graph.Colouring C
  /-- The core curves, as maps of the time and the parameter. -/
  strand : Fin graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The framings. -/
  framing : Fin graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The squares. -/
  plaque : Fin graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  strand_contDiff : ∀ r, ContDiff ℝ ∞ (strand r)
  framing_contDiff : ∀ r, ContDiff ℝ ∞ (framing r)
  plaque_contDiff : ∀ c, ContDiff ℝ ∞ (plaque c)
  isLoose : ∀ t ∈ Icc (0 : ℝ) 1, (Shape.IsLoose
    ⟨graph, colouring, fun r s => strand r (t, s), fun r s => framing r (t, s),
      fun c q => plaque c (t, q)⟩)

namespace LooseFamily

variable (F : LooseFamily C)

/-- The data of a family at a time. -/
def shapeAt (t : ℝ) : Shape C :=
  ⟨F.graph, F.colouring, fun r s => F.strand r (t, s), fun r s => F.framing r (t, s),
    fun c q => F.plaque c (t, q)⟩

end LooseFamily

/-- The map of the line onto the unit interval, moved to from the identity as `l` runs over
`[0, 1]`. -/
def squashCoord (l x : ℝ) : ℝ :=
  (1 - l) * x + l * (1 / 2 + Real.arctan x / Real.pi)

/-- Space squashed coordinatewise. -/
def squashSpace (l : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (squashCoord l x.1, squashCoord l x.2.1, squashCoord l x.2.2)

theorem contDiff_squashSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : X → ℝ}
    {f : X → ℝ × ℝ × ℝ} (hl : ContDiff ℝ ∞ l) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p => squashSpace (l p) (f p) := by
  have h : ∀ {g : X → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun p => squashCoord (l p) (g p) :=
    fun {g} hg => ((contDiff_const.sub hl).mul hg).add
      (hl.mul (contDiff_const.add ((Real.contDiff_arctan.comp hg).div_const _)))
  exact (h hf.fst).prodMk ((h hf.snd.fst).prodMk (h hf.snd.snd))

theorem contDiff_squash (l : ℝ) : ContDiff ℝ ∞ (squashSpace l) :=
  contDiff_squashSpace (f := fun x => x) (contDiff_const (c := l)) contDiff_id

theorem hasDerivAt_squashCoord {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ∃ d > (0 : ℝ), HasDerivAt (squashCoord l) d x := by
  refine ⟨(1 - l) * 1 + l * ((1 / (1 + x ^ 2)) / Real.pi), ?_, ?_⟩
  · have h1 : 0 < 1 / (1 + x ^ 2) / Real.pi := by positivity
    rcases eq_or_lt_of_le hl.1 with rfl | h
    · norm_num
    · nlinarith [hl.2, mul_pos h h1]
  · exact ((hasDerivAt_id x).const_mul (1 - l)).add
      ((((Real.hasDerivAt_arctan x).div_const Real.pi).const_add (1 / 2)).const_mul l)

theorem strictMono_squashCoord {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : StrictMono (squashCoord l) :=
  strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h⟩ := hasDerivAt_squashCoord hl x
    rwa [h.deriv]

/-- The squashed space keeps its orientation and the vertical direction. -/
theorem fderiv_squashSpace {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (x : ℝ × ℝ × ℝ) :
    (0 < det3 (fderiv ℝ (squashSpace l) x (1, 0, 0)) (fderiv ℝ (squashSpace l) x (0, 1, 0))
      (fderiv ℝ (squashSpace l) x (0, 0, 1))) ∧
      ∀ v : ℝ × ℝ × ℝ, 0 < v.2.2 → 0 < (fderiv ℝ (squashSpace l) x v).2.2 := by
  obtain ⟨a, ha, hA⟩ := hasDerivAt_squashCoord hl x.1
  obtain ⟨b, hb, hB⟩ := hasDerivAt_squashCoord hl x.2.1
  obtain ⟨c, hc, hC⟩ := hasDerivAt_squashCoord hl x.2.2
  have h1 := hA.comp_hasFDerivAt x (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have h2 := hB.comp_hasFDerivAt x ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h3 := hC.comp_hasFDerivAt x ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [show fderiv ℝ (squashSpace l) x = _ from (h1.prodMk (h2.prodMk h3)).fderiv]
  refine ⟨?_, fun v hv => ?_⟩
  · simpa [det3] using mul_pos ha (mul_pos hb hc)
  · simpa using mul_pos hc hv

theorem squashSpace_mem_openCube {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {x : ℝ × ℝ × ℝ}
    (h : x ∈ openCube ∨ l = 1) : squashSpace l x ∈ openCube := by
  have key : ∀ y : ℝ, (y ∈ Ioo (0 : ℝ) 1 ∨ l = 1) → squashCoord l y ∈ Ioo (0 : ℝ) 1 := by
    intro y hy
    have hq : 1 / 2 + Real.arctan y / Real.pi ∈ Ioo (0 : ℝ) 1 := by
      have hlo : -(1 / 2) < Real.arctan y / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]
        linarith [Real.neg_pi_div_two_lt_arctan y]
      have hhi : Real.arctan y / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ Real.pi_pos]
        linarith [Real.arctan_lt_pi_div_two y]
      constructor <;> linarith
    rcases hy with hy | rfl
    · exact convex_Ioo (0 : ℝ) 1 hy hq (by linarith [hl.2]) hl.1 (by ring)
    · simpa [squashCoord] using hq
  rcases h with h | h
  · exact ⟨⟨key _ (.inl h.1.1), key _ (.inl h.1.2)⟩, key _ (.inl h.2)⟩
  · exact ⟨⟨key _ (.inr h), key _ (.inr h)⟩, key _ (.inr h)⟩

/-- The derivative of a slice of a map of the time and space. -/
theorem fderiv_space_slice {Θ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : ContDiff ℝ ∞ Θ) (t : ℝ)
    (x v : ℝ × ℝ × ℝ) : fderiv ℝ (fun x => Θ (t, x)) x v = fderiv ℝ Θ (t, x) (0, v) := by
  have h := ((hΘ.differentiable (by simp) (t, x)).hasFDerivAt).comp x
    (hasFDerivAt_prodMk_right t x)
  rw [show fderiv ℝ (fun x => Θ (t, x)) x = _ from h.fderiv]
  rfl

namespace LooseFamily

variable (F : LooseFamily C) {Θ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The family that stays at one of the times of a family. -/
def freeze (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : LooseFamily C where
  graph := F.graph
  colouring := F.colouring
  strand r p := F.strand r (t, p.2)
  framing r p := F.framing r (t, p.2)
  plaque c p := F.plaque c (t, p.2)
  strand_contDiff r := (F.strand_contDiff r).comp (contDiff_const.prodMk contDiff_snd)
  framing_contDiff r := (F.framing_contDiff r).comp (contDiff_const.prodMk contDiff_snd)
  plaque_contDiff c := (F.plaque_contDiff c).comp (contDiff_const.prodMk contDiff_snd)
  isLoose _ _ := F.isLoose t ht

/-- A loose family moved by a family of maps of space into a family of diagrams. -/
theorem exists_family_move (hΘ : ContDiff ℝ ∞ Θ)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun x => Θ (t, x))
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < det3 (fderiv ℝ (fun x => Θ (t, x)) x (1, 0, 0))
      (fderiv ℝ (fun x => Θ (t, x)) x (0, 1, 0)) (fderiv ℝ (fun x => Θ (t, x)) x (0, 0, 1)))
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, IsUpright fun q => Θ (t, F.plaque c (t, q)))
    (hcube : ∀ t ∈ Icc (0 : ℝ) 1, (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, Θ (t, F.strand r (t, s)) ∈ openCube) ∧
      ∀ c, ∀ q ∈ unitSquare, Θ (t, F.plaque c (t, q)) ∈ openCube) :
    ∃ P : Diagram.Family (Boundary.empty : Boundary C) Boundary.empty (Icc (0 : ℝ) 1),
      ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
        (P.diagram t ht).shape = (F.shapeAt t).move fun x => Θ (t, x) := by
  refine ⟨{
    graph := F.graph
    colouring := F.colouring
    strand := fun r p => Θ (p.1, F.strand r p)
    framing := fun r p => fderiv ℝ Θ (p.1, F.strand r p) (0, F.framing r p)
    plaque := fun c p => Θ (p.1, F.plaque c p)
    strand_contDiffOn := fun r =>
      (hΘ.comp (contDiff_fst.prodMk (F.strand_contDiff r))).contDiffOn
    framing_contDiffOn := fun r => (((hΘ.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_fst.prodMk (F.strand_contDiff r))).clm_apply
        (contDiff_const.prodMk (F.framing_contDiff r))).contDiffOn
    plaque_contDiffOn := fun c =>
      (hΘ.comp (contDiff_fst.prodMk (F.plaque_contDiff c))).contDiffOn
    exists_diagram := fun t ht => ⟨((F.isLoose t ht).move
      (hΘ.comp (contDiff_const.prodMk contDiff_id)) (hinj t ht) (hdet t ht)).toDiagram (hup t ht)
        (hcube t ht).1 (hcube t ht).2, ?_⟩ }, fun t ht => ?_⟩
  · refine congrArg (fun f => (⟨F.graph, F.colouring, fun r s => Θ (t, F.strand r (t, s)), f,
      fun c q => Θ (t, F.plaque c (t, q))⟩ : Shape C)) ?_
    funext r s
    exact fderiv_space_slice hΘ t _ _
  · rw [Diagram.Family.shape_diagram]
    refine congrArg (fun f => (⟨F.graph, F.colouring, fun r s => Θ (t, F.strand r (t, s)), f,
      fun c q => Θ (t, F.plaque c (t, q))⟩ : Shape C)) ?_
    funext r s
    exact (fderiv_space_slice hΘ t _ _).symm

/-- Moving by the identity changes nothing. -/
theorem move_id (S : Shape C) {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ∀ x, f x = x) : S.move f = S := by
  obtain rfl : f = id := funext hf
  simp [Shape.move]

/-- **Straightening.** A family of loose diagrams from one diagram to another gives families of
diagrams that join the two. -/
theorem isDeformableTo {D₀ D₁ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h₀ : D₀.shape = F.shapeAt 0) (h₁ : D₁.shape = F.shapeAt 1) :
    D₀.IsDeformableTo D₁ := by
  obtain ⟨G, hG, hup, hend⟩ := exists_uprightMove F.plaque_contDiff
    (fun c t ht => (F.isLoose t ht).plaque_immersion c)
    (fun t ht c c' q hq q' hq' => (F.isLoose t ht).plaque_injective c c' q hq q' hq')
  have hQ : ∀ {l : ℝ}, l ∈ Icc (0 : ℝ) 1 → Function.Injective (squashSpace l) := fun {l} hl x y h => by
    simp only [squashSpace, Prod.mk.injEq] at h
    exact Prod.ext ((strictMono_squashCoord hl).injective h.1)
      (Prod.ext ((strictMono_squashCoord hl).injective h.2.1)
        ((strictMono_squashCoord hl).injective h.2.2))
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the data of a squashed and moved member
  have hΘ : ∀ (l τ σ : ℝ → ℝ), ContDiff ℝ ∞ l → ContDiff ℝ ∞ τ → ContDiff ℝ ∞ σ →
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => squashSpace (l p.1) (G (τ p.1) (σ p.1) p.2) :=
    fun l τ σ hl hτ hσ => contDiff_squashSpace (hl.comp contDiff_fst)
      (hG.contDiff.comp ((hτ.comp contDiff_fst).prodMk ((hσ.comp contDiff_fst).prodMk contDiff_snd)))
  have hd : ∀ {l : ℝ}, l ∈ Icc (0 : ℝ) 1 → ∀ τ σ (x v : ℝ × ℝ × ℝ),
      fderiv ℝ (fun x => squashSpace l (G τ σ x)) x v =
        fderiv ℝ (squashSpace l) (G τ σ x) (fderiv ℝ (G τ σ) x v) := fun {l} _ τ σ x v => by
    rw [fderiv_fun_comp x ((contDiff_squash l).differentiable
      (by simp) _) (hG.differentiableAt τ σ x)]
    rfl
  have hdet : ∀ {l : ℝ}, l ∈ Icc (0 : ℝ) 1 → ∀ τ σ x,
      0 < det3 (fderiv ℝ (fun x => squashSpace l (G τ σ x)) x (1, 0, 0))
        (fderiv ℝ (fun x => squashSpace l (G τ σ x)) x (0, 1, 0))
        (fderiv ℝ (fun x => squashSpace l (G τ σ x)) x (0, 0, 1)) := fun {l} hl τ σ x => by
    rw [hd hl, hd hl, hd hl, det3_map]
    exact mul_pos (fderiv_squashSpace hl _).1 (hG.det3_pos τ σ x)
  have hupr : ∀ {l : ℝ}, l ∈ Icc (0 : ℝ) 1 → ∀ τ σ (f : ℝ × ℝ → ℝ × ℝ × ℝ), Differentiable ℝ f →
      IsUpright (fun q => G τ σ (f q)) → IsUpright fun q => squashSpace l (G τ σ (f q)) :=
    fun {l} hl τ σ f hf h q hq => by
      rw [show fderiv ℝ (fun q => squashSpace l (G τ σ (f q))) q = _ from
        fderiv_fun_comp q ((contDiff_squash l).differentiable
          (by simp) _) ((hG.differentiableAt τ σ _).comp q (hf q))]
      exact (fderiv_squashSpace hl _).2 _ (h q hq)
  have hpd : ∀ c t, Differentiable ℝ fun q => F.plaque c (t, q) := fun c t =>
    ((F.plaque_contDiff c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  -- the straightened family
  obtain ⟨P, hP⟩ := F.exists_family_move (hΘ (fun _ => 1) (fun _ => 1) id contDiff_const
      contDiff_const contDiff_id) (fun t _ => (hQ one).comp (hG.injective 1 t))
    (fun t _ => hdet one 1 t) (fun t ht c => hupr one 1 t _ (hpd c t) (hup c t ht))
    fun t _ => ⟨fun r s _ => squashSpace_mem_openCube one (.inr rfl),
      fun c q _ => squashSpace_mem_openCube one (.inr rfl)⟩
  -- each end is joined to its straightened copy
  have hside : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), (t = 0 ∨ t = 1) →
      ∀ D : Diagram (Boundary.empty : Boundary C) Boundary.empty, D.shape = F.shapeAt t →
        D.IsDeformableTo (P.diagram t ht) := by
    intro t ht h01 D hD
    have hupD : ∀ c, IsUpright fun q => F.plaque c (t, q) :=
      (D.ofShape (F.shapeAt t) hD).plaque_upward
    obtain ⟨P₁, hP₁⟩ := (F.freeze t ht).exists_family_move (hΘ id (fun _ => 0) (fun _ => t) contDiff_id
        contDiff_const contDiff_const) (fun l hl => (hQ hl).comp (hG.injective 0 t))
      (fun l hl => hdet hl 0 t)
      (fun l hl c => hupr hl 0 t _ (hpd c t) (hend c t h01 (hupD c) 0))
      fun l hl => ⟨fun r s hs => squashSpace_mem_openCube hl (.inl (by
          rw [hG.eq_id 0 le_rfl]
          exact (D.ofShape (F.shapeAt t) hD).strand_mem_openCube r s hs fun e he =>
            absurd he ((F.isLoose t ht).closed _))),
        fun c q hq => squashSpace_mem_openCube hl (.inl (by
          rw [hG.eq_id 0 le_rfl]
          exact (D.ofShape (F.shapeAt t) hD).plaque_mem_openCube c q hq))⟩
    obtain ⟨P₂, hP₂⟩ := (F.freeze t ht).exists_family_move (hΘ (fun _ => 1) id (fun _ => t)
        contDiff_const contDiff_id contDiff_const) (fun τ _ => (hQ one).comp (hG.injective τ t))
      (fun τ _ => hdet one τ t)
      (fun τ _ c => hupr one τ t _ (hpd c t) (hend c t h01 (hupD c) τ))
      fun τ _ => ⟨fun r s _ => squashSpace_mem_openCube one (.inr rfl),
        fun c q _ => squashSpace_mem_openCube one (.inr rfl)⟩
    have e₀ : P₁.diagram 0 (left_mem_Icc.2 zero_le_one) = D := by
      refine Diagram.shape_injective ((hP₁ 0 _).trans ((move_id _ fun x => ?_).trans hD.symm))
      simp [squashSpace, squashCoord, hG.eq_id]
    have e₁ : P₂.diagram 0 (left_mem_Icc.2 zero_le_one) = P₁.diagram 1 one :=
      Diagram.shape_injective ((hP₂ 0 _).trans (hP₁ 1 one).symm)
    have e₂ : P₂.diagram 1 one = P.diagram t ht :=
      Diagram.shape_injective ((hP₂ 1 _).trans (hP t ht).symm)
    exact (e₀ ▸ P₁.isDeformableTo).trans (e₂ ▸ e₁ ▸ P₂.isDeformableTo)
  exact ((hside 0 (left_mem_Icc.2 zero_le_one) (.inl rfl) D₀ h₀).trans P.isDeformableTo).trans
    (hside 1 one (.inr rfl) D₁ h₁).symm

end LooseFamily

end Exists

end RibbonGraphB

end
