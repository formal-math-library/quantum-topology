/-
The nodal surfaces of discs and annuli, and the cellular chains of the space that they form.
-/
import Canon.ChainFactorization.SurfaceCells
import Canon.Lemmas.ChainFactorization.OpenPresentation.StripsDiscs
import Canon.Lemmas.Supplements.LineSection
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.ModEq
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Determinant

/-!
# The space of surfaces made of discs and annuli

The points of the space `G(α, β)` are the nodal surfaces that consist of discs and annuli, and those
of one topological type are a cell.  This file gives the cells, the surfaces at their centres as
topological spaces, and the cellular chains of the space with coefficients in the local system
`det^d`.

## Main definitions

* `Supplements.CellularSpace.NodalSurface`: the surface at the centre of a cell.
* `Supplements.CellularSpace.OpenCell`: the cell.
* `Supplements.CellularSpace.Tangent`: the tangent space of the cell at its centre.
* `Supplements.CellularSpace.CellularChains`: cells with a frame and an element of the fibre of
  `det^d`, modulo isomorphisms.
-/

noncomputable section

open ChainFactorization CellItem Module AlgebraicTopology Set
open Complex.UnitDisc
open StatementNotions.OpenModuli (surfaceLine)
open scoped ComplexConjugate

universe u v

namespace Supplements.CellularSpace

variable {L : Type u} {W CI OI OO : Type} {α β : OpenClosedBoundary L}

/-- The Riemann surface of an item: the unit disc, or the annulus of modulus `1`. -/
def piece : CellItem L W CI OI OO → Set ℂ
  | freeDisc _ | disc _ => {z | ‖z‖ ≤ 1}
  | annulus _ _ => {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  | edge _ _ | closedIn _ _ | openIn _ _ | openOut _ _ => ∅

/-- The discs and annuli of a surface. -/
abbrev Pieces (l : CellList α β) : Type := Σ i : Fin l.length, piece (l.get i)

/-- The point `z` is the special point `a`: the `k`-th of `n` slots lies at `exp (2πik/n)`. -/
def IsSlot (l : CellList α β) (a : ℕ) (z : Pieces l) : Prop :=
  ∃ k : Fin (l.get z.1).word.length, ((l.get z.1).word.get k).1 = a ∧
    (z.2 : ℂ) = Circle.exp (2 * Real.pi * k / (l.get z.1).word.length)

/-- The nodal surface of a list: its discs and annuli, glued at the nodes.  The point `1` of an
annulus faces the marked point of the closed boundary.  If that point lies on a free boundary, the
list has a disc with one slot there, which changes neither the cohomology nor the cell. -/
abbrev NodalSurface (l : CellList α β) : Type :=
  Quot fun y z : Pieces l => ∃ a b, edge a b ∈ l ∧ IsSlot l a y ∧ IsSlot l b z

/-- The outgoing open marked points. -/
def outgoing (l : CellList α β) : Set (NodalSurface l) :=
  {x | ∃ o a z, openOut o a ∈ l ∧ IsSlot l a z ∧ Quot.mk _ z = x}

/-- The automorphisms of a disc, and of an annulus with a closed boundary, which has turns only. -/
def automorphisms : CellItem L W CI OI OO → Set (ℂ → ℂ)
  | annulus _ _ => {f | ∃ c : Circle, ∀ z, f z = c * z}
  | freeDisc _ | disc _ | edge _ _ | closedIn _ _ | openIn _ _ | openOut _ _ =>
    {f | ∃ (c : Circle) (a : 𝔻), ∀ z, f z = c * ((z - a) / (1 - conj (a : ℂ) * z))}

/-- The positions of the special points of a disc or annulus: counterclockwise on the unit circle,
modulo automorphisms.  The marked point of the closed boundary of an annulus faces the first one. -/
abbrev Positions (x : CellItem L W CI OI OO) : Type :=
  Quot fun z w : {z : Fin x.word.length → Circle // ∃ θ : Fin x.word.length → ℝ, StrictMono θ ∧
      (∀ i j, θ i < θ j + 2 * Real.pi) ∧ ∀ k, z k = Circle.exp (θ k)} =>
    ∃ f ∈ automorphisms x, ∀ k, (w.1 k : ℂ) = f (z.1 k)

/-- The open cell of a surface in `G(α, β)`: its special points move along the boundaries of its
discs and annuli. -/
abbrev OpenCell (l : CellList α β) : Type := ∀ i : Fin l.length, Positions (l.get i)

/-- The velocities of `n` evenly spaced points in the infinitesimal automorphisms of the disc, whose
angular velocities are `a + b cos θ + c sin θ`. -/
def discMotions (n : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {fun _ => 1, fun k : Fin n => Real.cos (2 * Real.pi * k / n),
    fun k : Fin n => Real.sin (2 * Real.pi * k / n)}

/-- The velocities of special points that come from automorphisms of a disc or annulus. -/
def motions : CellItem L W CI OI OO → Submodule ℝ (ℕ → ℝ)
  | disc w => (discMotions w.length).comap (LinearMap.funLeft ℝ ℝ fun k => (w.get k).1)
  | annulus _ w =>
    (Submodule.span ℝ {fun _ => 1}).comap (LinearMap.funLeft ℝ ℝ fun k => (w.get k).1)
  | freeDisc _ | edge _ _ | closedIn _ _ | openIn _ _ | openOut _ _ => ⊤

/-- The tangent space of the cell of a surface, at the point where the special points are evenly
spaced: the velocities of the special points modulo automorphisms of the discs and annuli. -/
abbrev Tangent (l : CellList α β) : Type := (ℕ → ℝ) ⧸ ⨅ x ∈ l, motions x

/-- The items agree up to the first slot of a disc and the direction of an edge. -/
inductive Same : CellItem L W CI OI OO → CellItem L W CI OI OO → Prop
  | refl (x) : Same x x
  | turn {w w'} (h : w ~r w') : Same (disc w) (disc w')
  | flip (a b) : Same (edge a b) (edge b a)

/-- The homeomorphism `f` is an isomorphism of nodal surfaces: it turns the discs and annuli of `l`
onto those of `l'`, and takes the special point `a` to `σ a`. -/
def IsIso (l l' : CellList α β) (σ : Equiv.Perm ℕ) (f : NodalSurface l ≃ₜ NodalSurface l') : Prop :=
  ∃ (e : Fin l.length ≃ Fin l'.length) (ζ : Fin l.length → Circle),
    (∀ i, Same ((l.get i).mapSlots σ) (l'.get (e i))) ∧
    ∀ i (z : piece (l.get i)), ∃ z' : piece (l'.get (e i)), (z' : ℂ) = ζ i * z ∧
      f (Quot.mk _ ⟨i, z⟩) = Quot.mk _ ⟨e i, z'⟩ ∧
        ∀ a, IsSlot l a ⟨i, z⟩ → IsSlot l' (σ a) ⟨e i, z'⟩

/-- The degree of the determinant line of a surface: its Euler characteristic less the number of
outgoing open boundaries. -/
def detDegree (l : CellList α β) : ℤ :=
  finrank ℤ (relativeCohomology ℤ (NodalSurface l) ℤ ∅ 0) -
    finrank ℤ (relativeCohomology ℤ (NodalSurface l) ℤ ∅ 1) - β.numOpen

/-- A framed cell of `G(α, β)`: a surface with a basis of the tangent space of its cell. Its degree
is the dimension of the cell plus that of the line `det^d`. -/
structure FramedCell (d : ℤ) (α β : OpenClosedBoundary L) (m : ℤ) where
  /-- The surface. -/
  surface : CellList α β
  isSurface : surface.IsSurface
  /-- The dimension of the cell. -/
  dim : ℕ
  /-- The frame. -/
  frame : Basis (Fin dim) ℝ (Tangent surface)
  degree_eq : dim + d * detDegree surface = m

/-- The fibre of `det^d` at a surface: the power `d` of the determinant line of its cohomology and
of its outgoing open boundaries. -/
def Fibre (K : Type v) [CommRing K] (d : ℤ) (l : CellList α β) : Type v :=
  surfaceLine K d (outgoing l)

local instance fibreAddCommGroup (K : Type v) [CommRing K] (d : ℤ) (l : CellList α β) :
    AddCommGroup (Fibre K d l) :=
  inferInstanceAs (AddCommGroup (surfaceLine K d (outgoing l)))

local instance fibreModule (K : Type v) [CommRing K] (d : ℤ) (l : CellList α β) :
    Module K (Fibre K d l) :=
  inferInstanceAs (Module K (surfaceLine K d (outgoing l)))

/-- The pullback of elements of the fibres along a homeomorphism. -/
def Fibre.pull (K : Type v) [CommRing K] (d : ℤ) {l l' : CellList α β}
    (f : NodalSurface l ≃ₜ NodalSurface l') (h : f '' outgoing l = outgoing l') :
    Fibre K d l' →ₗ[K] Fibre K d l :=
  surfaceLine.pull (f : C(NodalSurface l, NodalSurface l')) _
    (Supplements.isLineIso_homeomorph f h)

open Classical in
/-- The element `s` of the fibre of `det^d` at a framed cell, as a chain. -/
def framedChain (K : Type v) [CommRing K] {d m : ℤ} (X : FramedCell d α β m) :
    Fibre K d X.surface →ₗ[K] DirectSum (FramedCell d α β m) fun X => Fibre K d X.surface :=
  DirectSum.lof K _ (fun X : FramedCell d α β m => Fibre K d X.surface) X

/-- The relations between framed cells: an isomorphism of surfaces, which renames the special points
by `σ`, carries a chain of `X` to one of `Y`, up to the sign of its determinant on the tangent
spaces. -/
def isomorphisms (K : Type v) [CommRing K] (d : ℤ) (α β : OpenClosedBoundary L) (m : ℤ) :
    Submodule K (DirectSum (FramedCell d α β m) fun X => Fibre K d X.surface) :=
  Submodule.span K {x | ∃ (X Y : FramedCell d α β m) (hk : Y.dim = X.dim) (σ : Equiv.Perm ℕ)
    (f : NodalSurface X.surface ≃ₜ NodalSurface Y.surface)
    (h : f '' outgoing X.surface = outgoing Y.surface) (v : Fin Y.dim → ℕ → ℝ)
    (s : Fibre K d Y.surface),
    IsIso X.surface Y.surface σ f ∧
    (∀ j, Submodule.Quotient.mk (v j) = X.frame (j.cast hk)) ∧
    x = framedChain K Y s -
      ((SignType.sign (Y.frame.det fun j => Submodule.Quotient.mk (v j ∘ σ.symm)) : ℤ) : K) •
        framedChain K X (Fibre.pull K d f h s)}

/-- The cellular chains of degree `m` of `G(α, β)` with coefficients in `det^d`: combinations of
framed cells with coefficients in the fibres of `det^d`, modulo isomorphisms.  The automorphisms of
the surface of an orbi-cell act on its frames and its fibre. -/
abbrev CellularChains (K : Type v) [CommRing K] (d : ℤ) (α β : OpenClosedBoundary L) (m : ℤ) :
    Type (max u v) :=
  (DirectSum (FramedCell d α β m) fun X => Fibre K d X.surface) ⧸ isomorphisms K d α β m

/-- Two of the places `exp (2πik/n)` agree if their numbers do modulo `n`. -/
theorem exp_eq_exp {j k n : ℕ} (hn : n ≠ 0) :
    Circle.exp (2 * Real.pi * j / n) = Circle.exp (2 * Real.pi * k / n) ↔ j ≡ k [MOD n] := by
  simp [Circle.exp_inj, mul_div_assoc, Real.pi_ne_zero, hn]

/-- Items that agree are turned onto each other. -/
theorem exists_turn {l l' : CellList α β} {σ : Equiv.Perm ℕ} {i : Fin l.length}
    {j : Fin l'.length} (h : Same ((l.get i).mapSlots σ) (l'.get j)) :
    ∃ (ζ : Circle) (g : piece (l.get i) ≃ₜ piece (l'.get j)), ∀ z, (g z : ℂ) = ζ * z ∧
      ∀ a, IsSlot l' (σ a) ⟨j, g z⟩ ↔ IsSlot l a ⟨i, z⟩ := by
  simp only [IsSlot]
  generalize l.get i = x at *
  generalize l'.get j = y at *
  obtain ⟨hp, hw⟩ : piece x = piece y ∧ x.word.map (Prod.map σ id) ~r y.word := by
    cases x <;> rcases h with _ | h | _ <;> first | exact ⟨rfl, .refl _⟩ | exact ⟨rfl, h⟩
  suffices H : ∃ ζ : Circle, ∀ (z : ℂ) a, (∃ k : Fin y.word.length, (y.word.get k).1 = σ a ∧
      ζ * z = Circle.exp (2 * Real.pi * k / y.word.length)) ↔ ∃ k : Fin x.word.length,
        (x.word.get k).1 = a ∧ z = Circle.exp (2 * Real.pi * k / x.word.length) by
    obtain ⟨ζ, hζ⟩ := H
    refine ⟨ζ, Homeomorph.subtype (Homeomorph.smul ζ) fun z => ?_, fun z => ⟨rfl, hζ z⟩⟩
    rw [← hp]
    cases x <;> simp [piece, Circle.smul_def, Circle.norm_coe]
  generalize x.word = w at *
  generalize y.word = w' at *
  obtain ⟨r, rfl⟩ := hw
  refine ⟨(Circle.exp (2 * Real.pi * r / w.length))⁻¹, fun z a => ?_⟩
  rcases eq_or_ne w [] with rfl | hn
  · exact ⟨fun ⟨k, _⟩ => (k.cast (by simp) : Fin 0).elim0, fun ⟨k, _⟩ => k.elim0⟩
  have : NeZero w.length := ⟨by simpa⟩
  refine ((finCongr (by simp)).trans (Equiv.addRight (Fin.ofNat _ r))).exists_congr fun k =>
    and_congr (by simp [List.getElem_rotate, Fin.val_add]) ?_
  have h := (exp_eq_exp (NeZero.ne _)).2 (Nat.mod_modEq (k + r) w.length)
  simp only [Fin.val_add, Equiv.trans_apply, finCongr_apply, Equiv.coe_addRight, Fin.val_cast,
    Fin.val_ofNat, Nat.add_mod_mod, h, List.length_rotate, List.length_map, Circle.coe_inv,
    Nat.cast_add, mul_add, add_div, Circle.exp_add, Circle.coe_mul]
  rw [inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _), mul_comm]

/-- Lists that agree up to the order of the items, the names of the special points, the first slots
of discs and the directions of edges give isomorphic surfaces. -/
theorem exists_homeomorph {l l' : CellList α β} {σ : Equiv.Perm ℕ}
    (e : Fin l.length ≃ Fin l'.length) (h : ∀ i, Same ((l.get i).mapSlots σ) (l'.get (e i))) :
    ∃ (f : NodalSurface l ≃ₜ NodalSurface l') (ζ : Fin l.length → Circle),
      ∀ i (z : piece (l.get i)), ∃ z' : piece (l'.get (e i)), (z' : ℂ) = ζ i * z ∧
        f (Quot.mk _ ⟨i, z⟩) = Quot.mk _ ⟨e i, z'⟩ ∧
          ∀ a, IsSlot l a ⟨i, z⟩ → IsSlot l' (σ a) ⟨e i, z'⟩ := by
  choose ζ g hg using fun i => exists_turn (h i)
  let F : Pieces l ≃ₜ Pieces l' :=
    (IsHomeomorph.sigmaMap e.bijective fun i => (g i).isHomeomorph).homeomorph
  have hF (a z) : IsSlot l' (σ a) (F z) ↔ IsSlot l a z := (hg z.1 z.2).2 a
  have hE (a b) : edge a b ∈ l ∨ edge b a ∈ l ↔
      edge (σ a) (σ b) ∈ l' ∨ edge (σ b) (σ a) ∈ l' := by
    simp only [List.mem_iff_get, ← exists_or]
    refine e.exists_congr fun i => ?_
    have := h i
    generalize l.get i = x at *
    generalize l'.get (e i) = y at *
    cases x <;> rcases this with _ | _ | _ <;> simp [mapSlots, or_comm, and_comm]
  refine ⟨⟨⟨Quot.lift (fun y => Quot.mk _ (F y)) ?_, Quot.lift (fun y => Quot.mk _ (F.symm y)) ?_,
    ?_, ?_⟩, ?_, ?_⟩, ζ, fun i z => ⟨g i z, (hg i z).1, rfl, fun a => ((hg i z).2 a).2⟩⟩
  · rintro y z ⟨a, b, hab, ha, hb⟩
    rcases (hE a b).1 (.inl hab) with h | h
    · exact Quot.sound ⟨_, _, h, (hF _ _).2 ha, (hF _ _).2 hb⟩
    · exact (Quot.sound ⟨_, _, h, (hF _ _).2 hb, (hF _ _).2 ha⟩).symm
  · rintro y z ⟨a, b, hab, ha, hb⟩
    obtain ⟨y, rfl⟩ := F.surjective y
    obtain ⟨z, rfl⟩ := F.surjective z
    obtain ⟨a, rfl⟩ := σ.surjective a
    obtain ⟨b, rfl⟩ := σ.surjective b
    rw [hF] at ha hb
    simp only [F.symm_apply_apply]
    rcases (hE a b).2 (.inl hab) with h | h
    · exact Quot.sound ⟨_, _, h, ha, hb⟩
    · exact (Quot.sound ⟨_, _, h, hb, ha⟩).symm
  · rintro ⟨z⟩
    exact congrArg _ (F.symm_apply_apply z)
  · rintro ⟨z⟩
    exact congrArg _ (F.apply_symm_apply z)
  · exact continuous_quot_lift _ (continuous_quot_mk.comp F.continuous)
  · exact continuous_quot_lift _ (continuous_quot_mk.comp F.symm.continuous)

/-- A point is at most one special point. -/
theorem IsSlot.eq {l : CellList α β} {a b : ℕ} {z : Pieces l} (ha : IsSlot l a z)
    (hb : IsSlot l b z) : a = b := by
  obtain ⟨j, rfl, hj⟩ := ha
  obtain ⟨k, rfl, hk⟩ := hb
  have h := (exp_eq_exp j.pos.ne').1 (Circle.ext (hj.symm.trans hk))
  rw [Fin.ext (h.eq_of_lt_of_lt j.2 k.2)]

/-- A slot of a surface is the name of one special point. -/
theorem IsSlot.unique {l : CellList α β} (hl : l.IsNodal) {a : ℕ} {y z : Pieces l}
    (hy : IsSlot l a y) (hz : IsSlot l a z) : y = z := by
  have hn := hl.nodup_slots
  rw [CellList.slots_eq_flatten, List.nodup_flatten, List.pairwise_map, List.pairwise_iff_get] at hn
  obtain ⟨i, y⟩ := y
  obtain ⟨j, z⟩ := z
  obtain ⟨m, hm, hy⟩ := hy
  obtain ⟨k, hk, hz⟩ := hz
  have hi : a ∈ (l.get i).word.map Prod.fst := List.mem_map.2 ⟨_, List.get_mem _ m, hm⟩
  have hj : a ∈ (l.get j).word.map Prod.fst := List.mem_map.2 ⟨_, List.get_mem _ k, hk⟩
  obtain h | rfl | h := lt_trichotomy i j
  · exact (hn.2 _ _ h hi hj).elim
  · have h := hn.1 _ (List.mem_map.2 ⟨_, List.get_mem l i, rfl⟩)
    obtain rfl : m = k := (List.nodup_iff_injective_get.1 h.of_map)
      (List.inj_on_of_nodup_map h (List.get_mem _ m) (List.get_mem _ k) (hm.trans hk.symm))
    exact congrArg _ (Subtype.ext (hy.trans hz.symm))
  · exact (hn.2 _ _ h hj hi).elim

/-- The slots are the names of the special points. -/
theorem mem_slots_iff {l : CellList α β} {a : ℕ} : a ∈ l.slots ↔ ∃ z, IsSlot l a z := by
  simp only [CellList.slots, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨p, ⟨x, hx, hp⟩, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hp
    refine ⟨⟨i, Circle.exp (2 * Real.pi * k / (l.get i).word.length), ?_⟩, k, rfl, rfl⟩
    generalize l.get i = x at *
    cases x <;> first | exact k.elim0 | simp [piece, Circle.norm_coe, -Circle.coe_exp]
    norm_num
  · rintro ⟨z, k, hk, -⟩
    exact ⟨_, ⟨_, List.get_mem _ z.1, List.get_mem _ k⟩, hk⟩

/-- There are as many outgoing open marked points as outgoing open boundaries. -/
theorem ncard_outgoing {l : CellList α β} (hl : l.IsNodal) : (outgoing l).ncard = β.numOpen := by
  choose s hs using fun o => hl.exists_hasEnd (.inr o)
  choose z hz using fun o => mem_slots_iff.1 ((hs o).mem_slots hl)
  have h : outgoing l = range fun o => Quot.mk _ (z o) := by
    ext x
    constructor
    · rintro ⟨o, a, y, ho, hy, rfl⟩
      obtain rfl := hl.hasEnd_unique (hs o) ho
      exact ⟨o, congrArg _ ((hz o).unique hl hy)⟩
    · rintro ⟨o, rfl⟩
      exact ⟨o, s o, z o, hs o, hz o, rfl⟩
  rw [h, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_fin]
  intro o o' h
  have key (y y') (h : ∃ a b, edge a b ∈ l ∧ IsSlot l a y ∧ IsSlot l b y') :
      (y = z o) = (y' = z o) := by
    obtain ⟨a, b, hab, ha, hb⟩ := h
    have hne (h : s o ∈ [a, b]) : False := by
      cases hl.eq_of_mem_ends hab (hs o) h (List.mem_singleton_self _)
    refine propext ⟨?_, ?_⟩ <;> rintro rfl
    · exact (hne (by simp [ha.eq (hz o)])).elim
    · exact (hne (by simp [hb.eq (hz o)])).elim
  have h : z o' = z o := (congrArg (Quot.lift (· = z o) key) h).mp rfl
  have h : s o' = s o := (hz o').eq (h ▸ hz o)
  exact Sum.inr_injective ((hs o).eq (h ▸ hs o') hl)

/-- An isomorphism takes outgoing open marked points to such points. -/
theorem image_outgoing {l l' : CellList α β} (hl : l.IsNodal) (hl' : l'.IsNodal)
    {σ : Equiv.Perm ℕ} {f : NodalSurface l ≃ₜ NodalSurface l'} (hf : IsIso l l' σ f) :
    f '' outgoing l = outgoing l' := by
  obtain ⟨e, ζ, he, hf⟩ := hf
  have hσ (o b) (h : openOut o b ∈ l) : openOut o (σ b) ∈ l' := by
    obtain ⟨i, hi⟩ := List.get_of_mem h
    have h := he i
    rw [hi] at h
    generalize hx : l'.get (e i) = x at h
    cases h
    exact List.mem_iff_get.2 ⟨_, hx⟩
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨o, a, z, ho, hz, rfl⟩, rfl⟩
    obtain ⟨z', -, h, hz'⟩ := hf z.1 z.2
    exact ⟨o, σ a, _, hσ _ _ ho, hz' a hz, h.symm⟩
  · rintro _ ⟨o, a, y, ho, hy, rfl⟩
    obtain ⟨b, hb⟩ := hl.exists_hasEnd (.inr o)
    obtain ⟨z, hz⟩ := mem_slots_iff.1 (hb.mem_slots hl)
    obtain ⟨z', -, h, hz'⟩ := hf z.1 z.2
    obtain rfl := hl'.hasEnd_unique (e := .inr o) ho (hσ o b hb)
    exact ⟨_, ⟨o, b, z, hb, hz, rfl⟩, h.trans (congrArg _ ((hz' b hz).unique hl' hy))⟩

/-- The points of a nodal surface are closed. -/
theorem t1Space {l : CellList α β} (hl : l.IsNodal) : T1Space (NodalSurface l) where
  t1 x := by
    obtain ⟨y, rfl⟩ := Quot.exists_rep x
    let S : Set (Pieces l) := insert y (⋃ a ∈ {a | a ∈ l.slots}, {z | IsSlot l a z})
    have hS : S.Finite := .insert _ ((List.finite_toSet _).biUnion fun a _ =>
      Subsingleton.finite fun y hy z hz => hy.unique hl hz)
    have h (y z) (h : ∃ a b, edge a b ∈ l ∧ IsSlot l a y ∧ IsSlot l b z) : (y ∈ S) = (z ∈ S) := by
      obtain ⟨a, b, -, ha, hb⟩ := h
      have (c z) (h : IsSlot l c z) : z ∈ S := .inr (mem_biUnion (mem_slots_iff.2 ⟨z, h⟩) h)
      simp [this _ _ ha, this _ _ hb]
    rw [← isQuotientMap_quot_mk.isClosed_preimage]
    exact (hS.subset fun z hz => (congrArg (Quot.lift (· ∈ S) h) hz).mpr (mem_insert y _)).isClosed

end Supplements.CellularSpace
