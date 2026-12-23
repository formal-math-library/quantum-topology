/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Glued
import Mathlib.Topology.Subpath

/-!
# Degrees of paths

Degrees of paths of constant and reversed paths, of paths in simply connected subsets, of the
sides of squares, and their pullbacks along maps.

## Main definitions

* `DefectTQFT.SurgeryHQFT.PathDegree.comap`: the degrees pulled back along a map.

## Main results

* `DefectTQFT.SurgeryHQFT.PathDegree.deg_eq_of_starConvex`: paths in a star-shaped subset of the
  plane have one degree.
* `DefectTQFT.SurgeryHQFT.PathDegree.deg_subpath`: a path is the product of its two parts.
-/

open Set
open scoped unitInterval

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.PathDegree

variable {W : Type} [TopologicalSpace W] {G : Type w'} [Group G] (ρ : PathDegree W G)

theorem deg_refl (x : W) : ρ.deg (Path.refl x) = 1 := by
  have h := ρ.deg_congr (p := (Path.refl x).trans (Path.refl x)) (q := Path.refl x)
    ⟨Path.Homotopy.transRefl _⟩
  rw [ρ.deg_trans] at h
  exact left_eq_mul.1 h.symm

theorem deg_symm {x y : W} (p : Path x y) : ρ.deg p.symm = (ρ.deg p)⁻¹ := by
  have h := ρ.deg_congr (p := p.trans p.symm) (q := Path.refl x)
    ⟨(Path.Homotopy.reflTransSymm p).symm⟩
  rw [ρ.deg_trans, ρ.deg_refl] at h
  exact eq_inv_of_mul_eq_one_right h

/-- A constant path has the degree one. -/
theorem deg_eq_one_of_const {x y : W} (p : Path x y) (h : ∀ t, p t = x) : ρ.deg p = 1 :=
  (ρ.deg_eq_of_apply_eq p (Path.refl x) h).trans (ρ.deg_refl x)

/-- A path is the product of its two parts. -/
theorem deg_subpath {x y : W} (p : Path x y) (t₀ t₁ t₂ : I) :
    ρ.deg (p.subpath t₀ t₂) = ρ.deg (p.subpath t₀ t₁) * ρ.deg (p.subpath t₁ t₂) := by
  rw [← ρ.deg_trans]
  exact ρ.deg_congr ⟨(Path.Homotopy.subpathTransSubpath p t₀ t₁ t₂).symm⟩

theorem deg_subpath_zero_one {x y : W} (p : Path x y) : ρ.deg (p.subpath 0 1) = ρ.deg p :=
  ρ.deg_eq_of_apply_eq _ _ fun t => by simp [Path.subpath_zero_one]

/-- The degrees pulled back along a map. -/
def comap {V : Type} [TopologicalSpace V] (f : C(V, W)) : PathDegree V G where
  deg p := ρ.deg (p.map f.continuous)
  deg_congr h := ρ.deg_congr (h.map f)
  deg_trans p q := by rw [Path.map_trans, ρ.deg_trans]

@[simp]
theorem comap_deg {V : Type} [TopologicalSpace V] (f : C(V, W)) {x y : V} (p : Path x y) :
    (ρ.comap f).deg p = ρ.deg (p.map f.continuous) :=
  rfl

/-- **The sides of a square.** -/
theorem deg_square (H : C(I × I, W)) {a b c d : W} (bot : Path a b) (right : Path b d)
    (left : Path a c) (top : Path c d) (hb : ∀ t, bot t = H (t, 0)) (hr : ∀ t, right t = H (1, t))
    (hl : ∀ t, left t = H (0, t)) (ht : ∀ t, top t = H (t, 1)) :
    ρ.deg bot * ρ.deg right = ρ.deg left * ρ.deg top := by
  let b' : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let r' : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let l' : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let t' : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  have key := (ρ.comap H).deg_congr (SimplyConnectedSpace.paths_homotopic (b'.trans r') (l'.trans t'))
  rw [(ρ.comap H).deg_trans, (ρ.comap H).deg_trans] at key
  simp only [comap_deg] at key
  rwa [ρ.deg_eq_of_apply_eq bot (b'.map H.continuous) hb,
    ρ.deg_eq_of_apply_eq right (r'.map H.continuous) hr,
    ρ.deg_eq_of_apply_eq left (l'.map H.continuous) hl,
    ρ.deg_eq_of_apply_eq top (t'.map H.continuous) ht]

/-- Paths of a subspace of the plane that run in a star-shaped part of it with the same ends have
one degree. -/
theorem deg_eq_of_starConvex {P : Set ℂ} (ρ : PathDegree P G) {s : Set ℂ} {z : ℂ}
    (hs : StarConvex ℝ z s) (hsP : s ⊆ P) {x y x' y' : P} (p : Path x y) (q : Path x' y')
    (hx : x = x') (hy : y = y') (hp : ∀ t, (p t : ℂ) ∈ s) (hq : ∀ t, (q t : ℂ) ∈ s) :
    ρ.deg p = ρ.deg q := by
  subst hx hy
  have hne : s.Nonempty := ⟨_, hp 0⟩
  have : ContractibleSpace s := hs.contractibleSpace hne
  let x₀ : s := ⟨x, by simpa using hp 0⟩
  let y₀ : s := ⟨y, by simpa using hp 1⟩
  let p₀ : Path x₀ y₀ := ⟨⟨fun t => ⟨p t, hp t⟩, by fun_prop⟩, Subtype.ext (by simp [x₀]),
    Subtype.ext (by simp [y₀])⟩
  let q₀ : Path x₀ y₀ := ⟨⟨fun t => ⟨q t, hq t⟩, by fun_prop⟩, Subtype.ext (by simp [x₀]),
    Subtype.ext (by simp [y₀])⟩
  let ι : C(s, P) := ⟨Set.inclusion hsP, continuous_inclusion hsP⟩
  have key := (ρ.comap ι).deg_congr (SimplyConnectedSpace.paths_homotopic p₀ q₀)
  rw [comap_deg, comap_deg] at key
  rwa [ρ.deg_eq_of_apply_eq p (p₀.map ι.continuous) fun t => Subtype.ext rfl,
    ρ.deg_eq_of_apply_eq q (q₀.map ι.continuous) fun t => Subtype.ext rfl]

end DefectTQFT.SurgeryHQFT.PathDegree

end
