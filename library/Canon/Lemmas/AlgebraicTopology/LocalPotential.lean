/-
A potential of a singular one-cocycle is found locally.
-/
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Mathlib.Topology.Subpath

/-!
# Potentials of one-cocycles

A function is a potential of a singular `1`-cocycle when it is one near every point, and on a
cone the values of a cocycle are the differences of its values on the generators.

## Main results

* `SingularCochain.map_ofPath_eq_sub_of_cone`: the values on the paths of a cone.
* `SingularCochain.map_ofPath_eq_sub_of_local`: a local potential is a potential.
-/

open CategoryTheory Simplicial Opposite SingularSimplex Set Topology

universe u

namespace SingularCochain

variable {X : Type u} [TopologicalSpace X] {A : Type*} [AddCommGroup A]
  {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A}

/-- **A cocycle on a cone**: if the set `N` is moved continuously from the point `p` to its
inclusion, the value of a cocycle on a path in `N` is the difference of its values on the traces
of the two ends. -/
theorem map_ofPath_eq_sub_of_cone (hφ : φ ∈ oneCocycles X A) {N : Set X} {p : X}
    (K : C(unitInterval × N, X)) (h0 : ∀ x, K (0, x) = p) (h1 : ∀ x : N, K (1, x) = x)
    {a b : X} (δ : Path a b) (hδ : ∀ t, δ t ∈ N) (γa : Path p a) (γb : Path p b)
    (ha : ∀ t, γa t = K (t, ⟨δ 0, hδ 0⟩)) (hb : ∀ t, γb t = K (t, ⟨δ 1, hδ 1⟩)) :
    φ (ofPath δ) = φ (ofPath γb) - φ (ofPath γa) := by
  let G : C(ℝ × ℝ, X) :=
    ⟨fun q => K (clampI q.1, ⟨δ (clampI q.2), hδ _⟩), K.continuous.comp
      ((clampI.continuous.comp continuous_fst).prodMk
        ((δ.continuous.comp (clampI.continuous.comp continuous_snd)).subtype_mk _))⟩
  have hG : ∀ q : ℝ × ℝ, G q = K (clampI q.1, ⟨δ (clampI q.2), hδ _⟩) := fun q => rfl
  have e0 : seg G (0, 0) (0, 1) = ofPath (Path.refl p) :=
    seg_eq_ofPath G _ _ (Path.refl p) fun t => by
      rw [hG]
      simp [clampI_zero, h0]
  have ea : seg G (0, 0) (1, 0) = ofPath γa := seg_eq_ofPath G _ _ γa fun t => by
    rw [hG, ha]
    simp [clampI_zero, clampI_coe]
  have eb : seg G (0, 1) (1, 1) = ofPath γb := seg_eq_ofPath G _ _ γb fun t => by
    rw [hG, hb]
    simp [clampI_one, clampI_coe]
  have eδ : seg G (1, 0) (1, 1) = ofPath δ := seg_eq_ofPath G _ _ δ fun t => by
    rw [hG]
    simp [clampI_one, clampI_coe, h1]
  have f1 := map_seg_add hφ G (0, 0) (0, 1) (1, 1)
  have f2 := map_seg_add hφ G (0, 0) (1, 0) (1, 1)
  rw [e0, eb, map_ofPath_refl hφ, zero_add] at f1
  rw [ea, eδ] at f2
  rw [← f1, f2]
  abel

/-- **A local potential is a potential**: if every point has a neighbourhood in which the value
of a cocycle on every path is the difference of the values of `g` at its ends, this holds for
every path. -/
theorem map_ofPath_eq_sub_of_local (hφ : φ ∈ oneCocycles X A) (g : X → A)
    (h : ∀ p : X, ∃ N ∈ 𝓝 p, ∀ (a b : X) (δ : Path a b), (∀ t, δ t ∈ N) →
      φ (ofPath δ) = g b - g a)
    {a b : X} (γ : Path a b) : φ (ofPath γ) = g b - g a := by
  choose N hN hNg using h
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun p : X => γ ⁻¹' interior (N p))
      (fun p => isOpen_interior.preimage γ.continuous)
      (fun s _ => mem_iUnion.2 ⟨γ s, mem_interior_iff_mem_nhds.2 (hN (γ s))⟩)
  have key : ∀ m : ℕ, φ (ofPath (γ.subpath (t 0) (t m))) = g (γ (t m)) - g (γ (t 0)) := by
    intro m
    induction m with
    | zero => rw [Path.subpath_self, map_ofPath_refl hφ, sub_self]
    | succ m ih =>
      obtain ⟨p, hp⟩ := hsub m
      have h1 : φ (ofPath (γ.subpath (t m) (t (m + 1)))) = g (γ (t (m + 1))) - g (γ (t m)) := by
        refine hNg p _ _ _ fun s => interior_subset ?_
        obtain ⟨u, hu, hus⟩ :
            (γ.subpath (t m) (t (m + 1))) s ∈ γ '' Icc (t m) (t (m + 1)) := by
          rw [← Path.range_subpath_of_le γ _ _ (htm (Nat.le_succ m))]
          exact mem_range_self s
        rw [← hus]
        exact hp hu
      rw [← map_ofPath_eq_of_homotopic hφ
          ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t m) (t (m + 1))⟩,
        map_ofPath_trans hφ, ih, h1]
      abel
  have h2 := key n
  rw [ht0, hn n le_rfl, Path.subpath_zero_one, ofPath_cast, γ.source, γ.target] at h2
  exact h2

end SingularCochain
