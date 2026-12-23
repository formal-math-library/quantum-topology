/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Folds
import Canon.DefectTQFT.Proofs.PL.Chains.CarrierCycles

/-!
# Degrees along subdivisions with carriers

Degrees given on one complex are read on every complex joined to it by folds that keep a map `ψ`
of the vertices, by pulling them back along `ψ`. Along such folds the oriented complexes with
these degrees are joined.

## Main results

* `DefectTQFT.exists_labelledChain_of_foldSteps`: the chain and the orientation at its end.
-/

open Finset Function Pachner DefectTQFT.Away
open Canon.Stellar (IsCycle push push_push push_congr)
open StateSum (IsFlatOn)

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {G : Type*} [Group G] {P : Finset V}
  {K L : Set (Finset V)} {f ψ : V → V} {n : ℕ} {D : Option V → Option V → G}

omit [DecidableEq V] [Group G] in
/-- Degrees read through `ψ` at two vertices of a face are those at their images under a map that
keeps `ψ`. -/
theorem map_map_eq (hψ : ∀ x ∈ vertexSet K, ψ (f x) = ψ x) (hK : IsFiniteComplex K)
    {s : Finset (Option V)} (hs : s ∈ coned (P : Set V) K) {o : Option V} (ho : o ∈ s) :
    Option.map ψ (Option.map f o) = Option.map ψ o := by
  cases o with
  | none => rfl
  | some x => exact congrArg some (hψ x (hK.subset_vertexSet hs.1 (mem_eraseNone.2 ho)))

/-- Flatness off the apex is flatness on the faces of the base. -/
theorem isFlatOff_coned_iff {h : Option V → Option V → G} :
    IsFlatOff none (coned (P : Set V) K) h ↔
      ∀ S ∈ K, IsFlatOn h (S.image some : Finset (Option V)) := by
  refine ⟨fun hh S hS => hh _ (image_some_mem_coned.2 hS) (by simp), fun hh s hs hn => ?_⟩
  have := hh _ hs.1
  rwa [image_some_eraseNone, erase_eq_of_notMem hn] at this

/-- Degrees read through a map kept by a fold are flat upstairs if and only if they are flat
downstairs. -/
theorem isFlatOff_pullDeg_iff (hK : IsFiniteComplex K) (hψ : ∀ x ∈ vertexSet K, ψ (f x) = ψ x) :
    IsFlatOff none (coned (P : Set V) (rename f K)) (pullDeg (Option.map ψ) D) ↔
      IsFlatOff none (coned (P : Set V) K) (pullDeg (Option.map ψ) D) := by
  rw [isFlatOff_coned_iff, isFlatOff_coned_iff]
  have key : ∀ S ∈ K, ∀ x ∈ S, Option.map ψ (some (f x)) = Option.map ψ (some x) := fun S hS x hx =>
    congrArg some (hψ x (hK.subset_vertexSet hS hx))
  constructor
  · intro h S hS a ha b hb c hc
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb hc
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨z, hz, rfl⟩ := hc
    have := h (S.image f) ⟨S, hS, rfl⟩ (some (f x)) (by simp; exact ⟨x, hx, rfl⟩)
      (some (f y)) (by simp; exact ⟨y, hy, rfl⟩) (some (f z)) (by simp; exact ⟨z, hz, rfl⟩)
    simpa only [pullDeg, key S hS x hx, key S hS y hy, key S hS z hz] using this
  · rintro h _ ⟨S, hS, rfl⟩ a ha b hb c hc
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb hc
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := ha
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hb
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hc
    have := h S hS (some x) (by simpa using hx) (some y) (by simpa using hy) (some z)
      (by simpa using hz)
    simpa only [pullDeg, key S hS x hx, key S hS y hy, key S hS z hz] using this

variable [Infinite V]

/-- **Degrees along folds that keep a map.** An oriented complex with degrees read through `ψ` is
joined to one on every complex reached by folds that keep `ψ`, with the degrees read through `ψ`
and an orientation of the same push-forward along `ψ`. -/
theorem exists_labelledChain_of_foldSteps (h : Relation.EqvGen (FoldStep P ψ) K L) (hn : 2 ≤ n)
    (hK : IsFiniteComplex K) (hlinks : SphereLinks none (n + 1) (coned (P : Set V) K))
    (hD : IsFlatOff none (coned (P : Set V) K) (pullDeg (Option.map ψ) D))
    {c : (Fin (n + 1) → Option V) →₀ ℤ} (hc : IsCycle (coned P K) c) :
    ∃ c' : (Fin (n + 1) → Option V) →₀ ℤ, IsCycle (coned P L) c' ∧
      IsFlatOff none (coned (P : Set V) L) (pullDeg (Option.map ψ) D) ∧
      LabelledChain none (coned (P : Set V) K, ⇑c, pullDeg (Option.map ψ) D)
        (coned P L, ⇑c', pullDeg (Option.map ψ) D) ∧
      push (Option.map ψ) c' = push (Option.map ψ) c := by
  suffices key : ∀ {X Y : Set (Finset V)}, Relation.EqvGen (FoldStep P ψ) X Y →
      ∀ {K L : Set (Finset V)}, ((K = X ∧ L = Y) ∨ (K = Y ∧ L = X)) → IsFiniteComplex K →
        SphereLinks none (n + 1) (coned (P : Set V) K) →
        IsFlatOff none (coned (P : Set V) K) (pullDeg (Option.map ψ) D) →
        ∀ c : (Fin (n + 1) → Option V) →₀ ℤ, IsCycle (coned P K) c →
          ∃ c' : (Fin (n + 1) → Option V) →₀ ℤ, IsCycle (coned P L) c' ∧
            IsFlatOff none (coned (P : Set V) L) (pullDeg (Option.map ψ) D) ∧
            LabelledChain none (coned (P : Set V) K, ⇑c, pullDeg (Option.map ψ) D)
              (coned P L, ⇑c', pullDeg (Option.map ψ) D) ∧
            push (Option.map ψ) c' = push (Option.map ψ) c from
    key h (Or.inl ⟨rfl, rfl⟩) hK hlinks hD c hc
  intro X Y hXY
  induction hXY with
  | rel X Y h =>
    intro K L hKL hK hlinks hD c hc
    have hlX := (iff_of_eqvGen_foldStep (n := n) (Relation.EqvGen.rel _ _ h) (by omega)).2
    obtain ⟨hX, f, hf, hψ, rfl⟩ := h
    have down : ∀ {c : (Fin (n + 1) → Option V) →₀ ℤ}, IsCycle (coned P X) c →
        SphereLinks none (n + 1) (coned (P : Set V) X) →
        IsFlatOff none (coned (P : Set V) X) (pullDeg (Option.map ψ) D) →
        LabelledChain none (coned (P : Set V) X, ⇑c, pullDeg (Option.map ψ) D)
            (coned P (rename f X), ⇑(push (Option.map f) c), pullDeg (Option.map ψ) D) ∧
          push (Option.map ψ) (push (Option.map f) c) = push (Option.map ψ) c := by
      intro c hc hl hD
      have hD' := (isFlatOff_pullDeg_iff hX hψ).2 hD
      refine ⟨LabelledChain.trans (t := (coned (P : Set V) X, ⇑c,
        pullDeg (Option.map f) (pullDeg (Option.map ψ) D))) (.single ⟨hD,
          isFlatOff_pullDeg_map (fun _ hs => hf.image_map_mem_coned hX hs) hD',
          Or.inr (Or.inl ⟨rfl, rfl, 1, fun _ _ => rfl, fun u v _ _ huv => ?_⟩)⟩)
        (hf.labelledPush hX hn hl c hc _ hD'), ?_⟩
      · rw [StateSum.gaugeDeg_of_eq_one _ (l := 1) rfl rfl]
        simp only [pullDeg, map_map_eq hψ hX huv (mem_insert_self u _),
          map_map_eq hψ hX huv (mem_insert_of_mem (mem_singleton_self v))]
      · rw [push_push]
        exact push_congr fun s hs => funext fun i =>
          map_map_eq hψ hX (hc.image_mem s hs) (mem_image_of_mem s (mem_univ i))
    rcases hKL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hch, he⟩ := down hc hlinks hD
      exact ⟨_, hf.isCycle_push hX hc, (isFlatOff_pullDeg_iff hX hψ).2 hD, hch, he⟩
    · have hlX' := (hlX hX).2 hlinks
      obtain ⟨c₀, hc₀, rfl⟩ := (hf.carriesPush hX (by omega) hlX').2.2 c hc
      have hD₀ := (isFlatOff_pullDeg_iff hX hψ).1 hD
      obtain ⟨hch, he⟩ := down hc₀ hlX' hD₀
      exact ⟨c₀, hc₀, hD₀, hch.symm, he.symm⟩
  | refl X =>
    rintro K L (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact fun _ _ hD c hc => ⟨c, hc, hD, .refl, rfl⟩
  | symm X Y _ ih => exact fun hKL => ih (hKL.symm.imp id id)
  | trans X Y Z h h' ih ih' =>
    rintro K L (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hK hlinks hD c hc
    · obtain ⟨hY, hlY⟩ := iff_of_eqvGen_foldStep (n := n) h (by omega)
      obtain ⟨c', hc', hD', s, e⟩ := ih (Or.inl ⟨rfl, rfl⟩) hK hlinks hD c hc
      obtain ⟨c'', hc'', hD'', s', e'⟩ :=
        ih' (Or.inl ⟨rfl, rfl⟩) (hY.1 hK) ((hlY hK).1 hlinks) hD' c' hc'
      exact ⟨c'', hc'', hD'', s.trans s', e'.trans e⟩
    · obtain ⟨hY, hlY⟩ := iff_of_eqvGen_foldStep (n := n) h' (by omega)
      obtain ⟨c', hc', hD', s, e⟩ := ih' (Or.inr ⟨rfl, rfl⟩) hK hlinks hD c hc
      obtain ⟨c'', hc'', hD'', s', e'⟩ := ih (Or.inr ⟨rfl, rfl⟩) (hY.2 hK)
        ((hlY (hY.2 hK)).2 hlinks) hD' c' hc'
      exact ⟨c'', hc'', hD'', s.trans s', e'.trans e⟩

end DefectTQFT
