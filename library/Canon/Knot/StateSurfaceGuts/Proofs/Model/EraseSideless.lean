/-
The discs without edges left out of a labelled disc system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Cells
import Canon.Knot.StateSurfaceGuts.Proofs.Model.NoMonogonGaps
import Canon.Knot.StateSurfaceGuts.Proofs.Model.PrimeSystem

/-!
# Leaving out the discs without edges

A disc with all of its rim in the surface carries no slot.  When each such disc is a bump on its
lower side they are left out one after another: the labels, the separation of the upper ball from
the lower balls, the lower balls and the gaps of the other discs stay, each gap between the same
slots, and the cut grows.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsLabelled.exists_erase_sideless`
-/

open Set Metric Topology Equiv

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- The edges of a disc with none of its rim off the surface make one arc. -/
theorem isPreconnected_edges_of_sides_eq_zero {m : ℕ} (D : DiscSystem P m) {i : Fin m}
    (h : D.sides i = 0) : IsPreconnected (D.edges i) := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  rw [show Subtype.val '' D.edges i = sphere (0 : ℂ) 1 from ?_]
  · exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_sphere_zero_iff_norm.2 hz.1
  · intro hv
    refine ⟨⟨v, sphere_subset_closedBall hv⟩, ⟨mem_sphere_zero_iff_norm.1 hv, ?_⟩, rfl⟩
    rw [h, pow_zero, Complex.one_im]

variable [T2Space X] (hM : TopManifold.IsTopologicalManifold 3 X)
include hM

/-- **The discs without edges are left out.** -/
theorem IsLabelled.exists_erase_sideless {S V : Type*} {lo : S → V} {next : Perm S}
    {across : S → S} {up : S → S → Prop} (c : Bool) :
    ∀ (m : ℕ) (D : DiscSystem P m) (slot : (Σ i, Fin (D.sides i)) ≃ S),
      IsLabelled D slot (fun _ => c) lo next across up →
      (∀ i, D.sides i = 0 → D.IsBump i c) →
      (∀ i i', D.sideBall i c ≠ D.sideBall i' (!c)) →
      (∀ i i', D.sideBall i (!c) = D.sideBall i' (!c)) →
      (∀ (i : Fin m) (j : Fin (D.sides i)), D.slab i (D.gapArc i j 1, 0) ∉
        connectedComponentIn (P ∩ parabolic P) (D.slab i (D.gapArc i j 0, 0))) →
      ∃ (m' : ℕ) (D' : DiscSystem P m') (slot' : (Σ i, Fin (D'.sides i)) ≃ S)
        (ι : Fin m' → Fin m),
        IsLabelled D' slot' (fun _ => c) lo next across up ∧ (∀ i, 0 < D'.sides i) ∧
        (∀ i i', D'.sideBall i c ≠ D'.sideBall i' (!c)) ∧
        (∀ i i', D'.sideBall i (!c) = D'.sideBall i' (!c)) ∧
        D.cut ⊆ D'.cut ∧ Function.Injective ι ∧ (∀ i, D'.slab i = D.slab (ι i)) ∧
        (∀ x, ι (slot'.symm x).1 = (slot.symm x).1) ∧
        (∀ i, D'.sideBall i c = D.sideBall (ι i) c) ∧
        (∀ (i : Fin m') (j : Fin (D'.sides i)), D'.slab i (D'.gapArc i j 1, 0) ∉
          connectedComponentIn (P ∩ parabolic P) (D'.slab i (D'.gapArc i j 0, 0))) ∧
        ∀ p, ∃ p₀, slot' p = slot p₀ ∧ slot' (D'.nextSlot p) = slot (D.nextSlot p₀) ∧
          ∀ b u, D'.side p.1 b (D'.gapArc p.1 p.2 u) = D.side p₀.1 b (D.gapArc p₀.1 p₀.2 u) := by
  intro m
  induction m with
  | zero =>
    exact fun D slot h _ hsep hone hgap =>
      ⟨0, D, slot, id, h, fun i => i.elim0, hsep, hone, Subset.rfl, fun _ _ e => e, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, hgap, fun p => ⟨p, rfl, rfl, fun _ _ => rfl⟩⟩
  | succ m ih =>
    intro D slot h hbump hsep hone hgap
    by_cases hb : ∃ i, D.sides i = 0
    swap
    · exact ⟨m + 1, D, slot, id, h, fun i => Nat.pos_of_ne_zero fun e => hb ⟨i, e⟩, hsep, hone,
        Subset.rfl, fun _ _ e => e, fun _ => rfl, fun _ => rfl, fun _ => rfl, hgap,
        fun p => ⟨p, rfl, rfl, fun _ _ => rfl⟩⟩
    obtain ⟨i, h0⟩ := hb
    have hi : D.IsBump i c := hbump i h0
    let f : (Σ l, Fin ((D.erase hM hi).sides l)) → Σ k, Fin (D.sides k) :=
      fun p => ⟨i.succAbove p.1, p.2⟩
    have hf : Function.Bijective f := by
      refine ⟨?_, fun ⟨k, j⟩ => ?_⟩
      · rintro ⟨l, j⟩ ⟨l', j'⟩ e
        obtain rfl : l = l' := Fin.succAbove_right_injective (congrArg Sigma.fst e)
        exact congrArg (Sigma.mk l) (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
      · rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
        · exact absurd j.pos (by omega)
        · exact ⟨⟨l, j⟩, rfl⟩
    have hball : ∀ l, (D.erase hM hi).sideBall l c = D.sideBall (i.succAbove l) c := fun l =>
      hi.sideBall_erase_of_notMem hM (hsep _ _)
    obtain ⟨m', D', slot', ι, h', hpos, hsep', hone', hcut, hι, hslab, hslot, hball', hgap',
        hnext⟩ :=
      ih (D.erase hM hi) ((Equiv.ofBijective f hf).trans slot)
      (h.erase hM (fun z hz _ hz' _ =>
        (isPreconnected_edges_of_sides_eq_zero D h0).subset_connectedComponentIn hz Subset.rfl hz')
        hi (e := id) Function.injective_id _ (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun _ _ q => q)
      (fun l hl l' b z hz => by
        rw [hball] at hz
        obtain ⟨e1, rfl⟩ := Prod.mk.inj (hbump (i.succAbove l) hl _ b z hz)
        rw [Fin.succAbove_right_injective e1])
      (fun l l' q => by
        rw [hball] at q
        refine hsep (i.succAbove l) (i.succAbove l') (connectedComponentIn_eq ?_)
        show D.side (i.succAbove l') (!c) 0 ∈ D.sideBall (i.succAbove l) c
        rw [q]
        exact side_mem_sideBall (D := D.erase hM hi) l' _ 0)
      (fun l l' => hi.sideBall_erase_eq_of_eq hM (hone _ _))
      fun l j => hgap (i.succAbove l) j
    refine ⟨m', D', slot', fun a => i.succAbove (ι a), h', hpos, hsep', hone',
      fun y hy => hcut (by rw [cut_erase]; exact Or.inl hy),
      Fin.succAbove_right_injective.comp hι, hslab, fun x => ?_,
      fun a => (hball' a).trans (hball _), hgap', fun p => ?_⟩
    · obtain ⟨p, hp⟩ := ((Equiv.ofBijective f hf).trans slot).surjective x
      have hp' : slot (f p) = x := hp
      have := hslot x
      rw [← hp, symm_apply_apply] at this
      rw [← hp', symm_apply_apply]
      show i.succAbove (ι (slot'.symm (slot (f p))).1) = i.succAbove p.1
      rw [hp', ← this, hp]
    obtain ⟨p₁, h₁, h₂, h₃⟩ := hnext p
    exact ⟨f p₁, h₁, h₂, h₃⟩

end SkeinStructure.Guts.DiscSystem

end
