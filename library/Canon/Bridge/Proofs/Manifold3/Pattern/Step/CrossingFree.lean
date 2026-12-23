/-
The stabiliser of a lifted surface moves every face that crosses it.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Marking
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Cusps

/-!
# The stabiliser of a lifted surface moves the faces crossing it

The place of a face meets a lifted surface in one point at most, as a lifted side does.  A deck
transformation that keeps both therefore fixes that point, and it is trivial, as the deck group
acts freely.  A nontrivial one that keeps a lifted surface and a lifted component of the cusp part
that meet keeps the arc where they meet, so this arc misses the sides: it is a new side.

## Main results

* `Manifold3.Pattern.Stage.eq_one_of_smul_eq`: only the identity keeps a lifted surface and a face
  crossing it.
* `Manifold3.Pattern.Stage.smul_eq_and_disjoint_sides`: what keeps a lifted surface and cusp keeps
  a new side.
* `Manifold3.Pattern.Stage.exists_newSide_of_smul_eq`: the same without assuming that they meet.
-/

noncomputable section

open Set TopManifold
open scoped Pointwise

namespace Manifold3.Pattern.Stage

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  {F : Type} [MulAction G F] {D : SimpleGraph F} {m : Marking X}

/-- **A face crosses a lifted surface in one point at most.** -/
theorem subsingleton_place_inter [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [LocallyPathConnectedSpace W] {X' : Type} [TopologicalSpace X'] {m' : Marking X'}
    (c : Cut m m') (st : Stage m p G D) (hp : Canon.IsUniversalCover p) (u : F) (e : W) :
    (st.place u ∩ connectedComponentIn (p ⁻¹' c.C.surface) e).Subsingleton := by
  rintro z hz z' hz'
  rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, -, hw⟩
  · rw [hw] at hz hz'
    exact hz.1.trans hz'.1.symm
  · have he : p z ∈ c.C.surface := connectedComponentIn_subset (p ⁻¹' c.C.surface) e hz.2
    have heq := (connectedComponentIn_eq hz.2).trans
      (c.C.connectedComponentIn_preimage_surface hp w he)
    rw [hw, heq] at hz hz'
    exact c.C.subsingleton_inter_pieceSet hp w c.sides_subset (c.once W p hp)
      (fun y hy => (c.span W p hp y hy).imp_left
        fun h => h.mono_right (preimage_mono subset_union_left)) w _ hz hz'

/-- **Only the identity keeps a lifted surface and a face crossing it.** -/
theorem eq_one_of_smul_eq [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [LocallyPathConnectedSpace W] {X' : Type} [TopologicalSpace X'] {m' : Marking X'}
    (c : Cut m m') (st : Stage m p G D) (hp : Canon.IsUniversalCover p) {g : G} {e : W}
    (hg : st.deck g • connectedComponentIn (p ⁻¹' c.C.surface) e =
      connectedComponentIn (p ⁻¹' c.C.surface) e) {u : F} (hu : g • u = u)
    (hmeet : (st.place u ∩ connectedComponentIn (p ⁻¹' c.C.surface) e).Nonempty) : g = 1 := by
  obtain ⟨z, hzu, hze⟩ := hmeet
  have hpl : st.deck g • st.place u = st.place u := by rw [← st.place_smul, hu]
  have hsub := st.subsingleton_place_inter c hp u e
  have hfix : st.deck g • z = z := hsub
    ⟨hpl ▸ smul_mem_smul_set hzu, hg ▸ smul_mem_smul_set hze⟩ ⟨hzu, hze⟩
  exact st.deck.map_eq_one_iff.1 (TorusTheorem.eq_one_of_smul_eq hp hfix)

/-- **A nontrivial element that keeps a lifted surface and a lifted cusp meeting it keeps a new
side.** -/
theorem smul_eq_and_disjoint_sides {X' : Type} [TopologicalSpace X'] {m' : Marking X'}
    (c : Cut m m') (st : Stage m p G D) (hp : Canon.IsUniversalCover p)
    [LocallyPathConnectedSpace W] {g : G} (hg : g ≠ 1) {w : W}
    (hw : w ∈ p ⁻¹' (c.C.surface ∩ m.cusp))
    (hS : st.deck g • connectedComponentIn (p ⁻¹' c.C.surface) w =
      connectedComponentIn (p ⁻¹' c.C.surface) w)
    (hP : st.deck g • connectedComponentIn (p ⁻¹' m.cusp) w =
      connectedComponentIn (p ⁻¹' m.cusp) w) :
    st.deck g • connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w =
        connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w ∧
      Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w)
        (p ⁻¹' (m.sides ∪ m.patterned)) := by
  set K := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w with hK
  have hKeq : K = connectedComponentIn (p ⁻¹' c.C.surface) w ∩
      connectedComponentIn (p ⁻¹' m.cusp) w :=
    Subset.antisymm
      (subset_inter (connectedComponentIn_mono w (preimage_mono inter_subset_left))
        (connectedComponentIn_mono w (preimage_mono inter_subset_right)))
      ((c.once W p hp w w).subset_connectedComponentIn
        ⟨mem_connectedComponentIn (F := p ⁻¹' c.C.surface) hw.1,
          mem_connectedComponentIn (F := p ⁻¹' m.cusp) hw.2⟩
        fun y hy => ⟨connectedComponentIn_subset (p ⁻¹' c.C.surface) w hy.1,
          connectedComponentIn_subset (p ⁻¹' m.cusp) w hy.2⟩)
  have hgK : st.deck g • K = K := by rw [hKeq, smul_set_inter, hS, hP]
  refine ⟨hgK, (c.span W p hp w hw).resolve_right fun ⟨a, b, hab, _⟩ => hg ?_⟩
  have hmove : ∀ y ∈ ({a, b} : Set W), st.deck g • y ∈ ({a, b} : Set W) := fun y hy => by
    rw [← hab] at hy ⊢
    exact ⟨hgK.le (smul_mem_smul_set hy.1), show p ((st.deck g).1 y) ∈ m.sides from
      ((st.deck g).2 y).symm ▸ hy.2⟩
  have hfix : st.deck (g ^ 2) • a = a := by
    rw [map_pow, pow_two, mul_smul]
    rcases hmove a (mem_insert a _) with ha | ha
    · rw [ha, ha]
    · rw [mem_singleton_iff] at ha
      rw [ha]
      rcases hmove b (mem_insert_of_mem a rfl) with hb | hb
      · exact hb
      · rw [mem_singleton_iff] at hb
        exact hb.trans (smul_left_cancel _ (hb.trans ha.symm))
  exact st.torsionFree g 2 two_ne_zero (st.deck.map_eq_one_iff.1 (TorusTheorem.eq_one_of_smul_eq hp hfix))

/-- **No accidental annulus.**  A nontrivial element that keeps a lifted surface and any lifted
component of the cusp part keeps a new side in both. -/
theorem exists_newSide_of_smul_eq {X' : Type} [TopologicalSpace X'] {m' : Marking X'}
    (c : Cut m m') (st : Stage m p G D) (hp : Canon.IsUniversalCover p)
    [LocallyPathConnectedSpace W] {g : G} (hg : g ≠ 1) {e v : W} (he : p e ∈ c.C.surface)
    (hv : p v ∈ m.cusp)
    (hS : st.deck g • connectedComponentIn (p ⁻¹' c.C.surface) e =
      connectedComponentIn (p ⁻¹' c.C.surface) e)
    (hP : st.deck g • connectedComponentIn (p ⁻¹' m.cusp) v =
      connectedComponentIn (p ⁻¹' m.cusp) v) :
    ∃ w ∈ connectedComponentIn (p ⁻¹' c.C.surface) e ∩ connectedComponentIn (p ⁻¹' m.cusp) v,
      st.deck g • connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w =
          connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w ∧
        Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w)
          (p ⁻¹' (m.sides ∪ m.patterned)) := by
  obtain ⟨w, hwe, hwv⟩ := c.noAnnulus W p hp (st.deck g)
    (fun h => hg (st.deck.map_eq_one_iff.1 h)) e v he hv hS hP
  have hw : w ∈ p ⁻¹' (c.C.surface ∩ m.cusp) :=
    ⟨connectedComponentIn_subset (p ⁻¹' c.C.surface) e hwe,
      connectedComponentIn_subset (p ⁻¹' m.cusp) v hwv⟩
  obtain ⟨hK, hdisj⟩ := st.smul_eq_and_disjoint_sides c hp hg hw
    (by rw [← connectedComponentIn_eq hwe, hS]) (by rw [← connectedComponentIn_eq hwv, hP])
  exact ⟨w, ⟨hwe, hwv⟩, hK, hdisj⟩

end Manifold3.Pattern.Stage

end
