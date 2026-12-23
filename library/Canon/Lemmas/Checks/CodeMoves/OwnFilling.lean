/-
The filling of a ring by the code itself.
-/
import Canon.Lemmas.Checks.CodeMoves.Fillings

/-!
# A code fills the ring around its own face

The sides of a face lie in layers if at every corner the strand of the higher layer passes over.
Then the code is a filling of the ring around the face.

## Main definitions and results

* `Checks.CodeMoves.IsLayered`: layers of the sides of a face.
* `Checks.CodeMoves.isFilling_self`: the code as a filling.
-/

open Set Diagram Diagram.PD

noncomputable section

namespace Checks.CodeMoves

variable {n : ℕ} {Y Z W : PD} {a : ZMod n → Y.Dart} {u : Y.Crossing → Z.Crossing}
  {w : ZMod n × Bool → Z.Crossing} {lay : ZMod n → ℕ} {oY : Y.Orientation} {oZ : Z.Orientation}

/-- The sides of the face lie in the layers `lay`: at the corner `a j` the sides `j - 1` and `j`
cross, and the one of the higher layer passes over. -/
def IsLayered (a : ZMod n → Y.Dart) (lay : ZMod n → ℕ) : Prop :=
  ∀ j, if Y.isOver (a j) = true then lay j < lay (j - 1) else lay (j - 1) < lay j

/-- If at a crossing two strands along sides of the face meet, the one of the higher layer above,
the strands are stacked there. -/
theorem exists_stacked {θ : W.Dart → Z.Dart} (hopp : ∀ d, θ (W.opp d) = Z.opp (θ d))
    {x y : W.Dart} (hxy : x.1 = y.1) (hne : W.isOver y = !W.isOver x) {l l' : ZMod n × Bool}
    (hx : θ x = legDart a u l ∨ θ x = Z.opp (legDart a u l))
    (hy : θ y = legDart a u l' ∨ θ y = Z.opp (legDart a u l'))
    (hlay : if W.isOver x = true then lay (strand l') < lay (strand l)
      else lay (strand l) < lay (strand l')) :
    ∃ m m', (θ (W.underDart x.1) = legDart a u m ∨ θ (W.underDart x.1) = Z.opp (legDart a u m)) ∧
      (θ (W.overDart x.1) = legDart a u m' ∨ θ (W.overDart x.1) = Z.opp (legDart a u m')) ∧
        lay (strand m) < lay (strand m') := by
  have key : ∀ {d e : W.Dart} {m : ZMod n × Bool}, (e = d ∨ e = W.opp d) →
      (θ d = legDart a u m ∨ θ d = Z.opp (legDart a u m)) →
        (θ e = legDart a u m ∨ θ e = Z.opp (legDart a u m)) := by
    rintro d e m (rfl | rfl) hd
    · exact hd
    · rw [hopp]
      rcases hd with hd | hd <;> rw [hd]
      · exact Or.inr rfl
      · exact Or.inl (Z.opp_opp _)
  cases hxo : W.isOver x
  · rw [hxo] at hne hlay
    have hx' := (W.eq_overDart_or_underDart x).resolve_left fun h => by simp [hxo] at h
    have hy' := (W.eq_overDart_or_underDart y).resolve_right fun h => by simp [hne] at h
    rw [← hxy] at hy'
    exact ⟨l, l', key hx'.1 hx, key hy'.1 hy, by simpa using hlay⟩
  · rw [hxo] at hne hlay
    have hx' := (W.eq_overDart_or_underDart x).resolve_right fun h => by simp [hxo] at h
    have hy' := (W.eq_overDart_or_underDart y).resolve_left fun h => by simp [hne] at h
    rw [← hxy] at hy'
    exact ⟨l', l, key hy'.1 hy, key hx'.1 hx, by simpa using hlay⟩

/-- The darts of the first code are different darts of the code with the ring. -/
theorem IsRing.lift_injective (hr : IsRing a u w) :
    Function.Injective fun d : Y.Dart => ((u d.1, d.2) : Z.Dart) := fun d e hde => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj hde
  exact Prod.ext (Sum.inl.inj (hr.bijective.1 (show Sum.elim u w (.inl d.1) =
    Sum.elim u w (.inl e.1) from h1))) h2

/-- The corners of a face as darts of the code with the ring. -/
def corner (a : ZMod n → Y.Dart) (u : Y.Crossing → Z.Crossing) (j : ZMod n) : Z.Dart :=
  (u (a j).1, (a j).2)

/-- With the ring the face is still one. -/
theorem isFace_corner (ha : IsFace a) (hr : IsRing a u w) : IsFace (corner a u) where
  inj j j' h := ha.inj (Sum.inl.inj (hr.bijective.1 (show Sum.elim u w (.inl (a j).1) =
    Sum.elim u w (.inl (a j').1) from h)))
  edge := hr.edge_face

/-- The two strands at a corner of the face: which of them passes over. -/
theorem isOver_legDart (hr : IsRing a u w) (j : ZMod n) :
    Z.isOver (legDart a u (j, false)) = Y.isOver (a j) ∧
      Z.isOver (legDart a u (j, true)) = !Y.isOver (a j) := by
  constructor
  · exact (hr.isOver_old _).trans (isOver_opp' Y (a j))
  · refine (hr.isOver_old _).trans ((isOver_opp' Y (Y.rot (a j))).trans ?_)
    exact Y.isOver_rot (a j).1 (a j).2

/-- **A code is a filling** of the ring around its face, if the sides of the face lie in layers. -/
theorem isFilling_self (hr : IsRing a u w) (hoY : ∀ d : Y.Dart, oZ.out (u d.1, d.2) = oY.out d)
    (hlay : IsLayered a lay) :
    IsFilling a u w lay oY oZ oZ oY Subtype.val id (fun d => (u d.1, d.2)) id where
  course_ring h := h
  numComponents_ring := rfl
  kept _ _ := ⟨rfl, rfl, rfl⟩
  stacked c := by
    by_cases hc : c ∈ offFace a u
    · exact Or.inl ⟨⟨c, hc⟩, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, u (a j).1 = c := by
        by_contra h
        exact hc fun j hj => h ⟨j, hj⟩
      refine Or.inr (exists_stacked (θ := id) (x := legDart a u (j, false))
        (y := legDart a u (j, true)) (fun _ => rfl) rfl ?_ (Or.inl rfl) (Or.inl rfl) ?_)
      · rw [(isOver_legDart hr j).1, (isOver_legDart hr j).2]
      · rw [(isOver_legDart hr j).1]
        exact hlay j
  course h := h
  numComponents := rfl
  place _ := rfl
  injective := hr.lift_injective
  rot _ := rfl
  isOver := hr.isOver_old
  out := hoY
  covers c := by
    obtain ⟨c' | l, rfl⟩ := hr.bijective.2 c
    · exact Or.inr ⟨(c', 0), rfl⟩
    · exact Or.inl ⟨⟨w l, hr.mem_offFace l⟩, l, rfl, rfl⟩

end Checks.CodeMoves
