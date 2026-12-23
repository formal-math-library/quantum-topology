/-
The third Reidemeister move on codes keeps the links.
-/
import Canon.Lemmas.Checks.CodeMoves.OwnFilling

/-!
# Moving a strand across a triangle keeps the links

A triangular face of a code is surrounded by a ring.  The code with a strand moved across the
triangle is a filling of the ring, and the strands inside lie in the same layers.  So it is a
diagram of the same links.

## Main results

* `Checks.CodeMoves.isFilling_flipTriangle`: the code with the triangle flipped as a filling.
* `Checks.CodeMoves.isDiagramOf_iff_of_flipsAtCarrying`: an oriented third move keeps the links.
-/

open Set Diagram Diagram.PD
open scoped Manifold

noncomputable section

namespace Checks.CodeMoves

/-- The exchange of passages at a triangle carries courses to courses of the code with a strand
moved across it. -/
theorem isCourse_flipTriangle {k : ℕ} {D : PD} {a b c : D.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) {o : D.Orientation} {o' : (D.flipTriangle a b c).Orientation}
    (ho : ∀ d : D.Dart, o'.out d = o.out d) {comp : D.Dart → Fin k} {par : D.Dart → ℝ}
    (h : IsCourse o comp par) :
    IsCourse o' (fun d => comp (D.trianglePerm a b c d)) fun d => par (D.trianglePerm a b c d) := by
  have hτ := Goeritz.triDart_injective hab hbc hac
  refine isCourse_of_exits (cs := []) (X := D.flipTriangle a b c)
    (g := fun d => D.trianglePerm a b c d) h (D.trianglePerm a b c).injective
    (fun d => trianglePerm_opp hab hbc hac d)
    (fun d => (o.out_trianglePerm h₁ h₂ h₃ d).trans (ho d).symm) (fun _ => List.not_mem_nil)
    fun d _ => ?_
  have e : D.trianglePerm a b c ((D.flipTriangle a b c).edge d) =
      D.edge (D.trianglePerm a b c d) := by
    rw [flipTriangle_edge hab hbc hac h₁ h₂ h₃, Goeritz.trianglePerm_trianglePerm hτ,
      Goeritz.trianglePerm_symm_apply hτ]
  rw [e]
  exact Exits.done List.not_mem_nil

variable {Y Z : PD} {a : ZMod 3 → Y.Dart} {u : Y.Crossing → Z.Crossing}
  {w : ZMod 3 × Bool → Z.Crossing} {lay : ZMod 3 → ℕ} {oY : Y.Orientation} {oZ : Z.Orientation}

/-- The corners of a triangle are at different crossings. -/
theorem IsFace.ne₃ (ha : IsFace a) :
    (a 0).1 ≠ (a 1).1 ∧ (a 1).1 ≠ (a 2).1 ∧ (a 0).1 ≠ (a 2).1 :=
  ⟨fun h => absurd (ha.inj h) (by decide), fun h => absurd (ha.inj h) (by decide),
    fun h => absurd (ha.inj h) (by decide)⟩

/-- The exchange of passages takes a leg to the other leg of its strand, turned around. -/
theorem trianglePerm_leg (ha : IsFace a) (l : ZMod 3 × Bool) :
    Y.trianglePerm (a 0) (a 1) (a 2) (leg a l) = Y.opp (leg a (other l)) := by
  obtain ⟨hab, hbc, hac⟩ := ha.ne₃
  obtain ⟨j, _ | _⟩ := l
  · refine (trianglePerm_opp hab hbc hac (a j)).trans (congrArg Y.opp ?_)
    show _ = Y.opp (Y.rot (a (j - 1)))
    fin_cases j
    · exact trianglePerm_fst hab hbc hac
    · exact trianglePerm_snd hab hbc hac
    · exact trianglePerm_trd hab hbc hac
  · refine (trianglePerm_opp hab hbc hac (Y.rot (a j))).trans (congrArg Y.opp ?_)
    show _ = Y.opp (a (j + 1))
    fin_cases j
    · exact trianglePerm_rot_fst hab hbc hac
    · exact trianglePerm_rot_snd hab hbc hac
    · exact trianglePerm_rot_trd hab hbc hac

/-- The exchange of passages, with the ring and without. -/
theorem trianglePerm_corner (hr : IsRing a u w) (d : Y.Dart) :
    Z.trianglePerm (corner a u 0) (corner a u 1) (corner a u 2) (u d.1, d.2) =
      (u (Y.trianglePerm (a 0) (a 1) (a 2) d).1, (Y.trianglePerm (a 0) (a 1) (a 2) d).2) := by
  let F : Y.Dart → Z.Dart := fun d => (u d.1, d.2)
  have hF : Function.Injective F := hr.lift_injective
  show (Equiv.swap (F (Y.rot (a 0))) (F (Y.opp (a 1))) *
    Equiv.swap (F (Y.opp (Y.rot (a 0)))) (F (a 1)) *
    Equiv.swap (F (Y.rot (a 1))) (F (Y.opp (a 2))) *
    Equiv.swap (F (Y.opp (Y.rot (a 1)))) (F (a 2)) *
    Equiv.swap (F (Y.rot (a 2))) (F (Y.opp (a 0))) *
    Equiv.swap (F (Y.opp (Y.rot (a 2)))) (F (a 0))) (F d) = F _
  simp only [Equiv.Perm.mul_apply, hF.swap_apply, trianglePerm]

/-- **The code with the triangle flipped is a filling** of the ring around the triangle. -/
theorem isFilling_flipTriangle (ha : IsFace a) (hr : IsRing a u w)
    (hoY : ∀ d : Y.Dart, oZ.out (u d.1, d.2) = oY.out d) (hlay : IsLayered a lay)
    {oW : (Z.flipTriangle (corner a u 0) (corner a u 1) (corner a u 2)).Orientation}
    (hoW : ∀ d : Z.Dart, oW.out d = oZ.out d)
    {oX : (Y.flipTriangle (a 0) (a 1) (a 2)).Orientation}
    (hoX : ∀ d : Y.Dart, oX.out d = oY.out d) :
    IsFilling a u w lay oY oZ oW oX (fun c => c.1)
      (fun d => Z.trianglePerm (corner a u 0) (corner a u 1) (corner a u 2) d)
      (fun d => (u d.1, d.2)) (fun d => Y.trianglePerm (a 0) (a 1) (a 2) d) := by
  have hA := isFace_corner ha hr
  obtain ⟨hab, hbc, hac⟩ := ha.ne₃
  obtain ⟨hab', hbc', hac'⟩ := hA.ne₃
  have hleg : ∀ l, Z.trianglePerm (corner a u 0) (corner a u 1) (corner a u 2) (legDart a u l) =
      Z.opp (legDart a u (other l)) := fun l => by
    have h1 : ∀ l, leg (corner a u) l = legDart a u l := by
      rintro ⟨j, _ | _⟩ <;> rfl
    rw [← h1, ← h1]
    exact trianglePerm_leg hA l
  exact {
    course_ring := isCourse_flipTriangle hab' hbc' hac' (hA.edge 0) (hA.edge 1) (hA.edge 2) hoW
    numComponents_ring := numComponents_flipTriangle Z hab' hbc' hac'
    kept := fun c i => ⟨trianglePerm_of_fst_ne (fun h => c.2 0 h.symm) (fun h => c.2 1 h.symm)
      fun h => c.2 2 h.symm, rfl, hoW _⟩
    stacked := fun c => by
      by_cases hc : c ∈ offFace a u
      · exact Or.inl ⟨⟨c, hc⟩, rfl⟩
      · obtain ⟨j, rfl⟩ : ∃ j, u (a j).1 = c := by
          by_contra h
          exact hc fun j hj => h ⟨j, hj⟩
        refine Or.inr (exists_stacked (x := legDart a u (j, false)) (y := legDart a u (j, true))
          (fun d => trianglePerm_opp hab' hbc' hac' d) rfl ?_ (Or.inr (hleg _))
          (Or.inr (hleg _)) ?_)
        · exact (isOver_legDart hr j).2.trans (congrArg _ (isOver_legDart hr j).1.symm)
        · rw [strand_other, strand_other]
          show if Z.isOver (legDart a u (j, false)) = true then lay j < lay (j - 1)
            else lay (j - 1) < lay j
          rw [(isOver_legDart hr j).1]
          exact hlay j
    course := isCourse_flipTriangle hab hbc hac (ha.edge 0) (ha.edge 1) (ha.edge 2) hoX
    numComponents := numComponents_flipTriangle Y hab hbc hac
    place := fun d => trianglePerm_corner (Y := Y) hr d
    injective := hr.lift_injective
    rot := fun _ => rfl
    isOver := hr.isOver_old
    out := fun d => (hoW _).trans ((hoY d).trans (hoX d).symm)
    covers := fun c => by
      obtain ⟨c' | l, rfl⟩ := hr.bijective.2 c
      · exact Or.inr ⟨(c', 0), rfl⟩
      · exact Or.inl ⟨⟨w l, hr.mem_offFace l⟩, l, rfl, rfl⟩ }

/-- The sides of a triangle lie in layers unless each passes over the next. -/
theorem exists_isLayered₃
    (h : ¬ (Y.isOver (a 0) = Y.isOver (a 1) ∧ Y.isOver (a 1) = Y.isOver (a 2))) :
    ∃ lay, IsLayered a lay := by
  have key : ∀ x : ZMod 3 → Bool, ¬ (x 0 = x 1 ∧ x 1 = x 2) → ∃ lay : ZMod 3 → Fin 3,
      ∀ j, if x j = true then lay j < lay (j - 1) else lay (j - 1) < lay j := by
    decide
  obtain ⟨lay, hlay⟩ := key (fun j => Y.isOver (a j)) h
  exact ⟨fun j => lay j, hlay⟩

/-- **Moving a strand across a triangle** keeps the links: the code with the triangle flipped is a
diagram of the same links, in both directions. -/
theorem isDiagramOf_flipTriangle_iff (ha : IsFace a)
    (h : ¬ (Y.isOver (a 0) = Y.isOver (a 1) ∧ Y.isOver (a 1) = Y.isOver (a 2)))
    {oX : (Y.flipTriangle (a 0) (a 1) (a 2)).Orientation} (hoX : ∀ d : Y.Dart, oX.out d = oY.out d)
    {j : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) j} :
    (Y.flipTriangle (a 0) (a 1) (a 2)).IsDiagramOf oX L ↔ Y.IsDiagramOf oY L := by
  obtain ⟨lay, hlay⟩ := exists_isLayered₃ h
  obtain ⟨Z, u, w, hr⟩ := exists_isRing ha
  obtain ⟨oZ, hoZ⟩ := hr.orientation oY
  have hA := isFace_corner ha hr
  have h1 := isFilling_self hr hoZ hlay
  have h2 := isFilling_flipTriangle ha hr hoZ hlay
    (oW := oZ.conjEdge _ (oZ.out_trianglePerm (hA.edge 0) (hA.edge 1) (hA.edge 2)))
    (fun _ => rfl) hoX
  exact ⟨h2.isDiagramOf hr hoZ h1, h1.isDiagramOf hr hoZ h2⟩

/-- **An oriented third move keeps the links.** -/
theorem isDiagramOf_iff_of_flipsAtCarrying {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (hover : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    (h : D.FlipsAtCarrying a b c D' o.out o'.out) {j : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) j} :
    D'.IsDiagramOf o' L ↔ D.IsDiagramOf o L := by
  let f : ZMod 3 → D.Dart := ![a, b, c]
  have hf : IsFace f := ⟨fun i j hij => by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij hab
      | exact absurd hij hbc
      | exact absurd hij hac
      | exact absurd hij.symm hab
      | exact absurd hij.symm hbc
      | exact absurd hij.symm hac, fun i => by
    fin_cases i
    exacts [h₁, h₂, h₃]⟩
  let oX : (D.flipTriangle a b c).Orientation := o.conjEdge _ (o.out_trianglePerm h₁ h₂ h₃)
  have hiso : IsoCarrying (D.flipTriangle a b c) D' oX.out o'.out :=
    (flipsAtCarrying_iff_isoCarrying hab hbc hac h₁ h₂ h₃ _ _).1 h
  have key : (D.flipTriangle a b c).IsDiagramOf oX L ↔ D.IsDiagramOf o L :=
    isDiagramOf_flipTriangle_iff hf hover fun _ => rfl
  exact ⟨fun hL => key.1 (hL.of_isoCarrying hiso.symm), fun hL => (key.2 hL).of_isoCarrying hiso⟩

end Checks.CodeMoves
