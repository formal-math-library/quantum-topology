import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Link

/-!
# The bands of the strata of a fibre

Where the radial coordinate of codimension `i' + 1` is below the width of the collar, a stratum of
a fibre is kept by the moves of this coordinate and projects onto the deeper stratum, on points
and on vectors.

## Main results

* `CobordismSingularities.StrataSmoothing.linkVectors_band`
-/

open Set Bundle HigherBord

namespace CobordismSingularities.StrataSmoothing

variable {n k : ℕ}

/-- In the band of the collar a point of a stratum of a fibre lies over the deeper stratum, stays
in the stratum when its radial coordinate moves, and every vector of the deeper stratum below it
is the projection of one of its vectors. -/
theorem linkVectors_band (X : StructuredShape n k) (hX : ∀ i α, X.IsLinkFibre i α)
    (hk : k ≤ n) {i : Fin k} {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)}
    {α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber} {ε : ℝ}
    (hε : (X.truncate i i.isLt.le).IsCollared i' j (fun _ ↦ ε) (X.frameCylinder i α i'.succ)
      (X.frameCylinder i α (j.castLE (Nat.succ_le_succ i'.isLt.le))) (X.frameWalls i α i' j))
    {e : ℕ → ℝ}
    (he : (α.proj, (e, (0 : ℕ → ℝ))) ∈
      X.linkVectors i (j.castLE (Nat.succ_le_succ i'.isLt.le)))
    (hr : e (radialCoord i i') < ε) :
    (α.proj, ((stratumCoords i ((i' : ℕ) + 1)).indicator e, (0 : ℕ → ℝ))) ∈
        X.linkVectors i i'.succ ∧
      (∀ a, 0 ≤ a → a < ε → (α.proj, (Function.update e (radialCoord i i') a, (0 : ℕ → ℝ))) ∈
        X.linkVectors i (j.castLE (Nat.succ_le_succ i'.isLt.le))) ∧
      ∀ u', (α.proj, ((stratumCoords i ((i' : ℕ) + 1)).indicator e, u')) ∈
          X.linkVectors i i'.succ →
        ∃ u, (α.proj, (e, u)) ∈ X.linkVectors i (j.castLE (Nat.succ_le_succ i'.isLt.le)) ∧
          (stratumCoords i ((i' : ℕ) + 1)).indicator u = u' := by
  have h := hX i α
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  set A := stratumCoords (i : ℕ) ((i' : ℕ) + 1)
  set p := radialCoord (i : ℕ) (i' : ℕ)
  set t := Collar.sliceTime n (i : ℕ)
  obtain ⟨z, hz, hz1⟩ := (Extend.mem_linkVectors_iff_slice h s _).1 he
  obtain ⟨ι, hW, -, -, hproj, hpoint, -, -⟩ := h.2.2.1 i' j 0
  have hzp : z.1.1.1 p < ε := by rw [hz1]; exact hr
  obtain ⟨zS, hzS, zE, hzE, pw, hpw, a, b, ha, hb, h1, h2, -⟩ := (hε z hzp).1 hz
  change X.frameWalls i α i' j = _ at hW
  rw [hW] at hpw
  obtain ⟨d, hd, hde⟩ := hpw
  obtain ⟨hd1, hd2⟩ := Prod.mk.inj hde
  subst hd1 hd2
  obtain ⟨hpt, hvec, hp0, -⟩ := hproj _ hd
  dsimp only at hpt hvec hp0
  have hApt : ∀ c : ℝ, A.indicator (Pi.single p c : ℕ → ℝ) = 0 := fun c ↦ by
    funext q
    rcases eq_or_ne q p with rfl | hq
    · refine Set.indicator_of_notMem ?_ _
      show radialCoord (i : ℕ) (i' : ℕ) ∉ stratumCoords (i : ℕ) ((i' : ℕ) + 1)
      unfold radialCoord stratumCoords
      rintro (hl | ⟨hl, -⟩) <;> omega
    · simp [hq]
  have hsum : ∀ (c : ℝ) (v : ℕ → ℝ), A.indicator (Pi.single p c + v) = A.indicator v :=
    fun c v ↦ by rw [Set.indicator_add', hApt, zero_add]
  rw [hz1] at h1 h2
  have he1 : e = Pi.single p a + (ι (zS.1, zE.1.1)).1 := congrArg Prod.fst h1
  have ht : zS.1.1.2 = (t, s) := (congrArg Prod.snd h1).symm
  have hv1 : (0 : ℕ → ℝ) = Pi.single p b + (ι (zS.1, zE.1.1)).2 := congrArg Prod.fst h2
  have hv2 : zS.1.2.2 = 0 := (congrArg Prod.snd h2).symm
  have hindi : A.indicator e = zS.1.1.1 := by rw [he1, hsum]; exact hpt
  have hindv : zS.1.2.1 = 0 := by rw [← hvec, ← hsum b, ← hv1]; exact Set.indicator_zero' _
  have hS1 : (zS.1 : TotalInf n 0 × ((ℕ → ℝ) × (Fin n → ℝ))) =
      ((A.indicator e, (t, s)), ((0 : ℕ → ℝ), 0)) :=
    Prod.ext (Prod.ext hindi.symm ht) (Prod.ext hindv hv2)
  refine ⟨(Extend.mem_linkVectors_iff_slice h s _).2 ⟨zS, hzS, hS1⟩, fun a' ha0 ha ↦ ?_,
    fun u' hu' ↦ ?_⟩
  · have hupd : Function.update e p a' = Pi.single p a' + (ι (zS.1, zE.1.1)).1 := by
      funext q
      rcases eq_or_ne q p with rfl | hq
      · simp [hp0, p]
      · rw [Function.update_of_ne hq, he1]
        simp [hq]
    refine (Extend.mem_linkVectors_iff_slice h s _).2
      ⟨(((Function.update e p a', (t, s)), ((0 : ℕ → ℝ), 0)), zE.2),
        (hε _ (by simpa [p] using ha)).2 ⟨zS, hzS, zE, hzE, ι (zS.1, zE.1.1), ?_, a', b, ha0, hb,
          ?_, ?_, rfl⟩, rfl⟩
    · rw [hW]
      exact ⟨_, hd, rfl⟩
    · exact Prod.ext hupd ht.symm
    · exact Prod.ext hv1 hv2.symm
  · obtain ⟨z2, hz2, hz2e⟩ := (Extend.mem_linkVectors_iff_slice h s _).1 hu'
    have hlab : z2.2.proj = zS.2.proj :=
      Extend.proj_eq (h.1 i'.succ) (0 : Fin 1) hz2 hzS (by rw [hz2e, hS1])
    have hlabE : zE.1.2.2.proj = zS.2.proj := by rw [hb]
    obtain ⟨v2, hv2E⟩ := (Extend.isRegularLink_of_isLinkFibre
      (show ((i'.castLE i.isLt.le : Fin k) : ℕ) < n from (i'.castLE i.isLt.le).isLt.trans_le hk)
      (hX _) j).full zE hzE 0 z2.2 (hlab.trans hlabE.symm)
    have hd2 : (z2.1, zE.1.1) ∈ (X.truncate i i.isLt.le).wallDomain i' j
        (X.frameCylinder i α i'.succ) :=
      ⟨z2, hz2, zE, hzE, hlabE.trans hlab.symm, rfl⟩
    obtain ⟨-, hvec2, -, -⟩ := hproj _ hd2
    dsimp only at hvec2
    have hpe : (ι (z2.1, zE.1.1)).1 = (ι (zS.1, zE.1.1)).1 :=
      hpoint _ hd2 _ hd (by rw [hz2e, hS1]) rfl
    refine ⟨(ι (z2.1, zE.1.1)).2, (Extend.mem_linkVectors_iff_slice h s _).2
      ⟨(((e, (t, s)), ((ι (z2.1, zE.1.1)).2, 0)), v2),
        (hε _ hr).2 ⟨z2, hz2, ((zE.1.1, (0, z2.2)), v2), hv2E, ι (z2.1, zE.1.1), ?_, a, 0, ?_,
          rfl, ?_, ?_, rfl⟩, rfl⟩, ?_⟩
    · rw [hW]
      exact ⟨_, hd2, rfl⟩
    · exact ha
    · exact Prod.ext (by rw [hpe]; exact he1) (congrArg (fun y => y.1.2) hz2e).symm
    · exact Prod.ext (by simp) (congrArg (fun y => y.2.2) hz2e).symm
    · rw [hvec2]
      exact congrArg (fun y => y.2.1) hz2e

end CobordismSingularities.StrataSmoothing
