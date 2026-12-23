/-
The tops of the auxiliary family with the meridian and with the longitude.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxTables
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTopThird

/-!
# The tops without the middle family

The auxiliary family has with the meridian and with the longitude one crossing on the torus and
two in every band.  The tops take the upper one in every band.  With the third top they are the
vertices of the small triangles of these three families.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.auxTopFirst`, `auxTopThird`: the two tuples.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.auxTopFirst_mem`, `auxTopThird_mem`: they are generators.
-/

open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The top of the auxiliary family and the meridian. -/
def auxTopFirst (ε : ℝ) : SymmetricProductSpace S (t + 1) :=
  F.auxTuple ε 0 1 (fun _ => true) (F.squeezedTorus ε (auxMeetCoord 0 1))

/-- The top of the auxiliary family and the longitude. -/
def auxTopThird (ε : ℝ) : SymmetricProductSpace S (t + 1) :=
  F.auxTuple ε 0 3 (fun _ => true) (F.squeezedTorus ε (auxMeetCoord 0 3))

/-- **The top with the meridian is a generator.** -/
theorem auxTopFirst_mem (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius) :
    F.auxTopFirst ε ∈ HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 0) ∩
      HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 1) :=
  F.auxTuple_mem hε hε' _ ((F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2 (Or.inl rfl))

/-- **The top with the longitude is a generator.** -/
theorem auxTopThird_mem (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius) :
    F.auxTopThird ε ∈ HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 0) ∩
      HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 3) :=
  F.auxTuple_mem hε hε' _ ((F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2 (Or.inl rfl))

/-- The third top is one of the auxiliary quadruple. -/
theorem topThird_mem_auxFamilies (hε : 0 < ε) (hε' : ε ≤ 1) :
    F.topThird ∈ HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 1) ∩
      HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 3) :=
  F.topThird_mem ε

end FloerAnalysis.Surgery.TriangleFrame

end
