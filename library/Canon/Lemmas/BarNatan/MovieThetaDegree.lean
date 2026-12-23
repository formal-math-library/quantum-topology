/-
The degree of the map that a movie of link diagrams induces on the bigraded Khovanov homology.
-/
import Canon.BarNatan.MovieHomology
import Canon.Lemmas.BarNatan.BracketMapDegree
import Canon.Lemmas.BarNatan.HomologyPartDegreeOver
import Canon.Lemmas.BarNatan.KhovanovTQFTOver
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.BarNatan.MovieLocalChainMap
import Canon.Lemmas.BarNatan.MovieRelabelDegree

/-!
# The degree of the map of a movie

The entries of an elementary string interaction are homogeneous, of the degree shift between the
two smoothings plus `0` for a Reidemeister move, `1` for a birth or a death and `-1` for a saddle.
If every step of every movie has homogeneous entries of such a shifted degree `χ`, then the map
that a movie induces on homology carries the classes of one degree to the classes of that degree
raised by the sum of the `χ` of its steps.
-/

open CategoryTheory

namespace BarNatan

attribute [local instance] movieQuiver

/-- **The degree of the entries of an elementary string interaction.**  Every entry, from the
smoothing in a state `t` to the smoothing in a state `u`, is homogeneous; its degree is the
difference of the degree shifts of the two smoothings plus the Euler characteristic of the
interaction: `0` for a Reidemeister move, `1` for the birth and for the death of a circle and
`-1` for a saddle. -/
theorem LocalStep.entry_mem_homogeneous : ∀ {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') (t : L.State) (u : L'.State),
    σ.entry t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u + (σ.rec (motive := fun _ _ _ => ℤ)
        (r1 := fun _ _ => 0) (r1Inv := fun _ _ => 0)
        (r2 := fun _ _ => 0) (r2Inv := fun _ _ => 0)
        (r3 := fun _ _ _ _ => 0) (r3Inv := fun _ _ _ _ => 0)
        (birth := fun _ => 1) (death := fun _ => 1)
        (saddle := fun _ => -1)))
  | _, _, _, .r1 b a, t, u => by
    obtain ⟨E, hE⟩ := LocalStep.exists_localEquiv_r1 b a
    rw [← hE]
    exact (add_zero (LocalEquiv.grade _ t - LocalEquiv.grade _ u)).symm ▸ E.degree t u
  | _, _, _, .r1Inv b a, t, u => by
    obtain ⟨E, hE⟩ := LocalStep.exists_localEquiv_r1Inv b a
    rw [← hE]
    exact (add_zero (LocalEquiv.grade _ t - LocalEquiv.grade _ u)).symm ▸ E.degree t u
  | _, _, _, .r2 a c, t, u => by
    obtain ⟨E, hE⟩ := LocalStep.exists_localEquiv_r2 a c
    rw [← hE]
    exact (add_zero (LocalEquiv.grade _ t - LocalEquiv.grade _ u)).symm ▸ E.degree t u
  | _, _, _, .r2Inv a c, t, u => by
    obtain ⟨E, hE⟩ := LocalStep.exists_localEquiv_r2Inv a c
    rw [← hE]
    exact (add_zero (LocalEquiv.grade _ t - LocalEquiv.grade _ u)).symm ▸ E.degree t u
  | _, _, _, .r3 h a b c, t, u => by
    obtain ⟨E, hE⟩ := LocalStep.exists_localEquiv_r3 h a b c
    rw [← hE]
    exact (add_zero (LocalEquiv.grade _ t - LocalEquiv.grade _ u)).symm ▸ E.degree t u
  | _, _, _, .r3Inv h a b c, t, u => by
    obtain ⟨E, hE⟩ := LocalStep.exists_localEquiv_r3Inv h a b c
    rw [← hE]
    exact (add_zero (LocalEquiv.grade _ t - LocalEquiv.grade _ u)).symm ▸ E.degree t u
  | _, _, _, .birth b, t, u => by
    obtain rfl : t = fun c => c.elim0 := funext fun c => c.elim0
    obtain rfl : u = fun c => c.elim0 := funext fun c => c.elim0
    exact Cob3l.homMk_mem_homogeneous_of_eq _ (by cases b <;> decide +kernel)
  | _, _, _, .death b, t, u => by
    obtain rfl : t = fun c => c.elim0 := funext fun c => c.elim0
    obtain rfl : u = fun c => c.elim0 := funext fun c => c.elim0
    exact Cob3l.homMk_mem_homogeneous_of_eq _ (by cases b <;> decide +kernel)
  | _, _, _, .saddle a, t, u => by
    obtain rfl : t = fun c => c.elim0 := funext fun c => c.elim0
    obtain rfl : u = fun c => c.elim0 := funext fun c => c.elim0
    exact Cob3l.homMk_mem_homogeneous_of_eq _ (by cases a <;> decide +kernel)

/-- **Homogeneous steps give a homogeneous chain map.**  If the entries of every step `σ` are
homogeneous of the shifted degree `χ σ` and `χm` adds up `χ` along movies, then the entries of
the chain map of a movie `m` from `X` to `Y` are homogeneous of degree
`(n₊(X) - n₋(X)) - (n₊(Y) - n₋(Y)) + χm m`. -/
theorem Movie.map_f_mem_homogeneous_of_steps
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (χ : ∀ ⦃X Y : OrientedTangleDiagram []⦄, MovieStep X Y → ℤ)
    (χm : ∀ ⦃X Y : OrientedTangleDiagram []⦄, Movie X Y → ℤ)
    (hnil : ∀ X, χm (Movie.nil X) = 0)
    (hsnoc : ∀ ⦃X Y Z : OrientedTangleDiagram []⦄ (m : Movie X Y) (σ : MovieStep Y Z),
      χm (m.snoc σ) = χm m + χ σ)
    (hstep : ∀ ⦃X Y : OrientedTangleDiagram []⦄ (σ : MovieStep X Y) (a : X.State) (a' : Y.State),
      σ.entry a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
        (LocalEquiv.grade X a - LocalEquiv.grade Y a' + χ σ))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ)
    (p : (((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))).obj.X i).ι)
    (p' : (((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))).obj.X i).ι) :
    ((m.map so).hom.f i) p p' ∈ Cob3l.homogeneous _ _
      ((X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) + χm m) := by
  induction m generalizing i with
  | nil =>
    have h := Kom.id_f_mem_homogeneous
      ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))) i p p'
    have e : (0 : ℤ) = (X.numPositive : ℤ) - X.numNegative -
        ((X.numPositive : ℤ) - X.numNegative) + χm (Movie.nil X) := by
      rw [hnil]
      ring
    exact e ▸ h
  | cons m σ ih =>
    have h := Kom.comp_f_mem_homogeneous (Movie.map so m) (MovieStep.map σ (so _) (so _)) _ _
      (fun i p p' => ih i p p')
      (fun i p p' => bracketMap_f_mem_homogeneous (so _) (so _) σ.entry σ.isChainMap_entry
        (χ σ) (hstep σ) i p p') i p p'
    have e : ∀ x y z u v : ℤ, x - y + u + (y - z + v) = x - z + (u + v) := fun x y z u v => by
      ring
    exact ((e _ _ _ _ _).trans (congrArg _ (hsnoc m σ).symm)) ▸ h

/-- **Homogeneous steps shift the degree on homology.**  Under the same hypotheses the
homomorphism that a movie from `X` to `Y` induces on `Hⁱ` over a commutative ring `R` carries
`H^{i,j}(X)` into `H^{i,j+χm}(Y)`. -/
theorem Movie.homologyMap_mem_of_steps (R : Type) [CommRing R]
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (χ : ∀ ⦃X Y : OrientedTangleDiagram []⦄, MovieStep X Y → ℤ)
    (χm : ∀ ⦃X Y : OrientedTangleDiagram []⦄, Movie X Y → ℤ)
    (hnil : ∀ X, χm (Movie.nil X) = 0)
    (hsnoc : ∀ ⦃X Y Z : OrientedTangleDiagram []⦄ (m : Movie X Y) (σ : MovieStep Y Z),
      χm (m.snoc σ) = χm m + χ σ)
    (hstep : ∀ ⦃X Y : OrientedTangleDiagram []⦄ (σ : MovieStep X Y) (a : X.State) (a' : Y.State),
      σ.entry a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
        (LocalEquiv.grade X a - LocalEquiv.grade Y a' + χ σ))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ)
    (x : (homology (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
      ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩)
    (hx : x ∈ khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j) :
    (Movie.homologyMap (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) so m
      i).hom x ∈ khovanovHomologyPartOver R Y Fin.instLinearOrder (so Y) i (j + χm m) := by
  have h := homologyPartOver_map_le_of_homogeneous R (m.map so) _
    (fun i p p' => Movie.map_f_mem_homogeneous_of_steps so χ χm hnil hsnoc hstep m i p p') i
    (j - (i + X.numPositive - X.numNegative))
  have h2 := h (Submodule.mem_map_of_mem hx)
  have e : j - (i + X.numPositive - X.numNegative) +
      ((X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) + χm m) =
        j + χm m - (i + Y.numPositive - Y.numNegative) := by
    ring
  rw [e] at h2
  exact h2

end BarNatan
