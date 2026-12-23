/-
Twists of lifts of modules to a thickening.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.Thickening
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistExternalProduct

/-!
# Twists of lifts of modules

A map `Pt ⟶ σ_* P` gives one of `Pt{m}` to `σ_*(P{m})`.  It is onto and has as kernel the
multiples of a function when the map does, and the sums of all weight parts, on which a twist is
invisible, keep exactness and equality of multiplications.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Comorphism.twistMap`
* `Comorphism.surjective_twistMap`, `Comorphism.exists_map_eq_of_twistMap_eq_zero`
* `smulExact_tot_twist`, `smul_eq_tot_twist`
-/

open CategoryTheory CategoryTheory.Linear

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {X : GradedRingDiagram Q} (m : ℤ)

namespace Comorphism

variable (σ : Comorphism W X) {M : W.Modules} {N : X.Modules} (p : M ⟶ σ.directImage.obj N)

/-- The twist of a map to a direct image, onto the direct image of the twist. -/
def twistMap : (W.twist m).obj M ⟶ σ.directImage.obj ((X.twist m).obj N) :=
  CategoryStruct.comp (Y := (W.twist m).obj (σ.directImage.obj N)) ((W.twist m).map p)
    ((σ.twistImage m).hom.app N)

theorem twistMap_app (B : W.Site) (x : M.obj.obj ((Site.shiftWeight m).obj B)) :
    (σ.twistMap m p).hom.app B x = p.hom.app ((Site.shiftWeight m).obj B) x :=
  rfl

/-- It is onto if the map is. -/
theorem surjective_twistMap (hp : ∀ B, Function.Surjective (p.hom.app B)) (B : W.Site) :
    Function.Surjective ((σ.twistMap m p).hom.app B) :=
  hp ((Site.shiftWeight m).obj B)

/-- It kills only the multiples of a function if the map does. -/
theorem exists_map_eq_of_twistMap_eq_zero {e : ℤ} {f : ∀ U, W.ring U}
    (hf : ∀ (U : P) {j j' : ℤ}, j' + e = j → f U ∈ W.piece U (j - j'))
    (hker : ∀ (U : P) {j j' : ℤ} (hj : j' + e = j) (x : M.obj.obj (⟨U, j⟩ : W.Site)),
      p.hom.app ⟨U, j⟩ x = 0 → ∃ y, M.obj.map
        (Site.homMk (w := j') (A := (⟨U, j⟩ : W.Site)) le_rfl (hf U hj)) y = x)
    (U : P) {j j' : ℤ} (hj : j' + e = j) (x : ((W.twist m).obj M).obj.obj (⟨U, j⟩ : W.Site))
    (hx : (σ.twistMap m p).hom.app ⟨U, j⟩ x = 0) :
    ∃ y, ((W.twist m).obj M).obj.map
      (Site.homMk (w := j') (A := (⟨U, j⟩ : W.Site)) le_rfl (hf U hj)) y = x := by
  obtain ⟨y, hy⟩ := hker U (j := j - m) (j' := j' - m) (by omega) x hx
  have hu : (Site.shiftWeight m).map
      (Site.homMk (w := j') (A := (⟨U, j⟩ : W.Site)) le_rfl (hf U hj)) =
        Site.homMk (w := j' - m) (A := (⟨U, j - m⟩ : W.Site)) le_rfl
          (hf U (show j' - m + e = j - m by omega)) :=
    Subtype.ext (Site.shiftWeight_map_val m (Site.homMk (w := j') (A := (⟨U, j⟩ : W.Site))
      le_rfl (hf U hj)))
  refine ⟨y, ?_⟩
  show M.obj.map ((Site.shiftWeight m).map
    (Site.homMk (w := j') (A := (⟨U, j⟩ : W.Site)) le_rfl (hf U hj))) y = x
  rw [hu]
  exact hy

end Comorphism

variable {M : W.Modules} {U : P}

/-- The sums of all weights of a twist are flat where those of the module are. -/
theorem smulExact_tot_twist {f : W.ring U}
    (h : Function.Exact (fun z : Tot M U => f • z) fun z => f • z) :
    Function.Exact (fun z : Tot ((W.twist m).obj M) U => f • z) fun z => f • z := fun z => by
  obtain ⟨hi, hs⟩ := bijective_shiftTot m M U
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := (h (shiftTot m M U z)).1
      ((shiftTot_act m M U f z).symm.trans ((congrArg (shiftTot m M U) hz).trans (map_zero _)))
    obtain ⟨y', rfl⟩ := hs y
    exact ⟨y', hi ((shiftTot_act m M U f y').trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact hi ((shiftTot_act m M U f _).trans ((congrArg (f • ·) (shiftTot_act m M U f y)).trans
      (((h _).2 ⟨_, rfl⟩).trans (map_zero _).symm)))

/-- Functions that act alike on the sums of all weights do so on those of a twist. -/
theorem smul_eq_tot_twist {f g : W.ring U} (h : ∀ z : Tot M U, f • z = g • z)
    (z : Tot ((W.twist m).obj M) U) : f • z = g • z :=
  (bijective_shiftTot m M U).1 ((shiftTot_act m M U f z).trans
    ((h (shiftTot m M U z)).trans (shiftTot_act m M U g z).symm))

end AlgebraicGeometry.GradedRingDiagram

end
