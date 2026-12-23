import Canon.Lemmas.ComplementaryLemmas.Crystalline.Comparison

/-!
# The Frobenius on the first cohomology of the structure sheaf

The first crystalline cohomology of `X` maps to the first cohomology of the structure sheaf, through
the de Rham cohomology of `X`. There the Frobenius acts by `p`-th powers of functions.

## Main definitions

* `ComplementaryLemmas.Crystalline.powerOne`: the `p`-th powers of functions on the first cohomology of the
  structure sheaf.

## Main results

* `ComplementaryLemmas.Crystalline.IsComparison.toCechCohomologyOne_frobeniusOne`: the comparison with de
  Rham cohomology takes the Frobenius to the `p`-th powers of functions.
-/

universe u

open CategoryTheory AlgebraicGeometry AbelianScheme KaehlerDifferential

noncomputable section

namespace ComplementaryLemmas.Crystalline

open DeRham Thickening

attribute [local instance] sectionsAlgebra

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]

section Cech

variable (X : Over (Spec (.of k))) {ι : Type*} (U : ι → X.left.Opens)

/-- Restriction of functions commutes with `p`-th powers. -/
theorem restrictSections_powHom {V V' : X.left.Opens} (h : V' ≤ V) (a : Γ(X.left, V)) :
    restrictSections X h (powHom (k := k) p _ a) = powHom (k := k) p _ (restrictSections X h a) :=
  map_pow _ a p

/-- The `p`-th powers of a cocycle of functions. -/
def powerCocycles : LinearMap.ker (cechOne X U) →ₛₗ[_root_.frobenius k p]
    LinearMap.ker (cechOne X U) where
  toFun f := ⟨fun i j => powHom (k := k) p _ (f.1 i j), LinearMap.mem_ker.2 <| funext fun i =>
    funext fun j => funext fun l => by
      have h := congrArg (powHom (k := k) p _)
        (congrFun (congrFun (congrFun (LinearMap.mem_ker.1 f.2) i) j) l)
      change restrictSections X _ _ - restrictSections X _ _ + restrictSections X _ _ = 0
      rw [restrictSections_powHom, restrictSections_powHom, restrictSections_powHom, ← map_sub,
        ← map_add]
      exact h.trans (map_zero _)⟩
  map_add' f g := Subtype.ext <| funext fun i => funext fun j => map_add _ _ _
  map_smul' c f := Subtype.ext <| funext fun i => funext fun j => by
    change (c • f.1 i j) ^ p = (c ^ p) • (f.1 i j ^ p)
    exact smul_pow c (f.1 i j) p

/-- The `p`-th powers of functions, on the first cohomology of the structure sheaf. -/
def powerOne : CechCohomologyOne X U →ₛₗ[_root_.frobenius k p] CechCohomologyOne X U :=
  Submodule.mapQ _ _ (powerCocycles X U) (by
    rintro ⟨_, _⟩ ⟨g, rfl⟩
    refine ⟨fun i => powHom (k := k) p _ (g i), funext fun i => funext fun j => ?_⟩
    change restrictSections X _ _ - restrictSections X _ _ = powHom (k := k) p _ (_ - _)
    rw [restrictSections_powHom, restrictSections_powHom, map_sub])

end Cech

variable [PerfectRing k p] {X : Over (Spec (.of k))}

/-- The Frobenius of an affine open, as a map to its image under the Frobenius of `X`. -/
def powerMap (U : X.left.affineOpens) :
    trivialThickening p U ⟶ (trivialThickening p U).frobenius :=
  show Hom (trivialThickening p U) (trivialThickening p U).frobenius from
  { map := { powHom (k := k) p Γ(X.left, U.1) with
      commutes' c := by
        change algebraMap k Γ(X.left, U.1) (WittVector.constantCoeff c) ^ p =
          algebraMap k Γ(X.left, U.1) (WittVector.constantCoeff (WittVector.frobenius c))
        rw [← map_pow]
        exact congrArg _ (WittVector.coeff_frobenius_charP p c 0).symm }
    residueMap := { powHom (k := k) p Γ(X.left, U.1) with
      commutes' c := (map_pow (algebraMap k Γ(X.left, U.1)) c p).symm }
    comm _ := rfl
    isDPMorphism := by
      refine ⟨Ideal.map_le_iff_le_comap.2 fun a (ha : a = 0) => ?_, fun {n} a (ha : a = 0) => ?_⟩
      · rw [ha]
        exact zero_mem _
      · subst ha
        have h0 := (trivialThickening p U).dpow.dpow_zero (zero_mem _)
        have hn (n : ℕ) (hn : n ≠ 0) := (trivialThickening p U).dpow.dpow_eval_zero hn
        have h1 : powHom (k := k) p Γ(X.left, U.1) 0 = 0 := map_zero _
        rcases eq_or_ne n 0 with rfl | hn'
        · exact ((congrArg _ h1).trans h0).trans
            ((congrArg (powHom (k := k) p Γ(X.left, U.1)) h0).trans (map_one _)).symm
        · exact ((congrArg _ h1).trans (hn n hn')).trans
            ((congrArg (powHom (k := k) p Γ(X.left, U.1)) (hn n hn')).trans h1).symm
    point_comp := rfl }

/-- The Frobenius of affine opens commutes with the inclusions. -/
theorem restriction_powerMap {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    restriction p h ≫ powerMap V = powerMap U ≫ frobeniusMap (restriction p h) :=
  Hom.ext (AlgHom.ext fun a => (restrictSections_powHom X h a).symm)
    (AlgHom.ext fun a => (restrictSections_powHom X h a).symm)

/-- The value of a crystalline cocycle at the Frobenius of an affine open. -/
def powerValue (f : cocycles p X) (U : X.left.affineOpens) : Γ(X.left, U.1) :=
  f.1 _ _ (powerMap U)

/-- The value of a crystalline cocycle at an inclusion of affine opens. -/
def restrictionValue (f : cocycles p X) {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    Γ(X.left, V.1) :=
  f.1 _ _ (restriction p h)

/-- The values of the Frobenius of a crystalline cocycle at the inclusions of affine opens are the
`p`-th powers of the values of the cocycle, up to a coboundary. -/
theorem restrictionValue_frobeniusCocycles (f : cocycles p X) {U V : X.left.affineOpens}
    (h : V.1 ≤ U.1) : restrictionValue (frobeniusCocycles p X f) h =
      powHom (k := k) p _ (restrictionValue f h) + powerValue f V -
        restrictSections X h (powerValue f U) := by
  have h1 := f.2 _ _ _ (restriction p h) (powerMap V)
  rw [restriction_powerMap, f.2] at h1
  exact eq_sub_of_add_eq' h1

/-- The functions of the de Rham value of the Frobenius of a crystalline cocycle. -/
theorem IsDeRhamValue.snd_frobeniusCocycles {f : cocycles p X}
    {c c' : ((U : X.left.affineOpens) → Ω[Γ(X.left, U.1)⁄k]) ×
      ((U V : X.left.affineOpens) → Γ(X.left, U.1 ⊓ V.1))} (h : IsDeRhamValue p f c)
    (h' : IsDeRhamValue p (frobeniusCocycles p X f) c') (U V : X.left.affineOpens) :
    c'.2 U V = powHom (k := k) p _ (c.2 U V) -
      cechZero X (fun U : X.left.affineOpens => U.1) (powerValue f) U V := by
  refine eq_of_restrictSections_eq fun W hW => ?_
  have hU := hW.trans inf_le_left
  have hV := hW.trans inf_le_right
  have h1 : _ = restrictionValue _ hV - restrictionValue _ hU := h'.function U V W hU hV
  have h2 : _ = restrictionValue _ hV - restrictionValue _ hU := h.function U V W hU hV
  rw [restrictionValue_frobeniusCocycles, restrictionValue_frobeniusCocycles] at h1
  rw [h1, map_sub, restrictSections_powHom, h2, map_sub]
  change _ = _ - restrictSections X _ (restrictSections X _ _ - restrictSections X _ _)
  rw [map_sub, restrictSections_comp, restrictSections_comp]
  abel

/-- **The comparison with de Rham cohomology** takes the Frobenius of the first crystalline
cohomology to the `p`-th powers of functions on the first cohomology of the structure sheaf. -/
theorem IsComparison.toCechCohomologyOne_frobeniusOne {r : CohomologyOne p X →
    DeRham.CohomologyOne X fun U : X.left.affineOpens => U.1} (h : IsComparison p r)
    (x : CohomologyOne p X) : toCechCohomologyOne X _ (r (frobeniusOne p X x)) =
      powerOne (p := p) X _ (toCechCohomologyOne X _ (r x)) := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨c, hc, hr⟩ := h f
  obtain ⟨c', hc', hr'⟩ := h (frobeniusCocycles p X f)
  refine (congrArg _ hr').trans (Eq.trans ?_ (congrArg (powerOne (p := p) X _ ∘
    toCechCohomologyOne X _) hr).symm)
  refine sub_eq_zero.1 ((CechCohomologyOne.mk_eq_zero X _ (⟨c'.1.2, _⟩ - powerCocycles X _
    ⟨c.1.2, cechOne_eq_zero_of_mem_ker X _ c.2⟩)).2 ⟨-powerValue f, ?_⟩)
  funext U V
  refine (congrFun (congrFun (map_neg _ _) U) V).trans ?_
  change -_ = c'.1.2 U V - powHom (k := k) p _ (c.1.2 U V)
  rw [hc.snd_frobeniusCocycles hc', sub_sub_cancel_left]

end ComplementaryLemmas.Crystalline
