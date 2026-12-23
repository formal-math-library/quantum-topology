import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent
import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups

noncomputable section

universe u

open CategoryTheory Limits Opposite TopPair OnePoint unitInterval

namespace TopPair

/-- The cube pair `(Iᵈ, ∂Iᵈ)` in universe `u`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 293, prose.
Catalogue: ht-con-tmf-degree. -/
def ofCube (d : ℕ) : TopPair.{u} :=
  ofSubset (X := TopCat.of (ULift.{u} (Fin d → I))) {x | x.down ∈ Cube.boundary (Fin d)}

/-- The based sphere `(Sᵐ, ∞)`, `Sᵐ = OnePoint ℝᵐ`, in universe `u`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 293, prose.
Catalogue: ht-con-tmf-degree. -/
def ofSphere (m : ℕ) : TopPair.{u} :=
  ofSubset (X := TopCat.of (ULift.{u} (sphere m))) {⟨∞⟩}

/-- `q : Iᵈ → Sᵐ` with `q(∂Iᵈ) = ∞` as a map of pairs `(Iᵈ, ∂Iᵈ) → (Sᵐ, ∞)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 293, prose.
Catalogue: ht-con-tmf-degree. -/
def ofGenLoop {d m : ℕ} (q : GenLoop (Fin d) (sphere m) ∞) : ofCube.{u} d ⟶ ofSphere.{u} m :=
  ofHom (TopCat.ofHom ⟨fun x => ⟨q x.down⟩, continuous_uliftUp.comp
      (q.1.continuous.comp continuous_uliftDown)⟩)
    (TopCat.ofHom ⟨fun x => ⟨⟨q x.1.down⟩, congrArg ULift.up (GenLoop.boundary q _ x.2)⟩,
      (continuous_uliftUp.comp (q.1.continuous.comp
        (continuous_uliftDown.comp continuous_subtype_val))).subtype_mk _⟩) (by ext; rfl)

/-- The map of pairs `(I⁰, ∂I⁰) = (∗, ∅) → (∗, ∅)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 293, prose.
Catalogue: ht-con-tmf-degree. -/
def cubeZeroToPoint : ofCube.{u} 0 ⟶ incl.obj (TopCat.of PUnit.{u + 1}) :=
  ofHom (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩)
    (TopCat.ofHom ⟨fun x => False.elim (x.2.elim fun i _ => i.elim0), by
      refine continuous_def.2 fun _ _ => ?_
      convert isOpen_univ
      exact Set.eq_univ_of_forall fun x => False.elim (x.2.elim fun i _ => i.elim0)⟩)
    (by ext x; exact False.elim (x.2.elim fun i _ => i.elim0))

/-- The pair `(∂I^{d+1}, Λ)`, `Λ` the points of `∂I^{d+1}` with a coordinate `0` or a coordinate
other than the last equal to `1`: the boundary less the open top face.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 293, prose.
Catalogue: ht-con-tmf-degree. -/
def boundaryPair (d : ℕ) : TopPair.{u} :=
  ofSubset (X := (ofCube.{u} (d + 1)).snd)
    {y | ∃ i, y.1.down i = 0 ∨ (y.1.down i = 1 ∧ i ≠ Fin.last d)}

/-- The top face `x ↦ (x, 1)` as a map of pairs `(Iᵈ, ∂Iᵈ) → (∂I^{d+1}, Λ)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 293, prose.
Catalogue: ht-con-tmf-degree. -/
def topFace (d : ℕ) : ofCube.{u} d ⟶ boundaryPair.{u} d :=
  ofHom (TopCat.ofHom ⟨fun x => ⟨⟨Fin.snoc (α := fun _ => I) x.down 1⟩, Fin.last d,
      Or.inr (Fin.snoc_last (α := fun _ => I) _ _)⟩, by
        refine Continuous.subtype_mk ?_ _
        exact continuous_uliftUp.comp
          (Continuous.finSnoc (A := fun _ => I) continuous_uliftDown continuous_const)⟩)
    (TopCat.ofHom ⟨fun x => ⟨⟨⟨Fin.snoc (α := fun _ => I) x.1.down 1⟩, Fin.last d,
        Or.inr (Fin.snoc_last (α := fun _ => I) _ _)⟩,
        x.2.elim fun i hi => ⟨i.castSucc, by
          simpa only [Fin.snoc_castSucc, ne_eq, Fin.castSucc_ne_last, not_false_eq_true,
            and_true] using hi⟩⟩, by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_uliftUp.comp
          (Continuous.finSnoc (A := fun _ => I) (continuous_uliftDown.comp continuous_subtype_val)
            continuous_const)⟩)
    (by ext; rfl)

end TopPair

namespace MultiplicativeCohomologyTheory

variable (E : MultiplicativeCohomologyTheory.{u})

/-- The coefficient group `Eⁿ(∗)`; for the theory of a ring spectrum, `π_{-n}`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 293, prose.
Catalogue: ht-con-tmf-degree. -/
abbrev coeff (n : ℤ) : Type u := E.H n (TopCat.of PUnit.{u + 1})

/-- The degree `πˢ_l → E^{-l}(∗)` induced by the unit `S⁰ → E`, with the suspension isomorphisms
`σ : Eⁿ(∗) ≅ Eᵏ(Iᵈ, ∂Iᵈ)` (`n + d = k`) and the classes `ι_m = σ_m 1 ∈ Eᵐ(Sᵐ, ∞)` that define it.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 293, prose.
Catalogue: ht-con-tmf-degree. -/
structure UnitDegree where
  /-- The suspension isomorphism `σ_d : Eⁿ(∗) ≅ Eᵏ(Iᵈ, ∂Iᵈ)`, `n + d = k`. -/
  susp (n k : ℤ) (d : ℕ) (h : n + d = k) : E.coeff n ≃+ (E.A k).obj (op (ofCube.{u} d))
  /-- `σ₀` is pullback along `(I⁰, ∂I⁰) → (∗, ∅)`. -/
  susp_zero (n : ℤ) (h : n + (0 : ℕ) = n) (x : E.coeff n) :
    susp n n 0 h x = ((E.A n).map cubeZeroToPoint.op).hom x
  /-- `σ_{d+1} x = δ (z|∂I^{d+1})` for any `z ∈ Eᵏ(∂I^{d+1}, Λ)` restricting to `σ_d x` on the
  top face. -/
  susp_succ (n k : ℤ) (d : ℕ) (h : n + d = k) (h' : n + (d + 1 : ℕ) = k + 1) (x : E.coeff n)
    (z : (E.A k).obj (op (boundaryPair.{u} d)))
    (hz : ((E.A k).map (topFace d).op).hom z = susp n k d h x) :
    susp n (k + 1) (d + 1) h' x =
      ((E.δ k).app (op (ofCube (d + 1)))).hom (((E.A k).map (j (boundaryPair d)).op).hom z)
  /-- The class `ι_m ∈ Eᵐ(Sᵐ, ∞)`. -/
  sphereClass (m : ℕ) : (E.A m).obj (op (ofSphere.{u} m))
  /-- `ι_m` pulls back to `σ_m 1` along every collapse `t ↦ (φᵢ tᵢ)ᵢ` with each `φᵢ` an increasing
  bijection `(0, 1) → ℝ`. -/
  sphereClass_collapse (m : ℕ) (h : (0 : ℤ) + m = m) (c : GenLoop (Fin m) (sphere m) ∞)
    (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, StrictMonoOn (φ i) (Set.Ioo 0 1) ∧
      φ i '' Set.Ioo 0 1 = Set.univ)
    (hc : ∀ t : Fin m → I, (∀ i, (t i : ℝ) ∈ Set.Ioo 0 1) →
      c t = ((fun i => φ i (t i) : Fin m → ℝ) : sphere m)) :
    ((E.A m).map (ofGenLoop c).op).hom (sphereClass m) = susp 0 m m h (E.one _)
  /-- The degree `πˢ_l → E^{-l}(∗)`. -/
  deg (l : ℤ) : SymmetricSpectrum.stableStem l →+ E.coeff (-l)
  /-- On `[q]`, `q : (I^{l+m}, ∂) → (Sᵐ, ∞)`, the degree is `σ⁻¹ (q^* ι_m)`. -/
  deg_class (l : ℤ) (j : ℕ) (h : -l + (l.toNat + j + 2 : ℕ) = ((-l).toNat + j + 2 : ℕ))
    (q : GenLoop (Fin (l.toNat + j + 2)) (sphere ((-l).toNat + j + 2)) ∞) :
    deg l (colimit.ι (SymmetricSpectrum.stableStemLevels l) j (Additive.ofMul ⟦q⟧)) =
      (susp _ _ _ h).symm (((E.A _).map (ofGenLoop q).op).hom (sphereClass _))

end MultiplicativeCohomologyTheory

namespace EInfinityModel

variable {M : EInfinityModel.{u}} {Tmf : M.W.Localization}

/-- The tmf-degree data: the unit-induced degree of the theory underlying connective
`tmf = τ≥0 Tmf`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 293, prose.
Catalogue: ht-con-tmf-degree. -/
abbrev TMFDegree (tmf : M.ConnectiveTMF Tmf) : Type _ :=
  (M.forgetLocalized.obj tmf.obj).UnitDegree

/-- The tmf-degree `πˢ_l → π_l tmf` in stem `l`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 293, prose.
Catalogue: ht-con-tmf-degree. -/
def tmfDegree {tmf : M.ConnectiveTMF Tmf} (D : TMFDegree tmf) (l : ℤ) :
    SymmetricSpectrum.stableStem l →+ (M.homotopyGroup l).obj tmf.obj :=
  D.deg l

end EInfinityModel
