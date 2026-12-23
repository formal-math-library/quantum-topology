import Canon.AlgebraicGeometry.FarguesFontaine.Ainf
import Canon.AlgebraicGeometry.Perfectoid.PeriodSheaf
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

universe u

open TensorProduct WittVector

noncomputable section

section PeriodRing

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- Fontaine's ring `B_inf = A_inf[1/p] = W(O♭)[1/p]`, with `A_inf = Ainf O p = W(O♭)`. For
`O = O_C` it is the absolute ring; for `O = Ô_X⁺(U)` it is `𝔹_inf(U)`. It is never `0`, since
`p` is not nilpotent in `W(O♭)`.
See more: scholze-padic-hodge-rigid, p. 48, prose, before Theorem 8.4.
Catalogue: nt-not-fontaine-s-period-rings-a-inf-b-inf. -/
abbrev Binf : Type u := Localization.Away (p : Ainf O p)

/-- Fontaine's `θ : B_inf → O[1/p]`, the extension of `θ : W(O♭) → O`, `[x] ↦ x♯`, for `O`
`p`-adically complete; an alias of Mathlib's `fontaineThetaInvertP O p`.
See more: scholze-padic-hodge-rigid, p. 48, prose, before Theorem 8.4.
Catalogue: nt-not-fontaine-s-period-rings-a-inf-b-inf. -/
abbrev Binf.theta [IsAdicComplete (Ideal.span {(p : O)}) O] :
    Binf O p →+* Localization.Away (p : O) :=
  fontaineThetaInvertP O p

end PeriodRing

section PeriodRingW

open PeriodSheaf

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : CompletedPlus R p)]
  {κ : Type u} [CommRing κ] [Algebra (WittVector p κ) (Binf (CompletedPlus R p) p)]
  [Algebra (WittVector p κ) (Completed R p)]

/-- Fontaine's `θ : B_inf(U) → Ô_X(U)` as a map of `W(κ)`-algebras (`hθ`: it is `W(κ)`-linear).
See more: scholze-padic-hodge-rigid, Definition 6.8(ii).
Catalogue: nt-def-structural-infinitesimal-period-sheaf-ob-inf. -/
def Binf.thetaW (hθ : ∀ w : WittVector p κ, Binf.theta (CompletedPlus R p) p (algebraMap _ _ w) =
      algebraMap _ (Completed R p) w) :
    Binf (CompletedPlus R p) p →ₐ[WittVector p κ] Completed R p :=
  { Binf.theta (CompletedPlus R p) p with commutes' := hθ }

end PeriodRingW

namespace PeriodSheaf

section Tilted

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : CompletedPlus R p)]

/-- The tilted completed integral structure sheaf on `U`:
`Ô_{X♭}⁺(U) = lim_Φ Ô_X⁺(U)/p`, the perfection of `Ô_X⁺(U)/p` (equal to `lim_Φ O_X⁺(U)/p`, as
`R/p = R̂/p`); it is the tilt `R♭⁺` of `Û = Spa(R̂, R̂⁺)`.
See more: scholze-padic-hodge-rigid, Definition 5.9.
See more: bms-integral-padic-hodge, Definition 5.4(v).
Catalogue: nt-def-tilted-completed-integral-structure-sheaf-on-xpro-t. -/
abbrev TiltedPlus : Type u := PreTilt (CompletedPlus R p) p

variable (K : Type u) [CommRing K] [Fact ¬IsUnit (p : K)] [Algebra K R]

/-- The map `K♭⁺ → Ô_{X♭}⁺(U)`: the perfection of `K⁺/p → R/p → Ô_X⁺(U)/p`, for `K⁺ → R` the
structure map of `X → Spa(K, K⁺)`.
See more: scholze-padic-hodge-rigid, Definition 5.9.
See more: bms-integral-padic-hodge, Definition 5.4(v).
Catalogue: nt-def-tilted-completed-integral-structure-sheaf-on-xpro-t. -/
def tiltMap : PreTilt K p →+* PreTilt (CompletedPlus R p) p :=
  Perfection.map p (Ideal.quotientMap _ ((algebraMap R (CompletedPlus R p)).comp (algebraMap K R))
    ((Ideal.span_singleton_le_iff_mem _).2 (by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)))

/-- The rational tilted structure sheaf on an affinoid perfectoid `U`:
`Ô_{X♭}(U) = Ô_{X♭}⁺(U) ⊗_{K♭⁺} K♭`, as the localisation of `Ô_{X♭}⁺(U)` at the image of the
non-zero-divisors of `K♭⁺` (`K♭ = Frac K♭⁺` for `K` perfectoid, `K⁺` open and bounded).
See more: scholze-padic-hodge-rigid, Definition 5.9.
See more: bms-integral-padic-hodge, Definition 5.4(v).
Catalogue: nt-def-tilted-completed-integral-structure-sheaf-on-xpro-t. -/
abbrev TiltedCompleted : Type u :=
  Localization ((nonZeroDivisors (PreTilt K p)).map (tiltMap R p K))

end Tilted

section Differentials

variable (S A : Type u) [CommRing S] [CommRing A] [Algebra S A] (ΩX : Type u) [AddCommGroup ΩX]
  [Module S ΩX]

/-- The sheaf of differentials `Ω¹_X = ν^*Ω¹_{X_ét}` of `X_proét` on an affinoid perfectoid `U`,
for `X = Spa(S, S⁺)` smooth affinoid: `Ω¹_X(U) = O_X(U) ⊗_S Ω¹_{X_ét}(X)`, `ΩX = Ω¹_{X_ét}(X)`.
See more: scholze-padic-hodge-rigid, Definition 6.8(i).
Catalogue: nt-def-sheaf-of-relative-differentials-pulled-back-to-the-pro-tale. -/
abbrev ProEtaleOmega : Type u := A ⊗[S] ΩX

/-- The exterior powers `Ω^i_X(U) = ⋀^i_{O_X(U)} Ω¹_X(U)` (`Ω⁰_X = O_X`), as submodules of the
exterior algebra of `Ω¹_X(U)` over `O_X(U)`.
See more: scholze-padic-hodge-rigid, Definition 6.8(i).
Catalogue: nt-def-sheaf-of-relative-differentials-pulled-back-to-the-pro-tale. -/
abbrev proEtaleOmegaPow (i : ℕ) : Submodule A (ExteriorAlgebra A (ProEtaleOmega S A ΩX)) :=
  ⋀[A]^i (ProEtaleOmega S A ΩX)

end Differentials

section Structural

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : CompletedPlus R p)]
  (κ A : Type u) [CommRing κ] [CommRing A] [Algebra (WittVector p κ) A]
  [Algebra (WittVector p κ) (Binf (CompletedPlus R p) p)]

/-- The structural infinitesimal period sheaf on an affinoid perfectoid `U`:
`OB_inf(U) = O_X(U) ⊗_{W(κ)} B_inf(U)`, `B_inf(U) = W(Ô_{X♭}⁺(U))[1/p]`, `κ` the residue field.
See more: scholze-padic-hodge-rigid, Definition 6.8(ii).
Catalogue: nt-def-structural-infinitesimal-period-sheaf-ob-inf. -/
abbrev OBinf : Type u := A ⊗[WittVector p κ] Binf (CompletedPlus R p) p

variable {R p κ A} [Algebra (WittVector p κ) (Completed R p)]

/-- The extension `θ_O : OB_inf(U) → Ô_X(U)` of `θ`, `a ⊗ b ↦ ι(a) θ(b)`, for
`ι : O_X(U) → Ô_X(U)`.
See more: scholze-padic-hodge-rigid, Definition 6.8(ii).
Catalogue: nt-def-structural-infinitesimal-period-sheaf-ob-inf. -/
def OBinf.theta (ι : A →ₐ[WittVector p κ] Completed R p)
    (hθ : ∀ w : WittVector p κ, Binf.theta (CompletedPlus R p) p (algebraMap _ _ w) =
      algebraMap _ (Completed R p) w) :
    A ⊗[WittVector p κ] Binf (CompletedPlus R p) p →ₐ[WittVector p κ] Completed R p :=
  Algebra.TensorProduct.productMap ι (Binf.thetaW hθ)

variable (S : Type u) [CommRing S] [Algebra (WittVector p κ) S] [Algebra S A]
  [IsScalarTower (WittVector p κ) S A] (ΩX : Type u) [AddCommGroup ΩX] [Module S ΩX]

/-- The connection `∇ : OB_inf → OB_inf ⊗_{O_X} Ω¹_X` on an affinoid perfectoid `U`, the
`B_inf`-linear extension of the derivation `d : O_X(U) → Ω¹_X(U)`: `∇(a ⊗ b) = (1 ⊗ b) ⊗ d a`.
The connections of `OB_dR⁺` and `OB_dR` are `connection` and `connectionOBdR`.
See more: scholze-padic-hodge-rigid, Remark 6.9.
Catalogue: nt-con-gauss-manin-type-connection-on-fontaine-s-structural-period. -/
def OBinf.connection (d : Derivation (WittVector p κ) A (ProEtaleOmega S A ΩX)) :
    A ⊗[WittVector p κ] Binf (CompletedPlus R p) p →ₗ[WittVector p κ]
      (A ⊗[WittVector p κ] Binf (CompletedPlus R p) p) ⊗[A] ProEtaleOmega S A ΩX :=
  connectionInfOB d (Binf (CompletedPlus R p) p)

end Structural

end PeriodSheaf
