/-
Naturality of the characteristic class of a principal bundle under maps of bundles over
different bases.
-/
import Canon.Lemmas.FiniteGauge.CharClass

/-!
# Naturality of the characteristic class

Let `P` be a principal bundle over `X`, `Q` a principal bundle over `Y` with the same group, and
`F` a continuous map of the total spaces that commutes with the group and covers a continuous
map `f : Y → X` of the bases (so that `Q` is the pull-back of `P` along `f`).  Then `F` commutes
with monodromy, the transports of `Q` are the transports of `P` along the image paths, and the
characteristic class of `Q` is the pull-back along `f` of the characteristic class of `P`
(`FiniteGauge.PrincipalBundleB.charClass_eq_map`).
-/

universe u v w

open Topology unitInterval

namespace IsCoveringMap

variable {E E' X Y : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [TopologicalSpace Y] {p : E → X} {q : E' → Y}

/-- A continuous map between covering spaces that covers a continuous map of the bases commutes
with monodromy. -/
theorem map_monodromy_of_comp (cov : IsCoveringMap p) (cov' : IsCoveringMap q) {f : Y → X}
    (hf : Continuous f) {F : E' → E} (hF : Continuous F) (hFp : ∀ a, p (F a) = f (q a))
    {y y' : Y} (γ : Path y y') (e : q ⁻¹' {y}) :
    F (cov'.monodromy (Path.Homotopic.Quotient.mk γ) e) =
      cov.monodromy (Path.Homotopic.Quotient.mk (γ.map hf))
        ⟨F e, (hFp e).trans (congrArg f e.2)⟩ := by
  have h0 : (γ : C(I, Y)) 0 = q e := by simpa using e.2.symm
  symm
  rw [cov.monodromy_mk_eq_of_lift (γ.map hf) ⟨F e, (hFp e).trans (congrArg f e.2)⟩
    (Γ := F ∘ cov'.liftPath γ e h0) (hF.comp (cov'.liftPath γ e h0).continuous)
    (fun t => by
      rw [Function.comp_apply, hFp]
      exact congrArg f (congr_fun (cov'.liftPath_lifts γ e h0) t))
    (by simp [cov'.liftPath_zero])]
  rfl

end IsCoveringMap

namespace FiniteGauge

namespace PrincipalBundleB

open AlgebraicTopology MulOpposite

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type w} (P : PrincipalBundleB Γ X) (Q : PrincipalBundleB Γ Y) (f : C(Y, X))
  {F : Q.TotalSpace → P.TotalSpace}

/-- Points chosen in the fibres of a principal bundle lift along a map of bundles that commutes
with the group. -/
theorem exists_section_map (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hFp : ∀ e, P.proj (F e) = f (Q.proj e)) (S : ∀ x, P.proj ⁻¹' {x}) :
    ∃ S' : ∀ y, Q.proj ⁻¹' {y}, ∀ y, F (S' y) = S (f y) := by
  have key : ∀ y, ∃ e : Q.proj ⁻¹' {y}, F e = S (f y) := by
    intro y
    obtain ⟨e₀, he₀⟩ := Q.isQuotientCoveringMap.surjective y
    have hmem : F e₀ ∈ P.proj ⁻¹' {f y} := (hFp e₀).trans (congrArg f he₀)
    refine ⟨⟨P.isQuotientCoveringMap.fiberEquivGroup ⟨F e₀, hmem⟩ (S (f y)) • e₀,
      (Q.isQuotientCoveringMap.map_smul _).trans he₀⟩, ?_⟩
    rw [hFΓ]
    exact P.isQuotientCoveringMap.fiberEquivGroup_smul_self ⟨F e₀, hmem⟩
  exact ⟨fun y => (key y).choose, fun y => (key y).choose_spec⟩

variable (hF : Continuous F) (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
  (hFp : ∀ e, P.proj (F e) = f (Q.proj e)) (S : ∀ x, P.proj ⁻¹' {x})
  (S' : ∀ y, Q.proj ⁻¹' {y}) (hS : ∀ y, F (S' y) = S (f y))

include hF hFΓ hFp hS

/-- A map of principal bundles over a map `f` of the bases that matches the chosen points
carries transports to transports: the transport of the source bundle along a path is the
transport of the target bundle along the image path. -/
theorem transport_map {y y' : Y} (γ : Path y y') :
    Q.transport S' γ = P.transport S (γ.map f.continuous) := by
  symm
  rw [P.transport_eq_iff]
  have h := congrArg F (Q.op_transport_smul_monodromy S' γ)
  rw [hFΓ, hS, IsCoveringMap.map_monodromy_of_comp P.isQuotientCoveringMap.isCoveringMap
    Q.isQuotientCoveringMap.isCoveringMap f.continuous hF hFp γ (S' y)] at h
  have e1 : (⟨F (S' y), (hFp _).trans (congrArg f (S' y).2)⟩ : P.proj ⁻¹' {f y}) = S (f y) :=
    Subtype.ext (hS y)
  rw [e1] at h
  exact h

/-- A map of principal bundles over a map `f` of the bases that matches the chosen points: the
path transport of the source bundle is the pull-back along `f` of that of the target bundle. -/
theorem toPathTransport_eq_comap :
    Q.toPathTransport S' = (P.toPathTransport S).comap f :=
  PathTransport.ext' fun γ => transport_map P Q f hF hFΓ hFp S S' hS γ

/-- A map of principal bundles over a map `f` of the bases that matches the chosen points: the
cochain of the source bundle is the pull-back along `f` of the cochain of the target bundle. -/
theorem charCochain_eq_singularCochainMap [CommGroup A] (ω : Γ → Γ → Γ → A) :
    Q.charCochain S' ω = singularCochainMap ℤ (Additive A) 3 f (P.charCochain S ω) := by
  rw [charCochain_eq_cochain₃, charCochain_eq_cochain₃,
    toPathTransport_eq_comap P Q f hF hFΓ hFp S S' hS, PathTransport.cochain₃_comap]

/-- A map of principal bundles over a map `f` of the bases that matches the chosen points: the
cochain of the source bundle, in every degree, is the pull-back along `f` of the cochain of the
target bundle. -/
theorem transportCochain_eq_singularCochainMap [CommGroup A] {n : ℕ} (ω : (Fin n → Γ) → A) :
    Q.transportCochain S' ω =
      singularCochainMap ℤ (Additive A) n f (P.transportCochain S ω) := by
  rw [transportCochain_eq_cochain, transportCochain_eq_cochain,
    toPathTransport_eq_comap P Q f hF hFΓ hFp S S' hS, PathTransport.cochain_comap]

omit S S' hS

/-- **Naturality of the characteristic class.**  If a continuous map `F` of the total spaces of
two principal bundles commutes with the group and covers the map `f` of the bases, so that the
source bundle is the pull-back of the target bundle along `f`, then the characteristic class of
the source bundle, in every degree, is the pull-back along `f` of the characteristic class of
the target bundle. -/
theorem charClass_eq_map [CommGroup A] {n : ℕ} {ω : (Fin n → Γ) → A}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut A) ω) :
    Q.charClass ω = singularCohomologyB.map ℤ (Additive A) n f (P.charClass ω) := by
  obtain ⟨S⟩ : Nonempty (∀ x, P.proj ⁻¹' {x}) :=
    ⟨fun x => ⟨(P.isQuotientCoveringMap.surjective x).choose,
      (P.isQuotientCoveringMap.surjective x).choose_spec⟩⟩
  obtain ⟨S', hS'⟩ := exists_section_map P Q f hFΓ hFp S
  rw [P.charClass_eq_mk hω S, Q.charClass_eq_mk hω S', singularCohomologyB.map_mk]
  congr 1
  exact Subtype.ext (transportCochain_eq_singularCochainMap P Q f hF hFΓ hFp S S' hS' ω)

end PrincipalBundleB

end FiniteGauge
