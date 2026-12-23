import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.Multilinear

/-!
# Transport of multilinear maps of complexes

Transport along infinitesimally close morphisms is the identity when the morphisms agree, is
transitive, commutes with maps of modules and with the differentials, so it applies to
multilinear maps of complexes, and it keeps universal ones universal.

## Main definitions and results

* `isTransport_of_forall_exists`: transport can be checked locally on the source.
* `IsTransport.trans`, `IsTransport.postcomp`, `IsTransport.differentialSum`: the properties.
* `DerivedGeometry.SmoothCrystals.transportComplex`: transport of maps of complexes.
* `isUniversal_transportComplex`: universality is kept.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (GradedSection DegreeMultilinearMap ComplexMultilinearMap)
open AlgebraicGeometry.Scheme.Modules (res res_res res_smul res_app)

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {S X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {g g' h : S ⟶ X} {G : S.left.Modules} {n : ℤ}

/-- It is enough that the value of the transport is right near every point. -/
theorem isTransport_of_forall_exists (hgh : InfinitesimallyClose g.left h.left)
    (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n)
    (ψ : DegreeMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) G n)
    (H : ∀ (U : X.left.Opens) (hU : IsAffineOpen U)
      (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) (y : S.left)
      (_ : y ∈ g.left ⁻¹ᵁ U), ∃ (W : S.left.Opens) (hW : IsAffineOpen W) (hg : W ≤ g.left ⁻¹ᵁ U),
        y ∈ W ∧ G.res hg (ψ.app U x) = transportValue φ hgh hU hW hg x) :
    IsTransport φ ψ := by
  intro U hU W hW hg hh x σ _ c P hP
  rw [← transportValue_eq φ hgh hU hW hg x hP]
  choose V hV hgV hyV eV using H U hU x
  let F : TopCat.Sheaf Ab S.left := ⟨_, G.isSheaf⟩
  let J := {T : S.left.Opens // IsAffineOpen T ∧ T ≤ W ∧
    ∃ (y : S.left) (hy : y ∈ g.left ⁻¹ᵁ U), T ≤ V y hy}
  refine F.eq_of_locally_eq' (fun T : J => T.1) W (fun T => homOfLE T.2.2.1) (fun y hy => ?_) _ _
    fun T => ?_
  · obtain ⟨T, hT, hyT, hle⟩ := exists_isAffineOpen_mem_and_subset (x := y)
      (U := W ⊓ V y (hg hy)) ⟨hy, hyV y (hg hy)⟩
    exact Opens.mem_iSup.2 ⟨⟨T, hT, fun z hz => (hle hz).1, y, hg hy, fun z hz => (hle hz).2⟩, hyT⟩
  · obtain ⟨y, hy, hTV⟩ := T.2.2.2
    change G.res T.2.2.1 (G.res hg (ψ.app U x)) = G.res T.2.2.1 (transportValue φ hgh hU hW hg x)
    rw [res_transportValue φ hgh hU hW hg hU le_rfl T.2.1 T.2.2.1 (T.2.2.1.trans hg), res_res,
      ← res_res (hgV y hy) hTV, eV y hy,
      res_transportValue φ hgh hU (hV y hy) (hgV y hy) hU le_rfl T.2.1 hTV (T.2.2.1.trans hg)]

/-- A family is its own transport along the same morphism. -/
theorem isTransport_refl
    (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n) :
    IsTransport φ φ := by
  intro U hU W hW hg hh x σ _ c P hP
  rw [expansionValue_eq φ hU hh x hP (isExpansion_refl (pointMap h U W hh))]
  refine Eq.symm ((Fintype.sum_unique _).trans ((one_smul _ _).trans ?_))
  refine congrArg (fun t => G.res hh (φ.app U t)) (funext fun a => ?_)
  exact congrArg (Sigma.mk (x a).1) (sectionOrbit_one hU ((K a).X (x a).1) (x a).2 _)

/-- Transports compose. -/
theorem IsTransport.trans (hgh : InfinitesimallyClose g.left h.left)
    (hgg' : InfinitesimallyClose g'.left g.left)
    {φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n}
    {ψ : DegreeMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) G n}
    {χ : DegreeMultilinearMap g'.left (fun a => (forgetActionComplex X).obj (K a)) G n}
    (hψ : IsTransport φ ψ) (hχ : IsTransport ψ χ) : IsTransport φ χ := by
  intro U hU W hW hg' hh x σ _ c P hP
  have hg : W ≤ g.left ⁻¹ᵁ U := hg'.trans_eq (hgg'.preimage_eq U)
  obtain ⟨τ, _, d, Q, hQ⟩ := exists_isExpansion_pointMap (ι := ι) hgg' hU hW hg'
  obtain ⟨υ, _, e, R, hR⟩ := exists_isExpansion_pointMap (ι := ι) hgh hU hW hg
  rw [hχ U hU W hW hg' hg x τ d Q hQ, expansionValue_eq φ hU hh x hP (hQ.trans hR),
    expansionValue, expansionValue, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hψ U hU W hW hg hh (orbitTuple hU x (Q i)) υ e R hR, expansionValue, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [orbitTuple_orbitTuple, smul_smul]

omit [Smooth X.hom] in
/-- Transport commutes with maps of modules. -/
theorem IsTransport.postcomp
    {φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n}
    {ψ : DegreeMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) G n}
    (hψ : IsTransport φ ψ) {G' : S.left.Modules} (H : G ⟶ G')
    {φ' : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G' n}
    {ψ' : DegreeMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) G' n}
    (hφ' : ∀ U x, φ'.app U x = H.app (h.left ⁻¹ᵁ U) (φ.app U x))
    (hψ' : ∀ U x, ψ'.app U x = H.app (g.left ⁻¹ᵁ U) (ψ.app U x)) : IsTransport φ' ψ' := by
  intro U hU W hW hg hh x σ _ c P hP
  rw [hψ', res_app, hψ U hU W hW hg hh x σ c P hP, expansionValue, expansionValue, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.Modules.Hom.app_smul, hφ', res_app]

omit [Smooth X.hom] in
/-- Orbit maps commute with the differentials of a complex of D-modules. -/
theorem app_d_termOrbit (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    {U : X.left.Opens} (hU : IsAffineOpen U) (m m' : ℤ)
    (v : Γ(((forgetActionComplex X).obj L).X m, U))
    (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    (((forgetActionComplex X).obj L).d m m').app U (termOrbit hU L v P) =
      termOrbit hU L ((((forgetActionComplex X).obj L).d m m').app U v) P :=
  ((L.d m m').val.app (op U)).hom.map_smul _ _

omit [Smooth X.hom] [Fintype ι] in
/-- Applying operators commutes with differentiating one argument. -/
theorem orbitTuple_update_differential {U : X.left.Opens} (hU : IsAffineOpen U)
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    (P : ι → operators k Γ(X.left, U) Γ(X.left, U)) (a : ι) :
    orbitTuple hU (Function.update x a (x a).differential) P =
      Function.update (orbitTuple hU x P) a (orbitTuple hU x P a).differential := by
  rw [orbitTuple_update]
  exact congrArg (Function.update (orbitTuple hU x P) a)
    (congrArg (Sigma.mk ((x a).1 + 1)) (app_d_termOrbit (K a) hU _ _ _ _).symm)

omit [Smooth X.hom] in
/-- Transport commutes with the alternating sum of values on differentials. -/
theorem IsTransport.differentialSum
    {φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G (n + 1)}
    {ψ : DegreeMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) G (n + 1)}
    (hψ : IsTransport φ ψ) : IsTransport φ.differentialSum ψ.differentialSum := by
  intro U hU W hW hg hh x σ _ c P hP
  refine (map_sum (G.presheaf.map (homOfLE hg).op).hom _ _).trans ?_
  have e : ∀ i, G.res hh (φ.differentialSum.app U (orbitTuple hU x (P i))) =
      ∑ a, (∑ b ∈ Finset.univ.filter (· < a), (x b).1).negOnePow •
        G.res hh (φ.app U (orbitTuple hU (Function.update x a (x a).differential) (P i))) := by
    intro i
    refine (map_sum (G.presheaf.map (homOfLE hh).op).hom _ _).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    rw [orbitTuple_update_differential]
    exact map_zsmul (G.presheaf.map (homOfLE hh).op).hom _ _
  simp only [expansionValue, e, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (map_zsmul (G.presheaf.map (homOfLE hg).op).hom _ _).trans ?_
  rw [show (G.presheaf.map (homOfLE hg).op).hom (ψ.app U (Function.update x a (x a).differential)) =
    expansionValue φ hU hh _ c P from hψ U hU W hW hg hh _ σ c P hP, expansionValue,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ (c i) _

variable [IsSeparated X.hom]

/-- The transport along the same morphism is the family itself. -/
theorem transportDegree_refl (hh : InfinitesimallyClose h.left h.left)
    (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n) :
    transportDegree hh φ = φ :=
  (isTransport_transportDegree hh φ).unique hh (isTransport_refl φ)

/-- The transport of a transport is the transport. -/
theorem transportDegree_transportDegree (hgh : InfinitesimallyClose g.left h.left)
    (hgg' : InfinitesimallyClose g'.left g.left)
    (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n) :
    transportDegree hgg' (transportDegree hgh φ) = transportDegree (hgg'.trans hgh) φ :=
  ((isTransport_transportDegree hgh φ).trans hgh hgg' (isTransport_transportDegree hgg' _)).unique
    (hgg'.trans hgh) (isTransport_transportDegree _ φ)

variable {T : CochainComplex S.left.Modules ℤ}

/-- Transported families satisfy the Leibniz rule of the original ones. -/
theorem leibniz_transportDegree (hgh : InfinitesimallyClose g.left h.left)
    (v : ComplexMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) T)
    (U : X.left.Opens) (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) (n : ℤ) :
    (T.d n (n + 1)).app (g.left ⁻¹ᵁ U) ((transportDegree hgh (.ofMap v n)).app U x) =
      (transportDegree hgh (.ofMap v (n + 1))).differentialSum.app U x := by
  let φ' := v.degreeMap (T.d n (n + 1))
  have hv : φ' = (DegreeMultilinearMap.ofMap v (n + 1)).differentialSum :=
    DegreeMultilinearMap.ext (funext₂ fun U x => v.leibniz U x n)
  let ψ' : DegreeMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a))
      (T.X (n + 1)) n :=
    { app := fun U x => (T.d n (n + 1)).app (g.left ⁻¹ᵁ U)
        ((transportDegree hgh (.ofMap v n)).app U x)
      app_eq_zero := fun U x hx => by
        rw [(transportDegree hgh (.ofMap v n)).app_eq_zero U x hx, map_zero]
      map_add := fun U x a m y z => by
        rw [(transportDegree hgh (.ofMap v n)).map_add, map_add]
      map_smul := fun U x a m r y => by
        rw [(transportDegree hgh (.ofMap v n)).map_smul, Scheme.Modules.Hom.app_smul]
      naturality := fun {U V} hUV x => by
        rw [res_app, (transportDegree hgh (.ofMap v n)).naturality hUV] }
  have h₁ : IsTransport φ' ψ' :=
    (isTransport_transportDegree hgh (.ofMap v n)).postcomp (T.d n (n + 1)) (fun _ _ => rfl)
      fun _ _ => rfl
  rw [hv] at h₁
  exact congrArg (fun ψ => ψ.app U x)
    (h₁.unique hgh (isTransport_transportDegree hgh (.ofMap v (n + 1))).differentialSum)

/-- The transport of a multilinear map of complexes. -/
def transportComplex (hgh : InfinitesimallyClose g.left h.left)
    (v : ComplexMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) T) :
    ComplexMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) T where
  app U x n := (transportDegree hgh (.ofMap v n)).app U x
  app_eq_zero U x n := (transportDegree hgh (.ofMap v n)).app_eq_zero U x
  map_add U x a m y z n := (transportDegree hgh (.ofMap v n)).map_add U x a m y z
  map_smul U x a m r y n := (transportDegree hgh (.ofMap v n)).map_smul U x a m r y
  naturality i x n := (transportDegree hgh (.ofMap v n)).naturality (leOfHom i) x
  leibniz := leibniz_transportDegree hgh v

/-- In each degree the transport of a map of complexes is the transport. -/
theorem isTransport_transportComplex (hgh : InfinitesimallyClose g.left h.left)
    (v : ComplexMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) T) (n : ℤ) :
    IsTransport (DegreeMultilinearMap.ofMap v n) (.ofMap (transportComplex hgh v) n) :=
  isTransport_transportDegree hgh (.ofMap v n)

/-- A map of complexes which is a transport in every degree is the transport. -/
theorem eq_transportComplex (hgh : InfinitesimallyClose g.left h.left)
    {v : ComplexMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) T}
    {w : ComplexMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) T}
    (H : ∀ n, IsTransport (DegreeMultilinearMap.ofMap v n) (.ofMap w n)) :
    w = transportComplex hgh v :=
  ComplexMultilinearMap.ext (funext fun U => funext fun x => funext fun n =>
    congrArg (fun ψ => ψ.app U x) ((H n).unique hgh (isTransport_transportComplex hgh v n)))

/-- The transport along the same morphism is the map itself. -/
theorem transportComplex_refl (hh : InfinitesimallyClose h.left h.left)
    (v : ComplexMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) T) :
    transportComplex hh v = v :=
  (eq_transportComplex hh fun _ => isTransport_refl _).symm

/-- The transport of a transport is the transport. -/
theorem transportComplex_transportComplex (hgh : InfinitesimallyClose g.left h.left)
    (hgg' : InfinitesimallyClose g'.left g.left)
    (v : ComplexMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) T) :
    transportComplex hgg' (transportComplex hgh v) = transportComplex (hgg'.trans hgh) v :=
  eq_transportComplex _ fun n => (isTransport_transportComplex hgh v n).trans hgh hgg'
    (isTransport_transportComplex hgg' _ n)

/-- The transport of a universal map is universal. -/
theorem isUniversal_transportComplex (hgh : InfinitesimallyClose g.left h.left)
    {v : ComplexMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) T}
    (hv : v.IsUniversal) : (transportComplex hgh v).IsUniversal := by
  intro n G φ
  obtain ⟨H, hH, huniq⟩ := hv n G (transportDegree hgh.symm φ)
  have key : ∀ H' : T.X n ⟶ G,
      IsTransport (v.degreeMap H') ((transportComplex hgh v).degreeMap H') := fun H' =>
    (isTransport_transportComplex hgh v n).postcomp H' (fun _ _ => rfl) fun _ _ => rfl
  have hback : IsTransport φ (transportDegree hgh.symm φ) := isTransport_transportDegree _ _
  refine ⟨H, fun U x => ?_, fun H' hH' => huniq H' fun U x => ?_⟩
  · have e : v.degreeMap H = transportDegree hgh.symm φ :=
      DegreeMultilinearMap.ext (funext₂ hH)
    exact congrArg (fun ψ => ψ.app U x)
      (((e ▸ hback).trans hgh.symm hgh (key H)).unique (InfinitesimallyClose.refl _)
        (isTransport_refl φ))
  · have e : (transportComplex hgh v).degreeMap H' = φ :=
      DegreeMultilinearMap.ext (funext₂ hH')
    have hk := key H'
    rw [e] at hk
    exact congrArg (fun ψ => ψ.app U x)
      ((isTransport_refl _).unique (InfinitesimallyClose.refl _) (hk.trans hgh hgh.symm hback))

end DerivedGeometry.SmoothCrystals
