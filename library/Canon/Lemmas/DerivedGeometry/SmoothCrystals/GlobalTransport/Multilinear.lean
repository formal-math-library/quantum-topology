import Canon.DerivedGeometry.DModuleTuples
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Lifts
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.InfinitesimallyClose
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.OperatorAction

/-!
# Transport of multilinear maps out of D-modules between infinitesimally close morphisms

Let `g` and `h` be infinitesimally close morphisms to a smooth separated scheme `X`. A multilinear
family of sections over `h` out of complexes of D-modules on `X` has a transport, a family over
`g`: on affine opens it is the Taylor expansion of `g` along `h` applied to the arguments. It is
independent of the expansion and determined by these values.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.orbitTuple`: operators applied to the arguments.
* `DerivedGeometry.SmoothCrystals.IsTransport`: the characterisation of the transport.
* `exists_isTransport`, `IsTransport.unique`: existence and uniqueness.
* `DerivedGeometry.SmoothCrystals.transportDegree`: the transport.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (GradedSection DegreeMultilinearMap)
open AlgebraicGeometry.Scheme.Modules (res res_res res_smul)

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {S X : Over (Spec (CommRingCat.of k))}

/-- Pullback of functions along a morphism over `k`, as a map of algebras. -/
def pointMap (g : S ⟶ X) (U : X.left.Opens) (W : S.left.Opens) (hW : W ≤ g.left ⁻¹ᵁ U) :
    Γ(X.left, U) →ₐ[k] Γ(S.left, W) :=
  { (g.left.appLE U W hW).hom with
    commutes' := fun c => by
      change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ U _) ≫
        g.left.appLE U W hW).hom c = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          S.hom.appLE ⊤ W _).hom c
      simp only [Category.assoc, Scheme.Hom.appLE_comp_appLE, Over.w] }

@[simp]
theorem pointMap_apply (g : S ⟶ X) (U : X.left.Opens) (W : S.left.Opens)
    (hW : W ≤ g.left ⁻¹ᵁ U) (r : Γ(X.left, U)) : pointMap g U W hW r = g.left.appLE U W hW r :=
  rfl

/-- Pullback of functions commutes with restriction at the target. -/
theorem pointMap_restrictSections (g : S ⟶ X) {U U' : X.left.Opens} (h : U' ≤ U)
    {W : S.left.Opens} (hW : W ≤ g.left ⁻¹ᵁ U') (r : Γ(X.left, U)) :
    pointMap g U' W hW (restrictSections X h r) =
      pointMap g U W (hW.trans (g.left.preimage_mono h)) r :=
  congr($(Scheme.Hom.map_appLE g.left hW (homOfLE h).op) r)

/-- Pullback of functions commutes with restriction at the source. -/
theorem res_pointMap (g : S ⟶ X) {U : X.left.Opens} {W W' : S.left.Opens} (h : W' ≤ W)
    (hW : W ≤ g.left ⁻¹ᵁ U) (r : Γ(X.left, U)) :
    S.left.presheaf.map (homOfLE h).op (pointMap g U W hW r) =
      pointMap g U W' (h.trans hW) r :=
  congr($(Scheme.Hom.appLE_map g.left hW (homOfLE h).op) r)

variable [Smooth X.hom]

/-- Over a compact open the composite with an infinitesimally close morphism has finite order. -/
theorem pointMap_mem_operators {g h : S ⟶ X} (hgh : InfinitesimallyClose g.left h.left)
    {U : X.left.Opens} (hU : IsAffineOpen U) {W : S.left.Opens} (hW : IsCompact (W : Set S.left))
    (hg : W ≤ g.left ⁻¹ᵁ U) (hh : W ≤ h.left ⁻¹ᵁ U) :
    letI := (pointMap h U W hh).toRingHom.toAlgebra
    haveI : IsScalarTower k Γ(X.left, U) Γ(S.left, W) :=
      IsScalarTower.of_algebraMap_eq fun c => ((pointMap h U W hh).commutes c).symm
    (pointMap g U W hg).toLinearMap ∈ operators k Γ(X.left, U) Γ(S.left, W) := by
  let := (pointMap h U W hh).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(S.left, W) :=
    IsScalarTower.of_algebraMap_eq fun c => ((pointMap h U W hh).commutes c).symm
  have := smooth_functions (k := k) hU
  obtain ⟨n, hn⟩ := exists_pow_span_sub_eq_bot (pointMap h U W hh) (pointMap g U W hg)
    fun r => mem_nilradical.2 (hgh.isNilpotent hW hg hh r)
  exact toLinearMap_mem_operators _ hn

variable {ι : Type}

section Orbit

variable {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {U : X.left.Opens} (hU : IsAffineOpen U)

omit [Smooth X.hom] in
/-- The orbit map of a section of a term of a complex. -/
def termOrbit (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) {m : ℤ}
    (v : Γ(((forgetActionComplex X).obj L).X m, U)) :
    operators k Γ(X.left, U) Γ(X.left, U) →ₗ[Γ(X.left, U)]
      Γ(((forgetActionComplex X).obj L).X m, U) :=
  sectionOrbit hU (L.X m) v

omit [Smooth X.hom] in
/-- The orbit map is additive in the section. -/
theorem termOrbit_add (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    {m : ℤ} (v w : Γ(((forgetActionComplex X).obj L).X m, U))
    (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    termOrbit hU L (v + w) P = termOrbit hU L v P + termOrbit hU L w P :=
  smul_add (M := (differentialOperatorSheaf X).obj.obj (op U)) (A := DSections (L.X m) U) _ v w

omit [Smooth X.hom] in
/-- The orbit map of a multiple. -/
theorem termOrbit_smul (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    {m : ℤ} (r : Γ(X.left, U)) (v : Γ(((forgetActionComplex X).obj L).X m, U))
    (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    termOrbit hU L (r • v) P = termOrbit hU L v
      (composeOperators P (r • ⟨1, (mem_operators _ _ _).2 ⟨0, fun _ _ => rfl⟩⟩)) := by
  refine Eq.trans ?_ (sectionOrbit_sectionOrbit hU (L.X m) v P _)
  refine congrArg (fun t => termOrbit hU L t P) ?_
  exact (congrArg (r • ·) (sectionOrbit_one hU (L.X m) v _).symm).trans
    (map_smul (termOrbit hU L v) r _).symm

/-- Operators applied to homogeneous sections. -/
def orbitTuple (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    (P : ι → operators k Γ(X.left, U) Γ(X.left, U)) (a : ι) :
    GradedSection ((forgetActionComplex X).obj (K a)) U :=
  ⟨(x a).1, termOrbit hU (K a) (x a).2 (P a)⟩

omit [Smooth X.hom] in
theorem orbitTuple_update_operator [DecidableEq ι]
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    (P : ι → operators k Γ(X.left, U) Γ(X.left, U)) (a : ι)
    (v : operators k Γ(X.left, U) Γ(X.left, U)) :
    orbitTuple hU x (Function.update P a v) = Function.update (orbitTuple hU x P) a
      ⟨(x a).1, termOrbit hU (K a) (x a).2 v⟩ :=
  funext fun b => Function.apply_update
    (fun b Q => (⟨(x b).1, termOrbit hU (K b) (x b).2 Q⟩ :
      GradedSection ((forgetActionComplex X).obj (K b)) U)) P a v b

omit [Smooth X.hom] in
theorem orbitTuple_update [DecidableEq ι]
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    (P : ι → operators k Γ(X.left, U) Γ(X.left, U)) (a : ι)
    (z : GradedSection ((forgetActionComplex X).obj (K a)) U) :
    orbitTuple hU (Function.update x a z) P = Function.update (orbitTuple hU x P) a
      ⟨z.1, termOrbit hU (K a) z.2 (P a)⟩ :=
  funext fun b => Function.apply_update
    (fun b (t : GradedSection ((forgetActionComplex X).obj (K b)) U) =>
      (⟨t.1, termOrbit hU (K b) t.2 (P b)⟩ :
        GradedSection ((forgetActionComplex X).obj (K b)) U)) x a z b

omit [Smooth X.hom] in
theorem orbitTuple_orbitTuple (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    (P Q : ι → operators k Γ(X.left, U) Γ(X.left, U)) :
    orbitTuple hU (orbitTuple hU x Q) P =
      orbitTuple hU x fun a => composeOperators (P a) (Q a) :=
  funext fun a => congrArg (Sigma.mk (x a).1)
    (sectionOrbit_sectionOrbit hU ((K a).X (x a).1) (x a).2 (P a) (Q a))

omit [Smooth X.hom] in
theorem restrict_orbitTuple {U' : X.left.Opens} (hU' : IsAffineOpen U') (h : U' ≤ U)
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    (P : ι → operators k Γ(X.left, U) Γ(X.left, U)) :
    (fun a => (orbitTuple hU x P a).restrict (homOfLE h)) =
      orbitTuple hU' (fun a => (x a).restrict (homOfLE h)) fun a =>
        restrictFinite hU hU' h (P a) :=
  funext fun a => congrArg (Sigma.mk (x a).1)
    (restrict_sectionOrbit hU hU' h ((K a).X (x a).1) (x a).2 (P a))

end Orbit

variable [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {g h : S ⟶ X} {G : S.left.Modules} {n : ℤ}

/-- The values of a family on operators applied to given arguments are multilinear in the
operators. -/
def valueMultilinear (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n)
    {U : X.left.Opens} (hU : IsAffineOpen U) {W : S.left.Opens} (hW : W ≤ h.left ⁻¹ᵁ U)
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) :
    letI := Module.compHom Γ(G, W) (pointMap h U W hW).toRingHom
    MultilinearMap Γ(X.left, U) (fun _ : ι => operators k Γ(X.left, U) Γ(X.left, U)) Γ(G, W) :=
  letI := Module.compHom Γ(G, W) (pointMap h U W hW).toRingHom
  { toFun := fun P => G.res hW (φ.app U (orbitTuple hU x P))
    map_update_add' := fun {inst} P a v w => by
      obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
      rw [orbitTuple_update_operator, orbitTuple_update_operator, orbitTuple_update_operator,
        map_add (termOrbit hU (K a) (x a).2), φ.map_add]
      exact map_add (G.presheaf.map (homOfLE hW).op).hom _ _
    map_update_smul' := fun {inst} P a r v => by
      obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
      rw [orbitTuple_update_operator, orbitTuple_update_operator,
        map_smul (termOrbit hU (K a) (x a).2), φ.map_smul, res_smul]
      rfl }

variable {σ τ : Type} [Fintype σ] [Fintype τ]

/-- The value of an expansion on given arguments. -/
def expansionValue (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n)
    {U : X.left.Opens} (hU : IsAffineOpen U) {W : S.left.Opens} (hW : W ≤ h.left ⁻¹ᵁ U)
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) (c : σ → Γ(S.left, W))
    (P : σ → ι → operators k Γ(X.left, U) Γ(X.left, U)) : Γ(G, W) :=
  ∑ i, c i • G.res hW (φ.app U (orbitTuple hU x (P i)))

/-- Expansions of one function have the same value. -/
theorem expansionValue_eq
    (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n)
    {U : X.left.Opens} (hU : IsAffineOpen U) {W : S.left.Opens} (hW : W ≤ h.left ⁻¹ᵁ U)
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    {F : (ι → Γ(X.left, U)) → Γ(S.left, W)}
    {c : σ → Γ(S.left, W)} {P : σ → ι → operators k Γ(X.left, U) Γ(X.left, U)}
    (hP : IsExpansion (pointMap h U W hW) F c P)
    {d : τ → Γ(S.left, W)} {Q : τ → ι → operators k Γ(X.left, U) Γ(X.left, U)}
    (hQ : IsExpansion (pointMap h U W hW) F d Q) :
    expansionValue φ hU hW x c P = expansionValue φ hU hW x d Q := by
  have := smooth_functions (k := k) hU
  exact IsExpansion.sum_smul_eq (pointMap h U W hW) hP hQ (valueMultilinear φ hU hW x)

/-- `ψ` is the transport along `g` of the family `φ` over `h`: on affine opens it is given by
every expansion of products of pullbacks along `g`. -/
def IsTransport (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n)
    (ψ : DegreeMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) G n) : Prop :=
  ∀ (U : X.left.Opens) (hU : IsAffineOpen U) (W : S.left.Opens) (_ : IsAffineOpen W)
    (hg : W ≤ g.left ⁻¹ᵁ U) (hh : W ≤ h.left ⁻¹ᵁ U)
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    (σ : Type) [Fintype σ] (c : σ → Γ(S.left, W))
    (P : σ → ι → operators k Γ(X.left, U) Γ(X.left, U)),
    IsExpansion (pointMap h U W hh) (fun r => ∏ a, pointMap g U W hg (r a)) c P →
      G.res hg (ψ.app U x) = expansionValue φ hU hh x c P

section Value

variable (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n)
  (hgh : InfinitesimallyClose g.left h.left) {U : X.left.Opens} (hU : IsAffineOpen U)
  {W : S.left.Opens} (hW : IsAffineOpen W) (hg : W ≤ g.left ⁻¹ᵁ U)

include hgh hU hW in
/-- The transport has an expansion on affine opens. -/
theorem exists_isExpansion_pointMap :
    ∃ (σ : Type) (_ : Fintype σ) (c : σ → Γ(S.left, W))
      (P : σ → ι → operators k Γ(X.left, U) Γ(X.left, U)),
      IsExpansion (pointMap h U W (hg.trans_eq (hgh.preimage_eq U)))
        (fun r => ∏ a, pointMap g U W hg (r a)) c P := by
  have := smooth_functions (k := k) hU
  exact exists_isExpansion_prod _ (fun _ => (pointMap g U W hg).toLinearMap)
    fun _ => pointMap_mem_operators hgh hU hW.isCompact hg _

/-- The value of the transport on affine opens. -/
def transportValue (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) : Γ(G, W) :=
  let h₁ := exists_isExpansion_pointMap (ι := ι) hgh hU hW hg
  let _ := h₁.choose_spec.choose
  expansionValue φ hU (hg.trans_eq (hgh.preimage_eq U)) x h₁.choose_spec.choose_spec.choose
    h₁.choose_spec.choose_spec.choose_spec.choose

/-- Every expansion computes the value of the transport. -/
theorem transportValue_eq (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    {c : σ → Γ(S.left, W)} {P : σ → ι → operators k Γ(X.left, U) Γ(X.left, U)}
    (hP : IsExpansion (pointMap h U W (hg.trans_eq (hgh.preimage_eq U)))
      (fun r => ∏ a, pointMap g U W hg (r a)) c P) :
    transportValue φ hgh hU hW hg x =
      expansionValue φ hU (hg.trans_eq (hgh.preimage_eq U)) x c P :=
  letI := (exists_isExpansion_pointMap (ι := ι) hgh hU hW hg).choose_spec.choose
  expansionValue_eq φ hU _ x
    (exists_isExpansion_pointMap (ι := ι) hgh hU hW hg).choose_spec.choose_spec.choose_spec.choose_spec
    hP

/-- The value of the transport commutes with restriction. -/
theorem res_transportValue {U' : X.left.Opens} (hU' : IsAffineOpen U') (hUU : U' ≤ U)
    {W' : S.left.Opens} (hW' : IsAffineOpen W') (hWW : W' ≤ W) (hg' : W' ≤ g.left ⁻¹ᵁ U')
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) :
    G.res hWW (transportValue φ hgh hU hW hg x) =
      transportValue φ hgh hU' hW' hg' fun a => (x a).restrict (homOfLE hUU) := by
  have := smooth_functions (k := k) hU
  obtain ⟨σ, _, c, P, hP⟩ := exists_isExpansion_pointMap (ι := ι) hgh hU hW hg
  have hh' : W' ≤ h.left ⁻¹ᵁ U' := hg'.trans_eq (hgh.preimage_eq U')
  have hh := hh'.trans (h.left.preimage_mono hUU)
  have e₁ : G.res hWW (transportValue φ hgh hU hW hg x) =
      expansionValue φ hU hh x (fun i => S.left.presheaf.map (homOfLE hWW).op (c i)) P := by
    rw [transportValue_eq φ hgh hU hW hg x hP]
    refine (map_sum (G.presheaf.map (homOfLE hWW).op).hom _ _).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    exact (res_smul hWW _ _).trans (congrArg _ (res_res _ _ _))
  have hmap : IsExpansion (pointMap h U W' hh)
      (fun r => ∏ a, pointMap g U' W' hg' (restrictSections X hUU (r a)))
      (fun i => S.left.presheaf.map (homOfLE hWW).op (c i)) P := fun r => by
    have h₁ := (hP.map (S.left.presheaf.map (homOfLE hWW).op).hom) r
    simp only [Function.comp_apply, map_prod, res_pointMap] at h₁
    simpa only [pointMap_restrictSections] using h₁
  obtain ⟨τ, _, d, Q, hQ, hQ'⟩ := exists_isExpansion_restrict hU hU' hUU (ι := ι)
    (pointMap h U' W' hh') (pointMap g U' W' hg') (pointMap_mem_operators hgh hU' hW'.isCompact hg' hh')
  have hQ₁ : IsExpansion (pointMap h U W' hh)
      (fun r => ∏ a, pointMap g U' W' hg' (restrictSections X hUU (r a))) d Q := fun r =>
    (hQ r).trans (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (Finset.prod_congr rfl
      fun a _ => pointMap_restrictSections h hUU hh' _))
  rw [e₁, expansionValue_eq φ hU hh x hmap hQ₁, transportValue_eq φ hgh hU' hW' hg' _ hQ']
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  have hnat := congrArg (G.res hh') (φ.naturality hUU (orbitTuple hU x (Q i)))
  rw [res_res, restrict_orbitTuple hU hU' hUU] at hnat
  exact hnat

/-- The value of the transport is additive in each variable. -/
theorem transportValue_add (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) (a : ι)
    (m : ℤ) (v w : Γ(((forgetActionComplex X).obj (K a)).X m, U)) :
    transportValue φ hgh hU hW hg (Function.update x a ⟨m, v + w⟩) =
      transportValue φ hgh hU hW hg (Function.update x a ⟨m, v⟩) +
        transportValue φ hgh hU hW hg (Function.update x a ⟨m, w⟩) := by
  obtain ⟨σ, _, c, P, hP⟩ := exists_isExpansion_pointMap (ι := ι) hgh hU hW hg
  simp only [transportValue_eq φ hgh hU hW hg _ hP, expansionValue, ← Finset.sum_add_distrib,
    orbitTuple_update, ← smul_add]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  refine Eq.trans ?_ (map_add (G.presheaf.map (homOfLE (hg.trans_eq (hgh.preimage_eq U))).op).hom _ _)
  refine congrArg (G.res _) (Eq.trans ?_ (φ.map_add U _ a m _ _))
  exact congrArg (fun t => φ.app U (Function.update (orbitTuple hU x (P i)) a ⟨m, t⟩))
    (termOrbit_add hU (K a) v w _)

/-- The value of the transport is linear along `g` in each variable. -/
theorem transportValue_smul (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    (a : ι) (m : ℤ) (r : Γ(X.left, U)) (v : Γ(((forgetActionComplex X).obj (K a)).X m, U)) :
    transportValue φ hgh hU hW hg (Function.update x a ⟨m, r • v⟩) =
      pointMap g U W hg r • transportValue φ hgh hU hW hg (Function.update x a ⟨m, v⟩) := by
  obtain ⟨σ, _, c, P, hP⟩ := exists_isExpansion_pointMap (ι := ι) hgh hU hW hg
  let one : operators k Γ(X.left, U) Γ(X.left, U) :=
    ⟨1, (mem_operators _ _ _).2 ⟨0, fun _ _ => rfl⟩⟩
  let P' : σ → ι → operators k Γ(X.left, U) Γ(X.left, U) := fun i =>
    Function.update (P i) a (composeOperators (P i a) (r • one))
  have hh := hg.trans_eq (hgh.preimage_eq U)
  have e₁ : ∀ i, orbitTuple hU (Function.update x a ⟨m, r • v⟩) (P i) =
      orbitTuple hU (Function.update x a (⟨m, v⟩ :
        GradedSection ((forgetActionComplex X).obj (K a)) U)) (P' i) := fun i => by
    rw [orbitTuple_update_operator, orbitTuple_update, orbitTuple_update, Function.update_idem,
      termOrbit_smul]
    exact congrArg (Function.update (orbitTuple hU x (P i)) a) (congrArg
      (fun z : GradedSection ((forgetActionComplex X).obj (K a)) U =>
        (⟨z.1, termOrbit hU (K a) z.2 (composeOperators (P i a) (r • one))⟩ :
          GradedSection ((forgetActionComplex X).obj (K a)) U))
      (Function.update_self a (⟨m, v⟩ : GradedSection ((forgetActionComplex X).obj (K a)) U) x)).symm
  have hmul : IsExpansion (pointMap h U W hh)
      (fun s => pointMap g U W hg r * ∏ b, pointMap g U W hg (s b)) c P' := fun s => by
    have hu : ∏ b, pointMap g U W hg (Function.update s a (r * s a) b) =
        pointMap g U W hg r * ∏ b, pointMap g U W hg (s b) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self, map_mul, mul_assoc]
      exact congrArg (fun t => _ * (_ * t)) (Finset.prod_congr rfl fun b hb => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
    refine hu.symm.trans ((hP (Function.update s a (r * s a))).trans
      (Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (Finset.prod_congr rfl fun b _ => ?_)))
    rcases eq_or_ne b a with rfl | hb
    · simp [P', one]
    · simp [P', Function.update_of_ne hb]
  have hc : IsExpansion (pointMap h U W hh)
      (fun s => pointMap g U W hg r * ∏ b, pointMap g U W hg (s b))
      (fun i => pointMap g U W hg r * c i) P := fun s => by
    change _ * _ = _
    rw [show ∏ b, pointMap g U W hg (s b) = _ from hP s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  rw [transportValue_eq φ hgh hU hW hg _ hP, transportValue_eq φ hgh hU hW hg _ hP]
  refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun i _ => by rw [e₁ i])
    (expansionValue_eq φ hU hh _ hmul hc)) ?_
  rw [expansionValue, expansionValue, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _

/-- The value of the transport vanishes outside its degree. -/
theorem transportValue_eq_zero (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U)
    (hx : ∑ a, (x a).1 ≠ n) : transportValue φ hgh hU hW hg x = 0 := by
  obtain ⟨σ, _, c, P, hP⟩ := exists_isExpansion_pointMap (ι := ι) hgh hU hW hg
  rw [transportValue_eq φ hgh hU hW hg x hP]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [φ.app_eq_zero U (orbitTuple hU x (P i)) hx]
  exact (congrArg (_ • ·) (map_zero _)).trans (smul_zero _)

end Value

omit [Smooth X.hom] in
/-- Sections over the preimage of an open are determined on the affine opens over affine opens. -/
theorem eq_of_forall_res_affine (g : S ⟶ X) {U : X.left.Opens} (G : S.left.Modules)
    {s t : Γ(G, g.left ⁻¹ᵁ U)}
    (H : ∀ (U' : X.left.Opens) (_ : IsAffineOpen U') (hU' : U' ≤ U) (W : S.left.Opens)
      (_ : IsAffineOpen W) (hW : W ≤ g.left ⁻¹ᵁ U'),
      G.res (hW.trans (g.left.preimage_mono hU')) s = G.res (hW.trans (g.left.preimage_mono hU')) t) :
    s = t := by
  let F : TopCat.Sheaf Ab S.left := ⟨_, G.isSheaf⟩
  let J := {p : X.left.Opens × S.left.Opens // IsAffineOpen p.1 ∧ p.1 ≤ U ∧ IsAffineOpen p.2 ∧
    p.2 ≤ g.left ⁻¹ᵁ p.1}
  refine F.eq_of_locally_eq' (fun p : J => p.1.2) (g.left ⁻¹ᵁ U)
    (fun p => homOfLE (p.2.2.2.2.trans (g.left.preimage_mono p.2.2.1))) (fun y hy => ?_) s t
    fun p => H _ p.2.1 p.2.2.1 _ p.2.2.2.1 p.2.2.2.2
  obtain ⟨U', hU', hyU', hle⟩ := exists_isAffineOpen_mem_and_subset (x := g.left y) hy
  obtain ⟨W, hW, hyW, hWle⟩ := exists_isAffineOpen_mem_and_subset (x := y)
    (U := g.left ⁻¹ᵁ U') hyU'
  exact Opens.mem_iSup.2 ⟨⟨(U', W), hU', hle, hW, hWle⟩, hyW⟩

/-- The transport is unique. -/
theorem IsTransport.unique (hgh : InfinitesimallyClose g.left h.left)
    {φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n}
    {ψ ψ' : DegreeMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) G n}
    (hψ : IsTransport φ ψ) (hψ' : IsTransport φ ψ') : ψ = ψ' := by
  refine DegreeMultilinearMap.ext (funext₂ fun U x => eq_of_forall_res_affine g G
    fun U' hU' hle W hW hg => ?_)
  have e := congrArg (G.res hg) (ψ.naturality hle x)
  have e' := congrArg (G.res hg) (ψ'.naturality hle x)
  rw [res_res] at e e'
  obtain ⟨σ, _, c, P, hP⟩ := exists_isExpansion_pointMap (ι := ι) hgh hU' hW hg
  rw [e, e', hψ U' hU' W hW hg _ _ σ c P hP, hψ' U' hU' W hW hg _ _ σ c P hP]

variable [IsSeparated X.hom] (hgh : InfinitesimallyClose g.left h.left)
  (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n)

include hgh in
/-- The values of the transport on affine opens glue. -/
theorem existsUnique_transportGlued (U : X.left.Opens)
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) :
    ∃! s : Γ(G, g.left ⁻¹ᵁ U), ∀ (U' : X.left.Opens) (hU' : IsAffineOpen U') (hle : U' ≤ U)
      (W : S.left.Opens) (hW : IsAffineOpen W) (hg : W ≤ g.left ⁻¹ᵁ U'),
      G.res (hg.trans (g.left.preimage_mono hle)) s =
        transportValue φ hgh hU' hW hg fun a => (x a).restrict (homOfLE hle) := by
  have : IsSeparated (Limits.terminal.from X.left) := by
    rw [← Limits.terminal.comp_from X.hom]
    infer_instance
  have : X.left.IsSeparated := ⟨this⟩
  let F : TopCat.Sheaf Ab S.left := ⟨_, G.isSheaf⟩
  let J := {p : X.left.Opens × S.left.Opens // IsAffineOpen p.1 ∧ p.1 ≤ U ∧ IsAffineOpen p.2 ∧
    p.2 ≤ g.left ⁻¹ᵁ p.1}
  obtain ⟨s, hs, huniq⟩ := F.existsUnique_gluing' (fun p : J => p.1.2) (g.left ⁻¹ᵁ U)
    (fun p => homOfLE (p.2.2.2.2.trans (g.left.preimage_mono p.2.2.1)))
    (fun y hy => by
      obtain ⟨U', hU', hyU', hle⟩ := exists_isAffineOpen_mem_and_subset (x := g.left y) hy
      obtain ⟨W, hW, hyW, hWle⟩ := exists_isAffineOpen_mem_and_subset (x := y)
        (U := g.left ⁻¹ᵁ U') hyU'
      exact Opens.mem_iSup.2 ⟨⟨(U', W), hU', hle, hW, hWle⟩, hyW⟩)
    (fun p => transportValue φ hgh p.2.1 p.2.2.2.1 p.2.2.2.2
      fun a => (x a).restrict (homOfLE p.2.2.1))
    fun p q => by
      let T := {T : S.left.Opens // IsAffineOpen T ∧ T ≤ p.1.2 ⊓ q.1.2}
      refine F.eq_of_locally_eq' (fun T : T => T.1) (p.1.2 ⊓ q.1.2) (fun T => homOfLE T.2.2)
        (fun y hy => ?_) _ _ fun T => ?_
      · obtain ⟨W, hW, hyW, hWle⟩ := exists_isAffineOpen_mem_and_subset (x := y)
          (U := p.1.2 ⊓ q.1.2) hy
        exact Opens.mem_iSup.2 ⟨⟨W, hW, hWle⟩, hyW⟩
      · have hT : T.1 ≤ g.left ⁻¹ᵁ (p.1.1 ⊓ q.1.1) :=
          le_inf ((T.2.2.trans inf_le_left).trans p.2.2.2.2)
            ((T.2.2.trans inf_le_right).trans q.2.2.2.2)
        change G.res T.2.2 (G.res inf_le_left (transportValue φ hgh p.2.1 p.2.2.2.1 p.2.2.2.2 _)) =
          G.res T.2.2 (G.res inf_le_right (transportValue φ hgh q.2.1 q.2.2.2.1 q.2.2.2.2 _))
        rw [res_res, res_res,
          res_transportValue φ hgh p.2.1 p.2.2.2.1 p.2.2.2.2 (p.2.1.inf q.2.1) inf_le_left T.2.1
            (T.2.2.trans inf_le_left) hT,
          res_transportValue φ hgh q.2.1 q.2.2.2.1 q.2.2.2.2 (p.2.1.inf q.2.1) inf_le_right T.2.1
            (T.2.2.trans inf_le_right) hT]
        simp only [GradedSection.restrict_restrict]
  exact ⟨s, fun U' hU' hle W hW hg => hs ⟨(U', W), hU', hle, hW, hg⟩,
    fun t ht => huniq t fun p => ht _ p.2.1 p.2.2.1 _ p.2.2.2.1 p.2.2.2.2⟩

/-- The value of the transport on an open. -/
def transportGlued (U : X.left.Opens)
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) : Γ(G, g.left ⁻¹ᵁ U) :=
  (existsUnique_transportGlued hgh φ U x).exists.choose

/-- On affine opens the value of the transport is given by expansions. -/
theorem res_transportGlued {U U' : X.left.Opens} (hU' : IsAffineOpen U') (hle : U' ≤ U)
    {W : S.left.Opens} (hW : IsAffineOpen W) (hg : W ≤ g.left ⁻¹ᵁ U')
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) :
    G.res (hg.trans (g.left.preimage_mono hle)) (transportGlued hgh φ U x) =
      transportValue φ hgh hU' hW hg fun a => (x a).restrict (homOfLE hle) :=
  (existsUnique_transportGlued hgh φ U x).exists.choose_spec U' hU' hle W hW hg

omit [Smooth X.hom] [IsSeparated X.hom] [Fintype ι] [LinearOrder ι] in
theorem restrict_update [DecidableEq ι] {U U' : X.left.Opens} (h : U' ≤ U)
    (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) (a : ι)
    (z : GradedSection ((forgetActionComplex X).obj (K a)) U) :
    (fun b => (Function.update x a z b).restrict (homOfLE h)) =
      Function.update (fun b => (x b).restrict (homOfLE h)) a (z.restrict (homOfLE h)) :=
  funext fun b => Function.apply_update
    (fun b (t : GradedSection ((forgetActionComplex X).obj (K b)) _) => t.restrict (homOfLE h))
    x a z b

include hgh in
/-- The transport exists. -/
theorem exists_isTransport :
    ∃ ψ : DegreeMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) G n,
      IsTransport φ ψ := by
  refine ⟨{
    app := transportGlued hgh φ
    app_eq_zero := fun U x hx => eq_of_forall_res_affine g G fun U' hU' hle W hW hg => ?_
    map_add := fun U x a m v w => eq_of_forall_res_affine g G fun U' hU' hle W hW hg => ?_
    map_smul := fun U x a m r v => eq_of_forall_res_affine g G fun U' hU' hle W hW hg => ?_
    naturality := fun {U V} hle x => eq_of_forall_res_affine g G fun U' hU' hle' W hW hg => ?_ },
    fun U hU W hW hg hh x σ _ c P hP => ?_⟩
  · rw [res_transportGlued hgh φ hU' hle hW hg,
      transportValue_eq_zero φ hgh hU' hW hg _ hx]
    exact (map_zero _).symm
  · refine (res_transportGlued hgh φ hU' hle hW hg _).trans (Eq.trans ?_
      (map_add (G.presheaf.map _).hom _ _).symm)
    refine Eq.trans ?_ (congrArg₂ (· + ·) (res_transportGlued hgh φ hU' hle hW hg _)
      (res_transportGlued hgh φ hU' hle hW hg _)).symm
    rw [restrict_update, restrict_update, restrict_update]
    refine Eq.trans ?_ (transportValue_add φ hgh hU' hW hg _ a m _ _)
    exact congrArg (fun t => transportValue φ hgh hU' hW hg (Function.update _ a ⟨m, t⟩))
      (map_add (((forgetActionComplex X).obj (K a)).X m |>.presheaf.map (homOfLE hle).op).hom v w)
  · rw [res_transportGlued hgh φ hU' hle hW hg, res_smul,
      res_transportGlued hgh φ hU' hle hW hg, restrict_update, restrict_update]
    refine Eq.trans (congrArg
      (fun t => transportValue φ hgh hU' hW hg (Function.update _ a ⟨m, t⟩))
      (res_smul hle r v)) ((transportValue_smul φ hgh hU' hW hg _ a m _ _).trans ?_)
    refine congrArg (· • _) ?_
    rw [Scheme.Hom.app_eq_appLE]
    exact (pointMap_restrictSections g hle hg r).trans
      (congr($(Scheme.Hom.appLE_map g.left le_rfl
        (homOfLE (hg.trans (g.left.preimage_mono hle))).op) r)).symm
  · refine Eq.trans ?_ ((res_transportGlued hgh φ hU' hle' hW hg _).symm)
    rw [res_res, res_transportGlued hgh φ hU' (hle'.trans hle) hW hg]
    simp only [GradedSection.restrict_restrict]
  · refine (res_transportGlued hgh φ hU le_rfl hW hg x).trans ?_
    simp only [GradedSection.restrict_refl]
    exact transportValue_eq φ hgh hU hW hg x hP

/-- The transport of a multilinear family along an infinitesimally close morphism. -/
def transportDegree (hgh : InfinitesimallyClose g.left h.left)
    (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n) :
    DegreeMultilinearMap g.left (fun a => (forgetActionComplex X).obj (K a)) G n :=
  (exists_isTransport hgh φ).choose

/-- The transport is one. -/
theorem isTransport_transportDegree (hgh : InfinitesimallyClose g.left h.left)
    (φ : DegreeMultilinearMap h.left (fun a => (forgetActionComplex X).obj (K a)) G n) :
    IsTransport φ (transportDegree hgh φ) :=
  (exists_isTransport hgh φ).choose_spec

end DerivedGeometry.SmoothCrystals
