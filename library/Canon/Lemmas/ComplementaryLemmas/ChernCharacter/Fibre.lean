import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle.ChernCharacter
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleFrame
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.CharacterBundle

/-!
# The fibres of a sheaf of modules at complex points

The fibre at a complex point of a module on a scheme is functorial. The fibre of the structure sheaf
is the field of complex numbers, and the value of a regular function is its value. A frame of the
module gives a basis of each fibre.

## Main definitions and results

* `ComplementaryLemmas.ComplexFibre.map`: the map of fibres of a map of modules.
* `ComplementaryLemmas.ComplexFibre.functional`: the linear form of a map to the structure sheaf.
* `ComplementaryLemmas.ComplexFibre.bijective_frame`: frames give bases of the fibres.
* `ComplementaryLemmas.ComplexFibre.finrank_eq`: the dimension of the fibres is the rank.
-/

open CategoryTheory AlgebraicGeometry Scheme ClassicalLanglands.CurveBridge

noncomputable section

namespace ComplementaryLemmas.ComplexFibre

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Algebra k ℂ] {X : Scheme.{0}} {s : X ⟶ Spec (.of k)}
  {E F : X.Modules} (x : X.ValuedPoints s ℂ)

/-- The map of the fibres of a map of modules. -/
def map (φ : E ⟶ F) : ComplexFibre s E x →ₗ[ℂ] ComplexFibre s F x where
  toFun := ((Modules.pullback x.1).map φ).app ⊤
  map_add' := map_add _
  map_smul' _ v := Modules.Hom.app_smul ((Modules.pullback x.1).map φ) _ v

theorem map_value (φ : E ⟶ F) {U : X.Opens} (h : ⊤ ≤ x.1 ⁻¹ᵁ U) (e : Γ(E, U)) :
    map x φ (value h e) = value h (φ.app U e) :=
  Modules.pullbackSection_naturality φ h e

/-- The value of a function in the fibre of the structure sheaf. -/
def unitValue : ComplexFibre s (SheafOfModules.unit X.ringCatSheaf) x →ₗ[ℂ] ℂ where
  toFun v := (Scheme.ΓSpecIso (.of ℂ)).hom ((Modules.pullbackUnitIso x.1).hom.app ⊤ v)
  map_add' v w := (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom
    (map_add ((Modules.pullbackUnitIso x.1).hom.app ⊤).hom v w)).trans
      (map_add (Scheme.ΓSpecIso (.of ℂ)).hom.hom _ _)
  map_smul' a v := by
    refine (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom (Modules.Hom.app_smul
      (Modules.pullbackUnitIso x.1).hom ((Scheme.ΓSpecIso (.of ℂ)).inv a) v)).trans ?_
    refine (map_mul (Scheme.ΓSpecIso (.of ℂ)).hom.hom _ _).trans (congrArg (· * _) ?_)
    exact congrArg (fun f => f.hom a) (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id

theorem unitValue_value {U : X.Opens} (h : ⊤ ≤ x.1 ⁻¹ᵁ U) (f : Γ(X, U)) :
    unitValue x (value (E := SheafOfModules.unit X.ringCatSheaf) h f) =
      ValuedPoints.eval f x h :=
  congrArg (Scheme.ΓSpecIso (.of ℂ)).hom (Modules.pullbackUnitIso_app_pullbackSection x.1 h f)

/-- The linear form on the fibre of a map to the structure sheaf. -/
def functional (φ : E ⟶ SheafOfModules.unit X.ringCatSheaf) : ComplexFibre s E x →ₗ[ℂ] ℂ :=
  unitValue x ∘ₗ map x φ

theorem functional_value (φ : E ⟶ SheafOfModules.unit X.ringCatSheaf) {U : X.Opens}
    (h : ⊤ ≤ x.1 ⁻¹ᵁ U) (e : Γ(E, U)) :
    functional x φ (value h e) = ValuedPoints.eval (R := k) (X := X) (φ.app U e) x h :=
  (congrArg (unitValue x) (map_value x φ h e)).trans (unitValue_value x h _)

/-- The value of a multiple of a section. -/
theorem value_smul {U : X.Opens} (h : ⊤ ≤ x.1 ⁻¹ᵁ U) (f : Γ(X, U)) (e : Γ(E, U)) :
    value h (f • e) = ValuedPoints.eval f x h • value (s := s) h e := by
  refine (Modules.pullbackSection_smul E h f e).trans ?_
  refine congrArg (· • (value h e : Γ((Modules.pullback x.1).obj E, ⊤))) ?_
  exact (congrArg (fun g => g.hom (x.1.appLE U ⊤ h f)) (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id).symm

/-- **Frames give bases of the fibres.** -/
theorem bijective_frame [E.IsQuasicoherent] {r : ℕ} {U : X.Opens} {e : Fin r → Γ(E, U)}
    (he : IsFrame E e) (h : ⊤ ≤ x.1 ⁻¹ᵁ U) :
    Function.Bijective fun a : Fin r → ℂ => ∑ i, a i • value (s := s) h (e i) := by
  have hb : Function.Bijective (Pi.map fun _ : Fin r => (Scheme.ΓSpecIso (.of ℂ)).inv) :=
    .piMap fun _ => ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv
  have hf : (fun a : Fin r → ℂ => ∑ i, a i • value (s := s) h (e i)) =
      frameMap _ _ h ∘ Pi.map fun _ : Fin r => (Scheme.ΓSpecIso (.of ℂ)).inv :=
    funext fun a => Finset.sum_congr rfl fun i _ =>
      congrArg ((Scheme.ΓSpecIso (.of ℂ)).inv (a i) • ·)
        (Modules.res_pullbackSection E le_rfl h (e i)).symm
  exact hf ▸ (he.pullback x.1 ⊤ h).comp hb

/-- **The dimension of the fibres** is the rank. -/
theorem finrank_eq {r : ℕ} (hE : E.IsLocallyFreeOfRank r) :
    Module.finrank ℂ (ComplexFibre s E x) = r := by
  have := hE.isVectorBundle.isQuasicoherent
  obtain ⟨U, hU, e, he⟩ := exists_frame_fin hE (x.1 (IsLocalRing.closedPoint ℂ))
  have h : ⊤ ≤ x.1 ⁻¹ᵁ U := fun y _ => by rwa [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
  let L := Fintype.linearCombination ℂ fun i => value (s := s) h (e i)
  have hL : Function.Bijective L := bijective_frame x he h
  rw [← (LinearEquiv.ofBijective L hL).finrank_eq, Module.finrank_fin_fun]

end ComplementaryLemmas.ComplexFibre
