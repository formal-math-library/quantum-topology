import Canon.Lemmas.ClassicalLanglands.Connection.LiftedField
import Canon.Lemmas.ClassicalLanglands.Connection.TangentTranslate
import Canon.Lemmas.ClassicalLanglands.Mukai.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.Mukai.Translates.Constancy
import Canon.Lemmas.ClassicalLanglands.Mukai.Translates.LogDerivativePullback

/-!
# Families of line bundles with one trivial member are tangent invariant

Let `A` be a separated quasi-compact group scheme over a field and `Y` a separated scheme with
only constant functions. If a line bundle on `A × Y` is trivial on the fibre at one rational
point, then over each affine open of `Y` it has derivatives along the invariant vector fields of
`A`, so there it is invariant under infinitesimal translation.

## Main results

* `ClassicalLanglands.exists_derivative_whiskerLeft`.
* `ClassicalLanglands.isTangentInvariant_whiskerLeft`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry Scheme.Modules Limits

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A Y T : Over (Spec (CommRingCat.of k))}

/-- An affine open as a scheme over the base, with its inclusion. -/
abbrev openInclusion (E : Y.left.Opens) : Over.mk (E.ι ≫ Y.hom) ⟶ Y :=
  Over.homMk E.ι rfl

/-- A product of a separated scheme with a separated scheme over the base is separated. -/
theorem isSeparated_tensor [A.left.IsSeparated] [IsSeparated Y.hom] :
    (A ⊗ Y).left.IsSeparated := by
  refine ⟨?_⟩
  have : IsSeparated (fst A Y).left := by
    rw [Over.fst_left]
    infer_instance
  rw [← terminal.comp_from (fst A Y).left]
  infer_instance

variable [GrpObj A]

variable [A.left.IsSeparated] [CompactSpace A.left] [IsSeparated Y.hom]

/-- Over each affine open of `Y` a family with one trivial member has derivatives along the lifted
invariant vector fields. -/
theorem exists_derivative_whiskerLeft (hY : Function.Bijective (algebraMap k Γ(Y.left, ⊤)))
    (v : TangentVector k A) {P : vectorFields A ⊤}
    (hP : ∀ (U : A.left.Opens) (hU : IsAffineOpen U) (a : Γ(A.left, U)),
      haveI := isOpenImmersion_affineChart hU
      P.1.1 ⟨U, le_top⟩ a = invariantDerivation (B := Γ(A.left, U)) (affineChart hU) v a)
    {N : (A ⊗ Y).left.Modules} (hN : N.IsInvertible) (y₀ : 𝟙_ _ ⟶ Y)
    (htriv : Nonempty ((Scheme.Modules.pullback (A ◁ y₀).left).obj N ≅
      SheafOfModules.unit (A ⊗ 𝟙_ _).left.ringCatSheaf))
    {E : Y.left.Opens} (hE : IsAffineOpen E)
    {Q' : vectorFields (A ⊗ Over.mk (E.ι ≫ Y.hom)) ⊤} (hQ' : IsLiftedField P Q') :
    ∃ a, IsDerivativeAlong (globalDerivation Q')
      ((Scheme.Modules.pullback (A ◁ openInclusion E).left).obj N) a := by
  have := hN.isQuasicoherent
  have : (A ⊗ Y).left.IsSeparated := isSeparated_tensor
  choose V hV e he using fun x : (A ⊗ Y).left => hN.exists_isGenerator x
  choose W hWa hxW hWV using fun x : (A ⊗ Y).left =>
    exists_isAffineOpen_mem_and_subset (U := V x) (hV x)
  have hW : ⊤ ≤ ⨆ x, W x := fun x _ => Opens.mem_iSup.2 ⟨x, hxW x⟩
  have he' : ∀ x, IsGenerator N (N.res (show W x ≤ V x from hWV x) (e x)) :=
    fun x => (he x).res _
  obtain ⟨Q, hQ⟩ := exists_isLiftedField (T := Y) v hP
  obtain ⟨Q₀, hQ₀⟩ := exists_isLiftedField (T := 𝟙_ _) v hP
  obtain ⟨c, hc⟩ := exists_isLogDerivative Q he'
  obtain ⟨θ⟩ := htriv
  have hslice := hc.exists_isPrimitive_comp hN he' (A ◁ y₀)
    (fun V r => hQ.app_whiskerLeft hQ₀ y₀ V r) θ (lift (𝟙 A) (toUnit A))
    (s := lift (𝟙 A) (toUnit A ≫ y₀)) (by ext1 <;> simp)
  obtain ⟨b, hb⟩ := exists_isPrimitive_preimage hW
    (fun O hO => hc.exists_isPrimitive_affine hN he' hWa hO) hY y₀
    hslice hE
  let g := A ◁ openInclusion E
  have hg : (⊤ : (A ⊗ Over.mk (E.ι ≫ Y.hom)).left.Opens) ≤ g.left ⁻¹ᵁ (snd A Y).left ⁻¹ᵁ E := by
    rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerLeft_snd, Over.comp_left,
      Scheme.Hom.comp_preimage]
    simp
  exact (hc.pullback hN he' g fun V r => hQ.app_whiskerLeft hQ' _ V r).exists_derivative
    (fun x => (he' x).pullbackSection _ hN.isQuasicoherent)
    (fun z _ => let ⟨x, hx⟩ := Opens.mem_iSup.1 (hW (Opens.mem_top (g.left z)))
      Opens.mem_iSup.2 ⟨x, hx⟩) (hb.pullback g hg)

/-- Over each affine open of `Y` a family with one trivial member is invariant under infinitesimal
translation. -/
theorem isTangentInvariant_whiskerLeft (hY : Function.Bijective (algebraMap k Γ(Y.left, ⊤)))
    {N : (A ⊗ Y).left.Modules} (hN : N.IsInvertible) (y₀ : 𝟙_ _ ⟶ Y)
    (htriv : Nonempty ((Scheme.Modules.pullback (A ◁ y₀).left).obj N ≅
      SheafOfModules.unit (A ⊗ 𝟙_ _).left.ringCatSheaf))
    {E : Y.left.Opens} (hE : IsAffineOpen E) :
    IsTangentInvariant ((Scheme.Modules.pullback (A ◁ openInclusion E).left).obj N) := by
  intro Z τ v g
  obtain ⟨P, hP⟩ := exists_invariantVectorField v
  obtain ⟨Q, hQ⟩ := exists_isLiftedField (T := Over.mk (E.ι ≫ Y.hom)) v hP
  obtain ⟨a, ha⟩ := exists_derivative_whiskerLeft hY v hP hN y₀ htriv hE hQ
  refine exists_iso_pullback_tangentTranslate_of_leibniz τ v g a (fun h y => ha.res h y) hP
    (fun {U V} h r y => ?_) fun {U V} h r y => ?_
  · rw [ha.smul, hQ.fst h]
  · rw [ha.smul, hQ.snd h, zero_smul, zero_add]

end ClassicalLanglands

end
