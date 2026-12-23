/-
The classes modulo two of a link in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Skein.LinkingSign.Class
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Degree
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The classes modulo two of a link in the two parts of the library

An element of the fundamental group that represents the free loop of a core of a thickening
represents the component of the link. So two links have the same degree modulo two exactly when
their thickenings have the same class modulo two.

## Main results

* `Export.modTwoClass_eq_iff_modTwoDegree`
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Export

/-- An element representing a free loop represents the same loop on the real line. -/
theorem loopRepresents_of_representsLoop {X : Type*} [TopologicalSpace X] {x₀ : X} {γ : ℝ → X}
    {c : C(Circle, X)} (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) = γ s)
    {g : FundamentalGroup X x₀} (h : FundamentalGroup.RepresentsLoop g c) :
    Canon.LoopRepresents γ g := by
  obtain ⟨q, hq⟩ := h
  have key : g = FundamentalGroup.fromPath
      (mk ((q.trans (FundamentalGroup.circleLoop c)).trans q.symm)) := by
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath q).injective
    rw [hq, FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_comp]
    have e : FundamentalGroup.toArrow (FundamentalGroup.fromPath
        (mk ((q.trans (FundamentalGroup.circleLoop c)).trans q.symm))) =
        (FundamentalGroupoid.fromPath (mk q) ≫
          FundamentalGroup.toArrow (FundamentalGroup.circleClass c)) ≫
          Groupoid.inv (FundamentalGroupoid.fromPath (mk q)) := rfl
    rw [e]
    show FundamentalGroup.toArrow (FundamentalGroup.circleClass c) = _
    simp
  have build : ∀ {a : X} (_ : γ 0 = a) (ℓ : Path a a) (p : Path x₀ a),
      (∀ t : unitInterval, ℓ t = γ t) →
      Canon.LoopRepresents γ (FundamentalGroup.fromPath (mk ((p.trans ℓ).trans p.symm))) := by
    rintro a rfl ℓ p hℓ
    exact ⟨ℓ, p, hℓ, rfl⟩
  rw [key]
  exact build (by simpa using (hc 0).symm) _ _ fun t => hc t

/-- A character to the signs factors through the largest quotient of exponent two. -/
theorem exists_comp_squareClass {G : Type*} [Group G] (α : G →* ℤˣ) :
    ∃ β : Canon.Skein.SquareQuotient G →* ℤˣ, ∀ g, β (Canon.Skein.squareClass g) = α g := by
  have hker : (Canon.Skein.squareClass : G →* _).ker ≤ α.ker :=
    Canon.Skein.squareClass_ker_le fun g => MonoidHom.mem_ker.2
      (by rw [map_mul, Int.units_mul_self])
  refine ⟨(Canon.Skein.squareClass : G →* _).liftOfSurjective Canon.Skein.squareClass_surjective
    ⟨α, hker⟩, fun g => ?_⟩
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨α, hker⟩ g

/-- The characters to the signs separate a group of exponent two. -/
theorem eq_of_forall_character {Q : Type*} [CommGroup Q] (h2 : ∀ a : Q, a * a = 1) {a b : Q}
    (h : ∀ β : Q →* ℤˣ, β a = β b) : a = b := by
  let _ : Module (ZMod 2) (Additive Q) :=
    AddCommGroup.zmodModule fun v => by
      rw [two_nsmul]; exact congrArg Additive.ofMul (h2 v.toMul)
  let s : Multiplicative (ZMod 2) →* ℤˣ :=
    { toFun := fun x => if x.toAdd = 0 then 1 else -1
      map_one' := rfl
      map_mul' := by decide }
  have hs : Injective s := by decide
  refine Additive.ofMul.injective (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1
    fun φ => ?_))
  have := h (s.comp ((φ.toAddMonoidHom).toMultiplicativeRight))
  have := hs this
  rw [map_sub, sub_eq_zero]
  exact Multiplicative.ofAdd.injective this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PathConnectedSpace M] [BoundarylessManifold I M]

/-- Elements that represent the components of a link give its degree and, for every character,
the value on its thickening. -/
theorem exists_representatives (x : M) {L : Canon.FramedLink I M} {W : Skein.FramedLink I M}
    (hW : Skein.OtherBridge.linkClass L = Quotient.mk _ W) :
    ∃ g : Fin L.numComponents → FundamentalGroup M x,
      Canon.Skein.modTwoDegree x L = ∏ i, Canon.Skein.squareClass (g i) ∧
      ∀ α : FundamentalGroup M x →* ℤˣ, W.characterValue x α = ∏ i, α (g i) := by
  obtain ⟨b, hb⟩ := Skein.OtherBridge.exists_isGermOf
    (L := L) fun y _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨ε, hε, hthin⟩ := Skein.OtherBridge.exists_pos_forall_isBandFamily hb.1
  have hfam := hthin ε hε le_rfl
  let K : Skein.FramedLink I M := ⟨_, _, _, hfam, rfl⟩
  have hK : K.IsotopicB W := Quotient.exact ((Skein.OtherBridge.germClass_eq hb.1 hε hfam K rfl).symm.trans
    ((Skein.OtherBridge.linkClass_eq_germClass hb).symm.trans hW))
  have hcores := Skein.FramedLink.hasCores_coreLoop hfam (L := K) rfl
  choose g hg using fun i => FundamentalGroup.exists_representsLoop x (hfam.coreLoop i)
  refine ⟨g, Canon.Skein.modTwoDegree_eq_prod L g fun i =>
    loopRepresents_of_representsLoop (fun s => ?_) (hg i), fun α => ?_⟩
  · rw [hfam.coreLoop_exp, Skein.thinBand_apply, mul_zero]
    exact hb.core i s
  · rw [← Skein.FramedLink.characterValue_eq_of_isotopic hK x α, hcores.characterValue_eq hg α]

/-- Two links have the same degree modulo two exactly when their thickenings have the same class
modulo two. -/
theorem modTwoClass_eq_iff_modTwoDegree (x : M) {L L' : Canon.FramedLink I M}
    {W W' : Skein.FramedLink I M} (hW : Skein.OtherBridge.linkClass L = Quotient.mk _ W)
    (hW' : Skein.OtherBridge.linkClass L' = Quotient.mk _ W') :
    W.modTwoClass x = W'.modTwoClass x ↔
      Canon.Skein.modTwoDegree x L = Canon.Skein.modTwoDegree x L' := by
  obtain ⟨g, hd, hg⟩ := exists_representatives x hW
  obtain ⟨g', hd', hg'⟩ := exists_representatives x hW'
  rw [Skein.FramedLink.modTwoClass_eq_iff, hd, hd']
  refine ⟨fun h => eq_of_forall_character Canon.Skein.squareQuotient_mul_self fun β => ?_,
    fun h α => ?_⟩
  · have := h (β.comp Canon.Skein.squareClass)
    rw [hg, hg'] at this
    rw [map_prod, map_prod]
    exact this
  · obtain ⟨β, hβ⟩ := exists_comp_squareClass α
    rw [hg, hg']
    have := congrArg β h
    simpa only [map_prod, hβ] using this

end Export
