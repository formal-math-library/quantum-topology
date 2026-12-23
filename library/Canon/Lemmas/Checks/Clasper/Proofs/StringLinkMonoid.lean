/-
Composition makes the classes of string links into a monoid.
-/
import Canon.Bridge.Proofs.Clasper.StringLink.BoxGroup
import Canon.Bridge.Proofs.Clasper.StringLink.Transfer
import Canon.Clasper.TrivialStringLink

/-!
# The product of string links up to ambient isotopy

Let `S` be a surface and `x 0, …, x (n - 1)` distinct points of its interior.  The composition of
string links over these points (`Clasper.IsComposition`) is a relation between three string links.
On classes up to ambient isotopy relative to the end points it is a product: any two classes have
members with a composition, the class of the composition depends only on the classes of the two
factors, and the product is that of a monoid with the class of the trivial string link as unit.

## Main results

* `Checks.StringLinks.exists_isComposition`: any two string links are equivalent to two that have
  a composition.
* `Checks.StringLinks.existsUnique_monoid`: exactly one structure of a monoid on the classes of
  string links has the composition as its product.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StringLinks

open Clasper Clasper.CylinderLink Canon.SurfaceStringLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S] {n : ℕ} {x : Fin n → S}

/-- The string link over the model on space. -/
private def carried (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (γ : StringLink I x) :
    CylinderLink (I.transContinuousLinearEquiv e) x :=
  γ.mapDiffeomorph (cylinderDiffeomorph I e) fun _ => rfl

private theorem exists_carried_eq (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (δ : CylinderLink (I.transContinuousLinearEquiv e) x) :
    ∃ γ : StringLink I x, carried e γ = δ :=
  Link.exists_mapDiffeomorph_eq _ _ δ

private theorem equivalent_of_carried (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {γ γ' : StringLink I x} (h : (carried e γ).Equivalent (carried e γ')) : γ.Equivalent γ' := by
  have hP : ∀ p : Fin n × Bool, (cylinderDiffeomorph (S := S) I e).symm
      (x p.1, if p.2 then 1 else 0) = (x p.1, if p.2 then 1 else 0) := fun _ => rfl
  have hb : ∀ δ : StringLink I x,
      (carried e δ).mapDiffeomorph (cylinderDiffeomorph I e).symm hP = δ := fun δ =>
    Link.mapDiffeomorph_symm_mapDiffeomorph _ _ δ hP
  rw [← hb γ, ← hb γ']
  exact h.mapDiffeomorph _ hP

variable (hE : finrank ℝ E = 2) (hx : ∀ i, x i ∈ I.interior S) (hxi : Injective x)

include hE hx hxi

/-- Any two string links are equivalent to two that have a composition. -/
theorem exists_isComposition (γ γ' : StringLink I x) :
    ∃ γ₁ γ₁' δ : StringLink I x, γ.Equivalent γ₁ ∧ γ'.Equivalent γ₁' ∧
      IsComposition γ₁ γ₁' δ := by
  have := FiniteDimensional.of_finrank_pos (K := ℝ) (V := E) (by omega)
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  obtain ⟨β, β', β'', h, h', hc⟩ := exists_composable
    (fun i => isInteriorPoint_transContinuousLinearEquiv e (hx i)) hxi (carried e γ) (carried e γ')
  obtain ⟨γ₁, rfl⟩ := exists_carried_eq e β
  obtain ⟨γ₁', rfl⟩ := exists_carried_eq e β'
  obtain ⟨δ, rfl⟩ := exists_carried_eq e β''
  exact ⟨γ₁, γ₁', δ, equivalent_of_carried e h, equivalent_of_carried e h', hc⟩

/-- The classes of string links up to ambient isotopy relative to the end points carry exactly one
structure of a monoid in which the product of the classes of `γ` and `γ'` is the class of every
composition of `γ` and `γ'`.  Its unit is the class of the trivial string link. -/
theorem existsUnique_monoid :
    ∃! M : Monoid (Quot (Link.Equivalent : StringLink I x → StringLink I x → Prop)),
      (∀ γ γ' δ : StringLink I x, IsComposition γ γ' δ →
        M.mul (Quot.mk _ γ) (Quot.mk _ γ') = Quot.mk _ δ) ∧
      ∀ γ : StringLink I x, γ.IsTrivial → M.one = Quot.mk _ γ := by
  have := FiniteDimensional.of_finrank_pos (K := ℝ) (V := E) (by omega)
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  have hy : ∀ i, (I.transContinuousLinearEquiv e).IsInteriorPoint (x i) := fun i =>
    isInteriorPoint_transContinuousLinearEquiv e (hx i)
  -- isotopy and composition for `Canon.SurfaceStringLink`
  let F (γ : StringLink I x) := (carried e γ).toSurface
  have hF : ∀ {γ γ' : StringLink I x}, (F γ).IsIsotopic (F γ') → γ.Equivalent γ' := fun h =>
    equivalent_of_carried e (equivalent_of_isIsotopic hy hxi h)
  have hF' : ∀ {γ γ' : StringLink I x}, γ.Equivalent γ' → (F γ).IsIsotopic (F γ') := fun h =>
    isIsotopic_toSurface (Link.Equivalent.mapDiffeomorph _ (fun _ => rfl) h)
  have hc : ∀ {γ γ' δ : StringLink I x}, IsComposition γ γ' δ → (F γ).IsComposite (F γ') (F δ) :=
    fun h => isComposite_toSurface hy hxi h
  choose comp hcomp using fun γ γ' : StringLink I x => show
      ∃ δ : StringLink I x, (F γ).IsComposite (F γ') (F δ) by
    obtain ⟨γ₁, γ₁', δ, h, h', hd⟩ := exists_isComposition hE hx hxi γ γ'
    obtain ⟨g, g', g'', hg, hg', hg'', hs⟩ := hc hd
    exact ⟨δ, g, g', g'', (hF' h).trans _ _ _ hg, (hF' h').trans _ _ _ hg', hg'', hs⟩
  have hmul : ∀ {γ γ' δ : StringLink I x}, (F γ).IsComposite (F γ') (F δ) →
      (Quot.mk Link.Equivalent (comp γ γ') : Quot _) = Quot.mk Link.Equivalent δ := fun h =>
    Quot.sound (hF ((hcomp _ _).isIsotopic hy hxi h (.refl _) (.refl _)))
  obtain ⟨u, hu⟩ := exists_isTrivial (I := I.transContinuousLinearEquiv e) hy hxi
  obtain ⟨ε, hε⟩ := exists_carried_eq e (ofSurface hy u)
  have hεu : (F ε).IsIsotopic u := by
    show (carried e ε).toSurface.IsIsotopic u
    rw [hε]
    exact isIsotopic_toSurface_ofSurface hy u
  let mul (a b : Quot (Link.Equivalent : StringLink I x → StringLink I x → Prop)) :=
    Quot.map₂ (t := Link.Equivalent) comp
      (fun a b b' h => hF ((hcomp a b).isIsotopic hy hxi (hcomp a b') (.refl _) (hF' h)))
      (fun a a' b h => hF ((hcomp a b).isIsotopic hy hxi (hcomp a' b) (hF' h) (.refl _))) a b
  let M : Monoid (Quot (Link.Equivalent : StringLink I x → StringLink I x → Prop)) :=
    { mul := mul
      one := Quot.mk _ ε
      mul_assoc := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
        exact Quot.sound (hF (IsComposite.assoc hy hxi (hcomp a b) (hcomp _ c) (hcomp b c)
          (hcomp a _)))
      one_mul := by
        rintro ⟨a⟩
        obtain ⟨g, g', g'', hg, hr⟩ := hu.isComposite_left hy hxi (F a)
        exact hmul ⟨g, g', g'', hεu.trans _ _ _ hg, hr⟩
      mul_one := by
        rintro ⟨a⟩
        obtain ⟨g, g', g'', hg, hg', hr⟩ := hu.isComposite_right hy hxi (F a)
        exact hmul ⟨g, g', g'', hg, hεu.trans _ _ _ hg', hr⟩ }
  refine ⟨M, ⟨fun γ γ' δ h => hmul (hc h), fun γ h => Quot.sound ?_⟩, fun M' h' => ?_⟩
  · refine equivalent_of_carried e (equivalent_of_range_eq fun i => ?_)
    rw [hε, range_ofSurface_arc, (hu i).image_eq]
    refine Eq.trans ?_ (h i).symm
    ext ⟨y, t⟩
    simp only [mem_image, Prod.mk.injEq, mem_prod, mem_singleton_iff, mem_univ, and_true]
    exact ⟨fun ⟨_, _, hy, _⟩ => hy.symm, fun hy => ⟨t, t.2, hy.symm, projIcc_val _ t⟩⟩
  · refine Monoid.ext (funext₂ ?_)
    rintro ⟨a⟩ ⟨b⟩
    obtain ⟨a', b', c, ha, hb, h⟩ := exists_isComposition hE hx hxi a b
    rw [Quot.sound ha, Quot.sound hb]
    exact (h'.1 _ _ _ h).trans (hmul (hc h)).symm

end Checks.StringLinks
