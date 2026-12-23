import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.AlgebraLimits
import Canon.Lemmas.InfinityCat.Limits.DiscreteLimit
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive

/-!
# Finite powers of an `E∞`-ring are finite flat

The underlying object of a product of commutative algebras is the product of their underlying
objects. In a stable infinity-category a finite product is also a coproduct. So the algebra `A^S`,
for a finite set `S`, is as an `A`-module the sum of copies of `A` indexed by `S`.

## Main results

* `ComplementaryLemmas.FinitePowers.isHomotopyProduct_forget`: the forgetful functor keeps products.
* `ComplementaryLemmas.FinitePowers.exists_isHomotopyProduct`: powers of an algebra exist.
* `ComplementaryLemmas.FinitePowers.isFiniteFlat`: the algebra `A^S` is finite flat over `A`.
* `ComplementaryLemmas.FinitePowers.exists_isFiniteFlat`: and it exists.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.DiscreteDiagram

noncomputable section

namespace ComplementaryLemmas.FinitePowers

section algebras

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A family of commutative algebras has a product, with an underlying object that is the product
of the underlying objects. -/
theorem exists_isFinalCone (hq : IsSymmetricMonoidal q)
    (hV : HasSmallLimits.{w} (underlying q : SSet.{u})) {S : Type u} [Small.{w} S]
    (a : S → (commutativeAlgebras q : SSet.{u}) _⦋0⦌) :
    ∃ (c : sset S ⊗ Δ[1] ⟶ commutativeAlgebras q) (y : (commutativeAlgebras q : SSet.{u}) _⦋0⦌),
      ι₁ ≫ c = hom a ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y ∧
        IsFinalCone (c ≫ commutativeAlgebraForget q) ((commutativeAlgebraForget q).app _ y) :=
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  CochainAlgebras.exists_isFinalCone_commutativeAlgebras hq
    (CochainAlgebras.exists_isFinalCone_of_hasSmallLimits hV fun _ =>
      inferInstanceAs (Small.{w} S)) (hom a)

/-- A family of commutative algebras has a product. -/
theorem exists_isHomotopyProduct (hq : IsSymmetricMonoidal q)
    (hV : HasSmallLimits.{w} (underlying q : SSet.{u})) {S : Type u} [Small.{w} S]
    (a : S → (commutativeAlgebras q : SSet.{u}) _⦋0⦌) :
    ∃ (x : (commutativeAlgebras q : SSet.{u}) _⦋0⦌) (e : ∀ s, Edge x (a s)),
      DiscreteDiagram.IsHomotopyProduct e := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras q : SSet.{u}) := quasicategory_commutativeAlgebras
  obtain ⟨c, y, c₁, c₀, hc, -⟩ := exists_isFinalCone hq hV a
  have h (s : S) : (ι₁ ≫ c).app _ s = a s := by
    rw [c₁]
    exact hom_app_zero a s
  exact ⟨y, fun s => edgeAt c s (by rw [c₀, SSet.const_app_vertex]) (h s),
    isHomotopyProduct_of_isFinalCone (h₀ := c₀) (h₁ := c₁) (fun _ => rfl) hc⟩

/-- **The forgetful functor from commutative algebras preserves products.** -/
theorem isHomotopyProduct_forget (hq : IsSymmetricMonoidal q)
    (hV : HasSmallLimits.{w} (underlying q : SSet.{u})) {S : Type u} [Small.{w} S]
    {x : (commutativeAlgebras q : SSet.{u}) _⦋0⦌} {a : S → (commutativeAlgebras q : SSet.{u}) _⦋0⦌}
    {e : ∀ s, Edge x (a s)} (he : DiscreteDiagram.IsHomotopyProduct e) :
    DiscreteDiagram.IsHomotopyProduct fun s => (e s).map (commutativeAlgebraForget q) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras q : SSet.{u}) := quasicategory_commutativeAlgebras
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨h, h₀, h₁, hh⟩ := exists_cone e
  obtain ⟨c, y, c₁, c₀, hc, hc'⟩ := exists_isFinalCone hq hV a
  have hfin := isFinalCone_of_isHomotopyProduct hh he c₁ c₀ hc
  have key := hfin.comp_of_comp (commutativeAlgebraForget q) (h₁.trans c₁.symm) h₀ c₀ hc hc'
  refine isHomotopyProduct_of_isFinalCone (h₀ := by rw [← Category.assoc, h₀, const_comp])
    (h₁ := ?_) (fun s => ?_) key
  · rw [← Category.assoc, h₁]
    exact DiscreteDiagram.hom_ext fun s => (congrArg ((commutativeAlgebraForget q).app _)
      (hom_app_zero a s)).trans (hom_app_zero (fun s => (commutativeAlgebraForget q).app _ (a s))
        s).symm
  · exact (SSet.yonedaEquiv_comp _ _).trans (congrArg ((commutativeAlgebraForget q).app _) (hh s))

end algebras

section stable

variable {C : SSet.{u}} {S : Type u} {x a : C _⦋0⦌} {e : S → Edge x a}

/-- A power in the homotopy category, with the copies numbered. -/
theorem nonempty_isLimit_fan (he : DiscreteDiagram.IsHomotopyProduct e) {n : ℕ} (σ : Fin n ≃ S) :
    Nonempty (IsLimit (Fan.mk (f := fun _ : Fin n => SSet.hoObj a) (SSet.hoObj x) fun i =>
      Truncated.HomotopyCategory.homMk (e (σ i)).toTruncated)) := by
  have key (t : Fan fun _ : Fin n => SSet.hoObj a) : ∃! v : t.pt ⟶ SSet.hoObj x, ∀ i,
      v ≫ Truncated.HomotopyCategory.homMk (e (σ i)).toTruncated = t.proj i := by
    let p (i : Fin n) : t.pt ⟶ SSet.hoObj a := t.proj i
    obtain ⟨v, hv, hu⟩ := (he t.pt.as.as).existsUnique fun s => p (σ.symm s)
    refine ⟨v, fun i => (congrFun hv (σ i)).trans (congrArg p (σ.symm_apply_apply i)),
      fun v' hv' => hu v' (funext fun s => ?_)⟩
    obtain ⟨i, rfl⟩ := σ.surjective s
    exact (hv' i).trans (congrArg p (σ.symm_apply_apply i).symm)
  choose v hv hu using key
  exact ⟨Fan.IsLimit.mk _ v hv fun t v' hv' => hu t v' hv'⟩

/-- In a stable infinity-category the power of an object over a finite set is a sum of copies of
the object. -/
theorem exists_isColimit_cofan (hC : IsStableCategory C) (he : DiscreteDiagram.IsHomotopyProduct e)
    {n : ℕ} (σ : Fin n ≃ S) :
    ∃ F : Cofan fun _ : Fin n => SSet.hoObj a, Nonempty (IsColimit F) ∧ F.pt = SSet.hoObj x := by
  let := hoPreadditive hC
  obtain ⟨h⟩ := nonempty_isLimit_fan he σ
  exact ⟨_, ⟨(biconeIsBilimitOfLimitConeOfIsLimit h).isColimit⟩, rfl⟩

end stable

open AlgebraicGeometry.Spectral

variable (C : AlgebrasOver.{w})

/-- **The algebra `A^S` is finite flat over `A`** for a finite set `S`: as an `A`-module it is a sum
of copies of `A`. -/
theorem isFiniteFlat {S : Type (w + 1)} [Finite S] {B : C.algebras _⦋0⦌} {e : S → Edge B C.base}
    (he : DiscreteDiagram.IsHomotopyProduct e) : C.IsFiniteFlat B := by
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin S
  obtain ⟨⟨⟨_, hC⟩, -⟩, hst⟩ := C.isModuleCategory.1
  obtain ⟨F, hF, hx⟩ := exists_isColimit_cofan hst (isHomotopyProduct_forget
    C.modules.isSymmetricMonoidal hC.hasSmallLimits he) σ.symm
  exact ⟨n, F, hF, ⟨by rw [hx]; exact Retract.refl _⟩⟩

/-- The algebra `A^S` exists for a finite set `S`, and it is finite flat over `A`. -/
theorem exists_isFiniteFlat (S : Type (w + 1)) [Finite S] : ∃ (B : C.algebras _⦋0⦌)
    (e : S → Edge B C.base), DiscreteDiagram.IsHomotopyProduct e ∧ C.IsFiniteFlat B := by
  obtain ⟨⟨⟨_, hC⟩, -⟩, -⟩ := C.isModuleCategory.1
  obtain ⟨B, e, he⟩ := exists_isHomotopyProduct C.modules.isSymmetricMonoidal hC.hasSmallLimits
    fun _ : S => C.base
  exact ⟨B, e, he, isFiniteFlat C he⟩

end ComplementaryLemmas.FinitePowers
