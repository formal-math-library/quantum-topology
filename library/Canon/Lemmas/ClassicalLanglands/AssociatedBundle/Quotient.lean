/-
The bundle associated with a torsor and a representation is the quotient of the product.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedIso
import Canon.Lemmas.Links3.CharacterStack.ComodulePoints

/-!
# The associated bundle is the quotient `P ×ᴳ V`

Let `π : P → Y` be a torsor under an affine group scheme `G` over a field and `V` a representation
of `G`.  The vector bundle `P ×ᴳ V` is the quotient of `P × V` by the action of `G`: a point of it
over a point `y` of `Y` is a pair `(x, v)` of a point `x` of `P` over `y` and a vector `v`, and
`(x g, v)` is the same point as `(x, g v)`.

The library defines the bundle by its sections, the equivariant functions on `P` with values in `V`.
Here its fibres are computed at the points with values in any algebra `R`: the fibre at `y` is
`R ⊗ V` by the value of a section at a point `x` over `y`, and the values at `x` and at `x g` differ
by `g`.

## Main results

* `ClassicalLanglands.IsTorsorAction.isBaseChangeMap_equivariantValue`: the fibre is `R ⊗ V`.
* `ClassicalLanglands.IsTorsorAction.existsUnique_productPoint_comp`: two points of `P` over one
  point of `Y` are `x` and `x g` for exactly one `g`.
* `ClassicalLanglands.action_equivariantValue`: the pairs `(x g, v)` and `(x, g v)` agree.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct AlgebraicGeometry WithConv AffineGroup
open Published3.ComodulePoints (action action_tmul translate_apply)

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y P : Scheme.{u}} {f : Y ⟶ Spec (.of k)} {π : P ⟶ Y}
  {α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P}
  {hα : α ≫ π = pullback.fst _ _ ≫ π} {U : Y.Opens} {R : Type u} [CommRing R] [Algebra k R]

/-- The value in `R ⊗ V` of a section of the associated bundle at a point `x` of the torsor. -/
def equivariantValue (x : totalSections f π U →ₐ[k] R) (V : FDComod.{u, u} k H) :
    equivariantSections f π α hα V U →+ R ⊗[k] V :=
  (x.toLinearMap.rTensor V).toAddMonoidHom.comp
    (equivariantSections f π α hα V U).subtype.toAddMonoidHom

attribute [local instance] totalAlgebra

namespace IsTorsorAction

/-- **The fibres of the associated bundle.**  Let `x` be a point of the torsor over the affine open
set `U` with values in `R`.  The values at `x` of the sections over `U` make `R ⊗ V` the fibre of
the bundle at the point of `U` below `x`: the base change of the module of sections. -/
theorem isBaseChangeMap_equivariantValue (hT : IsTorsorAction f π α hα) (hU : IsAffineOpen U)
    (x : totalSections f π U →ₐ[k] R) (V : FDComod.{u, u} k H) :
    RingHom.IsBaseChangeMap (x.toRingHom.comp (π.app U).hom)
      (equivariantValue x V : equivariantSections f π α hα V U →+ R ⊗[k] V) := by
  have := hT.isAffineHom
  let eM := sectionsEquiv (α := α) (hα := hα) hU V
  let T : Submodule R (R ⊗[k] V) := ⊤
  have hT' : Function.Bijective (T.subtype.liftBaseChange R) := by
    have e : T.subtype.liftBaseChange R =
        ((TensorProduct.lid R T).trans Submodule.topEquiv).toLinearMap :=
      TensorProduct.AlgebraTensorModule.ext fun r t => by simp [Submodule.topEquiv]
    rw [e]
    exact LinearEquiv.bijective _
  let u : (comodOfFDComod V).equivariantElements (coactionMap f π α hα hU) →+ T :=
    (Submodule.topEquiv (R := R) (M := R ⊗[k] V)).symm.toLinearMap.toAddMonoidHom.comp
      ((equivariantValue (α := α) (hα := hα) x V).comp eM.symm.toAddMonoidHom)
  have hu : ((x.comp (baseMap f π U)).toRingHom).IsBaseChangeMap u :=
    Submodule.isBaseChangeMap_of_bijective_liftBaseChange (hT.bijective_liftBaseChange hU V) hT'
      (x.comp (baseMap f π U)).toRingHom x (fun _ => rfl) (LinearEquiv.refl k V) u fun _ => rfl
  exact hu.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _)
    (fun r => congrArg x (baseMap_apply f π U r).symm) eM.symm
    (Submodule.topEquiv (R := R) (M := R ⊗[k] V)).toAddEquiv
    (fun r s => sectionsEquiv_symm_smul hU V r s) (fun _ _ => rfl) fun _ => rfl

/-- Two points of the torsor over one point of the base differ by one point of the group. -/
theorem existsUnique_productPoint_comp (hT : IsTorsorAction f π α hα) {x x' : Spec (.of R) ⟶ P}
    (hx : x ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) (h : x ≫ π = x' ≫ π) :
    ∃! g : WithConv (H →ₐ[k] R), productPoint f π x hx g ≫ α = x' := by
  obtain ⟨q, hq, hq'⟩ := hT.isPullback.exists_lift x' x h.symm
  have hover : (q ≫ pullback.snd _ _) ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hq', hx]
  let φ := Spec.preimage (q ≫ pullback.snd _ _)
  have hφ : Spec.map φ = q ≫ pullback.snd _ _ := Spec.map_preimage _
  let g : H →ₐ[k] R := { φ.hom with
    commutes' := fun r => by
      rw [← hφ, ← Spec.map_comp] at hover
      exact congrArg (fun ψ => ψ.hom r) (Spec.map_injective hover) }
  have hg : productPoint f π x hx (toConv g) = q := by
    apply pullback.hom_ext
    · rw [productPoint_fst, hq']
    · rw [productPoint_snd, ← hφ]
      rfl
  refine ⟨toConv g, by simp only [hg, hq], fun g' hg' => ?_⟩
  have e : productPoint f π x hx g' = productPoint f π x hx (toConv g) :=
    hT.isPullback.hom_ext (by rw [hg', hg, hq]) (by simp)
  have e' := congrArg (· ≫ pullback.snd _ _) e
  simp only [productPoint_snd] at e'
  refine WithConv.ofConv_injective (AlgHom.ext fun a => ?_)
  exact congrArg (fun ψ => ψ.hom a) (Spec.map_injective e')

end IsTorsorAction

/-- **The gluing of the associated bundle.**  If `x' = x g` for a point `g` of the group, every
section `s` of the bundle has `s(x) = g s(x')`: the pairs `(x g, v)` and `(x, g v)` are the same
vector of the fibre. -/
theorem action_equivariantValue [IsAffineHom π] (hU : IsAffineOpen U)
    {x x' : totalSections f π U →ₐ[k] R} {g : Points k H R}
    (hg : productPoint f π (totalPoint f π hU x) (totalPoint_over f π hU x) (toConv g.hom) ≫ α =
      totalPoint f π hU x') (V : FDComod.{u, u} k H) (s : equivariantSections f π α hα V U) :
    action V.toComod R g (equivariantValue x' V s) =
      equivariantValue x V s := by
  -- the value of a function on `P × G` at the point `(x, g)`
  let ψ : productSections (H := H) f π U →ₐ[k] R :=
    (Algebra.TensorProduct.lift x g.hom fun _ _ => Commute.all _ _).comp
      (productEquiv f π hU).symm.toAlgHom
  have hψ (z : totalSections f π U ⊗[k] H) : ψ (productLift f π U z) =
      Algebra.TensorProduct.lift x g.hom (fun _ _ => Commute.all _ _) z :=
    congrArg (Algebra.TensorProduct.lift x g.hom fun _ _ => Commute.all _ _)
      ((productEquiv f π hU).symm_apply_apply z)
  have hproj (a : totalSections f π U) : ψ (projMap f π U a) = x a := by
    have := hψ (a ⊗ₜ 1)
    simpa [productLift] using this
  have hgroup (a : H) : ψ (groupMap f π U a) = g.hom a := by
    have := hψ (1 ⊗ₜ a)
    simpa [productLift] using this
  have hact (a : totalSections f π U) : ψ (actMap f π α hα U a) = x' a := by
    rw [productPoint_totalPoint_act f π α hα hU] at hg
    rw [← totalPoint_injective f π hU hg, ← productLift_coactionMap f π α hα hU, hψ]
    rfl
  have h1 (t : totalSections f π U ⊗[k] V) :
      ψ.toLinearMap.rTensor V (constTwist f π V U t) = x.toLinearMap.rTensor V t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a v => simp [constTwist, hproj]
  have h2 (t : totalSections f π U ⊗[k] V) :
      ψ.toLinearMap.rTensor V (actTwist f π α hα V U t) =
        action V.toComod R g (x'.toLinearMap.rTensor V t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a v =>
      have hsmul (b : productSections (H := H) f π U) (z : productSections (H := H) f π U ⊗[k] V) :
          ψ.toLinearMap.rTensor V (b • z) = ψ b • ψ.toLinearMap.rTensor V z := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [smul_add, map_add, ha, hb]
        | tmul c w => simp [TensorProduct.smul_tmul']
      rw [actTwist_tmul, LinearMap.rTensor_tmul, action_tmul, hsmul, hact, translate_apply]
      refine congrArg (x' a • ·) ?_
      simp only [evalCoact, LinearMap.comp_apply]
      generalize V.coact v = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul w b => simp [hgroup]
  exact (h2 s.1).symm.trans ((congrArg (ψ.toLinearMap.rTensor V) s.2.symm).trans (h1 s.1))

end ClassicalLanglands
