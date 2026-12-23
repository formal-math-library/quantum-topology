/-
Tests for the monoid of homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder.Sanity
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LinkingOne
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurfaceLoops
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SideTwist
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TwistedProduct
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FurtherTheory.HomologyCylinders.Noncommuting

/-!
# Tests for the monoid of homology cylinders
-/

noncomputable section

namespace FiniteTypeFoundations.StackingSanity

open CylinderLie Cobordism

variable {g : ℕ}

/-- **Which cobordisms count**: the product with the ends twisted by a map that is not the identity
in homology, a cobordism from `F_g` to itself, is in the monoid for no choice of representative. -/
theorem exists_notMem_monoid (i : Fin g) :
    ∃ c : CobordismClass g g, ∀ x : Cylinder g, x.1 ≠ c := by
  obtain ⟨N, -, -, hne⟩ := exists_twistedProduct i
  exact ⟨Quot.mk _ N, fun x h => hne (CylinderSanity.isHomologyCylinder_of_mem x h).2.2⟩

/-- The product of the classes of `M` and `N` is the class of every composite with `N` on top. -/
theorem mk_mul_mk {M N P : Cobordism g g} (hM : M.IsHomologyCylinder) (hN : N.IsHomologyCylinder)
    (hP : Cobordism.IsComposite N M P) :
    Cylinder.mk M hM * Cylinder.mk N hN = Cylinder.mk P (hP.isHomologyCylinder hN hM) :=
  Subtype.ext (CobordismClass.comp_mk hP)

/-- In the product `x * y` the top surface is that of `y`, the bottom surface that of `x`, and
the top of `x` is glued to the bottom of `y`, by a composite of the two cobordisms. -/
theorem exists_glued (M N : Cobordism g g) (hM : M.IsHomologyCylinder)
    (hN : N.IsHomologyCylinder) :
    ∃ (P : Cobordism g g) (hP : P.IsHomologyCylinder) (i : C(N.carrier, P.carrier))
      (j : C(M.carrier, P.carrier)),
      Cylinder.mk M hM * Cylinder.mk N hN = Cylinder.mk P hP ∧ Cobordism.IsComposite N M P ∧
        (∀ x, P.top x = i (N.top x)) ∧ (∀ x, P.bottom x = j (M.bottom x)) ∧
        ∀ x, i (N.bottom x) = j (M.top x) := by
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N M
  have hPc := hP.isHomologyCylinder hN hM
  have e : Cylinder.mk M hM * Cylinder.mk N hN = Cylinder.mk P hPc := mk_mul_mk hM hN hP
  have hP' := hP
  obtain ⟨i, j, -, -, -, hm, ht, hb, -, -⟩ := hP
  exact ⟨P, hPc, i, j, e, hP', ht, hb, fun x => (hm _ _).2 ⟨x, rfl, rfl⟩⟩

/-- The unit is the class of the product `F_g × [-1, 1]`. -/
theorem one_val (g : ℕ) :
    ((1 : Cylinder g)).1 = CobordismClass.mk (Cobordism.identity g) :=
  rfl

/-- The classes of the loops `αᵢ` and `βᵢ` span the first homology of the surface. -/
theorem exists_eq_sum_loopClasses (x : firstHomology (standardSurface g)) :
    ∃ a b : Fin g → ℤ, x = ∑ i, a i • loopClassInt (alphaLoop i) +
      ∑ i, b i • loopClassInt (betaLoop i) := by
  open Windings HandleTwist in
  refine ⟨fun i => winding (angleMap i) x, fun i => -winding (alongMap i) x,
    sub_eq_zero.1 (eq_zero_of_windings (fun j => ?_) fun j => ?_)⟩ <;>
  simp [map_sub, map_add, map_sum, core_alphaLoop, core_betaLoop, along_alphaLoop, along_betaLoop,
    Finset.sum_ite_eq]

/-- **Which Lagrangian classes count**: those with the linking matrix `(0 1; 1 0)` of the product,
and no others.  Such a matrix says that the two ends agree on a basis of the homology of the
surface, so that the meridians span that of the cobordism. -/
theorem exists_eq_iff_hasLinking (c : LagrangianClass g g) :
    (∃ x : Cylinder g, x.1 = c.1) ↔ c.HasLinking (Matrix.fromBlocks 0 1 1 0) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨M, hMx, hM⟩ := x.2
    exact hasLinking_of_isHomologyCylinder (hMx.trans hx) hM
  rintro ⟨M, hMc, hlink⟩
  obtain ⟨M', hMc', hlag'⟩ := c.2
  have hlag := hlag'.of_equivalent (Cobordism.equivalent_of_mk_eq (hMc'.trans hMc.symm))
  have e := hlag.isLinkingMatrix_iff.1 hlink
  obtain ⟨T, hT, hTM, -⟩ := hlink
  have hα : ∀ i, firstHomologyMap M.top (loopClassInt (alphaLoop i)) =
      firstHomologyMap M.bottom (loopClassInt (alphaLoop i)) := fun i =>
    (e (.inl i)).trans (by simp [Fintype.sum_sum_type, Matrix.one_apply, Cobordism.meridianClass])
  have hβ : ∀ i, firstHomologyMap M.top (loopClassInt (betaLoop i)) =
      firstHomologyMap M.bottom (loopClassInt (betaLoop i)) := fun i =>
    ((e (.inr i)).trans
      (by simp [Fintype.sum_sum_type, Matrix.one_apply, Cobordism.meridianClass])).symm
  have htb : firstHomologyMap M.top = firstHomologyMap M.bottom := LinearMap.ext fun x => by
    obtain ⟨a, b, rfl⟩ := exists_eq_sum_loopClasses x
    simp only [map_add, map_sum, map_zsmul, hα, hβ]
  have hsurj : Function.Surjective (firstHomologyMap M.top) := by
    refine LinearMap.range_eq_top.1 (top_unique (hlag.1.ge.trans (sup_le ?_ le_rfl)))
    rw [← htb]
    exact LinearMap.map_le_range
  have hinj : Function.Injective (firstHomologyMap M.top) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨a, b, rfl⟩ := exists_eq_sum_loopClasses x
    have h0 := hTM.meridianClass_independent hT (Sum.elim b a) (by
      rw [← hx]
      simp only [map_add, map_sum, map_zsmul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Cobordism.meridianClass, hα]
      exact add_comm _ _)
    have hb0 : ∀ i, b i = 0 := fun i => h0 (.inl i)
    have ha0 : ∀ i, a i = 0 := fun i => h0 (.inr i)
    simp [ha0, hb0]
  exact ⟨.mk M ⟨⟨hinj, hsurj⟩, htb ▸ ⟨hinj, hsurj⟩, htb⟩, hMc⟩

/-- **`C` is a submonoid of `LCob(g, g)`**: its elements are Lagrangian, its product is the
composition there, and it consists of the classes with the linking matrix `(0 1; 1 0)` of the
product. -/
theorem mem_lagrangian_hasLinking (x y : Cylinder g) :
    (∃ M : Cobordism g g, Quot.mk _ M = x.1 ∧ M.IsLagrangian) ∧
      (LagrangianClass.comp (lagClass y) (lagClass x)).1 = (x * y).1 ∧
      ∀ c : LagrangianClass g g,
        c.HasLinking (Matrix.fromBlocks 0 1 1 0) ↔ ∃ z : Cylinder g, z.1 = c.1 :=
  ⟨⟨_, x.2.choose_spec.1, isLagrangian_of_isHomologyCylinder x.2.choose_spec.2⟩, rfl,
    fun c => (exists_eq_iff_hasLinking c).symm⟩

/-- Stacking the product on a cylinder gives the cylinder back, on either side. -/
theorem identity_absorbed {M P : Cobordism g g} (hM : M.IsHomologyCylinder)
    (hP : Cobordism.IsComposite (Cobordism.identity g) M P ∨
      Cobordism.IsComposite M (Cobordism.identity g) P) :
    (Cylinder.mk M hM).1 = CobordismClass.mk P := by
  rcases hP with h | h
  · exact (Quot.sound h.equivalent_of_identity_left).symm
  · exact (Quot.sound h.equivalent_of_identity_right).symm

/-- The disc `F_0` has no first homology. -/
theorem subsingleton_firstHomology_disc : Subsingleton (firstHomology (standardSurface 0)) := by
  have e : standardSurface 0 = {q : Space | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ q 2 = 0} := by
    ext q
    constructor
    · rintro ⟨h0, h1, -, ⟨h, -⟩ | ⟨i, -⟩⟩
      · exact ⟨h0, h1, h⟩
      · exact i.elim0
    · rintro ⟨h0, h1, h⟩
      exact ⟨h0, h1, h.ge, Or.inl ⟨h, fun i => i.elim0⟩⟩
  have hc : Convex ℝ (standardSurface 0) := by
    rw [e]
    intro v hv w hw a b ha hb hab
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith [hv.1, hw.1]
    · refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith [hv.2.1, hw.2.1]
    · rw [hv.2.2, hw.2.2]; ring
  have := hc.contractibleSpace ⟨_, (surfaceBasepoint 0).2⟩
  exact AlgebraicTopology.subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero _

/-- **Real example**: the cube is a homology cylinder over the disc, with a class in `C`. -/
theorem isHomologyCylinder_cube : cubeCobordism.IsHomologyCylinder := by
  have := subsingleton_firstHomology_cube
  have h0 : Subsingleton (firstHomology (standardSurface 0)) :=
    subsingleton_firstHomology_disc
  exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩,
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩,
    LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- In positive genus the monoid is not trivial: the product with the side turned once is not the
unit. -/
theorem exists_ne_one (i : Fin g) : ∃ x : Cylinder g, x ≠ 1 := by
  obtain ⟨N, hN, hne⟩ := exists_sideTurned i
  exact ⟨.mk N hN, fun h => hne (Cobordism.equivalent_of_mk_eq (congrArg Subtype.val h))⟩

/-- In positive genus stacking adds turns: some cylinder stacked on itself is another cylinder, so
`C` is neither idempotent nor the monoid in which the first factor absorbs the second. -/
theorem exists_mul_self_ne (g : ℕ) (i : Fin g) : ∃ x : Cylinder g, x * x ≠ x := by
  obtain ⟨N, hN, -, hsq⟩ := exists_sideTurned_square i
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N N
  refine ⟨.mk N hN, fun h => hsq P hP ?_⟩
  rw [mk_mul_mk hN hN hP] at h
  exact Cobordism.equivalent_of_mk_eq (congrArg Subtype.val h)

/-- **The order of the factors matters**: in genus two and more `C` is not commutative. -/
theorem exists_mul_ne_mul (hg : 2 ≤ g) : ∃ x y : Cylinder g, x * y ≠ y * x := by
  obtain ⟨M, N, hM, hN, hne⟩ := FurtherTheory.HomologyCylinders.exists_comp_ne hg
  exact ⟨.mk N hN, .mk M hM, fun h => hne (congrArg Subtype.val h)⟩

/-- **Loops are pushed up through the first factor and then through the second**: a loop that `M`
carries from its bottom to `γ'` on its top, where `N` carries `γ'` to `γ''`, is carried to `γ''` by
every cylinder with the class of the product.  So `m₊⁻¹ ∘ m₋` reverses the order of products. -/
theorem homotopic_of_mul_eq {M N P : Cobordism g g} (hM : M.IsHomologyCylinder)
    (hN : N.IsHomologyCylinder) (hP : P.IsHomologyCylinder)
    (h : Cylinder.mk M hM * Cylinder.mk N hN = Cylinder.mk P hP)
    {γ γ' γ'' : C(Circle, standardSurface g)} (h₁ : (M.bottom.comp γ).Homotopic (M.top.comp γ'))
    (h₂ : (N.bottom.comp γ').Homotopic (N.top.comp γ'')) :
    (P.bottom.comp γ).Homotopic (P.top.comp γ'') := by
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isComposite N M
  rw [mk_mul_mk hM hN hQ] at h
  obtain ⟨F, hF, -⟩ := Cobordism.equivalent_of_mk_eq (congrArg Subtype.val h)
  obtain ⟨i, j, -, -, -, hm, ht, hb, -, -⟩ := hQ
  let F' : C(Q.carrier, P.carrier) := F
  have e₁ : P.bottom.comp γ = (F'.comp j).comp (M.bottom.comp γ) := ContinuousMap.ext fun z =>
    ((congrArg F (hb _)).symm.trans (hF _)).symm
  have e₂ : (F'.comp j).comp (M.top.comp γ') = (F'.comp i).comp (N.bottom.comp γ') :=
    ContinuousMap.ext fun z => congrArg F ((hm _ _).2 ⟨_, rfl, rfl⟩).symm
  have e₃ : (F'.comp i).comp (N.top.comp γ'') = P.top.comp γ'' := ContinuousMap.ext fun z =>
    (congrArg F (ht _)).symm.trans (hF _)
  rw [e₁, ← e₃]
  exact ((ContinuousMap.Homotopic.refl _).comp h₁).trans
    (e₂ ▸ (ContinuousMap.Homotopic.refl _).comp h₂)

/-- **The mapping cylinders in `C` are those of the homeomorphisms acting trivially in homology**,
the representatives of the Torelli group of `F_g`. -/
theorem exists_cylinder_mappingCylinder_iff {φ : standardSurface g ≃ₜ standardSurface g}
    (hφ : FixesRim φ) :
    (∃ x : Cylinder g, x.1 = CobordismClass.mk (mappingCylinder φ hφ)) ↔
      firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id :=
  CylinderSanity.exists_val_eq_mappingCylinder_iff hφ

/-- **Non-example**: the mapping cylinder of the twist of a handle, whose two ends act differently
on homology, is not in `C`, for `g ≥ 1`. -/
theorem mappingCylinder_handleTwist_notMem (i : Fin g) (x : Cylinder g) :
    x.1 ≠ CobordismClass.mk (mappingCylinder (handleTwist i) (fixesRim_handleTwist i)) :=
  fun h => firstHomologyMap_handleTwist_ne i
    (((exists_cylinder_mappingCylinder_iff (fixesRim_handleTwist i)).1 ⟨x, h⟩).trans
      SingularHomology.integralH1.map_id.symm)

/-- **Real example**: the mapping cylinders make a homomorphism from the homeomorphisms acting
trivially in homology to `C`: the product of those of `φ` and `ψ` is that of `φ ∘ ψ`. -/
theorem mappingCylinder_mul {φ ψ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ)
    (hψ : FixesRim ψ) (h : (mappingCylinder φ hφ).IsHomologyCylinder)
    (h' : (mappingCylinder ψ hψ).IsHomologyCylinder) :
    (Cylinder.mk _ h * Cylinder.mk _ h').1 =
      CobordismClass.mk (mappingCylinder (ψ.trans φ) (hψ.trans hφ)) :=
  CobordismClass.comp_mk (isComposite_mappingCylinder hψ hφ)

/-- **Real example**: the mapping cylinder carries the monoid of homeomorphisms acting trivially
in homology, the Torelli ones, to `C`: the identity to `1`, and `φ ∘ ψ` to the product. -/
theorem mappingCylinder_torelli {φ ψ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ)
    (hψ : FixesRim ψ)
    (h : firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id)
    (h' : firstHomologyMap (ψ : C(standardSurface g, standardSurface g)) = LinearMap.id) :
    (Cylinder.mk _ (isHomologyCylinder_mappingCylinder hφ h) *
        Cylinder.mk _ (isHomologyCylinder_mappingCylinder hψ h')).1 =
      CobordismClass.mk (mappingCylinder (ψ.trans φ) (hψ.trans hφ)) ∧
      (1 : Cylinder g).1 = CobordismClass.mk
        (mappingCylinder (Homeomorph.refl (standardSurface g)) FixesRim.refl) :=
  ⟨mappingCylinder_mul hφ hψ _ _, (Quot.sound equivalent_mappingCylinder_refl).symm⟩

/-- **The homomorphism from mapping classes to `C` is injective**: mapping cylinders equal in `C`
come from homeomorphisms homotopic relative to the rim, so those with the class `1` come from
homeomorphisms homotopic to the identity relative to the rim. -/
theorem mappingCylinder_injective {φ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ)
    (h : (mappingCylinder φ hφ).IsHomologyCylinder) :
    (∀ (ψ : standardSurface g ≃ₜ standardSurface g) (hψ : FixesRim ψ)
      (h' : (mappingCylinder ψ hψ).IsHomologyCylinder), Cylinder.mk _ h = Cylinder.mk _ h' →
        (φ : C(standardSurface g, standardSurface g)).HomotopicRel ψ
          {x | max |(x : Space) 0| |(x : Space) 1| = 1}) ∧
      (Cylinder.mk _ h = 1 →
        (φ : C(standardSurface g, standardSurface g)).HomotopicRel (ContinuousMap.id _)
          {x | max |(x : Space) 0| |(x : Space) 1| = 1}) := by
  have key : ∀ {ψ : standardSurface g ≃ₜ standardSurface g} {hψ : FixesRim ψ},
      (mappingCylinder φ hφ).Equivalent (mappingCylinder ψ hψ) →
        (φ : C(standardSurface g, standardSurface g)).HomotopicRel ψ
          {x | max |(x : Space) 0| |(x : Space) 1| = 1} := fun {ψ hψ} he => by
    obtain ⟨H, h0, h1, hr⟩ := he.exists_homotopy
    exact ⟨⟨⟨H, h0, h1⟩, fun t x hx => (hr t x hx).trans (hφ x hx).symm⟩⟩
  refine ⟨fun ψ hψ h' he => key (Cobordism.equivalent_of_mk_eq (congrArg Subtype.val he)),
    fun he => key (ψ := Homeomorph.refl _) (hψ := FixesRim.refl) (Cobordism.equivalent_of_mk_eq ?_)⟩
  exact (congrArg Subtype.val he).trans (Quot.sound equivalent_mappingCylinder_refl).symm

end FiniteTypeFoundations.StackingSanity

end
