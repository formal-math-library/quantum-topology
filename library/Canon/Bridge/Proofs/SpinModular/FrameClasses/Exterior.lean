import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MeridianClasses

/-!
# Classes with values in an abelian group on the complement of a link

A homomorphism to an abelian group on the first homology of the complement of a link in space is
the combination of the linking numbers with the components with unique coefficients, its values on
the meridians that link their components once positively, and every family of coefficients
occurs.

## Main definitions

* `SpinModular.HasLinkingValues L α v`: the value of `α` on a smooth loop is the combination of
  the coefficients `v` by the linking numbers of the loop.

## Main results

* `SpinModular.existsUnique_linkingValues`
* `SpinModular.existsUnique_hom_linkingValues`
-/

noncomputable section

open Set Function
open scoped Real

namespace SpinModular

open Canon

variable {G : Type*} [AddCommGroup G] {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The class `α` on the complement of the link `L` has, on every smooth loop off the link, the
sum over the components of the linking number of the loop times the coefficient `v i`. -/
def HasLinkingValues (L : Link) (α : singularHomology 1 ↥L.complement →+ G)
    (v : Fin L.numComponents → G) : Prop :=
  ∀ (d : C(Circle, ↥L.complement)) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ i, AreDisjointLoops γ (L.curve i)),
    (∀ t, (d (Circle.exp (2 * π * t))).1 = γ t) →
      α (closedCurveClass d) = ∑ i, Canon.linkingNumber (hγ i) • v i

/-- The disc circle of a tube links only its component, once with one of the two signs. -/
theorem exists_meridianSign (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    ∃ ε : ℤ, ε * ε = 1 ∧ ∀ j, Canon.linkingNumber (h.areDisjointLoops_tubeMeridian i j) =
      if j = i then ε else 0 := by
  rcases preservesOrientationAt_or_neg (o := SolidTorus.coverManifoldOrientation)
    (o' := standardOrientation 3) (f := τ i) (x := 0)
    (by rw [differential, mfderiv_eq_fderiv]; exact h.deriv_bijective i 0) with hp | hp
  · exact ⟨1, rfl, fun j => h.linkingNumber_tubeMeridian_of_positive hp _⟩
  · exact ⟨-1, rfl, fun j => h.linkingNumber_tubeMeridian_of_negative hp _⟩

/-- The value on the disc circle of a tube is the sign of the circle times the coefficient. -/
theorem HasLinkingValues.apply_discCircle {α : singularHomology 1 ↥L.complement →+ G}
    {v : Fin L.numComponents → G} (hv : HasLinkingValues L α v) (h : L.IsOpenTubeFamily τ)
    {i : Fin L.numComponents} {ε : ℤ}
    (hε : ∀ j, Canon.linkingNumber (h.areDisjointLoops_tubeMeridian i j) =
      if j = i then ε else 0) :
    α (closedCurveClass (h.discCircle i)) = ε • v i := by
  rw [hv _ _ (h.areDisjointLoops_tubeMeridian i) (h.discCircle_exp i),
    Finset.sum_eq_single i (fun j _ hj => by rw [hε, if_neg hj, zero_smul])
      fun hi => absurd (Finset.mem_univ i) hi, hε, if_pos rfl]

/-- Every class on the complement of a link has unique linking coefficients. -/
theorem existsUnique_linkingValues (h : L.IsOpenTubeFamily τ)
    (α : singularHomology 1 ↥L.complement →+ G) :
    ∃! v : Fin L.numComponents → G, HasLinkingValues L α v := by
  obtain ⟨k, hk⟩ := L.exists_eq_sum_linkingNumber_smul α
  have hk' : HasLinkingValues L α k := fun d γ hγ hd => by
    rw [closedCurveClass_eq_loopHomologyClass]
    exact hk d γ hγ hd
  refine ⟨k, hk', fun v hv => funext fun i => ?_⟩
  obtain ⟨ε, hε, hlk⟩ := exists_meridianSign h i
  have he := (hv.apply_discCircle h hlk).symm.trans (hk'.apply_discCircle h hlk)
  simpa [smul_smul, hε] using congrArg (ε • ·) he

/-- A class that vanishes on the disc circles of tubes about the components is zero. -/
theorem eq_zero_of_apply_discCircle (h : L.IsOpenTubeFamily τ)
    {α : singularHomology 1 ↥L.complement →+ G}
    (hα : ∀ j, α (closedCurveClass (h.discCircle j)) = 0) : α = 0 := by
  have := isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥L.complement)
  let φ : FundamentalGroup ↥L.complement x →* Multiplicative G :=
    { toFun := fun g => Multiplicative.ofAdd (α (hurewiczHom x (abelianizedClass g)))
      map_one' := by
        rw [show abelianizedClass (1 : FundamentalGroup ↥L.complement x) = 0 from
          congrArg Additive.ofMul (map_one _), map_zero, map_zero]
        rfl
      map_mul' := fun a b => by
        rw [Hurewicz.abelianizedClass_mul, map_add, map_add]
        rfl }
  obtain ⟨k, hk⟩ := L.exists_eq_prod_zpow_angleHom x φ
  have hk' : ∀ g, (φ g).toAdd = ∑ i, (L.angleHom (L.complementMap x)
      (FundamentalGroup.map L.complementMap x g)).toAdd i • (k i).toAdd := fun g => by
    rw [hk, toAdd_prod]
    simp only [toAdd_zpow]
  have hzero : ∀ j, (k j).toAdd = 0 := fun j => by
    let d := h.discCircle j
    let l : Path (d 1) (d 1) := circlePath.map d.continuous
    let a := PathConnectedSpace.somePath x (d 1)
    let g : FundamentalGroup ↥L.complement x :=
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((a.trans l).trans a.symm))
    have hg : (φ g).toAdd = 0 := by
      show α (hurewiczHom x (abelianizedClass g)) = 0
      rw [hurewiczHom_conj]
      have := hα j
      rw [closedCurveClass_eq_loopHomologyClass] at this
      exact this
    have hangle : L.angleHom (L.complementMap x) (FundamentalGroup.map L.complementMap x g) =
        L.angleHom (L.complementMap (d 1)) (FundamentalGroup.map L.complementMap (d 1)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) := by
      refine Eq.trans ?_ (angleHom_trans_conj L (a.map L.complementMap.continuous)
        (l.map L.complementMap.continuous))
      refine congrArg _ (congrArg (fun p => FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk p)) ?_)
      show ((a.trans l).trans a.symm).map L.complementMap.continuous = _
      rw [Path.map_trans, Path.map_trans, Path.map_symm]
    have hl := L.isLinkingHom_angleHom (d 1) _ (h.areDisjointLoops_tubeMeridian j) l
      fun t => h.discCircle_exp j t
    obtain ⟨ε, hε, hlk⟩ := exists_meridianSign h j
    rw [hk', hangle, Finset.sum_eq_single j] at hg
    · rw [hl, hlk, if_pos rfl] at hg
      simpa [smul_smul, hε] using congrArg (ε • ·) hg
    · intro i _ hij
      rw [hl, hlk, if_neg hij, zero_smul]
    · simp
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨a, rfl⟩ := (EulerSpider.bijective_hurewiczHom (x := x)).2 z
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  show (φ g).toAdd = 0
  simp [hk', hzero]

/-- Every family of linking coefficients is that of exactly one class on the complement. -/
theorem existsUnique_hom_linkingValues (h : L.IsOpenTubeFamily τ) (v : Fin L.numComponents → G) :
    ∃! α : singularHomology 1 ↥L.complement →+ G, HasLinkingValues L α v := by
  classical
  choose χ hχ using L.exists_hom_linkingNumber
  let α : singularHomology 1 ↥L.complement →+ G :=
    ∑ i, (zmultiplesHom G (v i)).comp ((χ i).comp (singularHomologyMap 1 L.complementMap))
  have hα : HasLinkingValues L α v := fun d γ hγ hd => by
    simp only [α, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_comp, comp_apply,
      zmultiplesHom_apply, singularHomologyMap_closedCurveClass]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [closedCurveClass_eq_loopHomologyClass, hχ i d γ (hγ i) hd]
  refine ⟨α, hα, fun β hβ => sub_eq_zero.1 (eq_zero_of_apply_discCircle h fun j => ?_)⟩
  obtain ⟨ε, -, hlk⟩ := exists_meridianSign h j
  rw [AddMonoidHom.sub_apply, hβ.apply_discCircle h hlk, hα.apply_discCircle h hlk, sub_self]

end SpinModular

end
