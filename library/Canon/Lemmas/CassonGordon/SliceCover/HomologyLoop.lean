/-
Double coverings over subspaces that carry the first homology.
-/
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Double coverings and subspaces that carry the first homology

A homomorphism of a fundamental group to an abelian group only sees homology classes.  So in a
connected covering with two sheets, a path-connected subspace that maps onto the first integral
homology of the base has a connected preimage; and a space whose first homology is infinite
cyclic has exactly one connected covering with two sheets.

## Main results

* `CassonGordon.monoidHom_apply_eq_of_loopClass_eq`
* `CassonGordon.monoidHom_zmod_two_eq_of_addEquiv_int`: at most one non-trivial homomorphism to
  the group with two elements.
* `CassonGordon.exists_monoidHom_zmod_two_surjective`: there is one.
* `CassonGordon.isPathConnected_preimage_range`: connected preimages.
-/

open CategoryTheory AlgebraicTopology Topology Set

namespace CassonGordon

variable {X : Type} [TopologicalSpace X]

/-- The integral homology class of a loop. -/
noncomputable abbrev intLoopClass (x : X) :
    Additive (FundamentalGroup X x) →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) :=
  Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x

theorem intLoopClass_surjective [PathConnectedSpace X] (x : X) :
    Function.Surjective (intLoopClass x) :=
  Hurewicz.loopClass_surjective (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x

theorem intLoopClass_eq_iff [PathConnectedSpace X] (x : X) (γ γ' : FundamentalGroup X x) :
    intLoopClass x (Additive.ofMul γ) = intLoopClass x (Additive.ofMul γ') ↔
      Abelianization.of γ = Abelianization.of γ' :=
  Hurewicz.loopClass_eq_iff (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x γ γ'

/-- Homomorphisms to abelian groups only see homology classes. -/
theorem monoidHom_apply_eq_of_loopClass_eq [PathConnectedSpace X] {x : X} {A : Type*} [CommGroup A]
    (χ : FundamentalGroup X x →* A) {γ γ' : FundamentalGroup X x}
    (h : intLoopClass x (Additive.ofMul γ) = intLoopClass x (Additive.ofMul γ')) :
    χ γ = χ γ' := by
  rw [← Abelianization.lift_apply_of χ γ, ← Abelianization.lift_apply_of χ γ',
    (intLoopClass_eq_iff x γ γ').1 h]

/-- If the first homology is infinite cyclic, a homomorphism to the group with two elements is
determined by being trivial or not. -/
theorem monoidHom_zmod_two_eq_of_addEquiv_int [PathConnectedSpace X] (x : X)
    (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) ≃+ ℤ)
    {χ χ' : FundamentalGroup X x →* Multiplicative (ZMod 2)} (hχ : χ ≠ 1) (hχ' : χ' ≠ 1) :
    χ = χ' := by
  obtain ⟨g, hg⟩ := intLoopClass_surjective x (e.symm 1)
  have key : ∀ (φ : FundamentalGroup X x →* Multiplicative (ZMod 2)) (γ : FundamentalGroup X x),
      φ γ = φ g.toMul ^ e (intLoopClass x (Additive.ofMul γ)) := by
    intro φ γ
    rw [← map_zpow]
    refine monoidHom_apply_eq_of_loopClass_eq φ (e.injective ?_)
    rw [ofMul_zpow, map_zsmul, map_zsmul, ofMul_toMul, hg, e.apply_symm_apply, smul_eq_mul,
      mul_one]
  have val : ∀ φ : FundamentalGroup X x →* Multiplicative (ZMod 2), φ ≠ 1 →
      φ g.toMul = Multiplicative.ofAdd 1 := by
    intro φ hφ
    by_contra h
    refine hφ (MonoidHom.ext fun γ => ?_)
    have h1 : φ g.toMul = 1 := by
      revert h
      generalize φ g.toMul = a
      revert a
      decide
    rw [key φ γ, h1, one_zpow]
    rfl
  ext γ
  rw [key χ γ, key χ' γ, val χ hχ, val χ' hχ']

/-- If the first homology is infinite cyclic, the fundamental group maps onto the group with two
elements. -/
theorem exists_monoidHom_zmod_two_surjective [PathConnectedSpace X] (x : X)
    (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) ≃+ ℤ) :
    ∃ χ : FundamentalGroup X x →* Multiplicative (ZMod 2), Function.Surjective χ := by
  let φ : Additive (FundamentalGroup X x) →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp (e.toAddMonoidHom.comp (intLoopClass x))
  refine ⟨AddMonoidHom.toMultiplicativeRight φ, fun a => ?_⟩
  obtain ⟨g, hg⟩ := intLoopClass_surjective x (e.symm (a.toAdd.val : ℤ))
  refine ⟨g.toMul, ?_⟩
  show Multiplicative.ofAdd (φ g) = a
  simp [φ, hg]

/-- The class of the image of a loop, with the base point renamed. -/
theorem intLoopClass_mapOfEq {E : Type} [TopologicalSpace E] (f : C(E, X)) {a : E} {x : X}
    (h : f a = x) (γ : FundamentalGroup E a) :
    intLoopClass x (Additive.ofMul (FundamentalGroup.mapOfEq f h γ)) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom (intLoopClass a (Additive.ofMul γ)) := by
  subst h
  rw [Hurewicz.loopClass_map]
  congr 2
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

variable {E : Type} [TopologicalSpace E] {p : E → X} {W : Type} [TopologicalSpace W]
  [PathConnectedSpace W]

/-- **Connected preimages.**  In a connected covering with two sheets of a path-connected space,
the preimage of the image of a path-connected space that maps onto the first integral homology is
path-connected. -/
theorem isPathConnected_preimage_range [PathConnectedSpace X] [PathConnectedSpace E]
    (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2) (g : C(W, X))
    (hg : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)).hom) :
    IsPathConnected (p ⁻¹' range g) := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  have hne : Nonempty (p ⁻¹' {g w₀}) := (Nat.card_pos_iff.1 (by rw [h2]; norm_num)).1
  obtain ⟨e₀⟩ := hne
  obtain ⟨χ, hχ, hχe⟩ := hp.exists_monoidHom_zmod_two (h2 _) e₀
  have hd : ∃ d : Path w₀ w₀,
      hp.monodromy (Path.Homotopic.Quotient.mk (d.map g.continuous)) e₀ ≠ e₀ := by
    obtain ⟨γ, hγ⟩ : ∃ γ, χ γ ≠ 1 := by
      by_contra h
      push Not at h
      exact hχ (MonoidHom.ext h)
    obtain ⟨c, hc⟩ := hg (intLoopClass (g w₀) (Additive.ofMul γ))
    obtain ⟨d, rfl⟩ := intLoopClass_surjective w₀ c
    rw [Hurewicz.loopClass_map] at hc
    induction d using Additive.rec with | ofMul d => ?_
    induction d using Path.Homotopic.Quotient.ind with | mk d => ?_
    refine ⟨d, fun hm => hγ ?_⟩
    rw [← monoidHom_apply_eq_of_loopClass_eq χ hc]
    exact (hχe _).1 hm
  obtain ⟨d, hd⟩ := hd
  refine ⟨e₀.1, by rw [mem_preimage, e₀.2]; exact mem_range_self _, fun {a} ha => ?_⟩
  obtain ⟨w, hw⟩ := ha
  -- lifts of paths in `W` stay in the preimage
  have lift : ∀ {u v : W} (δ : Path u v) (e : p ⁻¹' {g u}),
      JoinedIn (p ⁻¹' range g) e.1
        (hp.monodromy (Path.Homotopic.Quotient.mk (δ.map g.continuous)) e).1 := by
    intro u v δ e
    have h0 : ((δ.map g.continuous : Path _ _) : C(unitInterval, X)) 0 = p e := by
      simpa using e.2.symm
    refine ⟨⟨hp.liftPath _ e.1 h0, hp.liftPath_zero _ _ _, rfl⟩, fun t => ?_⟩
    exact ⟨δ t, (congrFun (hp.liftPath_lifts _ e.1 h0) t).symm⟩
  have h1 := lift (PathConnectedSpace.somePath w w₀) ⟨a, hw.symm⟩
  set b := hp.monodromy (Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath w w₀).map g.continuous)) ⟨a, hw.symm⟩ with hb
  obtain ⟨e₁, -, huniq⟩ := (Nat.card_eq_two_iff' e₀).1 (h2 _)
  by_cases hbe : b = e₀
  · exact (hbe ▸ h1).symm
  · have h3 := lift d e₀
    rw [(huniq _ hd).trans (huniq b hbe).symm] at h3
    exact h3.trans h1.symm

omit [PathConnectedSpace W] in
/-- A loop of `W` whose image lifts to a loop gives a class of the preimage with the same
image in the base. -/
theorem exists_map_eq_of_monodromy_eq (hp : IsCoveringMap p) (g : C(W, X)) {w₀ : W}
    (e₀ : p ⁻¹' {g w₀}) (d : Path w₀ w₀)
    (hfix : hp.monodromy (Path.Homotopic.Quotient.mk (d.map g.continuous)) e₀ = e₀) :
    ∃ c, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ((⟨p, hp.continuous⟩ : C(E, X)).comp
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' range g), E))))).hom c =
      intLoopClass (g w₀) (Additive.ofMul (FundamentalGroup.map g w₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk d)))) := by
  obtain ⟨a, ha⟩ := e₀
  have ha' : p a = g w₀ := ha
  have h0 : ((d.map g.continuous : Path _ _) : C(unitInterval, X)) 0 = p a := by
    simpa using ha'.symm
  let L := hp.liftPath ((d.map g.continuous : Path _ _) : C(unitInterval, X)) a h0
  have hLp : ∀ t, p (L t) = g (d t) := fun t => congrFun (hp.liftPath_lifts _ a h0) t
  have hL1 : L 1 = a := congrArg Subtype.val hfix
  let δ : Path (⟨a, w₀, ha'.symm⟩ : ↥(p ⁻¹' range g)) ⟨a, w₀, ha'.symm⟩ :=
    { toFun := fun t => ⟨L t, d t, (hLp t).symm⟩
      continuous_toFun := L.continuous.subtype_mk _
      source' := Subtype.ext (hp.liftPath_zero _ _ _)
      target' := Subtype.ext hL1 }
  refine ⟨intLoopClass _ (Additive.ofMul (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk δ))), ?_⟩
  refine (intLoopClass_mapOfEq ((⟨p, hp.continuous⟩ : C(E, X)).comp _)
    (show p a = g w₀ from ha') _).symm.trans ?_
  refine congrArg (fun z => intLoopClass (g w₀) (Additive.ofMul z)) ?_
  rw [FundamentalGroup.mapOfEq_apply]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hLp))

/-- Twice a class of the base that comes from `W` comes from the preimage of `W`. -/
theorem exists_map_eq_add_self [PathConnectedSpace X] [PathConnectedSpace E]
    (hp : IsCoveringMap p) (hs : Function.Surjective p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
    (g : C(W, X))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of W)) :
    ∃ c', (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ((⟨p, hp.continuous⟩ : C(E, X)).comp
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' range g), E))))).hom c' =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom g)).hom (c + c) := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  obtain ⟨a, ha⟩ := hs (g w₀)
  let e₀ : p ⁻¹' {g w₀} := ⟨a, ha⟩
  obtain ⟨χ, -, hχ⟩ := hp.exists_monoidHom_zmod_two (h2 _) e₀
  obtain ⟨d, rfl⟩ := intLoopClass_surjective w₀ c
  induction d using Additive.rec with | ofMul d => ?_
  obtain ⟨d', hd'⟩ := Quotient.exists_rep (d * d)
  rw [← map_add, ← ofMul_mul, ← hd', Hurewicz.loopClass_map]
  refine exists_map_eq_of_monodromy_eq hp g e₀ d' ((hχ _).2 ?_)
  show χ (FundamentalGroup.map g w₀ (Quotient.mk _ d')) = 1
  rw [hd', map_mul, map_mul]
  generalize χ (FundamentalGroup.map g w₀ d) = z
  revert z
  decide

/-- **Splitting off a preimage.**  In a connected double covering, a first homology class of the
covering space differs by a class with image zero from one of the preimage of a path-connected
space that maps onto the first homology of the base. -/
theorem exists_map_sub_eq_zero [PathConnectedSpace X] [PathConnectedSpace E]
    (hp : IsCoveringMap p) (hs : Function.Surjective p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
    (g : C(W, X))
    (hg : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)).hom)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E)) :
    ∃ c, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨p, hp.continuous⟩)).hom
      (x - (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(p ⁻¹' range g), E)))).hom c) = 0 := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  obtain ⟨a, ha⟩ := hs (g w₀)
  let e₀ : p ⁻¹' {g w₀} := ⟨a, ha⟩
  obtain ⟨χ, -, hχ⟩ := hp.exists_monoidHom_zmod_two (h2 _) e₀
  obtain ⟨γ, rfl⟩ := intLoopClass_surjective a x
  induction γ using Additive.rec with | ofMul γ => ?_
  let ζ := FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ ha γ
  have hζ : χ ζ = 1 := (hχ ζ).1 ((hp.mem_range_mapOfEq_iff e₀ ζ).1 ⟨γ, rfl⟩)
  obtain ⟨c, hc⟩ := hg (intLoopClass (g w₀) (Additive.ofMul ζ))
  obtain ⟨d, rfl⟩ := intLoopClass_surjective w₀ c
  rw [Hurewicz.loopClass_map] at hc
  induction d using Additive.rec with | ofMul d => ?_
  induction d using Path.Homotopic.Quotient.ind with | mk d => ?_
  obtain ⟨c', hc'⟩ := exists_map_eq_of_monodromy_eq hp g e₀ d
    ((hχ _).2 ((monoidHom_apply_eq_of_loopClass_eq χ hc).trans hζ))
  refine ⟨c', ?_⟩
  rw [map_sub, sub_eq_zero, ← intLoopClass_mapOfEq ⟨p, hp.continuous⟩ ha, ← hc]
  rw [TopCat.ofHom_comp, Functor.map_comp] at hc'
  exact hc'.symm

end CassonGordon
