import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology

namespace SmallExtensionGammaWidening

open CategoryTheory Limits CategoryTheory.NFoldSimplicialObject DeltaGenerated unitInterval

/-- Segal's `Γ^op`, as in the module.
See more: Lurie, On the classification of topological field theories, Variant 3.5.17.

Catalogue: qt-con-symmetric-monoidal-structure-on-a-small-extension. -/
local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

/-- The two-point discrete space.
See more: Lurie, On the classification of topological field theories, Variant 3.5.17.

Catalogue: qt-con-symmetric-monoidal-structure-on-a-small-extension. -/
abbrev two : DeltaGenerated.{0} := DeltaGenerated.of (PUnit.{1} ⊕ PUnit.{1})

/-- The two-point space carries the discrete topology.
See more: Lurie, On the classification of topological field theories, Variant 3.5.17.

Catalogue: qt-con-symmetric-monoidal-structure-on-a-small-extension. -/
instance : DiscreteTopology two.obj := inferInstanceAs (DiscreteTopology (PUnit.{1} ⊕ PUnit.{1}))

/-- The constant Γ-object of 1-fold simplicial spaces at the two-point space.
See more: Lurie, On the classification of topological field theories, Variant 3.5.17.

Catalogue: qt-con-symmetric-monoidal-structure-on-a-small-extension. -/
abbrev twoΓ : Γᵒᵖ ⥤ NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  (Functor.const _).obj ((Functor.const _).obj two)

/-- A space with at most one point has trivial homotopy groups.
See more: Lurie, On the classification of topological field theories, Variant 3.5.17.

Catalogue: qt-con-symmetric-monoidal-structure-on-a-small-extension. -/
theorem homotopyGroup_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X] (N : Type*)
    (x : X) : Subsingleton (HomotopyGroup N X x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => congrArg _ (Subtype.ext
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- A map of Delta-generated spaces with a continuous two-sided inverse is a weak homotopy
equivalence.
See more: Lurie, On the classification of topological field theories, Variant 3.5.17.

Catalogue: qt-con-symmetric-monoidal-structure-on-a-small-extension. -/
theorem weakHomotopyEquivalences_of_inverse {X Y : DeltaGenerated.{0}} (f : X ⟶ Y)
    (g : C(Y, X)) (hgf : ∀ x, g (f.hom.hom x) = x) (hfg : ∀ y, f.hom.hom (g y) = y) :
    weakHomotopyEquivalences f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun N x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨γ⟩ := (Quotient.exact h : Joined (f.hom.hom a) (f.hom.hom b)).map g.continuous
    exact ZerothHomotopy.sound ((hgf a ▸ hgf b ▸ γ))
  · obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact ⟨ZerothHomotopy.mk (g y), congrArg ZerothHomotopy.mk (hfg y)⟩
  · induction a using Quotient.inductionOn with | _ p => ?_
    induction b using Quotient.inductionOn with | _ q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hp : g.comp (f.hom.hom.comp p.1) = p.1 := ContinuousMap.ext fun _ => hgf _
    have hq : g.comp (f.hom.hom.comp q.1) = q.1 := ContinuousMap.ext fun _ => hgf _
    exact Quotient.sound ⟨hp ▸ hq ▸ H.compContinuousMap g⟩
  · induction b using Quotient.inductionOn with | _ p => ?_
    refine ⟨Quotient.mk _ ⟨g.comp p.1, fun t ht => by
      rw [ContinuousMap.comp_apply, p.2 t ht, hgf]⟩, congrArg _ (Subtype.ext
        (ContinuousMap.ext fun _ => hfg _))⟩

/-- The zero coefficient system `K = C`, `q = 𝟙`, of degree `m` over any Γ-object (its fibres
are points).
See more: Lurie, On the classification of topological field theories, Variant 3.5.17.

Catalogue: qt-con-symmetric-monoidal-structure-on-a-small-extension. -/
def idSystem {n : ℕ} (C : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{0}) (m : ℕ) :
    MultiplicativeCoefficients C m where
  total := C
  proj := 𝟙 C
  zero := 𝟙 C
  zero_proj := Category.comp_id _
  fibration _ _ _ _ H hH := ⟨H, fun c => hH c, ContinuousMap.ext fun _ => rfl⟩
  fibre_homotopyGroup l k x _ _ _ _ :=
    haveI : Subsingleton {y : (C.obj l).obj k // (((𝟙 C : C ⟶ C).app l).app k).hom.hom y = x} :=
      ⟨fun a b => Subtype.ext (show a.1 = b.1 from a.2.trans b.2.symm)⟩
    homotopyGroup_subsingleton _ _
  fibre_pathConnected _ l k x :=
    haveI : Subsingleton {y : (C.obj l).obj k // (((𝟙 C : C ⟶ C).app l).app k).hom.hom y = x} :=
      ⟨fun a b => Subtype.ext (show a.1 = b.1 from a.2.trans b.2.symm)⟩
    ⟨⟨⟨x, rfl⟩⟩, fun a b => Subsingleton.elim a b ▸ Joined.refl a⟩
  fibre_comm _ l k x y _ _ :=
    haveI : Subsingleton {y : (C.obj l).obj k // (((𝟙 C : C ⟶ C).app l).app k).hom.hom y = x} :=
      ⟨fun a b => Subtype.ext (show a.1 = b.1 from a.2.trans b.2.symm)⟩
    (homotopyGroup_subsingleton (Fin 1) y).elim _ _
  special _ _ x := weakHomotopyEquivalences_of_inverse _
    ⟨fun _ => ⟨x, rfl⟩, continuous_const⟩ (fun y => Subtype.ext (show x = y.1 from y.2.symm))
    (fun z => funext fun i => Subtype.ext (z i).2.symm)
  complete _ h := h

/-- Fact (1), the declaration at the instance: over the non-special `twoΓ`, the symmetric
monoidal small extension by the zero class (`s = s'` the zero section of the zero system of
degree `2`) has, at `⟨0⟩`, a point over each point of `twoΓ⟨0⟩` under the forgetful map: the
extension's value at `⟨0⟩` is then, by `twoΓ_zero_not_pathConnected`, not path-connected, so not
special (not stated here; degenerate coefficients: the zero local system).
See more: Lurie, On the classification of topological field theories, Variant 3.5.17.
Catalogue: qt-con-symmetric-monoidal-structure-on-a-small-extension. -/
theorem smallExtensionGamma_twoΓ_fst_surjective (k : Fin 1 → SimplexCategoryᵒᵖ)
    (x : (twoΓ.obj ((0 : ℕ) : Γᵒᵖ)).obj k) :
    ∃ p : (((idSystem twoΓ 2).smallExtensionGamma (idSystem twoΓ 2).zeroSection
        (idSystem twoΓ 2).zeroSection).obj ((0 : ℕ) : Γᵒᵖ)).obj k,
      ((homotopyPullback.fst (idSystem twoΓ 2).zeroSection.1
        (idSystem twoΓ 2).zeroSection.1).app (((0 : ℕ) : Γᵒᵖ), k)).hom.hom p = x :=
  ⟨(⟨(ContinuousMap.const I
      (((idSystem twoΓ 2).zeroSection.1.app (((0 : ℕ) : Γᵒᵖ), k)).hom.hom x), x, x), rfl, rfl⟩ :
    ContinuousMap.HomotopyPullback
      ((idSystem twoΓ 2).zeroSection.1.app (((0 : ℕ) : Γᵒᵖ), k)).hom.hom
      ((idSystem twoΓ 2).zeroSection.1.app (((0 : ℕ) : Γᵒᵖ), k)).hom.hom), rfl⟩

/-- Fact (2), the dropped assumption fails at the instance: `twoΓ⟨0⟩` is not path-connected (at
any multi-index), so `twoΓ` is not special and is no symmetric monoidal (∞,1)-category in Segal's
model; the source takes `C` symmetric monoidal.
See more: Lurie, On the classification of topological field theories, Variant 3.5.17.
Catalogue: qt-con-symmetric-monoidal-structure-on-a-small-extension. -/
theorem twoΓ_zero_not_pathConnected (k : Fin 1 → SimplexCategoryᵒᵖ) :
    ¬ PathConnectedSpace ((twoΓ.obj ((0 : ℕ) : Γᵒᵖ)).obj k) := fun h => by
  obtain ⟨γ⟩ := h.joined (Sum.inl PUnit.unit) (Sum.inr PUnit.unit)
  have hc : γ 0 = γ 1 := PreconnectedSpace.constant (Y := two.obj) inferInstance γ.continuous
  exact Sum.inl_ne_inr (γ.source.symm.trans (hc.trans γ.target))

end SmallExtensionGammaWidening
