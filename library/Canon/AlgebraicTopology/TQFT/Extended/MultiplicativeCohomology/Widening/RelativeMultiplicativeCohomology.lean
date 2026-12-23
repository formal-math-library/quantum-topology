import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology

namespace RelativeMultiplicativeCohomologyWidening

open CategoryTheory Limits CategoryTheory.NFoldSimplicialObject DeltaGenerated unitInterval

/-- Segal's `Γ^op`, as in the module.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.

Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

/-- The one-point space.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.

Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The two-point discrete space.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.

Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
abbrev two : DeltaGenerated.{0} := DeltaGenerated.of (PUnit.{1} ⊕ PUnit.{1})

/-- The two-point space carries the discrete topology.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.

Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
instance : DiscreteTopology two.obj := inferInstanceAs (DiscreteTopology (PUnit.{1} ⊕ PUnit.{1}))

/-- The constant Γ-object of 1-fold simplicial spaces at the point.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.

Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
abbrev ptΓ : Γᵒᵖ ⥤ NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  (Functor.const _).obj ((Functor.const _).obj pt)

/-- The constant Γ-object of 1-fold simplicial spaces at the two-point space.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.

Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
abbrev twoΓ : Γᵒᵖ ⥤ NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  (Functor.const _).obj ((Functor.const _).obj two)

/-- The map of Γ-objects `f : twoΓ → ptΓ`, levelwise constant.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.

Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
abbrev f : twoΓ ⟶ ptΓ :=
  (Functor.const _).map ((Functor.const _).map
    (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩)))

/-- A space with at most one point has trivial homotopy groups.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.

Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
theorem homotopyGroup_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X] (N : Type*)
    (x : X) : Subsingleton (HomotopyGroup N X x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => congrArg _ (Subtype.ext
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- A map of Delta-generated spaces with a continuous two-sided inverse is a weak homotopy
equivalence.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.

Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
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
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.

Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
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

/-- Fact (1), the declaration at the instance: relative to `f : twoΓ → ptΓ`, with the zero
coefficient system of degree `1` on `ptΓ`, the relative group `H^1_⊗(ptΓ, twoΓ; 0)` (`k = 0`)
has at most one class (degenerate coefficients: the zero local system).
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.
Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
theorem relativeMultiplicativeCohomology_twoΓ_subsingleton :
    Subsingleton ((idSystem ptΓ 1).RelativeMultiplicativeCohomology f 0) := by
  have hL : ∀ s t : LiftSpace (Functor.uncurry.map (idSystem ptΓ 1).proj)
      (Functor.uncurry.map f), s = t := fun s t => Subtype.ext (by
    have hs := s.2; have ht := t.2
    simp only [idSystem, CategoryTheory.Functor.map_id, Category.comp_id] at hs ht
    rw [hs, ht])
  have : Subsingleton (RelativeSectionSpace (Functor.uncurry.map (idSystem ptΓ 1).proj)
      (Functor.uncurry.map f) (idSystem ptΓ 1).zeroSection) :=
    ⟨fun p p' => Subtype.ext (Prod.ext (Subtype.ext (by
      have hs := p.1.1.2; have ht := p'.1.1.2
      simp only [idSystem, CategoryTheory.Functor.map_id, Category.comp_id] at hs ht
      rw [hs, ht])) (ContinuousMap.ext fun _ => hL _ _))⟩
  exact homotopyGroup_subsingleton _ _

/-- Fact (2), the dropped assumption fails at the instance: `twoΓ⟨0⟩`, at the domain `twoΓ` of `f`,
is not
path-connected (at any multi-index), so `twoΓ` is not special and is no symmetric monoidal
(∞,1)-category in Segal's model; the source takes `D` symmetric monoidal.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.
Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
theorem twoΓ_zero_not_pathConnected (k : Fin 1 → SimplexCategoryᵒᵖ) :
    ¬ PathConnectedSpace ((twoΓ.obj ((0 : ℕ) : Γᵒᵖ)).obj k) := fun h => by
  obtain ⟨γ⟩ := h.joined (Sum.inl PUnit.unit) (Sum.inr PUnit.unit)
  have hc : γ 0 = γ 1 := PreconnectedSpace.constant (Y := two.obj) inferInstance γ.continuous
  exact Sum.inl_ne_inr (γ.source.symm.trans (hc.trans γ.target))

/-- The printed case back on the target: `ptΓ⟨0⟩` is path-connected (the point); `D′ = *` is the
choice made here.
See more: Lurie, On the classification of topological field theories, Remark 3.5.20.
Catalogue: qt-def-relative-multiplicative-cohomology-of-a-symmetric-monoidal-f. -/
theorem ptΓ_zero_pathConnected (k : Fin 1 → SimplexCategoryᵒᵖ) :
    PathConnectedSpace ((ptΓ.obj ((0 : ℕ) : Γᵒᵖ)).obj k) :=
  inferInstanceAs (PathConnectedSpace PUnit.{1})

end RelativeMultiplicativeCohomologyWidening
