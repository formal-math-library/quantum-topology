/-
Equivalent modular categories with roots give comparisons of their modular objects.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Unique
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.RibbonCompare
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.RibbonTransport
import Canon.Lemmas.BordismPresentation.Signature.Algebra.RootedCategory
import Canon.Lemmas.TensorCat.ModularCat

/-!
# From equivalences of rooted categories to comparisons of modular objects

* `Signature.app_loop_comm`: a braided equivalence which preserves the twists and the roots carries
  the composite `μ† ≫ μ` of one modular object to that of the other.
* `Signature.exists_cellsCompare_of_isEquivalent`: if the rooted categories of two modular objects
  are equivalent, an equivalence of their objects compares their balanced pseudomonoids and their
  composites `μ† ≫ μ`.
* `Signature.exists_iso_of_adjointsCompare`: then adjoints to which the first transports are
  isomorphic to those of the second.
-/

universe uC v u

open CategoryTheory Bicategory TensorCat
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

open FinSemisimpleLinCat DeligneSymMonBicat FactorScalars Classification TransportSquares

section Loop

variable {k : Type v} [Field k] [IsAlgClosed k] {A A' : FinSemisimpleLinCat.{v, v, u} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [RightRigidCategory A.carrier]
  [MonoidalCategory A'.carrier] [BraidedCategory A'.carrier] [RightRigidCategory A'.carrier]

/-- A braided equivalence which preserves the twists and the roots of the factors carries cells
which vanish away from the unit object and are the positive Gauss sums divided by the roots on the
factors to each other. -/
theorem app_loop_comm [IsMultifusion k A.carrier] [IsMultifusion k A'.carrier]
    (G : A.carrier ⥤ A'.carrier) [G.Braided] [G.Additive] [G.Linear k] [G.IsEquivalence]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {θ' : 𝟭 A'.carrier ≅ 𝟭 A'.carrier}
    (hG : PreservesTwist G θ θ') {u : 𝟙 A ⟶ 𝟙 A} {u' : 𝟙 A' ⟶ 𝟙 A'}
    (a : UnitFactor A.carrier → k) (a' : UnitFactor A'.carrier → k)
    (ha : ∀ s, a' (UnitFactor.map G s) = a s)
    (hu₀ : ∀ y : A.carrier, (∀ f : MonoidalCategoryStruct.tensorUnit A.carrier ⟶ y, f = 0) →
      (NatTrans.app u y : y ⟶ y) = 0)
    (hu₀' : ∀ y : A'.carrier, (∀ f : MonoidalCategoryStruct.tensorUnit A'.carrier ⟶ y, f = 0) →
      (NatTrans.app u' y : y ⟶ y) = 0)
    (hu : ∀ s : UnitFactor A.carrier,
      (NatTrans.app u (s.subobject : A.carrier) : (s.subobject : A.carrier) ⟶ s.subobject) =
        (s.gaussSum k θ 1 / a s) • 𝟙 (s.subobject : A.carrier))
    (hu' : ∀ s : UnitFactor A'.carrier,
      (NatTrans.app u' (s.subobject : A'.carrier) : (s.subobject : A'.carrier) ⟶ s.subobject) =
        (s.gaussSum k θ' 1 / a' s) • 𝟙 (s.subobject : A'.carrier))
    (x : A.carrier) :
    G.map (NatTrans.app u x : x ⟶ x) = (NatTrans.app u' (G.obj x) : G.obj x ⟶ G.obj x) := by
  have := IsLocallyFinite.hasKernels k A.carrier
  have := IsLocallyFinite.hasKernels k A'.carrier
  have hgen : GeneratesSummands fun i : TensorCat.SimpleClass A.carrier => i.out := fun x => by
    obtain ⟨d⟩ := TensorCat.nonempty_decomposition_out k (C := A.carrier) x
    exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
  let τ : G ⟶ G :=
    { app := fun y => G.map (NatTrans.app u y : y ⟶ y)
      naturality := fun y z f => by
        rw [← G.map_comp, ← G.map_comp]
        exact congrArg G.map (NatTrans.naturality u f) }
  let τ' : G ⟶ G :=
    { app := fun y => (NatTrans.app u' (G.obj y) : G.obj y ⟶ G.obj y)
      naturality := fun y z f => NatTrans.naturality u' (G.map f) }
  suffices h : τ = τ' from congrArg (fun t : G ⟶ G => t.app x) h
  refine hgen.natTrans_ext fun i => ?_
  change G.map (NatTrans.app u i.out : i.out ⟶ i.out) =
    (NatTrans.app u' (G.obj i.out) : G.obj i.out ⟶ G.obj i.out)
  by_cases h0 : ∀ f : MonoidalCategoryStruct.tensorUnit A.carrier ⟶ i.out, f = 0
  · rw [hu₀ _ h0, G.map_zero, hu₀' _ fun f => ?_]
    obtain ⟨f', hf'⟩ := G.map_surjective ((Functor.Monoidal.εIso G).inv ≫ f)
    rw [h0 f', G.map_zero] at hf'
    exact (cancel_epi (Functor.Monoidal.εIso G).inv).1 (hf'.symm.trans Limits.comp_zero.symm)
  obtain ⟨s, rfl⟩ := exists_eq_unitClass k (w := i) fun hrank => h0 fun f => by
    have := IsLocallyFinite.finite_hom (k := k) (MonoidalCategoryStruct.tensorUnit A.carrier) i.out
    rw [finrank_hom_comm_multifusion k] at hrank
    have := Module.finrank_zero_iff.1 hrank
    exact Subsingleton.elim f 0
  obtain ⟨e⟩ := nonempty_unitClass_iso (C := A.carrier) s
  let e' : G.obj (unitClass s).out ≅ ((UnitFactor.map G s).subobject : A'.carrier) :=
    G.mapIso e ≪≫ (UnitFactor.mapIso G s).symm
  have h1 : (NatTrans.app u (unitClass s).out : (unitClass s).out ⟶ (unitClass s).out) ≫ e.hom =
      e.hom ≫ (NatTrans.app u (s.subobject : A.carrier) :
        (s.subobject : A.carrier) ⟶ s.subobject) :=
    (NatTrans.naturality u e.hom).symm
  have h2 : (NatTrans.app u' (G.obj (unitClass s).out) :
      G.obj (unitClass s).out ⟶ G.obj (unitClass s).out) ≫ e'.hom =
      e'.hom ≫ (NatTrans.app u' ((UnitFactor.map G s).subobject : A'.carrier) :
        ((UnitFactor.map G s).subobject : A'.carrier) ⟶ (UnitFactor.map G s).subobject) :=
    (NatTrans.naturality u' e'.hom).symm
  rw [hu, Linear.comp_smul, Category.comp_id, ← Iso.eq_comp_inv, Linear.smul_comp,
    e.hom_inv_id] at h1
  rw [hu', UnitFactor.gaussSum_map k G hG, ha, Linear.comp_smul, Category.comp_id,
    ← Iso.eq_comp_inv, Linear.smul_comp, e'.hom_inv_id] at h2
  rw [h1, h2, G.map_smul]
  exact congrArg (_ • ·) (G.map_id _)

end Loop

variable {k : Type} [Field k] [IsAlgClosed k]

/-- If the rooted categories of two modular objects with both hexagons are equivalent, some
equivalence of their objects has squares comparing their pseudomonoids and carries `μ† ≫ μ` of
the first to that of the second. -/
theorem exists_cellsCompare_of_isEquivalent (V : DeligneSymMonBicat.{0, 0, uC} k)
    {D D' : ModularObjectData V.toSymMonBicat} (hD : D.IsModular) (hD' : D'.IsModular)
    (hH : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc D.braid)
    (hH' : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D'.mul D'.assoc D'.braid)
    {P P' : AnomalyRootedModularCat.{0, 0, uC} k} (hP : IsRootedCategoryOfData V D P)
    (hP' : IsRootedCategoryOfData V D' P') (h : P.IsEquivalent P') :
    ∃ (g : D.obj ⟶ D'.obj) (_ : Nonempty (Σ g' : D'.obj ⟶ D.obj, Canon.WeakInverse g g'))
      (sm : V.toSymMonBicat.monoidal.tensorHom g g ≫ D'.mul ≅ D.mul ≫ g)
      (se : 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit ≫ D'.unit ≅ D.unit ≫ g),
      CellsCompare V.toSymMonBicat g sm se D.assoc D.leftUnit D.rightUnit D.braid D.twist
        D'.assoc D'.leftUnit D'.rightUnit D'.braid D'.twist ∧
      SquareComm (idNat g) (idNat g) (D.muDagger ≫ D.mu) (D'.muDagger ≫ D'.mu) := by
  let A : FinSemisimpleLinCat.{0, 0, uC} k := D.obj
  let A' : FinSemisimpleLinCat.{0, 0, uC} k := D'.obj
  obtain ⟨i, j, hR, (θA : 𝟭 A.carrier ≅ 𝟭 A.carrier), hθ, hθA, hA, hz, hroot⟩ :=
    CategoryOfModularObject.exists_isMultimodular_category V D hD hH
  obtain ⟨i', j', hR', (θA' : 𝟭 A'.carrier ≅ 𝟭 A'.carrier), hθ', hθA', hA', hz', hroot'⟩ :=
    CategoryOfModularObject.exists_isMultimodular_category V D' hD' hH'
  choose a happ hsq hloop hano using hroot
  choose a' happ' hsq' hloop' hano' using hroot'
  let Q : AnomalyRootedModularCat.{0, 0, uC} k :=
    { carrier := A.carrier, twist := θA, isMultimodular := hθ, root := a, root_sq := hsq }
  let Q' : AnomalyRootedModularCat.{0, 0, uC} k :=
    { carrier := A'.carrier, twist := θA', isMultimodular := hθ', root := a', root_sq := hsq' }
  have hQ : IsRootedCategoryOfData V D Q :=
    ⟨CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 A.carrier).Additive,
      inferInstanceAs ((𝟭 A.carrier).Linear k), hA, fun X => hθA ▸ rfl, happ⟩
  have hQ' : IsRootedCategoryOfData V D' Q' :=
    ⟨CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 A'.carrier).Additive,
      inferInstanceAs ((𝟭 A'.carrier).Linear k), hA', fun X => hθA' ▸ rfl, happ'⟩
  obtain ⟨G, hGB, hGT, hGE, hGθ, hGa⟩ :=
    ((isEquivalent_of_isRootedCategoryOfData V hD hH hQ hP).trans h).trans
      (isEquivalent_of_isRootedCategoryOfData V hD' hH' hP' hQ')
  let _ : MonoidalCategory A.carrier := i
  let _ : BraidedCategory A.carrier := j
  let _ : RightRigidCategory A.carrier := hR
  let _ : MonoidalCategory A'.carrier := i'
  let _ : BraidedCategory A'.carrier := j'
  let _ : RightRigidCategory A'.carrier := hR'
  let G' : A.carrier ⥤ A'.carrier := G
  let _ : G'.Braided := hGB
  have : G'.Additive := hGT.additive
  have : G'.Linear k := hGT.linear
  have : G'.IsEquivalence := hGE
  let g : A ⟶ A' := ⟨G'⟩
  have : g.functor.IsEquivalence := hGE
  let _ : g.functor.Monoidal := inferInstanceAs G'.Monoidal
  have : IsMultifusion k A.carrier := hθ.1
  have : IsMultifusion k A'.carrier := hθ'.1
  obtain ⟨sm, se, ha, hl, hr, hc⟩ := exists_functor_squares
    (CategoryOfModularObject.cells hA) (CategoryOfModularObject.cells hA') g
    fun x y => Functor.LaxBraided.braided (F := G') x y
  refine ⟨g, nonempty_weakInverse_of_isEquivalence g, sm, se, ⟨ha, hl, hr, hc, ?_⟩, ?_⟩
  · rw [← hθA, ← hθA']
    exact twist_square g hGθ
  let u : 𝟙 A ⟶ 𝟙 A := D.muDagger ≫ D.mu
  let u' : 𝟙 A' ⟶ 𝟙 A' := D'.muDagger ≫ D'.mu
  have key := app_loop_comm G' (θ := θA) (θ' := θA') hGθ (u := u) (u' := u') a a'
    (fun s => (hGa s (UnitFactor.map G' s) ⟨(UnitFactor.mapIso G' s).symm⟩).symm)
    hz hz' hloop hloop'
  change g ◁ u' ≫ (idSquare g).hom = (idSquare g).hom ≫ u ▷ g
  refine generatesSummands_id.natTrans_ext ?_
  intro x
  simp only [app_comp, app_whiskerLeft, app_whiskerRight, app_rightUnitor_hom, app_leftUnitor_inv,
    Iso.trans_hom, Iso.symm_hom]
  simp only [Category.comp_id]
  refine (Category.comp_id _).trans ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact (key x).symm

/-- Adjoints to which the adjoints of a first modular object transport along an equivalence which
carries its composite `μ† ≫ μ` to that of a second are isomorphic to those of the second. -/
theorem exists_iso_of_adjointsCompare (V : DeligneSymMonBicat.{0, 0, uC} k)
    {D D' : ModularObjectData V.toSymMonBicat} (hD' : D'.IsModular)
    (hH' : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D'.mul D'.assoc D'.braid)
    {g : D.obj ⟶ D'.obj} (hg : Nonempty (Σ g' : D'.obj ⟶ D.obj, Canon.WeakInverse g g'))
    (hu : SquareComm (idNat g) (idNat g) (D.muDagger ≫ D.mu) (D'.muDagger ≫ D'.mu))
    {comul : D'.obj ⟶ V.toSymMonBicat.monoidal.tensorObj D'.obj D'.obj}
    {counit : D'.obj ⟶ V.toSymMonBicat.monoidal.tensorUnit.unit}
    {eta : 𝟙 (V.toSymMonBicat.monoidal.tensorObj D'.obj D'.obj) ⟶ D'.mul ≫ comul}
    {epsilon : comul ≫ D'.mul ⟶ 𝟙 D'.obj}
    {etaDagger : D'.mul ≫ comul ⟶ 𝟙 (V.toSymMonBicat.monoidal.tensorObj D'.obj D'.obj)}
    {epsilonDagger : 𝟙 D'.obj ⟶ comul ≫ D'.mul}
    {nu : 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit ⟶ D'.unit ≫ counit}
    {mu : counit ≫ D'.unit ⟶ 𝟙 D'.obj}
    {nuDagger : D'.unit ≫ counit ⟶ 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit}
    {muDagger : 𝟙 D'.obj ⟶ counit ≫ D'.unit}
    (h₁ : ({ D' with
        comul := comul, counit := counit, eta := eta, epsilon := epsilon,
        etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
        nuDagger := nuDagger, muDagger := muDagger } :
          ModularObjectData V.toSymMonBicat).IsModular)
    {sm : V.toSymMonBicat.monoidal.tensorHom g g ≫ D'.mul ≅ D.mul ≫ g}
    {sd : g ≫ comul ≅ D.comul ≫ V.toSymMonBicat.monoidal.tensorHom g g}
    {se : 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit ≫ D'.unit ≅ D.unit ≫ g}
    {sc : g ≫ counit ≅ D.counit ≫ 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit}
    (h : AdjointsCompare D { D' with
      comul := comul, counit := counit, eta := eta, epsilon := epsilon,
      etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
      nuDagger := nuDagger, muDagger := muDagger } g sm sd se sc) :
    ∃ (δ : D'.comul ≅ comul) (γ : D'.counit ≅ counit),
      (D'.eta ≫ D'.mul ◁ δ.hom = eta ∧ δ.hom ▷ D'.mul ≫ epsilon = D'.epsilon ∧
        D'.epsilonDagger ≫ δ.hom ▷ D'.mul = epsilonDagger ∧
        D'.mul ◁ δ.hom ≫ etaDagger = D'.etaDagger) ∧
      D'.nu ≫ D'.unit ◁ γ.hom = nu ∧ γ.hom ▷ D'.unit ≫ mu = D'.mu ∧
        D'.muDagger ≫ γ.hom ▷ D'.unit = muDagger ∧
        D'.unit ◁ γ.hom ≫ nuDagger = D'.nuDagger :=
  CategoryOfModularObject.exists_iso_of_isModular V D' hD' hH' comul counit eta epsilon etaDagger
    epsilonDagger nu mu nuDagger muDagger h₁
    (eq_of_whiskerLeft_comp_eq hg (h.muDagger.comp h.mu) hu)

end BordismPresentation.Signature
