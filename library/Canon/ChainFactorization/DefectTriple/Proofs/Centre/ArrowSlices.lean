/-
Factorisations of an arrow as a slice of the slice under its source.
-/
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Bridge.Proofs.FactorizationHomology.Finality.Pullback
import Canon.Bridge.Proofs.InfinityCat.BalancedRestriction.FullPart
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.SliceCoCartesian
import Canon.Bridge.Proofs.InfinityCat.SliceStronglyInitial
import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices

/-!
# Factorisations of an arrow

An arrow `h : a ⟶ u` of a quasicategory is at once a vertex of the slice under `a` and of the
slice over `u`.  The slice over it of the slice under `a` and the slice under it of the slice
over `u` are left fibrations over the slice over `u` with strongly initial vertices, so are
equivalent over it.  The leg of a factorisation has the same image in a strict Segal simplicial
set on both sides, so the equivalence carries one class of factorisations to the other.

See more: Lurie, *Higher topos theory*, Propositions 1.2.13.8 and 2.1.2.1.

## Main results

* `FieldTheoryResults.DefectTriple.isCofinal_legSlice`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {D E : SSet.{u}}

/-- In a strict Segal simplicial set the composite with an identity is the other edge. -/
theorem δ_one_eq_δ_zero_of_degenerate [E.IsStrictSegal] (S : E _⦋2⦌) {x : E _⦋0⦌}
    (h : E.δ 2 S = E.σ 0 x) : E.δ 1 S = E.δ 0 S := by
  have hS : S = E.σ 0 (E.δ 0 S) := by
    refine (StrictSegal.ofIsStrictSegal E).spineInjective (Path.ext' fun i => ?_)
    fin_cases i
    · show E.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op S =
        E.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op (E.σ 0 (E.δ 0 S))
      rw [show SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 by decide]
      change E.δ 2 S = E.δ 2 (E.σ 0 (E.δ 0 S))
      have hx : E.δ 1 (E.δ 0 S) = x :=
        (δ_comp_δ_apply (S := E) (i := 0) (j := 1) (Fin.zero_le _) S).symm.trans
          ((congrArg (E.δ 0) h).trans (δ_comp_σ_self_apply (S := E) (i := 0) x))
      rw [h, ← hx]
      exact (δ_comp_σ_of_gt_apply (S := E) (i := 1) (j := 0) (by decide) _).symm
    · show E.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op S =
        E.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op (E.σ 0 (E.δ 0 S))
      rw [show SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 by decide]
      exact (δ_comp_σ_self_apply (S := E) (i := 0) (E.δ 0 S)).symm
  exact (congrArg (E.δ 1) hS).trans (δ_comp_σ_succ_apply (S := E) (i := 0) _)

/-- The leg of the target of an edge of a slice, when that of the source is an identity. -/
theorem app_legEdge_δ_zero [E.IsStrictSegal] {p : (Δ[0] : SSet.{u}) ⟶ D} (t : D ⟶ E)
    (η : (altSlice p) _⦋1⦌) {x : E _⦋0⦌}
    (h : t.app _ (altSlice.legEdge ((altSlice p).δ 1 η) (stdSimplex.obj₀Equiv.symm 0)) = E.σ 0 x) :
    t.app _ (altSlice.legEdge ((altSlice p).δ 0 η) (stdSimplex.obj₀Equiv.symm 0)) =
      t.app _ ((altSlice.forget p).app _ η) := by
  let z : (Δ[0] : SSet.{u}).obj (op ⦋2⦌) :=
    stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  let a (θ : ⦋2⦌ ⟶ ⦋1⦌) : (Δ[1] : SSet.{u}).obj (op ⦋2⦌) := stdSimplex.objEquiv.symm θ
  let T (θ ψ : ⦋2⦌ ⟶ ⦋1⦌) : E _⦋2⦌ := t.app _ (η.1.1.app _ ((z, a θ), a ψ))
  have hδ : ∀ (θ ψ : ⦋2⦌ ⟶ ⦋1⦌) (j : Fin 3), E.δ j (T θ ψ) = t.app _ (η.1.1.app _
      ((stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
        stdSimplex.objEquiv.symm (SimplexCategory.δ j ≫ θ)),
        stdSimplex.objEquiv.symm (SimplexCategory.δ j ≫ ψ))) := fun θ ψ j => by
    refine (δ_naturality_apply (η.1.1 ≫ t) j _).symm.trans ?_
    refine congrArg (fun w => t.app _ (η.1.1.app _ w)) (Prod.ext (Prod.ext ?_ rfl) rfl)
    exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  have hleg : ∀ (j : Fin 2), altSlice.legEdge ((altSlice p).δ j η) (stdSimplex.obj₀Equiv.symm 0) =
      η.1.1.app _ ((stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
        stdSimplex.objEquiv.symm (SimplexCategory.σ 0 ≫ SimplexCategory.δ j)),
        stdSimplex.objEquiv.symm (𝟙 _)) := fun j => by
    refine congrArg (η.1.1.app _) (Prod.ext (Prod.ext ?_ ?_) ?_)
    · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
    · rfl
  -- the triangle through the target
  have h₁ : E.δ 2 (T (SimplexCategory.σ 0) (SimplexCategory.σ 1)) = E.σ 0 x := by
    rw [← h, hleg, hδ]
    exact congrArg₂ (fun (f g : ⦋1⦌ ⟶ ⦋1⦌) => t.app _ (η.1.1.app _
      ((stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
        stdSimplex.objEquiv.symm f), stdSimplex.objEquiv.symm g))) (by decide) (by decide)
  -- the triangle through the start
  have h₂ : E.δ 2 (T (SimplexCategory.σ 1) (SimplexCategory.σ 0)) =
      E.σ 0 (t.app _ (p.app _ (stdSimplex.obj₀Equiv.symm 0))) := by
    refine (hδ _ _ _).trans ((congrArg (t.app _) ?_).trans (σ_naturality_apply t 0 _))
    refine Eq.trans ?_ (σ_naturality_apply p 0 _)
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app η.2.1 (op ⦋1⦌))
      (((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0),
        stdSimplex.objEquiv.symm (SimplexCategory.δ 2 ≫ SimplexCategory.σ 1)) :
          ((Δ[0] : SSet.{u}) ⊗ Δ[1]).obj (op ⦋1⦌))).trans rfl)
    refine congrArg (η.1.1.app _) (Prod.ext (Prod.ext ?_ rfl) ?_)
    · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
    · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have e₁ := δ_one_eq_δ_zero_of_degenerate _ h₁
  have e₂ := δ_one_eq_δ_zero_of_degenerate _ h₂
  rw [hδ, hδ] at e₁ e₂
  refine (congrArg (t.app _) (hleg 0)).trans (Eq.trans ?_ (e₂.symm.trans (Eq.trans ?_
    (e₁.trans (congrArg (t.app _) ?_)))))
  · exact congrArg₂ (fun (f g : ⦋1⦌ ⟶ ⦋1⦌) => t.app _ (η.1.1.app _
      ((stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
        stdSimplex.objEquiv.symm f), stdSimplex.objEquiv.symm g))) (by decide) (by decide)
  · exact congrArg₂ (fun (f g : ⦋1⦌ ⟶ ⦋1⦌) => t.app _ (η.1.1.app _
      ((stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
        stdSimplex.objEquiv.symm f), stdSimplex.objEquiv.symm g))) (by decide) (by decide)
  · refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app η.2.2 (op ⦋1⦌))
      ((stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
        stdSimplex.objEquiv.symm (𝟙 _)) : ((Δ[0] : SSet.{u}) ⊗ Δ[1]).obj (op ⦋1⦌))).trans rfl)
    refine congrArg (η.1.1.app _) (Prod.ext (Prod.ext rfl ?_) ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl

/-- The map of slices of a left fibration is a left fibration. -/
theorem leftFibrations_mapTo {L : SSet.{u}} {π : L ⟶ D} (hπ : leftFibrations π) (h : L _⦋0⦌) :
    leftFibrations (SSet.overVertex.mapTo π h) := by
  rintro _ _ _ @⟨n, i, hi⟩
  constructor
  intro f g sq
  obtain ⟨l, hl, hlg⟩ := SSet.overVertex.exists_lift_horn_mapTo f g sq.w
    (fun τ hτ => by
      have := hπ _ (leftHornInclusions.intro i hi)
      have w : CommSq (f ≫ SSet.overVertex.forget h) Λ[n + 1, i].ι π τ := ⟨hτ⟩
      exact ⟨w.lift, w.fac_left, w.fac_right⟩)
    (fun s σ₀ τ _ _ hτ => by
      have := hπ _ (leftHornInclusions.intro i.castSucc (Fin.castSucc_lt_last i))
      have w : CommSq σ₀ Λ[n + 2, i.castSucc].ι π τ := ⟨hτ⟩
      exact ⟨w.lift, w.fac_left, w.fac_right⟩)
  exact ⟨⟨⟨l, hl, hlg⟩⟩⟩

/-- An equivalence of quasicategories is cofinal. -/
theorem isCofinal_of_isEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : InfinityCat.IsEquivalence f) : SSet.IsCofinal f := by
  have hX := hf.1
  have hY := hf.2.1
  obtain ⟨-, -, g, -, ε, ε₀, ε₁, hε⟩ := id hf
  have hs : SSet.IsEssentiallySurjective f := fun y => by
    obtain ⟨I⟩ := (Export.Higher.isInvertibleEdge_iff _).1 (hε y)
    refine ⟨g.app _ y, I.inv.ofEq ?_ ?_, isEquivalenceEdge_of_edge_eq
      (e := I.inv) rfl ⟨⟨_, I.invHomId, I.homInvId⟩⟩⟩
    · exact (δ_zero_component ε y).trans (congrArg (fun m : Y ⟶ Y => m.app _ y) ε₁)
    · exact (δ_one_component ε y).trans (congrArg (fun m : Y ⟶ Y => m.app _ y) ε₀)
  let e : X ⟶ (baseChange.complex f (𝟙 Y) : SSet.{u}) :=
    Subcomplex.lift (lift f (𝟙 X)) (by rintro m - ⟨x, rfl⟩; rfl)
  have : IsIso e := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun m => (isIso_iff_bijective _).2 ⟨fun x y h => congrArg (fun z => z.1.2) h,
      fun z => ⟨z.1.2, Subtype.ext (Prod.ext z.2.symm rfl)⟩⟩
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := exists_finalFactorisation_over
    (fun _ _ _ => inferInstance) _ (isWeakEquivalence_baseChange_pullback
      (isFullyFaithful_iff_isHomEquivalence.1 hf.isFullyFaithful) hs
      (p := 𝟙 Y) (fun _ _ _ => inferInstance) rfl)
  refine isCofinal_of_factorisation (i := e ≫ i)
    (rightAnodyne.comp_mem _ _ (rightAnodyne.of_isIso e) hi) ht htq ?_
  rw [Category.assoc, hiq]
  exact (Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)

variable (t : D ⟶ E) (R : E _⦋1⦌ → Prop)

/-- An arrow is in a class when the image of its leg is. -/
abbrev legClass {p : (Δ[0] : SSet.{u}) ⟶ D} (c : (altSlice p) _⦋0⦌) : Prop :=
  R (t.app _ (altSlice.legEdge c (stdSimplex.obj₀Equiv.symm 0)))

variable [Quasicategory D] [E.IsStrictSegal]

/-- **Factorisations of an arrow.** For a class of legs, the part of the slice over an arrow of
the slice under its source is cofinal in the slice over its target as soon as that of the slice
under it of the slice over its target is. -/
theorem isCofinal_legSlice {p : (Δ[0] : SSet.{u}) ⟶ D} (h : (altSlice p) _⦋0⦌) :
    ∃ s : (SSet.overVertex ((altSlice.forget p).app _ h)) _⦋0⦌,
      SSet.IsCofinal (((altSlice (SSet.const s :
        (Δ[0] : SSet.{u}) ⟶ SSet.overVertex ((altSlice.forget p).app _ h))).fullSubcomplex_o
          fun c => legClass (SSet.overVertex.forget _ ≫ t) R c).ι ≫ altSlice.forget _) →
      SSet.IsCofinal ((Canon.RelativeExtension.slice (legClass t R) h).ι ≫
        SSet.overVertex.mapTo (altSlice.forget p) h) := by
  obtain ⟨a, rfl⟩ : ∃ a, p = SSet.const a :=
    ⟨SSet.yonedaEquiv p, (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm :)⟩
  let L := altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D)
  let π : L ⟶ D := altSlice.forget _
  let S := SSet.overVertex (π.app _ h)
  have : Quasicategory L := by
    have := (altSlice.leftFibrations_forget (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D)).innerFibration
    exact quasicategory_of_innerFibration (altSlice.forget _)
  have : Quasicategory S :=
    SSet.quasicategory_overVertex _
  let i₀ := altSlice.coconeVertexOf (p := (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D)) (SSet.const a) a
    (SSet.comp_const _ _) (SSet.comp_const _ _)
  have hi₀ : InfinityCat.IsStronglyInitial i₀ := HomInitial.isStronglyInitial_identity a
  obtain ⟨d⟩ := IsStronglyInitial.nonempty_edge hi₀ h
  let v₀ : (SSet.overVertex h) _⦋0⦌ := ⟨d.edge, (congrArg (fun g => L.map g d.edge)
    (Quiver.Hom.unop_inj (show SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _) =
      SimplexCategory.δ 0 by decide))).trans d.tgt_eq⟩
  have hv₀ : (SSet.overVertex.forget h).app _ v₀ = i₀ :=
    (SSet.overVertex.forget_app_eq_δ v₀).trans d.src_eq
  have hv : InfinityCat.IsStronglyInitial v₀ :=
    IsStronglyInitial.overVertex_of_forget v₀ (hv₀ ▸ hi₀)
  let s := (SSet.overVertex.mapTo π h).app _ v₀
  let K := altSlice (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  let j := altSlice.coconeVertexOf (p := (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) (SSet.const s) s
    (SSet.comp_const _ _) (SSet.comp_const _ _)
  have hj : InfinityCat.IsStronglyInitial j := HomInitial.isStronglyInitial_identity s
  have hp : leftFibrations (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) :=
    altSlice.leftFibrations_forget _
  have hq : leftFibrations (SSet.overVertex.mapTo π h) :=
    leftFibrations_mapTo (altSlice.leftFibrations_forget _) h
  have hjs : (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).app _ j = s :=
    SSet.yonedaEquiv_const s
  obtain ⟨f, hf, hfj⟩ := leftFibrations.exists_map_of_isStronglyInitial hq
    (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) hj v₀ hjs.symm
  obtain ⟨g, hg, hgv⟩ := leftFibrations.exists_map_of_isStronglyInitial hp
    (SSet.overVertex.mapTo π h) hv j hjs
  -- the classes of the legs correspond
  have hclass : ∀ (c : K _⦋0⦌) (w : (SSet.overVertex h) _⦋0⦌) (η : Edge j c) (θ : Edge v₀ w),
      (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).app _ η.edge =
        (SSet.overVertex.mapTo π h).app _ θ.edge →
      (legClass (SSet.overVertex.forget (π.app _ h) ≫ t) R c ↔
        legClass t R ((SSet.overVertex.forget h).app _ w)) := fun c w η θ e => by
    have h₁ := app_legEdge_δ_zero (SSet.overVertex.forget (π.app _ h) ≫ t) η.edge
      (x := t.app _ ((SSet.overVertex.forget (π.app _ h)).app _ s)) (by
        rw [η.src_eq, altSlice.legEdge_coconeVertexOf]
        exact (congrArg (fun θ => (SSet.overVertex.forget (π.app _ h) ≫ t).app _
          (S.map (Quiver.Hom.op θ) s)) (Subsingleton.elim _ (SimplexCategory.σ (0 : Fin 1)))).trans
          (σ_naturality_apply (SSet.overVertex.forget (π.app _ h) ≫ t) 0 s))
    have h₂ := app_legEdge_δ_zero t ((SSet.overVertex.forget h).app _ θ.edge) (x := t.app _ a) (by
        rw [← δ_naturality_apply, θ.src_eq, hv₀, altSlice.legEdge_coconeVertexOf]
        exact (congrArg (fun θ => t.app _ (D.map (Quiver.Hom.op θ) a))
          (Subsingleton.elim _ (SimplexCategory.σ (0 : Fin 1)))).trans (σ_naturality_apply t 0 a))
    rw [η.tgt_eq] at h₁
    rw [← δ_naturality_apply, θ.tgt_eq] at h₂
    refine iff_of_eq (congrArg R (h₁.trans (Eq.trans ?_ h₂.symm)))
    refine congrArg (fun z => t.app _ z) ?_
    refine (congrArg ((SSet.overVertex.forget (π.app _ h)).app _) e).trans ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.overVertex.mapTo_forget π h) (op ⦋1⦌)) θ.edge
  let P : Set (K _⦋0⦌) := {c | legClass (SSet.overVertex.forget (π.app _ h) ≫ t) R c}
  let Q : Set ((SSet.overVertex h) _⦋0⦌) :=
    {w | legClass t R ((SSet.overVertex.forget h).app _ w)}
  have hfP : ∀ c, c ∈ P → f.app _ c ∈ Q := fun c hc => by
    obtain ⟨η⟩ := IsStronglyInitial.nonempty_edge hj c
    exact (hclass c _ η ((η.map f).ofEq hfj rfl)
      (congrArg (fun φ => φ.app _ η.edge) hf).symm).1 hc
  have hgQ : ∀ w, w ∈ Q → g.app _ w ∈ P := fun w hw => by
    obtain ⟨θ⟩ := IsStronglyInitial.nonempty_edge hv w
    exact (hclass _ w ((θ.map g).ofEq hgv rfl) θ (congrArg (fun φ => φ.app _ θ.edge) hg)).2 hw
  obtain ⟨η, η₀, η₁, hη⟩ := leftFibrations.areNaturallyEquivalent_of_isStronglyInitial hp hj
    (𝟙 K) (f ≫ g) (by rw [Category.id_comp, Category.assoc, hg, hf])
    ((congrArg (g.app _) hfj).trans hgv).symm
  obtain ⟨ε, ε₀, ε₁, hε⟩ := leftFibrations.areNaturallyEquivalent_of_isStronglyInitial hq hv
    (g ≫ f) (𝟙 _) (by rw [Category.id_comp, Category.assoc, hf, hg])
    ((congrArg (f.app _) hgv).trans hfj)
  have : Quasicategory K := by
    have := hp.innerFibration
    exact quasicategory_of_innerFibration (altSlice.forget _)
  have : Quasicategory (SSet.overVertex h) :=
    SSet.quasicategory_overVertex h
  obtain ⟨F, hF, hFe⟩ := exists_isEquivalence_restrict_fullSubcomplex η ε η₀ η₁ ε₀ ε₁
    hfP hgQ (fun x _ => hη x) fun y _ => hε y
  refine ⟨s, fun hs => ?_⟩
  have hQ : Canon.RelativeExtension.slice (legClass t R) h =
      InfinityCat.fullSubcomplex _ Q := FullPart.fullSubcomplex_o_eq _
  rw [FullPart.fullSubcomplex_o_eq] at hs
  rw [hQ]
  refine (isCofinal_of_isEquivalence hFe).of_comp ?_
  rw [reassoc_of% hF, hf]
  exact hs

end FieldTheoryResults.DefectTriple

end
