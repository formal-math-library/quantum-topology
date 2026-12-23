import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalCriterion
import Canon.Bridge.Proofs.InfinityCat.Sifted.BinaryCoproducts
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.PresentableAlgebras.ConservativeDensity
import Canon.Lemmas.InfinityCat.PresentableAlgebras.CounitCylinders
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.PresentableAlgebras.SmallRetract
import Canon.Lemmas.InfinityCat.PullbackSliceColimit
import Canon.Lemmas.InfinityCat.SmallModelComma
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces

/-!
# Every object is a small sifted colimit of free objects

Let `F ⊣ G` with `G` conservative and preserving small sifted colimits, which exist in `D`, and
let `C` have binary coproducts.  For an object `d` choose a small set of arrows to `d` out of
values of `F` that contains the counit and is closed under the construction `Ψ` of
`InfinityCat.Adjunction.exists_counit_cylinders` and under coproducts.  The full subcategory on it
is sifted, and the density criterion makes `d` the colimit over it, or over a small deformation
retract of it.

This takes the place of the bar resolution of Lurie, *Higher algebra*, Proposition 4.7.3.14.

## Main results

* `InfinityCat.Adjunction.exists_small_overObjects`: the small set of arrows.
* `InfinityCat.Adjunction.exists_siftedColimit_free`: the sifted colimit.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.DiscreteDiagram (sset)

namespace InfinityCat.Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

attribute [local instance] quasicategory_obj

/-- Two arrows to `d` out of free objects have a coproduct out of a free object. -/
theorem exists_coproduct_free (adj : InfinityCat.Adjunction F G)
    (hC : HasColimitsOfShape (sset (ULift.{u} Bool)) C.obj) (d : D.obj _⦋0⦌)
    (a b : (overObjects (𝟙 D.obj) d) _⦋0⦌) (ca cb : C.obj _⦋0⦌)
    (ha : (overObjects.base (𝟙 D.obj) d).app _ a = F.hom.app _ ca)
    (hb : (overObjects.base (𝟙 D.obj) d).app _ b = F.hom.app _ cb) :
    ∃ (h : sset (ULift.{u} Bool) ⊗ Δ[1] ⟶ overObjects (𝟙 D.obj) d)
      (c : (overObjects (𝟙 D.obj) d) _⦋0⦌),
      ι₀ ≫ h = DiscreteDiagram.hom (fun t => bif t.down then a else b) ∧ IsColimitCocone h c ∧
        ∃ x, (overObjects.base (𝟙 D.obj) d).app _ c = F.hom.app _ x := by
  let q : sset (ULift.{u} Bool) ⟶ C.obj := DiscreteDiagram.hom fun t => bif t.down then ca else cb
  obtain ⟨h₀, x₀, hq, hh₀⟩ := hC q
  have hF := adj.isColimitCocone_comp hh₀
  have hp : q ≫ F.hom =
      DiscreteDiagram.hom (fun t => bif t.down then a else b) ≫ overObjects.base (𝟙 D.obj) d := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t => ?_
    refine (NatTrans.naturality_apply F.hom (n.unop.const ⦋0⦌ 0).op _).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (overObjects.base (𝟙 D.obj) d)
      (n.unop.const ⦋0⦌ 0).op (bif t.down then a else b)).symm
    obtain ⟨_ | _⟩ := t
    · exact congrArg _ hb.symm
    · exact congrArg _ ha.symm
  obtain ⟨h, c, hh, hc, -, hx⟩ := exists_isColimitCocone_of_isPullback
    (IsPullback.of_hasPullback (𝟙 D.obj) (altSliceOver.forget (SSet.yonedaEquiv.symm d)))
    (DiscreteDiagram.hom fun t => bif t.down then a else b) (h₀ := h₀ ≫ F.hom)
    (x₀ := F.hom.app _ x₀) (by rw [← Category.assoc, hq, hp]; rfl) hF
    (by rw [Category.comp_id]; exact hF)
  exact ⟨h, c, hh, hc, x₀, hx⟩

/-- A small set of arrows to `d` out of free objects that contains a given one and is closed
under a given endomorphism and under coproducts. -/
theorem exists_small_overObjects (adj : InfinityCat.Adjunction F G)
    (hC : HasColimitsOfShape (sset (ULift.{u} Bool)) C.obj) (d : D.obj _⦋0⦌)
    (top : (overObjects (𝟙 D.obj) d) _⦋0⦌)
    (htop : ∃ x, (overObjects.base (𝟙 D.obj) d).app _ top = F.hom.app _ x)
    (Ψ : overObjects (𝟙 D.obj) d ⟶ overObjects (𝟙 D.obj) d)
    (hΨ : ∀ e : (overObjects (𝟙 D.obj) d) _⦋0⦌, ∃ x, (overObjects.base (𝟙 D.obj) d).app _ (Ψ.app _ e) = F.hom.app _ x) :
    ∃ S : Set ((overObjects (𝟙 D.obj) d) _⦋0⦌), Small.{w} S ∧ top ∈ S ∧
      (∀ e ∈ S, Ψ.app _ e ∈ S) ∧
      (∀ e ∈ S, ∃ x, (overObjects.base (𝟙 D.obj) d).app _ e = F.hom.app _ x) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∃ (h : sset (ULift.{u} Bool) ⊗ Δ[1] ⟶ overObjects (𝟙 D.obj) d),
        ∃ c ∈ S, ι₀ ≫ h = DiscreteDiagram.hom (fun t => bif t.down then a else b) ∧
          IsColimitCocone h c := by
  let E := overObjects (𝟙 D.obj) d
  let P : Set (E _⦋0⦌) := {e | ∃ x, (overObjects.base (𝟙 D.obj) d).app _ e = F.hom.app _ x}
  have hex : ∀ a b : E _⦋0⦌, ∃ c ∈ P, a ∈ P → b ∈ P →
      ∃ h : sset (ULift.{u} Bool) ⊗ Δ[1] ⟶ E,
        ι₀ ≫ h = DiscreteDiagram.hom (fun t => bif t.down then a else b) ∧
          IsColimitCocone h c := fun a b => by
    by_cases hab : a ∈ P ∧ b ∈ P
    · obtain ⟨⟨ca, ha⟩, cb, hb⟩ := hab
      obtain ⟨h, c, hh, hc, hx⟩ := adj.exists_coproduct_free hC d a b ca cb ha hb
      exact ⟨c, hx, fun _ _ => ⟨h, hh, hc⟩⟩
    · exact ⟨top, htop, fun ha hb => absurd ⟨ha, hb⟩ hab⟩
  choose cop hcopP hcop using hex
  let step : Set (E _⦋0⦌) → Set (E _⦋0⦌) := fun A =>
    A ∪ (fun e : E _⦋0⦌ => Ψ.app _ e) '' A ∪ Set.range fun p : ↥A × ↥A => cop p.1.1 p.2.1
  obtain ⟨T, hT₀, hT⟩ : ∃ T : ℕ → Set (E _⦋0⦌), T 0 = {top} ∧ ∀ n, T (n + 1) = step (T n) :=
    ⟨fun n => step^[n] {top}, rfl, fun n => Function.iterate_succ_apply' step n {top}⟩
  have hsmall : ∀ n, Small.{w} ↥(T n) := fun n => by
    induction n with
    | zero => rw [hT₀]; infer_instance
    | succ n ih =>
      rw [hT]
      have := ih
      infer_instance
  have hP : ∀ n, T n ⊆ P := fun n => by
    induction n with
    | zero => rw [hT₀]; exact fun e he => (Set.mem_singleton_iff.1 he).symm ▸ htop
    | succ n ih =>
      rw [hT]
      rintro _ ((he | ⟨e, -, rfl⟩) | ⟨p, rfl⟩)
      exacts [ih he, hΨ e, hcopP _ _]
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => by
    rw [hT]
    exact Set.subset_union_left.trans Set.subset_union_left
  refine ⟨⋃ n, T n, small_iUnion _, Set.mem_iUnion.2 ⟨0, by rw [hT₀]; exact rfl⟩, fun e he => ?_, fun e he => ?_,
    fun a ha b hb => ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 he
    exact Set.mem_iUnion.2 ⟨n + 1, by rw [hT]; exact Or.inl (Or.inr ⟨e, hn, rfl⟩)⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 he
    exact hP n hn
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hb
    have ha' := hmono (le_max_left m n) hm
    have hb' := hmono (le_max_right m n) hn
    obtain ⟨h, hh, hc⟩ := hcop a b (hP _ ha') (hP _ hb')
    exact ⟨h, cop a b, Set.mem_iUnion.2 ⟨max m n + 1, by
      rw [hT]; exact Or.inr ⟨(⟨a, ha'⟩, ⟨b, hb'⟩), rfl⟩⟩, hh, hc⟩

/-- Under a conservative right adjoint that preserves small sifted colimits every object is a
small sifted colimit of free objects. -/
theorem exists_siftedColimit_free (adj : InfinityCat.Adjunction F G)
    (hG : IsConservative G.hom) (hD : HasSmallFillers.{w} D.obj)
    (hC : HasColimitsOfShape (sset (ULift.{u} Bool)) C.obj)
    (hsift : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K → HasColimitsOfShape K D.obj)
    (hGsift : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K →
      PreservesColimitsOfShape K G.hom) (d : D.obj _⦋0⦌) :
    ∃ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n)) (φ : J ⊗ Δ[1] ⟶ D.obj),
      IsSifted J ∧ IsColimitCocone φ d ∧
        ∀ v : J _⦋0⦌, ∃ x, (ι₀ ≫ φ).app _ v = F.hom.app _ x := by
  let E := overObjects (𝟙 D.obj) d
  let base : E ⟶ D.obj := overObjects.base _ d
  have : SSet.Quasicategory E := quasicategory_overObjects (𝟙 D.obj) d
  obtain ⟨top, Ψ, α, β, htop, htoph, hΨ, α₀, α₁, hα, β₀, β₁, hβ⟩ := adj.exists_counit_cylinders d
  have hΨfree : ∀ e : E _⦋0⦌, ∃ x, base.app _ (Ψ.app _ e) = F.hom.app _ x := fun e =>
    ⟨G.hom.app _ (base.app _ e), congrArg (fun f : E ⟶ D.obj => f.app _ e) hΨ⟩
  obtain ⟨S, hS, htopS, hΨS, hfree, hcop⟩ :=
    adj.exists_small_overObjects.{w} hC d top ⟨_, htop⟩ Ψ hΨfree
  let I : E.Subcomplex := fullSubcomplex E S
  have hI0 : ∀ z : (I : SSet.{u}) _⦋0⦌, z.1 ∈ S := fun z =>
    (vertex_mem_fullSubcomplex_iff _).1 z.2
  have : Small.{w} ((I : SSet.{u}) _⦋0⦌) := small_of_injective
    (f := fun z : (I : SSet.{u}) _⦋0⦌ => (⟨z.1, hI0 z⟩ : S))
    fun z z' h => Subtype.ext (congrArg (fun s : S => s.1) h)
  let t : (I : SSet.{u}) _⦋0⦌ := ⟨top, (vertex_mem_fullSubcomplex_iff _).2 htopS⟩
  have hpair : HasColimitsOfShape (sset (ULift.{u} Bool)) (I : SSet.{u}) := fun p => by
    let a := p.app (op ⦋0⦌) (⟨true⟩ : ULift.{u} Bool)
    let b := p.app (op ⦋0⦌) (⟨false⟩ : ULift.{u} Bool)
    obtain ⟨h, c, hcS, hh, hc⟩ := hcop a.1 (hI0 a) b.1 (hI0 b)
    have hp : p ≫ I.ι = ι₀ ≫ h := by
      rw [hh]
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_
      refine (congrArg Subtype.val (NatTrans.naturality_apply p (n.unop.const ⦋0⦌ 0).op s)).trans ?_
      obtain ⟨_ | _⟩ := s <;> rfl
    have hr : ∀ y : (sset (ULift.{u} Bool) ⊗ Δ[1] : SSet.{u}) _⦋0⦌, h.app _ y ∈ S := by
      rintro ⟨s, i⟩
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
      fin_cases j
      · exact (congrArg (fun f : sset (ULift.{u} Bool) ⟶ E => f.app _ s) hp) ▸
          hI0 (p.app _ s)
      · refine (congrArg (fun f : sset (ULift.{u} Bool) ⟶ E => f.app _ s) hc.choose).symm ▸ ?_
        exact (SSet.const_app_vertex c s).symm ▸ hcS
    refine ⟨Subcomplex.lift h (range_le_fullSubcomplex h hr),
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hcS⟩, ?_,
      isColimitCocone_of_comp_fullSubcomplex_ι _ _ (by rw [Subcomplex.lift_ι]; exact hc)⟩
    rw [← cancel_mono I.ι, Category.assoc, Subcomplex.lift_ι, hp]
  have hIfill : HasSmallFillers.{w} (I : SSet.{u}) :=
    HasSmallFillers.fullSubcomplex (HasSmallFillers.overObjects hD hD (𝟙 D.obj) d) S
  obtain ⟨J, hJ, j, r, H, hjr, H₀, H₁, Hj, hH⟩ := hIfill.exists_smallRetract
  have : SSet.Quasicategory J := quasicategory_of_retract j r hjr
  have hJsift : IsSifted J := isSifted_of_hasColimitsOfShape_pair ⟨r.app _ t⟩
    (hasColimitsOfShape_of_deformationRetract j r hjr H H₀ H₁ hH hpair)
  have hj : SSet.IsCofinal j :=
    (Export.isCofinal_iff_o j).1 (isCofinal_of_deformationRetract j r hjr H H₀ H₁ Hj)
  -- the cylinders restricted to the full subcategory
  let π : (I : SSet.{u}) ⟶ D.obj := I.ι ≫ base
  let φ : (I : SSet.{u}) ⊗ Δ[1] ⟶ D.obj := overObjects.homotopy I.ι
  have φ₀ : ι₀ ≫ φ = π := (overObjects.ι₀_homotopy _).trans (Category.comp_id _)
  have φ₁ : ι₁ ≫ φ = SSet.const d := overObjects.ι₁_homotopy _
  obtain ⟨kJ, x, hkJ₀, hkJ⟩ := hsift J hJ hJsift (j ≫ π)
  obtain ⟨k, z, k₀, hk⟩ :=
    (KanExtensions.exists_isColimitCocone_iff hj π).2 ⟨kJ, x, hkJ₀, hkJ⟩
  have k₁ : ι₁ ≫ k = SSet.const z := hk.choose
  have hkG : IsColimitCocone (k ≫ G.hom) (G.hom.app _ z) := by
    refine (KanExtensions.isColimitCocone_precomp_iff hj (ι₁_comp_comp_eq_const _ k₁)).1 ?_
    rw [← Category.assoc]
    exact hGsift J hJ hJsift _ _ ((KanExtensions.isColimitCocone_precomp_iff hj k₁).2 hk)
  have hlift : ∀ f : (I : SSet.{u}) ⊗ Δ[1] ⟶ E,
      (∀ v : (I : SSet.{u}) _⦋0⦌, (ι₀ ≫ f).app _ v ∈ S) →
      (∀ v : (I : SSet.{u}) _⦋0⦌, (ι₁ ≫ f).app _ v ∈ S) →
        ∀ y : ((I : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌, f.app _ y ∈ S := by
    rintro f h₀ h₁ ⟨v, i⟩
    obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases l
    · exact h₀ v
    · exact h₁ v
  have Ψr : ∀ v : (I : SSet.{u}) _⦋0⦌, (I.ι ≫ Ψ).app _ v ∈ S := fun v => hΨS _ (hI0 v)
  let ΨI : (I : SSet.{u}) ⟶ (I : SSet.{u}) :=
    Subcomplex.lift (I.ι ≫ Ψ) (range_le_fullSubcomplex _ Ψr)
  let αI : (I : SSet.{u}) ⊗ Δ[1] ⟶ (I : SSet.{u}) := Subcomplex.lift ((I.ι ▷ Δ[1]) ≫ α)
    (range_le_fullSubcomplex _ (hlift _ (by rw [ι₀_comp_assoc, α₀]; exact Ψr)
      (by rw [ι₁_comp_assoc, α₁, Category.comp_id]; exact hI0)))
  let βI : (I : SSet.{u}) ⊗ Δ[1] ⟶ (I : SSet.{u}) := Subcomplex.lift ((I.ι ▷ Δ[1]) ≫ β)
    (range_le_fullSubcomplex _ (hlift _ (by rw [ι₀_comp_assoc, β₀]; exact Ψr)
      fun v => by
        rw [ι₁_comp_assoc, β₁, comp_const, SSet.const_app_vertex]
        exact htopS))
  have ht : homotopyTrace φ t = homotopyTrace adj.counit d := by
    let v : (Δ[0] : SSet.{u}) ⟶ (I : SSet.{u}) := SSet.yonedaEquiv.symm t
    have hv : v ≫ I.ι = SSet.yonedaEquiv.symm top :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl)
    have e : (v ▷ Δ[1]) ≫ φ =
        ((SSet.const d : (Δ[0] : SSet.{u}) ⟶ D.obj) ▷ Δ[1]) ≫ adj.counit := by
      rw [← overObjects.homotopy_comp, hv, htoph]
    have hp := congrArg (homotopyTrace · (stdSimplex.obj₀Equiv.symm 0)) e
    rw [homotopyTrace_whiskerRight, homotopyTrace_whiskerRight, SSet.const_app_vertex,
      ← yonedaEquiv_zero, Equiv.apply_symm_apply] at hp
    exact hp
  have hφ : IsColimitCocone φ d := by
    refine adj.isColimitCocone_of_counit_cylinders hG φ₀ φ₁ (t := t) ht
      (Ψ := ΨI) (α := αI) (β := βI) ?_ ?_ ?_ ?_ ?_ ?_ k₀ hk hkG
    · rw [← cancel_mono I.ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι,
        ι₀_comp_assoc, α₀]
    · rw [← cancel_mono I.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, α₁,
        Category.comp_id, Category.id_comp]
    · rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, hα, ← comp_whiskerRight_assoc]
    · rw [← cancel_mono I.ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι,
        ι₀_comp_assoc, β₀]
    · rw [← cancel_mono I.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, β₁, comp_const,
        const_comp]
      rfl
    · rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, hβ, ← Category.assoc,
        ← Category.assoc, ← overObjects.homotopy_comp, Category.comp_id]
  refine ⟨J, hJ, (j ▷ Δ[1]) ≫ φ, hJsift,
    (KanExtensions.isColimitCocone_precomp_iff hj φ₁).2 hφ, fun v => ?_⟩
  rw [ι₀_comp_assoc, φ₀]
  exact hfree _ (hI0 (j.app _ v))

end InfinityCat.Adjunction
