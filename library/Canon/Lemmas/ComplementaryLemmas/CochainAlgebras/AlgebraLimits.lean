import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.SectionLimits
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpectraLimits
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.PrLLimits.DualityCones
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.SectionKan.AlgebraSections
import Canon.Lemmas.InfinityCat.SectionKan.Detection

/-!
# Limits of commutative algebras

In a symmetric monoidal infinity-category the value of a commutative algebra at `{*, 1, …, n}` is
the tuple of `n` copies of its underlying object. So commutative algebras have the limits that the
underlying infinity-category has (Lurie, *Higher algebra*, Corollary 3.2.2.5).

## Main results

* `ComplementaryLemmas.CochainAlgebras.exists_isFinalCone_commutativeAlgebras`
* `ComplementaryLemmas.CochainAlgebras.hasSmallLimits_commutativeAlgebras`
* `ComplementaryLemmas.CochainAlgebras.preservesSmallLimits_commutativeAlgebraForget`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComplementaryLemmas.CochainAlgebras

variable {L X Y : SSet.{u}}

section equivalence

variable [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y}

/-- An equivalence carries limit cones to limit cones. -/
theorem isFinalCone_comp_of_isEquivalence (hF : IsEquivalence F) {h : L ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : ι₀ ≫ h = const x) (hh : IsFinalCone h x) : IsFinalCone (h ≫ F) (F.app _ x) := by
  obtain ⟨p, hp⟩ : ∃ p, ι₁ ≫ h = p := ⟨_, rfl⟩
  obtain ⟨c, rfl, rfl⟩ := exists_coneCylinder_eq h x hx hp
  have := (isLimitCone_iff_isFinalCone _).1 ((mapsToLimit_iff_isLimitCone_coneSpaceMap F c).1
    (hF.mapsToLimit ⟨c, (isLimitCone_iff_isFinalCone c).2 hh⟩))
  rwa [InfinityCat.coneCylinder_coneSpaceMap, coneApex_coneSpaceMap] at this

/-- A quasicategory has the limits that an equivalent one has. -/
theorem exists_isFinalCone_of_isEquivalence (hF : IsEquivalence F)
    (hlim : ∀ d : L ⟶ Y, ∃ (h : L ⊗ Δ[1] ⟶ Y) (y : Y _⦋0⦌),
      ι₁ ≫ h = d ∧ ι₀ ≫ h = const y ∧ IsFinalCone h y) (d : L ⟶ X) :
    ∃ (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x := by
  obtain ⟨-, -, G, hFG, hGF⟩ := id hF
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, F, hGF.symm, hFG.symm⟩
  obtain ⟨h, y, h₁, h₀, hh⟩ := hlim (d ≫ F)
  refine FoundationalLemmas.SigmaInfinity.exists_isFinalCone_of_areNaturallyEquivalent
    (p' := d ≫ F ≫ G) (h := h ≫ G) (x := G.app _ y) ?_ ?_ ?_
    (isFinalCone_comp_of_isEquivalence hG h₀ hh)
  · have := hFG.comp_left d
    rwa [Category.comp_id] at this
  · rw [← Category.assoc, h₀, const_comp]
  · rw [← Category.assoc, h₁, Category.assoc]

end equivalence

section products

variable {ι : Type} {Z : ι → SSet.{u}}

/-- A cone in a product is a limit cone if its components are. -/
theorem isFinalCone_of_pi {h : L ⊗ Δ[1] ⟶ ∏ᶜ Z} {x : (∏ᶜ Z) _⦋0⦌}
    (hh : ∀ i, IsFinalCone (h ≫ Pi.π Z i) ((Pi.π Z i).app _ x)) : IsFinalCone h x := by
  intro n G e g₀ g₁ hG he
  choose F w f hw f₀ f₁ using fun i => hh i n (G ≫ Pi.π Z i) (e ≫ Pi.π Z i)
    (by rw [← Category.assoc, g₀, Category.assoc]) (by simp only [← Category.assoc, g₁])
    (by rw [← Category.assoc, hG]) (congrArg ((Pi.π Z i).app _) he)
  refine ⟨Pi.lift F, Pi.lift w, Pi.hom_ext _ _ fun i => ?_, Pi.hom_ext _ _ fun i => ?_,
    Pi.hom_ext _ _ fun i => ?_, Pi.hom_ext _ _ fun i => ?_⟩
  · rw [Category.assoc, Pi.lift_π, f]
  · rw [Category.assoc, Pi.lift_π, hw]
  · rw [Category.assoc, Pi.lift_π, f₀, Category.assoc, Pi.lift_π]
  · rw [Category.assoc, Pi.lift_π, f₁]
    simp only [Category.assoc]

/-- A product has limits, and they are formed in the factors. -/
theorem exists_isFinalCone_pi
    (hlim : ∀ i (d : L ⟶ Z i), ∃ (h : L ⊗ Δ[1] ⟶ Z i) (y : (Z i) _⦋0⦌),
      ι₁ ≫ h = d ∧ ι₀ ≫ h = const y ∧ IsFinalCone h y) (d : L ⟶ ∏ᶜ Z) :
    ∃ (h : L ⊗ Δ[1] ⟶ ∏ᶜ Z) (x : (∏ᶜ Z) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧
      IsFinalCone h x ∧ ∀ i, IsFinalCone (h ≫ Pi.π Z i) ((Pi.π Z i).app _ x) := by
  choose h y h₁ h₀ hh using fun i => hlim i (d ≫ Pi.π Z i)
  let x : (∏ᶜ Z) _⦋0⦌ := SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (y i))
  have hx : ∀ i, (Pi.π Z i).app _ x = y i := fun i => by
    rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  have hc : ∀ i, IsFinalCone (Pi.lift h ≫ Pi.π Z i) ((Pi.π Z i).app _ x) := fun i => by
    rw [Pi.lift_π, hx]
    exact hh i
  refine ⟨Pi.lift h, x, Pi.hom_ext _ _ fun i => ?_, Pi.hom_ext _ _ fun i => ?_,
    isFinalCone_of_pi hc, hc⟩
  · rw [Category.assoc, Pi.lift_π, h₁]
  · rw [Category.assoc, Pi.lift_π, h₀, const_comp, hx]

/-- The projections of a product whose factors have limits preserve them. -/
theorem isFinalCone_comp_pi [∀ i, Quasicategory (Z i)]
    (hlim : ∀ i (d : L ⟶ Z i), ∃ (h : L ⊗ Δ[1] ⟶ Z i) (y : (Z i) _⦋0⦌),
      ι₁ ≫ h = d ∧ ι₀ ≫ h = const y ∧ IsFinalCone h y) (i : ι) {h : L ⊗ Δ[1] ⟶ ∏ᶜ Z}
    {x : (∏ᶜ Z) _⦋0⦌} (hx : ι₀ ≫ h = const x) (hh : IsFinalCone h x) :
    IsFinalCone (h ≫ Pi.π Z i) ((Pi.π Z i).app _ x) := by
  obtain ⟨h', x', h₁, h₀, hh', hπ⟩ := exists_isFinalCone_pi hlim (ι₁ ≫ h)
  exact hh.comp_of_comp (Pi.π Z i) h₁.symm hx h₀ hh' (hπ i)

/-- The factors of an equivalence with a product whose factors have limits preserve limits. -/
theorem isFinalCone_comp_of_isEquivalence_pi [Quasicategory X] [∀ i, Quasicategory (Z i)]
    {G : ∀ i, X ⟶ Z i} (hG : IsEquivalence (Pi.lift G))
    (hlim : ∀ i (d : L ⟶ Z i), ∃ (h : L ⊗ Δ[1] ⟶ Z i) (y : (Z i) _⦋0⦌),
      ι₁ ≫ h = d ∧ ι₀ ≫ h = const y ∧ IsFinalCone h y) (i : ι) {h : L ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : ι₀ ≫ h = const x) (hh : IsFinalCone h x) : IsFinalCone (h ≫ G i) ((G i).app _ x) := by
  have := isFinalCone_comp_pi hlim i (by rw [← Category.assoc, hx, const_comp])
    (isFinalCone_comp_of_isEquivalence hG hx hh)
  rwa [Category.assoc, Pi.lift_π, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    Pi.lift_π] at this

end products

section algebras

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The fibres of a symmetric monoidal infinity-category have the limits that its underlying
infinity-category has, and the transports along the maps `ρ^i` preserve them. -/
theorem exists_rho_preserves_limits (hq : IsSymmetricMonoidal q)
    (hlim : ∀ d : L ⟶ (underlying q : SSet.{u}), ∃ (h : L ⊗ Δ[1] ⟶ (underlying q : SSet.{u}))
      (y : (underlying q : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const y ∧ IsFinalCone h y)
    (b : FinPtd.{u}) :
    (∀ d : L ⟶ (fibre (S := nerve FinPtd.{u}) q (nerveEquiv.symm b) : SSet.{u}),
      ∃ (h : L ⊗ Δ[1] ⟶ (fibre (S := nerve FinPtd.{u}) q (nerveEquiv.symm b) : SSet.{u}))
        (y : (fibre (S := nerve FinPtd.{u}) q (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌),
        ι₁ ≫ h = d ∧ ι₀ ≫ h = const y ∧ IsFinalCone h y) ∧
      ∀ i : Fin b.card, ∃ F : (fibre (S := nerve FinPtd.{u}) q (nerveEquiv.symm b) : SSet.{u}) ⟶
          fibre (S := nerve FinPtd.{u}) q (nerveEquiv.symm (FinPtd.of 1)),
        IsAssociatedFunctor (S := nerve FinPtd.{u}) q (nerve.edgeMk (FinPtd.rho b.card i)) F ∧
          ∀ h x, ι₀ ≫ h = const x → IsFinalCone (L := L) h x →
            IsFinalCone (h ≫ F) (F.app _ x) := by
  obtain ⟨G, hG, hE⟩ := FinPtd.exists_isAssociatedFunctor_rho hq b
  have hX := hE.1
  have := hE.2.1
  let q' : V ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q' := hq.isCoCartesianFibration.1
  have hY : Quasicategory (fibre q' (nerveEquiv.symm (FinPtd.of 1)) : SSet.{u}) :=
    quasicategory_fibre q' _
  refine ⟨exists_isFinalCone_of_isEquivalence hE fun d => ?_, fun i => ⟨G i, hG i, fun h x hx hh =>
    isFinalCone_comp_of_isEquivalence_pi hE (fun _ => hlim) i hx hh⟩⟩
  obtain ⟨h, x, h₁, h₀, hh, -⟩ := exists_isFinalCone_pi (fun _ => hlim) d
  exact ⟨h, x, h₁, h₀, hh⟩

/-- An inert map onto one point is one of the maps `ρ^i`. -/
theorem exists_eq_rho {b : FinPtd.{u}} {f : b ⟶ FinPtd.of 1} (hf : FinPtd.inertMaps f) :
    ∃ i, f = FinPtd.rho b.card i := by
  obtain ⟨i, hi, hu⟩ := hf (0 : Fin 1)
  refine ⟨i, funext fun j => ?_⟩
  change f j = if j = i then some (0 : Fin 1) else none
  split_ifs with h
  · subst h
    exact hi
  · by_contra hne
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
    exact h (hu j (hp.trans (congrArg some (Subsingleton.elim (α := Fin 1) p 0))))

/-- **Commutative algebras have the limits that the underlying infinity-category has**, and the
forgetful functor preserves them. -/
theorem exists_isFinalCone_commutativeAlgebras (hq : IsSymmetricMonoidal q)
    (hlim : ∀ d : L ⟶ (underlying q : SSet.{u}), ∃ (h : L ⊗ Δ[1] ⟶ (underlying q : SSet.{u}))
      (y : (underlying q : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const y ∧ IsFinalCone h y)
    (d : L ⟶ commutativeAlgebras q) :
    ∃ (h : L ⊗ Δ[1] ⟶ commutativeAlgebras q) (x : (commutativeAlgebras q) _⦋0⦌),
      ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x ∧
        IsFinalCone (h ≫ commutativeAlgebraForget q) ((commutativeAlgebraForget q).app _ x) := by
  let q' : V ⟶ nerve FinPtd.{u} := q
  have hc : IsCoCartesianFibration q' := hq.isCoCartesianFibration
  have : InnerFibration q' := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration q'
  have key := exists_isFinalCone_fullSections (L := L) (q := q') (u := 𝟙 (nerve FinPtd.{u}))
    (P := SectionKan.cartesianCondition q' (𝟙 _) FinPtd.inertMaps)
    (E := {e | ∃ (b : FinPtd.{u}) (i : Fin b.card),
      e = ComposableArrows.mk₁ (FinPtd.rho b.card i)}) hc
    (fun s => by
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s
      exact (exists_rho_preserves_limits hq hlim b).1)
    (by
      rintro _ ⟨b, i, rfl⟩
      obtain ⟨F, hF, hl⟩ := (exists_rho_preserves_limits hq hlim b).2 i
      exact ⟨_, _, nerve.edgeMk (FinPtd.rho b.card i), F, rfl, hF, hl⟩)
    (fun v hv => ⟨fun h => ?_, fun h => ?_⟩)
  · have main : ∀ A : ((ihom NFin.{u}).obj V).Subcomplex,
        A = fullSections q' (𝟙 (nerve FinPtd.{u}))
          (SectionKan.cartesianCondition q' (𝟙 (nerve FinPtd.{u})) FinPtd.inertMaps) →
        ∀ G : (A : SSet.{u}) ⟶ underlying q,
          G ≫ (underlying q).ι = A.ι ≫ evalVertex V (NFin.pt 1) → ∀ d : L ⟶ A,
            ∃ (h : L ⊗ Δ[1] ⟶ A) (x : (A : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧
              IsFinalCone h x ∧ IsFinalCone (h ≫ G) (G.app _ x) := by
      rintro _ rfl G hG d
      obtain ⟨h, x, h₁, h₀, hh, hv⟩ := key d
      obtain rfl : G = fullSectionsValue q' (𝟙 _) _ (nerveEquiv.symm (FinPtd.of 1)) :=
        (cancel_mono (underlying q).ι).1 hG
      exact ⟨h, x, h₁, h₀, hh, hv _⟩
    exact main _ (SectionKan.commutativeAlgebras_eq q') _ rfl d
  · rintro _ ⟨b, i, rfl⟩
    exact h _ (FinPtd.inertMaps_rho b.card i)
  · have ht := sections_vertex_comp ⟨v, hv⟩
    have := SectionKan.finPtd_mem_cartesianCondition hq _ ht fun b f hf => by
      obtain ⟨i, rfl⟩ := exists_eq_rho hf
      exact h _ ⟨b, i, rfl⟩
    rwa [Equiv.apply_symm_apply] at this

/-- In a simplicial set with small limits every small diagram has a final cone. -/
theorem exists_isFinalCone_of_hasSmallLimits [Quasicategory X] (hX : HasSmallLimits.{w} X)
    (hL : ∀ n, Small.{w} (L.obj n)) (d : L ⟶ X) :
    ∃ (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x := by
  obtain ⟨c, hc⟩ := hX L hL d
  exact ⟨_, _, ι₁_coneCylinder c, ι₀_coneCylinder c, (isLimitCone_iff_isFinalCone c).1 hc⟩

/-- **Commutative algebras have small limits** if the underlying infinity-category has. -/
theorem hasSmallLimits_commutativeAlgebras (hq : IsSymmetricMonoidal q)
    (hV : HasSmallLimits.{w} (underlying q : SSet.{u})) :
    HasSmallLimits.{w} (commutativeAlgebras q) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras q) := quasicategory_commutativeAlgebras
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  refine FoundationalLemmas.SigmaInfinity.hasSmallLimits_of_isFinalCone fun L hL d => ?_
  obtain ⟨h, x, h₁, h₀, hh, -⟩ :=
    exists_isFinalCone_commutativeAlgebras hq (exists_isFinalCone_of_hasSmallLimits hV hL) d
  exact ⟨h, x, h₁, h₀, hh⟩

/-- The forgetful functor from commutative algebras to the underlying infinity-category preserves
small limits. -/
theorem preservesSmallLimits_commutativeAlgebraForget (hq : IsSymmetricMonoidal q)
    (hV : HasSmallLimits.{w} (underlying q : SSet.{u})) :
    InfinityCat.PreservesSmallLimits.{w} (commutativeAlgebraForget q) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras q) := quasicategory_commutativeAlgebras
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  exact FoundationalLemmas.SigmaInfinity.preservesSmallLimits_of_isFinalCone fun L hL =>
    exists_isFinalCone_commutativeAlgebras hq (exists_isFinalCone_of_hasSmallLimits hV hL)

end algebras

end ComplementaryLemmas.CochainAlgebras
