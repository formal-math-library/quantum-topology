import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCone
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.SmallModel

/-!
# Units and tensor products are determined up to a contractible space of choices

Let `p : X ⟶ N(Fin_*)` be a symmetric monoidal infinity-category.  A tensor product of `n` objects
is read off from an object over `{*, 1, …, n}` with coCartesian arrows out of it over the maps
`ρ^i`, which end at the factors, and over the map to `{*, 1}`, which ends at the product.  By the
Segal condition the map from the simplicial set of these data to the factors is a trivial
fibration.  So for `n = 0` the data form a contractible simplicial set, and the units are the
products of its vertices; for `n = 2` the sections of the map to the factors form a contractible
simplicial set, and the tensor products are the products of these sections (compare Lurie,
*Higher algebra*, Remark 2.1.2.20).

## Main definitions and results

* `Checks.ContractibleChoices.productData p n`, with `factor` and `product`.
* `Checks.ContractibleChoices.exists_lift`: the lifts along the factors.
* `Checks.ContractibleChoices.trivialFibrations_toUnit_productData` and
  `Checks.ContractibleChoices.isUnitVertex_iff`, `Checks.ContractibleChoices.isUnitObject_iff`:
  the units.
* `Checks.ContractibleChoices.trivialFibrations_toUnit_sections` and
  `Checks.ContractibleChoices.isTensorProduct_iff`: the tensor products.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace Checks.ContractibleChoices

section Arrows

variable {X S K : SSet.{u}} {p : X ⟶ S}

/-- An edge, as a point of the simplicial set of arrows. -/
def edgePoint (f : S _⦋1⦌) : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj S :=
  toPath (snd _ _ ≫ SSet.yonedaEquiv.symm f)

/-- The start of the point of an edge. -/
theorem edgePoint_arrowEnd_zero {s t : S _⦋0⦌} (f : Edge s t) :
    edgePoint f.edge ≫ arrowEnd S 0 = SSet.const s := by
  rw [edgePoint, toPath_arrowEnd_zero, ι₀_snd_assoc, SSet.const_comp,
    yonedaEquiv_symm_app_vertex_zero, f.src_eq]

/-- The end of the point of an edge. -/
theorem edgePoint_arrowEnd_one {s t : S _⦋0⦌} (f : Edge s t) :
    edgePoint f.edge ≫ arrowEnd S 1 = SSet.const t := by
  rw [edgePoint, toPath_arrowEnd_one, ι₁_snd_assoc, SSet.const_comp,
    yonedaEquiv_symm_app_vertex_one, f.tgt_eq]

open coCartesianArrowsOver in
/-- A family of coCartesian arrows over an edge is a coCartesian transformation. -/
theorem exists_transformation {f : S _⦋1⦌} (s : K ⟶ coCartesianArrowsOver p (edgePoint f)) :
    ∃ h : K ⊗ Δ[1] ⟶ X, IsCoCartesianTransformation p f h ∧ ι₀ ≫ h = s ≫ start p _ ∧
      ι₁ ≫ h = s ≫ finish p _ := by
  refine ⟨ofPath (s ≫ arrow p _), ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · have h : (s ≫ arrow p _) ≫ (ihom Δ[1]).map p = s ≫ proj p _ ≫ edgePoint f := by
      rw [Category.assoc, arrow_map]
    have h' : ofPath (s ≫ arrow p (edgePoint f)) ≫ p = ofPath (s ≫ proj p _ ≫ edgePoint f) := by
      rw [← h, ofPath, ofPath, MonoidalClosed.uncurry_natural_right, Category.assoc]
    rw [h', ← Category.assoc]
    refine (congrArg ofPath (comp_toPath _ _)).trans ?_
    rw [ofPath_toPath, whiskerRight_snd_assoc]
  · have h := isCoCartesianEdge_arrow (s.app _ k)
    rw [← NatTrans.comp_app_apply, ihomEdge_app] at h
    rw [ofPath, comp_lift_assoc]
    simpa using h
  · rw [ι₀_ofPath, Category.assoc]
  · rw [ι₁_ofPath, Category.assoc]

open coCartesianArrowsOver in
/-- A coCartesian transformation over an edge is a family of coCartesian arrows. -/
theorem exists_arrows {f : S _⦋1⦌} {h : K ⊗ Δ[1] ⟶ X} (hh : IsCoCartesianTransformation p f h) :
    ∃ s : K ⟶ coCartesianArrowsOver p (edgePoint f), s ≫ start p _ = ι₀ ≫ h ∧
      s ≫ finish p _ = ι₁ ≫ h := by
  obtain ⟨s, -, hs⟩ := exists_lift (p := p) (g := edgePoint f) (stdSimplex.isTerminalObj₀.from K)
    (lift (snd Δ[1] K) (fst Δ[1] K) ≫ h) (by
      rw [edgePoint, comp_toPath, toPath, MonoidalClosed.uncurry_curry, Category.assoc, hh.1]
      simp) (fun k => by
      rw [comp_lift_assoc]
      simpa using hh.2 k)
  have hs' : s ≫ arrow p _ = toPath h := hs
  refine ⟨s, ?_, ?_⟩
  · rw [← toPath_arrowEnd_zero, ← hs', Category.assoc]
  · rw [← toPath_arrowEnd_one, ← hs', Category.assoc]

/-- A coCartesian transformation can be changed to end at any map that is naturally equivalent to
its end in the fibre. -/
theorem exists_changed_end [Quasicategory S] (hp : InnerFibration p) {s t : S _⦋0⦌} {f : Edge s t}
    {h : K ⊗ Δ[1] ⟶ X} (hh : IsCoCartesianTransformation p f.edge h)
    {g g' : K ⟶ (fibre p t : SSet.{u})} (h₁ : ι₁ ≫ h = g ≫ (fibre p t).ι)
    (hg : AreNaturallyEquivalent g g') :
    ∃ h' : K ⊗ Δ[1] ⟶ X, IsCoCartesianTransformation p f.edge h' ∧ ι₀ ≫ h' = ι₀ ≫ h ∧
      ι₁ ≫ h' = g' ≫ (fibre p t).ι := by
  have := quasicategory_fibre p t
  obtain ⟨m, m₀, m₁, hm⟩ := hg
  have hc : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    change (1 : Fin 2).predAbove ((0 : Fin 3).succAbove (stdSimplex.asOrderHom x l)) = (1 : Fin 2)
    generalize stdSimplex.asOrderHom x l = z
    revert z
    decide
  obtain ⟨c, hcq, hc₀, hc₁, hcc⟩ := exists_composite_over hp h (m ≫ (fibre p t).ι)
    (by rw [h₁, reassoc_of% m₀]) (K ◁ stdSimplex.σ (1 : Fin 2) ≫ h ≫ p)
    (by
      rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        𝟙 (Δ[1] : SSet.{u}) from SSet.stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)),
        MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by
      rw [← whiskerLeft_comp_assoc, hc, hh.1, whiskerLeft_snd_assoc, SSet.const_comp,
        yonedaEquiv_symm_app_vertex_one, f.tgt_eq, Category.assoc, fibre_ι_comp, SSet.comp_const,
        SSet.comp_const])
    hh.2 fun k => by
      obtain ⟨I⟩ := (hm k).nonempty_invStruct
      exact isCoCartesianEdge_of_isInvertibleEdge hp (Edge.mk' _) ⟨(I.map (fibre p t).ι).ofEq rfl⟩
  refine ⟨c, ⟨?_, hcc⟩, hc₀, by rw [hc₁, reassoc_of% m₁]⟩
  rw [hcq, ← whiskerLeft_comp_assoc, show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
    𝟙 (Δ[1] : SSet.{u}) from SSet.stdSimplex.δ_comp_σ_self (i := (1 : Fin 2)),
    MonoidalCategory.whiskerLeft_id, Category.id_comp, hh.1]

/-- The maps over the base into a trivial fibration form a contractible simplicial set. -/
theorem trivialFibrations_toUnit_mapOver (hp : trivialFibrations p) (k : K ⟶ S) :
    trivialFibrations (toUnit (mapOver k p)) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have hK : Mono (K ◁ i) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun a b h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (i.app Δ)).1 inferInstance (congrArg Prod.snd h :))
  have := hp (K ◁ i) hK
  have sq' : CommSq (K ◁ a ≫ mapOver.ev k p) (K ◁ i) p (fst K B ≫ k) :=
    ⟨by rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]⟩
  exact ⟨⟨⟨mapOver.curry k p sq'.lift sq'.fac_right, mapOver.hom_ext _ _ (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      sq'.fac_left]), toUnit_unique _ _⟩⟩⟩

end Arrows

variable {X K : SSet.{u}} (p : X ⟶ NFin.{u}) (n : ℕ)

/-- The objects over `{*, 1, …, n}` with coCartesian arrows out of them over the maps `ρ^i` and over
the map to `{*, 1}` that is defined everywhere. -/
abbrev productData : SSet.{u} :=
  pullback (Star.evalVertex p (Star.rhoMap n) (Star.centre n) ≫ (fibre p _).ι)
    (coCartesianArrowsOver.start p (edgePoint (NFin.fold n).edge))

/-- The `i`-th factor: the end of the arrow over `ρ^i`. -/
def factor (i : Fin n) : productData p n ⟶ (underlying p : SSet.{u}) :=
  Subcomplex.lift
    (pullback.fst _ _ ≫ Star.evalVertex p (Star.rhoMap n) (Star.leaf i) ≫ (fibre p _).ι)
    (range_le_fibre p _ _ (by
      rw [Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const,
        Star.rhoMap_leaf]))

/-- The product: the end of the last arrow. -/
def product : productData p n ⟶ (underlying p : SSet.{u}) :=
  Subcomplex.lift (pullback.snd _ _ ≫ coCartesianArrowsOver.finish p _)
    (range_le_fibre p _ _ (by
      rw [Category.assoc, coCartesianArrowsOver.finish_comp, edgePoint_arrowEnd_one,
        SSet.comp_const, SSet.comp_const]))

/-- The two factors. -/
def factors : productData p 2 ⟶ (underlying p : SSet.{u}) ⊗ (underlying p : SSet.{u}) :=
  lift (factor p 2 0) (factor p 2 1)

variable {p n}

/-- The factor in the total space. -/
theorem factor_ι (i : Fin n) : factor p n i ≫ (underlying p).ι =
    pullback.fst _ _ ≫ Star.evalVertex p (Star.rhoMap n) (Star.leaf i) ≫ (fibre p _).ι :=
  Subcomplex.lift_ι _ _

/-- The product in the total space. -/
theorem product_ι : product p n ≫ (underlying p).ι =
    pullback.snd _ _ ≫ coCartesianArrowsOver.finish p _ :=
  Subcomplex.lift_ι _ _

/-- The last arrow is determined up to a contractible space of choices by the others. -/
theorem exists_lift_fst (hp : IsCoCartesianFibration p) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (a : A ⟶ productData p n) (b : B ⟶ Star.sections p (Star.rhoMap n))
    (h : a ≫ pullback.fst _ _ = i ≫ b) :
    ∃ l : B ⟶ productData p n, i ≫ l = a ∧ l ≫ pullback.fst _ _ = b := by
  obtain ⟨σ, h₁, -, h₃⟩ := coCartesianArrowsOver.exists_extension hp i (a ≫ pullback.snd _ _)
    (stdSimplex.isTerminalObj₀.from B)
    (b ≫ Star.evalVertex p (Star.rhoMap n) (Star.centre n) ≫ (fibre p _).ι)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by
      rw [Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const,
        Star.rhoMap_centre, edgePoint_arrowEnd_zero, SSet.comp_const])
    (by rw [Category.assoc, ← pullback.condition, reassoc_of% h])
  refine ⟨pullback.lift b σ h₃.symm, ?_, pullback.lift_fst _ _ _⟩
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, h]
  · rw [Category.assoc, pullback.lift_snd, h₁]

/-- **The data are determined up to a contractible space of choices by the factors.** -/
theorem exists_lift (hp : IsSymmetricMonoidal p) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (a : A ⟶ productData p n) (b : Fin n → (B ⟶ (underlying p : SSet.{u})))
    (h : ∀ j, a ≫ factor p n j = i ≫ b j) :
    ∃ l : B ⟶ productData p n, i ≫ l = a ∧ ∀ j, l ≫ factor p n j = b j := by
  obtain ⟨F, hF, hE⟩ := hp.exists_segal (fun j => (Star.rayEdge j).map (Star.rhoMap n))
    (Star.rhoMap_centre n) Star.rhoMap_leaf Star.rhoMap_rayEdge
  have ht := Star.trivialFibrations_evalLeaves hp.isCoCartesianFibration F hF hE i
    (MorphismProperty.monomorphisms.infer_property i)
  let c (j : Fin n) : B ⟶ (fibre p ((Star.rhoMap n).app _ (Star.leaf j)) : SSet.{u}) :=
    Subcomplex.lift (b j ≫ (underlying p).ι) (range_le_fibre p _ _ (by
      rw [Category.assoc, fibre_ι_comp, SSet.comp_const, Star.rhoMap_leaf]))
  have hc (j : Fin n) : c j ≫ (fibre p _).ι = b j ≫ (underlying p).ι := Subcomplex.lift_ι _ _
  have sq : CommSq (a ≫ pullback.fst _ _) i (Star.evalLeaves p (Star.rhoMap n)) (Pi.lift c) := by
    refine ⟨Pi.hom_ext _ _ fun j => ?_⟩
    rw [Star.evalLeaves, Category.assoc, Category.assoc, Category.assoc, Pi.lift_π, Pi.lift_π,
      ← cancel_mono (fibre p _).ι, Category.assoc, Category.assoc, Category.assoc, hc,
      ← reassoc_of% h j, factor_ι]
  obtain ⟨l, hl, hl'⟩ := exists_lift_fst hp.isCoCartesianFibration i a sq.lift sq.fac_left.symm
  refine ⟨l, hl, fun j => ?_⟩
  have h' : sq.lift ≫ Star.evalVertex p (Star.rhoMap n) (Star.leaf j) = c j :=
    (congrArg (sq.lift ≫ ·) (Pi.lift_π _ j).symm).trans
      ((Category.assoc _ _ _).symm.trans ((sq.fac_right =≫ Pi.π _ j).trans (Pi.lift_π _ j)))
  rw [← cancel_mono (underlying p).ι, Category.assoc, factor_ι, reassoc_of% hl', reassoc_of% h', hc]

/-- A family of objects with coCartesian arrows over the `ρ^i` and a coCartesian transformation out
of it give a family of data. -/
theorem exists_hom_productData (a : K ⟶ Star.sections p (Star.rhoMap n))
    {h : K ⊗ Δ[1] ⟶ X} (hh : IsCoCartesianTransformation p (NFin.fold n).edge h)
    (h₀ : a ≫ Star.evalVertex p (Star.rhoMap n) (Star.centre n) ≫ (fibre p _).ι = ι₀ ≫ h) :
    ∃ s : K ⟶ productData p n, s ≫ pullback.fst _ _ = a ∧
      s ≫ product p n ≫ (underlying p).ι = ι₁ ≫ h := by
  obtain ⟨b, hb₀, hb₁⟩ := exists_arrows hh
  exact ⟨pullback.lift a b (h₀.trans hb₀.symm), pullback.lift_fst _ _ _, by
    rw [product_ι, pullback.lift_snd_assoc, hb₁]⟩

/-! ### Units -/

/-- **The data without factors form a contractible simplicial set.** -/
theorem trivialFibrations_toUnit_productData (hp : IsSymmetricMonoidal p) :
    trivialFibrations (toUnit (productData p 0)) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨l, hl, -⟩ := exists_lift hp i a (fun j => j.elim0) (fun j => j.elim0)
  exact ⟨⟨⟨l, hl, toUnit_unique _ _⟩⟩⟩

/-- **The unit vertices are the products of the data without factors.** -/
theorem isUnitVertex_iff (hp : IsCoCartesianFibration p) (x : (underlying p : SSet.{u}) _⦋0⦌) :
    IsUnitVertex p x.1 ↔ ∃ s : (productData p 0) _⦋0⦌, (product p 0).app _ s = x := by
  constructor
  · rintro ⟨e, hpe, he, hx⟩
    let h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X := snd _ _ ≫ SSet.yonedaEquiv.symm e
    have hh : IsCoCartesianTransformation p (NFin.fold 0).edge h := by
      refine ⟨?_, fun k => ?_⟩
      · rw [Category.assoc, SSet.yonedaEquiv_symm_comp, hpe]
      · rwa [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    have h₀ : (ι₀ ≫ h) ≫ p = SSet.const ((Star.rhoMap 0).app _ (Star.centre 0)) := by
      rw [Category.assoc, hh.1, ι₀_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_vertex_zero,
        (NFin.fold 0).src_eq, Star.rhoMap_centre]
    obtain ⟨g, hg, -⟩ := exists_section_of_hasLiftingProperty_boundary
      (Star.evalVertex p (Star.rhoMap 0) (Star.centre 0)) fun m =>
        Star.trivialFibrations_evalVertex_centre hp _
          (MorphismProperty.monomorphisms.infer_property _)
    obtain ⟨s, -, hs⟩ := exists_hom_productData
      (Subcomplex.lift _ (range_le_fibre p _ _ h₀) ≫ g) hh
      (by rw [Category.assoc, reassoc_of% hg, Subcomplex.lift_ι])
    refine ⟨SSet.yonedaEquiv s, Subtype.ext ?_⟩
    have h₁ : ι₁ ≫ h = SSet.const x.1 := by
      rw [ι₁_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_vertex_one, hx]
    have := congrArg SSet.yonedaEquiv (hs.trans h₁)
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at this
  · rintro ⟨s, hs⟩
    obtain ⟨h, hh, h₀, h₁⟩ := exists_transformation (SSet.yonedaEquiv.symm s ≫ pullback.snd _ _)
    refine ⟨_, ?_, hh.2 (stdSimplex.objEquiv.symm (𝟙 _)), ?_⟩
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hh.1, lift_snd_assoc, Category.id_comp,
        Equiv.apply_symm_apply]
    · rw [δ_zero_yonedaEquiv]
      have h₂ : SSet.yonedaEquiv.symm s ≫ product p 0 ≫ (underlying p).ι = ι₁ ≫ h := by
        rw [h₁, product_ι, Category.assoc]
      have := congrArg SSet.yonedaEquiv h₂
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
      refine Eq.trans ?_ (this.symm.trans (congrArg Subtype.val hs))
      exact congrArg (h.app _) (Prod.ext
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
        (SSet.stdSimplex.ext _ _ fun _ => rfl))

/-- **The unit objects are the products of the data without factors.** -/
theorem isUnitObject_iff {C : SymmetricMonoidalInfinityCategory.{u}}
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} :
    C.IsUnitObject x ↔ ∃ s : (productData C.proj 0) _⦋0⦌, (product C.proj 0).app _ s = x :=
  Iff.trans ⟨FoundationalLemmas.isUnitVertex_of_isUnitObject,
    fun h => h.isUnitObject C.isSymmetricMonoidal⟩
    (isUnitVertex_iff C.isSymmetricMonoidal.isCoCartesianFibration x)

/-! ### Tensor products -/

/-- The two factors form a trivial fibration. -/
theorem trivialFibrations_factors (hp : IsSymmetricMonoidal p) :
    trivialFibrations (factors p) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨l, hl, hl'⟩ := exists_lift hp i a ![b ≫ fst _ _, b ≫ snd _ _] (by
    intro j
    fin_cases j
    · exact ((a ≫= (lift_fst _ _).symm).trans (Category.assoc _ _ _).symm).trans
        ((sq.w =≫ fst _ _).trans (Category.assoc _ _ _))
    · exact ((a ≫= (lift_snd _ _).symm).trans (Category.assoc _ _ _).symm).trans
        ((sq.w =≫ snd _ _).trans (Category.assoc _ _ _)))
  exact ⟨⟨⟨l, hl, CartesianMonoidalCategory.hom_ext _ _
    (by rw [factors, Category.assoc, lift_fst]; exact hl' 0)
    (by rw [factors, Category.assoc, lift_snd]; exact hl' 1)⟩⟩⟩

/-- **The choices of data for all pairs form a contractible simplicial set.** -/
theorem trivialFibrations_toUnit_sections (hp : IsSymmetricMonoidal p) :
    trivialFibrations (toUnit (mapOver (𝟙 _) (factors p))) :=
  trivialFibrations_toUnit_mapOver (trivialFibrations_factors hp) _

/-- The homotopy along a ray is a coCartesian transformation over `ρ^i`. -/
theorem isCoCartesianTransformation_alongRay (a : K ⟶ Star.sections p (Star.rhoMap n))
    (i : Fin n) :
    IsCoCartesianTransformation p (NFin.rho n i).edge (Star.alongRay (Star.family a) i) := by
  refine ⟨?_, Star.isCoCartesianEdge_component_family a i⟩
  rw [Category.assoc, Star.family_comp, lift_fst_assoc, Category.assoc, ← Star.rhoMap_rayEdge]
  congr 1

section Tensor

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}

/-- A tensor product of the two factors is naturally equivalent to the product. -/
theorem areNaturallyEquivalent_product (hT : C.IsTensorProduct T) (s : K ⟶ productData C.proj 2) :
    AreNaturallyEquivalent (s ≫ factors C.proj ≫ T) (s ≫ product C.proj 2) := by
  have := FoundationalLemmas.quasicategory_underlying C
  have hp := C.isSymmetricMonoidal.isCoCartesianFibration
  let a := s ≫ pullback.fst _ _
  let W : K ⟶ (fibre C.proj (NFin.pt 2) : SSet.{u}) :=
    Subcomplex.lift (a ≫ Star.evalVertex C.proj (Star.rhoMap 2) (Star.centre 2) ≫ (fibre _ _).ι)
      (range_le_fibre _ _ _ (by
        rw [Category.assoc, Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const,
          SSet.comp_const, SSet.comp_const, Star.rhoMap_centre]))
  obtain ⟨F, hF⟩ := hp.exists_isAssociatedFunctor (NFin.fold.{u} 2)
  choose G hG using fun i => hp.exists_isAssociatedFunctor (NFin.rho.{u} 2 i)
  have key (i : Fin 2) : AreNaturallyEquivalent (W ≫ G i) (s ≫ factor C.proj 2 i) := by
    refine (hG i).areNaturallyEquivalent_comp_of_transformation hp
      (isCoCartesianTransformation_alongRay a i) ?_ ?_
    · rw [Star.ι₀_alongRay, ← Star.comp_evalVertex_ι, Subcomplex.lift_ι]
    · rw [Star.ι₁_alongRay, ← Star.comp_evalVertex_ι, Category.assoc, Category.assoc, factor_ι]
  have e := FoundationalLemmas.areNaturallyEquivalent_tensor_fold hT hF (hG 0) (hG 1) (key 0) (key 1)
  obtain ⟨h, hh, h₀, h₁⟩ := exists_transformation (s ≫ pullback.snd _ _)
  rw [← comp_lift, Category.assoc] at e
  refine e.trans (hF.areNaturallyEquivalent_comp_of_transformation hp hh ?_ ?_)
  · rw [h₀, Category.assoc, ← pullback.condition, Subcomplex.lift_ι, Category.assoc]
  · rw [h₁, Category.assoc, Category.assoc, product_ι]

/-- **The tensor products are the products of the choices of data for all pairs.** -/
theorem isTensorProduct_iff : C.IsTensorProduct T ↔
    ∃ s : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ productData C.proj 2,
      s ≫ factors C.proj = 𝟙 _ ∧ s ≫ product C.proj 2 = T := by
  have := FoundationalLemmas.quasicategory_underlying C
  have hp := C.isSymmetricMonoidal.isCoCartesianFibration
  constructor
  · intro hT
    obtain ⟨s₀, hs₀, -⟩ := exists_section_of_hasLiftingProperty_boundary (factors C.proj) fun m =>
      trivialFibrations_factors C.isSymmetricMonoidal _
        (MorphismProperty.monomorphisms.infer_property _)
    have e := areNaturallyEquivalent_product hT s₀
    rw [reassoc_of% hs₀] at e
    obtain ⟨h, hh, h₀, h₁⟩ := exists_transformation (s₀ ≫ pullback.snd _ _)
    obtain ⟨h', hh', h₀', h₁'⟩ := exists_changed_end hp.1 hh (g := s₀ ≫ product C.proj 2)
      (by rw [h₁, Category.assoc, Category.assoc, product_ι]) e.symm
    obtain ⟨s, hs, hs'⟩ := exists_hom_productData (s₀ ≫ pullback.fst _ _) hh' (by
      rw [h₀', h₀, Category.assoc, Category.assoc, pullback.condition])
    refine ⟨s, ?_, ?_⟩
    · rw [← hs₀]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [factors, Category.assoc, lift_fst, lift_snd] <;>
        rw [← cancel_mono (underlying C.proj).ι, Category.assoc, Category.assoc, factor_ι,
          reassoc_of% hs]
    · rw [← cancel_mono (underlying C.proj).ι, Category.assoc, hs', h₁']
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨T₀, hT₀⟩ := FoundationalLemmas.exists_isTensorProduct C
    have e := areNaturallyEquivalent_product hT₀ s
    rw [reassoc_of% hs] at e
    exact FoundationalLemmas.isTensorProduct_of_areNaturallyEquivalent hT₀ e

end Tensor

end Checks.ContractibleChoices
