import Canon.Bridge.Proofs.DerivedGeometry.SimplicialAlgebraPushouts.ModuleSquares
import Canon.DerivedGeometry.SimplicialAlgebras
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianLifts
import Canon.Lemmas.InfinityCat.FamilySheaves.ModuleFamily

/-!
# Base change for modules descended to animated algebras

Let `q₂` be a family over animated algebras whose pullback to simplicial algebras is the family
of simplicial modules, and whose transports have right adjoints.  Then modules over animated
algebras have Cartesian lifts, and base change holds over a pushout square as soon as the square
is the image, up to equivalence, of a strict pushout of simplicial algebras with a flat side.

## Main results

* `InfinityCat.FamilySheaves.hasRightAdjointTransport_oneProj`,
  `InfinityCat.FamilySheaves.exists_isCartesianEdge_oneProj`: Cartesian lifts.
* `DerivedGeometry.isCartesianEdge_descendedModules_of_isPushoutSquare`: base change.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat.FamilySheaves

variable {M S : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}}

/-- Transports with colimit preserving conservative right adjoints are transports with right
adjoints. -/
theorem hasRightAdjointTransport_oneProj (hp : IsCoCartesianFibration p) [Quasicategory S]
    (h : ∀ {s t : S _⦋0⦌} (f : Edge s t)
      (hs : Quasicategory (InfinityCat.fibre (oneProj p) s : SSet.{u + 1}))
      (ht : Quasicategory (InfinityCat.fibre (oneProj p) t : SSet.{u + 1})),
      ∃ (F : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩)
        (G : (⟨_, ht⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hs⟩),
        IsAssociatedFunctor (oneProj p) f F.hom ∧ Nonempty (InfinityCat.Adjunction F G) ∧
          (∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → PreservesColimitsOfShape L G.hom) ∧
          IsConservative G.hom) :
    HasRightAdjointTransport (oneProj p) := fun s t f => by
  have := (isCoCartesianFibration_oneProj hp).1
  obtain ⟨F, G, hF, hadj, -, -⟩ :=
    h f (quasicategory_fibre (oneProj p) s) (quasicategory_fibre (oneProj p) t)
  exact ⟨_, _, F.hom, G, hF, hadj⟩

/-- **Members over `{*, 1}` have Cartesian lifts** when the transports have right adjoints. -/
theorem exists_isCartesianEdge_oneProj [Quasicategory S] (hp : IsCoCartesianFibration p)
    (hadj : HasRightAdjointTransport (oneProj p)) (e : S _⦋1⦌)
    (x : (InfinityCat.fibre (p ≫ snd S NFin.{u + 1}) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌)
    (hx : (oneProj p).app _ x = S.δ 0 e) :
    ∃ g : (InfinityCat.fibre (p ≫ snd S NFin.{u + 1}) (NFin.pt.{u + 1} 1) :
        SSet.{u + 1}) _⦋1⦌,
      (oneProj p).app _ g = e ∧
        (InfinityCat.fibre (p ≫ snd S NFin.{u + 1}) (NFin.pt.{u + 1} 1) :
          SSet.{u + 1}).δ 0 g = x ∧
        SSet.IsCartesianEdge (oneProj p) g :=
  let ⟨g, hg₀, hgq, hg⟩ := exists_isCartesianEdge_of_adjunction
    (isCoCartesianFibration_oneProj hp) hadj (Edge.mk' e) x hx
  ⟨g, hgq, hg₀, hg⟩

end InfinityCat.FamilySheaves

namespace DerivedGeometry

open FamilySheaves

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Quasicategory (animatedAlgebras k)]
  {M N : SSet.{u + 1}} {q₂ : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1}} {t : N ⟶ M}
  {r : N ⟶ (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1}}
  {Ψ : N ⟶ simplicialModuleFamily k}

/-- **Base change for descended modules.** Over a pushout square of animated algebras a square of
modules with coCartesian sides in the first direction takes a Cartesian edge to a Cartesian
edge. -/
theorem isCartesianEdge_descendedModules_of_isPushoutSquare (hq₂ : IsCoCartesianFibration q₂)
    (sq : IsPullback t r q₂ (animatedAlgebras.ofSimplicialAlgebraFunctor k ▷ NFin.{u + 1}))
    (hΨ : IsEquivalenceOver r (simplicialModuleFamilyProj k) Ψ)
    (hadj : HasRightAdjointTransport (oneProj q₂)) (hmodels :
      ∀ s : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k,
        IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) →
        ∃ S : Fin 2 × Fin 2 ⥤ SimplicialObject (CommAlgCat.{u} k),
          IsPushout (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide)))
            (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)))
            (S.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide)))
            (S.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))) ∧
          (∀ n, ((S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))).app
            n).hom.toRingHom.Flat) ∧
          AreNaturallyEquivalent s
            (CoherentNerve.squareNerveMap S ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k))
    (zz : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (InfinityCat.fibre (q₂ ≫ snd (animatedAlgebras k) NFin.{u + 1}) (NFin.pt.{u + 1} 1) :
        SSet.{u + 1}))
    (hzz : IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ oneProj q₂))
      ((unitSquareTriangle 1 0).map (zz ≫ oneProj q₂)))
    (hco : ∀ i : Fin 2, IsCoCartesianEdge (oneProj q₂) (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ zz)))
    (hcart : SSet.IsCartesianEdge (oneProj q₂) (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz))) :
    SSet.IsCartesianEdge (oneProj q₂) (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz)) := by
  have hside : ∀ i : Fin 2,
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ zz) =
          zz.app _ (unitSquareEdge i 0 i 1 le_rfl (Fin.zero_le _)).edge ∧
        SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ zz) =
          zz.app _ (unitSquareEdge 0 i 1 i (Fin.zero_le _) le_rfl).edge := fun i => by
    constructor <;>
    · rw [SSet.yonedaEquiv_comp]
      refine congrArg (zz.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
        fin_cases l <;> rfl
  have h₀ := hco 0
  have h₁ := hco 1
  rw [(hside 0).2] at h₀
  rw [(hside 1).2] at h₁
  rw [(hside 0).1] at hcart
  rw [(hside 1).1]
  have hq' := isCoCartesianFibration_oneProj hq₂
  obtain ⟨S, hS, hflat, hE⟩ := hmodels _ hzz
  refine hq'.isCartesianEdge_of_base hE (fun z hz g₀ g₁ gc => ?_) h₀ h₁ hcart
  -- the one point parts of the two families over simplicial algebras
  have hp := (isCoCartesianFamily_simplicialModuleFamilyProj k).1
  have hr : IsCoCartesianFibration r := hq₂.of_isPullback sq
  have hr₁ := isCoCartesianFibration_oneProj hr
  have hp₁ := isCoCartesianFibration_oneProj hp
  let L := animatedAlgebras.ofSimplicialAlgebraFunctor k
  have hbase : lift (𝟙 (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
      (SSet.const (NFin.pt.{u + 1} 1)) ≫ L ▷ NFin.{u + 1} =
        L ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, comp_const]
  have houter := (isPullback_oneProj (p := r)).paste_horiz sq
  rw [hbase] at houter
  let t₁ := (isPullback_oneProj (p := q₂)).lift _ _ (houter.w.trans (Category.assoc _ _ _).symm)
  have sq₁ : IsPullback t₁ (oneProj r) (oneProj q₂) L := by
    refine IsPullback.of_right ?_ ((isPullback_oneProj (p := q₂)).lift_snd _ _ _)
      (isPullback_oneProj (p := q₂))
    rwa [IsPullback.lift_fst]
  obtain ⟨Ψ₁, -, hΨ₁⟩ := hΨ.exists_baseChange hr hp (isPullback_oneProj (p := r))
    (isPullback_oneProj (p := simplicialModuleFamilyProj k))
  let z₁ := sq₁.lift z (CoherentNerve.squareNerveMap S) hz
  have hz₁ : ∀ a, t₁.app _ (z₁.app (op ⦋1⦌) a) = z.app _ a :=
    fun a => ConcreteCategory.congr_hom (NatTrans.congr_app (sq₁.lift_fst z _ hz) (op ⦋1⦌)) a
  have hkeep : ∀ a, IsCoCartesianEdge (oneProj q₂) (z.app _ a) →
      IsCoCartesianEdge (oneProj (simplicialModuleFamilyProj k)) (Ψ₁.app _ (z₁.app _ a)) :=
    fun a ha => (CatTransfer.exists_inverse_preserving hr₁ hp₁ hΨ₁).2.1 _
      (IsCoCartesianEdge.of_isPullback sq₁ ((hz₁ a).symm ▸ ha))
  have key := isCartesianEdge_simplicialModules_of_strictPushout S hS hflat (z₁ ≫ Ψ₁)
    (by rw [Category.assoc, hΨ₁.1]; exact sq₁.lift_snd z _ hz)
    (hkeep _ g₀) (hkeep _ g₁)
    ((CatTransfer.isCartesianEdge_app_iff hr₁ hp₁ hΨ₁ _).2
      (IsCartesianEdge.of_isPullback sq₁ ((hz₁ _).symm ▸ gc)))
  let a := z₁.app _ (unitSquareEdge 1 0 1 1).edge
  have ha : SSet.IsCartesianEdge (oneProj r) a :=
    (CatTransfer.isCartesianEdge_app_iff hr₁ hp₁ hΨ₁ a).1 key
  obtain ⟨b, hbq, hb₀, hb⟩ := exists_isCartesianEdge_oneProj hq₂ hadj
    (L.app _ ((oneProj r).app _ a)) (t₁.app _ ((InfinityCat.fibre _ _ : SSet.{u + 1}).δ 0 a))
    (by rw [δ_naturality_apply t₁, δ_naturality_apply (oneProj q₂)]
        exact congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app sq₁.w (op ⦋1⦌)) a))
  rw [← hz₁]
  exact IsCartesianEdge.app_of_isPullback sq₁ hq'.1 ha hb hbq hb₀

end DerivedGeometry
