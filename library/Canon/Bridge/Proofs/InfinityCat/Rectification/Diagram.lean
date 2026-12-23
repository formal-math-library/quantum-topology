import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport
import Canon.Bridge.Proofs.InfinityCat.Rectification.Value
import Canon.InfinityCat.DeltaMonoidal
import Canon.Other.Proofs.HigherCategory.EnAlgebra.EnMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceReindex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ProductColimits

/-!
# The rectified diagram of an infinity-category with compatible tensor products

The values of the rectification of a coCartesian fibration over the nerve of a category are
quasicategories with trivial fibrations onto the fibres, along which its maps are the associated
functors up to natural equivalence.  For `n` compatible tensor products it is therefore an
`E_n`-monoidal quasicategory.

## Main results

* `InfinityCat.Rectification.evalFibre`, `rlp_evalFibre`, `quasicategory_straightenObj`
* `InfinityCat.Rectification.areNaturallyEquivalent_map_evalFibre`
* `InfinityCat.Rectification.enMonoidal`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat.Rectification

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} (p : C ⟶ nerve I)

/-- The constant chain is the constant map at the object. -/
theorem constChain_eq_const (K : SSet.{u}) (i : I) :
    constChain K i = SSet.const (nerveEquiv.symm i) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The evaluation at the identity of `i` lies over `i`. -/
theorem evalId_comp (i : I) : evalId p i ≫ p = SSet.const (nerveEquiv.symm i) := by
  rw [← constChain_eq_const]
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app s.2.1 Δ)
    ((genericSimplex Δ, idChain i Δ) :
      (SSet.stdSimplex.obj Δ.unop ⊗ nerve (Under i) : SSet.{u}).obj Δ)

/-- Evaluation at the identity, into the fibre. -/
noncomputable def evalFibre (i : I) :
    straightenObj p i ⟶ (fibre p (nerveEquiv.symm i) : SSet.{u}) :=
  Subcomplex.lift (evalId p i) (range_le_fibre p _ _ (evalId_comp p i))

/-- Evaluation into the fibre is evaluation. -/
theorem evalFibre_ι (i : I) : evalFibre p i ≫ (fibre p (nerveEquiv.symm i)).ι = evalId p i :=
  rfl

variable {p} (hp : IsCoCartesianFibration p)
include hp

/-- Evaluation into the fibre is a trivial fibration. -/
theorem rlp_evalFibre (i : I) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (evalFibre p i) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  refine ⟨fun {g t} sq => ?_⟩
  obtain ⟨g', h₁, h₂⟩ := exists_straighten_extension hp ∂Δ[k] g
    (t ≫ (fibre p (nerveEquiv.symm i)).ι)
    ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (fibre_ι_comp p _)).trans
      ((SSet.comp_const _ _).trans (constChain_eq_const _ i).symm)))
    (by rw [← evalFibre_ι, ← Category.assoc, sq.w, Category.assoc])
  exact ⟨⟨⟨g', h₁, (cancel_mono (fibre p (nerveEquiv.symm i)).ι).1
    (by rw [Category.assoc, evalFibre_ι, h₂])⟩⟩⟩

/-- The values of the rectified diagram are quasicategories. -/
theorem quasicategory_straightenObj (i : I) : Quasicategory (straightenObj p i) := by
  have := hp.1
  have := quasicategory_fibre p (nerveEquiv.symm i)
  exact quasicategory_of_rlp (rlp_evalFibre hp i)

/-- The maps of the rectified diagram are the associated functors up to natural equivalence. -/
theorem areNaturallyEquivalent_map_evalFibre {i j : I} (g : i ⟶ j)
    {F : (fibre p (nerveEquiv.symm i) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm j)}
    (hF : IsAssociatedFunctor p (nerve.edgeMk g) F) :
    AreNaturallyEquivalent ((straighten p).map g ≫ evalFibre p j) (evalFibre p i ≫ F) := by
  obtain ⟨h, hh, h₀, h₁⟩ := hF
  -- the edge of the arrows out of `i` from the identity to `g`
  let u : (nerve (Under i)) _⦋1⦌ := ComposableArrows.mk₁
    (Under.homMk g (Category.id_comp g) : Under.mk (𝟙 i) ⟶ Under.mk g)
  let G : straightenObj p i ⊗ Δ[1] ⟶ C :=
    straightenObj p i ◁ SSet.yonedaEquiv.symm u ≫ uncurryValue (𝟙 (straightenObj p i))
  have hu : IsUnderSection p i (uncurryValue (𝟙 (straightenObj p i))) :=
    isUnderSection_uncurryValue _
  have hconst : ∀ (Δ : SimplexCategoryᵒᵖ) (c : Fin 2) (x : (straightenObj p i).obj Δ),
      (SSet.yonedaEquiv.symm u).app Δ
          ((SSet.const (stdSimplex.obj₀Equiv.symm c) : straightenObj p i ⟶ Δ[1]).app Δ x) =
        (Functor.const (Fin (Δ.unop.len + 1))).obj (u.obj c) := fun Δ c x =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      (u.map_id c).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
  refine hp.areNaturallyEquivalent_of_transformations (f := (nerve.edgeMk g).edge)
    (nerve.edgeMk g).tgt_eq (G := G) (G' := evalFibre p i ▷ Δ[1] ≫ h) ⟨?_, fun k => ?_⟩
    ⟨?_, fun k => ?_⟩ ?_ ?_ ?_
  · rw [Category.assoc, hu.1, whiskerLeft_snd_assoc, SSet.yonedaEquiv_symm_comp]
    congr 2
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id g).symm.trans (Category.id_comp _).symm)
  · refine (congrArg (IsCoCartesianEdge p) ?_).mp (hu.2 k u)
    change _ = (uncurryValue (𝟙 (straightenObj p i))).app _
      ((SSet.const k : Δ[1] ⟶ straightenObj p i).app _ (SSet.yonedaEquiv (𝟙 Δ[1])),
        (SSet.yonedaEquiv.symm u).app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
    refine congrArg ((uncurryValue (𝟙 (straightenObj p i))).app _) (Prod.ext ?_ ?_)
    · exact (const_app_one (A := Δ[1]) k _).symm
    · exact (Equiv.apply_symm_apply SSet.yonedaEquiv u).symm
  · rw [Category.assoc, hh.1, whiskerRight_snd_assoc]
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact hh.2 _
  · rw [ι₀_comp_assoc, h₀, evalFibre_ι]
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact congrArg (s.1.app Δ) (Prod.ext rfl (hconst Δ 0 s))
  · refine Eq.trans ?_ ((congrArg ((straighten p).map g ≫ ·) (evalFibre_ι p j)).symm.trans
      (Category.assoc _ _ _).symm)
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine congrArg (s.1.app Δ) (Prod.ext rfl ((hconst Δ 1 s).trans ?_))
    exact CategoryTheory.Functor.ext (fun _ => congrArg Under.mk (Category.comp_id g).symm)
      fun _ _ _ => by
        show 𝟙 _ = eqToHom _ ≫ (Under.map g).map (𝟙 (Under.mk (𝟙 j))) ≫ eqToHom _
        rw [CategoryTheory.Functor.map_id, Category.id_comp]
        exact (eqToHom_trans (C := Under i) _ _).symm
  · rw [ι₁_comp_assoc, h₁]
    exact (Category.assoc _ _ _).symm

omit hp

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- Maps into a product are an equivalence when equivalences join them to such maps. -/
theorem isCategoricalEquivalence_lift_of_square {X Y A B : SSet.{u}} {ι : Type} [Finite ι]
    [Quasicategory X] [Quasicategory Y] [Quasicategory A] [Quasicategory B] {a : X ⟶ A}
    {b : Y ⟶ B} {F : ι → (A ⟶ B)} {G : ι → (X ⟶ Y)} (ha : IsCategoricalEquivalence_o a)
    (hb : IsCategoricalEquivalence_o b) (hF : IsEquivalence (Pi.lift F))
    (h : ∀ c, AreNaturallyEquivalent (G c ≫ b) (a ≫ F c)) :
    IsCategoricalEquivalence_o (Pi.lift G) := by
  have : Quasicategory (∏ᶜ fun _ : ι => Y) :=
    quasicategory_of_bijective (bijective_of_isLimit_fan (productIsProduct _)) fun _ => ‹_›
  have : Quasicategory (∏ᶜ fun _ : ι => B) :=
    quasicategory_of_bijective (bijective_of_isLimit_fan (productIsProduct _)) fun _ => ‹_›
  have hb' : IsCategoricalEquivalence_o (Limits.Pi.map fun _ : ι => b) :=
    IsCategoricalEquivalence_o.piMap (fun _ => ‹_›) (fun _ => ‹_›) _ fun _ => hb
  refine hb'.of_comp
    ((ha.comp ((isEquivalence_iff_isCategoricalEquivalence _).1 hF)).congr_areEquivalentMaps
      (.pi fun c => ?_))
  obtain ⟨H, hH⟩ := areNaturallyEquivalent_iff.1 (h c)
  simp only [Category.assoc, Pi.map_π, Pi.lift_π, Pi.lift_π_assoc]
  exact (AreEquivalentMaps.of_homotopy H hH).symm

/-- The rectified diagram of an infinity-category with `n` compatible tensor products satisfies
the Segal condition. -/
theorem isCategoricalEquivalence_segal_straighten (hp : IsDeltaMonoidal n p)
    (k : Canon.MultiSimplex n) :
    IsCategoricalEquivalence_o (Pi.lift fun c : Canon.MultiSimplex.Cell k =>
      ((DeltaN.lift.{u} n).op ⋙ straighten p).map (Canon.MultiSimplex.cellMap c).op) := by
  obtain ⟨F, hF, hE⟩ := hp.segal k
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have := quasicategory_straightenObj hc (op (DeltaN.of.{u} k))
  have := quasicategory_straightenObj hc (op (DeltaN.corolla.{u} n))
  have : Quasicategory (fibre p (nerveEquiv.symm (op (DeltaN.of.{u} k))) : SSet.{u}) :=
    quasicategory_fibre p _
  have : Quasicategory (fibre p (nerveEquiv.symm (op (DeltaN.corolla.{u} n))) : SSet.{u}) :=
    quasicategory_fibre p _
  exact @isCategoricalEquivalence_lift_of_square (straightenObj p (op (DeltaN.of.{u} k)))
    (straightenObj p (op (DeltaN.corolla.{u} n))) (fibre p (NDelta.pt k))
    (fibre p (NDelta.corolla n)) _ inferInstance ‹_› ‹_› (quasicategory_fibre p _)
    (quasicategory_fibre p _) _ _ _ _
    (isCategoricalEquivalence_of_rlp (rlp_evalFibre hc (op (DeltaN.of.{u} k))))
    (isCategoricalEquivalence_of_rlp (rlp_evalFibre hc (op (DeltaN.corolla.{u} n)))) hE
    fun c => areNaturallyEquivalent_map_evalFibre hc (DeltaN.cellHom.{u} k c).op (hF c)

/-- The `E_n`-monoidal quasicategory given by an infinity-category with `n` compatible tensor
products. -/
noncomputable def enMonoidal (hp : IsDeltaMonoidal n p) :
    Canon.EnMonoidalQuasicategory.{u} n where
  diagram := (DeltaN.lift.{u} n).op ⋙ straighten p
  isQuasicategory _ := quasicategory_straightenObj hp.isCoCartesianFibration _
  segal := isCategoricalEquivalence_segal_straighten hp

end InfinityCat.Rectification
