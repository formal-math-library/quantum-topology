import Canon.Lemmas.Checks.FunctorSpace.TargetLifts
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Existence
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# Reduction of restriction maps to corepresented diagrams

Let `α : S ⟶ T` be a map of diagrams of sets.  If restriction along `y_d × α` is a trivial
fibration of spaces of maps into the coherent resolution of `G` for every corepresented diagram
`y_d`, then restriction along `F × α` is a weak equivalence of coherent transformations into `G`
for every diagram `F` of simplicial sets.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

universe u

namespace Checks.FunctorSpace

open HigherCat HigherFusion

variable {D : Type} [SmallCategory D] {S T : D ⥤ Type u} {H : D ⥤ SSet.{u}}

/-- The product of the diagram corepresented by `d` with a diagram of sets. -/
def pairShape (d : D) (T : D ⥤ Type u) : D ⥤ Type u where
  obj e := (d ⟶ e) × T.obj e
  map g := ↾fun p => (p.1 ≫ g, T.map g p.2)
  map_id e := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact Prod.ext (Category.comp_id p.1) (ConcreteCategory.congr_hom (T.map_id e) p.2)
  map_comp g g' := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact Prod.ext (Category.assoc p.1 g g').symm
      (ConcreteCategory.congr_hom (T.map_comp g g') p.2)

/-- A map of the second factor. -/
def pairShape.map (d : D) (α : S ⟶ T) : pairShape d S ⟶ pairShape d T where
  app e := ↾fun p => (p.1, α.app e p.2)
  naturality e e' g := by
    refine ConcreteCategory.hom_ext _ _ fun (p : (d ⟶ e) × S.obj e) => ?_
    exact congrArg (Prod.mk (p.1 ≫ g)) (NatTrans.naturality_apply α g p.2)

/-- An arrow acts on the first factor by composition. -/
def pairShape.along {d e : D} (h : d ⟶ e) (T : D ⥤ Type u) : pairShape e T ⟶ pairShape d T where
  app _ := ↾fun p => (h ≫ p.1, p.2)
  naturality e e' g := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact Prod.ext (Category.assoc h p.1 g).symm rfl

/-- The power of a diagram of simplicial sets by a diagram of sets. -/
def power (T : D ⥤ Type u) (H : D ⥤ SSet.{u}) : D ⥤ SSet.{u} where
  obj d := shapeSpace (pairShape d T) H
  map h := shapeSpace.res (pairShape.along h T) H
  map_id d := by
    refine Eq.trans (congrArg (fun α => shapeSpace.res α H) ?_) shapeSpace.res_id
    refine NatTrans.ext (funext fun e => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact Prod.ext (Category.id_comp p.1) rfl
  map_comp h h' := by
    refine Eq.trans (congrArg (fun α => shapeSpace.res α H) ?_) (shapeSpace.res_comp _ _)
    refine NatTrans.ext (funext fun e => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact Prod.ext (Category.assoc h h' p.1) rfl

/-- Restriction of powers. -/
def power.res (α : S ⟶ T) (H : D ⥤ SSet.{u}) : power T H ⟶ power S H where
  app d := shapeSpace.res (pairShape.map d α) H
  naturality _ _ _ := (shapeSpace.res_comp _ _).symm.trans (shapeSpace.res_comp _ _)

namespace power

variable {Q : D ⥤ SSet.{u}} {K : SSet.{u}}

/-- A natural transformation into a power, as one out of the product. -/
def uncurry (ψ : Q ⊗ (Functor.const D).obj K ⟶ power T H) :
    (Q ⊗ (T ⋙ discrete)) ⊗ (Functor.const D).obj K ⟶ H where
  app d :=
    { app := fun Δ => ↾fun p => shapeSpace.value (P := pairShape d T) (H := H)
        ((ψ.app d).app Δ ⟨p.1.1, p.2⟩) (d := d) (𝟙 d, p.1.2)
      naturality := fun Δ Δ' θ => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, κ⟩ => ?_
        exact congrArg (fun s : (shapeSpace (pairShape d T) H).obj Δ' =>
          shapeSpace.value s (d := d) (𝟙 d, t)) (NatTrans.naturality_apply (ψ.app d) θ
            (⟨x, κ⟩ : (Q.obj d ⊗ K).obj Δ)) }
  naturality d e h := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, κ⟩ => ?_
    have h₁ := congrArg (fun m => m.app Δ ⟨x, κ⟩) (ψ.naturality h)
    refine (congrArg (fun s : (shapeSpace (pairShape e T) H).obj Δ =>
      shapeSpace.value s (d := e) (𝟙 e, T.map h t)) h₁).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply
      ((ψ.app d).app Δ ⟨x, κ⟩ : pairShape d T ⟶ H.flip.obj Δ) h ((𝟙 d, t) : (pairShape d T).obj d))
    refine congrArg (fun k => shapeSpace.value (P := pairShape d T) (H := H)
      ((ψ.app d).app Δ ⟨x, κ⟩) (d := e) (k, T.map h t)) ?_
    exact (Category.comp_id h).trans (Category.id_comp h).symm

/-- A natural transformation out of a product with a diagram of sets, as one into the power. -/
def curry (χ : (Q ⊗ (T ⋙ discrete)) ⊗ (Functor.const D).obj K ⟶ H) :
    Q ⊗ (Functor.const D).obj K ⟶ power T H where
  app d :=
    { app := fun Δ => ↾fun p =>
        { app := fun e => ↾fun q => (χ.app e).app Δ ⟨⟨(Q.map q.1).app Δ p.1, q.2⟩, p.2⟩
          naturality := fun e e' g => ConcreteCategory.hom_ext _ _ fun q => by
            refine Eq.trans ?_ (congrArg (fun m => m.app Δ
              ⟨⟨(Q.map q.1).app Δ p.1, q.2⟩, p.2⟩) (χ.naturality g))
            exact congrArg (fun y => (χ.app e').app Δ ⟨⟨y, T.map g q.2⟩, p.2⟩)
              (ConcreteCategory.congr_hom (congrArg (fun m => NatTrans.app m Δ)
                (Q.map_comp q.1 g)) p.1) }
      naturality := fun Δ Δ' θ => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨x, κ⟩ => shapeSpace.hom_ext fun e q => ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (χ.app e) θ
          (⟨⟨(Q.map q.1).app Δ x, q.2⟩, κ⟩ :
            (((Q ⊗ (T ⋙ discrete)) ⊗ (Functor.const D).obj K).obj e).obj Δ))
        exact congrArg (fun y => (χ.app e).app Δ' ⟨⟨y, q.2⟩, K.map θ κ⟩)
          (NatTrans.naturality_apply (Q.map q.1) θ x) }
  naturality d e h := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨x, κ⟩ =>
      shapeSpace.hom_ext fun e' q => ?_
    exact congrArg (fun y => (χ.app e').app Δ ⟨⟨y, q.2⟩, κ⟩)
      (ConcreteCategory.congr_hom (congrArg (fun m => NatTrans.app m Δ)
        (Q.map_comp h q.1)) x).symm

/-- The power is right adjoint to the product. -/
def homEquiv (Q : D ⥤ SSet.{u}) (T : D ⥤ Type u) (H : D ⥤ SSet.{u}) (K : SSet.{u}) :
    (Q ⊗ (Functor.const D).obj K ⟶ power T H) ≃
      ((Q ⊗ (T ⋙ discrete)) ⊗ (Functor.const D).obj K ⟶ H) where
  toFun := uncurry
  invFun := curry
  left_inv ψ := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _
      fun ⟨x, κ⟩ => shapeSpace.hom_ext fun e q => ?_)
    refine (congrArg (fun s : (shapeSpace (pairShape e T) H).obj Δ =>
      shapeSpace.value s (d := e) (𝟙 e, q.2))
        (congrArg (fun m => m.app Δ ⟨x, κ⟩) (ψ.naturality q.1))).trans ?_
    exact congrArg (fun k => shapeSpace.value (P := pairShape d T) (H := H)
      ((ψ.app d).app Δ ⟨x, κ⟩) (d := e) (k, q.2)) (Category.comp_id q.1)
  right_inv χ := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _
      fun ⟨⟨x, t⟩, κ⟩ => ?_)
    exact congrArg (fun y => (χ.app d).app Δ ⟨⟨y, t⟩, κ⟩)
      (ConcreteCategory.congr_hom (congrArg (fun m => NatTrans.app m Δ) (Q.map_id d)) x)

end power

section Resolution

variable {F G : D ⥤ SSet.{u}} {K L : SSet.{u}}

/-- Maps into coherent transformations are coherent families. -/
def natEquiv (F G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    (K ⟶ coherentNat F G) ≃ {φ : CoherentFamily F G K // φ.IsCoherent} where
  toFun f := ⟨(HigherCat.coherentNat.universal F G).comap f,
    (HigherCat.coherentNat.universal_isCoherent F G).comap f⟩
  invFun φ := HigherCat.coherentNat.ofFamily φ.1 φ.2
  left_inv _ := HigherCat.coherentNat.hom_ext_universal
    (coherentNat.universal_comap_ofFamily _ _)
  right_inv _ := Subtype.ext (coherentNat.universal_comap_ofFamily _ _)

/-- Coherent transformations into the power of a coherent resolution are those out of the product
with the bar resolution. -/
noncomputable def productEquiv (F G : D ⥤ SSet.{u}) (T : D ⥤ Type u) (K : SSet.{u}) :
    (K ⟶ coherentNat F (power T (coherentRan (𝟭 D) G))) ≃
      (K ⟶ coherentNat (coherentBar F ⊗ (T ⋙ discrete)) G) :=
  (natEquiv F _ K).trans <| (coherentBar.familyEquiv F _ K).trans <|
    (power.homEquiv (coherentBar F) T _ K).trans <|
      (coherentRan.homEquiv (𝟭 D) (coherentBar F ⊗ (T ⋙ discrete)) G K).trans
        (natEquiv _ G K).symm

/-- The family of the transformation out of the product. -/
theorem comap_productEquiv (f : K ⟶ coherentNat F (power T (coherentRan (𝟭 D) G))) :
    (HigherCat.coherentNat.universal _ G).comap (productEquiv F G T K f) =
      coherentRan.toFamily (f := 𝟭 D) (power.uncurry (coherentBar.toNatTrans
        ((HigherCat.coherentNat.universal_isCoherent _ _).comap f))) :=
  coherentNat.universal_comap_ofFamily _ (coherentRan.toFamily_isCoherent _)

/-- The passage is natural in the parameters. -/
theorem productEquiv_comp (j : L ⟶ K) (f : K ⟶ coherentNat F (power T (coherentRan (𝟭 D) G))) :
    productEquiv F G T L (j ≫ f) = j ≫ productEquiv F G T K f := by
  refine HigherCat.coherentNat.hom_ext_universal ((comap_productEquiv _).trans ?_)
  refine Eq.trans ?_ ((CoherentFamily.comap_comp _ _ _).trans
    (congrArg (CoherentFamily.comap j) (comap_productEquiv f))).symm
  funext m σ
  ext q ⟨a, t, x⟩
  rfl

/-- The passage is natural in the diagram of sets. -/
theorem productEquiv_postcomp (α : S ⟶ T)
    (f : K ⟶ coherentNat F (power T (coherentRan (𝟭 D) G))) :
    productEquiv F G S K
        (f ≫ HigherCat.coherentNat.postcomp F (power.res α (coherentRan (𝟭 D) G))) =
      productEquiv F G T K f ≫
        HigherCat.coherentNat.precomp (coherentBar F ◁ Functor.whiskerRight α discrete) G := by
  refine HigherCat.coherentNat.hom_ext_universal ((comap_productEquiv _).trans ?_)
  rw [CoherentFamily.comap_comp _ (productEquiv F G T K f),
    ← HigherCat.coherentNat.universal_precomp, ← CoherentFamily.precomp_comap,
    comap_productEquiv f]
  funext m σ
  ext q ⟨a, t, x⟩
  rfl

variable {α : S ⟶ T} (hα : ∀ d, (MorphismProperty.monomorphisms SSet.{u}).rlp
  (shapeSpace.res (pairShape.map d α) (coherentRan (𝟭 D) G)))

include hα

/-- Restriction along the product of a bar resolution with `α` is a trivial fibration. -/
theorem rlp_precomp_coherentBar (F : D ⥤ SSet.{u}) : (MorphismProperty.monomorphisms SSet.{u}).rlp
    (HigherCat.coherentNat.precomp (coherentBar F ◁ Functor.whiskerRight α discrete) G) := by
  refine fun L K j hj => ⟨fun {f g} sq => ?_⟩
  obtain ⟨f, rfl⟩ := (productEquiv F G T L).surjective f
  obtain ⟨g, rfl⟩ := (productEquiv F G S K).surjective g
  have := rlp_monomorphisms_postcomp (p := power.res α (coherentRan (𝟭 D) G)) F hα j hj
  have sq' : CommSq f j (HigherCat.coherentNat.postcomp F (power.res α _)) g :=
    ⟨(productEquiv F G S L).injective (by rw [productEquiv_postcomp, sq.w, productEquiv_comp])⟩
  exact ⟨⟨⟨productEquiv F G T K sq'.lift, by rw [← productEquiv_comp, sq'.fac_left],
    by rw [← productEquiv_postcomp, sq'.fac_right]⟩⟩⟩

/-- **Reduction to corepresented diagrams.** Restriction along the product of any diagram with `α`
is a weak equivalence when it is a trivial fibration for every corepresented diagram. -/
theorem isWeakEquivalence_precomp_whiskerLeft (hG : ∀ d, SSet.KanComplex (G.obj d))
    (F : D ⥤ SSet.{u}) : IsWeakEquivalence
      (HigherCat.coherentNat.precomp (F ◁ Functor.whiskerRight α discrete) G) := by
  have h : ∀ U : D ⥤ Type u, IsWeakEquivalence
      (HigherCat.coherentNat.precomp (coherentBar.counit F ▷ (U ⋙ discrete)) G) := fun U =>
    HigherFusion.coherentNat.isWeakEquivalence_precomp _
      (fun d => (coherentBar.isWeakEquivalence_counit_app F d).tensor_right _) hG
  refine (h S).of_comp_right ?_
  rw [← HigherCat.coherentNat.precomp_comp, ← whisker_exchange,
    HigherCat.coherentNat.precomp_comp]
  exact (h T).comp (isWeakEquivalence_of_rlp_monomorphisms (rlp_precomp_coherentBar hα F))

end Resolution

end Checks.FunctorSpace
