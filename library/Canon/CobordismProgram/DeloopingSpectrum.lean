import Canon.CobordismProgram.SpectrumRealisation
import Canon.HigherCat.GammaSmash
import Canon.HigherCat.SegalFunctor

/-!
# The spectrum of a Γ-space

Segal's spectrum of a Γ-space `A`: the value of `A` at the simplicial finite pointed sets
`S^n = S¹ ∧ ⋯ ∧ S¹`, `S¹ = Δ[1]/∂Δ[1]`, taken along the diagonal, is the `n`-th level, and the
inclusions of the slices `S^n × {t}` into `S^n ∧ S¹` give the structure maps.  So that these are
pointed maps, `A` is first reduced by collapsing, at every `⟨m⟩`, the image of `A⟨0⟩`.  The
realisation is a spectrum of spaces.

## Main definitions

* `CobordismProgram.reducedGamma`: a Γ-space with the image of its value at `⟨0⟩` collapsed.
* `CobordismProgram.sphereIndex n`: the simplicial finite pointed set `S^n`.
* `CobordismProgram.deloopingSpectrumSSet`: the spectrum of simplicial sets of a Γ-space.
* `CobordismProgram.deloopingSpectrum`: its geometric realisation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram

/-- The pointed map from `⟨0⟩` to `⟨m⟩`. -/
def fromZero (m : SegalGamma) : @Quiver.Hom SegalGamma _ (0 : ℕ) m :=
  InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }

/-- There is only one pointed map from `⟨0⟩` to `⟨m⟩`. -/
theorem eq_fromZero {m : SegalGamma} (f : @Quiver.Hom SegalGamma _ (0 : ℕ) m) : f = fromZero m :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x =>
    (congrArg f.hom.toFun (Fin.fin_one_eq_zero (x : Fin 1))).trans f.hom.map_point))

variable (A : SegalGamma ⥤ SSet.{u})

/-- The relation that identifies with an added base point the simplices coming from `⟨0⟩`. -/
def CollapseRel (p : SegalGamma × SimplexCategoryᵒᵖ) (a b : Option ((A.obj p.1).obj p.2)) :
    Prop :=
  b = none ∧ ∃ x, a = some ((A.map (fromZero p.1)).app p.2 x)

/-- The maps of `A` preserve the relation. -/
theorem CollapseRel.map {p q : SegalGamma × SimplexCategoryᵒᵖ} (f : p ⟶ q)
    {a b : Option ((A.obj p.1).obj p.2)} (h : CollapseRel A p a b) :
    CollapseRel A q (a.map ((Functor.uncurry.obj A).map f))
      (b.map ((Functor.uncurry.obj A).map f)) := by
  obtain ⟨rfl, x, rfl⟩ := h
  refine ⟨rfl, (A.obj (0 : ℕ)).map f.2 x, congrArg some ?_⟩
  rw [← eq_fromZero (fromZero p.1 ≫ f.1), Functor.map_comp]
  change (A.obj q.1).map f.2 ((A.map f.1).app p.2 ((A.map (fromZero p.1)).app p.2 x)) = _
  exact ((NatTrans.naturality_apply (A.map (fromZero p.1) ≫ A.map f.1) f.2 x)).symm

/-- The simplices of the reduced Γ-space, as a functor of both variables. -/
def reducedSimplices : SegalGamma × SimplexCategoryᵒᵖ ⥤ Type u where
  obj p := Quot (CollapseRel A p)
  map f := ↾Quot.map (Option.map ((Functor.uncurry.obj A).map f)) fun _ _ h => h.map A f
  map_id p := by
    ext ⟨a⟩
    exact congrArg (Quot.mk _) (show Option.map ((Functor.uncurry.obj A).map (𝟙 p)) a = a by
      rw [(Functor.uncurry.obj A).map_id]; exact congrFun Option.map_id a)
  map_comp f g := by
    ext ⟨a⟩
    exact congrArg (Quot.mk _) (show Option.map ((Functor.uncurry.obj A).map (f ≫ g)) a =
        Option.map ((Functor.uncurry.obj A).map g) (Option.map ((Functor.uncurry.obj A).map f) a) by
      rw [(Functor.uncurry.obj A).map_comp, Option.map_map]; rfl)

/-- The **reduced Γ-space** of `A`: at every `⟨m⟩`, the pointed simplicial set obtained from
`A⟨m⟩` with an added point by collapsing the image of `A⟨0⟩` to it. -/
def reducedGamma : SegalGamma ⥤ SSet.{u} :=
  Functor.curry.obj (reducedSimplices A)

/-- The base point of the reduced Γ-space. -/
def reducedGamma.base (m : SegalGamma) (k : SimplexCategoryᵒᵖ) : ((reducedGamma A).obj m).obj k :=
  Quot.mk _ none

/-- The maps of the reduced Γ-space keep base points. -/
theorem reducedGamma.map_base {p q : SegalGamma × SimplexCategoryᵒᵖ} (f : p ⟶ q) :
    (reducedSimplices A).map f (Quot.mk _ none) = Quot.mk _ none :=
  rfl

/-- The reduced Γ-space is a point at `⟨0⟩`. -/
theorem reducedGamma.eq_base_zero (k : SimplexCategoryᵒᵖ)
    (x : (reducedSimplices A).obj (((0 : ℕ) : SegalGamma), k)) :
    x = (Quot.mk _ none) := by
  obtain ⟨_ | a⟩ := x
  · rfl
  · refine Quot.sound ⟨rfl, a, congrArg some ?_⟩
    rw [← eq_fromZero (CategoryStruct.id (obj := SegalGamma) (0 : ℕ)), A.map_id]
    rfl

/-- A map through `⟨0⟩` sends every simplex of the reduced Γ-space to the base point. -/
theorem reducedGamma.map_eq_base {p q : SegalGamma × SimplexCategoryᵒᵖ} (f : p ⟶ q)
    (a : @Quiver.Hom SegalGamma _ p.1 (0 : ℕ)) (b : @Quiver.Hom SegalGamma _ (0 : ℕ) q.1)
    (h : f.1 = a ≫ b) (x : (reducedSimplices A).obj p) :
    (reducedSimplices A).map f x = Quot.mk _ none := by
  have hf : f = (show p ⟶ (Prod.mk (α := SegalGamma) (0 : ℕ) p.2) from (a, 𝟙 p.2)) ≫
      (show (Prod.mk (α := SegalGamma) (0 : ℕ) p.2) ⟶ q from (b, f.2)) :=
    Prod.ext h (Category.id_comp f.2).symm
  rw [hf, Functor.map_comp, ConcreteCategory.comp_apply, reducedGamma.eq_base_zero A _
    ((reducedSimplices A).map _ x), reducedGamma.map_base]

/-- The simplicial finite pointed set `S^n`, the `n`-fold smash power of `S¹ = Δ[1]/∂Δ[1]`: in
degree `k` it is `⟨k ⋯ k⟩`, and `S^0` is the constant `⟨1⟩`. -/
def sphereIndex (n : ℕ) : SimplexCategoryᵒᵖ ⥤ SegalGamma :=
  match n with
  | 0 => (Functor.const _).obj ((1 : ℕ) : SegalGamma)
  | n + 1 => (sphereIndex n).prod' SegalGamma.ofSimplex ⋙ SegalGamma.smash

/-- The `n`-th level of the spectrum of a Γ-space: the diagonal of the reduced Γ-space at
`S^n`. -/
def deloopingLevel (n : ℕ) : SSet.{u} :=
  (sphereIndex n).prod' (𝟭 _) ⋙ reducedSimplices A

/-- The pointed map from `S^n` to `S^n ∧ S¹` of a simplex `e` of the circle's interval, in
degree `k`: `x ↦ (x, e)`. -/
def sliceMap (n : ℕ) {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{u}).obj k) :
    (sphereIndex n).obj k ⟶ (sphereIndex (n + 1)).obj k :=
  SegalGamma.smashRightOneIso.inv.app ((sphereIndex n).obj k) ≫
    (SegalGamma.smashRight.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)).app
      ((sphereIndex n).obj k)

/-- The slice maps are natural. -/
theorem sliceMap_naturality (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (e : (Δ[1] : SSet.{u}).obj k) :
    sliceMap n e ≫ (sphereIndex (n + 1)).map θ =
      (sphereIndex n).map θ ≫ sliceMap n ((Δ[1] : SSet.{u}).map θ e) := by
  have he : SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ e)).op =
      SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op ≫ SegalGamma.ofSimplex.map θ := by
    rw [← Functor.map_comp]
    rfl
  have hs : (sphereIndex (n + 1)).map θ =
      (SegalGamma.smashRight.map (SegalGamma.ofSimplex.map θ)).app ((sphereIndex n).obj k) ≫
        (SegalGamma.smashRight.obj (SegalGamma.ofSimplex.obj l)).map ((sphereIndex n).map θ) := by
    refine Eq.trans ?_ (SegalGamma.smash.map_comp _ _)
    exact congrArg (SegalGamma.smash.map)
      (Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm)
  have hn : (SegalGamma.smashRight.obj ((1 : ℕ) : SegalGamma)).map ((sphereIndex n).map θ) ≫
      (SegalGamma.smashRight.map (SegalGamma.ofSimplex.map
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ e)).op)).app ((sphereIndex n).obj l) =
      (SegalGamma.smashRight.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)).app
        ((sphereIndex n).obj k) ≫ (sphereIndex (n + 1)).map θ := by
    refine ((SegalGamma.smashRight.map (SegalGamma.ofSimplex.map
      (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ e)).op)).naturality _).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hs.symm)
    refine Eq.trans (congrArg (fun α => NatTrans.app α ((sphereIndex n).obj k) ≫ _)
      ((congrArg SegalGamma.smashRight.map he).trans (Functor.map_comp _ _ _))) ?_
    exact Category.assoc _ _ _
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (SegalGamma.smashRightOneIso.inv.naturality ((sphereIndex n).map θ)).symm).trans
        (Category.assoc _ _ _))))

/-- A slice map of a simplex of the boundary factors through `⟨0⟩`. -/
theorem exists_sliceMap_eq (n : ℕ) {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{u}).obj k)
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) :
    ∃ (a : (sphereIndex n).obj k ⟶ ((0 : ℕ) : SegalGamma))
      (b : @Quiver.Hom SegalGamma _ (0 : ℕ) ((sphereIndex (n + 1)).obj k)),
      sliceMap n e = a ≫ b := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ a, SSet.stdSimplex.asOrderHom e a ≠ i := by
    by_contra! h
    exact he fun i => h i
  have hf : SSet.stdSimplex.objEquiv e =
      SimplexCategory.const k.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i.rev := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    change SSet.stdSimplex.asOrderHom e a = i.rev
    have := hi a
    revert this
    generalize SSet.stdSimplex.asOrderHom e a = b
    clear * - b i
    revert b i
    decide
  refine ⟨SegalGamma.smashRightOneIso.inv.app _ ≫ (SegalGamma.smashRight.map
    (SegalGamma.ofSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i.rev).op)).app _,
    (SegalGamma.smashRight.map
      (SegalGamma.ofSimplex.map (SimplexCategory.const k.unop ⦋0⦌ 0).op)).app _, ?_⟩
  rw [sliceMap, hf, op_comp, Functor.map_comp, Functor.map_comp, NatTrans.comp_app]
  exact (Category.assoc _ _ _).symm

/-- The **spectrum of a Γ-space** `A`, in simplicial sets: its `n`-th level is the diagonal of the
reduced Γ-space at `S^n`, and the structure map sends a simplex `x` and a simplex `e` of the
interval to the image of `x` under the inclusion of the slice at `e` in `S^n ∧ S¹`.

See more: schwede-symmetric-spectra p.151
See more: schwede-symmetric-spectra p.152
Convention: the underlying sequential spectrum, the symmetric group actions forgotten; `A` may be any functor from `Γ`, the source's being pointed: the image of `A⟨0⟩` is first collapsed to a base point, added when `A⟨0⟩` is empty; the simplicial circle is `Δ[1]/∂Δ[1]`, its smash powers ordered lexicographically, and the suspension is on the right. -/
def deloopingSpectrumSSet : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (deloopingLevel A)
  (fun n =>
    { app := fun k => ↾fun _ => (Quot.mk _ none : (deloopingLevel A n).obj k)
      naturality := fun k l θ => rfl })
  (fun n =>
    { app := fun k => ↾fun p => (reducedSimplices A).map
        ((sliceMap n p.2, 𝟙 k) : ((sphereIndex n).obj k, k) ⟶ ((sphereIndex (n + 1)).obj k, k)) p.1
      naturality := fun k l θ => ConcreteCategory.hom_ext _ _ fun p => by
        change (reducedSimplices A).map _ ((reducedSimplices A).map _ p.1) =
          (reducedSimplices A).map _ ((reducedSimplices A).map _ p.1)
        refine ((ConcreteCategory.congr_hom ((reducedSimplices A).map_comp _ _) p.1).symm.trans
          ?_).trans (ConcreteCategory.congr_hom ((reducedSimplices A).map_comp _ _) p.1)
        exact congrArg (fun f => (reducedSimplices A).map f p.1)
          (Prod.ext (sliceMap_naturality n θ p.2).symm
            ((Category.comp_id _).trans (Category.id_comp _).symm)) })
  (fun n => by
    ext k p
    exact reducedGamma.map_base A _)
  (fun n => by
    ext k ⟨x, e, he⟩
    obtain ⟨a, b, hab⟩ := exists_sliceMap_eq n e he
    exact reducedGamma.map_eq_base A
      ((sliceMap n e, 𝟙 k) : ((sphereIndex n).obj k, k) ⟶ ((sphereIndex (n + 1)).obj k, k))
      a b hab x)

variable {A}

/-- A natural transformation gives a map of the simplices of the reduced Γ-spaces. -/
def reducedSimplices.map' {B : SegalGamma ⥤ SSet.{u}} (g : A ⟶ B) :
    reducedSimplices A ⟶ reducedSimplices B where
  app p := ↾Quot.map (Option.map ((Functor.uncurry.map g).app p)) (by
    rintro _ _ ⟨rfl, x, rfl⟩
    exact ⟨rfl, (g.app (0 : ℕ)).app p.2 x, congrArg some
      (congrArg (fun α => α.app p.2 x) (g.naturality (fromZero p.1)))⟩)
  naturality p q f := by
    ext ⟨_ | a⟩
    · rfl
    · exact congrArg (fun y => Quot.mk _ (some y))
        (NatTrans.naturality_apply (Functor.uncurry.map g) f a)

/-- The map of the spectra of two Γ-spaces given by a natural transformation. -/
def deloopingSpectrumSSet.map {B : SegalGamma ⥤ SSet.{u}} (g : A ⟶ B) :
    deloopingSpectrumSSet A ⟶ deloopingSpectrumSSet B :=
  SSet.Spectrum.Hom.mk
  (fun n => Functor.whiskerLeft ((sphereIndex n).prod' (𝟭 _)) (reducedSimplices.map' g))
  (fun _ => rfl)
  fun n => by
    ext k p
    exact NatTrans.naturality_apply (reducedSimplices.map' g)
      ((sliceMap n p.2, 𝟙 k) : ((sphereIndex n).obj k, k) ⟶ ((sphereIndex (n + 1)).obj k, k)) p.1

/-- The spectrum of simplicial sets of a Γ-space, functorially. -/
def deloopingSpectrumSSetFunctor : (SegalGamma ⥤ SSet.{u}) ⥤ SSet.Spectrum.{u} where
  obj A := deloopingSpectrumSSet A
  map g := deloopingSpectrumSSet.map g
  map_id A := by
    refine SSet.Spectrum.Hom.ext (funext fun n => ?_)
    ext k ⟨_ | a⟩ <;> rfl
  map_comp g g' := by
    refine SSet.Spectrum.Hom.ext (funext fun n => ?_)
    ext k ⟨_ | a⟩ <;> rfl

/-- The **spectrum of a Γ-space**: the geometric realisation of its spectrum of
simplicial sets, a sequential spectrum of pointed spaces, functorial in the Γ-space: Segal's
construction of a spectrum from a Γ-space.

See more: schwede-symmetric-spectra p.151
See more: schwede-symmetric-spectra p.152
Convention: the underlying sequential spectrum, the symmetric group actions forgotten; the realisation is levelwise; Γ-spaces are functors from `Γ` to simplicial sets, not asked to be pointed, special or grouplike. -/
noncomputable def deloopingSpectrum : (SegalGamma ⥤ SSet.{u}) ⥤ SequentialSpectrum.{u} :=
  deloopingSpectrumSSetFunctor ⋙ spectrumRealisation

end CobordismProgram
