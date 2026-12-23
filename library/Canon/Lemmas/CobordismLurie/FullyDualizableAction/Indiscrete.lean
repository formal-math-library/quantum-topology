import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.DualizableCore
import Canon.Lemmas.CobordismLurie.Framed.Indiscrete
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.TwoCochains
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Framed theories and fully dualizable objects of indiscrete targets

In the indiscrete category on a nonempty type every object is fully dualizable, the theories
with values in it form a contractible space, and so every map from a contractible space to the
fully dualizable objects is a weak equivalence.

## Main results

* `HigherCat.coherentNat.isWeakEquivalence_toUnit_of_contraction`
* `CobordismLurie.fullyDualizableCore_indiscrete`
* `CobordismLurie.isWeakEquivalence_toUnit_indiscreteTheories`
* `CobordismLurie.isWeakEquivalence_to_fullyDualizableCore_indiscrete`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace HigherCat

section Contraction

variable {D : Type} [SmallCategory D] (F : D ⥤ SSet.{u}) {K : SSet.{u}}

/-- A map `c : K ⊗ Δ[1] ⟶ K` moves a coherent family with values in the constant diagram at
`K` along a parameter `y` of the interval. -/
def CoherentFamily.moveAlong {P : SSet.{u}} (c : K ⊗ Δ[1] ⟶ K) (y : P ⟶ Δ[1])
    (φ : CoherentFamily F ((Functor.const D).obj K) P) :
    CoherentFamily F ((Functor.const D).obj K) P :=
  fun n σ => lift (φ n σ) (snd _ _ ≫ snd _ _ ≫ y) ≫ c

/-- Moving a coherent family along the interval gives a coherent family. -/
theorem CoherentFamily.IsCoherent.moveAlong {P : SSet.{u}} (c : K ⊗ Δ[1] ⟶ K) (y : P ⟶ Δ[1])
    {φ : CoherentFamily F ((Functor.const D).obj K) P} (h : φ.IsCoherent) :
    (φ.moveAlong F c y).IsCoherent := by
  intro k n θ σ
  have h' := h k n θ σ
  simp only [CoherentFamily.moveAlong]
  ext q ⟨a, t, p⟩
  exact congrArg (fun v => c.app q (v, y.app q p))
    (congrArg (fun g => (ConcreteCategory.hom (g.app q)) (a, t, p)) h')

/-- Moving along the interval commutes with reparametrisation. -/
theorem CoherentFamily.moveAlong_comap {P P' : SSet.{u}} (c : K ⊗ Δ[1] ⟶ K) (y : P ⟶ Δ[1])
    (κ : P' ⟶ P) (φ : CoherentFamily F ((Functor.const D).obj K) P) :
    (φ.moveAlong F c y).comap κ = (φ.comap κ).moveAlong F c (κ ≫ y) := by
  funext n σ
  ext q ⟨a, t, p⟩
  rfl

/-- A contraction of `K` contracts the homotopy coherent natural transformations into the
constant diagram at `K`. -/
theorem coherentNat.isWeakEquivalence_toUnit_of_contraction (c : K ⊗ Δ[1] ⟶ K) (v : K _⦋0⦌)
    (h₀ : SSet.ι₀ ≫ c = 𝟙 K) (h₁ : SSet.ι₁ ≫ c = SSet.const v) :
    IsWeakEquivalence (toUnit (coherentNat F ((Functor.const D).obj K))) := by
  let H : coherentNat F ((Functor.const D).obj K) ⊗ Δ[1] ⟶
      coherentNat F ((Functor.const D).obj K) :=
    { app := fun q => ↾fun x => ⟨x.1.1.moveAlong F c (SSet.yonedaEquiv.symm x.2),
        x.1.2.moveAlong F c _⟩
      naturality := fun q q' f => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨φ, a⟩ => Subtype.ext ?_
        refine Eq.trans ?_ (CoherentFamily.moveAlong_comap F c _ _ φ.1).symm
        exact congrArg ((φ.1.comap _).moveAlong F c)
          (SSet.yonedaEquiv_symm_naturality_left f.unop a).symm }
  let w : coherentNat F ((Functor.const D).obj K) _⦋0⦌ :=
    coherentNat.ofNatTrans { app := fun _ => SSet.const v, naturality := fun _ _ _ => rfl }
  refine HigherCat.isWeakEquivalence_toUnit_of_contraction H ?_ (SSet.const w) ?_
  · ext q φ
    refine Subtype.ext (funext fun n => funext fun σ => ?_)
    ext s ⟨a, t, p⟩
    exact congrArg (fun g => (ConcreteCategory.hom (g.app s)) ((φ.1 n σ).app s (a, t, p))) h₀
  · ext q φ
    refine Subtype.ext (funext fun n => funext fun σ => ?_)
    ext s ⟨a, t, p⟩
    exact congrArg (fun g => (ConcreteCategory.hom (g.app s)) ((φ.1 n σ).app s (a, t, p))) h₁

end Contraction

end HigherCat

open HigherCat HigherBord

namespace CobordismLurie

variable (n : ℕ) (T : Type) [Nonempty T]

omit [Nonempty T] in
/-- Every object of an indiscrete category is fully dualizable: it is the image of the object of
the trivial symmetric monoidal category. -/
theorem isFullyDualizable_indiscrete
    (x : ((constSSetGamma n (nerve (Codiscrete T))).obj (1 : ℕ)).Obj) :
    IsFullyDualizable (constSSetGamma n (nerve (Codiscrete T))) x := by
  have hY : ∀ (Y : SimplicialObject (SimplicialObject SSet.{0}))
      (_ : Subsingleton (((Y _⦋1⦌) _⦋0⦌) _⦋0⦌)) (p : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌)
      (f g : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌), AdmitsAdjoints.IsAdjointPair Y f g := fun Y hY p f g => by
    rw [hY.elim f (degenerateSimplex Y 1 p), hY.elim g (degenerateSimplex Y 1 p)]
    exact exists_simplex_edges_degenerateSimplex Y p (unitCounitCell_degenerateSimplex p) 1 2 2 3
  refine ⟨constSSetGamma n (discrete.obj PUnit),
    (Functor.const SegalGamma).map ((Functor.const _).map (SSet.const x)), PUnit.unit,
    ⟨fun _ => isNFoldSegal_const n _, fun m _ =>
      (isWeakEquivalence_pi_lift_discrete_map_iff (fun (_ : Fin m) (c : PUnit) => c)).2
        ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩⟩,
    ⟨fun f => ⟨⟨f, hY _ (inferInstance : Subsingleton PUnit) PUnit.unit _ _⟩,
        ⟨f, hY _ (inferInstance : Subsingleton PUnit) PUnit.unit _ _⟩⟩,
      fun _ _ _ f => ⟨⟨f, hY _ (inferInstance : Subsingleton PUnit) PUnit.unit _ _⟩,
        ⟨f, hY _ (inferInstance : Subsingleton PUnit) PUnit.unit _ _⟩⟩⟩, ?_⟩
  have h : (nerve (Codiscrete T)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  change IsEquivalentObj _ ((nerve (Codiscrete T)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) x
  rw [h]
  cases n with
  | zero => exact rfl
  | succ m => exact
    ⟨Quot.mk _ (NUpleSimplicialSpace.idHom _ x), Quot.mk _ (NUpleSimplicialSpace.idHom _ x),
      ⟨NUpleSimplicialSpace.idComp _ x,
        congrArg (Quot.mk _) (NUpleSimplicialSpace.compFirst_idComp _ x),
        congrArg (Quot.mk _) (NUpleSimplicialSpace.compSecond_idComp _ x),
        congrArg (Quot.mk _) (NUpleSimplicialSpace.compComposite_idComp _ x)⟩,
      ⟨NUpleSimplicialSpace.idComp _ x,
        congrArg (Quot.mk _) (NUpleSimplicialSpace.compFirst_idComp _ x),
        congrArg (Quot.mk _) (NUpleSimplicialSpace.compSecond_idComp _ x),
        congrArg (Quot.mk _) (NUpleSimplicialSpace.compComposite_idComp _ x)⟩⟩

/-- The fully dualizable objects of an indiscrete category are all its objects and the paths
between them. -/
theorem fullyDualizableCore_indiscrete :
    fullyDualizableCore (constSSetGamma n (nerve (Codiscrete T)))
      (isSymmetricMonoidalComplete_indiscrete n T) = ⊤ := by
  refine top_le_iff.1 ?_
  rintro Δ s - v
  exact isFullyDualizable_indiscrete n T _

/-- The nerve of an indiscrete category on a nonempty type contracts to a vertex. -/
theorem exists_contraction_indiscrete :
    ∃ (c : nerve (Codiscrete T) ⊗ Δ[1] ⟶ nerve (Codiscrete T))
      (v : (nerve (Codiscrete T)) _⦋0⦌), SSet.ι₀ ≫ c = 𝟙 _ ∧ SSet.ι₁ ≫ c = SSet.const v := by
  let t : Codiscrete T := Codiscrete.mk (Classical.arbitrary T)
  let α : 𝟭 (Codiscrete T) ⟶ (Functor.const _).obj t := { app := fun _ => ⟨⟩ }
  exact ⟨nerveHomotopyMap α, nerveEquiv.symm t, nerveHomotopyMap_ι₀ α,
    (nerveHomotopyMap_ι₁ α).trans (NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _
      fun x => CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)))⟩

/-- The theories with values in an indiscrete category form a weakly contractible space. -/
theorem isWeakEquivalence_toUnit_indiscreteTheories (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsWeakEquivalence
      (toUnit (symmMonoidalFun A (constSSetGamma n (nerve (Codiscrete T)))).core) := by
  obtain ⟨c, v, h₀, h₁⟩ := exists_contraction_indiscrete T
  exact coherentNat.isWeakEquivalence_toUnit_of_contraction
    (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) c v h₀ h₁

/-- Every map from a weakly contractible space to the fully dualizable objects of an indiscrete
category is a weak equivalence. -/
theorem isWeakEquivalence_to_fullyDualizableCore_indiscrete {X : SSet.{0}}
    (hX : IsWeakEquivalence (toUnit X))
    (e : X ⟶ (fullyDualizableCore (constSSetGamma n (nerve (Codiscrete T)))
      (isSymmetricMonoidalComplete_indiscrete n T) : SSet.{0})) : IsWeakEquivalence e := by
  have hK : IsWeakEquivalence (toUnit (nerve (Codiscrete T))) := by
    obtain ⟨c, v, h₀, h₁⟩ := exists_contraction_indiscrete T
    refine HigherCat.isWeakEquivalence_toUnit_of_contraction c h₀ (SSet.const v) ?_
    rw [h₁, SSet.comp_const]
  have : IsIso (fullyDualizableCore (constSSetGamma n (nerve (Codiscrete T)))
      (isSymmetricMonoidalComplete_indiscrete n T)).ι := by
    rw [fullyDualizableCore_indiscrete n T]
    infer_instance
  refine IsWeakEquivalence.of_comp_right ((isWeakEquivalence_of_isIso
    (fullyDualizableCore (constSSetGamma n (nerve (Codiscrete T)))
      (isSymmetricMonoidalComplete_indiscrete n T)).ι).comp hK) ?_
  rw [toUnit_unique (e ≫ _) (toUnit X)]
  exact hX

/-- A map to the objects of an indiscrete category factors through the fully dualizable ones. -/
theorem exists_lift_indiscrete {X : SSet.{0}}
    (g : X ⟶ ((constSSetGamma n (nerve (Codiscrete T))).obj (1 : ℕ)).core) :
    ∃ e : X ⟶ (fullyDualizableCore (constSSetGamma n (nerve (Codiscrete T)))
      (isSymmetricMonoidalComplete_indiscrete n T) : SSet.{0}),
      e ≫ (fullyDualizableCore (constSSetGamma n (nerve (Codiscrete T)))
        (isSymmetricMonoidalComplete_indiscrete n T)).ι = g :=
  ⟨SSet.Subcomplex.lift g (by rw [fullyDualizableCore_indiscrete n T]; exact le_top),
    SSet.Subcomplex.lift_ι _ _⟩

/-- For the one-point indiscrete category the theories have one simplex in each dimension. -/
theorem subsingleton_punitTheories (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (q : SimplexCategoryᵒᵖ) : Subsingleton
      ((symmMonoidalFun A (constSSetGamma n (nerve (Codiscrete PUnit.{1})))).core.obj q) := by
  refine ⟨fun _ _ => Subtype.ext (funext fun _ => funext fun _ => NatTrans.ext (funext fun s =>
    ConcreteCategory.hom_ext _ _ fun _ => ?_))⟩
  exact @Subsingleton.elim _ (subsingleton_nerve_codiscrete_obj PUnit.{1} s) _ _

end CobordismLurie
