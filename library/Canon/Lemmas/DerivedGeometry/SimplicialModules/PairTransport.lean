import Canon.Lemmas.DerivedGeometry.SimplicialModules.PairComplexIso
import Canon.Lemmas.DerivedGeometry.SimplicialModules.TupleSlots

/-!
# Transport of the pairs with a fixed member

Transporting the pairs of a variable and a fixed tuple over the fold map keeps the total
quasi-isomorphisms, and on complexes it is tensoring with the complex of the fixed one, which is
flat at every level and degree.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.exists_iso_tensorWith_slotTransport`.
* `DerivedGeometry.SimplicialModuleTuple.verticalQuasiIso_slotTransport_map`.
* `DerivedGeometry.SimplicialModuleTuple.flat_degreeTerm`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat SimplicialDifferential RelativeLocalization

/-- Let the pairs of objects of `D` form a category `D'` with the two members `m₀`, `m₁`, and let
`Φ ∘ F` be the tensor product of the values of `Φ` at the members.  Then on the pairs with the
second member `N` it is the tensor product with `Φ N`. -/
theorem CategoryTheory.exists_iso_tensor_of_pairs {D D' V : Type*} [Category* D] [Category* D']
    [Category* V] {t : V → V → V} (τ : ∀ {K K' L L' : V}, (K ⟶ K') → (L ⟶ L') → (t K L ⟶ t K' L'))
    (hid : ∀ K L : V, τ (𝟙 K) (𝟙 L) = 𝟙 (t K L))
    (hcomp : ∀ {K K' K'' L L' L'' : V} (f : K ⟶ K') (f' : K' ⟶ K'') (g : L ⟶ L') (g' : L' ⟶ L''),
      τ f g ≫ τ f' g' = τ (f ≫ f') (g ≫ g'))
    {Φ : D ⥤ V} {m₀ m₁ F : D' ⥤ D} {S : D ⥤ D'} {N : D} {TN : V ⥤ V}
    (i : ∀ K, TN.obj K ≅ t K (Φ.obj N))
    (hi : ∀ {K L : V} (f : K ⟶ L), TN.map f ≫ (i L).hom = (i K).hom ≫ τ f (𝟙 (Φ.obj N)))
    (e₀ : S ⋙ m₀ ≅ 𝟭 D) (e₁ : S ⋙ m₁ ≅ (Functor.const D).obj N)
    (p : ∀ Z, t (Φ.obj (m₀.obj Z)) (Φ.obj (m₁.obj Z)) ⟶ Φ.obj (F.obj Z))
    (hp : ∀ Z, IsIso (p Z))
    (hnat : ∀ {Z W} (f : Z ⟶ W),
      CommSq (τ (Φ.map (m₀.map f)) (Φ.map (m₁.map f))) (p Z) (p W) (Φ.map (F.map f))) :
    Nonempty (Φ ⋙ TN ≅ (S ⋙ F) ⋙ Φ) := by
  let T : V × V ⥤ V :=
    { obj := fun K => t K.1 K.2
      map := fun f => τ f.1 f.2
      map_id := fun _ => hid _ _
      map_comp := fun _ _ => (hcomp _ _ _ _).symm }
  let q : (m₀ ⋙ Φ).prod' (m₁ ⋙ Φ) ⋙ T ≅ F ⋙ Φ := NatIso.ofComponents (fun Z => asIso (p Z))
    fun f => (hnat f).w
  let j : Φ ⋙ Prod.sectL V (Φ.obj N) ≅ S ⋙ (m₀ ⋙ Φ).prod' (m₁ ⋙ Φ) := NatIso.ofComponents
    (fun X => Iso.prod (Φ.mapIso (e₀.symm.app X)) (Φ.mapIso (e₁.symm.app X))) fun f => by
      have h₀ := e₀.inv.naturality f
      have h₁ := e₁.inv.naturality f
      refine Prod.ext ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map h₀).trans (Φ.map_comp _ _))) ?_
      exact (congrArg (· ≫ Φ.map _) (Φ.map_id N).symm).trans ((Φ.map_comp _ _).symm.trans
        ((congrArg Φ.map h₁).trans (Φ.map_comp _ _)))
  exact ⟨Functor.isoWhiskerLeft Φ (NatIso.ofComponents i hi : TN ≅ Prod.sectL V (Φ.obj N) ⋙ T) ≪≫
    Functor.isoWhiskerRight j T ≪≫ Functor.isoWhiskerLeft S q⟩

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A : SimplicialObject (CommAlgCat.{u} k)}
  (F : (base k).Fiber (A, FinPtd.of.{u + 1} 2) ⥤ (base k).Fiber (singleBase A))
  (N : (base k).Fiber (singleBase A))

/-- The transport of the pairs of a variable and a fixed tuple. -/
noncomputable abbrev slotTransport :
    (base k).Fiber (singleBase A) ⥤ (base k).Fiber (singleBase A) :=
  slotFunctor A (0 : Fin 2) (fun _ => N) ⋙ F

/-- An isomorphism of a fibre is a vertical total quasi-isomorphism. -/
theorem verticalQuasiIso_of_isIso {i : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}}
    {X Y : (base k).Fiber i} (f : X ⟶ Y) [IsIso f] : verticalQuasiIso k f.1 :=
  have : IsIso f.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map f))
  ⟨isHomLift_id_fibre f, isTotalQuasiIso_of_isIso f.1⟩

variable {F} (ι : 𝟭 _ ⋙ Functor.Fiber.fiberInclusion ⟶ F ⋙ Functor.Fiber.fiberInclusion)
  (hι : ∀ X, (base k).IsStronglyCocartesian (positionBase A (FinPtd.fold 2)) (ι.app X))
include ι hι

/-- **On complexes the transport of pairs with a fixed member is the tensor product with its
complex.** -/
theorem exists_iso_tensorWith_slotTransport :
    Nonempty (fibreComplex A ⋙ tensorWith ((fibreComplex A).obj N) ≅
      slotTransport F N ⋙ fibreComplex A) := by
  have h (Z) : (base k).IsHomLift (positionBase A (FinPtd.fold 2)) (ι.app Z) := (hι Z).toIsHomLift
  obtain ⟨i, hi⟩ := exists_iso_tensorWith ((fibreComplex A).obj N)
  exact exists_iso_tensor_of_pairs tensorPairMap tensorPairMap_id tensorPairMap_comp i hi
    (slotSelfIso A (0 : Fin 2) (fun _ => N))
    (slotOtherIso A (0 : Fin 2) (fun _ => N) (show (1 : Fin 2) ≠ 0 by decide))
    (fun Z => @pairComplexHom _ _ _ Z (F.obj Z) (ι.app Z) (h Z))
    (fun Z => @isIso_pairComplexHom _ _ _ Z (F.obj Z) (ι.app Z) (hι Z))
    fun {Z W} f => @commSq_pairComplexHom _ _ _ Z (F.obj Z) (ι.app Z) (h Z) W (F.obj W)
      (ι.app W) (h W) f (F.map f) (ι.naturality f).symm

/-- **The transport of pairs with a fixed member keeps the total quasi-isomorphisms.** -/
theorem verticalQuasiIso_slotTransport_map {X Y : (base k).Fiber (singleBase A)} {g : X ⟶ Y}
    (hg : verticalQuasiIso k g.1) : verticalQuasiIso k ((slotTransport F N).map g).1 := by
  let S := slotFunctor A (0 : Fin 2) (fun _ => N)
  have hS : verticalQuasiIso k (S.map g).1 := verticalQuasiIso_of_members _ fun i => by
    by_cases hi : i = 0
    · subst hi
      let e := slotSelfIso A (0 : Fin 2) (fun _ => N)
      have h := NatIso.naturality_2 e g
      change verticalQuasiIso k ((S ⋙ membersFunctor A 2 0).map g).1
      rw [← h]
      exact verticalQuasiIso_comp (verticalQuasiIso_of_isIso (e.hom.app X))
        (verticalQuasiIso_comp hg (verticalQuasiIso_of_isIso (e.inv.app Y)))
    · let e := slotOtherIso A (0 : Fin 2) (fun _ => N) hi
      have h := NatIso.naturality_2 e g
      change verticalQuasiIso k ((S ⋙ membersFunctor A 2 i).map g).1
      rw [← h]
      have : IsIso (((Functor.const ((base k).Fiber (singleBase A))).obj N).map g) :=
        inferInstanceAs (IsIso (𝟙 N))
      exact verticalQuasiIso_comp (verticalQuasiIso_of_isIso (e.hom.app X))
        (verticalQuasiIso_comp (verticalQuasiIso_of_isIso
          (((Functor.const ((base k).Fiber (singleBase A))).obj N).map g))
          (verticalQuasiIso_of_isIso (e.inv.app Y)))
  exact (isStableVertical_verticalQuasiIso k).transport (positionBase A (FinPtd.fold 2))
    (ι.app (S.obj X)) (ι.app (S.obj Y)) (S.map g).1 (F.map (S.map g)).1 (hι (S.obj X))
    (hι (S.obj Y)) (F.map (S.map g)).2 (ι.naturality (S.map g)).symm hS

omit ι hι in
/-- The degrees of a tuple over an algebra are flat at every level. -/
theorem flat_degreeTerm (m : ℤ) (n : SimplexCategoryᵒᵖ) :
    Module.Flat ((algebraRing A).obj n) ((degreeTerm N m).obj n) := by
  obtain ⟨ι', b, -, -⟩ := exists_levelBasis (onlyPosition N) n
  let φ : (algebraRing A).obj n ≃+* (N.1.obj.obj n).alg.obj.carrier :=
    RingEquiv.ofBijective (toFibreAlgebra N n).toRingHom
      (ConcreteCategory.bijective_of_isIso ((eqToHom (fibre_algebra N).symm).app n))
  let := Module.compHom (fibreLevel N n).carrier φ.toRingHom
  have : Module.Free ((algebraRing A).obj n) (fibreLevel N n).carrier :=
    Module.Free.of_basis (b.mapCoeffs φ.symm fun c x =>
      show φ (φ.symm c) • x = c • x from congrArg (· • x) (φ.apply_symm_apply c))
  let inc : (degreeTerm N m).obj n →ₗ[(algebraRing A).obj n] (fibreLevel N n).carrier :=
    { toFun := degreeValue N m n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let part : (fibreLevel N n).carrier →ₗ[(algebraRing A).obj n] (degreeTerm N m).obj n :=
    { toFun := fun x => ⟨(fibreLevel N n).degreeScale (fun i => if i = m then 1 else 0) x, by
        induction x using DGModule.induction_on with
        | h₀ => rw [map_zero]; exact zero_mem _
        | hadd u v hu hv => rw [map_add]; exact add_mem hu hv
        | hmem i u hu =>
          rw [DGModule.degreeScale_of_mem _ _ hu]
          by_cases h : i = m
          · subst h
            rw [if_pos rfl, one_smul]
            exact hu
          · rw [if_neg h, zero_smul]
            exact zero_mem _⟩
      map_add' := fun u v => Subtype.ext (map_add _ u v)
      map_smul' := fun r x => Subtype.ext (DGModule.degreeScale_smul _ _
        (N.1.mem_deg_zero n (φ r)) x) }
  refine Module.Flat.of_retract inc part (LinearMap.ext fun x => Subtype.ext ?_)
  refine (DGModule.degreeScale_of_mem _ _ x.2).trans ?_
  rw [if_pos rfl, one_smul]
  rfl

end DerivedGeometry.SimplicialModuleTuple
