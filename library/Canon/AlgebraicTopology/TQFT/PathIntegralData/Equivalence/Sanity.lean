import Canon.AlgebraicTopology.TQFT.PathIntegralData.Equivalence
import Canon.AlgebraicTopology.TQFT.PathIntegralData.Sanity
import Canon.Lemmas.ComplementaryLemmas.ConnectedPoint
import Canon.Lemmas.ComplementaryLemmas.StateNatural

/-!
# Tests: equivalence of path integral data

* Equivalence is an equivalence relation.
* Equivalent data give the same number to every closed manifold, and they distinguish the same
  states; the data of a plane at the point and the line data differ on the circle, and data whose
  states are set to zero on the bordisms to the empty object are not equivalent to the given ones.
* For the data of two monoidal functors an equivalence is a monoidal natural isomorphism.
* Example: the exchange of the two colours is an equivalence of the data of a plane with themselves.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal ComplementaryLemmas

universe v u₁ v₁

namespace PathIntegralData

variable {K : Type v} [Field K] {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]

/-- If the isomorphisms at connected objects are the values of a family at all objects that
respects the empty object and disjoint unions, then their extensions are its values. -/
theorem unionIso_eq {Y Y' : PathIntegralData K B} (χ : ∀ E : B, Y.space E ≅ Y'.space E)
    (hu : (χ (𝟙_ B)).hom ≫ Y'.unitIso.hom = Y.unitIso.hom)
    (ht : ∀ E F : B, (χ (E ⊗ F)).hom ≫ (Y'.tensorIso E F).hom =
      (Y.tensorIso E F).hom ≫ ((χ E).hom ⊗ₘ (χ F).hom))
    (w : FreeMonoidalCategory {E : B // IsConnectedObject E}) :
    unionIso (fun E _ => χ E) w = χ (unionObj w) := by
  induction w with
  | of E => rfl
  | unit =>
    refine Iso.ext ?_
    show Y.unitIso.hom ≫ Y'.unitIso.inv = (χ (𝟙_ B)).hom
    rw [← hu, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  | tensor w w' h h' =>
    refine Iso.ext ?_
    show (Y.tensorIso _ _).hom ≫ ((unionIso _ w).hom ⊗ₘ (unionIso _ w').hom) ≫
      (Y'.tensorIso _ _).inv = (χ (unionObj w ⊗ unionObj w')).hom
    rw [h, h', ← Category.assoc, ← ht, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inverse isomorphisms at connected objects extend to the inverses of the extensions. -/
theorem unionIso_symm {Y Y' : PathIntegralData K B}
    (χ : ∀ E : B, IsConnectedObject E → (Y.space E ≅ Y'.space E))
    (w : FreeMonoidalCategory {E : B // IsConnectedObject E}) :
    unionIso (fun E hE => (χ E hE).symm) w = (unionIso χ w).symm := by
  induction w with
  | of E => rfl
  | unit => exact Iso.ext rfl
  | tensor w w' h h' =>
    refine Iso.ext ?_
    show (Y'.tensorIso _ _).hom ≫ ((unionIso _ w).hom ⊗ₘ (unionIso _ w').hom) ≫
      (Y.tensorIso _ _).inv = ((Y'.tensorIso _ _).hom ≫ _) ≫ (Y.tensorIso _ _).inv
    rw [h, h', Category.assoc]
    rfl

/-- The extensions of composites are the composites of the extensions. -/
theorem unionIso_trans {Y Y' Y'' : PathIntegralData K B}
    (χ : ∀ E : B, IsConnectedObject E → (Y.space E ≅ Y'.space E))
    (χ' : ∀ E : B, IsConnectedObject E → (Y'.space E ≅ Y''.space E))
    (w : FreeMonoidalCategory {E : B // IsConnectedObject E}) :
    unionIso (fun E hE => χ E hE ≪≫ χ' E hE) w = unionIso χ w ≪≫ unionIso χ' w := by
  induction w with
  | of E => rfl
  | unit =>
    refine Iso.ext ?_
    show Y.unitIso.hom ≫ Y''.unitIso.inv =
      (Y.unitIso.hom ≫ Y'.unitIso.inv) ≫ Y'.unitIso.hom ≫ Y''.unitIso.inv
    simp
  | tensor w w' h h' =>
    refine Iso.ext ?_
    show (Y.tensorIso _ _).hom ≫ ((unionIso _ w).hom ⊗ₘ (unionIso _ w').hom) ≫
      (Y''.tensorIso _ _).inv = ((Y.tensorIso _ _).hom ≫
        ((unionIso χ w).hom ⊗ₘ (unionIso χ w').hom) ≫ (Y'.tensorIso _ _).inv) ≫
          (Y'.tensorIso _ _).hom ≫ ((unionIso χ' w).hom ⊗ₘ (unionIso χ' w').hom) ≫
            (Y''.tensorIso _ _).inv
    rw [h, h']
    simp

/-- Equivalence of path integral data is an equivalence relation. -/
theorem equivalence_equivalent : _root_.Equivalence (Equivalent (K := K) (B := B)) where
  refl Y := ⟨⟨fun _ _ => Iso.refl _, fun w M => by
    rw [unionIso_eq (fun _ => Iso.refl _) (by simp) (by simp)]
    exact Category.comp_id _⟩⟩
  symm := fun ⟨e⟩ => ⟨⟨fun E hE => (e.iso E hE).symm, fun w M => by
    rw [unionIso_symm, ← e.state_comp_iso w M]
    simp⟩⟩
  trans := fun ⟨e⟩ ⟨e'⟩ => ⟨⟨fun E hE => e.iso E hE ≪≫ e'.iso E hE, fun w M => by
    rw [unionIso_trans, Iso.trans_hom, ← Category.assoc, e.state_comp_iso, e'.state_comp_iso]⟩⟩

/-- The number that path integral data give to a closed manifold, a bordism from the empty object to
itself. -/
def closedNumber (Y : PathIntegralData K B) (M : 𝟙_ B ⟶ 𝟙_ B) : K :=
  (Y.state M ≫ Y.unitIso.hom).hom (1 : K)

/-- Equivalent data give the same number to every closed manifold. -/
theorem Equivalent.closedNumber_eq {Y Y' : PathIntegralData K B} (h : Y.Equivalent Y')
    (M : 𝟙_ B ⟶ 𝟙_ B) : Y.closedNumber M = Y'.closedNumber M := by
  obtain ⟨e⟩ := h
  have h : Y.state M ≫ Y.unitIso.hom ≫ Y'.unitIso.inv = Y'.state M := e.state_comp_iso .unit M
  rw [closedNumber, closedNumber, ← h, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Two bordisms to a disjoint union of connected objects have the same state in `Y` exactly if they
have the same state in data equivalent to `Y`. -/
theorem Equivalent.state_eq_iff {Y Y' : PathIntegralData K B} (h : Y.Equivalent Y')
    (w : FreeMonoidalCategory {E : B // IsConnectedObject E}) (M M' : 𝟙_ B ⟶ unionObj w) :
    Y.state M = Y.state M' ↔ Y'.state M = Y'.state M' := by
  obtain ⟨e⟩ := h
  rw [← e.state_comp_iso w M, ← e.state_comp_iso w M', cancel_mono]

/-- The path integral data of a monoidal functor: its values on objects and on the bordisms out of
the empty object, with its structure isomorphisms. -/
def ofFunctor (F : B ⥤ ModuleCat.{v} K) [F.Monoidal] : PathIntegralData K B where
  space := F.obj
  unitIso := (Functor.Monoidal.εIso F).symm
  state M := ε F ≫ F.map M
  tensorIso E E' := (Functor.Monoidal.μIso F E E').symm

/-- When every object is a disjoint union of connected ones, the data of two monoidal functors are
equivalent exactly if there is a monoidal natural isomorphism between the functors. -/
theorem equivalent_ofFunctor_iff [RightRigidCategory B]
    (hB : ∀ E : B, ∃ w : FreeMonoidalCategory {E : B // IsConnectedObject E},
      Nonempty (E ≅ unionObj w))
    (F G : B ⥤ ModuleCat.{v} K) [F.Monoidal] [G.Monoidal] :
    (ofFunctor F).Equivalent (ofFunctor G) ↔ ∃ φ : F ≅ G, NatTrans.IsMonoidal φ.hom := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨φ, _⟩ => ⟨⟨fun E _ => φ.app E, fun w M => ?_⟩⟩⟩
  · have h : ∀ w : FreeMonoidalCategory {E : B // IsConnectedObject E},
        productIso F G e.iso w = unionIso e.iso w := by
      intro w
      induction w with
      | of E => rfl
      | unit => rfl
      | tensor w w' h h' =>
        have h₀ := congrArg₂ (fun i j => i ⊗ᵢ j) h h'
        exact congrArg (fun i => (Functor.Monoidal.μIso F _ _).symm ≪≫ i ≪≫
          Functor.Monoidal.μIso G _ _) h₀
    obtain ⟨φ, hφ, -⟩ := exists_isMonoidal_of_states (F := F) (G := G) (a := e.iso) hB
      fun w M => by rw [h w, ← Category.assoc]; exact e.state_comp_iso w M
    exact ⟨φ, hφ⟩
  · rw [unionIso_eq (Y := ofFunctor F) (Y' := ofFunctor G) (fun E => φ.app E)
      (NatTrans.IsMonoidal.app_unit_comp_η φ.hom) fun E F =>
        NatTrans.IsMonoidal.app_tensor_comp_δ φ.hom E F]
    show (ε F ≫ F.map M) ≫ φ.hom.app _ = ε G ≫ G.map M
    rw [Category.assoc, φ.hom.naturality, NatTrans.IsMonoidal.unit_assoc]

end PathIntegralData

namespace PathIntegralDataSanity

open PathIntegralData Bordism.Combinatorial
open scoped TensorProduct

/-- The data `Y` with the state of every bordism into a disconnected or empty object replaced by
`0`. -/
def zeroStatesOffConnected {K : Type v} [Field K] {B : Type u₁} [Category.{v₁} B]
    [MonoidalCategory B] (Y : PathIntegralData K B) : PathIntegralData K B :=
  open Classical in { Y with state := fun {E} M => if IsConnectedObject E then Y.state M else 0 }

/-- Data which agree on connected objects and differ on closed manifolds are not equivalent: if `Y`
gives some closed manifold a nonzero number, it is not equivalent to the data with the same spaces
and the same states into connected objects, and the number `0` for every closed manifold. -/
theorem not_equivalent_zeroStatesOffConnected {K : Type v} [Field K] {B : Type u₁}
    [Category.{v₁} B] [MonoidalCategory B] (Y : PathIntegralData K B) (M : 𝟙_ B ⟶ 𝟙_ B)
    (hM : Y.closedNumber M ≠ 0) : ¬ Y.Equivalent (zeroStatesOffConnected Y) := by
  intro h
  refine hM ((h.closedNumber_eq M).trans ?_)
  have h0 : (zeroStatesOffConnected Y).state M = 0 := if_neg fun h => h.1.false (Iso.refl _)
  rw [closedNumber, h0, Limits.zero_comp]
  rfl

/-- The plane data give the circle the number `2`, the dimension of the plane. -/
theorem closedNumber_twoDimData_circle :
    twoDimData.closedNumber OrientedPoints.circle = 2 := by
  rw [closedNumber, twoDimData_state_circle]
  exact mul_one (2 : ℚ)

/-- The plane data are not equivalent to the line data. -/
theorem not_equivalent_twoDimData_lineData : ¬ twoDimData.Equivalent lineDataPoints := fun h => by
  have h' := h.closedNumber_eq OrientedPoints.circle
  rw [closedNumber_twoDimData_circle] at h'
  have h1 : lineDataPoints.closedNumber OrientedPoints.circle = 1 := rfl
  rw [h1] at h'
  norm_num at h'

/-- The exchange of the two colours on the functions on the colourings of a set of points. -/
def swapColours (X : Type) : ColourSpace X ≃ₗ[ℚ] ColourSpace X :=
  LinearEquiv.funCongrLeft ℚ ℚ (Equiv.arrowCongr (Equiv.refl X) Bool.involutive_not.toPerm)

/-- The exchange of the colours composes a function with the exchange. -/
theorem swapColours_apply {X : Type} (w : ColourSpace X) (c : Colouring X) :
    swapColours X w c = w fun x => !c x := rfl

/-- The exchange of the colours takes the basis vector of a colouring to that of the exchanged
colouring. -/
theorem swapColours_single {X : Type} [Fintype X] [DecidableEq X] (c : Colouring X) :
    swapColours X (Pi.single c 1) = Pi.single (fun x => !c x) 1 := by
  funext d
  rw [swapColours_apply, Pi.single_apply, Pi.single_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · exact funext fun x => by rw [← h, Bool.not_not]
  · exact funext fun x => by rw [h, Bool.not_not]

/-- The gluing isomorphism takes the basis vector of a colouring of a disjoint union to the tensor
product of the basis vectors of its two parts. -/
theorem colourTensorEquiv_single (α β : Type) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (c : Colouring (α ⊕ β)) :
    colourTensorEquiv α β (Pi.single c 1) =
      (Pi.single (c ∘ Sum.inl) 1 : ColourSpace α) ⊗ₜ[ℚ]
        (Pi.single (c ∘ Sum.inr) 1 : ColourSpace β) := by
  have h : ∀ p : Colouring α × Colouring β, (Pi.single c 1 : ColourSpace (α ⊕ β))
      ((Equiv.sumArrowEquivProdArrow α β Bool).symm p) =
        if p = (c ∘ Sum.inl, c ∘ Sum.inr) then 1 else 0 := by
    intro p
    rw [Pi.single_apply]
    exact if_congr (Equiv.symm_apply_eq _) rfl rfl
  simp only [colourTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
    Module.Basis.equivFun_symm_apply, LinearMap.funLeft_apply, h, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Module.Basis.tensorProduct_apply,
    Pi.basisFun_apply]

/-- The exchange of the colours respects the gluing isomorphisms. -/
theorem colourTensorEquiv_swapColours (α β : Type) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (w : ColourSpace (α ⊕ β)) :
    colourTensorEquiv α β (swapColours (α ⊕ β) w) =
      TensorProduct.map (swapColours α).toLinearMap (swapColours β).toLinearMap
        (colourTensorEquiv α β w) := by
  refine LinearMap.congr_fun (f := (colourTensorEquiv α β).toLinearMap ∘ₗ
    (swapColours (α ⊕ β)).toLinearMap) (g := TensorProduct.map (swapColours α).toLinearMap
      (swapColours β).toLinearMap ∘ₗ (colourTensorEquiv α β).toLinearMap)
    ((Pi.basisFun ℚ (Colouring (α ⊕ β))).ext fun c => ?_) w
  rw [Pi.basisFun_apply]
  show colourTensorEquiv α β (swapColours (α ⊕ β) (Pi.single c 1)) = TensorProduct.map _ _
    (colourTensorEquiv α β (Pi.single c 1))
  rw [swapColours_single, colourTensorEquiv_single, colourTensorEquiv_single,
    TensorProduct.map_tmul]
  show _ = swapColours α (Pi.single _ 1) ⊗ₜ swapColours β (Pi.single _ 1)
  rw [swapColours_single, swapColours_single]
  rfl

/-- The exchange of the colours carries the state of every bordism to itself. -/
theorem state_comp_swapColours {E : OrientedPoints} (M : 𝟙_ OrientedPoints ⟶ E) :
    twoDimData.state M ≫ (swapColours E.Pt).toModuleIso.hom = twoDimData.state M := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  show swapColours E.Pt ((twoDimData.state M).hom (1 : ℚ)) = (twoDimData.state M).hom (1 : ℚ)
  rw [twoDimData_state_apply_one]
  funext c
  rw [swapColours_apply]
  unfold arcVector
  refine if_congr (forall_congr' fun t => ?_) rfl rfl
  generalize OrientedPoints.tailPt t = x
  generalize OrientedPoints.headPt (M.arc t) = y
  rcases x with x | x <;> rcases y with y | y <;> first | exact x.elim | exact y.elim | skip
  exact Bool.not_inj_iff

/-- The exchange of the two colours is an equivalence of the plane data with themselves. -/
def swapEquivalence : twoDimData.Equivalence twoDimData where
  iso E _ := (swapColours E.Pt).toModuleIso
  state_comp_iso w M := by
    rw [unionIso_eq (Y := twoDimData) (Y' := twoDimData) (fun E => (swapColours E.Pt).toModuleIso)
      (ModuleCat.hom_ext (LinearMap.ext fun w =>
        congrArg w (Subsingleton.elim (α := Colouring Empty) _ _)))
      fun E F => ModuleCat.hom_ext (LinearMap.ext fun w =>
        colourTensorEquiv_swapColours E.Pt F.Pt w)]
    exact state_comp_swapColours M

/-- That equivalence is not the identity: it exchanges the two basis vectors of the plane of the
positive point, which is connected. -/
theorem swapEquivalence_iso_ne_refl :
    swapEquivalence.iso OrientedPoints.plusPt ConnectedPoint.isConnectedObject_plusPt ≠
      Iso.refl _ := by
  intro h
  have h1 : swapColours (Fin 1) (Pi.single (fun _ => true) 1) = Pi.single (fun _ => true) 1 :=
    congrArg (fun i : twoDimData.space OrientedPoints.plusPt ≅ _ => i.hom.hom
      (Pi.single (fun _ => true) 1 : ColourSpace (Fin 1))) h
  rw [swapColours_single] at h1
  have h2 := congrFun h1 fun _ => true
  rw [Pi.single_eq_same, Pi.single_apply, if_neg] at h2
  · exact zero_ne_one h2
  · exact fun h => Bool.noConfusion (congrFun h 0)

end PathIntegralDataSanity

end
