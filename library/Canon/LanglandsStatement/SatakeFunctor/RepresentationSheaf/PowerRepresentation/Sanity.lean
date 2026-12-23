import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.PowerRepresentation
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.PowerOfComodule
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.SpecialLinear
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.TensorPower
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the representations of the powers of an affine group

* The identity acts as the identity, points act multiplicatively and different factors commute; a
  character acts by the product of its values, and so does a change of torsors.
* The representations of the power are the comodules over any Hopf algebra that represents it.
* Two coactions of the torus on the plane with different eigenlines are not the factors of a
  representation of its square.
* The power is represented by the tensor power of the Hopf algebra; the first power is the group,
  the next one is a product with it, and the square of the multiplicative group has two different
  involutions.
* The identity change of torsors does nothing and composites act in order: for the plane of `SL₂`
  a change takes basis vectors to columns, and the two orders of two shears differ.
-/

namespace LanglandsStatement.RepresentationSheafSanity

universe u

open CategoryTheory DerivedGeometry LanglandsTheory
open scoped TensorProduct

noncomputable section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

section Representations

/-- A vector with a pure coaction is scaled by the value of the point. -/
theorem factorAction_tmul_of_coact (V : PowerRepresentation k H n) (R : CommAlgCat.{u} k)
    (i : Fin n) (g : HopfAlgebra.Points k H R) (v : V.carrier) (h : H)
    (hv : V.coact i v = v ⊗ₜ[k] h) (r : R) :
    V.factorAction R i g (r ⊗ₜ[k] v) = (r * g.1.ofConv h) ⊗ₜ[k] v := by
  simp [PowerRepresentation.factorAction, hv, TensorProduct.smul_tmul']

/-- The identity acts as the identity. -/
theorem action_one (V : PowerRepresentation k H n) (R : CommAlgCat.{u} k) : V.action R 1 = 1 :=
  RepresentationAction.action_one V

/-- Points act multiplicatively. -/
theorem action_mul (V : PowerRepresentation k H n) (R : CommAlgCat.{u} k)
    (g g' : Fin n → HopfAlgebra.Points k H R) :
    V.action R (g * g') = V.action R g * V.action R g' :=
  RepresentationAction.action_mul V g g'

/-- Points of different factors commute. -/
theorem factorAction_comm (V : PowerRepresentation k H n) (R : CommAlgCat.{u} k) {i j : Fin n}
    (hij : i ≠ j) (g g' : HopfAlgebra.Points k H R) :
    V.factorAction R i g * V.factorAction R j g' = V.factorAction R j g' * V.factorAction R i g :=
  RepresentationAction.factorAction_commute V hij g g'

/-- Group-like elements, one for each factor, give a character. -/
def characterRepresentation (x : Fin n → H) (hx : ∀ i, IsGroupLikeElem k (x i)) :
    PowerRepresentation k H n where
  carrier := k
  coact i := (TensorProduct.mk k k H).flip (x i)
  coassoc i := LinearMap.ext fun a => by simp [(hx i).comul_eq_tmul_self]
  counit i := LinearMap.ext fun a => by simp [(hx i).counit_eq_one]
  commute _ := LinearMap.ext fun a => by simp

/-- A character acts by the product of the values of the points. -/
theorem action_character (x : Fin n → H) (hx : ∀ i, IsGroupLikeElem k (x i))
    (R : CommAlgCat.{u} k) (g : Fin n → HopfAlgebra.Points k H R) (r : R) (a : k) :
    (characterRepresentation x hx).action R g (r ⊗ₜ[k] a) =
      (r * ∏ i, (g i).1.ofConv (x i)) ⊗ₜ[k] a := by
  unfold PowerRepresentation.action
  rw [← List.prod_ofFn]
  suffices ∀ l : List (Fin n),
      (l.map fun i => (characterRepresentation x hx).factorAction R i (g i)).prod (r ⊗ₜ[k] a) =
        (r * (l.map fun i => (g i).1.ofConv (x i)).prod) ⊗ₜ[k] a by
    simpa [List.ofFn_eq_map] using this (List.finRange n)
  intro l
  induction l with
  | nil => simp; rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, List.map_cons, List.prod_cons]
    refine (factorAction_tmul_of_coact (characterRepresentation x hx) R i (g i) a (x i) rfl
      _).trans ?_
    rw [mul_assoc, mul_comm (List.prod _)]
    rfl

/-- A representation of `G` acts through its one factor. -/
theorem ofComodule_action (M : FDComod.{u, u} k H) (R : CommAlgCat.{u} k)
    (g : Fin 1 → HopfAlgebra.Points k H R) :
    (PowerRepresentation.ofComodule M).action R g =
      (PowerRepresentation.ofComodule M).factorAction R 0 (g 0) := by
  simp [PowerRepresentation.action]

/-- **A representation of the power is a comodule** over every Hopf algebra `K` that represents the
power, with the same actions of all points. -/
theorem exists_comodule {K : Type u} [CommRing K] [HopfAlgebra k K]
    (e : affineGroupFunctor k K ≅ powerGroup k H n) (V : PowerRepresentation k H n) :
    ∃ (M : FDComod.{u, u} k K) (φ : V.carrier ≃ₗ[k] M.carrier), ∀ (R : CommAlgCat.{u} k)
      (g : (affineGroupFunctor k K).obj R) (v : V.carrier),
        φ.toLinearMap.lTensor R (V.action R (e.hom.app R g) (1 ⊗ₜ v)) =
          (PowerRepresentation.ofComodule M).action R (fun _ => g) (1 ⊗ₜ φ v) :=
  SatakeTheory.exists_powerComodule e V

/-- **Every comodule over such a `K` is a representation of the power**, with the same actions. -/
theorem exists_powerRepresentation {K : Type u} [CommRing K] [HopfAlgebra k K]
    (e : affineGroupFunctor k K ≅ powerGroup k H n) (M : FDComod.{u, u} k K) :
    ∃ (V : PowerRepresentation k H n) (φ : M.carrier ≃ₗ[k] V.carrier), ∀ (R : CommAlgCat.{u} k)
      (g : (affineGroupFunctor k K).obj R) (v : M.carrier),
        φ.toLinearMap.lTensor R
            ((PowerRepresentation.ofComodule M).action R (fun _ => g) (1 ⊗ₜ v)) =
          V.action R (e.hom.app R g) (1 ⊗ₜ φ v) :=
  PowerGroup.exists_powerRepresentation e M

end Representations

section Powers

/-- The power has families of points, with the operations and maps factorwise. -/
theorem powerGroup_apply {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g g' : Fin n → HopfAlgebra.Points k H R) (i : Fin n) (x : H) :
    (show Fin n → HopfAlgebra.Points k H S from
      (powerGroup k H n).map f (show (powerGroup k H n).obj R from g * g')) i =
        HopfAlgebra.pointsMap k H f.hom (g i * g' i) ∧
      (HopfAlgebra.pointsMap k H f.hom (g i)).1.ofConv x = f.hom ((g i).1.ofConv x) :=
  ⟨rfl, rfl⟩

/-- **The power is represented by the tensor power of the Hopf algebra**, naturally: the points `g`
give the map `⨂ hᵢ ↦ ∏ gᵢ(hᵢ)`. -/
theorem exists_powerGroup_equiv :
    ∃ e : ∀ R : CommAlgCat.{u} k, (powerGroup k H n).obj R ≃ ((⨂[k] _ : Fin n, H) →ₐ[k] R),
      (∀ (R : CommAlgCat.{u} k) (g : Fin n → HopfAlgebra.Points k H R) (h : Fin n → H),
        e R g (PiTensorProduct.tprod k h) = ∏ i, (g i).1.ofConv (h i)) ∧
      ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) x,
        e S ((powerGroup k H n).map f x) = f.hom.comp (e R x) :=
  SatakeTheory.exists_tensorPower_equiv k H n

/-- The first power is the group, and the zeroth is trivial. -/
theorem powerGroup_one_zero :
    Nonempty (powerGroup k H 1 ≅ affineGroupFunctor k H) ∧
      ∀ R : CommAlgCat.{u} k, Subsingleton ((powerGroup k H 0).obj R) :=
  ⟨⟨PowerGroup.oneIso k H⟩, PowerGroup.subsingleton_zero k H⟩

/-- One more factor is a product with the group, naturally in the algebra. -/
theorem powerGroup_succ (m : ℕ) :
    ∃ e : ∀ R : CommAlgCat.{u} k, (powerGroup k H (m + 1)).obj R ≃*
        (affineGroupFunctor k H).obj R × (powerGroup k H m).obj R,
      ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) x,
        e S ((powerGroup k H (m + 1)).map f x) =
          ((affineGroupFunctor k H).map f (e R x).1, (powerGroup k H m).map f (e R x).2) :=
  PowerGroup.exists_succ_mulEquiv k H m

/-- The square of the multiplicative group has two different rational points of order two. -/
theorem powerGroup_two_involutions :
    ∃ g g' : (powerGroup ℚ (AddMonoidAlgebra ℚ ℤ) 2).obj (CommAlgCat.of ℚ ℚ),
      g ≠ g' ∧ g ≠ 1 ∧ g' ≠ 1 ∧ g * g = 1 ∧ g' * g' = 1 :=
  PowerGroup.exists_two_torsion_gm

end Powers

section Changes

/-- A change of torsors moves a character by the values of its element. -/
theorem frameChange_character (x : Fin n → H) (hx : ∀ i, IsGroupLikeElem k (x i))
    {o o' : PowerTorsor k H n} (m : o ⟶ o') :
    (characterRepresentation x hx).frameChange m (1 : k) =
      (∏ i, (m.elem i).1.ofConv (x i)) ⊗ₜ[k] (1 : k) :=
  (action_character x hx _ _ 1 1).trans (by rw [one_mul])

/-- The identity change of torsors does nothing and composites act by the first change extended
along the second. -/
theorem frameChange_laws (V : PowerRepresentation k H n) :
    (∀ (o : PowerTorsor k H n) v, V.frameChange (𝟙 o) v = 1 ⊗ₜ[k] v) ∧
      ∀ (o o' o'' : PowerTorsor k H n) (m : o ⟶ o') (m' : o' ⟶ o'') (v : V.carrier),
        V.frameChange (m ≫ m') v = V.action o''.base m'.elem
          (m'.base.hom.toLinearMap.rTensor V.carrier (V.frameChange m v)) :=
  ⟨RepresentationAction.frameChange_id,
    fun _ _ _ m m' v => RepresentationAction.frameChange_comp m m' v⟩

/-- On the standard representation of `SLₙ` the change by a matrix gives its columns, so a
composite gives the columns of the product, the later change on the left. -/
theorem frameChange_specialLinear {R : CommAlgCat.{u} k} (N N' : Matrix (Fin n) (Fin n) R)
    (hN : N.det = 1) (hN' : N'.det = 1) (j : Fin n) :
    (RepresentationAction.standard k n).frameChange
        (RepresentationAction.changeBy (RepresentationAction.matrixPoint N hN) ≫
          RepresentationAction.changeBy (RepresentationAction.matrixPoint N' hN'))
        (Pi.single j 1) =
      ∑ i, (N' * N) i j ⊗ₜ[k] Pi.single i 1 :=
  RepresentationAction.frameChange_standard_comp N N' hN hN' j

/-- For `SL₂` the two orders of some two changes differ. -/
theorem frameChange_order :
    ∃ m m' : RepresentationAction.torsorAt k
        (HopfAlgebra.SpecialLinearFunctions k 2) 1 (CommAlgCat.of k k) ⟶
      RepresentationAction.torsorAt k
        (HopfAlgebra.SpecialLinearFunctions k 2) 1 (CommAlgCat.of k k),
      (RepresentationAction.standard k 2).frameChange (m ≫ m') (Pi.single 0 1) ≠
        (RepresentationAction.standard k 2).frameChange (m' ≫ m) (Pi.single 0 1) :=
  RepresentationAction.exists_frameChange_comp_ne

end Changes

section Planes

/-- The element `tᵐ` of the Hopf algebra of the torus. -/
abbrev weight (m : ℤ) : AddMonoidAlgebra ℚ ℤ := AddMonoidAlgebra.single m 1

theorem isGroupLikeElem_weight (m : ℤ) : IsGroupLikeElem ℚ (weight m) :=
  ⟨by simp [weight], by simp [weight]⟩

/-- The rational point `c` of the torus. -/
def torusPoint (c : ℚˣ) :
    HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) (CommAlgCat.of ℚ ℚ) :=
  HopfAlgebra.Points.ofAlgHom ℚ _
    (AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ c)))

theorem torusPoint_weight (c : ℚˣ) (m : ℤ) :
    (torusPoint c).1.ofConv (weight m) = ((c ^ m : ℚˣ) : ℚ) := by
  change AddMonoidAlgebra.lift ℚ ℚ ℤ _ (weight m) = _
  rw [weight, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The coaction of the diagonal torus element `(t, 1)`. -/
def diagonalCoact : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] AddMonoidAlgebra ℚ ℤ :=
  (Pi.basisFun ℚ (Fin 2)).constr ℚ ![Pi.single 0 1 ⊗ₜ weight 1, Pi.single 1 1 ⊗ₜ 1]

/-- The coaction with weights `1` on `(1, 1)` and `0` on `(0, 1)`. -/
def shearedCoact : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] AddMonoidAlgebra ℚ ℤ :=
  (Pi.basisFun ℚ (Fin 2)).constr ℚ
    ![Pi.single 0 1 ⊗ₜ weight 1 + Pi.single 1 1 ⊗ₜ (weight 1 - 1), Pi.single 1 1 ⊗ₜ 1]

theorem diagonalCoact_zero : diagonalCoact (Pi.single 0 1) = Pi.single 0 1 ⊗ₜ weight 1 := by
  rw [diagonalCoact, ← Pi.basisFun_apply ℚ (Fin 2) 0, Module.Basis.constr_basis]
  rfl

theorem diagonalCoact_one : diagonalCoact (Pi.single 1 1) = Pi.single 1 1 ⊗ₜ 1 := by
  rw [diagonalCoact, ← Pi.basisFun_apply ℚ (Fin 2) 1, Module.Basis.constr_basis]
  rfl

theorem shearedCoact_zero : shearedCoact (Pi.single 0 1) =
    Pi.single 0 1 ⊗ₜ weight 1 + Pi.single 1 1 ⊗ₜ (weight 1 - 1) := by
  rw [shearedCoact, ← Pi.basisFun_apply ℚ (Fin 2) 0, Module.Basis.constr_basis]
  rfl

theorem shearedCoact_one : shearedCoact (Pi.single 1 1) = Pi.single 1 1 ⊗ₜ 1 := by
  rw [shearedCoact, ← Pi.basisFun_apply ℚ (Fin 2) 1, Module.Basis.constr_basis]
  rfl

/-- Each of the two coactions is coassociative and counital. -/
theorem coact_laws : ∀ c ∈ ({diagonalCoact, shearedCoact} : Set _),
    (TensorProduct.assoc ℚ (Fin 2 → ℚ) _ _).toLinearMap ∘ₗ c.rTensor _ ∘ₗ c =
        (Coalgebra.comul (R := ℚ) (A := AddMonoidAlgebra ℚ ℤ)).lTensor _ ∘ₗ c ∧
      (Coalgebra.counit (R := ℚ) (A := AddMonoidAlgebra ℚ ℤ)).lTensor _ ∘ₗ c =
        (TensorProduct.mk ℚ (Fin 2 → ℚ) ℚ).flip 1 := by
  have h' : IsGroupLikeElem ℚ (1 : AddMonoidAlgebra ℚ ℤ) := IsGroupLikeElem.one
  intro c hc
  rcases hc with rfl | rfl <;> refine ⟨(Pi.basisFun ℚ (Fin 2)).ext fun i => ?_,
    (Pi.basisFun ℚ (Fin 2)).ext fun i => ?_⟩ <;>
  · rw [Pi.basisFun_apply]
    fin_cases i <;>
      simp [diagonalCoact_zero, diagonalCoact_one, shearedCoact_zero, shearedCoact_one,
        h'.comul_eq_tmul_self, h'.counit_eq_one, TensorProduct.add_tmul, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub] <;> abel

/-- Commuting coactions stay commuting under an equivalence of spaces. -/
theorem commute_of_equiv {k H W : Type u} [Field k] [CommRing H] [Bialgebra k H]
    [AddCommGroup W] [Module k W] {m : ℕ} (V : PowerRepresentation k H m)
    (e : V.carrier ≃ₗ[k] W) (c : Fin m → W →ₗ[k] W ⊗[k] H)
    (he : ∀ i v, TensorProduct.map e.toLinearMap LinearMap.id (V.coact i v) = c i (e v))
    {i j : Fin m} (hij : i ≠ j) (x : W) :
    (c i).rTensor H (c j x) = TensorProduct.rightComm k W H H ((c j).rTensor H (c i x)) := by
  let E : (V.carrier ⊗[k] H) ⊗[k] H →ₗ[k] (W ⊗[k] H) ⊗[k] H :=
    TensorProduct.map (TensorProduct.map e.toLinearMap LinearMap.id) LinearMap.id
  have hs : ∀ i v (j : Fin m), E ((V.coact i).rTensor H (V.coact j v)) =
      (c i).rTensor H (c j (e v)) := by
    intro i v j
    rw [← he]
    generalize V.coact j v = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w a => simp [E, he]
  have hr : E ∘ₗ (TensorProduct.rightComm k V.carrier H H).toLinearMap =
      (TensorProduct.rightComm k W H H).toLinearMap ∘ₗ E :=
    TensorProduct.ext_threefold fun _ _ _ => rfl
  have h := congrArg E (LinearMap.congr_fun (V.commute hij) (e.symm x))
  simp only [LinearMap.comp_apply] at h
  rw [hs, e.apply_symm_apply] at h
  refine h.trans ((LinearMap.congr_fun hr _).trans ?_)
  rw [LinearMap.comp_apply, hs, e.apply_symm_apply]
  rfl

/-- Evaluation at the second coordinate and at the point `2` of each factor. -/
def probe : ((Fin 2 → ℚ) ⊗[ℚ] AddMonoidAlgebra ℚ ℤ) ⊗[ℚ] AddMonoidAlgebra ℚ ℤ →ₗ[ℚ] ℚ :=
  let f := (torusPoint (Units.mk0 2 two_ne_zero)).1.ofConv.toLinearMap
  LinearMap.mul' ℚ ℚ ∘ₗ
    TensorProduct.map (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (LinearMap.proj 1) f) f

theorem probe_tmul (v : Fin 2 → ℚ) (a b : AddMonoidAlgebra ℚ ℤ) :
    probe (v ⊗ₜ a ⊗ₜ b) = v 1 * (torusPoint (Units.mk0 2 two_ne_zero)).1.ofConv a *
      (torusPoint (Units.mk0 2 two_ne_zero)).1.ofConv b :=
  rfl

/-- The two coactions do not commute, so form no representation of the square of the torus. -/
theorem no_representation_of_noncommuting :
    ¬ ∃ (V : PowerRepresentation ℚ (AddMonoidAlgebra ℚ ℤ) 2)
      (e : V.carrier ≃ₗ[ℚ] Fin 2 → ℚ),
      ∀ i v, TensorProduct.map e.toLinearMap LinearMap.id (V.coact i v) =
        (![diagonalCoact, shearedCoact] i) (e v) := by
  rintro ⟨V, e, he⟩
  have h := congrArg probe
    (commute_of_equiv V e ![diagonalCoact, shearedCoact] he (i := 0) (j := 1) (by decide)
      (Pi.single 0 1))
  change probe (diagonalCoact.rTensor _ (shearedCoact (Pi.single 0 1))) =
    probe (TensorProduct.rightComm ℚ _ _ _ (shearedCoact.rTensor _
      (diagonalCoact (Pi.single 0 1)))) at h
  rw [shearedCoact_zero, diagonalCoact_zero, map_add, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, diagonalCoact_zero, diagonalCoact_one,
    shearedCoact_zero, TensorProduct.add_tmul, map_add, map_add, map_add,
    TensorProduct.rightComm_tmul, TensorProduct.rightComm_tmul, probe_tmul, probe_tmul,
    probe_tmul, map_sub, map_one, torusPoint_weight] at h
  norm_num [Pi.single_apply] at h

end Planes

end

end LanglandsStatement.RepresentationSheafSanity
