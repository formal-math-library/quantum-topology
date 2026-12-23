import Canon.CobordismLurie.HomotopyBicategory
import Canon.HigherCat.Duals
import Canon.HigherCat.Truncation
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerveBicategory
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete
import Canon.Lemmas.HigherCat.ZeroLineSquareDual

/-!
# The homotopy 2-category of the unit and the object `Z`

In the symmetric monoidal 2-category `zeroSquareGamma` every 1-morphism has both adjoints and
every object has a dual, although `Z` is not invertible and the 2-morphisms are not determined
by their ends.

## Main results

* `CobordismLurie.exists_adjunctions_zeroSquare`: the adjoints in the homotopy 2-category.
* `CobordismLurie.hasDuals_truncation_zeroSquareGamma`: duals in the first direction.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

namespace CobordismLurie

/-- A pair with units and counits is adjoint when neither 1-morphism has endomorphisms besides the
identity. -/
theorem nonempty_adjunction_of_subsingleton {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) (hf : Subsingleton (f ⟶ f))
    (hg : Subsingleton (g ⟶ g)) : Nonempty (Bicategory.Adjunction f g) :=
  ⟨{ unit := η
     counit := ε
     left_triangle := (cancel_epi (Bicategory.leftUnitor f).inv).1
       ((cancel_mono (Bicategory.rightUnitor f).hom).1 (hf.elim _ _))
     right_triangle := (cancel_epi (Bicategory.rightUnitor g).inv).1
       ((cancel_mono (Bicategory.leftUnitor g).hom).1 (hg.elim _ _)) }⟩

/-- A vertex of a homotopy fibre over a space with only constant paths lies over the base
point. -/
theorem fst_app_eq_of_hasConstantPaths {X Z : SSet.{u}} (hZ : HasConstantPaths Z) (f : X ⟶ Z)
    (z : Δ[0] ⟶ Z)
    (p : (hoPullback f z) _⦋0⦌) :
    f.app (op ⦋0⦌) ((hoPullback.fst f z).app (op ⦋0⦌) p) = z.app (op ⦋0⦌) pointVertex := by
  obtain ⟨e, w, hp⟩ :=
    hoPullback.exists_eq_lift_of_hasConstantPaths hZ f z (SSet.yonedaEquiv.symm p)
  have h : (hoPullback.fst f z).app (op ⦋0⦌) p = e :=
    (congrArg (fun r => (hoPullback.fst f z).app (op ⦋0⦌) r)
      ((SSet.yonedaEquiv.apply_symm_apply p).symm.trans (congrArg SSet.yonedaEquiv hp))).trans
      (hoPullback.fst_app_yonedaEquiv_lift_const e w)
  rw [h]
  have h' := congrArg (fun t : Δ[0] ⟶ Z => t.app (op ⦋0⦌) pointVertex) w
  simpa using h'

/-- A point of the arrows with the right ends is under a 1-morphism. -/
theorem exists_objMap_fst_homSpace_eq {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (a b : X.Obj)
    (c : (X.zeroSlice _⦋1⦌) _⦋0⦌) (h0 : edgeSource X.zeroSlice c = X.objZero a)
    (h1 : edgeTarget X.zeroSlice c = X.objZero b) :
    ∃ p : (X.homSpace a b).Obj,
      objMap (hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _) p = c :=
  ⟨mapSpace.point X.zeroSlice c h0 h1, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const c))⟩

section Cells

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2)) (hX : ∀ K, HasConstantPaths (X.obj K))
  {a b : X.Obj} (f g : (X.homSpace a b).Obj)

/-- The arrow under a 2-morphism. -/
noncomputable def cellUnder (x : ((X.homSpace a b).homSpace f g).Obj) :
    ((X.curry _⦋1⦌).zeroSlice _⦋1⦌) _⦋0⦌ :=
  (((hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _).app
    (op ((consFunctor n).obj (⦋1⦌, zeroIndex n))))).app (op ⦋0⦌)
      (objMap (hoPullbackFunctor.fst _ _ : (X.homSpace a b).homSpace f g ⟶ _) x)

include hX in
/-- A 2-morphism is determined by the arrow under it. -/
theorem cellUnder_injective : Function.Injective (cellUnder X f g) := fun _ _ h =>
  hoPullback.fst_app_injective
    ((hasConstantPaths_homSpace X hX a b _).tensor (hasConstantPaths_homSpace X hX a b _)) _ _
    (hoPullback.fst_app_injective ((hX _).tensor (hX _)) _ _ h)

/-- The end of an arrow over the cells, read under the projection. -/
theorem fst_zeroSlice_map (j : Fin 2) (p : ((X.homSpace a b).zeroSlice _⦋1⦌) _⦋0⦌) :
    ((hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _).app
      (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))).app (op ⦋0⦌)
        (((X.homSpace a b).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) p) =
      ((X.curry _⦋1⦌).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
        (((hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _).app
          (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌) p) :=
  congrArg (fun t : (X.homSpace a b).obj (op ((consFunctor n).obj (⦋1⦌, zeroIndex n))) ⟶
      (X.curry _⦋1⦌).obj (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))) => t.app (op ⦋0⦌) p)
    ((hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _).naturality
      ((consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 _) :
        ((⦋0⦌, zeroIndex n) : SimplexCategory × _) ⟶ (⦋1⦌, zeroIndex n))).op)

/-- The projection of the degenerate cell on a 1-morphism. -/
theorem fst_app_objZero (z : (X.homSpace a b).Obj) :
    ((hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _).app
      (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))).app (op ⦋0⦌) ((X.homSpace a b).objZero z) =
      (X.curry _⦋1⦌).objZero (objMap (hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _) z) :=
  congrArg (fun t : (X.homSpace a b).obj (op (zeroIndex (n + 1))) ⟶
      (X.curry _⦋1⦌).obj (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))) => t.app (op ⦋0⦌) z)
    ((hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _).naturality
      (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)

/-- The point of an object at a level is its degenerate image. -/
theorem objPoint_app_pointVertex {n : ℕ} (Z : NUpleSimplicialSpace.{u} (n + 1)) (z : Z.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((Z.objPoint z).app K).app (op ⦋0⦌) pointVertex =
      (Z.map (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌) z := by
  change (SSet.const ((Z.map (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌) z) :
    Δ[0] ⟶ _).app (op ⦋0⦌) pointVertex = _
  simp

include hX in
/-- The ends of the arrow under a 2-morphism are the 1-morphisms. -/
theorem cellUnder_ends (x : ((X.homSpace a b).homSpace f g).Obj) :
    edgeSource (X.curry _⦋1⦌).zeroSlice (cellUnder X f g x) =
        (X.curry _⦋1⦌).objZero (objMap (hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _) f) ∧
      edgeTarget (X.curry _⦋1⦌).zeroSlice (cellUnder X f g x) =
        (X.curry _⦋1⦌).objZero (objMap (hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _) g) := by
  have h := fst_app_eq_of_hasConstantPaths
    ((hasConstantPaths_homSpace X hX a b _).tensor (hasConstantPaths_homSpace X hX a b _)) _ _ x
  exact ⟨(fst_zeroSlice_map X 0 _).symm.trans ((congrArg (fun t =>
      ((hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _).app
        (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))).app (op ⦋0⦌) t)
      ((congrArg Prod.fst h).trans (objPoint_app_pointVertex _ f _))).trans (fst_app_objZero X f)),
    (fst_zeroSlice_map X 1 _).symm.trans ((congrArg (fun t =>
      ((hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _).app
        (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))).app (op ⦋0⦌) t)
      ((congrArg Prod.snd h).trans (objPoint_app_pointVertex _ g _))).trans (fst_app_objZero X g))⟩

include hX in
/-- An arrow between two 1-morphisms over their objects gives a 2-morphism. -/
theorem nonempty_cell_of_arrow (d : ((X.curry _⦋1⦌).zeroSlice _⦋1⦌) _⦋0⦌)
    (hd : ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
        (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌) d =
      ((lift (X.objPoint a) (X.objPoint b)).app
        (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌) pointVertex)
    (h0 : edgeSource (X.curry _⦋1⦌).zeroSlice d =
      (X.curry _⦋1⦌).objZero (objMap (hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _) f))
    (h1 : edgeTarget (X.curry _⦋1⦌).zeroSlice d =
      (X.curry _⦋1⦌).objZero (objMap (hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _) g)) :
    Nonempty ((X.homSpace a b).homSpace f g).Obj := by
  obtain ⟨p, hp⟩ := hoPullback.exists_fst_app_eq _ _ _ hd
  refine ⟨mapSpace.point (X.homSpace a b).zeroSlice p ?_ ?_⟩
  · refine hoPullback.fst_app_injective ((hX _).tensor (hX _)) _ _ ?_
    exact (fst_zeroSlice_map X 0 p).trans ((congrArg (fun t =>
      ((X.curry _⦋1⦌).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) t)
      hp).trans (h0.trans (fst_app_objZero X f).symm))
  · refine hoPullback.fst_app_injective ((hX _).tensor (hX _)) _ _ ?_
    exact (fst_zeroSlice_map X 1 p).trans ((congrArg (fun t =>
      ((X.curry _⦋1⦌).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) t)
      hp).trans (h1.trans (fst_app_objZero X g).symm))

end Cells

section ZeroSquare

variable {a b : (zeroSquareSpace 1).Obj}

/-- The space of 1-morphisms between two objects. -/
noncomputable abbrev squareHom (a b : (zeroSquareSpace 1).Obj) :
    NUpleSimplicialSpace.{0} (0 + 1) :=
  homSpace (n := 0 + 1) (zeroSquareSpace 1) a b

/-- The pasting diagram under a 1-morphism. -/
noncomputable def squareArrow (f : (squareHom a b).Obj) : MonoidChain (ZeroLineSquare 1 0) 1 :=
  objMap (hoPullbackFunctor.fst _ _ : squareHom a b ⟶ _) f

/-- The truth value of a 1-morphism. -/
noncomputable def squareVal (f : (squareHom a b).Obj) : Bool :=
  ((squareArrow f).1 0 1).val 0 1 0 0

/-- The truth value of an object. -/
def squareObjVal (a : (zeroSquareSpace 1).Obj) : Bool :=
  ((show MonoidChain (ZeroLineSquare 0 0) 1 from a).1 0 1).val 0 0 0 0

/-- An object is determined by its truth value. -/
theorem squareObjVal_injective : Function.Injective squareObjVal := fun a b h =>
  zeroSquareNerve.ext_val (c := a) (c' := b) fun x y u v => by
    obtain rfl : x = 0 := Fin.fin_one_eq_zero x
    obtain rfl : y = 0 := Fin.fin_one_eq_zero y
    obtain rfl : u = 0 := Fin.fin_one_eq_zero u
    obtain rfl : v = 0 := Fin.fin_one_eq_zero v
    exact h

/-- The two ends of the pasting diagram of a 1-morphism. -/
theorem squareArrow_ends (f : (squareHom a b).Obj) :
    ((squareArrow f).1 0 1).val 0 0 0 0 = squareObjVal a ∧
      ((squareArrow f).1 0 1).val 1 1 0 0 = squareObjVal b := by
  have h := fst_app_eq_of_hasConstantPaths
    ((hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _)) _ _ f
  exact ⟨congrArg (fun t : MonoidChain (ZeroLineSquare 0 0) 1 => (t.1 0 1).val 0 0 0 0)
      (congrArg Prod.fst h),
    congrArg (fun t : MonoidChain (ZeroLineSquare 0 0) 1 => (t.1 0 1).val 0 0 0 0)
      (congrArg Prod.snd h)⟩

/-- A 1-morphism is below its two objects. -/
theorem squareVal_le (f : (squareHom a b).Obj) (h : squareVal f = true) :
    squareObjVal a = true ∧ squareObjVal b = true := by
  obtain ⟨ha, hb⟩ := squareArrow_ends f
  have h1 := ((squareArrow f).1 0 1).and₁ 0 0 1 0 0 (by decide) (by decide)
  have h2 := ((squareArrow f).1 0 1).and₁ 0 1 1 0 0 (by decide) (by decide)
  change ((squareArrow f).1 0 1).val 0 1 0 0 = true at h
  rw [ha, h, Bool.and_true] at h1
  rw [hb, h, Bool.true_and] at h2
  exact ⟨h1, h2⟩

/-- A 1-morphism is determined by its truth value. -/
theorem squareVal_injective : Function.Injective (squareVal (a := a) (b := b)) := fun f g h =>
  hoPullback.fst_app_injective
    ((hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _)) _ _
    (zeroSquareNerve.ext_val (c := squareArrow f) (c' := squareArrow g) fun x y u v => by
      obtain rfl : u = 0 := Fin.fin_one_eq_zero u
      obtain rfl : v = 0 := Fin.fin_one_eq_zero v
      fin_cases x <;> fin_cases y
      · exact (squareArrow_ends f).1.trans (squareArrow_ends g).1.symm
      · exact h
      · exact (ZeroLineSquare.symm₁ _ 1 0 0 0).trans
          (h.trans (ZeroLineSquare.symm₁ _ 1 0 0 0).symm)
      · exact (squareArrow_ends f).2.trans (squareArrow_ends g).2.symm)

/-- Between any two objects there is the 1-morphism with truth value `false`. -/
theorem exists_squareVal_eq_false (a b : (zeroSquareSpace 1).Obj) :
    ∃ f : (squareHom a b).Obj, squareVal f = false := by
  let X : NUpleSimplicialSpace.{0} (1 + 1) := zeroSquareSpace 1
  let c : (X.zeroSlice _⦋1⦌) _⦋0⦌ := (MonoidChain.ofList
    [ZeroLineSquare.ofChain 0 (ZeroLineChain.alternating 1 (squareObjVal a) (squareObjVal b)
      false)] 1 : MonoidChain (ZeroLineSquare 1 0) 1)
  have hc : (show MonoidChain (ZeroLineSquare 1 0) 1 from c).1 0 1 = ZeroLineSquare.ofChain 0
      (ZeroLineChain.alternating 1 (squareObjVal a) (squareObjVal b) false) :=
    MonoidChain.ofList_one_entry _
  have h0 : edgeSource X.zeroSlice c = X.objZero a := by
    apply zeroSquareNerve.ext_val (i := 0) (j := 0)
    intro x y u v
    obtain rfl : x = 0 := Fin.fin_one_eq_zero x
    obtain rfl : y = 0 := Fin.fin_one_eq_zero y
    obtain rfl : u = 0 := Fin.fin_one_eq_zero u
    obtain rfl : v = 0 := Fin.fin_one_eq_zero v
    exact congrArg (fun s : ZeroLineSquare 1 0 => s.val 0 0 0 0) hc
  have h1 : edgeTarget X.zeroSlice c = X.objZero b := by
    apply zeroSquareNerve.ext_val (i := 0) (j := 0)
    intro x y u v
    obtain rfl : x = 0 := Fin.fin_one_eq_zero x
    obtain rfl : y = 0 := Fin.fin_one_eq_zero y
    obtain rfl : u = 0 := Fin.fin_one_eq_zero u
    obtain rfl : v = 0 := Fin.fin_one_eq_zero v
    exact congrArg (fun s : ZeroLineSquare 1 0 => s.val 1 1 0 0) hc
  obtain ⟨p, hp⟩ := exists_objMap_fst_homSpace_eq (n := 0 + 1) X a b c h0 h1
  refine ⟨p, ?_⟩
  exact (congrArg (fun z : MonoidChain (ZeroLineSquare 1 0) 1 => (z.1 0 1).val 0 1 0 0) hp).trans
    ((congrArg (fun s : ZeroLineSquare 1 0 => s.val 0 1 0 0) hc).trans rfl)

/-- Between any two parallel 1-morphisms there is a 2-morphism, the largest one. -/
theorem nonempty_squareCell (f g : (squareHom a b).Obj) :
    Nonempty ((squareHom a b).homSpace f g).Obj := by
  have hh : ∀ (u : Fin 2) (x : Fin 2),
      ((![ZeroLineSquare.base ((squareArrow f).1 0 1), ZeroLineSquare.base ((squareArrow g).1 0 1)]
        u).val x x) = (ZeroLineSquare.base ((squareArrow f).1 0 1)).val x x := by
    intro u x
    fin_cases u
    · rfl
    · fin_cases x
      · exact (squareArrow_ends g).1.trans (squareArrow_ends f).1.symm
      · exact (squareArrow_ends g).2.trans (squareArrow_ends f).2.symm
  let s : ZeroLineSquare 1 1 := ZeroLineSquare.ofChains
    ![ZeroLineSquare.base ((squareArrow f).1 0 1), ZeroLineSquare.base ((squareArrow g).1 0 1)] hh
  let d : MonoidChain (ZeroLineSquare 1 1) 1 := MonoidChain.ofList [s] 1
  have hs : d.1 0 1 = s := MonoidChain.ofList_one_entry _
  have hu : ∀ (u : Fin 2) (x y : Fin 2), s.val x y u u =
      (![ZeroLineSquare.base ((squareArrow f).1 0 1), ZeroLineSquare.base ((squareArrow g).1 0 1)]
        u).val x y := by
    intro u x y
    change decide (∀ w, u ⊓ u ≤ w → w ≤ u ⊔ u → _ = true) = _
    rw [inf_idem, sup_idem, Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨fun h => h u le_rfl le_rfl, fun h w hw hw' => by rwa [le_antisymm hw' hw]⟩
  refine nonempty_cell_of_arrow (n := 0) (zeroSquareSpace 1)
    (fun _ => hasConstantPaths_discrete _) f g d (Prod.ext ?_ ?_) ?_ ?_
  · refine Eq.trans ?_ (objPoint_app_pointVertex (n := 0 + 1) (zeroSquareSpace 1) a _).symm
    refine zeroSquareNerve.ext_val (i := 0) (j := 1) fun x y u v => ?_
    obtain rfl : x = 0 := Fin.fin_one_eq_zero x
    obtain rfl : y = 0 := Fin.fin_one_eq_zero y
    exact (congrArg (fun t : ZeroLineSquare 1 1 => t.val 0 0 u v) hs).trans
      ((s.glob 0 u v).trans ((hu 0 0 0).trans (squareArrow_ends f).1))
  · refine Eq.trans ?_ (objPoint_app_pointVertex (n := 0 + 1) (zeroSquareSpace 1) b _).symm
    refine zeroSquareNerve.ext_val (i := 0) (j := 1) fun x y u v => ?_
    obtain rfl : x = 0 := Fin.fin_one_eq_zero x
    obtain rfl : y = 0 := Fin.fin_one_eq_zero y
    exact (congrArg (fun t : ZeroLineSquare 1 1 => t.val 1 1 u v) hs).trans
      ((s.glob 1 u v).trans ((hu 0 1 1).trans (squareArrow_ends f).2))
  · refine zeroSquareNerve.ext_val (i := 1) (j := 0) fun x y u v => ?_
    obtain rfl : u = 0 := Fin.fin_one_eq_zero u
    obtain rfl : v = 0 := Fin.fin_one_eq_zero v
    exact (congrArg (fun t : ZeroLineSquare 1 1 => t.val x y 0 0) hs).trans (hu 0 x y)
  · refine zeroSquareNerve.ext_val (i := 1) (j := 0) fun x y u v => ?_
    obtain rfl : u = 0 := Fin.fin_one_eq_zero u
    obtain rfl : v = 0 := Fin.fin_one_eq_zero v
    exact (congrArg (fun t : ZeroLineSquare 1 1 => t.val x y 1 1) hs).trans (hu 1 x y)

/-- A 1-morphism with truth value `false` has no 2-endomorphism besides the identity. -/
theorem subsingleton_squareCell_of_false {f : (squareHom a b).Obj} (hf : squareVal f = false) :
    Subsingleton ((squareHom a b).homSpace f f).Obj := by
  refine ⟨fun p q => cellUnder_injective (n := 0) (zeroSquareSpace 1)
    (fun _ => hasConstantPaths_discrete _) f f ?_⟩
  obtain ⟨hp0, hp1⟩ := cellUnder_ends (n := 0) (zeroSquareSpace 1)
    (fun _ => hasConstantPaths_discrete _) f f p
  obtain ⟨hq0, hq1⟩ := cellUnder_ends (n := 0) (zeroSquareSpace 1)
    (fun _ => hasConstantPaths_discrete _) f f q
  let sp := (show MonoidChain (ZeroLineSquare 1 1) 1 from
    cellUnder (n := 0) (zeroSquareSpace 1) f f p).1 0 1
  let sq := (show MonoidChain (ZeroLineSquare 1 1) 1 from
    cellUnder (n := 0) (zeroSquareSpace 1) f f q).1 0 1
  have he : ∀ x y u, sp.val x y u u = sq.val x y u u := by
    intro x y u
    fin_cases u
    · exact congrArg (fun t : MonoidChain (ZeroLineSquare 1 0) 1 => (t.1 0 1).val x y 0 0)
        (hp0.trans hq0.symm)
    · exact congrArg (fun t : MonoidChain (ZeroLineSquare 1 0) 1 => (t.1 0 1).val x y 0 0)
        (hp1.trans hq1.symm)
  have hz : ∀ r : ZeroLineSquare 1 1, r.val 0 1 0 0 = false → r.val 0 1 0 1 = false := by
    intro r hr
    have h := r.and₂ 0 1 0 0 1 (by decide) (by decide)
    rw [hr, Bool.false_and] at h
    exact h.symm
  have hp : sp.val 0 1 0 0 = false :=
    (congrArg (fun t : MonoidChain (ZeroLineSquare 1 0) 1 => (t.1 0 1).val 0 1 0 0) hp0).trans hf
  have hq : sq.val 0 1 0 0 = false :=
    (congrArg (fun t : MonoidChain (ZeroLineSquare 1 0) 1 => (t.1 0 1).val 0 1 0 0) hq0).trans hf
  refine zeroSquareNerve.ext_val (i := 1) (j := 1) fun x y u v => ?_
  show sp.val x y u v = sq.val x y u v
  fin_cases u <;> fin_cases v
  · exact he x y 0
  · fin_cases x <;> fin_cases y
    · exact (sp.glob 0 0 1).trans ((he 0 0 0).trans (sq.glob 0 0 1).symm)
    · exact (hz sp hp).trans (hz sq hq).symm
    · exact (sp.symm₁ 1 0 0 1).trans ((hz sp hp).trans ((hz sq hq).symm.trans (sq.symm₁ 0 1 0 1)))
    · exact (sp.glob 1 0 1).trans ((sp.glob 1 0 0).symm.trans
        ((he 1 1 0).trans ((sq.glob 1 0 0).trans (sq.glob 1 0 1).symm)))
  · fin_cases x <;> fin_cases y
    · exact (sp.glob 0 1 0).trans ((he 0 0 0).trans (sq.glob 0 1 0).symm)
    · exact (sp.symm₂ 0 1 1 0).trans ((hz sp hp).trans ((hz sq hq).symm.trans (sq.symm₂ 0 1 0 1)))
    · exact (sp.symm₁ 1 0 1 0).trans ((sp.symm₂ 0 1 1 0).trans ((hz sp hp).trans
        ((hz sq hq).symm.trans ((sq.symm₂ 0 1 0 1).trans (sq.symm₁ 0 1 1 0)))))
    · exact (sp.glob 1 1 0).trans ((sp.glob 1 0 0).symm.trans
        ((he 1 1 0).trans ((sq.glob 1 0 0).trans (sq.glob 1 1 0).symm)))
  · exact he x y 1

/-- The truth value of an identity is that of its object. -/
theorem squareVal_idHom (a : (zeroSquareSpace 1).Obj) :
    squareVal (idHom (n := 0 + 1) (zeroSquareSpace 1) a) = squareObjVal a := by
  let X : NUpleSimplicialSpace.{0} (1 + 1) := zeroSquareSpace 1
  let d : (X.curry _⦋0⦌).Obj := SSet.yonedaEquiv ((X.objPoint a).app (op (zeroIndex 1)))
  have h : squareArrow (idHom (n := 0 + 1) X a) = objMap (X.curry.σ 0) d :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_comp _ _))
  refine (congrArg (fun t : MonoidChain (ZeroLineSquare 1 0) 1 => (t.1 0 1).val 0 1 0 0) h).trans ?_
  have hd : d = X.objZero a := SSet.yonedaEquiv_const _
  rw [hd]
  rfl

end ZeroSquare

section Adjunctions

/-- In the homotopy 2-category every 1-morphism has both adjoints: the one with the same truth
value in the other direction. -/
theorem exists_adjunctions_zeroSquare {hX : IsNFoldSegal (zeroSquareSpace 1)}
    (a b : HomotopyBicategory (n := 0) (zeroSquareSpace 1) hX) (f : a ⟶ b) :
    (∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f)) ∧
      ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r) := by
  have hne : ∀ {c d : HomotopyBicategory (n := 0) (zeroSquareSpace 1) hX} (p q : c ⟶ d),
      Nonempty (p ⟶ q) := fun p q => (nonempty_squareCell (HomotopyBicategory.Hom.arrow p)
        (HomotopyBicategory.Hom.arrow q)).elim fun x => nonempty_hom_of_cell x
  by_cases hv : squareVal (a := a.obj) (b := b.obj) (HomotopyBicategory.Hom.arrow f) = true
  · obtain ⟨ha, hb⟩ := squareVal_le _ hv
    obtain rfl : a = b := congrArg HomotopyBicategory.mk
      (squareObjVal_injective (ha.trans hb.symm))
    obtain rfl : f = 𝟙 a := by
      have h : HomotopyBicategory.Hom.arrow f = HomotopyBicategory.Hom.arrow (𝟙 a) :=
        squareVal_injective (hv.trans (by rw [HomotopyBicategory.arrow_id, squareVal_idHom, ha]))
      exact congrArg HomotopyBicategory.homMk h
    exact ⟨⟨_, ⟨Bicategory.Adjunction.id a⟩⟩, ⟨_, ⟨Bicategory.Adjunction.id a⟩⟩⟩
  · obtain ⟨r, hr⟩ := exists_squareVal_eq_false b.obj a.obj
    have hf := subsingleton_hom_of_cell (f := f) (g := f)
      (subsingleton_squareCell_of_false (Bool.eq_false_iff.2 hv))
    have hg := subsingleton_hom_of_cell (f := HomotopyBicategory.homMk (a := b) (b := a) r)
      (g := HomotopyBicategory.homMk (a := b) (b := a) r) (subsingleton_squareCell_of_false hr)
    exact ⟨⟨_, nonempty_adjunction_of_subsingleton (hne _ _).some (hne _ _).some hg hf⟩,
      ⟨_, nonempty_adjunction_of_subsingleton (hne _ _).some (hne _ _).some hf hg⟩⟩

end Adjunctions

section Duals

/-- The objects and the 1-morphisms of the 2-category, as the 1-morphisms and 2-morphisms of the
bar construction of its first direction, are the double nerve of the line and the zero space. -/
noncomputable def zeroSquareFirstCellsIso :
    (deloopingSpace (zeroSquareGamma ⋙ truncation 1 1)).cells 1 ≅ zeroLineNerve :=
  NatIso.ofComponents (fun a => NatIso.ofComponents
    (fun b => zeroSquareBaseIso a.unop.len b.unop.len) (by
    intro b b' g
    have key : ∀ c : MonoidChain (ZeroLineSquare b.unop.len 0) a.unop.len,
        MonoidChain.mapHom ZeroLineSquare.base ZeroLineSquare.base_monotone _
          (MonoidChain.mapHom (ZeroLineSquare.reindex g.unop.toOrderHom OrderHom.id)
            (ZeroLineSquare.reindex_monotone _ _) _
            (MonoidChain.push (cutIndex (𝟙 a.unop : a.unop ⟶ a.unop).toOrderHom) c)) =
        MonoidChain.mapHom (ZeroLineChain.reindex g.unop.toOrderHom)
          (ZeroLineChain.reindex_monotone _) _
          (MonoidChain.mapHom ZeroLineSquare.base ZeroLineSquare.base_monotone _ c) := by
      intro c
      rw [MonoidChain.push_cutIndex]
      rfl
    ext l c
    exact key c)) (by
    intro a a' f
    have key : ∀ (b : SimplexCategoryᵒᵖ)
        (c : MonoidChain (ZeroLineSquare b.unop.len 0) a.unop.len),
        MonoidChain.mapHom ZeroLineSquare.base ZeroLineSquare.base_monotone _
          (MonoidChain.push (cutIndex f.unop.toOrderHom) c) =
        MonoidChain.reindex f.unop.toOrderHom
          (MonoidChain.mapHom ZeroLineSquare.base ZeroLineSquare.base_monotone _ c) := by
      intro b c
      rw [MonoidChain.mapHom_push, MonoidChain.push_cutIndex]
    apply NatTrans.ext
    funext b
    ext l c
    exact key b c)

/-- The first direction has duals: the unit is invertible and `Z` is its own dual. -/
theorem hasDuals_truncation_zeroSquareGamma :
    HasDuals (zeroSquareGamma ⋙ truncation 1 1) := by
  refine ⟨fun f => ?_, fun j hj hj' => absurd hj' (by omega)⟩
  have hinv : ∀ e, ((zeroSquareFirstCellsIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((zeroSquareFirstCellsIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e) = e := fun e =>
    congrArg (fun t : (deloopingSpace (zeroSquareGamma ⋙ truncation 1 1)).cells 1 ⟶
      (deloopingSpace (zeroSquareGamma ⋙ truncation 1 1)).cells 1 =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e) zeroSquareFirstCellsIso.hom_inv_id
  have key : AdmitsAdjoints.IsAdjointPair
      ((deloopingSpace (zeroSquareGamma ⋙ truncation 1 1)).cells 1) f f := by
    let e := ((zeroSquareFirstCellsIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f
    have h : AdmitsAdjoints.IsAdjointPair zeroLineNerve e e := by
      by_cases he : zeroLineNerve.isLine e 0 1 = true
      · obtain ⟨x⟩ : Nonempty (((zeroLineNerve _⦋0⦌) _⦋0⦌) _⦋0⦌) :=
          ⟨MonoidChain.unit (ZeroLineChain 0) 0⟩
        have he' : e = degenerateSimplex zeroLineNerve 1 x :=
          zeroLineNerve.ext_one (he.trans (zeroLineNerve.isLine_degenerateSimplex x).symm)
        rw [he']
        exact exists_simplex_edges_degenerateSimplex zeroLineNerve x
          (unitCounitCell_degenerateSimplex x) 1 2 2 3
      · have he' : e = zeroLineNerve.zeroPoint 1 :=
          zeroLineNerve.ext_one ((Bool.eq_false_iff.2 he).trans rfl)
        rw [he']
        exact ⟨zeroLineNerve.zeroPoint 4,
          (unitCounitCell_iff_adjunctionArrows _).2 zeroLineNerve.adjunctionArrows_zeroPoint,
          ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, zeroLineNerve.ext_one rfl⟩,
          ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, zeroLineNerve.ext_one rfl⟩⟩
    have h' := exists_simplex_edges_map zeroSquareFirstCellsIso.inv
      (fun _ hω => UnitCounitCell.map zeroSquareFirstCellsIso.inv hω) 1 2 2 3 _ _ h
    rw [hinv] at h'
    exact h'
  exact ⟨⟨f, key⟩, ⟨f, key⟩⟩

end Duals

end CobordismLurie
