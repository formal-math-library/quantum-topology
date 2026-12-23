import Canon.HigherCat.HomotopyTwoCategory
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.MonoidNerveTwoCategory
import Canon.Lemmas.HigherCat.WitnessEdges
import Canon.Lemmas.HigherCat.ComponentCategory

/-!
# Tests of the homotopy 2-category

Its arrows, 2-morphisms, composites and identities are those of the spaces of arrows and of
witnesses. In the double nerve of an ordered monoid it is the monoid with its order, so left and
right adjoints differ and some arrows have none.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

namespace HomotopyTwoCategorySanity

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

/-- The 1-morphisms from `x` to `y` are the objects of the space of arrows from `x` to `y`. -/
theorem hom_eq (x y : X.Obj) :
    letI := homotopyTwoCategory X hX
    (x ⟶ y) = (X.homSpace x y).Obj := rfl

/-- The 2-morphisms from `f` to `g` are the path components of the homotopy fibre over `(f, g)`
of the 1-morphisms of the space of arrows. -/
theorem nonempty_equiv_pathComponents (x y : X.Obj) :
    letI := homotopyTwoCategory X hX
    ∀ f g : x ⟶ y,
      Nonempty (SSet.π₀ (mapSpace (X.homSpace x y).zeroSlice ((X.homSpace x y).objZero f)
        ((X.homSpace x y).objZero g)) ≃ (f ⟶ g)) :=
  fun f g => ⟨(Equiv.cast (congrArg SSet.π₀ (homSpace_ofSimplicial_obj_zero
    (X.homSpace x y).zeroSlice ((X.homSpace x y).objZero f)
      ((X.homSpace x y).objZero g))).symm).trans
      (componentHomEquiv (W := X.homSpace x y) (hX.vertexFibre ![x, y]) f g)⟩

/-- For a complete Segal space a 2-morphism from `f` to `g` is a class of equivalent objects of
the space of 2-morphisms from `f` to `g`, so an isomorphism class of 2-morphisms. -/
theorem nonempty_equiv_isomorphismClasses (hC : IsCompleteNFoldSegal X) (x y : X.Obj) :
    letI := homotopyTwoCategory X hC.1
    ∀ f g : x ⟶ y,
      Nonempty ((f ⟶ g) ≃ Quot (IsEquivalentObj ((X.homSpace x y).homSpace f g))) := by
  intro f g
  let K := (X.homSpace x y).homSpace f g
  have hK : IsCompleteNFoldSegal K :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hC x y) f g
  have iff := isEquivalentObj_iff_of_isCompleteNFoldSegal hK
  obtain ⟨e⟩ := nonempty_equiv_pathComponents hC.1 x y f g
  refine ⟨e.symm.trans (Equiv.ofBijective
    (Quot.lift SSet.π₀.mk fun a b h => (iff a b).1 h) ⟨?_, ?_⟩).symm⟩
  · rintro ⟨a⟩ ⟨b⟩ h
    exact Quot.sound ((iff a b).2 h)
  · intro c
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨Quot.mk _ a, rfl⟩

/-- The composite arrow of every witness is isomorphic to the composite of its two arrows. -/
theorem nonempty_witness_iso (x y z : X.Obj) :
    letI := homotopyTwoCategory X hX
    ∀ (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) (t : (X.compSpace x y z).Obj),
      objMap (X.compFirst x y z) t = f → objMap (X.compSecond x y z) t = g →
        objMap (X.compComposite x y z) t = h → Nonempty (h ≅ f ≫ g) := by
  intro f g h t hf hg hh
  have e₁ : (X.firstEdge x y z).obj t = f := by
    rw [X.firstEdge_eq_compFirst]
    exact hf
  have e₂ : (X.secondEdge x y z).obj t = g := by
    rw [X.secondEdge_eq_compSecond]
    exact hg
  have e₃ : (X.longEdge x y z).obj t = h := by
    rw [X.longEdge_eq_compComposite]
    exact hh
  exact ⟨compCell hX t e₁ e₂ e₃⟩

/-- The identity of `x` is the degenerate arrow on `x`. -/
theorem id_eq_idHom (x : X.Obj) :
    letI := homotopyTwoCategory X hX
    (𝟙 x : x ⟶ x) = X.idHom x := by
  change (unitArrow X x : (X.homSpace x x).Obj) = X.idHom x
  unfold unitArrow vertexSelf degenerateEdge faceFunctor idHom
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((X.vertexFibreMap _ _).app (op (zeroIndex (n + 1))))).symm.trans ?_
  congr 1
  dsimp only [vertexFibreMap, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · rfl
  · rfl

/-- Whiskering is horizontal composition with an identity 2-morphism. -/
theorem whiskering_eq {x y z : X.Obj} :
    letI := homotopyTwoCategory X hX
    ∀ (f f' : x ⟶ y) (g g' : y ⟶ z) (η : f ⟶ f') (θ : g ⟶ g'),
      Bicategory.whiskerRight η g ≫ Bicategory.whiskerLeft f' θ =
        (horizontalComp hX x y z).map ((η, θ) : (f, g) ⟶ (f', g')) :=
  fun _ _ _ _ η θ => ((horizontalComp hX x y z).map_comp _ _).symm.trans
    (congrArg (horizontalComp hX x y z).map (Prod.ext (Category.comp_id η) (Category.id_comp θ)))

/-- The associator is the one of horizontal composition. -/
theorem associator_eq {w x y z : X.Obj} :
    letI := homotopyTwoCategory X hX
    ∀ (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z),
      Bicategory.associator f g h = (associatorNatIso hX w x y z).app ((f, g), h) :=
  fun _ _ _ => rfl

/-- At the three edges of a tetrahedron the associator is given by the cells of the four
faces. -/
theorem associator_tetrahedron_eq {w x y z : X.Obj} (q : FibreCat X ![w, x, y, z]) :
    letI := homotopyTwoCategory X hX
    letI e (i j : Fin 4) (h : i ≤ j) := (X.edgeFunctor ![w, x, y, z] i j h).obj q
    (cellAt hX ![w, x, y, z] q (by decide : (0 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3)
        rfl rfl rfl).hom ≫
      whiskerR hX (cellAt hX ![w, x, y, z] q (by decide : (0 : Fin 4) ≤ 1)
        (by decide : (1 : Fin 4) ≤ 2) rfl rfl rfl).hom (e 2 3 (by decide)) ≫
      (Bicategory.associator (a := w) (b := x) (c := y) (d := z)
        (e 0 1 (by decide)) (e 1 2 (by decide)) (e 2 3 (by decide))).hom =
    (cellAt hX ![w, x, y, z] q (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 3)
        rfl rfl rfl).hom ≫
      whiskerL hX (e 0 1 (by decide)) (cellAt hX ![w, x, y, z] q
        (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3) rfl rfl rfl).hom :=
  associator_cellAt hX _ q (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl

/-- The pentagon of the associator: on four composable arrows the two ways of re-bracketing
`((f g) h) k` to `f (g (h k))` agree. -/
theorem associator_pentagon {v w x y z : X.Obj} (f : ArrowCat X v w) (g : ArrowCat X w x)
    (h : ArrowCat X x y) (k : ArrowCat X y z) :
    (horizontalComp hX v y z).map
        (((associatorNatIso hX v w x y).hom.app ((f, g), h), 𝟙 k) :
          ((horizontalComp hX v x y).obj ((horizontalComp hX v w x).obj (f, g), h), k) ⟶
            ((horizontalComp hX v w y).obj (f, (horizontalComp hX w x y).obj (g, h)), k)) ≫
      (associatorNatIso hX v w y z).hom.app ((f, (horizontalComp hX w x y).obj (g, h)), k) ≫
      (horizontalComp hX v w z).map
        ((𝟙 f, (associatorNatIso hX w x y z).hom.app ((g, h), k)) :
          (f, (horizontalComp hX w y z).obj ((horizontalComp hX w x y).obj (g, h), k)) ⟶
            (f, (horizontalComp hX w x z).obj (g, (horizontalComp hX x y z).obj (h, k)))) =
    (associatorNatIso hX v x y z).hom.app (((horizontalComp hX v w x).obj (f, g), h), k) ≫
      (associatorNatIso hX v w x z).hom.app ((f, g), (horizontalComp hX x y z).obj (h, k)) :=
  horizontal_pentagon hX f g h k

/-- The left unitor is the inverse of the cell of the degenerate triangle `0, 0, 1`. -/
theorem leftUnitor_eq {x y : X.Obj} :
    letI := homotopyTwoCategory X hX
    ∀ (f : x ⟶ y) (t : FibreCat X ![x, x, y]) (v : FibreCat X ![x])
      (_ : t = (leftDegenerate X x y).obj f) (_ : v = (X.vertexFunctor ![x, y] 0).obj f)
      (h₁ : (X.firstEdge x x y).obj t = (X.degenerateEdge x).obj v)
      (h₂ : (X.secondEdge x x y).obj t = f) (h₃ : (X.longEdge x x y).obj t = f),
      (Bicategory.leftUnitor f).hom =
        whiskerR hX (unitIso hX v).hom f ≫ (compCell hX t h₁ h₂ h₃).inv :=
  fun f _ _ ht hv h₁ h₂ h₃ => leftUnitor_hom_app hX f ht hv h₁ h₂ h₃

/-- The right unitor is the inverse of the cell of the degenerate triangle `0, 1, 1`. -/
theorem rightUnitor_eq {x y : X.Obj} :
    letI := homotopyTwoCategory X hX
    ∀ (f : x ⟶ y) (t : FibreCat X ![x, y, y]) (v : FibreCat X ![y])
      (_ : t = (rightDegenerate X x y).obj f) (_ : v = (X.vertexFunctor ![x, y] 1).obj f)
      (h₁ : (X.firstEdge x y y).obj t = f)
      (h₂ : (X.secondEdge x y y).obj t = (X.degenerateEdge y).obj v)
      (h₃ : (X.longEdge x y y).obj t = f),
      (Bicategory.rightUnitor f).hom =
        whiskerL hX f (unitIso hX v).hom ≫ (compCell hX t h₁ h₂ h₃).inv :=
  fun f _ _ ht hv h₁ h₂ h₃ => rightUnitor_hom_app hX f ht hv h₁ h₂ h₃

/-- In the double nerve of monotone maps of `false < true` there is a 2-morphism from the
constant map at `false` to the one at `true` and none back. -/
theorem twoMorphism_direction :
    letI hS := monoidFibre.isNFoldSegal_space (M := MonotoneEnd Bool)
    letI := homotopyTwoCategory _ hS
    ∀ (a b : (monoidFibre.space (MonotoneEnd Bool)).Obj) (f g : a ⟶ b),
      monoidFibre.value f = ⟨OrderHom.const Bool false⟩ →
      monoidFibre.value g = ⟨OrderHom.const Bool true⟩ →
        Nonempty (f ⟶ g) ∧ IsEmpty (g ⟶ f) := by
  intro a b f g hf hg
  have h := monoidFibre.nonempty_hom_iff_value
    (monoidFibre.isNFoldSegal_space (M := MonotoneEnd Bool)) (a := a) (b := b)
  refine ⟨(h f g).2 ?_, ⟨fun u => ?_⟩⟩
  · rw [hf, hg]
    exact fun _ => Bool.false_le _
  · have h' := (h g f).1 ⟨u⟩
    rw [hf, hg] at h'
    exact absurd (h' false) (by decide)

/-- The constant map at `false` is left adjoint to the one at `true`, which has no right
adjoint. -/
theorem adjunction_direction :
    letI hS := monoidFibre.isNFoldSegal_space (M := MonotoneEnd Bool)
    letI := homotopyTwoCategory _ hS
    ∀ (a b : (monoidFibre.space (MonotoneEnd Bool)).Obj) (f : a ⟶ b) (g : b ⟶ a),
      monoidFibre.value f = ⟨OrderHom.const Bool false⟩ →
      monoidFibre.value g = ⟨OrderHom.const Bool true⟩ →
        Nonempty (Bicategory.Adjunction f g) ∧
          ∀ h : a ⟶ b, IsEmpty (Bicategory.Adjunction g h) := by
  intro a b f g hf hg
  refine ⟨(monoidFibre.nonempty_adjunction_iff monoidFibre.isNFoldSegal_space f g).2 ?_,
    fun h => ⟨fun adj => ?_⟩⟩
  · rw [hf, hg]
    exact ⟨fun _ => Bool.le_true _, fun _ => Bool.false_le _⟩
  · obtain ⟨h₁, h₂⟩ :=
      (monoidFibre.nonempty_adjunction_iff monoidFibre.isNFoldSegal_space g h).1 ⟨adj⟩
    rw [hg] at h₁ h₂
    have h₀ : true ≤ false := h₂ false
    exact absurd h₀ (by decide)

/-- In the double nerve of the ordered natural numbers the arrow of `1` has no adjoint on
either side. -/
theorem one_no_adjoint :
    letI hS := monoidFibre.isNFoldSegal_space (M := Multiplicative ℕ)
    letI := homotopyTwoCategory _ hS
    ∀ (a b : (monoidFibre.space (Multiplicative ℕ)).Obj) (f : a ⟶ b) (g : b ⟶ a),
      monoidFibre.value f = Multiplicative.ofAdd 1 →
        IsEmpty (Bicategory.Adjunction f g) ∧ IsEmpty (Bicategory.Adjunction g f) := by
  intro a b f g hf
  refine ⟨⟨fun adj => ?_⟩, ⟨fun adj => ?_⟩⟩
  · have h :=
      ((monoidFibre.nonempty_adjunction_iff monoidFibre.isNFoldSegal_space f g).1 ⟨adj⟩).2
    rw [hf] at h
    have h' : (monoidFibre.value g).toAdd + 1 ≤ (0 : ℕ) := h
    omega
  · have h :=
      ((monoidFibre.nonempty_adjunction_iff monoidFibre.isNFoldSegal_space g f).1 ⟨adj⟩).2
    rw [hf] at h
    have h' : 1 + (monoidFibre.value g).toAdd ≤ (0 : ℕ) := h
    omega

/-- Composition is the product with the first arrow first, and identities are `1`. -/
theorem value_comp_id :
    letI hS := monoidFibre.isNFoldSegal_space (M := MonotoneEnd Bool)
    letI := homotopyTwoCategory _ hS
    ∀ (a b c : (monoidFibre.space (MonotoneEnd Bool)).Obj) (f : a ⟶ b) (g : b ⟶ c),
      monoidFibre.value f = ⟨OrderHom.const Bool false⟩ →
      monoidFibre.value g = ⟨OrderHom.const Bool true⟩ →
        monoidFibre.value (f ≫ g) = ⟨OrderHom.const Bool true⟩ ∧
          monoidFibre.value (𝟙 a : a ⟶ a) = ⟨OrderHom.id⟩ := by
  intro a b c f g hf hg
  refine ⟨?_, monoidFibre.value_unitArrow a⟩
  refine (monoidFibre.value_horizontalComp monoidFibre.isNFoldSegal_space f g).trans ?_
  rw [hf, hg]
  rfl

/-- Every monotone map is the element of an arrow. -/
theorem exists_arrow (a b : (monoidFibre.space (MonotoneEnd Bool)).Obj) (φ : Bool →o Bool) :
    letI := homotopyTwoCategory _ (monoidFibre.isNFoldSegal_space (M := MonotoneEnd Bool))
    ∃ f : a ⟶ b, monoidFibre.value f = ⟨φ⟩ :=
  monoidFibre.exists_value_eq a b _

end HomotopyTwoCategorySanity

end HigherCat
