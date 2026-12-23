import Canon.HigherFusion.Ribbon.BraidedTruncation
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Handedness
import Canon.Lemmas.HigherFusion.Ribbon.LineSquares
import Canon.Lemmas.HigherFusion.Ribbon.SecondAssociator
import Canon.Lemmas.HigherFusion.Ribbon.TruncationExists
import Canon.Lemmas.HigherFusion.Ribbon.TruncationUnique

/-!
# Tests of the comparisons for the truncation of a twice delooped category

The double delooping of the lines: the level `(a, b, •)` holds a line in each of the `a * b`
squares of the grid, and an operator adds up the lines in the squares it merges.  Its truncation
is the category of lines, with objects the two degrees and the two signs as automorphisms.

* The structure of the commutative monoid of lines, with the symmetry of sign `0`, is induced.
* Every triple Segal space that is connected in the two delooping directions induces a braided
  monoidal structure, so the conditions are satisfiable in the generality of the source.
* The induced structure is unique: two of them agree by a braided identity functor.
* The symmetry of the Koszul rule on the same monoidal category is not: the interchange of the
  two directions forces the symmetry of the odd line with itself to have sign `0`.
* Every braided monoidal category is induced, by its grid delooping, and whatever structure has
  comparisons there is that one: reading in the category is braided monoidal for it.  For lines
  graded by the integers it adds the degrees and braids by `2 ^ (x y)`; a product moved by one
  degree is not induced.
* The right unit law, the common unit of the two directions and the associativity of the second one
  follow from the other clauses; the associativity of the first one and the unit laws of the second
  one do not: twisted sums fail them.
* The handedness is fixed: for the lines graded by the integers, with the braiding `2 ^ (x y)`
  that is no symmetry, the delooping induces that braiding and not its reverse.
-/

noncomputable section

namespace HigherFusion.BraidedTruncationComparisons.Sanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat LineSquares

attribute [local instance] lineMonoidal truncationMonoidal

/-- The source's case: a twice delooped category has a braided monoidal truncation. -/
theorem exists_comparisons {Y : NUpleSimplicialSpace.{0} (2 + 1)} (hY : IsNFoldSegal Y)
    (hc : IsJConnected 1 Y) :
    ∃ (m : MonoidalCategory (BraidedTruncation Y))
      (br : @BraidedCategory (BraidedTruncation Y) _ m),
      Nonempty (@BraidedTruncationComparisons Y m br) :=
  exists_braidedTruncationComparisons hY hc

/-- **Uniqueness**: on a twice delooped category two structures with comparisons agree, the
identity functor between them being braided monoidal. -/
theorem eq_up_to_braided_id {Y : NUpleSimplicialSpace.{0} (2 + 1)} (hY : IsNFoldSegal Y)
    (hc : IsJConnected 1 Y) {m₁ m₂ : MonoidalCategory (BraidedTruncation Y)}
    {b₁ : @BraidedCategory (BraidedTruncation Y) _ m₁}
    {b₂ : @BraidedCategory (BraidedTruncation Y) _ m₂}
    (B₁ : @BraidedTruncationComparisons Y m₁ b₁) (B₂ : @BraidedTruncationComparisons Y m₂ b₂) :
    Nonempty (@Functor.Braided (BraidedTruncation Y) _ m₁ b₁ (BraidedTruncation Y) _ m₂ b₂
      (𝟭 (BraidedTruncation Y))) :=
  BraidedTruncationComparisons.exists_braided_id hY hc B₁ B₂

open CategoryTheory.RibbonBalancedSanity in
/-- **Handedness**: for the braiding `2 ^ (x y)` of integer graded lines, which is no symmetry,
the comparisons exist for the braiding read as it on the truncation of the delooping and none
exist for its reverse. -/
theorem exists_comparisons_handed :
    ∃ (m : MonoidalCategory (BraidedTruncation (gridDelooping (Ln ℤ))))
      (b : @BraidedCategory (BraidedTruncation (gridDelooping (Ln ℤ))) _ m),
      Nonempty (@BraidedTruncationComparisons _ m b) ∧
        (∀ b' : @BraidedCategory (BraidedTruncation (gridDelooping (Ln ℤ))) _ m,
          (∀ p q, (b'.braiding p q).hom = (b.braiding q p).inv) →
            IsEmpty (@BraidedTruncationComparisons _ m b')) ∧
          ∀ p, v ((gridValue (Ln ℤ)).map (b.braiding p p).hom) =
            (2 : ℂ) ^ (((gridValue (Ln ℤ)).obj p).as * ((gridValue (Ln ℤ)).obj p).as) :=
  exists_handed_comparisons

/-- **Uniqueness along a functor**: comparisons of the two products read along a functor to any
braided category make it braided monoidal for every structure with comparisons. -/
theorem braided_of_comparisons_along {Y : NUpleSimplicialSpace.{0} (2 + 1)} (hY : IsNFoldSegal Y)
    (hc : IsJConnected 1 Y) (m : MonoidalCategory (BraidedTruncation Y))
    (b : @BraidedCategory (BraidedTruncation Y) _ m) (C : @BraidedTruncationComparisons Y m b)
    {E : Type} [Category.{0} E] [MonoidalCategory E] [BraidedCategory E]
    {G : BraidedTruncation Y ⥤ E} (A : AlongComparisons G)
    (hr : A.tensorIso.IsRightUnitor A.unitIso)
    (hu : ∀ v : hoCat ((firstDirection Y ⦋0⦌).obj (op ⦋0⦌)),
      A.unitIso.hom.app ((hoCat.map ((secondDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v) =
        A.stackUnitIso.hom.app ((hoCat.map ((firstDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v) ≫
          G.map (eqToHom (hoCatObj_map_comm Y _ _ v))) :
    Nonempty (@Functor.Braided _ _ m b _ _ _ _ G) :=
  A.nonempty_braided hY hc C hr hu

section Grid

open CategoryTheory.RibbonBalancedSanity

/-- **Example**: every braided monoidal category is the truncation of its grid delooping, with
comparisons, along an equivalence that respects the product and the braiding. -/
theorem exists_comparisons_of_braided (E : Type) [SmallCategory E] [MonoidalCategory E]
    [BraidedCategory E] :
    ∃ (m : MonoidalCategory (BraidedTruncation (gridDelooping E)))
      (b : @BraidedCategory (BraidedTruncation (gridDelooping E)) _ m),
      Nonempty (@BraidedTruncationComparisons _ m b) ∧
        Nonempty (@Functor.Braided _ _ m b _ _ _ _ (gridValue E)) ∧
          (gridValue E).IsEquivalence := by
  obtain ⟨m, b, hG, -, -, -, -, hC⟩ := exists_braided_gridValue E
  exact ⟨m, b, hC, ⟨hG⟩, inferInstance⟩

/-- **The comparisons fix the product and the braiding**: whatever structure they are given for on
the truncation of the grid delooping of `E`, reading in `E` is braided monoidal for it. -/
theorem gridValue_braided (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
    (m : MonoidalCategory (BraidedTruncation (gridDelooping E)))
    (b : @BraidedCategory (BraidedTruncation (gridDelooping E)) _ m)
    (C : @BraidedTruncationComparisons _ m b) :
    Nonempty (@Functor.Braided _ _ m b _ _ _ _ (gridValue E)) := by
  obtain ⟨m₀, b₀, hG, -, -, -, -, ⟨C₀⟩⟩ := exists_braided_gridValue E
  obtain ⟨h⟩ := exists_braided_id (isKMonoidal_gridDelooping E).1.1
    ((isKMonoidal_gridDelooping E).2 1 rfl) C C₀
  exact ⟨(@Functor.Braided.instComp _ _ m b _ _ m₀ b₀ _ _ _ _
    (𝟭 (BraidedTruncation (gridDelooping E))) (gridValue E) h hG)⟩

/-- **Values**: for lines graded by the integers the product of an induced structure adds the
degrees, and its braiding of two lines of degrees `x` and `y`, read through any tensorator of the
reading, is `2 ^ (x y)`. -/
theorem integerLines_values
    (m : MonoidalCategory (BraidedTruncation (gridDelooping (Ln ℤ))))
    (b : @BraidedCategory (BraidedTruncation (gridDelooping (Ln ℤ))) _ m)
    (C : @BraidedTruncationComparisons _ m b)
    (p q : BraidedTruncation (gridDelooping (Ln ℤ))) :
    let x := ((gridValue (Ln ℤ)).obj p).as
    let y := ((gridValue (Ln ℤ)).obj q).as
    ((gridValue (Ln ℤ)).obj (m.tensorObj p q)).as = x + y ∧
      v ((gridValue (Ln ℤ)).map (b.braiding p p).hom) = (2 : ℂ) ^ (x * x) ∧
        v ((gridValue (Ln ℤ)).map ((b.braiding p q).hom ≫ (b.braiding q p).hom)) =
          (2 : ℂ) ^ (2 * x * y) := by
  intro x y
  obtain ⟨hG⟩ := gridValue_braided (Ln ℤ) m b C
  let G := gridValue (Ln ℤ)
  have hd : (G.obj (m.tensorObj p q)).as = x + y :=
    (as_eq_of_iso (Functor.Monoidal.μIso G p q)).symm
  have hβ : ∀ a c : BraidedTruncation (gridDelooping (Ln ℤ)),
      v (Functor.LaxMonoidal.μ G a c) * v (G.map (b.braiding a c).hom) =
        (2 : ℂ) ^ ((G.obj a).as * (G.obj c).as) * v (Functor.LaxMonoidal.μ G c a) := fun a c =>
    congrArg v (Functor.LaxBraided.braided (F := G) a c)
  refine ⟨hd, ?_, ?_⟩
  · have := hβ p p
    refine mul_left_cancel₀ (scalar_ne_zero (Functor.LaxMonoidal.μ G p p)) ?_
    exact this.trans (mul_comm _ _)
  · rw [Functor.map_comp, v_comp]
    have h₁ := hβ p q
    have h₂ := hβ q p
    have hz : v (Functor.LaxMonoidal.μ G p q) * v (Functor.LaxMonoidal.μ G q p) ≠ 0 :=
      mul_ne_zero (scalar_ne_zero _) (scalar_ne_zero _)
    refine mul_left_cancel₀ hz ?_
    rw [show (2 * x * y : ℤ) = x * y + y * x by ring, zpow_add₀ two_ne_zero]
    linear_combination (v (Functor.LaxMonoidal.μ G q p) * v (G.map (b.braiding q p).hom)) * h₁ +
      (2 : ℂ) ^ (x * y) * v (Functor.LaxMonoidal.μ G q p) * h₂

/-- **Non-example**: the product moved by one degree is no induced one, with any braiding. -/
theorem shifted_product_not_induced
    (m : MonoidalCategory (BraidedTruncation (gridDelooping (Ln ℤ))))
    (b : @BraidedCategory (BraidedTruncation (gridDelooping (Ln ℤ))) _ m)
    (hm : ∀ p q, ((gridValue (Ln ℤ)).obj (m.tensorObj p q)).as =
      ((gridValue (Ln ℤ)).obj p).as + ((gridValue (Ln ℤ)).obj q).as + 1) :
    IsEmpty (@BraidedTruncationComparisons _ m b) := by
  refine ⟨fun C => ?_⟩
  have h := (integerLines_values m b C (𝟙_ _) (𝟙_ _)).1
  rw [hm] at h
  omega

/-- There are braided monoidal structures with the moved product. -/
theorem exists_shifted_product :
    ∃ (m : MonoidalCategory (BraidedTruncation (gridDelooping (Ln ℤ))))
      (_ : @BraidedCategory (BraidedTruncation (gridDelooping (Ln ℤ))) _ m),
      ∀ p q, ((gridValue (Ln ℤ)).obj (m.tensorObj p q)).as =
        ((gridValue (Ln ℤ)).obj p).as + ((gridValue (Ln ℤ)).obj q).as + 1 := by
  let shift : ℤ → (Ln ℤ ⥤ Ln ℤ) := fun k =>
    { obj := fun X => ⟨X.as + k⟩
      map := fun f => CategoryTheory.RibbonBalancedSanity.mk (v f)
        fun h => v_eq_zero f fun e => h (congrArg (· + k) e)
      map_id := fun _ => hom_ext rfl
      map_comp := fun _ _ => hom_ext rfl }
  let s : Ln ℤ ≌ Ln ℤ := CategoryTheory.Equivalence.mk (shift (-1)) (shift 1)
    (NatIso.ofComponents (fun X => isoOfEq (by simp [shift]))
      fun f => hom_ext (by simp [shift, isoOfEq]))
    (NatIso.ofComponents (fun X => isoOfEq (by simp [shift]))
      fun f => hom_ext (by simp [shift, isoOfEq]))
  let e : Ln ℤ ≌ BraidedTruncation (gridDelooping (Ln ℤ)) :=
    s.trans (gridValue (Ln ℤ)).asEquivalence.symm
  let m : MonoidalCategory (BraidedTruncation (gridDelooping (Ln ℤ))) :=
    (inferInstance : MonoidalCategory (Monoidal.Transported e))
  refine ⟨m, (inferInstance : BraidedCategory (Monoidal.Transported e)), fun p q => ?_⟩
  have h := as_eq_of_iso ((gridValue (Ln ℤ)).asEquivalence.counitIso.app
    (s.functor.obj (e.inverse.obj p ⊗ e.inverse.obj q)))
  refine h.trans ?_
  change ((gridValue (Ln ℤ)).obj p).as + 1 + (((gridValue (Ln ℤ)).obj q).as + 1) + -1 = _
  ring

/-- The product of adjacent cells in the first direction, for a monoidal reading. -/
def gridLift (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
    [MonoidalCategory (BraidedTruncation (gridDelooping E))] [(gridValue E).Monoidal] :
    EdgeProduct (firstDirection (gridDelooping E) ⦋1⦌) :=
  (gridTensorAlong E).lift

/-- The product of adjacent cells in the second direction, for a monoidal reading. -/
def gridStackLift (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
    [m : MonoidalCategory (BraidedTruncation (gridDelooping E))] [hG : (gridValue E).Monoidal] :
    @EdgeProduct (secondDirection (gridDelooping E) ⦋1⦌) m :=
  @ProductAlong.lift E _ _ (secondDirection (gridDelooping E) ⦋1⦌) (gridValue E)
    (gridStackAlong E) m hG (inferInstanceAs (gridValue E).Full)
    (inferInstanceAs (gridValue E).Faithful)

/-- With the braiding of `E` the two products of adjacent cells have the interchange. -/
theorem isInterchange_gridLift (E : Type) [SmallCategory E] [MonoidalCategory E]
    [BraidedCategory E] [MonoidalCategory (BraidedTruncation (gridDelooping E))]
    [BraidedCategory (BraidedTruncation (gridDelooping E))] [(gridValue E).Braided] :
    IsInterchange (gridDelooping E) (gridLift E) (gridStackLift E) := fun t => by
  let : MonoidalCategory (hoCat ((secondDirection (gridDelooping E) ⦋1⦌) _⦋1⦌)) :=
    (inferInstance : MonoidalCategory (BraidedTruncation (gridDelooping E)))
  let G' : hoCat ((secondDirection (gridDelooping E) ⦋1⦌) _⦋1⦌) ⥤ E := gridValue E
  let : G'.Monoidal := (inferInstance : (gridValue E).Monoidal)
  have : G'.Full := (inferInstance : (gridValue E).Full)
  have : G'.Faithful := (inferInstance : (gridValue E).Faithful)
  let υ : ProductAlong G' := gridStackAlong E
  let τ := gridTensorAlong E
  exact interchange_of_map (gridValue E) (τ.map_lift_at _ _ _ _) (τ.map_lift_at _ _ _ _)
    (υ.map_lift_at _ _ _ _) (υ.map_lift_at _ _ _ _) (υ.map_lift_at _ _ _ _)
    (τ.map_lift_at _ _ _ _) ((gridAlong E).interchange_eq t)

/-- With the reversed braiding, for lines graded by the integers, they have none. -/
theorem not_isInterchange_gridLift_reverse
    (m : MonoidalCategory (BraidedTruncation (gridDelooping (Ln ℤ))))
    (b b' : @BraidedCategory (BraidedTruncation (gridDelooping (Ln ℤ))) _ m)
    (hG : @Functor.Braided _ _ m b _ _ _ _ (gridValue (Ln ℤ)))
    (hb' : ∀ p q, (b'.braiding p q).hom = (b.braiding q p).inv) :
    ¬ @IsInterchange (gridDelooping (Ln ℤ)) m b' (gridLift (Ln ℤ)) (gridStackLift (Ln ℤ)) := by
  intro h'
  let Y := gridDelooping (Ln ℤ)
  let G := gridValue (Ln ℤ)
  have h := @isInterchange_gridLift (Ln ℤ) _ _ _ m b hG
  let edge : hoCat ((firstDirection Y ⦋2⦌).obj (op ⦋2⦌)) → Fin 3 → Fin 3 → BraidedTruncation Y :=
    fun t i j => (hoCat.map ((firstDirection Y ⦋1⦌).δ i)).obj
      ((hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ j).op)).obj t)
  -- at every square the two exchanges agree
  have hμ : ∀ t, @tensorμ _ _ m b (edge t 2 2) (edge t 0 2) (edge t 2 0) (edge t 0 0) =
      @tensorμ _ _ m b' (edge t 2 2) (edge t 0 2) (edge t 2 0) (edge t 0 0) := fun t => by
    have cancel : ∀ {w a b c d e : BraidedTruncation Y} (α α' : w ⟶ a ⊗ b) (i : a ≅ c) (j : b ≅ d)
        (k : c ⊗ d ≅ e), α ≫ (i.hom ⊗ₘ j.hom) ≫ k.hom = α' ≫ (i.hom ⊗ₘ j.hom) ≫ k.hom → α = α' :=
      fun α α' i j k e => (Iso.cancel_iso_hom_right α α' ((i ⊗ᵢ j) ≪≫ k)).1 e
    exact cancel _ _ _ _ _ ((h t).symm.trans (h' t))
  -- a square with the degrees `0, 1, 1, 0`
  obtain ⟨t, t₀₂, t₂₀⟩ : ∃ t, (G.obj (edge t 0 2)).as = 1 ∧ (G.obj (edge t 2 0)).as = 1 := by
    have hY : IsNFoldSegal Y := (isKMonoidal_gridDelooping (Ln ℤ)).1.1
    have hc : IsJConnected 1 Y := (isKMonoidal_gridDelooping (Ln ℤ)).2 1 rfl
    let P := (hoCat.map ((secondDirection Y ⦋1⦌).δ (2 : Fin 3))).prod'
      (hoCat.map ((secondDirection Y ⦋1⦌).δ (0 : Fin 3)))
    let Q := (hoCat.map ((firstDirection Y ⦋2⦌).δ (2 : Fin 3))).prod'
      (hoCat.map ((firstDirection Y ⦋2⦌).δ (0 : Fin 3)))
    have : P.IsEquivalence := (isSegalObject_secondDirection hY hc).isEquivalence_split_of_eq
      (m := 1) (n := 1) rfl (f := SimplexCategory.δ (2 : Fin 3))
      (g := SimplexCategory.δ (0 : Fin 3)) (by decide) (by decide)
    have : Q.IsEquivalence := (isSegalObject_firstDirection hY hc ⦋2⦌).isEquivalence_split_of_eq
      (m := 1) (n := 1) rfl (f := SimplexCategory.δ (2 : Fin 3))
      (g := SimplexCategory.δ (0 : Fin 3)) (by decide) (by decide)
    let o : BraidedTruncation Y := G.objPreimage ⟨0⟩
    let p : BraidedTruncation Y := G.objPreimage ⟨1⟩
    have hp : (G.obj p).as = 1 := as_eq_of_iso (G.objObjPreimageIso ⟨1⟩)
    let u := P.objPreimage (o, p)
    let w := P.objPreimage (p, o)
    let t := Q.objPreimage (u, w)
    let iu := (CategoryTheory.Prod.fst _ _).mapIso (Q.objObjPreimageIso (u, w))
    let iw := (CategoryTheory.Prod.snd _ _).mapIso (Q.objObjPreimageIso (u, w))
    exact ⟨t,
      (as_eq_of_iso (G.mapIso (eqToIso (hoCatObj_map_comm Y _ _ t).symm ≪≫
        (hoCat.map ((secondDirection Y ⦋1⦌).δ 2)).mapIso iw ≪≫
          (CategoryTheory.Prod.fst _ _).mapIso (P.objObjPreimageIso (p, o))))).trans hp,
      (as_eq_of_iso (G.mapIso (eqToIso (hoCatObj_map_comm Y _ _ t).symm ≪≫
        (hoCat.map ((secondDirection Y ⦋1⦌).δ 0)).mapIso iu ≪≫
          (CategoryTheory.Prod.snd _ _).mapIso (P.objObjPreimageIso (o, p))))).trans hp⟩
  -- the braidings of the two middle lines differ there
  let q := edge t 0 2
  let r := edge t 2 0
  have hs : braidingScalar (G := G) b q r = braidingScalar (G := G) b' q r := by
    have e := scalar_tensorμ (G := G) b (edge t 2 2) q r (edge t 0 0)
    have e' := scalar_tensorμ (G := G) b' (edge t 2 2) q r (edge t 0 0)
    rw [hμ t, e'] at e
    exact (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (scalar_ne_zero _) (scalar_ne_zero _))
      (scalar_ne_zero _)) e).symm
  rw [braidingScalar_eq_of_degree b (rfl : (G.obj q).as = _) (t₂₀.trans t₀₂.symm),
    braidingScalar_eq_of_degree b' (rfl : (G.obj q).as = _) (t₂₀.trans t₀₂.symm),
    braidingScalar_self, braidingScalar_self, hb'] at hs
  have hv : v (G.map (b.braiding q q).hom) = 2 := by
    refine mul_left_cancel₀ (scalar_ne_zero (Functor.LaxMonoidal.μ G q q)) ?_
    refine (congrArg v (@Functor.LaxBraided.braided _ _ m b _ _ _ _ G
      (@Functor.Braided.toLaxBraided _ _ m b _ _ _ _ G hG) q q)).trans ?_
    rw [v_comp, v_braidingZ, t₀₂, mul_comm]
    norm_num
  have hi : v (G.map (b.braiding q q).inv) * v (G.map (b.braiding q q).hom) = 1 :=
    congrArg v ((G.map_comp _ _).symm.trans ((congrArg G.map (b.braiding q q).inv_hom_id).trans
      (G.map_id _)))
  rw [← hs, hv] at hi
  norm_num at hi

end Grid

/-- The associator and the left unit law leave no choice for the right one. -/
theorem rightUnitor_eq {Y : NUpleSimplicialSpace.{0} (2 + 1)}
    [MonoidalCategory (BraidedTruncation Y)] [BraidedCategory (BraidedTruncation Y)]
    (C : BraidedTruncationComparisons Y) (ε : EdgeUnit (firstDirection Y ⦋1⦌))
    (hε : C.tensorIso.IsLeftUnitor ε) : C.tensorIso.IsRightUnitor ε :=
  EdgeProduct.isRightUnitor_of_associator C.tensorIso ε C.associator_eq hε

/-- Whatever left units the two directions have, the interchange makes them one. -/
theorem unitIso_eq_stackUnitIso {Y : NUpleSimplicialSpace.{0} (2 + 1)}
    [m : MonoidalCategory (BraidedTruncation Y)] [BraidedCategory (BraidedTruncation Y)]
    (C : BraidedTruncationComparisons Y) (ε : EdgeUnit (firstDirection Y ⦋1⦌))
    (hε : C.tensorIso.IsLeftUnitor ε) (v : hoCat ((firstDirection Y ⦋0⦌).obj (op ⦋0⦌))) :
    ε.hom.app ((hoCat.map ((secondDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v) =
      C.stackUnitIso.hom.app ((hoCat.map ((firstDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v) ≫
        eqToHom (hoCatObj_map_comm Y _ _ v) :=
  EdgeUnit.app_eq_of_interchange _ _ _ _ hε C.stackLeftUnitor_eq C.interchange_eq v

/-- On a twice delooped category the associator is the comparison in the second direction as soon
as it is that in the first direction, the unit laws hold and the two directions have the
interchange. -/
theorem stackAssociator_eq {Y : NUpleSimplicialSpace.{0} (2 + 1)} (hY : IsNFoldSegal Y)
    (hc : IsJConnected 1 Y) [m : MonoidalCategory (BraidedTruncation Y)]
    [BraidedCategory (BraidedTruncation Y)] {τ : EdgeProduct (firstDirection Y ⦋1⦌)}
    {ε : EdgeUnit (firstDirection Y ⦋1⦌)} {υ : @EdgeProduct (secondDirection Y ⦋1⦌) m}
    {η : @EdgeUnit (secondDirection Y ⦋1⦌) m} (hτ : τ.IsAssociator) (hε : τ.IsLeftUnitor ε)
    (hl : @EdgeProduct.IsLeftUnitor (secondDirection Y ⦋1⦌) m υ η)
    (hr : @EdgeProduct.IsRightUnitor (secondDirection Y ⦋1⦌) m υ η) (hi : IsInterchange Y τ υ) :
    @EdgeProduct.IsAssociator (secondDirection Y ⦋1⦌) m υ :=
  Supplements.isAssociator_of_isInterchange hY hc hτ hε hl hr hi

/-- A component of a comparison along the first direction has the sign of the comparison. -/
theorem sgn_at_first (τ : EdgeProduct (firstDirection lineSquares ⦋1⦌))
    (t : hoCat ((firstDirection lineSquares ⦋1⦌).obj (op ⦋2⦌)))
    {a b c : BraidedTruncation lineSquares}
    (ha : a = (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ 2)).obj t)
    (hb : b = (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ 0)).obj t)
    (hc : (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ 1)).obj t = c) :
    sgn (τ.at t ha hb hc).hom = sgn (τ.hom.app t) :=
  sgn_sandwich ha hb (τ.app t) hc

/-- A component of a comparison along the second direction has the sign of the comparison. -/
theorem sgn_at_second (υ : @EdgeProduct (secondDirection lineSquares ⦋1⦌) truncationMonoidal)
    (t : hoCat ((secondDirection lineSquares ⦋1⦌).obj (op ⦋2⦌)))
    {a b c : BraidedTruncation lineSquares}
    (ha : a = (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ 2)).obj t)
    (hb : b = (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ 0)).obj t)
    (hc : (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ 1)).obj t = c) :
    sgn (@EdgeProduct.at (secondDirection lineSquares ⦋1⦌) truncationMonoidal υ t a b c
      ha hb hc).hom = sgn (υ.hom.app t) :=
  sgn_sandwich ha hb (υ.app t) hc

/-- A component of the comparison of sums along the first direction has sign `0`. -/
theorem sgn_tensorIso_at (t : hoCat ((firstDirection lineSquares ⦋1⦌).obj (op ⦋2⦌)))
    {a b c : BraidedTruncation lineSquares}
    (ha : a = (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ 2)).obj t)
    (hb : b = (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ 0)).obj t)
    (hc : (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ 1)).obj t = c) :
    sgn (EdgeProduct.at sumIso t ha hb hc).hom = 0 :=
  (sgn_at_first sumIso t ha hb hc).trans (sgn_iso_app.1 t)

/-- A component of the comparison of sums along the second direction has sign `0`. -/
theorem sgn_stackIso_at (t : hoCat ((secondDirection lineSquares ⦋1⦌).obj (op ⦋2⦌)))
    {a b c : BraidedTruncation lineSquares}
    (ha : a = (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ 2)).obj t)
    (hb : b = (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ 0)).obj t)
    (hc : (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ 1)).obj t = c) :
    sgn (@EdgeProduct.at (secondDirection lineSquares ⦋1⦌) truncationMonoidal stackSumIso t a b c
      ha hb hc).hom = 0 :=
  (sgn_at_second stackSumIso t ha hb hc).trans (sgn_iso_app.2.1 t)

/-- **Example**: the structure of the commutative monoid of lines is induced by its double
delooping. -/
theorem nonempty_comparisons : Nonempty
    (@BraidedTruncationComparisons lineSquares truncationMonoidal
      (truncationBraided lineSymmetric)) := by
  let _ := truncationBraided lineSymmetric
  refine ⟨{ tensorIso := sumIso, unitIso := emptySumIso, stackIso := stackSumIso
            stackUnitIso := stackEmptySumIso
            associator_eq := fun t => hom_ext_sgn ((sgn_comp_eq_zero (sgn_constraints _ _ _).1
              (sgn_comp_eq_zero ((sgn_whiskerLeft _ _).trans (sgn_tensorIso_at _ _ _ _))
                (sgn_tensorIso_at _ _ _ _))).trans
              (sgn_comp_eq_zero ((sgn_whiskerRight _ _).trans (sgn_tensorIso_at _ _ _ _))
                (sgn_tensorIso_at _ _ _ _)).symm)
            leftUnitor_eq := fun w => hom_ext_sgn ((sgn_constraints w w w).2.2.1.trans
              (sgn_comp_eq_zero (sgn_tensorHom_eq_zero (sgn_iso_app.2.2.1 _) (sgn_id w))
                (sgn_tensorIso_at _ _ _ _)).symm)
            rightUnitor_eq := fun w => hom_ext_sgn ((sgn_constraints w w w).2.2.2.trans
              (sgn_comp_eq_zero (sgn_tensorHom_eq_zero (sgn_id w) (sgn_iso_app.2.2.1 _))
                (sgn_tensorIso_at _ _ _ _)).symm)
            stackAssociator_eq := fun t => hom_ext_sgn ((sgn_comp_eq_zero (sgn_constraints _ _ _).1
              (sgn_comp_eq_zero ((sgn_whiskerLeft _ _).trans (sgn_stackIso_at _ _ _ _))
                (sgn_stackIso_at _ _ _ _))).trans
              (sgn_comp_eq_zero ((sgn_whiskerRight _ _).trans (sgn_stackIso_at _ _ _ _))
                (sgn_stackIso_at _ _ _ _)).symm)
            unit_eq := fun v => hom_ext_sgn ((sgn_iso_app.2.2.1 _).trans
              (sgn_comp_eq_zero (sgn_iso_app.2.2.2 _) (sgn_eqToHom _)).symm)
            stackLeftUnitor_eq := fun w => hom_ext_sgn ((sgn_constraints w w w).2.2.1.trans
              (sgn_comp_eq_zero (sgn_tensorHom_eq_zero (sgn_iso_app.2.2.2 _) (sgn_id w))
                (sgn_stackIso_at _ _ _ _)).symm)
            stackRightUnitor_eq := fun w => hom_ext_sgn ((sgn_constraints w w w).2.2.2.trans
              (sgn_comp_eq_zero (sgn_tensorHom_eq_zero (sgn_id w) (sgn_iso_app.2.2.2 _))
                (sgn_stackIso_at _ _ _ _)).symm)
            interchange_eq := fun t => hom_ext_sgn ((sgn_comp_eq_zero (sgn_tensorHom_eq_zero
              (sgn_tensorIso_at _ _ _ _) (sgn_tensorIso_at _ _ _ _))
              (sgn_stackIso_at _ _ _ _)).trans (sgn_comp_eq_zero ?_ (sgn_comp_eq_zero
                (sgn_tensorHom_eq_zero (sgn_stackIso_at _ _ _ _) (sgn_stackIso_at _ _ _ _))
                (sgn_tensorIso_at _ _ _ _))).symm) }⟩
  rw [tensorμ]
  simp only [sgn_comp, sgn_whiskerLeft, sgn_whiskerRight, sgn_lineBraiding,
    (sgn_constraints _ _ _).1, (sgn_constraints _ _ _).2.1, add_zero]

/-- A line is the line of its degree. -/
theorem ofTuple_lineDeg (x : BraidedTruncation lineSquares) :
    ofTuple ⦋1⦌ ⦋1⦌ (fun _ => lineDeg (truncationToLines.obj x)) = x := by
  refine eq_of_toLines ((to_ofLines _).trans ?_)
  refine congrArg (hoCat.mk (X := lineGamma.obj (1 : ℕ))) (funext fun i => ?_)
  fin_cases i
  exact Prod.ext rfl ((signCocycles.eq_zero _).trans (signCocycles.eq_zero _).symm)

/-- The exchange of the middle factors has the sign of the braiding of the middle lines, which
depends on their degrees only. -/
theorem sgn_tensorμ_eq [BraidedCategory (BraidedTruncation lineSquares)]
    (p q r s : BraidedTruncation lineSquares) :
    sgn (tensorμ p q r s) = sgn (β_ (ofTuple ⦋1⦌ ⦋1⦌ fun _ => lineDeg (truncationToLines.obj q))
      (ofTuple ⦋1⦌ ⦋1⦌ fun _ => lineDeg (truncationToLines.obj r))).hom := by
  rw [ofTuple_lineDeg q, ofTuple_lineDeg r]
  simp only [tensorμ, sgn_comp, sgn_whiskerLeft, sgn_whiskerRight,
    (sgn_constraints _ _ _).1, (sgn_constraints _ _ _).2.1, zero_add, add_zero]

/-- The braiding is determined: a braiding of the lines that is induced has sign `0` on every
pair of lines, so it is the symmetry of sign `0`. -/
theorem sgn_braiding_eq_zero [BraidedCategory (BraidedTruncation lineSquares)]
    (C : BraidedTruncationComparisons lineSquares) (p q : BraidedTruncation lineSquares) :
    sgn (β_ p q).hom = 0 := by
  let obj : ZMod 2 → BraidedTruncation lineSquares := fun d => ofTuple ⦋1⦌ ⦋1⦌ fun _ => d
  let β : ZMod 2 → ZMod 2 → ZMod 2 := fun d e => sgn (β_ (obj d) (obj e)).hom
  let F : (Fin 3 → ZMod 2) → ZMod 2 := fun P => sgn (C.tensorIso.hom.app (ofTuple ⦋2⦌ ⦋1⦌ P))
  let G : (Fin 2 → ZMod 2) → ZMod 2 := fun P => sgn (C.stackIso.hom.app (ofTuple ⦋1⦌ ⦋2⦌ P))
  have key : ∀ T : Fin 6 → ZMod 2,
      F ![T 0, T 2, T 4] + F ![T 1, T 3, T 5] + G ![T 0 + T 2, T 1 + T 3] =
        β (T 2) (T 1) + (G ![T 0, T 1] + G ![T 2, T 3] +
          F ![T 0 + T 1, T 2 + T 3, T 4 + T 5]) := by
    intro T
    have h := congrArg sgn (C.interchange_eq (ofTuple ⦋2⦌ ⦋2⦌ T))
    let t := ofTuple ⦋2⦌ ⦋2⦌ T
    have hF : ∀ (i : Fin 3) (P : Fin 3 → ZMod 2),
        gammaPush (squareHom (𝟙 ⦋2⦌) (SimplexCategory.δ (n := 1) i)).hom.toFun T = P →
        sgn (C.tensorIso.hom.app ((hoCat.map ((secondDirection lineSquares ⦋2⦌).map
          (SimplexCategory.δ i).op)).obj t)) = F P := fun i P e =>
      congrArg (fun u => sgn (C.tensorIso.hom.app u))
        ((map_second_ofTuple (SimplexCategory.δ (n := 1) i) ⦋2⦌ T).trans (congrArg (ofTuple _ _) e))
    have hG : ∀ (i : Fin 3) (P : Fin 2 → ZMod 2),
        gammaPush (squareHom (SimplexCategory.δ (n := 1) i) (𝟙 ⦋2⦌)).hom.toFun T = P →
        sgn (C.stackIso.hom.app ((hoCat.map ((firstDirection lineSquares ⦋2⦌).map
          (SimplexCategory.δ i).op)).obj t)) = G P := fun i P e =>
      congrArg (fun u => sgn (C.stackIso.hom.app u))
        ((map_first_ofTuple (SimplexCategory.δ (n := 1) i) ⦋2⦌ T).trans (congrArg (ofTuple _ _) e))
    have hd : ∀ (i j : Fin 3),
        lineDeg (truncationToLines.obj ((hoCat.map ((firstDirection lineSquares ⦋1⦌).δ i)).obj
          ((hoCat.map ((secondDirection lineSquares ⦋2⦌).map (SimplexCategory.δ j).op)).obj t))) =
          gammaPush (squareHom (SimplexCategory.δ (n := 1) i) (𝟙 ⦋1⦌)).hom.toFun
            (gammaPush (squareHom (𝟙 ⦋2⦌) (SimplexCategory.δ (n := 1) j)).hom.toFun T)
              ⟨0, by decide⟩ :=
      fun i j =>
        congrArg (fun u => lineDeg (truncationToLines.obj u))
          ((congrArg (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ i)).obj
            (map_second_ofTuple (SimplexCategory.δ (n := 1) j) ⦋2⦌ T)).trans
              (map_first_ofTuple (SimplexCategory.δ (n := 1) i) ⦋1⦌ _)) |>.trans
          (congrArg lineDeg (to_ofLines _))
    refine (((sgn_comp _ _).trans (congrArg₂ (· + ·) ((sgn_tensorHom _ _).trans (congrArg₂ (· + ·)
      ((sgn_at_first _ _ _ _ _).trans (hF 2 _ ?_)) ((sgn_at_first _ _ _ _ _).trans (hF 0 _ ?_))))
      ((sgn_at_second _ _ _ _ _).trans (hG 1 _ ?_)))).symm.trans h).trans
      ((sgn_comp _ _).trans (congrArg₂ (· + ·) ((sgn_tensorμ_eq _ _ _ _).trans
        (congrArg₂ β ((hd 0 2).trans ?_) ((hd 2 0).trans ?_)))
        ((sgn_comp _ _).trans (congrArg₂ (· + ·) ((sgn_tensorHom _ _).trans (congrArg₂ (· + ·)
          ((sgn_at_second _ _ _ _ _).trans (hG 2 _ ?_))
          ((sgn_at_second _ _ _ _ _).trans (hG 0 _ ?_))))
          ((sgn_at_first _ _ _ _ _).trans (hF 1 _ ?_))))))
    · exact (gammaPush_faces T).1
    · exact (gammaPush_faces T).2.1
    · exact (gammaPush_faces T).2.2.1
    · exact (gammaPush_faces T).2.2.2.1
    · exact (gammaPush_faces T).2.2.2.2.1
    · exact (gammaPush_faces T).2.2.2.2.2.1
    · exact (gammaPush_faces T).2.2.2.2.2.2.1
    · exact (gammaPush_faces T).2.2.2.2.2.2.2
  have hunit : ∀ x : BraidedTruncation lineSquares,
      sgn (β_ (𝟙_ _) x).hom = 0 ∧ sgn (β_ x (𝟙_ _)).hom = 0 := fun x => by
    have hl : sgn (λ_ x).hom = 0 := (sgn_constraints x x x).2.2.1
    have hr : sgn (ρ_ x).hom = 0 := (sgn_constraints x x x).2.2.2
    have hz : ∀ a b c : ZMod 2, a + b = c → b = 0 → c = 0 → a = 0 := by decide
    exact ⟨hz _ _ _ ((sgn_comp (β_ (𝟙_ _) x).hom (ρ_ x).hom).symm.trans
        (congrArg sgn (braiding_rightUnitor x))) hr hl,
      hz _ _ _ ((sgn_comp (β_ x (𝟙_ _)).hom (λ_ x).hom).symm.trans
        (congrArg sgn (braiding_leftUnitor x))) hl hr⟩
  have h00 : obj 0 = 𝟙_ _ := rfl
  have h₁ := key ![0, 1, 1, 0, 0, 0]
  have h₂ := key ![1, 0, 0, 1, 0, 0]
  simp at h₁ h₂
  have hβ₀ : ∀ e, β 0 e = 0 := fun e =>
    (congrArg (fun u => sgn (β_ u (obj e)).hom) h00).trans (hunit _).1
  have hβ₀' : ∀ d, β d 0 = 0 := fun d =>
    (congrArg (fun u => sgn (β_ (obj d) u).hom) h00).trans (hunit _).2
  rw [hβ₀ 0, zero_add] at h₂
  rw [add_comm (F ![0, 1, 0]), add_comm (G ![0, 1]), h₂] at h₁
  have hcases : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
  have hβ : ∀ d e, β d e = 0 := by
    intro d e
    rcases hcases d with rfl | rfl
    · exact hβ₀ e
    · rcases hcases e with rfl | rfl
      · exact hβ₀' 1
      · exact right_eq_add.1 h₁
  obtain ⟨d, rfl⟩ : ∃ d, obj d = p := ⟨lineDeg (truncationToLines.obj p), ofTuple_lineDeg p⟩
  obtain ⟨e, rfl⟩ : ∃ e, obj e = q := ⟨lineDeg (truncationToLines.obj q), ofTuple_lineDeg q⟩
  exact hβ d e

/-- **Non-example**: the symmetry of the Koszul rule is not induced, as on the same monoidal
category the exchange of the two directions forces the odd line to commute with itself with
sign `0`. -/
theorem isEmpty_comparisons_super : IsEmpty
    (@BraidedTruncationComparisons lineSquares truncationMonoidal
      (truncationBraided lineSuperSymmetric)) := by
  let _ := truncationBraided lineSuperSymmetric
  refine ⟨fun C => one_ne_zero (α := ZMod 2) ?_⟩
  have h := sgn_braiding_eq_zero C (ofTuple ⦋1⦌ ⦋1⦌ fun _ => 1) (ofTuple ⦋1⦌ ⦋1⦌ fun _ => 1)
  exact (sgn_lineSuperBraiding _ _).symm.trans h

/-- Pushing forward degrees that are all `0` gives degrees that are all `0`. -/
theorem gammaPush_of_zero {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (T : Fin m → ZMod 2)
    (hT : ∀ i, T i = 0) (P : Fin k → ZMod 2) (hP : ∀ j, P j = 0) : gammaPush f T = P := by
  funext j
  simp [gammaPush, hT, hP]

/-- The exchange of the middle factors of the symmetry of sign `0` has sign `0`. -/
theorem sgn_tensorμ_lineSymmetric (p q r s : BraidedTruncation lineSquares) :
    sgn (@tensorμ _ _ truncationMonoidal (truncationBraided lineSymmetric) p q r s) = 0 := by
  let _ := truncationBraided lineSymmetric
  simp only [tensorμ, sgn_comp, sgn_whiskerLeft, sgn_whiskerRight, sgn_lineBraiding,
    (sgn_constraints _ _ _).1, (sgn_constraints _ _ _).2.1, add_zero]

/-- The two comparisons of the unit have one sign on the empty squares. -/
theorem sgn_unitIso_eq_sgn_stackUnitIso
    (C : @BraidedTruncationComparisons lineSquares truncationMonoidal
      (truncationBraided lineSymmetric)) :
    sgn ((@BraidedTruncationComparisons.unitIso _ _ (truncationBraided lineSymmetric) C).hom.app
        (ofTuple ⦋0⦌ ⦋1⦌ ![])) =
      sgn ((@BraidedTruncationComparisons.stackUnitIso _ _ (truncationBraided lineSymmetric)
        C).hom.app
        (ofTuple ⦋1⦌ ⦋0⦌ ![])) := by
  let _ := truncationBraided lineSymmetric
  have h := congrArg sgn (C.unit_eq (ofTuple ⦋0⦌ ⦋0⦌ ![]))
  rw [show (hoCat.map ((secondDirection lineSquares ⦋0⦌).σ (0 : Fin 1))).obj
      (ofTuple ⦋0⦌ ⦋0⦌ ![]) = ofTuple ⦋0⦌ ⦋1⦌ ![] from
    (map_second_ofTuple (SimplexCategory.σ (0 : Fin 1)) ⦋0⦌ ![]).trans
      (congrArg (ofTuple _ _) (funext fun i => i.elim0))] at h
  have e : (hoCat.map ((firstDirection lineSquares ⦋0⦌).σ (0 : Fin 1))).obj
      (ofTuple ⦋0⦌ ⦋0⦌ ![]) = ofTuple ⦋1⦌ ⦋0⦌ ![] :=
    (map_first_ofTuple (SimplexCategory.σ (0 : Fin 1)) ⦋0⦌ ![]).trans
      (congrArg (ofTuple _ _) (funext fun i => i.elim0))
  exact h.trans ((sgn_comp _ _).trans ((congrArg₂ (· + ·)
    (congrArg (fun z => sgn (C.stackUnitIso.hom.app z)) e) (sgn_eqToHom _)).trans (add_zero _)))

/-- The sum twisted by the degree at the triple of vertices is no comparison of the tensor
product: over the odd point at the last triple of `⦋3⦌` exactly one of the four faces is odd, and
the associator of lines has sign `0`. -/
theorem tensorIso_ne_twistedSumIso
    (C : @BraidedTruncationComparisons lineSquares truncationMonoidal
      (truncationBraided lineSymmetric)) :
    @BraidedTruncationComparisons.tensorIso _ _ (truncationBraided lineSymmetric) C ≠
      twistedSumIso := by
  let _ := truncationBraided lineSymmetric
  intro hC
  let T : Fin 7 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1]
  let t := ofTuple ⦋3⦌ ⦋1⦌ T
  have h := congrArg sgn (C.associator_eq t)
  have hu : ∀ i : Fin 4,
      sgn (C.tensorIso.hom.app ((hoCat.map ((firstDirection lineSquares ⦋1⦌).δ i)).obj t)) =
        if i = 0 then 1 else 0 := by
    intro i
    rw [hC, sgn_twistedSumIso_app]
    refine (congrArg tripleDeg (map_first_ofTuple (SimplexCategory.δ (n := 2) i) ⦋1⦌ T)).trans
      ((tripleDeg_ofTuple _).trans ?_)
    revert i
    decide
  have e := ((sgn_comp _ _).trans (congrArg₂ (· + ·) (sgn_constraints _ _ _).1
    ((sgn_comp _ _).trans (congrArg₂ (· + ·)
      ((sgn_whiskerLeft _ _).trans ((sgn_at_first _ _ _ _ _).trans (hu 0)))
      ((sgn_at_first _ _ _ _ _).trans (hu 2)))))).symm.trans (h.trans
    ((sgn_comp _ _).trans (congrArg₂ (· + ·)
      ((sgn_whiskerRight _ _).trans ((sgn_at_first _ _ _ _ _).trans (hu 3)))
      ((sgn_at_first _ _ _ _ _).trans (hu 1)))))
  exact absurd e (by decide)

/-- The sign of a composite, from those of its parts. -/
theorem sgn_comp_of {p q r : BraidedTruncation lineSquares} {f : p ⟶ q} {g : q ⟶ r} {a b : ZMod 2}
    (hf : sgn f = a) (hg : sgn g = b) : sgn (f ≫ g) = a + b := by
  rw [sgn_comp, hf, hg]

/-- The sign of a tensor product with a morphism of sign `0`. -/
theorem sgn_tensorHom_of {p p' q q' : BraidedTruncation lineSquares} {f : p ⟶ p'} {g : q ⟶ q'}
    {a : ZMod 2} (hf : sgn f = a) (hg : sgn g = 0) : sgn (f ⊗ₘ g) = a := by
  rw [sgn_tensorHom, hf, hg, add_zero]

/-- The left unit law of the second direction, for signs. -/
theorem sgn_add_sgn_of_isLeftUnitor
    {υ : @EdgeProduct (secondDirection lineSquares ⦋1⦌) truncationMonoidal}
    {η : @EdgeUnit (secondDirection lineSquares ⦋1⦌) truncationMonoidal}
    (h : @EdgeProduct.IsLeftUnitor (secondDirection lineSquares ⦋1⦌) truncationMonoidal υ η)
    (w : BraidedTruncation lineSquares) :
    sgn (η.hom.app ((hoCat.map ((secondDirection lineSquares ⦋1⦌).δ (1 : Fin 2))).obj w)) +
      sgn (υ.hom.app ((hoCat.map ((secondDirection lineSquares ⦋1⦌).σ (0 : Fin 2))).obj w)) = 0 :=
  ((congrArg sgn (h w)).trans (sgn_comp_of (sgn_tensorHom_of rfl (sgn_id w))
    (sgn_at_second υ _ _ _ _))).symm.trans (sgn_constraints w w w).2.2.1

/-- The sum of the second direction twisted by the degree of the second line has the interchange
with the sum of the first direction, but it is no comparison: with it the second direction would
have no unit. -/
theorem stackIso_ne_twistedStackSumIso
    (C : @BraidedTruncationComparisons lineSquares truncationMonoidal
      (truncationBraided lineSymmetric)) :
    @BraidedTruncationComparisons.stackIso _ _ (truncationBraided lineSymmetric) C ≠
      twistedStackSumIso := by
  let _ := truncationBraided lineSymmetric
  intro hC
  have hl := C.stackLeftUnitor_eq
  rw [hC] at hl
  have key : ∀ d : ZMod 2, sgn (C.stackUnitIso.hom.app (ofTuple ⦋1⦌ ⦋0⦌ ![])) + d = 0 := by
    intro d
    let w : BraidedTruncation lineSquares := ofTuple ⦋1⦌ ⦋1⦌ fun _ => d
    have hw : (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ (1 : Fin 2))).obj w =
        ofTuple ⦋1⦌ ⦋0⦌ ![] :=
      (map_second_ofTuple (SimplexCategory.δ (n := 0) 1) ⦋1⦌ _).trans
        (congrArg (ofTuple _ _) (funext fun i => i.elim0))
    have hd : upperDeg ((hoCat.map ((secondDirection lineSquares ⦋1⦌).σ (0 : Fin 2))).obj w) = d :=
      (congrArg (fun u => lineDeg (truncationToLines.obj u))
        (hoCatObj_map_id (X := secondDirection lineSquares ⦋1⦌) (by decide) w)).trans
          (congrArg lineDeg (to_ofLines _))
    exact (congrArg₂ (· + ·) (congrArg (fun z => sgn (C.stackUnitIso.hom.app z)) hw).symm
      ((sgn_twistedStackSumIso_app _).trans hd).symm).trans (sgn_add_sgn_of_isLeftUnitor hl w)
  exact absurd ((key 0).trans (key 1).symm) (by simp)

end HigherFusion.BraidedTruncationComparisons.Sanity

end
