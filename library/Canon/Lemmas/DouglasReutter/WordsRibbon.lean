import Canon.Lemmas.DouglasReutter.DeloopingTwist
import Canon.Lemmas.DouglasReutter.WordsDelooping

/-!
# The ribbon category of words

The 1-endomorphisms of the object of the 2-category of words for a bicharacter `c`, with the
concatenation as tensor product and the braiding by `c`, have duals, and their twist with the
values `c (deg x) (deg x)` is a ribbon structure.

## Main definitions and results

* `DouglasReutter.endRightRigid P`: the 1-endomorphisms of the unit object of a planar pivotal
  2-category have right duals.
* `DouglasReutter.endUnitBraiding_inv_eq_swap`: the braiding of two words.
* `DouglasReutter.isRibbon_twistIso`: the twist of the words is a ribbon structure.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal GradedWords MonoidalOpposite

universe w v u v'

section Rigid

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}

open MonoidalCategory in
/-- The chosen adjunction of a 1-endomorphism, as an exact pairing of their category. -/
@[instance_reducible]
def endExactPairing (P : M.PlanarPivotal) (f : M.tensorUnit ⟶ M.tensorUnit) :
    @ExactPairing (EndMonoidal M.tensorUnit) _ _ f (P.dual f) where
  coevaluation' := (P.adj f).unit
  evaluation' := (P.adj f).counit
  coevaluation_evaluation' := by
    change Bicategory.whiskerLeft (P.dual f) (P.adj f).unit ≫ (Bicategory.associator _ _ _).inv ≫
      Bicategory.whiskerRight (P.adj f).counit (P.dual f) =
      (Bicategory.rightUnitor _).hom ≫ (Bicategory.leftUnitor _).inv
    rw [← (P.adj f).right_triangle]
    dsimp only [rightZigzag]
    bicategory
  evaluation_coevaluation' := by
    change Bicategory.whiskerRight (P.adj f).unit f ≫ (Bicategory.associator _ _ _).hom ≫
      Bicategory.whiskerLeft f (P.adj f).counit =
      (Bicategory.leftUnitor _).hom ≫ (Bicategory.rightUnitor _).inv
    rw [← (P.adj f).left_triangle]
    dsimp only [leftZigzag]
    bicategory

/-- The category of the 1-endomorphisms of the unit object of a monoidal planar pivotal
2-category has right duals: the chosen adjoints. -/
@[instance_reducible]
def endRightRigid (P : M.PlanarPivotal) :
    RightRigidCategory (EndMonoidal M.toGrayMonoid.tensorUnit) where
  rightDual f :=
    { rightDual := P.dual (f : M.tensorUnit ⟶ M.tensorUnit)
      exact := endExactPairing P f }

end Rigid

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v'} [Field k] (c : Bichar G k)

/-- The braiding of the category of the words: the interchange of two words read as a braiding
of their concatenation. -/
abbrev wordsBraided : BraidedCategory (EndMonoidal (semistrict c).tensorUnit) :=
  @reverseBraiding _ _ _ (semistrict c).toGrayMonoid.endUnitInterchangeBraided

/-- The duals of the category of the words. -/
abbrev wordsRigid : RightRigidCategory (EndMonoidal (semistrict c).tensorUnit) :=
  endRightRigid (planarMonoidal c)

/-- The 2-category of words has one object. -/
theorem subsingleton_deloop : Subsingleton (Deloop G k) :=
  ⟨fun A X => obj_eq A X⟩

/-- The braiding of two words is given by the matrix of the values of the bicharacter. -/
theorem endUnitBraiding_inv_eq_swap (f g : Word G k) :
    ((semistrict c).toGrayMonoid.endUnitBraiding g f).inv = swap c f g := by
  have := subsingleton_deloop (G := G) (k := k)
  exact eq_of_heq (cellEq_endUnitBraiding_inv (M := semistrict c) g f).2.2

/-- The twist of the words is a ribbon structure for the braiding by the bicharacter. -/
theorem isRibbon_twistIso :
    @TensorCat.IsRibbon _ _ _ (wordsBraided c) (wordsRigid c) (twistIso c) := by
  let _ := wordsBraided c
  let _ := wordsRigid c
  have := subsingleton_deloop (G := G) (k := k)
  have : (mopFunctor (EndMonoidal (semistrict c).toGrayMonoid.tensorUnit)).Faithful :=
    (mopEquiv _).faithful_functor
  exact isRibbon_of_rightOverTwist (pivotal c) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    (fun _ => ⟨hom_eq_of_letters_eq rfl, rfl⟩) (fun _ => ⟨hom_eq_of_letters_eq rfl, rfl⟩)
    (θ := twistIso c) (F := mopFunctor _) (fun X => exists_isRightOverTwist_heq_twist c X)

/-- If the braiding of a word with itself is a multiple of the identity, then the bicharacter
has the multiplier as its value at the degree of every multi-index of the word. -/
theorem value_eq_of_swap_self_eq_smul {W : Word G k} {r : k}
    (h : swap c W W = r • 𝟙 (W.append W)) {x : List (G × ℕ)} (hx : x ∈ Ix W.letters) :
    c (deg x) (deg x) = r := by
  have h' := congrFun (congrFun (congrArg Hom.toFun h) (x ++ x)) (x ++ x)
  rw [swap_toFun_append c hx hx, smul_toFun, id_toFun,
    if_pos ⟨rfl, append_mem_Ix_append hx hx⟩, Pi.smul_apply, Pi.single_eq_same] at h'
  simpa using h'

/-- The braiding of the line of `g` with itself is the multiple of the identity by `c g g`. -/
theorem swap_line_self (g : G) :
    swap c (line g) (line g) = c g g • 𝟙 ((line g : Word G k).append (line g)) := by
  apply hom_ext_row
  intro u hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hu
  obtain rfl := mem_Ix_line.1 hx
  obtain rfl := mem_Ix_line.1 hy
  rw [swap_toFun_append c hx hy, deg_singleton, ← id_toFun_eq_single hu]
  funext v
  rw [Pi.smul_apply, smul_toFun, smul_eq_mul]

/-- If `c g h * c h g = 1` for all `g` and `h`, then the double braiding of two words is the
identity. -/
theorem swap_comp_swap (hc : ∀ g h, c g h * c h g = 1) (f g : Word G k) :
    swap c f g ≫ swap c g f = 𝟙 _ := by
  apply hom_ext_row
  intro u hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hu
  rw [comp_toFun_eq_app, swap_toFun_append c hx hy, map_smul, app_single,
    swap_toFun_append c hy hx, smul_smul, hc, one_smul, id_toFun_eq_single hu]

/-- A braided category of words for a bicharacter with `c g h * c h g = 1` has the same twists
as the category for the trivial bicharacter: the twist for `c` is a ribbon structure for the
trivial braiding. -/
theorem isRibbon_twistIso_trivial (hc : ∀ g h, c g h * c h g = 1) :
    @TensorCat.IsRibbon _ _ _ (wordsBraided (Bichar.trivial G k))
      (wordsRigid (Bichar.trivial G k)) (twistIso c) := by
  refine ⟨fun X Y => ?_, (isRibbon_twistIso c).2⟩
  have h := (isRibbon_twistIso c).1 X Y
  have hd : ∀ (b : Bichar G k), (∀ g h, b g h * b h g = 1) → ∀ f g : Word G k,
      ((semistrict b).toGrayMonoid.endUnitBraiding g f).inv ≫
        ((semistrict b).toGrayMonoid.endUnitBraiding f g).inv = 𝟙 _ := fun b hb f g => by
    rw [endUnitBraiding_inv_eq_swap, endUnitBraiding_inv_eq_swap]
    exact swap_comp_swap b hb f g
  refine h.trans ?_
  change ((semistrict c).toGrayMonoid.endUnitBraiding Y X).inv ≫
      ((semistrict c).toGrayMonoid.endUnitBraiding X Y).inv ≫ _ =
    ((semistrict (Bichar.trivial G k)).toGrayMonoid.endUnitBraiding Y X).inv ≫
      ((semistrict (Bichar.trivial G k)).toGrayMonoid.endUnitBraiding X Y).inv ≫ _
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _)
    ((hd c hc X Y).trans (hd (Bichar.trivial G k) (fun _ _ => one_mul 1) X Y).symm)

section Character

variable (ψ : G → k) (hψ : ∀ g, ψ g ≠ 0)

/-- The automorphism of the identity functor of the words that multiplies the basis vector of a
multi-index `x` by `ψ (deg x)`. -/
def degreeIso :
    𝟭 (EndMonoidal (semistrict c).tensorUnit) ≅ 𝟭 (EndMonoidal (semistrict c).tensorUnit) :=
  NatIso.ofComponents
    (fun (X : Word G k) =>
      { hom := diag X fun x => ψ (deg x)
        inv := diag X fun x => (ψ (deg x))⁻¹
        hom_inv_id := (diag_comp_diag X _ _).trans
          ((congrArg (diag X) (funext fun x => mul_inv_cancel₀ (hψ (deg x)))).trans (diag_one X))
        inv_hom_id := (diag_comp_diag X _ _).trans
          ((congrArg (diag X) (funext fun x => inv_mul_cancel₀ (hψ (deg x)))).trans
            (diag_one X)) })
    (fun α => comp_diag_of_deg α ψ)

/-- The rows of a diagonal matrix. -/
theorem diag_row (X : Word G k) (φ : List (G × ℕ) → k) {x : List (G × ℕ)}
    (hx : x ∈ Ix X.letters) : (diag X φ).toFun x = φ x • (Pi.single x 1 : _ → k) := by
  funext y
  by_cases h : x = y
  · subst h
    rw [diag_toFun_self X φ hx, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · rw [diag_toFun, if_neg (fun h' => h h'.1), Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm h),
      smul_zero]

/-- For a character `ψ`, the automorphism with the values `ψ (deg x)` is balanced for the
trivial braiding. -/
theorem isTwist_degreeIso (hmul : ∀ g h, ψ (g + h) = ψ g * ψ h) :
    @TensorCat.IsTwist _ _ _ (wordsBraided (Bichar.trivial G k))
      (degreeIso (Bichar.trivial G k) ψ hψ) := by
  intro X Y
  change diag (Word.append X Y) (fun x => ψ (deg x)) =
    ((semistrict (Bichar.trivial G k)).toGrayMonoid.endUnitBraiding Y X).inv ≫
      ((semistrict (Bichar.trivial G k)).toGrayMonoid.endUnitBraiding X Y).inv ≫
      MonoidalCategoryStruct.tensorHom
        (C := EndMonoidal (semistrict (Bichar.trivial G k)).tensorUnit)
        (diag X fun x => ψ (deg x)) (diag Y fun x => ψ (deg x))
  rw [endUnitBraiding_inv_eq_swap, endUnitBraiding_inv_eq_swap]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _)
    (swap_comp_swap (Bichar.trivial G k) (fun _ _ => one_mul 1) X Y).symm)
  refine Eq.trans ?_ (Category.id_comp _).symm
  rw [MonoidalCategory.tensorHom_def]
  apply hom_ext_row
  intro u hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hu
  change _ = ((tensorHom (diag X fun x => ψ (deg x)) (𝟙 (Y : Word G k))) ≫
    tensorHom (𝟙 (X : Word G k)) (diag Y fun x => ψ (deg x))).toFun (x ++ y)
  rw [diag_row _ _ hu, comp_toFun_eq_app, tensorHom_id_toFun_append _ _ hx hy, diag_row _ _ hx,
    conc_smul_single_single _ (length_eq_of_mem_Ix hx), map_smul, app_single,
    tensorHom_id_left_toFun_append _ _ hx, diag_row _ _ hy,
    conc_single_smul_single _ (length_eq_of_mem_Ix hx), smul_smul, deg_append, hmul]

/-- The dual of a morphism of the category of words for the chosen adjunctions is its
conjugate. -/
theorem rightAdjointMate_eq_conjugateEquiv {f g : Word G k} (α : f ⟶ g) :
    @rightAdjointMate (EndMonoidal (semistrict c).tensorUnit) _ _ f g
        ((wordsRigid c).rightDual f) ((wordsRigid c).rightDual g) α =
      conjugateEquiv ((planarMonoidal c).adj
          (g : (semistrict c).tensorUnit ⟶ (semistrict c).tensorUnit))
        ((planarMonoidal c).adj (f : (semistrict c).tensorUnit ⟶ (semistrict c).tensorUnit)) α :=
  (conjugateEquiv_apply' _ _ _).symm

/-- If some value `ψ g` is not the value at `-g`, the automorphism with the values `ψ (deg x)`
is not a ribbon structure: it does not commute with taking duals. -/
theorem not_isRibbon_degreeIso {g : G} (hg : ψ g ≠ ψ (-g)) :
    ¬@TensorCat.IsRibbon _ _ _ (wordsBraided c) (wordsRigid c) (degreeIso c ψ hψ) := by
  rintro ⟨-, h⟩
  have h1 := h (line g : Word G k)
  let L : Word G k := line g
  have hx : [(g, 0)] ∈ Ix L.letters := mem_Ix_line.2 rfl
  have h2 : Hom.toFun (conjugateEquiv
      ((planarMonoidal c).adj (L : (semistrict c).tensorUnit ⟶ (semistrict c).tensorUnit))
      ((planarMonoidal c).adj (L : (semistrict c).tensorUnit ⟶ (semistrict c).tensorUnit))
      (diag L fun x => ψ (deg x))) = Hom.toFun (diag L.dual fun x => ψ (deg x)) :=
    congrArg Hom.toFun ((rightAdjointMate_eq_conjugateEquiv c _).symm.trans h1)
  have h3 := congrFun (congrFun h2 (dualIx [(g, 0)])) (dualIx [(g, 0)])
  have h4 := ((toFun_conjugateEquiv_apply
    (a := (semistrict c).tensorUnit) (b := (semistrict c).tensorUnit)
    (f := L) (g := L) (diag L fun x => ψ (deg x)) _ _).symm.trans h3)
  rw [dualIx_dualIx, diag_toFun_self _ _ hx,
    diag_toFun_self _ _ (dualIx_mem_Ix_dual hx), deg_dualIx, deg_singleton] at h4
  exact hg h4

end Character

section Functors

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {F : C ⥤ EndUnit (semistrict c)}
  (hlin : ∀ {X Y : C} (r : k) (α : X ⟶ Y),
    ((F.map (r • α)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) = r • (F.map α).unmop)

include hlin

/-- A faithful linear functor to the words takes an object with a non-zero identity to a word
with a multi-index. -/
theorem exists_mem_Ix_map [F.Faithful] {L : C} (hL : (𝟙 L : L ⟶ L) ≠ 0) :
    ∃ x, x ∈ Ix (Word.letters ((F.obj L).unmop : Word G k)) := by
  by_contra h
  have h' := id_eq_zero_of_Ix_eq_empty ((F.obj L).unmop : Word G k)
    (Finset.eq_empty_of_forall_notMem fun x hx => h ⟨x, hx⟩)
  refine hL (F.map_injective (Quiver.Hom.unmop_inj ?_))
  have h0 := hlin (0 : k) (𝟙 L)
  simp only [zero_smul] at h0
  refine Eq.trans ?_ h0.symm
  rw [F.map_id]
  exact h'

/-- If a braided linear functor to the words takes the twist of an object to the twist of its
image and that twist is a multiple of the identity, then the multiplier is the value of the
bicharacter at the degree of every multi-index of the image. -/
theorem value_eq_of_map_twist_eq_smul {θ : 𝟭 C ≅ 𝟭 C}
    (hτ : ∀ X : C, ∃ τ : leftMate (semistrict c) (pivotal c).dualObj (pivotal c).coev
          (pivotal c).ev (pivotal c).dualObj_dualObj (F.obj X).unmop ⟶
        rightMate (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
          (F.obj X).unmop,
      IsRightOverTwist (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
          (pivotal c).dualObj_dualObj (planarMonoidal c) (pivotal c).cuspC (pivotal c).cuspD
          (F.obj X).unmop τ ∧
        HEq τ (F.map (θ.hom.app X)).unmop)
    {L : C} {r : k} (hθ : θ.hom.app L = r • 𝟙 L) {x : List (G × ℕ)}
    (hx : x ∈ Ix (Word.letters ((F.obj L).unmop : Word G k))) : c (deg x) (deg x) = r := by
  obtain ⟨τ, hτ₁, hτ₂⟩ := hτ L
  have h1 := (toFun_eq_twist_of_isRightOverTwist c _ hτ₁).symm.trans
    (toFun_eq_of_heq (hom_eq_of_letters_eq (letters_leftMate_fold c _))
      (hom_eq_of_letters_eq (letters_rightMate_fold c _)) τ _ hτ₂)
  have h2 : (F.map (θ.hom.app L)).unmop = r • 𝟙 ((F.obj L).unmop : Word G k) := by
    rw [hθ]
    refine (hlin r (𝟙 L)).trans ?_
    rw [F.map_id]
    rfl
  have h3 := congrFun (congrFun (h1.trans (congrArg Hom.toFun h2)) x) x
  rw [twist_hom_toFun_self c _ hx, smul_toFun, id_toFun, if_pos ⟨rfl, hx⟩, mul_one] at h3
  exact h3

open MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- If a braided linear functor to the words starts at an object whose self-braiding is a
multiple of the identity, then the multiplier is the value of the bicharacter at the degree of
every multi-index of the image. -/
theorem value_eq_of_braiding_eq_smul [MonoidalCategory C] [BraidedCategory C]
    [hF : @Functor.Braided C _ _ _ (EndUnit (semistrict c)) _ _
      (semistrict c).toGrayMonoid.endUnitBraided F]
    {L : C} {r : k} (hβ : (β_ L L).hom = r • 𝟙 (L ⊗ L)) {x : List (G × ℕ)}
    (hx : x ∈ Ix (Word.letters ((F.obj L).unmop : Word G k))) : c (deg x) (deg x) = r := by
  let _ : BraidedCategory (EndUnit (semistrict c)) := (semistrict c).toGrayMonoid.endUnitBraided
  let W : Word G k := (F.obj L).unmop
  have h : F.map (β_ L L).hom = δ F L L ≫ (β_ (F.obj L) (F.obj L)).hom ≫ μ F L L :=
    Functor.map_braiding F L L
  have h' : (β_ (F.obj L) (F.obj L)).hom = μ F L L ≫ F.map (β_ L L).hom ≫ δ F L L := by
    rw [h]
    simp
  have h2 := congrArg Quiver.Hom.unmop h'
  rw [hβ, unmop_comp, unmop_comp, hlin, F.map_id] at h2
  have h3 : (μ F L L).unmop ≫ (δ F L L).unmop = 𝟙 (W.append W) := by
    rw [← unmop_comp, μ_δ]
    rfl
  refine value_eq_of_swap_self_eq_smul c (W := W) ?_ hx
  rw [← endUnitBraiding_inv_eq_swap]
  refine h2.trans ?_
  rw [Linear.smul_comp, Linear.comp_smul]
  refine congrArg (r • ·) ?_
  rw [unmop_id, Category.id_comp]
  exact h3

end Functors

end DouglasReutter
