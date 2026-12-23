import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.CommMon.Widening.EilenbergMacLane
import Canon.AlgebraicTopology.Quasicategory.CommMon.Widening.ShadowIso
import Canon.CategoryTheory.Presentable.DGCategory.Compact.Sanity
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.ULift
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.Algebra.BigOperators.Fin

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet

noncomputable section

namespace CommMonSanity

/-- The two-element chain `⊥ = 0 < 1 = ⊤`, as a small category in universe `u`. -/
abbrev Two : Type u := ULift.{u} (Fin 2)

/-- The constant functor `Fin_* → Two` at `⊥`. -/
def constBot : AsSmall.{u} FinBasedSet.Skel ⥤ Two.{u} := (Functor.const _).obj (ULift.up 0)

/-- The comparison functor `h(N Two) ⥤ Two`. -/
abbrev twoDesc : hoFunctor.obj (nerve Two.{u}) ⥤ Two.{u} :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve Two.{u})))

/-- A functor ∞-category into a terminal simplicial set is terminal. -/
def isTerminal_ihom {T : SSet.{u}} (hT : IsTerminal T) (K : SSet.{u}) :
    IsTerminal ((ihom K).obj T) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hT.from _)) fun _ _ => uncurry_injective (hT.hom_ext _ _)

/-- Every cone in the homotopy category of a terminal simplicial set is a product cone. -/
lemma isProductCone_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) {ι : Type}
    {D : Discrete ι ⥤ hoFunctor.obj T} (c : Cone D) : IsProductCone c := by
  intro K
  have hT' := isTerminal_ihom hT K
  let T' := (ihom K).obj T
  have (n : (SimplexCategory.Truncated 2)ᵒᵖ) : Unique (((truncation 2).obj T').obj n) :=
    { default := yonedaEquiv (X := T') (n := n.unop.obj) (hT'.from _)
      uniq := fun _ => (yonedaEquiv (X := T') (n := n.unop.obj)).symm.injective (hT'.hom_ext _ _) }
  have hSub : Subsingleton ((truncation 2).obj T').HomotopyCategory := inferInstance
  have hhom : ∀ (a b : ((truncation 2).obj T').HomotopyCategory) (f g : a ⟶ b), f = g :=
    fun _ _ f g => Subsingleton.elim f g
  exact ⟨{ lift := fun _ => eqToHom (hSub.elim _ _)
           fac := fun _ _ => hhom _ _ _ _
           uniq := fun _ _ _ => hhom _ _ _ _ }⟩

/-- A cone over the empty diagram in `h(N(0 < 1))` with apex `⊥` is not a product cone. -/
lemma not_isProductCone_bot {D : Discrete (Fin 0) ⥤ hoFunctor.obj (nerve Two.{u})} (c : Cone D)
    (hc : twoDesc.obj c.pt = ULift.up 0) : ¬ IsProductCone c := by
  intro h
  obtain ⟨hl⟩ := h (𝟙_ SSet)
  let X := nerve Two.{u}
  let c₀ : X ⟶ (ihom (𝟙_ SSet)).obj X := curry (snd _ _)
  let r : (ihom (𝟙_ SSet.{u})).obj X ⟶ X := (λ_ _).inv ≫ (ihom.ev _).app X
  have hcr : c₀ ≫ r = 𝟙 X := by
    simp only [c₀, r, ← Category.assoc, leftUnitor_inv_naturality]
    rw [Category.assoc, whiskerLeft_curry_ihom_ev_app, ← leftUnitor_hom, Iso.inv_hom_id]
  have key : ∀ y, twoDesc.obj ((hoFunctor.map r).toFunctor.obj
      ((hoFunctor.map c₀).toFunctor.obj y)) = twoDesc.obj y := by
    intro y
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
    exact congrArg nerveEquiv (congrArg (fun f => f.app (op ⦋0⦌) x) hcr)
  let s : Cone (D ⋙ (hoFunctor.map c₀).toFunctor) :=
    { pt := (hoFunctor.map c₀).toFunctor.obj
        (Truncated.HomotopyCategory.mk (nerveEquiv.symm (ULift.up 1)))
      π := { app := fun j => j.as.elim0, naturality := fun j => j.as.elim0 } }
  have hle : twoDesc.obj ((hoFunctor.map r).toFunctor.obj ((hoFunctor.map c₀).toFunctor.obj
      (Truncated.HomotopyCategory.mk (nerveEquiv.symm (ULift.up 1))))) ≤
      twoDesc.obj ((hoFunctor.map r).toFunctor.obj ((hoFunctor.map c₀).toFunctor.obj c.pt)) :=
    leOfHom (twoDesc.map ((hoFunctor.map r).toFunctor.map (hl.lift s)))
  exact absurd (ULift.up_le.1 (((key _).symm.trans_le hle).trans_eq ((key _).trans hc) :
    (ULift.up 1 : Two.{u}) ≤ ULift.up 0)) (by decide)

/-- The apex of a product cone over the empty diagram is terminal in `hX` (the case `K = 𝟙` of the
definition, read back through the retraction `X^𝟙 ⟶ X`). -/
lemma unique_hom_of_isProductCone {X : SSet.{u}} {D : Discrete (Fin 0) ⥤ hoFunctor.obj X}
    (c : Cone D) (h : IsProductCone c) (y : hoFunctor.obj X) : Nonempty (Unique (y ⟶ c.pt)) := by
  obtain ⟨hl⟩ := h (𝟙_ SSet)
  let c₀ : X ⟶ (ihom (𝟙_ SSet)).obj X := curry (snd _ _)
  let r : (ihom (𝟙_ SSet.{u})).obj X ⟶ X := (λ_ _).inv ≫ (ihom.ev _).app X
  have hcr : c₀ ≫ r = 𝟙 X := by
    simp only [c₀, r, ← Category.assoc, leftUnitor_inv_naturality]
    rw [Category.assoc, whiskerLeft_curry_ihom_ev_app, ← leftUnitor_hom, Iso.inv_hom_id]
  let F := (hoFunctor.map c₀).toFunctor
  let G := (hoFunctor.map r).toFunctor
  have hFG : F ⋙ G = 𝟭 _ := by
    have e : hoFunctor.map c₀ ≫ hoFunctor.map r = 𝟙 _ := by
      rw [← Functor.map_comp, hcr, CategoryTheory.Functor.map_id]
    exact congrArg Cat.Hom.toFunctor e
  have key (g : y ⟶ c.pt) : g = eqToHom (Functor.congr_obj hFG y).symm ≫ G.map (F.map g) ≫
      eqToHom (Functor.congr_obj hFG c.pt) := by
    have := Functor.congr_hom hFG g
    simp only [Functor.comp_map, Functor.id_map] at this
    rw [this]
    simp only [Functor.id_obj, Functor.comp_obj, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
  let s : Cone (D ⋙ F) :=
    { pt := F.obj y, π := { app := fun j => j.as.elim0, naturality := fun j => j.as.elim0 } }
  refine ⟨{ default := eqToHom (Functor.congr_obj hFG y).symm ≫ G.map (hl.lift s) ≫
      eqToHom (Functor.congr_obj hFG c.pt), uniq := fun g => ?_ }⟩
  rw [key g, hl.hom_ext (f := F.map g) (f' := hl.lift s) fun j => j.as.elim0]

/-- A map into a terminal simplicial set preserves finite products. -/
lemma preservesFiniteProducts_of_isTerminal {X T : SSet.{u}} (hT : IsTerminal T) (F : X ⟶ T) :
    PreservesFiniteProducts F := fun _ _ _ _ _ _ =>
  have hT' := CompactSanity.isTerminalOp hT
  ⟨yonedaEquiv ((CompactSanity.isTerminalCoconeSpace hT' _).from Δ[0]),
    CompactSanity.eq_of_isTerminal hT' _ _,
    CompactSanity.eq_of_isTerminal
      (CompactSanity.isTerminalIhom _ (CompactSanity.isTerminalIhom _ hT')) _ _,
    CompactSanity.isColimitCocone_of_isTerminal hT' _⟩

/-- The inert map `ρ¹ : ⟨3⟩ → ⟨1⟩` sends `1 ↦ 1` and `2 ↦ ∗`, `∗ ↦ ∗` (so it is not the fold
map). -/
theorem rho_apply : (FinBasedSet.rho 3 1).hom.hom.toFun (some 1) = some 0 ∧
    (FinBasedSet.rho 3 1).hom.hom.toFun (some 2) = none ∧
    (FinBasedSet.rho 3 1).hom.hom.toFun none = none := by decide

/-- The constant Γ-object at the non-terminal `⊥` of `0 < 1` is not a commutative monoid object
(`M⟨0⟩` must be terminal). -/
theorem not_isSegalCommMonoid_constBot : ¬ IsSegalCommMonoid (nerveMap constBot.{0}) :=
  fun h => not_isProductCone_bot _ rfl (h 0)

/-- Every Γ-object of the terminal ∞-category is a commutative monoid object. -/
theorem isSegalCommMonoid_of_terminal (M : nerve (AsSmall.{0} FinBasedSet.Skel) ⟶ 𝟙_ SSet.{0}) :
    IsSegalCommMonoid M :=
  fun _ => isProductCone_of_isTerminal isTerminalTensorUnit _

/-- A vertex of `Fun(Fin_*, X)` lies in `CMon(X)` iff it is a commutative monoid object. -/
theorem mem_commMonoidObjects_iff {X : SSet.{0}}
    (F : ((ihom (nerve (AsSmall.{0} FinBasedSet.Skel))).obj X) _⦋0⦌) :
    F ∈ (commMonoidObjects X).obj (op ⦋0⦌) ↔ IsSegalCommMonoid (homOfVertex F) := by
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h (𝟙 _)
  · rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _]
    simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h

/-- For `M = N(F)`, the underlying object of `M` is `F⟨1⟩`. -/
theorem segalUnderlying_nerveMap (F : AsSmall.{0} FinBasedSet.Skel ⥤ Two.{0}) :
    nerveEquiv (segalUnderlying (nerveMap F)) =
      F.obj (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))) := rfl

/-- The underlying object of the identity of `N(Fin_*)` is `⟨1⟩`, not `⟨0⟩`. -/
theorem segalUnderlying_id :
    nerveEquiv (segalUnderlying (𝟙 (nerve (AsSmall.{0} FinBasedSet.Skel)))) =
      AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ)) := rfl

/-- `Hom_{hX}(⊤, M⟨1⟩)` is empty for the constant Γ-object at `⊥` of `0 < 1`. -/
theorem segalHomFunctor_isEmpty : IsEmpty ((segalHomFunctor (nerveMap constBot.{0})
    (Truncated.HomotopyCategory.mk (nerveEquiv.symm (ULift.up 1)))).obj
      (show FinBasedSet.Skel from (1 : ℕ))) :=
  ⟨fun f => absurd (ULift.up_le.1
    (leOfHom (twoDesc.map f) : (ULift.up 1 : Two.{0}) ≤ ULift.up 0)) (by decide)⟩

/-- For a commutative monoid object `M`, `e_c ∘ M` sends `⟨0⟩` to a point: `Hom_{hX}(c, M⟨0⟩)`
has exactly one element (the Segal condition at `n = 0`). -/
theorem segalHomFunctor_zero_unique {X : SSet.{0}} (M : nerve (AsSmall.{0} FinBasedSet.Skel) ⟶ X)
    (hM : IsSegalCommMonoid M) (c : hoFunctor.obj X) :
    Nonempty (Unique ((segalHomFunctor M c).obj (show FinBasedSet.Skel from (0 : ℕ)))) :=
  unique_hom_of_isProductCone _ (hM 0) c

/-- `ℤⁿ` is a lattice for every `n ≥ 0`. -/
theorem isLattice_pi (n : ℕ) : AddCommGroup.IsLattice (Fin n → ℤ) := ⟨n, ⟨AddEquiv.refl _⟩⟩

/-- A lattice is a free `ℤ`-module of finite rank (agreement with Mathlib). -/
theorem isLattice_iff (A : Type u) [AddCommGroup A] :
    AddCommGroup.IsLattice A ↔ Module.Free ℤ A ∧ Module.Finite ℤ A := by
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    exact ⟨Module.Free.of_equiv e.toIntLinearEquiv.symm,
      Module.Finite.equiv e.toIntLinearEquiv.symm⟩
  · rintro ⟨_, _⟩
    exact ⟨_, ⟨(Module.finBasis ℤ A).equivFun.toAddEquiv⟩⟩

/-- `ℤ/2` is not a lattice (it is finitely generated but not free). -/
theorem not_isLattice_zmod : ¬ AddCommGroup.IsLattice (ZMod 2) := by
  rintro ⟨n, ⟨e⟩⟩
  have h : e (1 + 1) = e 0 := congrArg e (by decide)
  rw [map_add, map_zero] at h
  have h1 : e 1 = 0 := funext fun i => by
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    omega
  exact absurd (e.injective (h1.trans (map_zero e).symm)) (by decide)

/-- `ℚ` is not a lattice (it is not free of finite rank). -/
theorem not_isLattice_rat : ¬ AddCommGroup.IsLattice ℚ := by
  rintro ⟨n, ⟨e⟩⟩
  cases n with
  | zero => exact one_ne_zero (e.injective (Subsingleton.elim _ _))
  | succ m =>
    have h := congrFun (map_add e (e.symm (Pi.single 0 1) / 2) (e.symm (Pi.single 0 1) / 2)) 0
    rw [add_halves, e.apply_symm_apply] at h
    simp only [Pi.single_eq_same, Pi.add_apply] at h
    omega

/-- The lattice `ℤ⁰`. -/
abbrev zeroLat : AbLattice.{u} :=
  ⟨AddCommGrpCat.of (Fin 0 → ULift.{u} ℤ), 0, ⟨({
    toFun _ := 0
    invFun _ := 0
    left_inv _ := Subsingleton.elim _ _
    right_inv _ := Subsingleton.elim _ _
    map_add' _ _ := Subsingleton.elim _ _ } : (Fin 0 → ULift.{u} ℤ) ≃+ (Fin 0 → ℤ))⟩⟩

/-- `ℤ⁰ = 0` is a zero object of `Lat`. -/
theorem isZero_zeroLat : IsZero zeroLat.{u} where
  unique_to Y := ⟨{ default := (ObjectProperty.homMk 0 : zeroLat ⟶ Y)
                    uniq := fun f => ObjectProperty.hom_ext _ (AddCommGrpCat.ext fun x => by
                      have : x = 0 := Subsingleton.elim (α := Fin 0 → ULift.{u} ℤ) _ _
                      rw [this, map_zero, map_zero]) }⟩
  unique_from Y := ⟨{ default := (ObjectProperty.homMk 0 : Y ⟶ zeroLat)
                      uniq := fun f => ObjectProperty.hom_ext _ (AddCommGrpCat.ext fun _ =>
                        Subsingleton.elim (α := Fin 0 → ULift.{u} ℤ) _ _) }⟩

/-- Objects of `Lat` have no `2`-torsion (so `ℤ/2` is not one). -/
theorem abLattice_two_torsion (L : AbLattice.{u}) (x : L.obj) (h : x + x = 0) : x = 0 := by
  obtain ⟨n, ⟨e⟩⟩ := L.property
  apply e.injective
  rw [map_zero]
  funext i
  have := congrFun (congrArg e h) i
  rw [map_add, map_zero] at this
  simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
  omega

/-- The empty limit cone of `Lat^op` at `ℤ⁰`. -/
def emptyCone : Cone (Discrete.functor (fun i : Fin 0 => i.elim0) : Discrete (Fin 0) ⥤
    AbLattice.{0}ᵒᵖ) :=
  { pt := op zeroLat, π := { app := fun j => j.as.elim0, naturality := fun j => j.as.elim0 } }

/-- `emptyCone` is a limit cone. -/
def emptyConeIsLimit : IsLimit emptyCone where
  lift s := (isZero_zeroLat.to_ s.pt.unop).op
  fac _ j := j.as.elim0
  uniq _ _ _ := Quiver.Hom.unop_inj (isZero_zeroLat.eq_of_src _ _)

/-- The terminal ∞-category carries an abelian group object. -/
theorem abelianGroupObject_terminal : Nonempty (AbelianGroupObject (𝟙_ SSet.{1})) :=
  ⟨⟨toUnit _, preservesFiniteProducts_of_isTerminal isTerminalTensorUnit _⟩⟩

/-- A vertex of `Fun(Lat^op, X)` lies in `Ab(X)` iff it preserves finite products. -/
theorem mem_abelianGroupObjects_iff {X : SSet.{1}}
    (F : ((ihom (nerve AbLattice.{0}ᵒᵖ)).obj X) _⦋0⦌) :
    F ∈ (abelianGroupObjects X).obj (op ⦋0⦌) ↔ PreservesFiniteProducts (homOfVertex F) := by
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h (𝟙 _)
  · rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _]
    simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h

/-- The lattice `ℤ¹`. -/
def oneLat : AbLattice.{0} := ⟨AddCommGrpCat.of (Fin 1 → ℤ), 1, ⟨AddEquiv.refl _⟩⟩

/-- The dual of `ℤ¹` is nonzero: the coordinate functional is a nonzero element. -/
theorem dual_oneLat_nontrivial : Nontrivial (AbLattice.dual.obj (op oneLat)).obj :=
  ⟨⟨(Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0).toIntLinearMap, 0, fun h =>
    one_ne_zero (congrArg (fun φ : Module.Dual ℤ (Fin 1 → ℤ) => φ fun _ => 1) h)⟩⟩

/-- The dual of the zero lattice is zero. -/
theorem dual_zeroLat_subsingleton : Subsingleton (AbLattice.dual.obj (op zeroLat.{0})).obj :=
  ⟨fun φ ψ => LinearMap.ext fun x => by
    have hx : x = 0 := Subsingleton.elim (α := Fin 0 → ULift.{0} ℤ) _ _
    subst hx
    exact (LinearMap.map_zero φ).trans (LinearMap.map_zero ψ).symm⟩

/-- `A^∨` at a lattice `Λ` is `A` at the dual lattice `Λ^∨`. -/
theorem dual_app {X : SSet.{1}} (A : AbelianGroupObject.{0} X) (L : AbLattice.{0}) :
    A.dual.app (op ⦋0⦌) (nerveEquiv.symm L) =
      A.toMap.app (op ⦋0⦌) (nerveEquiv.symm (op (AbLattice.dual.obj (op L)))) := rfl

/-- Every map to the terminal ∞-category preserves finite products (it need not reflect them),
so every abelian group object passes to `Ab(∗)`. -/
theorem preservesFiniteProducts_toUnit (X : SSet.{0}) : PreservesFiniteProducts (toUnit X) :=
  preservesFiniteProducts_of_isTerminal isTerminalTensorUnit _

/-- `F_*(A) = F ∘ A`. -/
theorem map_toMap {X Y : SSet.{1}} (F : X ⟶ Y) (hF : PreservesFiniteProducts F)
    (A : AbelianGroupObject.{0} X) : (A.map F hF).toMap = A.toMap ≫ F := rfl

/-- The vertex `0 : Δ[0] ⟶ Δ[1]` (the bottom of `N(0 < 1)`) does not preserve finite products:
the point is terminal, `0` is not terminal in `Δ[1]`. -/
theorem not_preservesFiniteProducts_vertex_zero :
    ¬ PreservesFiniteProducts (const (X := Δ[0]) (CompactSanity.v.{u} 0)) := fun h => by
  have hT := CompactSanity.isTerminalOp
    (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u}))
  obtain ⟨c', ha, -, hc'⟩ := h CompactSanity.emptySSet (Subcomplex.isInitialBot.to _)
    (yonedaEquiv ((CompactSanity.isTerminalCoconeSpace hT _).from Δ[0]))
    (CompactSanity.isColimitCocone_of_isTerminal hT _)
  obtain ⟨w, hw⟩ := CompactSanity.exists_cocone_empty (Subcomplex.isInitialBot.to _ ≫ _)
    (opObjEquiv.symm (CompactSanity.v.{u} 1))
  obtain ⟨e, h1, h0⟩ := CompactSanity.exists_edge_coconeApex
    (CompactSanity.nonempty_of_trivialFibrations (hc' w)).some
  obtain ⟨f, hf1, hf0⟩ := CompactSanity.exists_edge_of_op h1 h0
  rw [hw, Equiv.apply_symm_apply] at hf1
  have hv (y : (Δ[0] : SSet.{u}) _⦋0⦌) :
      (const (X := Δ[0]) (CompactSanity.v.{u} 0)).app _ y = CompactSanity.v 0 := by
    change Δ[1].map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op (CompactSanity.v 0) =
      CompactSanity.v 0
    rw [show (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ from
      SimplexCategory.isTerminalZero.hom_ext _ _, op_id, Functor.map_id_apply]
  rw [ha, opFunctor_map, Equiv.apply_symm_apply, hv] at hf0
  exact CompactSanity.not_edge_one_zero f hf1 hf0

/-- `λ(ρ⁰) : Hom_*(⟨1⟩, ℤ) → Hom_*(⟨2⟩, ℤ)` is the inclusion of the first coordinate. -/
theorem pointedHom_rho (e : (AbLattice.pointedHom.{0}.obj
    (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ)))).unop.obj) :
    ((AbLattice.pointedHom.map (AsSmall.up.map (FinBasedSet.rho 2 0))).unop.hom.hom e).1
        (some (1 : Fin 2)) = 0 ∧
    ((AbLattice.pointedHom.map (AsSmall.up.map (FinBasedSet.rho 2 0))).unop.hom.hom e).1
        (some (0 : Fin 2)) = e.1 (some (0 : Fin 1)) :=
  ⟨AddMonoidHom.mem_ker.1 e.2, rfl⟩

/-- `λ⟨0⟩ = Hom_*(⟨0⟩, ℤ)` is the zero lattice. -/
theorem pointedHom_zero_subsingleton :
    Subsingleton (AbLattice.pointedHom.{0}.obj
      (AsSmall.up.obj (show FinBasedSet.Skel from (0 : ℕ)))).unop.obj :=
  ⟨fun a b => Subtype.ext (funext fun o => match o with
    | none => (AddMonoidHom.mem_ker.1 a.2).trans (AddMonoidHom.mem_ker.1 b.2).symm
    | some j => j.elim0)⟩

/-- `θ(A)` has underlying object `A(λ⟨1⟩) = A(Hom_*(⟨1⟩, ℤ))`. -/
theorem segalUnderlying_toSegal {X : SSet.{1}} (A : AbelianGroupObject.{0} X) :
    segalUnderlying A.toSegal = A.toMap.app (op ⦋0⦌) (nerveEquiv.symm
      (AbLattice.pointedHom.obj (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))) := rfl

/-- `forgetful X` is precomposition with `N(λ)`: a vertex `F : N(Lat^op) ⟶ X` of `Fun(Lat^op, X)`
goes to the vertex `F ∘ N(λ)` of `Fun(Fin_*, X)`. -/
theorem homOfVertex_forgetful {X : SSet.{1}}
    (v : ((ihom (nerve AbLattice.{0}ᵒᵖ)).obj X) _⦋0⦌) :
    homOfVertex ((AbelianGroupObject.forgetful X).app _ v) =
      AbelianGroupObject.pointedHomNerve ≫ homOfVertex v := by
  simp only [homOfVertex, AbelianGroupObject.forgetful]
  rw [← yonedaEquiv_symm_comp, uncurry_pre_app, ← Category.assoc, ← Category.assoc]
  congr 1

end CommMonSanity

open CategoryTheory Opposite Simplicial SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.CommMon

/-- The identity of an ∞-category preserves finite products. -/
theorem preservesFiniteProducts_id (X : SSet.{u}) : PreservesFiniteProducts (𝟙 X) := by
  intro K _ _ p c hc
  have key : ∀ G : X.op ⟶ X.op, G = 𝟙 _ → MapsToColimit G c := by
    rintro G rfl
    rw [MapsToColimit, Category.comp_id]
    exact ⟨c, by simp, rfl, hc⟩
  exact key _ (by simp)

/-- The generic abelian group object: the identity functor of `N(Lat^op)`, the universal model
of the Lawvere theory `Lat^op` of abelian groups (Lurie, Elliptic Cohomology I, Definition 1.2.4;
Gepner–Meier, Definition 3.1). -/
def genericAbelianGroupObject : AbelianGroupObject (nerve AbLattice.{u}ᵒᵖ) where
  toMap := 𝟙 _
  isProduct := preservesFiniteProducts_id _

/-- The lattice `ℤ¹`. -/
def oneLat : AbLattice.{0} := ⟨AddCommGrpCat.of (Fin 1 → ℤ), 1, ⟨AddEquiv.refl _⟩⟩

/-- The underlying object of the generic abelian group object at `ℤ¹` is `ℤ¹` itself. -/
theorem genericAbelianGroupObject_app_oneLat :
    nerveEquiv (genericAbelianGroupObject.{0}.toMap.app (op ⦋0⦌)
      (nerveEquiv.symm (op oneLat))) = op oneLat := by
  rfl

end HT.Witnesses.AlgebraicTopology.Quasicategory.CommMon

namespace CommMonSanity

/-- The constant-diagram map `curry (snd 𝟙 X) : X ⟶ X^𝟙` is an isomorphism, with inverse the
evaluation `X^𝟙 ≅ 𝟙 ⊗ X^𝟙 ⟶ X`. -/
theorem curry_snd_unit_isIso (X : SSet.{u}) : IsIso (curry (snd (𝟙_ SSet.{u}) X)) := by
  refine ⟨⟨(λ_ _).inv ≫ (ihom.ev _).app X, ?_, ?_⟩⟩
  · simp only [← Category.assoc, leftUnitor_inv_naturality]
    rw [Category.assoc, whiskerLeft_curry_ihom_ev_app, ← leftUnitor_hom, Iso.inv_hom_id]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev, whiskerLeft_snd,
      ← leftUnitor_hom, Iso.hom_inv_id_assoc]

/-- A product cone is a limit cone in `hX`: the case `K = 𝟙` of `IsProductCone`, read back
through the isomorphism `X ≅ X^𝟙` (a necessary consequence only). -/
theorem IsProductCone.nonempty_isLimit {X : SSet.{u}} {ι : Type}
    {D : Discrete ι ⥤ hoFunctor.obj X} {c : Cone D} (h : IsProductCone c) :
    Nonempty (IsLimit c) := by
  obtain ⟨hl⟩ := h (𝟙_ SSet)
  have := curry_snd_unit_isIso X
  have : (hoFunctor.map (curry (snd (𝟙_ SSet.{u}) X))).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (asIso (hoFunctor.map (curry (snd (𝟙_ SSet.{u}) X))))).isEquivalence_functor
  exact ⟨isLimitOfReflects _ hl⟩

end CommMonSanity

namespace CommMonSanity

namespace NerveSegal

section Exp

variable (K : SSet.{u})

/-- `h(K ⊗ A) ≅ hK × hA`, natural in `A` (`hoFunctor` is cartesian monoidal).
Catalogue: ht-def-e-monoid. -/
def leftIso : tensorLeft K ⋙ hoFunctor ≅ hoFunctor ⋙ tensorLeft (hoFunctor.obj K) :=
  NatIso.ofComponents (fun A => (Functor.Monoidal.μIso hoFunctor K A).symm) (fun {A B} g => by
    simp only [Functor.comp_map, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Functor.LaxMonoidal.μ_natural_right hoFunctor K g).symm)

/-- `h(K ⊗ -) ⊣ Fun(K, N(-))`, read through `h(K ⊗ A) ≅ hK × hA`.
Catalogue: ht-def-e-monoid. -/
def adj1 : hoFunctor ⋙ tensorLeft (hoFunctor.obj K) ⊣ nerveFunctor ⋙ ihom K :=
  ((ihom.adjunction K).comp nerveAdjunction).ofNatIsoLeft (leftIso K)

/-- `hK × h(-) ⊣ N(Fun(hK, -))`.
Catalogue: ht-def-e-monoid. -/
def adj2 : hoFunctor ⋙ tensorLeft (hoFunctor.obj K) ⊣ ihom (hoFunctor.obj K) ⋙ nerveFunctor :=
  nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj K))

/-- `Fun(K, N D) ≅ N(Fun(hK, D))`, by uniqueness of right adjoints.
Catalogue: ht-def-e-monoid. -/
def expIso : nerveFunctor ⋙ ihom K ≅ ihom (hoFunctor.obj K) ⋙ nerveFunctor :=
  Adjunction.rightAdjointUniq (adj1 K) (adj2 K)

/-- Under `expIso`, the constant-diagram map `N D ⟶ Fun(K, N D)` is the nerve of the
constant-functor map `D ⥤ Fun(hK, D)`.
Catalogue: ht-def-e-monoid. -/
theorem curry_snd_comp_expIso (D : Cat.{u, u}) :
    curry (snd K (nerveFunctor.obj D)) ≫ (expIso K).hom.app D =
      nerveFunctor.map (curry (snd (hoFunctor.obj K) D)) := by
  apply ((adj2 K).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, expIso]
  erw [Adjunction.homEquiv_symm_rightAdjointUniq_hom_app (adj1 K) (adj2 K) D]
  rw [Adjunction.homEquiv_counit]
  simp only [adj1, adj2, leftIso, Adjunction.ofNatIsoLeft_counit, Adjunction.comp_counit_app,
    NatTrans.comp_app, Functor.whiskerLeft_app, NatIso.ofComponents_inv_app, Iso.symm_inv,
    Functor.comp_obj, Functor.comp_map]
  change hoFunctor.obj K ◁ hoFunctor.map (curry (snd K (nerveFunctor.obj D))) ≫
      Functor.LaxMonoidal.μ hoFunctor K _ ≫ hoFunctor.map ((ihom.ev K).app _) ≫
        nerveAdjunction.counit.app D =
    hoFunctor.obj K ◁ hoFunctor.map (nerveFunctor.map (curry (snd (hoFunctor.obj K) D))) ≫
      hoFunctor.obj K ◁ nerveAdjunction.counit.app _ ≫ (ihom.ev (hoFunctor.obj K)).app D
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc, ← uncurry_eq,
    uncurry_curry, ← MonoidalCategory.whiskerLeft_comp_assoc]
  erw [nerveAdjunction.counit_naturality (curry (snd (hoFunctor.obj K) D))]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_curry]
  erw [Functor.Monoidal.μ_snd_assoc]
  exact (whiskerLeft_snd _ _).symm

end Exp

/-- A limit cone of `h(N D)` over a finite discrete diagram is a product cone in the sense of
`SSet.IsProductCone`: through `expIso`, `h(N D^K) ≃ Fun(hK, D)`, where limits of constant
diagrams are computed pointwise.
Catalogue: ht-def-e-monoid. -/
theorem isProductCone_nerve (D : Type u) [Category.{u} D] {ι : Type}
    {F : Discrete ι ⥤ hoFunctor.obj (nerve D)} (c : Cone F) (hc : IsLimit c) :
    IsProductCone c := by
  intro K
  let E := (expIso K).app (Cat.of D)
  let e := hoFunctor.mapIso E ≪≫ asIso (nerveAdjunction.counit.app
    ((ihom (hoFunctor.obj K)).obj (Cat.of D)))
  let Ψ := e.hom.toFunctor
  have : Ψ.IsEquivalence := (Cat.equivOfIso e).isEquivalence_functor
  have h3 : hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D)))) ≫ e.hom =
      nerveAdjunction.counit.app (Cat.of D) ≫ curry (snd (hoFunctor.obj K) (Cat.of D)) := by
    have h := congrArg (fun f => hoFunctor.map f ≫ nerveAdjunction.counit.app
      ((ihom (hoFunctor.obj K)).obj (Cat.of D))) (curry_snd_comp_expIso K (Cat.of D))
    simp only [Functor.map_comp, Category.assoc] at h
    exact h.trans (nerveAdjunction.counit.naturality _)
  have key : (hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D))))).toFunctor ⋙ Ψ =
      (nerveAdjunction.counit.app (Cat.of D)).toFunctor ⋙
        (curry (snd (hoFunctor.obj K) (Cat.of D))).toFunctor :=
    congrArg Cat.Hom.toFunctor h3
  have pε : PreservesLimitsOfSize.{0, 0}
      (Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of D)))).functor :=
    preservesLimitsOfSize_shrink.{0, u, 0, u} _
  have rΨ' : ReflectsLimitsOfSize.{u, u} Ψ := Functor.reflectsLimits_of_isEquivalence Ψ
  have rΨ : ReflectsLimitsOfSize.{0, 0} Ψ := reflectsLimitsOfSize_shrink.{0, u, 0, u} Ψ
  have hε : IsLimit ((nerveAdjunction.counit.app (Cat.of D)).toFunctor.mapCone c) :=
    ((pε.preservesLimitsOfShape (J := Discrete ι)).preservesLimit (K := F)).preserves hc |>.some
  have hP : IsLimit (((nerveAdjunction.counit.app (Cat.of D)).toFunctor ⋙
      (curry (snd (hoFunctor.obj K) (Cat.of D))).toFunctor).mapCone c) :=
    evaluationJointlyReflectsLimits _ fun k => hε
  rw [← key] at hP
  have hΨ : IsLimit (Ψ.mapCone
      ((hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D))))).toFunctor.mapCone c)) :=
    hP.ofIsoLimit (Functor.mapConeMapCone c).symm
  exact ((rΨ.reflectsLimitsOfShape (J := Discrete ι)).reflectsLimit
    (K := F ⋙ (hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D))))).toFunctor)).reflects hΨ

/-- Product cones may be read through an isomorphism `φ : X ≅ Y`: if the image of a cone under
`h(φ)` is a product cone of `hY`, the cone is a product cone of `hX`.
Catalogue: ht-def-e-monoid. -/
theorem isProductCone_of_comp_iso {A : Type*} [Category A] {X Y : SSet.{u}} (φ : X ⟶ Y)
    [IsIso φ] (F : A ⥤ hoFunctor.obj X) {ι : Type} {D : Discrete ι ⥤ A} (c : Cone D)
    (h : IsProductCone ((F ⋙ (hoFunctor.map φ).toFunctor).mapCone c)) :
    IsProductCone (F.mapCone c) := by
  intro K
  obtain ⟨hl⟩ := h K
  let GX := (hoFunctor.map (curry (snd K X))).toFunctor
  let GY := (hoFunctor.map (curry (snd K Y))).toFunctor
  let Φ := (hoFunctor.map ((ihom K).map φ)).toFunctor
  have : Φ.IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso ((ihom K).mapIso (asIso φ)))).isEquivalence_functor
  have hsq : φ ≫ curry (snd K Y) = curry (snd K X) ≫ (ihom K).map φ := by
    rw [← curry_natural_left, whiskerLeft_snd, curry_natural_right]
  have key : (hoFunctor.map φ).toFunctor ⋙ GY = GX ⋙ Φ :=
    congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
      ((congrArg hoFunctor.map hsq).trans (hoFunctor.map_comp _ _)))
  have h1 : IsLimit ((F ⋙ (hoFunctor.map φ).toFunctor ⋙ GY).mapCone c) :=
    hl.ofIsoLimit (Functor.mapConeMapCone _)
  have h2 : IsLimit ((F ⋙ GX ⋙ Φ).mapCone c) := key ▸ h1
  have h3 : IsLimit (Φ.mapCone (GX.mapCone (F.mapCone c))) :=
    h2.ofIsoLimit ((Functor.mapConeMapCone c).symm ≪≫ (Functor.mapConeMapCone _).symm)
  exact ⟨isLimitOfReflects Φ h3⟩

/-- The comparison functor `h(N C) ⥤ C`.
Catalogue: ht-def-e-monoid. -/
abbrev desc (C : Type u) [SmallCategory C] : hoFunctor.obj (nerve C) ⥤ C :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))

/-- The morphism of `h(N C)` given by a morphism of `C` between two vertices.
Catalogue: ht-def-e-monoid. -/
def legOf {C : Type u} [SmallCategory C] (x y : (nerve C) _⦋0⦌) (f : nerveEquiv x ⟶ nerveEquiv y) :
    (Truncated.HomotopyCategory.mk x : hoFunctor.obj (nerve C)) ⟶ Truncated.HomotopyCategory.mk y :=
  Truncated.HomotopyCategory.homMk (nerve.homEquiv.symm f).toTruncated

/-- `desc` sends the class of the edge of `f` back to `f`.
Catalogue: ht-def-e-monoid. -/
theorem desc_legOf {C : Type u} [SmallCategory C] (x y : (nerve C) _⦋0⦌)
    (f : nerveEquiv x ⟶ nerveEquiv y) : (desc C).map (legOf x y f) = f :=
  (Truncated.HomotopyCategory.descOfTruncation_map_homMk (𝟙 _)
    (nerve.homEquiv.symm f).toTruncated).trans (nerve.homEquiv.apply_symm_apply f)

/-- `desc` reads the image of `g` under `h(N G)` as `G g`.
Catalogue: ht-def-e-monoid. -/
theorem desc_map_nerveMap {C J : Type u} [SmallCategory C] [SmallCategory J] (G : J ⥤ C)
    {a b : J} (g : a ⟶ b) : (desc C).map ((hoFunctor.map (nerveMap G)).toFunctor.map
      ((nerveToHomotopyCategory J).map g)) = G.map g :=
  (Truncated.HomotopyCategory.descOfTruncation_map_homMk (𝟙 _)
    ((nerve.edgeMk g).map (nerveMap G)).toTruncated).trans (nerve.homEquiv_edgeMk_map_nerveMap g G)

/-- Any two composable edges of a nerve are two faces of a 2-simplex.
Catalogue: ht-def-e-monoid. -/
theorem exists_compStruct {C : Type u} [SmallCategory C] {x y z : (nerve C) _⦋0⦌}
    (e₁ : (nerve C).Edge x y) (e₂ : (nerve C).Edge y z) :
    ∃ e₃ : (nerve C).Edge x z, Nonempty (Edge.CompStruct e₁ e₂ e₃) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f₁, rfl⟩ := nerve.edgeMk_surjective e₁
  obtain ⟨f₂, rfl⟩ := nerve.edgeMk_surjective e₂
  exact ⟨_, (nerve.nonempty_compStruct_iff f₁ f₂ (f₁ ≫ f₂)).2 rfl⟩

section

open Truncated.HomotopyCategory SimplicialObject.Truncated

/-- Every morphism of `h(N C)` is the class of the edge given by its image in `C`.
Catalogue: ht-def-e-monoid. -/
theorem eq_homMk_desc {C : Type u} [SmallCategory C]
    {a b : ((truncation 2).obj (nerve C)).HomotopyCategory} (f : a ⟶ b) :
    f = homMk (x₀ := a.as.as) (x₁ := b.as.as) (nerve.homEquiv.symm
      ((descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))).map f)).toTruncated := by
  have key {x y : ((truncation 2).obj (nerve C)) _⦋0⦌₂}
      (e : ((truncation 2).obj (nerve C)).Edge x y) :
      homMk e = homMk (x₀ := x) (x₁ := y) (nerve.homEquiv.symm
        ((descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))).map (homMk e))).toTruncated := by
    rw [descOfTruncation_map_homMk]
    exact congrArg homMk (nerve.homEquiv.symm_apply_apply (Edge.ofTruncated (e.map (𝟙 _)))).symm
  have hf : (morphismPropertyHomMk ((truncation 2).obj (nerve C))).multiplicativeClosure f := by
    rw [multiplicativeClosure_morphismPropertyHomMk]
    trivial
  induction hf with
  | of f hf =>
    obtain ⟨⟨x, y, e⟩⟩ := hf
    exact key e
  | id a =>
    obtain ⟨x, rfl⟩ := mk_surjective a
    rw [← homMk_id]
    exact key _
  | comp_of f g hf hg ih =>
    obtain ⟨⟨x, y, e₂⟩⟩ := hg
    obtain ⟨e₃, ⟨h⟩⟩ := exists_compStruct (nerve.homEquiv.symm
      ((descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))).map f)) (Edge.ofTruncated e₂)
    have hc : f ≫ homMk e₂ = homMk e₃.toTruncated :=
      (congrArg (· ≫ homMk e₂) ih).trans (homMk_comp_homMk h.toTruncated)
    rw [hc]
    exact key _

/-- `h(N C) ⥤ C` is faithful.
Catalogue: ht-def-e-monoid. -/
theorem desc_faithful (C : Type u) [SmallCategory C] : (desc C).Faithful where
  map_injective {_ _} {f g} h := (eq_homMk_desc f).trans
    ((congrArg (fun k => homMk (nerve.homEquiv.symm k).toTruncated) h).trans (eq_homMk_desc g).symm)

end

/-- `h(N C) ⥤ C` is full.
Catalogue: ht-def-e-monoid. -/
theorem desc_full (C : Type u) [SmallCategory C] : (desc C).Full where
  map_surjective {a b} g := ⟨legOf a.as.as b.as.as g, desc_legOf _ _ g⟩

/-- The `i`-th coordinate `Hom_*(⟨n⟩, ℤ) → Hom_*(⟨1⟩, ℤ)`.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
def restr {n : ℕ} (i : Fin n) :
    AbLattice.pointedIntMaps.{u} n →+ AbLattice.pointedIntMaps.{u} 1 where
  toFun e := ⟨fun o => o.elim 0 fun _ => e.1 (some i), rfl⟩
  map_zero' := Subtype.ext (funext fun o => by cases o <;> rfl)
  map_add' e e' := Subtype.ext (funext fun o => by cases o <;> simp)

/-- `λ(ρⁱ) : Hom_*(⟨1⟩, ℤ) → Hom_*(⟨n⟩, ℤ)`, the inclusion of the `i`-th coordinate.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
abbrev lam (n : ℕ) (i : Fin n) :
    AbLattice.pointedIntMaps.{u} 1 →+ AbLattice.pointedIntMaps.{u} n :=
  (AbLattice.pointedHom.{u}.map (AsSmall.up.map (FinBasedSet.rho n i))).unop.hom.hom

/-- The `i`-th coordinate of the `i`-th inclusion is the identity.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
theorem restr_lam_self {n : ℕ} (i : Fin n) (e : AbLattice.pointedIntMaps.{u} 1) :
    restr i (lam n i e) = e := by
  refine Subtype.ext (funext fun o => ?_)
  cases o with
  | none => exact (AddMonoidHom.mem_ker.1 e.2).symm
  | some j =>
    change e.1 (if i = i then some 0 else none) = e.1 (some j)
    rw [if_pos rfl, Subsingleton.elim j 0]

/-- The `k`-th coordinate of the `i`-th inclusion is zero for `k ≠ i`.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
theorem restr_lam_ne {n : ℕ} {i k : Fin n} (h : k ≠ i) (e : AbLattice.pointedIntMaps.{u} 1) :
    restr k (lam n i e) = 0 := by
  refine Subtype.ext (funext fun o => ?_)
  cases o with
  | none => rfl
  | some j =>
    change e.1 (if k = i then some 0 else none) = 0
    rw [if_neg h]
    exact AddMonoidHom.mem_ker.1 e.2

/-- A pointed map `⟨n⟩ → ℤ` is the sum of its coordinates.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
theorem sum_lam_restr {n : ℕ} (e : AbLattice.pointedIntMaps.{u} n) :
    ∑ i, lam n i (restr i e) = e := by
  refine Subtype.ext (funext fun o => ?_)
  rw [show (∑ i, lam n i (restr i e)).1 = ∑ i, (lam n i (restr i e)).1 from
    map_sum (AbLattice.pointedIntMaps.{u} n).subtype _ _, Finset.sum_apply]
  cases o with
  | none =>
    exact (Finset.sum_eq_zero fun i _ => rfl).trans (AddMonoidHom.mem_ker.1 e.2).symm
  | some j =>
    rw [Finset.sum_eq_single j (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ j) h)]
    · change (restr j e).1 (if j = j then some 0 else none) = e.1 (some j)
      rw [if_pos rfl]
      rfl
    · change (restr i e).1 (if j = i then some 0 else none) = 0
      rw [if_neg (Ne.symm hi)]
      rfl

/-- A finite sum of composites of additive maps, applied to a point.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
theorem sum_comp_apply {P Q L : Type*} [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid L]
    {n : ℕ} (g : Fin n → Q →+ L) (r : Fin n → P →+ Q) (e : P) :
    (∑ k, (g k).comp (r k)) e = ∑ k, g k (r k e) := by
  simp

/-- In `Lat^op`, `(Hom_*(⟨n⟩, ℤ); λ(ρⁱ))` is a product of `n` copies of `Hom_*(⟨1⟩, ℤ)`.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
def isLimit_pointedHomFan (n : ℕ) :
    IsLimit (Fan.mk (AbLattice.pointedHom.{u}.obj (AsSmall.up.obj (show FinBasedSet.Skel from n)))
      fun i : Fin n => AbLattice.pointedHom.map (AsSmall.up.map (FinBasedSet.rho n i))) :=
  Fan.IsLimit.mk _
    (fun T => (ObjectProperty.homMk (AddCommGrpCat.ofHom
      (∑ i, (T.proj i).unop.hom.hom.comp (restr i))) :
        (AbLattice.pointedHom.{u}.obj (AsSmall.up.obj (show FinBasedSet.Skel from n))).unop ⟶
          T.pt.unop).op)
    (fun T i => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (AddCommGrpCat.ext fun e => by
      change (∑ k, (T.proj k).unop.hom.hom.comp (restr k)) (lam n i e) = (T.proj i).unop.hom.hom e
      refine (sum_comp_apply _ _ _).trans ((Finset.sum_eq_single i (fun k _ hk => ?_)
        (fun h => absurd (Finset.mem_univ i) h)).trans ?_)
      · exact (congrArg (T.proj k).unop.hom.hom (restr_lam_ne hk e)).trans (map_zero _)
      · exact congrArg (T.proj i).unop.hom.hom (restr_lam_self i e))))
    (fun T m hm => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (AddCommGrpCat.ext fun e => by
      change m.unop.hom.hom e = (∑ k, (T.proj k).unop.hom.hom.comp (restr k)) e
      refine (congrArg m.unop.hom.hom (sum_lam_restr e).symm).trans ?_
      refine (map_sum m.unop.hom.hom (fun i => lam n i (restr i e)) Finset.univ).trans
        ((Finset.sum_congr rfl fun i _ => ?_).trans (sum_comp_apply _ _ e).symm)
      exact congrArg (fun f => f.unop.hom.hom (restr i e)) (hm i))))

/-- `λ` followed by `Lat^op ⥤ ULiftHom Lat^op`, a functor between categories of one universe.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
abbrev pointedHomUp : AsSmall.{u + 1} FinBasedSet.Skel ⥤ ULiftHom.{u + 1} AbLattice.{u}ᵒᵖ :=
  AbLattice.pointedHom ⋙ ULiftHom.up

/-- `N(Lat^op) ⟶ N(ULiftHom Lat^op)`.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
def upNerve : nerve AbLattice.{u}ᵒᵖ ⟶ nerve (ULiftHom.{u + 1} AbLattice.{u}ᵒᵖ) where
  app _ := ↾fun x ↦ ((ULiftHom.up : AbLattice.{u}ᵒᵖ ⥤ ULiftHom.{u + 1} AbLattice.{u}ᵒᵖ)
    |>.mapComposableArrows _).obj x

/-- `N(ULiftHom Lat^op) ⟶ N(Lat^op)`, inverse to `upNerve`.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
def downNerve : nerve (ULiftHom.{u + 1} AbLattice.{u}ᵒᵖ) ⟶ nerve AbLattice.{u}ᵒᵖ where
  app _ := ↾fun x ↦ ((ULiftHom.down : ULiftHom.{u + 1} AbLattice.{u}ᵒᵖ ⥤ AbLattice.{u}ᵒᵖ)
    |>.mapComposableArrows _).obj x

/-- `upNerve` is an isomorphism, with inverse `downNerve`.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
instance : IsIso upNerve.{u} := ⟨⟨downNerve, rfl, rfl⟩⟩

/-- `N(λ)` followed by `upNerve` is the nerve of `pointedHomUp`.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
theorem pointedHomNerve_comp_upNerve :
    AbelianGroupObject.pointedHomNerve ≫ upNerve.{u} = nerveMap pointedHomUp := rfl

/-- In `ULiftHom Lat^op`, `(λ⟨n⟩; λ(ρⁱ))` is a product of `n` copies of `λ⟨1⟩`.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
def isLimit_pointedHomUpFan (n : ℕ) :
    IsLimit (Fan.mk (pointedHomUp.{u}.obj (AsSmall.up.obj (show FinBasedSet.Skel from n)))
      fun i : Fin n => pointedHomUp.map (AsSmall.up.map (FinBasedSet.rho n i))) := by
  have : (ULiftHom.up : AbLattice.{u}ᵒᵖ ⥤ ULiftHom.{u + 1} AbLattice.{u}ᵒᵖ).IsEquivalence :=
    (ULiftHom.equiv : AbLattice.{u}ᵒᵖ ≌ ULiftHom.{u + 1} AbLattice.{u}ᵒᵖ).isEquivalence_functor
  exact (isLimitMapConeFanMkEquiv ULiftHom.up _ _) (isLimitOfPreserves ULiftHom.up
    (isLimit_pointedHomFan n))

end NerveSegal

/-- `N(λ) : N(Fin_*) ⟶ N(Lat^op)`, `⟨n⟩ ↦ Hom_*(⟨n⟩, ℤ) ≅ ℤⁿ`, is a commutative monoid object of
`N(Lat^op)`: each Segal cone is a product of `n` copies of `ℤ` in `Lat^op` (a coproduct of
lattices), and in the nerve of a category a limit of `h(N C)` stays a limit in every `h(N C^K)`.
Catalogue: ht-def-e-monoid. -/
theorem isSegalCommMonoid_pointedHomNerve :
    IsSegalCommMonoid AbelianGroupObject.pointedHomNerve.{u} := by
  intro n
  refine NerveSegal.isProductCone_of_comp_iso NerveSegal.upNerve.{u} (segalDiagram _) _ ?_
  have hseg : segalDiagram AbelianGroupObject.pointedHomNerve.{u} ⋙
      (hoFunctor.map NerveSegal.upNerve.{u}).toFunctor =
        segalDiagram (nerveMap NerveSegal.pointedHomUp.{u}) := by
    rw [← NerveSegal.pointedHomNerve_comp_upNerve, segalDiagram, segalDiagram, Functor.map_comp]
    rfl
  rw [hseg]
  have := NerveSegal.desc_full (ULiftHom.{u + 1} AbLattice.{u}ᵒᵖ)
  have := NerveSegal.desc_faithful (ULiftHom.{u + 1} AbLattice.{u}ᵒᵖ)
  refine NerveSegal.isProductCone_nerve _ _ (isLimitOfReflects (NerveSegal.desc _)
    (((isLimitMapConeFanMkEquiv (segalDiagram (nerveMap NerveSegal.pointedHomUp.{u}) ⋙
      NerveSegal.desc _) _ _).symm ((NerveSegal.isLimit_pointedHomUpFan n).ofIsoLimit
        (Fan.ext (Iso.refl _) fun i => ?_))).ofIsoLimit (Functor.mapConeMapCone _).symm))
  exact (NerveSegal.desc_map_nerveMap NerveSegal.pointedHomUp.{u}
    (AsSmall.up.map (FinBasedSet.rho n i))).symm.trans (Category.id_comp _).symm

/-- The vertex of the functor ∞-category `Fun(K, X)` given by a map `K ⟶ X`. -/
def vertexOfMap {K X : SSet.{u}} (M : K ⟶ X) : ((ihom K).obj X) _⦋0⦌ :=
  yonedaEquiv (curry (fst K _ ≫ M))

/-- The map of the vertex of a map is the map. -/
theorem homOfVertex_vertexOfMap {K X : SSet.{u}} (M : K ⟶ X) :
    homOfVertex (vertexOfMap M) = M := by
  simp [homOfVertex, vertexOfMap]

/-- A map `M : N(Fin_*) ⟶ X` is a vertex of `CMon(X)` exactly when it is a commutative monoid
object. -/
theorem vertexOfMap_mem_commMonoidObjects_iff {X : SSet.{u}}
    (M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X) :
    vertexOfMap M ∈ (commMonoidObjects X).obj (op ⦋0⦌) ↔ IsSegalCommMonoid M := by
  have key : vertexOfMap M ∈ (commMonoidObjects X).obj (op ⦋0⦌) ↔
      IsSegalCommMonoid (homOfVertex (vertexOfMap M)) := by
    refine ⟨fun h => ?_, fun h f => ?_⟩
    · simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h (𝟙 _)
    · rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _]
      simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h
  rw [key, homOfVertex_vertexOfMap]

/-- The constant Γ-object at the non-terminal `⊥` of `0 < 1` is not a vertex of `CMon`: `M⟨0⟩`
is not terminal. -/
theorem constBot_notMem_commMonoidObjects :
    vertexOfMap (nerveMap constBot.{0}) ∉ (commMonoidObjects (nerve Two.{0})).obj (op ⦋0⦌) :=
  fun h => not_isSegalCommMonoid_constBot ((vertexOfMap_mem_commMonoidObjects_iff _).1 h)

/-- Every vertex of `Fun(Fin_*, ∗)` is a vertex of `CMon(∗)`. -/
theorem mem_commMonoidObjects_terminal
    (F : ((ihom (nerve (AsSmall.{0} FinBasedSet.Skel))).obj (𝟙_ SSet.{0})) _⦋0⦌) :
    F ∈ (commMonoidObjects (𝟙_ SSet.{0})).obj (op ⦋0⦌) :=
  (mem_commMonoidObjects_iff F).2 (isSegalCommMonoid_of_terminal _)

/-- The lattice Γ-object `N(λ)`, `⟨n⟩ ↦ ℤⁿ`, is a vertex of `CMon(N(Lat^op))`. -/
theorem pointedHomNerve_mem_commMonoidObjects :
    vertexOfMap AbelianGroupObject.pointedHomNerve.{0} ∈
      (commMonoidObjects (nerve AbLattice.{0}ᵒᵖ)).obj (op ⦋0⦌) :=
  (vertexOfMap_mem_commMonoidObjects_iff _).2 isSegalCommMonoid_pointedHomNerve

/-- `h(N D) ⥤ D` is essentially surjective. -/
theorem desc_essSurj (D : Type u) [SmallCategory D] : (NerveSegal.desc D).EssSurj where
  mem_essImage d := ⟨Truncated.HomotopyCategory.mk (nerveEquiv.symm d), ⟨Iso.refl _⟩⟩

/-- The Segal fan of the nerve of a functor `G : Fin_* ⥤ D`, read in `D`, is a limit cone
exactly when the image under `G` of the fan of the inert maps `ρⁱ : ⟨n⟩ → ⟨1⟩` is one. -/
theorem isLimit_desc_segalFan_iff {D : Type u} [SmallCategory D]
    (G : AsSmall.{u} FinBasedSet.Skel ⥤ D) (n : ℕ) :
    Nonempty (IsLimit ((NerveSegal.desc D).mapCone ((segalDiagram (nerveMap G)).mapCone
        (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n))))) ↔
      Nonempty (IsLimit ((AsSmall.up ⋙ G).mapCone
        (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n)))) := by
  constructor
  · rintro ⟨hl⟩
    refine ⟨(isLimitMapConeFanMkEquiv (AsSmall.up ⋙ G) _ _).symm
      (((isLimitMapConeFanMkEquiv (segalDiagram (nerveMap G) ⋙ NerveSegal.desc D) _ _)
        (hl.ofIsoLimit (Functor.mapConeMapCone _))).ofIsoLimit
          (Fan.ext (Iso.refl _) fun i => ?_))⟩
    exact (NerveSegal.desc_map_nerveMap G (AsSmall.up.map (FinBasedSet.rho n i))).trans
      (Category.id_comp _).symm
  · rintro ⟨hl⟩
    refine ⟨((isLimitMapConeFanMkEquiv (segalDiagram (nerveMap G) ⋙ NerveSegal.desc D) _ _).symm
      (((isLimitMapConeFanMkEquiv (AsSmall.up ⋙ G) _ _) hl).ofIsoLimit
        (Fan.ext (Iso.refl _) fun i => ?_))).ofIsoLimit (Functor.mapConeMapCone _).symm⟩
    exact (NerveSegal.desc_map_nerveMap G (AsSmall.up.map (FinBasedSet.rho n i))).symm.trans
      (Category.id_comp _).symm

/-- **The source's condition, in the nerve of a category.**  For a functor `G : Fin_* ⥤ D` to a
category, the nerve `N(G)` is a vertex of `CMon(N(D))` exactly when, for every `n ≥ 0`, the maps
`G(ρⁱ) : G⟨n⟩ → G⟨1⟩` exhibit `G⟨n⟩` as a product of `n` copies of `G⟨1⟩` in `D`. -/
theorem nerveMap_mem_commMonoidObjects_iff {D : Type u} [SmallCategory D]
    (G : AsSmall.{u} FinBasedSet.Skel ⥤ D) :
    vertexOfMap (nerveMap G) ∈ (commMonoidObjects (nerve D)).obj (op ⦋0⦌) ↔
      ∀ n : ℕ, Nonempty (IsLimit ((AsSmall.up ⋙ G).mapCone
        (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n)))) := by
  rw [vertexOfMap_mem_commMonoidObjects_iff]
  have hfull := NerveSegal.desc_full D
  have hfaith := NerveSegal.desc_faithful D
  have hess := desc_essSurj D
  have heq : (NerveSegal.desc D).IsEquivalence := ⟨hfaith, hfull, hess⟩
  have pres : PreservesLimitsOfSize.{0, 0} (NerveSegal.desc D) :=
    preservesLimitsOfSize_shrink.{0, u, 0, u} _
  constructor
  · intro h n
    obtain ⟨hl⟩ := IsProductCone.nonempty_isLimit (h n)
    exact (isLimit_desc_segalFan_iff G n).1 ⟨isLimitOfPreserves (NerveSegal.desc D) hl⟩
  · intro h n
    obtain ⟨hl⟩ := (isLimit_desc_segalFan_iff G n).2 (h n)
    exact NerveSegal.isProductCone_nerve _ _ (isLimitOfReflects (NerveSegal.desc D) hl)

/-- For a vertex `M` of `CMon(X)` the object `M⟨0⟩` is terminal, in `X` and not only in `hX`: for
every `K` the constant diagram `K ⟶ X` at `M⟨0⟩` is a terminal object of the homotopy category of
`Fun(K, X)`. -/
theorem isTerminal_const_zero_of_mem_commMonoidObjects {X : SSet.{u}}
    (M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X)
    (hM : vertexOfMap M ∈ (commMonoidObjects X).obj (op ⦋0⦌)) (K : SSet.{u}) :
    Nonempty (IsTerminal ((hoFunctor.map (curry (snd K X))).toFunctor.obj
      ((segalDiagram M).obj (show FinBasedSet.Skel from (0 : ℕ))))) := by
  obtain ⟨hl⟩ := (vertexOfMap_mem_commMonoidObjects_iff M).1 hM 0 K
  exact ⟨IsTerminal.ofUniqueHom
    (fun Y => hl.lift ⟨Y, { app := fun j => j.as.elim0, naturality := fun j => j.as.elim0 }⟩)
    fun Y m => hl.uniq ⟨Y, { app := fun j => j.as.elim0, naturality := fun j => j.as.elim0 }⟩ m
      fun j => j.as.elim0⟩

/-- For a vertex `M` of `CMon(X)`, each Segal fan `M(ρⁱ) : M⟨n⟩ → M⟨1⟩` is a product cone of the
homotopy category `hX`: the definition implies its variant read in `hX` alone (at `K = Δ[0]`). -/
theorem isLimit_segalFan_of_mem_commMonoidObjects {X : SSet.{u}}
    (M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X)
    (hM : vertexOfMap M ∈ (commMonoidObjects X).obj (op ⦋0⦌)) (n : ℕ) :
    Nonempty (IsLimit ((segalDiagram M).mapCone
      (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n)))) :=
  IsProductCone.nonempty_isLimit ((vertexOfMap_mem_commMonoidObjects_iff M).1 hM n)

/-- **The variant read in `hX` alone is strictly weaker.**  In the minimal model of `K(ℤ/2, 2)`,
whose homotopy category is the point, every Segal fan of every Γ-object `M` is a product cone of
the homotopy category, and yet `M` is not a vertex of `CMon`: `M⟨0⟩` would be a terminal object,
and `K(ℤ/2, 2)` has none. The clause "for every `K`" fails at `K = K(ℤ/2, 2)`, where the identity
is not homotopic to a constant map. (`K(ℤ/2, 2)` has no finite products; where `X` has them, as
the source asks, the two readings agree.) -/
theorem isLimit_segalFan_and_notMem_commMonoidObjects
    (M : nerve (AsSmall.{0} FinBasedSet.Skel) ⟶ eilenbergMacLaneTwo) :
    (∀ n : ℕ, Nonempty (IsLimit ((segalDiagram M).mapCone
      (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n))))) ∧
      vertexOfMap M ∉ (commMonoidObjects eilenbergMacLaneTwo).obj (op ⦋0⦌) :=
  ⟨fun _ => eilenbergMacLaneTwo.nonempty_isLimit _, fun h =>
    eilenbergMacLaneTwo.not_isProductCone _ ((vertexOfMap_mem_commMonoidObjects_iff M).1 h 0)⟩

/-- The constant Γ-object of `K(ℤ/2, 2)` is not a vertex of `CMon(K(ℤ/2, 2))`. -/
theorem zeroHom_notMem_commMonoidObjects :
    vertexOfMap (eilenbergMacLaneTwo.zeroHom (nerve (AsSmall.{0} FinBasedSet.Skel))) ∉
      (commMonoidObjects eilenbergMacLaneTwo).obj (op ⦋0⦌) :=
  (isLimit_segalFan_and_notMem_commMonoidObjects _).2

/-- `CMon(K(ℤ/2, 2))` is empty. -/
theorem commMonoidObjects_eilenbergMacLaneTwo : commMonoidObjects eilenbergMacLaneTwo = ⊥ := by
  refine le_antisymm (fun n x hx => ?_) bot_le
  exact eilenbergMacLaneTwo.not_isProductCone _ (hx (SimplexCategory.const ⦋0⦌ n.unop 0) 0)

/-- Being a vertex of `CMon(X)` depends only on the shadow `Fin_* ⥤ hX` of a Γ-object, up to
natural isomorphism. -/
theorem vertexOfMap_mem_commMonoidObjects_iff_of_iso {X : SSet.{u}}
    {M M' : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X} (e : segalDiagram M ≅ segalDiagram M') :
    vertexOfMap M ∈ (commMonoidObjects X).obj (op ⦋0⦌) ↔
      vertexOfMap M' ∈ (commMonoidObjects X).obj (op ⦋0⦌) := by
  rw [vertexOfMap_mem_commMonoidObjects_iff, vertexOfMap_mem_commMonoidObjects_iff]
  exact ⟨FunctorComplex.isSegalCommMonoid_of_iso e, FunctorComplex.isSegalCommMonoid_of_iso e.symm⟩

/-- **`CMon(X)` is closed under equivalence.**  Two Γ-objects that are isomorphic in the homotopy
category of the functor complex `Fun(N(Fin_*), X)` are vertices of `CMon(X)` together. -/
theorem mem_commMonoidObjects_iff_of_iso {X : SSet.{u}}
    {F F' : ((ihom (nerve (AsSmall.{u} FinBasedSet.Skel))).obj X) _⦋0⦌}
    (e : (Truncated.HomotopyCategory.mk F :
      hoFunctor.obj ((ihom (nerve (AsSmall.{u} FinBasedSet.Skel))).obj X)) ≅
        Truncated.HomotopyCategory.mk F') :
    F ∈ (commMonoidObjects X).obj (op ⦋0⦌) ↔ F' ∈ (commMonoidObjects X).obj (op ⦋0⦌) := by
  have key : ∀ G : ((ihom (nerve (AsSmall.{u} FinBasedSet.Skel))).obj X) _⦋0⦌,
      G ∈ (commMonoidObjects X).obj (op ⦋0⦌) ↔ IsSegalCommMonoid (homOfVertex G) := by
    refine fun G => ⟨fun h => ?_, fun h f => ?_⟩
    · simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h (𝟙 _)
    · rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _]
      simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h
  have iso : segalDiagram (homOfVertex F) ≅ segalDiagram (homOfVertex F') :=
    Functor.isoWhiskerLeft AsSmall.up
      (Functor.isoWhiskerLeft (nerveToHomotopyCategory _) (FunctorComplex.shadowIso e))
  rw [key, key]
  exact ⟨FunctorComplex.isSegalCommMonoid_of_iso iso,
    FunctorComplex.isSegalCommMonoid_of_iso iso.symm⟩

end CommMonSanity
