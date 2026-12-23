import Canon.AlgebraicTopology.ModelCategory.CompactlyGenerated.Recognition
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.SetTheory.Cardinal.Regular

namespace HomotopicalAlgebra

open CategoryTheory Limits Opposite MorphismProperty

universe w w' t v u

/-- The literal reading of May–Ponto's `κ`-smallness with respect to `I` (the bijection for every
cardinal `λ ≥ κ`, regular or not) implies the library's `IsCardinalCellSmall`, which asks it for
the regular cardinals `λ ≥ κ` only.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.7.
See more: Schwede–Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082;
Ramero, ∞-Categories and Homotopical Algebra. -/
theorem isCardinalCellSmall_of_printed {C : Type u} [Category.{v} C] {α : Type t}
    {A B : α → C} (g : ∀ a, A a ⟶ B a) (X : C) (κ : Cardinal.{w'})
    (h : ∀ (μ : Cardinal.{w'}) [OrderBot μ.ord.ToType], κ ≤ μ →
      ∀ ⦃Y Z : C⦄ (f : Y ⟶ Z) (c : RelativeCellComplex.{w} (fun (_ : μ.ord.ToType) ↦ g) f),
        PreservesColimit c.F (coyoneda.obj (op X))) :
    IsCardinalCellSmall.{w} g X κ := by
  intro μ _ _ hκμ
  exact h μ hκμ

/-- In `Type`, with `I = {∅ ⟶ ∗}`, the object `ℕ` is `ℵ₁`-small with respect to `I` in the
library's sense (for every regular `λ ≥ ℵ₁` a map out of `ℕ` into the colimit of a `λ`-sequence
factors through a stage). The literal reading fails for it: the cardinal `ℵ_ω ≥ ℵ₁` is not
regular, and the relative `I`-cell `ℵ_ω`-complex whose stage `j` is the set of indices below `j`
(one cell at each step) has a colimit into which a cofinal sequence `ℕ ⟶ ℵ_ω` maps without
factoring through any stage. The witness is not degenerate: `I` is not empty and a cell is
attached at every step.
Regime: a standard definition asks the bijection for every cardinal `λ ≥ κ`; the library for regular `λ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.1.7.
See more: Schwede–Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082;
Ramero, ∞-Categories and Homotopical Algebra. -/
theorem isCardinalCellSmall_nat_and_not_printed :
    IsCardinalCellSmall.{0}
        (fun _ : Unit ↦ (TypeCat.ofHom PEmpty.elim : (PEmpty : Type) ⟶ PUnit)) ℕ
        (Cardinal.aleph.{0} 1) ∧
      Cardinal.aleph.{0} 1 ≤ Cardinal.aleph.{0} Ordinal.omega0 ∧
      ¬ (Cardinal.aleph.{0} Ordinal.omega0).IsRegular ∧
      ¬ ∀ (μ : Cardinal.{0}) [OrderBot μ.ord.ToType], Cardinal.aleph.{0} 1 ≤ μ →
        ∀ ⦃Y Z : Type⦄ (f : Y ⟶ Z) (c : RelativeCellComplex.{0} (fun (_ : μ.ord.ToType) ↦
          fun _ : Unit ↦ (TypeCat.ofHom PEmpty.elim : (PEmpty : Type) ⟶ PUnit)) f),
          PreservesColimit c.F (coyoneda.obj (op ℕ)) := by
  let g : Unit → ((PEmpty : Type) ⟶ PUnit) := fun _ ↦ TypeCat.ofHom PEmpty.elim
  have h1 : IsCardinalCellSmall.{0} g ℕ (Cardinal.aleph.{0} 1) := by
    have : Fact (Cardinal.aleph.{0} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
    have hlt : HasCardinalLT ℕ (Cardinal.aleph.{0} 1) := by
      rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_nat]
      exact Cardinal.aleph0_lt_aleph_one
    have : IsCardinalPresentable ℕ (Cardinal.aleph.{0} 1) := hlt.isCardinalPresentable
    intro μ _ _ hκμ _ _ _ c
    have : IsCardinalFiltered μ.ord.ToType (Cardinal.aleph.{0} 1) :=
      IsCardinalFiltered.of_le μ.ord.ToType hκμ
    have := Functor.IsCardinalAccessible.preservesColimitOfShape
      (F := coyoneda.obj (op ℕ)) (Cardinal.aleph.{0} 1) μ.ord.ToType
    infer_instance
  have key : ∀ (J : Type) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
      [NoMaxOrder J] (s : ℕ → J), (∀ j, ∃ n, j < s n) →
      ∃ (Y Z : Type) (f : Y ⟶ Z) (c : RelativeCellComplex.{0} (fun (_ : J) ↦ g) f),
        ¬ PreservesColimit c.F (coyoneda.obj (op ℕ)) := by
    intro J _ _ _ _ _ s hs
    let F : J ⥤ Type :=
      { obj j := {k : J // k < j}
        map φ := TypeCat.ofHom fun x ↦ ⟨x.1, x.2.trans_le (leOfHom φ)⟩ }
    let incl : F ⟶ (Functor.const J).obj J := { app j := TypeCat.ofHom Subtype.val }
    have hcol : IsColimit (Cocone.mk J incl) :=
      Types.FilteredColimit.isColimitOf _ _
        (fun k ↦ ⟨Order.succ k, ⟨k, Order.lt_succ k⟩, rfl⟩)
        (fun i j _ _ hij ↦ ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _),
          Subtype.ext hij⟩)
    have hcont : F.IsWellOrderContinuous := ⟨fun m hm ↦ ⟨Types.FilteredColimit.isColimitOf _ _
      (fun x ↦ ⟨⟨Order.succ x.1, hm.succ_lt x.2⟩, ⟨x.1, Order.lt_succ x.1⟩, rfl⟩)
      (fun i j _ _ hij ↦ ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _),
        Subtype.ext (congrArg Subtype.val hij :)⟩)⟩⟩
    have hstep : ∀ j : J,
        (coproducts.{0} (ofHoms g)).pushouts (F.map (homOfLE (Order.le_succ j))) := by
      intro j
      let inl : F.obj j ⟶ F.obj (Order.succ j) := F.map (homOfLE (Order.le_succ j))
      let inr : (PUnit : Type) ⟶ F.obj (Order.succ j) :=
        TypeCat.ofHom fun _ ↦ ⟨j, Order.lt_succ j⟩
      have hc : Nonempty (IsColimit (BinaryCofan.mk inl inr)) := by
        rw [Types.binaryCofan_isColimit_iff]
        refine ⟨fun x y h ↦ Subtype.ext (congrArg Subtype.val h :), fun _ _ _ ↦ rfl, ?_⟩
        constructor
        · rw [Set.disjoint_left]
          rintro _ ⟨x, rfl⟩ ⟨_, h⟩
          have h' : j = x.1 := congrArg Subtype.val h
          exact x.2.ne h'.symm
        · rw [codisjoint_iff]
          refine Set.eq_univ_of_forall ?_
          rintro ⟨k, hk⟩
          rcases (Order.lt_succ_iff.1 hk).lt_or_eq with hk | rfl
          · exact Or.inl ⟨⟨k, hk⟩, rfl⟩
          · exact Or.inr ⟨PUnit.unit, rfl⟩
      have sq := IsPushout.of_is_coproduct' hc.some Types.isInitialPEmpty
      have hm : Types.isInitialPEmpty.to PUnit = g () := Types.isInitialPEmpty.hom_ext _ _
      exact ⟨_, _, _, _, _, le_coproducts _ _ (ofHoms.mk ()), hm ▸ sq⟩
    let c : RelativeCellComplex.{0} (fun (_ : J) ↦ g) (incl.app ⊥) :=
      { F := F
        isoBot := Iso.refl _
        isWellOrderContinuous := hcont
        incl := incl
        isColimit := hcol
        attachCells j _ := ((nonempty_attachCells_iff _ _).2 (hstep j)).some }
    refine ⟨_, _, incl.app ⊥, c, fun hp ↦ ?_⟩
    obtain ⟨j, φ, hφ⟩ := Types.jointly_surjective _
      (isColimitOfPreserves (coyoneda.obj (op ℕ)) c.isColimit) (TypeCat.ofHom s : ℕ ⟶ J)
    let φ' : ℕ ⟶ F.obj j := φ
    obtain ⟨n, hn⟩ := hs j
    have h2 := ConcreteCategory.congr_hom hφ n
    exact lt_asymm hn (lt_of_eq_of_lt h2.symm (φ' n).2)
  have hlim : Order.IsSuccLimit (Cardinal.aleph.{0} Ordinal.omega0).ord :=
    Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph _)
  have : NoMaxOrder (Cardinal.aleph.{0} Ordinal.omega0).ord.ToType := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
    exact hlim.isSuccPrelimit
  have : Nonempty (Cardinal.aleph.{0} Ordinal.omega0).ord.ToType :=
    Ordinal.nonempty_toType_iff.2 (Cardinal.ord_eq_zero.not.2 (Cardinal.aleph_pos _).ne')
  let : OrderBot (Cardinal.aleph.{0} Ordinal.omega0).ord.ToType := WellFoundedLT.toOrderBot _
  have htype : ∀ n : ℕ, (Cardinal.aleph.{0} n).ord <
      Ordinal.type (α := (Cardinal.aleph.{0} Ordinal.omega0).ord.ToType) (· < ·) := by
    intro n
    rw [Ordinal.type_toType, Cardinal.ord_lt_ord, Cardinal.aleph_lt_aleph]
    exact Ordinal.natCast_lt_omega0 n
  let s : ℕ → (Cardinal.aleph.{0} Ordinal.omega0).ord.ToType := fun n ↦
    Ordinal.enum (α := (Cardinal.aleph.{0} Ordinal.omega0).ord.ToType) (· < ·) ⟨_, htype n⟩
  have hs : ∀ j, ∃ n, j < s n := by
    intro j
    obtain ⟨a, ha, hja⟩ :=
      (Cardinal.isNormal_aleph.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).1
        (Cardinal.card_typein_toType_lt _ j)
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    refine ⟨n, (Ordinal.typein_lt_typein (α := _) (· < ·)).1 ?_⟩
    rw [Ordinal.typein_enum, Cardinal.lt_ord]
    exact hja
  obtain ⟨Y, Z, f, c, hnp⟩ := key _ s hs
  have hle : Cardinal.aleph.{0} 1 ≤ Cardinal.aleph.{0} Ordinal.omega0 :=
    Cardinal.aleph_le_aleph.2 Ordinal.one_lt_omega0.le
  refine ⟨h1, hle, fun hreg ↦ ?_, fun h ↦ hnp (h _ hle f c)⟩
  have : Fact (Cardinal.aleph.{0} Ordinal.omega0).IsRegular := ⟨hreg⟩
  exact hnp (h1 _ hle f c)

end HomotopicalAlgebra
