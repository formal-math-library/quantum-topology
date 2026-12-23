import Canon.Bridge.Proofs.InfinityCat.Sifted.RepresentableCoproducts

/-!
# Free objects on a coproduct

Let `η s : V s ⟶ U (x s)` and `η₀ : W ⟶ U y` be universal arrows for `U`, let edges `l s` exhibit
`W` as a coproduct of the `V s` for all families of arrows, and let edges `i s : x s ⟶ y` be
compatible with these.  Then the `i s` exhibit `y` as a coproduct of the `x s`: a functor with
universal arrows carries coproducts to coproducts.

See more: Lurie, *Higher topos theory*, Proposition 5.2.3.5.

## Main results

* `InfinityCat.IsUniversalArrow.exists_unique_family_of_coproduct`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite

noncomputable section

namespace InfinityCat

variable {B D : SSet.{u}} [Quasicategory B] [Quasicategory D] {U : B ⟶ D} {I : Type u}
  {x : I → B _⦋0⦌} {y : B _⦋0⦌} {V : I → D _⦋0⦌} {W : D _⦋0⦌}

/-- Families out of the free object on a coproduct are tuples of families out of the free objects
on the summands. -/
theorem IsUniversalArrow.exists_unique_family_of_coproduct
    {η₀ : SSet.Edge W (U.app _ y)} (hη₀ : IsUniversalArrow U η₀)
    {η : ∀ s, SSet.Edge (V s) (U.app _ (x s))} (hη : ∀ s, IsUniversalArrow U (η s))
    (i : ∀ s, SSet.Edge (x s) y) (l : ∀ s, SSet.Edge (V s) W)
    (hl : ∀ s, homotopyHom (l s) ≫ homotopyHom η₀ =
      homotopyHom (η s) ≫ homotopyHom ((i s).map U))
    (M : SSet.{u}) {z : B _⦋0⦌}
    (hW : ∀ v : ∀ s, Truncated.HomotopyCategory.mk
          (V := (truncation 2).obj (SimplicialCategory.sHom M D))
          (MapEdge.mapVertex (SSet.const (V s))) ⟶
        Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const (U.app _ z))),
      ∃! m, ∀ s, constCls M (l s) ≫ m = v s)
    (v : ∀ s, M ⟶ SSet.mapSpace B (x s) z) :
    ∃ v₀ : M ⟶ SSet.mapSpace B y z,
      (∀ s, constCls M (i s) ≫ MapSpace.cls v₀ = MapSpace.cls (v s)) ∧
      ∀ w : M ⟶ SSet.mapSpace B y z,
        (∀ s, constCls M (i s) ≫ MapSpace.cls w = MapSpace.cls (v s)) →
          MapSpace.cls w = MapSpace.cls v₀ := by
  -- composition with a leg becomes composition with its image under `U`
  have key : ∀ s {ψ : M ⟶ SSet.mapSpace B y z} {χ : M ⟶ SSet.mapSpace B (x s) z},
      constCls M (i s) ≫ MapSpace.cls ψ = MapSpace.cls χ →
        constCls M (l s) ≫ (edgeCls η₀ M ≫ imageCls U ψ) = edgeCls (η s) M ≫ imageCls U χ := by
    intro s ψ χ h
    have h₁ : constCls M ((i s).map U) ≫ imageCls U ψ = imageCls U χ :=
      MapEdge.cls_comp_cls_map h U (constEdge_comp M _ U) rfl rfl _ _ _ _ _ _
    obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (homotopyHom (l s) ≫ homotopyHom η₀)
    obtain ⟨a⟩ := (TwoCells.nonempty_compStruct_iff (l s) η₀ d).2 hd.symm
    obtain ⟨b⟩ := (TwoCells.nonempty_compStruct_iff (η s) ((i s).map U) d).2
      ((hl s).symm.trans hd.symm)
    calc constCls M (l s) ≫ (edgeCls η₀ M ≫ imageCls U ψ)
        = (constCls M (l s) ≫ constCls M η₀) ≫ imageCls U ψ := (Category.assoc _ _ _).symm
      _ = (constCls M (η s) ≫ constCls M ((i s).map U)) ≫ imageCls U ψ := by
        rw [constCls_comp a, constCls_comp b]
      _ = _ := by
        rw [Category.assoc, h₁]
        rfl
  obtain ⟨m, hm, hu⟩ := hW fun s => edgeCls (η s) M ≫ imageCls U (v s)
  obtain ⟨ψ, hψ⟩ := (hη₀.exists_transport M z).2 m
  refine ⟨ψ, fun s => ?_, fun w hw => ?_⟩
  · obtain ⟨g, g₀, g₁, hg⟩ := MapEdge.exists_cls_eq (constCls M (i s) ≫ MapSpace.cls ψ)
    obtain ⟨χ, rfl⟩ := MapSpace.exists_family_eq g g₀ g₁
    refine hg.symm.trans ((((hη s).exists_transport M z).1 χ (v s)).1 ?_)
    rw [← key s hg.symm, hψ]
    exact hm s
  · refine ((hη₀.exists_transport M z).1 w ψ).1 ((hu _ fun s => ?_).trans hψ.symm)
    exact key s (hw s)

end InfinityCat

end
