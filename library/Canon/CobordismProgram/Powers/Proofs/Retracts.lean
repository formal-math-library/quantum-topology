import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.Lemmas.HigherCat.CoherentPairing

/-!
# Essential constancy passes to retracts

A homotopy between two maps of diagrams, given as a natural pairing with the interval, gives
homotopic restrictions of coherent transformations.  So if `A` is a retract of `B` up to such a
homotopy and the symmetric monoidal functors out of `B` form an `∞`-groupoid, so do those out of
`A`.

## Main results

* `CobordismProgram.Powers.homotopyClass_precomp_eq_of_pairing`
* `CobordismProgram.Powers.isEssentiallyConstant_symmMonoidalFun_of_retract`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram.Powers

section Pairing

variable {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{0}} (C : D ⥤ SSet.{0})
  (ι : ∀ d, F.obj d ⊗ (Δ[1] : SSet.{0}) ⟶ F'.obj d)
  (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ Δ[1] ≫ ι d' = ι d ≫ F'.map f)

/-- The restriction along a pairing at a vertex of the interval is restriction along that
end. -/
theorem comp_pair_eq_precomp {α : F ⟶ F'}
    {e : coherentNat F' C ⟶ coherentNat F' C ⊗ (Δ[1] : SSet.{0})}
    (j : Fin 2) (he : ∀ L φ, e.app L φ = (φ, SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const L.unop ⦋1⦌ j)))
    (h : ∀ d L (x : (F.obj d).obj L), (ι d).app L (x, SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const L.unop ⦋1⦌ j)) = (α.app d).app L x) :
    e ≫ coherentNat.pair ι hι C = coherentNat.precomp α C := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun φ => ?_
  refine (congrArg ((coherentNat.pair ι hι C).app L) (he L φ)).trans (Subtype.ext ?_)
  funext m σ
  refine congrArg (· ≫ φ.1 m σ) ?_
  refine SSet.hom_ext fun c => ?_
  ext x
  refine Prod.ext ?_ ?_
  swap
  · rfl
  refine Eq.trans ?_ (h σ.left c x.1)
  exact congrArg ((ι σ.left).app c) (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ rfl)))

include hι in
/-- Maps of diagrams that are the ends of a natural pairing with the interval restrict coherent
transformations homotopically. -/
theorem homotopyClass_precomp_eq_of_pairing {α β : F ⟶ F'}
    (h₀ : ∀ d, SSet.ι₀ ≫ ι d = α.app d) (h₁ : ∀ d, SSet.ι₁ ≫ ι d = β.app d) :
    HomotopyClass.mk (coherentNat.precomp α C) = HomotopyClass.mk (coherentNat.precomp β C) := by
  have end₀ : ∀ {K : SSet.{0}} L (x : K.obj L), (SSet.ι₀ (X := K)).app L x =
      (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 0)) :=
    fun L x => rfl
  have end₁ : ∀ {K : SSet.{0}} L (x : K.obj L), (SSet.ι₁ (X := K)).app L x =
      (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 1)) :=
    fun L x => rfl
  exact HomotopyClass.mk_eq_of_homotopy
    { h := coherentNat.pair ι hι C
      h₀ := comp_pair_eq_precomp C ι hι 0 end₀ fun d L x =>
        (congrArg ((ι d).app L) (end₀ L x).symm).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (h₀ d) L) x)
      h₁ := comp_pair_eq_precomp C ι hι 1 end₁ fun d L x =>
        (congrArg ((ι d).app L) (end₁ L x).symm).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ d) L) x)
      rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }

end Pairing

/-- A retract up to homotopy of a weak equivalence is one. -/
theorem isWeakEquivalence_of_retract {X Y X' Y' : SSet.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {s : X ⟶ X'} {r : X' ⟶ X} {s' : Y ⟶ Y'} {r' : Y' ⟶ Y} (hg : IsWeakEquivalence g)
    (hs : f ≫ s' = s ≫ g) (hr : g ≫ r' = r ≫ f)
    (hX : HomotopyClass.mk (s ≫ r) = HomotopyClass.mk (𝟙 X))
    (hY : HomotopyClass.mk (s' ≫ r') = HomotopyClass.mk (𝟙 Y)) : IsWeakEquivalence f := by
  intro W _
  have pre : ∀ {A B D : SSet.{0}} (u : A ⟶ B) (v : B ⟶ D) (z : HomotopyClass D W),
      HomotopyClass.precomp u W (HomotopyClass.precomp v W z) =
        HomotopyClass.precomp (u ≫ v) W z := fun u v z => by
    induction z using Quot.ind with
    | mk h => exact congrArg HomotopyClass.mk (Category.assoc u v h).symm
  have hid : ∀ {A : SSet.{0}} {u : A ⟶ A} (z : HomotopyClass A W),
      HomotopyClass.mk u = HomotopyClass.mk (𝟙 A) → HomotopyClass.precomp u W z = z :=
    fun z hu => Quot.inductionOn z fun h => (HomotopyClass.mk_comp_congr_left hu h).trans
      (congrArg HomotopyClass.mk (Category.id_comp h))
  refine ⟨fun y z e => ?_, fun x => ?_⟩
  · have := (hg W).1 (a₁ := HomotopyClass.precomp r' W y) (a₂ := HomotopyClass.precomp r' W z)
      (by rw [pre, pre, hr, ← pre, ← pre, e])
    rw [← hid y hY, ← hid z hY, ← pre, ← pre, this]
  · obtain ⟨w, hw⟩ := (hg W).2 (HomotopyClass.precomp r W x)
    exact ⟨HomotopyClass.precomp s' W w, by rw [pre, hs, ← pre, hw, pre, hid x hX]⟩

variable {N : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} (i : A ⟶ B) (r : B ⟶ A)
  (j : ∀ (m : SegalGamma) (K : (Fin N → SimplexCategory)ᵒᵖ),
    (A.obj m).obj K ⊗ (Δ[1] : SSet.{0}) ⟶ (A.obj m).obj K)
  (hmap : ∀ (m : SegalGamma) (K K' : (Fin N → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
    (A.obj m).map g ▷ Δ[1] ≫ j m K' = j m K ≫ (A.obj m).map g)
  (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin N → SimplexCategory)ᵒᵖ),
    (A.map f).app K ▷ Δ[1] ≫ j m' K = j m K ≫ (A.map f).app K)

include hmap happ in
/-- **Retracts.** If `A` is a retract of `B` up to a natural homotopy and the symmetric monoidal
functors out of `B` into a target form an `∞`-groupoid, so do those out of `A`. -/
theorem isEssentiallyConstant_symmMonoidalFun_of_retract
    (h₀ : ∀ m K, SSet.ι₀ ≫ j m K = ((i ≫ r).app m).app K)
    (h₁ : ∀ m K, SSet.ι₁ ≫ j m K = 𝟙 _)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hB : IsEssentiallyConstant (symmMonoidalFun B C)) :
    IsEssentiallyConstant (symmMonoidalFun A C) := by
  intro k
  let R : (Fin N → SimplexCategory) → CobordismLow.Powers.Diagram N := fun l =>
    CobordismLow.Powers.cellDiagram l
  let G := Functor.uncurry.obj C
  let hom : ∀ {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}, (A ⟶ B) → ∀ l,
      Functor.uncurry.obj A ⊗ R l ⟶ Functor.uncurry.obj B ⊗ R l := fun f l =>
    Functor.uncurry.map f ▷ R l
  have comm : ∀ {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} (f : A ⟶ B) {l l'}
      (T : R l ⟶ R l'),
      coherentNat.precomp (hom f l') G ≫ coherentNat.precomp (_ ◁ T) G =
        coherentNat.precomp (_ ◁ T) G ≫ coherentNat.precomp (hom f l) G := fun f l l' T => by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp]
    exact congrArg (coherentNat.precomp · G) (whisker_exchange _ _)
  have ret : ∀ l, HomotopyClass.mk (coherentNat.precomp (hom r l) G ≫
      coherentNat.precomp (hom i l) G) = HomotopyClass.mk (𝟙 _) := fun l => by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_id]
    let ι : ∀ d, (Functor.uncurry.obj A ⊗ R l).obj d ⊗ (Δ[1] : SSet.{0}) ⟶
        (Functor.uncurry.obj A ⊗ R l).obj d :=
      pairKeep (F := Functor.uncurry.obj A) (F' := Functor.uncurry.obj A) (R l)
        fun d => j d.1 d.2
    refine homotopyClass_precomp_eq_of_pairing G ι
      (pairKeep_natural (R l) (symmMonoidalFun.pairing_natural hmap happ))
      (fun d => ?_) fun d => ?_
    · ext c x
      refine Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₀ d.1 d.2) c) x.1
      · rfl
    · ext c x
      refine Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ d.1 d.2) c) x.1
      · rfl
  exact isWeakEquivalence_of_retract (hB k) (comm r _).symm (comm i _).symm (ret _) (ret _)

end CobordismProgram.Powers
