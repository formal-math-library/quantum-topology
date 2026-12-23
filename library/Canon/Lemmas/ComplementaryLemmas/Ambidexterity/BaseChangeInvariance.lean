import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.BeckChevalleyIso
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.EdgeSquarePasting
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.StageMonotone

/-!
# Base change of the units of ambidexterity

Let `D` and `D'` be two choices of adjunctions and kernel pairs for a Beck–Chevalley fibration over
a quasicategory, and let `f'` be a pullback of `f`.  If the recursion of `D` gives a unit for `f` at
a stage, then the recursion of `D'` gives one for `f'` at the same stage, and the two units
correspond under the pullback square.

## Main definitions

* `ComplementaryLemmas.EdgeSquare.pushIso`: the isomorphism `v^* f_! ≅ f'_! u^*` of a pullback square.

## Main results

* `ComplementaryLemmas.exists_unitAux`: the unit of a pullback.
* `ComplementaryLemmas.exists_counitOfDiag`: the counit that the unit of the diagonal gives.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatInvariance (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- The inverse mate of an isomorphism is an isomorphism if a unit and a counit are. -/
theorem isIso_mateEquiv_symm {B : Type*} [Bicategory B] {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
    {l₂ : c ⟶ d} {r₂ : d ⟶ c} {g : a ⟶ c} {h : b ⟶ d} (A₁ : Bicategory.Adjunction l₁ r₁)
    (A₂ : Bicategory.Adjunction l₂ r₂) [IsIso A₁.unit] [IsIso A₂.counit] (β : r₁ ≫ g ≅ h ≫ r₂) :
    IsIso ((mateEquiv A₁ A₂).symm β.hom) := by
  rw [Bicategory.mateEquiv_symm_apply, Adjunction.homEquiv₂_symm_apply,
    Adjunction.homEquiv₁_symm_apply]
  infer_instance

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q]

section Square

variable (G : ∀ ⦃x y : X _⦋0⦌⦄ (e : SSet.Edge x y), FiberAdjunction q e) {x' y' x y : X _⦋0⦌}
  {f' : SSet.Edge x' y'} {f : SSet.Edge x y} {u : SSet.Edge x' x} {v : SSet.Edge y' y}

/-- The isomorphism `f_! ≫ v^* ≅ u^* ≫ f'_!` of a pullback square. -/
noncomputable def EdgeSquare.pushIso (hq : IsBeckChevalleyFibration q) {S : EdgeSquare f' f u v}
    (hS : IsPullbackSquare S.lower S.upper) (F' : FiberAdjunction q f') (F : FiberAdjunction q f) :
    F.push ≫ (G v).pull ≅ (G u).pull ≫ F'.push :=
  haveI : IsIso ((mateEquiv F.adj F'.adj).symm (S.iso G F' F).hom) :=
    isIso_beckChevalley hq hS (isPullbackComparison_pullComp _ _ _ _)
      (isPullbackComparison_pullComp _ _ _ _)
  (asIso ((mateEquiv F.adj F'.adj).symm (S.iso G F' F).hom)).symm

/-- The two isomorphisms of a pullback square are mates. -/
theorem EdgeSquare.mateEquiv_pushIso (hq : IsBeckChevalleyFibration q) {S : EdgeSquare f' f u v}
    (hS : IsPullbackSquare S.lower S.upper) (F' : FiberAdjunction q f') (F : FiberAdjunction q f) :
    mateEquiv F.adj F'.adj (EdgeSquare.pushIso G hq hS F' F).inv = (S.iso G F' F).hom :=
  (mateEquiv F.adj F'.adj).apply_symm_apply _

end Square

/-- All squares of identities that are ends of prisms with degenerate squares have the same
isomorphism. -/
theorem EdgeSquare.iso_eq [Quasicategory X]
    {G : ∀ ⦃x y : X _⦋0⦌⦄ (e : SSet.Edge x y), FiberAdjunction q e} {x' x : X _⦋0⦌}
    {u : SSet.Edge x' x} {I₁ I₂ : EdgeSquare (.id x') (.id x) u u}
    (h₁ : IsEdgePrism (.idCompId x') (.idCompId x) (.refl u) (.refl u) I₁)
    (h₂ : IsEdgePrism (.idCompId x') (.idCompId x) (.refl u) (.refl u) I₂)
    (F' : FiberAdjunction q (.id x')) (F : FiberAdjunction q (.id x)) :
    I₂.iso G F' F = I₁.iso G F' F := by
  have k₁ := EdgeSquare.corresponds_unit G h₁ F' F
  have k₂ := EdgeSquare.corresponds_unit G h₂ F' F
  unfold Corresponds at k₁ k₂
  ext
  exact (cancel_mono (whiskerLeftIso (G u).pull (edgePullUnit F')).hom).1 (k₂.symm.trans k₁)

variable [Quasicategory X] (D D' : BaseChangeData q)

/-- If units correspond at stage `k`, then so do the counits that the units of the diagonals
give. -/
theorem exists_counitOfDiag {k : ℕ}
    (ih : ∀ {x' y' x y : X _⦋0⦌} {f' : SSet.Edge x' y'} {f : SSet.Edge x y} {u : SSet.Edge x' x}
      {v : SSet.Edge y' y} (S : EdgeSquare f' f u v) (hS : IsPullbackSquare S.lower S.upper)
      {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push} (_ : D.unitAux k f = some m),
      ∃ m', D'.unitAux k f' = some m' ∧
        Corresponds (idSquare (D.adj v).pull) (pasteIso (S.iso D.adj (D'.adj f') (D.adj f))
          (EdgeSquare.pushIso D.adj D.isBeckChevalley hS (D'.adj f') (D.adj f))) m m')
    {x' y' x y : X _⦋0⦌} {f' : SSet.Edge x' y'} {f : SSet.Edge x y} {u : SSet.Edge x' x}
    {v : SSet.Edge y' y} (S : EdgeSquare f' f u v) (hS : IsPullbackSquare S.lower S.upper)
    {m : 𝟙 _ ⟶ (D.adj (D.kernelPair f).diag).pull ≫ (D.adj (D.kernelPair f).diag).push}
    (hm : D.unitAux k (D.kernelPair f).diag = some m) :
    ∃ m', D'.unitAux k (D'.kernelPair f').diag = some m' ∧
      Corresponds (pasteIso (EdgeSquare.pushIso D.adj D.isBeckChevalley hS (D'.adj f') (D.adj f))
        (S.iso D.adj (D'.adj f') (D.adj f))) (idSquare (D.adj u).pull) (D.counitOfDiag f m)
          (D'.counitOfDiag f' m') := by
  obtain ⟨w, P₁, P₂, H, Δ, I₁, I₂, hp₁, hp₂, hd₁, hd₂, hI₁, hI₂, hpb⟩ :=
    exists_kernelPairMap S (D'.kernelPair f') (D.kernelPair f)
  obtain ⟨hP₁, hΔ⟩ := hpb hS
  obtain ⟨m', hm', hc⟩ := ih Δ hΔ hm
  have hx := isIso_unit_and_counit D.isBeckChevalley.2.1 D.isBeckChevalley.2.2.1 (D.adj (.id x))
    ⟨Edge.InvStruct.invStructId x⟩
  have hx' := isIso_unit_and_counit D.isBeckChevalley.2.1 D.isBeckChevalley.2.2.1
    (D'.adj (.id x')) ⟨Edge.InvStruct.invStructId x'⟩
  have := hx.1
  have := hx'.2
  have := isIso_mateEquiv_symm (D.adj (.id x)).adj (D'.adj (.id x')).adj
    (I₁.iso D.adj (D'.adj (.id x')) (D.adj (.id x)))
  refine ⟨m', hm', ?_⟩
  have := D.isIso_beckChevalley _ _ (D.kernelPair f).isPullback
  have := D'.isIso_beckChevalley _ _ (D'.kernelPair f').isPullback
  have k₂ := hd₂.corresponds_of D.adj (D.isPullbackComparison_comp _)
    (D'.isPullbackComparison_comp _)
  rw [EdgeSquare.iso_eq hI₁ hI₂] at k₂
  refine Corresponds.counitOfDiagonal (EdgeSquare.mateEquiv_pushIso D.adj D.isBeckChevalley hS _ _)
    (EdgeSquare.mateEquiv_pushIso D.adj D.isBeckChevalley hP₁ _ _)
    (EdgeSquare.mateEquiv_pushIso D.adj D.isBeckChevalley hΔ _ _)
    (si := (asIso ((Bicategory.mateEquiv (D.adj (.id x)).adj (D'.adj (.id x')).adj).symm
      (I₁.iso D.adj (D'.adj (.id x')) (D.adj (.id x))).hom)).symm)
    ((Bicategory.mateEquiv _ _).apply_symm_apply _)
    (hp₁.corresponds_of D.adj (D.isPullbackComparison_comp _) (D'.isPullbackComparison_comp _))
    (hp₂.corresponds_of D.adj (D.isPullbackComparison_comp _) (D'.isPullbackComparison_comp _))
    (hd₁.corresponds_of D.adj (D.isPullbackComparison_comp _) (D'.isPullbackComparison_comp _))
    k₂ ?_ hc
  rw [(D.isPullbackUnit_pullId x).unique (isPullbackUnit_pullUnit _),
    (D'.isPullbackUnit_pullId x').unique (isPullbackUnit_pullUnit _)]
  exact EdgeSquare.corresponds_unit D.adj hI₁ _ _

/-- **The unit of a pullback**: if `D` gives a unit for `f` at a stage, then `D'` gives one for
every pullback of `f` at the same stage, and the two correspond. -/
theorem exists_unitAux (k : ℕ) : ∀ {x' y' x y : X _⦋0⦌} {f' : SSet.Edge x' y'} {f : SSet.Edge x y}
    {u : SSet.Edge x' x} {v : SSet.Edge y' y} (S : EdgeSquare f' f u v)
    (hS : IsPullbackSquare S.lower S.upper) {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push}
    (_ : D.unitAux k f = some m), ∃ m', D'.unitAux k f' = some m' ∧
      Corresponds (idSquare (D.adj v).pull) (pasteIso (S.iso D.adj (D'.adj f') (D.adj f))
        (EdgeSquare.pushIso D.adj D.isBeckChevalley hS (D'.adj f') (D.adj f))) m m' := by
  induction k with
  | zero =>
    intro x' y' x y f' f u v S hS m hm
    by_cases h : Nonempty (SSet.Edge.InvStruct f)
    · have h' := nonempty_invStruct_of_isPullbackSquare hS h
      have := D.isIso_counit f h
      have := D'.isIso_counit f' h'
      have e : D.unitAux 0 f = some (CategoryTheory.inv (D.adj f).adj.counit) := dif_pos h
      obtain rfl := Option.some.inj (e.symm.trans hm)
      refine ⟨CategoryTheory.inv (D'.adj f').adj.counit, dif_pos h', ?_⟩
      exact (Corresponds.counit
        (EdgeSquare.mateEquiv_pushIso D.adj D.isBeckChevalley hS _ _)).isIso_inv
    · have e : D.unitAux 0 f = none := dif_neg h
      exact absurd (e.symm.trans hm) (by simp)
  | succ k ih =>
    have transfer : ∀ {x y : X _⦋0⦌} {f : SSet.Edge x y}, D.HasCounit (D.unitAux k) f →
        D'.HasCounit (D'.unitAux k) f := by
      rintro x y f ⟨n, hn, A, hA⟩
      obtain ⟨n', hn', hc⟩ :=
        exists_counitOfDiag D D' ih (.const f) (EdgeSquare.isPullbackSquare_const f) hn
      rw [← hA] at hc
      exact ⟨n', hn', Corresponds.exists_adjunction A (D.pullId y) (D.pullId x) hc⟩
    intro x' y' x y f' f u v S hS m hm
    have hf := isAmbiStep_of_unitAux hm
    obtain ⟨A, n, rfl, hn, hA⟩ := exists_adjunction_of_unitAux D k f hm
    have hf' : D'.IsAmbiStep (D'.unitAux k) f' := by
      refine ⟨transfer (hf.2 _ _ hS), fun x'' y'' f'' g g'' h τ₁ τ₂ hσ => transfer ?_⟩
      obtain ⟨_, _, R, hR⟩ := EdgeSquare.exists_comp (T := ⟨h, τ₁, τ₂⟩) hσ hS
      exact hf.2 _ _ hR
    have e : D'.unitAux (k + 1) f' =
        some (Classical.choose (Classical.choose_spec hf'.1).2).unit := dif_pos hf'
    obtain ⟨A', n', hA₁, hn', hA₂⟩ := exists_adjunction_of_unitAux D' k f' e
    refine ⟨_, e, ?_⟩
    obtain ⟨n'', hn'', hc⟩ := exists_counitOfDiag D D' ih S hS hn
    obtain rfl := Option.some.inj (hn''.symm.trans hn')
    rw [← hA, ← hA₂] at hc
    rw [← hA₁]
    exact Corresponds.unit (Corresponds.mateEquiv_of_counit hc)

section Pullback

variable {D D'} {x' y' x y : X _⦋0⦌} {f' : SSet.Edge x' y'} {f : SSet.Edge x y}
  {u : SSet.Edge x' x} {v : SSet.Edge y' y} (S : EdgeSquare f' f u v)
  (hS : IsPullbackSquare S.lower S.upper)

include hS in
/-- Pullbacks of weakly ambidextrous morphisms are weakly ambidextrous. -/
theorem isWeaklyAmbidextrous_of_isPullbackSquare (hf : D.IsWeaklyAmbidextrous f) :
    D'.IsWeaklyAmbidextrous f' := by
  obtain ⟨n, hn, h⟩ := hf
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨m, hm, -⟩ := Option.map_eq_some_iff.1 hν
  obtain ⟨m', hm', -⟩ := exists_counitOfDiag D D' (exists_unitAux D D' _) S hS hm
  exact ⟨n, hn, Option.isSome_iff_exists.2 ⟨_, Option.map_eq_some_iff.2 ⟨m', hm', rfl⟩⟩⟩

/-- **Base change of `ν_f`**: the transformations of `f` and of a pullback of `f` correspond. -/
theorem corresponds_nu (hf : D.IsWeaklyAmbidextrous f) (hf' : D'.IsWeaklyAmbidextrous f') :
    Corresponds (pasteIso (EdgeSquare.pushIso D.adj D.isBeckChevalley hS (D'.adj f') (D.adj f))
      (S.iso D.adj (D'.adj f') (D.adj f))) (idSquare (D.adj u).pull) (D.nu f hf)
        (D'.nu f' hf') := by
  obtain ⟨n, hn, h⟩ := id hf
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hν
  obtain ⟨m', hm', hc⟩ := exists_counitOfDiag D D' (exists_unitAux D D' _) S hS hm
  rw [nu_eq_of_counitAux D hν hf,
    nu_eq_of_counitAux D' (Option.map_eq_some_iff.2 ⟨m', hm', rfl⟩) hf']
  exact hc

end Pullback

section Ambidextrous

variable {D D' : BaseChange q} {x' y' x y : X _⦋0⦌} {f' : SSet.Edge x' y'} {f : SSet.Edge x y}
  {u : SSet.Edge x' x} {v : SSet.Edge y' y} (S : EdgeSquare f' f u v)
  (hS : IsPullbackSquare S.lower S.upper)

include hS in
/-- Pullbacks of `n`-ambidextrous morphisms are `n`-ambidextrous. -/
theorem isNAmbidextrous_of_isPullbackSquare {n : ℤ} (hf : D.IsNAmbidextrous n f) :
    D'.IsNAmbidextrous n f' := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hf.2
  obtain ⟨m', hm', -⟩ := exists_unitAux D.toBaseChangeData D'.toBaseChangeData _ S hS hm
  exact ⟨hf.1, Option.isSome_iff_exists.2 ⟨m', hm'⟩⟩

/-- **Base change of `μ_f`**: the units of `f` and of a pullback of `f` correspond. -/
theorem corresponds_mu (hf : D.IsAmbidextrous f) (hf' : D'.IsAmbidextrous f') :
    Corresponds (idSquare (D.adj v).pull) (pasteIso (S.iso D.adj (D'.adj f') (D.adj f))
      (EdgeSquare.pushIso D.adj D.isBeckChevalley hS (D'.adj f') (D.adj f))) (D.mu f hf)
        (D'.mu f' hf') := by
  obtain ⟨n, -, h⟩ := id hf
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨m', hm', hc⟩ := exists_unitAux D.toBaseChangeData D'.toBaseChangeData _ S hS hm
  rw [mu_eq_of_unitAux D hm hf, mu_eq_of_unitAux D' hm' hf']
  exact hc

end Ambidextrous

end ComplementaryLemmas
