/-
A-infinity modules over differential graded categories from ones over algebras.
-/
import Canon.Lemmas.ChainFactorization.DGCategoryModule
import Canon.Lemmas.FieldTheoryResults.BlobAction.Transfer
import Canon.StatementNotions.CoherentAction

/-!
# Pulling A∞ modules back to differential graded categories

Let the morphisms of a differential graded category be sent to a differential graded algebra `A`,
compatibly with composition.  Then every A∞ module over `A` gives one over the category, on any
complexes that are isomorphic to the given one.

## Main definitions

* `ChainFactorization.AInfinityModule.pullBack`: the module over the category.

## Main results

* `PLBlob.IsCoherentAction.pullBack`: a coherent action of `A` gives a coherent action of the
  category.
-/

open CategoryTheory MonoidalCategory DirectSum FieldTheoryResults.BlobAction
open scoped MonObj

universe w v u

noncomputable section

namespace ChainFactorization

/-- Leaving out an inner object of a string of morphisms multiplies the values of a multiplicative
function at the two morphisms there. -/
theorem apply_map_succAbove {C : Type u} [Category.{v} C] {M : Type w} (mul : M → M → M) {j : ℕ}
    (X : Fin (j + 2) → C) (g : ∀ u v, (X u ⟶ X v) → M)
    (hg : ∀ {u v w} (f : X u ⟶ X v) (f' : X v ⟶ X w), g u w (f ≫ f') = mul (g u v f) (g v w f'))
    (a : ∀ i : Fin (j + 1), X i.castSucc ⟶ X i.succ) (i k : Fin j)
    (h : i.succ.castSucc.succAbove k.castSucc ≤ i.succ.castSucc.succAbove k.succ) :
    g _ _ ((ComposableArrows.mkOfObjOfMapSucc X a).map (homOfLE h)) =
      Fin.contractNth i.castSucc mul (fun l => g _ _ (a l)) k := by
  have hF {u v : Fin (j + 2)} (h : u ≤ v) (l : Fin (j + 1)) (hu : u = l.castSucc)
      (hv : v = l.succ) :
      g u v ((ComposableArrows.mkOfObjOfMapSucc X a).map (homOfLE h)) = g _ _ (a l) := by
    subst hu hv
    exact congrArg _ (ComposableArrows.mkOfObjOfMapSucc_map_succ X a l l.isLt)
  rcases lt_trichotomy k i with hk | rfl | hk
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hk]
    refine hF _ _ (Fin.succAbove_of_castSucc_lt _ _ ?_) (Fin.succAbove_of_castSucc_lt _ _ ?_)
    · exact Fin.lt_def.2 (Nat.lt_succ_of_lt hk)
    · exact Fin.lt_def.2 (Nat.succ_lt_succ hk)
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    have h₁ : k.castSucc.castSucc ≤ k.succ.castSucc := Fin.le_def.2 (Nat.le_succ _)
    have h₂ : k.succ.castSucc ≤ k.succ.succ := Fin.le_def.2 (Nat.le_succ _)
    have e {u v : Fin (j + 2)} (h : u ≤ v) (hu : u = k.castSucc.castSucc) (hv : v = k.succ.succ) :
        g u v ((ComposableArrows.mkOfObjOfMapSucc X a).map (homOfLE h)) =
          mul (g _ _ (a k.castSucc)) (g _ _ (a k.succ)) := by
      subst hu hv
      exact (congrArg (g _ _) ((ComposableArrows.mkOfObjOfMapSucc X a).map_comp (homOfLE h₁)
        (homOfLE h₂))).trans ((hg _ _).trans (congrArg₂ mul (hF h₁ _ rfl rfl) (hF h₂ _ rfl rfl)))
    exact e h (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (Nat.lt_succ_self _)))
      (Fin.succAbove_of_le_castSucc _ _ le_rfl)
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hk]
    refine hF _ _ ((Fin.succAbove_of_le_castSucc _ _ ?_).trans (Fin.castSucc_succ _).symm)
      (Fin.succAbove_of_le_castSucc _ _ ?_)
    · exact Fin.le_def.2 hk
    · exact Fin.le_def.2 (Nat.succ_le_succ hk.le)

variable {R : Type u} [CommRing R]

theorem totalMap_totalMap_of_comp_eq_id {X Y : ChainComplex (ModuleCat.{u} R) ℕ} {f : X ⟶ Y}
    {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) (x : totalModule X) : totalMap g (totalMap f x) = x := by
  suffices e : totalMap g ∘ₗ totalMap f = LinearMap.id from congr($e x)
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
  change totalMap g (totalMap f (lof R ℕ _ p y)) = lof R ℕ _ p y
  rw [totalMap_lof, totalMap_lof]
  exact congrArg (lof R ℕ _ p) congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f $h p) y)

variable {C : Type v}
  [EnrichedCategory (ChainComplex (ModuleCat.{u} R) ℕ) C]
  {A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)}
  {Φ : ∀ X Y : C, (X ⟶[ChainComplex (ModuleCat.{u} R) ℕ] Y) ⟶ A.X}
  (hΦ : ∀ X Y Z, eComp (ChainComplex (ModuleCat.{u} R) ℕ) X Y Z ≫ Φ X Z =
    (Φ X Y ⊗ₘ Φ Y Z) ≫ μ[A.X])

include hΦ

theorem totalMap_totalComp {X Y Z : C} (f : DGCategory.TotalHom R X Y)
    (g : DGCategory.TotalHom R Y Z) :
    totalMap (Φ X Z) (DGCategory.totalComp R X Y Z f g) =
      totalMul A (totalMap (Φ X Y) f) (totalMap (Φ Y Z) g) := by
  suffices h : (DGCategory.totalComp R X Y Z).compr₂ (totalMap (Φ X Z)) =
      (totalMul A).compl₁₂ (totalMap (Φ X Y)) (totalMap (Φ Y Z)) from congr($h f g)
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x =>
    DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
  change totalMap (Φ X Z) (DGCategory.totalComp R X Y Z (lof R ℕ _ p x) (lof R ℕ _ q y)) =
    totalMul A (totalMap (Φ X Y) (lof R ℕ _ p x)) (totalMap (Φ Y Z) (lof R ℕ _ q y))
  rw [totalPairing_lof _ rfl, totalMap_lof, totalMap_lof, totalMap_lof, totalMul_eq_totalPairing,
    totalPairing_lof _ rfl, ← pairing_comp, hΦ, pairing_tensorHom]

variable {B₀ : ChainComplex (ModuleCat.{u} R) ℕ} {B : C → ChainComplex (ModuleCat.{u} R) ℕ}

/-- The A∞ module over a category that an A∞ module over an algebra gives. -/
def AInfinityModule.pullBack (m : AInfinityModule A B₀) (ψ : ∀ X, B₀ ≅ B X) :
    DGCategory.AInfinityModule R B where
  op {n} X {x y} _ _ :=
    (LinearMap.lcomp R _ (totalMap (ψ y).inv) ∘ₗ
      LinearMap.llcomp R _ _ _ (totalMap (ψ x).hom)).compMultilinearMap
        ((m.op n).compLinearMap fun _ => totalMap (Φ _ _))
  degree {n} X p a b y := by
    have e : (fun i => totalMap (Φ _ _) (lof R ℕ _ (p i) (a i))) =
        fun i => lof R ℕ (fun n => A.X.X n) (p i) ((Φ _ _).f (p i) (a i)) :=
      funext fun i => totalMap_lof _ _
    obtain ⟨z, hz⟩ := m.degree n p (fun i => (Φ _ _).f (p i) (a i)) b
      ((ψ (X (Fin.last n))).inv.f b y)
    refine ⟨(ψ (X 0)).hom.f _ z, ?_⟩
    rw [← totalMap_lof, hz, ← totalMap_lof, ← e]
    rfl
  op_zero x := by
    refine LinearMap.ext fun y => ?_
    change totalMap (ψ x).hom (m.op 0 _ (totalMap (ψ x).inv y)) = _
    rw [(congrArg (m.op 0) (Subsingleton.elim _ _)).trans m.op_zero, totalD_totalMap,
      totalMap_totalMap_of_comp_eq_id (ψ x).inv_hom_id]
  relation {j} X p a ha y := by
    have key := congrArg (totalMap (ψ (X 0)).hom) (m.relation j p
      (fun i => totalMap (Φ _ _) (a i)) (fun i => by
        obtain ⟨x, hx⟩ := ha i
        exact ⟨(Φ _ _).f (p i) x, by rw [← hx, totalMap_lof]⟩)
      (totalMap (ψ (X (Fin.last (j + 1)))).inv y))
    rw [map_zero, map_add, map_add, map_smul, map_sum, map_sum, map_sum] at key
    refine Eq.trans ?_ key
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul]
        exact congrArg (fun z => _ • totalMap _ (m.op r _ z))
          (totalMap_totalMap_of_comp_eq_id (ψ _).hom_inv_id _)
      · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [map_smul]
        refine congrArg (fun z => _ • totalMap _ (m.op (j + 1) z _)) (funext fun l => ?_)
        rw [totalD_totalMap]
        exact Function.apply_update (fun l => totalMap (Φ _ _)) a i _ l
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      exact congrArg (fun z => _ • totalMap _ (m.op j z _)) (funext fun k =>
        apply_map_succAbove (C := DGCategory.TotalCategory R C) (totalMul A · ·) X
          (fun _ _ => totalMap (Φ _ _)) (totalMap_totalComp hΦ) a i k _)

/-- A coherent action of an algebra gives a coherent action of a category whose morphisms are sent
to the algebra, compatibly with composition. -/
theorem _root_.PLBlob.IsCoherentAction.pullBack {e : A.X ⊗ B₀ ⟶ B₀} (h : PLBlob.IsCoherentAction e)
    (ψ : ∀ X, B₀ ≅ B X) :
    DGCategory.IsCoherentAction fun X Y => (Φ X Y ⊗ₘ (ψ Y).inv) ≫ e ≫ (ψ X).hom := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m.pullBack hΦ ψ, fun X Y p q a b => ?_⟩
  have key := congrArg (totalMap (ψ X).hom) (hm p q ((Φ X Y).f p a) ((ψ Y).inv.f q b))
  rw [totalMap_lof, ← totalMap_lof (ψ Y).inv] at key
  refine Eq.trans (congrArg (fun z => totalMap _ (m.op 1 z _)) (funext fun i => ?_)) (key.trans ?_)
  · obtain rfl := Subsingleton.elim 0 i
    exact totalMap_lof _ _
  · exact congrArg (lof R ℕ _ _) (pairing_tensorHom (Φ X Y) (ψ Y).inv (e ≫ (ψ X).hom) rfl a b).symm

end ChainFactorization

end
