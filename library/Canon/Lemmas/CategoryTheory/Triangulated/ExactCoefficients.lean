import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Exact coefficients of operators with adjoints

Let `V i` be triangulated endofunctors of a triangulated category with a t-structure, closed under
composition, and such that every one has a left adjoint among them.  The *coefficient of degree `n`*
of an object `M` is the group of maps from a fixed object `y` to `M⟦n⟧`.  We consider objects for
which these coefficients are in degree zero for `M` in the heart, and show that the same holds for
the coefficients of `V i M`, if objects in one degree without coefficients in this degree have none.

## Main results

* `CategoryTheory.Triangulated.noMaps_of_ge`: coefficients of coconnective objects.
* `CategoryTheory.Triangulated.noMaps_truncation`: truncations of objects without coefficients.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]

/-- There are only zero maps of degree `n` from `y` to `M`. -/
def NoMaps (y M : C) (n : ℤ) : Prop :=
  ∀ f : y ⟶ M⟦n⟧, f = 0

namespace NoMaps

variable {y : C} {n : ℤ}

theorem of_iso {M N : C} (e : M ≅ N) (h : NoMaps y M n) : NoMaps y N n := fun f => by
  rw [← cancel_mono ((e.symm.hom)⟦n⟧' ), h (f ≫ _), zero_comp]

theorem comp_eq_zero {K G L : C} (hG : NoMaps y G n) {p : K ⟶ G} {q : G ⟶ L} {e : K ⟶ L}
    (h : p ≫ q = e) (g : y ⟶ K⟦n⟧) : g ≫ e⟦n⟧' = 0 := by
  rw [← h, Functor.map_comp, ← Category.assoc, hG (g ≫ _), zero_comp]

/-- Maps of degree one more. -/
theorem shift {M : C} (h : NoMaps y M (n + 1)) (f : y ⟶ (M⟦n⟧)⟦(1 : ℤ)⟧) : f = 0 := by
  rw [← cancel_mono ((shiftFunctorAdd C n 1).inv.app M), h (f ≫ _), zero_comp]

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {T : Triangle C} (hT : T ∈ distTriang C)
include hT

theorem exists_eq_comp (h₃ : NoMaps y T.obj₃ n) (f : y ⟶ T.obj₂⟦n⟧) :
    ∃ g : y ⟶ T.obj₁⟦n⟧, f = g ≫ T.mor₁⟦n⟧' := by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished _ hT n) f (h₃ _)
  refine ⟨(n.negOnePow : ℤ) • g, hg.trans ?_⟩
  exact (Preadditive.comp_zsmul ..).trans (Preadditive.zsmul_comp ..).symm

theorem obj₂ (h₁ : NoMaps y T.obj₁ n) (h₃ : NoMaps y T.obj₃ n) : NoMaps y T.obj₂ n := fun f => by
  obtain ⟨g, rfl⟩ := h₃.exists_eq_comp hT f
  rw [h₁ g, zero_comp]

theorem obj₁ (h₃ : NoMaps y T.obj₃ n) (h₂ : NoMaps y T.obj₂ (n + 1)) :
    NoMaps y T.obj₁ (n + 1) := fun f => by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ (Triangle.shift_distinguished _ hT n)
    (f ≫ (shiftFunctorAdd C n 1).hom.app _) (h₂.shift _)
  rw [← cancel_mono ((shiftFunctorAdd C n 1).hom.app _), zero_comp]
  exact hg.trans ((congrArg (· ≫ _) (h₃ g)).trans zero_comp)

theorem obj₃ (h₂ : NoMaps y T.obj₂ n) (h₁ : NoMaps y T.obj₁ (n + 1)) : NoMaps y T.obj₃ n :=
  fun f => by
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ _ (Triangle.shift_distinguished _ hT n) f (h₁.shift _)
  exact (congrArg (· ≫ _) (h₂ g)).trans zero_comp

end NoMaps

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] {t : TStructure C} {y : C} {ι : Type*} {V : ι → C ⥤ C}
  [∀ i, (V i).CommShift ℤ] [∀ i, (V i).IsTriangulated] {N : ObjectProperty C}
  -- truncations
  (hN : ∀ M, N M → ∀ n, N ((t.truncLT n).obj M) ∧ N ((t.truncGE n).obj M))
  -- right exactness
  (hR : ∀ i M, N M → ∀ n, t.IsLE M n → ∀ m > n, NoMaps y ((V i).obj M) m)
  -- objects in one degree
  (h₀ : ∀ M, N M → ∀ n, t.IsLE M n → t.IsGE M n → (∀ i, NoMaps y ((V i).obj M) n) →
    ∀ i m, NoMaps y ((V i).obj M) m)

include hN hR h₀ in
/-- **Objects without coefficients in their degrees** have no coefficients at all. -/
theorem noMaps_of_ge {n : ℤ} {M : C} (hM : N M) (hn : t.IsGE M n) {m : ℤ} (hm : t.IsLE M m)
    (h : ∀ i, ∀ l ≥ n, NoMaps y ((V i).obj M) l) (i : ι) (l : ℤ) : NoMaps y ((V i).obj M) l := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m < n + r := ⟨(m + 1 - n).toNat, by lia⟩
  induction r generalizing M m with
  | zero =>
    have h₀ := (V i).map_isZero (t.isZero M m n (by lia))
    exact fun f => ((shiftFunctor C l).map_isZero h₀).eq_of_tgt _ _
  | succ r ih =>
    have hT := t.triangleLTGE_distinguished (n + r) M
    have hT' := fun i => (V i).map_distinguished _ hT
    have h₁ : ∀ i l, NoMaps y ((V i).obj ((t.truncGE (n + r)).obj M)) l := by
      refine h₀ _ (hN M hM _).2 (n + r) (t.isLE_of_le _ m _) inferInstance fun i => ?_
      exact (h i (n + r) (by lia)).obj₃ (hT' i)
        (hR i _ (hN M hM _).1 (n + r - 1) inferInstance _ (by lia))
    have h₂ : ∀ i, ∀ l ≥ n, NoMaps y ((V i).obj ((t.truncLT (n + r)).obj M)) l := by
      intro i l hl
      obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by lia⟩
      exact NoMaps.obj₁ (hT' i) (h₁ i l) (h i _ hl)
    have h₃ : t.IsGE ((t.truncLT (n + r)).obj M) n := inferInstance
    exact NoMaps.obj₂ (hT' i) (ih (hN M hM _).1 h₃ (m := n + r - 1) inferInstance h₂
      (by lia)) (h₁ i l)

variable (hcomp : ∀ i j, ∃ l, Nonempty (V i ⋙ V j ≅ V l)) (hadj : ∀ i, ∃ j, Nonempty (V j ⊣ V i))
  -- operators
  (hV : ∀ i M, N M → N ((V i).obj M)) (hb : ∀ i M n, t.IsLE M n → ∃ m, t.IsLE ((V i).obj M) m)
  -- left exactness
  (hc : ∀ M, N M → ∀ n, t.IsGE M n → ∀ m < n, NoMaps y M m)

include hN hR h₀ hcomp hadj hV hb hc in
/-- **Coefficients of coconnective objects** are in nonnegative degrees. -/
theorem noMaps_of_lt (i : ι) {M : C} (hM : N M) {n : ℤ} (hn : t.IsGE M n) {m : ℤ} (hm : m < n) :
    NoMaps y ((V i).obj M) m := by
  obtain ⟨j, ⟨a⟩⟩ := hadj i
  let K := (t.truncLT n).obj ((V i).obj M)
  have hK : N K := (hN _ (hV i M hM) n).1
  let G := (t.truncGE n).obj ((V j).obj K)
  -- `G` has no coefficients
  have hG : ∀ l m, NoMaps y ((V l).obj G) m := by
    obtain ⟨b, hb⟩ := hb j K (n - 1) inferInstance
    refine noMaps_of_ge hN hR h₀ (hN _ (hV j K hK) n).2 (n := n) inferInstance (m := b)
      inferInstance fun l m hm => ?_
    have hT := (V l).map_distinguished _ (t.triangleLTGE_distinguished n ((V j).obj K))
    obtain ⟨p, ⟨e⟩⟩ := hcomp j l
    exact NoMaps.obj₃ hT ((hR p K hK (n - 1) inferInstance m (by lia)).of_iso (e.symm.app K))
      (hR l _ (hN _ (hV j K hK) n).1 (n - 1) inferInstance (m + 1) (by lia))
  -- the map from `K` to `V i M` factors through `V i G`
  intro f
  obtain ⟨g, rfl⟩ := (hc _ (hN _ (hV i M hM) n).2 n inferInstance m hm).exists_eq_comp
    (t.triangleLTGE_distinguished n _) f
  let ε : K ⟶ (V i).obj M := (t.truncLTι n).app _
  let u : (V j).obj K ⟶ M := (a.homEquiv K M).symm ε
  refine (hG i m).comp_eq_zero (p := a.unit.app K ≫ (V i).map ((t.truncGEπ n).app _))
    (q := (V i).map (t.descTruncGE u n)) ?_ g
  rw [Category.assoc, ← Functor.map_comp, t.π_descTruncGE]
  exact (a.homEquiv_unit ..).symm.trans ((a.homEquiv K M).apply_symm_apply ε)

include hN hR h₀ hcomp hadj hV hb hc in
/-- **Truncations of objects without coefficients** have no coefficients. -/
theorem noMaps_truncation {M : C} (hM : N M) (h : ∀ i m, NoMaps y ((V i).obj M) m) (n : ℤ) (i : ι)
    (m : ℤ) : NoMaps y ((V i).obj ((t.truncLT n).obj M)) m ∧
      NoMaps y ((V i).obj ((t.truncGE n).obj M)) m := by
  have hT := (V i).map_distinguished _ (t.triangleLTGE_distinguished n M)
  have h₁ (m : ℤ) : NoMaps y ((V i).obj ((t.truncLT n).obj M)) m := by
    obtain hm | hm := lt_or_ge (n - 1) m
    · exact hR i _ (hN M hM n).1 _ inferInstance m hm
    · obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by lia⟩
      exact NoMaps.obj₁ hT (noMaps_of_lt hN hR h₀ hcomp hadj hV hb hc i (hN M hM n).2 (n := n)
        inferInstance (by lia)) (h i _)
  exact ⟨h₁ m, NoMaps.obj₃ hT (h i m) (h₁ _)⟩

end CategoryTheory.Triangulated
