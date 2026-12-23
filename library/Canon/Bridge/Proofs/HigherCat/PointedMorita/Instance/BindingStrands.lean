import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathTotals
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointChains

/-!
# The strands of a point consist of paths

The strands joining the entries of a pair of curves to a point and to its reversal are composed
of deletions and homotopies, so each of their arrows is a path arrow.

## Main results

* `HigherCat.Bridge.isPath_strandFst`, `HigherCat.Bridge.isPath_strandSnd`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open GammaFibred PointedMorita

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})

section Paths

variable {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {a : ℕ} (ha : a ≤ 1)

/-- A transformation which is an identification followed by paths consists of paths. -/
theorem isPath_app_of_eq {C : Type*} [Category C] {Z : SimplicialObject SSet.{u}}
    {hZ : IsSegalSpace Z} {F G H : C ⥤ HoPoint hZ} (γ : F ⟶ H) (e : F = G) (β : G ⟶ H)
    (h : γ = eqToHom e ≫ β) {x : C} (hβ : HoPoint.IsPath (β.app x)) :
    HoPoint.IsPath (γ.app x) := by
  subst e h
  rw [eqToHom_refl, Category.id_comp]
  exact hβ

/-- A transformation into the family of homotopy categories which is an identification followed
by paths consists of paths. -/
theorem isPath_app_of_eq_hoFunctor {C : Type*} [Category C]
    {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} {hA : IsSegalDiagram A}
    {c : SegalGamma × SimplexCategoryᵒᵖ} {F G K : C ⥤ (hoFunctor hA).obj c} (γ : F ⟶ K)
    (e : F = G) (β : G ⟶ K) (h : γ = eqToHom e ≫ β) {x : C}
    (hβ : HoPoint.IsPath (β.app x)) : HoPoint.IsPath (γ.app x) := by
  subst e h
  rw [eqToHom_refl, Category.id_comp]
  exact hβ

/-- The isomorphisms of deletions consist of paths. -/
theorem isPath_deletesNatHom {q : SegalGamma}
    {C D : Canon.Planar.Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌} (hC : C.IsValid)
    (hD : D.IsValid) (P : Canon.Planar.Curve.Deletes D C) (x : GroundPoints S hn hgood hj₀ hj a) :
    HoPoint.IsPath ((deletesNatHom S hn hgood hj₀ hj hC hD ha P).app x) := by
  have := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) q a 0
  exact HoPoint.isPath_homotopyNat (Z := ((moritaCells S n j).obj q).obj (op ⦋a⦌))
    (hZ := (cellsSegal S hn hgood hj₀ hj).row _ _) _ x

/-- The straight strand consists of paths. -/
theorem isPath_straightNat (x : GroundPoints S hn hgood hj₀ hj a) :
    HoPoint.IsPath ((straightNat S hn hgood hj₀ hj ha).app x) := by
  have := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  exact HoPoint.isPath_homotopyNat
    (Z := ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋a⦌))
    (hZ := (cellsSegal S hn hgood hj₀ hj).row _ _) (straightTo S hgood hj ha) x

/-- The reversed strand consists of paths. -/
theorem isPath_reversedNat (x : GroundPoints S hn hgood hj₀ hj a) :
    HoPoint.IsPath ((reversedNat S hn hgood hj₀ hj ha).app x) := by
  have := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  exact HoPoint.isPath_homotopyNat
    (Z := ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋a⦌))
    (hZ := (cellsSegal S hn hgood hj₀ hj).row _ _) (reversedTo S hgood hj ha) x

/-- A single strand consists of paths. -/
theorem isPath_strandNat (b : Bool)
    {χ : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj ((1 : ℕ) : SegalGamma)}
    (hχ : χ = 𝟙 (Canon.SegalGamma.mk 1))
    {C : Canon.Planar.Curve (Canon.SegalGamma.mk 1)
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma)) ⦋0⦌}
    (hC : C.IsValid) (eC : C = bif b then Canon.Planar.Curve.straight χ
      else Canon.Planar.Curve.reversed χ)
    (x : GroundPoints S hn hgood hj₀ hj a) :
    HoPoint.IsPath ((strandNat S hn hgood hj₀ hj ha b hχ hC eC).app x) := by
  cases b
  · refine isPath_app_of_eq _ _ _ (show _ = eqToHom ?_ ≫ reversedNat S hn hgood hj₀ hj ha by
      simp only [strandNat]) (isPath_reversedNat S hn hgood hj₀ hj ha x)
    subst hχ eC
    rfl
  · refine isPath_app_of_eq _ _ _ (show _ = eqToHom ?_ ≫ straightNat S hn hgood hj₀ hj ha by
      simp only [strandNat]) (isPath_straightNat S hn hgood hj₀ hj ha x)
    subst hχ eC
    rfl

/-- A deletion followed by a single strand consists of paths. -/
theorem isPath_deletes_comp_strandNat (b : Bool) (x : GroundPoints S hn hgood hj₀ hj a)
    {C D : Canon.Planar.Curve (Canon.SegalGamma.mk 1)
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma)) ⦋0⦌}
    (hC : C.IsValid) (hD : D.IsValid) (P : Canon.Planar.Curve.Deletes D C)
    {χ : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj ((1 : ℕ) : SegalGamma)}
    (hχ : χ = 𝟙 (Canon.SegalGamma.mk 1))
    (eC : D = bif b then Canon.Planar.Curve.straight χ else Canon.Planar.Curve.reversed χ) :
    HoPoint.IsPath ((deletesNatHom S hn hgood hj₀ hj hC hD ha P ≫
      strandNat S hn hgood hj₀ hj ha b hχ hD eC).app x) :=
  (isPath_deletesNatHom S hn hgood hj₀ hj ha hC hD P x).comp
    (isPath_strandNat S hn hgood hj₀ hj ha b hχ hD eC x)

/-- The first strand of a pair consists of paths. -/
theorem isPath_strandFst (b : Bool) (x : GroundPoints S hn hgood hj₀ hj a) :
    HoPoint.IsPath ((strandFst S hn hgood hj₀ hj ha b).app x) := by
  obtain ⟨G, e, β, h, hβ⟩ : ∃ (G : _) (e : _ = G)
      (β : G ⟶ strandFun S hn hgood hj₀ hj b a),
      strandFst S hn hgood hj₀ hj ha b = eqToHom e ≫ β ∧ HoPoint.IsPath (β.app x) :=
    ⟨_, _, _, rfl, isPath_deletes_comp_strandNat S hn hgood hj₀ hj ha b x _ _ _ _ _⟩
  exact isPath_app_of_eq_hoFunctor (hA := cellsSegal S hn hgood hj₀ hj)
    (c := (((1 : ℕ) : SegalGamma), op ⦋a⦌)) _ e β h hβ

/-- The second strand of a pair consists of paths. -/
theorem isPath_strandSnd (b : Bool) (x : GroundPoints S hn hgood hj₀ hj a) :
    HoPoint.IsPath ((strandSnd S hn hgood hj₀ hj ha b).app x) := by
  obtain ⟨G, e, β, h, hβ⟩ : ∃ (G : _) (e : _ = G)
      (β : G ⟶ strandFun S hn hgood hj₀ hj (!b) a),
      strandSnd S hn hgood hj₀ hj ha b = eqToHom e ≫ β ∧ HoPoint.IsPath (β.app x) :=
    ⟨_, _, _, rfl, isPath_deletes_comp_strandNat S hn hgood hj₀ hj ha (!b) x _ _ _ _ _⟩
  exact isPath_app_of_eq_hoFunctor (hA := cellsSegal S hn hgood hj₀ hj)
    (c := (((1 : ℕ) : SegalGamma), op ⦋a⦌)) _ e β h hβ

end Paths

end HigherCat.Bridge
