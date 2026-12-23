import Canon.Bridge.Proofs.DerivedGeometry.ModuleHomologyShift
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTruncationCoherent
import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure

/-!
# The t-structure on quasi-coherent sheaves, on homotopy categories

A t-structure on quasi-coherent sheaves with the connective sheaves as connective part, whose
coconnective part is read on affine opens, gives one on the triangulated homotopy category.  It
is detected by homology at any family of points detecting both parts, and truncations of coherent
sheaves are coherent: evaluation at an affine open carries a truncation triangle to one of
modules, with the same bounds on degrees for all affine opens.

## Main results

* `DerivedGeometry.Prestack.exists_tStructure_connectiveSheaves`: the t-structure and detection;
* `DerivedGeometry.Prestack.exists_coherent_truncation`: truncations of coherent sheaves.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityFoundations
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- Vanishing of homology passes along isomorphisms, over any vertex. -/
theorem forall_homologyVanishes_of_iso {w : (DGAlgebra k) _⦋0⦌}
    {x y : (underlying (modProj w) : SSet.{u + 1}) _⦋0⦌} (e : hoObj x ≅ hoObj y) {n : ℤ}
    (hx : ∀ a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((tupleOf y.1.1).obj a).toDGModule.HomologyVanishes n :=
  forall_tupleOf_of_retract { i := e.inv, r := e.hom, retract := e.inv_hom_id }
    (fun M => M.HomologyVanishes n) (fun g h hgh hN => hN.of_maps g h hgh) hx

/-- Coherence passes along isomorphisms, over any vertex. -/
theorem forall_isCoherent_of_iso {w : (DGAlgebra k) _⦋0⦌}
    {x y : (underlying (modProj w) : SSet.{u + 1}) _⦋0⦌} (e : hoObj x ≅ hoObj y)
    (hx : ∀ a, ((tupleOf x.1.1).obj a).toDGModule.IsCoherent) :
    ∀ a, ((tupleOf y.1.1).obj a).toDGModule.IsCoherent :=
  forall_tupleOf_of_retract { i := e.inv, r := e.hom, retract := e.inv_hom_id }
    (fun M => M.IsCoherent) (fun g h hgh hN => hN.of_maps g h hgh) hx

/-- An exact functor to modules over a vertex turns shifts into shifts of homology. -/
theorem forall_homologyVanishes_shift_iff {C : SSet.{u + 1}} [HasShift (hoFunctor.obj C) ℤ]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (hC : IsStableCategory C)
    {w : (DGAlgebra k) _⦋0⦌} (G : C ⟶ (underlying (modProj w) : SSet.{u + 1}))
    (hG : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) G)
    (hG₀ : ∀ x, IsZeroVertex C x →
      IsZeroVertex (underlying (modProj w) : SSet.{u + 1}) (G.app _ x))
    (X : hoFunctor.obj C) (n m : ℤ) :
    (∀ a, ((tupleOf (G.app _ (X⟦n⟧).as.as).1.1).obj a).toDGModule.HomologyVanishes m) ↔
      ∀ a, ((tupleOf (G.app _ X.as.as).1.1).obj a).toDGModule.HomologyVanishes (m - n) := by
  obtain ⟨R, rfl⟩ : ∃ R, w = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero w⟩
  exact (forall_tupleOf_iff (R := R) _ m).trans
    ((homologyVanishes_shift_iff φ hC G hG hG₀ n X m).trans
      (forall_tupleOf_iff (R := R) _ (m - n)).symm)

/-- An exact functor to modules over a vertex carries a triangle that truncates homology at `c`
to one: the outer terms are coherent if the middle one is, with homology in no more degrees. -/
theorem forall_isCoherent_of_distTriang {C : SSet.{u + 1}} [Quasicategory C]
    [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
    [Preadditive (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
    [Pretriangulated (hoFunctor.obj C)]
    {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    {w : (DGAlgebra k) _⦋0⦌} (G : C ⟶ (underlying (modProj w) : SSet.{u + 1}))
    (hG : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) G)
    (hG₀ : ∀ x, IsZeroVertex C x →
      IsZeroVertex (underlying (modProj w) : SSet.{u + 1}) (G.app _ x))
    {X S Y : hoFunctor.obj C} {f : X ⟶ S} {g : S ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang _) {c : ℤ}
    (hlow : ∀ m, m < c → ∀ a,
      ((tupleOf (G.app _ X.as.as).1.1).obj a).toDGModule.HomologyVanishes m)
    (hhigh : ∀ m, c ≤ m → ∀ a,
      ((tupleOf (G.app _ Y.as.as).1.1).obj a).toDGModule.HomologyVanishes m)
    (hmid : ∀ a, ((tupleOf (G.app _ S.as.as).1.1).obj a).toDGModule.IsCoherent) :
    (∀ a, ((tupleOf (G.app _ X.as.as).1.1).obj a).toDGModule.IsCoherent) ∧
      (∀ a, ((tupleOf (G.app _ Y.as.as).1.1).obj a).toDGModule.IsCoherent) ∧
      ∀ m, (∀ a, ((tupleOf (G.app _ S.as.as).1.1).obj a).toDGModule.HomologyVanishes m) →
        (∀ a, ((tupleOf (G.app _ X.as.as).1.1).obj a).toDGModule.HomologyVanishes m) ∧
          ∀ a, ((tupleOf (G.app _ Y.as.as).1.1).obj a).toDGModule.HomologyVanishes m := by
  have hM := isStableCategory_underlying_modProj (v := w)
  have := hM.quasicategory
  obtain ⟨D, hD, ⟨e⟩⟩ := (hdist _).1 hT
  have hv : ∀ a b, (cofiberShapeSquare D 2).app _ (unitSquareVertex a b) =
      D.app _ (cofiberShapeVertex a.castSucc b) := fun a b => by
    refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
    fin_cases a <;> rfl
  let F := (hoFunctor.map G).toFunctor
  have iX : hoObj (G.app _ X.as.as) ≅
      hoObj (G.app _ ((cofiberShapeSquare D 2).app _ (unitSquareVertex 0 0))) :=
    F.mapIso (Triangle.π₁.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 0 0).symm))
  have iS : hoObj (G.app _ S.as.as) ≅
      hoObj (G.app _ ((cofiberShapeSquare D 2).app _ (unitSquareVertex 1 0))) :=
    F.mapIso (Triangle.π₂.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 1 0).symm))
  have iY : hoObj (G.app _ Y.as.as) ≅
      hoObj (G.app _ ((cofiberShapeSquare D 2).app _ (unitSquareVertex 1 1))) :=
    F.mapIso (Triangle.π₃.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 1 1).symm))
  obtain ⟨k₁, k₂, k₃⟩ := isCoherent_truncation (z := cofiberShapeSquare D 2 ≫ G)
    (hG₀ _ ((congrArg (IsZeroVertex C) (hv 0 1)).mpr hD.isZero_lower))
    (isPushoutSquare_comp_of_preserves hG hD.isPushout_left)
    (fun m hm => forall_homologyVanishes_of_iso iX (hlow m hm))
    (fun m hm => forall_homologyVanishes_of_iso iY (hhigh m hm))
    (forall_isCoherent_of_iso iS hmid)
  exact ⟨forall_isCoherent_of_iso iX.symm k₁, forall_isCoherent_of_iso iY.symm k₂, fun m hm =>
    ⟨forall_homologyVanishes_of_iso iX.symm (k₃ m (forall_homologyVanishes_of_iso iS hm)).1,
      forall_homologyVanishes_of_iso iY.symm (k₃ m (forall_homologyVanishes_of_iso iS hm)).2⟩⟩

namespace Prestack

variable {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ))}
  (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh Z : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
  {Q : Set ((QCoh Z : SSet.{u + 1}) _⦋0⦌)}

include hdist

/-- **The t-structure of the homotopy category of quasi-coherent sheaves**, detected by homology
at any family of points that detects both parts. -/
theorem exists_tStructure_connectiveSheaves
    (hts : IsTStructure (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z) Q)
    {β : Type*} (y : β → (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
    (hP : ∀ F, (∀ b a (n : ℤ), n < 0 →
        ((valueTuple Z F (y b)).obj a).toDGModule.HomologyVanishes n) → F ∈ connectiveSheaves Z)
    (hQ : ∀ F, F ∈ Q ↔ ∀ b a (n : ℤ), 0 < n →
        ((valueTuple Z F (y b)).obj a).toDGModule.HomologyVanishes n)
    (h : β → (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ⥤ AddCommGrpCat.{v})
    (hh : ∀ b (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌) (n : ℤ), IsZero ((h b).obj ((hoObj F)⟦n⟧)) ↔
      ∀ a, ((valueTuple Z F (y b)).obj a).toDGModule.HomologyVanishes (-n)) :
    ∃ t : TStructure (hoFunctor.obj (QCoh Z : SSet.{u + 1})),
      connectiveSheaves Z = {F | t.le 0 (hoObj F)} ∧ (∀ F, t.ge 0 (hoObj F) ↔ F ∈ Q) ∧
      (∀ Y, t.le 0 Y ↔ ∀ b (n : ℤ), 0 < n → IsZero ((h b).obj (Y⟦n⟧))) ∧
      ∀ Y, t.ge 0 Y ↔ ∀ b (n : ℤ), n < 0 → IsZero ((h b).obj (Y⟦n⟧)) := by
  obtain ⟨t, hle, hge⟩ := hts.exists_homotopy_tStructure hdist
  refine ⟨t, Set.ext fun F => (hle F).symm, hge, fun Y => ?_, fun Y => ?_⟩
  · refine (hle Y.as.as).trans ⟨fun hY b n hn => (hh b _ n).2 fun a => hY _ a _ (by omega),
      fun hY => hP _ fun b a n hn => ?_⟩
    simpa using (hh b _ (-n)).1 (hY b (-n) (by omega)) a
  · refine (hge Y.as.as).trans ((hQ _).trans ⟨fun hY b n hn => (hh b _ n).2 fun a =>
      hY b a _ (by omega), fun hY b a n hn => ?_⟩)
    simpa using (hh b _ (-n)).1 (hY b (-n) (by omega)) a

/-- **Truncations of coherent sheaves are coherent.** -/
theorem exists_coherent_truncation (hD : IsStableCategory (QCoh Z : SSet.{u + 1}))
    (hev : ∀ y, IsAffineOpenPoint Z y.1.1 →
      SSet.PreservesSmallColimits.{u} (underlyingEvaluation Z y))
    {t : TStructure (hoFunctor.obj (QCoh Z : SSet.{u + 1}))}
    (hle : connectiveSheaves Z = {F | t.le 0 (hoObj F)})
    (hge : ∀ F, t.ge 0 (hoObj F) ↔ F ∈ Q)
    (hQ : ∀ F ∈ Q, ∀ y, IsAffineOpenPoint Z y.1.1 → ∀ a, ∀ n : ℤ, 0 < n →
      ((valueTuple Z F y).obj a).toDGModule.HomologyVanishes n)
    {s : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hs : s ∈ coherentObjects Z) (n : ℤ) :
    ∃ s₁ ∈ coherentObjects Z, ∃ s₂ ∈ coherentObjects Z,
      ∃ (a : hoObj s₁ ⟶ hoObj s) (b : hoObj s ⟶ hoObj s₂)
        (c : hoObj s₂ ⟶ (hoObj s₁)⟦(1 : ℤ)⟧), Triangle.mk a b c ∈ distTriang _ ∧
          t.le n (hoObj s₁) ∧ t.ge (n + 1) (hoObj s₂) := by
  have := hD.quasicategory
  obtain ⟨⟨b₀, c₀, hbd⟩, hfin⟩ := hs
  obtain ⟨X, Y, hX, hY, f, g, c, hT⟩ := t.exists_triangle (hoObj s) n (n + 1) rfl
  have key : ∀ y, IsAffineOpenPoint Z y.1.1 →
      (∀ a, ((valueTuple Z X.as.as y).obj a).toDGModule.IsCoherent) ∧
      (∀ a, ((valueTuple Z Y.as.as y).obj a).toDGModule.IsCoherent) ∧
      ∀ m, (∀ a, ((valueTuple Z s y).obj a).toDGModule.HomologyVanishes m) →
        (∀ a, ((valueTuple Z X.as.as y).obj a).toDGModule.HomologyVanishes m) ∧
          ∀ a, ((valueTuple Z Y.as.as y).obj a).toDGModule.HomologyVanishes m := fun y hy => by
    have hM := isStableCategory_underlying_modProj (v := (dgPoints.algebra Z).app _ y)
    have := hM.quasicategory
    have hG₀ := fun x (hx : IsZeroVertex (QCoh Z : SSet.{u + 1}) x) =>
      isZeroVertex_app_of_preservesSmallColimits (hev y hy) hM.exists_zero hx
    have hG : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) (underlyingEvaluation Z y) :=
      (preservesSmallColimits_iff _).1 (hev y hy) _ fun _ => inferInstance
    have hlow : ∀ m, m < -n → ∀ a, ((tupleOf ((underlyingEvaluation Z y).app _
        X.as.as).1.1).obj a).toDGModule.HomologyVanishes m := fun m hm => by
      have h₁ : (X⟦n⟧).as.as ∈ connectiveSheaves Z := by
        rw [hle]
        exact t.le_shift n n 0 (add_zero n) X hX
      have h₂ := (forall_homologyVanishes_shift_iff ψ hD (underlyingEvaluation Z y) hG hG₀ X n
        (m + n)).1 fun a => h₁ y a _ (by omega)
      rw [add_sub_cancel_right] at h₂
      exact h₂
    have hhigh : ∀ m, -n ≤ m → ∀ a, ((tupleOf ((underlyingEvaluation Z y).app _
        Y.as.as).1.1).obj a).toDGModule.HomologyVanishes m := fun m hm => by
      have h₁ := hQ _ ((hge (Y⟦n + 1⟧).as.as).1
        (t.ge_shift (n + 1) (n + 1) 0 (add_zero _) Y hY)) y hy
      have h₂ := (forall_homologyVanishes_shift_iff ψ hD (underlyingEvaluation Z y) hG hG₀ Y
        (n + 1) (m + (n + 1))).1 fun a => h₁ a _ (by omega)
      rw [add_sub_cancel_right] at h₂
      exact h₂
    obtain ⟨k₁, k₂, k₃⟩ := forall_isCoherent_of_distTriang hdist (underlyingEvaluation Z y) hG hG₀
      hT (c := -n) hlow hhigh (fun a => ⟨⟨b₀, c₀, hbd y hy a⟩, hfin y hy a⟩)
    exact ⟨k₁, k₂, k₃⟩
  refine ⟨X.as.as, ⟨⟨b₀, c₀, fun y hy a m hm => ((key y hy).2.2 m fun a => hbd y hy a m hm).1 a⟩,
      fun y hy a => ((key y hy).1 a).2⟩,
    Y.as.as, ⟨⟨b₀, c₀, fun y hy a m hm => ((key y hy).2.2 m fun a => hbd y hy a m hm).2 a⟩,
      fun y hy a => ((key y hy).2.1 a).2⟩, f, g, c, hT, hX, hY⟩

end Prestack

end DerivedGeometry

end
