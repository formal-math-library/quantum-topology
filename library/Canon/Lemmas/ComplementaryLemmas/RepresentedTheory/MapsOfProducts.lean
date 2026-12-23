import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.MapsOfTheories
import Canon.Lemmas.ComplementaryLemmas.Spectral.KilledProducts

/-!
# Maps of cohomology theories and products

Let the boundary maps of two multiplicative cohomology theories be linear. If a map between the
theories preserves the products of classes on CW complexes in the degrees from some degree on, then
it preserves all products: the boundary map of a cover of `X × (ℝ² - 0)` takes products of classes
on `X` to products in the next higher degree, and it is injective on them.

## Main results

* `ComplementaryLemmas.MapsOfTheories.map_mul_of_cw`: the map preserves all products.
-/

universe u

open CategoryTheory Opposite TopPair GeneralizedCohomologyTheory

namespace ComplementaryLemmas.MapsOfTheories

/-- Maps of theories commute with the boundary maps of Mayer and Vietoris. -/
theorem app_mayerVietorisBoundary {E F : CohomologyTheory.{u}} {f : ∀ n, E.A n ⟶ F.A n}
    (hf : ∀ n, E.δ n ≫ f (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (f n) ≫ F.δ n)
    {X : TopCat.{u}} {B U : Set X} (h : closure U ⊆ interior B) (n : ℤ)
    (w : (incl.op ⋙ E.A n).obj (op (ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' B)).snd)) :
    ((f (n + 1)).app (op (incl.obj X))).hom (mayerVietorisBoundary E h n w) =
      mayerVietorisBoundary F h n (((f n).app (op (incl.obj _))).hom w) := by
  have hE := E.excision (n + 1) X B U h
  have hF := F.excision (n + 1) X B U h
  let e := excisionMap X B U
  let x := ((E.δ n).app (op (ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' B)))).hom w
  let y := (inv ((E.A (n + 1)).map e.op)).hom x
  have hy : ((E.A (n + 1)).map e.op).hom y = x :=
    congrArg (fun q => q.hom x) (IsIso.inv_hom_id ((E.A (n + 1)).map e.op))
  refine (app_map f (n + 1) (j (ofSubset B)) y).trans
    (congrArg ((F.A (n + 1)).map (j (ofSubset B)).op).hom ?_)
  refine (congrArg (fun q => q.hom (((f (n + 1)).app _).hom y))
    (IsIso.hom_inv_id ((F.A (n + 1)).map e.op))).symm.trans
      (congrArg (inv ((F.A (n + 1)).map e.op)).hom ?_)
  exact (app_map f (n + 1) e y).symm.trans ((congrArg _ hy).trans
    (congrArg (fun q => q.hom w) (NatTrans.congr_app (hf n) (op (ofSubset _)))))

variable {E F : MultiplicativeCohomologyTheory.{u}} (f : ∀ n, E.A n ⟶ F.A n)

/-- The map preserves the products of classes of degrees `n` and `m` on `X`. -/
def PreservesMul (n m : ℤ) (X : TopCat.{u}) : Prop :=
  ∀ ⦃k : ℤ⦄ (h : n + m = k) (x : (incl.op ⋙ E.A n).obj (op X)) (y : (incl.op ⋙ E.A m).obj (op X)),
    ((f k).app (op (incl.obj X))).hom (E.mul X h x y) =
      F.mul X h (((f n).app (op (incl.obj X))).hom x) (((f m).app (op (incl.obj X))).hom y)

variable {f} {n m : ℤ}

/-- The factors may be exchanged. -/
theorem PreservesMul.symm {X : TopCat.{u}} (hX : PreservesMul f n m X) : PreservesMul f m n X :=
  fun k h x y => by
    have h' : n + m = k := (add_comm n m).trans h
    rw [E.mul_comm X h h', F.mul_comm X h h', ← hX h' y x]
    exact map_zsmul _ _ _

/-- Products of the next higher degree decide. -/
theorem PreservesMul.of_succ (hE : IsBoundaryLinear E) (hF : IsBoundaryLinear F)
    (hf : ∀ n, E.δ n ≫ f (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (f n) ≫ F.δ n)
    {X : TopCat.{u}} (hX : PreservesMul f (n + 1) m (punctured X)) : PreservesMul f n m X := by
  intro k h x y
  obtain ⟨w, hw, hw'⟩ := exists_class_side E X
  let p : punctured X ⟶ X := TopCat.ofHom ⟨fun q => q.1.1, by fun_prop⟩
  let q : offAxis X ⟶ punctured X :=
    Hom.snd (excisionMap (punctured X) (offUpperAxis X) (lowerAxis X)) ≫
      (ofSubset (offUpperAxis X)).map
  let W := E.mul _ (zero_add n) w (pull E.toCohomologyTheory n (q ≫ p) x)
  let Y := pull E.toCohomologyTheory m p y
  let fY := ((f m).app (op (incl.obj (punctured X)))).hom Y
  let fW := ((f n).app (op (incl.obj (offAxis X)))).hom W
  let D := ((f k).app (op (incl.obj (offAxis X)))).hom
      (E.mul _ h W (pull E.toCohomologyTheory m q Y)) -
    F.mul _ h fW (pull F.toCohomologyTheory m q fY)
  have h' : n + 1 + m = k + 1 := by rw [← h]; ring
  have hD : mayerVietorisBoundary F.toCohomologyTheory (closure_lowerAxis_subset X) k D = 0 := by
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    refine (app_mayerVietorisBoundary hf (closure_lowerAxis_subset X) k _).symm.trans ?_
    refine (congrArg _ (hE (closure_lowerAxis_subset X) h h' W Y)).trans ((hX h' _ Y).trans ?_)
    refine .trans ?_ (hF (closure_lowerAxis_subset X) h h' fW fY).symm
    exact congrArg (fun a => F.mul _ h' a fY)
      (app_mayerVietorisBoundary hf (closure_lowerAxis_subset X) n W)
  have key (r : ℝ) (hr : r ≠ 0) (z : (incl.op ⋙ E.A n).obj (op X))
      (hz : pull E.toCohomologyTheory n (offAxisSide X r hr) W = z) :
      pull F.toCohomologyTheory k (offAxisSide X r hr) D =
        ((f k).app (op (incl.obj X))).hom (E.mul X h z y) -
          F.mul X h (((f n).app (op (incl.obj X))).hom z)
            (((f m).app (op (incl.obj X))).hom y) := by
    have hp (G : MultiplicativeCohomologyTheory.{u}) (v : (incl.op ⋙ G.A m).obj (op X)) :
        pull G.toCohomologyTheory m (offAxisSide X r hr) (pull G.toCohomologyTheory m q
          (pull G.toCohomologyTheory m p v)) = v :=
      (pull_pull _ m _ q _).trans ((pull_pull _ m _ p v).trans
        (congrArg (fun q => q.hom v) ((incl.op ⋙ G.A m).map_id (op X))))
    refine (map_sub _ _ _).trans (congrArg₂ (· - ·) ?_ ?_)
    · refine (app_map f k (incl.map (offAxisSide X r hr)) _).symm.trans (congrArg _ ?_)
      exact (E.map_mul _ h W _).trans (congrArg₂ (fun a b => E.mul X h a b) hz (hp E y))
    · refine (F.map_mul _ h fW _).trans (congrArg₂ (fun a b => F.mul X h a b) ?_ ?_)
      · exact (app_map f n (incl.map (offAxisSide X r hr)) W).symm.trans (congrArg _ hz)
      · exact (congrArg (fun a => pull F.toCohomologyTheory m (offAxisSide X r hr)
          (pull F.toCohomologyTheory m q a)) (app_map f m (incl.map p) y)).trans (hp F _)
  have hW (r : ℝ) (hr : r ≠ 0) : pull E.toCohomologyTheory n (offAxisSide X r hr) W =
      E.mul X (zero_add n) (pull E.toCohomologyTheory 0 (offAxisSide X r hr) w) x :=
    (E.map_mul _ (zero_add n) w _).trans (congrArg _ ((pull_pull _ n _ (q ≫ p) x).trans
      (congrArg (fun q => q.hom x) ((incl.op ⋙ E.A n).map_id (op X)))))
  have h₁ := key 1 one_ne_zero x ((hW 1 _).trans
    ((congrArg (fun a => E.mul X (zero_add n) a x) hw).trans (E.one_mul X _ x)))
  have h₂ := key (-1) (by norm_num) 0 ((hW (-1) _).trans
    ((congrArg (fun a => E.mul X (zero_add n) a x) hw').trans (by rw [map_zero]; rfl)))
  refine sub_eq_zero.1 (h₁.symm.trans ((pull_side_eq F.toCohomologyTheory k X D hD).trans
    (h₂.trans ?_)))
  rw [map_zero, map_zero, map_zero]
  exact (congrArg₂ (· - ·) (map_zero _) rfl).trans (sub_zero _)

/-- If a map between theories with linear boundary maps preserves the products of classes on CW
complexes in the degrees from some degree on, then it preserves all products. -/
theorem map_mul_of_cw (hE : IsBoundaryLinear E) (hF : IsBoundaryLinear F)
    (hf : ∀ n, E.δ n ≫ f (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (f n) ≫ F.δ n)
    (N : ℤ) (h : ∀ n m, N ≤ n → N ≤ m → ∀ X : TopCat.{u}, Topology.CWSpace X →
      PreservesMul f n m X) (n m : ℤ) (X : TopCat.{u}) : PreservesMul f n m X := by
  have h₀ (n m : ℤ) (hn : N ≤ n) (hm : N ≤ m) (X : TopCat.{u}) : PreservesMul f n m X := by
    intro k e x y
    let := FoundationalLemmas.OmegaExamples.realizationCWComplex (TopCat.toSSet.obj X)
    have := SSet.t2Space_toTop (X := TopCat.toSSet.obj X)
    let c := sSetTopAdj.counit.app X
    have := F.weakEquiv k c (FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit X)
    refine (AddCommGrpCat.mono_iff_injective ((F.A k).map (incl.map c).op)).1 inferInstance ?_
    refine (app_map f k (incl.map c) _).symm.trans ((congrArg _ (E.map_mul c e x y)).trans ?_)
    refine (h n m hn hm (SSet.toTop.obj (TopCat.toSSet.obj X)) {} e _ _).trans
      (.trans ?_ (F.map_mul c e _ _).symm)
    exact congrArg₂ (fun a b => F.mul _ e a b) (app_map f n (incl.map c) x)
      (app_map f m (incl.map c) y)
  have step (m : ℤ) (h : ∀ n, N ≤ n → ∀ X : TopCat.{u}, PreservesMul f n m X) (n : ℤ)
      (X : TopCat.{u}) : PreservesMul f n m X := by
    have key (k : ℕ) : ∀ n, N - k ≤ n → ∀ X : TopCat.{u}, PreservesMul f n m X := by
      induction k with
      | zero => exact fun n hn => h n (by simpa using hn)
      | succ k ih =>
        refine fun n hn X => .of_succ hE hF hf (ih (n + 1) ?_ _)
        push_cast at hn
        linarith
    exact key (N - n).toNat n (by have := Int.self_le_toNat (N - n); linarith) X
  exact step m (fun n hn X => (step n (fun m hm X => (h₀ n m hn hm X).symm) m X).symm) n X

end ComplementaryLemmas.MapsOfTheories
