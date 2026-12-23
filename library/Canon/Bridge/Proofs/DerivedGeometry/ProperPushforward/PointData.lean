import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalTor
import Canon.Lemmas.DerivedGeometry.ProperPushforward.CounitHomology

/-!
# The homology of a restricted sheaf at a point

Let `D : X ⟶ T` be a map of prestacks, `Q` and `O` sheaves on `T`, `v : O ⟶ Q` and `y` a dg point
of `X`.  If the homology of `Q` at `D y` is that of an algebra `P` with free homology in degrees
`[0, d]`, of rank one in degree `d`, a class of `O` going under `v` to `1`, then the homology of
`D^* Q` at `y` vanishes outside `[0, d]`, is finite free, free on the image of the class under
`D^* v` in degree `0` and of rank one in degree `d`.  The diagonal at an affine open with
coordinates is such a map (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.RingModule.free_finite_of_bijective`: transport of finite freeness;
* `DerivedGeometry.Prestack.pointData_of_homology`: the homology of a restricted sheaf;
* `DerivedGeometry.Prestack.pointData_diagonal`: on the diagonal at a smooth affine open.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat CommDGAlgCat ProperPushforward
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Functors of pairs that agree along `f` and `P` agree on maps in the second variable. -/
private theorem eqToHom_comp_map_prod {A A' B B' C : Type*} [Category A] [Category A'] [Category B]
    [Category B'] [Category C] {f : A ⥤ A'} {P : B ⥤ B'} {S : A' × B ⥤ C} {S' : A × B' ⥤ C}
    (h : f.prod (𝟭 B) ⋙ S = (𝟭 A).prod P ⋙ S') (a : A) {b b' : B} (v : b ⟶ b') :
    eqToHom (Functor.congr_obj h (a, b)) ≫ S'.map (Prod.mkHom (𝟙 a) (P.map v)) =
      S.map (Prod.mkHom (𝟙 (f.obj a)) v) ≫ eqToHom (Functor.congr_obj h (a, b')) := by
  have h' := Functor.congr_hom h (Prod.mkHom (𝟙 a) v)
  simp only [Functor.comp_map, Functor.prod_map, Functor.id_map, CategoryTheory.Functor.map_id]
    at h'
  rw [h']
  simp

namespace RingModule

variable {M : RingModule k} {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]
  {ψ : M.ring →+* S} (hψ : Function.Bijective ψ) (e : M.module ≃+ N)
  (he : ∀ r m, e (r • m) = ψ r • e m)

include hψ he

/-- Finite freeness moves along semilinear bijections. -/
theorem free_finite_of_bijective [Module.Free S N] [Module.Finite S N] :
    Module.Free M.ring M.module ∧ Module.Finite M.ring M.module := by
  let φ := RingEquiv.ofBijective ψ hψ
  let g : N →ₛₗ[φ.symm.toRingHom] M.module :=
    { toFun := e.symm
      map_add' := map_add e.symm
      map_smul' := fun s x => e.injective (by
        rw [he, e.apply_symm_apply, e.apply_symm_apply]
        exact congrArg (· • x) (φ.apply_symm_apply s).symm) }
  obtain ⟨c, -⟩ := Module.Basis.exists_map_of_bijective φ.symm.bijective g e.symm.bijective
    (Module.Free.chooseBasis S N)
  exact ⟨Module.Free.of_basis c, Module.Finite.of_basis c⟩

/-- Free generators move along semilinear bijections. -/
theorem bijective_smul_of_bijective {m : M.module}
    (h : Function.Bijective fun s : S => s • e m) : Function.Bijective fun r : M.ring => r • m := by
  refine (Function.Bijective.of_comp_iff' e.bijective _).1 ?_
  rw [show ⇑e ∘ (fun r : M.ring => r • m) = (fun s : S => s • e m) ∘ ψ from funext fun r => he r m]
  exact h.comp hψ

end RingModule

namespace Prestack

variable [Algebra ℚ k] {X T : Prestack k} (D : X ⟶ T)

/-- Homology of a sheaf at the image of a point is that of its restriction at the point. -/
theorem sheafHomologyIn_obj_pullback (n : ℤ) (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
    (Q : ((SSet.truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory) :
    (sheafHomologyIn n T).obj (HomotopyCategory.mk ((dgPointsMap D).app _ y), Q) =
      (sheafHomologyIn n X).obj (HomotopyCategory.mk y,
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q) :=
  Functor.congr_obj (prod_sheafHomology_pullback D n) (HomotopyCategory.mk y, Q)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The homology of a restricted sheaf at a point.** -/
theorem pointData_of_homology (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
    {O Q : ((SSet.truncation 2).obj (QCoh T : SSet.{u + 1})).HomotopyCategory} (v : O ⟶ Q)
    (P : CommDGAlgCat.{u} k) {d : ℕ}
    (hsub : ∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton (P.homologyModule n))
    (hfree : ∀ n : ℤ, Module.Free P.homologyZero (P.homologyModule n) ∧
      Module.Finite P.homologyZero (P.homologyModule n))
    (t : Module.Basis Unit P.homologyZero (P.homologyModule d))
    (φ : ∀ n, ((sheafHomologyIn n T).obj
      (HomotopyCategory.mk ((dgPointsMap D).app _ y), Q)).ring →+* P.homologyZero)
    (hφ : ∀ n, Function.Bijective (φ n))
    (κ : ∀ n, ((sheafHomologyIn n T).obj
      (HomotopyCategory.mk ((dgPointsMap D).app _ y), Q)).module ≃+ P.homologyModule n)
    (hκ : ∀ n r m, κ n (r • m) = φ n r • κ n m)
    (ξ : ((sheafHomologyIn 0 T).obj (HomotopyCategory.mk ((dgPointsMap D).app _ y), O)).module)
    (hξ : (κ 0 (((sheafHomologyIn 0 T).map (Prod.mkHom (𝟙 _) v)).map ξ)).1 = 1) :
    (∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk y,
      (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q)).module) ∧
    (∀ n : ℤ,
      let V := (sheafHomologyIn n X).obj (HomotopyCategory.mk y,
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q)
      Module.Free V.ring V.module ∧ Module.Finite V.ring V.module) ∧
    (Function.Bijective fun r : ((sheafHomologyIn 0 X).obj (HomotopyCategory.mk y,
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q)).ring =>
      r • ((sheafHomologyIn 0 X).map (Prod.mkHom (𝟙 _)
          ((mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).map v))).map
        ((eqToHom (sheafHomologyIn_obj_pullback D 0 y O)).map ξ)) ∧
    ∃ top : ((sheafHomologyIn d X).obj (HomotopyCategory.mk y,
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q)).module,
      Function.Bijective fun r : ((sheafHomologyIn d X).obj (HomotopyCategory.mk y,
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q)).ring =>
          r • top := by
  let P' := mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))
  -- transport to the point
  obtain ⟨ψ, hψ, e, he, hone⟩ : ∃ (ψ : ∀ n,
      ((sheafHomologyIn n X).obj (HomotopyCategory.mk y, P'.obj Q)).ring →+* P.homologyZero)
      (_ : ∀ n, Function.Bijective (ψ n)) (e : ∀ n,
      ((sheafHomologyIn n X).obj (HomotopyCategory.mk y, P'.obj Q)).module ≃+ P.homologyModule n),
      (∀ n r m, e n (r • m) = ψ n r • e n m) ∧
      (e 0 (((sheafHomologyIn 0 X).map (Prod.mkHom (𝟙 _) (P'.map v))).map
        ((eqToHom (sheafHomologyIn_obj_pullback D 0 y O)).map ξ))).1 = 1 := by
    have key : ∀ (n : ℤ) {A B : RingModule k} (_ : A = B) (f : A.ring →+* P.homologyZero)
        (g : A.module ≃+ P.homologyModule n), Function.Bijective f →
        (∀ r m, g (r • m) = f r • g m) →
        ∃ (f' : B.ring →+* P.homologyZero) (g' : B.module ≃+ P.homologyModule n),
          Function.Bijective f' ∧ (∀ r m, g' (r • m) = f' r • g' m) ∧
            ∀ (h : A = B) m, g' ((eqToHom h).map m) = g m := by
      rintro n A _ rfl f g hf hg
      exact ⟨f, g, hf, hg, fun _ _ => rfl⟩
    choose f g hf hg hgm using fun n =>
      key n (sheafHomologyIn_obj_pullback D n y Q) (φ n) (κ n) (hφ n) (hκ n)
    refine ⟨f, hf, g, hg, ?_⟩
    have hv' : eqToHom (sheafHomologyIn_obj_pullback D 0 y O) ≫
        (sheafHomologyIn 0 X).map (Prod.mkHom (𝟙 _) (P'.map v)) =
          (sheafHomologyIn 0 T).map (Prod.mkHom (𝟙 _) v) ≫
            eqToHom (sheafHomologyIn_obj_pullback D 0 y Q) :=
      eqToHom_comp_map_prod (prod_sheafHomology_pullback D 0) (HomotopyCategory.mk y) v
    refine Eq.trans (congrArg (fun F => (g 0 (RingModule.Hom.map F ξ)).1) hv') ?_
    exact (congrArg Subtype.val (hgm 0 (sheafHomologyIn_obj_pullback D 0 y Q)
      (((sheafHomologyIn 0 T).map (Prod.mkHom (𝟙 _) v)).map ξ))).trans hξ
  refine ⟨fun n hn => ?_, fun n => ?_, ?_, ?_⟩
  · have := hsub n hn
    exact (e n).toEquiv.subsingleton
  · obtain ⟨_, _⟩ := hfree n
    exact RingModule.free_finite_of_bijective (hψ n) (e n) (he n)
  · refine RingModule.bijective_smul_of_bijective (hψ 0) (e 0) (he 0) ?_
    have h1 : ∀ s : P.homologyZero, (s • e 0 (((sheafHomologyIn 0 X).map (Prod.mkHom (𝟙 _)
        (P'.map v))).map ((eqToHom (sheafHomologyIn_obj_pullback D 0 y O)).map ξ))).1 = s.1 :=
      fun s => (congrArg (s.1 * ·) hone).trans (mul_one _)
    exact ⟨fun a b h => Subtype.ext ((h1 a).symm.trans ((congrArg Subtype.val h).trans (h1 b))),
      fun c => ⟨⟨c.1, c.2⟩, Subtype.ext (h1 _)⟩⟩
  · refine ⟨(e d).symm (t ()), RingModule.bijective_smul_of_bijective (hψ d) (e d) (he d) ?_⟩
    rw [(e d).apply_symm_apply]
    refine ⟨fun a b h => ?_, fun x => ⟨t.repr x (), ?_⟩⟩
    · simpa using congrArg (fun x => t.repr x ()) h
    · simpa using t.sum_repr x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The homology of the restriction to the diagonal at a smooth affine open.** -/
theorem pointData_diagonal {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {f : X ⟶ Y}
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hY : InfinityCat.IsEquivalence Y.proj) (D : X ⟶ fibreProduct f f)
    (hD₁ : D ≫ fibreProduct.fst f f = 𝟙 X) (hD₂ : D ≫ fibreProduct.snd f f = 𝟙 X)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : IsAffineOpenPoint X y.1.1)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : (dgPoints.algebra X).app _ y = algebraVertex R)
    (hd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles R.1 q ≤ homogeneousBoundaries R.1 q)
    [Algebra.FiniteType k R.1.zeroHomology] {d : ℕ} (r : Fin d → R.1.zeroHomology)
    (b : Module.Basis (Fin d) R.1.zeroHomology Ω[R.1.zeroHomology⁄k])
    (hb : ∀ j, b j = KaehlerDifferential.D k R.1.zeroHomology (r j))
    (w : (Limits.pullback (dgPointsMap (pathReplacement.proj D))
      (altSlice.forget (SSet.const ((dgPointsMap D).app _ y) :
        Δ[0] ⟶ (dgPoints (fibreProduct f f) : SSet.{u + 1})))) _⦋0⦌)
    (hw : IsStronglyInitial w)
    {O Q : ((SSet.truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1})).HomotopyCategory}
    (v : O ⟶ Q)
    (ξ : ((sheafHomologyIn 0 (fibreProduct f f)).obj
      (HomotopyCategory.mk ((dgPointsMap D).app _ y), O)).module)
    (hκ : ∀ (P : {R : CommDGAlgCat.{u} k // IsSemifree R}) (g : R.1 ⟶ P.1),
      (dgPoints.algebra (fibreProduct f f)).app _ (slicePointEdge
        ((Limits.pullback.snd (dgPointsMap (pathReplacement.proj D))
          (altSlice.forget (SSet.const ((dgPointsMap D).app _ y) : Δ[0] ⟶ _))).app _ w)).edge =
            (algebraEdge g).edge → Function.Bijective (homologyZeroMap g) →
      ∃ (φ : ∀ n, ((sheafHomologyIn n (fibreProduct f f)).obj
          (HomotopyCategory.mk ((dgPointsMap D).app _ y), Q)).ring →+* P.1.homologyZero)
        (κ : ∀ n, ((sheafHomologyIn n (fibreProduct f f)).obj
          (HomotopyCategory.mk ((dgPointsMap D).app _ y), Q)).module ≃+ P.1.homologyModule n),
        (∀ n, Function.Bijective (φ n)) ∧ (∀ n r m, κ n (r • m) = φ n r • κ n m) ∧
        (κ 0 (((sheafHomologyIn 0 (fibreProduct f f)).map (Prod.mkHom (𝟙 _) v)).map ξ)).1 = 1) :
    (∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk y,
      (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q)).module) ∧
    (∀ n : ℤ,
      let V := (sheafHomologyIn n X).obj (HomotopyCategory.mk y,
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q)
      Module.Free V.ring V.module ∧ Module.Finite V.ring V.module) ∧
    (Function.Bijective fun r : ((sheafHomologyIn 0 X).obj (HomotopyCategory.mk y,
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q)).ring =>
      r • ((sheafHomologyIn 0 X).map (Prod.mkHom (𝟙 _)
          ((mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).map v))).map
        ((eqToHom (sheafHomologyIn_obj_pullback D 0 y O)).map ξ)) ∧
    ∃ top : ((sheafHomologyIn d X).obj (HomotopyCategory.mk y,
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q)).module,
      Function.Bijective fun r : ((sheafHomologyIn d X).obj (HomotopyCategory.mk y,
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback D))).obj Q)).ring =>
          r • top := by
  obtain ⟨P, g, hg, hg₀, hsub, hfree, -, t, -⟩ :=
    exists_diagonal_homology hT hY D hD₁ hD₂ y hy R hR hd r b hb w hw
  obtain ⟨φ, κ, hφ, hsl, hξ⟩ := hκ P g hg hg₀
  exact pointData_of_homology D y v P.1 hsub hfree t φ hφ κ hsl ξ hξ

end Prestack

end DerivedGeometry

end
