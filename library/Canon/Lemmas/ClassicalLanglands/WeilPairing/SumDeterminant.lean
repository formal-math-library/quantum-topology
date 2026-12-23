import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafVolumePullback

/-!
# The determinant of a sum of two line bundles

For line bundles `M` and `N` the map `m ⊗ n ↦ m ∧ n` is an isomorphism `M ⊗ N ≅ det (M ⊕ N)`, and it
commutes with inverse images.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.wedgeHom`: the map `M ⊗ N ⟶ ⋀² P` given by maps to `P`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_wedgeHom`.
* `AlgebraicGeometry.Scheme.Modules.map_wedgeHom`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge (IsFrame)

variable {X Y : Scheme.{u}} {M N P : X.Modules} (i : M ⟶ P) (j : N ⟶ P)

/-- Sections of `M` and `N` over one open, wedged in `P`. -/
def wedgePair (U : X.Opens) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) →ₗ[Γ(X, U)] Γ(det P 2, U) :=
  LinearMap.mk₂ Γ(X, U)
    (fun m n => wedge (exteriorPower.ιMulti Γ(X, U) 2 ![i.app U m, j.app U n]))
    (fun m m' n => (congrArg wedge ((congrArg (fun z => exteriorPower.ιMulti Γ(X, U) 2
      ![z, j.app U n]) (map_add _ m m')).trans
        ((exteriorPower.ιMulti Γ(X, U) 2).map_vecCons_add _ _ _))).trans (map_add wedge _ _))
    (fun r m n => (congrArg wedge ((congrArg (fun z => exteriorPower.ιMulti Γ(X, U) 2
      ![z, j.app U n]) (i.app_smul r m)).trans
        ((exteriorPower.ιMulti Γ(X, U) 2).map_vecCons_smul _ _ _))).trans
          (LinearMap.map_smul wedge _ _))
    (fun m n n' => (congrArg wedge ((congrArg (fun z => exteriorPower.ιMulti Γ(X, U) 2
      ![i.app U m, z]) (map_add _ n n')).trans
        (((exteriorPower.ιMulti Γ(X, U) 2).curryLeft (i.app U m)).map_vecCons_add _ _ _))).trans
          (map_add wedge _ _))
    (fun r m n => (congrArg wedge ((congrArg (fun z => exteriorPower.ιMulti Γ(X, U) 2
      ![i.app U m, z]) (j.app_smul r n)).trans
        (((exteriorPower.ιMulti Γ(X, U) 2).curryLeft (i.app U m)).map_vecCons_smul _ _ _))).trans
          (LinearMap.map_smul wedge _ _))

/-- The map `M ⊗ N ⟶ ⋀² P` taking `m ⊗ n` to `i m ∧ j n`. -/
def wedgeHom : Modules.tensorObj M N ⟶ det P 2 :=
  tensorDesc (wedgePair i j) fun U V h m n => by
    refine (res_wedge_ιMulti h _).trans (congrArg (fun v => wedge (exteriorPower.ιMulti _ 2 v)) ?_)
    refine funext fun l => Fin.cases ?_ (fun l => ?_) l
    · exact res_app i h m
    · rw [Fin.eq_zero l]
      exact res_app j h n

/-- The map on products of sections. -/
theorem wedgeHom_tmul {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U)) :
    (wedgeHom i j).app U (tmul m n) =
      wedge (exteriorPower.ιMulti Γ(X, U) 2 ![i.app U m, j.app U n]) :=
  ClassicalLanglands.CurveBridge.tensorDesc_app_tmul _ _ m n

variable {i j}

/-- The map to the second exterior power commutes with comparison maps of inverse images. -/
theorem map_wedgeHom (g : Y ⟶ X) {M' N' P' : Y.Modules} {i' : M' ⟶ P'} {j' : N' ⟶ P'}
    {a : (pullback g).obj M ⟶ M'} {b : (pullback g).obj N ⟶ N'} {c : (pullback g).obj P ⟶ P'}
    (hi : (pullback g).map i ≫ c = a ≫ i') (hj : (pullback g).map j ≫ c = b ≫ j') :
    (pullback g).map (wedgeHom i j) ≫ detPullback g P 2 ≫ detMap c 2 =
      tensorPullback g M N ≫ tensorMap a b ≫ wedgeHom i' j' := by
  refine pullback_tensor_hom_ext fun U m n => ?_
  refine (pullback_map_comp_pullbackSec g _ _ _).trans ?_
  rw [wedgeHom_tmul]
  refine (congrArg ((detMap c 2).app (g ⁻¹ᵁ U)) (detPullback_app_wedge g P U _)).trans ?_
  refine (detMap_wedge c _ _).trans (Eq.symm ?_)
  refine (congrArg ((tensorMap a b ≫ wedgeHom i' j').app (g ⁻¹ᵁ U))
    (tensorPullback_pullbackSec g m n)).trans ?_
  refine (congrArg ((wedgeHom i' j').app (g ⁻¹ᵁ U))
    (ClassicalLanglands.CurveBridge.tensorMap_app_tmul a b _ _)).trans ?_
  refine (wedgeHom_tmul i' j' _ _).trans (congrArg (fun v => wedge (exteriorPower.ιMulti _ 2 v)) ?_)
  refine funext fun l => Fin.cases ?_ (fun l => ?_) l
  · exact ((pullback_map_comp_pullbackSec g i c m).symm.trans
      congr(($hi).app (g ⁻¹ᵁ U) (pullbackSec g M U m))).symm
  · rw [Fin.eq_zero l]
    exact ((pullback_map_comp_pullbackSec g j c n).symm.trans
      congr(($hj).app (g ⁻¹ᵁ U) (pullbackSec g N U n))).symm

/-- A frame of one member of each summand gives a frame of the sum. -/
theorem isFrame_biprod {U : X.Opens} {e : Γ(M, U)} {e' : Γ(N, U)}
    (he : IsFrame M fun _ : Fin 1 => e) (he' : IsFrame N fun _ : Fin 1 => e') :
    IsFrame (M ⊞ N) ![(biprod.inl : M ⟶ M ⊞ N).app U e, (biprod.inr : N ⟶ M ⊞ N).app U e'] := by
  intro V h
  have hsum : ∀ a : Fin 2 → Γ(X, V), ClassicalLanglands.CurveBridge.frameMap (M ⊞ N)
      ![(biprod.inl : M ⟶ M ⊞ N).app U e, (biprod.inr : N ⟶ M ⊞ N).app U e'] h a =
        (biprod.inl : M ⟶ M ⊞ N).app V (a 0 • M.res h e) +
          (biprod.inr : N ⟶ M ⊞ N).app V (a 1 • N.res h e') := fun a => by
    refine (Fin.sum_univ_two _).trans ?_
    rw [Hom.app_smul, Hom.app_smul, ← res_app, ← res_app]
    rfl
  have hone : ∀ (Q : X.Modules) (q : Γ(Q, U)) (r : Fin 1 → Γ(X, V)),
      ClassicalLanglands.CurveBridge.frameMap Q (fun _ : Fin 1 => q) h r = r 0 • Q.res h q :=
    fun Q q r => Fin.sum_univ_one _
  have hfst : ∀ x y, (biprod.fst : M ⊞ N ⟶ M).app V ((biprod.inl : M ⟶ M ⊞ N).app V x +
      (biprod.inr : N ⟶ M ⊞ N).app V y) = x := fun x y => by
    rw [map_add]
    exact (congrArg₂ (· + ·) congr(($(biprod.inl_fst (X := M) (Y := N))).app V x)
      congr(($(biprod.inr_fst (X := M) (Y := N))).app V y)).trans (add_zero x)
  have hsnd : ∀ x y, (biprod.snd : M ⊞ N ⟶ N).app V ((biprod.inl : M ⟶ M ⊞ N).app V x +
      (biprod.inr : N ⟶ M ⊞ N).app V y) = y := fun x y => by
    rw [map_add]
    exact (congrArg₂ (· + ·) congr(($(biprod.inl_snd (X := M) (Y := N))).app V x)
      congr(($(biprod.inr_snd (X := M) (Y := N))).app V y)).trans (zero_add y)
  refine ⟨fun a b hab => ?_, fun p => ?_⟩
  · rw [hsum, hsum] at hab
    have h₀ := (hfst _ _).symm.trans ((congrArg _ hab).trans (hfst _ _))
    have h₁ := (hsnd _ _).symm.trans ((congrArg _ hab).trans (hsnd _ _))
    have h₀' := (he V h).1 (a₁ := fun _ => a 0) (a₂ := fun _ => b 0)
      ((hone M e fun _ => a 0).trans (h₀.trans (hone M e fun _ => b 0).symm))
    have h₁' := (he' V h).1 (a₁ := fun _ => a 1) (a₂ := fun _ => b 1)
      ((hone N e' fun _ => a 1).trans (h₁.trans (hone N e' fun _ => b 1).symm))
    refine funext fun l => Fin.cases (congrFun h₀' 0) (fun l => ?_) l
    rw [Fin.eq_zero l]
    exact congrFun h₁' 0
  · obtain ⟨r, hr⟩ := (he V h).2 ((biprod.fst : M ⊞ N ⟶ M).app V p)
    obtain ⟨s, hs⟩ := (he' V h).2 ((biprod.snd : M ⊞ N ⟶ N).app V p)
    rw [hone] at hr hs
    refine ⟨![r 0, s 0], (hsum _).trans ?_⟩
    refine (congrArg₂ (fun x y => (biprod.inl : M ⟶ M ⊞ N).app V x +
      (biprod.inr : N ⟶ M ⊞ N).app V y) hr hs).trans ?_
    exact congr(($(biprod.total (X := M) (Y := N))).app V p)

/-- **The determinant of a sum of two line bundles is their tensor product.** -/
theorem isIso_wedgeHom (hM : M.IsInvertible) (hN : N.IsInvertible) :
    IsIso (wedgeHom (biprod.inl : M ⟶ M ⊞ N) (biprod.inr : N ⟶ M ⊞ N)) := by
  refine isIso_of_frames _ fun x => ?_
  obtain ⟨U, hxU, e, he⟩ := hM.exists_isGenerator x
  obtain ⟨V, hxV, e', he'⟩ := hN.exists_isGenerator x
  have h₁ := isGenerator_iff_isFrame.1 (he.res (inf_le_left : U ⊓ V ≤ U))
  have h₂ := isGenerator_iff_isFrame.1 (he'.res (inf_le_right : U ⊓ V ≤ V))
  refine ⟨U ⊓ V, ⟨hxU, hxV⟩, _, inferInstance, _, h₁.tmul h₂, ?_⟩
  refine (congrArg (IsFrame _) (funext fun p => ?_)).mpr
    ((isFrame_biprod h₁ h₂).det.reindex (Equiv.prodUnique (Fin 1) (Fin 1)))
  exact wedgeHom_tmul _ _ _ _

/-- The sum of two line bundles has rank two. -/
theorem isLocallyFreeOfRank_biprod (hM : M.IsInvertible) (hN : N.IsInvertible) :
    IsLocallyFreeOfRank 2 (M ⊞ N) := by
  refine isLocallyFreeOfRank_of_frames fun x => ?_
  obtain ⟨U, hxU, e, he⟩ := hM.exists_isGenerator x
  obtain ⟨V, hxV, e', he'⟩ := hN.exists_isGenerator x
  exact ⟨U ⊓ V, _, ⟨hxU, hxV⟩,
    isFrame_biprod (isGenerator_iff_isFrame.1 (he.res (inf_le_left : U ⊓ V ≤ U)))
      (isGenerator_iff_isFrame.1 (he'.res (inf_le_right : U ⊓ V ≤ V)))⟩

/-- The sum of two line bundles is a vector bundle. -/
theorem isVectorBundle_biprod (hM : M.IsInvertible) (hN : N.IsInvertible) :
    (M ⊞ N).IsVectorBundle :=
  ClassicalLanglands.CurveBridge.isVectorBundle_of_isLocallyFreeOfRank
    (isLocallyFreeOfRank_biprod hM hN)

end AlgebraicGeometry.Scheme.Modules
