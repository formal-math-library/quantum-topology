import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Exists

/-!
# Multilinear maps of complexes as maps of complexes

A multilinear map factors uniquely through a universal one by a map of complexes, and a
multilinear map in one variable along `f` is a map of complexes to the direct image.

## Main definitions and results

* `AlgebraicGeometry.Scheme.ComplexMultilinearMap.IsUniversal.homEquiv`.
* `AlgebraicGeometry.Scheme.ComplexMultilinearMap.unaryEquiv`.
-/

universe u

open CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.ComplexMultilinearMap

open Modules GradedSection

variable {X Y : Scheme.{u}} {f : Y ⟶ X}

section Universal

variable {ι : Type} [Fintype ι] [LinearOrder ι] {K : ι → CochainComplex X.Modules ℤ}
  {T L : CochainComplex Y.Modules ℤ} {u : ComplexMultilinearMap f K T}

/-- A multilinear map followed by a map of complexes. -/
def postcomp (u : ComplexMultilinearMap f K T) (g : T ⟶ L) : ComplexMultilinearMap f K L where
  app U x n := (u.degreeMap (g.f n)).app U x
  app_eq_zero U x n := (u.degreeMap (g.f n)).app_eq_zero U x
  map_add U x a m v w n := (u.degreeMap (g.f n)).map_add U x a m v w
  map_smul U x a m r v n := (u.degreeMap (g.f n)).map_smul U x a m r v
  naturality i x n := (u.degreeMap (g.f n)).naturality i.le x
  leibniz U x n := by
    refine (ConcreteCategory.congr_hom (congrArg (fun t => t.app (f ⁻¹ᵁ U)) (g.comm n (n + 1)))
      (u.app U x n)).trans ((congrArg ((g.f (n + 1)).app _) (u.leibniz U x n)).trans ?_)
    exact (_root_.map_sum ((g.f (n + 1)).app _).hom _ _).trans
      (Finset.sum_congr rfl fun a _ => map_zsmul ((g.f (n + 1)).app _).hom _ _)

/-- Multilinear maps are the maps of complexes out of the target of a universal one. -/
def IsUniversal.homEquiv (hu : u.IsUniversal) : ComplexMultilinearMap f K L ≃ (T ⟶ L) :=
  (Equiv.ofBijective u.postcomp (by
    refine ⟨fun g g' h => HomologicalComplex.hom_ext _ _ fun n => hu.hom_ext fun U x _ =>
      congrArg (fun t => t.app U x n) h, fun φ => ?_⟩
    choose g hg _ using fun n => hu n (L.X n) (DegreeMultilinearMap.ofMap φ n)
    refine ⟨{ f := g, comm' := ?_ }, ComplexMultilinearMap.ext
      (funext fun U => funext fun x => funext fun n => hg n U x)⟩
    rintro n _ rfl
    refine hu.hom_ext fun U x _ => ?_
    rw [Modules.Hom.comp_app, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hg, u.leibniz U x n, _root_.map_sum]
    refine (φ.leibniz U x n).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [Units.smul_def, Units.smul_def, map_zsmul, hg]
    rfl)).symm

/-- The map of complexes of a multilinear map takes its values on those of the universal one. -/
theorem IsUniversal.homEquiv_app (hu : u.IsUniversal) (φ : ComplexMultilinearMap f K L)
    (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (n : ℤ) :
    ((hu.homEquiv φ).f n).app (f ⁻¹ᵁ U) (u.app U x n) = φ.app U x n :=
  congrArg (fun t => t.app U x n) (hu.homEquiv.symm_apply_apply φ)

end Universal

variable (f) (K : CochainComplex X.Modules ℤ) (L : CochainComplex Y.Modules ℤ)

/-- A map of complexes to the direct image, as a multilinear map in one variable. -/
def ofPushforward (g : K ⟶ ((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :
    ComplexMultilinearMap f (fun _ : Fin 1 => K) L where
  app U x n := (g.f n).app U ((x 0).component n)
  app_eq_zero U x n h := by
    change (g.f n).app U _ = 0
    rw [component_of_ne _ (by simpa using h)]
    exact map_zero _
  map_add U x a m v w n := by
    have h := congrArg ((g.f n).app U) ((ofUnique fun _ : Fin 1 => K).map_add U x a m v w n)
    exact h.trans (_root_.map_add _ _ _)
  map_smul U x a m r v n := by
    have h := congrArg ((g.f n).app U) ((ofUnique fun _ : Fin 1 => K).map_smul U x a m r v n)
    exact h.trans (Hom.app_smul (g.f n) _ _)
  naturality {U V} i x n := by
    have h := congrArg ((g.f n).app _) ((ofUnique fun _ : Fin 1 => K).naturality i x n)
    exact (NatTrans.naturality_apply (g.f n).mapPresheaf i.op _).symm.trans h
  leibniz U x n := by
    have h := congrArg ((g.f (n + 1)).app U) ((ofUnique fun _ : Fin 1 => K).leibniz U x n)
    refine Eq.trans ?_ (h.trans ?_)
    · exact (ConcreteCategory.congr_hom (congrArg (fun t => t.app U) (g.comm n (n + 1)))
        ((x 0).component n))
    · refine (_root_.map_sum ((g.f (n + 1)).app U).hom _ _).trans ?_
      exact Finset.sum_congr rfl fun a _ => map_zsmul ((g.f (n + 1)).app U).hom _ _

/-- Multilinear maps in one variable along `f` are the maps of complexes to the direct image. -/
def unaryEquiv : ComplexMultilinearMap f (fun _ : Fin 1 => K) L ≃
    (K ⟶ ((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :=
  (Equiv.ofBijective (ofPushforward f K L) (by
    have hx : ∀ (U : X.Opens) (x : Fin 1 → GradedSection K U) (z : GradedSection K U),
        Function.update x 0 z = fun _ => z := fun U x z =>
      funext fun a => by rw [Subsingleton.elim a 0, Function.update_self]
    refine ⟨fun g g' h => ?_, fun φ => ?_⟩
    · refine HomologicalComplex.hom_ext _ _ fun n => Modules.hom_ext _ _ fun U => ?_
      ext s
      have h' := congrArg (fun t => t.app U (fun _ => ⟨n, s⟩) n) h
      change (g.f n).app U (component ⟨n, s⟩ n) = (g'.f n).app U (component ⟨n, s⟩ n) at h'
      rwa [component_self ⟨n, s⟩] at h'
    · let g : ∀ n, K.X n ⟶ (pushforward f).obj (L.X n) := fun n =>
        homOfSections
          (fun U => AddMonoidHom.mk' (fun v => φ.app U (fun _ => ⟨n, v⟩) n) fun v w => by
            have h := φ.map_add U (fun _ => ⟨n, 0⟩) 0 n v w n
            rwa [hx, hx, hx] at h)
          (fun h v => (φ.naturality (homOfLE h) (fun _ => ⟨n, v⟩) n).symm)
          (fun U r v => by
            have h := φ.map_smul U (fun _ => ⟨n, 0⟩) 0 n r v n
            rwa [hx, hx] at h)
      refine ⟨{ f := g, comm' := ?_ }, ?_⟩
      · rintro n _ rfl
        refine Modules.hom_ext _ _ fun U => ?_
        ext s
        have h := φ.leibniz U (fun _ => ⟨n, s⟩) n
        rw [Fin.sum_univ_one, hx] at h
        refine h.trans ((congrArg (· • _) ?_).trans (one_smul _ _))
        rw [Finset.sum_filter, Fin.sum_univ_one, if_neg (lt_irrefl _), Int.negOnePow_zero]
      · refine ComplexMultilinearMap.ext (funext fun U => funext fun x => funext fun n => ?_)
        change φ.app U (fun _ => ⟨n, (x 0).component n⟩) n = φ.app U x n
        by_cases h : (x 0).1 = n
        · subst h
          refine congrArg (fun t => φ.app U t _) (funext fun a => ?_)
          rw [Subsingleton.elim a 0, component_self]
        · rw [component_of_ne _ h, φ.app_eq_zero U x n (by simpa using h)]
          exact (g n).app U |>.hom.map_zero)).symm

/-- The map of complexes of a multilinear map in one variable has the same values. -/
theorem unaryEquiv_app (φ : ComplexMultilinearMap f (fun _ : Fin 1 => K) L) (n : ℤ) (U : X.Opens)
    (s : Γ(K.X n, U)) : (((unaryEquiv f K L φ).f n).app U s : Γ(L.X n, f ⁻¹ᵁ U)) =
      φ.app U (fun _ => ⟨n, s⟩) n := by
  have h := congrArg (fun t => t.app U (fun _ => ⟨n, s⟩) n)
    ((unaryEquiv f K L).symm_apply_apply φ)
  change ((unaryEquiv f K L φ).f n).app U (component ⟨n, s⟩ n) = _ at h
  rwa [component_self ⟨n, s⟩] at h

end AlgebraicGeometry.Scheme.ComplexMultilinearMap

end
