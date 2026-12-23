/-
Affine schemes are sheaves for the Zariski topology on affine schemes over a ring.
-/
import Canon.DerivedGeometry.ZariskiTopology
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Yoneda

/-!
# Representable functors are Zariski sheaves

Two maps out of an algebra agree when they agree locally on the target, and compatible maps to
the localisations at elements generating the unit ideal come from one map.

## Main results

* `DerivedGeometry.hom_ext_of_span_eq_top`: maps of algebras agree when they agree locally.
* `DerivedGeometry.isSheaf_uliftYoneda`: representable functors are Zariski sheaves.
-/

universe w v u

open CategoryTheory Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Two maps of algebras are equal when the elements inverted only by maps that equalise them
generate the unit ideal. -/
theorem hom_ext_of_span_eq_top {A S : CommAlgCat.{v} k} {t t' : A ⟶ S}
    (h : Ideal.span {x : S | ∀ (T : CommAlgCat.{v} k) (g : S ⟶ T),
      IsUnit (g.hom x) → t ≫ g = t' ≫ g} = ⊤) : t = t' := by
  ext a
  refine Localization.algebraMap_injective_of_span_eq_top _ h (funext fun x => ?_)
  exact congrArg (fun f : A ⟶ CommAlgCat.of k (Localization.Away (x : S)) => f.hom a)
    (x.2 _ (CommAlgCat.ofHom (IsScalarTower.toAlgHom k S (Localization.Away (x : S))))
      (IsLocalization.Away.algebraMap_isUnit _))

/-- The map of algebras `R[c⁻¹] → R[(c d)⁻¹]`. -/
noncomputable def awayRightAlgHom {R : CommAlgCat.{v} k} (c d : R) :
    Localization.Away c →ₐ[k] Localization.Away (c * d) where
  __ := IsLocalization.Away.awayToAwayRight (P := Localization.Away (c * d)) c d
  commutes' z :=
    (congrArg (IsLocalization.Away.awayToAwayRight (P := Localization.Away (c * d)) c d)
      (IsScalarTower.algebraMap_apply k R (Localization.Away c) z)).trans
      ((IsLocalization.Away.awayToAwayRight_eq c d _).trans
        (IsScalarTower.algebraMap_apply k R (Localization.Away (c * d)) z).symm)

/-- The map of algebras `R[d⁻¹] → R[(c d)⁻¹]`. -/
noncomputable def awayLeftAlgHom {R : CommAlgCat.{v} k} (c d : R) :
    Localization.Away d →ₐ[k] Localization.Away (c * d) where
  __ := IsLocalization.Away.awayToAwayLeft (P := Localization.Away (c * d)) d c
  commutes' z :=
    (congrArg (IsLocalization.Away.awayToAwayLeft (P := Localization.Away (c * d)) d c)
      (IsScalarTower.algebraMap_apply k R (Localization.Away d) z)).trans
      ((IsLocalization.Away.awayToAwayLeft_eq d c _).trans
        (IsScalarTower.algebraMap_apply k R (Localization.Away (c * d)) z).symm)

/-- The map `R[c⁻¹] → R[(c d)⁻¹]` is one of algebras over `R`. -/
theorem awayRightAlgHom_comp {R : CommAlgCat.{v} k} (c d : R) :
    (awayRightAlgHom c d).comp (IsScalarTower.toAlgHom k R (Localization.Away c)) =
      IsScalarTower.toAlgHom k R (Localization.Away (c * d)) := by
  ext z
  exact IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away c)
    (P := Localization.Away (c * d)) c d z

/-- The map `R[d⁻¹] → R[(c d)⁻¹]` is one of algebras over `R`. -/
theorem awayLeftAlgHom_comp {R : CommAlgCat.{v} k} (c d : R) :
    (awayLeftAlgHom c d).comp (IsScalarTower.toAlgHom k R (Localization.Away d)) =
      IsScalarTower.toAlgHom k R (Localization.Away (c * d)) := by
  ext z
  exact IsLocalization.Away.awayToAwayLeft_eq (S := Localization.Away d)
    (P := Localization.Away (c * d)) d c z

/-- Compatible maps to the localisations at elements generating the unit ideal come from one map
of algebras. -/
theorem exists_hom_of_span_eq_top {A R : CommAlgCat.{v} k} {s : Set R} (hs : Ideal.span s = ⊤)
    (m : ∀ c : s, A ⟶ CommAlgCat.of k (Localization.Away (c : R)))
    (hm : ∀ c d : s, m c ≫ CommAlgCat.ofHom (awayRightAlgHom (c : R) d) =
      m d ≫ CommAlgCat.ofHom (awayLeftAlgHom (c : R) d)) :
    ∃ ψ : A ⟶ R, ∀ c : s,
      ψ ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away (c : R))) = m c := by
  choose φ hφ using fun a : A => (Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs
    (fun c => (m c).hom a) fun c d => congrArg
      (fun g : A ⟶ CommAlgCat.of k (Localization.Away ((c : R) * d)) => g.hom a) (hm c d)).exists
  have hinj := Localization.algebraMap_injective_of_span_eq_top s hs
  let ψ : A →ₐ[k] R :=
    { toFun := φ
      map_one' := hinj (funext fun c => by simp [hφ])
      map_zero' := hinj (funext fun c => by simp [hφ])
      map_add' := fun a b => hinj (funext fun c => by simp [hφ])
      map_mul' := fun a b => hinj (funext fun c => by simp [hφ])
      commutes' := fun z => hinj (funext fun c => by
        simp [hφ, IsScalarTower.algebraMap_apply k R (Localization.Away (c : R))]) }
  exact ⟨CommAlgCat.ofHom ψ, fun c => CommAlgCat.hom_ext (AlgHom.ext fun a => hφ a c)⟩

/-- **Representable functors are Zariski sheaves.** -/
theorem isSheaf_uliftYoneda (A : CommAlgCat.{v} k) :
    Presheaf.IsSheaf (zariskiTopology k) (uliftYoneda.{w}.obj (op A)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  rintro ⟨R⟩ S hS x hx
  let s : Set R := {r | ∀ (T : CommAlgCat.{v} k) (f : R ⟶ T), IsUnit (f.hom r) → S.arrows f.op}
  have hs : Ideal.span s = ⊤ := hS
  have hι : ∀ r, r ∈ s →
      S.arrows (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away r))).op :=
    fun r hr => hr _ _ (IsLocalization.Away.algebraMap_isUnit r)
  have hval : ∀ {T T' : CommAlgCat.{v} k} (f : R ⟶ T) (hf : S.arrows f.op) (g : T ⟶ T')
      (f' : R ⟶ T') (hf' : S.arrows f'.op), f ≫ g = f' →
      (x f'.op hf').down.unop = (x f.op hf).down.unop ≫ g := by
    rintro T T' f hf g _ hf' rfl
    exact congrArg (fun z => z.down.unop) (hx.to_sieveCompatible f.op g.op hf)
  obtain ⟨ψ, hψ⟩ := exists_hom_of_span_eq_top hs
    (fun c => (x _ (hι _ c.2)).down.unop) fun c d => by
      have h : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away (c : R))) ≫
            CommAlgCat.ofHom (awayRightAlgHom (c : R) d) =
          CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away (d : R))) ≫
            CommAlgCat.ofHom (awayLeftAlgHom (c : R) d) :=
        CommAlgCat.hom_ext ((awayRightAlgHom_comp (c : R) d).trans
          (awayLeftAlgHom_comp (c : R) d).symm)
      have hd := S.downward_closed (hι _ d.2) (CommAlgCat.ofHom (awayLeftAlgHom (c : R) d)).op
      exact (hval _ (hι _ c.2) _ _ hd h).symm.trans (hval _ (hι _ d.2) _ _ hd rfl)
  refine ⟨ULift.up ψ.op, fun T f hf => ULift.ext _ _ (Quiver.Hom.unop_inj ?_),
    fun z hz => ULift.ext _ _ (Quiver.Hom.unop_inj ?_)⟩
  · refine hom_ext_of_span_eq_top (eq_top_iff.2 ?_)
    rw [← Ideal.map_top f.unop.hom.toRingHom, ← hs, Ideal.map_span]
    refine Ideal.span_mono ?_
    rintro _ ⟨r, hr, rfl⟩ T' g hg
    have hq : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away r)) ≫
        CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom (f := (f.unop ≫ g).hom) r hg) =
          f.unop ≫ g :=
      CommAlgCat.hom_ext (AlgHom.ext fun z => IsLocalization.Away.lift_eq r hg z)
    have hfg := S.downward_closed hf g.op
    show (ψ ≫ f.unop) ≫ g = (x f hf).down.unop ≫ g
    rw [Category.assoc, ← hq, ← Category.assoc, hψ ⟨r, hr⟩]
    exact (hval _ (hι r hr) _ _ hfg hq).symm.trans (hval f.unop hf g _ hfg rfl)
  · refine hom_ext_of_span_eq_top (eq_top_iff.2 (hs.ge.trans (Ideal.span_mono ?_)))
    intro r hr T g hg
    have hq : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away r)) ≫
        CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom (f := g.hom) r hg) = g :=
      CommAlgCat.hom_ext (AlgHom.ext fun z => IsLocalization.Away.lift_eq r hg z)
    have h := congrArg (fun w => w.down.unop) (hz _ (hι r hr))
    rw [← hq, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (h.trans (hψ ⟨r, hr⟩).symm)

end DerivedGeometry
