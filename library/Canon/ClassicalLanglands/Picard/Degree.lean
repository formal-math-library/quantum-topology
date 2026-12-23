import Canon.ClassicalLanglands.Curve.RationalSection
import Canon.ClassicalLanglands.Picard.Rigidified
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Families of line bundles of a given degree

For a family of curves a line bundle has degree `d` on each fibre when its inverse image over
every field-valued point of the base has degree `d`, the degree being that of the divisor of any
non-zero rational section.
-/

open CategoryTheory MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {Y : Scheme.{u}}

lemma app_presheaf_map {L L' : Y.Modules} (φ : L ⟶ L') {U V : Y.Opens} (h : V ≤ U) (s : Γ(L, U)) :
    φ.app V (L.presheaf.map (homOfLE h).op s) = L'.presheaf.map (homOfLE h).op (φ.app U s) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) s

lemma IsTrivializingSection.map_iso {L L' : Y.Modules} (e : L ≅ L') {V : Y.Opens} {t : Γ(L, V)}
    (ht : L.IsTrivializingSection t) : L'.IsTrivializingSection (e.hom.app V t) := fun W h => by
  have hb : Function.Bijective (e.hom.app W) :=
    ConcreteCategory.bijective_of_isIso (e.hom.app W)
  convert hb.comp (ht W h) using 1
  funext a
  rw [Function.comp_apply, Hom.app_smul, app_presheaf_map]

/-- The order of a rational section is transported along isomorphisms of modules. -/
lemma orderAt_map_iso [IsIntegral Y] [IsLocallyNoetherian Y] {L L' : Y.Modules} (e : L ≅ L')
    {U : Y.Opens} (s : Γ(L, U)) (x : Y) : L'.orderAt (e.hom.app U s) x = L.orderAt s x := by
  have fwd : ∀ {M M' : Y.Modules} (e : M ≅ M') (s : Γ(M, U)) (n : ℤ), M.HasOrderAt s x n →
      M'.HasOrderAt (e.hom.app U s) x n := by
    rintro M M' e s n ⟨V, t, hxV, ht, W, hU, hV, hW, a, ha, hs, hn⟩
    refine ⟨V, e.hom.app V t, hxV, ht.map_iso e, W, hU, hV, hW, a, ha, ?_, hn⟩
    rw [← app_presheaf_map, ← app_presheaf_map, hs, Hom.app_smul]
  have back : ∀ n, L'.HasOrderAt (e.hom.app U s) x n → L.HasOrderAt s x n := fun n hn => by
    have h := fwd e.symm _ n hn
    have : e.inv.app U (e.hom.app U s) = s :=
      ConcreteCategory.congr_hom (congrArg (fun φ => φ.app U) e.hom_inv_id) s
    rwa [Iso.symm_hom, this] at h
  classical
  by_cases h : ∃ n, L.HasOrderAt s x n
  · obtain ⟨n, hn⟩ := h
    rw [orderAt_eq L hn, orderAt_eq L' (fwd e s n hn)]
  · rw [orderAt, orderAt, dif_neg h, dif_neg fun ⟨n, hn⟩ => h ⟨n, back n hn⟩]

/-- The line bundle `L` on `Y` over the field `K` has degree `d`: `Y` is integral and locally
Noetherian, `L` is invertible and the divisor of every non-zero rational section of `L` has
degree `d`. A module which is not invertible has no degree.

Original citation: Milne (2008), Abelian Varieties, p.94.
See more: Stacks Project, Tag 0AZ3 and chapter Picard Schemes of Curves; García Barroso, González Pérez
and Popescu-Pampu, The combinatorics of plane curve singularities, arXiv:1909.06974, Definition 2.26
Convention: a degree is attributed only on integral locally Noetherian schemes, which curves over an algebraically closed field and their base changes to fields are; it is the usual degree on complete curves, and on other such schemes the same sum, in which points with residue field infinite over the field count 0, as on surfaces. -/
def HasLineDegree {K : Type u} [Field K] (f : Y ⟶ Spec (CommRingCat.of K)) (L : Y.Modules) (d : ℤ) :
    Prop :=
  ∃ (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y), L.IsInvertible ∧
    ∀ (U : Y.Opens) (s : Γ(L, U)), s ≠ 0 → L.sectionDegree f s = d

lemma HasLineDegree.of_iso {K : Type u} [Field K] {f : Y ⟶ Spec (CommRingCat.of K)} {L L' : Y.Modules}
    {d : ℤ} (h : L.HasLineDegree f d) (e : L ≅ L') : L'.HasLineDegree f d := by
  obtain ⟨hi, hn, hL, hd⟩ := h
  refine ⟨hi, hn, hL.of_iso e, fun U s hs => ?_⟩
  have hs' : e.inv.app U s ≠ 0 := fun h0 => hs <| by
    have := ConcreteCategory.congr_hom (congrArg (fun φ => φ.app U) e.inv_hom_id) s
    exact this.symm.trans ((congrArg (e.hom.app U) h0).trans (map_zero (e.hom.app U).hom))
  refine Eq.trans ?_ (hd U _ hs')
  exact finsum_congr fun x => congrArg (· * _) (orderAt_map_iso e.symm s x).symm

end Scheme.Modules

variable {B : Scheme.{u}} {X : Over B}

/-- A module on `X ×_B S` has degree `d` on each fibre over `S`: its inverse image along
every field-valued point `s : Spec K ⟶ S` is a line bundle of degree `d` on `X ×_B Spec K`. It
is applied to line bundles; the module itself is not required to be one.

Original citation: Milne (2008), Abelian Varieties, p.94.
See more: Stacks Project, Tag 0AZ3 and chapter Picard Schemes of Curves; García Barroso, González Pérez
and Popescu-Pampu, The combinatorics of plane curve singularities, arXiv:1909.06974, Definition
2.26 -/
def HasFibreDegree {S : Over B} (L : (X ⊗ S).left.Modules) (d : ℤ) : Prop :=
  ∀ (K : Type u) [Field K] (b : Spec (CommRingCat.of K) ⟶ B) (s : Over.mk b ⟶ S),
    Scheme.Modules.HasLineDegree (CartesianMonoidalCategory.snd X (Over.mk b)).left
      ((Scheme.Modules.pullback (X ◁ s).left).obj L) d

lemma HasFibreDegree.pullback {S T : Over B} {L : (X ⊗ S).left.Modules} {d : ℤ}
    (h : HasFibreDegree L d) (f : T ⟶ S) :
    HasFibreDegree ((Scheme.Modules.pullback (X ◁ f).left).obj L) d := fun K _ b s => by
  have e : (X ◁ s).left ≫ (X ◁ f).left = (X ◁ (s ≫ f)).left := by
    rw [← Over.comp_left, MonoidalCategory.whiskerLeft_comp]
  exact (h K b (s ≫ f)).of_iso ((Scheme.Modules.pullbackCongr e).app L).symm |>.of_iso
    ((Scheme.Modules.pullbackComp _ _).app L).symm

/-- The functor `Pic^d` of a pointed scheme `(X, x)` over `B`: to a `B`-scheme `S` it assigns the
isomorphism classes of line bundles on `X ×_B S` that have degree `d` on each fibre and are
trivialised along `x × S`.

Original citation: Milne (2008), Abelian Varieties, p.93.
See more: Stacks Project, Tag 0B9R and Lemma 44.6.7; Mustaţă, Zeta functions in algebraic geometry;
Kleiman, The Picard scheme, arXiv:math/0504020, Definition 4.1
Original citation: Milne (2008), Abelian Varieties, p.94.
See more: Stacks Project, Tag 0AZ3 and chapter Picard Schemes of Curves; García Barroso, González Pérez
and Popescu-Pampu, The combinatorics of plane curve singularities, arXiv:1909.06974, Definition 2.26
Convention: values are sets, as only degree 0 is closed under tensor products; the group law of Pic^0 is that product, which is proved to add degrees. -/
noncomputable def picardDegreeFunctor (x : 𝟙_ (Over B) ⟶ X) (d : ℤ) :
    (Over B)ᵒᵖ ⥤ Type (u + 1) :=
  Subfunctor.toFunctor (F := rigidifiedPicard x)
    { obj S := {q | ∃ L : RigidifiedLineBundle x S.unop,
        q = Quotient.mk'' L ∧ HasFibreDegree L.bundle.1 d}
      map {S T} f := by
        rintro _ ⟨L, rfl, hL⟩
        exact ⟨L.pullback f.unop, rfl, hL.pullback f.unop⟩ }

end AlgebraicGeometry
