import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Paths
import Mathlib.Combinatorics.Quiver.Cast


noncomputable section

namespace CategoryTheory.PivotalIsotopy

open AutonomousSignature AutonomousObjTerm

universe w

variable {S : AutonomousSignature.{w}}

theorem layer_heq {x y x' y' : B S} (ℓ : S.LabelledLayer pivotalLabels x y)
    (ℓ' : S.LabelledLayer pivotalLabels x' y') (hx : x = x') (hy : y = y')
    (hb : ℓ.below = ℓ'.below) (hg : ℓ.gen = ℓ'.gen) (ha : ℓ.above = ℓ'.above) : HEq ℓ ℓ' := by
  subst hx hy
  obtain ⟨b, g, a, s, t⟩ := ℓ
  obtain ⟨b', g', a', s', t'⟩ := ℓ'
  dsimp only at hb hg ha
  subst hb hg ha
  rfl

theorem cast_cons_of_eq {a v v' w : B S} (P : Quiver.Path a v) (hv : v = v') (e : v' ⟶ w) :
    (P.cast rfl hv).cons e = P.cons (e.cast hv.symm rfl) := by
  subst hv
  rfl

theorem mapPath_eq_cast (F G : B S ⥤q B S) (hobj : ∀ x, G.obj x = F.obj x)
    (hmap : ∀ {x y : B S} (ℓ : x ⟶ y), HEq (G.map ℓ) (F.map ℓ)) {u z : B S}
    (M : Quiver.Path u z) : F.mapPath M = (G.mapPath M).cast (hobj u) (hobj z) := by
  induction M with
  | nil => exact (Quiver.Path.cast_nil _).symm
  | cons M ℓ ih =>
    rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_cons, Quiver.Path.cast_cons, ih,
      ← Quiver.Path.cast_cast (hu := hobj u) (hv := rfl) (hu' := rfl) (hv' := hobj _),
      cast_cons_of_eq]
    congr 1
    rw [Quiver.Hom.cast_eq_iff_heq]
    exact (hmap ℓ).symm.trans (Quiver.Hom.cast_heq _ _ _).symm

theorem whisker_nil_obj (x : B S) : x = (whisker [] []).obj x := by
  obtain ⟨l⟩ := x
  show (⟨l⟩ : B S) = ⟨[] ++ l ++ []⟩
  rw [List.nil_append, List.append_nil]

theorem whisker_whisker_obj (p q p' q' : Word S) (x : B S) :
    (whisker (p ++ p') (q' ++ q)).obj x = (whisker p q).obj ((whisker p' q').obj x) := by
  obtain ⟨l⟩ := x
  show (⟨p ++ p' ++ l ++ (q' ++ q)⟩ : B S) = ⟨p ++ (p' ++ l ++ q') ++ q⟩
  simp only [List.append_assoc]

theorem mapPath_whisker_nil {u z : B S} (M : Quiver.Path u z) :
    (whisker [] []).mapPath M = M.cast (whisker_nil_obj u) (whisker_nil_obj z) := by
  rw [mapPath_eq_cast (whisker [] []) (𝟭q (B S)) whisker_nil_obj
    (fun ℓ => layer_heq _ _ (whisker_nil_obj _) (whisker_nil_obj _)
      (List.nil_append _).symm rfl (List.append_nil _).symm), Prefunctor.mapPath_id]
  rfl

theorem mapPath_whisker_whisker (p q p' q' : Word S) {u z : B S} (M : Quiver.Path u z) :
    (whisker p q).mapPath ((whisker p' q').mapPath M) =
      ((whisker (p ++ p') (q' ++ q)).mapPath M).cast (whisker_whisker_obj p q p' q' u)
        (whisker_whisker_obj p q p' q' z) := by
  rw [← Prefunctor.mapPath_comp_apply]
  exact mapPath_eq_cast (whisker p' q' ⋙q whisker p q) (whisker (p ++ p') (q' ++ q))
    (whisker_whisker_obj p q p' q')
    (fun ℓ => layer_heq _ _ (whisker_whisker_obj p q p' q' _) (whisker_whisker_obj p q p' q' _)
      (List.append_assoc _ _ _) rfl (List.append_assoc _ _ _).symm) M

end CategoryTheory.PivotalIsotopy
