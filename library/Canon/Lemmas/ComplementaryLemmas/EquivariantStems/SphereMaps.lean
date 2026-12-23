import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.C2Stem
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.StemRing
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.FiniteMaps

/-!
# Maps of representation spheres as stable maps

A based map `S^{p+qσ} → S^{m+nσ}` acts on the first coordinates of each kind. Every equivariant
stable map arises in this way, and homotopies correspond to homotopies.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {p q m n : ℕ}

/-- A map of representation spheres, given by its values at the finite points. -/
def ofSphere (f : SignSphere p q → SignSphere m n) :
    BasedMap ((Fin p → ℝ) × (Fin q → ℝ)) ((Fin m → ℝ) × (Fin n → ℝ)) := ⟨fun v => f v⟩

lemma extend_ofSphere {f : SignSphere p q → SignSphere m n} (hf : f ∞ = ∞) (z : SignSphere p q) :
    (ofSphere f).extend z = f z := by
  induction z using OnePoint.rec with
  | infty => exact hf.symm
  | coe v => rfl

/-- A map of representation spheres as a map of all coordinates. -/
def sphereMap (f : SignSphere p q → SignSphere m n) : BasedMap Coordinates Coordinates :=
  act (front p q) (front m n) (ofSphere f)

lemma extend_sphereMap (f : SignSphere p q → SignSphere m n) :
    (sphereMap f).extend = SignSphere.extend f := by
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v =>
    obtain ⟨⟨a, e⟩, rfl⟩ := (front p q).surjective v
    have h : (((front p q (a, e)).1 ∘ Fin.val, (front p q (a, e)).2 ∘ Fin.val) :
        (Fin p → ℝ) × (Fin q → ℝ)) = a := congrArg Prod.fst ((front p q).symm_apply_apply (a, e))
    have h' : ((fun i => (front p q (a, e)).1 (i + p), fun i => (front p q (a, e)).2 (i + q)) :
        Coordinates) = e := congrArg Prod.snd ((front p q).symm_apply_apply (a, e))
    rw [extend_coe]
    change _ = (f ((((front p q (a, e)).1 ∘ Fin.val, (front p q (a, e)).2 ∘ Fin.val) :
        (Fin p → ℝ) × (Fin q → ℝ)))).elim ∞ _
    rw [h]
    obtain h1 | ⟨w, h1⟩ := (ofSphere f).eq_infty_or a
    · rw [sphereMap, act_infty h1]
      change f a = ∞ at h1
      rw [h1]; rfl
    · rw [sphereMap, act_coe h1]
      change f a = w at h1
      rw [h1]
      conv_lhs => rw [← h']
      rfl

lemma isLevel_sphereMap (f : SignSphere p q → SignSphere m n) :
    IsLevel (p, q) (m, n) (sphereMap f) := fun K => by
  rw [← shift_front, ← shift_front]
  exact act_mul_shift _ K

lemma flip_front (a : (Fin p → ℝ) × (Fin q → ℝ)) (e : Coordinates) :
    flip (front p q (a, e)) = front p q ((a.1, -a.2), (e.1, -e.2)) := by
  refine congrArg OnePoint.some (Prod.ext rfl (funext fun i => ?_))
  change -(if h : i < q then a.2 ⟨i, h⟩ else e.2 (i - q)) =
    if h : i < q then -a.2 ⟨i, h⟩ else -e.2 (i - q)
  split_ifs <;> rfl

/-- A map of all coordinates commutes with the involution if and only if the map of representation
spheres does. -/
lemma flip_sphereMap_iff (f : SignSphere p q → SignSphere m n) (hf : f ∞ = ∞) :
    flip * sphereMap f = sphereMap f * flip ↔
      ∀ z, f (SignSphere.flip z) = SignSphere.flip (f z) := by
  have h1 (a : (Fin p → ℝ) × (Fin q → ℝ)) (e : Coordinates) :
      (flip * sphereMap f) (front p q (a, e)) = (SignSphere.flip (f a)).elim ∞
        fun w => (front m n (w, (e.1, -e.2)) : OnePoint Coordinates) := by
    obtain h | ⟨w, h⟩ := (ofSphere f).eq_infty_or a
    · rw [mul_apply, sphereMap, act_infty h]
      change f a = ∞ at h
      rw [h]; rfl
    · rw [mul_apply, sphereMap, act_coe h, extend_coe, flip_front]
      change f a = w at h
      rw [h]; rfl
  have h2 (a : (Fin p → ℝ) × (Fin q → ℝ)) (e : Coordinates) :
      (sphereMap f * flip) (front p q (a, e)) = (f (SignSphere.flip a)).elim ∞
        fun w => (front m n (w, (e.1, -e.2)) : OnePoint Coordinates) := by
    rw [mul_apply, flip_front, extend_coe]
    obtain h | ⟨w, h⟩ := (ofSphere f).eq_infty_or (a.1, -a.2)
    · rw [sphereMap, act_infty h]
      change f (SignSphere.flip a) = ∞ at h
      rw [h]; rfl
    · rw [sphereMap, act_coe h]
      change f (SignSphere.flip a) = w at h
      rw [h]; rfl
  constructor
  · intro h z
    induction z using OnePoint.rec with
    | infty => exact hf.trans (congrArg SignSphere.flip hf).symm
    | coe a =>
      have h3 := (h2 a 0).symm.trans ((congrArg (fun G : BasedMap Coordinates Coordinates =>
        G (front p q (a, 0))) h).symm.trans (h1 a 0))
      generalize f (SignSphere.flip a) = u at h3 ⊢
      generalize SignSphere.flip (f a) = v at h3 ⊢
      induction u using OnePoint.rec <;> induction v using OnePoint.rec
      · rfl
      · cases h3
      · cases h3
      · exact congrArg OnePoint.some
          (congrArg Prod.fst ((front m n).injective (OnePoint.coe_injective h3)))
  · intro h
    exact ext_along (front p q) fun a e => by rw [h1, h2, h]

section Families

variable {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T] {d : ℤ × ℤ}

lemma isStable_sphereMap {f : T → SignSphere p q → SignSphere m n}
    (hf : Continuous fun z : T × SignSphere p q => f z.1 z.2) (h₀ : ∀ t, f t ∞ = ∞)
    (h : ∀ t z, f t (SignSphere.flip z) = SignSphere.flip (f t z))
    (hd : (p : ℤ) = m + d.1 ∧ (q : ℤ) = n + d.2) : IsStable true d fun t => sphereMap (f t) where
  family := IsFamily.act _ _ (hf.congr fun z => (extend_ofSphere (h₀ z.1) z.2).symm)
  level := ⟨(p, q), (m, n), hd, fun t => isLevel_sphereMap (f t)⟩
  equivariant _ t := (flip_sphereMap_iff (f t) (h₀ t)).2 (h t)

/-- The map of representation spheres that a stable map of a given level defines. -/
def toSphere (p q m n : ℕ) (F : BasedMap Coordinates Coordinates) :
    SignSphere p q → SignSphere m n :=
  (lower (front p q) (front m n) F).extend

lemma IsLevel.mul_shift_front {F : BasedMap Coordinates Coordinates} (h : IsLevel (p, q) (m, n) F)
    (K : BasedMap Coordinates Coordinates) :
    F * shift (front p q) K = shift (front m n) K * F := by
  rw [shift_front, shift_front, h]

lemma sphereMap_toSphere {F : BasedMap Coordinates Coordinates} (h : IsLevel (p, q) (m, n) F) :
    sphereMap (toSphere p q m n F) = F :=
  act_lower h.mul_shift_front

lemma continuous_toSphere {H : T → BasedMap Coordinates Coordinates} (hH : IsFamily H)
    (h : ∀ t, IsLevel (p, q) (m, n) (H t)) :
    Continuous fun z : T × SignSphere p q => toSphere p q m n (H z.1) z.2 :=
  isFamily_lower hH fun t => (h t).mul_shift_front

lemma toSphere_flip {F : BasedMap Coordinates Coordinates} (h : IsLevel (p, q) (m, n) F)
    (hF : flip * F = F * flip) (z : SignSphere p q) :
    toSphere p q m n F (SignSphere.flip z) = SignSphere.flip (toSphere p q m n F z) :=
  (flip_sphereMap_iff (toSphere p q m n F) rfl).1 (by rw [sphereMap_toSphere h, hF]) z

end Families

end ComplementaryLemmas.EquivariantStems
